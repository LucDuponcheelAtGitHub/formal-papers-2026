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

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2605_23120.TypeOrthGroupOrder

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2605_23120.CharTwoMass

/-!
# Odd-Characteristic and Type-Epsilon LCD Code Mass Formulas

This module formalizes the inner-discriminant stratum decomposition, block-stabilizer product
equations, and closed-form mass formulas for standard LCD codes (`L(n, k, q)`) and type-`ε`
`M^ε`-LCD codes (`L^ε(n, k, q)`) over finite fields of odd characteristic from Appendices A.2 and B
of Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner Products"*
(`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.typeLCDStratumCount`,
  `Papers.arxiv_2605_23120.typeLCDCount_eq_add_strata`,
  `Papers.arxiv_2605_23120.typeLCDStratumCount_pos_mul`,
  `Papers.arxiv_2605_23120.typeLCDStratumCount_neg_mul`: inner-discriminant stratum counts and
  orbit-stabilizer / block-stabilizer product equations.
* `Papers.arxiv_2605_23120.lcdCount_odd_eq`, `Papers.arxiv_2605_23120.typeLCDCount_eq`,
  `Papers.arxiv_2605_23120.typeLCDCount_eq_of_le`: closed-form mass formulas for `L(n, k, q)`
  and `L^ε(n, k, q)` in odd characteristic.

## Source correspondence

* `\label{app:mass_odd}`: `lcdCount_odd_eq`.
* `\label{app:type_epsilon}`: `typeLCDStratumCount`, `typeLCDCount_eq_add_strata`.
* `\label{eq:orbit_stab}` and `\label{eq:LB_pm}`: `typeLCDStratumCount_pos_mul`,
  `typeLCDStratumCount_neg_mul`.
* `\label{thm:Lepsilon}`: `typeLCDCount_eq`, `typeLCDCount_eq_of_le`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

section MassFormulas

/-- Number `|LCD^ε_s[n, k]_q|` of `k`-dimensional `M^ε`-LCD codes in `Fin n → F` with inner
discriminant sign `s ∈ {1, -1}`. -/
def typeLCDStratumCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (γ : F) (ε s : ℤ) : ℕ :=
  Nat.card {C : LinearCode F (Fin n) //
    Module.finrank F C = k ∧ IsMLCD (typeMatrix n γ ε) C ∧ innerDiscSign (typeMatrix n γ ε) C = s}

/-- Definitional unfolding of `typeLCDStratumCount`. -/
theorem typeLCDStratumCount_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (γ : F) (ε s : ℤ) :
    typeLCDStratumCount F n k γ ε s =
      Nat.card {C : LinearCode F (Fin n) //
        Module.finrank F C = k ∧ IsMLCD (typeMatrix n γ ε) C ∧
          innerDiscSign (typeMatrix n γ ε) C = s} := by rfl

/-- Partition of `M^ε`-LCD codes of dimension `k` into inner discriminant strata `s = 1` and
`s = -1`. -/
theorem typeLCDCount_eq_add_strata {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (γ : F) (ε : ℤ) :
    typeLCDCount F n k γ ε =
      typeLCDStratumCount F n k γ ε 1 + typeLCDStratumCount F n k γ ε (-1) := by
  let M := typeMatrix n γ ε
  have hbij : {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsMLCD M C} ≃
      {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsMLCD M C ∧ innerDiscSign M C = 1} ⊕
      {C : LinearCode F (Fin n) // Module.finrank F C = k ∧ IsMLCD M C ∧
        innerDiscSign M C = -1} :=
    { toFun := fun ⟨C, hd, hl⟩ => if h1 : innerDiscSign M C = 1 then Sum.inl ⟨C, hd, hl, h1⟩
        else Sum.inr ⟨C, hd, hl, (innerDiscSign_dichotomy hl).resolve_left h1⟩,
      invFun := fun s => match s with
        | Sum.inl ⟨C, hd, hl, _⟩ => ⟨C, hd, hl⟩ | Sum.inr ⟨C, hd, hl, _⟩ => ⟨C, hd, hl⟩,
      left_inv := fun ⟨C, hd, hl⟩ => by by_cases h1 : innerDiscSign M C = 1 <;> simp [h1],
      right_inv := fun s => by
        rcases s with ⟨C, _, _, h1⟩ | ⟨C, _, _, h1⟩ <;> dsimp only
        · split_ifs; rfl
        · split_ifs with h <;> first | rfl | exact absurd h1 (by omega) }
  rw [typeLCDCount_def, mLCDCount_def, typeLCDStratumCount_def, typeLCDStratumCount_def,
    ← Nat.card_sum]; exact Nat.card_congr hbij

private def stackMat {F : Type*} {k m n : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin m) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun r c => match e.symm r with | Sum.inl i => G i c | Sum.inr i => H i c

private theorem stackMat_mul_row {F : Type*} [CommRing F] {k m n : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin m) (Fin n) F) (Q : Matrix (Fin n) (Fin n) F) :
    (∀ i : Fin k, (stackMat e G H * Q) (e (Sum.inl i)) = G i ᵥ* Q) ∧
      (∀ i : Fin m, (stackMat e G H * Q) (e (Sum.inr i)) = H i ᵥ* Q) :=
  ⟨fun _ => by ext; simp [stackMat, Matrix.mul_apply, Matrix.vecMul, dotProduct],
   fun _ => by ext; simp [stackMat, Matrix.mul_apply, Matrix.vecMul, dotProduct]⟩

private theorem stackMat_gram {F : Type*} [Field F] {k m n : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin m) (Fin n) F)
    (M : Matrix (Fin n) (Fin n) F) (hM : Mᵀ = M) (hGH : G * M * Hᵀ = 0) :
    stackMat e G H * M * (stackMat e G H)ᵀ =
      Matrix.reindex e e (Matrix.fromBlocks (G * M * Gᵀ) 0 0 (H * M * Hᵀ)) := by
  have hHG : H * M * Gᵀ = 0 := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc, hM] using congrArg Matrix.transpose hGH
  let B : Matrix (Fin k ⊕ Fin m) (Fin n) F :=
    Matrix.of fun idx c => match idx with | Sum.inl i => G i c | Sum.inr i => H i c
  rw [show stackMat e G H * M * (stackMat e G H)ᵀ = Matrix.reindex e e (B * M * Bᵀ) by
    ext; simp [stackMat, B, Matrix.mul_apply]]; congr 1
  ext idx₁ idx₂; rcases idx₁ with i | i <;> rcases idx₂ with j | j
  · simp [B, Matrix.mul_apply, Matrix.transpose_apply]
  · simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hGH i) j
  · simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hHG i) j
  · simp [B, Matrix.mul_apply, Matrix.transpose_apply]

private theorem reindex_fromBlocks_mul_stack {F : Type*} [Field F] {k m n : ℕ}
    (e : Fin k ⊕ Fin m ≃ Fin n) (A : Matrix (Fin k) (Fin k) F)
    (Dmat : Matrix (Fin m) (Fin m) F) (G : Matrix (Fin k) (Fin n) F)
    (H : Matrix (Fin m) (Fin n) F) :
    (∀ i : Fin k, (Matrix.reindex e e (Matrix.fromBlocks A 0 0 Dmat) * stackMat e G H)
        (e (Sum.inl i)) = A i ᵥ* G) ∧
      (∀ i : Fin m, (Matrix.reindex e e (Matrix.fromBlocks A 0 0 Dmat) * stackMat e G H)
        (e (Sum.inr i)) = Dmat i ᵥ* H) := by
  have hrow : ∀ idx : Fin k ⊕ Fin m, ∀ l : Fin n,
      (Matrix.reindex e e (Matrix.fromBlocks A 0 0 Dmat) * stackMat e G H) (e idx) l =
        ∑ x : Fin k ⊕ Fin m, (Matrix.fromBlocks A 0 0 Dmat) idx x *
          (match x with | Sum.inl i => G i l | Sum.inr i => H i l) := fun idx l => by
    simp only [Matrix.mul_apply]; exact Fintype.sum_equiv e.symm _ _ fun y => by
      simp [stackMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact ⟨fun i => by ext l; rw [hrow (Sum.inl i) l, Fintype.sum_sum_type]; simp [Matrix.vecMul,
      dotProduct],
    fun i => by ext l; rw [hrow (Sum.inr i) l, Fintype.sum_sum_type]; simp [Matrix.vecMul,
      dotProduct]⟩

private theorem isUnit_left_of_gram_unit {F : Type*} [Field F] {n : ℕ}
    {P M : Matrix (Fin n) (Fin n) F} (h : (P * M * Pᵀ).det ≠ 0) : IsUnit P.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul h))

private theorem conj_orth_fromBlocks {F : Type*} [Field F] {n k : ℕ}
    (e : Fin k ⊕ Fin (n - k) ≃ Fin n) {P M : Matrix (Fin n) (Fin n) F} (hP : IsUnit P.det)
    {δ₁ δ₂ : F} (hPM : P * M * Pᵀ = Matrix.reindex e e
      (Matrix.fromBlocks (typeDiagMatrix k δ₁) 0 0 (typeDiagMatrix (n - k) δ₂)))
    (A : TypeOrthGroup F k δ₁) (D : TypeOrthGroup F (n - k) δ₂) :
    let Q := P⁻¹ * Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 D.1) * P
    IsUnit Q ∧ Q * M * Qᵀ = M := by
  intro Q; let M_blk := Matrix.fromBlocks (typeDiagMatrix k δ₁) 0 0 (typeDiagMatrix (n - k) δ₂)
  let Q_blk := Matrix.fromBlocks A.1 0 0 D.1
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hPinvT : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hP_inv, Matrix.transpose_one]
  have hP_invT : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hPinv, Matrix.transpose_one]
  refine ⟨(Matrix.isUnit_iff_isUnit_det Q).mpr ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact (hP.inv.mul (((Matrix.isUnit_iff_isUnit_det A.1).mp A.2.isUnit).mul
      ((Matrix.isUnit_iff_isUnit_det D.1).mp D.2.isUnit))).mul hP
  · have hQ_blk_orth : Q_blk * M_blk * Q_blkᵀ = M_blk := by
      rw [show Q_blkᵀ = Matrix.fromBlocks A.1ᵀ 0 0 D.1ᵀ by simp [Q_blk,
        Matrix.fromBlocks_transpose], Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext u v; rcases u with i | i <;> rcases v with j | j <;>
        simp [M_blk, congrFun (congrFun A.2.eq _), congrFun (congrFun D.2.eq _)]
    have hre_orth : Matrix.reindex e e Q_blk * Matrix.reindex e e M_blk *
        (Matrix.reindex e e Q_blk)ᵀ = Matrix.reindex e e M_blk := by
      rw [Matrix.transpose_reindex, reindex_mul_reindex_self, reindex_mul_reindex_self, hQ_blk_orth]
    have hM_re : M = P⁻¹ * Matrix.reindex e e M_blk * (P⁻¹)ᵀ := by calc M
      _ = (P⁻¹ * P) * M * (Pᵀ * (P⁻¹)ᵀ) := by rw [hPinv, hP_invT, Matrix.one_mul, Matrix.mul_one]
      _ = P⁻¹ * (P * M * Pᵀ) * (P⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPM]
    change (P⁻¹ * Matrix.reindex e e Q_blk * P) * M * (P⁻¹ * Matrix.reindex e e Q_blk * P)ᵀ = M
    rw [show (P⁻¹ * Matrix.reindex e e Q_blk * P)ᵀ = Pᵀ * (Matrix.reindex e e Q_blk)ᵀ * (P⁻¹)ᵀ by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc], hM_re]
    calc _ = P⁻¹ * ((Matrix.reindex e e Q_blk * (P * P⁻¹)) * (Matrix.reindex e e M_blk *
            ((P⁻¹)ᵀ * Pᵀ)) * (Matrix.reindex e e Q_blk)ᵀ) * (P⁻¹)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP_inv, hPinvT, Matrix.mul_one, Matrix.mul_one, hre_orth]

private theorem quadraticChar_compl_gram {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {γ : F} (hγ : ¬ IsSquare γ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {G : Matrix (Fin k) (Fin n) F}
    {GD₀ : Matrix (Fin (n - k)) (Fin n) F} {δ_C : F} (hδC : δ_C ≠ 0)
    (hKD₀_unit : IsUnit (GD₀ * typeMatrix n γ ε * GD₀ᵀ)) (e : Fin k ⊕ Fin (n - k) ≃ Fin n)
    (hB : stackMat e G GD₀ * typeMatrix n γ ε * (stackMat e G GD₀)ᵀ = Matrix.reindex e e
      (Matrix.fromBlocks (typeDiagMatrix k δ_C) 0 0 (GD₀ * typeMatrix n γ ε * GD₀ᵀ))) :
    quadraticChar F (GD₀ * typeMatrix n γ ε * GD₀ᵀ).det = quadraticChar F
      (typeDiagMatrix (n - k) (typeSignScalar γ (ε * quadraticChar F δ_C))).det := by
  let KD₀ := GD₀ * typeMatrix n γ ε * GD₀ᵀ; let sC : ℤ := quadraticChar F δ_C
  have hsC_dich := quadraticChar_dichotomy hδC
  have hs_eps : ε * sC = 1 ∨ ε * sC = -1 := by
    rcases hε with rfl | rfl <;> rcases hsC_dich with h | h <;> simp [sC, h]
  have hgd : (stackMat e G GD₀ * typeMatrix n γ ε * (stackMat e G GD₀)ᵀ).det ≠ 0 := by
    rw [hB, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, det_typeDiagMatrix,
      ite_eq_right (by omega : k ≠ 0)]
    exact mul_ne_zero hδC ((Matrix.isUnit_iff_isUnit_det KD₀).mp hKD₀_unit).ne_zero
  have hdet := congrArg (fun X => quadraticChar F X.det) hB
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁, det_typeDiagMatrix, ite_eq_right (by omega : k ≠ 0),
    map_mul (quadraticChar F), map_mul (quadraticChar F), map_mul (quadraticChar F)] at hdet
  have hsq := quadraticChar_sq_one (isUnit_left_of_gram_unit hgd).ne_zero
  have hMchi : quadraticChar F (typeMatrix n γ ε).det = ε := by
    rw [det_typeMatrix, ite_eq_right (by omega : n ≠ 0), quadraticChar_typeSignScalar hγ hε]
  have hsC2 : sC ^ 2 = 1 := by rcases hsC_dich with h | h <;> simp [sC, h]
  rw [det_typeDiagMatrix, ite_eq_right (by omega : n - k ≠ 0),
    quadraticChar_typeSignScalar hγ hs_eps]
  linear_combination -sC * hdet + sC * (quadraticChar F (typeMatrix n γ ε).det) * hsq +
    sC * hMchi - quadraticChar F KD₀.det * hsC2

private theorem card_stratum_mul_stabilizer_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {γ : F} (hγ : ¬ IsSquare γ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {G : Matrix (Fin k) (Fin n) F} {δ_C : F} (hδC : δ_C ≠ 0)
    (hgramC : G * typeMatrix n γ ε * Gᵀ = typeDiagMatrix k δ_C) :
    typeLCDStratumCount F n k γ ε (quadraticChar F δ_C) *
        Nat.card (TypeOrthGroup F k δ_C) *
        Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ (ε * quadraticChar F δ_C))) =
      Nat.card (TypeOrthGroup F n (typeSignScalar γ ε)) := by
  have hγ0 : γ ≠ 0 := ne_zero_of_not_isSquare hγ; let M := typeMatrix n γ ε
  let τ := typeSignScalar γ ε; have hτ := typeSignScalar_ne_zero hγ0 hε
  have hM_eq : M = typeDiagMatrix n τ := typeMatrix_def n γ ε
  have hM_symm := transpose_typeMatrix n γ ε
  have hM_unit : IsUnit M := hM_eq.symm ▸ isUnit_typeDiagMatrix n hτ
  obtain ⟨hliC, hdimC, hLCDC⟩ := linearIndependent_and_isMLCD_of_isUnit_gram
    (by rw [hgramC]; exact isUnit_typeDiagMatrix k hδC)
  have hGC := Matrix.isGeneratorMatrix_generatedBy G; let C := G.generatedBy
  have hdiscC : innerDiscSign M C = quadraticChar F δ_C := by
    rw [innerDiscSign_eq_of_isGeneratorMatrix M hGC hliC, hgramC, det_typeDiagMatrix,
      ite_eq_right (by omega : k ≠ 0)]
  let Cperp := mDual M C
  have hdimD : Module.finrank F Cperp = n - k := by
    rw [show Cperp = mDual M C from rfl, finrank_mDual hM_unit, hdimC]
  let bD₀ := Module.finBasisOfFinrankEq F Cperp hdimD
  let GD₀ : Matrix (Fin (n - k)) (Fin n) F := Matrix.of fun i => (bD₀ i : Fin n → F)
  have hGD₀ := LinearCode.isGeneratorMatrix_of_basis bD₀
  have hliD₀ := LinearCode.linearIndependent_row_of_basis bD₀; let KD₀ := GD₀ * M * GD₀ᵀ
  have hKD₀_unit : IsUnit KD₀ :=
    (isMLCD_iff_isUnit_gram hGD₀ hliD₀ M).mp ((isMLCD_mDual_iff hM_symm hM_unit C).mpr hLCDC)
  let sC : ℤ := quadraticChar F δ_C
  have hs_eps : ε * sC = 1 ∨ ε * sC = -1 := by
    rcases hε with rfl | rfl <;> rcases quadraticChar_dichotomy hδC with h | h <;> simp [sC, h]
  let δ' : F := typeSignScalar γ (ε * sC); have hδ' := typeSignScalar_ne_zero hγ0 hs_eps
  let ekn : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have hG_orth_D : G * M * GD₀ᵀ = 0 := by
    ext i r; have hdot : (G i ᵥ* M) ⬝ᵥ (bD₀ r : Fin n → F) = 0 := by
      rw [← Matrix.dotProduct_mulVec]; exact mem_mDual_iff.mp (bD₀ r).2
        (G i) (row_mem_of_isGeneratorMatrix hGC i)
    simpa [GD₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct] using hdot
  have hB₀'_gram : stackMat ekn G GD₀ * M * (stackMat ekn G GD₀)ᵀ =
      Matrix.reindex ekn ekn (Matrix.fromBlocks (typeDiagMatrix k δ_C) 0 0 KD₀) := by
    dsimp only [KD₀]; rw [stackMat_gram ekn G GD₀ M hM_symm hG_orth_D, hgramC]
  obtain ⟨R_D, hRD_unit, hRD_eq⟩ := (isCongruent_def _ _).mp
    ((isCongruent_iff_quadraticChar_det_eq hF
      (by simp [KD₀, M, Matrix.transpose_mul, Matrix.mul_assoc]) hKD₀_unit
      (transpose_typeDiagMatrix (n - k) δ') (isUnit_typeDiagMatrix (n - k) hδ')).mpr
      (quadraticChar_compl_gram hk1 hkn hγ hε hδC hKD₀_unit ekn hB₀'_gram))
  let GD := R_D * GD₀
  have hgramD : GD * M * GDᵀ = typeDiagMatrix (n - k) δ' := by
    simpa [GD, KD₀, Matrix.transpose_mul, Matrix.mul_assoc] using hRD_eq
  have hGD : Cperp.IsGeneratorMatrix GD := isGeneratorMatrix_mul_left hGD₀ hRD_unit
  let P := stackMat ekn G GD
  let M_blk := Matrix.fromBlocks (typeDiagMatrix k δ_C) 0 0 (typeDiagMatrix (n - k) δ')
  have hP_gram : P * M * Pᵀ = Matrix.reindex ekn ekn M_blk := by dsimp only [P, M_blk]; rw [
    stackMat_gram ekn G GD M hM_symm (by rw [show GDᵀ = GD₀ᵀ * R_Dᵀ from Matrix.transpose_mul _ _,
      ← Matrix.mul_assoc, hG_orth_D, Matrix.zero_mul]), hgramC, hgramD]
  have hPdet : IsUnit P.det := isUnit_left_of_gram_unit <| by
    rw [hP_gram, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, det_typeDiagMatrix,
      det_typeDiagMatrix, ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : n - k ≠ 0)]
    exact mul_ne_zero hδC hδ'
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hP_invT : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hPinv, Matrix.transpose_one]
  let Stratum := {D : LinearCode F (Fin n) //
    Module.finrank F D = k ∧ IsMLCD M D ∧ innerDiscSign M D = sC}
  let orbit : TypeOrthGroup F n τ → Stratum := fun Q =>
    have hpres := hM_eq ▸ map_typeOrthGroup_preserves Q C
    ⟨C.map Q.1.vecMulLinear, hpres.1.trans hdimC, hpres.2.1.mpr hLCDC, hpres.2.2.trans hdiscC⟩
  let Stab := {Q : TypeOrthGroup F n τ // C.map Q.1.vecMulLinear = C}
  have hQ_pres_Cperp : ∀ Q : TypeOrthGroup F n τ, C.map Q.1.vecMulLinear = C →
      Cperp.map Q.1.vecMulLinear = Cperp := fun Q hQC => by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective Q.1.vecMulLinear
      (vecMulLinear_injective_of_isUnit Q.2.isUnit) Cperp).finrank_eq.symm
    rintro _ ⟨y, hy, rfl⟩; rw [mem_mDual_iff]; intro x hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp (hQC.symm ▸ hx : x ∈ C.map Q.1.vecMulLinear)
    change (w ᵥ* Q.1) ⬝ᵥ (M *ᵥ (y ᵥ* Q.1)) = 0
    rw [hM_eq, Q.2.bilin_vecMul w y, ← hM_eq]; exact mem_mDual_iff.mp hy w hw
  have hconj_eq : ∀ Q R : Matrix (Fin n) (Fin n) F, P * Q = R * P ↔ Q = P⁻¹ * R * P := fun Q R =>
    ⟨fun h => by simpa only [← Matrix.mul_assoc, hPinv, Matrix.one_mul] using congrArg (P⁻¹ * ·) h,
     fun h => by rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_inv, Matrix.one_mul]⟩
  have hconj_back : ∀ Q R : Matrix (Fin n) (Fin n) F, Q = P⁻¹ * R * P → P * Q * P⁻¹ = R :=
    fun Q R h => by rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_inv, Matrix.one_mul,
      Matrix.mul_assoc, hP_inv, Matrix.mul_one]
  let toStab : TypeOrthGroup F k δ_C × TypeOrthGroup F (n - k) δ' → Stab := fun ⟨A, Dmat⟩ =>
    let Q := P⁻¹ * Matrix.reindex ekn ekn (Matrix.fromBlocks A.1 0 0 Dmat.1) * P
    have ⟨hQ_unit, hQ_orth⟩ := conj_orth_fromBlocks ekn hPdet hP_gram A Dmat
    ⟨⟨Q, (isTypeOrthogonal_def τ Q).mpr ⟨hQ_unit, hM_eq ▸ hQ_orth⟩⟩,
      Submodule.eq_of_le_of_finrank_eq
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hx : x ∈ G.generatedBy)
        refine Matrix.mem_generatedBy_iff.mpr ⟨c ᵥ* A.1, ?_⟩
        change (c ᵥ* A.1) ᵥ* G = (c ᵥ* G) ᵥ* Q
        rw [Matrix.vecMul_vecMul c G Q, Matrix.vecMul_vecMul c A.1 G]; congr 1; ext i l
        exact congrFun (((reindex_fromBlocks_mul_stack ekn A.1 Dmat.1 G GD).1 i).symm.trans <|
          (congrArg (fun X => X (ekn (Sum.inl i))) ((hconj_eq Q _).mpr rfl).symm).trans
            ((stackMat_mul_row ekn G GD Q).1 i)) l)
      (Submodule.equivMapOfInjective Q.vecMulLinear
        (vecMulLinear_injective_of_isUnit hQ_unit) C).finrank_eq.symm⟩
  have htoStab_bij : Function.Bijective toStab := by
    refine ⟨fun ⟨A₁, D₁⟩ ⟨A₂, D₂⟩ heq => ?_, fun ⟨Q, hQC⟩ => ?_⟩
    · have hmid : Matrix.reindex ekn ekn (Matrix.fromBlocks A₁.1 0 0 D₁.1) =
          Matrix.reindex ekn ekn (Matrix.fromBlocks A₂.1 0 0 D₂.1) := by
        rw [← hconj_back (P⁻¹ * Matrix.reindex ekn ekn (Matrix.fromBlocks A₁.1 0 0 D₁.1) * P) _ rfl,
          ← hconj_back (P⁻¹ * Matrix.reindex ekn ekn (Matrix.fromBlocks A₂.1 0 0 D₂.1) * P) _ rfl]
        exact congrArg (fun X => P * X * P⁻¹) (congrArg (fun x : Stab => x.1.1) heq)
      have hblk := (Matrix.reindex ekn ekn).injective hmid
      exact Prod.ext
        (Subtype.ext (by ext i j; simpa using congrFun (congrFun hblk (Sum.inl i)) (Sum.inl j)))
        (Subtype.ext (by ext i j; simpa using congrFun (congrFun hblk (Sum.inr i)) (Sum.inr j)))
    · choose a ha using fun i : Fin k => (Matrix.mem_generatedBy_iff.mp (show G i ᵥ* Q.1 ∈ C by
          rw [← hQC]; exact Submodule.mem_map_of_mem (row_mem_of_isGeneratorMatrix hGC i)))
      have ha' : ∀ i : Fin k, (P * Q.1) (ekn (Sum.inl i)) = a i ᵥ* G := fun i =>
        ((stackMat_mul_row ekn G GD Q.1).1 i).trans (ha i).symm
      have hb_mem : ∀ i : Fin (n - k), GD i ᵥ* Q.1 ∈ GD.generatedBy := fun i => by
        rw [(LinearCode.isGeneratorMatrix_def Cperp GD).mp hGD, ← hQ_pres_Cperp Q hQC]
        exact Submodule.mem_map_of_mem (row_mem_of_isGeneratorMatrix hGD i)
      choose b hb using fun i : Fin (n - k) => Matrix.mem_generatedBy_iff.mp (hb_mem i)
      have hb' : ∀ i : Fin (n - k), (P * Q.1) (ekn (Sum.inr i)) = b i ᵥ* GD := fun i =>
        ((stackMat_mul_row ekn G GD Q.1).2 i).trans (hb i).symm
      let A := Matrix.of a; let Dmat := Matrix.of b; let Q_blk := Matrix.fromBlocks A 0 0 Dmat
      have hPQ_blk : P * Q.1 = Matrix.reindex ekn ekn Q_blk * P := by
        ext r l; obtain ⟨i | i, rfl⟩ := ekn.surjective r
        · exact (congrFun (ha' i) l).trans
            (congrFun ((reindex_fromBlocks_mul_stack ekn A Dmat G GD).1 i) l).symm
        · exact (congrFun (hb' i) l).trans
            (congrFun ((reindex_fromBlocks_mul_stack ekn A Dmat G GD).2 i) l).symm
      have hQ_eq := (hconj_eq Q.1 _).mp hPQ_blk
      have hre_conj := hconj_back Q.1 (Matrix.reindex ekn ekn Q_blk) hQ_eq
      have hQ_blk_orth : Q_blk * M_blk * Q_blkᵀ = M_blk := by
        have hQ'_gram : (P * Q.1 * P⁻¹) * (P * M * Pᵀ) * (P * Q.1 * P⁻¹)ᵀ = P * M * Pᵀ := by calc
          _ = P * (Q.1 * ((P⁻¹ * P) * M * (Pᵀ * (P⁻¹)ᵀ)) * Q.1ᵀ) * Pᵀ := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = P * (Q.1 * M * Q.1ᵀ) * Pᵀ := by rw [hPinv, hP_invT, Matrix.one_mul, Matrix.mul_one]
          _ = P * M * Pᵀ := by rw [hM_eq, Q.2.eq]
        rw [hre_conj, hP_gram, Matrix.transpose_reindex, reindex_mul_reindex_self,
          reindex_mul_reindex_self] at hQ'_gram
        exact (Matrix.reindex ekn ekn).injective hQ'_gram
      have hdet_blk : A.det * Dmat.det ≠ 0 := by
        rw [← Matrix.det_fromBlocks_zero₂₁ A _ Dmat, ← Matrix.det_reindex_self ekn Q_blk,
          ← hre_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        exact mul_ne_zero (mul_ne_zero hPdet.ne_zero
          ((Matrix.isUnit_iff_isUnit_det Q.1).mp Q.2.isUnit).ne_zero) (inv_ne_zero hPdet.ne_zero)
      rw [show Q_blkᵀ = Matrix.fromBlocks Aᵀ 0 0 Dmatᵀ by simp [Q_blk, Matrix.fromBlocks_transpose],
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hQ_blk_orth
      have hA_orth : IsTypeOrthogonal δ_C A :=
        (isTypeOrthogonal_def δ_C A).mpr
          ⟨(Matrix.isUnit_iff_isUnit_det A).mpr
              (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_blk)),
            by ext i j; simpa [M_blk] using congrFun (congrFun hQ_blk_orth (Sum.inl i)) (Sum.inl j)⟩
      have hD_orth : IsTypeOrthogonal δ' Dmat :=
        (isTypeOrthogonal_def δ' Dmat).mpr
          ⟨(Matrix.isUnit_iff_isUnit_det Dmat).mpr
              (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_blk)),
            by ext i j; simpa [M_blk] using congrFun (congrFun hQ_blk_orth (Sum.inr i)) (Sum.inr j)⟩
      exact ⟨(⟨A, hA_orth⟩, ⟨Dmat, hD_orth⟩), Subtype.ext (Subtype.ext hQ_eq.symm)⟩
  have hmap_mul : ∀ (M₁ M₂ : Matrix (Fin n) (Fin n) F) (L : LinearCode F (Fin n)),
      L.map (M₁ * M₂).vecMulLinear = (L.map M₁.vecMulLinear).map M₂.vecMulLinear := fun M₁ M₂ L =>
    by rw [show (M₁ * M₂).vecMulLinear = M₂.vecMulLinear.comp M₁.vecMulLinear from
      LinearMap.ext fun v => (Matrix.vecMul_vecMul v M₁ M₂).symm, Submodule.map_comp]
  have hfib : ∀ y : Stratum, Nat.card {Q : TypeOrthGroup F n τ // orbit Q = y} =
      Nat.card (TypeOrthGroup F k δ_C × TypeOrthGroup F (n - k) δ') := fun y => by
    obtain ⟨Q_y, hQ_y⟩ := exists_typeOrthGroup_map_eq hF hγ hε hdimC y.2.1 hLCDC y.2.2.1
      (hdiscC.trans y.2.2.2.symm)
    have hcoset : Stab ≃ {Q' : TypeOrthGroup F n τ // orbit Q' = y} :=
      { toFun := fun ⟨Q, hQC⟩ => ⟨typeOrthMul Q Q_y, Subtype.ext (by
          dsimp only [orbit]; rw [coe_typeOrthMul, hmap_mul, hQC, hQ_y])⟩,
        invFun := fun ⟨Q', hQ'⟩ => ⟨typeOrthMul Q' (typeOrthInv Q_y), by
          have hQ'_eq : C.map Q'.1.vecMulLinear = y.1 := congrArg Subtype.val hQ'
          change C.map (typeOrthMul Q' (typeOrthInv Q_y)).1.vecMulLinear = C
          rw [coe_typeOrthMul, hmap_mul, hQ'_eq, ← hQ_y, ← hmap_mul, typeOrth_mul_inv]
          change C.map (1 : Matrix (Fin n) (Fin n) F).vecMulLinear = C
          rw [show (1 : Matrix (Fin n) (Fin n) F).vecMulLinear = LinearMap.id from
            LinearMap.ext fun v => Matrix.vecMul_one v, Submodule.map_id]⟩,
        left_inv := fun ⟨Q, _⟩ => Subtype.ext (typeOrthMul_cancel_right Q Q_y),
        right_inv := fun ⟨Q', _⟩ => Subtype.ext (typeOrthInv_cancel_right Q' Q_y) }
    rw [← Nat.card_congr hcoset, Nat.card_congr (Equiv.ofBijective toStab htoStab_bij).symm]
  have htotal := natCard_eq_mul_of_fiber_const orbit
    (Nat.card (TypeOrthGroup F k δ_C × TypeOrthGroup F (n - k) δ')) hfib
  rw [Nat.card_prod] at htotal; rw [typeLCDStratumCount_def]
  exact (Nat.mul_assoc _ _ _).trans htotal.symm

/-- Orbit-stabilizer product equation for the positive inner-discriminant stratum `s = 1`:
`|LCD^ε_+[n, k]_q| * |O_k^1| * |O_{n-k}^{τ_ε}| = |O_n^{τ_ε}|`. -/
theorem typeLCDStratumCount_pos_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {γ : F} (hγ : ¬ IsSquare γ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    typeLCDStratumCount F n k γ ε 1 * Nat.card (TypeOrthGroup F k 1) *
        Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ ε)) =
      Nat.card (TypeOrthGroup F n (typeSignScalar γ ε)) := by
  have hgram : refGenPos F n k * typeMatrix n γ ε * (refGenPos F n k)ᵀ = typeDiagMatrix k 1 := by
    rw [(isMLCD_and_gram_refCodePos hkn γ ε).1]; ext; simp [typeDiagMatrix_apply, Matrix.one_apply]
  simpa [map_one] using card_stratum_mul_stabilizer_eq hF hk1 hkn hγ hε (one_ne_zero : (1 : F) ≠ 0)
    hgram

/-- Orbit-stabilizer product equation for the negative inner-discriminant stratum `s = -1`:
`|LCD^ε_-[n, k]_q| * |O_k^γ| * |O_{n-k}^{τ_{-ε}}| = |O_n^{τ_ε}|`. -/
theorem typeLCDStratumCount_neg_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {γ : F} (hγ : ¬ IsSquare γ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    typeLCDStratumCount F n k γ ε (-1) * Nat.card (TypeOrthGroup F k γ) *
        Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ (-ε))) =
      Nat.card (TypeOrthGroup F n (typeSignScalar γ ε)) := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq γ; have hγ0 : γ ≠ 0 := ne_zero_of_not_isSquare hγ
  simpa [quadraticChar_neg_one_iff_not_isSquare.mpr hγ, mul_neg_one] using
    card_stratum_mul_stabilizer_eq hF hk1 hkn hγ hε hγ0
      (isMLCD_and_gram_refCodeNeg hk1 hkn hγ0 hab hε).1

private theorem prod_pow_two_mul_sub_one_eq_qBinom_mul (q : ℤ) {N K : ℕ} (hKN : K ≤ N) :
    (∏ i ∈ Finset.Icc 1 N, (q ^ (2 * i) - 1)) =
      qBinom (q ^ 2) N K * (∏ i ∈ Finset.Icc 1 K, (q ^ (2 * i) - 1)) *
        (∏ i ∈ Finset.Icc 1 (N - K), (q ^ (2 * i) - 1)) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hstep := qBinom_mul_pow_sub_one_ring (q ^ 2) N k; rw [← pow_mul, ← pow_mul] at hstep
    rw [ih (by omega), prod_Icc_one_succ (fun i => q ^ (2 * i) - 1) k,
      show N - k = N - (k + 1) + 1 by omega,
      prod_Icc_one_succ (fun i => q ^ (2 * i) - 1) (N - (k + 1)),
      show 2 * (N - (k + 1) + 1) = 2 * (N - k) by omega]
    linear_combination -((∏ i ∈ Finset.Icc 1 k, (q ^ (2 * i) - 1)) *
      (∏ i ∈ Finset.Icc 1 (N - (k + 1)), (q ^ (2 * i) - 1)) * hstep)

private theorem typeOrthGroup_even_sum_prod {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (r : ℕ) {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ((Fintype.card F : ℤ) ^ r - quadraticChar F ((-1) ^ r * typeSignScalar γ ε)) +
        ((Fintype.card F : ℤ) ^ r - quadraticChar F ((-1) ^ r * typeSignScalar γ (-ε))) =
        2 * (Fintype.card F : ℤ) ^ r ∧
      ((Fintype.card F : ℤ) ^ r - quadraticChar F ((-1) ^ r * typeSignScalar γ ε)) *
        ((Fintype.card F : ℤ) ^ r - quadraticChar F ((-1) ^ r * typeSignScalar γ (-ε))) =
        (Fintype.card F : ℤ) ^ (2 * r) - 1 := by
  have hneg : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have hc1 : quadraticChar F ((-1) ^ r * typeSignScalar γ ε) = quadraticChar F ((-1) ^ r) * ε := by
    rw [map_mul, quadraticChar_typeSignScalar hγ hε]
  have hc2 : quadraticChar F ((-1) ^ r * typeSignScalar γ (-ε)) =
      -(quadraticChar F ((-1) ^ r) * ε) := by
    rw [map_mul, quadraticChar_typeSignScalar hγ hneg]; ring
  have hsq : (quadraticChar F ((-1) ^ r) * ε) ^ 2 = 1 := by
    have hs := quadraticChar_sq_one (pow_ne_zero r (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
    rcases hε with rfl | rfl <;> [simpa using hs; simpa [mul_neg_one] using hs]
  have hq : (Fintype.card F : ℤ) ^ r * (Fintype.card F : ℤ) ^ r =
      (Fintype.card F : ℤ) ^ (2 * r) := by rw [← pow_add]; congr 1; omega
  rw [hc1, hc2]; exact ⟨by ring, by linear_combination hq - hsq⟩

private theorem typeLCDCount_stratum_cancel {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {n k m : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hd : n - k = m)
    {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {rhs : ℤ}
    (h : (Nat.card (TypeOrthGroup F n (typeSignScalar γ ε)) : ℤ) *
        ((Nat.card (TypeOrthGroup F k γ) : ℤ) *
            (Nat.card (TypeOrthGroup F m (typeSignScalar γ (-ε))) : ℤ) +
          (Nat.card (TypeOrthGroup F k 1) : ℤ) *
            (Nat.card (TypeOrthGroup F m (typeSignScalar γ ε)) : ℤ)) =
      (Nat.card (TypeOrthGroup F k 1) : ℤ) * (Nat.card (TypeOrthGroup F k γ) : ℤ) *
        (Nat.card (TypeOrthGroup F m (typeSignScalar γ ε)) : ℤ) *
        (Nat.card (TypeOrthGroup F m (typeSignScalar γ (-ε))) : ℤ) * rhs) :
    (typeLCDCount F n k γ ε : ℤ) = rhs := by
  let := Classical.decEq F; cases nonempty_fintype F
  subst hd
  have hpart : (typeLCDCount F n k γ ε : ℤ) = (typeLCDStratumCount F n k γ ε 1 : ℤ) +
      (typeLCDStratumCount F n k γ ε (-1) : ℤ) := by
    exact_mod_cast typeLCDCount_eq_add_strata n k γ ε
  have hpos : (typeLCDStratumCount F n k γ ε 1 : ℤ) * (Nat.card (TypeOrthGroup F k 1) : ℤ) *
      (Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ ε)) : ℤ) =
      (Nat.card (TypeOrthGroup F n (typeSignScalar γ ε)) : ℤ) := by
    exact_mod_cast typeLCDStratumCount_pos_mul hF hk1 hkn hγ hε
  have hneg : (typeLCDStratumCount F n k γ ε (-1) : ℤ) * (Nat.card (TypeOrthGroup F k γ) : ℤ) *
      (Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ (-ε))) : ℤ) =
      (Nat.card (TypeOrthGroup F n (typeSignScalar γ ε)) : ℤ) := by
    exact_mod_cast typeLCDStratumCount_neg_mul hF hk1 hkn hγ hε
  have hnz : ∀ (m : ℕ) (δ : F), (Nat.card (TypeOrthGroup F m δ) : ℤ) ≠ 0 := fun m δ =>
    Nat.cast_ne_zero.mpr <| (@Nat.card_pos _ ⟨⟨1, isTypeOrthogonal_one m δ⟩⟩ _).ne'
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hnz k 1) (hnz k γ))
    (hnz (n - k) (typeSignScalar γ ε))) (hnz (n - k) (typeSignScalar γ (-ε)))) ?_
  rw [hpart, ← h]
  linear_combination (Nat.card (TypeOrthGroup F k γ) : ℤ) *
      (Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ (-ε))) : ℤ) * hpos +
    (Nat.card (TypeOrthGroup F k 1) : ℤ) *
      (Nat.card (TypeOrthGroup F (n - k) (typeSignScalar γ ε)) : ℤ) * hneg

private theorem typeLCD_mixed_odd_alg {Pn Pk Pd qb en ek ed es ep K1 K2 D1 D2 : ℤ}
    (hpow : ek * ed * es = en * ep)
    (hsum : K2 * D2 + K1 * D1 = 4 * ek * ed * Pk * Pd * (2 * ep))
    (hprod : K1 * K2 * D1 * D2 = 16 * ek ^ 2 * ed ^ 2 * Pk ^ 2 * Pd ^ 2 * (ep ^ 2 - 1))
    (hP : Pn = qb * Pk * (Pd * (ep ^ 2 - 1))) :
    (2 * en * Pn) * (K2 * D2 + K1 * D1) = K1 * K2 * D1 * D2 * (es * qb) := by
  rw [hsum, hprod, hP]
  calc _ = 16 * (en * ep) * ek * ed * Pk ^ 2 * Pd ^ 2 * qb * (ep ^ 2 - 1) := by ring
    _ = 16 * (ek * ed * es) * ek * ed * Pk ^ 2 * Pd ^ 2 * qb * (ep ^ 2 - 1) := by rw [hpow]
    _ = _ := by ring

private theorem typeLCD_even_even_alg {Pn Pk Pd qb en ek ed es X Y s t ε : ℤ}
    (hpow : ek * ed * es = en) (hs2 : s ^ 2 = 1) (ht2 : t ^ 2 = 1) (he2 : ε ^ 2 = 1)
    (hP : Pn * (X ^ 2 * Y ^ 2 - 1) = qb * (Pk * (X ^ 2 - 1)) * (Pd * (Y ^ 2 - 1))) :
    (2 * en * (X * Y - ε * s * t) * Pn) *
        ((2 * ek * (X + s) * Pk) * (2 * ed * (Y + ε * t) * Pd) +
          (2 * ek * (X - s) * Pk) * (2 * ed * (Y - ε * t) * Pd)) =
      (2 * ek * (X - s) * Pk) * (2 * ek * (X + s) * Pk) *
        (2 * ed * (Y - ε * t) * Pd) * (2 * ed * (Y + ε * t) * Pd) * (es * qb) := by
  have hXd : (X - s) * (X + s) = X ^ 2 - 1 := by linear_combination -hs2
  have hYd : (Y - ε * t) * (Y + ε * t) = Y ^ 2 - 1 := by
    have : (ε * t) ^ 2 = 1 := by rw [mul_pow, he2, ht2, one_mul]
    linear_combination -this
  have hquad : (X * Y - ε * s * t) * ((X + s) * (Y + ε * t) + (X - s) * (Y - ε * t)) =
      2 * (X ^ 2 * Y ^ 2 - 1) := by
    have : (ε * s * t) ^ 2 = 1 := by rw [mul_pow, mul_pow, he2, hs2, ht2]; norm_num
    linear_combination -2 * this
  calc _ = 8 * en * ek * ed * Pn * Pk * Pd *
          ((X * Y - ε * s * t) * ((X + s) * (Y + ε * t) + (X - s) * (Y - ε * t))) := by ring
    _ = 16 * en * ek * ed * (Pn * (X ^ 2 * Y ^ 2 - 1)) * Pk * Pd := by rw [hquad]; ring
    _ = _ := by rw [hP, ← hpow, ← hXd, ← hYd]; ring

private theorem typeLCD_mixed_odd_cancel {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N a r t e1 e2 s_e : ℕ} (hle : a ≤ N) (hsub : N - a = r + 1) (heq : t = r)
    {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hpow : e1 + e2 + s_e = N ^ 2 + (r + 1)) :
    let q : ℤ := Fintype.card F; let Pn := ∏ i ∈ Finset.Icc 1 N, (q ^ (2 * i) - 1)
    let Pa := ∏ i ∈ Finset.Icc 1 a, (q ^ (2 * i) - 1)
    let Pt := ∏ i ∈ Finset.Icc 1 t, (q ^ (2 * i) - 1)
    let A := q ^ (r + 1) - quadraticChar F ((-1) ^ (r + 1) * typeSignScalar γ ε)
    let B := q ^ (r + 1) - quadraticChar F ((-1) ^ (r + 1) * typeSignScalar γ (-ε))
    (2 * q ^ (N ^ 2) * Pn) * ((2 * q ^ e1 * Pa) * (2 * q ^ e2 * B * Pt) +
        (2 * q ^ e1 * Pa) * (2 * q ^ e2 * A * Pt)) =
      (2 * q ^ e1 * Pa) * (2 * q ^ e1 * Pa) * (2 * q ^ e2 * A * Pt) * (2 * q ^ e2 * B * Pt) *
        (q ^ s_e * qBinom (q ^ 2) N a) := by
  intro q Pn Pa Pt A B; subst heq
  obtain ⟨hsp_add, hsp_mul⟩ := typeOrthGroup_even_sum_prod (t + 1) hγ hε
  have hP := prod_pow_two_mul_sub_one_eq_qBinom_mul q hle
  rw [hsub, prod_Icc_one_succ (fun i => q ^ (2 * i) - 1) t] at hP
  rw [show q ^ (2 * (t + 1)) = (q ^ (t + 1)) ^ 2 by rw [← pow_mul, mul_comm]] at hP hsp_mul
  have hpow' : q ^ e1 * q ^ e2 * q ^ s_e = q ^ (N ^ 2) * q ^ (t + 1) := by
    rw [← pow_add, ← pow_add, ← pow_add, hpow]
  refine typeLCD_mixed_odd_alg (Pk := Pa) (Pd := Pt) (ep := q ^ (t + 1)) hpow' ?_ ?_ hP
  · linear_combination 4 * q ^ e1 * q ^ e2 * Pa * Pt * hsp_add
  · linear_combination 16 * (q ^ e1) ^ 2 * (q ^ e2) ^ 2 * Pa ^ 2 * Pt ^ 2 * hsp_mul

private theorem typeLCDCount_eq_raw {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (typeLCDCount F n k γ ε : ℤ) =
      if Odd k then if Even n then (Fintype.card F : ℤ) ^ ((k * (n - k) - 1) / 2) *
          ((Fintype.card F : ℤ) ^ (n / 2) - ε * quadraticChar F ((-1) ^ (n / 2))) *
          qBinom ((Fintype.card F : ℤ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
        else (Fintype.card F : ℤ) ^ (((k + 1) * (n - k)) / 2) *
          qBinom ((Fintype.card F : ℤ) ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else if Even n then (Fintype.card F : ℤ) ^ ((k * (n - k)) / 2) *
          qBinom ((Fintype.card F : ℤ) ^ 2) (n / 2) (k / 2)
        else (Fintype.card F : ℤ) ^ ((k * (n - k + 1)) / 2) *
          qBinom ((Fintype.card F : ℤ) ^ 2) ((n - 1) / 2) (k / 2) := by
  let q : ℤ := Fintype.card F; have hγ0 := ne_zero_of_not_isSquare hγ
  have hneg_eps : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have hτ := typeSignScalar_ne_zero hγ0 hε; have hτ' := typeSignScalar_ne_zero hγ0 hneg_eps
  by_cases hk : Odd k <;> by_cases hn : Even n
  · obtain ⟨b, rfl⟩ := hk; obtain ⟨a, ha⟩ := even_iff_two_dvd.mp hn; subst ha
    obtain ⟨c, rfl⟩ : ∃ c, a = b + 1 + c := ⟨a - b - 1, by omega⟩
    have hd : 2 * (b + 1 + c) - (2 * b + 1) = 2 * c + 1 := by omega
    have hk_div : ((2 * b + 1) * (2 * (b + 1 + c) - (2 * b + 1)) - 1) / 2 = 2 * b * c + b + c := by
      rw [hd, show (2 * b + 1) * (2 * c + 1) - 1 = 2 * (2 * b * c + b + c) by ring_nf; omega,
        Nat.mul_div_right _ (by decide)]
    simp only [show Odd (2 * b + 1) from ⟨b, rfl⟩, hn, ↓reduceIte, hk_div,
      show 2 * (b + 1 + c) / 2 = b + 1 + c by omega, show (2 * b + 1 - 1) / 2 = b by omega,
      show b + 1 + c - 1 = b + c by omega]
    refine typeLCDCount_stratum_cancel hF hk1 hkn hd hγ hε ?_
    have hP := prod_pow_two_mul_sub_one_eq_qBinom_mul q (show b ≤ b + c by omega)
    rw [show b + c - b = c by omega] at hP
    have hpow : q ^ (b ^ 2) * q ^ (c ^ 2) * q ^ (2 * b * c + b + c) =
        q ^ ((b + 1 + c) * (b + c)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    rw [natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ b + 1 + c) hτ,
      natCard_typeOrthGroup_two_mul_add_one hF b (one_ne_zero : (1 : F) ≠ 0),
      natCard_typeOrthGroup_two_mul_add_one hF b hγ0, natCard_typeOrthGroup_two_mul_add_one hF c hτ,
      natCard_typeOrthGroup_two_mul_add_one hF c hτ', show b + 1 + c - 1 = b + c by omega,
      show quadraticChar F ((-1) ^ (b + 1 + c) * typeSignScalar γ ε) =
        ε * quadraticChar F ((-1) ^ (b + 1 + c)) by
        rw [map_mul, quadraticChar_typeSignScalar hγ hε, mul_comm]]
    set A := q ^ (b + 1 + c) - ε * quadraticChar F ((-1 : F) ^ (b + 1 + c))
    set Pn := ∏ i ∈ Finset.Icc 1 (b + c), (q ^ (2 * i) - 1)
    set Pk := ∏ i ∈ Finset.Icc 1 b, (q ^ (2 * i) - 1)
    set Pc := ∏ i ∈ Finset.Icc 1 c, (q ^ (2 * i) - 1)
    linear_combination 16 * q ^ (b ^ 2) * q ^ (c ^ 2) * Pk * Pc * A * Pn * hpow +
      16 * q ^ (b ^ 2) * q ^ (b ^ 2) * q ^ (c ^ 2) * q ^ (c ^ 2) * q ^ (2 * b * c + b + c) *
        Pk * Pc * A * hP
  · obtain ⟨b, rfl⟩ := hk; obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hn
    obtain ⟨c, rfl⟩ : ∃ c, a = b + 1 + c := ⟨a - b - 1, by omega⟩
    have hd : 2 * (b + 1 + c) + 1 - (2 * b + 1) = 2 * (c + 1) := by omega
    have hk_div : ((2 * b + 1 + 1) * (2 * (b + 1 + c) + 1 - (2 * b + 1))) / 2 =
        2 * (b + 1) * (c + 1) := by rw [hd, show (2 * b + 1 + 1) * (2 * (c + 1)) =
      2 * (2 * (b + 1) * (c + 1)) by ring, Nat.mul_div_right _ (by decide)]
    simp only [show Odd (2 * b + 1) from ⟨b, rfl⟩, hn, ↓reduceIte, hk_div,
      show (2 * b + 1 - 1) / 2 = b by omega,
      show (2 * (b + 1 + c) + 1 - 1) / 2 = b + 1 + c by omega]
    refine typeLCDCount_stratum_cancel hF hk1 hkn hd hγ hε ?_
    rw [natCard_typeOrthGroup_two_mul_add_one hF (b + 1 + c) hτ,
      natCard_typeOrthGroup_two_mul_add_one hF b (one_ne_zero : (1 : F) ≠ 0),
      natCard_typeOrthGroup_two_mul_add_one hF b hγ0,
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ c + 1) hτ,
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ c + 1) hτ', show c + 1 - 1 = c by omega]
    exact typeLCD_mixed_odd_cancel (by omega) (by omega) rfl hγ hε (by ring)
  · obtain ⟨b, hb⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk); subst hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨a, ha⟩ := even_iff_two_dvd.mp hn; subst ha
    obtain ⟨c, rfl⟩ : ∃ c, a = (b' + 1) + (c + 1) := ⟨a - (b' + 1) - 1, by omega⟩
    have hd : 2 * (b' + 1 + (c + 1)) - 2 * (b' + 1) = 2 * (c + 1) := by omega
    have hk_div : (2 * (b' + 1) * (2 * (b' + 1 + (c + 1)) - 2 * (b' + 1))) / 2 =
        2 * (b' + 1) * (c + 1) := by rw [hd, show 2 * (b' + 1) * (2 * (c + 1)) =
      2 * (2 * (b' + 1) * (c + 1)) by ring, Nat.mul_div_right _ (by decide)]
    simp only [hk, hn, ↓reduceIte, show 2 * (b' + 1 + (c + 1)) / 2 = b' + 1 + (c + 1) by omega,
      show 2 * (b' + 1) / 2 = b' + 1 by omega, hk_div]
    refine typeLCDCount_stratum_cancel hF hk1 hkn hd hγ hε ?_
    rw [natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ b' + 1 + (c + 1)) hτ,
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ b' + 1) (one_ne_zero : (1 : F) ≠ 0),
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ b' + 1) hγ0,
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ c + 1) hτ,
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ c + 1) hτ',
      show b' + 1 + (c + 1) - 1 = b' + c + 1 by omega, show b' + 1 - 1 = b' by omega,
      show c + 1 - 1 = c by omega]
    set X := q ^ (b' + 1); set Y := q ^ (c + 1)
    set s : ℤ := quadraticChar F ((-1 : F) ^ (b' + 1))
    set t : ℤ := quadraticChar F ((-1 : F) ^ (c + 1))
    have hs2 : s ^ 2 = 1 := quadraticChar_sq_one (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have ht2 : t ^ 2 = 1 := quadraticChar_sq_one (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [show q ^ (b' + 1 + (c + 1)) - quadraticChar F ((-1) ^ (b' + 1 + (c + 1)) *
        typeSignScalar γ ε) = X * Y - ε * s * t by
        rw [show q ^ (b' + 1 + (c + 1)) = X * Y from pow_add q _ _, pow_add, mul_assoc,
          mul_comm ((-1 : F) ^ (c + 1)), mul_assoc, map_mul (quadraticChar F),
          map_mul (quadraticChar F), quadraticChar_typeSignScalar hγ hε]; simp only [s, t]; ring,
      show q ^ (b' + 1) - quadraticChar F ((-1) ^ (b' + 1) * 1) = X - s by simp [X, s],
      show q ^ (b' + 1) - quadraticChar F ((-1) ^ (b' + 1) * γ) = X + s by
        rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hγ]; change X - s * (-1) = _; ring,
      show q ^ (c + 1) - quadraticChar F ((-1) ^ (c + 1) * typeSignScalar γ ε) = Y - ε * t by
        rw [map_mul, quadraticChar_typeSignScalar hγ hε]; exact congrArg (Y - ·) (mul_comm t ε),
      show q ^ (c + 1) - quadraticChar F ((-1) ^ (c + 1) * typeSignScalar γ (-ε)) = Y + ε * t by
        rw [map_mul, quadraticChar_typeSignScalar hγ hneg_eps]; change Y - t * (-ε) = _; ring]
    let f : ℕ → ℤ := fun i => q ^ (2 * i) - 1
    have hP := prod_pow_two_mul_sub_one_eq_qBinom_mul q (show b' + 1 ≤ b' + 1 + (c + 1) by omega)
    rw [show b' + 1 + (c + 1) - (b' + 1) = c + 1 by omega,
      show b' + 1 + (c + 1) = (b' + c + 1) + 1 by omega] at hP
    change (∏ i ∈ Finset.Icc 1 (b' + c + 1 + 1), f i) = qBinom (q ^ 2) (b' + c + 1 + 1) (b' + 1) *
      (∏ i ∈ Finset.Icc 1 (b' + 1), f i) * (∏ i ∈ Finset.Icc 1 (c + 1), f i) at hP
    rw [prod_Icc_one_succ f (b' + c + 1), prod_Icc_one_succ f b', prod_Icc_one_succ f c] at hP
    have hXsq : X ^ 2 = q ^ (2 * (b' + 1)) := by rw [← pow_mul]; congr 1; omega
    have hYsq : Y ^ 2 = q ^ (2 * (c + 1)) := by rw [← pow_mul]; congr 1; omega
    have hXYsq : X ^ 2 * Y ^ 2 = q ^ (2 * (b' + 1 + (c + 1))) := by
      rw [hXsq, hYsq, ← pow_add]; congr 1; omega
    refine typeLCD_even_even_alg (by rw [← pow_add, ← pow_add]; congr 1; ring) hs2 ht2 he2 ?_
    dsimp only [f, q] at hP
    rw [show b' + c + 1 + 1 = b' + 1 + (c + 1) by omega, ← hXYsq, ← hXsq, ← hYsq] at hP; exact hP
  · obtain ⟨b, hb⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk); subst hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hn
    obtain ⟨c, rfl⟩ : ∃ c, a = (b' + 1) + c := ⟨a - (b' + 1), by omega⟩
    have hd : 2 * (b' + 1 + c) + 1 - 2 * (b' + 1) = 2 * c + 1 := by omega
    have hk_div : (2 * (b' + 1) * (2 * (b' + 1 + c) + 1 - 2 * (b' + 1) + 1)) / 2 =
        2 * (b' + 1) * (c + 1) := by rw [hd, show 2 * (b' + 1) * (2 * c + 1 + 1) =
      2 * (2 * (b' + 1) * (c + 1)) by ring, Nat.mul_div_right _ (by decide)]
    simp only [hk, hn, ↓reduceIte, show 2 * (b' + 1) / 2 = b' + 1 by omega,
      show (2 * (b' + 1 + c) + 1 - 1) / 2 = b' + 1 + c by omega, hk_div]
    refine typeLCDCount_stratum_cancel hF hk1 hkn hd hγ hε ?_
    rw [natCard_typeOrthGroup_two_mul_add_one hF (b' + 1 + c) hτ,
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ b' + 1) (one_ne_zero : (1 : F) ≠ 0),
      natCard_typeOrthGroup_two_mul hF (by omega : 1 ≤ b' + 1) hγ0,
      natCard_typeOrthGroup_two_mul_add_one hF c hτ,
      natCard_typeOrthGroup_two_mul_add_one hF c hτ', show b' + 1 - 1 = b' by omega]
    have hm := typeLCD_mixed_odd_cancel (F := F) (N := b' + 1 + c) (a := c) (r := b')
      (t := b') (e1 := c ^ 2) (e2 := (b' + 1) * b') (s_e := 2 * (b' + 1) * (c + 1))
      (by omega) (by omega) rfl hγ (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (by ring)
    rw [typeSignScalar_one, typeSignScalar_neg_one] at hm
    rw [← qBinom_symm (q ^ 2) (by omega : b' + 1 ≤ b' + 1 + c),
      show b' + 1 + c - (b' + 1) = c by omega]; linear_combination hm

/-- Closed-form mass formula for `lcdCount F n k` (`k ≤ n`) in odd characteristic
(Carlet et al., Corollary 32). -/
theorem lcdCount_odd_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hkn : k ≤ n) :
    (lcdCount F n k : ℤ) =
      if Odd k then
        if Even n then
          (Fintype.card F : ℤ) ^ ((k * (n - k) - 1) / 2) *
            ((Fintype.card F : ℤ) ^ (n / 2) - quadraticChar F ((-1) ^ (n / 2))) *
            qBinom ((Fintype.card F : ℤ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
        else
          (Fintype.card F : ℤ) ^ (((k + 1) * (n - k)) / 2) *
            qBinom ((Fintype.card F : ℤ) ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else
        if Even n then
          (Fintype.card F : ℤ) ^ ((k * (n - k)) / 2) *
            qBinom ((Fintype.card F : ℤ) ^ 2) (n / 2) (k / 2)
        else
          (Fintype.card F : ℤ) ^ ((k * (n - k + 1)) / 2) *
            qBinom ((Fintype.card F : ℤ) ^ 2) ((n - 1) / 2) (k / 2) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [lcdCount_zero, Nat.cast_one]; simp [show ¬ Odd 0 by decide]
  · rcases eq_or_lt_of_le hkn with rfl | hklt
    · rw [lcdCount_self, Nat.cast_one]; by_cases hk : Odd k <;> by_cases hn : Even k
      · exact absurd hk (Nat.not_odd_iff_even.mpr hn)
      · obtain ⟨b, rfl⟩ := hk; simp [show Odd (2 * b + 1) from ⟨b, rfl⟩, hn]
      · obtain ⟨b, hb⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hk); subst hb
        simp [hk, hn, show 2 * b / 2 = b by omega]
      · exact absurd (Nat.not_odd_iff_even.mp hk) hn
    · obtain ⟨γ, hγ⟩ := exists_nonsquare_unit hF
      have h := typeLCDCount_eq_raw hF (Nat.pos_of_ne_zero hk0) hklt hγ (Or.inl rfl)
      rw [typeLCDCount_pos_one] at h; simpa using h

/-- Closed-form mass formula for `typeLCDCount F n k γ ε` (`1 ≤ k < n`) over finite fields of odd
characteristic. -/
theorem typeLCDCount_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (typeLCDCount F n k γ ε : ℤ) =
      if Odd k ∧ Even n then
        (Fintype.card F : ℤ) ^ ((k * (n - k) - 1) / 2) *
          ((Fintype.card F : ℤ) ^ (n / 2) - ε * quadraticChar F ((-1) ^ (n / 2))) *
          qBinom ((Fintype.card F : ℤ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
      else
        (lcdCount F n k : ℤ) := by
  rw [typeLCDCount_eq_raw hF hk1 hkn hγ hε, lcdCount_odd_eq hF (Nat.le_of_lt hkn)]
  by_cases hk : Odd k <;> by_cases hn : Even n <;> simp [hk, hn]

/-- Closed-form mass formula for `typeLCDCount F n k γ ε` covering all `0 ≤ k ≤ n`
(`\label{thm:Lepsilon}` together with the boundary cases `k = 0` and `k = n`). -/
theorem typeLCDCount_eq_of_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {n k : ℕ} (hkn : k ≤ n)
    {γ : F} (hγ : ¬ IsSquare γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (typeLCDCount F n k γ ε : ℤ) =
      if Odd k ∧ Even n then
        (Fintype.card F : ℤ) ^ ((k * (n - k) - 1) / 2) *
          ((Fintype.card F : ℤ) ^ (n / 2) - ε * quadraticChar F ((-1) ^ (n / 2))) *
          qBinom ((Fintype.card F : ℤ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
      else
        (lcdCount F n k : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [typeLCDCount_zero, lcdCount_zero]
  · rcases eq_or_lt_of_le hkn with rfl | hklt
    · have hnot : ¬ (Odd k ∧ Even k) := fun ⟨ho, he⟩ => Nat.not_odd_iff_even.mpr he ho
      have hτ := typeSignScalar_ne_zero (ne_zero_of_not_isSquare hγ) hε
      simp [hnot, typeLCDCount_self k hτ, lcdCount_self]
    · exact typeLCDCount_eq hF (Nat.pos_of_ne_zero hk0) hklt hγ hε

end MassFormulas

end Papers.arxiv_2605_23120
