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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_2605_23120.BilinearStructure

import PaperLib.LinearAlgebra.BilinearForm.WittExtension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Witt Decomposition, Witt Extension, and Weil's Zero-Counting Formula

This module formalizes the structural results on symmetric bilinear forms and nondegenerate
quadratic forms over finite fields of odd characteristic from Section 2.2 and Appendix B.3 of
Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized Inner Products"*
(`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.hyperbolicPlaneMatrix`: standard `2 × 2` hyperbolic plane Gram
  matrix with zeros on the diagonal and ones off-diagonal, together with entry, transpose, and
  determinant API lemmas.
* `Papers.arxiv_2605_23120.witt_extension_matrix`: Witt's extension theorem for arbitrary
  subspaces of `(Fin n → F, M)` away from characteristic `2`.
* `Papers.arxiv_2605_23120.wittBlockEquiv`,
  `Papers.arxiv_2605_23120.exists_witt_decomposition`,
  `Papers.arxiv_2605_23120.witt_decomposition_unique`: existence and uniqueness up to
  congruence of the Witt decomposition into hyperbolic planes and an anisotropic core of
  dimension at most `2` over finite fields of odd characteristic.
* `Papers.arxiv_2605_23120.card_quadForm_eq_zero`,
  `Papers.arxiv_2605_23120.natCard_quadForm_eq_zero`: Weil's exact formula counting zeros of a
  nondegenerate quadratic form over a finite field of odd characteristic.

## Source correspondence

* Section 2.2:
  * `\label{thm:witt_decomp}`: `hyperbolicPlaneMatrix`, `wittBlockEquiv`,
    `exists_witt_decomposition`, `witt_decomposition_unique`.
  * `\label{thm:weil_lidl_niederreiter}`: `card_quadForm_eq_zero`, `natCard_quadForm_eq_zero`.
* Appendix B.3:
  * `\label{thm:witt_extension}`: `witt_extension_matrix`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Matrix Module Submodule Finset TauCeti
open scoped Matrix

section HyperbolicPlane

/-- Standard `2 × 2` hyperbolic plane Gram matrix with `0` on the diagonal and `1` off-diagonal. -/
def hyperbolicPlaneMatrix (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Definitional unfolding of `hyperbolicPlaneMatrix`. -/
theorem hyperbolicPlaneMatrix_def (R : Type*) [Zero R] [One R] :
    hyperbolicPlaneMatrix R = Matrix.of fun i j => if i = j then 0 else 1 := by
  rfl

/-- Entry formula for `hyperbolicPlaneMatrix`. -/
@[simp]
theorem hyperbolicPlaneMatrix_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    hyperbolicPlaneMatrix R i j = if i = j then 0 else 1 := by
  rfl

/-- `hyperbolicPlaneMatrix R` is symmetric. -/
@[simp]
theorem transpose_hyperbolicPlaneMatrix (R : Type*) [Zero R] [One R] :
    (hyperbolicPlaneMatrix R)ᵀ = hyperbolicPlaneMatrix R := by
  ext i j
  simp [hyperbolicPlaneMatrix, eq_comm]

/-- Over any commutative ring, `det (hyperbolicPlaneMatrix R) = -1`. -/
@[simp]
theorem det_hyperbolicPlaneMatrix (R : Type*) [CommRing R] :
    (hyperbolicPlaneMatrix R).det = -1 := by
  rw [Matrix.det_fin_two]
  simp

end HyperbolicPlane

section WittExtension

variable {F : Type*} [Field F]

/-- Witt's extension theorem in matrix form: over a field with `2 ≠ 0` and for a symmetric
invertible matrix `M`, any isometry `φ : W₁ ≃ₗ[F] W₂` between subspaces `W₁, W₂ ≤ (Fin n → F)`
extends to an invertible matrix `Q` preserving `M` (`Q * M * Qᵀ = M`) whose right row-vector
action `x ↦ x ᵥ* Q` agrees with `φ` on `W₁`. -/
theorem witt_extension_matrix {n : ℕ} (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    {W₁ W₂ : Submodule F (Fin n → F)} (φ : W₁ ≃ₗ[F] W₂)
    (hiso : ∀ x y : W₁, (φ x : Fin n → F) ⬝ᵥ (M *ᵥ (φ y : Fin n → F)) =
      (x : Fin n → F) ⬝ᵥ (M *ᵥ (y : Fin n → F))) :
    ∃ Q : Matrix (Fin n) (Fin n) F, IsUnit Q ∧ Q * M * Qᵀ = M ∧
      ∀ x : W₁, (x : Fin n → F) ᵥ* Q = (φ x : Fin n → F) := by
  let B : LinearMap.BilinForm F (Fin n → F) := Matrix.toBilin' M
  have hB : B.IsSymm := ⟨fun x y => by
    simp only [B, Matrix.toBilin'_apply']
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]⟩
  have hinjM : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hright : B.SeparatingRight := by
    intro y hy
    apply hinjM
    ext i
    have hi := hy (Pi.single i 1)
    simpa [B, Matrix.toBilin'_apply'] using hi
  have hleft : B.SeparatingLeft := fun x hx => hright x fun y => (hB.eq y x).trans (hx y)
  have hnd : B.Nondegenerate := ⟨hleft, hright⟩
  let f : W₁ →ₗ[F] (Fin n → F) := W₂.subtype ∘ₗ φ.toLinearMap
  have hf : Function.Injective f := W₂.injective_subtype.comp φ.injective
  have hfB : ∀ x y : W₁, B (f x) (f y) = B x y := fun x y => by
    simpa [B, f, Matrix.toBilin'_apply'] using hiso x y
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometryEquiv_extend_self h2 hnd f hf hfB
  let b := Pi.basisFun F (Fin n)
  let Q : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => Φ (b i) j
  have hvecMul : ∀ x : Fin n → F, x ᵥ* Q = Φ x := by
    intro x
    calc
      x ᵥ* Q = ∑ i : Fin n, x i • Φ (b i) := by
        ext j; simp [Q, Matrix.vecMul_eq_sum]
      _ = Φ (∑ i : Fin n, b.equivFun x i • b i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]; rfl
      _ = Φ x := by rw [b.sum_equivFun]
  have hQt_unit : IsUnit Qᵀ := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose, hvecMul, hvecMul] at hxy
    exact Φ.injective hxy
  have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr
    (by rw [← Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hQt_unit)
  have hQMQ : Q * M * Qᵀ = M := by
    ext i j
    have hbilin : Φ (b i) ⬝ᵥ (M *ᵥ Φ (b j)) = b i ⬝ᵥ (M *ᵥ b j) := by
      rw [← Matrix.toBilin'_apply', ← Matrix.toBilin'_apply']
      change B (Φ (b i)) (Φ (b j)) = B (b i) (b j)
      rw [Φ.map_app]
    calc
      (Q * M * Qᵀ) i j = ∑ l : Fin n, (∑ k : Fin n, Q i k * M k l) * Q j l := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = Φ (b i) ⬝ᵥ (M *ᵥ Φ (b j)) := by
        simp only [Q, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      _ = b i ⬝ᵥ (M *ᵥ b j) := hbilin
      _ = M i j := by simp [b, Pi.basisFun_apply, Matrix.mulVec_single]
  exact ⟨Q, hQ_unit, hQMQ, fun x => (hvecMul x).trans (hΦ x)⟩

end WittExtension

section WittAndWeil

variable {F : Type*} [Field F]

/-- Canonical index equivalence `(Fin 2 × Fin m) ⊕ Fin r ≃ Fin n` for a Witt decomposition
with `2 * m + r = n`. -/
def wittBlockEquiv {m r n : ℕ} (hmn : 2 * m + r = n) :
    (Fin 2 × Fin m) ⊕ Fin r ≃ Fin n :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hmn))

/-- Definitional unfolding of `wittBlockEquiv`. -/
theorem wittBlockEquiv_def {m r n : ℕ} (hmn : 2 * m + r = n) :
    wittBlockEquiv hmn =
      (finProdFinEquiv.sumCongr (Equiv.refl _)).trans
        (finSumFinEquiv.trans (finCongr hmn)) := by
  rfl

/-- Helper: symmetry of a reindexed Witt block matrix. -/
private theorem transpose_wittBlock {m r n : ℕ} (hmn : 2 * m + r = n)
    {W : Matrix (Fin r) (Fin r) F} (hW : Wᵀ = W) :
    (Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
      (Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W))ᵀ =
      Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
        (Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W) := by
  rw [Matrix.transpose_reindex]
  congr 1
  simp [Matrix.fromBlocks_transpose, Matrix.blockDiagonal_transpose, hW]

/-- Helper: determinant `(-1)^m * det W` of a reindexed Witt block matrix. -/
private theorem det_wittBlock {m r n : ℕ} (hmn : 2 * m + r = n)
    (W : Matrix (Fin r) (Fin r) F) :
    (Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
      (Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W)).det =
      (-1 : F) ^ m * W.det := by
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal]
  simp

/-- Helper: invertibility of a reindexed Witt block matrix when `W` is invertible. -/
private theorem isUnit_wittBlock {m r n : ℕ} (hmn : 2 * m + r = n)
    {W : Matrix (Fin r) (Fin r) F} (hW : IsUnit W) :
    IsUnit (Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
      (Matrix.fromBlocks
        (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_wittBlock]
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  exact ((isUnit_neg_one : IsUnit (-1 : F)).pow m).mul hWdet

/-- Existence of Witt decomposition: over a finite field of odd characteristic, every
nondegenerate symmetric matrix `M` of size `n × n` is congruent to the orthogonal sum of `m`
hyperbolic planes and an anisotropic symmetric invertible matrix `W` of size `r × r` with
`2 * m + r = n` and `r ≤ 2`. -/
theorem exists_witt_decomposition [Finite F] (hF : ringChar F ≠ 2) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    ∃ (m r : ℕ) (hmn : 2 * m + r = n) (W : Matrix (Fin r) (Fin r) F),
      r ≤ 2 ∧ Wᵀ = W ∧ IsUnit W ∧
      (∀ u : Fin r → F, u ≠ 0 → u ⬝ᵥ (W *ᵥ u) ≠ 0) ∧
      IsCongruent M
        (Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
          (Matrix.fromBlocks
            (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W)) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases haniso : ∀ u : Fin n → F, u ≠ 0 → u ⬝ᵥ (M *ᵥ u) ≠ 0
    · have hr : n ≤ 2 := by
        by_contra hgt
        obtain ⟨Q, d, hQ, hd, hdiag⟩ := exists_congruent_diagonal h2 hM hunit
        let i0 : Fin n := ⟨0, by omega⟩
        let i1 : Fin n := ⟨1, by omega⟩
        let i2 : Fin n := ⟨2, by omega⟩
        obtain ⟨x, y, hxy⟩ := exists_weighted_sq_add_sq_eq (hd i0) (hd i1) (-(d i2))
        let z : Fin n → F := x • Pi.single i0 1 + y • Pi.single i1 1 + Pi.single i2 1
        have hz0 : z ≠ 0 := by
          intro hz
          have h2z := congrFun hz i2
          have h02 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
          have h12 : i2 ≠ i1 := by simp [i1, i2, Fin.ext_iff]
          simp [z, h02, h12] at h2z
        have hqz : z ⬝ᵥ (Matrix.diagonal d *ᵥ z) = 0 := by
          have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
          have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
          simp [z, add_dotProduct, smul_dotProduct, single_dotProduct, Matrix.mulVec_diagonal,
            h01, h01.symm, h02, h02.symm, h12, h12.symm]
          linear_combination hxy
        let u : Fin n → F := z ᵥ* Q
        have hQT : IsUnit Qᵀ := (Matrix.isUnit_iff_isUnit_det Qᵀ).mpr
          (by rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hQ)
        have hinjQ : Function.Injective (fun v : Fin n → F => v ᵥ* Q) := fun a b hab =>
          (Matrix.mulVec_injective_iff_isUnit.mpr hQT)
            (by simpa only [Matrix.mulVec_transpose] using hab)
        have hu0 : u ≠ 0 := fun hu => hz0 (hinjQ (hu.trans (Matrix.zero_vecMul Q).symm))
        apply haniso u hu0
        calc
          u ⬝ᵥ (M *ᵥ u) = z ⬝ᵥ ((Q * M * Qᵀ) *ᵥ z) := by
            simp only [u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose Q z,
              ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = z ⬝ᵥ (Matrix.diagonal d *ᵥ z) := by rw [hdiag]
          _ = 0 := hqz
      have h0n : 2 * 0 + n = n := Nat.zero_add n
      have hcongr0 : IsCongruent M
          (Matrix.reindex (wittBlockEquiv h0n) (wittBlockEquiv h0n)
            (Matrix.fromBlocks
              (Matrix.blockDiagonal fun _ : Fin 0 => hyperbolicPlaneMatrix F) 0 0 M)) := by
        rw [isCongruent_def]
        refine ⟨1, isUnit_one, ?_⟩
        have hw : ∀ k : Fin n, (wittBlockEquiv h0n).symm k = Sum.inr k := by
          intro k; rw [Equiv.symm_apply_eq]; ext; simp [wittBlockEquiv]
        ext i j
        simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
          Matrix.reindex_apply, Matrix.submatrix_apply, hw]
        rfl
      exact ⟨0, n, h0n, M, hr, hM, hunit, haniso, hcongr0⟩
    · push Not at haniso
      obtain ⟨u, hu0, hiso⟩ := haniso
      obtain ⟨v, hv_iso, huv⟩ := exists_hyperbolic_partner h2 hM hunit hu0 hiso
      have hsym : ∀ x y : Fin n → F, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := fun x y => by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
      have hvu : v ⬝ᵥ (M *ᵥ u) = 1 := (hsym v u).trans huv
      let H : Submodule F (Fin n → F) := Submodule.span F {u, v}
      have hH_lcd : IsMLCD M H := by
        rw [isMLCD_def, Submodule.disjoint_def]
        intro x hxH hxD
        change x ∈ Submodule.span F {u, v} at hxH
        rw [Submodule.mem_span_pair] at hxH
        obtain ⟨a, b, rfl⟩ := hxH
        have hu_orth : u ⬝ᵥ (M *ᵥ (a • u + b • v)) = 0 :=
          mem_mDual_iff.mp hxD u (Submodule.subset_span (by simp))
        have hv_orth : v ⬝ᵥ (M *ᵥ (a • u + b • v)) = 0 :=
          mem_mDual_iff.mp hxD v (Submodule.subset_span (by simp))
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hiso, hv_iso, huv, hvu, mul_zero, zero_add, add_zero, mul_one]
          at hu_orth hv_orth
        subst hu_orth; subst hv_orth; simp
      have huv_li : LinearIndependent F ![u, v] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hg' : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
        have h0 : u ⬝ᵥ (M *ᵥ (g 0 • u + g 1 • v)) = 0 := by
          rw [hg', Matrix.mulVec_zero, dotProduct_zero]
        have h1 : v ⬝ᵥ (M *ᵥ (g 0 • u + g 1 • v)) = 0 := by
          rw [hg', Matrix.mulVec_zero, dotProduct_zero]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hiso, hv_iso, huv, hvu, mul_zero, zero_add, add_zero, mul_one] at h0 h1
        fin_cases i <;> assumption
      have hdimH : Module.finrank F H = 2 := by
        have hsp : Set.range ![u, v] = {u, v} := by ext x; simp; tauto
        change Module.finrank F (Submodule.span F {u, v}) = 2
        rw [← hsp, finrank_span_eq_card huv_li, Fintype.card_fin]
      have hn2 : 2 ≤ n := by
        have hle := Submodule.finrank_le H
        rw [hdimH, Module.finrank_fin_fun] at hle; exact hle
      let k : ℕ := n - 2
      have hdimD : Module.finrank F (mDual M H) = k := by rw [finrank_mDual hunit H, hdimH]
      let bD := Module.finBasisOfFinrankEq F (mDual M H) hdimD
      let GD : Matrix (Fin k) (Fin n) F := Matrix.of fun i => (bD i : Fin n → F)
      let M' : Matrix (Fin k) (Fin k) F := GD * M * GDᵀ
      have hM'symm : M'ᵀ = M' := by simp [M', Matrix.transpose_mul, Matrix.mul_assoc, hM]
      have hM'unit : IsUnit M' := by
        rw [← isMLCD_iff_isUnit_gram (LinearCode.isGeneratorMatrix_of_basis bD)
          (LinearCode.linearIndependent_row_of_basis bD) M, isMLCD_mDual_iff hM hunit]
        exact hH_lcd
      obtain ⟨m, r, hmn', W, hr2, hWsymm, hWunit, hWaniso, hcongr'⟩ :=
        ih k (by omega) hM'symm hM'unit
      rw [isCongruent_def] at hcongr'
      obtain ⟨Q', hQ', hQ'M'⟩ := hcongr'
      have hmn : 2 * (m + 1) + r = n := by omega
      let e_fin : Fin 2 ⊕ Fin k ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (by omega : 2 + k = n))
      let rowFun : Fin 2 ⊕ Fin k → (Fin n → F) :=
        Sum.elim ![u, v] (fun i => (bD i : Fin n → F))
      let Q₀ : Matrix (Fin n) (Fin n) F := Matrix.of fun idx j => rowFun (e_fin.symm idx) j
      have hQ₀M_block : Matrix.reindex e_fin.symm e_fin.symm (Q₀ * M * Q₀ᵀ) =
          Matrix.fromBlocks (hyperbolicPlaneMatrix F) 0 0 M' := by
        have hentry : ∀ s t : Fin 2 ⊕ Fin k,
            (Q₀ * M * Q₀ᵀ) (e_fin s) (e_fin t) = rowFun s ⬝ᵥ (M *ᵥ rowFun t) := by
          intro s t
          calc
            (Q₀ * M * Q₀ᵀ) (e_fin s) (e_fin t)
              = ∑ l : Fin n, (∑ m : Fin n, Q₀ (e_fin s) m * M m l) * Q₀ (e_fin t) l := by
                simp [Matrix.mul_apply, Matrix.transpose_apply]
            _ = rowFun s ⬝ᵥ (M *ᵥ rowFun t) := by
                simp only [Q₀, Matrix.of_apply, Equiv.symm_apply_apply, dotProduct, Matrix.mulVec,
                  Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                ring
        ext s t
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hentry s t]
        rcases s with a | i <;> rcases t with b | j
        · fin_cases a <;> fin_cases b <;> simp [rowFun, hiso, huv, hvu, hv_iso]
        · have hbD : (bD j : Fin n → F) ∈ mDual M H := (bD j).2
          fin_cases a
          · exact mem_mDual_iff.mp hbD u (Submodule.subset_span (by simp))
          · exact mem_mDual_iff.mp hbD v (Submodule.subset_span (by simp))
        · have hbD : (bD i : Fin n → F) ∈ mDual M H := (bD i).2
          fin_cases b
          · simp only [rowFun, Sum.elim_inr, Sum.elim_inl,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            rw [hsym]; exact mem_mDual_iff.mp hbD u (Submodule.subset_span (by simp))
          · simp only [rowFun, Sum.elim_inr, Sum.elim_inl,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            rw [hsym]; exact mem_mDual_iff.mp hbD v (Submodule.subset_span (by simp))
        · simp only [rowFun, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, M', GD,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
            Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      let Target : Matrix (Fin n) (Fin n) F :=
        Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
          (Matrix.fromBlocks
            (Matrix.blockDiagonal fun _ : Fin (m + 1) => hyperbolicPlaneMatrix F) 0 0 W)
      have hTarget_symm : Targetᵀ = Target := transpose_wittBlock hmn hWsymm
      have hTarget_unit : IsUnit Target := isUnit_wittBlock hmn hWunit
      have hdet_eq : quadraticChar F M.det = quadraticChar F Target.det := by
        have hM'det : M'.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M').mp hM'unit).ne_zero
        have hQ'det : Q'.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q').mp hQ').ne_zero
        have hdet_Q₀M : (Q₀ * M * Q₀ᵀ).det = -M'.det := by
          rw [← Matrix.det_reindex_self e_fin.symm (Q₀ * M * Q₀ᵀ), hQ₀M_block,
            Matrix.det_fromBlocks_zero₂₁, det_hyperbolicPlaneMatrix, neg_one_mul]
        have h1 : Q₀.det ^ 2 * M.det = -M'.det := by
          rw [← hdet_Q₀M, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
        have hQ₀det : Q₀.det ≠ 0 := fun h0 =>
          neg_ne_zero.mpr hM'det (by rw [← h1, h0]; ring)
        have hdet_Q'M' : (Q' * M' * Q'ᵀ).det = (-1 : F) ^ m * W.det := by
          rw [hQ'M', det_wittBlock]
        have hdet_Target : Target.det = (-1 : F) ^ (m + 1) * W.det := det_wittBlock hmn W
        have hrel : (Q'.det * Q₀.det) ^ 2 * M.det = Target.det := by
          have h2' : Q'.det ^ 2 * M'.det = (-1 : F) ^ m * W.det := by
            rw [← hdet_Q'M', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
          calc
            (Q'.det * Q₀.det) ^ 2 * M.det = Q'.det ^ 2 * (Q₀.det ^ 2 * M.det) := by ring
            _ = Q'.det ^ 2 * (-M'.det) := by rw [h1]
            _ = -(Q'.det ^ 2 * M'.det) := by ring
            _ = -((-1 : F) ^ m * W.det) := by rw [h2']
            _ = (-1 : F) ^ (m + 1) * W.det := by rw [pow_succ']; ring
            _ = Target.det := hdet_Target.symm
        have hqprod : quadraticChar F ((Q'.det * Q₀.det) ^ 2) = 1 := by
          rw [map_pow]
          exact quadraticChar_sq_one (mul_ne_zero hQ'det hQ₀det)
        rw [← hrel, map_mul, hqprod, one_mul]
      have hcongr : IsCongruent M Target :=
        (isCongruent_iff_quadraticChar_det_eq hF hM hunit hTarget_symm hTarget_unit).mpr hdet_eq
      exact ⟨m + 1, r, hmn, W, hr2, hWsymm, hWunit, hWaniso, hcongr⟩

/-- Helper: congruent matrices have the same number of isotropic vectors. -/
private theorem card_quadForm_eq_zero_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype F] [DecidableEq F]
    (e : ι ≃ κ) {M₁ : Matrix ι ι F} {M₂ : Matrix κ κ F}
    (Q : Matrix κ κ F) (hQ : IsUnit Q)
    (hcongr : Q * Matrix.reindex e e M₁ * Qᵀ = M₂) :
    (Finset.univ.filter (fun x : ι → F => x ⬝ᵥ (M₁ *ᵥ x) = 0)).card =
      (Finset.univ.filter (fun y : κ → F => y ⬝ᵥ (M₂ *ᵥ y) = 0)).card := by
  have hQT : IsUnit Qᵀ := (Matrix.isUnit_iff_isUnit_det Qᵀ).mpr
    (by rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]; exact hQ)
  have hinjQ : Function.Injective (fun y : κ → F => y ᵥ* Q) := fun a b hab =>
    (Matrix.mulVec_injective_iff_isUnit.mpr hQT)
      (by simpa only [Matrix.mulVec_transpose] using hab)
  have hsurjQ : Function.Surjective (fun y : κ → F => y ᵥ* Q) :=
    Finite.injective_iff_surjective.mp hinjQ
  have hbij : Function.Bijective (fun y : κ → F => (y ᵥ* Q) ∘ ⇑e) := by
    refine ⟨fun y₁ y₂ h => hinjQ (funext fun k => ?_), fun x => ?_⟩
    · simpa using congrFun h (e.symm k)
    · obtain ⟨y, hy⟩ := hsurjQ (x ∘ ⇑e.symm)
      exact ⟨y, funext fun i => by simpa using congrFun hy (e i)⟩
  have hquad : ∀ y : κ → F, ((y ᵥ* Q) ∘ ⇑e) ⬝ᵥ (M₁ *ᵥ ((y ᵥ* Q) ∘ ⇑e)) = y ⬝ᵥ (M₂ *ᵥ y) := by
    intro y
    have hreindex : ((y ᵥ* Q) ∘ ⇑e) ⬝ᵥ (M₁ *ᵥ ((y ᵥ* Q) ∘ ⇑e)) =
        (y ᵥ* Q) ⬝ᵥ (Matrix.reindex e e M₁ *ᵥ (y ᵥ* Q)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      have hinner : ∀ i : ι,
          (∑ j : ι, M₁ i j * (y ᵥ* Q) (e j)) =
            ∑ l : κ, M₁ (e.symm (e i)) (e.symm l) * (y ᵥ* Q) l := fun i => by
        rw [← Equiv.sum_comp e fun l => M₁ (e.symm (e i)) (e.symm l) * (y ᵥ* Q) l]
        simp
      simp_rw [hinner]
      exact Equiv.sum_comp e fun k =>
        (y ᵥ* Q) k * ∑ l : κ, M₁ (e.symm k) (e.symm l) * (y ᵥ* Q) l
    calc
      ((y ᵥ* Q) ∘ ⇑e) ⬝ᵥ (M₁ *ᵥ ((y ᵥ* Q) ∘ ⇑e))
        = (y ᵥ* Q) ⬝ᵥ (Matrix.reindex e e M₁ *ᵥ (y ᵥ* Q)) := hreindex
      _ = ((y ᵥ* Q) ᵥ* Matrix.reindex e e M₁) ⬝ᵥ (y ᵥ* Q) :=
          Matrix.dotProduct_mulVec (y ᵥ* Q) (Matrix.reindex e e M₁) (y ᵥ* Q)
      _ = (y ᵥ* (Q * Matrix.reindex e e M₁)) ⬝ᵥ (y ᵥ* Q) := by rw [Matrix.vecMul_vecMul]
      _ = y ⬝ᵥ ((Q * Matrix.reindex e e M₁) *ᵥ (y ᵥ* Q)) :=
          (Matrix.dotProduct_mulVec y (Q * Matrix.reindex e e M₁) (y ᵥ* Q)).symm
      _ = y ⬝ᵥ ((Q * Matrix.reindex e e M₁) *ᵥ (Qᵀ *ᵥ y)) := by
          rw [← Matrix.mulVec_transpose Q y]
      _ = y ⬝ᵥ ((Q * Matrix.reindex e e M₁ * Qᵀ) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (M₂ *ᵥ y) := by rw [hcongr]
  symm
  refine Finset.card_bij (fun (y : κ → F) (_ : y ∈ Finset.univ.filter
      (fun y : κ → F => y ⬝ᵥ (M₂ *ᵥ y) = 0)) => (y ᵥ* Q) ∘ ⇑e) ?_
    (fun y₁ _ y₂ _ h => hbij.1 h) ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, (hquad y).trans hy.2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨y, rfl⟩ := hbij.2 x
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hquad y).symm.trans hx.2⟩, rfl⟩

/-- Helper: reindexing preserves the number of isotropic vectors. -/
private theorem card_quadForm_eq_zero_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype F] [DecidableEq F]
    (e : ι ≃ κ) (M : Matrix ι ι F) :
    (Finset.univ.filter (fun x : ι → F => x ⬝ᵥ (M *ᵥ x) = 0)).card =
      (Finset.univ.filter (fun y : κ → F =>
        y ⬝ᵥ (Matrix.reindex e e M *ᵥ y) = 0)).card :=
  card_quadForm_eq_zero_congr e 1 isUnit_one (by simp)

/-- Helper: splitting off a hyperbolic plane shifts the zero count by
`N(H₀ ⊕ M') = q * N(M') + (q - 1) * q^n`. -/
private theorem card_quadForm_eq_zero_add_hyperbolic [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {n : ℕ} (M' : Matrix (Fin n) (Fin n) F) :
    ((Finset.univ.filter (fun x : Fin 2 ⊕ Fin n → F =>
        x ⬝ᵥ ((Matrix.fromBlocks (hyperbolicPlaneMatrix F) 0 0 M') *ᵥ x) = 0)).card : ℤ) =
      (Fintype.card F : ℤ) *
        ((Finset.univ.filter (fun z : Fin n → F => z ⬝ᵥ (M' *ᵥ z) = 0)).card : ℤ) +
        ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ n := by
  let M : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) F :=
    Matrix.fromBlocks (hyperbolicPlaneMatrix F) 0 0 M'
  let S : Finset (Fin 2 ⊕ Fin n → F) := Finset.univ.filter (fun x => x ⬝ᵥ (M *ᵥ x) = 0)
  have hquad : ∀ x : Fin 2 ⊕ Fin n → F,
      x ⬝ᵥ (M *ᵥ x) = 2 * x (Sum.inl 0) * x (Sum.inl 1) +
        (x ∘ Sum.inr) ⬝ᵥ (M' *ᵥ (x ∘ Sum.inr)) := by
    intro x
    simp [M, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  have hsplit : S.card =
      (S.filter (fun x => x (Sum.inl 0) = 0)).card +
      (S.filter (fun x => x (Sum.inl 0) ≠ 0)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x (Sum.inl 0) = 0)).symm
  let S₀ : Finset (Fin n → F) := Finset.univ.filter (fun z => z ⬝ᵥ (M' *ᵥ z) = 0)
  have hS1 : (S.filter (fun x => x (Sum.inl 0) = 0)).card = Fintype.card F * S₀.card := by
    rw [← Finset.card_univ (α := F), ← Finset.card_product]
    refine Finset.card_bij (fun x _ => (x (Sum.inl 1), x ∘ Sum.inr)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      have hq := hquad x
      rw [hx.1.2, hx.2, mul_zero, zero_mul, zero_add] at hq
      exact hq.symm
    · intro x hx y hy hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [Prod.mk.injEq] at hxy
      ext (a | i)
      · fin_cases a
        · exact hx.2.trans hy.2.symm
        · exact hxy.1
      · exact congrFun hxy.2 i
    · rintro ⟨b, z⟩ hbz
      rw [Finset.mem_product, Finset.mem_filter] at hbz
      refine ⟨Sum.elim ![0, b] z, ?_, Prod.ext rfl (funext fun _ => rfl)⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hquad]
      simp only [Sum.elim_inl, Matrix.cons_val_zero, mul_zero, zero_mul, zero_add]
      exact hbz.2.2
  have hS2 : (S.filter (fun x => x (Sum.inl 0) ≠ 0)).card =
      (Fintype.card F - 1) * Fintype.card F ^ n := by
    have hcard_prod : (Finset.univ : Finset (Fˣ × (Fin n → F))).card =
        (Fintype.card F - 1) * Fintype.card F ^ n := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_units, Fintype.card_fun,
        Fintype.card_fin]
    rw [← hcard_prod]
    refine Finset.card_bij
        (fun x hx => (Units.mk0 (x (Sum.inl 0)) (Finset.mem_filter.mp hx).2, x ∘ Sum.inr))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy hxy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rw [Prod.mk.injEq, Units.ext_iff] at hxy
      have ha : x (Sum.inl 0) = y (Sum.inl 0) := hxy.1
      have hz : x ∘ Sum.inr = y ∘ Sum.inr := hxy.2
      have hbx : 2 * x (Sum.inl 0) * x (Sum.inl 1) =
          -((x ∘ Sum.inr) ⬝ᵥ (M' *ᵥ (x ∘ Sum.inr))) := by
        linear_combination (hquad x).symm.trans hx.1
      have hby : 2 * y (Sum.inl 0) * y (Sum.inl 1) =
          -((y ∘ Sum.inr) ⬝ᵥ (M' *ᵥ (y ∘ Sum.inr))) := by
        linear_combination (hquad y).symm.trans hy.1
      have hb : x (Sum.inl 1) = y (Sum.inl 1) := by
        apply mul_left_cancel₀ (mul_ne_zero h2 hy.2)
        calc
          2 * y (Sum.inl 0) * x (Sum.inl 1) = 2 * x (Sum.inl 0) * x (Sum.inl 1) := by rw [ha]
          _ = -((x ∘ Sum.inr) ⬝ᵥ (M' *ᵥ (x ∘ Sum.inr))) := hbx
          _ = -((y ∘ Sum.inr) ⬝ᵥ (M' *ᵥ (y ∘ Sum.inr))) := by rw [hz]
          _ = 2 * y (Sum.inl 0) * y (Sum.inl 1) := hby.symm
      ext (a | i)
      · fin_cases a <;> assumption
      · exact congrFun hz i
    · rintro ⟨u, z⟩ _
      let b : F := -(z ⬝ᵥ (M' *ᵥ z)) / (2 * (u : F))
      refine ⟨Sum.elim ![(u : F), b] z, ?_, Prod.ext (Units.ext rfl) (funext fun _ => rfl)⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Units.ne_zero u⟩
      rw [hquad]
      have hu2 : (2 : F) * (u : F) ≠ 0 := mul_ne_zero h2 (Units.ne_zero u)
      dsimp [b]
      field_simp
      ring
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hpos] at hsplit hS1 hS2 ⊢
  rw [hsplit, hS1, hS2]

/-- Weil's zero-counting formula for nondegenerate quadratic forms over finite fields of odd
characteristic: for a symmetric invertible matrix `M : Matrix (Fin n) (Fin n) F` with `1 ≤ n`,
the number of vectors `x : Fin n → F` with `x ⬝ᵥ (M *ᵥ x) = 0` equals `q^{n-1}` when `n` is odd,
and `q^{n-1} + χ((-1)^{n/2} det M) * (q - 1) * q^{n/2 - 1}` when `n` is even. -/
theorem card_quadForm_eq_zero [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    ((Finset.univ.filter (fun x : Fin n → F => x ⬝ᵥ (M *ᵥ x) = 0)).card : ℤ) =
      if Even n then
        (Fintype.card F : ℤ) ^ (n - 1) +
          quadraticChar F ((-1) ^ (n / 2) * M.det) * ((Fintype.card F : ℤ) - 1) *
            (Fintype.card F : ℤ) ^ (n / 2 - 1)
      else
        (Fintype.card F : ℤ) ^ (n - 1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · -- Base case `n = 1`
      have hodd1 : ¬ Even 1 := by decide
      simp only [hodd1, ↓reduceIte]
      obtain ⟨Q, d, hQ, hd, hdiag⟩ := exists_congruent_diagonal h2 hM hunit
      have hcard_eq : (Finset.univ.filter (fun x : Fin 1 → F => x ⬝ᵥ (M *ᵥ x) = 0)).card =
          (Finset.univ.filter (fun y : Fin 1 → F =>
            y ⬝ᵥ (Matrix.diagonal d *ᵥ y) = 0)).card :=
        card_quadForm_eq_zero_congr (Equiv.refl _) Q hQ (by simpa using hdiag)
      have hfilter1 : Finset.univ.filter (fun y : Fin 1 → F =>
          y ⬝ᵥ (Matrix.diagonal d *ᵥ y) = 0) = ({0} : Finset (Fin 1 → F)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
        have hdot : y ⬝ᵥ (Matrix.diagonal d *ᵥ y) = d 0 * y 0 ^ 2 := by
          simp [dotProduct, Matrix.mulVec]; ring
        rw [hdot, mul_eq_zero, sq_eq_zero_iff]
        exact ⟨fun h => by ext i; fin_cases i; exact h.resolve_left (hd 0),
          fun h => Or.inr (by simp [h])⟩
      rw [hcard_eq, hfilter1]
      simp
    · rcases eq_or_ne m 0 with rfl | hm
      · -- Base case `n = 2`
        have heven2 : Even 2 := by decide
        simp only [heven2, ↓reduceIte]
        have hdetM : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
        have hneg_det : (-1 : F) ^ (2 / 2) * M.det = -M.det := by norm_num
        rw [hneg_det]
        by_cases hsq : IsSquare (-M.det)
        · have hchi : quadraticChar F (-M.det) = 1 :=
            (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hdetM)).mpr hsq
          let e0 : Fin 2 ⊕ Fin 0 ≃ Fin 2 := finSumFinEquiv
          let B₂ : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) F :=
            Matrix.fromBlocks (hyperbolicPlaneMatrix F) 0 0 (0 : Matrix (Fin 0) (Fin 0) F)
          have hB₂_reindex : Matrix.reindex e0 e0 B₂ = hyperbolicPlaneMatrix F := by
            ext i j; fin_cases i <;> fin_cases j <;> rfl
          have hH_unit : IsUnit (hyperbolicPlaneMatrix F) := by
            rw [Matrix.isUnit_iff_isUnit_det, det_hyperbolicPlaneMatrix]; exact isUnit_neg_one
          have hM₂_det : quadraticChar F M.det = quadraticChar F (hyperbolicPlaneMatrix F).det := by
            rw [det_hyperbolicPlaneMatrix]
            obtain ⟨c, hc⟩ := hsq
            have hc0 : c ≠ 0 := fun h0 =>
              hdetM (neg_eq_zero.mp (by rw [h0, mul_zero] at hc; exact hc))
            have hcsq : quadraticChar F (c * c) = 1 := by
              rw [map_mul, ← sq]; exact quadraticChar_sq_one hc0
            rw [show M.det = c * c * (-1) by linear_combination -hc, map_mul, hcsq, one_mul]
          have hcongr₂ := (isCongruent_iff_quadraticChar_det_eq hF hM hunit
            (transpose_hyperbolicPlaneMatrix F) hH_unit).mpr hM₂_det
          rw [isCongruent_def] at hcongr₂
          obtain ⟨Q, hQ, hQM⟩ := hcongr₂
          have hcard₁ := card_quadForm_eq_zero_congr (Equiv.refl _) Q hQ (by simpa using hQM)
          have hcard₁' := card_quadForm_eq_zero_reindex e0 B₂
          rw [hB₂_reindex] at hcard₁'
          have hcard₂ := card_quadForm_eq_zero_add_hyperbolic h2 (0 : Matrix (Fin 0) (Fin 0) F)
          have hcard₀ : ((Finset.univ.filter (fun z : Fin 0 → F =>
              z ⬝ᵥ ((0 : Matrix (Fin 0) (Fin 0) F) *ᵥ z) = 0)).card : ℤ) = 1 := by
            have huniv : Finset.univ.filter (fun z : Fin 0 → F =>
                z ⬝ᵥ ((0 : Matrix (Fin 0) (Fin 0) F) *ᵥ z) = 0) = ({0} : Finset (Fin 0 → F)) := by
              ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
              exact ⟨fun _ => funext fun i => Fin.elim0 i, fun h => by simp [h]⟩
            rw [huniv]; simp
          have hcard_eq :
              ((Finset.univ.filter (fun x : Fin 2 → F => x ⬝ᵥ (M *ᵥ x) = 0)).card : ℤ) =
                ((Finset.univ.filter (fun x : Fin 2 ⊕ Fin 0 → F =>
                  x ⬝ᵥ (B₂ *ᵥ x) = 0)).card : ℤ) := by
            exact_mod_cast hcard₁.trans hcard₁'.symm
          rw [hchi, hcard_eq, hcard₂, hcard₀]
          ring
        · have hchi : quadraticChar F (-M.det) = -1 :=
            quadraticChar_neg_one_iff_not_isSquare.mpr hsq
          let γ : F := -M.det
          let M₂ : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![1, -γ]
          have hM₂_symm : M₂ᵀ = M₂ := Matrix.diagonal_transpose _
          have hM₂_det : M₂.det = M.det := by
            rw [Matrix.det_diagonal]; simp [γ]
          have hM₂_unit : IsUnit M₂ := by
            rw [Matrix.isUnit_iff_isUnit_det, hM₂_det]
            exact isUnit_iff_ne_zero.mpr hdetM
          have hcongr₂ :=
            (isCongruent_iff_quadraticChar_det_eq hF hM hunit hM₂_symm hM₂_unit).mpr
              (by rw [hM₂_det])
          rw [isCongruent_def] at hcongr₂
          obtain ⟨Q, hQ, hQM⟩ := hcongr₂
          have hcard := card_quadForm_eq_zero_congr (Equiv.refl _) Q hQ (by simpa using hQM)
          have hfilter₂ : Finset.univ.filter (fun y : Fin 2 → F => y ⬝ᵥ (M₂ *ᵥ y) = 0) =
              ({0} : Finset (Fin 2 → F)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
            have hdot : y ⬝ᵥ (M₂ *ᵥ y) = y 0 ^ 2 - γ * y 1 ^ 2 := by
              simp [M₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
            rw [hdot]
            constructor
            · intro hy
              have hy1 : y 1 = 0 := by
                by_contra h1
                exact hsq ⟨y 0 / y 1, by field_simp; linear_combination -hy⟩
              have hy0 : y 0 = 0 :=
                sq_eq_zero_iff.mp (by linear_combination hy + γ * (y 1) * hy1)
              ext i; fin_cases i <;> assumption
            · rintro rfl; simp
          rw [hcard, hfilter₂, hchi]
          simp only [Finset.card_singleton, Nat.cast_one]
          ring
      · -- Inductive step `m + 2` with `1 ≤ m`
        have hm1 : 1 ≤ m := by omega
        let e : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
          finSumFinEquiv.trans (finCongr (by omega : 2 + m = m + 2))
        let M' : Matrix (Fin m) (Fin m) F := typeDiagMatrix m (-M.det)
        let B : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) F :=
          Matrix.fromBlocks (hyperbolicPlaneMatrix F) 0 0 M'
        let Target : Matrix (Fin (m + 2)) (Fin (m + 2)) F := Matrix.reindex e e B
        have hM'symm : M'ᵀ = M' := transpose_typeDiagMatrix m (-M.det)
        have hdetM : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
        have hM'det : M'.det = -M.det := by
          rw [det_typeDiagMatrix]
          simp [hm]
        have hM'unit : IsUnit M' := by
          rw [Matrix.isUnit_iff_isUnit_det, hM'det]
          exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hdetM)
        have hTarget_symm : Targetᵀ = Target := by
          rw [Matrix.transpose_reindex]
          congr 1
          simp [B, Matrix.fromBlocks_transpose, hM'symm]
        have hTarget_det : Target.det = M.det := by
          rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
            det_hyperbolicPlaneMatrix, hM'det]
          ring
        have hTarget_unit : IsUnit Target := by
          rw [Matrix.isUnit_iff_isUnit_det, hTarget_det]
          exact isUnit_iff_ne_zero.mpr hdetM
        have hcongrT :=
          (isCongruent_iff_quadraticChar_det_eq hF hM hunit hTarget_symm hTarget_unit).mpr
            (by rw [hTarget_det])
        rw [isCongruent_def] at hcongrT
        obtain ⟨Q, hQ, hQM⟩ := hcongrT
        have hcard₁ := card_quadForm_eq_zero_congr (Equiv.refl _) Q hQ (by simpa using hQM)
        have hcard₁' := card_quadForm_eq_zero_reindex e B
        have hcard₂ := card_quadForm_eq_zero_add_hyperbolic h2 M'
        have hIH := ih m (by omega) hm1 hM'symm hM'unit
        have hcard_eq :
            ((Finset.univ.filter (fun x : Fin (m + 2) → F => x ⬝ᵥ (M *ᵥ x) = 0)).card : ℤ) =
              ((Finset.univ.filter (fun x : Fin 2 ⊕ Fin m → F =>
                x ⬝ᵥ (B *ᵥ x) = 0)).card : ℤ) := by
          exact_mod_cast hcard₁.trans hcard₁'.symm
        rw [hcard_eq, hcard₂, hIH, hM'det]
        by_cases heven : Even m
        · have heven2 : Even (m + 2) := by rw [Nat.even_add]; exact iff_of_true heven (by decide)
          simp only [heven, heven2, ↓reduceIte]
          obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp heven
          have hdiv1 : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
          have hdiv2 : (2 * k + 2) / 2 = k + 1 := by
            rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact Nat.mul_div_right (k + 1) (by omega)
          have hpow1 : (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (2 * k - 1) =
              (Fintype.card F : ℤ) ^ (2 * k) := by rw [← pow_succ']; congr 1; omega
          have hpow2 : (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (k - 1) =
              (Fintype.card F : ℤ) ^ k := by rw [← pow_succ']; congr 1; omega
          have hchi_eq : quadraticChar F ((-1) ^ k * -M.det) =
              quadraticChar F ((-1) ^ (k + 1) * M.det) := by congr 1; rw [pow_succ']; ring
          have hpow3 : (Fintype.card F : ℤ) ^ (2 * k + 1 + 1 - 1) =
              (Fintype.card F : ℤ) ^ (2 * k + 1) := rfl
          rw [hdiv1, hdiv2, hchi_eq, hpow3, show k + 1 - 1 = k by omega]
          linear_combination hpow1 +
            quadraticChar F ((-1) ^ (k + 1) * M.det) * ((Fintype.card F : ℤ) - 1) * hpow2 -
            pow_succ' (Fintype.card F : ℤ) (2 * k)
        · have heven2 : ¬ Even (m + 2) := by rw [Nat.even_add]; simpa using heven
          simp only [heven, heven2, ↓reduceIte, show m + 2 - 1 = m + 1 by omega]
          have hpow1 : (Fintype.card F : ℤ) * (Fintype.card F : ℤ) ^ (m - 1) =
              (Fintype.card F : ℤ) ^ m := by rw [← pow_succ']; congr 1; omega
          rw [hpow1, pow_succ']; ring

/-- Subtype-cardinality companion to `card_quadForm_eq_zero`: `Nat.card` of the zero locus
`{x : Fin n → F // x ⬝ᵥ (M *ᵥ x) = 0}` equals Weil's closed-form expression. -/
theorem natCard_quadForm_eq_zero [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {n : ℕ}
    (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M) :
    (Nat.card {x : Fin n → F // x ⬝ᵥ (M *ᵥ x) = 0} : ℤ) =
      if Even n then
        (Fintype.card F : ℤ) ^ (n - 1) +
          quadraticChar F ((-1) ^ (n / 2) * M.det) * ((Fintype.card F : ℤ) - 1) *
            (Fintype.card F : ℤ) ^ (n / 2 - 1)
      else
        (Fintype.card F : ℤ) ^ (n - 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_quadForm_eq_zero hF hn hM hunit]

/-- Helper: in an even-dimensional Witt decomposition, `quadraticChar F ((-1)^(n/2) * M.det)` is
`1` when `r = 0` and `-1` when `r = 2`. -/
private theorem quadraticChar_witt_even [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {m r n : ℕ} (hmn : 2 * m + r = n) (heven : Even n) (hr : r ≤ 2)
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    {W : Matrix (Fin r) (Fin r) F} (hW_symm : Wᵀ = W) (hW_unit : IsUnit W)
    (hW_aniso : ∀ u : Fin r → F, u ≠ 0 → u ⬝ᵥ (W *ᵥ u) ≠ 0)
    (hcongr : IsCongruent M
      (Matrix.reindex (wittBlockEquiv hmn) (wittBlockEquiv hmn)
        (Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin m => hyperbolicPlaneMatrix F) 0 0 W))) :
    (r = 0 ∧ quadraticChar F ((-1) ^ (n / 2) * M.det) = 1) ∨
      (r = 2 ∧ quadraticChar F ((-1) ^ (n / 2) * M.det) = -1) := by
  have hchiM : quadraticChar F M.det = quadraticChar F ((-1 : F) ^ m * W.det) := by
    have h := (isCongruent_iff_quadraticChar_det_eq hF hM hunit
      (transpose_wittBlock hmn hW_symm) (isUnit_wittBlock hmn hW_unit)).mp hcongr
    rwa [det_wittBlock] at h
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven
  have hr02 : r = 0 ∨ r = 2 := by omega
  rcases hr02 with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rw [show n / 2 = m by omega, map_mul, hchiM, show W.det = 1 by simp, mul_one, ← sq]
    exact quadraticChar_sq_one (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
  · right
    refine ⟨rfl, ?_⟩
    have hn2 : n / 2 = m + 1 := by omega
    have hfilter : Finset.univ.filter (fun u : Fin 2 → F => u ⬝ᵥ (W *ᵥ u) = 0) =
        ({0} : Finset (Fin 2 → F)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
      exact ⟨fun hu => by_contra fun hu0 => hW_aniso u hu0 hu, fun h => by simp [h]⟩
    have hweil := card_quadForm_eq_zero hF (by omega : 1 ≤ 2) hW_symm hW_unit
    have heven2 : Even 2 := by decide
    have hneg_det : (-1 : F) ^ (2 / 2) * W.det = -W.det := by norm_num
    rw [hfilter, Finset.card_singleton, Nat.cast_one] at hweil
    simp only [heven2, ↓reduceIte, hneg_det] at hweil
    have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
    have hchiW : quadraticChar F (-W.det) = -1 := by
      set q : ℤ := (Fintype.card F : ℤ)
      set c : ℤ := quadraticChar F (-W.det)
      have hq2 : (2 : ℤ) ≤ q := by omega
      have hlin : (c + 1) * (q - 1) = 0 := by
        have hweil' : (1 : ℤ) = q ^ 1 + c * (q - 1) * q ^ 0 := hweil
        linear_combination -hweil'
      rcases mul_eq_zero.mp hlin with hc | hq1 <;> omega
    have hsq1 : quadraticChar F (((-1 : F) ^ m) ^ 2) = 1 := by
      rw [map_pow]; exact quadraticChar_sq_one (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
    have hprod_eq : (-1 : F) ^ (m + 1) * ((-1 : F) ^ m * W.det) =
        ((-1 : F) ^ m) ^ 2 * (-W.det) := by rw [pow_succ']; ring
    rw [hn2, map_mul, hchiM, ← map_mul, hprod_eq, map_mul, hsq1, hchiW, one_mul]

/-- Uniqueness of Witt decomposition up to congruence: over a finite field of odd characteristic,
any two Witt decompositions `(m₁, r₁, W₁)` and `(m₂, r₂, W₂)` of a nondegenerate symmetric matrix
`M` have the same hyperbolic rank `m₁ = m₂`, the same anisotropic dimension `r₁ = r₂`, and
congruent anisotropic cores `W₁` and `W₂`. -/
theorem witt_decomposition_unique [Finite F] (hF : ringChar F ≠ 2) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : Mᵀ = M) (hunit : IsUnit M)
    {m₁ r₁ : ℕ} {hmn₁ : 2 * m₁ + r₁ = n} {W₁ : Matrix (Fin r₁) (Fin r₁) F}
    (hr₁ : r₁ ≤ 2) (hW₁_symm : W₁ᵀ = W₁) (hW₁_unit : IsUnit W₁)
    (hW₁_aniso : ∀ u : Fin r₁ → F, u ≠ 0 → u ⬝ᵥ (W₁ *ᵥ u) ≠ 0)
    (hcongr₁ : IsCongruent M
      (Matrix.reindex (wittBlockEquiv hmn₁) (wittBlockEquiv hmn₁)
        (Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin m₁ => hyperbolicPlaneMatrix F) 0 0 W₁)))
    {m₂ r₂ : ℕ} {hmn₂ : 2 * m₂ + r₂ = n} {W₂ : Matrix (Fin r₂) (Fin r₂) F}
    (hr₂ : r₂ ≤ 2) (hW₂_symm : W₂ᵀ = W₂) (hW₂_unit : IsUnit W₂)
    (hW₂_aniso : ∀ u : Fin r₂ → F, u ≠ 0 → u ⬝ᵥ (W₂ *ᵥ u) ≠ 0)
    (hcongr₂ : IsCongruent M
      (Matrix.reindex (wittBlockEquiv hmn₂) (wittBlockEquiv hmn₂)
        (Matrix.fromBlocks
          (Matrix.blockDiagonal fun _ : Fin m₂ => hyperbolicPlaneMatrix F) 0 0 W₂))) :
    m₁ = m₂ ∧ ∃ hr : r₁ = r₂,
      IsCongruent W₁ (Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) W₂) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hr : r₁ = r₂ := by
    by_cases heven : Even n
    · rcases quadraticChar_witt_even hF hmn₁ heven hr₁ hM hunit hW₁_symm hW₁_unit
          hW₁_aniso hcongr₁ with ⟨hr1, hc1⟩ | ⟨hr1, hc1⟩ <;>
        rcases quadraticChar_witt_even hF hmn₂ heven hr₂ hM hunit hW₂_symm hW₂_unit
          hW₂_aniso hcongr₂ with ⟨hr2, hc2⟩ | ⟨hr2, hc2⟩ <;>
        omega
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven; omega
  have hm : m₁ = m₂ := by omega
  refine ⟨hm, hr, ?_⟩
  let W₂' : Matrix (Fin r₁) (Fin r₁) F := Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) W₂
  have hW₂'_symm : W₂'ᵀ = W₂' := by rw [Matrix.transpose_reindex, hW₂_symm]
  have hW₂'_det : W₂'.det = W₂.det := Matrix.det_reindex_self _ _
  have hW₂'_unit : IsUnit W₂' := by
    rw [Matrix.isUnit_iff_isUnit_det, hW₂'_det, ← Matrix.isUnit_iff_isUnit_det]; exact hW₂_unit
  have hchi₁ : quadraticChar F M.det =
      quadraticChar F ((-1 : F) ^ m₁) * quadraticChar F W₁.det := by
    have h := (isCongruent_iff_quadraticChar_det_eq hF hM hunit
      (transpose_wittBlock hmn₁ hW₁_symm) (isUnit_wittBlock hmn₁ hW₁_unit)).mp hcongr₁
    rwa [det_wittBlock, map_mul] at h
  have hchi₂ : quadraticChar F M.det =
      quadraticChar F ((-1 : F) ^ m₁) * quadraticChar F W₂'.det := by
    have h := (isCongruent_iff_quadraticChar_det_eq hF hM hunit
      (transpose_wittBlock hmn₂ hW₂_symm) (isUnit_wittBlock hmn₂ hW₂_unit)).mp hcongr₂
    rwa [det_wittBlock, ← hm, ← hW₂'_det, map_mul] at h
  have hsign_ne : quadraticChar F ((-1 : F) ^ m₁) ≠ 0 :=
    quadraticChar_eq_zero_iff.not.mpr (pow_ne_zero m₁ (neg_ne_zero.mpr one_ne_zero))
  have hchiW : quadraticChar F W₁.det = quadraticChar F W₂'.det :=
    mul_left_cancel₀ hsign_ne (hchi₁.symm.trans hchi₂)
  exact (isCongruent_iff_quadraticChar_det_eq hF hW₁_symm hW₁_unit hW₂'_symm hW₂'_unit).mpr hchiW

end WittAndWeil

end Papers.arxiv_2605_23120
