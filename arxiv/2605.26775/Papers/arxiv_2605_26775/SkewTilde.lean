module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The V/L recursion for
   Macdonald's 7th Variation Schur polynomials", arXiv:2605.26775 (arXiv:2605.26775v2),
   https://arxiv.org/abs/2605.26775v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.JacobiTrudi
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Combinatorics.Young.VerticalStrip

import Papers.arxiv_2605_26775.CauchyBinet
import Papers.arxiv_2605_26775.Elementary
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Skew Tilde Polynomials in Macdonald's 7th Variation

This module formalizes the skew tilde elements $\widetilde{S}_{\lambda/\mu}(U)$ from Section 2.2
("The $\widetilde{S}_{\lambda/\mu}$") and the $\mathbf{E}(U)$ minor evaluation from Appendix A.1
of Darij Grinberg, *"The $V/L$ recursion for Macdonald's 7th Variation Schur polynomials"*,
`arXiv:2605.26775v2` (June 1, 2026; dedicated under CC0 1.0), proved under standard Lean axioms.

Over a finite field `F` and a commutative `F`-algebra `A` whose Frobenius endomorphism
`FiniteField.frobeniusAlgHom F A` is bijective, and for a finite-dimensional `F`-subspace
`U ≤ A`, we establish:

1. **Definition and truncation independence**: `seventhSkewTilde F A hφ U lam mu` is defined as
   the determinant of the `r × r` matrix with `(i, j)`-entry
   `φ^{λ_i - i - 1} E_{λ_i - μ_j - i + j}(U)` (in 0-indexed row conventions) at
   `r = max (lam.colLen 0) (mu.colLen 0)`, and is independent of the truncation size `r` whenever
   `lam.colLen 0 ≤ r` and `mu.colLen 0 ≤ r` via Laplace expansion along trailing unit rows.
2. **Diagonal, empty, and functoriality properties**: `seventhSkewTilde F A hφ U lam lam = 1`,
   `seventhSkewTilde F A hφ U ⊥ ⊥ = 1`, and compatibility with `F`-algebra homomorphisms that are
   injective on `U`.
3. **Minor of `seventhEMatrix`**: any `u × u` minor of `seventhEMatrix F A hφ U` indexed by shifted
   row lengths `ν_x - 1 - x` and `λ_y - 1 - y` (for `lam.colLen 0 ≤ u` and `nu.colLen 0 ≤ u`)
   evaluates to `(-1)^{|λ| - |ν|} * seventhSkewTilde F A hφ U lam nu`.
4. **Row-difference vanishing**: `seventhSkewTilde F A hφ U lam mu = 0` unless every row `i`
   satisfies `0 ≤ λ_i - μ_i ≤ dim_F U`; in particular, `seventhSkewTilde F A hφ U lam mu = 0`
   unless `mu ≤ lam`.
5. **Evaluation on a 1-dimensional line**: when `dim_F U = 1`, `seventhSkewTilde F A hφ U lam mu`
   equals `∏_{i : μ_i < λ_i} φ^{λ_i - i - 1}(-π(U))` if `lam / mu` is a vertical strip and `0`
   otherwise, proved via the combinatorial permutation gap lemma on the Leibniz expansion.
6. **Concrete non-vacuity and sharpness witness**: over `ZMod 2` in `MvQPoly 1 (ZMod 2)` on the
   1-dimensional line `U = span {ι(X_0)}`, `(1^2)/(1)` is a vertical strip with nonzero skew tilde
   value `φ^{-1}(ι(X_0)) ≠ 0`, whereas `(2)/⊥` is not a vertical strip and has skew tilde value
   `0`.

## Main declarations

* `Papers.arxiv_2605_26775.seventhSkewTilde`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_def`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_eq_det`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_self`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_bot`,
  `Papers.arxiv_2605_26775.map_seventhSkewTilde`: definition, truncation independence, diagonal
  normalization, and functoriality of $\widetilde{S}_{\lambda/\mu}(U)$.
* `Papers.arxiv_2605_26775.det_submatrix_seventhEMatrix_eq_negOnePow_mul_seventhSkewTilde`:
  signed presentation of $\widetilde{S}_{\lambda/\nu}(U)$ as a minor of $\mathbf{E}(U)$.
* `Papers.arxiv_2605_26775.seventhSkewTilde_eq_zero_unless_rowLen_sub_mem`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_eq_zero_of_not_forall_rowLen_sub_mem`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_eq_zero_of_not_le`: row-strip and non-containment
  vanishing criteria.
* `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range_of_le`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip`,
  `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_eq_ite`: closed-form 1-dimensional
  line evaluation on vertical strips and vanishing off vertical strips.
* `Papers.arxiv_2605_26775.seventhSkewTilde_mvQPoly_zmodTwo_witness`: concrete non-vacuity and
  sharpness witness over `ZMod 2`.

## Source correspondence

* `mcd7frec.tex` (`arXiv:2605.26775v2`), Section 2.2 & Appendix A.1:
  - `\label{eq.Stil=}` and truncation independence ->
    `Papers.arxiv_2605_26775.seventhSkewTilde`,
    `Papers.arxiv_2605_26775.seventhSkewTilde_eq_det`
  - `\label{pf.lem.Stilde.coproduct.8c}` ->
    `Papers.arxiv_2605_26775.det_submatrix_seventhEMatrix_eq_negOnePow_mul_seventhSkewTilde`
  - `\label{lem.Stil.0}` ->
    `Papers.arxiv_2605_26775.seventhSkewTilde_eq_zero_unless_rowLen_sub_mem`,
    `Papers.arxiv_2605_26775.seventhSkewTilde_eq_zero_of_not_forall_rowLen_sub_mem`
  - `\label{eq.Stilde.0ifnotsub}` ->
    `Papers.arxiv_2605_26775.seventhSkewTilde_eq_zero_of_not_le`
  - `\label{lem.Stil.1}` (a) ->
    `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range`,
    `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip`
  - `\label{lem.Stil.1}` (b) ->
    `Papers.arxiv_2605_26775.seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26775

open SeventhVariation Finset Matrix

/-! ### 1. Definition, truncation independence, and minor of `seventhEMatrix` -/

section DefinitionAndMinor

variable (F A : Type*) [Field F] [Fintype F] [CommRing A] [Algebra F A]
variable (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
variable (U : Submodule F A) [Module.Finite F U]

/-- Skew tilde element $\widetilde{S}_{\lambda/\mu}(U) \in A$ in Macdonald's 7th variation,
defined as the determinant of $\bigl(\varphi^{\lambda_i - i - 1}
(E_{\lambda_i - \mu_j - i + j}(U))\bigr)_{i, j \in \mathrm{Fin}\,r}$ (in 0-indexed row
conventions) where `r = max (lam.colLen 0) (mu.colLen 0)`. -/
noncomputable def seventhSkewTilde (lam mu : YoungDiagram) : A :=
  let r := max (lam.colLen 0) (mu.colLen 0)
  (Matrix.of fun i j : Fin r ↦
    (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
      (seventhE F U ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det

/-- Definitional expansion of `seventhSkewTilde`. -/
theorem seventhSkewTilde_def (lam mu : YoungDiagram) :
    seventhSkewTilde F A hφ U lam mu =
      let r := max (lam.colLen 0) (mu.colLen 0)
      (Matrix.of fun i j : Fin r ↦
        (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
          (seventhE F U ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det := by
  rfl

private noncomputable abbrev skewTildeMatrix (r : ℕ) (lam mu : YoungDiagram) :
    Matrix (Fin r) (Fin r) A :=
  Matrix.of fun i j : Fin r ↦
    (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
      (seventhE F U ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))

private lemma det_skewTildeMatrix_succ {lam mu : YoungDiagram} {m : ℕ}
    (hlam : lam.colLen 0 ≤ m) (hmu : mu.colLen 0 ≤ m) :
    (skewTildeMatrix F A hφ U (m + 1) lam mu).det =
      (skewTildeMatrix F A hφ U m lam mu).det := by
  let N := skewTildeMatrix F A hφ U (m + 1) lam mu
  have hlam_m := YoungDiagram.rowLen_eq_zero_of_colLen_le hlam
  have hmu_m := YoungDiagram.rowLen_eq_zero_of_colLen_le hmu
  rw [Matrix.det_succ_row N (Fin.last m), sum_eq_single (Fin.last m)]
  · have hsign : (-1 : A) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; simp
    have hdiag : N (Fin.last m) (Fin.last m) = 1 := by simp [N, Fin.val_last, hlam_m, hmu_m]
    rw [hsign, hdiag, one_mul, one_mul]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [N, Fin.succAbove_last])
  · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hj; have hj' := j'.isLt
    have hzero : N (Fin.last m) j'.castSucc = 0 := by
      simp only [N, skewTildeMatrix, Matrix.of_apply, Fin.val_last, Fin.val_castSucc, hlam_m,
        Nat.cast_zero]; rw [seventhE_neg F U (by omega), map_zero]
    rw [hzero, mul_zero, zero_mul]
  · intro hmem; exact False.elim (hmem (mem_univ _))

/-- **Truncation independence of `seventhSkewTilde`.** For any `r : ℕ` satisfying
`lam.colLen 0 ≤ r` and `mu.colLen 0 ≤ r`, `seventhSkewTilde F A hφ U lam mu` equals the `r × r`
determinant `det (φ^{λ_i - i - 1} E_{λ_i - μ_j - i + j}(U))_{i, j : Fin r}`. -/
theorem seventhSkewTilde_eq_det {lam mu : YoungDiagram} {r : ℕ}
    (hlam : lam.colLen 0 ≤ r) (hmu : mu.colLen 0 ≤ r) :
    seventhSkewTilde F A hφ U lam mu =
      (Matrix.of fun i j : Fin r ↦
        (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
          (seventhE F U ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))).det := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (max_le hlam hmu); clear hlam hmu
  rw [seventhSkewTilde_def]; dsimp only
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, det_skewTildeMatrix_succ F A hφ U
        ((le_max_left _ _).trans (Nat.le_add_right _ d))
        ((le_max_right _ _).trans (Nat.le_add_right _ d)), ih]

/-- Diagonal normalization $\widetilde{S}_{\lambda/\lambda}(U) = 1$: when `lam = mu`, the defining
matrix is upper-unitriangular with ones on the diagonal. -/
@[simp, grind =]
theorem seventhSkewTilde_self (lam : YoungDiagram) :
    seventhSkewTilde F A hφ U lam lam = 1 := by
  rw [seventhSkewTilde_def]; dsimp only
  refine (Matrix.det_of_isUpperTriangular ?_).trans (prod_eq_one fun i _ ↦ by simp)
  intro i j hij; have hj_lt : (j : ℕ) < (i : ℕ) := hij; have := lam.rowLen_anti j i hj_lt.le
  simp only [Matrix.of_apply]; rw [seventhE_neg F U (by omega), map_zero]

/-- On the empty Young diagram `⊥`, `seventhSkewTilde F A hφ U ⊥ ⊥ = 1`. -/
@[grind =]
theorem seventhSkewTilde_bot : seventhSkewTilde F A hφ U ⊥ ⊥ = 1 :=
  seventhSkewTilde_self F A hφ U ⊥

/-- **Signed presentation of `seventhSkewTilde` as a minor of `seventhEMatrix`.** If `lam` and `nu`
have at most `u` rows (`lam.colLen 0 ≤ u` and `nu.colLen 0 ≤ u`), the `u × u` minor of
`seventhEMatrix F A hφ U` on row indices `nu.rowLen x - 1 - x` and column indices
`lam.rowLen y - 1 - y` equals `(-1)^{|lam| - |nu|} * seventhSkewTilde F A hφ U lam nu`. -/
theorem det_submatrix_seventhEMatrix_eq_negOnePow_mul_seventhSkewTilde
    {lam nu : YoungDiagram} {u : ℕ} (hlam : lam.colLen 0 ≤ u) (hnu : nu.colLen 0 ≤ u) :
    ((seventhEMatrix F A hφ U).submatrix
      (fun x : Fin u ↦ (nu.rowLen x : ℤ) - 1 - (x : ℤ))
      (fun y : Fin u ↦ (lam.rowLen y : ℤ) - 1 - (y : ℤ))).det =
      (Int.negOnePow ((lam.card : ℤ) - (nu.card : ℤ)) : A) *
        seventhSkewTilde F A hφ U lam nu := by
  let C : Matrix (Fin u) (Fin u) A :=
    Matrix.of fun i j : Fin u ↦
      (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
        (seventhE F U ((lam.rowLen i : ℤ) - (nu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)))
  have htr :
      (((seventhEMatrix F A hφ U).submatrix
        (fun x : Fin u ↦ (nu.rowLen x : ℤ) - 1 - (x : ℤ))
        (fun y : Fin u ↦ (lam.rowLen y : ℤ) - 1 - (y : ℤ)))).transpose =
      Matrix.of fun i j : Fin u ↦
        (Int.negOnePow ((lam.rowLen i : ℤ) - (nu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)) : A) *
          C i j := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, seventhEMatrix_apply,
      Matrix.of_apply, C]
    have hdiff :
        ((lam.rowLen i : ℤ) - 1 - (i : ℤ)) - ((nu.rowLen j : ℤ) - 1 - (j : ℤ)) =
          (lam.rowLen i : ℤ) - (nu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ) := by ring
    have hexp : (lam.rowLen i : ℤ) - 1 - (i : ℤ) = (lam.rowLen i : ℤ) - (i : ℤ) - 1 := by ring
    rw [hdiff, hexp]
  rw [← Matrix.det_transpose, htr, det_neg_one_pow_partition_scale lam nu hlam hnu C,
    ← seventhSkewTilde_eq_det F A hφ U hlam hnu]

end DefinitionAndMinor

/-- Functoriality of `seventhSkewTilde` under an `F`-algebra homomorphism `ψ : A →ₐ[F] B` between
Frobenius-bijective `F`-algebras that is injective on `U`. -/
theorem map_seventhSkewTilde {F A B : Type*} [Field F] [Fintype F] [CommRing A] [Algebra F A]
    [CommRing B] [Algebra F B] (hφA : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (hφB : Function.Bijective (FiniteField.frobeniusAlgHom F B)) (ψ : A →ₐ[F] B)
    (U : Submodule F A) [Module.Finite F U] (hψ : Set.InjOn ψ U) (lam mu : YoungDiagram) :
    ψ (seventhSkewTilde F A hφA U lam mu) =
      seventhSkewTilde F B hφB (U.map ψ.toLinearMap) lam mu := by
  rw [seventhSkewTilde_def, seventhSkewTilde_def]
  dsimp only
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    map_frobeniusAlgEquiv_zpow hφA hφB ψ, map_seventhE F ψ U hψ]

/-! ### 2. Row-difference and non-containment vanishing -/

section Vanishing

variable (F A : Type*) [Field F] [Fintype F] [CommRing A] [Algebra F A]
variable (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
variable (U : Submodule F A) [Module.Finite F U]

/-- **Row-difference vanishing of `seventhSkewTilde` (existential form).** If some row `i : ℕ`
satisfies `lam.rowLen i - mu.rowLen i < 0` or `dim_F U < lam.rowLen i - mu.rowLen i`, then
`seventhSkewTilde F A hφ U lam mu = 0`. -/
theorem seventhSkewTilde_eq_zero_unless_rowLen_sub_mem {lam mu : YoungDiagram}
    (h : ∃ i : ℕ, (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) < 0 ∨
      (Module.finrank F U : ℤ) < (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ)) :
    seventhSkewTilde F A hφ U lam mu = 0 := by
  obtain ⟨i₀, hi₀⟩ := h
  let r := max (max (lam.colLen 0) (mu.colLen 0)) (i₀ + 1)
  have hlam_r : lam.colLen 0 ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hmu_r : mu.colLen 0 ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hi₀_lt : i₀ < r := Nat.lt_of_succ_le (le_max_right _ _)
  let k : Fin r := ⟨i₀, hi₀_lt⟩
  have hunion : Finset.Iic k ∪ Finset.Ici k = Finset.univ := by ext x; simp [le_total]
  have hinter : Finset.Iic k ∩ Finset.Ici k = {k} := by ext x; simp [le_antisymm_iff]
  have hcard_le_ge : r < (Finset.Iic k).card + (Finset.Ici k).card := by
    rw [← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]; omega
  rw [seventhSkewTilde_eq_det F A hφ U hlam_r hmu_r]
  rcases hi₀ with hneg | hgt
  · refine det_eq_zero_of_submatrix_eq_zero _ (Finset.Ici k) (Finset.Iic k) (by omega)
      fun i hi j hj ↦ ?_
    have hik : k ≤ i := Finset.mem_Ici.mp hi
    have hjk : j ≤ k := Finset.mem_Iic.mp hj
    have hlam_i := lam.rowLen_anti i₀ i hik
    have hmu_j := mu.rowLen_anti j i₀ hjk
    simp only [Matrix.of_apply]; rw [seventhE_neg F U (by omega), map_zero]
  · refine det_eq_zero_of_submatrix_eq_zero _ (Finset.Iic k) (Finset.Ici k) hcard_le_ge
      fun i hi j hj ↦ ?_
    have hik : i ≤ k := Finset.mem_Iic.mp hi
    have hjk : k ≤ j := Finset.mem_Ici.mp hj
    have hlam_i := lam.rowLen_anti i i₀ hik
    have hmu_j := mu.rowLen_anti i₀ j hjk
    simp only [Matrix.of_apply]; rw [seventhE_of_finrank_lt F U (by omega), map_zero]

/-- **Row-difference vanishing of `seventhSkewTilde` (negated universal form).** Unless every row
`i : ℕ` satisfies `0 ≤ lam.rowLen i - mu.rowLen i ≤ dim_F U`, we have
`seventhSkewTilde F A hφ U lam mu = 0`. -/
theorem seventhSkewTilde_eq_zero_of_not_forall_rowLen_sub_mem {lam mu : YoungDiagram}
    (h : ¬ ∀ i : ℕ, 0 ≤ (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) ∧
      (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) ≤ (Module.finrank F U : ℤ)) :
    seventhSkewTilde F A hφ U lam mu = 0 := by
  push Not at h; obtain ⟨i, hi⟩ := h
  refine seventhSkewTilde_eq_zero_unless_rowLen_sub_mem F A hφ U ⟨i, ?_⟩
  by_cases h0 : 0 ≤ (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ)
  · exact Or.inr (hi h0)
  · exact Or.inl (lt_of_not_ge h0)

/-- **Non-containment vanishing of `seventhSkewTilde`.** If `¬ mu ≤ lam`, then
`seventhSkewTilde F A hφ U lam mu = 0`. -/
theorem seventhSkewTilde_eq_zero_of_not_le {lam mu : YoungDiagram} (h : ¬ mu ≤ lam) :
    seventhSkewTilde F A hφ U lam mu = 0 := by
  rw [YoungDiagram.le_iff_forall_rowLen_le] at h; push Not at h; obtain ⟨i, hi⟩ := h
  exact seventhSkewTilde_eq_zero_unless_rowLen_sub_mem F A hφ U ⟨i, Or.inl (by omega)⟩

end Vanishing

/-! ### 3. Evaluation of `seventhSkewTilde` on a 1-dimensional line -/

private lemma seventhE_eq_zero_of_finrank_eq_one {F A : Type*} [Field F] [Finite F] [CommRing A]
    [Algebra F A] (U : Submodule F A) [Module.Finite F U] (hU : Module.finrank F U = 1) {r : ℤ}
    (hr : ¬ (0 ≤ r ∧ r ≤ 1)) : seventhE F U r = 0 := by
  by_cases h0 : r < 0
  · exact seventhE_neg F U h0
  · refine seventhE_of_finrank_lt F U (by rw [hU]; omega)

section OneDimensionalLine

variable (F A : Type*) [Field F] [Fintype F] [CommRing A] [Algebra F A]
variable (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
variable (U : Submodule F A) [Module.Finite F U]

/-- **1-dimensional line vanishing off vertical strips.** If `dim_F U = 1` and `lam / mu` is not a
vertical strip (`¬ lam.IsVerticalStrip mu`), then `seventhSkewTilde F A hφ U lam mu = 0`. -/
theorem seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip
    (hU : Module.finrank F U = 1) {lam mu : YoungDiagram} (hnvs : ¬ lam.IsVerticalStrip mu) :
    seventhSkewTilde F A hφ U lam mu = 0 := by
  refine seventhSkewTilde_eq_zero_of_not_forall_rowLen_sub_mem F A hφ U fun hall ↦ hnvs ?_
  rw [YoungDiagram.isVerticalStrip_iff]; intro i
  have hi := hall i; rw [hU] at hi; omega

/-- **1-dimensional line evaluation on a vertical strip (`Finset.range n` form).** If `dim_F U = 1`,
`lam.IsVerticalStrip mu`, and `lam.colLen 0 ≤ n`, then `seventhSkewTilde F A hφ U lam mu` equals
`∏ i ∈ (Finset.range n).filter (fun i ↦ mu.rowLen i < lam.rowLen i),
  φ^{lam.rowLen i - i - 1}(-π(U))`. -/
theorem seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range_of_le
    (hU : Module.finrank F U = 1) {lam mu : YoungDiagram} (hvs : lam.IsVerticalStrip mu)
    {n : ℕ} (hn : lam.colLen 0 ≤ n) :
    seventhSkewTilde F A hφ U lam mu =
      ∏ i ∈ (Finset.range n).filter (fun i ↦ mu.rowLen i < lam.rowLen i),
        (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
          (- nonzeroProd F U) := by
  have hmu_n : mu.colLen 0 ≤ n := (YoungDiagram.colLen_le_of_le hvs.le 0).trans hn
  let α : Fin n → ℤ := fun i ↦ (lam.rowLen i : ℤ) - (i : ℤ)
  let β : Fin n → ℤ := fun i ↦ (mu.rowLen i : ℤ) - (i : ℤ)
  have hα : StrictAnti α := fun i j hij ↦ by
    have hij' : (i : ℕ) < (j : ℕ) := hij; have := lam.rowLen_anti i j hij'.le; dsimp [α]; omega
  have hβ : StrictAnti β := fun i j hij ↦ by
    have hij' : (i : ℕ) < (j : ℕ) := hij; have := mu.rowLen_anti i j hij'.le; dsimp [β]; omega
  have hαβ : ∀ i : Fin n, 0 ≤ α i - β i ∧ α i - β i ≤ 1 := fun i ↦ by
    have := hvs.rowLen_le i; have := hvs.rowLen_le_succ i; dsimp [α, β]; omega
  rw [seventhSkewTilde_eq_det F A hφ U hn hmu_n, Matrix.det_apply',
    sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, Matrix.of_apply]
    simp_rw [show ∀ i : Fin n, (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) - (i : ℤ) + (i : ℤ) =
        (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) from fun _ ↦ by ring]
    rw [Fin.prod_univ_eq_prod_range
      (fun i : ℕ ↦ (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
        (seventhE F U ((lam.rowLen i : ℤ) - (mu.rowLen i : ℤ)))) n,
      ← prod_filter_mul_prod_filter_not (Finset.range n) (fun i ↦ mu.rowLen i < lam.rowLen i)]
    have hrest : ∏ i ∈ (Finset.range n).filter (fun i ↦ ¬ mu.rowLen i < lam.rowLen i),
        (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
          (seventhE F U ((lam.rowLen i : ℤ) - (mu.rowLen i : ℤ))) = 1 :=
      prod_eq_one fun i hi ↦ by
        have hnotlt := (mem_filter.mp hi).2; have hle := hvs.rowLen_le i
        rw [show (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) = 0 by omega, seventhE_zero, map_one]
    rw [hrest, mul_one]
    refine prod_congr rfl fun i hi ↦ ?_
    have hlt := (mem_filter.mp hi).2; have hsucc := hvs.rowLen_le_succ i
    rw [show (lam.rowLen i : ℤ) - (mu.rowLen i : ℤ) = 1 by omega,
      seventhE_one_of_finrank_eq_one F hU]
  · intro σ _ hσ
    have hσ_symm : σ.symm ≠ 1 := fun h1 ↦ hσ <| Equiv.ext fun x ↦ by
      have hx := congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ (σ x)) h1
      simpa using hx.symm
    obtain ⟨i, hi⟩ := exists_not_sub_mem_unit_interval_of_perm_ne_one hα hβ hαβ hσ_symm
    have hprod : (∏ j : Fin n,
        (Matrix.of fun a b : Fin n ↦
          (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen a : ℤ) - (a : ℤ) - 1))
            (seventhE F U ((lam.rowLen a : ℤ) - (mu.rowLen b : ℤ) - (a : ℤ) + (b : ℤ))))
          (σ j) j) = 0 := by
      refine prod_eq_zero (mem_univ (σ.symm i)) ?_
      simp only [Equiv.apply_symm_apply, Matrix.of_apply]
      rw [show (lam.rowLen i : ℤ) - (mu.rowLen (σ.symm i) : ℤ) - (i : ℤ) + (σ.symm i : ℤ) =
          α i - β (σ.symm i) by dsimp [α, β]; ring,
        seventhE_eq_zero_of_finrank_eq_one U hU hi, map_zero]
    rw [hprod, mul_zero]
  · intro hmem; exact False.elim (hmem (mem_univ 1))

/-- **1-dimensional line evaluation on a vertical strip (`Finset.range (lam.colLen 0)` form).**
If `dim_F U = 1` and `lam.IsVerticalStrip mu`, then
`seventhSkewTilde F A hφ U lam mu = ∏ i ∈ (Finset.range (lam.colLen 0)).filter
(fun i ↦ mu.rowLen i < lam.rowLen i), φ^{lam.rowLen i - i - 1}(-π(U))`. -/
theorem seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range
    (hU : Module.finrank F U = 1) {lam mu : YoungDiagram} (hvs : lam.IsVerticalStrip mu) :
    seventhSkewTilde F A hφ U lam mu =
      ∏ i ∈ (Finset.range (lam.colLen 0)).filter (fun i ↦ mu.rowLen i < lam.rowLen i),
        (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
          (- nonzeroProd F U) :=
  seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range_of_le F A hφ U hU hvs le_rfl

/-- **1-dimensional line evaluation on a vertical strip (`finprod` form).** If `dim_F U = 1` and
`lam.IsVerticalStrip mu`, then `seventhSkewTilde F A hφ U lam mu` equals the conditional product
`∏ᶠ (i : ℕ) (_ : mu.rowLen i < lam.rowLen i), φ^{lam.rowLen i - i - 1}(-π(U))`. -/
theorem seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip
    (hU : Module.finrank F U = 1) {lam mu : YoungDiagram} (hvs : lam.IsVerticalStrip mu) :
    seventhSkewTilde F A hφ U lam mu =
      ∏ᶠ (i : ℕ) (_ : mu.rowLen i < lam.rowLen i),
        (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
          (- nonzeroProd F U) := by
  rw [seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range F A hφ U hU hvs]
  symm; refine finprod_cond_eq_prod_of_cond_iff _ fun {i} _ ↦ ?_
  rw [mem_filter, mem_range]; refine ⟨fun hlt ↦ ⟨?_, hlt⟩, fun h ↦ h.2⟩
  by_contra hge
  have hzero := YoungDiagram.rowLen_eq_zero_of_colLen_le (le_of_not_gt hge); omega

/-- **Combined 1-dimensional line evaluation.** For any Young diagrams `lam` and `mu` and any line
`U` (`dim_F U = 1`), `seventhSkewTilde F A hφ U lam mu` equals the product over rows with
`mu.rowLen i < lam.rowLen i` when `lam.IsVerticalStrip mu` and `0` otherwise. -/
theorem seventhSkewTilde_of_finrank_eq_one_eq_ite
    (hU : Module.finrank F U = 1) (lam mu : YoungDiagram) :
    seventhSkewTilde F A hφ U lam mu =
      by
        classical
        exact if lam.IsVerticalStrip mu then
          ∏ i ∈ (Finset.range (lam.colLen 0)).filter (fun i ↦ mu.rowLen i < lam.rowLen i),
            (frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
              (- nonzeroProd F U)
        else 0 := by
  classical
  by_cases hvs : lam.IsVerticalStrip mu
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvs h]
    exact seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range F A hφ U hU hvs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvs]
    exact seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip F A hφ U hU hvs

end OneDimensionalLine

/-! ### 4. Concrete non-vacuity and sharpness witness over `ZMod 2` -/

section Witness

/-- **Concrete 1-dimensional line non-vacuity and vertical-strip sharpness witness over `ZMod 2`.**
In `MvQPoly 1 (ZMod 2)` with `x_0 = ι(X_0)` and the 1-dimensional line
`U = span_{ZMod 2} {x_0}`:
1. `Module.finrank (ZMod 2) U = 1`;
2. `(YoungDiagram.rectangle 2 1).IsVerticalStrip (YoungDiagram.rectangle 1 1)`;
3. `seventhSkewTilde` on `(YoungDiagram.rectangle 2 1) / (YoungDiagram.rectangle 1 1)` evaluates
   to `φ^{-1}(x_0) ≠ 0`;
4. `¬ (YoungDiagram.rectangle 1 2).IsVerticalStrip ⊥` and `seventhSkewTilde` on
   `(YoungDiagram.rectangle 1 2) / ⊥` vanishes. -/
theorem seventhSkewTilde_mvQPoly_zmodTwo_witness :
    let hφ := bijective_frobeniusAlgHom_mvQPoly 1 (ZMod 2)
    let x₀ : MvQPoly 1 (ZMod 2) := mvPolynomialToMvQPoly 1 (ZMod 2) (MvPolynomial.X 0)
    let U : Submodule (ZMod 2) (MvQPoly 1 (ZMod 2)) := Submodule.span (ZMod 2) {x₀}
    Module.finrank (ZMod 2) U = 1 ∧
      (YoungDiagram.rectangle 2 1).IsVerticalStrip (YoungDiagram.rectangle 1 1) ∧
      seventhSkewTilde (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U
        (YoungDiagram.rectangle 2 1) (YoungDiagram.rectangle 1 1) =
          (frobeniusAlgEquiv (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ ^ (-1 : ℤ)) x₀ ∧
      seventhSkewTilde (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U
        (YoungDiagram.rectangle 2 1) (YoungDiagram.rectangle 1 1) ≠ 0 ∧
      ¬ (YoungDiagram.rectangle 1 2).IsVerticalStrip ⊥ ∧
      seventhSkewTilde (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U
        (YoungDiagram.rectangle 1 2) ⊥ = 0 := by
  let hφ := bijective_frobeniusAlgHom_mvQPoly 1 (ZMod 2)
  let x₀ : MvQPoly 1 (ZMod 2) := mvPolynomialToMvQPoly 1 (ZMod 2) (MvPolynomial.X 0)
  let U : Submodule (ZMod 2) (MvQPoly 1 (ZMod 2)) := Submodule.span (ZMod 2) {x₀}
  have hx₀ : x₀ ≠ 0 := fun h0 ↦
    MvPolynomial.X_ne_zero (0 : Fin 1)
      (mvPolynomialToMvQPoly_injective 1 (ZMod 2)
        (h0.trans (map_zero (mvPolynomialToMvQPoly 1 (ZMod 2))).symm))
  have hdim : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hx₀
  have hvs : (YoungDiagram.rectangle 2 1).IsVerticalStrip (YoungDiagram.rectangle 1 1) := by
    rw [YoungDiagram.isVerticalStrip_iff]; intro i; simp only [YoungDiagram.rowLen_rectangle]
    split_ifs <;> omega
  have hfilter :
      (Finset.range ((YoungDiagram.rectangle 2 1).colLen 0)).filter
        (fun i ↦ (YoungDiagram.rectangle 1 1).rowLen i <
          (YoungDiagram.rectangle 2 1).rowLen i) = {1} := by
    ext i
    simp only [mem_filter, mem_range, YoungDiagram.colLen_rectangle_eq_ite, Nat.zero_lt_one,
      ↓reduceIte, YoungDiagram.rowLen_rectangle, mem_singleton]
    split_ifs <;> omega
  have hcard : Nat.card (ZMod 2) - 1 = 1 := by rw [Nat.card_zmod]
  have hneg_pi : - nonzeroProd (ZMod 2) U = x₀ := by
    rw [nonzeroProd_span_singleton_eq (ZMod 2) hx₀, neg_neg, hcard, pow_one]
  have heval :
      seventhSkewTilde (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U
        (YoungDiagram.rectangle 2 1) (YoungDiagram.rectangle 1 1) =
          (frobeniusAlgEquiv (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ ^ (-1 : ℤ)) x₀ := by
    rw [seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range
      (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U hdim hvs, hfilter, prod_singleton, hneg_pi]
    simp only [YoungDiagram.rowLen_rectangle, show (1 : ℕ) < 2 by decide, ↓reduceIte, Nat.cast_one]
    norm_num
  have hne :
      seventhSkewTilde (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U
        (YoungDiagram.rectangle 2 1) (YoungDiagram.rectangle 1 1) ≠ 0 := by
    rw [heval]
    exact fun h0 ↦
      hx₀ ((frobeniusAlgEquiv (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ ^ (-1 : ℤ)).injective
        (h0.trans (map_zero _).symm))
  have hnvs : ¬ (YoungDiagram.rectangle 1 2).IsVerticalStrip ⊥ := by
    intro h
    have h0 := h.rowLen_le_succ 0
    simp only [YoungDiagram.rowLen_rectangle, Nat.zero_lt_one, ↓reduceIte,
      YoungDiagram.rowLen_bot] at h0
    omega
  have hzero :
      seventhSkewTilde (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U (YoungDiagram.rectangle 1 2) ⊥ = 0 :=
    seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip
      (ZMod 2) (MvQPoly 1 (ZMod 2)) hφ U hdim hnvs
  exact ⟨hdim, hvs, heval, hne, hnvs, hzero⟩

end Witness

end Papers.arxiv_2605_26775
