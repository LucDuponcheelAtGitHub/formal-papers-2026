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
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2605_26775.SkewTilde

import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.Coproduct
import Papers.arxiv_2605_26775.CauchyBinet
import Papers.arxiv_2605_26775.Elementary
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Skew and Straight $V \sslash L$ Recursions in Macdonald's 7th Variation

This module formalizes the internal-quotient skew tilde coproduct formula, the Pieri-type strip
expansion across a 1-dimensional line, the main skew $V \sslash L$ recursion, the perfect-closure
constructions, and the unconditional straight $V \sslash L$ recursion (Macdonald's conjecture
`(7.25 ?)`) from Darij Grinberg, *"The $V/L$ recursion for Macdonald's 7th Variation Schur
polynomials"*, `arXiv:2605.26775v2` (June 1, 2026; dedicated under CC0 1.0), proved under standard
Lean axioms.

Specifically, over a finite field `F` and an integral domain `A` over `F`, we establish:

1. **Skew tilde coproduct across internal quotients**: when Frobenius is bijective on `A` and
   `U ≤ V` are finite-dimensional `F`-subspaces of `A`,
   `S_{λ/μ}(V // U) = ∑_ν (-1)^{|λ| - |ν|} S_{ν/μ}(V) · φ^{dim(V/U)}(S̃_{λ/ν}(U))`.
2. **Vertical-strip Pieri expansion across a spanned line**: defining `qStripExp F n lam nu` for a
   vertical strip `lam / nu`, for `l ∈ V \ {0}` and `L = span_F {l}` with `dim_F V = n` and
   `lam.colLen 0 < n`, `mu.colLen 0 < n`,
   `S_{λ/μ}(V // L) = ∑_{λ/ν vertical strip} (-1)^{|λ| - |ν|} l^{q(λ, ν)} S_{ν/μ}(V)`.
3. **Skew $V \sslash L$ recursion**: when Frobenius is bijective on the integral domain `A` and
   `lam.colLen 0 < dim_F V`, `mu.colLen 0 < dim_F V`,
   `S_{λ/μ}(V) = ∑_{L ⊆ V line} S_{λ/μ}(V // L)`.
4. **Perfect-closure constructions**: `MvQPoly n F` and `ColimitFrobPerfection F A` properties
   embedding commutative `F`-algebras with injective Frobenius into Frobenius-bijective extensions
   while preserving `IsDomain`.
5. **Functoriality and Macdonald's straight $V \sslash L$ recursion**: for any integral domain `A`
   over a finite field `F` (without assuming Frobenius surjectivity), any finite-dimensional
   `F`-subspace `V ≤ A`, and any partition `lam` with `lam.colLen 0 < dim_F V`,
   `S_λ(V) = ∑_{L ⊆ V line} S_λ(V // L)`.
6. **Non-vacuity and sharpness witnesses**: non-vacuous evaluation over `ZMod 2` inside
   `MvPolynomial (Fin 2) (ZMod 2)` (where Frobenius is not surjective) at `lam = (1)` and boundary
   sharpness at `lam = (1^2)` (`colLen 0 = 2 = dim V`), where the line sum vanishes while
   `S_{(1^2)}(V) ≠ 0`.

## Main declarations

* `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_eq_sum_Iic`,
  `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_eq_finsum_finrank_internalQuotient`,
  `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_eq_finsum`: internal-quotient skew
  tilde coproduct formula.
* `Papers.arxiv_2605_26775.qStripExp`, `Papers.arxiv_2605_26775.qStripExp_def`,
  `Papers.arxiv_2605_26775.qStripExp_self`, `Papers.arxiv_2605_26775.qStripExp_eq_finsum`:
  vertical-strip Frobenius power exponent.
* `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_span_eq_sum`,
  `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_span_eq_finsum`: vertical-strip
  expansion of `S_{λ/μ}(V // span {l})`.
* `Papers.arxiv_2605_26775.seventhSkewSchur_eq_finsum_projectivization`,
  `Papers.arxiv_2605_26775.seventhSkewSchur_eq_finsum_lines`: skew $V \sslash L$ recursion.
* `Papers.arxiv_2605_26775.mvQPoly_perfectClosure_properties`,
  `Papers.arxiv_2605_26775.colimitFrobPerfection_properties`,
  `Papers.arxiv_2605_26775.colimitFrobPerfection_mvPolynomial_equiv_mvQPoly`: perfect-closure
  embeddings and domain preservation.
* `Papers.arxiv_2605_26775.map_seventhSchur_of_injOn`,
  `Papers.arxiv_2605_26775.internalQuotient_map_linearEquiv`,
  `Papers.arxiv_2605_26775.internalQuotient_map_linearEquiv_def`,
  `Papers.arxiv_2605_26775.internalQuotient_map_linearEquiv_apply`: functoriality of `S_λ` and
  internal quotients along injective-on-subspace `F`-algebra morphisms.
* `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_projectivization`,
  `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_lines`: unconditional straight $V \sslash L$
  recursion over any integral domain.
* `Papers.arxiv_2605_26775.seventhSchur_mvPolynomial_zmodTwo_witness`,
  `Papers.arxiv_2605_26775.seventhSchur_finsum_projectivization_sharpness_witness`: non-vacuity
  and boundary sharpness witnesses over `ZMod 2`.

## Source correspondence

* `mcd7frec.tex` (`arXiv:2605.26775v2`):
  - `\label{thm.7.25}` (Section 1.3 & Appendix A.2) ->
    `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_projectivization`,
    `Papers.arxiv_2605_26775.seventhSchur_eq_finsum_lines`
  - `\label{rmk.phi-bij.1}` (Section 1.4) ->
    `Papers.arxiv_2605_26775.mvQPoly_perfectClosure_properties`,
    `Papers.arxiv_2605_26775.colimitFrobPerfection_properties`,
    `Papers.arxiv_2605_26775.colimitFrobPerfection_mvPolynomial_equiv_mvQPoly`
  - `\label{thm.skew-V/L}` (Sections 1.5 & 2.3) ->
    `Papers.arxiv_2605_26775.seventhSkewSchur_eq_finsum_projectivization`,
    `Papers.arxiv_2605_26775.seventhSkewSchur_eq_finsum_lines`
  - `\label{lem.Stilde.coproduct}` (`\label{eq.Stilde.coproduct}`, Section 2.2 & Appendix A.1) ->
    `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_eq_sum_Iic`,
    `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_eq_finsum`,
  `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_eq_finsum_finrank_internalQuotient`
  - `\label{lem.SlamVL-ie}` (Section 2.3) ->
    `Papers.arxiv_2605_26775.qStripExp`,
    `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_span_eq_sum`,
    `Papers.arxiv_2605_26775.seventhSkewSchur_internalQuotient_span_eq_finsum`
  - `\label{lem.funcS}` (Appendix A.2) ->
    `Papers.arxiv_2605_26775.map_seventhSchur_of_injOn`
  - `\label{lem.func//}` (Appendix A.2) ->
    `Papers.arxiv_2605_26775.internalQuotient_map_linearEquiv`,
    `Papers.arxiv_2605_26775.internalQuotient_map_linearEquiv_apply`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26775

open SeventhVariation Finset Matrix MvPolynomial

/-! ### 1. Skew tilde coproduct across internal quotients -/

section SkewTildeCoproduct

private lemma strictAnti_add_val_anti {u : ℕ} {g : Fin u → ℤ} (hg : StrictAnti g) :
    Antitone fun k : Fin u ↦ g k + (k : ℤ) := by
  have hstep : ∀ (d : ℕ) (a b : Fin u), (b : ℕ) - (a : ℕ) = d → (a : ℕ) ≤ (b : ℕ) →
      g b + (b : ℤ) ≤ g a + (a : ℤ) := fun d ↦ by
    induction d with
    | zero => intro a b hd hab; obtain rfl : a = b := Fin.ext (by omega); exact le_rfl
    | succ d ih =>
        intro a b hd hab; let c : Fin u := ⟨a.1 + 1, by omega⟩
        have hc_val : (c : ℕ) = (a : ℕ) + 1 := rfl
        have hgc : g c + 1 ≤ g a := hg (Nat.lt_succ_self a.1)
        have hih : g b + (b : ℤ) ≤ g c + (c : ℤ) := ih c b (by omega) (by omega)
        omega
  exact fun a b hab ↦ hstep ((b : ℕ) - (a : ℕ)) a b rfl hab

private lemma internalQuotient_congr {F A : Type*} [Field F] [Finite F] [CommRing A] [Algebra F A]
    {V₁ V₂ U₁ U₂ : Submodule F A} [Module.Finite F U₁] [Module.Finite F U₂]
    (hV : V₁ = V₂) (hU : U₁ = U₂) :
    internalQuotient F V₁ U₁ = internalQuotient F V₂ U₂ := by
  subst hV; subst hU; rfl

private lemma seventhSkewSchur_congr {F A : Type*} [Field F] [Fintype F] [CommRing A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {W₁ W₂ : Submodule F A} [Module.Finite F W₁] [Module.Finite F W₂] (hW : W₁ = W₂)
    (lam mu : YoungDiagram) :
    seventhSkewSchur F A hφ W₁ lam mu = seventhSkewSchur F A hφ W₂ lam mu := by
  subst hW; rfl

private lemma seventhSchur_congr_subspace {F A : Type*} [Field F] [Finite F] [CommRing A]
    [Algebra F A] {W₁ W₂ : Submodule F A} [Module.Finite F W₁] [Module.Finite F W₂] (hW : W₁ = W₂)
    (lam : YoungDiagram) :
    seventhSchur F W₁ lam = seventhSchur F W₂ lam := by
  subst hW; rfl

private lemma seventhSkewSchur_internalQuotient_eq_sum_of_colLen_le
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V] (hUV : U ≤ V)
    {lam mu : YoungDiagram} {u : ℕ} (hlam : lam.colLen 0 ≤ u) (hmu : mu.colLen 0 ≤ u) :
    seventhSkewSchur F A hφ (internalQuotient F V U) lam mu =
      ∑ nu ∈ @Finset.filter _ (fun nu ↦ mu ≤ nu) (fun _ ↦ Classical.propDecidable _)
        lam.finite_Iic.toFinset,
        (-1 : A) ^ (lam.card - nu.card) *
          seventhSkewSchur F A hφ V nu mu *
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
            (seventhSkewTilde F A hφ U lam nu) := by
  classical
  set Q := internalQuotient F V U
  let ψ : A ≃ₐ[F] A := frobeniusAlgEquiv F A hφ ^ (Module.finrank F Q : ℤ)
  let HV : Matrix ℤ ℤ A := seventhHMatrix F A hφ V
  let EU' : Matrix ℤ ℤ A := (seventhEMatrix F A hφ U).map ⇑ψ
  have hHV : ∀ x y : ℤ, y < x → HV x y = 0 := fun _ _ h ↦
    isUpperTriangular_seventhHMatrix F A hφ V h
  have hEU' : ∀ x y : ℤ, y < x → EU' x y = 0 := fun x y h ↦ by
    simp only [EU', Matrix.map_apply]; rw [isUpperTriangular_seventhEMatrix F A hφ U h, map_zero]
  let iIdx : Fin u → ℤ := fun x ↦ (mu.rowLen x : ℤ) - 1 - (x : ℤ)
  let jIdx : Fin u → ℤ := fun y ↦ (lam.rowLen y : ℤ) - 1 - (y : ℤ)
  have hi : StrictAnti iIdx := fun a b hab ↦ by
    have hab' : (a : ℕ) < (b : ℕ) := hab; have := mu.rowLen_anti a b hab'.le; dsimp [iIdx]; omega
  have hj : StrictAnti jIdx := fun a b hab ↦ by
    have hab' : (a : ℕ) < (b : ℕ) := hab; have := lam.rowLen_anti a b hab'.le; dsimp [jIdx]; omega
  have hHQ_eq : seventhHMatrix F A hφ Q = triMul HV EU' := by
    rw [seventhHMatrix_internalQuotient F A hφ hUV]; ext x y; rfl
  rw [← det_submatrix_seventhHMatrix_eq_seventhSkewSchur F A hφ Q hlam hmu, hHQ_eq,
    det_submatrix_triMul_upperTriangular HV EU' hHV hEU' iIdx jIdx hi hj]
  symm; refine Finset.sum_bij
    (fun nu _ ↦ fun k : Fin u ↦ (nu.rowLen k : ℤ) - 1 - (k : ℤ)) ?_ ?_ ?_ ?_
  · intro nu hnu
    have hnl : nu ≤ lam := (Set.Finite.mem_toFinset _).mp (mem_filter.mp hnu).1
    have hmn : mu ≤ nu := (mem_filter.mp hnu).2
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun k ↦ Finset.mem_Icc.mpr ?_, fun a b hab ↦ ?_⟩
    · have := YoungDiagram.rowLen_le_of_le hmn k; have := YoungDiagram.rowLen_le_of_le hnl k
      dsimp [iIdx, jIdx]; omega
    · have hab' : (a : ℕ) < (b : ℕ) := hab; have := nu.rowLen_anti a b hab'.le; dsimp only; omega
  · intro nu₁ hnu₁ nu₂ hnu₂ heq
    have hnl₁ : nu₁ ≤ lam := (Set.Finite.mem_toFinset _).mp (mem_filter.mp hnu₁).1
    have hnl₂ : nu₂ ≤ lam := (Set.Finite.mem_toFinset _).mp (mem_filter.mp hnu₂).1
    have hcol₁ : nu₁.colLen 0 ≤ u := (YoungDiagram.colLen_le_of_le hnl₁ 0).trans hlam
    have hcol₂ : nu₂.colLen 0 ≤ u := (YoungDiagram.colLen_le_of_le hnl₂ 0).trans hlam
    have hrow : ∀ r : ℕ, nu₁.rowLen r = nu₂.rowLen r := fun r ↦ by
      by_cases hr : r < u
      · have hk := congrFun heq ⟨r, hr⟩; dsimp only at hk; omega
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol₁.trans (not_lt.mp hr)),
          YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol₂.trans (not_lt.mp hr))]
    exact le_antisymm
      (YoungDiagram.le_of_forall_rowLen_le fun r ↦ (hrow r).le)
      (YoungDiagram.le_of_forall_rowLen_le fun r ↦ (hrow r).ge)
  · intro g hg; rw [mem_filter, Fintype.mem_piFinset] at hg; rcases hg with ⟨hg_Icc, hg_anti⟩
    let f : Fin u → ℕ := fun k ↦ (g k + 1 + (k : ℤ)).toNat
    have hf_cast : ∀ k : Fin u, (f k : ℤ) = g k + 1 + (k : ℤ) := fun k ↦ by
      have hk := (Finset.mem_Icc.mp (hg_Icc k)).1; dsimp [iIdx] at hk; dsimp [f]; omega
    have hf_anti : Antitone f := fun a b hab ↦ by
      have hanti : g b + (b : ℤ) ≤ g a + (a : ℤ) := strictAnti_add_val_anti hg_anti hab
      have ha := hf_cast a; have hb := hf_cast b; omega
    let nu := YoungDiagram.ofRowLensFin f hf_anti
    have hnl : nu ≤ lam := YoungDiagram.le_of_forall_rowLen_le fun r ↦ by
      by_cases hr : r < u
      · have hk : g ⟨r, hr⟩ ≤ (lam.rowLen r : ℤ) - 1 - (r : ℤ) :=
          (Finset.mem_Icc.mp (hg_Icc ⟨r, hr⟩)).2
        have hfk : (f ⟨r, hr⟩ : ℤ) = g ⟨r, hr⟩ + 1 + (r : ℤ) := hf_cast ⟨r, hr⟩
        rw [show nu.rowLen r = f ⟨r, hr⟩ from YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨r, hr⟩]
        omega
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (not_lt.mp hr)]
        exact Nat.zero_le _
    have hmn : mu ≤ nu := YoungDiagram.le_of_forall_rowLen_le fun r ↦ by
      by_cases hr : r < u
      · have hk : (mu.rowLen r : ℤ) - 1 - (r : ℤ) ≤ g ⟨r, hr⟩ :=
          (Finset.mem_Icc.mp (hg_Icc ⟨r, hr⟩)).1
        have hfk : (f ⟨r, hr⟩ : ℤ) = g ⟨r, hr⟩ + 1 + (r : ℤ) := hf_cast ⟨r, hr⟩
        rw [show nu.rowLen r = f ⟨r, hr⟩ from YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨r, hr⟩]
        omega
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hmu.trans (not_lt.mp hr))]
        exact Nat.zero_le _
    refine ⟨nu, mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hnl, hmn⟩, ?_⟩
    ext k; have hfk := hf_cast k; rw [YoungDiagram.rowLen_ofRowLensFin f hf_anti k]; omega
  · intro nu hnu
    have hnl : nu ≤ lam := (Set.Finite.mem_toFinset _).mp (mem_filter.mp hnu).1
    have hnu_u : nu.colLen 0 ≤ u := (YoungDiagram.colLen_le_of_le hnl 0).trans hlam
    have hH_det : (HV.submatrix iIdx (fun k : Fin u ↦ (nu.rowLen k : ℤ) - 1 - (k : ℤ))).det =
        seventhSkewSchur F A hφ V nu mu :=
      det_submatrix_seventhHMatrix_eq_seventhSkewSchur F A hφ V hnu_u hmu
    have hEU_det : (EU'.submatrix (fun k : Fin u ↦ (nu.rowLen k : ℤ) - 1 - (k : ℤ)) jIdx).det =
        ψ (((seventhEMatrix F A hφ U).submatrix
          (fun k : Fin u ↦ (nu.rowLen k : ℤ) - 1 - (k : ℤ)) jIdx).det) :=
      (AlgHom.map_det ψ.toAlgHom _).symm
    have hcard_le : nu.card ≤ lam.card := Finset.card_le_card hnl
    have hsign : (Int.negOnePow ((lam.card : ℤ) - (nu.card : ℤ)) : A) =
        (-1 : A) ^ (lam.card - nu.card) := by
      rw [show (lam.card : ℤ) - (nu.card : ℤ) = ((lam.card - nu.card : ℕ) : ℤ) by omega,
        Int.cast_negOnePow_natCast]
    rw [hH_det, hEU_det,
      det_submatrix_seventhEMatrix_eq_negOnePow_mul_seventhSkewTilde F A hφ U hlam hnu_u,
      hsign, map_mul, map_pow, map_neg, map_one]
    ring

/-- **Internal-quotient skew tilde coproduct formula (`Finset` form).** Over an integral domain `A`
with bijective Frobenius endomorphism and finite-dimensional `F`-subspaces `U ≤ V` of `A`,
`S_{λ/μ}(V // U)` equals the finite sum over `μ ≤ ν ≤ λ` of
`(-1)^{|λ| - |ν|} S_{ν/μ}(V) · φ^{dim_F(V // U)}(S̃_{λ/ν}(U))`. -/
theorem seventhSkewSchur_internalQuotient_eq_sum_Iic
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (lam mu : YoungDiagram) {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V]
    (hUV : U ≤ V) :
    seventhSkewSchur F A hφ (internalQuotient F V U) lam mu =
      ∑ nu ∈ @Finset.filter _ (fun nu ↦ mu ≤ nu) (fun _ ↦ Classical.propDecidable _)
        lam.finite_Iic.toFinset,
        (-1 : A) ^ (lam.card - nu.card) *
          seventhSkewSchur F A hφ V nu mu *
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
            (seventhSkewTilde F A hφ U lam nu) :=
  seventhSkewSchur_internalQuotient_eq_sum_of_colLen_le F A hφ hUV
    (le_max_left (lam.colLen 0) (mu.colLen 0)) (le_max_right (lam.colLen 0) (mu.colLen 0))

/-- **Internal-quotient skew tilde coproduct formula (`finsum` with `internalQuotient` dimension).**
Summing over all Young diagrams `nu : YoungDiagram`,
`S_{λ/μ}(V // U) = ∑ᶠ ν, (-1)^{|λ| - |ν|} S_{ν/μ}(V) · φ^{dim_F(V // U)}(S̃_{λ/ν}(U))`. -/
theorem seventhSkewSchur_internalQuotient_eq_finsum_finrank_internalQuotient
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (lam mu : YoungDiagram) {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V]
    (hUV : U ≤ V) :
    seventhSkewSchur F A hφ (internalQuotient F V U) lam mu =
      ∑ᶠ nu : YoungDiagram,
        (Int.negOnePow ((lam.card : ℤ) - (nu.card : ℤ)) : A) *
          seventhSkewSchur F A hφ V nu mu *
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
            (seventhSkewTilde F A hφ U lam nu) := by
  classical
  let S := lam.finite_Iic.toFinset.filter (fun nu ↦ mu ≤ nu)
  let term (nu : YoungDiagram) : A :=
    (Int.negOnePow ((lam.card : ℤ) - (nu.card : ℤ)) : A) *
      seventhSkewSchur F A hφ V nu mu *
      (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (internalQuotient F V U) : ℤ))
        (seventhSkewTilde F A hφ U lam nu)
  have hsupp : Function.support term ⊆ (S : Set YoungDiagram) := by
    intro nu hnu; rw [Function.mem_support] at hnu
    rw [Finset.mem_coe, mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic]
    refine ⟨?_, ?_⟩
    · by_contra hnl; exact hnu (by simp [term, seventhSkewTilde_eq_zero_of_not_le F A hφ U hnl])
    · by_contra hmn; exact hnu (by simp [term, seventhSkewSchur_eq_zero_of_not_le F A hφ V hmn])
  rw [finsum_eq_sum_of_support_subset term hsupp,
    seventhSkewSchur_internalQuotient_eq_sum_Iic F A hφ lam mu hUV]
  refine Finset.sum_congr rfl fun nu hnu ↦ ?_
  have hnl : nu ≤ lam := (Set.Finite.mem_toFinset _).mp (mem_filter.mp hnu).1
  have hcard_le : nu.card ≤ lam.card := Finset.card_le_card hnl
  dsimp only [term]
  rw [show (lam.card : ℤ) - (nu.card : ℤ) = ((lam.card - nu.card : ℕ) : ℤ) by omega,
    Int.cast_negOnePow_natCast]

/-- **Internal-quotient skew tilde coproduct formula (`finsum` with `dim_F(V / U)`).** Over an
integral domain `A` with bijective Frobenius and finite-dimensional `F`-subspaces `U ≤ V` of `A`,
`S_{λ/μ}(V // U) = ∑ᶠ ν, (-1)^{|λ| - |ν|} S_{ν/μ}(V) · φ^{dim_F(V ⧸ U)}(S̃_{λ/ν}(U))`. -/
theorem seventhSkewSchur_internalQuotient_eq_finsum
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (lam mu : YoungDiagram) {U V : Submodule F A} [Module.Finite F U] [Module.Finite F V]
    (hUV : U ≤ V) :
    seventhSkewSchur F A hφ (internalQuotient F V U) lam mu =
      ∑ᶠ nu : YoungDiagram,
        (Int.negOnePow ((lam.card : ℤ) - (nu.card : ℤ)) : A) *
          seventhSkewSchur F A hφ V nu mu *
          (frobeniusAlgEquiv F A hφ ^ (Module.finrank F (V ⧸ U.submoduleOf V) : ℤ))
            (seventhSkewTilde F A hφ U lam nu) := by
  rw [(quotEquivInternalQuotient F V U).finrank_eq]
  exact seventhSkewSchur_internalQuotient_eq_finsum_finrank_internalQuotient F A hφ lam mu hUV

end SkewTildeCoproduct

/-! ### 2. Vertical-strip exponent `qStripExp` and Pieri expansion across a line -/

section StripExpansion

/-- Vertical-strip Frobenius exponent
`q(λ, ν) = (|F| - 1) ∑_{i < λ'_0 : ν_i < λ_i} |F|^{λ_i + n - 2 - i}` (in 0-indexed row
conventions) appearing in the expansion of `S_{λ/μ}(V // span {l})`. -/
noncomputable def qStripExp (F : Type*) (n : ℕ) (lam nu : YoungDiagram) : ℕ :=
  (Nat.card F - 1) *
    ∑ i ∈ (Finset.range (lam.colLen 0)).filter (fun i ↦ nu.rowLen i < lam.rowLen i),
      Nat.card F ^ (lam.rowLen i + n - 2 - i)

/-- Definitional expansion of `qStripExp`. -/
theorem qStripExp_def (F : Type*) (n : ℕ) (lam nu : YoungDiagram) :
    qStripExp F n lam nu =
      (Nat.card F - 1) *
        ∑ i ∈ (Finset.range (lam.colLen 0)).filter (fun i ↦ nu.rowLen i < lam.rowLen i),
          Nat.card F ^ (lam.rowLen i + n - 2 - i) := by
  rfl

/-- On equal Young diagrams `lam = nu`, `qStripExp F n lam lam = 0`. -/
@[simp, grind =]
theorem qStripExp_self (F : Type*) (n : ℕ) (lam : YoungDiagram) :
    qStripExp F n lam lam = 0 := by
  rw [qStripExp_def]; simp

/-- Conditional `finsum` presentation of `qStripExp` over all `i : ℕ` with
`nu.rowLen i < lam.rowLen i`. -/
theorem qStripExp_eq_finsum (F : Type*) (n : ℕ) (lam nu : YoungDiagram) :
    qStripExp F n lam nu =
      (Nat.card F - 1) *
        ∑ᶠ (i : ℕ) (_ : nu.rowLen i < lam.rowLen i),
          Nat.card F ^ (lam.rowLen i + n - 2 - i) := by
  rw [qStripExp_def]; congr 1; symm
  refine finsum_cond_eq_sum_of_cond_iff _ fun {i} _ ↦ ?_
  rw [mem_filter, mem_range]; refine ⟨fun hlt ↦ ⟨?_, hlt⟩, fun h ↦ h.2⟩
  by_contra hge
  have hzero := YoungDiagram.rowLen_eq_zero_of_colLen_le (le_of_not_gt hge); omega

/-- **Vertical-strip Pieri expansion across a spanned line (`Finset` form).** Over an integral
domain `A` with bijective Frobenius, if `dim_F V = n`, `lam.colLen 0 < n`, `mu.colLen 0 < n`, and
`l ∈ V` is nonzero, then `S_{λ/μ}(V // span_F {l})` equals the sum over vertical strips `lam / nu`
of `(-1)^{|λ| - |ν|} l^{qStripExp F n lam nu} S_{ν/μ}(V)`. -/
theorem seventhSkewSchur_internalQuotient_span_eq_sum
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {n : ℕ} (V : Submodule F A) [Module.Finite F V] (hV : Module.finrank F V = n)
    {lam mu : YoungDiagram} (hlam : lam.colLen 0 < n) (hmu : mu.colLen 0 < n)
    {l : A} (hlV : l ∈ V) (hl0 : l ≠ 0) :
    seventhSkewSchur F A hφ (internalQuotient F V (Submodule.span F {l})) lam mu =
      ∑ nu ∈ @Finset.filter _ (fun nu ↦ lam.IsVerticalStrip nu)
        (fun _ ↦ Classical.propDecidable _) lam.finite_Iic.toFinset,
        (-1 : A) ^ (lam.card - nu.card) *
          l ^ qStripExp F n lam nu *
          seventhSkewSchur F A hφ V nu mu := by
  classical
  let L : Submodule F A := Submodule.span F {l}
  have hLV : L ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hlV)
  have hdimL : Module.finrank F L = 1 := finrank_span_singleton hl0
  have hdimQ : Module.finrank F (internalQuotient F V L) = n - 1 := by
    rw [finrank_internalQuotient F hLV, hV, hdimL]
  rw [seventhSkewSchur_internalQuotient_eq_sum_of_colLen_le F A hφ hLV
    (Nat.le_sub_one_of_lt hlam) (Nat.le_sub_one_of_lt hmu), hdimQ]
  let lhsTerm (nu : YoungDiagram) : A :=
    (-1 : A) ^ (lam.card - nu.card) *
      seventhSkewSchur F A hφ V nu mu *
      (frobeniusAlgEquiv F A hφ ^ ((n - 1 : ℕ) : ℤ)) (seventhSkewTilde F A hφ L lam nu)
  have hext₁ : ∑ nu ∈ lam.finite_Iic.toFinset.filter (fun nu ↦ mu ≤ nu), lhsTerm nu =
      ∑ nu ∈ lam.finite_Iic.toFinset, lhsTerm nu :=
    Finset.sum_subset (filter_subset _ _) fun nu hmem hnu ↦ by
      have hnot : ¬ mu ≤ nu := fun hmn ↦ hnu (mem_filter.mpr ⟨hmem, hmn⟩)
      simp [lhsTerm, seventhSkewSchur_eq_zero_of_not_le F A hφ V hnot]
  have hext₂ : ∑ nu ∈ lam.finite_Iic.toFinset, lhsTerm nu =
      ∑ nu ∈ lam.finite_Iic.toFinset.filter (fun nu ↦ lam.IsVerticalStrip nu), lhsTerm nu :=
    (Finset.sum_subset (filter_subset _ _) fun nu hmem hnu ↦ by
      have hnvs : ¬ lam.IsVerticalStrip nu := fun hvs ↦ hnu (mem_filter.mpr ⟨hmem, hvs⟩)
      simp [lhsTerm,
        seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip F A hφ L hdimL hnvs]).symm
  change ∑ nu ∈ lam.finite_Iic.toFinset.filter (fun nu ↦ mu ≤ nu), lhsTerm nu = _
  rw [hext₁, hext₂]
  refine Finset.sum_congr rfl fun nu hnu ↦ ?_
  have hvs : lam.IsVerticalStrip nu := (mem_filter.mp hnu).2
  have hneg_pi : - nonzeroProd F L = l ^ (Nat.card F - 1) := by
    rw [nonzeroProd_span_singleton_eq F hl0, neg_neg]
  have hφ_tilde :
      (frobeniusAlgEquiv F A hφ ^ ((n - 1 : ℕ) : ℤ)) (seventhSkewTilde F A hφ L lam nu) =
        l ^ qStripExp F n lam nu := by
    rw [seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range F A hφ L hdimL hvs,
      hneg_pi, map_prod]
    have hprod_eq :
        ∏ i ∈ (Finset.range (lam.colLen 0)).filter (fun i ↦ nu.rowLen i < lam.rowLen i),
          (frobeniusAlgEquiv F A hφ ^ ((n - 1 : ℕ) : ℤ))
            ((frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1))
              (l ^ (Nat.card F - 1))) =
        ∏ i ∈ (Finset.range (lam.colLen 0)).filter (fun i ↦ nu.rowLen i < lam.rowLen i),
          (l ^ (Nat.card F - 1)) ^ (Nat.card F ^ (lam.rowLen i + n - 2 - i)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_lt : i < lam.colLen 0 := mem_range.mp (mem_filter.mp hi).1
      rw [← frobeniusAlgEquiv_zpow_add F A hφ,
        show ((n - 1 : ℕ) : ℤ) + ((lam.rowLen i : ℤ) - (i : ℤ) - 1) =
          ((lam.rowLen i + n - 2 - i : ℕ) : ℤ) by omega,
        frobeniusAlgEquiv_zpow_natCast F A hφ,
        TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A]
    rw [hprod_eq, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← qStripExp_def]
  dsimp only [lhsTerm]; rw [hφ_tilde]; ring

/-- **Vertical-strip Pieri expansion across a spanned line (`finsum` form).** Over an integral
domain `A` with bijective Frobenius, for `dim_F V = n`, `lam.colLen 0 < n`, `mu.colLen 0 < n`, and
nonzero `l ∈ V`, `S_{λ/μ}(V // span_F {l})` equals the `finsum` over
`{nu : YoungDiagram // lam.IsVerticalStrip nu}` of
`(-1)^{|λ| - |ν|} l^{qStripExp F n lam nu} S_{ν/μ}(V)`. -/
theorem seventhSkewSchur_internalQuotient_span_eq_finsum
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    {n : ℕ} (V : Submodule F A) [Module.Finite F V] (hV : Module.finrank F V = n)
    {lam mu : YoungDiagram} (hlam : lam.colLen 0 < n) (hmu : mu.colLen 0 < n)
    {l : A} (hlV : l ∈ V) (hl0 : l ≠ 0) :
    seventhSkewSchur F A hφ (internalQuotient F V (Submodule.span F {l})) lam mu =
      ∑ᶠ nu : {nu : YoungDiagram // lam.IsVerticalStrip nu},
        (-1 : A) ^ (lam.card - nu.1.card) *
          l ^ qStripExp F n lam nu.1 *
          seventhSkewSchur F A hφ V nu.1 mu := by
  classical
  let S := lam.finite_Iic.toFinset.filter (fun nu ↦ lam.IsVerticalStrip nu)
  let e : {nu : YoungDiagram // lam.IsVerticalStrip nu} ≃ ↥S :=
    { toFun := fun nu ↦ ⟨nu.1, mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr nu.2.le, nu.2⟩⟩
      invFun := fun nu ↦ ⟨nu.1, (mem_filter.mp nu.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [seventhSkewSchur_internalQuotient_span_eq_sum F A hφ V hV hlam hmu hlV hl0,
    ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort S]
  rfl

end StripExpansion

/-! ### 3. The skew $V \sslash L$ recursion -/

section SkewVLRecursion

/-- **Skew $V \sslash L$ recursion (`Projectivization` form).** Over an integral domain `A` with
bijective Frobenius endomorphism and a finite-dimensional `F`-subspace `V ≤ A`, if `lam` and `mu`
both have fewer than `dim_F V` rows, then
`S_{λ/μ}(V) = ∑ᶠ L : Projectivization F V, S_{λ/μ}(V // L)`. -/
theorem seventhSkewSchur_eq_finsum_projectivization
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (V : Submodule F A) [Module.Finite F V]
    {lam mu : YoungDiagram} (hlam : lam.colLen 0 < Module.finrank F V)
    (hmu : mu.colLen 0 < Module.finrank F V) :
    seventhSkewSchur F A hφ V lam mu =
      ∑ᶠ L : Projectivization F V,
        seventhSkewSchur F A hφ (internalQuotient F V (L.submodule.map V.subtype)) lam mu := by
  classical
  set n := Module.finrank F V with hn_def
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hlam
  have hfinV : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype {w : V // w ≠ 0} := Fintype.ofFinite {w : V // w ≠ 0}
  rw [finsum_projectivization_submodule_eq_neg_finsum_span
    (fun M : Submodule F V ↦
      seventhSkewSchur F A hφ (internalQuotient F V (M.map V.subtype)) lam mu),
    finsum_eq_sum_of_fintype]
  let S := lam.finite_Iic.toFinset.filter (fun nu ↦ lam.IsVerticalStrip nu)
  have hw_term : ∀ w : {w : V // w ≠ 0},
      seventhSkewSchur F A hφ
          (internalQuotient F V ((Submodule.span F {w.1}).map V.subtype)) lam mu =
        ∑ nu ∈ S,
          (-1 : A) ^ (lam.card - nu.card) *
            (w.1 : A) ^ qStripExp F n lam nu *
            seventhSkewSchur F A hφ V nu mu := fun w ↦ by
    have hspan : (Submodule.span F {w.1}).map V.subtype = Submodule.span F {(w.1 : A)} := by
      rw [Submodule.map_span, Set.image_singleton]; rfl
    have hw0 : (w.1 : A) ≠ 0 := Submodule.coe_eq_zero.not.mpr w.2
    rw [seventhSkewSchur_congr hφ (internalQuotient_congr rfl hspan) lam mu]
    exact seventhSkewSchur_internalQuotient_span_eq_sum F A hφ V hn_def.symm hlam hmu w.1.2 hw0
  simp_rw [hw_term]
  rw [Finset.sum_comm, show ∑ x ∈ S, ∑ y : {w : V // w ≠ 0},
      (-1 : A) ^ (lam.card - x.card) * (y.1 : A) ^ qStripExp F n lam x *
        seventhSkewSchur F A hφ V x mu =
    ∑ nu ∈ S, (-1 : A) ^ (lam.card - nu.card) *
      (∑ w : {w : V // w ≠ 0}, (w.1 : A) ^ qStripExp F n lam nu) *
      seventhSkewSchur F A hφ V nu mu from
    Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]]
  have hlam_vs : lam.IsVerticalStrip lam :=
    YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩
  have hlam_mem : lam ∈ S :=
    mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_Iic.mpr le_rfl), hlam_vs⟩
  rw [Finset.sum_eq_single lam]
  · rw [Nat.sub_self, pow_zero, one_mul, qStripExp_self]
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_nz : Fintype.card {w : V // w ≠ 0} = Fintype.card F ^ n - 1 := by
      rw [hn_def, ← Module.card_eq_pow_finrank (K := F) (V := V)]
      have hbij : Fintype.card {w : V // w ≠ 0} = ((Finset.univ : Finset V).erase 0).card :=
        (Fintype.card_congr
          { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩⟩
            invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }).trans (Fintype.card_coe _)
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hcast_F : (((Fintype.card F ^ n - 1 : ℕ) : F)) = -1 := by
      rw [Nat.cast_sub (Nat.one_le_pow n (Fintype.card F) Fintype.card_pos), Nat.cast_pow,
        FiniteField.cast_card_eq_zero F, zero_pow hn_pos.ne', Nat.cast_one, zero_sub]
    have hcast_A : ((Fintype.card {w : V // w ≠ 0} : ℕ) : A) = -1 := by
      rw [hcard_nz, ← map_natCast (algebraMap F A), hcast_F, map_neg, map_one]
    rw [hcast_A, neg_one_mul, neg_neg]
  · intro nu hnu hnu_ne
    have hvs : lam.IsVerticalStrip nu := (mem_filter.mp hnu).2
    let T : Finset ℕ :=
      (Finset.range (lam.colLen 0)).filter (fun i ↦ nu.rowLen i < lam.rowLen i)
    let k := T.card
    have hk_pos : 0 < k := by
      rw [Finset.card_pos]; by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hnu_ne
      refine le_antisymm hvs.le (YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_)
      by_cases hi : i < lam.colLen 0
      · by_contra hnotle
        have hmem : i ∈ T := mem_filter.mpr ⟨mem_range.mpr hi, not_le.mp hnotle⟩
        rw [hempty] at hmem; exact notMem_empty i hmem
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hi)]; exact Nat.zero_le _
    have hk_lt : k < n :=
      lt_of_le_of_lt ((Finset.card_le_card (filter_subset _ _)).trans (by simp)) hlam
    let eT : Fin k ≃ ↥T := T.equivFin.symm
    let a : Fin k → ℕ := fun j ↦ lam.rowLen (eT j).1 + n - 2 - (eT j).1
    have hq_eq : qStripExp F n lam nu = (Nat.card F - 1) * ∑ j : Fin k, Nat.card F ^ a j := by
      rw [qStripExp_def]; congr 1
      rw [← Finset.sum_coe_sort T (fun i ↦ Nat.card F ^ (lam.rowLen i + n - 2 - i)), ← eT.sum_comp]
    have hsum_zero : ∑ w : {w : V // w ≠ 0}, (w.1 : A) ^ qStripExp F n lam nu = 0 := by
      rw [hq_eq, ← finsum_eq_sum_of_fintype]
      exact finsum_pow_frobenius_sum_nonzero_eq_zero hk_pos a V hk_lt
    rw [hsum_zero, mul_zero, zero_mul]
  · intro hnotmem; exact False.elim (hnotmem hlam_mem)

/-- **Skew $V \sslash L$ recursion (`{L : Submodule F V // finrank = 1}` form).** Over an integral
domain `A` with bijective Frobenius endomorphism and a finite-dimensional `F`-subspace `V ≤ A`, if
`lam.colLen 0 < dim_F V` and `mu.colLen 0 < dim_F V`, then
`S_{λ/μ}(V) = ∑ᶠ L : {L : Submodule F V // dim_F L = 1}, S_{λ/μ}(V // L)`. -/
theorem seventhSkewSchur_eq_finsum_lines
    (F A : Type*) [Field F] [Fintype F] [CommRing A] [IsDomain A] [Algebra F A]
    (hφ : Function.Bijective (FiniteField.frobeniusAlgHom F A))
    (V : Submodule F A) [Module.Finite F V]
    {lam mu : YoungDiagram} (hlam : lam.colLen 0 < Module.finrank F V)
    (hmu : mu.colLen 0 < Module.finrank F V) :
    seventhSkewSchur F A hφ V lam mu =
      ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 1},
        seventhSkewSchur F A hφ (internalQuotient F V (L.1.map V.subtype)) lam mu := by
  rw [← finsum_comp_equiv (Projectivization.equivSubmodule F V)]
  simpa only [Projectivization.coe_equivSubmodule] using
    seventhSkewSchur_eq_finsum_projectivization F A hφ V hlam hmu

end SkewVLRecursion

/-! ### 4. Perfect-closure embeddings and Frobenius invertibility -/

section PerfectClosureProperties

/-- **Nonnegative `q`-local monoid-algebra perfect closure (`MvQPoly n F`).** For any `n : ℕ` and
finite field `F`, `MvQPoly n F` is an integral domain, the canonical `F`-algebra map
`mvPolynomialToMvQPoly n F : MvPolynomial (Fin n) F →ₐ[F] MvQPoly n F` is injective, and the
Frobenius endomorphism `FiniteField.frobeniusAlgHom F (MvQPoly n F)` is bijective. -/
theorem mvQPoly_perfectClosure_properties (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    IsDomain (MvQPoly n F) ∧
      Function.Injective (mvPolynomialToMvQPoly n F) ∧
      Function.Bijective (FiniteField.frobeniusAlgHom F (MvQPoly n F)) :=
  ⟨inferInstance, mvPolynomialToMvQPoly_injective n F, bijective_frobeniusAlgHom_mvQPoly n F⟩

/-- **Direct-limit perfect closure (`ColimitFrobPerfection F A`).** For any commutative `F`-algebra
`A` whose Frobenius endomorphism is injective, the canonical map
`ColimitFrobPerfection.of F A : A →ₐ[F] ColimitFrobPerfection F A` is injective, the Frobenius
endomorphism on `ColimitFrobPerfection F A` is bijective, and `ColimitFrobPerfection F A` is an
integral domain whenever `A` is an integral domain. -/
theorem colimitFrobPerfection_properties (F A : Type*) [Field F] [Fintype F]
    [CommRing A] [Algebra F A] (hinj : Function.Injective (FiniteField.frobeniusAlgHom F A)) :
    Function.Injective (ColimitFrobPerfection.of F A) ∧
      Function.Bijective (FiniteField.frobeniusAlgHom F (ColimitFrobPerfection F A)) ∧
      (IsDomain A → IsDomain (ColimitFrobPerfection F A)) :=
  ⟨ColimitFrobPerfection.of_injective_of_injective_frobenius F A hinj,
    bijective_frobeniusAlgHom_colimitFrobPerfection F A, fun _ ↦ inferInstance⟩

/-- **Compatibility of the two perfect closures on `MvPolynomial (Fin n) F`.** The canonical
`F`-algebra isomorphism `colimitFrobPerfectionMvPolynomialEquiv n F` intertwines
`ColimitFrobPerfection.of` with `mvPolynomialToMvQPoly n F`. -/
theorem colimitFrobPerfection_mvPolynomial_equiv_mvQPoly
    (n : ℕ) (F : Type*) [Field F] [Finite F] :
    (colimitFrobPerfectionMvPolynomialEquiv n F).toAlgHom.comp
      (ColimitFrobPerfection.of F (MvPolynomial (Fin n) F)) = mvPolynomialToMvQPoly n F :=
  colimitFrobPerfectionMvPolynomialEquiv_comp_of n F

end PerfectClosureProperties

/-! ### 5. Functoriality and unconditional straight $V \sslash L$ recursion -/

section StraightVLRecursion

/-- **Functoriality of `seventhSchur` along injective-on-subspace `F`-algebra morphisms.** If
`ψ : B →ₐ[F] A` is injective on a finite-dimensional `F`-subspace `V ≤ B`, then
`ψ (S_λ(V)) = S_λ(ψ(V))`. -/
theorem map_seventhSchur_of_injOn {F A B : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (ψ : B →ₐ[F] A) (V : Submodule F B) [Module.Finite F V]
    (hψ : Set.InjOn ψ V) (lam : YoungDiagram) :
    ψ (seventhSchur F V lam) = seventhSchur F (V.map ψ.toLinearMap) lam :=
  SeventhVariation.map_seventhSchur F ψ V hψ lam

/-- **Functoriality of internal quotients along injective-on-subspace `F`-algebra morphisms.**
For any commutative `F`-algebra `B` and integral domain `F`-algebra `A`, if `U ≤ W` are
`F`-subspaces of `B` with `U` finite-dimensional and `ψ : B →ₐ[F] A` is injective on `W`, then
`ψ` restricts to an `F`-linear isomorphism
`internalQuotient F W U ≃ₗ[F] internalQuotient F (W.map ψ.toLinearMap) (U.map ψ.toLinearMap)`. -/
noncomputable def internalQuotient_map_linearEquiv {F A B : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] [CommRing B] [Algebra F B]
    (ψ : B →ₐ[F] A) {U W : Submodule F B} [Module.Finite F U]
    (hUW : U ≤ W) (hψ : Set.InjOn ψ W) :
    internalQuotient F W U ≃ₗ[F]
      internalQuotient F (W.map ψ.toLinearMap) (U.map ψ.toLinearMap) :=
  internalQuotientMapEquiv F ψ hUW hψ

/-- Agreement of `internalQuotient_map_linearEquiv` with
`SeventhVariation.internalQuotientMapEquiv`. -/
theorem internalQuotient_map_linearEquiv_def {F A B : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] [CommRing B] [Algebra F B]
    (ψ : B →ₐ[F] A) {U W : Submodule F B} [Module.Finite F U]
    (hUW : U ≤ W) (hψ : Set.InjOn ψ W) :
    internalQuotient_map_linearEquiv ψ hUW hψ = internalQuotientMapEquiv F ψ hUW hψ := by
  rfl

/-- Evaluating `internalQuotient_map_linearEquiv ψ hUW hψ` on `x` applies `ψ` to `(x : B)`. -/
@[simp, grind =]
theorem internalQuotient_map_linearEquiv_apply {F A B : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] [CommRing B] [Algebra F B]
    (ψ : B →ₐ[F] A) {U W : Submodule F B} [Module.Finite F U]
    (hUW : U ≤ W) (hψ : Set.InjOn ψ W) (x : internalQuotient F W U) :
    ((internalQuotient_map_linearEquiv ψ hUW hψ x) : A) = ψ x := by
  rfl

private def submoduleFinrankOneEquiv {F U₁ U₂ : Type*} [DivisionRing F]
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂] (e : U₁ ≃ₗ[F] U₂) :
    {M : Submodule F U₁ // Module.finrank F M = 1} ≃
      {L : Submodule F U₂ // Module.finrank F L = 1} where
  toFun M := ⟨M.1.map (e : U₁ →ₗ[F] U₂), by rw [← (e.submoduleMap M.1).finrank_eq]; exact M.2⟩
  invFun L := ⟨L.1.map (e.symm : U₂ →ₗ[F] U₁), by
    rw [← (e.symm.submoduleMap L.1).finrank_eq]; exact L.2⟩
  left_inv M := Subtype.ext <| by ext x; simp
  right_inv L := Subtype.ext <| by ext x; simp

private lemma map_finsum_lines_seventhSchur {F R₁ R₂ : Type*} [Field F] [Finite F]
    [CommRing R₁] [Algebra F R₁] [CommRing R₂] [IsDomain R₂] [Algebra F R₂]
    (f : R₁ →ₐ[F] R₂) {S₁ : Submodule F R₁} {S₂ : Submodule F R₂}
    [Module.Finite F S₁] [Module.Finite F S₂]
    (hf : Set.InjOn f S₁) (hS : S₁.map f.toLinearMap = S₂) (lam : YoungDiagram) :
    f (∑ᶠ M : {M : Submodule F S₁ // Module.finrank F M = 1},
        seventhSchur F (internalQuotient F S₁ (M.1.map S₁.subtype)) lam) =
      ∑ᶠ L : {L : Submodule F S₂ // Module.finrank F L = 1},
        seventhSchur F (internalQuotient F S₂ (L.1.map S₂.subtype)) lam := by
  let _ : Fintype F := Fintype.ofFinite F
  have hfin₁ : Finite S₁ := Module.finite_of_finite F
  have hfin₂ : Finite S₂ := Module.finite_of_finite F
  let _ : Fintype {M : Submodule F S₁ // Module.finrank F M = 1} := Fintype.ofFinite _
  let _ : Fintype {L : Submodule F S₂ // Module.finrank F L = 1} := Fintype.ofFinite _
  let e : S₁ ≃ₗ[F] S₂ :=
    (LinearEquiv.ofBijective (f.toLinearMap.submoduleMap S₁)
      ⟨LinearMap.submoduleMap_injective_of_injOn hf,
        LinearMap.submoduleMap_surjective _ _⟩).trans (LinearEquiv.ofEq _ _ hS)
  have he_val : ∀ s : S₁, (e s : R₂) = f s := fun _ ↦ rfl
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
    ← (submoduleFinrankOneEquiv e).sum_comp]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hM_le : M.1.map S₁.subtype ≤ S₁ := Submodule.map_subtype_le S₁ M.1
  have hinjQ : Set.InjOn f (internalQuotient F S₁ (M.1.map S₁.subtype)) := fun x hx y hy hxy ↦ by
    have heq : internalQuotient_map_linearEquiv f hM_le hf ⟨x, hx⟩ =
        internalQuotient_map_linearEquiv f hM_le hf ⟨y, hy⟩ := Subtype.ext hxy
    exact congrArg Subtype.val ((internalQuotient_map_linearEquiv f hM_le hf).injective heq)
  have hline_eq : (M.1.map S₁.subtype).map f.toLinearMap =
      ((submoduleFinrankOneEquiv e M).1).map S₂.subtype := by
    ext y
    simp only [submoduleFinrankOneEquiv, Equiv.coe_fn_mk, Submodule.mem_map,
      Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    constructor
    · rintro ⟨_, ⟨m, hmM, rfl⟩, rfl⟩; exact ⟨e m, ⟨m, hmM, rfl⟩, he_val m⟩
    · rintro ⟨_, ⟨m, hmM, rfl⟩, rfl⟩; exact ⟨m, ⟨m, hmM, rfl⟩, (he_val m).symm⟩
  rw [map_seventhSchur_of_injOn f (internalQuotient F S₁ (M.1.map S₁.subtype)) hinjQ lam]
  refine seventhSchur_congr_subspace ?_ lam
  exact (map_internalQuotient F f S₁ (hf.mono hM_le)).trans (internalQuotient_congr hS hline_eq)

/-- **Unconditional straight $V \sslash L$ recursion (`{L : Submodule F V // finrank = 1}` form).**
Over any integral domain `A` over a finite field `F` (without assuming Frobenius surjectivity), for
any finite-dimensional `F`-subspace `V ≤ A` and any Young diagram `lam` with
`lam.colLen 0 < dim_F V`,
`S_λ(V) = ∑ᶠ L : {L : Submodule F V // dim_F L = 1}, S_λ(V // L)`. -/
theorem seventhSchur_eq_finsum_lines {F A : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] (V : Submodule F A) [Module.Finite F V]
    {lam : YoungDiagram} (hlam : lam.colLen 0 < Module.finrank F V) :
    seventhSchur F V lam =
      ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 1},
        seventhSchur F (internalQuotient F V (L.1.map V.subtype)) lam := by
  let _ : Fintype F := Fintype.ofFinite F
  set n := Module.finrank F V with hn_def
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hlam
  let b : Module.Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hn_def.symm
  let B := MvPolynomial (Fin n) F; let B_hat := MvQPoly n F
  let ι : B →ₐ[F] B_hat := mvPolynomialToMvQPoly n F
  have hι : Function.Injective ι := mvPolynomialToMvQPoly_injective n F
  let hφ_hat := bijective_frobeniusAlgHom_mvQPoly n F
  let W : Submodule F B := Submodule.span F (Set.range (MvPolynomial.X : Fin n → B))
  have hfinW : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range _)
  have hdimW : Module.finrank F W = n := finrank_span_mvPolynomial_X F n
  let W_hat : Submodule F B_hat := W.map ι.toLinearMap
  have hdimW_hat : Module.finrank F W_hat = n :=
    (LinearEquiv.ofBijective (ι.toLinearMap.submoduleMap W)
      ⟨LinearMap.submoduleMap_injective_of_injOn hι.injOn,
        LinearMap.submoduleMap_surjective _ _⟩).finrank_eq.symm.trans hdimW
  have hskew_hat := seventhSkewSchur_eq_finsum_lines F B_hat hφ_hat W_hat
    (lam := lam) (mu := ⊥) (by rw [hdimW_hat]; exact hlam)
    (by rw [hdimW_hat, YoungDiagram.colLen_bot]; exact hn_pos)
  simp only [seventhSkewSchur_bot_right] at hskew_hat
  have hW_eq : seventhSchur F W lam =
      ∑ᶠ M : {M : Submodule F W // Module.finrank F M = 1},
        seventhSchur F (internalQuotient F W (M.1.map W.subtype)) lam :=
    hι (by rw [map_seventhSchur_of_injOn ι W hι.injOn lam, hskew_hat,
      map_finsum_lines_seventhSchur ι hι.injOn rfl lam])
  let ψ : MvPolynomial (Fin n) F →ₐ[F] A := MvPolynomial.aeval (fun j : Fin n ↦ (b j : A))
  have hψ_inj : Set.InjOn ψ W := fun p hp q hq hpq ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (W.sub_mem hp hq)
    have hsum : V.subtype (∑ j : Fin n, c j • b j) = 0 := by
      simpa [ψ, map_sum, map_smul] using
        (show ψ (∑ j, c j • MvPolynomial.X j) = 0 by rw [hc, map_sub, hpq, sub_self])
    exact sub_eq_zero.mp (by
      rw [← hc]; simp [Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext hsum)])
  have hψ_map : W.map ψ.toLinearMap = V := by
    dsimp only [W]; rw [Submodule.map_span, ← Set.range_comp,
      show (ψ.toLinearMap ∘ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)) =
        V.subtype ∘ b by ext j; simp [ψ]]
    have hmap := congrArg (Submodule.map V.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at hmap; exact hmap
  calc
    seventhSchur F V lam = seventhSchur F (W.map ψ.toLinearMap) lam :=
      seventhSchur_congr_subspace hψ_map.symm lam
    _ = ψ (seventhSchur F W lam) := (map_seventhSchur_of_injOn ψ W hψ_inj lam).symm
    _ = ψ (∑ᶠ M : {M : Submodule F W // Module.finrank F M = 1},
          seventhSchur F (internalQuotient F W (M.1.map W.subtype)) lam) := by rw [hW_eq]
    _ = ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 1},
          seventhSchur F (internalQuotient F V (L.1.map V.subtype)) lam :=
      map_finsum_lines_seventhSchur ψ hψ_inj hψ_map lam

/-- **Unconditional straight $V \sslash L$ recursion (`Projectivization` form).** Over any integral
domain `A` over a finite field `F` (without assuming Frobenius surjectivity), for any
finite-dimensional `F`-subspace `V ≤ A` and any Young diagram `lam` with `lam.colLen 0 < dim_F V`,
`S_λ(V) = ∑ᶠ L : Projectivization F V, S_λ(V // L)`. -/
theorem seventhSchur_eq_finsum_projectivization {F A : Type*} [Field F] [Finite F]
    [CommRing A] [IsDomain A] [Algebra F A] (V : Submodule F A) [Module.Finite F V]
    {lam : YoungDiagram} (hlam : lam.colLen 0 < Module.finrank F V) :
    seventhSchur F V lam =
      ∑ᶠ L : Projectivization F V,
        seventhSchur F (internalQuotient F V (L.submodule.map V.subtype)) lam := by
  rw [seventhSchur_eq_finsum_lines V hlam,
    ← finsum_comp_equiv (Projectivization.equivSubmodule F V)]
  rfl

end StraightVLRecursion

/-! ### 6. Concrete non-vacuity and sharpness witnesses over `ZMod 2` -/

section Witnesses

private noncomputable abbrev varTwoSubspace :
    Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))

private noncomputable def varTwoBasis :
    Module.Basis (Fin 2) (ZMod 2) varTwoSubspace :=
  let xW : Fin 2 → varTwoSubspace :=
    fun j ↦ ⟨X j, Submodule.subset_span (Set.mem_range_self j)⟩
  Module.Basis.mk (v := xW)
    (hli := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have hval : ∑ k : Fin 2, C (c k) * X k = 0 := by
        simpa [xW, smul_eq_C_mul] using congrArg Subtype.val hc
      have hcj := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦
        p.coeff (Finsupp.single j 1)) hval
      fin_cases j <;>
        simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using hcj)
    (hsp := by
      rintro ⟨p, hp⟩ _; obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
      rw [show (⟨∑ j, c j • X j, hp⟩ : varTwoSubspace) = ∑ j, c j • xW j by ext; simp [xW]]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

private lemma not_surjective_frobeniusAlgHom_mvPolynomial_two_zmodTwo :
    ¬ Function.Surjective
      (FiniteField.frobeniusAlgHom (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))) := by
  intro hsurj; obtain ⟨f, hf⟩ := hsurj (MvPolynomial.X 0)
  have hpow : f * f = MvPolynomial.X 0 := by
    simpa [FiniteField.frobeniusAlgHom_apply, ZMod.card 2, sq] using hf
  have hcoeff :=
    congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (Finsupp.single 0 1)) hpow
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_X] at hcoeff
  have hsum : ∑ x ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 2) 1),
      f.coeff x.1 * f.coeff x.2 = 0 := by
    rw [Finsupp.antidiagonal_single, Finset.sum_map]
    have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
    rw [hanti, Finset.sum_pair (by decide)]; dsimp; rw [Finsupp.single_zero]
    calc
      f.coeff 0 * f.coeff (Finsupp.single 0 1) +
          f.coeff (Finsupp.single 0 1) * f.coeff 0 =
        (2 : ZMod 2) * (f.coeff 0 * f.coeff (Finsupp.single 0 1)) := by ring
      _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [hsum] at hcoeff; simp at hcoeff

/-- **Intended-domain non-vacuity witness for the straight $V \sslash L$ recursion.** Over `ZMod 2`
in the polynomial domain `MvPolynomial (Fin 2) (ZMod 2)` (whose Frobenius endomorphism is NOT
surjective), on the 2-dimensional plane `V = span_{ZMod 2} {X_0, X_1}` at
`lam = YoungDiagram.rectangle 1 1`: `dim V = 2`, `lam.colLen 0 = 1 < 2`, `S_{(1)}(V) ≠ 0`, and
`S_{(1)}(V)` equals the sum of `S_{(1)}(V // L)` over `L : Projectivization (ZMod 2) V`. -/
theorem seventhSchur_mvPolynomial_zmodTwo_witness :
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2)
        (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))
    have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
    ¬ Function.Surjective
        (FiniteField.frobeniusAlgHom (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))) ∧
      Module.finrank (ZMod 2) V = 2 ∧
      (YoungDiagram.rectangle 1 1).colLen 0 < Module.finrank (ZMod 2) V ∧
      seventhSchur (ZMod 2) V (YoungDiagram.rectangle 1 1) ≠ 0 ∧
      seventhSchur (ZMod 2) V (YoungDiagram.rectangle 1 1) =
        ∑ᶠ L : Projectivization (ZMod 2) V,
          seventhSchur (ZMod 2) (internalQuotient (ZMod 2) V (L.submodule.map V.subtype))
            (YoungDiagram.rectangle 1 1) := by
  let _ : Module.Finite (ZMod 2) varTwoSubspace :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
  have hdim : Module.finrank (ZMod 2) varTwoSubspace = 2 := finrank_span_mvPolynomial_X (ZMod 2) 2
  have hlt : (YoungDiagram.rectangle 1 1).colLen 0 < Module.finrank (ZMod 2) varTwoSubspace := by
    rw [hdim, YoungDiagram.colLen_rectangle_eq_ite]; decide
  have hne : seventhSchur (ZMod 2) varTwoSubspace (YoungDiagram.rectangle 1 1) ≠ 0 := fun h0 ↦ by
    have hE1 : seventhE (ZMod 2) varTwoSubspace 1 = 0 := by rw [seventhE_def]; simpa using h0
    let ev : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] ZMod 2 := aeval ![(1 : ZMod 2), 0]
    have hev_prod : ev ((subspacePoly (ZMod 2) varTwoSubspace).eval 1) = 0 := by
      have : Finite varTwoSubspace := Module.finite_of_finite (ZMod 2)
      let _ : Fintype varTwoSubspace := Fintype.ofFinite varTwoSubspace
      rw [eval_subspacePoly_eq_prod, map_prod]
      exact prod_eq_zero (mem_univ ⟨X 0, Submodule.subset_span (Set.mem_range_self 0)⟩)
        (by simp only [ev, aeval_X, Matrix.cons_val_zero, Fin.isValue, map_add, map_one]; decide)
    have hev_E2 : ev (seventhE (ZMod 2) varTwoSubspace 2) = 0 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
        seventhE_eq_qAlternant_pow_of_basis (ZMod 2) varTwoBasis, Nat.card_zmod,
        show 2 - 1 = 1 from rfl, pow_one, ← aeval_mvQAlternant, mvQAlternant_def, qAlternant_def,
        Matrix.det_fin_two]
      simp [ev, varTwoBasis, staircase_def]
    have hev_sum : ev ((subspacePoly (ZMod 2) varTwoSubspace).eval 1) = 1 := by
      have hpoly := congrArg (fun P ↦ ev (Polynomial.eval 1 P))
        (subspacePoly_eq_sum_seventhE (ZMod 2) varTwoSubspace)
      rw [hdim, sum_range_succ, sum_range_succ, sum_range_one] at hpoly
      simpa [hE1, hev_E2] using hpoly
    exact one_ne_zero (hev_sum.symm.trans hev_prod)
  exact ⟨not_surjective_frobeniusAlgHom_mvPolynomial_two_zmodTwo, hdim, hlt, hne,
    seventhSchur_eq_finsum_projectivization varTwoSubspace hlt⟩

/-- **Sharpness of `lam.colLen 0 < dim_F V` in the straight $V \sslash L$ recursion.** On the
2-dimensional subspace `V = span_{ZMod 2} {X_0, X_1} ≤ MvPolynomial (Fin 2) (ZMod 2)` at the
boundary shape `lam = YoungDiagram.rectangle 2 1` (`lam.colLen 0 = 2 = dim_F V`), every
projective line `L` has `dim_F (V // L) = 1 < 2` so `∑ᶠ L, S_{(1^2)}(V // L) = 0`, whereas
`S_{(1^2)}(V) ≠ 0`. -/
theorem seventhSchur_finsum_projectivization_sharpness_witness :
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2)
        (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))
    have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
    (YoungDiagram.rectangle 2 1).colLen 0 = Module.finrank (ZMod 2) V ∧
      (∑ᶠ L : Projectivization (ZMod 2) V,
        seventhSchur (ZMod 2) (internalQuotient (ZMod 2) V (L.submodule.map V.subtype))
          (YoungDiagram.rectangle 2 1)) = 0 ∧
      seventhSchur (ZMod 2) V (YoungDiagram.rectangle 2 1) ≠ 0 := by
  let _ : Module.Finite (ZMod 2) varTwoSubspace :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
  have hdim : Module.finrank (ZMod 2) varTwoSubspace = 2 := finrank_span_mvPolynomial_X (ZMod 2) 2
  have hcol : (YoungDiagram.rectangle 2 1).colLen 0 = 2 := by
    rw [YoungDiagram.colLen_rectangle_eq_ite]; decide
  have hsum0 :
      (∑ᶠ L : Projectivization (ZMod 2) varTwoSubspace,
        seventhSchur (ZMod 2)
          (internalQuotient (ZMod 2) varTwoSubspace (L.submodule.map varTwoSubspace.subtype))
          (YoungDiagram.rectangle 2 1)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun L ↦ ?_
    have hL_le : L.submodule.map varTwoSubspace.subtype ≤ varTwoSubspace :=
      Submodule.map_subtype_le varTwoSubspace L.submodule
    have hL_dim : Module.finrank (ZMod 2) (L.submodule.map varTwoSubspace.subtype) = 1 := by
      rw [← (Submodule.equivMapOfInjective varTwoSubspace.subtype
        varTwoSubspace.injective_subtype L.submodule).finrank_eq]
      exact Projectivization.finrank_submodule L
    have hQ_dim :
        Module.finrank (ZMod 2)
          (internalQuotient (ZMod 2) varTwoSubspace
            (L.submodule.map varTwoSubspace.subtype)) = 1 := by
      rw [finrank_internalQuotient (ZMod 2) hL_le, hdim, hL_dim]
    exact seventhSchur_eq_zero_of_finrank_lt (ZMod 2) _
      (by rw [hQ_dim, hcol]; exact Nat.one_lt_two)
  have hschur_eq : seventhSchur (ZMod 2) varTwoSubspace (YoungDiagram.rectangle 2 1) =
      mvSeventhSchur (ZMod 2) 2 (YoungDiagram.rectangle 2 1) := by
    rw [seventhSchur_eq_aeval_basis (ZMod 2) varTwoBasis (YoungDiagram.rectangle 2 1),
      show aeval (fun j : Fin 2 ↦ (varTwoBasis j : MvPolynomial (Fin 2) (ZMod 2))) =
        AlgHom.id (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2))
        from algHom_ext fun j ↦ by simp [varTwoBasis],
      AlgHom.id_apply]
  have hne : seventhSchur (ZMod 2) varTwoSubspace (YoungDiagram.rectangle 2 1) ≠ 0 := by
    rw [hschur_eq, mvSeventhSchur_rectangle_one (ZMod 2) 2]
    exact pow_ne_zero _ (mvQAlternant_staircase_ne_zero (ZMod 2) 2)
  exact ⟨hcol.trans hdim.symm, hsum0, hne⟩

end Witnesses

end Papers.arxiv_2605_26775
