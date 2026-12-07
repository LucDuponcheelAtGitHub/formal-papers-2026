module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hoa Dinh, "Demailly's Conjecture in
   Quantum Language and Its Solution", arXiv:2609.05866 (v2), https://arxiv.org/abs/2609.05866.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Frobenius.BracketPower.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Expand

import PaperLib.AlgebraicGeometry.Endomorphism.AxGrothendieck.Jacobson
import PaperLib.RingTheory.Spectrum.Maximal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Section 3 (Engine): Frobenius Amplification of Homogeneous Polynomial Coverage

This module formalizes the commutative-algebraic and positive-characteristic engine underlying
Section 3 (`\label{thm:amplification}`) of Trung Hoa Dinh, *Fock-Space Geometry and Demailly's
Conjecture* (`arXiv:2609.05866v2`), under standard Lean axioms:

1. **Homogeneous multiplication map (`Φ_d`)**: `homogeneousMulMap` mapping
   `Π i, S_{d - r i}` to `S_d` via `(h_i) ↦ ∑ i, L_i ^ r_i * h_i`, together with
   `surjective_homogeneousMulMap_iff_sum_span`, `ideal_contains_homogeneous_of_ge`,
   `span_pow_contains_homogeneous_of_ge`, and `surjective_homogeneousMulMap_of_le_span_pow`.
2. **Maximal-minor witness**: `exists_minor_det_ne_zero_of_surjective` and
   `surjective_of_minor_det_ne_zero` characterizing surjectivity of a finite-rank linear map over
   a field via a nonvanishing square minor.
3. **Spreading out and Jacobson specialization**: `exists_finiteField_specialization` spreads the
   coefficients of `L` and the inverse of a nonzero minor over a finite-type `ℤ`-subalgebra
   `B ⊆ ℂ`, and specializes modulo a maximal ideal to a finite residue field `κ` of prime
   characteristic `p`.
4. **Frobenius decomposition and bracket-power coverage (`eq:frobdecomp`, `eq:frobcoverage`)**:
   `frobenius_residue_decomp`, `frobeniusBracketPow_coverage`, and
   `surjective_amplified_homogeneousMulMap_over_charP` over `κ`.
5. **Minor lift back to `ℂ`**: `exists_prime_amplified_homogeneousMulMap_surjective`, producing a
   prime `p` such that for all `e : ℕ`, `q = p ^ e`, and `D_q = q * A + n * (q - 1)`,
   `Φ_{D_q}` with exponents `q * r_i` is surjective over `ℂ`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial
open scoped Matrix

/-! ### 1. Homogeneous Multiplication Map and Ideal Containment -/

section HomogeneousMulMap

variable {n : ℕ} {ι R : Type*} [Fintype ι] [CommRing R]

private theorem sum_pow_mul_isHomogeneous
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d)
    (h : Π i, homogeneousSubmodule (Fin (n + 1)) R (d - r i)) :
    (∑ i, L i ^ r i * (h i).1).IsHomogeneous d := by
  refine Submodule.sum_mem (homogeneousSubmodule (Fin (n + 1)) R d) fun i _ ↦ ?_
  have hpow : (L i ^ r i).IsHomogeneous (r i) := by
    simpa [mul_one] using (hL i).pow (r i)
  have hmul : (L i ^ r i * (h i).1).IsHomogeneous (r i + (d - r i)) := hpow.mul (h i).2
  rwa [Nat.add_sub_of_le (hr i)] at hmul

/-- The `R`-linear multiplication map
`Φ_d : (Π i, S_{d - r_i}) → S_d`, `(h_i) ↦ ∑ i, L_i^{r_i} * h_i`,
between homogeneous components of `R[y_0, ..., y_n]`. -/
noncomputable def homogeneousMulMap
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d) :
    (Π i, homogeneousSubmodule (Fin (n + 1)) R (d - r i)) →ₗ[R]
      homogeneousSubmodule (Fin (n + 1)) R d where
  toFun h := ⟨∑ i, L i ^ r i * (h i).1, sum_pow_mul_isHomogeneous L hL r d hr h⟩
  map_add' h₁ h₂ := Subtype.ext <| by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c h := Subtype.ext <| by
    simp [smul_eq_C_mul, mul_left_comm, Finset.mul_sum]

/-- Underlying polynomial value of `homogeneousMulMap`. -/
@[simp]
theorem coe_homogeneousMulMap_apply
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d)
    (h : Π i, homogeneousSubmodule (Fin (n + 1)) R (d - r i)) :
    ((homogeneousMulMap L hL r d hr h : homogeneousSubmodule (Fin (n + 1)) R d) :
      MvPolynomial (Fin (n + 1)) R) = ∑ i, L i ^ r i * (h i).1 := by
  simp only [homogeneousMulMap, LinearMap.coe_mk, AddHom.coe_mk]

/-- Surjectivity of `homogeneousMulMap L hL r A hr` is equivalent to the full-coverage identity
`S_A = ∑ i, L_i^{r_i} S_{A - r_i}`. -/
theorem surjective_homogeneousMulMap_iff_sum_span
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (A : ℕ) (hr : ∀ i, r i ≤ A) :
    Function.Surjective (homogeneousMulMap L hL r A hr) ↔
      ∀ g ∈ homogeneousSubmodule (Fin (n + 1)) R A,
        ∃ h : Π i, homogeneousSubmodule (Fin (n + 1)) R (A - r i),
          g = ∑ i, L i ^ r i * (h i).1 := by
  constructor
  · intro hsurj g hg
    obtain ⟨h, hh⟩ := hsurj ⟨g, hg⟩
    exact ⟨h, (congrArg Subtype.val hh).symm⟩
  · intro hcov g
    obtain ⟨h, hh⟩ := hcov g.1 g.2
    exact ⟨h, Subtype.ext hh.symm⟩

/-- Any ideal `J ⊆ R[y_0, ..., y_n]` containing `S_A` contains `S_t` for all `t ≥ A`. -/
theorem ideal_contains_homogeneous_of_ge
    (J : Ideal (MvPolynomial (Fin (n + 1)) R)) (A : ℕ)
    (hJA : homogeneousSubmodule (Fin (n + 1)) R A ≤ J.restrictScalars R) :
    ∀ t ≥ A, homogeneousSubmodule (Fin (n + 1)) R t ≤ J.restrictScalars R := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simpa using hJA
  | succ k ih =>
    intro g hg
    change g ∈ J
    rw [MvPolynomial.as_sum g]
    refine J.sum_mem fun α hα ↦ ?_
    have hdeg : α.degree = A + k + 1 := by
      have hw := hg (mem_support_iff.mp hα)
      rwa [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    have hpos : ∃ j : Fin (n + 1), 0 < α j := by
      by_contra hnone
      push Not at hnone
      have hzero : α.degree = 0 := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
      omega
    obtain ⟨j, hj⟩ := hpos
    let β : Fin (n + 1) →₀ ℕ := α - Finsupp.single j 1
    have hα_eq : Finsupp.single j 1 + β = α := by
      ext m
      by_cases hm : m = j
      · subst hm; simp [β]; omega
      · simp [β, hm]
    have hβdeg : β.degree = A + k := by
      have hadd := congrArg Finsupp.degree hα_eq
      rw [map_add, Finsupp.degree_single, hdeg] at hadd
      omega
    have hmem_t : MvPolynomial.monomial β (g.coeff α) ∈
        homogeneousSubmodule (Fin (n + 1)) R (A + k) :=
      isHomogeneous_monomial (g.coeff α) hβdeg
    have hmul_eq : MvPolynomial.monomial α (g.coeff α) =
        MvPolynomial.X j * MvPolynomial.monomial β (g.coeff α) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hα_eq]
    rw [hmul_eq]
    exact J.mul_mem_left (MvPolynomial.X j) (ih (Nat.le_add_right A k) hmem_t)

/-- If `Φ_A` is surjective, then `J = (L_1^{r_1}, ..., L_s^{r_s})` contains `S_t` for all
`t ≥ A`. -/
theorem span_pow_contains_homogeneous_of_ge
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (A : ℕ) (hr : ∀ i, r i ≤ A)
    (hsurj : Function.Surjective (homogeneousMulMap L hL r A hr)) :
    ∀ t ≥ A,
      homogeneousSubmodule (Fin (n + 1)) R t ≤
        (Ideal.span (Set.range fun i ↦ L i ^ r i)).restrictScalars R := by
  refine ideal_contains_homogeneous_of_ge _ A ?_
  intro g hg
  change g ∈ Ideal.span (Set.range fun i ↦ L i ^ r i)
  obtain ⟨h, hh⟩ := (surjective_homogeneousMulMap_iff_sum_span L hL r A hr).mp hsurj g hg
  rw [hh]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem homogeneousComponent_mul_homogeneous
    (d k : ℕ) {p u : MvPolynomial (Fin (n + 1)) R}
    (hp : p.IsHomogeneous k) (hk : k ≤ d) :
    homogeneousComponent d (p * u) = p * homogeneousComponent (d - k) u := by
  conv_lhs => rw [← sum_homogeneousComponent u]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (u.totalDegree + 1),
      homogeneousComponent d (p * homogeneousComponent m u) =
        if m = d - k then p * homogeneousComponent (d - k) u else 0 := by
    intro m _
    have hhom : (p * homogeneousComponent m u).IsHomogeneous (k + m) :=
      hp.mul (homogeneousComponent_isHomogeneous m u)
    rw [homogeneousComponent_of_mem hhom]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_range, not_lt] at hmem
    rw [homogeneousComponent_eq_zero (d - k) u (Nat.lt_of_succ_le hmem), mul_zero]

/-- Conversely, if `S_d ⊆ (L_1^{r_1}, ..., L_s^{r_s})` with `r_i ≤ d`, then `Φ_d` is
surjective. -/
theorem surjective_homogeneousMulMap_of_le_span_pow
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d)
    (hJ : homogeneousSubmodule (Fin (n + 1)) R d ≤
      (Ideal.span (Set.range fun i ↦ L i ^ r i)).restrictScalars R) :
    Function.Surjective (homogeneousMulMap L hL r d hr) := by
  rw [surjective_homogeneousMulMap_iff_sum_span]
  intro g hg
  have hgJ : g ∈ Ideal.span (Set.range fun i ↦ L i ^ r i) := hJ hg
  rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hgJ
  obtain ⟨u, hu⟩ := hgJ
  refine ⟨fun i ↦ ⟨homogeneousComponent (d - r i) (u i),
    homogeneousComponent_isHomogeneous (d - r i) (u i)⟩, ?_⟩
  have hcomp := congrArg (homogeneousComponent d) hu
  rw [homogeneousComponent_eq_self hg, map_sum] at hcomp
  rw [← hcomp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (L i ^ r i).IsHomogeneous (r i) := by
    simpa [mul_one] using (hL i).pow (r i)
  rw [smul_eq_mul, mul_comm (u i), homogeneousComponent_mul_homogeneous d (r i) hpow (hr i)]

private theorem homogeneousMulMap_congr
    {L₁ L₂ : ι → MvPolynomial (Fin (n + 1)) R}
    (hL₁ : ∀ i, (L₁ i).IsHomogeneous 1) (hL₂ : ∀ i, (L₂ i).IsHomogeneous 1)
    (hEq : ∀ i, L₁ i = L₂ i) (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d) :
    homogeneousMulMap L₁ hL₁ r d hr = homogeneousMulMap L₂ hL₂ r d hr := by
  ext1 h
  apply Subtype.ext
  simp only [coe_homogeneousMulMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hEq i]

end HomogeneousMulMap

/-! ### 2. Maximal-Minor Characterization of Surjectivity -/

section MinorWitness

/-- **Maximal-minor witness (forward direction)**: a surjective linear map between finitely
free vector spaces over a field has a square submatrix of its coordinate matrix with nonzero
determinant. -/
theorem exists_minor_det_ne_zero_of_surjective
    {K M N α β : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B_M : Module.Basis α K M) (B_N : Module.Basis β K N)
    {T : M →ₗ[K] N} (hT : Function.Surjective T) :
    ∃ σ : β → α, ((LinearMap.toMatrix B_M B_N T).submatrix id σ).det ≠ 0 := by
  let s : Set N := Set.range fun a ↦ T (B_M a)
  have hs : ⊤ ≤ Submodule.span K s := by
    intro y _
    obtain ⟨x, rfl⟩ := hT y
    have hx : x ∈ Submodule.span K (Set.range B_M) := by
      rw [B_M.span_eq]; exact Submodule.mem_top
    have hmap : T x ∈ Submodule.map T (Submodule.span K (Set.range B_M)) :=
      Submodule.mem_map_of_mem hx
    rw [Submodule.map_span] at hmap
    simp [s, Set.range_comp'] at hmap ⊢
  let B_span := Module.Basis.ofSpan hs
  let e : β ≃ _ := B_N.indexEquiv B_span
  let B_N' : Module.Basis β K N := B_span.reindex e.symm
  have hsub : ∀ b : β, ∃ a : α, T (B_M a) = B_N' b := by
    intro b
    have hmem : B_N' b ∈ Set.range B_span := ⟨e b, by simp [B_N']⟩
    exact Module.Basis.ofSpan_subset hs hmem
  choose σ hσ using hsub
  refine ⟨σ, ?_⟩
  have hmat : (LinearMap.toMatrix B_M B_N T).submatrix id σ = B_N.toMatrix B_N' := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, LinearMap.toMatrix_apply,
      Module.Basis.toMatrix_apply, hσ j]
  rw [hmat]
  exact Matrix.det_ne_zero_of_right_inverse (B_N.toMatrix_mul_toMatrix_flip (b' := B_N'))

/-- **Maximal-minor witness (converse)**: if a square submatrix of columns of the matrix of `T`
has nonzero determinant over a field, then `T` is surjective. -/
theorem surjective_of_minor_det_ne_zero
    {K M N α β : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B_M : Module.Basis α K M) (B_N : Module.Basis β K N)
    {T : M →ₗ[K] N} {σ : β → α}
    (hdet : ((LinearMap.toMatrix B_M B_N T).submatrix id σ).det ≠ 0) :
    Function.Surjective T := by
  intro y
  let M_sq : Matrix β β K := (LinearMap.toMatrix B_M B_N T).submatrix id σ
  let c : β → K := M_sq⁻¹ *ᵥ (B_N.repr y)
  refine ⟨∑ j : β, c j • B_M (σ j), ?_⟩
  apply B_N.repr.injective
  ext i
  change B_N.coord i (T (∑ j : β, c j • B_M (σ j))) = B_N.coord i y
  rw [map_sum, map_sum]
  have hrepr : ∀ j : β, B_N.coord i (T (c j • B_M (σ j))) = M_sq i j * c j := by
    intro j
    rw [map_smul, map_smul, smul_eq_mul, mul_comm (c j)]
    simp only [M_sq, Matrix.submatrix_apply, id_eq, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  simp_rw [hrepr]
  change (M_sq *ᵥ c) i = (B_N.repr y) i
  have hunit : IsUnit M_sq.det := isUnit_iff_ne_zero.mpr hdet
  rw [show c = M_sq⁻¹ *ᵥ (B_N.repr y) from rfl, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M_sq hunit, Matrix.one_mulVec]

end MinorWitness

/-! ### 3. Monomial Bases and Base Change for `homogeneousMulMap` -/

section BaseChange

private noncomputable def homogCodEquiv (n d : ℕ) :
    ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d) ≃
      {s : Fin (n + 1) →₀ ℕ // s.degree = d} :=
  Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private noncomputable def homogCodBasis (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) :
    Module.Basis ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d) R
      (homogeneousSubmodule (Fin (n + 1)) R d) :=
  (TauCeti.homogeneousMonomialBasis d).reindex (homogCodEquiv n d).symm

private noncomputable def homogDomBasis {n : ℕ} {ι : Type*} [Fintype ι]
    (R : Type*) [CommRing R] (r : ι → ℕ) (d : ℕ) :
    Module.Basis (Σ i : ι, ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag (d - r i)))
      R (Π i, homogeneousSubmodule (Fin (n + 1)) R (d - r i)) :=
  Pi.basis fun i ↦ homogCodBasis n R (d - r i)

private theorem toMatrix_homogeneousMulMap_apply
    {n : ℕ} {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d)
    (t : ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d))
    (js : Σ i : ι, ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag (d - r i))) :
    LinearMap.toMatrix (homogDomBasis R r d) (homogCodBasis n R d)
        (homogeneousMulMap L hL r d hr) t js =
      (L js.1 ^ r js.1 * MvPolynomial.monomial js.2.1 1).coeff t.1 := by
  rw [LinearMap.toMatrix_apply, homogCodBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  have hrepr :
      (TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := R) d).repr
        (homogeneousMulMap L hL r d hr (homogDomBasis R r d js)) ((homogCodEquiv n d) t) =
      ((homogeneousMulMap L hL r d hr (homogDomBasis R r d js) :
        homogeneousSubmodule (Fin (n + 1)) R d) : MvPolynomial (Fin (n + 1)) R).coeff t.1 :=
    TauCeti.homogeneousMonomialBasis_repr_apply d _ _
  rw [hrepr, coe_homogeneousMulMap_apply]
  have hsingle : homogDomBasis R r d js =
      Pi.single js.1 (homogCodBasis n R (d - r js.1) js.2) :=
    Pi.basis_apply _ js
  rw [hsingle]
  have hterm : ∀ i : ι,
      L i ^ r i * (((Pi.single js.1 (homogCodBasis n R (d - r js.1) js.2) :
          Π k, homogeneousSubmodule (Fin (n + 1)) R (d - r k)) i :
        homogeneousSubmodule (Fin (n + 1)) R (d - r i)) : MvPolynomial (Fin (n + 1)) R) =
      if i = js.1 then L js.1 ^ r js.1 * MvPolynomial.monomial js.2.1 1 else 0 := by
    intro i
    by_cases hi : i = js.1
    · subst hi
      simp [homogCodBasis, homogCodEquiv, TauCeti.coe_homogeneousMonomialBasis]
    · simp [hi]
  simp_rw [hterm, Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ js.1) h]

private theorem toMatrix_homogeneousMulMap_map
    {n : ℕ} {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (f : R →+* S)
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d) :
    (LinearMap.toMatrix (homogDomBasis R r d) (homogCodBasis n R d)
        (homogeneousMulMap L hL r d hr)).map f =
      LinearMap.toMatrix (homogDomBasis S r d) (homogCodBasis n S d)
        (homogeneousMulMap (fun i ↦ MvPolynomial.map f (L i))
          (fun i ↦ (hL i).map f) r d hr) := by
  ext t js
  rw [Matrix.map_apply, toMatrix_homogeneousMulMap_apply, toMatrix_homogeneousMulMap_apply]
  rw [← MvPolynomial.coeff_map, map_mul, map_pow, MvPolynomial.map_monomial, map_one]

private theorem det_submatrix_homogeneousMulMap_map
    {n : ℕ} {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (f : R →+* S)
    (L : ι → MvPolynomial (Fin (n + 1)) R) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d)
    (σ : ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d) →
      Σ i : ι, ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag (d - r i))) :
    f (((LinearMap.toMatrix (homogDomBasis R r d) (homogCodBasis n R d)
        (homogeneousMulMap L hL r d hr)).submatrix id σ).det) =
      ((LinearMap.toMatrix (homogDomBasis S r d) (homogCodBasis n S d)
        (homogeneousMulMap (fun i ↦ MvPolynomial.map f (L i))
          (fun i ↦ (hL i).map f) r d hr)).submatrix id σ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    toMatrix_homogeneousMulMap_map]

private theorem surjective_specialization_of_minor
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Type*} [CommRing B] {κ : Type*} [Field κ] (π : B →+* κ)
    (L_B : ι → MvPolynomial (Fin (n + 1)) B) (hL_B : ∀ i, (L_B i).IsHomogeneous 1)
    (r : ι → ℕ) (A : ℕ) (hr : ∀ i, r i ≤ A)
    (σ : ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag A) →
      Σ i : ι, ↥((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag (A - r i)))
    (hunit : IsUnit (((LinearMap.toMatrix (homogDomBasis B r A) (homogCodBasis n B A)
      (homogeneousMulMap L_B hL_B r A hr)).submatrix id σ).det)) :
    Function.Surjective (homogeneousMulMap (fun i ↦ MvPolynomial.map π (L_B i))
      (fun i ↦ (hL_B i).map π) r A hr) := by
  have hdet_κ :
      ((LinearMap.toMatrix (homogDomBasis κ r A) (homogCodBasis n κ A)
        (homogeneousMulMap (fun i ↦ MvPolynomial.map π (L_B i))
          (fun i ↦ (hL_B i).map π) r A hr)).submatrix id σ).det ≠ 0 := by
    rw [← det_submatrix_homogeneousMulMap_map π L_B hL_B r A hr σ]
    exact (hunit.map π).ne_zero
  exact surjective_of_minor_det_ne_zero (homogDomBasis κ r A) (homogCodBasis n κ A) hdet_κ

/-- **Minor lift back to `ℂ`**: given a lift `L_B` of `L` along an injective ring homomorphism
`ι_B : B →+* ℂ` and a specialization `π : B →+* κ` into a field `κ`, surjectivity of the
homogeneous multiplication map over `κ` lifts back to surjectivity over `ℂ`. -/
theorem amplified_homogeneousMulMap_surjective
    {n : ℕ} {ι : Type*} [Fintype ι]
    {B : Type*} [CommRing B] (ι_B : B →+* ℂ) (hinj : Function.Injective ι_B)
    {κ : Type*} [Field κ] (π : B →+* κ)
    (L_B : ι → MvPolynomial (Fin (n + 1)) B) (hL_B : ∀ i, (L_B i).IsHomogeneous 1)
    {L : ι → MvPolynomial (Fin (n + 1)) ℂ} (hL : ∀ i, (L i).IsHomogeneous 1)
    (hlift : ∀ i, MvPolynomial.map ι_B (L_B i) = L i)
    (s : ι → ℕ) (D : ℕ) (hs : ∀ i, s i ≤ D)
    (hsurj_κ : Function.Surjective (homogeneousMulMap (fun i ↦ MvPolynomial.map π (L_B i))
      (fun i ↦ (hL_B i).map π) s D hs)) :
    Function.Surjective (homogeneousMulMap L hL s D hs) := by
  let _ : DecidableEq ι := Classical.decEq ι
  obtain ⟨σ, hσ⟩ := exists_minor_det_ne_zero_of_surjective
    (homogDomBasis κ s D) (homogCodBasis n κ D) hsurj_κ
  have hdet_B_ne :
      ((LinearMap.toMatrix (homogDomBasis B s D) (homogCodBasis n B D)
        (homogeneousMulMap L_B hL_B s D hs)).submatrix id σ).det ≠ 0 := by
    intro hzero
    apply hσ
    rw [← det_submatrix_homogeneousMulMap_map π L_B hL_B s D hs σ, hzero, map_zero]
  have hmap := det_submatrix_homogeneousMulMap_map ι_B L_B hL_B s D hs σ
  rw [homogeneousMulMap_congr (fun i ↦ (hL_B i).map ι_B) hL hlift] at hmap
  have hdet_ℂ_ne :
      ((LinearMap.toMatrix (homogDomBasis ℂ s D) (homogCodBasis n ℂ D)
        (homogeneousMulMap L hL s D hs)).submatrix id σ).det ≠ 0 := by
    intro hzero
    apply hdet_B_ne
    apply hinj
    rw [map_zero, hmap, hzero]
  exact surjective_of_minor_det_ne_zero (homogDomBasis ℂ s D) (homogCodBasis n ℂ D) hdet_ℂ_ne

end BaseChange

/-! ### 4. Spreading Out and Jacobson Specialization to a Finite Field -/

section Specialization

private theorem exists_finiteField_hom (B : Type) [CommRing B] [Algebra ℤ B]
    [Algebra.FiniteType ℤ B] [Nontrivial B] :
    ∃ (κ : Type) (_ : Field κ) (_ : Finite κ), Nonempty (B →+* κ) := by
  obtain ⟨𝔪, _, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  have hfin : Finite (B ⧸ 𝔪) :=
    Ideal.finite_quotient_of_finiteType Int.finite_quotient_of_isMaximal 𝔪
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  exact ⟨B ⧸ 𝔪, inferInstance, hfin, ⟨Ideal.Quotient.mk 𝔪⟩⟩

/-- **Spreading out and Jacobson specialization**: given `L_i` over `ℂ` such that `Φ_A` is
surjective, there exist a finite-type `ℤ`-subalgebra `B ⊆ ℂ`, a finite residue field `κ`, a
ring homomorphism `π : B →+* κ`, and lifts `L_B` of `L` whose specialization along `π` yields a
surjective multiplication map `Φ_A` over `κ`. -/
theorem exists_finiteField_specialization
    {n : ℕ} {ι : Type*} [Fintype ι]
    (L : ι → MvPolynomial (Fin (n + 1)) ℂ) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (A : ℕ) (hr : ∀ i, r i ≤ A)
    (hcov : Function.Surjective (homogeneousMulMap L hL r A hr)) :
    ∃ (B : Subalgebra ℤ ℂ) (κ : Type) (_ : Field κ) (_ : Finite κ) (π : B →+* κ)
      (L_B : ι → MvPolynomial (Fin (n + 1)) B) (hL_B : ∀ i, (L_B i).IsHomogeneous 1),
      (∀ i, MvPolynomial.map B.val.toRingHom (L_B i) = L i) ∧
      Function.Surjective (homogeneousMulMap (fun i ↦ MvPolynomial.map π (L_B i))
        (fun i ↦ (hL_B i).map π) r A hr) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  obtain ⟨σ, hσ⟩ := exists_minor_det_ne_zero_of_surjective
    (homogDomBasis ℂ r A) (homogCodBasis n ℂ A) hcov
  let det_val : ℂ :=
    ((LinearMap.toMatrix (homogDomBasis ℂ r A) (homogCodBasis n ℂ A)
      (homogeneousMulMap L hL r A hr)).submatrix id σ).det
  let S : Finset ℂ :=
    insert det_val⁻¹ (Finset.univ.biUnion fun i ↦ (L i).support.image (L i).coeff)
  let B : Subalgebra ℤ ℂ := Algebra.adjoin ℤ (S : Set ℂ)
  have hcoeff_mem : ∀ i α, (L i).coeff α ∈ B := by
    intro i α
    by_cases hα : α ∈ (L i).support
    · refine Algebra.subset_adjoin ?_
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hα⟩))
    · rw [notMem_support_iff.mp hα]
      exact B.zero_mem
  let L_B : ι → MvPolynomial (Fin (n + 1)) B := fun i ↦
    ∑ α ∈ (L i).support, MvPolynomial.monomial α ⟨(L i).coeff α, hcoeff_mem i α⟩
  have hL_B : ∀ i, (L_B i).IsHomogeneous 1 := by
    intro i
    refine Submodule.sum_mem (homogeneousSubmodule (Fin (n + 1)) B 1) fun α hα ↦ ?_
    have hαdeg : α.degree = 1 := by
      have hw := hL i (mem_support_iff.mp hα)
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact hw
    exact isHomogeneous_monomial _ hαdeg
  have hL_lift : ∀ i, MvPolynomial.map B.val.toRingHom (L_B i) = L i := by
    intro i
    simp only [L_B, map_sum, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe]
    exact (MvPolynomial.as_sum (L i)).symm
  let inv_B : B :=
    ⟨det_val⁻¹, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))⟩
  let d_B : B :=
    ((LinearMap.toMatrix (homogDomBasis B r A) (homogCodBasis n B A)
      (homogeneousMulMap L_B hL_B r A hr)).submatrix id σ).det
  have hd_val : B.val.toRingHom d_B = det_val := by
    change B.val.toRingHom (((LinearMap.toMatrix (homogDomBasis B r A) (homogCodBasis n B A)
      (homogeneousMulMap L_B hL_B r A hr)).submatrix id σ).det) = det_val
    rw [det_submatrix_homogeneousMulMap_map B.val.toRingHom L_B hL_B r A hr σ,
      homogeneousMulMap_congr (fun i ↦ (hL_B i).map B.val.toRingHom) hL hL_lift]
  have hd_unit : IsUnit d_B := by
    refine isUnit_iff_exists_inv.mpr ⟨inv_B, ?_⟩
    apply Subtype.ext
    rw [MulMemClass.coe_mul, OneMemClass.coe_one]
    change B.val.toRingHom d_B * det_val⁻¹ = 1
    rw [hd_val, mul_inv_cancel₀ hσ]
  have _ : Algebra.FiniteType ℤ B := ⟨(Subalgebra.fg_top B).mpr (Subalgebra.fg_adjoin_finset S)⟩
  obtain ⟨κ, _, _, ⟨π⟩⟩ := exists_finiteField_hom B
  exact ⟨B, κ, inferInstance, inferInstance, π, L_B, hL_B, hL_lift,
    surjective_specialization_of_minor π L_B hL_B r A hr σ hd_unit⟩

end Specialization

/-! ### 5. Frobenius Residue Decomposition and Bracket-Power Coverage -/

section FrobeniusCoverage

private theorem exists_pow_eq_of_perfect {κ : Type*} [CommSemiring κ]
    (p : ℕ) [PerfectRing κ p] (e : ℕ) (a : κ) :
    ∃ b : κ, b ^ p ^ e = a := by
  induction e generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ e ih =>
    obtain ⟨c, hc⟩ := (PerfectRing.bijective_frobenius (R := κ) (p := p)).2 a
    obtain ⟨b, hb⟩ := ih c
    refine ⟨b, ?_⟩
    rw [pow_succ, pow_mul, hb]
    exact hc

/-- **Frobenius residue decomposition (`eq:frobdecomp`)**: over a perfect field `κ` of exponential
characteristic `p`, every polynomial `G ∈ κ[y_0, ..., y_n]` admits a decomposition
`G = ∑_{0 ≤ λ_j < q} h_λ^q y^λ` (`q = p^e`), and if `G` is homogeneous of degree `D`, each `h_λ`
is homogeneous of degree `(D - |λ|) / q` with `q * deg h_λ + |λ| = D` whenever `h_λ ≠ 0`. -/
theorem frobenius_residue_decomp
    {n : ℕ} {κ : Type*} [Field κ] (p : ℕ) [ExpChar κ p] [PerfectRing κ p]
    (e : ℕ) (G : MvPolynomial (Fin (n + 1)) κ) :
    let q := p ^ e
    ∃ h : (Fin (n + 1) → Fin q) → MvPolynomial (Fin (n + 1)) κ,
      G = ∑ lam : Fin (n + 1) → Fin q,
        (h lam) ^ q *
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun j ↦ (lam j : ℕ)) 1 ∧
      (∀ D, G.IsHomogeneous D → ∀ lam,
        (h lam).IsHomogeneous ((D - ∑ j, (lam j : ℕ)) / q) ∧
        (h lam ≠ 0 → q * ((D - ∑ j, (lam j : ℕ)) / q) + ∑ j, (lam j : ℕ) = D)) := by
  classical
  intro q
  have hq_pos : 0 < q := expChar_pow_pos κ p e
  have : NeZero q := ⟨hq_pos.ne'⟩
  let _ : Module (MvPolynomial (Fin (n + 1)) κ) (MvPolynomial (Fin (n + 1)) κ) :=
    (MvPolynomial.expand q : MvPolynomial (Fin (n + 1)) κ →ₐ[κ] _).toRingHom.toAlgebra.toModule
  let B := TauCeti.MvPolynomial.basisExpand (Fin (n + 1)) κ q
  let toIdx : (Fin (n + 1) → Fin q) ≃ (Fin (n + 1) →₀ Fin q) :=
    Finsupp.equivFunOnFinite.symm
  let g : (Fin (n + 1) → Fin q) → MvPolynomial (Fin (n + 1)) κ :=
    fun lam ↦ B.repr G (toIdx lam)
  have hroots : ∀ lam : Fin (n + 1) → Fin q,
      ∃ h_lam : MvPolynomial (Fin (n + 1)) κ,
        h_lam ^ q = MvPolynomial.expand q (g lam) ∧
        h_lam.support ⊆ (g lam).support := by
    intro lam
    have hcoeff : ∀ α ∈ (g lam).support,
        ∃ d : κ, d ^ p ^ e = (RingHom.id κ) ((g lam).coeff α) :=
      fun α _ ↦ exists_pow_eq_of_perfect p e ((g lam).coeff α)
    choose d hd using hcoeff
    let d' : (Fin (n + 1) →₀ ℕ) → κ := fun α ↦ if hα : α ∈ (g lam).support then d α hα else 0
    refine ⟨∑ α ∈ (g lam).support, MvPolynomial.monomial α (d' α), ?_, ?_⟩
    · have hmap : MvPolynomial.map (iterateFrobenius κ p e)
          (∑ α ∈ (g lam).support, MvPolynomial.monomial α (d' α)) =
          MvPolynomial.map (RingHom.id κ) (g lam) := by
        rw [map_sum]
        conv_rhs => rw [MvPolynomial.as_sum (g lam), map_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, iterateFrobenius_def]
        dsimp only [d']
        split_ifs
        rw [hd α hα, RingHom.id_apply]
      rw [← MvPolynomial.map_iterateFrobenius_expand (p := p) _ e, MvPolynomial.map_expand, hmap,
        MvPolynomial.map_id]
    · intro β hβ
      rw [mem_support_iff, coeff_sum] at hβ
      obtain ⟨α, hα, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      rw [coeff_monomial] at hnz
      split_ifs at hnz with hEq
      · exact hEq ▸ hα
      · exact absurd rfl hnz
  choose h hh_pow hh_supp using hroots
  refine ⟨h, ?_, ?_⟩
  · conv_lhs => rw [← B.sum_repr G]
    rw [← Equiv.sum_comp toIdx]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    change (MvPolynomial.expand q) (g lam) * B (toIdx lam) = _
    rw [← hh_pow lam, TauCeti.MvPolynomial.basisExpand_apply]
    rw [show (toIdx lam).mapRange Fin.val (Fin.val_zero q) =
        Finsupp.equivFunOnFinite.symm (fun j ↦ (lam j : ℕ)) from by
      ext j; simp [toIdx]]
  · intro D hGD lam
    have hdeg_g : ∀ α ∈ (g lam).support,
        q * α.degree + ∑ j, (lam j : ℕ) = D := by
      intro α hα
      have hne : (g lam).coeff α ≠ 0 := mem_support_iff.mp hα
      have hcoeff_eq : (g lam).coeff α =
          G.coeff (q • α + (toIdx lam).mapRange Fin.val (Fin.val_zero q)) :=
        MvPolynomial.coeff_basisExpand_repr G (toIdx lam) α
      rw [hcoeff_eq] at hne
      have hD := hGD hne
      rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, map_add, map_nsmul, smul_eq_mul] at hD
      have hlam_deg : ((toIdx lam).mapRange Fin.val (Fin.val_zero q)).degree =
          ∑ j, (lam j : ℕ) := by
        rw [Finsupp.degree_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [toIdx, Finsupp.mapRange_apply]
      rwa [hlam_deg] at hD
    have hhom_h : (h lam).IsHomogeneous ((D - ∑ j, (lam j : ℕ)) / q) := by
      intro α hα
      have hαg : α ∈ (g lam).support := hh_supp lam (mem_support_iff.mpr hα)
      have hEq := hdeg_g α hαg
      have hsub : q * α.degree = D - ∑ j, (lam j : ℕ) := by omega
      rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, ← hsub, Nat.mul_div_cancel_left _ hq_pos]
    refine ⟨hhom_h, fun hne ↦ ?_⟩
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hne
    have hαg : α ∈ (g lam).support := hh_supp lam hα
    have hEq := hdeg_g α hαg
    have hα_deg : α.degree = (D - ∑ j, (lam j : ℕ)) / q := by
      have hw := hhom_h (mem_support_iff.mp hα)
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      exact hw
    rwa [hα_deg] at hEq

/-- **Frobenius bracket-power coverage (`eq:frobcoverage`)**: if `J ⊆ κ[y_0, ..., y_n]` is an
ideal over a perfect field `κ` of prime-power exponential characteristic `p` containing `S_A`,
then for every `e : ℕ`, with `q = p ^ e` and `D_q = q * A + n * (q - 1)`, we have
`S_{D_q} ⊆ J^[q]`. -/
theorem frobeniusBracketPow_coverage
    {n : ℕ} {κ : Type*} [Field κ] (p : ℕ) [ExpChar κ p] [PerfectRing κ p]
    (J : Ideal (MvPolynomial (Fin (n + 1)) κ)) (A : ℕ)
    (hJA : homogeneousSubmodule (Fin (n + 1)) κ A ≤ J.restrictScalars κ) (e : ℕ) :
    let q := p ^ e
    let D_q := q * A + n * (q - 1)
    homogeneousSubmodule (Fin (n + 1)) κ D_q ≤ (J.frobeniusBracketPow p e).restrictScalars κ := by
  intro q D_q G hG
  change G ∈ J.frobeniusBracketPow p e
  have hq_pos : 0 < q := expChar_pow_pos κ p e
  have hJt := ideal_contains_homogeneous_of_ge J A hJA
  obtain ⟨h, hG_eq, hdeg⟩ := frobenius_residue_decomp p e G
  rw [hG_eq]
  refine Ideal.sum_mem _ fun lam _ ↦ ?_
  by_cases hzero : h lam = 0
  · rw [hzero, zero_pow hq_pos.ne', zero_mul]
    exact Ideal.zero_mem _
  · obtain ⟨hhom, hmul_eq⟩ := hdeg D_q hG lam
    have hmul_eq' := hmul_eq hzero
    have hlam_bound : ∑ j : Fin (n + 1), (lam j : ℕ) ≤ (n + 1) * (q - 1) := by
      calc ∑ j : Fin (n + 1), (lam j : ℕ)
          ≤ ∑ _j : Fin (n + 1), (q - 1) :=
            Finset.sum_le_sum fun j _ ↦ Nat.le_pred_of_lt (lam j).isLt
        _ = (n + 1) * (q - 1) := by simp
    have hq_mul_ge : q * A ≤ q * ((D_q - ∑ j, (lam j : ℕ)) / q) + (q - 1) := by
      have h1 : q * ((D_q - ∑ j, (lam j : ℕ)) / q) + (n + 1) * (q - 1) ≥
          q * ((D_q - ∑ j, (lam j : ℕ)) / q) + ∑ j, (lam j : ℕ) :=
        Nat.add_le_add_left hlam_bound _
      rw [hmul_eq'] at h1
      have h2 : q * A + n * (q - 1) ≤
          q * ((D_q - ∑ j, (lam j : ℕ)) / q) + (q - 1) + n * (q - 1) := by
        simpa [D_q, add_mul, one_mul, add_assoc, add_left_comm, add_comm] using h1
      exact Nat.le_of_add_le_add_right h2
    have hdeg_ge : A ≤ (D_q - ∑ j, (lam j : ℕ)) / q := by
      by_contra hlt
      rw [not_le] at hlt
      have h3 : q * (((D_q - ∑ j, (lam j : ℕ)) / q) + 1) ≤ q * A :=
        Nat.mul_le_mul_left q hlt
      rw [mul_add, mul_one] at h3
      omega
    have hh_mem_J : h lam ∈ J := hJt _ hdeg_ge hhom
    have hh_pow_mem : (h lam) ^ q ∈ J.frobeniusBracketPow p e := by
      rw [Ideal.frobeniusBracketPow_def]
      simpa [iterateFrobenius_def] using
        Ideal.mem_map_of_mem (iterateFrobenius (MvPolynomial (Fin (n + 1)) κ) p e) hh_mem_J
    exact Ideal.mul_mem_right _ _ hh_pow_mem

/-- Over a perfect field `κ` of exponential characteristic `p`, surjectivity of `Φ_A` implies
surjectivity of the Frobenius-amplified map `Φ_{D_q}` for every `e : ℕ`. -/
theorem surjective_amplified_homogeneousMulMap_over_charP
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Field κ] (p : ℕ) [ExpChar κ p] [PerfectRing κ p]
    (L : ι → MvPolynomial (Fin (n + 1)) κ) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (A : ℕ) (hr : ∀ i, r i ≤ A)
    (hcov : Function.Surjective (homogeneousMulMap L hL r A hr)) (e : ℕ) :
    let q := p ^ e
    let D_q := q * A + n * (q - 1)
    have hqr : ∀ i, q * r i ≤ D_q := fun i ↦ by
      calc q * r i ≤ q * A := Nat.mul_le_mul_left q (hr i)
        _ ≤ D_q := Nat.le_add_right _ _
    Function.Surjective (homogeneousMulMap L hL (fun i ↦ q * r i) D_q hqr) := by
  intro q D_q hqr
  let J : Ideal (MvPolynomial (Fin (n + 1)) κ) := Ideal.span (Set.range fun i ↦ L i ^ r i)
  have hJA : homogeneousSubmodule (Fin (n + 1)) κ A ≤ J.restrictScalars κ :=
    span_pow_contains_homogeneous_of_ge L hL r A hr hcov A le_rfl
  have hJD := frobeniusBracketPow_coverage p J A hJA e
  have hJ_span : J.frobeniusBracketPow p e =
      Ideal.span (Set.range fun i ↦ L i ^ (q * r i)) := by
    rw [Ideal.frobeniusBracketPow_span]
    congr 1
    ext f
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [← pow_mul, mul_comm (r i) q]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨L i ^ r i, ⟨i, rfl⟩, by rw [← pow_mul, mul_comm q (r i)]⟩
  rw [hJ_span] at hJD
  exact surjective_homogeneousMulMap_of_le_span_pow L hL (fun i ↦ q * r i) D_q hqr hJD

end FrobeniusCoverage

/-! ### 6. Lifting the Amplified Minor Back to `ℂ` -/

section LiftToComplex

/-- **Algebraic Frobenius amplification over `ℂ`**: if
`L_1, ..., L_s ∈ ℂ[y_0, ..., y_n]` are linear forms and `r_i ≤ A` satisfy
`S_A = ∑ i, L_i^{r_i} S_{A - r_i}` (`Φ_A` surjective), then there exists a prime `p` such that for
every `e : ℕ`, with `q = p ^ e` and `D_q = q * A + n * (q - 1)`, the amplified map `Φ_{D_q}` with
exponents `q * r_i` is surjective over `ℂ`. -/
theorem exists_prime_amplified_homogeneousMulMap_surjective
    {n : ℕ} {ι : Type*} [Fintype ι]
    (L : ι → MvPolynomial (Fin (n + 1)) ℂ) (hL : ∀ i, (L i).IsHomogeneous 1)
    (r : ι → ℕ) (A : ℕ) (hr : ∀ i, r i ≤ A)
    (hcov : Function.Surjective (homogeneousMulMap L hL r A hr)) :
    ∃ p : ℕ, p.Prime ∧ ∀ e : ℕ,
      let q := p ^ e
      let D_q := q * A + n * (q - 1)
      have hqr : ∀ i, q * r i ≤ D_q := fun i ↦ by
        calc q * r i ≤ q * A := Nat.mul_le_mul_left q (hr i)
          _ ≤ D_q := Nat.le_add_right _ _
      Function.Surjective (homogeneousMulMap L hL (fun i ↦ q * r i) D_q hqr) := by
  obtain ⟨B, κ, _, _, π, L_B, hL_B, hL_lift, hsurj_κ⟩ :=
    exists_finiteField_specialization L hL r A hr hcov
  let p := ringChar κ
  have hp_prime : p.Prime :=
    (CharP.char_is_prime_or_zero κ p).resolve_right (CharP.char_ne_zero_of_finite κ p)
  have : CharP κ p := ringChar.charP κ
  have : ExpChar κ p := ExpChar.prime hp_prime
  have : PerfectRing κ p := PerfectRing.ofFiniteOfIsReduced p κ
  refine ⟨p, hp_prime, fun e ↦ ?_⟩
  intro q D_q hqr
  let L_κ := fun i ↦ MvPolynomial.map π (L_B i)
  let hL_κ := fun i ↦ (hL_B i).map π
  have hsurj_κ_e :
      Function.Surjective (homogeneousMulMap L_κ hL_κ (fun i ↦ q * r i) D_q hqr) :=
    surjective_amplified_homogeneousMulMap_over_charP p L_κ hL_κ r A hr hsurj_κ e
  exact amplified_homogeneousMulMap_surjective B.val.toRingHom Subtype.val_injective π
    L_B hL_B hL hL_lift (fun i ↦ q * r i) D_q hqr hsurj_κ_e

end LiftToComplex

end Papers.arxiv_2609_05866
