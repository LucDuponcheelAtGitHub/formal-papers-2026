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

public import PaperLib.Combinatorics.SymmetricFunction.SeventhVariation.InternalQuotient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Elementary Finite-Field, Projective-Line, and Permutation Lemmas

This module formalizes Section 2.1 ("A few elementary lemmas") of Darij Grinberg,
*"The $V/L$ recursion for Macdonald's 7th Variation Schur polynomials"*, `arXiv:2605.26775v2`
(June 1, 2026; dedicated under CC0 1.0), proved under standard Lean axioms.

Over a finite field `F` of cardinality `q`, it establishes:

1. **Sums over projective lines vs. nonzero vectors**: for any
   finite-dimensional `F`-vector space `V` and any `F`-vector space `A`, summing `b_L` over all
   lines `L ⊆ V` equals `-∑_{w ∈ V \ {0}} b_{span_F {w}}`. Formulations are provided for
   `Projectivization F V`, `{L : Submodule F V // finrank = 1}`, conditional `finsum`, and ambient
   subspaces `L ≤ V` inside an outer space `W`.
2. **Nonzero product on a spanned line**: for any nonzero `v ∈ A`,
   `π(span_F {v}) = -v^{q - 1}`.
3. **Power sums over a finite field**: `∑_{α ∈ F} α^i = 0` (and its image
   in any commutative `F`-algebra `A`) whenever `i < |F| - 1`.
4. **Low-degree multivariate polynomial sums over `F^n`**: for any
   polynomial `P ∈ A[t_1, ..., t_n]` over a commutative `F`-algebra `A` whose monomials all have
   total degree strictly less than `n (|F| - 1)` (equivalently
   `P = 0 ∨ P.totalDegree < n * (|F| - 1)`, avoiding the `n = 0` totalized zero-degree edge case),
   the sum `∑_{α ∈ F^n} P(α_1, ..., α_n)` vanishes.
5. **Frobenius-sum power vanishing on `V \ {0}`**: for any `k > 0`,
   `a : Fin k → ℕ`, and finite-dimensional `F`-subspace `V ⊆ A` of dimension `n > k`, the power sum
   `∑_{w ∈ V \ {0}} w^{(q - 1)(q^{a_1} + ... + q^{a_k})}` vanishes.
6. **Combinatorial permutation gap lemma**: for strictly decreasing integer
   tuples `α, β : Fin n → ℤ` satisfying `α i - β i ∈ {0, 1}` for all `i` and any non-identity
   permutation `σ ≠ 1` of `Fin n`, there exists `i : Fin n` with `α i - β (σ i) ∉ {0, 1}`.
7. **Sharpness and non-vacuity benchmarks**: sharpness of the finite-field power sum at `i = q - 1`
   on `ZMod 3`, sharpness of Frobenius-sum vanishing at `dim V = k = 1` on `(ZMod 2)[X]` alongside
   non-vacuous vanishing at `dim V = 2 > k = 1` on `MvPolynomial (Fin 2) (ZMod 2)`, and a concrete
   `Fin 3` witness for the permutation gap lemma.

## Main declarations

* `Papers.arxiv_2605_26775.finsum_projectivization_eq_neg_finsum_nonzero`,
  `Papers.arxiv_2605_26775.finsum_projectivization_submodule_eq_neg_finsum_span`,
  `Papers.arxiv_2605_26775.finsum_subtype_finrank_eq_one_eq_neg_finsum_span`,
  `Papers.arxiv_2605_26775.finsum_cond_finrank_eq_one_eq_neg_finsum_cond_ne_zero`,
  `Papers.arxiv_2605_26775.finsum_submodule_le_finrank_eq_one_eq_neg_finsum_span`: sums over lines
  vs. nonzero vectors.
* `Papers.arxiv_2605_26775.nonzeroProd_span_singleton_eq`: nonzero vector product on a line
  `\label{lem.pispanv}`.
* `Papers.arxiv_2605_26775.sum_pow_eq_zero_of_lt_card_sub_one`,
  `Papers.arxiv_2605_26775.finsum_pow_eq_zero_of_lt_natCard_sub_one`,
  `Papers.arxiv_2605_26775.sum_algebraMap_pow_eq_zero_of_lt_card_sub_one`,
  `Papers.arxiv_2605_26775.finsum_algebraMap_pow_eq_zero_of_lt_natCard_sub_one`: power sums over
  `F` for `i < |F| - 1`.
* `Papers.arxiv_2605_26775.sum_aeval_eq_zero_of_support_lt`,
  `Papers.arxiv_2605_26775.sum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt`,
  `Papers.arxiv_2605_26775.sum_aeval_eq_zero_of_totalDegree_lt`,
  `Papers.arxiv_2605_26775.finsum_aeval_eq_zero_of_support_lt`,
  `Papers.arxiv_2605_26775.finsum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt`,
  `Papers.arxiv_2605_26775.finsum_aeval_eq_zero_of_totalDegree_lt`: low-degree polynomial sums
  over `F^n`.
* `Papers.arxiv_2605_26775.sum_pow_frobenius_sum_eq_zero`,
  `Papers.arxiv_2605_26775.sum_pow_frobenius_sum_nonzero_eq_zero`,
  `Papers.arxiv_2605_26775.finsum_pow_frobenius_sum_eq_zero`,
  `Papers.arxiv_2605_26775.finsum_pow_frobenius_sum_nonzero_eq_zero`,
  `Papers.arxiv_2605_26775.finsum_pow_frobenius_sum_coe_ne_zero_eq_zero`: vanishing of
  `∑ w^{(q - 1)(q^{a_1} + ... + q^{a_k})}` for `0 < k < dim_F V`.
* `Papers.arxiv_2605_26775.exists_not_sub_mem_unit_interval_of_perm_ne_one`,
  `Papers.arxiv_2605_26775.exists_sub_ne_zero_and_ne_one_of_perm_ne_one`: combinatorial
  permutation gap lemma.
* `Papers.arxiv_2605_26775.sum_sq_zmod_three_ne_zero`,
  `Papers.arxiv_2605_26775.finsum_span_X_pow_ne_zero`,
  `Papers.arxiv_2605_26775.finsum_span_mvPolynomial_X_pow_eq_zero`,
  `Papers.arxiv_2605_26775.exists_sub_ne_zero_and_ne_one_fin_three`: concrete sharpness and
  non-vacuity witnesses.

## Source correspondence

* `mcd7frec.tex` (`arXiv:2605.26775v2`), Section 2.1:
  - `\label{lem.linesum}` ->
    `Papers.arxiv_2605_26775.finsum_projectivization_eq_neg_finsum_nonzero`,
    `Papers.arxiv_2605_26775.finsum_submodule_le_finrank_eq_one_eq_neg_finsum_span`
  - `\label{lem.pispanv}` ->
    `Papers.arxiv_2605_26775.nonzeroProd_span_singleton_eq`
  - `\label{lem.zerosum-F}` -> `Papers.arxiv_2605_26775.sum_pow_eq_zero_of_lt_card_sub_one`,
    `Papers.arxiv_2605_26775.finsum_pow_eq_zero_of_lt_natCard_sub_one`
  - `\label{lem.cw-lema}` -> `Papers.arxiv_2605_26775.sum_aeval_eq_zero_of_support_lt`,
    `Papers.arxiv_2605_26775.sum_aeval_eq_zero_of_totalDegree_lt`
  - `\label{lem.zerosum}` -> `Papers.arxiv_2605_26775.sum_pow_frobenius_sum_nonzero_eq_zero`,
    `Papers.arxiv_2605_26775.finsum_pow_frobenius_sum_coe_ne_zero_eq_zero`
  - `\label{lem.perm}` ->
    `Papers.arxiv_2605_26775.exists_not_sub_mem_unit_interval_of_perm_ne_one`,
    `Papers.arxiv_2605_26775.exists_sub_ne_zero_and_ne_one_of_perm_ne_one`

## Formalization Notes

None. At `n = 0`, Mathlib's totalized `MvPolynomial.totalDegree 0 = 0` differs from the convention
`deg(0) = -∞ < 0`; both `sum_aeval_eq_zero_of_support_lt` /
`sum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt` (exact for all `n`, including `n = 0, P = 0`) and
the `P.totalDegree < n * (|F| - 1)` corollary are provided.
-/

@[expose] public section

namespace Papers.arxiv_2605_26775

open SeventhVariation

/-! ### 1. Sums over projective lines vs. nonzero vectors -/

section LineSum

/-- Bijection between `Projectivization F V × Fˣ` and nonzero vectors `{w : V // w ≠ 0}` sending
`(L, u)` to `u • L.rep`. -/
private noncomputable def projectivizationProdUnitsEquivNonzero
    (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] :
    Projectivization F V × Fˣ ≃ {w : V // w ≠ 0} :=
  Equiv.ofBijective
    (fun p ↦ ⟨(p.2 : F) • p.1.rep, smul_ne_zero p.2.ne_zero p.1.rep_ne_zero⟩)
    ⟨by
      rintro ⟨L₁, u₁⟩ ⟨L₂, u₂⟩ h
      have hval : (u₁ : F) • L₁.rep = (u₂ : F) • L₂.rep := congrArg Subtype.val h
      have hmk₁ : Projectivization.mk F ((u₁ : F) • L₁.rep)
          (smul_ne_zero u₁.ne_zero L₁.rep_ne_zero) = L₁ := by
        conv_rhs => rw [← L₁.mk_rep]
        exact (Projectivization.mk_eq_mk_iff F _ _ _ L₁.rep_ne_zero).mpr ⟨u₁, rfl⟩
      have hmk₂ : Projectivization.mk F ((u₂ : F) • L₂.rep)
          (smul_ne_zero u₂.ne_zero L₂.rep_ne_zero) = L₂ := by
        conv_rhs => rw [← L₂.mk_rep]
        exact (Projectivization.mk_eq_mk_iff F _ _ _ L₂.rep_ne_zero).mpr ⟨u₂, rfl⟩
      have hL : L₁ = L₂ := by
        rw [← hmk₁, ← hmk₂]
        exact Projectivization.mk_eq_mk_iff' F _ _ _ _ |>.mpr ⟨1, by simp [hval]⟩
      subst hL
      have hu : (u₁ : F) = (u₂ : F) := smul_left_injective F L₁.rep_ne_zero hval
      exact Prod.ext rfl (Units.ext hu),
    by
      rintro ⟨w, hw⟩
      let L : Projectivization F V := Projectivization.mk F w hw
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F w hw
      refine ⟨(L, a⁻¹), Subtype.ext ?_⟩
      change ((a⁻¹ : Fˣ) : F) • L.rep = w
      rw [← ha, Units.smul_def, Units.val_inv_eq_inv_val, inv_smul_smul₀ a.ne_zero]⟩

private lemma mk_projectivizationProdUnitsEquivNonzero
    {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (p : Projectivization F V × Fˣ) :
    Projectivization.mk F (projectivizationProdUnitsEquivNonzero F V p).1
      (projectivizationProdUnitsEquivNonzero F V p).2 = p.1 := by
  conv_rhs => rw [← p.1.mk_rep]
  exact (Projectivization.mk_eq_mk_iff F _ _ _ p.1.rep_ne_zero).mpr ⟨p.2, rfl⟩

/-- **Sum over projective lines vs. nonzero vectors (`Projectivization` form).** Over a finite field
`F`, for any finite-dimensional `F`-vector space `V`, any `F`-vector space `A`, and any map
`b : Projectivization F V → A`, summing `b L` over all projective points `L` equals the negated sum
of `b (Projectivization.mk F w.1 w.2)` over all nonzero vectors `w : {w : V // w ≠ 0}`. -/
theorem finsum_projectivization_eq_neg_finsum_nonzero
    {F V A : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup A] [Module F A] (b : Projectivization F V → A) :
    ∑ᶠ L : Projectivization F V, b L =
      - ∑ᶠ w : {w : V // w ≠ 0}, b (Projectivization.mk F w.1 w.2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hfinV : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite (Projectivization F V)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hbij :
      ∑ w : {w : V // w ≠ 0}, b (Projectivization.mk F w.1 w.2) =
        ∑ p : Projectivization F V × Fˣ, b p.1 := by
    rw [← (projectivizationProdUnitsEquivNonzero F V).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mk_projectivizationProdUnitsEquivNonzero]
  have hcard : ((Fintype.card Fˣ : ℕ) : F) = -1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero F,
      Nat.cast_one, zero_sub]
  have hrhs :
      ∑ p : Projectivization F V × Fˣ, b p.1 = - ∑ L : Projectivization F V, b L := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F, hcard,
      neg_one_smul, Finset.sum_neg_distrib]
  rw [hbij, hrhs, neg_neg]

/-- **Sum over projective lines vs. nonzero spans (`Projectivization.submodule` form).** Over a
finite field `F`, for any finite-dimensional `F`-vector space `V`, any `F`-vector space `A`, and
any `b : Submodule F V → A`, summing `b L.submodule` over `L : Projectivization F V` equals
`- ∑ᶠ w : {w : V // w ≠ 0}, b (Submodule.span F {w.1})`. -/
theorem finsum_projectivization_submodule_eq_neg_finsum_span
    {F V A : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup A] [Module F A] (b : Submodule F V → A) :
    ∑ᶠ L : Projectivization F V, b L.submodule =
      - ∑ᶠ w : {w : V // w ≠ 0}, b (Submodule.span F {w.1}) := by
  simpa only [Projectivization.submodule_mk] using
    finsum_projectivization_eq_neg_finsum_nonzero (fun L : Projectivization F V ↦ b L.submodule)

/-- **Sum over 1-dimensional subspaces vs. nonzero spans (subtype `finsum` form).** Over a finite
field `F`, for any finite-dimensional `F`-vector space `V`, any `F`-vector space `A`, and any
`b : Submodule F V → A`, summing `b L.1` over `{L : Submodule F V // Module.finrank F L = 1}`
equals `- ∑ᶠ w : {w : V // w ≠ 0}, b (Submodule.span F {w.1})`. -/
theorem finsum_subtype_finrank_eq_one_eq_neg_finsum_span
    {F V A : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup A] [Module F A] (b : Submodule F V → A) :
    ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 1}, b L.1 =
      - ∑ᶠ w : {w : V // w ≠ 0}, b (Submodule.span F {w.1}) := by
  rw [← finsum_comp_equiv (Projectivization.equivSubmodule F V)]
  simpa only [Projectivization.coe_equivSubmodule] using
    finsum_projectivization_submodule_eq_neg_finsum_span b

/-- **Sum over 1-dimensional subspaces vs. nonzero spans (conditional `finsum` form).** Over a
finite field `F`, for any finite-dimensional `F`-vector space `V`, any `F`-vector space `A`, and
any `b : Submodule F V → A`, summing `b L` over `L : Submodule F V` with `Module.finrank F L = 1`
equals `- ∑ᶠ (w : V) (_ : w ≠ 0), b (Submodule.span F {w})`. -/
theorem finsum_cond_finrank_eq_one_eq_neg_finsum_cond_ne_zero
    {F V A : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup A] [Module F A] (b : Submodule F V → A) :
    ∑ᶠ (L : Submodule F V) (_ : Module.finrank F L = 1), b L =
      - ∑ᶠ (w : V) (_ : w ≠ 0), b (Submodule.span F {w}) := by
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_subtype_eq_finsum_cond]
  exact finsum_subtype_finrank_eq_one_eq_neg_finsum_span b

/-- **Sum over lines contained in a finite-dimensional ambient subspace `V ≤ W`.** Over a finite
field `F`, for any `F`-vector space `W`, finite-dimensional subspace `V : Submodule F W`,
`F`-vector space `A`, and `b : Submodule F W → A`, summing `b L` over all subspaces
`L : Submodule F W` satisfying `L ≤ V ∧ Module.finrank F L = 1` equals
`- ∑ᶠ w : {w : V // (w : W) ≠ 0}, b (Submodule.span F {(w.1 : W)})`. -/
theorem finsum_submodule_le_finrank_eq_one_eq_neg_finsum_span
    {F W A : Type*} [Field F] [Finite F]
    [AddCommGroup W] [Module F W] (V : Submodule F W) [Module.Finite F V]
    [AddCommGroup A] [Module F A] (b : Submodule F W → A) :
    ∑ᶠ (L : Submodule F W) (_ : L ≤ V ∧ Module.finrank F L = 1), b L =
      - ∑ᶠ w : {w : V // (w : W) ≠ 0}, b (Submodule.span F {(w.1 : W)}) := by
  let eSub : {L : Submodule F V // Module.finrank F L = 1} ≃
      {L : Submodule F W // L ≤ V ∧ Module.finrank F L = 1} :=
    { toFun := fun L ↦ ⟨L.1.map V.subtype, Submodule.map_subtype_le V L.1, by
        rw [← (Submodule.equivMapOfInjective V.subtype V.injective_subtype L.1).finrank_eq]
        exact L.2⟩
      invFun := fun L ↦ ⟨L.1.comap V.subtype, by
        have hmap : (L.1.comap V.subtype).map V.subtype = L.1 :=
          Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using L.2.1)
        have heq := (Submodule.equivMapOfInjective V.subtype V.injective_subtype
          (L.1.comap V.subtype)).finrank_eq
        rw [hmap] at heq
        exact heq.trans L.2.2⟩
      left_inv := fun L ↦ Subtype.ext (Submodule.comap_map_eq_of_injective V.injective_subtype L.1)
      right_inv := fun L ↦ Subtype.ext
        (Submodule.map_comap_eq_self (by simpa only [Submodule.range_subtype] using L.2.1)) }
  let eVec : {w : V // w ≠ 0} ≃ {w : V // (w : W) ≠ 0} :=
    Equiv.subtypeEquivRight fun w ↦ Submodule.coe_eq_zero.not.symm
  rw [← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv eSub]
  change ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 1}, b (L.1.map V.subtype) = _
  rw [finsum_subtype_finrank_eq_one_eq_neg_finsum_span
      (fun L : Submodule F V ↦ b (L.map V.subtype)),
    ← finsum_comp_equiv eVec]
  congr 1
  refine finsum_congr fun w ↦ ?_
  rw [Submodule.map_span, Set.image_singleton]
  rfl

end LineSum

/-- **Nonzero product on a spanned line**. Over a
finite field `F`, for any commutative `F`-algebra `A` and any nonzero `v : A`, the product of all
nonzero vectors in the line `Submodule.span F {v}` equals `- v ^ (Nat.card F - 1)`. -/
theorem nonzeroProd_span_singleton_eq (F : Type*) [Field F] [Finite F]
    {A : Type*} [CommRing A] [Algebra F A] {v : A} (hv : v ≠ 0) :
    nonzeroProd F (Submodule.span F {v}) = - v ^ (Nat.card F - 1) :=
  SeventhVariation.nonzeroProd_span_singleton F hv

/-! ### 2. Power sums over a finite field -/

section PowerSum

/-- **Power sum over a finite field (`Finset.univ` form).** Over a finite field `F` and for any
exponent `i < Fintype.card F - 1`, the sum `∑ α : F, α ^ i` equals `0`. -/
theorem sum_pow_eq_zero_of_lt_card_sub_one {F : Type*} [Field F] [Fintype F] {i : ℕ}
    (hi : i < Fintype.card F - 1) : ∑ α : F, α ^ i = 0 :=
  FiniteField.sum_pow_lt_card_sub_one F i hi

/-- **Power sum over a finite field (`finsum` form).** Over a finite field `F` and for any exponent
`i < Nat.card F - 1`, the sum `∑ᶠ α : F, α ^ i` equals `0`. -/
theorem finsum_pow_eq_zero_of_lt_natCard_sub_one {F : Type*} [Field F] [Finite F] {i : ℕ}
    (hi : i < Nat.card F - 1) : ∑ᶠ α : F, α ^ i = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype]
  rw [Nat.card_eq_fintype_card] at hi
  exact sum_pow_eq_zero_of_lt_card_sub_one hi

/-- **Power sum of `algebraMap` images over a finite field (`Finset.univ` form).** In any
commutative `F`-algebra `A` over a finite field `F`, `∑ α : F, (algebraMap F A α) ^ i = 0` whenever
`i < Fintype.card F - 1`. -/
theorem sum_algebraMap_pow_eq_zero_of_lt_card_sub_one {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] {i : ℕ} (hi : i < Fintype.card F - 1) :
    ∑ α : F, (algebraMap F A α) ^ i = 0 := by
  simp_rw [← map_pow]
  rw [← map_sum, sum_pow_eq_zero_of_lt_card_sub_one hi, map_zero]

/-- **Power sum of `algebraMap` images over a finite field (`finsum` form).** In any commutative
`F`-algebra `A` over a finite field `F`, `∑ᶠ α : F, (algebraMap F A α) ^ i = 0` whenever
`i < Nat.card F - 1`. -/
theorem finsum_algebraMap_pow_eq_zero_of_lt_natCard_sub_one {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {i : ℕ} (hi : i < Nat.card F - 1) :
    ∑ᶠ α : F, (algebraMap F A α) ^ i = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype]
  rw [Nat.card_eq_fintype_card] at hi
  exact sum_algebraMap_pow_eq_zero_of_lt_card_sub_one hi

end PowerSum

/-! ### 3. Low-degree multivariate polynomial sums over `F^n` -/

section LowDegreePolynomialSum

/-- **Low-degree multivariate polynomial sum over `F^n` (`Finset.univ` support form).** For a
commutative `F`-algebra `A` over a finite field `F` and `P : MvPolynomial (Fin n) A` whose
monomials all have total degree strictly less than `n * (Fintype.card F - 1)`,
`∑ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0`. -/
theorem sum_aeval_eq_zero_of_support_lt {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] {n : ℕ} (P : MvPolynomial (Fin n) A)
    (hP : ∀ d ∈ P.support, (d.sum fun _ k ↦ k) < n * (Fintype.card F - 1)) :
    ∑ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0 := by
  simp only [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq']
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [← Finset.mul_sum]
  have hd_sum : ∑ j : Fin n, d j < ∑ _j : Fin n, (Fintype.card F - 1) := by
    have h1 : (d.sum fun _ k ↦ k) = ∑ j : Fin n, d j :=
      Finsupp.sum_fintype d (fun _ k ↦ k) (fun _ ↦ rfl)
    simpa [h1] using hP d hd
  obtain ⟨j₀, _, hj₀⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin n)), d j₀ < Fintype.card F - 1 := by
    by_contra! hge
    exact (Finset.sum_le_sum hge).not_gt hd_sum
  have hprod :
      ∑ α : Fin n → F, ∏ j : Fin n, (algebraMap F A (α j)) ^ d j =
        ∏ j : Fin n, ∑ β : F, (algebraMap F A β) ^ d j := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset F)
        (fun j β ↦ (algebraMap F A β) ^ d j))
  rw [hprod, Finset.prod_eq_zero (Finset.mem_univ j₀)
    (sum_algebraMap_pow_eq_zero_of_lt_card_sub_one hj₀), mul_zero]

/-- **Low-degree multivariate polynomial sum over `F^n` (`P = 0 ∨ totalDegree < ...` form).** For
any commutative `F`-algebra `A` over a finite field `F` and `P : MvPolynomial (Fin n) A` satisfying
`P = 0 ∨ P.totalDegree < n * (Fintype.card F - 1)`, summing `P(α_1, ..., α_n)` over all
`α : Fin n → F` gives `0` (including the `n = 0, P = 0` case). -/
theorem sum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] {n : ℕ} (P : MvPolynomial (Fin n) A)
    (hP : P = 0 ∨ P.totalDegree < n * (Fintype.card F - 1)) :
    ∑ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0 := by
  refine sum_aeval_eq_zero_of_support_lt P fun d hd ↦ ?_
  rcases hP with rfl | hdeg
  · simp at hd
  · exact (MvPolynomial.le_totalDegree hd).trans_lt hdeg

/-- **Low-degree multivariate polynomial sum over `F^n` (`totalDegree` form).** If
`P : MvPolynomial (Fin n) A` satisfies `P.totalDegree < n * (Fintype.card F - 1)`, then
`∑ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0`. -/
theorem sum_aeval_eq_zero_of_totalDegree_lt {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] {n : ℕ} (P : MvPolynomial (Fin n) A)
    (hP : P.totalDegree < n * (Fintype.card F - 1)) :
    ∑ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0 :=
  sum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt P (Or.inr hP)

/-- **Low-degree multivariate polynomial sum over `F^n` (`finsum` support form).** Over a finite
field `F` and commutative `F`-algebra `A`, if every monomial of `P : MvPolynomial (Fin n) A` has
total degree `< n * (Nat.card F - 1)`, then
`∑ᶠ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0`. -/
theorem finsum_aeval_eq_zero_of_support_lt {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {n : ℕ} (P : MvPolynomial (Fin n) A)
    (hP : ∀ d ∈ P.support, (d.sum fun _ k ↦ k) < n * (Nat.card F - 1)) :
    ∑ᶠ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype]
  rw [Nat.card_eq_fintype_card] at hP
  exact sum_aeval_eq_zero_of_support_lt P hP

/-- **Low-degree multivariate polynomial sum over `F^n` (`finsum` `P = 0 ∨ totalDegree` form).**
Over a finite field `F` and commutative `F`-algebra `A`, if `P : MvPolynomial (Fin n) A` satisfies
`P = 0 ∨ P.totalDegree < n * (Nat.card F - 1)`, then
`∑ᶠ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0`. -/
theorem finsum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {n : ℕ} (P : MvPolynomial (Fin n) A)
    (hP : P = 0 ∨ P.totalDegree < n * (Nat.card F - 1)) :
    ∑ᶠ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [finsum_eq_sum_of_fintype]
  rw [Nat.card_eq_fintype_card] at hP
  exact sum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt P hP

/-- **Low-degree multivariate polynomial sum over `F^n` (`finsum` `totalDegree` form).** Over a
finite field `F` and commutative `F`-algebra `A`, if `P : MvPolynomial (Fin n) A` satisfies
`P.totalDegree < n * (Nat.card F - 1)`, then
`∑ᶠ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0`. -/
theorem finsum_aeval_eq_zero_of_totalDegree_lt {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {n : ℕ} (P : MvPolynomial (Fin n) A)
    (hP : P.totalDegree < n * (Nat.card F - 1)) :
    ∑ᶠ α : Fin n → F, MvPolynomial.aeval (fun j ↦ algebraMap F A (α j)) P = 0 :=
  finsum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt P (Or.inr hP)

end LowDegreePolynomialSum

/-! ### 4. Frobenius-sum power vanishing on `V` and `V \ {0}` -/

section FrobeniusPowerZeroSum

private lemma frobenius_exponent_pos {q k : ℕ} (hq : 1 < q) (hk : 0 < k) (a : Fin k → ℕ) :
    0 < (q - 1) * ∑ j : Fin k, q ^ a j := by
  have hpow : 0 < q ^ a ⟨0, hk⟩ := pow_pos (by omega) _
  have hsum : 0 < ∑ j : Fin k, q ^ a j :=
    lt_of_lt_of_le hpow
      (Finset.single_le_sum (f := fun j : Fin k ↦ q ^ a j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  exact Nat.mul_pos (by omega) hsum

/-- **Frobenius-sum power vanishing over `V` (`Finset.univ` form).** Over a finite field `F` and
commutative `F`-algebra `A`, for any `a : Fin k → ℕ` and finite `F`-subspace `V : Submodule F A`
satisfying `k < Module.finrank F V`,
`∑ w : V, (w : A) ^ ((Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j) = 0`. -/
theorem sum_pow_frobenius_sum_eq_zero {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] {k : ℕ} (a : Fin k → ℕ)
    (V : Submodule F A) [Fintype V] (hn : k < Module.finrank F V) :
    ∑ w : V, (w : A) ^ ((Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j) = 0 := by
  nontriviality A
  let n := Module.finrank F V
  let e : (Fin n → F) ≃ₗ[F] V :=
    (LinearEquiv.ofFinrankEq V (Fin n → F) (by simp [n])).symm
  let x : Fin n → A := fun i ↦ (e (fun j ↦ if i = j then 1 else 0) : A)
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have he_apply : ∀ α : Fin n → F, (e α : A) = ∑ i : Fin n, algebraMap F A (α i) * x i := by
    intro α
    conv_lhs => rw [pi_eq_sum_univ α]
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Submodule.coe_smul_of_tower, Algebra.smul_def]
  let P : MvPolynomial (Fin n) A :=
    ∏ j : Fin k, (∑ i : Fin n, MvPolynomial.C (x i ^ (q ^ a j)) * MvPolynomial.X i) ^ (q - 1)
  have hval : ∀ α : Fin n → F,
      (e α : A) ^ ((q - 1) * ∑ j : Fin k, q ^ a j) =
        MvPolynomial.aeval (fun i ↦ algebraMap F A (α i)) P := by
    intro α
    rw [he_apply α, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [P, MvPolynomial.aeval_eq_eval, map_prod, map_pow, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_comm (q - 1) (q ^ a j), pow_mul]
    congr 1
    have hfrob := TauCeti.FiniteField.frobeniusAlgHom_pow_apply F A (a j)
      (∑ i : Fin n, algebraMap F A (α i) * x i)
    rw [Nat.card_eq_fintype_card] at hfrob
    rw [← hfrob, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, AlgHom.commutes, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      Nat.card_eq_fintype_card, mul_comm]
  have hdeg : P.totalDegree < n * (q - 1) := by
    have hlin : ∀ j : Fin k,
        (∑ i : Fin n, MvPolynomial.C (x i ^ (q ^ a j)) * MvPolynomial.X i).totalDegree ≤ 1 := by
      intro j
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      calc
        (MvPolynomial.C (x i ^ (q ^ a j)) * MvPolynomial.X i).totalDegree
            ≤ (MvPolynomial.C (x i ^ (q ^ a j)) : MvPolynomial (Fin n) A).totalDegree +
                (MvPolynomial.X i : MvPolynomial (Fin n) A).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
        _ = 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        _ = 1 := zero_add 1
    calc
      P.totalDegree
          ≤ ∑ j : Fin k,
              ((∑ i : Fin n, MvPolynomial.C (x i ^ (q ^ a j)) * MvPolynomial.X i) ^
                (q - 1)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin k, (q - 1) * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hlin j))
      _ = k * (q - 1) := by simp
      _ < n * (q - 1) := Nat.mul_lt_mul_of_pos_right hn (by omega)
  rw [← e.toEquiv.sum_comp]
  change ∑ α : Fin n → F, (e α : A) ^ ((q - 1) * ∑ j : Fin k, q ^ a j) = 0
  simp_rw [hval]
  exact sum_aeval_eq_zero_of_totalDegree_lt P hdeg

/-- **Frobenius-sum power vanishing over `V \ {0}` (`Finset.univ` form).** Over a finite field `F`
and commutative `F`-algebra `A`, for `0 < k`, `a : Fin k → ℕ`, and a finite `F`-subspace
`V : Submodule F A` with decidable equality satisfying `k < Module.finrank F V`,
`∑ w : {w : V // w ≠ 0}, (w.1 : A) ^ ((Fintype.card F - 1) * ∑ j, Fintype.card F ^ a j) = 0`. -/
theorem sum_pow_frobenius_sum_nonzero_eq_zero {F A : Type*} [Field F] [Fintype F]
    [CommRing A] [Algebra F A] {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ)
    (V : Submodule F A) [Fintype V] [DecidableEq V] (hn : k < Module.finrank F V) :
    ∑ w : {w : V // w ≠ 0},
      (w.1 : A) ^ ((Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j) = 0 := by
  have hpos : 0 < (Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j :=
    frobenius_exponent_pos Fintype.one_lt_card hk a
  have hsub :
      ∑ w : {w : V // w ≠ 0},
          (w.1 : A) ^ ((Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j) =
        ∑ w ∈ (Finset.univ : Finset V).erase 0,
          (w : A) ^ ((Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j) := by
    refine Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩)
      (fun w₁ _ w₂ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  have hadd := Finset.add_sum_erase (Finset.univ : Finset V)
    (fun w : V ↦ (w : A) ^ ((Fintype.card F - 1) * ∑ j : Fin k, Fintype.card F ^ a j))
    (Finset.mem_univ (0 : V))
  rw [Submodule.coe_zero, zero_pow hpos.ne', zero_add,
    sum_pow_frobenius_sum_eq_zero a V hn] at hadd
  exact hadd

/-- **Frobenius-sum power vanishing over `V` (`finsum` form).** Over a finite field `F` and
commutative `F`-algebra `A`, for any `a : Fin k → ℕ` and finite-dimensional `F`-subspace
`V : Submodule F A` satisfying `k < Module.finrank F V`,
`∑ᶠ w : V, (w : A) ^ ((Nat.card F - 1) * ∑ j : Fin k, Nat.card F ^ a j) = 0`. -/
theorem finsum_pow_frobenius_sum_eq_zero {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {k : ℕ} (a : Fin k → ℕ)
    (V : Submodule F A) [Module.Finite F V] (hn : k < Module.finrank F V) :
    ∑ᶠ w : V, (w : A) ^ ((Nat.card F - 1) * ∑ j : Fin k, Nat.card F ^ a j) = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hfinV : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact sum_pow_frobenius_sum_eq_zero a V hn

/-- **Frobenius-sum power vanishing over `{w : V // w ≠ 0}` (`finsum` form).** Over a finite field
`F` and commutative `F`-algebra `A`, for `0 < k`, `a : Fin k → ℕ`, and a finite-dimensional
`F`-subspace `V : Submodule F A` satisfying `k < Module.finrank F V`,
`∑ᶠ w : {w : V // w ≠ 0}, (w.1 : A) ^ ((Nat.card F - 1) * ∑ j, Nat.card F ^ a j) = 0`. -/
theorem finsum_pow_frobenius_sum_nonzero_eq_zero {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ)
    (V : Submodule F A) [Module.Finite F V] (hn : k < Module.finrank F V) :
    ∑ᶠ w : {w : V // w ≠ 0},
      (w.1 : A) ^ ((Nat.card F - 1) * ∑ j : Fin k, Nat.card F ^ a j) = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hfinV : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact sum_pow_frobenius_sum_nonzero_eq_zero hk a V hn

/-- **Frobenius-sum power vanishing over `{w : V // (w : A) ≠ 0}` (`finsum` form).** Over a finite
field `F` and commutative `F`-algebra `A`, for `0 < k`, `a : Fin k → ℕ`, and a finite-dimensional
`F`-subspace `V : Submodule F A` satisfying `k < Module.finrank F V`,
`∑ᶠ w : {w : V // (w : A) ≠ 0}, (w.1 : A) ^ ((Nat.card F - 1) * ∑ j, Nat.card F ^ a j) = 0`. -/
theorem finsum_pow_frobenius_sum_coe_ne_zero_eq_zero {F A : Type*} [Field F] [Finite F]
    [CommRing A] [Algebra F A] {k : ℕ} (hk : 0 < k) (a : Fin k → ℕ)
    (V : Submodule F A) [Module.Finite F V] (hn : k < Module.finrank F V) :
    ∑ᶠ w : {w : V // (w : A) ≠ 0},
      (w.1 : A) ^ ((Nat.card F - 1) * ∑ j : Fin k, Nat.card F ^ a j) = 0 := by
  let e : {w : V // w ≠ 0} ≃ {w : V // (w : A) ≠ 0} :=
    Equiv.subtypeEquivRight fun w ↦ Submodule.coe_eq_zero.not.symm
  rw [← finsum_comp_equiv e]
  exact finsum_pow_frobenius_sum_nonzero_eq_zero hk a V hn

end FrobeniusPowerZeroSum

/-! ### 5. Combinatorial permutation gap lemma -/

section PermutationGap

/-- **Combinatorial permutation gap lemma (interval form).** Let `α, β : Fin n → ℤ` be strictly
decreasing integer tuples such that `0 ≤ α i - β i ≤ 1` for every `i : Fin n`, and let
`σ : Equiv.Perm (Fin n)` satisfy `σ ≠ 1`. Then there exists `i : Fin n` such that
`¬ (0 ≤ α i - β (σ i) ∧ α i - β (σ i) ≤ 1)`. -/
theorem exists_not_sub_mem_unit_interval_of_perm_ne_one {n : ℕ}
    {α β : Fin n → ℤ} (hα : StrictAnti α) (hβ : StrictAnti β)
    (hαβ : ∀ i : Fin n, 0 ≤ α i - β i ∧ α i - β i ≤ 1)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i : Fin n, ¬ (0 ≤ α i - β (σ i) ∧ α i - β (σ i) ≤ 1) := by
  have hex : ∃ x : Fin n, σ x ≠ x := by
    by_contra! hall
    exact hσ (Equiv.ext hall)
  let S : Finset (Fin n) := Finset.univ.filter fun x ↦ σ x ≠ x
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let k : Fin n := S.min' hS
  have hk_ne : σ k ≠ k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk_min : ∀ j : Fin n, j < k → σ j = j := by
    intro j hj
    by_contra hj_ne
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    exact (Finset.min'_le S j hjS).not_gt hj
  have hk_lt_σk : k < σ k := by
    rcases lt_trichotomy (σ k) k with hlt | heq | hgt
    · exact absurd (σ.injective (hk_min (σ k) hlt)) hk_ne
    · exact absurd heq hk_ne
    · exact hgt
  by_cases hk_in : 0 ≤ α k - β (σ k) ∧ α k - β (σ k) ≤ 1
  · let k1 : Fin n := ⟨k.1 + 1, by
      have h1 : k.1 < (σ k).1 := hk_lt_σk
      have h2 := (σ k).2
      omega⟩
    have hk_lt_k1 : k < k1 := Nat.lt_succ_self k.1
    have hk1_le_σk : k1 ≤ σ k := Nat.succ_le_of_lt hk_lt_σk
    have hα_k : α k1 < α k := hα hk_lt_k1
    have hβ_k : β k1 < β k := hβ hk_lt_k1
    have hσk_eq_k1 : σ k = k1 := by
      rcases eq_or_lt_of_le hk1_le_σk with heq | hlt
      · exact heq.symm
      · have hβ_σk : β (σ k) < β k1 := hβ hlt
        have hk1_bd := hαβ k1
        omega
    have hαk_eq_βk : α k = β k := by
      rw [hσk_eq_k1] at hk_in
      have hk_bd := hαβ k
      omega
    let j : Fin n := σ.symm k
    have hσj : σ j = k := σ.apply_symm_apply k
    have hk_lt_j : k < j := by
      rcases lt_trichotomy j k with hlt | heq | hgt
      · have hj_fix := hk_min j hlt
        rw [hσj] at hj_fix
        exact absurd hj_fix.symm hlt.ne
      · rw [heq] at hσj
        exact absurd hσj hk_ne
      · exact hgt
    have hα_j : α j < α k := hα hk_lt_j
    refine ⟨j, ?_⟩
    rw [hσj, ← hαk_eq_βk]
    omega
  · exact ⟨k, hk_in⟩

/-- **Combinatorial permutation gap lemma (`{0, 1}` disjunction form).** Let `α, β : Fin n → ℤ` be
strictly decreasing integer tuples such that `α i - β i = 0 ∨ α i - β i = 1` for every `i : Fin n`,
and let `σ : Equiv.Perm (Fin n)` satisfy `σ ≠ 1`. Then there exists `i : Fin n` such that
`α i - β (σ i) ≠ 0 ∧ α i - β (σ i) ≠ 1`. -/
theorem exists_sub_ne_zero_and_ne_one_of_perm_ne_one {n : ℕ}
    {α β : Fin n → ℤ} (hα : StrictAnti α) (hβ : StrictAnti β)
    (hαβ : ∀ i : Fin n, α i - β i = 0 ∨ α i - β i = 1)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i : Fin n, α i - β (σ i) ≠ 0 ∧ α i - β (σ i) ≠ 1 := by
  have hαβ' : ∀ i : Fin n, 0 ≤ α i - β i ∧ α i - β i ≤ 1 := fun i ↦ by
    rcases hαβ i with h | h <;> omega
  obtain ⟨i, hi⟩ := exists_not_sub_mem_unit_interval_of_perm_ne_one hα hβ hαβ' hσ
  exact ⟨i, by omega⟩

end PermutationGap

/-! ### 6. Concrete sharpness and non-vacuity witnesses -/

section Witnesses

/-- **Sharpness of the finite-field power sum at `i = |F| - 1`.** Over `ZMod 3` (`q = 3`), at the
boundary exponent `i = q - 1 = 2`, the sum `∑ α : ZMod 3, α ^ 2` equals `2 ≠ 0`. -/
theorem sum_sq_zmod_three_ne_zero :
    ∑ α : ZMod 3, α ^ 2 = (2 : ZMod 3) ∧ (∑ α : ZMod 3, α ^ 2) ≠ 0 := by
  decide

/-- **Sharpness of Frobenius-sum vanishing at `dim V = k = 1` (explicit value).** Over `ZMod 2` in
the polynomial algebra `Polynomial (ZMod 2)`, for the 1-dimensional subspace
`V = span_{ZMod 2} {X}`, the `k = 1`, `a = 0` Frobenius power sum over `V \ {0}` equals `X`. -/
theorem finsum_span_X_pow_eq_X :
    let V : Submodule (ZMod 2) (Polynomial (ZMod 2)) :=
      Submodule.span (ZMod 2) {Polynomial.X}
    ∑ᶠ w : {w : V // (w : Polynomial (ZMod 2)) ≠ 0},
      (w.1 : Polynomial (ZMod 2)) ^
        ((Nat.card (ZMod 2) - 1) * ∑ _j : Fin 1, Nat.card (ZMod 2) ^ 0) =
      Polynomial.X := by
  intro V
  have hXmem : (Polynomial.X : Polynomial (ZMod 2)) ∈ V :=
    Submodule.subset_span (Set.mem_singleton Polynomial.X)
  let w₀ : {w : V // (w : Polynomial (ZMod 2)) ≠ 0} :=
    ⟨⟨Polynomial.X, hXmem⟩, Polynomial.X_ne_zero⟩
  rw [finsum_eq_single _ w₀]
  · simp [w₀]
  · rintro ⟨⟨p, hp⟩, hp0⟩ hw
    exfalso
    rw [Submodule.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    fin_cases c
    · exact hp0 (zero_smul _ _)
    · exact hw (Subtype.ext (Subtype.ext (one_smul (ZMod 2) Polynomial.X)))

/-- **Sharpness of Frobenius-sum vanishing at `dim V = k = 1` (nonvanishing).** For the
1-dimensional line `V = span_{ZMod 2} {X} ≤ Polynomial (ZMod 2)`, `Module.finrank (ZMod 2) V = 1`
and the `k = 1`, `a = 0` Frobenius power sum over `V \ {0}` is nonzero (`= X ≠ 0`), showing that
`k < Module.finrank F V` cannot be relaxed to `k ≤ Module.finrank F V`. -/
theorem finsum_span_X_pow_ne_zero :
    let V : Submodule (ZMod 2) (Polynomial (ZMod 2)) :=
      Submodule.span (ZMod 2) {Polynomial.X}
    Module.finrank (ZMod 2) V = 1 ∧
      ∑ᶠ w : {w : V // (w : Polynomial (ZMod 2)) ≠ 0},
        (w.1 : Polynomial (ZMod 2)) ^
          ((Nat.card (ZMod 2) - 1) * ∑ _j : Fin 1, Nat.card (ZMod 2) ^ 0) ≠ 0 := by
  refine ⟨finrank_span_singleton Polynomial.X_ne_zero, ?_⟩
  rw [finsum_span_X_pow_eq_X]
  exact Polynomial.X_ne_zero

/-- The subspace spanned by the coordinate indeterminates `X_0, ..., X_{n - 1}` inside
`MvPolynomial (Fin n) F` over a field `F` has `F`-dimension `n`. -/
theorem finrank_span_mvPolynomial_X (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F
      (Submodule.span F (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F))) = n := by
  have hli : LinearIndependent F (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have heval := congrArg (MvPolynomial.eval (fun j : Fin n ↦ if i = j then (1 : F) else 0)) hg
    simpa [map_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X] using heval
  simpa using finrank_span_eq_card hli

/-- **Intended-domain non-vacuity for Frobenius-sum vanishing at `dim V = 2 > k = 1`.** Inside the
infinite-dimensional polynomial domain `MvPolynomial (Fin 2) (ZMod 2)`, the 2-dimensional plane
`V = span_{ZMod 2} {X_0, X_1}` satisfies `∑_{w ∈ V \ {0}} w^{(2 - 1) · 2^{a_0}} = 0` for every
`a : Fin 1 → ℕ`. -/
theorem finsum_span_mvPolynomial_X_pow_eq_zero (a : Fin 1 → ℕ) :
    let V : Submodule (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) :=
      Submodule.span (ZMod 2)
        (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)))
    ∑ᶠ w : {w : V // (w : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0},
      (w.1 : MvPolynomial (Fin 2) (ZMod 2)) ^
        ((Nat.card (ZMod 2) - 1) * ∑ j : Fin 1, Nat.card (ZMod 2) ^ a j) = 0 := by
  intro V
  have hfin : Module.Finite (ZMod 2) V :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_range _)
  have hdim : 1 < Module.finrank (ZMod 2) V := by
    rw [finrank_span_mvPolynomial_X (ZMod 2) 2]
    exact Nat.one_lt_two
  exact finsum_pow_frobenius_sum_coe_ne_zero_eq_zero Nat.zero_lt_one a V hdim

/-- **Concrete `Fin 3` witness for the permutation gap lemma.** For `α = ![4, 2, 0]`,
`β = ![3, 2, -1]`, and `σ = Equiv.swap 0 1`, all hypotheses hold (`StrictAnti α`, `StrictAnti β`,
`∀ i, α i - β i ∈ {0, 1}`, and `σ ≠ 1`) and `∃ i : Fin 3, α i - β (σ i) ≠ 0 ∧ α i - β (σ i) ≠ 1`.
-/
theorem exists_sub_ne_zero_and_ne_one_fin_three :
    let α : Fin 3 → ℤ := ![4, 2, 0]
    let β : Fin 3 → ℤ := ![3, 2, -1]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    StrictAnti α ∧ StrictAnti β ∧ (∀ i : Fin 3, α i - β i = 0 ∨ α i - β i = 1) ∧ σ ≠ 1 ∧
      ∃ i : Fin 3, α i - β (σ i) ≠ 0 ∧ α i - β (σ i) ≠ 1 := by
  dsimp only
  have hα : StrictAnti (![4, 2, 0] : Fin 3 → ℤ) := by decide
  have hβ : StrictAnti (![3, 2, -1] : Fin 3 → ℤ) := by decide
  have hαβ : ∀ i : Fin 3, (![4, 2, 0] : Fin 3 → ℤ) i - (![3, 2, -1] : Fin 3 → ℤ) i = 0 ∨
      (![4, 2, 0] : Fin 3 → ℤ) i - (![3, 2, -1] : Fin 3 → ℤ) i = 1 := by decide
  have hσ : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  exact ⟨hα, hβ, hαβ, hσ, exists_sub_ne_zero_and_ne_one_of_perm_ne_one hα hβ hαβ hσ⟩

end Witnesses

end Papers.arxiv_2605_26775
