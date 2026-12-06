module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Papers.arxiv_2606_08591.ElementaryAbelian
public import TauCeti.LinearAlgebra.Projection

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Submodules of Isotypic Modules and Errata Counterexamples

This module formalizes Proposition 4.6(i)–(iii) and Remark 2 of Prashun Kumar, *On the normal
subgroups of a split extension* (`arXiv:2606.08591`, Section 4), together with explicit
counterexamples witnessing the errata in the source formulation and proof of Proposition 4.6.

## Main declarations

* `Papers.«arxiv-2606.08591».groupActionEquiv`: `(ZMod p)`-linear automorphism of a
  `((ZMod p)[Q])`-module induced by an element `x : Q`.
* `Papers.«arxiv-2606.08591».prop_isotypic_irreducible_basis`: repaired Proposition 4.6(i) giving
  a `(ZMod p)`-basis `{v, γ(v), ..., γ^{d-1}(v)}` of any simple submodule `V ≤ U` when `M` is
  non-trivial simple (`d = modOrder p q`).
* `Papers.«arxiv-2606.08591».prop_isotypic_subdirect_product`: Proposition 4.6(ii) showing
  unconditionally (even for trivial `M`) via Schur's lemma that every simple submodule `V` of a
  direct sum `⨁ i, U i` of copies of `M` is a subdirect product of those summands onto which
  `v ∈ V \ {0}` has nonzero projection.
* `Papers.«arxiv-2606.08591».equivIrreducibleSubmodulesOneDimSubspaces` and
  `Papers.«arxiv-2606.08591».card_irreducibleSubmodules_of_isotypic`: repaired
  Proposition 4.6(iii) constructing an explicit bijection between simple `((ZMod p)[Q])`-submodules
  of an isotypic module of non-trivial simple type `M` and multiplicity `k` and `1`-dimensional
  subspaces of `Fin k → GaloisField p (modOrder p q)`, and computing its cardinality.
* `Papers.«arxiv-2606.08591».remark_construct_normal_subgroup_of_isotypic`: Remark 2 constructive
  criterion combining centralizers (`prop_centralizers_of_subgroup`), `1`-dimensional
  `GaloisField p (modOrder p q)`-subspaces (`equivIrreducibleSubmodulesOneDimSubspaces`), and
  `thm_normal_subgroups_in_variety` to produce normal subgroups `P' ⋊ Q'`.
* `Papers.«arxiv-2606.08591».counterexample_prop_isotypic_trivial_module`: counterexample with
  `p = 2, q = 3` and trivial `M` refuting Proposition 4.6(i) and (iii) without non-triviality.
* `Papers.«arxiv-2606.08591».counterexample_prop_isotypic_frobenius_powers`: counterexample with
  `p = 3, q = 13` showing that `{v, γ^p(v), ..., γ^{p^{d-1}}(v)}` can be linearly dependent with
  non-`Q`-invariant span while `{v, γ(v), ..., γ^{d-1}(v)}` is a `(ZMod p)`-basis.

## Source correspondence

* Proposition 4.6(i) (Section 4, lines 449 & 457, repaired) → `prop_isotypic_irreducible_basis`
* Proposition 4.6(ii) (Section 4, lines 450 & 459–460) → `prop_isotypic_subdirect_product`
* Proposition 4.6(iii) (Section 4, lines 451 & 463, repaired) →
  `equivIrreducibleSubmodulesOneDimSubspaces`, `card_irreducibleSubmodules_of_isotypic`
* Remark 2 (Section 4, lines 471–473) → `remark_construct_normal_subgroup_of_isotypic`

## Formalization notes

1. Missing non-triviality hypothesis on `M` in Proposition 4.6(i) and (iii): when `Q` acts
   trivially on `M`, `dim(M) = 1` rather than `modOrder p q`, and the simple submodule count need
   not match `1`-dimensional subspaces over `GF(p ^ d)`.
2. Truncated sentence in Proposition 4.6(i) (omitting "is a `ZMod p`-basis of `V`").
3. Incorrect exponents `γ^{p^i}(v)` instead of `γ^i(v)` (`0 ≤ i < d`) in Proposition 4.6(i) and
   its proof (`γ^p(v), ..., γ^{p^{d-1}}(v)` need not be linearly independent and their span need
   not be `Q`-invariant).
-/

public section

namespace Papers.arxiv_2606_08591

open Polynomial
open scoped Matrix MonoidAlgebra

section IsotypicPreliminaries

/-- The `(ZMod p)`-linear automorphism of a `((ZMod p)[Q])`-module `U` induced by the action of
`x : Q`. -/
@[nolint defsWithUnderscore]
noncomputable def groupActionEquiv (p : ℕ) {Q U : Type*} [Group Q] [AddCommGroup U]
    [Module (ZMod p) U] [Module ((ZMod p)[Q]) U]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) U] (x : Q) : U ≃ₗ[ZMod p] U where
  toFun u := MonoidAlgebra.single x (1 : ZMod p) • u
  invFun u := MonoidAlgebra.single x⁻¹ (1 : ZMod p) • u
  left_inv u := by
    dsimp
    rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul,
      ← MonoidAlgebra.one_def, one_smul]
  right_inv u := by
    dsimp
    rw [smul_smul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul,
      ← MonoidAlgebra.one_def, one_smul]
  map_add' u w := smul_add _ u w
  map_smul' c u := by
    dsimp
    calc
      MonoidAlgebra.single x (1 : ZMod p) • (c • u)
          = MonoidAlgebra.single x (1 : ZMod p) •
              (algebraMap (ZMod p) ((ZMod p)[Q]) c • u) := by rw [algebraMap_smul]
      _ = (MonoidAlgebra.single x (1 : ZMod p) *
            algebraMap (ZMod p) ((ZMod p)[Q]) c) • u := by rw [mul_smul]
      _ = (algebraMap (ZMod p) ((ZMod p)[Q]) c *
            MonoidAlgebra.single x (1 : ZMod p)) • u := by rw [Algebra.commutes]
      _ = c • (MonoidAlgebra.single x (1 : ZMod p) • u) := by
          rw [mul_smul, algebraMap_smul]

@[simp]
theorem groupActionEquiv_apply (p : ℕ) {Q U : Type*} [Group Q] [AddCommGroup U]
    [Module (ZMod p) U] [Module ((ZMod p)[Q]) U]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) U] (x : Q) (u : U) :
    groupActionEquiv p (U := U) x u = MonoidAlgebra.single x (1 : ZMod p) • u := by
  rfl

@[simp]
theorem groupActionEquiv_pow_apply (p : ℕ) {Q U : Type*} [Group Q] [AddCommGroup U]
    [Module (ZMod p) U] [Module ((ZMod p)[Q]) U]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) U] (x : Q) (n : ℕ) (u : U) :
    ((groupActionEquiv p (U := U) x) ^ n) u =
      MonoidAlgebra.single (x ^ n) (1 : ZMod p) • u := by
  induction n with
  | zero => simp [← MonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, groupActionEquiv_apply, ih, smul_smul,
      MonoidAlgebra.single_mul_single, one_mul, pow_succ']

/-- A function module `ι → M` over a simple `R`-module `M` is isotypic of type `M`. -/
theorem isIsotypicOfType_fun {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : IsIsotypicOfType R (ι → M) M := by
  intro V hV
  have _ : Nontrivial V := IsSimpleModule.nontrivial R V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hcoe : (v : ι → M) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hcoe
  let f : V →ₗ[R] M := (LinearMap.proj i).comp V.subtype
  have hf_ne : f ≠ 0 := by
    intro h0
    have hfv : f v = 0 := by rw [h0, LinearMap.zero_apply]
    exact hi hfv
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf_ne)⟩

/-- An internal direct sum `⨆ i : Fin k, U i` of copies of `M` is `((ZMod p)[Q])`-linearly
isomorphic to `Fin k → M`. -/
@[nolint defsWithUnderscore]
noncomputable def linearEquivFunOfISupIndep {p k : ℕ} {Q E M : Type*} [Group Q]
    [AddCommGroup E] [Module ((ZMod p)[Q]) E]
    [AddCommGroup M] [Module ((ZMod p)[Q]) M]
    {U : Fin k → Submodule ((ZMod p)[Q]) E}
    (hU_indep : iSupIndep U) (hU_top : ⨆ i, U i = ⊤)
    (hU_type : ∀ i : Fin k, Nonempty (U i ≃ₗ[(ZMod p)[Q]] M)) :
    E ≃ₗ[(ZMod p)[Q]] (Fin k → M) := by
  let e : ∀ i : Fin k, U i ≃ₗ[(ZMod p)[Q]] M := fun i ↦ (hU_type i).some
  let π := TauCeti.internalProjection hU_indep hU_top
  refine LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ (e i).toLinearMap.comp (π i))
    (∑ i : Fin k, (U i).subtype.comp ((e i).symm.toLinearMap.comp (LinearMap.proj i)))
    ?_ ?_
  · refine LinearMap.ext fun f ↦ funext fun j ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.coe_proj, Function.eval, LinearEquiv.coe_coe, Submodule.coe_subtype,
      LinearMap.id_apply, map_sum]
    rw [Finset.sum_eq_single j]
    · simp [π, TauCeti.internalProjection_apply]
    · intro i _ hij
      simp [π, TauCeti.internalProjection_apply_of_ne hU_indep hU_top hij]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.pi_apply,
      LinearMap.coe_proj, Function.eval, LinearEquiv.coe_coe, Submodule.coe_subtype,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    exact TauCeti.sum_coe_internalProjection hU_indep hU_top x

end IsotypicPreliminaries

section Proposition46

private noncomputable def mulRightLinearEquiv (K F : Type*) [Field K] [Field F] [Algebra K F]
    {z₀ : F} (hz₀ : z₀ ≠ 0) : F ≃ₗ[K] F where
  toFun z := z * z₀
  invFun z := z * z₀⁻¹
  left_inv z := by simp [hz₀]
  right_inv z := by simp [hz₀]
  map_add' _ _ := add_mul _ _ _
  map_smul' c z := by simp [Algebra.smul_def, mul_assoc]

/-- Let `p ≠ q` be distinct primes, `Q` a finite commutative group of exponent `q`, `M` a
**non-trivial** simple `((ZMod p)[Q])`-module, and `U` an isotypic `((ZMod p)[Q])`-module of
type `M`. For every simple submodule `V ≤ U` and nonzero vector `v ∈ V`, there exists a
`(ZMod p)`-linear automorphism `γ : U ≃ₗ[ZMod p] U` (arising from an element `x : Q`) preserving
`V` such that `{v, γ(v), ..., γ^{d-1}(v)}` (where `d = modOrder p q`) is a `(ZMod p)`-basis of
`V`. -/
theorem prop_isotypic_irreducible_basis
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {Q : Type*} [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Module ((ZMod p)[Q]) M]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M]
    (hntriv : ∃ (x : Q) (m : M), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m)
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U] [Module ((ZMod p)[Q]) U]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) U] (hU : IsIsotypicOfType ((ZMod p)[Q]) U M)
    {V : Submodule ((ZMod p)[Q]) U} [IsSimpleModule ((ZMod p)[Q]) V]
    {v : V} (hv : v ≠ 0) :
    ∃ γ : U ≃ₗ[ZMod p] U,
      (∀ j : Fin (modOrder p q), (γ ^ j.val) (v : U) ∈ V) ∧
      LinearIndependent (ZMod p) (fun j : Fin (modOrder p q) ↦ (γ ^ j.val) (v : U)) ∧
      Submodule.span (ZMod p)
        (Set.range fun j : Fin (modOrder p q) ↦ (γ ^ j.val) (v : U)) =
        V.restrictScalars (ZMod p) := by
  classical
  obtain ⟨eVM⟩ := hU V
  obtain ⟨I, _, ⟨eV⟩⟩ :=
    exists_maximal_ideal_quotient_equiv_of_isSimpleModule (p := p) (Q := Q) (M := V)
  let F := ((ZMod p)[Q]) ⧸ I
  let _ : Field F := Ideal.Quotient.field I
  let _ : Finite (Q →₀ ZMod p) := Finite.of_equiv (Q → ZMod p) Finsupp.equivFunOnFinite.symm
  let _ : Finite ((ZMod p)[Q]) := Finite.of_equiv (Q →₀ ZMod p)
    (MonoidAlgebra.coeffAddEquiv : ((ZMod p)[Q]) ≃+ (Q →₀ ZMod p)).symm.toEquiv
  let _ : Finite F := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  rcases id hntriv with ⟨x₀, m₀, hm₀⟩
  let γ : U ≃ₗ[ZMod p] U := groupActionEquiv p x₀
  let ζ : F := Ideal.Quotient.mk I (MonoidAlgebra.single x₀ (1 : ZMod p))
  have hζ_pow_q : ζ ^ q = 1 := by
    change Ideal.Quotient.mk I (MonoidAlgebra.single x₀ (1 : ZMod p)) ^ q = 1
    rw [← map_pow, MonoidAlgebra.single_pow, one_pow, hq_exp x₀, ← MonoidAlgebra.one_def,
      map_one]
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    apply hm₀
    let eFM : F ≃ₗ[(ZMod p)[Q]] M := eV.trans eVM
    obtain ⟨z, hz⟩ := eFM.surjective m₀
    rw [← hz, ← eFM.map_smul]
    congr 1
    change ζ * z = z
    rw [h1, one_mul]
  have hζ_ne_zero : ζ ≠ 0 := by
    intro h0
    have hq0 : ζ ^ q = 0 := by rw [h0, zero_pow hq.out.ne_zero]
    exact one_ne_zero (hζ_pow_q.symm.trans hq0)
  let uζ : Fˣ := Units.mk0 ζ hζ_ne_zero
  have huζ_pow : uζ ^ q = 1 := Units.ext (by simpa [uζ] using hζ_pow_q)
  have huζ_ne : uζ ≠ 1 := fun h ↦ hζ_ne_one (congrArg Units.val h)
  have hord : orderOf uζ = q := by
    rcases hq.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one huζ_pow) with h1 | hq'
    · exact False.elim (huζ_ne (orderOf_eq_one_iff.mp h1))
    · exact hq'
  have hadj_top : Algebra.adjoin (ZMod p) ({ζ} : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine MonoidAlgebra.induction_on
      (motive := fun r ↦ Ideal.Quotient.mk I r ∈ Algebra.adjoin (ZMod p) ({ζ} : Set F))
      r ?_ ?_ ?_
    · intro y
      let S_roots : Finset F := ((X ^ q - 1 : F[X]).roots).toFinset
      have hX_ne : (X ^ q - 1 : F[X]) ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero hq.out.pos (1 : F)
      have hcard_roots : S_roots.card ≤ q := by
        calc
          S_roots.card ≤ (X ^ q - 1 : F[X]).roots.card := Multiset.toFinset_card_le _
          _ ≤ (X ^ q - 1 : F[X]).natDegree := Polynomial.card_roots' _
          _ = q := by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
      let img : Finset F := Finset.univ.image fun k : Fin q ↦ ζ ^ k.val
      have himg_inj :
          Set.InjOn (fun k : Fin q ↦ ζ ^ k.val) (Finset.univ : Finset (Fin q)) := by
        intro a _ b _ hab
        have hu_eq : uζ ^ a.val = uζ ^ b.val := Units.ext (by simpa [uζ] using hab)
        rcases le_total a.val b.val with hle | hle
        · have hsub : uζ ^ (b.val - a.val) = 1 := by
            rw [pow_sub _ hle, ← hu_eq, mul_inv_cancel]
          have hdvd : q ∣ b.val - a.val :=
            Eq.mp (congrArg (· ∣ b.val - a.val) hord) (orderOf_dvd_of_pow_eq_one hsub)
          have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact Fin.ext (by omega)
        · have hsub : uζ ^ (a.val - b.val) = 1 := by
            rw [pow_sub _ hle, hu_eq, mul_inv_cancel]
          have hdvd : q ∣ a.val - b.val :=
            Eq.mp (congrArg (· ∣ a.val - b.val) hord) (orderOf_dvd_of_pow_eq_one hsub)
          have hzero : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact Fin.ext (by omega)
      have himg_sub : img ⊆ S_roots := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨k, -, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hX_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          ← pow_mul, mul_comm k.val q, pow_mul, hζ_pow_q, one_pow, sub_self]
      have himg_card : img.card = q := by
        rw [Finset.card_image_of_injOn himg_inj, Finset.card_univ, Fintype.card_fin]
      have himg_eq : img = S_roots :=
        Finset.eq_of_subset_of_card_le himg_sub (himg_card ▸ hcard_roots)
      have hy_mem : Ideal.Quotient.mk I (MonoidAlgebra.of (ZMod p) Q y) ∈ S_roots := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hX_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        have hy_pow : (Ideal.Quotient.mk I (MonoidAlgebra.of (ZMod p) Q y)) ^ q = 1 := by
          rw [← map_pow, MonoidAlgebra.of_apply, MonoidAlgebra.single_pow, one_pow, hq_exp y,
            ← MonoidAlgebra.one_def, map_one]
        rw [hy_pow, sub_self]
      rw [← himg_eq] at hy_mem
      rcases Finset.mem_image.mp hy_mem with ⟨k, -, hk⟩
      rw [← hk]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) k.val
    · intro r₁ r₂ h₁ h₂
      rw [map_add]
      exact Subalgebra.add_mem _ h₁ h₂
    · intro c r₁ h₁
      rw [Algebra.smul_def, map_mul]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) h₁
  let pb : PowerBasis (ZMod p) F :=
    PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite (ZMod p) ζ) hadj_top
  have hfin_M : Module.finrank (ZMod p) M = modOrder p q :=
    (finrank_eq_orderOf_of_isSimpleModule hpq hq_exp (M := M) hntriv).1
  have hfin_F : Module.finrank (ZMod p) F = modOrder p q :=
    ((eV.trans eVM).restrictScalars (ZMod p)).finrank_eq.trans hfin_M
  have hdim : pb.dim = modOrder p q := pb.finrank.symm.trans hfin_F
  let z₀ : F := eV.symm v
  have hz₀ : z₀ ≠ 0 := fun h ↦ hv (eV.symm.injective (h.trans (map_zero _).symm))
  let ιV : F →ₗ[ZMod p] U := (V.subtype.comp eV.toLinearMap).restrictScalars (ZMod p)
  let Φ : F →ₗ[ZMod p] U := ιV.comp (mulRightLinearEquiv (ZMod p) F hz₀).toLinearMap
  have hιV_inj : Function.Injective ιV :=
    V.subtype_injective.comp eV.injective
  have hΦ_inj : Function.Injective Φ :=
    hιV_inj.comp (mulRightLinearEquiv (ZMod p) F hz₀).injective
  have hΦ_apply : ∀ j : Fin (modOrder p q),
      Φ (pb.basis (finCongr hdim.symm j)) = (γ ^ j.val) (v : U) := by
    intro j
    have hbasis : pb.basis (finCongr hdim.symm j) = ζ ^ j.val := by
      rw [pb.basis_eq_pow, PowerBasis.ofAdjoinEqTop_gen]
      rfl
    rw [hbasis]
    change (eV (ζ ^ j.val * z₀) : U) = (γ ^ j.val) (v : U)
    have hζ_pow : ζ ^ j.val =
        Ideal.Quotient.mk I (MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p)) := by
      change Ideal.Quotient.mk I (MonoidAlgebra.single x₀ (1 : ZMod p)) ^ j.val = _
      rw [← map_pow, MonoidAlgebra.single_pow, one_pow]
    rw [hζ_pow]
    have hsmul : eV (Ideal.Quotient.mk I (MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p)) * z₀) =
        MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p) • v := by
      calc
        eV (Ideal.Quotient.mk I (MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p)) * z₀)
            = eV (MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p) • z₀) := rfl
        _ = MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p) • eV z₀ := eV.map_smul _ _
        _ = MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p) • v := by simp [z₀]
    rw [hsmul]
    change ((MonoidAlgebra.single (x₀ ^ j.val) (1 : ZMod p) • v : V) : U) = _
    rw [Submodule.coe_smul_of_tower, groupActionEquiv_pow_apply]
  have hfun : (fun j : Fin (modOrder p q) ↦ (γ ^ j.val) (v : U)) =
      (fun j : Fin (modOrder p q) ↦ Φ (pb.basis (finCongr hdim.symm j))) :=
    funext fun j ↦ (hΦ_apply j).symm
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro j
    rw [← hΦ_apply j]
    exact (eV (pb.basis (finCongr hdim.symm j) * z₀)).2
  · rw [hfun]
    have hli_cast :
        LinearIndependent (ZMod p) (fun j : Fin (modOrder p q) ↦
          pb.basis (finCongr hdim.symm j)) :=
      pb.basis.linearIndependent.comp _ (finCongr hdim.symm).injective
    exact hli_cast.map' Φ (LinearMap.ker_eq_bot.mpr hΦ_inj)
  · have hrange_cast :
        Set.range (fun j : Fin (modOrder p q) ↦ Φ (pb.basis (finCongr hdim.symm j))) =
          Φ '' Set.range pb.basis := by
      change Set.range (Φ ∘ (pb.basis ∘ finCongr hdim.symm)) = Φ '' Set.range pb.basis
      rw [Set.range_comp, Set.range_comp pb.basis (finCongr hdim.symm),
        (finCongr hdim.symm).surjective.range_eq, Set.image_univ]
    have hspan :
        Submodule.span (ZMod p)
          (Set.range fun j : Fin (modOrder p q) ↦ (γ ^ j.val) (v : U)) =
          LinearMap.range Φ := by
      rw [hfun, hrange_cast, ← Submodule.map_span, pb.basis.span_eq, Submodule.map_top]
    rw [hspan, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    ext u
    simp only [LinearMap.mem_range, ιV, LinearMap.coe_restrictScalars, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (eV z).2, fun hu ↦ ⟨eV.symm ⟨u, hu⟩, by simp⟩⟩

/-- Subdirect-product characterization (unconditional, including trivial `M`): let `E` be an
internal direct sum `⨆ i : Fin k, U i` of `((ZMod p)[Q])`-submodules each isomorphic to a simple
module `M`, and let `π i := TauCeti.internalProjection hU_indep hU_top i` be the canonical
projection onto `U i`. For every simple submodule `V ≤ E` and nonzero `v ∈ V`, letting
`I := { i : Fin k | π i v ≠ 0 }`:
1. `I` is nonempty;
2. for each `i ∈ I`, `(π i).comp V.subtype : V →ₗ[(ZMod p)[Q]] U i` is bijective;
3. for each `j ∉ I`, `(π j).comp V.subtype = 0`, and consequently `V ≤ ⨆ i ∈ I, U i`. -/
theorem prop_isotypic_subdirect_product
    {p k : ℕ} {Q E M : Type*} [CommGroup Q]
    [AddCommGroup E] [Module ((ZMod p)[Q]) E]
    [AddCommGroup M] [Module ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M]
    {U : Fin k → Submodule ((ZMod p)[Q]) E}
    (hU_indep : iSupIndep U) (hU_top : ⨆ i, U i = ⊤)
    (hU_type : ∀ i : Fin k, Nonempty (U i ≃ₗ[(ZMod p)[Q]] M))
    {V : Submodule ((ZMod p)[Q]) E} [IsSimpleModule ((ZMod p)[Q]) V]
    {v : V} (hv : v ≠ 0) :
    let π := TauCeti.internalProjection hU_indep hU_top
    ∃ I : Finset (Fin k),
      (∀ i, i ∈ I ↔ π i (v : E) ≠ 0) ∧
      I.Nonempty ∧
      (∀ i ∈ I, Function.Bijective ((π i).comp V.subtype)) ∧
      (∀ j ∉ I, (π j).comp V.subtype = 0) ∧
      V ≤ ⨆ i ∈ I, U i := by
  classical
  intro π
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ π i (v : E) ≠ 0
  have hmem_I : ∀ i, i ∈ I ↔ π i (v : E) ≠ 0 := fun i ↦ by
    simp [I]
  have hzero : ∀ j : Fin k, π j (v : E) = 0 → (π j).comp V.subtype = 0 := by
    intro j hj
    ext w
    have hsurj := IsSimpleModule.toSpanSingleton_surjective ((ZMod p)[Q]) hv
    obtain ⟨r, hr⟩ := hsurj w
    rw [← hr, LinearMap.toSpanSingleton_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_smul_of_tower, map_smul, LinearMap.zero_apply]
    change (r • π j (v : E) : U j).val = 0
    rw [hj, smul_zero]
    rfl
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    have hsum := TauCeti.sum_coe_internalProjection hU_indep hU_top (v : E)
    have hall : ∀ i : Fin k, π i (v : E) = 0 := by
      intro i
      by_contra hne
      have hi : i ∈ I := (hmem_I i).mpr hne
      rw [hI_empty] at hi
      exact Finset.notMem_empty i hi
    have hv0 : (v : E) = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i]; rfl
    exact hv (Subtype.ext hv0)
  have hI_bij : ∀ i ∈ I, Function.Bijective ((π i).comp V.subtype) := by
    intro i hi
    have hne_val : π i (v : E) ≠ 0 := (hmem_I i).mp hi
    have hne : (π i).comp V.subtype ≠ 0 := fun h0 ↦
      hne_val (by simpa using LinearMap.congr_fun h0 v)
    have _ : IsSimpleModule ((ZMod p)[Q]) (U i) := IsSimpleModule.congr (hU_type i).some
    exact LinearMap.bijective_of_ne_zero hne
  have hnotI : ∀ j ∉ I, (π j).comp V.subtype = 0 := by
    intro j hj
    refine hzero j ?_
    by_contra hne
    exact hj ((hmem_I j).mpr hne)
  refine ⟨I, hmem_I, hI_ne, hI_bij, hnotI, ?_⟩
  intro w hw
  have hsum := TauCeti.sum_coe_internalProjection hU_indep hU_top w
  rw [← hsum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (π i w).2)
  · have hzero_map := hnotI i hi
    have hwi : π i w = 0 := by
      simpa using LinearMap.congr_fun hzero_map ⟨w, hw⟩
    rw [hwi]
    exact Submodule.zero_mem _

private noncomputable def isotypicSubmoduleOrderIso
    {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {Q : Type*} [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Module ((ZMod p)[Q]) M]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M]
    (hntriv : ∃ (x : Q) (m : M), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m)
    {U : Type*} [AddCommGroup U] [Module ((ZMod p)[Q]) U]
    (eU : U ≃ₗ[(ZMod p)[Q]] (Fin k → M)) :
    Submodule ((ZMod p)[Q]) U ≃o
      Submodule (GaloisField p (modOrder p q)) (Fin k → GaloisField p (modOrder p q)) := by
  classical
  let hex := exists_maximal_ideal_quotient_equiv_of_isSimpleModule (p := p) (Q := Q) (M := M)
  let I : Ideal ((ZMod p)[Q]) := Classical.choose hex
  let eM : (((ZMod p)[Q]) ⧸ I) ≃ₗ[(ZMod p)[Q]] M :=
    Classical.choice (Classical.choose_spec hex).2
  let _ : I.IsMaximal := (Classical.choose_spec hex).1
  let F := ((ZMod p)[Q]) ⧸ I
  let _ : Field F := Ideal.Quotient.field I
  let _ : Finite (Q →₀ ZMod p) := Finite.of_equiv (Q → ZMod p) Finsupp.equivFunOnFinite.symm
  let _ : Finite ((ZMod p)[Q]) := Finite.of_equiv (Q →₀ ZMod p)
    (MonoidAlgebra.coeffAddEquiv : ((ZMod p)[Q]) ≃+ (Q →₀ ZMod p)).symm.toEquiv
  let _ : Finite F := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hfin_M : Module.finrank (ZMod p) M = modOrder p q :=
    (finrank_eq_orderOf_of_isSimpleModule hpq hq_exp (M := M) hntriv).1
  have hfin_F : Module.finrank (ZMod p) F = modOrder p q :=
    (eM.restrictScalars (ZMod p)).finrank_eq.trans hfin_M
  have hcard_F : Nat.card F = p ^ modOrder p q := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hfin_F]
  let K := GaloisField p (modOrder p q)
  let eF : F ≃ₐ[ZMod p] K := GaloisField.algEquivGaloisField p (modOrder p q) hcard_F
  let φ : (ZMod p)[Q] →+* K := eF.toRingHom.comp (Ideal.Quotient.mk I)
  have hφ_surj : Function.Surjective φ := eF.surjective.comp Ideal.Quotient.mk_surjective
  have _ : RingHomSurjective φ := ⟨hφ_surj⟩
  let π_map : (Fin k → F) →ₛₗ[φ] (Fin k → K) :=
    { toFun := fun f i ↦ eF (f i)
      map_add' := fun f g ↦ funext fun i ↦ eF.map_add (f i) (g i)
      map_smul' := fun r f ↦ funext fun i ↦ by
        change eF (r • f i) = φ r * eF (f i)
        rw [Algebra.smul_def, map_mul]
        rfl }
  let Φ : U →ₛₗ[φ] (Fin k → K) :=
    π_map.comp ((LinearEquiv.piCongrRight fun _ ↦ eM.symm).toLinearMap.comp eU.toLinearMap)
  have hπ_bij : Function.Bijective π_map :=
    (Equiv.piCongrRight fun _ ↦ eF.toEquiv).bijective
  have hΦ_bij : Function.Bijective Φ :=
    hπ_bij.comp ((LinearEquiv.piCongrRight fun _ ↦ eM.symm).bijective.comp eU.bijective)
  exact Submodule.orderIsoMapComapOfBijective Φ hΦ_bij

/-- For distinct primes `p ≠ q`, a finite commutative group `Q` of exponent `q`, a non-trivial
simple `((ZMod p)[Q])`-module `M`, and an isotypic `((ZMod p)[Q])`-module `U` of type `M` and
multiplicity `k` (via `U ≃ₗ[(ZMod p)[Q]] (Fin k → M)`), this gives an explicit bijection between
the simple `((ZMod p)[Q])`-submodules of `U` and the `1`-dimensional `K`-subspaces of `Fin k → K`,
where `K = GaloisField p (modOrder p q)`. -/
@[nolint defsWithUnderscore]
noncomputable def equivIrreducibleSubmodulesOneDimSubspaces
    {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {Q : Type*} [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Module ((ZMod p)[Q]) M]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M]
    (hntriv : ∃ (x : Q) (m : M), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m)
    {U : Type*} [AddCommGroup U] [Module ((ZMod p)[Q]) U]
    (eU : U ≃ₗ[(ZMod p)[Q]] (Fin k → M)) :
    { V : Submodule ((ZMod p)[Q]) U // IsSimpleModule ((ZMod p)[Q]) V } ≃
      { L : Submodule (GaloisField p (modOrder p q))
          (Fin k → GaloisField p (modOrder p q)) //
        Module.finrank (GaloisField p (modOrder p q)) L = 1 } :=
  let o := isotypicSubmoduleOrderIso hpq hq_exp hntriv eU
  Equiv.subtypeEquiv o.toEquiv fun V ↦ by
    rw [isSimpleModule_iff_isAtom, ← o.isAtom_iff, ← isSimpleModule_iff_isAtom,
      isSimpleModule_iff_finrank_eq_one]
    rfl

/-- Cardinality of the set of simple submodules: an isotypic `((ZMod p)[Q])`-module of
non-trivial simple type `M` and multiplicity `k` has exactly `∑ i ∈ Finset.range k, (p ^ d) ^ i`
simple submodules (`d = modOrder p q`). -/
theorem card_irreducibleSubmodules_of_isotypic
    {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {Q : Type*} [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Module ((ZMod p)[Q]) M]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M]
    (hntriv : ∃ (x : Q) (m : M), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m)
    {U : Type*} [AddCommGroup U] [Module ((ZMod p)[Q]) U]
    (eU : U ≃ₗ[(ZMod p)[Q]] (Fin k → M)) :
    Nat.card { V : Submodule ((ZMod p)[Q]) U // IsSimpleModule ((ZMod p)[Q]) V } =
      ∑ i ∈ Finset.range k, (p ^ modOrder p q) ^ i := by
  let K := GaloisField p (modOrder p q)
  have hd_pos : 0 < modOrder p q := modOrder_pos hpq
  have hcard_K : Nat.card K = p ^ modOrder p q := GaloisField.card p (modOrder p q) hd_pos.ne'
  have _ : Finite K :=
    Nat.finite_of_card_ne_zero (by rw [hcard_K]; exact (pow_pos hp.out.pos _).ne')
  calc
    Nat.card { V : Submodule ((ZMod p)[Q]) U // IsSimpleModule ((ZMod p)[Q]) V }
        = Nat.card { L : Submodule K (Fin k → K) // Module.finrank K L = 1 } :=
        Nat.card_congr (equivIrreducibleSubmodulesOneDimSubspaces hpq hq_exp hntriv eU)
    _ = Nat.card (Projectivization K (Fin k → K)) :=
        (Nat.card_congr (Projectivization.equivSubmodule K (Fin k → K))).symm
    _ = ∑ i ∈ Finset.range k, (Nat.card K) ^ i :=
        Projectivization.card_of_finrank K (Fin k → K) (Module.finrank_fin_fun K)
    _ = ∑ i ∈ Finset.range k, (p ^ modOrder p q) ^ i := by rw [hcard_K]

end Proposition46

section ErrataCounterexamples

/-- Companion matrix of `X ^ 3 - X - 1` over `ZMod 3`, generating a cyclic subgroup of order `13`
in `GL(3, 3)`. -/
@[nolint defsWithUnderscore]
def companionMatrixCubic : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]]

theorem companionMatrixCubic_pow_13 : companionMatrixCubic ^ 13 = 1 := by
  decide

/-- Representation of `Multiplicative (ZMod 13)` on `Fin 3 → ZMod 3` sending the generator
`Multiplicative.ofAdd 1` to multiplication by `companionMatrixCubic`. -/
@[nolint defsWithUnderscore]
noncomputable def frobeniusCounterexampleRep :
    Representation (ZMod 3) (Multiplicative (ZMod 13)) (Fin 3 → ZMod 3) where
  toFun x := Matrix.toLin' (companionMatrixCubic ^ (Multiplicative.toAdd x).val)
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero, Matrix.toLin'_one]
    rfl
  map_mul' x y := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [toAdd_mul, mul_apply_eq_comp, Matrix.toLin'_apply]
    have hmul : companionMatrixCubic ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
        companionMatrixCubic ^ (Multiplicative.toAdd x).val *
          companionMatrixCubic ^ (Multiplicative.toAdd y).val := by
      rw [ZMod.val_add, ← pow_add]
      have hdecomp := Nat.mod_add_div ((Multiplicative.toAdd x).val +
        (Multiplicative.toAdd y).val) 13
      conv_rhs => rw [← hdecomp, pow_add, pow_mul, companionMatrixCubic_pow_13, one_pow, mul_one]
    rw [hmul, Matrix.mulVec_mulVec]

@[simp]
theorem frobeniusCounterexampleRep_apply (x : Multiplicative (ZMod 13)) (v : Fin 3 → ZMod 3) :
    frobeniusCounterexampleRep x v =
      (companionMatrixCubic ^ (Multiplicative.toAdd x).val) *ᵥ v := by
  rfl

/-- Counterexample for trivial `M` (`p = 2, q = 3`, `modOrder 2 3 = 2`): with
`Q = Multiplicative (ZMod 3)`, the trivial simple `((ZMod 2)[Q])`-module `M` over `ZMod 2`, and
`U = Fin 2 → M` (isotypic of type `M` and multiplicity `2`):
1. `modOrder 2 3 = 2`, while every simple submodule `V ≤ U` has `(ZMod 2)`-dimension `1 ≠ 2`, so
   no `2`-element family `fun j : Fin 2 ↦ (γ ^ j.val) (v : U)` (`γ ∈ GL(U)`) can be both
   `(ZMod 2)`-linearly independent and span `V`;
2. `U` has `3` simple `((ZMod 2)[Q])`-submodules whereas `Fin 2 → GaloisField 2 2` has `5`
   `1`-dimensional `GaloisField 2 2`-subspaces, so no bijection between them exists. -/
theorem counterexample_prop_isotypic_trivial_module :
    let Q := Multiplicative (ZMod 3)
    let M := (Representation.trivial (ZMod 2) Q (ZMod 2)).asModule
    let U := Fin 2 → M
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ (2 : ℕ) ≠ 3 ∧
    (∀ x : Q, x ^ 3 = 1) ∧
    IsSimpleModule ((ZMod 2)[Q]) M ∧
    IsIsotypicOfType ((ZMod 2)[Q]) U M ∧
    modOrder 2 3 = 2 ∧
    (∀ (V : Submodule ((ZMod 2)[Q]) U) [IsSimpleModule ((ZMod 2)[Q]) V],
      Module.finrank (ZMod 2) (V.restrictScalars (ZMod 2)) = 1 ∧
      ∀ (γ : U ≃ₗ[ZMod 2] U) (v : V),
        ¬ (LinearIndependent (ZMod 2) (fun j : Fin (modOrder 2 3) ↦ (γ ^ j.val) (v : U)) ∧
           Submodule.span (ZMod 2)
             (Set.range fun j : Fin (modOrder 2 3) ↦ (γ ^ j.val) (v : U)) =
             V.restrictScalars (ZMod 2))) ∧
    Nat.card { V : Submodule ((ZMod 2)[Q]) U // IsSimpleModule ((ZMod 2)[Q]) V } = 3 ∧
    Nat.card { L : Submodule (GaloisField 2 (modOrder 2 3))
      (Fin 2 → GaloisField 2 (modOrder 2 3)) //
      Module.finrank (GaloisField 2 (modOrder 2 3)) L = 1 } = 5 ∧
    IsEmpty ({ V : Submodule ((ZMod 2)[Q]) U // IsSimpleModule ((ZMod 2)[Q]) V } ≃
      { L : Submodule (GaloisField 2 (modOrder 2 3))
        (Fin 2 → GaloisField 2 (modOrder 2 3)) //
        Module.finrank (GaloisField 2 (modOrder 2 3)) L = 1 }) := by
  intro Q M U
  have hQ_exp : ∀ x : Q, x ^ 3 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]
  have hfin_M : Module.finrank (ZMod 2) M = 1 :=
    (Representation.trivial (ZMod 2) Q (ZMod 2)).asModuleEquiv.finrank_eq.trans
      (Module.finrank_self (ZMod 2))
  have hM_simple_zp : IsSimpleModule (ZMod 2) M := isSimpleModule_iff_finrank_eq_one.mpr hfin_M
  have hM_ntriv : Nontrivial M := hM_simple_zp.nontrivial
  have hM_simple : IsSimpleModule ((ZMod 2)[Q]) M := by
    let _ : Nontrivial (Submodule ((ZMod 2)[Q]) M) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
    refine (isSimpleModule_iff ((ZMod 2)[Q]) M).mpr ⟨fun N ↦ ?_⟩
    rcases eq_bot_or_eq_top (N.restrictScalars (ZMod 2)) with hbot | htop
    · left; ext m; simpa [Submodule.mem_bot] using SetLike.ext_iff.mp hbot m
    · right; ext m; simpa [Submodule.mem_top] using SetLike.ext_iff.mp htop m
  have hU_iso : IsIsotypicOfType ((ZMod 2)[Q]) U M := isIsotypicOfType_fun
  have hmod : modOrder 2 3 = 2 := by
    rw [modOrder_def, orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 ↦ ?_⟩
    interval_cases m
    decide
  have hsingle_U : ∀ (g : Q) (u : U), MonoidAlgebra.single g (1 : ZMod 2) • u = u := by
    intro g u
    ext i
    change MonoidAlgebra.single g (1 : ZMod 2) • u i = u i
    rw [Representation.single_smul, one_smul, Representation.trivial_apply]
    rfl
  let oU : Submodule ((ZMod 2)[Q]) U ≃o Submodule (ZMod 2) U :=
    { toFun := Submodule.restrictScalars (ZMod 2)
      invFun := fun W ↦
        { carrier := (W : Set U)
          add_mem' := fun ha hb ↦ W.add_mem ha hb
          zero_mem' := W.zero_mem
          smul_mem' := fun r w hw ↦ by
            refine MonoidAlgebra.induction_on (motive := fun r ↦ r • w ∈ W) r ?_ ?_ ?_
            · intro g
              simpa [MonoidAlgebra.of_apply, hsingle_U g w] using hw
            · intro r₁ r₂ h₁ h₂
              rw [add_smul]
              exact W.add_mem h₁ h₂
            · intro c r₁ h₁
              rw [smul_assoc]
              exact W.smul_mem c h₁ }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro A B; rfl }
  have hV_prop : ∀ (V : Submodule ((ZMod 2)[Q]) U) [IsSimpleModule ((ZMod 2)[Q]) V],
      Module.finrank (ZMod 2) (V.restrictScalars (ZMod 2)) = 1 ∧
      ∀ (γ : U ≃ₗ[ZMod 2] U) (v : V),
        ¬ (LinearIndependent (ZMod 2) (fun j : Fin (modOrder 2 3) ↦ (γ ^ j.val) (v : U)) ∧
           Submodule.span (ZMod 2)
             (Set.range fun j : Fin (modOrder 2 3) ↦ (γ ^ j.val) (v : U)) =
             V.restrictScalars (ZMod 2)) := by
    intro V hV
    have hV_dim : Module.finrank (ZMod 2) (V.restrictScalars (ZMod 2)) = 1 := by
      have hatom : IsAtom (V.restrictScalars (ZMod 2)) := by
        change IsAtom (oU V)
        rw [oU.isAtom_iff]
        exact isSimpleModule_iff_isAtom.mp hV
      exact isSimpleModule_iff_finrank_eq_one.mp (isSimpleModule_iff_isAtom.mpr hatom)
    refine ⟨hV_dim, fun γ v ⟨hli, hspan⟩ ↦ ?_⟩
    let b : Fin (modOrder 2 3) → V.restrictScalars (ZMod 2) := fun j ↦
      ⟨(γ ^ j.val) (v : U), by
        rw [← hspan]
        exact Submodule.subset_span ⟨j, rfl⟩⟩
    have hb_coe : (V.restrictScalars (ZMod 2)).subtype ∘ b =
        fun j : Fin (modOrder 2 3) ↦ (γ ^ j.val) (v : U) :=
      rfl
    have hb_li : LinearIndependent (ZMod 2) b := by
      refine LinearIndependent.of_comp (V.restrictScalars (ZMod 2)).subtype ?_
      rw [hb_coe]
      exact hli
    have hb_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range b) := by
      rw [top_le_iff]
      apply Submodule.map_injective_of_injective (V.restrictScalars (ZMod 2)).subtype_injective
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp,
        hb_coe]
      exact hspan
    let basisV : Module.Basis (Fin (modOrder 2 3)) (ZMod 2) (V.restrictScalars (ZMod 2)) :=
      Module.Basis.mk hb_li hb_span
    have h2 : Module.finrank (ZMod 2) (V.restrictScalars (ZMod 2)) = 2 := by
      rw [Module.finrank_eq_card_basis basisV, Fintype.card_fin, hmod]
    omega
  let eU_zp : U ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.piCongrRight fun _ ↦ (Representation.trivial (ZMod 2) Q (ZMod 2)).asModuleEquiv
  let oZp : Submodule (ZMod 2) U ≃o Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
    Submodule.orderIsoMapComap eU_zp
  let oAll : Submodule ((ZMod 2)[Q]) U ≃o Submodule (ZMod 2) (Fin 2 → ZMod 2) := oU.trans oZp
  have eSimp : { V : Submodule ((ZMod 2)[Q]) U // IsSimpleModule ((ZMod 2)[Q]) V } ≃
      { W : Submodule (ZMod 2) (Fin 2 → ZMod 2) // Module.finrank (ZMod 2) W = 1 } :=
    Equiv.subtypeEquiv oAll.toEquiv fun V ↦ by
      rw [isSimpleModule_iff_isAtom, ← oAll.isAtom_iff, ← isSimpleModule_iff_isAtom,
        isSimpleModule_iff_finrank_eq_one]
      rfl
  have hcard1 :
      Nat.card { V : Submodule ((ZMod 2)[Q]) U // IsSimpleModule ((ZMod 2)[Q]) V } = 3 := by
    calc
      Nat.card { V : Submodule ((ZMod 2)[Q]) U // IsSimpleModule ((ZMod 2)[Q]) V }
          = Nat.card { W : Submodule (ZMod 2) (Fin 2 → ZMod 2) //
              Module.finrank (ZMod 2) W = 1 } :=
          Nat.card_congr eSimp
      _ = Nat.card (Projectivization (ZMod 2) (Fin 2 → ZMod 2)) :=
          (Nat.card_congr (Projectivization.equivSubmodule (ZMod 2) (Fin 2 → ZMod 2))).symm
      _ = Nat.card (ZMod 2) + 1 :=
          Projectivization.card_of_finrank_two (ZMod 2) (Fin 2 → ZMod 2)
            (Module.finrank_fin_fun (ZMod 2))
      _ = 3 := by rw [Nat.card_zmod]
  let K := GaloisField 2 (modOrder 2 3)
  have hcard_K : Nat.card K = 4 := by
    have hk : Nat.card K = 2 ^ modOrder 2 3 := GaloisField.card 2 (modOrder 2 3) (by omega)
    rw [hk, hmod]
    norm_num
  have _ : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard_K]; norm_num)
  have hcard2 :
      Nat.card { L : Submodule K (Fin 2 → K) // Module.finrank K L = 1 } = 5 := by
    calc
      Nat.card { L : Submodule K (Fin 2 → K) // Module.finrank K L = 1 }
          = Nat.card (Projectivization K (Fin 2 → K)) :=
          (Nat.card_congr (Projectivization.equivSubmodule K (Fin 2 → K))).symm
      _ = Nat.card K + 1 :=
          Projectivization.card_of_finrank_two K (Fin 2 → K) (Module.finrank_fin_fun K)
      _ = 5 := by rw [hcard_K]
  refine ⟨by decide, by decide, by decide, hQ_exp, hM_simple, hU_iso, hmod, hV_prop,
    hcard1, hcard2, ⟨fun e ↦ ?_⟩⟩
  have heq : Nat.card { V : Submodule ((ZMod 2)[Q]) U // IsSimpleModule ((ZMod 2)[Q]) V } =
      Nat.card { L : Submodule K (Fin 2 → K) // Module.finrank K L = 1 } :=
    Nat.card_congr e
  omega

/-- **Erratum counterexample 2 (Section 4.6, Frobenius powers vs. consecutive powers)**: For
`p = 3`, `q = 13` (`modOrder 3 13 = 3`), `Q = Multiplicative (ZMod 13)`, and the simple
non-trivial `((ZMod 3)[Q])`-module `M = frobeniusCounterexampleRep.asModule` (given by the
companion matrix of `X ^ 3 - X - 1`):
1. `x = Multiplicative.ofAdd 1` acts non-trivially on `v = ![1, 0, 0]`, giving
   `γ := groupActionEquiv 3 x`;
2. `v + (γ ^ 3) v - (γ ^ 9) v = 0`, so `{v, γ^3(v), γ^9(v)}` is `(ZMod 3)`-linearly dependent;
3. the `(ZMod 3)`-span of `{v, γ^3(v), γ^9(v)}` is NOT `Q`-invariant (refuting the proof claim in
   Section 4.6, line 457);
4. by contrast, the consecutive powers `{v, γ(v), γ^2(v)}` form a `(ZMod 3)`-basis of `M`. -/
theorem counterexample_prop_isotypic_frobenius_powers :
    let Q := Multiplicative (ZMod 13)
    let M := frobeniusCounterexampleRep.asModule
    let x : Q := Multiplicative.ofAdd (1 : ZMod 13)
    let γ : M ≃ₗ[ZMod 3] M := groupActionEquiv 3 x
    let v : M := frobeniusCounterexampleRep.asModuleEquiv.symm ![1, 0, 0]
    Nat.Prime 3 ∧ Nat.Prime 13 ∧ (3 : ℕ) ≠ 13 ∧
    (∀ y : Q, y ^ 13 = 1) ∧
    modOrder 3 13 = 3 ∧
    IsSimpleModule ((ZMod 3)[Q]) M ∧
    IsIsotypicOfType ((ZMod 3)[Q]) M M ∧
    MonoidAlgebra.single x (1 : ZMod 3) • v ≠ v ∧
    v + (γ ^ 3) v - (γ ^ 9) v = 0 ∧
    ¬ LinearIndependent (ZMod 3) ![v, (γ ^ 3) v, (γ ^ 9) v] ∧
    (¬ ∃ W : Submodule ((ZMod 3)[Q]) M,
      W.restrictScalars (ZMod 3) =
        Submodule.span (ZMod 3) (Set.range ![v, (γ ^ 3) v, (γ ^ 9) v])) ∧
    LinearIndependent (ZMod 3) (fun j : Fin 3 ↦ (γ ^ j.val) v) ∧
    Submodule.span (ZMod 3) (Set.range fun j : Fin 3 ↦ (γ ^ j.val) v) = ⊤ := by
  intro Q M x γ v
  have hQ_exp : ∀ y : Q, y ^ 13 = 1 := fun y ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, show ((13 : ℕ) : ZMod 13) = 0 from rfl, zero_mul]
  have hmod : modOrder 3 13 = 3 := by
    rw [modOrder_def, orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 ↦ ?_⟩
    interval_cases m <;> decide
  have hdet_ne : ∀ a b c : ZMod 3, (a, b, c) ≠ (0, 0, 0) →
      (a • (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) + b • companionMatrixCubic +
        c • companionMatrixCubic ^ 2).det ≠ 0 := by
    decide
  have hpow_smul : ∀ (k : ℕ) (w : M),
      frobeniusCounterexampleRep.asModuleEquiv ((γ ^ k) w) =
        (companionMatrixCubic ^ k) *ᵥ (frobeniusCounterexampleRep.asModuleEquiv w) := by
    intro k w
    change frobeniusCounterexampleRep.asModuleEquiv ((groupActionEquiv 3 x ^ k) w) = _
    rw [groupActionEquiv_pow_apply]
    have hx_pow : x ^ k = Multiplicative.ofAdd (k : ZMod 13) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    rw [hx_pow]
    have hsmul : MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod 13)) (1 : ZMod 3) • w =
        frobeniusCounterexampleRep.asModuleEquiv.symm
          ((companionMatrixCubic ^ (k : ZMod 13).val) *ᵥ
            frobeniusCounterexampleRep.asModuleEquiv w) := by
      rw [Representation.single_smul, one_smul]
      rfl
    have hval : companionMatrixCubic ^ (k : ZMod 13).val = companionMatrixCubic ^ k := by
      rw [ZMod.val_natCast]
      have hdecomp := Nat.mod_add_div k 13
      conv_rhs => rw [← hdecomp, pow_add, pow_mul, companionMatrixCubic_pow_13, one_pow, mul_one]
    rw [hsmul, LinearEquiv.apply_symm_apply, hval]
  have hli_any : ∀ w : M, w ≠ 0 →
      LinearIndependent (ZMod 3) (fun j : Fin 3 ↦ (γ ^ j.val) w) := by
    intro w hw
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : frobeniusCounterexampleRep.asModuleEquiv (∑ j : Fin 3, g j • (γ ^ j.val) w) =
        0 := by
      rw [hg, map_zero]
    rw [map_sum, Fin.sum_univ_three] at hg'
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, map_smul] at hg'
    rw [hpow_smul 0 w, hpow_smul 1 w, hpow_smul 2 w, pow_zero, pow_one, Matrix.one_mulVec] at hg'
    have hmul : (g 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) + g 1 • companionMatrixCubic +
        g 2 • companionMatrixCubic ^ 2) *ᵥ (frobeniusCounterexampleRep.asModuleEquiv w) = 0 := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact hg'
    have hzero_abc : (g 0, g 1, g 2) = (0, 0, 0) := by
      by_contra hne
      have hw_coe : frobeniusCounterexampleRep.asModuleEquiv w = 0 :=
        Matrix.eq_zero_of_mulVec_eq_zero (hdet_ne (g 0) (g 1) (g 2) hne) hmul
      exact hw (frobeniusCounterexampleRep.asModuleEquiv.injective
        (hw_coe.trans (map_zero _).symm))
    intro j
    fin_cases j
    · exact congrArg Prod.fst hzero_abc
    · exact congrArg (fun t ↦ t.2.1) hzero_abc
    · exact congrArg (fun t ↦ t.2.2) hzero_abc
  have hspan_any : ∀ w : M, w ≠ 0 →
      Submodule.span (ZMod 3) (Set.range fun j : Fin 3 ↦ (γ ^ j.val) w) = ⊤ := by
    intro w hw
    have hli := hli_any w hw
    have hfin_M : Module.finrank (ZMod 3) M = 3 :=
      frobeniusCounterexampleRep.asModuleEquiv.finrank_eq.trans
        (Module.finrank_fin_fun (ZMod 3))
    have hcard : Fintype.card (Fin 3) = Module.finrank (ZMod 3) M := by
      rw [Fintype.card_fin, hfin_M]
    have hcoe : ⇑(basisOfLinearIndependentOfCardEqFinrank hli hcard) =
        fun j : Fin 3 ↦ (γ ^ j.val) w :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
    rw [← hcoe]
    exact (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq
  have hv_ne : v ≠ 0 := by
    intro h0
    have h0' := congrArg frobeniusCounterexampleRep.asModuleEquiv h0
    simp [v] at h0'
  have _ : Nontrivial M := ⟨⟨v, 0, hv_ne⟩⟩
  have hM_simple : IsSimpleModule ((ZMod 3)[Q]) M := by
    refine (isSimpleModule_iff ((ZMod 3)[Q]) M).mpr ⟨fun W ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨w, hwW, hw0⟩ := W.ne_bot_iff.mp hbot
      have hw_mem : ∀ j : Fin 3, (γ ^ j.val) w ∈ W := fun j ↦ by
        change ((groupActionEquiv 3 x ^ j.val) w) ∈ W
        rw [groupActionEquiv_pow_apply]
        exact W.smul_mem _ hwW
      have htop : (⊤ : Submodule (ZMod 3) M) ≤ W.restrictScalars (ZMod 3) := by
        rw [← hspan_any w hw0, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hw_mem j
      ext u
      exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ htop Submodule.mem_top⟩
  have hM_iso : IsIsotypicOfType ((ZMod 3)[Q]) M M :=
    IsIsotypicOfType.of_isSimpleModule ((ZMod 3)[Q]) M
  have hntriv_v : MonoidAlgebra.single x (1 : ZMod 3) • v ≠ v := by
    intro heq
    have heq' : (companionMatrixCubic ^ 1) *ᵥ (![1, 0, 0] : Fin 3 → ZMod 3) = ![1, 0, 0] := by
      have hact : (γ ^ 1) v = v := by
        simpa [γ, pow_one, groupActionEquiv_apply] using heq
      have := congrArg frobeniusCounterexampleRep.asModuleEquiv hact
      rw [hpow_smul 1 v] at this
      simpa [v] using this
    exact absurd heq' (by decide)
  have hrel : v + (γ ^ 3) v - (γ ^ 9) v = 0 := by
    apply frobeniusCounterexampleRep.asModuleEquiv.injective
    rw [map_sub, map_add, map_zero, hpow_smul 3 v, hpow_smul 9 v]
    have hv_coe : frobeniusCounterexampleRep.asModuleEquiv v = ![1, 0, 0] := by simp [v]
    rw [hv_coe]
    decide
  have hdep : ¬ LinearIndependent (ZMod 3) ![v, (γ ^ 3) v, (γ ^ 9) v] := by
    intro hli
    have hzero := (Fintype.linearIndependent_iff.mp hli) ![1, 1, -1] (by
      rw [Fin.sum_univ_three]
      simpa [sub_eq_add_neg] using hrel)
    have h0 : (![1, 1, -1] : Fin 3 → ZMod 3) 0 = 0 := hzero 0
    exact absurd h0 (by decide)
  have hnot_inv : ¬ ∃ W : Submodule ((ZMod 3)[Q]) M,
      W.restrictScalars (ZMod 3) =
        Submodule.span (ZMod 3) (Set.range ![v, (γ ^ 3) v, (γ ^ 9) v]) := by
    rintro ⟨W, hW⟩
    let S := Submodule.span (ZMod 3) (Set.range ![v, (γ ^ 3) v, (γ ^ 9) v])
    have hle_ker : S ≤ LinearMap.ker ((LinearMap.proj (R := ZMod 3)
        (φ := fun _ : Fin 3 ↦ ZMod 3) 2).comp
        frobeniusCounterexampleRep.asModuleEquiv.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.coe_proj, Function.eval]
      fin_cases j <;> dsimp
      · have hv_coe : frobeniusCounterexampleRep.asModuleEquiv v = ![1, 0, 0] := by simp [v]
        rw [hv_coe]
        decide
      · rw [hpow_smul 3 v]
        have hv_coe : frobeniusCounterexampleRep.asModuleEquiv v = ![1, 0, 0] := by simp [v]
        rw [hv_coe]
        decide
      · rw [hpow_smul 9 v]
        have hv_coe : frobeniusCounterexampleRep.asModuleEquiv v = ![1, 0, 0] := by simp [v]
        rw [hv_coe]
        decide
    have hv_mem : v ∈ W := by
      change v ∈ W.restrictScalars (ZMod 3)
      rw [hW]
      exact Submodule.subset_span ⟨0, rfl⟩
    have hγ3v_mem : (γ ^ 3) v ∈ W := by
      change (γ ^ 3) v ∈ W.restrictScalars (ZMod 3)
      rw [hW]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hγv_eq : γ v = (γ ^ 3) v - v := by
      apply frobeniusCounterexampleRep.asModuleEquiv.injective
      rw [map_sub]
      conv_lhs => rw [← pow_one γ]
      rw [hpow_smul 1 v, hpow_smul 3 v]
      have hv_coe : frobeniusCounterexampleRep.asModuleEquiv v = ![1, 0, 0] := by simp [v]
      rw [hv_coe]
      decide
    have hγv_mem : γ v ∈ W := hγv_eq ▸ W.sub_mem hγ3v_mem hv_mem
    have hγ2v_mem : (γ ^ 2) v ∈ W := by
      have hstep : (γ ^ 2) v = MonoidAlgebra.single x (1 : ZMod 3) • γ v := by
        rw [pow_two, mul_apply_eq_comp, groupActionEquiv_apply]
      rw [hstep]
      exact W.smul_mem _ hγv_mem
    have hγ2v_mem_S : (γ ^ 2) v ∈ S := by
      change (γ ^ 2) v ∈ Submodule.span (ZMod 3) (Set.range ![v, (γ ^ 3) v, (γ ^ 9) v])
      rw [← hW]
      exact hγ2v_mem
    have hcoord := hle_ker hγ2v_mem_S
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_proj,
      Function.eval, hpow_smul] at hcoord
    have hv_coe : frobeniusCounterexampleRep.asModuleEquiv v = ![1, 0, 0] := by simp [v]
    rw [hv_coe] at hcoord
    exact absurd hcoord (by decide)
  refine ⟨by decide, by decide, by decide, hQ_exp, hmod, hM_simple, hM_iso, hntriv_v,
    hrel, hdep, hnot_inv, hli_any v hv_ne, hspan_any v hv_ne⟩

end ErrataCounterexamples

section Remark2Construction

open SemidirectProduct

/-- **Remark 2 (general sufficiency)**: if `W` is any `((ZMod p)[Q])`-submodule of `θ.asModule`
whose `(ZMod p)`-image `P'` contains a complement `K` of `C_P(Q') = (θ.comp Q'.subtype).invariants`,
then `P' ⋊ Q'` (`semiProdSubgroup (repMulAut θ) (submoduleSubgroup P') Q'`) is a normal subgroup of
`Multiplicative P ⋊[repMulAut θ] Q`. -/
theorem normal_semiProdSubgroup_of_submodule_isCompl_invariants
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (θ : Representation (ZMod p) Q P)
    (Q' : Subgroup Q) (W : Submodule ((ZMod p)[Q]) θ.asModule)
    (K : Submodule (ZMod p) P)
    (hKW : K ≤ (W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)
    (hCK : IsCompl (Representation.invariants (θ.comp Q'.subtype)) K) :
    (semiProdSubgroup (repMulAut θ)
      (submoduleSubgroup ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap))
      Q').Normal := by
  have hcop : Nat.Coprime (Nat.card (Multiplicative P)) (Nat.card Q) :=
    (coprime_card_multiplicative_of_exp hpq P Q hq_exp).1
  have hsolv : Group.IsSolvable (Multiplicative P) ∨ Group.IsSolvable Q := Or.inl inferInstance
  rw [thm_normal_subgroup_of_split_extension_of_solvable hcop hsolv]
  right; right
  let P' := (W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap
  refine ⟨submoduleSubgroup P', Q', rfl, ?_, ?_, inferInstance⟩
  · rw [normal_map_inl_iff]
    refine ⟨inferInstance, fun q n hn ↦ ?_⟩
    rw [mem_submoduleSubgroup] at hn ⊢
    rcases hn with ⟨u, hu, hu_eq⟩
    refine ⟨MonoidAlgebra.single q (1 : ZMod p) • u, W.smul_mem _ hu, ?_⟩
    have hu' : θ.asModuleEquiv u = Multiplicative.toAdd n := hu_eq
    change θ.asModuleEquiv (MonoidAlgebra.single q (1 : ZMod p) • u) =
      Multiplicative.toAdd (repMulAut θ q n)
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one, hu',
      toAdd_repMulAut_apply]
  · rw [centralizerInN_repMulAut_eq_invariants, containsTransversal_iff_sup_eq_top,
      ← submoduleSubgroup_sup, ← submoduleSubgroup_top (R := ZMod p) (P := P),
      submoduleSubgroup_injective.eq_iff]
    exact eq_top_iff.mpr (hCK.sup_eq_top ▸ sup_le le_sup_right (hKW.trans le_sup_left))

/-- **Remark 2 (constructive synthesis)**: given a subgroup `Q' ≤ Q`, an isotypic decomposition
`U : Fin r → Submodule ((ZMod p)[Q]) θ.asModule` (`U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i)`),
a subset `I` of non-trivial simple components from which simple submodules are chosen via
`1`-dimensional `GaloisField p (modOrder p q)`-subspaces `L i` using
`equivIrreducibleSubmodulesOneDimSubspaces`, together with complementary summands `W₀ i ≤ U i` for
`i ∉ I`, if the resulting `((ZMod p)[Q])`-submodule `W` contains a complement `K` of `C_P(Q')`
(as computed by `prop_centralizers_of_subgroup`), then `P' ⋊ Q'` is normal in
`Multiplicative P ⋊[repMulAut θ] Q` via `thm_normal_subgroups_in_variety`. -/
theorem remark_construct_normal_subgroup_of_isotypic
    {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (θ : Representation (ZMod p) Q P)
    (P_mod : Fin r → Type*) [∀ i, AddCommGroup (P_mod i)] [∀ i, Module (ZMod p) (P_mod i)]
    [∀ i, Module ((ZMod p)[Q]) (P_mod i)] [∀ i, IsScalarTower (ZMod p) ((ZMod p)[Q]) (P_mod i)]
    [∀ i, IsSimpleModule ((ZMod p)[Q]) (P_mod i)]
    (hnoniso : ∀ i j, i ≠ j → IsEmpty (P_mod i ≃ₗ[(ZMod p)[Q]] P_mod j))
    (m_mult : Fin r → ℕ) (U : Fin r → Submodule ((ZMod p)[Q]) θ.asModule)
    (hU_sup : ⨆ i, U i = ⊤) (hU_indep : iSupIndep U)
    (eU : ∀ i, U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i))
    (I : Finset (Fin r))
    (hntriv : ∀ i ∈ I, ∃ (x : Q) (m : P_mod i), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m)
    (L : ∀ i : Fin r, i ∈ I →
      Finset { V : Submodule (GaloisField p (modOrder p q))
        (Fin (m_mult i) → GaloisField p (modOrder p q)) //
        Module.finrank (GaloisField p (modOrder p q)) V = 1 })
    (W₀ : ∀ i : Fin r, i ∉ I → Submodule ((ZMod p)[Q]) (U i))
    (Q' : Subgroup Q) (K : Submodule (ZMod p) P) :
    let W : Submodule ((ZMod p)[Q]) θ.asModule :=
      ⨆ i : Fin r, if hi : i ∈ I then
        ⨆ V ∈ L i hi,
          (((equivIrreducibleSubmodulesOneDimSubspaces hpq hq_exp (hntriv i hi)
            (eU i)).symm V).1.map (U i).subtype)
      else (W₀ i hi).map (U i).subtype
    K ≤ (W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap →
    IsCompl (Representation.invariants (θ.comp Q'.subtype)) K →
    (semiProdSubgroup (repMulAut θ)
      (submoduleSubgroup ((W.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap))
      Q').Normal := by
  intro W hKW hCK
  classical
  have _ : Finite θ.asModule := Finite.of_equiv P θ.asModuleEquiv.symm.toEquiv
  have _ : IsSemisimpleModule ((ZMod p)[Q]) θ.asModule :=
    isSemisimpleModule_monoidAlgebra_of_exp hpq hq_exp θ.asModule
  have hU_iso : ∀ i, Nonempty (U i ≃ₗ[(ZMod p)[Q]] (Fin (m_mult i) → P_mod i)) := fun i ↦ ⟨eU i⟩
  have hU_isotypic : ∀ i, IsIsotypicOfType ((ZMod p)[Q]) (U i) (P_mod i) := fun i ↦
    isIsotypicOfType_iff_exists_linearEquiv_pi.mpr ⟨m_mult i, hU_iso i⟩
  let M : Fin r → Submodule ((ZMod p)[Q]) θ.asModule := fun i ↦
    if hi : i ∈ I then
      ⨆ V ∈ L i hi,
        (((equivIrreducibleSubmodulesOneDimSubspaces hpq hq_exp (hntriv i hi)
          (eU i)).symm V).1.map (U i).subtype)
    else (W₀ i hi).map (U i).subtype
  have hM_spec : ∀ i ∈ Finset.univ,
      M i ≤ U i ∧ IsIsotypicOfType ((ZMod p)[Q]) (M i) (P_mod i) := by
    intro i _
    have hle : M i ≤ U i := by
      dsimp only [M]
      split_ifs with hi
      · exact iSup₂_le fun V _ ↦ Submodule.map_subtype_le _ _
      · exact Submodule.map_subtype_le _ _
    exact ⟨hle, (hU_isotypic i).of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)⟩
  rw [thm_normal_subgroups_in_variety hpq hq_exp θ P_mod hnoniso m_mult U hU_sup hU_indep hU_iso]
  right; right
  refine ⟨W, Q', K, Finset.univ, M, rfl, hKW, hCK, hM_spec, ?_⟩
  simp only [W, M, Finset.mem_univ, iSup_true]

end Remark2Construction

end Papers.arxiv_2606_08591
