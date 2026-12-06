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

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Papers.arxiv_2606_08591.Defs

import Mathlib.FieldTheory.Finiteness

/-!
# Short's Irreducible Dimension Theorem and Elementary-Abelian Bridges

This module provides the finite-field multiplicative-order API, Maschke semisimplicity, Short's
dimension and cyclic-restriction theorem (`[S1992, Theorem 2.3.2]`) for irreducible
`((ZMod p)[Q])`-modules, and canonical bridges from `Group.IsElementaryAbelianPGroup` to
`(ZMod p)`-linear representations used in Section 4 of Prashun Kumar, *On the normal subgroups of
a split extension* (`arXiv:2606.08591`).

## Main declarations

* `Papers.«arxiv-2606.08591».modOrder`: multiplicative order `ord(p mod q)` of `p` in `ZMod q`.
* `Papers.«arxiv-2606.08591».isSemisimpleModule_monoidAlgebra_of_exp`: Maschke semisimplicity of
  `((ZMod p)[Q])`-modules for distinct primes `p ≠ q` and finite `Q` of exponent `q`.
* `Papers.«arxiv-2606.08591».exists_maximal_ideal_quotient_equiv_of_isSimpleModule`: presentation
  of simple `((ZMod p)[Q])`-modules as field quotients `((ZMod p)[Q]) ⧸ I` when `Q` is abelian.
* `Papers.«arxiv-2606.08591».finrank_eq_orderOf_of_isSimpleModule`: Short's dimension and
  cyclic-restriction theorem (`finrank = modOrder p q` and trivial-or-fixed-point-free dichotomy).
* `Papers.«arxiv-2606.08591».repOfElemAbelian`, `Papers.«arxiv-2606.08591».semidirectEquivRep`:
  canonical bridge from an abstract elementary abelian `p`-group action `φ : Q →* MulAut N` to
  `Multiplicative (Additive N) ⋊[repMulAut (repOfElemAbelian hN φ)] Q`.

## Source correspondence

* Section 4 standing setup (`P` elementary abelian `p`-group, `Q` elementary abelian `q`-group) →
  `isPGroup_of_pow_eq_one`, `coprime_card_multiplicative_of_exp`, `repOfElemAbelian`,
  `semidirectEquivRep`
* Short's theorem (`[S1992, Theorem 2.3.2]`, Section 4 lines 326 & 334–337) → `modOrder`,
  `finrank_eq_orderOf_of_isSimpleModule`
-/

public section

namespace Papers.arxiv_2606_08591

open SemidirectProduct Polynomial
open scoped MonoidAlgebra Polynomial

section ModOrderAPI

/-- The multiplicative order `ord(p mod q)` of `p` modulo `q`, defined as `orderOf (p : ZMod q)`. -/
@[nolint defsWithUnderscore]
noncomputable def modOrder (p q : ℕ) : ℕ :=
  orderOf (p : ZMod q)

theorem modOrder_def (p q : ℕ) : modOrder p q = orderOf (p : ZMod q) := by
  rfl

theorem modOrder_eq_orderOf_unitOfCoprime {p q : ℕ} (h : Nat.Coprime p q) :
    modOrder p q = orderOf (ZMod.unitOfCoprime p h) := by
  rw [modOrder_def, ← orderOf_units, ZMod.coe_unitOfCoprime]

/-- For distinct primes `p ≠ q`, `p` and `q` are coprime. -/
theorem coprime_of_prime_ne {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp.out hq.out).mpr hpq

/-- For distinct primes `p ≠ q`, the multiplicative order `modOrder p q` is strictly positive. -/
theorem modOrder_pos {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    0 < modOrder p q := by
  have hcop := coprime_of_prime_ne hpq
  rw [modOrder_eq_orderOf_unitOfCoprime hcop]
  exact orderOf_pos (ZMod.unitOfCoprime p hcop)

/-- Congruence `p ^ modOrder p q ≡ 1 [MOD q]` for `p, q : ℕ`. -/
theorem pow_modOrder_modEq_one (p q : ℕ) :
    p ^ modOrder p q ≡ 1 [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, modOrder_def]
  exact pow_orderOf_eq_one (p : ZMod q)

/-- For a prime `p` and `q : ℕ`, `modOrder p q = 1` if and only if `q ∣ p - 1`. -/
theorem modOrder_eq_one_iff {p q : ℕ} [hp : Fact p.Prime] :
    modOrder p q = 1 ↔ q ∣ p - 1 := by
  rw [modOrder_def, orderOf_eq_one_iff]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  rw [← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h ↦ (Nat.modEq_iff_dvd' hp1).mp h.symm, fun h ↦ ((Nat.modEq_iff_dvd' hp1).mpr h).symm⟩

end ModOrderAPI

section ElemAbelianBridge

/-- Every group `Q` of prime exponent `q` is a `q`-group. -/
theorem isPGroup_of_pow_eq_one {q : ℕ} {Q : Type*} [Group Q] (hq_exp : ∀ x : Q, x ^ q = 1) :
    IsPGroup q Q :=
  fun g ↦ ⟨1, by simpa using hq_exp g⟩

/-- An abelian group `Q` of exponent `q` is an elementary abelian `q`-group in the sense of
`Group.IsElementaryAbelianPGroup`. -/
theorem isElementaryAbelianPGroup_of_exp {q : ℕ} {Q : Type*} [CommGroup Q]
    (hq_exp : ∀ x : Q, x ^ q = 1) : Group.IsElementaryAbelianPGroup q Q :=
  ⟨inferInstance, hq_exp⟩

/-- Canonical `(ZMod p)`-vector-space structure on `Additive N` induced by
`Group.IsElementaryAbelianPGroup p N`. -/
@[instance_reducible, nolint defsWithUnderscore]
def moduleZModOfElemAbelian {p : ℕ} {N : Type*} [Group N]
    (hN : Group.IsElementaryAbelianPGroup p N) :
    (let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN.1.is_comm.comm }
    Module (ZMod p) (Additive N)) :=
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN.1.is_comm.comm }
  AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hN.2, ofMul_one]

/-- Linear representation `Representation (ZMod p) Q (Additive N)` induced by `φ : Q →* MulAut N`
on an elementary abelian `p`-group `hN : Group.IsElementaryAbelianPGroup p N`. -/
@[nolint defsWithUnderscore]
def repOfElemAbelian {p : ℕ} {N Q : Type*} [Group N] [Group Q]
    (hN : Group.IsElementaryAbelianPGroup p N) (φ : Q →* MulAut N) :
    (let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN.1.is_comm.comm }
    let _ : Module (ZMod p) (Additive N) := moduleZModOfElemAbelian hN
    Representation (ZMod p) Q (Additive N)) :=
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN.1.is_comm.comm }
  let _ : Module (ZMod p) (Additive N) := moduleZModOfElemAbelian hN
  { toFun := fun q ↦ (φ q).toMonoidHom.toZModLinearMap p
    map_one' := by ext x; simp
    map_mul' := fun q₁ q₂ ↦ by ext x; simp }

/-- Canonical group isomorphism identifying `N ⋊[φ] Q` with
`Multiplicative (Additive N) ⋊[repMulAut (repOfElemAbelian hN φ)] Q` for any elementary abelian
`p`-group `hN : Group.IsElementaryAbelianPGroup p N`. -/
@[nolint defsWithUnderscore]
def semidirectEquivRep {p : ℕ} {N Q : Type*} [Group N] [Group Q]
    (hN : Group.IsElementaryAbelianPGroup p N) (φ : Q →* MulAut N) :
    (let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN.1.is_comm.comm }
    let _ : Module (ZMod p) (Additive N) := moduleZModOfElemAbelian hN
    (N ⋊[φ] Q) ≃*
      (Multiplicative (Additive N) ⋊[repMulAut (repOfElemAbelian hN φ)] Q)) :=
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN.1.is_comm.comm }
  let _ : Module (ZMod p) (Additive N) := moduleZModOfElemAbelian hN
  SemidirectProduct.congr
    { toFun := fun n ↦ Multiplicative.ofAdd (Additive.ofMul n)
      invFun := fun x ↦ Additive.toMul (Multiplicative.toAdd x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
    (MulEquiv.refl Q)
    (fun q ↦ MulEquiv.ext fun x ↦ by
      change Multiplicative.ofAdd (Additive.ofMul ((φ q) x)) =
        (repMulAut (repOfElemAbelian hN φ) q) (Multiplicative.ofAdd (Additive.ofMul x))
      rw [repMulAut_apply_ofAdd]
      rfl)

end ElemAbelianBridge

section ShortsDimensionTheorem

/-- For distinct primes `p ≠ q`, a finite `(ZMod p)`-module `P`, and a finite group `Q` of exponent
`q`, the orders `Nat.card (Multiplicative P)` and `Nat.card Q` are coprime, and
`(Nat.card Q : ZMod p)` is nonzero. -/
theorem coprime_card_multiplicative_of_exp {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (P Q : Type*) [AddCommGroup P] [Module (ZMod p) P] [Finite P]
    [Group Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1) :
    Nat.Coprime (Nat.card (Multiplicative P)) (Nat.card Q) ∧ (Nat.card Q : ZMod p) ≠ 0 := by
  obtain ⟨β, hQ_card⟩ := (IsPGroup.iff_card (G := Q) (p := q)).mp (isPGroup_of_pow_eq_one hq_exp)
  have hP_card : Nat.card (Multiplicative P) = p ^ Module.finrank (ZMod p) P := by
    rw [Nat.card_congr Multiplicative.toAdd, Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  have hcop_pq := coprime_of_prime_ne hpq
  refine ⟨?_, ?_⟩
  · rw [hP_card, hQ_card]
    exact hcop_pq.pow _ _
  · rw [hQ_card, Nat.cast_pow]
    have hp_ndvd : ¬ p ∣ q := fun hdvd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hq.out).mp hdvd)
    exact pow_ne_zero β ((ZMod.natCast_eq_zero_iff q p).not.mpr hp_ndvd)

/-- Maschke semisimplicity: for distinct primes `p ≠ q` and a finite group `Q` of exponent `q`,
every `((ZMod p)[Q])`-module is semisimple. -/
theorem isSemisimpleModule_monoidAlgebra_of_exp {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {Q : Type*} [Group Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    (M : Type*) [AddCommGroup M] [Module ((ZMod p)[Q]) M] :
    IsSemisimpleModule ((ZMod p)[Q]) M := by
  have _ : NeZero (Nat.card Q : ZMod p) :=
    ⟨(coprime_card_multiplicative_of_exp hpq (ZMod p) Q hq_exp).2⟩
  infer_instance

/-- Every simple `((ZMod p)[Q])`-module over a commutative group `Q` is `((ZMod p)[Q])`-linearly
isomorphic to the quotient of `(ZMod p)[Q]` by a maximal ideal. -/
theorem exists_maximal_ideal_quotient_equiv_of_isSimpleModule {p : ℕ} [Fact p.Prime]
    {Q : Type*} [CommGroup Q]
    {M : Type*} [AddCommGroup M] [Module ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M] :
    ∃ I : Ideal ((ZMod p)[Q]),
      I.IsMaximal ∧ Nonempty ((((ZMod p)[Q]) ⧸ I) ≃ₗ[(ZMod p)[Q]] M) := by
  have _ : Nontrivial M := IsSimpleModule.nontrivial ((ZMod p)[Q]) M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let f : (ZMod p)[Q] →ₗ[(ZMod p)[Q]] M := LinearMap.toSpanSingleton ((ZMod p)[Q]) M m₀
  exact ⟨LinearMap.ker f, IsSimpleModule.ker_toSpanSingleton_isMaximal ((ZMod p)[Q]) hm₀,
    ⟨f.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective ((ZMod p)[Q]) hm₀)⟩⟩

private noncomputable def quotientUnitHom {R Q : Type*} [CommRing R] [CommGroup Q]
    (I : Ideal R[Q]) : Q →* (R[Q] ⧸ I)ˣ where
  toFun g :=
    { val := Ideal.Quotient.mk I (MonoidAlgebra.single g 1)
      inv := Ideal.Quotient.mk I (MonoidAlgebra.single g⁻¹ 1)
      val_inv := by rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]; rfl
      inv_val := by rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul]; rfl }
  map_one' := by ext; rfl
  map_mul' x y := by
    ext
    change Ideal.Quotient.mk I (MonoidAlgebra.single (x * y) 1) =
      Ideal.Quotient.mk I (MonoidAlgebra.single x 1) *
        Ideal.Quotient.mk I (MonoidAlgebra.single y 1)
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]

/-- Short's dimension and cyclic-restriction theorem for a non-trivial irreducible
`((ZMod p)[Q])`-module `M` when `p ≠ q` are distinct primes and `Q` is a finite elementary abelian
`q`-group: `M` has `(ZMod p)`-dimension `modOrder p q`, and for each `x ∈ Q` either `x` acts
trivially on all of `M` or `M` restricts to a simple `((ZMod p)[Subgroup.zpowers x])`-module with
zero nonzero fixed points. -/
theorem finrank_eq_orderOf_of_isSimpleModule
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {Q : Type*} [CommGroup Q] [Finite Q] (hq_exp : ∀ x : Q, x ^ q = 1)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Module ((ZMod p)[Q]) M]
    [IsScalarTower (ZMod p) ((ZMod p)[Q]) M] [IsSimpleModule ((ZMod p)[Q]) M]
    (hntriv : ∃ (x : Q) (m : M), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m) :
    Module.finrank (ZMod p) M = modOrder p q ∧
    ∀ x : Q,
      (∀ m : M, MonoidAlgebra.single x (1 : ZMod p) • m = m) ∨
      (IsSimpleModule ((ZMod p)[Subgroup.zpowers x])
        (Representation.asModule ((Representation.ofModule' (k := ZMod p) (G := Q) M).comp
          (Subgroup.zpowers x).subtype)) ∧
        ∀ m : M, MonoidAlgebra.single x (1 : ZMod p) • m = m → m = 0) := by
  classical
  obtain ⟨I, hI_max, ⟨eM⟩⟩ :=
    exists_maximal_ideal_quotient_equiv_of_isSimpleModule (p := p) (Q := Q) (M := M)
  let F := ((ZMod p)[Q]) ⧸ I
  let _ : Field F := Ideal.Quotient.field I
  let _ : Finite (Q →₀ ZMod p) := Finite.of_equiv (Q → ZMod p) Finsupp.equivFunOnFinite.symm
  let _ : Finite ((ZMod p)[Q]) := Finite.of_equiv (Q →₀ ZMod p)
    (MonoidAlgebra.coeffAddEquiv : ((ZMod p)[Q]) ≃+ (Q →₀ ZMod p)).symm.toEquiv
  let _ : Finite F := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let _ : Fintype F := Fintype.ofFinite F
  let eM_zp : F ≃ₗ[ZMod p] M := eM.restrictScalars (ZMod p)
  let ψ : Q →* Fˣ := quotientUnitHom I
  have hsmul_F : ∀ (g : Q) (z : F),
      eM ((ψ g : F) * z) = MonoidAlgebra.single g (1 : ZMod p) • eM z := by
    intro g z
    rw [← eM.map_smul]
    rfl
  have hψ_pow_q : ∀ g : Q, ψ g ^ q = 1 := fun g ↦ by
    rw [← map_pow, hq_exp g, map_one]
  have hx_gen : ∀ x : Q, ψ x ≠ 1 →
      orderOf (ψ x) = q ∧ (∀ y : Q, ψ y ∈ Subgroup.zpowers (ψ x)) := by
    intro x hx_ne
    have hord : orderOf (ψ x) = q := by
      rcases hq.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (hψ_pow_q x)) with h1 | hq'
      · exact False.elim (hx_ne (orderOf_eq_one_iff.mp h1))
      · exact hq'
    refine ⟨hord, fun y ↦ ?_⟩
    let S_roots : Finset F := ((X ^ q - 1 : F[X]).roots).toFinset
    have hX_ne : (X ^ q - 1 : F[X]) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hq.out.pos (1 : F)
    have hcard_roots : S_roots.card ≤ q := by
      calc
        S_roots.card ≤ (X ^ q - 1 : F[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ (X ^ q - 1 : F[X]).natDegree := Polynomial.card_roots' _
        _ = q := by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    let Z_fin : Finset F := (Finset.univ : Finset (Subgroup.zpowers (ψ x))).map
      ⟨fun u ↦ ((u.1 : Fˣ) : F), fun a b hab ↦ Subtype.ext (Units.ext hab)⟩
    have hZ_sub : Z_fin ⊆ S_roots := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨⟨u, hu⟩, -, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hX_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hpow : (((ψ x ^ k : Fˣ) : F) ^ q) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast, hψ_pow_q x, one_zpow, Units.val_one]
      change ((ψ x ^ k : Fˣ) : F) ^ q - 1 = 0
      rw [hpow, sub_self]
    have hZ_card : Z_fin.card = q := by
      rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_zpowers, hord]
    have hZ_eq : Z_fin = S_roots :=
      Finset.eq_of_subset_of_card_le hZ_sub (hZ_card ▸ hcard_roots)
    have hy_mem : ((ψ y : Fˣ) : F) ∈ S_roots := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hX_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have hpow : ((ψ y : F) ^ q) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hψ_pow_q y, Units.val_one]
      rw [hpow, sub_self]
    rw [← hZ_eq] at hy_mem
    rcases Finset.mem_map.mp hy_mem with ⟨⟨u, hu⟩, -, hu_eq⟩
    have hyu : ψ y = u := Units.ext hu_eq.symm
    exact hyu ▸ hu
  have hdichot : ∀ x : Q,
      (∀ m : M, MonoidAlgebra.single x (1 : ZMod p) • m = m) ∨
      (IsSimpleModule ((ZMod p)[Subgroup.zpowers x])
        (Representation.asModule ((Representation.ofModule' (k := ZMod p) (G := Q) M).comp
          (Subgroup.zpowers x).subtype)) ∧
        ∀ m : M, MonoidAlgebra.single x (1 : ZMod p) • m = m → m = 0) := by
    intro x
    by_cases hx1 : ψ x = 1
    · left
      intro m
      obtain ⟨z, rfl⟩ := eM.surjective m
      rw [← hsmul_F, hx1, Units.val_one, one_mul]
    · right
      obtain ⟨_, hgen⟩ := hx_gen x hx1
      refine ⟨?_, ?_⟩
      · let ρx : Representation (ZMod p) (Subgroup.zpowers x) M :=
          (Representation.ofModule' (k := ZMod p) (G := Q) M).comp (Subgroup.zpowers x).subtype
        let φx : (ZMod p)[Subgroup.zpowers x] →ₐ[ZMod p] F :=
          (Ideal.Quotient.mkₐ (ZMod p) I).comp
            (MonoidAlgebra.mapDomainAlgHom (ZMod p) (ZMod p) (Subgroup.zpowers x).subtype)
        have hφx_surj : Function.Surjective φx := by
          intro z
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
          refine MonoidAlgebra.induction_on (motive := fun r ↦ ∃ s, φx s = Ideal.Quotient.mk I r)
            r ?_ ?_ ?_
          · intro y
            obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen y)
            refine ⟨MonoidAlgebra.single ⟨x ^ k, Subgroup.zpow_mem_zpowers x k⟩ 1, ?_⟩
            have hval : Ideal.Quotient.mk I (MonoidAlgebra.single (x ^ k) 1) =
                Ideal.Quotient.mk I (MonoidAlgebra.single y 1) := by
              change (ψ (x ^ k) : F) = (ψ y : F)
              rw [map_zpow, hk]
            simpa [φx, MonoidAlgebra.of_apply] using hval
          · rintro r₁ r₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
            exact ⟨s₁ + s₂, by rw [map_add, map_add, hs₁, hs₂]⟩
          · rintro c r₁ ⟨s₁, hs₁⟩
            refine ⟨c • s₁, ?_⟩
            rw [map_smul, hs₁]
            rfl
        have _ : RingHomSurjective φx.toRingHom := ⟨hφx_surj⟩
        let l : ρx.asModule →ₛₗ[φx.toRingHom] F :=
          { toFun := fun v ↦ eM.symm (ρx.asModuleEquiv v)
            map_add' := fun u v ↦ by simp
            map_smul' := fun r v ↦ by
              refine MonoidAlgebra.induction_on
                (motive := fun r ↦ eM.symm (ρx.asModuleEquiv (r • v)) =
                  φx r * eM.symm (ρx.asModuleEquiv v)) r ?_ ?_ ?_
              · intro g
                rw [MonoidAlgebra.of_apply, Representation.asModuleEquiv_map_smul,
                  Representation.asAlgebraHom_single_one]
                have hg_val : (ρx g) (ρx.asModuleEquiv v) =
                    MonoidAlgebra.single (g : Q) (1 : ZMod p) • ρx.asModuleEquiv v := rfl
                rw [hg_val]
                obtain ⟨z, hz⟩ := eM.surjective (ρx.asModuleEquiv v)
                have hφ_g : φx (MonoidAlgebra.single g (1 : ZMod p)) = (ψ (g : Q) : F) := by
                  simp [φx, ψ, quotientUnitHom]
                rw [hφ_g, ← hz, ← hsmul_F, eM.symm_apply_apply, eM.symm_apply_apply]
              · intro r₁ r₂ h₁ h₂
                rw [add_smul, map_add, map_add, map_add, add_mul, h₁, h₂]
              · intro c r₁ h₁
                change eM_zp.symm (ρx.asModuleEquiv ((c • r₁) • v)) =
                  φx (c • r₁) * eM_zp.symm (ρx.asModuleEquiv v)
                rw [smul_assoc, ρx.asModuleEquiv.map_smul, eM_zp.symm.map_smul, map_smul φx c r₁,
                  smul_mul_assoc]
                exact congrArg (c • ·) h₁ }
        have hl_bij : Function.Bijective l :=
          eM.symm.bijective.comp ρx.asModuleEquiv.bijective
        exact (LinearMap.isSimpleModule_iff_of_bijective l hl_bij).mpr inferInstance
      · intro m hm
        obtain ⟨z, rfl⟩ := eM.surjective m
        rw [← hsmul_F] at hm
        have hmul : ((ψ x : F) - 1) * z = 0 := by
          rw [sub_mul, one_mul, sub_eq_zero]
          exact eM.injective hm
        rcases mul_eq_zero.mp hmul with hsub | rfl
        · exact False.elim (hx1 (Units.ext (sub_eq_zero.mp hsub)))
        · exact map_zero eM
  refine ⟨?_, hdichot⟩
  obtain ⟨x₀, m₁, hm₁⟩ := hntriv
  have hx₀_ne : ψ x₀ ≠ 1 := by
    intro h1
    apply hm₁
    obtain ⟨z, rfl⟩ := eM.surjective m₁
    rw [← hsmul_F, h1, Units.val_one, one_mul]
  obtain ⟨hord_x₀, hgen_x₀⟩ := hx_gen x₀ hx₀_ne
  let dim := Module.finrank (ZMod p) F
  have hdim_eq : Module.finrank (ZMod p) M = dim := eM_zp.symm.finrank_eq
  rw [hdim_eq]
  have hcard_F : Nat.card F = p ^ dim := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hdim_pos : 0 < dim := by
    by_contra h0
    have h0' : dim = 0 := Nat.eq_zero_of_not_pos h0
    have hc1 : Nat.card F = 1 := by rw [hcard_F, h0', pow_zero]
    exact absurd hc1 (Finite.one_lt_card (α := F)).ne'
  have hq_dvd_units : q ∣ p ^ dim - 1 := by
    have hdvd : orderOf (ψ x₀) ∣ Nat.card Fˣ := orderOf_dvd_natCard (ψ x₀)
    rwa [hord_x₀, Nat.card_units, hcard_F] at hdvd
  have hp_pow_ge : 1 ≤ p ^ dim := Nat.one_le_pow dim p hp.out.pos
  have hd_dvd_dim : modOrder p q ∣ dim := by
    rw [modOrder_def, orderOf_dvd_iff_pow_eq_one]
    have hmod : p ^ dim ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hp_pow_ge).mpr hq_dvd_units).symm
    simpa using ((ZMod.natCast_eq_natCast_iff (p ^ dim) 1 q).mpr hmod)
  let d := modOrder p q
  have hd_pos : 0 < d := modOrder_pos hpq
  have hp_d_gt1 : 1 < p ^ d := Nat.one_lt_pow hd_pos.ne' hp.out.one_lt
  have hq_dvd_pd : q ∣ p ^ d - 1 :=
    (Nat.modEq_iff_dvd' hp_d_gt1.le).mp (pow_modOrder_modEq_one p q).symm
  have hζ_fix : ((ψ x₀ : Fˣ) : F) ^ (p ^ d) = ((ψ x₀ : Fˣ) : F) := by
    obtain ⟨t, ht⟩ := hq_dvd_pd
    have hexp : p ^ d = q * t + 1 := by omega
    rw [hexp, pow_add, pow_one, pow_mul]
    have hq1 : ((ψ x₀ : Fˣ) : F) ^ q = 1 := by
      rw [← Units.val_pow_eq_pow_val, hψ_pow_q x₀, Units.val_one]
    rw [hq1, one_pow, one_mul]
  have hζ_unit_fix : ψ x₀ ^ (p ^ d) = ψ x₀ := by
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hζ_fix
  let S_fix : Subring F :=
    { carrier := { z : F | z ^ (p ^ d) = z }
      mul_mem' := fun {a b} ha hb ↦ by rw [Set.mem_ofPred_eq, mul_pow, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        have _ : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
        have hadd : ∀ k : ℕ, ∀ u v : F, (u + v) ^ (p ^ k) = u ^ (p ^ k) + v ^ (p ^ k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            intro u v
            rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]
        change (a + b) ^ (p ^ d) = a + b
        rw [hadd d a b, ha, hb]
      zero_mem' := by
        change (0 : F) ^ (p ^ d) = 0
        exact zero_pow (by omega)
      neg_mem' := fun {a} ha ↦ by
        have hneg : (-1 : F) ^ (p ^ d) = -1 := by
          rcases hp.out.eq_two_or_odd with rfl | hodd
          · have _ : CharP F 2 :=
              charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
            simp [CharTwo.neg_eq]
          · exact Odd.neg_one_pow (Odd.pow (Nat.odd_iff.mpr hodd))
        change (-a) ^ (p ^ d) = -a
        rw [neg_eq_neg_one_mul, mul_pow, hneg, ha, ← neg_eq_neg_one_mul] }
  have hall_fix : ∀ z : F, z ^ (p ^ d) = z := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine MonoidAlgebra.induction_on (motive := fun r ↦ Ideal.Quotient.mk I r ^ p ^ d =
      Ideal.Quotient.mk I r) r ?_ ?_ ?_
    · intro y
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen_x₀ y)
      have hy_eq : Ideal.Quotient.mk I (MonoidAlgebra.of (ZMod p) Q y) = ((ψ y : Fˣ) : F) := rfl
      rw [hy_eq, ← hk, ← Units.val_pow_eq_pow_val]
      congr 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ_unit_fix]
    · intro r₁ r₂ h₁ h₂
      rw [map_add]
      exact S_fix.add_mem h₁ h₂
    · intro c r₁ h₁
      have hc_fix : (algebraMap (ZMod p) F c) ^ (p ^ d) = algebraMap (ZMod p) F c := by
        rw [← map_pow]
        congr 1
        have hiter : ∀ k : ℕ, c ^ (p ^ k) = c := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        exact hiter d
      rw [Algebra.smul_def, map_mul]
      exact S_fix.mul_mem hc_fix h₁
  have hpoly_ne : (X ^ (p ^ d) - X : F[X]) ≠ 0 := by
    intro h0
    have h1 : (X ^ (p ^ d) : F[X]) = X := sub_eq_zero.mp h0
    have hdeg := congr_arg Polynomial.natDegree h1
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    exact hp_d_gt1.ne' hdeg
  let S_all : Finset F := ((X ^ (p ^ d) - X : F[X]).roots).toFinset
  have huniv_sub : (Finset.univ : Finset F) ⊆ S_all := by
    intro z _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hall_fix z, sub_self]
  have hcard_le : Fintype.card F ≤ p ^ d := by
    calc
      Fintype.card F = (Finset.univ : Finset F).card := rfl
      _ ≤ S_all.card := Finset.card_le_card huniv_sub
      _ ≤ (X ^ (p ^ d) - X : F[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ (p ^ d) - X : F[X]).natDegree := Polynomial.card_roots' _
      _ ≤ p ^ d := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · rw [Polynomial.natDegree_X]; exact hp_d_gt1.le
  rw [← Nat.card_eq_fintype_card, hcard_F] at hcard_le
  have hdim_le : dim ≤ d := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard_le
  exact Nat.le_antisymm hdim_le (Nat.le_of_dvd hdim_pos hd_dvd_dim)

end ShortsDimensionTheorem

end Papers.arxiv_2606_08591
