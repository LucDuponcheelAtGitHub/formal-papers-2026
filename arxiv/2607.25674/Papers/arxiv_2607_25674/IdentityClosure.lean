module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_25674.InducedOperations
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.List.TFAE
import Mathlib.Order.Interval.Finset.Nat

/-!
# Spectrality of Induced Operations: The Identity Closure Operator

This module formalizes Section 4.2 (Subsection *The identity closure operator*,
`main.tex:427-491`) of Damian Siejwa, *Closure operators on semilattice-ordered semigroups and
spectrality of induced operations* (`arXiv:2607.25674v2`):

1. Finite decomposition property and spectrality (`decompSet`, `HasFiniteDecomposition`,
   `spectrality_is_equivalent_to_finite_decomposition_property`): for `X = P(S)` (`cl = id`),
   `⋆ : X × X → X` is spectral if and only if `S` has the finite decomposition property.
2. Nonzero ideals of a Dedekind domain (`NonzeroIdeal`, `decompSet_top_nonzeroIdeal`,
   `hasFiniteDecomposition_nonzeroIdeal`, `card_decompSet_nonzeroIdeal`,
   `isSpectralMap_inducedMap_nonzeroIdeal`): nonzero ideals of a Dedekind domain `R` under ideal
   multiplication and ideal addition form a commutative semilattice-ordered semigroup satisfying
   the finite decomposition property, hence `⋆` on `P(S)` is spectral.
3. Noncommutative modal (`NatModal`, `natModal_idempotent`, `natModal_medial`,
   `natModal_not_comm_of_nontrivial`, `card_decompSet_natModal`,
   `isSpectralMap_inducedMap_natModal_iff_finite`): `ℕ × L` with `(n, x) * (m, y) = (max(n, m), x)`
   and `(n, x) ⊔ (m, y) = (min(n, m), x ⊔ y)`, whose induced multiplication on `P(S)` is spectral
   if and only if `L` is finite.
4. Factor sets and translations (`leftFac`, `rightFac`,
   `isSpectralMap_translation_id_iff_finite_fac`, `isSpectralMap_inducedMap_id_tfae`,
   `isSpectralMap_id_iff_rightTrans_univ_of_comm`,
   `isSpectralMap_id_iff_rightTrans_univ_of_isLeftCancelMul`,
   `isSpectralMap_id_iff_leftTrans_univ_of_isRightCancelMul`).

## Main declarations

- `Papers.«arxiv-2607.25674».decompSet`, `Papers.«arxiv-2607.25674».HasFiniteDecomposition`
- `Papers.«arxiv-2607.25674».spectrality_is_equivalent_to_finite_decomposition_property`
- `Papers.«arxiv-2607.25674».NonzeroIdeal`,
  `Papers.«arxiv-2607.25674».hasFiniteDecomposition_nonzeroIdeal`,
  `Papers.«arxiv-2607.25674».card_decompSet_nonzeroIdeal`,
  `Papers.«arxiv-2607.25674».isSpectralMap_inducedMap_nonzeroIdeal`
- `Papers.«arxiv-2607.25674».NatModal`, `Papers.«arxiv-2607.25674».card_decompSet_natModal`,
  `Papers.«arxiv-2607.25674».isSpectralMap_inducedMap_natModal_iff_finite`
- `Papers.«arxiv-2607.25674».leftFac`, `Papers.«arxiv-2607.25674».rightFac`
- `Papers.«arxiv-2607.25674».isSpectralMap_translation_id_iff_finite_fac`
- `Papers.«arxiv-2607.25674».isSpectralMap_inducedMap_id_tfae`
- `Papers.«arxiv-2607.25674».isSpectralMap_id_iff_rightTrans_univ_of_comm`
- `Papers.«arxiv-2607.25674».isSpectralMap_id_iff_rightTrans_univ_of_isLeftCancelMul`
- `Papers.«arxiv-2607.25674».isSpectralMap_id_iff_leftTrans_univ_of_isRightCancelMul`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 4.2
  (`main.tex:427-491`):
  - Definition 4.16 (`main.tex:429-431`): `decompSet`, `HasFiniteDecomposition`.
  - Theorem 4.17 (`\label{spectrality_is_equivalent_to_finite_decomposition_property}`,
    `main.tex:433-445`): `spectrality_is_equivalent_to_finite_decomposition_property`.
  - Example 4.18 (`main.tex:447-453`): `NonzeroIdeal`, `decompSet_top_nonzeroIdeal`,
    `hasFiniteDecomposition_nonzeroIdeal`, `card_decompSet_nonzeroIdeal`,
    `isSpectralMap_inducedMap_nonzeroIdeal`.
  - Example 4.19 (`main.tex:454-458`): `NatModal`, `natModal_idempotent`, `natModal_medial`,
    `natModal_not_comm_of_nontrivial`, `decompSet_natModal`, `card_decompSet_natModal`,
    `isSpectralMap_inducedMap_natModal_iff_finite`.
  - Proposition 4.20 (`main.tex:459-467`,
    `\label{spectrality_of_translations_are_equivalent_to_finitness_of_proper_factorizations_sets}`
    ): `leftFac`, `rightFac`, `isSpectralMap_translation_id_iff_finite_fac`.
  - Corollary 4.21 (`main.tex:468-478`,
    `\label{spectrality_of_star_is_equivalent_to_spectrality_of_all_left_and_right_translations}`):
    `isSpectralMap_inducedMap_id_tfae`.
  - Corollary 4.22 (`main.tex:479-491`): `isSpectralMap_id_iff_rightTrans_univ_of_comm`,
    `isSpectralMap_id_iff_rightTrans_univ_of_isLeftCancelMul`,
    `isSpectralMap_id_iff_leftTrans_univ_of_isRightCancelMul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set Topology TopologicalSpace
open scoped Pointwise

/-! ### Finite decomposition property and characterization of spectrality -/

/-- Decomposition set `Dec(s) = {(a, b) ∈ S × S | a * b = s}`. -/
def decompSet {S : Type*} [Mul S] (s : S) : Set (S × S) :=
  {p : S × S | p.1 * p.2 = s}

@[simp]
theorem mem_decompSet_iff {S : Type*} [Mul S] {s : S} {p : S × S} :
    p ∈ decompSet s ↔ p.1 * p.2 = s := by
  rfl

/-- A magma `S` has the *finite decomposition property* if `decompSet s` is finite for every
`s ∈ S`. -/
def HasFiniteDecomposition (S : Type*) [Mul S] : Prop :=
  ∀ s : S, (decompSet s).Finite

@[simp]
theorem hasFiniteDecomposition_iff (S : Type*) [Mul S] :
    HasFiniteDecomposition S ↔ ∀ s : S, (decompSet s).Finite := by
  rfl

/-- Top closed set `S ∈ P(S)` in `ClosedSpace (ClosureOperator.id (Set S))`. -/
def univClosed (S : Type*) : ClosedSpace (ClosureOperator.id (Set S)) :=
  ⟨⟨Set.univ⟩, trivial⟩

@[simp]
theorem carrier_univClosed (S : Type*) : (univClosed S).carrier = Set.univ := by
  rfl

/-- Singleton closed set `{a} ∈ P(S)` in `ClosedSpace (ClosureOperator.id (Set S))`. -/
def singletonClosed {S : Type*} (a : S) :
    ClosedSpace (ClosureOperator.id (Set S)) :=
  ⟨⟨{a}⟩, trivial⟩

@[simp]
theorem carrier_singletonClosed {S : Type*} (a : S) : (singletonClosed a).carrier = {a} := by
  rfl

/-- Empty closed set `∅ ∈ P(S)` in `ClosedSpace (ClosureOperator.id (Set S))`. -/
def emptyClosed (S : Type*) : ClosedSpace (ClosureOperator.id (Set S)) :=
  ⟨⟨∅⟩, trivial⟩

@[simp]
theorem carrier_emptyClosed (S : Type*) : (emptyClosed S).carrier = ∅ := by
  rfl

/-- For `X = P(S)` (`cl = id`), the induced map `⋆ : X × X → X` is spectral if and only if `S` has
the finite decomposition property. -/
theorem spectrality_is_equivalent_to_finite_decomposition_property (S : Type*) [Mul S] :
    IsSpectralMap (inducedMap (ClosureOperator.id (Set S))) ↔
      HasFiniteDecomposition S := by
  classical
  let cId : ClosureOperator (Set S) := ClosureOperator.id (Set S)
  have hc : IsAlgebraicClosure cId := isAlgebraicClosure_id S
  rw [criterion_for_joint_spectrality hc]
  constructor
  · intro hcrit s
    obtain ⟨P, hP⟩ := hcrit ({s} : Finset S)
    let target : Set (Finset S × Finset S) := (P : Set (Finset S × Finset S))
    have hfin : target.Finite := P.finite_toSet
    have hsub : (fun q : S × S ↦ (({q.1} : Finset S), ({q.2} : Finset S))) '' decompSet s ⊆
        target := by
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      change a * b = s at hab
      have hs_in : (({s} : Finset S) : Set S) ⊆
          (inducedOp cId (singletonClosed a) (singletonClosed b)).carrier := by
        rw [Finset.coe_singleton, Set.singleton_subset_iff]
        exact Set.mem_mul.2 ⟨a, Set.mem_singleton a, b, Set.mem_singleton b, hab⟩
      obtain ⟨p, hpP, hp1, hp2⟩ := (hP (singletonClosed a) (singletonClosed b)).1 hs_in
      have hp1_ne : p.1.Nonempty := by
        by_contra hne
        have he : (p.1 : Set S) = ∅ := by simpa using Finset.not_nonempty_iff_eq_empty.1 hne
        have hfalse := (hP (emptyClosed S) (singletonClosed b)).2
          ⟨p, hpP, by simp [he], hp2⟩
        have hsmem := hfalse (Finset.mem_coe.2 (Finset.mem_singleton_self s))
        simp [cId] at hsmem
      have hp2_ne : p.2.Nonempty := by
        by_contra hne
        have he : (p.2 : Set S) = ∅ := by simpa using Finset.not_nonempty_iff_eq_empty.1 hne
        have hfalse := (hP (singletonClosed a) (emptyClosed S)).2
          ⟨p, hpP, hp1, by simp [he]⟩
        have hsmem := hfalse (Finset.mem_coe.2 (Finset.mem_singleton_self s))
        simp [cId] at hsmem
      obtain ⟨y, hy⟩ := hp1_ne
      have hya : y = a := Set.mem_singleton_iff.1 (hp1 hy)
      have hp1_eq : p.1 = {a} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ Set.mem_singleton_iff.1 (hp1 hx), fun hx ↦ hx ▸ hya ▸ hy⟩
      obtain ⟨z, hz⟩ := hp2_ne
      have hzb : z = b := Set.mem_singleton_iff.1 (hp2 hz)
      have hp2_eq : p.2 = {b} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ Set.mem_singleton_iff.1 (hp2 hx), fun hx ↦ hx ▸ hzb ▸ hz⟩
      have hpeq : (({a} : Finset S), ({b} : Finset S)) = p := Prod.ext hp1_eq.symm hp2_eq.symm
      change (({a} : Finset S), ({b} : Finset S)) ∈ target
      rwa [hpeq]
    refine Set.Finite.of_finite_image (hfin.subset hsub) ?_
    intro q₁ _ q₂ _ heq
    exact Prod.ext (Finset.singleton_injective (congr_arg Prod.fst heq))
      (Finset.singleton_injective (congr_arg Prod.snd heq))
  · intro hdec F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨{(∅, ∅)}, fun A B ↦ ?_⟩
      simp
    | insert s G _ ih =>
      obtain ⟨PG, hPG⟩ := ih
      let Ds : Finset (S × S) := (hdec s).toFinset
      refine ⟨(Ds ×ˢ PG).image fun qr ↦ ({qr.1.1} ∪ qr.2.1, {qr.1.2} ∪ qr.2.2), fun A B ↦ ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff, hPG A B]
      constructor
      · rintro ⟨hsAB, r, hrPG, hr1, hr2⟩
        obtain ⟨a, haA, b, hbB, hab⟩ := Set.mem_mul.1 hsAB
        have habD : (a, b) ∈ Ds := (hdec s).mem_toFinset.2 hab
        refine ⟨({a} ∪ r.1, {b} ∪ r.2),
          Finset.mem_image.2 ⟨((a, b), r), Finset.mem_product.2 ⟨habD, hrPG⟩, rfl⟩, ?_, ?_⟩
        · rw [Finset.coe_union, Finset.coe_singleton]
          exact Set.insert_subset_iff.2 ⟨haA, hr1⟩
        · rw [Finset.coe_union, Finset.coe_singleton]
          exact Set.insert_subset_iff.2 ⟨hbB, hr2⟩
      · rintro ⟨p, hp, hp1, hp2⟩
        obtain ⟨⟨⟨a, b⟩, r⟩, hmem, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨habD, hrPG⟩ := Finset.mem_product.1 hmem
        have hab : a * b = s := (hdec s).mem_toFinset.1 habD
        simp only [Finset.coe_union, Finset.coe_singleton, Set.union_subset_iff,
          Set.singleton_subset_iff] at hp1 hp2
        exact ⟨Set.mem_mul.2 ⟨a, hp1.1, b, hp2.1, hab⟩, r, hrPG, hp1.2, hp2.2⟩

/-! ### Nonzero ideals of a Dedekind domain -/

/-- Nonzero ideals of a Dedekind domain `R`, equipped with ideal multiplication `*` and ideal sum
`⊔`. -/
@[ext]
structure NonzeroIdeal (R : Type*) [CommRing R] [IsDedekindDomain R] where
  /-- Underlying ideal of `R`. -/
  val : Ideal R
  /-- Proof that the ideal is nonzero. -/
  ne_bot : val ≠ ⊥

namespace NonzeroIdeal

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

instance instCommSemigroup : CommSemigroup (NonzeroIdeal R) where
  mul I J := ⟨I.val * J.val, by
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I.val).1 I.ne_bot
    obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J.val).1 J.ne_bot
    exact (Submodule.ne_bot_iff _).2 ⟨a * b, Ideal.mul_mem_mul haI hbJ, mul_ne_zero ha0 hb0⟩⟩
  mul_assoc I J K := NonzeroIdeal.ext (mul_assoc I.val J.val K.val)
  mul_comm I J := NonzeroIdeal.ext (mul_comm I.val J.val)

instance instSemilatticeSup : SemilatticeSup (NonzeroIdeal R) where
  sup I J := ⟨I.val ⊔ J.val, ne_bot_of_le_ne_bot I.ne_bot le_sup_left⟩
  le I J := I.val ≤ J.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := NonzeroIdeal.ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le

/-- Unit ideal `R` as an element of `NonzeroIdeal R`. -/
def topIdeal : NonzeroIdeal R := ⟨⊤, top_ne_bot⟩

instance instIsSemilatticeOrderedSemigroup : IsSemilatticeOrderedSemigroup (NonzeroIdeal R) where
  nonempty := ⟨topIdeal⟩
  mul_sup I J K := NonzeroIdeal.ext (Ideal.mul_sup I.val J.val K.val)
  sup_mul I J K := NonzeroIdeal.ext (by
    change (I.val ⊔ J.val) * K.val = I.val * K.val ⊔ J.val * K.val
    rw [mul_comm, Ideal.mul_sup, mul_comm K.val I.val, mul_comm K.val J.val])

end Dedekind

end NonzeroIdeal

/-- For the unit ideal `R`, `Dec(R) = {(R, R)}`. -/
theorem decompSet_top_nonzeroIdeal (R : Type*) [CommRing R] [IsDedekindDomain R] :
    decompSet (NonzeroIdeal.topIdeal : NonzeroIdeal R) =
      {(NonzeroIdeal.topIdeal, NonzeroIdeal.topIdeal)} := by
  ext ⟨J, K⟩
  simp only [mem_decompSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hJK
    have hval : J.val * K.val = ⊤ := congr_arg NonzeroIdeal.val hJK
    have hJ : J.val = ⊤ := top_unique (hval ▸ Ideal.mul_le_left)
    have hK : K.val = ⊤ := top_unique (hval ▸ Ideal.mul_le_right)
    exact ⟨NonzeroIdeal.ext hJ, NonzeroIdeal.ext hK⟩
  · rintro ⟨rfl, rfl⟩
    exact NonzeroIdeal.ext (Ideal.top_mul ⊤)

/-- The semigroup `NonzeroIdeal R` of nonzero ideals of a Dedekind domain `R` has the finite
decomposition property. -/
theorem hasFiniteDecomposition_nonzeroIdeal (R : Type*) [CommRing R] [IsDedekindDomain R] :
    HasFiniteDecomposition (NonzeroIdeal R) := by
  classical
  intro I
  have hI0 : I.val ≠ 0 := I.ne_bot
  let _ : Fintype {J : Ideal R // J ∣ I.val} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd I.val hI0
  let Dset : Set (Ideal R) := {J : Ideal R | J ∣ I.val}
  have hDfin : Dset.Finite := Set.toFinite Dset
  have hsub : (fun q : NonzeroIdeal R × NonzeroIdeal R ↦ (q.1.val, q.2.val)) '' decompSet I ⊆
      Dset ×ˢ Dset := by
    rintro _ ⟨⟨J, K⟩, hJK, rfl⟩
    have hval : J.val * K.val = I.val := congr_arg NonzeroIdeal.val hJK
    exact ⟨⟨K.val, hval.symm⟩, ⟨J.val, hval.symm.trans (mul_comm J.val K.val)⟩⟩
  refine Set.Finite.of_finite_image ((hDfin.prod hDfin).subset hsub) ?_
  intro q₁ _ q₂ _ heq
  exact Prod.ext (NonzeroIdeal.ext (congr_arg Prod.fst heq))
    (NonzeroIdeal.ext (congr_arg Prod.snd heq))

/-- Exact cardinality formula `|Dec(I)| = ∏_v (val_v(I) + 1)` for any nonzero ideal `I` of a
Dedekind domain `R`. -/
theorem card_decompSet_nonzeroIdeal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : NonzeroIdeal R) :
    Nat.card (decompSet I) =
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R,
        ((Associates.mk v.asIdeal).count (Associates.mk I.val).factors + 1) := by
  classical
  have hI0 : I.val ≠ 0 := I.ne_bot
  let suppSet : Set (IsDedekindDomain.HeightOneSpectrum R) := {v | v.asIdeal ∣ I.val}
  have hsupp_fin : suppSet.Finite := Ideal.finite_factors hI0
  let S : Finset (IsDedekindDomain.HeightOneSpectrum R) := hsupp_fin.toFinset
  let expI : IsDedekindDomain.HeightOneSpectrum R → ℕ :=
    fun v ↦ (Associates.mk v.asIdeal).count (Associates.mk I.val).factors
  have hexp_zero : ∀ v, v ∉ S → expI v = 0 := by
    intro v hvS
    have hndvd : ¬ v.asIdeal ∣ I.val := fun hd ↦ hvS (hsupp_fin.mem_toFinset.2 hd)
    by_contra hne
    exact hndvd ((Associates.count_ne_zero_iff_dvd hI0 v.irreducible).1 hne)
  have hI_prod : ∏ v ∈ S, v.asIdeal ^ expI v = I.val := by
    rw [← Ideal.finprod_heightOneSpectrum_factorization hI0]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv ↦ ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hvS
    apply hv
    rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing]
    change v.asIdeal ^ expI v = 1
    rw [hexp_zero v hvS, pow_zero]
  let mkIdeal : ((v : S) → ℕ) → NonzeroIdeal R := fun f ↦
    ⟨∏ v ∈ S.attach, v.1.asIdeal ^ f v, by
      change ∏ v ∈ S.attach, v.1.asIdeal ^ f v ≠ 0
      rw [Finset.prod_ne_zero_iff]
      intro v _
      exact pow_ne_zero _ v.1.ne_bot⟩
  have hprod_mul : ∀ k : (v : S) → Fin (expI v.1 + 1),
      (mkIdeal (fun v ↦ (k v).val) * mkIdeal (fun v ↦ expI v.1 - (k v).val)) = I := by
    intro k
    apply NonzeroIdeal.ext
    change (∏ v ∈ S.attach, v.1.asIdeal ^ (k v).val) *
      (∏ v ∈ S.attach, v.1.asIdeal ^ (expI v.1 - (k v).val)) = I.val
    rw [← Finset.prod_mul_distrib]
    have hpow : ∀ v ∈ S.attach,
        v.1.asIdeal ^ (k v).val * v.1.asIdeal ^ (expI v.1 - (k v).val) =
          v.1.asIdeal ^ expI v.1 := by
      intro v _
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (k v).isLt)]
    rw [Finset.prod_congr rfl hpow, Finset.prod_attach S (fun v ↦ v.asIdeal ^ expI v), hI_prod]
  have hcount_mkIdeal : ∀ (f : (v : S) → ℕ) (w : S),
      (Associates.mk w.1.asIdeal).count
        (Associates.mk (mkIdeal f).val).factors = f w := by
    intro f w
    let g : IsDedekindDomain.HeightOneSpectrum R → Ideal R := fun v ↦
      if hv : v ∈ S then v.asIdeal ^ f ⟨v, hv⟩ else 1
    have hmk_eq : (mkIdeal f).val = ∏ᶠ v, g v := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
      · rw [← Finset.prod_attach S g]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp [g, v.2]
      · intro v hv
        rw [Function.mem_mulSupport] at hv
        by_contra hvS
        exact hv (dite_eq_right_iff.2 fun h ↦ absurd h hvS)
    have hg_supp : Function.HasFiniteMulSupport g := by
      refine hsupp_fin.subset fun v hv ↦ ?_
      rw [Function.mem_mulSupport] at hv
      by_contra hvnd
      have hvS : v ∉ S := fun h ↦ hvnd (hsupp_fin.mem_toFinset.1 h)
      exact hv (dite_eq_right_iff.2 fun h ↦ absurd h hvS)
    have hne0 : (mkIdeal f).val ≠ 0 := (mkIdeal f).ne_bot
    have hdvd_w : w.1.asIdeal ^ f w ∣ (mkIdeal f).val := by
      rw [hmk_eq]
      simpa [g, w.2] using finprod_mem_dvd w.1 hg_supp
    have hnot_dvd_w : ¬ w.1.asIdeal ^ (f w + 1) ∣ (mkIdeal f).val := by
      rw [hmk_eq, ← mul_finprod_cond_ne w.1 hg_supp, pow_add, pow_one,
        finprod_cond_ne _ _ hg_supp]
      have h_ne_zero : g w.1 ≠ 0 := by
        simp only [g, w.2, ↓reduceDIte]
        exact pow_ne_zero _ w.1.ne_bot
      have hgw : g w.1 = w.1.asIdeal ^ f w := by simp [g, w.2]
      rw [hgw]
      intro h_contr
      have hw_prime : Prime w.1.asIdeal := Ideal.prime_of_isPrime w.1.ne_bot w.1.isPrime
      obtain ⟨u, hu, hwu'⟩ :=
        Prime.exists_mem_finset_dvd hw_prime
          ((mul_dvd_mul_iff_left (hgw ▸ h_ne_zero)).mp h_contr)
      by_cases huS : u ∈ S
      · simp only [g, huS, ↓reduceDIte] at hwu'
        have hu_prime : Prime u.asIdeal := Ideal.prime_of_isPrime u.ne_bot u.isPrime
        have hwu := Prime.dvd_of_dvd_pow hw_prime hwu'
        rw [Prime.dvd_prime_iff_associated hw_prime hu_prime, associated_iff_eq] at hwu
        exact (Finset.mem_erase.mp hu).1 (IsDedekindDomain.HeightOneSpectrum.ext hwu.symm)
      · simp only [g, huS, ↓reduceDIte] at hwu'
        exact hw_prime.not_isUnit (isUnit_of_dvd_one hwu')
    have hw_irr : Irreducible (Associates.mk w.1.asIdeal) := w.1.associates_irreducible
    have hmk_ne0 : Associates.mk (mkIdeal f).val ≠ 0 := Associates.mk_ne_zero.mpr hne0
    rw [← Associates.mk_dvd_mk] at hdvd_w hnot_dvd_w
    simp only [Associates.dvd_eq_le] at hdvd_w hnot_dvd_w
    rw [Associates.mk_pow, Associates.prime_pow_dvd_iff_le hmk_ne0 hw_irr] at hdvd_w hnot_dvd_w
    exact Nat.eq_of_le_of_lt_succ hdvd_w (not_le.mp hnot_dvd_w)
  let e : ((v : S) → Fin (expI v.1 + 1)) ≃ decompSet I :=
    { toFun := fun k ↦ ⟨(mkIdeal (fun v ↦ (k v).val),
        mkIdeal (fun v ↦ expI v.1 - (k v).val)), hprod_mul k⟩
      invFun := fun q v ↦
        ⟨(Associates.mk v.1.asIdeal).count (Associates.mk q.1.1.val).factors, by
          have hJK : q.1.1.val * q.1.2.val = I.val := congr_arg NonzeroIdeal.val q.2
          have hc : (Associates.mk v.1.asIdeal).count (Associates.mk I.val).factors =
              (Associates.mk v.1.asIdeal).count (Associates.mk q.1.1.val).factors +
              (Associates.mk v.1.asIdeal).count (Associates.mk q.1.2.val).factors := by
            rw [← hJK, ← Associates.mk_mul_mk,
              Associates.count_mul (Associates.mk_ne_zero.2 q.1.1.ne_bot)
                (Associates.mk_ne_zero.2 q.1.2.ne_bot) v.1.associates_irreducible]
          change _ < (Associates.mk v.1.asIdeal).count (Associates.mk I.val).factors + 1
          omega⟩
      left_inv := fun k ↦ by
        funext v
        exact Fin.ext (hcount_mkIdeal (fun w ↦ (k w).val) v)
      right_inv := fun ⟨⟨J, K⟩, hJK⟩ ↦ by
        apply Subtype.ext
        have hval : J.val * K.val = I.val := congr_arg NonzeroIdeal.val hJK
        have hcount_sum : ∀ w : IsDedekindDomain.HeightOneSpectrum R,
            expI w = (Associates.mk w.asIdeal).count (Associates.mk J.val).factors +
              (Associates.mk w.asIdeal).count (Associates.mk K.val).factors := by
          intro w
          change (Associates.mk w.asIdeal).count (Associates.mk I.val).factors = _
          rw [← hval, ← Associates.mk_mul_mk,
            Associates.count_mul (Associates.mk_ne_zero.2 J.ne_bot)
              (Associates.mk_ne_zero.2 K.ne_bot) w.associates_irreducible]
        have hJ_eq : (mkIdeal fun v ↦
            (Associates.mk v.1.asIdeal).count (Associates.mk J.val).factors) = J := by
          apply NonzeroIdeal.ext
          calc
            (mkIdeal fun v ↦
                (Associates.mk v.1.asIdeal).count (Associates.mk J.val).factors).val
              = ∏ v ∈ S, v.maxPowDividing J.val :=
                Finset.prod_attach S
                  (fun v : IsDedekindDomain.HeightOneSpectrum R ↦ v.maxPowDividing J.val)
            _ = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, v.maxPowDividing J.val := by
                symm
                refine finprod_eq_prod_of_mulSupport_subset _ (s := S) fun w hw ↦ ?_
                rw [Function.mem_mulSupport] at hw
                by_contra hwS
                have h0 := hexp_zero w hwS
                have hJw : (Associates.mk w.asIdeal).count (Associates.mk J.val).factors = 0 := by
                  have hs := hcount_sum w
                  omega
                apply hw
                rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hJw, pow_zero]
            _ = J.val := Ideal.finprod_heightOneSpectrum_factorization J.ne_bot
        have hK_eq : (mkIdeal fun v ↦ expI v.1 -
            (Associates.mk v.1.asIdeal).count (Associates.mk J.val).factors) = K := by
          apply NonzeroIdeal.ext
          calc
            (mkIdeal fun v ↦ expI v.1 -
                (Associates.mk v.1.asIdeal).count (Associates.mk J.val).factors).val
              = ∏ v ∈ S.attach, v.1.maxPowDividing K.val := by
                refine Finset.prod_congr rfl fun v _ ↦ ?_
                have hs := hcount_sum v.1
                have hsub_eq : expI v.1 -
                    (Associates.mk v.1.asIdeal).count (Associates.mk J.val).factors =
                    (Associates.mk v.1.asIdeal).count (Associates.mk K.val).factors := by omega
                dsimp only
                rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hsub_eq]
            _ = ∏ v ∈ S, v.maxPowDividing K.val :=
                Finset.prod_attach S
                  (fun v : IsDedekindDomain.HeightOneSpectrum R ↦ v.maxPowDividing K.val)
            _ = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, v.maxPowDividing K.val := by
                symm
                refine finprod_eq_prod_of_mulSupport_subset _ (s := S) fun w hw ↦ ?_
                rw [Function.mem_mulSupport] at hw
                by_contra hwS
                have h0 := hexp_zero w hwS
                have hKw : (Associates.mk w.asIdeal).count (Associates.mk K.val).factors = 0 := by
                  have hs := hcount_sum w
                  omega
                apply hw
                rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, hKw, pow_zero]
            _ = K.val := Ideal.finprod_heightOneSpectrum_factorization K.ne_bot
        exact Prod.ext hJ_eq hK_eq }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort S (fun v ↦ expI v + 1)]
  symm
  refine finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv ↦ ?_
  rw [Function.mem_mulSupport] at hv
  by_contra hvS
  exact hv (by simp [expI, hexp_zero v hvS])

/-- For any Dedekind domain `R`, the induced multiplication `⋆` on `P(NonzeroIdeal R)` is
spectral. -/
theorem isSpectralMap_inducedMap_nonzeroIdeal (R : Type*) [CommRing R] [IsDedekindDomain R] :
    IsSpectralMap (inducedMap (ClosureOperator.id (Set (NonzeroIdeal R)))) :=
  (spectrality_is_equivalent_to_finite_decomposition_property _).2
    (hasFiniteDecomposition_nonzeroIdeal R)

/-! ### Noncommutative modal `ℕ × L` -/

/-- The noncommutative modal `S := ℕ × L` with `(n, x) * (m, y) := (max(n, m), x)` and
`(n, x) ⊔ (m, y) := (min(n, m), x ⊔ y)`. -/
@[ext]
structure NatModal (L : Type*) where
  /-- Natural-number coordinate. -/
  fst : ℕ
  /-- Semilattice coordinate. -/
  snd : L

namespace NatModal

instance instSemigroup (L : Type*) : Semigroup (NatModal L) where
  mul a b := ⟨max a.fst b.fst, a.snd⟩
  mul_assoc a b c := NatModal.ext (max_assoc a.fst b.fst c.fst) rfl

instance instSemilatticeSup (L : Type*) [SemilatticeSup L] : SemilatticeSup (NatModal L) where
  sup a b := ⟨min a.fst b.fst, a.snd ⊔ b.snd⟩
  le a b := b.fst ≤ a.fst ∧ a.snd ≤ b.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := NatModal.ext (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2)
  le_sup_left a b := ⟨min_le_left a.fst b.fst, le_sup_left⟩
  le_sup_right a b := ⟨min_le_right a.fst b.fst, le_sup_right⟩
  sup_le _ _ _ h1 h2 := ⟨le_min h1.1 h2.1, sup_le h1.2 h2.2⟩

instance instIsSemilatticeOrderedSemigroup (L : Type*) [SemilatticeSup L] [hL : Nonempty L] :
    IsSemilatticeOrderedSemigroup (NatModal L) where
  nonempty := ⟨⟨0, Classical.choice hL⟩⟩
  mul_sup a b c := NatModal.ext
    (by change max a.fst (min b.fst c.fst) = min (max a.fst b.fst) (max a.fst c.fst); omega)
    (sup_idem a.snd).symm
  sup_mul a b c := NatModal.ext
    (by change max (min a.fst b.fst) c.fst = min (max a.fst c.fst) (max b.fst c.fst); omega)
    rfl

end NatModal

/-- Idempotence `a * a = a` in `NatModal L`. -/
theorem natModal_idempotent {L : Type*} (a : NatModal L) : a * a = a :=
  NatModal.ext (max_self a.fst) rfl

/-- Medial (entropic) identity `(a * b) * (c * d) = (a * c) * (b * d)` making `NatModal L` a
mode. -/
theorem natModal_medial {L : Type*} (a b c d : NatModal L) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  refine NatModal.ext ?_ rfl
  change max (max a.fst b.fst) (max c.fst d.fst) = max (max a.fst c.fst) (max b.fst d.fst)
  omega

/-- When `L` has at least two elements, `NatModal L` is noncommutative. -/
theorem natModal_not_comm_of_nontrivial (L : Type*) [Nontrivial L] :
    ∃ a b : NatModal L, a * b ≠ b * a := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  refine ⟨⟨0, x⟩, ⟨0, y⟩, fun h ↦ hxy (congr_arg NatModal.snd h)⟩

/-- Explicit description of `Dec(n, x)` in `NatModal L`. -/
theorem decompSet_natModal {L : Type*} (n : ℕ) (x : L) :
    decompSet (⟨n, x⟩ : NatModal L) =
      {q : NatModal L × NatModal L | max q.1.fst q.2.fst = n ∧ q.1.snd = x} := by
  ext ⟨a, b⟩
  simp [decompSet, NatModal.ext_iff, HMul.hMul, Mul.mul]

private lemma card_nat_pairs_max_eq (n : ℕ) :
    Nat.card {p : ℕ × ℕ // max p.1 p.2 = n} = 2 * n + 1 := by
  let S_hi : Finset (ℕ × ℕ) := Finset.Iic n ×ˢ Finset.Iic n
  let S_lo : Finset (ℕ × ℕ) :=
    if n = 0 then ∅ else Finset.Iic (n - 1) ×ˢ Finset.Iic (n - 1)
  have hsub : S_lo ⊆ S_hi := by
    intro p hp
    by_cases hn : n = 0
    · simp [S_lo, hn] at hp
    · simp only [S_lo, hn, ↓reduceIte, Finset.mem_product, Finset.mem_Iic] at hp
      simp only [S_hi, Finset.mem_product, Finset.mem_Iic]
      omega
  let T : Finset (ℕ × ℕ) := S_hi \ S_lo
  have hmem_T : ∀ p : ℕ × ℕ, p ∈ T ↔ max p.1 p.2 = n := by
    intro p
    by_cases hn : n = 0
    · subst hn
      simp only [T, S_hi, S_lo, ↓reduceIte, Finset.sdiff_empty, Finset.mem_product,
        Finset.mem_Iic, Nat.le_zero]
      omega
    · simp only [T, S_hi, S_lo, hn, ↓reduceIte, Finset.mem_sdiff, Finset.mem_product,
        Finset.mem_Iic]
      omega
  let e : {p : ℕ × ℕ // max p.1 p.2 = n} ≃ T :=
    { toFun := fun p ↦ ⟨p.1, (hmem_T p.1).2 p.2⟩
      invFun := fun p ↦ ⟨p.1, (hmem_T p.1).1 p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_sdiff,
    Finset.inter_eq_left.2 hsub]
  by_cases hn : n = 0
  · subst hn
    simp [S_hi, S_lo]
  · simp only [S_hi, S_lo, hn, ↓reduceIte, Finset.card_product, Nat.card_Iic]
    have hge : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    rw [Nat.sub_add_cancel hge]
    have hsq : (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
    rw [hsq, Nat.add_sub_cancel_left]

/-- Exact cardinality formula `|Dec(n, x)| = (2n + 1) |L|` in `NatModal L`. -/
theorem card_decompSet_natModal {L : Type*} (n : ℕ) (x : L) :
    Nat.card (decompSet (⟨n, x⟩ : NatModal L)) = (2 * n + 1) * Nat.card L := by
  let e : decompSet (⟨n, x⟩ : NatModal L) ≃ {p : ℕ × ℕ // max p.1 p.2 = n} × L :=
    { toFun := fun q ↦
        have hq := (Set.ext_iff.1 (decompSet_natModal n x) q.1).1 q.2
        (⟨(q.1.1.fst, q.1.2.fst), hq.1⟩, q.1.2.snd)
      invFun := fun r ↦
        ⟨(⟨r.1.1.1, x⟩, ⟨r.1.1.2, r.2⟩), by
          rw [decompSet_natModal]
          exact ⟨r.1.2, rfl⟩⟩
      left_inv := fun q ↦ by
        have hq := (Set.ext_iff.1 (decompSet_natModal n x) q.1).1 q.2
        apply Subtype.ext
        exact Prod.ext (NatModal.ext rfl hq.2.symm) (NatModal.ext rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_nat_pairs_max_eq]

/-- For `S = NatModal L` (`[Nonempty L]`), the induced multiplication `⋆ : P(S) × P(S) → P(S)` is
spectral if and only if `L` is finite. -/
theorem isSpectralMap_inducedMap_natModal_iff_finite (L : Type*) [hL : Nonempty L] :
    IsSpectralMap (inducedMap (ClosureOperator.id (Set (NatModal L)))) ↔
      Finite L := by
  rw [spectrality_is_equivalent_to_finite_decomposition_property]
  constructor
  · intro hdec
    obtain ⟨x₀⟩ := hL
    have hfin : (decompSet (⟨0, x₀⟩ : NatModal L)).Finite := hdec ⟨0, x₀⟩
    have hinj : Function.Injective
        (fun y : L ↦ ((⟨0, x₀⟩, ⟨0, y⟩) : NatModal L × NatModal L)) := by
      intro y₁ y₂ h
      exact congr_arg NatModal.snd (congr_arg Prod.snd h)
    have hsub : Set.range (fun y : L ↦ ((⟨0, x₀⟩, ⟨0, y⟩) : NatModal L × NatModal L)) ⊆
        decompSet (⟨0, x₀⟩ : NatModal L) := by
      rintro _ ⟨y, rfl⟩
      rw [decompSet_natModal]
      exact ⟨max_self 0, rfl⟩
    have hrange_fin : (Set.range fun y : L ↦
        ((⟨0, x₀⟩, ⟨0, y⟩) : NatModal L × NatModal L)).Finite := hfin.subset hsub
    have huniv_fin : (Set.univ : Set L).Finite :=
      Set.Finite.of_finite_image (by simpa using hrange_fin) fun _ _ _ _ h ↦ hinj h
    exact Set.finite_univ_iff.1 huniv_fin
  · intro hFinL ⟨n, x⟩
    let e : {p : ℕ × ℕ // max p.1 p.2 = n} × L → NatModal L × NatModal L :=
      fun r ↦ (⟨r.1.1.1, x⟩, ⟨r.1.1.2, r.2⟩)
    have hfin_pair : Finite {p : ℕ × ℕ // max p.1 p.2 = n} :=
      Nat.finite_of_card_ne_zero (by rw [card_nat_pairs_max_eq]; omega)
    have hsub : decompSet (⟨n, x⟩ : NatModal L) ⊆ Set.range e := by
      intro q hq
      rw [decompSet_natModal] at hq
      exact ⟨(⟨(q.1.fst, q.2.fst), hq.1⟩, q.2.snd),
        Prod.ext (NatModal.ext rfl hq.2.symm) rfl⟩
    exact (Set.finite_range e).subset hsub

/-! ### Factor sets and translations under the identity closure -/

/-- Left factor set `LFac_B(s) = {a ∈ S | ∃ b ∈ B, a * b = s}`. -/
def leftFac {S : Type*} [Mul S] (B : Set S) (s : S) : Set S :=
  {a : S | ∃ b ∈ B, a * b = s}

/-- Right factor set `RFac_A(s) = {b ∈ S | ∃ a ∈ A, a * b = s}`. -/
def rightFac {S : Type*} [Mul S] (A : Set S) (s : S) : Set S :=
  {b : S | ∃ a ∈ A, a * b = s}

@[simp]
theorem mem_leftFac_iff {S : Type*} [Mul S] {B : Set S} {s a : S} :
    a ∈ leftFac B s ↔ ∃ b ∈ B, a * b = s := by
  rfl

@[simp]
theorem mem_rightFac_iff {S : Type*} [Mul S] {A : Set S} {s b : S} :
    b ∈ rightFac A s ↔ ∃ a ∈ A, a * b = s := by
  rfl

/-- For `X = P(S)` (`cl = id`),
(1) `R_B` is spectral iff `LFac_B(s)` is finite for all `s ∈ S`;
(2) `L_A` is spectral iff `RFac_A(s)` is finite for all `s ∈ S`. -/
theorem isSpectralMap_translation_id_iff_finite_fac {S : Type*} [Mul S] :
    (∀ B : ClosedSpace (ClosureOperator.id (Set S)),
      IsSpectralMap (rightTrans (ClosureOperator.id (Set S)) B) ↔
        ∀ s : S, (leftFac B.carrier s).Finite) ∧
    (∀ A : ClosedSpace (ClosureOperator.id (Set S)),
      IsSpectralMap (leftTrans (ClosureOperator.id (Set S)) A) ↔
        ∀ s : S, (rightFac A.carrier s).Finite) := by
  classical
  let cId : ClosureOperator (Set S) := ClosureOperator.id (Set S)
  have hc : IsAlgebraicClosure cId := isAlgebraicClosure_id S
  refine ⟨fun B ↦ ?_, fun A ↦ ?_⟩
  · rw [criterion_for_separate_spectrality hc B]
    constructor
    · intro hcrit s
      obtain ⟨𝒢, h𝒢⟩ := hcrit ({s} : Finset S)
      have hsub : (fun a : S ↦ ({a} : Finset S)) '' leftFac B.carrier s ⊆
          (𝒢 : Set (Finset S)) := by
        rintro _ ⟨a, ⟨b, hbB, hab⟩, rfl⟩
        have hs_in : (({s} : Finset S) : Set S) ⊆
            (inducedOp cId (singletonClosed a) B).carrier := by
          rw [Finset.coe_singleton, Set.singleton_subset_iff]
          exact Set.mem_mul.2 ⟨a, Set.mem_singleton a, b, hbB, hab⟩
        obtain ⟨G, hG𝒢, hGa⟩ := (h𝒢 (singletonClosed a)).1 hs_in
        have hG_ne : G.Nonempty := by
          by_contra hne
          have he : (G : Set S) = ∅ := by simpa using Finset.not_nonempty_iff_eq_empty.1 hne
          have hfalse := (h𝒢 (emptyClosed S)).2 ⟨G, hG𝒢, by simp [he]⟩
          have hsmem := hfalse (Finset.mem_coe.2 (Finset.mem_singleton_self s))
          simp [cId] at hsmem
        obtain ⟨y, hy⟩ := hG_ne
        have hya : y = a := Set.mem_singleton_iff.1 (hGa hy)
        have hG_eq : G = {a} := by
          ext x
          simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ Set.mem_singleton_iff.1 (hGa hx), fun hx ↦ hx ▸ hya ▸ hy⟩
        change ({a} : Finset S) ∈ (𝒢 : Set (Finset S))
        rwa [← hG_eq]
      exact Set.Finite.of_finite_image (𝒢.finite_toSet.subset hsub) fun _ _ _ _ h ↦
        Finset.singleton_injective h
    · intro hfac F
      induction F using Finset.induction_on with
      | empty =>
        refine ⟨{∅}, fun A ↦ ?_⟩
        simp
      | insert s K _ ih =>
        obtain ⟨𝒢K, h𝒢K⟩ := ih
        let Ls : Finset S := (hfac s).toFinset
        refine ⟨(Ls ×ˢ 𝒢K).image fun p ↦ {p.1} ∪ p.2, fun A ↦ ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff, h𝒢K A]
        constructor
        · rintro ⟨hsAB, G, hG, hGA⟩
          obtain ⟨a, haA, b, hbB, hab⟩ := Set.mem_mul.1 hsAB
          have haL : a ∈ Ls := (hfac s).mem_toFinset.2 ⟨b, hbB, hab⟩
          refine ⟨{a} ∪ G, Finset.mem_image.2 ⟨(a, G), Finset.mem_product.2 ⟨haL, hG⟩, rfl⟩, ?_⟩
          rw [Finset.coe_union, Finset.coe_singleton]
          exact Set.insert_subset_iff.2 ⟨haA, hGA⟩
        · rintro ⟨H, hH, hHA⟩
          obtain ⟨⟨a, G⟩, hmem, rfl⟩ := Finset.mem_image.1 hH
          obtain ⟨haL, hG⟩ := Finset.mem_product.1 hmem
          obtain ⟨b, hbB, hab⟩ := (hfac s).mem_toFinset.1 haL
          simp only [Finset.coe_union, Finset.coe_singleton, Set.union_subset_iff,
            Set.singleton_subset_iff] at hHA
          exact ⟨Set.mem_mul.2 ⟨a, hHA.1, b, hbB, hab⟩, G, hG, hHA.2⟩
  · rw [criterion_for_left_translation_spectrality hc A]
    constructor
    · intro hcrit s
      obtain ⟨ℋ, hℋ⟩ := hcrit ({s} : Finset S)
      have hsub : (fun b : S ↦ ({b} : Finset S)) '' rightFac A.carrier s ⊆
          (ℋ : Set (Finset S)) := by
        rintro _ ⟨b, ⟨a, haA, hab⟩, rfl⟩
        have hs_in : (({s} : Finset S) : Set S) ⊆
            (inducedOp cId A (singletonClosed b)).carrier := by
          rw [Finset.coe_singleton, Set.singleton_subset_iff]
          exact Set.mem_mul.2 ⟨a, haA, b, Set.mem_singleton b, hab⟩
        obtain ⟨H, hHℋ, hHb⟩ := (hℋ (singletonClosed b)).1 hs_in
        have hH_ne : H.Nonempty := by
          by_contra hne
          have he : (H : Set S) = ∅ := by simpa using Finset.not_nonempty_iff_eq_empty.1 hne
          have hfalse := (hℋ (emptyClosed S)).2 ⟨H, hHℋ, by simp [he]⟩
          have hsmem := hfalse (Finset.mem_coe.2 (Finset.mem_singleton_self s))
          simp [cId] at hsmem
        obtain ⟨z, hz⟩ := hH_ne
        have hzb : z = b := Set.mem_singleton_iff.1 (hHb hz)
        have hH_eq : H = {b} := by
          ext y
          simp only [Finset.mem_singleton]
          exact ⟨fun hy ↦ Set.mem_singleton_iff.1 (hHb hy), fun hy ↦ hy ▸ hzb ▸ hz⟩
        change ({b} : Finset S) ∈ (ℋ : Set (Finset S))
        rwa [← hH_eq]
      exact Set.Finite.of_finite_image (ℋ.finite_toSet.subset hsub) fun _ _ _ _ h ↦
        Finset.singleton_injective h
    · intro hfac F
      induction F using Finset.induction_on with
      | empty =>
        refine ⟨{∅}, fun B ↦ ?_⟩
        simp
      | insert s K _ ih =>
        obtain ⟨ℋK, hℋK⟩ := ih
        let Rs : Finset S := (hfac s).toFinset
        refine ⟨(Rs ×ˢ ℋK).image fun p ↦ {p.1} ∪ p.2, fun B ↦ ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff, hℋK B]
        constructor
        · rintro ⟨hsAB, H, hH, hHB⟩
          obtain ⟨a, haA, b, hbB, hab⟩ := Set.mem_mul.1 hsAB
          have hbR : b ∈ Rs := (hfac s).mem_toFinset.2 ⟨a, haA, hab⟩
          refine ⟨{b} ∪ H, Finset.mem_image.2 ⟨(b, H), Finset.mem_product.2 ⟨hbR, hH⟩, rfl⟩, ?_⟩
          rw [Finset.coe_union, Finset.coe_singleton]
          exact Set.insert_subset_iff.2 ⟨hbB, hHB⟩
        · rintro ⟨M, hM, hMB⟩
          obtain ⟨⟨b, H⟩, hmem, rfl⟩ := Finset.mem_image.1 hM
          obtain ⟨hbR, hH⟩ := Finset.mem_product.1 hmem
          obtain ⟨a, haA, hab⟩ := (hfac s).mem_toFinset.1 hbR
          simp only [Finset.coe_union, Finset.coe_singleton, Set.union_subset_iff,
            Set.singleton_subset_iff] at hMB
          exact ⟨Set.mem_mul.2 ⟨a, haA, b, hMB.1, hab⟩, H, hH, hMB.2⟩

/-- For `X = P(S)` (`cl = id`), the following are equivalent:
(1) `⋆ : X × X → X` is spectral;
(2) `L_A` and `R_B` are spectral for all `A, B ∈ X`;
(3) `R_S` and `L_S` are spectral. -/
theorem isSpectralMap_inducedMap_id_tfae (S : Type*) [Mul S] :
    List.TFAE
      [IsSpectralMap (inducedMap (ClosureOperator.id (Set S))),
       (∀ A, IsSpectralMap (leftTrans (ClosureOperator.id (Set S)) A)) ∧
         (∀ B, IsSpectralMap (rightTrans (ClosureOperator.id (Set S)) B)),
       IsSpectralMap (rightTrans (ClosureOperator.id (Set S)) (univClosed S)) ∧
         IsSpectralMap (leftTrans (ClosureOperator.id (Set S)) (univClosed S))] := by
  have hc := isAlgebraicClosure_id S
  have hprop := isSpectralMap_translation_id_iff_finite_fac (S := S)
  tfae_have 1 → 2 := spectrality_of_star_implies_spectrality_of_all_translations hc
  tfae_have 2 → 3 := fun h ↦ ⟨h.2 (univClosed S), h.1 (univClosed S)⟩
  tfae_have 3 → 1 := by
    rintro ⟨hR, hL⟩
    rw [spectrality_is_equivalent_to_finite_decomposition_property]
    intro s
    have hLfin := (hprop.1 (univClosed S)).1 hR s
    have hRfin := (hprop.2 (univClosed S)).1 hL s
    have hsub : decompSet s ⊆ leftFac (univClosed S).carrier s ×ˢ
        rightFac (univClosed S).carrier s := by
      rintro ⟨a, b⟩ hab
      exact ⟨⟨b, trivial, hab⟩, ⟨a, trivial, hab⟩⟩
    exact (hLfin.prod hRfin).subset hsub
  tfae_finish

/-- If `S` is commutative, then `⋆ : P(S) × P(S) → P(S)` is spectral if and only if `R_S` is
spectral. -/
theorem isSpectralMap_id_iff_rightTrans_univ_of_comm {S : Type*} [Mul S]
    (hcomm : ∀ a b : S, a * b = b * a) :
    IsSpectralMap (inducedMap (ClosureOperator.id (Set S))) ↔
      IsSpectralMap (rightTrans (ClosureOperator.id (Set S)) (univClosed S)) := by
  have heq : leftTrans (ClosureOperator.id (Set S)) (univClosed S) =
      rightTrans (ClosureOperator.id (Set S)) (univClosed S) := by
    funext A
    apply ClosedSpace.ext
    ext x
    simp only [leftTrans_apply, rightTrans_apply, carrier_inducedOp, ClosureOperator.id_apply,
      carrier_univClosed, Set.mem_mul, Set.mem_univ, true_and]
    exact ⟨fun ⟨b, a, ha, h⟩ ↦ ⟨a, ha, b, (hcomm a b).trans h⟩,
      fun ⟨a, ha, b, h⟩ ↦ ⟨b, a, ha, (hcomm b a).trans h⟩⟩
  have hiff := (isSpectralMap_inducedMap_id_tfae S).out 1 3
  rw [hiff, heq, and_self]

/-- If `S` is left cancellative, then `⋆ : P(S) × P(S) → P(S)` is spectral if and only if `R_S` is
spectral. -/
theorem isSpectralMap_id_iff_rightTrans_univ_of_isLeftCancelMul (S : Type*) [Mul S]
    [IsLeftCancelMul S] :
    IsSpectralMap (inducedMap (ClosureOperator.id (Set S))) ↔
      IsSpectralMap (rightTrans (ClosureOperator.id (Set S)) (univClosed S)) := by
  have hprop := isSpectralMap_translation_id_iff_finite_fac (S := S)
  rw [spectrality_is_equivalent_to_finite_decomposition_property, hprop.1 (univClosed S)]
  refine forall_congr' fun s ↦ ?_
  have heq : Prod.fst '' decompSet s = leftFac (univClosed S).carrier s := by
    ext a
    simp [decompSet, leftFac]
  rw [← heq]
  refine ⟨fun h ↦ h.image Prod.fst, fun h ↦ Set.Finite.of_finite_image h ?_⟩
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
  change a₁ * b₁ = s at h₁
  change a₁ * b₂ = s at h₂
  exact Prod.ext rfl (mul_left_cancel (h₁.trans h₂.symm))

/-- If `S` is right cancellative, then `⋆ : P(S) × P(S) → P(S)` is spectral if and only if `L_S` is
spectral. -/
theorem isSpectralMap_id_iff_leftTrans_univ_of_isRightCancelMul (S : Type*) [Mul S]
    [IsRightCancelMul S] :
    IsSpectralMap (inducedMap (ClosureOperator.id (Set S))) ↔
      IsSpectralMap (leftTrans (ClosureOperator.id (Set S)) (univClosed S)) := by
  have hprop := isSpectralMap_translation_id_iff_finite_fac (S := S)
  rw [spectrality_is_equivalent_to_finite_decomposition_property, hprop.2 (univClosed S)]
  refine forall_congr' fun s ↦ ?_
  have heq : Prod.snd '' decompSet s = rightFac (univClosed S).carrier s := by
    ext b
    simp [decompSet, rightFac]
  rw [← heq]
  refine ⟨fun h ↦ h.image Prod.snd, fun h ↦ Set.Finite.of_finite_image h ?_⟩
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
  change a₁ * b₁ = s at h₁
  change a₂ * b₁ = s at h₂
  exact Prod.ext (mul_right_cancel (h₁.trans h₂.symm)) rfl

end Papers.arxiv_2607_25674
