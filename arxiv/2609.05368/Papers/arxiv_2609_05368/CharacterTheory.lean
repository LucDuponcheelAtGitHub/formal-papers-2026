module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Exponent
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.GroupTheory.Index

/-!
# Fourier Characters and Cyclic Quotients of Finite Abelian Groups

This module formalizes the group-theoretic, probabilistic, and Fourier-analytic foundations
for finite Abelian Cayley graphs (`arXiv:2609.05368v1`) under standard Lean axioms, developing
translation invariance of uniform expectation, basic algebraic and unit-circle properties of
complex additive characters, orthonormality under the uniform inner product, character image
orders and kernel densities, divisibility and attainment of the group exponent by character image
sizes, the canonical cyclic quotient phase homomorphism onto `ZMod (charImageCard χ)`, and
symmetric generator multisets.

## Main declarations

* `expect_add_right_eq`, `expect_add_left_eq`, `expect_sub_eq`, `expect_neg_eq`,
  `sum_add_right_eq`, `sum_add_left_eq`, `sum_sub_eq`, `sum_neg_eq`: translation and negation
  invariance of uniform averages and sums on a finite group.
* `addChar_zero_eq_one`, `addChar_neg_eq_conj`, `norm_addChar_eq_one`, `addChar_re_neg`,
  `addChar_im_neg`, `addChar_pow_addOrderOf`: pointwise identities for complex characters.
* `charKer`, `mem_charKer_iff`, `coe_charKer`, `charKer_eq_top_iff`: the kernel subgroup
  `{g : Γ | χ g = 1}` of a complex additive character.
* `addChar_eq_one_iff_eq_zero`, `addChar_ne_one_iff_ne_zero`, `expect_addChar_ite`,
  `expect_addChar_eq_zero_of_ne_one`, `expect_addChar_eq_zero_iff`, `sum_addChar_ite`,
  `sum_addChar_eq_zero_of_ne_one`, `expect_mul_conj_addChar`, `sum_mul_conj_addChar`,
  `card_addChar_eq`, `exists_addChar_ne_one`: character vanishing, orthonormality, and dual
  cardinality.
* `charImageCard`, `charImageCard_def`, `charImageCard_pos`, `instNeZeroCharImageCard`,
  `addChar_pow_charImageCard`, `charImageCard_eq_addOrderOf`, `charImageCard_eq_one_iff`,
  `two_le_charImageCard_iff`: character image cardinality `q(χ) = |χ(Γ)|` and equality with
  additive character order.
* `card_charKer_pos`, `card_eq_card_charKer_mul_charImageCard`, `exponent_addChar_eq_exponent`,
  `charImageCard_dvd_exponent`, `exists_charImageCard_eq_exponent`: kernel density identity
  `|Γ| = |ker χ| · q(χ)` and exponent divisibility and realization.
* `charPhase`, `stdAddChar_charPhase`, `charPhase_surjective`, `charPhase_eq_zero_iff`,
  `ker_charPhase`, `card_fiber_charPhase`, `sum_comp_charPhase`, `expect_comp_charPhase`:
  canonical surjective phase homomorphism `Γ →+ ZMod (charImageCard χ)` and fiberwise expectation
  transfer.
* `IsSymmMultiset`, `isSymmMultiset_def`, `isSymmMultiset_zero`, `IsSymmMultiset.map_neg`,
  `IsSymmMultiset.map_neg_fun`, `IsSymmMultiset.neg_mem_iff`, `isSymmMultiset_iff_count`,
  `IsSymmMultiset.count_neg`, `IsSymmMultiset.map_addMonoidHom`, `IsSymmMultiset.add`,
  `IsValidCayleyMultiset`, `isValidCayleyMultiset_def`, `IsValidCayleyMultiset.ne_zero`,
  `IsValidCayleyMultiset.card_pos`, `IsValidCayleyMultiset.exists_mem`,
  `IsValidCayleyMultiset.symm`, `IsValidCayleyMultiset.zero_notMem`,
  `IsValidCayleyMultiset.ne_zero_of_mem`, `IsValidCayleyMultiset.nontrivial`: symmetric and
  loopless nonempty Cayley generator multisets.

## Source correspondence

* Section 2.1–2.2 (`arXiv:2609.05368v1`): symmetric generator multisets, element order and group
  exponent, translation invariance (Eq. (3)), basic character facts (Proposition 2.1),
  character orthonormality, kernel density (Eq. (4)), `q(χ) ∣ exp(Γ)`, and existence of `χ`
  with `q(χ) = exp(Γ)`.
* Section 3 (`arXiv:2609.05368v1`): canonical cyclic quotient
  phase homomorphism mapping `x` to `a ∈ ZMod q` with `χ(x) = e^{2π i a / q}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators NNRat

namespace Papers.arxiv_2609_05368

/-! ### Uniform expectation and sum translation invariance -/

section ExpectTranslation

variable {Γ E : Type*} [AddGroup Γ] [Fintype Γ] [AddCommMonoid E] [Module ℚ≥0 E]

/-- Uniform expectation over a finite additive group is invariant under right translation. -/
theorem expect_add_right_eq (f : Γ → E) (h : Γ) :
    (𝔼 x : Γ, f (x + h)) = 𝔼 x : Γ, f x :=
  Fintype.expect_equiv (Equiv.addRight h) _ _ fun _ ↦ rfl

/-- Uniform expectation over a finite additive group is invariant under left translation. -/
theorem expect_add_left_eq (f : Γ → E) (h : Γ) :
    (𝔼 x : Γ, f (h + x)) = 𝔼 x : Γ, f x :=
  Fintype.expect_equiv (Equiv.addLeft h) _ _ fun _ ↦ rfl

/-- Uniform expectation over a finite additive group is invariant under subtraction on the right. -/
theorem expect_sub_eq (f : Γ → E) (h : Γ) :
    (𝔼 x : Γ, f (x - h)) = 𝔼 x : Γ, f x :=
  Fintype.expect_equiv (Equiv.subRight h) _ _ fun _ ↦ rfl

/-- Uniform expectation over a finite additive group is invariant under negation. -/
theorem expect_neg_eq (f : Γ → E) :
    (𝔼 x : Γ, f (-x)) = 𝔼 x : Γ, f x :=
  Fintype.expect_equiv (Equiv.neg Γ) _ _ fun _ ↦ rfl

end ExpectTranslation

section SumTranslation

variable {Γ M : Type*} [AddGroup Γ] [Fintype Γ] [AddCommMonoid M]

/-- Finite sum over a finite additive group is invariant under right translation. -/
theorem sum_add_right_eq (f : Γ → M) (h : Γ) :
    (∑ x : Γ, f (x + h)) = ∑ x : Γ, f x :=
  Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ ↦ rfl

/-- Finite sum over a finite additive group is invariant under left translation. -/
theorem sum_add_left_eq (f : Γ → M) (h : Γ) :
    (∑ x : Γ, f (h + x)) = ∑ x : Γ, f x :=
  Fintype.sum_equiv (Equiv.addLeft h) _ _ fun _ ↦ rfl

/-- Finite sum over a finite additive group is invariant under subtraction on the right. -/
theorem sum_sub_eq (f : Γ → M) (h : Γ) :
    (∑ x : Γ, f (x - h)) = ∑ x : Γ, f x :=
  Fintype.sum_equiv (Equiv.subRight h) _ _ fun _ ↦ rfl

/-- Finite sum over a finite additive group is invariant under negation. -/
theorem sum_neg_eq (f : Γ → M) :
    (∑ x : Γ, f (-x)) = ∑ x : Γ, f x :=
  Fintype.sum_equiv (Equiv.neg Γ) _ _ fun _ ↦ rfl

end SumTranslation

/-! ### Basic character properties, kernel subgroup, and orthonormality -/

section CharacterPointwise

variable {Γ : Type*} [AddCommGroup Γ]

/-- Every complex additive character maps `0` to `1`. -/
theorem addChar_zero_eq_one (χ : AddChar Γ ℂ) : χ 0 = 1 :=
  χ.map_zero_eq_one

/-- Raising `χ g` to the additive order of `g` yields `1`. -/
theorem addChar_pow_addOrderOf (χ : AddChar Γ ℂ) (g : Γ) : (χ g) ^ addOrderOf g = 1 := by
  rw [← χ.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, χ.map_zero_eq_one]

/-- Equivalence between multiplicative and additive notations for the trivial character. -/
theorem addChar_eq_one_iff_eq_zero {χ : AddChar Γ ℂ} : χ = 1 ↔ χ = 0 :=
  by rfl

/-- Equivalence between multiplicative and additive notations for a nontrivial character. -/
theorem addChar_ne_one_iff_ne_zero {χ : AddChar Γ ℂ} : χ ≠ 1 ↔ χ ≠ 0 :=
  by rfl

/-- The kernel subgroup `{g : Γ | χ g = 1}` of a complex additive character `χ`. -/
def charKer (χ : AddChar Γ ℂ) : AddSubgroup Γ where
  carrier := {g : Γ | χ g = 1}
  zero_mem' := by exact χ.map_zero_eq_one
  add_mem' {a b} ha hb := by
    change χ (a + b) = 1
    rw [χ.map_add_eq_mul, ha, hb, mul_one]
  neg_mem' {a} ha := by
    change χ (-a) = 1
    rw [χ.map_neg_eq_inv, ha, inv_one]

/-- An element `g` belongs to `charKer χ` if and only if `χ g = 1`. -/
@[simp, grind =]
theorem mem_charKer_iff {χ : AddChar Γ ℂ} {g : Γ} : g ∈ charKer χ ↔ χ g = 1 :=
  by rfl

/-- The underlying set of `charKer χ` is `{g : Γ | χ g = 1}`. -/
theorem coe_charKer (χ : AddChar Γ ℂ) : (charKer χ : Set Γ) = {g : Γ | χ g = 1} :=
  by rfl

/-- The kernel subgroup `charKer χ` is the whole group `Γ` if and only if `χ = 1`. -/
theorem charKer_eq_top_iff (χ : AddChar Γ ℂ) : charKer χ = ⊤ ↔ χ = 1 := by
  rw [AddSubgroup.eq_top_iff', AddChar.eq_one_iff]
  rfl

end CharacterPointwise

section CharacterFinite

variable {Γ : Type*} [AddCommGroup Γ] [Finite Γ]

/-- On a finite Abelian group, a complex additive character maps `-g` to the conjugate of `χ g`. -/
theorem addChar_neg_eq_conj (χ : AddChar Γ ℂ) (g : Γ) : χ (-g) = starRingEnd ℂ (χ g) :=
  χ.map_neg_eq_conj g

/-- On a finite Abelian group, every value of a complex additive character has unit norm. -/
theorem norm_addChar_eq_one (χ : AddChar Γ ℂ) (g : Γ) : ‖χ g‖ = 1 :=
  χ.norm_apply g

/-- On a finite Abelian group, the real part of a complex additive character is even. -/
theorem addChar_re_neg (χ : AddChar Γ ℂ) (g : Γ) : (χ (-g)).re = (χ g).re := by
  rw [addChar_neg_eq_conj, Complex.conj_re]

/-- On a finite Abelian group, the imaginary part of a complex additive character is odd. -/
theorem addChar_im_neg (χ : AddChar Γ ℂ) (g : Γ) : (χ (-g)).im = -(χ g).im := by
  rw [addChar_neg_eq_conj, Complex.conj_im]

/-- The kernel subgroup `charKer χ` of any character on a finite Abelian group has positive
cardinality. -/
theorem card_charKer_pos (χ : AddChar Γ ℂ) : 0 < Nat.card (charKer χ) :=
  Finite.card_pos

end CharacterFinite

section CharacterFiniteExplicit

variable (Γ : Type*) [AddCommGroup Γ] [Finite Γ]

/-- Every nontrivial finite Abelian group admits at least one nontrivial complex character. -/
theorem exists_addChar_ne_one [Nontrivial Γ] : ∃ χ : AddChar Γ ℂ, χ ≠ 1 := by
  cases nonempty_fintype Γ
  have hcard : 1 < Fintype.card (AddChar Γ ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  have : Nontrivial (AddChar Γ ℂ) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact exists_ne 1

/-- The group exponent of the dual character group `AddChar Γ ℂ` equals the exponent of `Γ`. -/
theorem exponent_addChar_eq_exponent :
    AddMonoid.exponent (AddChar Γ ℂ) = AddMonoid.exponent Γ := by
  rw [AddMonoid.exponent_eq_sInf, AddMonoid.exponent_eq_sInf]
  congr 1
  ext d
  refine and_congr_right' ?_
  simp only [DFunLike.ext_iff, AddChar.nsmul_apply, AddChar.zero_apply, ← AddChar.map_nsmul_eq_pow]
  rw [forall_comm]
  exact forall_congr' fun _ ↦ AddChar.forall_apply_eq_zero

end CharacterFiniteExplicit

section CharacterExpect

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- Uniform expectation of a complex character equals `1` if `χ = 1` and `0` otherwise. -/
theorem expect_addChar_ite (χ : AddChar Γ ℂ) : (𝔼 x : Γ, χ x) = if χ = 1 then 1 else 0 :=
  AddChar.expect_eq_ite χ

/-- Uniform expectation of any nontrivial complex character on a finite Abelian group vanishes. -/
theorem expect_addChar_eq_zero_of_ne_one {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) : (𝔼 x : Γ, χ x) = 0 :=
  AddChar.expect_eq_zero_iff_ne_zero.mpr hχ

/-- Uniform expectation of a complex character vanishes if and only if `χ ≠ 1`. -/
theorem expect_addChar_eq_zero_iff {χ : AddChar Γ ℂ} : (𝔼 x : Γ, χ x) = 0 ↔ χ ≠ 1 :=
  AddChar.expect_eq_zero_iff_ne_zero

/-- Sum of a complex character over `Γ` equals `|Γ|` if `χ = 1` and `0` otherwise. -/
theorem sum_addChar_ite (χ : AddChar Γ ℂ) :
    (∑ x : Γ, χ x) = if χ = 1 then (Fintype.card Γ : ℂ) else 0 :=
  AddChar.sum_eq_ite χ

/-- Sum of any nontrivial complex character over a finite Abelian group vanishes. -/
theorem sum_addChar_eq_zero_of_ne_one {χ : AddChar Γ ℂ} (hχ : χ ≠ 1) : (∑ x : Γ, χ x) = 0 :=
  AddChar.sum_eq_zero_of_ne_one hχ

/-- Complex additive characters are orthonormal with respect to uniform expectation on `Γ`. -/
theorem expect_mul_conj_addChar (χ₁ χ₂ : AddChar Γ ℂ) :
    (𝔼 x : Γ, χ₁ x * starRingEnd ℂ (χ₂ x)) = if χ₁ = χ₂ then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole χ₂ χ₁
  rw [RCLike.wInner_cWeight_eq_expect] at h
  simpa only [RCLike.inner_apply, mul_comm, eq_comm] using h

/-- Orthogonal inner-product sum identity for complex additive characters on `Γ`. -/
theorem sum_mul_conj_addChar (χ₁ χ₂ : AddChar Γ ℂ) :
    (∑ x : Γ, χ₁ x * starRingEnd ℂ (χ₂ x)) =
      if χ₁ = χ₂ then (Fintype.card Γ : ℂ) else 0 := by
  rw [← Fintype.card_mul_expect, expect_mul_conj_addChar, mul_ite, mul_one, mul_zero]

end CharacterExpect

section CardAddChar

variable (Γ : Type*) [AddCommGroup Γ] [Fintype Γ]

/-- A finite Abelian group has the same cardinality as its group of complex characters. -/
theorem card_addChar_eq : Fintype.card (AddChar Γ ℂ) = Fintype.card Γ :=
  AddChar.card_eq

end CardAddChar

/-! ### Character image cardinality, cyclic quotient phase homomorphism, and group exponent -/

section ImageAndPhase

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

/-- The image size `q(χ) = |χ(Γ)|` of a complex character `χ` on a finite Abelian group `Γ`. -/
noncomputable def charImageCard (χ : AddChar Γ ℂ) : ℕ :=
  let _ := Classical.decEq ℂ
  Fintype.card (Set.range χ)

/-- Unfolding identity expressing `charImageCard χ` as `Nat.card (Set.range χ)`. -/
theorem charImageCard_def (χ : AddChar Γ ℂ) : charImageCard χ = Nat.card (Set.range χ) := by
  let _ := Classical.decEq ℂ
  exact Nat.card_eq_fintype_card.symm

/-- The image size `charImageCard χ` of any character on a finite Abelian group is positive. -/
theorem charImageCard_pos (χ : AddChar Γ ℂ) : 0 < charImageCard χ := by
  rw [charImageCard_def]
  have : Nonempty (Set.range χ) := ⟨⟨χ 0, 0, rfl⟩⟩
  exact Finite.card_pos

/-- Typeclass instance witnessing `charImageCard χ ≠ 0`, enabling `ZMod (charImageCard χ)`. -/
instance instNeZeroCharImageCard (χ : AddChar Γ ℂ) : NeZero (charImageCard χ) :=
  ⟨(charImageCard_pos χ).ne'⟩

/-- Every value `χ x` of `χ` is a `(charImageCard χ)`-th root of unity in `ℂ`. -/
theorem addChar_pow_charImageCard (χ : AddChar Γ ℂ) (x : Γ) :
    (χ x) ^ charImageCard χ = 1 := by
  let ψ : AddChar Γ Circle := AddChar.circleEquivComplex.symm χ
  let φ : Multiplicative Γ →* Circle := ψ.toMonoidHom
  have hψ : ∀ y : Γ, (ψ y : ℂ) = χ y := fun y ↦ by
    change (AddChar.circleEquivComplex ψ) y = χ y
    simp [ψ]
  have hrange : Set.range χ = ((↑) : Circle → ℂ) '' (φ.range : Set Circle) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨ψ y, ⟨Multiplicative.ofAdd y, rfl⟩, hψ y⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨Multiplicative.toAdd y, hψ (Multiplicative.toAdd y)⟩
  have hcard : charImageCard χ = Nat.card φ.range := by
    rw [charImageCard_def, hrange]
    exact Nat.card_congr (Equiv.Set.image ((↑) : Circle → ℂ) (φ.range : Set Circle)
      Circle.coe_injective).symm
  let u : φ.range := ⟨ψ x, Multiplicative.ofAdd x, rfl⟩
  have hu : u ^ Nat.card φ.range = 1 := orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard u)
  have hu_c : ((u : Circle) : ℂ) ^ Nat.card φ.range = 1 := by
    rw [← Circle.coe_pow, ← Subgroup.coe_pow, hu, OneMemClass.coe_one, Circle.coe_one]
  rwa [hcard, ← hψ x]

private lemma range_eq_range_stdAddChar (χ : AddChar Γ ℂ) :
    Set.range χ = Set.range (ZMod.stdAddChar (N := charImageCard χ)) := by
  let q := charImageCard χ
  have hsub : Set.range χ ⊆ Set.range (ZMod.stdAddChar (N := q)) := by
    rintro _ ⟨x, rfl⟩
    let u : ℂˣ := (χ.val_isUnit x).unit
    have hu_pow : u ^ q = 1 := by
      rw [Units.ext_iff]
      simpa [u, q] using addChar_pow_charImageCard χ x
    have hu_mem : u ∈ rootsOfUnity q ℂ := (mem_rootsOfUnity q u).mpr hu_pow
    obtain ⟨a, ha⟩ :=
      surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar q ⟨u, hu_mem⟩
    refine ⟨a, ?_⟩
    have ha_val : ((rootsOfUnityCircleEquiv q (ZMod.rootsOfUnityAddChar q a)).val : ℂ) =
        (u : ℂ) := congrArg (fun r : rootsOfUnity q ℂ ↦ ((r.val : ℂˣ) : ℂ)) ha
    simpa [ZMod.stdAddChar_apply, u] using ha_val
  have hcard_std : Nat.card (Set.range (ZMod.stdAddChar (N := q))) = q := by
    rw [← Nat.card_congr (Equiv.ofInjective _ (ZMod.injective_stdAddChar (N := q))),
      Nat.card_zmod]
  exact Set.Finite.eq_of_subset_of_card_le (Set.finite_range _) hsub
    (by rw [hcard_std, ← charImageCard_def])

private lemma stdAddChar_symm_ofInjective (χ : AddChar Γ ℂ) (x : Γ)
    (hx : χ x ∈ Set.range (ZMod.stdAddChar (N := charImageCard χ))) :
    ZMod.stdAddChar
      ((Equiv.ofInjective _ (ZMod.injective_stdAddChar (N := charImageCard χ))).symm ⟨χ x, hx⟩) =
      χ x :=
  congrArg Subtype.val
    ((Equiv.ofInjective _ (ZMod.injective_stdAddChar (N := charImageCard χ))).apply_symm_apply
      ⟨χ x, hx⟩)

/-- The canonical cyclic quotient phase homomorphism `Γ →+ ZMod (charImageCard χ)` characterized
by `ZMod.stdAddChar (charPhase χ x) = χ x`, i.e. `χ(x) = e^{2π i a / q}` where `q = |χ(Γ)|`. -/
noncomputable def charPhase (χ : AddChar Γ ℂ) : Γ →+ ZMod (charImageCard χ) where
  toFun x := (Equiv.ofInjective _ (ZMod.injective_stdAddChar (N := charImageCard χ))).symm
    ⟨χ x, by rw [← range_eq_range_stdAddChar χ]; exact ⟨x, rfl⟩⟩
  map_zero' := by
    apply ZMod.injective_stdAddChar
    rw [stdAddChar_symm_ofInjective, χ.map_zero_eq_one, (ZMod.stdAddChar).map_zero_eq_one]
  map_add' x y := by
    apply ZMod.injective_stdAddChar
    rw [stdAddChar_symm_ofInjective, χ.map_add_eq_mul, (ZMod.stdAddChar).map_add_eq_mul,
      stdAddChar_symm_ofInjective, stdAddChar_symm_ofInjective]

/-- Evaluating the standard character of `ZMod (charImageCard χ)` on `charPhase χ x` recovers
`χ x`. -/
@[simp, grind =]
theorem stdAddChar_charPhase (χ : AddChar Γ ℂ) (x : Γ) :
    ZMod.stdAddChar (charPhase χ x) = χ x :=
  stdAddChar_symm_ofInjective χ x _

/-- The canonical phase homomorphism `charPhase χ : Γ →+ ZMod (charImageCard χ)` is surjective. -/
theorem charPhase_surjective (χ : AddChar Γ ℂ) : Function.Surjective (charPhase χ) := by
  intro a
  have ha : ZMod.stdAddChar a ∈ Set.range χ := by
    rw [range_eq_range_stdAddChar χ]
    exact ⟨a, rfl⟩
  obtain ⟨x, hx⟩ := ha
  refine ⟨x, ZMod.injective_stdAddChar ?_⟩
  rw [stdAddChar_charPhase, hx]

/-- The cyclic phase `charPhase χ x` vanishes in `ZMod (charImageCard χ)` if and only if
`χ x = 1`. -/
@[simp, grind =]
theorem charPhase_eq_zero_iff (χ : AddChar Γ ℂ) (x : Γ) :
    charPhase χ x = 0 ↔ χ x = 1 := by
  rw [← (ZMod.injective_stdAddChar (N := charImageCard χ)).eq_iff, stdAddChar_charPhase,
    (ZMod.stdAddChar).map_zero_eq_one]

/-- The additive kernel of `charPhase χ` coincides with `charKer χ`. -/
theorem ker_charPhase (χ : AddChar Γ ℂ) : (charPhase χ).ker = charKer χ := by
  ext x
  simp

/-- Every fiber `{x : Γ | charPhase χ x = a}` has cardinality equal to `Nat.card (charKer χ)`. -/
theorem card_fiber_charPhase (χ : AddChar Γ ℂ) (a : ZMod (charImageCard χ)) :
    Nat.card {x : Γ | charPhase χ x = a} = Nat.card (charKer χ) := by
  obtain ⟨x₀, rfl⟩ := charPhase_surjective χ a
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1 - x₀, ?_⟩
      invFun := fun y ↦ ⟨y.1 + x₀, ?_⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 x₀) }
  · rw [mem_charKer_iff, ← charPhase_eq_zero_iff, map_sub, x.2, sub_self]
  · change charPhase χ (y.1 + x₀) = charPhase χ x₀
    have hy : charPhase χ y.1 = 0 := (charPhase_eq_zero_iff χ y.1).mpr y.2
    rw [map_add, hy, zero_add]

/-- First isomorphism counting identity `|Γ| = |ker χ| · |χ(Γ)|` for a complex character `χ`. -/
theorem card_eq_card_charKer_mul_charImageCard (χ : AddChar Γ ℂ) :
    Fintype.card Γ = Nat.card (charKer χ) * charImageCard χ := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (charPhase_surjective χ)
  rw [ker_charPhase, Nat.card_zmod, Nat.card_eq_fintype_card (α := Γ)] at h
  exact h.symm

/-- Summing a function pulled back along `charPhase χ` multiplies the cyclic sum by
`Nat.card (charKer χ)`. -/
theorem sum_comp_charPhase {M : Type*} [AddCommMonoid M] (χ : AddChar Γ ℂ)
    (g : ZMod (charImageCard χ) → M) :
    (∑ x : Γ, g (charPhase χ x)) =
      Nat.card (charKer χ) • ∑ a : ZMod (charImageCard χ), g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := charPhase χ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : Γ ↦ charPhase χ x = a), g (charPhase χ x) =
      (Finset.univ.filter (fun x : Γ ↦ charPhase χ x = a)).card • g a := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const]
  have hcard : (Finset.univ.filter (fun x : Γ ↦ charPhase χ x = a)).card =
      Nat.card (charKer χ) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := {x : Γ // charPhase χ x = a})]
    exact card_fiber_charPhase χ a
  rw [hconst, hcard]

/-- Uniform expectation of a function pulled back along `charPhase χ` equals its uniform
expectation on `ZMod (charImageCard χ)`. -/
theorem expect_comp_charPhase {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E] (χ : AddChar Γ ℂ)
    (g : ZMod (charImageCard χ) → E) :
    (𝔼 x : Γ, g (charPhase χ x)) = 𝔼 a : ZMod (charImageCard χ), g a := by
  rw [Finset.expect_univ, Finset.expect_univ, sum_comp_charPhase,
    card_eq_card_charKer_mul_charImageCard χ, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℚ≥0, smul_smul]
  congr 1
  have hk : (Nat.card (charKer χ) : ℚ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_charKer_pos χ).ne'
  rw [Nat.cast_mul, mul_inv, mul_comm ((Nat.card (charKer χ) : ℚ≥0)⁻¹), mul_assoc,
    inv_mul_cancel₀ hk, mul_one]

/-- The image cardinality `charImageCard χ` equals the additive order `addOrderOf χ` in the
character group `AddChar Γ ℂ`. -/
theorem charImageCard_eq_addOrderOf (χ : AddChar Γ ℂ) :
    charImageCard χ = addOrderOf χ := by
  apply Nat.dvd_antisymm
  · obtain ⟨x₁, hx₁⟩ := charPhase_surjective χ 1
    have hm : (addOrderOf χ • χ) x₁ = (0 : AddChar Γ ℂ) x₁ :=
      congrArg (fun ψ : AddChar Γ ℂ ↦ ψ x₁) (addOrderOf_nsmul_eq_zero χ)
    rw [AddChar.nsmul_apply, AddChar.zero_apply, ← χ.map_nsmul_eq_pow, ← stdAddChar_charPhase,
      map_nsmul, hx₁, nsmul_one, ← (ZMod.stdAddChar (N := charImageCard χ)).map_zero_eq_one,
      (ZMod.injective_stdAddChar (N := charImageCard χ)).eq_iff, ZMod.natCast_eq_zero_iff] at hm
    exact hm
  · refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    ext x
    rw [AddChar.nsmul_apply, AddChar.zero_apply, addChar_pow_charImageCard]

/-- A character `χ` has image cardinality `1` if and only if `χ = 1`. -/
theorem charImageCard_eq_one_iff (χ : AddChar Γ ℂ) : charImageCard χ = 1 ↔ χ = 1 := by
  rw [charImageCard_eq_addOrderOf, AddMonoid.addOrderOf_eq_one_iff, AddChar.one_eq_zero]

/-- A character `χ` has image cardinality at least `2` if and only if `χ ≠ 1`. -/
theorem two_le_charImageCard_iff (χ : AddChar Γ ℂ) : 2 ≤ charImageCard χ ↔ χ ≠ 1 := by
  rw [← not_iff_not, not_ne_iff, ← charImageCard_eq_one_iff]
  have hpos := charImageCard_pos χ
  omega

/-- The image cardinality `charImageCard χ` divides the group exponent `AddMonoid.exponent Γ`. -/
theorem charImageCard_dvd_exponent (χ : AddChar Γ ℂ) :
    charImageCard χ ∣ AddMonoid.exponent Γ := by
  rw [charImageCard_eq_addOrderOf, ← exponent_addChar_eq_exponent Γ]
  exact AddMonoid.addOrder_dvd_exponent χ

end ImageAndPhase

section ExistsCharImageCardEqExponent

variable (Γ : Type*) [AddCommGroup Γ] [Fintype Γ]

/-- Every finite Abelian group `Γ` admits a complex character `χ` whose image size equals
`AddMonoid.exponent Γ`. -/
theorem exists_charImageCard_eq_exponent :
    ∃ χ : AddChar Γ ℂ, charImageCard χ = AddMonoid.exponent Γ := by
  obtain ⟨χ, hχ⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := AddChar Γ ℂ))
  exact ⟨χ, (charImageCard_eq_addOrderOf χ).trans (hχ.trans (exponent_addChar_eq_exponent Γ))⟩

end ExistsCharImageCardEqExponent

/-! ### Symmetric generator multisets for Cayley multigraphs -/

section SymmetricMultiset

variable {Γ : Type*} [AddCommGroup Γ]

/-- A multiset `S` in an additive Abelian group `Γ` is symmetric if negation preserves `S`
with multiplicity, i.e. `S.map Neg.neg = S`. -/
def IsSymmMultiset (S : Multiset Γ) : Prop :=
  S.map Neg.neg = S

/-- Unfolding characterization of `IsSymmMultiset`. -/
theorem isSymmMultiset_def (S : Multiset Γ) : IsSymmMultiset S ↔ S.map Neg.neg = S :=
  by rfl

/-- The empty multiset `0` is symmetric. -/
@[simp]
theorem isSymmMultiset_zero : IsSymmMultiset (0 : Multiset Γ) :=
  Multiset.map_zero Neg.neg

/-- Mapping negation across a symmetric multiset returns the same multiset. -/
theorem IsSymmMultiset.map_neg {S : Multiset Γ} (hS : IsSymmMultiset S) :
    S.map Neg.neg = S :=
  hS

/-- Mapping `s ↦ f (-s)` over a symmetric multiset equals mapping `f` over `S`. -/
theorem IsSymmMultiset.map_neg_fun {M : Type*} {S : Multiset Γ} (hS : IsSymmMultiset S)
    (f : Γ → M) : (S.map fun s ↦ f (-s)) = S.map f := by
  simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map f) hS

/-- Membership in a symmetric multiset is invariant under negation. -/
theorem IsSymmMultiset.neg_mem_iff {S : Multiset Γ} (hS : IsSymmMultiset S) {s : Γ} :
    -s ∈ S ↔ s ∈ S := by
  constructor
  · intro hs
    have hmem : -(-s) ∈ S.map Neg.neg := Multiset.mem_map_of_mem Neg.neg hs
    rwa [neg_neg, hS.map_neg] at hmem
  · intro hs
    have hmem : -s ∈ S.map Neg.neg := Multiset.mem_map_of_mem Neg.neg hs
    rwa [hS.map_neg] at hmem

/-- Multiplicity characterization of symmetric multisets: `s` and `-s` have equal count in `S`
for every `s : Γ`. -/
theorem isSymmMultiset_iff_count [DecidableEq Γ] {S : Multiset Γ} :
    IsSymmMultiset S ↔ ∀ s : Γ, S.count (-s) = S.count s := by
  rw [isSymmMultiset_def, Multiset.ext]
  refine forall_congr' fun s ↦ ?_
  have hcnt : (S.map Neg.neg).count (-(-s)) = S.count (-s) :=
    Multiset.count_map_eq_count' Neg.neg S neg_injective (-s)
  rw [neg_neg] at hcnt
  rw [hcnt]

/-- In a symmetric multiset `S`, `-s` and `s` occur with the same multiplicity. -/
theorem IsSymmMultiset.count_neg [DecidableEq Γ] {S : Multiset Γ} (hS : IsSymmMultiset S)
    (s : Γ) : S.count (-s) = S.count s :=
  isSymmMultiset_iff_count.mp hS s

/-- Pushing a symmetric multiset forward along an additive group homomorphism preserves
symmetry. -/
theorem IsSymmMultiset.map_addMonoidHom {Γ' : Type*} [AddCommGroup Γ'] {S : Multiset Γ}
    (hS : IsSymmMultiset S) (f : Γ →+ Γ') : IsSymmMultiset (S.map f) := by
  rw [isSymmMultiset_def, Multiset.map_map]
  have hcomp : (Neg.neg ∘ f : Γ → Γ') = f ∘ Neg.neg := funext fun x ↦ (f.map_neg x).symm
  rw [hcomp, ← Multiset.map_map, hS.map_neg]

/-- The sum of two symmetric multisets is symmetric. -/
theorem IsSymmMultiset.add {S T : Multiset Γ} (hS : IsSymmMultiset S) (hT : IsSymmMultiset T) :
    IsSymmMultiset (S + T) := by
  rw [isSymmMultiset_def, Multiset.map_add, hS.map_neg, hT.map_neg]

/-- Standing validity predicate for an input Cayley generator multiset `S` on `Γ`:
`S` is nonempty (`S ≠ 0`), symmetric (`IsSymmMultiset S`), and loopless (`0 ∉ S`). -/
@[expose] def IsValidCayleyMultiset (S : Multiset Γ) : Prop :=
  S ≠ 0 ∧ IsSymmMultiset S ∧ (0 : Γ) ∉ S

/-- Unfolding characterization of `IsValidCayleyMultiset`. -/
theorem isValidCayleyMultiset_def (S : Multiset Γ) :
    IsValidCayleyMultiset S ↔ S ≠ 0 ∧ IsSymmMultiset S ∧ (0 : Γ) ∉ S :=
  by rfl

/-- A valid Cayley generator multiset is nonempty (`S ≠ 0`). -/
theorem IsValidCayleyMultiset.ne_zero {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    S ≠ 0 :=
  hS.1

/-- A valid Cayley generator multiset has positive total cardinality (degree). -/
theorem IsValidCayleyMultiset.card_pos {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    0 < S.card :=
  Multiset.card_pos.mpr hS.ne_zero

/-- A valid Cayley generator multiset contains at least one generator element. -/
theorem IsValidCayleyMultiset.exists_mem {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    ∃ s, s ∈ S :=
  Multiset.exists_mem_of_ne_zero hS.ne_zero

/-- A valid Cayley generator multiset is symmetric under negation. -/
theorem IsValidCayleyMultiset.symm {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    IsSymmMultiset S :=
  hS.2.1

/-- A valid Cayley generator multiset does not contain `0`. -/
theorem IsValidCayleyMultiset.zero_notMem {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    (0 : Γ) ∉ S :=
  hS.2.2

/-- Every element of a valid Cayley generator multiset is nonzero. -/
theorem IsValidCayleyMultiset.ne_zero_of_mem {S : Multiset Γ} (hS : IsValidCayleyMultiset S)
    {s : Γ} (hs : s ∈ S) : s ≠ 0 :=
  fun h ↦ hS.zero_notMem (h ▸ hs)

/-- Any additive Abelian group admitting a valid Cayley generator multiset is nontrivial. -/
theorem IsValidCayleyMultiset.nontrivial {S : Multiset Γ} (hS : IsValidCayleyMultiset S) :
    Nontrivial Γ := by
  obtain ⟨s, hs⟩ := hS.exists_mem
  exact ⟨⟨s, 0, hS.ne_zero_of_mem hs⟩⟩

end SymmetricMultiset

end Papers.arxiv_2609_05368
