module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Surace, "Reconstruction of finite
   Quasi-Probability and Probability from Principles: The Role of Syntactic Locality",
   arXiv:2602.12334 (v1), https://arxiv.org/abs/2602.12334v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12334.Principles

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/-!
# Pre-Probabilities, Pre-Probability Mappings, and Additive Gauge Functions

This module defines the core pre-probabilistic notions introduced in Section VI of Jacopo Surace,
*Reconstruction of finite Quasi-Probability and Probability from Principles: The Role of Syntactic
Locality* (`arXiv:2602.12334v1`), together with their basic algebraic properties:

1. **Pre-probabilities (`IsPreProbability`)**: complex-valued functions `R : L → ℂ` on a Boolean
   universe satisfying additivity over finite sets of atoms, `R ⊥ = 0`, and `R sᶜ = R ⊤ - R s`.
   On finite Boolean algebras, `IsPreProbability L R` is shown equivalent to finite additivity on
   disjoint joins (`IsAdditiveValuation L R`).
2. **Pre-probability mappings (`IsPreProbabilityMapping`)**: bijections `ϕ : ℂ → ℂ` that transform
   every admissible universal valuation `V` across all finite syntactic universes into a
   pre-probability `ϕ ∘ V`.
3. **Additive gauge reparametrisations (`IsAFunction`)**: bijections `a : ℂ → ℂ` satisfying Cauchy's
   functional equation `a (x + y) = a x + a y`, together with `ℚ`-linearity and stability of
   pre-probabilities under composition with `a`-functions.

## Main declarations

- `Papers.arxiv_2602_12334.IsPreProbability`
- `Papers.arxiv_2602_12334.isPreProbability_iff_isAdditiveValuation`
- `Papers.arxiv_2602_12334.IsPreProbability.restrict`
- `Papers.arxiv_2602_12334.IsPreProbabilityMapping`
- `Papers.arxiv_2602_12334.IsAFunction`
- `Papers.arxiv_2602_12334.IsAFunction.qLinear`
- `Papers.arxiv_2602_12334.IsPreProbability.comp_aFunction`

## Source correspondence

- Jacopo Surace, *"Reconstruction of finite Quasi-Probability and Probability from Principles:
  The Role of Syntactic Locality"*, `arXiv:2602.12334v1`
  (`main.tex`):
  - Section VI (`Pre-probabilities`, Theorem 1, lines 883–898):
    `IsPreProbability`, `IsPreProbabilityMapping`, `isPreProbability_iff_isAdditiveValuation`.
  - Section VI (Lemma 2, lines 909–915) and Appendix B.2 (lines 2568–2579): `IsAFunction`,
    `IsAFunction.qLinear`, `IsPreProbability.comp_aFunction`.
-/

public section

namespace Papers.arxiv_2602_12334

universe u v

/-! ### Pre-probabilities -/

section PreProbabilities

/-- A pre-probability on a Boolean algebra `L`: a function `R : L → ℂ` that sums over finite sets
of atoms, vanishes at `⊥`, and satisfies `R sᶜ = R ⊤ - R s`. -/
structure IsPreProbability (L : Type u) [BooleanAlgebra L] (R : L → ℂ) : Prop where
  /-- Additivity on joins of finite sets of distinct atoms. -/
  map_sup_atoms : ∀ I : Finset {a : L // IsAtom a}, R (I.sup Subtype.val) = ∑ a ∈ I, R a.1
  /-- Vanishing on the bottom statement `⊥`. -/
  map_bot : R ⊥ = 0
  /-- Complement law `R (¬ s) = R ⊤ - R s`. -/
  map_compl : ∀ s : L, R sᶜ = R ⊤ - R s

/-- Every finitely additive valuation on a Boolean algebra is a pre-probability. -/
theorem IsAdditiveValuation.isPreProbability {L : Type u} [BooleanAlgebra L]
    {R : L → ℂ} (hR : IsAdditiveValuation L R) : IsPreProbability L R where
  map_sup_atoms I := by
    refine isAdditiveValuation_finset_sup hR I Subtype.val ?_
    intro a _ b _ hab
    exact a.2.disjoint_of_ne b.2 fun h ↦ hab (Subtype.ext h)
  map_bot := hR.1
  map_compl s := isAdditiveValuation_compl hR s

/-- Every pre-probability on a well-founded (in particular finite) Boolean algebra is finitely
additive on disjoint joins. -/
theorem IsPreProbability.isAdditiveValuation {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {R : L → ℂ} (hR : IsPreProbability L R) : IsAdditiveValuation L R := by
  classical
  refine ⟨hR.map_bot, fun {s t} hst ↦ ?_⟩
  have hsup : BooleanAlgebra.atomsBelow (s ⊔ t) =
      BooleanAlgebra.atomsBelow s ∪ BooleanAlgebra.atomsBelow t := by
    ext a
    simp only [BooleanAlgebra.mem_atomsBelow, Finset.mem_union]
    exact BooleanAlgebra.isAtom_le_sup_iff a.2
  have hdisj : Disjoint (BooleanAlgebra.atomsBelow s) (BooleanAlgebra.atomsBelow t) := by
    rw [Finset.disjoint_left]
    intro a has hat
    rw [BooleanAlgebra.mem_atomsBelow] at has hat
    exact a.2.ne_bot (le_bot_iff.mp ((le_inf has hat).trans hst.le_bot))
  have hs : s = (BooleanAlgebra.atomsBelow s).sup Subtype.val :=
    (BooleanAlgebra.sup_atomsBelow s).symm
  have ht : t = (BooleanAlgebra.atomsBelow t).sup Subtype.val :=
    (BooleanAlgebra.sup_atomsBelow t).symm
  have hst_sup : s ⊔ t = (BooleanAlgebra.atomsBelow (s ⊔ t)).sup Subtype.val :=
    (BooleanAlgebra.sup_atomsBelow (s ⊔ t)).symm
  rw [hst_sup, hR.map_sup_atoms, hsup, Finset.sum_union hdisj,
    ← hR.map_sup_atoms, ← hs, ← hR.map_sup_atoms, ← ht]

/-- On a well-founded (in particular finite) Boolean algebra, `IsPreProbability L R` is equivalent
to `IsAdditiveValuation L R`. -/
theorem isPreProbability_iff_isAdditiveValuation {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    (R : L → ℂ) : IsPreProbability L R ↔ IsAdditiveValuation L R :=
  ⟨IsPreProbability.isAdditiveValuation, IsAdditiveValuation.isPreProbability⟩

/-- Finite additivity of a pre-probability on disjoint binary joins. -/
theorem IsPreProbability.map_sup_of_disjoint {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {R : L → ℂ} (hR : IsPreProbability L R) {s t : L} (hst : Disjoint s t) :
    R (s ⊔ t) = R s + R t :=
  hR.isAdditiveValuation.2 hst

/-- Finite additivity of a pre-probability over pairwise-disjoint finite families. -/
theorem IsPreProbability.finset_sup {L : Type u} [BooleanAlgebra L] [WellFoundedLT L]
    {R : L → ℂ} (hR : IsPreProbability L R) {ι : Type*} (I : Finset ι) (f : ι → L)
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    R (I.sup f) = ∑ i ∈ I, R (f i) :=
  isAdditiveValuation_finset_sup hR.isAdditiveValuation I f hdisj

/-- Restriction of a pre-probability on a finite Boolean universe `L` to any syntactic
sub-universe `S : SyntacticSubuniverse L` is again a pre-probability. -/
theorem IsPreProbability.restrict {L : Type u} [BooleanAlgebra L] [Finite L]
    {R : L → ℂ} (hR : IsPreProbability L R) (S : SyntacticSubuniverse L) :
    IsPreProbability S (fun x : S ↦ R x.1) := by
  refine IsAdditiveValuation.isPreProbability ⟨hR.map_bot, fun {x y} hxy ↦ ?_⟩
  exact hR.map_sup_of_disjoint (disjoint_iff.mpr (congrArg Subtype.val hxy.eq_bot))

/-- Transport of a pre-probability along a Boolean order isomorphism `e : L₁ ≃o L₂`. -/
theorem IsPreProbability.comp_orderIso {L₁ : Type u} {L₂ : Type v}
    [BooleanAlgebra L₁] [BooleanAlgebra L₂] [WellFoundedLT L₂]
    {R : L₂ → ℂ} (hR : IsPreProbability L₂ R) (e : L₁ ≃o L₂) :
    IsPreProbability L₁ (R ∘ e) := by
  refine IsAdditiveValuation.isPreProbability ⟨?_, fun {s t} hst ↦ ?_⟩
  · change R (e ⊥) = 0
    rw [OrderIso.map_bot e, hR.map_bot]
  · change R (e (s ⊔ t)) = R (e s) + R (e t)
    rw [OrderIso.map_sup e]
    exact hR.map_sup_of_disjoint
      (disjoint_iff.mpr (by rw [← OrderIso.map_inf e, hst.eq_bot, OrderIso.map_bot e]))

end PreProbabilities

/-! ### Pre-probability mappings and `a`-functions -/

section MappingsAndAFunctions

/-- A pre-probability mapping for a valuation system `sys`: a bijection `ϕ : ℂ → ℂ` such that
`ϕ ∘ V` is a pre-probability for every finite syntactic universe `L` and every admissible
valuation `V ∈ sys.admissible L`. -/
@[expose]
def IsPreProbabilityMapping (sys : ValuationSystem.{u}) (ϕ : ℂ → ℂ) : Prop :=
  Function.Bijective ϕ ∧
    ∀ (L : Type u) [BooleanAlgebra L] [Finite L] (V : L → ℂ),
      V ∈ sys.admissible L → IsPreProbability L (ϕ ∘ V)

/-- An `a`-function (additive gauge reparametrisation): a bijection `a : ℂ → ℂ` satisfying Cauchy's
functional equation `a (x + y) = a x + a y`. -/
@[expose]
def IsAFunction (a : ℂ → ℂ) : Prop :=
  Function.Bijective a ∧ ∀ x y : ℂ, a (x + y) = a x + a y

/-- The identity map is an `a`-function. -/
theorem isAFunction_id : IsAFunction id :=
  ⟨Function.bijective_id, fun _ _ ↦ rfl⟩

/-- Composition of two `a`-functions is an `a`-function. -/
theorem IsAFunction.comp {a₁ a₂ : ℂ → ℂ} (h₁ : IsAFunction a₁) (h₂ : IsAFunction a₂) :
    IsAFunction (a₁ ∘ a₂) :=
  ⟨h₁.1.comp h₂.1, fun x y ↦ by simp only [Function.comp_apply, h₂.2, h₁.2]⟩

/-- Every `a`-function promotes to an additive equivalence `ℂ ≃+ ℂ`. -/
@[expose]
noncomputable def IsAFunction.toAddEquiv {a : ℂ → ℂ} (ha : IsAFunction a) : ℂ ≃+ ℂ :=
  AddEquiv.ofBijective (AddMonoidHom.mk' a ha.2) ha.1

@[simp]
theorem IsAFunction.coe_toAddEquiv {a : ℂ → ℂ} (ha : IsAFunction a) :
    (ha.toAddEquiv : ℂ → ℂ) = a := rfl

/-- The inverse of an `a`-function is an `a`-function. -/
theorem IsAFunction.symm {a : ℂ → ℂ} (ha : IsAFunction a) :
    IsAFunction (ha.toAddEquiv.symm : ℂ → ℂ) :=
  ⟨ha.toAddEquiv.symm.bijective, fun x y ↦ ha.toAddEquiv.symm.map_add x y⟩

/-- Every additive equivalence `ℂ ≃+ ℂ` is an `a`-function. -/
theorem AddEquiv.isAFunction (e : ℂ ≃+ ℂ) : IsAFunction (e : ℂ → ℂ) :=
  ⟨e.bijective, fun x y ↦ e.map_add x y⟩

/-- Every `a`-function maps `0` to `0`. -/
theorem IsAFunction.map_zero {a : ℂ → ℂ} (ha : IsAFunction a) : a 0 = 0 :=
  ha.toAddEquiv.map_zero

/-- Every `a`-function preserves negation: `a (-x) = -a x`. -/
theorem IsAFunction.map_neg {a : ℂ → ℂ} (ha : IsAFunction a) (x : ℂ) : a (-x) = -a x :=
  ha.toAddEquiv.map_neg x

/-- Every `a`-function preserves subtraction: `a (x - y) = a x - a y`. -/
theorem IsAFunction.map_sub {a : ℂ → ℂ} (ha : IsAFunction a) (x y : ℂ) : a (x - y) = a x - a y :=
  ha.toAddEquiv.map_sub x y

/-- Every `a`-function is `ℚ`-linear (`a (q * z) = q * a z` for all `q : ℚ` and `z : ℂ`). -/
theorem IsAFunction.qLinear {a : ℂ → ℂ} (ha : IsAFunction a) (q : ℚ) (z : ℂ) :
    a ((q : ℂ) * z) = (q : ℂ) * a z := by
  have hnat : ∀ (n : ℕ) (w : ℂ), a ((n : ℂ) * w) = (n : ℂ) * a w := fun n w ↦ by
    induction n with
    | zero => simp [ha.map_zero]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, ha.2, ih, add_mul, one_mul]
  have hint : ∀ (m : ℤ) (w : ℂ), a ((m : ℂ) * w) = (m : ℂ) * a w := fun m w ↦ by
    cases m with
    | ofNat n => simpa using hnat n w
    | negSucc n =>
      push_cast
      rw [neg_mul, ha.map_neg, add_mul, one_mul, ha.2, hnat n w]
      ring
  have hden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hinv : a ((q.den : ℂ)⁻¹ * z) = (q.den : ℂ)⁻¹ * a z := by
    have h := hnat q.den ((q.den : ℂ)⁻¹ * z)
    rw [← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul] at h
    exact (eq_inv_mul_iff_mul_eq₀ hden_ne).mpr h.symm
  rw [Rat.cast_def, div_eq_mul_inv, mul_assoc, hint q.num, hinv, ← mul_assoc]

/-- Composition with an `a`-function preserves pre-probabilities. -/
theorem IsPreProbability.comp_aFunction {L : Type u} [BooleanAlgebra L]
    {R : L → ℂ} (hR : IsPreProbability L R) {a : ℂ → ℂ} (ha : IsAFunction a) :
    IsPreProbability L (a ∘ R) where
  map_sup_atoms I := by
    simp only [Function.comp_apply, hR.map_sup_atoms]
    exact map_sum ha.toAddEquiv (fun x ↦ R x.1) I
  map_bot := by
    simp only [Function.comp_apply, hR.map_bot, ha.map_zero]
  map_compl s := by
    simp only [Function.comp_apply, hR.map_compl, ha.map_sub]

end MappingsAndAFunctions

end Papers.arxiv_2602_12334
