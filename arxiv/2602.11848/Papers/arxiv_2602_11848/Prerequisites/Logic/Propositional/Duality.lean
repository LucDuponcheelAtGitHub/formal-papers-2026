/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pelle Brooke Borgeke,
   "PBNF-transform as a formulation of Propositional Calculus, II",
   arXiv:2602.11848 (v1), https://arxiv.org/abs/2602.11848v1.
   Original paper copyright (c) 2026 Pelle Brooke Borgeke, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm

/-!
# Klein Four-Group Boolean Duality Transformations and Negacyclic Roots of Complementation

Develops the additive Klein four-group action `(a, b) ↦ (x ↦ f (x + a · 1) + b)` of
`ZMod 2 × ZMod 2` on Boolean functions `(σ → ZMod 2) → ZMod 2`, its output-complementation,
input-pullback, and Church / De Morgan dual specializations, the algebraic intertwining laws for
Boolean conjunction, join, negation, NAND, NOR, exclusive-or, and equivalence, compatibility with
multivariate Algebraic Normal Form (`BooleanFunction.anfPoly`) under `Xᵢ ↦ Xᵢ + 1`, the
impossibility of unary functional square roots of negation on `ZMod 2` and `Bool`, and the
higher-dimensional twisted negacyclic shift bijections on `Fin (m + 1) → ZMod 2` furnishing
`(m + 1)`-th functional roots of simultaneous complementation. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `BooleanFunction.boolDualityTransform`, `BooleanFunction.boolOutputCompl`,
  `BooleanFunction.boolInputPullback`, `BooleanFunction.boolChurchDual`: Klein four-group duality
  action on `(σ → ZMod 2) → ZMod 2` and its canonical specializations.
* `BooleanFunction.instVAddBoolDualityTransform`,
  `BooleanFunction.instAddActionBoolDualityTransform`: additive `ZMod 2 × ZMod 2` group action on
  `(σ → ZMod 2) → ZMod 2`.
* `BooleanFunction.boolInputPullbackRingEquiv`: self-inverse Boolean ring automorphism induced by
  simultaneous input complementation.
* `BooleanFunction.polyInputPullback`: multivariate polynomial input pullback `Xᵢ ↦ Xᵢ + 1` in
  `MvPolynomial σ (ZMod 2)`.
* `BooleanFunction.negacyclicShift`, `BooleanFunction.negacyclicShiftEquiv`: twisted negacyclic
  shift bijection on `Fin (m + 1) → ZMod 2`.

## Main results

* `BooleanFunction.boolDualityTransform_eq_self_forall_iff` and
  `BooleanFunction.boolInputPullback_eq_self_of_isEmpty`: faithfulness of the Klein four-group
  duality action for nonempty index types and sharpness when `σ` is empty.
* `BooleanFunction.boolChurchDual_mul`, `BooleanFunction.boolChurchDual_boolJoin`,
  `BooleanFunction.boolChurchDual_add_one`, `BooleanFunction.boolChurchDual_mul_add_one`,
  `BooleanFunction.boolChurchDual_boolJoin_add_one`, `BooleanFunction.boolChurchDual_add`,
  `BooleanFunction.boolChurchDual_add_add_one`: De Morgan and Boolean connective intertwining laws.
* `BooleanFunction.IsMultilinearPoly.polyInputPullback`, `BooleanFunction.anfPoly_add_one`,
  `BooleanFunction.anfPoly_boolOutputCompl`, `BooleanFunction.anfPoly_boolInputPullback`,
  `BooleanFunction.anfPoly_boolChurchDual`: preservation of multilinearity and Algebraic Normal
  Form transformation laws under duality.
* `BooleanFunction.not_exists_unary_sq_root_neg`, `BooleanFunction.not_exists_unary_sq_root_not`,
  `BooleanFunction.iterate_succ_negacyclicShift_eq_add_one`,
  `BooleanFunction.iterate_two_mul_succ_negacyclicShift`,
  `BooleanFunction.iterate_negacyclicShift_one_ne_self`,
  `BooleanFunction.iterate_negacyclicShift_two_zero_ne_zero`: unary square-root impossibility and
  higher-dimensional negacyclic `(m + 1)`-th functional roots of complementation with concrete
  minimal-period cycles for `m = 1` and `m = 2`.

## References

* E. L. Post, *The Two-Valued Iterative Systems of Mathematical Logic* (AM-5), Princeton
  University Press, 1942, ISBN 978-1-4008-8236-6, `doi:10.1515/9781400882366`.
* H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Academic Press / Elsevier,
  2001, ISBN 978-0-12-238452-3, `doi:10.1016/c2009-0-22107-6`.

## Tags

Boolean functions, Klein four-group, De Morgan duality, Algebraic Normal Form, negacyclic shift
-/

public section

namespace BooleanFunction

/-! ### Klein Four-Group Duality Action and Specializations -/

section DualityAction

variable {σ : Type*}

/-- Klein four-group duality transformation `(a, b) ∈ ZMod 2 × ZMod 2` acting on a Boolean function
`f : (σ → ZMod 2) → ZMod 2` by `x ↦ f (fun i ↦ x i + a.1) + a.2`. -/
@[expose] def boolDualityTransform (a : ZMod 2 × ZMod 2) (f : (σ → ZMod 2) → ZMod 2) :
    (σ → ZMod 2) → ZMod 2 :=
  fun x ↦ f (fun i ↦ x i + a.1) + a.2

lemma boolDualityTransform_def (a : ZMod 2 × ZMod 2) (f : (σ → ZMod 2) → ZMod 2) :
    boolDualityTransform a f = fun x ↦ f (fun i ↦ x i + a.1) + a.2 := rfl

@[simp, grind =] lemma boolDualityTransform_apply (a : ZMod 2 × ZMod 2)
    (f : (σ → ZMod 2) → ZMod 2) (x : σ → ZMod 2) :
    boolDualityTransform a f x = f (fun i ↦ x i + a.1) + a.2 := rfl

/-- Output complementation `x ↦ f x + 1`, obtained as `boolDualityTransform (0, 1) f`. -/
@[expose] def boolOutputCompl (f : (σ → ZMod 2) → ZMod 2) : (σ → ZMod 2) → ZMod 2 :=
  boolDualityTransform (0, 1) f

lemma boolOutputCompl_def (f : (σ → ZMod 2) → ZMod 2) :
    boolOutputCompl f = boolDualityTransform (0, 1) f := rfl

@[simp, grind =] lemma boolOutputCompl_apply (f : (σ → ZMod 2) → ZMod 2) (x : σ → ZMod 2) :
    boolOutputCompl f x = f x + 1 := by
  simp [boolOutputCompl_def]

/-- `BooleanFunction.boolOutputCompl` shifts `f` by `1` in the function ring. -/
lemma boolOutputCompl_eq_add_one (f : (σ → ZMod 2) → ZMod 2) :
    boolOutputCompl f = f + 1 := by
  ext x; simp

/-- Simultaneous input complementation (input pullback) `x ↦ f (fun i ↦ x i + 1)`, obtained as
`boolDualityTransform (1, 0) f`. -/
@[expose] def boolInputPullback (f : (σ → ZMod 2) → ZMod 2) : (σ → ZMod 2) → ZMod 2 :=
  boolDualityTransform (1, 0) f

lemma boolInputPullback_def (f : (σ → ZMod 2) → ZMod 2) :
    boolInputPullback f = boolDualityTransform (1, 0) f := rfl

@[simp, grind =] lemma boolInputPullback_apply (f : (σ → ZMod 2) → ZMod 2) (x : σ → ZMod 2) :
    boolInputPullback f x = f (fun i ↦ x i + 1) := by
  simp [boolInputPullback_def]

/-- Church / De Morgan dual `x ↦ f (fun i ↦ x i + 1) + 1`, obtained as
`boolDualityTransform (1, 1) f`. -/
@[expose] def boolChurchDual (f : (σ → ZMod 2) → ZMod 2) : (σ → ZMod 2) → ZMod 2 :=
  boolDualityTransform (1, 1) f

lemma boolChurchDual_def (f : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual f = boolDualityTransform (1, 1) f := rfl

@[simp, grind =] lemma boolChurchDual_apply (f : (σ → ZMod 2) → ZMod 2) (x : σ → ZMod 2) :
    boolChurchDual f x = f (fun i ↦ x i + 1) + 1 := by
  simp [boolChurchDual_def]

/-- `(0, 0)` acts as the identity transformation on `(σ → ZMod 2) → ZMod 2`. -/
@[simp, grind =] theorem boolDualityTransform_zero (f : (σ → ZMod 2) → ZMod 2) :
    boolDualityTransform 0 f = f := by
  ext x; simp

/-- Compatibility of `BooleanFunction.boolDualityTransform` with addition in `ZMod 2 × ZMod 2`. -/
theorem boolDualityTransform_add (a b : ZMod 2 × ZMod 2) (f : (σ → ZMod 2) → ZMod 2) :
    boolDualityTransform (a + b) f = boolDualityTransform a (boolDualityTransform b f) := by
  ext x
  simp only [boolDualityTransform_apply, Prod.fst_add, Prod.snd_add]
  have hx : (fun i ↦ x i + a.1 + b.1) = fun i ↦ x i + (a.1 + b.1) := by
    ext i; ring
  rw [hx]; ring

/-- Every element `a : ZMod 2 × ZMod 2` acts as an involution via `boolDualityTransform a`. -/
theorem boolDualityTransform_involutive (a : ZMod 2 × ZMod 2) :
    Function.Involutive (boolDualityTransform (σ := σ) a) := by
  intro f
  rw [← boolDualityTransform_add]
  have ha : a + a = 0 := by ext <;> exact CharTwo.add_self_eq_zero _
  rw [ha, boolDualityTransform_zero]

/-- Applying `boolDualityTransform a` twice recovers `f`. -/
@[simp, grind =] lemma boolDualityTransform_self (a : ZMod 2 × ZMod 2)
    (f : (σ → ZMod 2) → ZMod 2) :
    boolDualityTransform a (boolDualityTransform a f) = f :=
  boolDualityTransform_involutive a f

/-- Output complementation `BooleanFunction.boolOutputCompl` is involutive. -/
theorem boolOutputCompl_involutive : Function.Involutive (boolOutputCompl (σ := σ)) :=
  boolDualityTransform_involutive (0, 1)

/-- Applying `BooleanFunction.boolOutputCompl` twice recovers `f`. -/
@[simp, grind =] lemma boolOutputCompl_boolOutputCompl (f : (σ → ZMod 2) → ZMod 2) :
    boolOutputCompl (boolOutputCompl f) = f :=
  boolOutputCompl_involutive f

/-- Input pullback `BooleanFunction.boolInputPullback` is involutive. -/
theorem boolInputPullback_involutive : Function.Involutive (boolInputPullback (σ := σ)) :=
  boolDualityTransform_involutive (1, 0)

/-- Applying `BooleanFunction.boolInputPullback` twice recovers `f`. -/
@[simp, grind =] lemma boolInputPullback_boolInputPullback (f : (σ → ZMod 2) → ZMod 2) :
    boolInputPullback (boolInputPullback f) = f :=
  boolInputPullback_involutive f

/-- The Church / De Morgan dual `BooleanFunction.boolChurchDual` is involutive. -/
theorem boolChurchDual_involutive : Function.Involutive (boolChurchDual (σ := σ)) :=
  boolDualityTransform_involutive (1, 1)

/-- Applying `BooleanFunction.boolChurchDual` twice recovers `f`. -/
@[simp, grind =] lemma boolChurchDual_boolChurchDual (f : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (boolChurchDual f) = f :=
  boolChurchDual_involutive f

/-- The Church / De Morgan dual factors as output complementation after input pullback. -/
lemma boolChurchDual_eq_boolOutputCompl_boolInputPullback (f : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual f = boolOutputCompl (boolInputPullback f) := by
  ext x; simp

/-- The Church / De Morgan dual factors as input pullback after output complementation. -/
lemma boolChurchDual_eq_boolInputPullback_boolOutputCompl (f : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual f = boolInputPullback (boolOutputCompl f) := by
  ext x; simp

/-- Scalar `VAdd` instance equipping `(σ → ZMod 2) → ZMod 2` with `boolDualityTransform`. -/
instance instVAddBoolDualityTransform :
    VAdd (ZMod 2 × ZMod 2) ((σ → ZMod 2) → ZMod 2) where
  vadd := boolDualityTransform

lemma vadd_boolDualityTransform_def (a : ZMod 2 × ZMod 2) (f : (σ → ZMod 2) → ZMod 2) :
    a +ᵥ f = boolDualityTransform a f := rfl

/-- Additive Klein four-group action of `ZMod 2 × ZMod 2` on `(σ → ZMod 2) → ZMod 2`. -/
instance instAddActionBoolDualityTransform :
    AddAction (ZMod 2 × ZMod 2) ((σ → ZMod 2) → ZMod 2) where
  zero_vadd := boolDualityTransform_zero
  add_vadd := boolDualityTransform_add

/-- Faithfulness of the `ZMod 2 × ZMod 2` duality action when `σ` is nonempty: `a` fixes every
Boolean function `(σ → ZMod 2) → ZMod 2` if and only if `a = 0`. -/
theorem boolDualityTransform_eq_self_forall_iff [Nonempty σ] {a : ZMod 2 × ZMod 2} :
    (∀ f : (σ → ZMod 2) → ZMod 2, boolDualityTransform a f = f) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha f ↦ ha ▸ boolDualityTransform_zero f⟩
  have h2 : a.2 = 0 := by
    have h0 := congr_fun (h 0) 0
    simpa using h0
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have h1 : a.1 = 0 := by
    have hi := congr_fun (h fun x ↦ x i₀) 0
    simpa [h2] using hi
  exact Prod.ext h1 h2

/-- Sharpness of `[Nonempty σ]` in `boolDualityTransform_eq_self_forall_iff`: when `σ` is empty,
`boolInputPullback` (`a = (1, 0) ≠ 0`) acts trivially on `(σ → ZMod 2) → ZMod 2`. -/
lemma boolInputPullback_eq_self_of_isEmpty [IsEmpty σ] (f : (σ → ZMod 2) → ZMod 2) :
    boolInputPullback f = f := by
  ext x
  rw [boolInputPullback_apply]
  exact congrArg f (Subsingleton.elim _ _)

end DualityAction

/-! ### De Morgan Duality Identities and Input-Pullback Ring Automorphism -/

section AlgebraicDuality

variable {σ : Type*}

/-- De Morgan law: the Church dual turns pointwise conjunction `f * g` into `boolJoin`. -/
theorem boolChurchDual_mul (f g : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (f * g) = boolJoin (boolChurchDual f) (boolChurchDual g) := by
  ext x
  rw [boolJoin_eq_compl_mul_compl]
  simp only [boolChurchDual_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply, add_one_add_one]

/-- De Morgan law: the Church dual turns `boolJoin f g` into pointwise conjunction. -/
theorem boolChurchDual_boolJoin (f g : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (boolJoin f g) = boolChurchDual f * boolChurchDual g := by
  apply boolChurchDual_involutive.injective
  rw [boolChurchDual_boolChurchDual, boolChurchDual_mul, boolChurchDual_boolChurchDual,
    boolChurchDual_boolChurchDual]

/-- The Church dual commutes with output negation `· + 1`. -/
theorem boolChurchDual_add_one (f : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (f + 1) = boolChurchDual f + 1 := by
  ext x; simp

/-- The Church dual intertwines NAND (`f * g + 1`) with NOR (`boolJoin ... + 1`). -/
theorem boolChurchDual_mul_add_one (f g : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (f * g + 1) = boolJoin (boolChurchDual f) (boolChurchDual g) + 1 := by
  rw [boolChurchDual_add_one, boolChurchDual_mul]

/-- The Church dual intertwines NOR (`boolJoin f g + 1`) with NAND (`· * · + 1`). -/
theorem boolChurchDual_boolJoin_add_one (f g : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (boolJoin f g + 1) = boolChurchDual f * boolChurchDual g + 1 := by
  rw [boolChurchDual_add_one, boolChurchDual_boolJoin]

/-- The Church dual sends exclusive-or `f + g` to equivalence
`boolChurchDual f + boolChurchDual g + 1`. -/
theorem boolChurchDual_add (f g : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (f + g) = boolChurchDual f + boolChurchDual g + 1 := by
  ext x
  simp only [boolChurchDual_apply, Pi.add_apply, Pi.one_apply]
  have hchar : ∀ u v : ZMod 2, u + v + 1 = (u + 1) + (v + 1) + 1 := by decide
  exact hchar _ _

/-- The Church dual sends equivalence `f + g + 1` to exclusive-or
`boolChurchDual f + boolChurchDual g`. -/
theorem boolChurchDual_add_add_one (f g : (σ → ZMod 2) → ZMod 2) :
    boolChurchDual (f + g + 1) = boolChurchDual f + boolChurchDual g := by
  rw [boolChurchDual_add_one, boolChurchDual_add, add_one_add_one]

/-- Self-inverse Boolean ring automorphism induced by simultaneous input complementation
`BooleanFunction.boolInputPullback`. -/
@[expose] def boolInputPullbackRingEquiv (σ : Type*) :
    ((σ → ZMod 2) → ZMod 2) ≃+* ((σ → ZMod 2) → ZMod 2) where
  toFun := boolInputPullback
  invFun := boolInputPullback
  left_inv := boolInputPullback_involutive
  right_inv := boolInputPullback_involutive
  map_mul' f g := by ext x; simp
  map_add' f g := by ext x; simp

lemma boolInputPullbackRingEquiv_def (σ : Type*) :
    (boolInputPullbackRingEquiv σ).toEquiv =
      ⟨boolInputPullback, boolInputPullback, boolInputPullback_involutive,
        boolInputPullback_involutive⟩ := rfl

@[simp, grind =] lemma boolInputPullbackRingEquiv_apply (f : (σ → ZMod 2) → ZMod 2) :
    boolInputPullbackRingEquiv σ f = boolInputPullback f := rfl

@[simp, grind =] lemma boolInputPullbackRingEquiv_symm_apply (f : (σ → ZMod 2) → ZMod 2) :
    (boolInputPullbackRingEquiv σ).symm f = boolInputPullback f := rfl

end AlgebraicDuality

/-! ### Compatibility with Algebraic Normal Form (`anfPoly`) -/

section ANFCompatibility

section GeneralPolyPullback

variable {σ : Type*}

private lemma isMultilinearPoly_zero' : IsMultilinearPoly (0 : MvPolynomial σ (ZMod 2)) := by
  simp [isMultilinearPoly_iff]

private lemma isMultilinearPoly_one' : IsMultilinearPoly (1 : MvPolynomial σ (ZMod 2)) := by
  simp [isMultilinearPoly_iff, MvPolynomial.support_one]

private lemma isMultilinearPoly_add' {p q : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q) : IsMultilinearPoly (p + q) := by
  classical
  rw [isMultilinearPoly_iff] at hp hq ⊢
  intro m hm i
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hp m h i) (fun h ↦ hq m h i)

private lemma isMultilinearPoly_C_mul' {c : ZMod 2} {p : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) : IsMultilinearPoly (MvPolynomial.C c * p) := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
  · rw [map_zero, zero_mul]; exact isMultilinearPoly_zero'
  · rw [map_one, one_mul]; exact hp

private lemma isMultilinearPoly_sum' {α : Type*} (s : Finset α)
    (f : α → MvPolynomial σ (ZMod 2)) (hf : ∀ a ∈ s, IsMultilinearPoly (f a)) :
    IsMultilinearPoly (∑ a ∈ s, f a) :=
  Finset.sum_induction f IsMultilinearPoly (fun _ _ ↦ isMultilinearPoly_add')
    isMultilinearPoly_zero' hf

private lemma prod_X_eq_monomial' (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finset_sum_single_apply' [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

private lemma isMultilinearPoly_prod_X' (S : Finset σ) :
    IsMultilinearPoly (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) := by
  classical
  rw [prod_X_eq_monomial', isMultilinearPoly_iff]
  intro m hm i
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq; rw [finset_sum_single_apply']; split_ifs <;> omega

/-- Multivariate polynomial input pullback substituting `X i ↦ X i + 1` in
`MvPolynomial σ (ZMod 2)`. -/
@[expose] noncomputable def polyInputPullback (p : MvPolynomial σ (ZMod 2)) :
    MvPolynomial σ (ZMod 2) :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + 1) p

lemma polyInputPullback_def (p : MvPolynomial σ (ZMod 2)) :
    polyInputPullback p = MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + 1) p := rfl

/-- Evaluating `BooleanFunction.polyInputPullback p` at `x` evaluates `p` at `fun i ↦ x i + 1`. -/
@[simp, grind =] theorem eval_polyInputPullback (p : MvPolynomial σ (ZMod 2))
    (x : σ → ZMod 2) :
    MvPolynomial.eval x (polyInputPullback p) = MvPolynomial.eval (fun i ↦ x i + 1) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyInputPullback_def]
  | add p q hp hq =>
    simp only [polyInputPullback_def, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyInputPullback_def, map_mul, MvPolynomial.aeval_X, map_add, map_one,
      MvPolynomial.eval_X] at hp ⊢
    rw [hp]

/-- Polynomial input pullback `X i ↦ X i + 1` over `ZMod 2` is involutive. -/
theorem polyInputPullback_involutive :
    Function.Involutive (polyInputPullback (σ := σ)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyInputPullback_def]
  | add p q hp hq =>
    simp only [polyInputPullback_def, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyInputPullback_def, map_mul, MvPolynomial.aeval_X, map_add, map_one] at hp ⊢
    have h11 : (1 : MvPolynomial σ (ZMod 2)) + 1 = 0 := by
      rw [← map_one MvPolynomial.C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
    rw [hp, add_assoc, h11, add_zero]

/-- Applying `BooleanFunction.polyInputPullback` twice recovers `p`. -/
@[simp, grind =] lemma polyInputPullback_polyInputPullback (p : MvPolynomial σ (ZMod 2)) :
    polyInputPullback (polyInputPullback p) = p :=
  polyInputPullback_involutive p

/-- Expansion of shifted linear factors `∏ i ∈ S, (X i + 1)` into the sum of all squarefree
subproducts over `S.powerset`. -/
theorem prod_X_add_one_eq_sum_powerset (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i + 1 : MvPolynomial σ (ZMod 2))) =
      ∑ T ∈ S.powerset, ∏ i ∈ T, MvPolynomial.X i := by
  simpa [add_comm] using
    Finset.prod_one_add (f := fun i ↦ (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) S

/-- Action of `BooleanFunction.polyInputPullback` on a squarefree monomial `∏ i ∈ S, X i`. -/
theorem polyInputPullback_prod_X (S : Finset σ) :
    polyInputPullback (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) =
      ∑ T ∈ S.powerset, ∏ i ∈ T, MvPolynomial.X i := by
  rw [polyInputPullback_def, map_prod, ← prod_X_add_one_eq_sum_powerset]
  exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.aeval_X _ i

/-- Polynomial input pullback `X i ↦ X i + 1` preserves multilinearity over `ZMod 2`. -/
theorem IsMultilinearPoly.polyInputPullback {p : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) : IsMultilinearPoly (BooleanFunction.polyInputPullback p) := by
  rw [isMultilinearPoly_iff] at hp
  -- Step 1: Write the multilinear polynomial `p` as a `ZMod 2`-linear combination of squarefree
  -- products `∏ i ∈ m.support, X i`.
  have hp_eq : p = ∑ m ∈ p.support,
      MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hi_le : m i ≤ 1 := hp m hm i
    have hi_eq : m i = 1 := by omega
    rw [hi_eq, pow_one]
  -- Step 2: Expand `polyInputPullback` termwise into sums of squarefree monomials.
  have hpull : BooleanFunction.polyInputPullback p = ∑ m ∈ p.support,
      MvPolynomial.C (p.coeff m) * ∑ T ∈ m.support.powerset, ∏ i ∈ T, MvPolynomial.X i := by
    conv_lhs => rw [hp_eq]
    rw [polyInputPullback_def, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← polyInputPullback_def,
      polyInputPullback_prod_X]
  rw [hpull]
  exact isMultilinearPoly_sum' p.support _ fun m _ ↦
    isMultilinearPoly_C_mul' (isMultilinearPoly_sum' m.support.powerset _ fun T _ ↦
      isMultilinearPoly_prod_X' T)

end GeneralPolyPullback

section FiniteANFCompatibility

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Adding `1` to the output of `f` adds `1` to its Algebraic Normal Form `anfPoly f`. -/
theorem anfPoly_add_one (f : (σ → ZMod 2) → ZMod 2) :
    anfPoly (fun x ↦ f x + 1) = anfPoly f + 1 := by
  refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _)
    (isMultilinearPoly_add' (isMultilinearPoly_anfPoly f) isMultilinearPoly_one') fun x ↦ ?_
  rw [eval_anfPoly, map_add, eval_anfPoly, map_one]

/-- Output complementation `boolOutputCompl` adds `1` to `anfPoly f`. -/
@[simp, grind =] theorem anfPoly_boolOutputCompl (f : (σ → ZMod 2) → ZMod 2) :
    anfPoly (boolOutputCompl f) = anfPoly f + 1 := by
  have h : boolOutputCompl f = fun x ↦ f x + 1 := funext (boolOutputCompl_apply f)
  rw [h, anfPoly_add_one]

/-- The Algebraic Normal Form of `boolInputPullback f` equals `polyInputPullback (anfPoly f)`. -/
@[simp, grind =] theorem anfPoly_boolInputPullback (f : (σ → ZMod 2) → ZMod 2) :
    anfPoly (boolInputPullback f) = polyInputPullback (anfPoly f) := by
  refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _)
    (isMultilinearPoly_anfPoly f).polyInputPullback fun x ↦ ?_
  rw [eval_anfPoly, eval_polyInputPullback, eval_anfPoly, boolInputPullback_apply]

/-- The Algebraic Normal Form of `boolChurchDual f` equals `polyInputPullback (anfPoly f) + 1`. -/
@[simp, grind =] theorem anfPoly_boolChurchDual (f : (σ → ZMod 2) → ZMod 2) :
    anfPoly (boolChurchDual f) = polyInputPullback (anfPoly f) + 1 := by
  rw [boolChurchDual_eq_boolOutputCompl_boolInputPullback, anfPoly_boolOutputCompl,
    anfPoly_boolInputPullback]

end FiniteANFCompatibility

end ANFCompatibility

/-! ### Unary Square-Root Impossibility and Twisted Negacyclic Shifts -/

section NegacyclicRoots

/-- No unary function `f : ZMod 2 → ZMod 2` is a functional square root of negation `x ↦ x + 1`. -/
theorem not_exists_unary_sq_root_neg :
    ¬ ∃ f : ZMod 2 → ZMod 2, ∀ x : ZMod 2, f (f x) = x + 1 := by
  rintro ⟨f, hf⟩
  have h0 := hf 0
  have h1 := hf 1
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hcases (f 0) with hf0 | hf0 <;> rcases hcases (f 1) with hf1 | hf1 <;>
    simp_all [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Boolean variant: no unary function `f : Bool → Bool` satisfies `f (f b) = !b` for all `b`. -/
theorem not_exists_unary_sq_root_not :
    ¬ ∃ f : Bool → Bool, ∀ b : Bool, f (f b) = !b := by
  rintro ⟨f, hf⟩
  have ht := hf true
  have hff := hf false
  cases h1 : f true <;> cases h2 : f false <;> simp_all

/-- Twisted negacyclic shift on `Fin (m + 1) → ZMod 2`, sending `(x_0, ..., x_m)` to
`(x_m + 1, x_0, ..., x_{m-1})`. -/
@[expose] def negacyclicShift (m : ℕ) (x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  Fin.cons (x (Fin.last m) + 1) (Fin.init x)

lemma negacyclicShift_def (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    negacyclicShift m x = Fin.cons (x (Fin.last m) + 1) (Fin.init x) := rfl

@[simp, grind =] lemma negacyclicShift_zero (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    negacyclicShift m x 0 = x (Fin.last m) + 1 :=
  Fin.cons_zero _ _

@[simp, grind =] lemma negacyclicShift_succ (m : ℕ) (x : Fin (m + 1) → ZMod 2) (i : Fin m) :
    negacyclicShift m x i.succ = x i.castSucc :=
  Fin.cons_succ _ _ i

private lemma iterate_negacyclicShift_apply_of_le (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    ∀ {k : ℕ} (hk : k ≤ m + 1) (j : Fin (m + 1)),
      (negacyclicShift m)^[k] x j =
        if h : k ≤ j.val then x ⟨j.val - k, by omega⟩
        else x ⟨m + 1 + j.val - k, by omega⟩ + 1
  | 0, _, j => by simp
  | k + 1, hk, j => by
    rw [Function.iterate_succ_apply']
    cases j using Fin.cases with
    | zero =>
      rw [negacyclicShift_zero, iterate_negacyclicShift_apply_of_le m x (by omega) (Fin.last m)]
      have hlast : k ≤ (Fin.last m).val := by simp; omega
      have hzero : ¬ k + 1 ≤ (0 : Fin (m + 1)).val := by simp
      simp only [hlast, hzero, ↓reduceDIte]
      congr 2; ext; simp
    | succ i =>
      rw [negacyclicShift_succ, iterate_negacyclicShift_apply_of_le m x (by omega) i.castSucc]
      by_cases hi : k ≤ i.val
      · have hisucc : k + 1 ≤ i.succ.val := by simp [hi]
        have hicast : k ≤ i.castSucc.val := by simpa [Fin.val_castSucc] using hi
        simp only [hicast, hisucc, ↓reduceDIte]
        congr 1; ext; simp [Fin.val_castSucc]
      · have hisucc : ¬ k + 1 ≤ i.succ.val := by simp [hi]
        have hicast : ¬ k ≤ i.castSucc.val := by simpa [Fin.val_castSucc] using hi
        simp only [hicast, hisucc, ↓reduceDIte]
        congr 2; ext; simp [Fin.val_castSucc]; omega

/-- The `(m + 1)`-th iterate of `BooleanFunction.negacyclicShift m` is simultaneous coordinatewise
complementation `fun i ↦ x i + 1`. -/
theorem iterate_succ_negacyclicShift_eq_add_one (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    (negacyclicShift m)^[m + 1] x = fun i ↦ x i + 1 := by
  ext j
  have hj : ¬ m + 1 ≤ j.val := by omega
  rw [iterate_negacyclicShift_apply_of_le m x le_rfl j]
  simp only [hj, ↓reduceDIte]
  congr 2; ext; simp

/-- The `2 * (m + 1)`-th iterate of `BooleanFunction.negacyclicShift m` is the identity. -/
theorem iterate_two_mul_succ_negacyclicShift (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    (negacyclicShift m)^[2 * (m + 1)] x = x := by
  rw [two_mul, Function.iterate_add_apply, iterate_succ_negacyclicShift_eq_add_one,
    iterate_succ_negacyclicShift_eq_add_one]
  ext i; exact add_one_add_one (x i)

/-- Self-equivalence on `Fin (m + 1) → ZMod 2` bundled from `BooleanFunction.negacyclicShift m`
with inverse `(y_0, ..., y_m) ↦ (y_1, ..., y_m, y_0 + 1)`. -/
@[expose] def negacyclicShiftEquiv (m : ℕ) : (Fin (m + 1) → ZMod 2) ≃ (Fin (m + 1) → ZMod 2) where
  toFun := negacyclicShift m
  invFun y := Fin.snoc (Fin.tail y) (y 0 + 1)
  left_inv x := by
    ext i
    cases i using Fin.lastCases with
    | last => simp [add_one_add_one]
    | cast j => simp [Fin.tail]
  right_inv y := by
    ext i
    cases i using Fin.cases with
    | zero => simp [add_one_add_one]
    | succ j => simp [Fin.tail]

lemma negacyclicShiftEquiv_def (m : ℕ) :
    (negacyclicShiftEquiv m).toFun = negacyclicShift m := rfl

@[simp, grind =] lemma negacyclicShiftEquiv_apply (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    negacyclicShiftEquiv m x = negacyclicShift m x := rfl

@[simp, grind =] lemma negacyclicShiftEquiv_symm_apply (m : ℕ) (y : Fin (m + 1) → ZMod 2) :
    (negacyclicShiftEquiv m).symm y = Fin.snoc (Fin.tail y) (y 0 + 1) := rfl

/-- The inverse of `BooleanFunction.negacyclicShiftEquiv m` coincides with the `(2 * m + 1)`-th
iterate of `negacyclicShift m`. -/
lemma negacyclicShiftEquiv_symm_apply_eq_iterate (m : ℕ) (y : Fin (m + 1) → ZMod 2) :
    (negacyclicShiftEquiv m).symm y = (negacyclicShift m)^[2 * m + 1] y := by
  apply (negacyclicShiftEquiv m).injective
  rw [Equiv.apply_symm_apply, negacyclicShiftEquiv_apply,
    ← Function.iterate_succ_apply' (negacyclicShift m) (2 * m + 1) y,
    show (2 * m + 1).succ = 2 * (m + 1) by omega, iterate_two_mul_succ_negacyclicShift]

/-! #### Concrete Minimal-Period Cycles for `m = 1` and `m = 2` -/

/-- First iterate of `negacyclicShift 1` at `![1, 0]` equals `![1, 1]`. -/
theorem iterate_one_negacyclicShift_one :
    (negacyclicShift 1)^[1] ![(1 : ZMod 2), 0] = ![1, 1] := by
  ext i; fin_cases i <;> decide

/-- Second iterate of `negacyclicShift 1` at `![1, 0]` equals `![0, 1]`. -/
theorem iterate_two_negacyclicShift_one :
    (negacyclicShift 1)^[2] ![(1 : ZMod 2), 0] = ![0, 1] := by
  rw [Function.iterate_succ_apply' (negacyclicShift 1) 1, iterate_one_negacyclicShift_one]
  ext i; fin_cases i <;> decide

/-- Third iterate of `negacyclicShift 1` at `![1, 0]` equals `![0, 0]`. -/
theorem iterate_three_negacyclicShift_one :
    (negacyclicShift 1)^[3] ![(1 : ZMod 2), 0] = ![0, 0] := by
  rw [Function.iterate_succ_apply' (negacyclicShift 1) 2, iterate_two_negacyclicShift_one]
  ext i; fin_cases i <;> decide

/-- Fourth iterate of `negacyclicShift 1` at `![1, 0]` returns to `![1, 0]`. -/
theorem iterate_four_negacyclicShift_one :
    (negacyclicShift 1)^[4] ![(1 : ZMod 2), 0] = ![1, 0] :=
  iterate_two_mul_succ_negacyclicShift 1 ![1, 0]

/-- Minimal period `4` of the demi-negation shift `negacyclicShift 1` at `![1, 0]`. -/
theorem iterate_negacyclicShift_one_ne_self {k : ℕ} (hk₁ : 1 ≤ k) (hk₄ : k < 4) :
    (negacyclicShift 1)^[k] ![(1 : ZMod 2), 0] ≠ ![1, 0] := by
  interval_cases k
  · rw [iterate_one_negacyclicShift_one]; intro h
    have h1 := congr_fun h 1; revert h1; decide
  · rw [iterate_two_negacyclicShift_one]; intro h
    have h1 := congr_fun h 1; revert h1; decide
  · rw [iterate_three_negacyclicShift_one]; intro h
    have h0 := congr_fun h 0; revert h0; decide

/-- First iterate of `negacyclicShift 2` at `0 : Fin 3 → ZMod 2` equals `![1, 0, 0]`. -/
theorem iterate_one_negacyclicShift_two_zero :
    (negacyclicShift 2)^[1] (0 : Fin 3 → ZMod 2) = ![1, 0, 0] := by
  ext i; fin_cases i <;> decide

/-- Second iterate of `negacyclicShift 2` at `0 : Fin 3 → ZMod 2` equals `![1, 1, 0]`. -/
theorem iterate_two_negacyclicShift_two_zero :
    (negacyclicShift 2)^[2] (0 : Fin 3 → ZMod 2) = ![1, 1, 0] := by
  rw [Function.iterate_succ_apply' (negacyclicShift 2) 1, iterate_one_negacyclicShift_two_zero]
  ext i; fin_cases i <;> decide

/-- Third iterate of `negacyclicShift 2` at `0 : Fin 3 → ZMod 2` equals `![1, 1, 1]`. -/
theorem iterate_three_negacyclicShift_two_zero :
    (negacyclicShift 2)^[3] (0 : Fin 3 → ZMod 2) = ![1, 1, 1] := by
  rw [Function.iterate_succ_apply' (negacyclicShift 2) 2, iterate_two_negacyclicShift_two_zero]
  ext i; fin_cases i <;> decide

/-- Fourth iterate of `negacyclicShift 2` at `0 : Fin 3 → ZMod 2` equals `![0, 1, 1]`. -/
theorem iterate_four_negacyclicShift_two_zero :
    (negacyclicShift 2)^[4] (0 : Fin 3 → ZMod 2) = ![0, 1, 1] := by
  rw [Function.iterate_succ_apply' (negacyclicShift 2) 3, iterate_three_negacyclicShift_two_zero]
  ext i; fin_cases i <;> decide

/-- Fifth iterate of `negacyclicShift 2` at `0 : Fin 3 → ZMod 2` equals `![0, 0, 1]`. -/
theorem iterate_five_negacyclicShift_two_zero :
    (negacyclicShift 2)^[5] (0 : Fin 3 → ZMod 2) = ![0, 0, 1] := by
  rw [Function.iterate_succ_apply' (negacyclicShift 2) 4, iterate_four_negacyclicShift_two_zero]
  ext i; fin_cases i <;> decide

/-- Sixth iterate of `negacyclicShift 2` at `0 : Fin 3 → ZMod 2` equals `![0, 0, 0]`. -/
theorem iterate_six_negacyclicShift_two_zero :
    (negacyclicShift 2)^[6] (0 : Fin 3 → ZMod 2) = ![0, 0, 0] := by
  rw [iterate_two_mul_succ_negacyclicShift 2 0]
  ext i; fin_cases i <;> decide

/-- Minimal period `6` of the tri-negation shift `negacyclicShift 2` at `0 : Fin 3 → ZMod 2`. -/
theorem iterate_negacyclicShift_two_zero_ne_zero {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k < 6) :
    (negacyclicShift 2)^[k] (0 : Fin 3 → ZMod 2) ≠ 0 := by
  interval_cases k
  · rw [iterate_one_negacyclicShift_two_zero]; intro h
    have h0 := congr_fun h 0; revert h0; decide
  · rw [iterate_two_negacyclicShift_two_zero]; intro h
    have h0 := congr_fun h 0; revert h0; decide
  · rw [iterate_three_negacyclicShift_two_zero]; intro h
    have h0 := congr_fun h 0; revert h0; decide
  · rw [iterate_four_negacyclicShift_two_zero]; intro h
    have h2 := congr_fun h 2; revert h2; decide
  · rw [iterate_five_negacyclicShift_two_zero]; intro h
    have h2 := congr_fun h 2; revert h2; decide

end NegacyclicRoots

end BooleanFunction
