module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiheng Xia, "The Auslander--Reiten
   conjecture for quantum complete intersections", arXiv:2609.24007 (v1),
   https://arxiv.org/abs/2609.24007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Syntomic.CompleteIntersection.SelfExtVanishing
public import Papers.arxiv_2609_24007.GradedAndBaseChange
public import Papers.arxiv_2609_24007.LeftZhangTwist
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Commutative Base Case, Intermediate Zhang Twists, and Scalar Extension

This module formalizes the core components of Section 4 (`lem:commutative` and the proof
machinery of `thm:main`, lines 460--588) of Weiheng Xia, *"The Auslander--Reiten conjecture for
quantum complete intersections"*, `arXiv:2609.24007v1`:

1. **Commutative truncated polynomial base case** (`lem:commutative`, lines 460--472 & 498--500):
   the `k`-algebra isomorphism `qciOneEquivTruncPoly` between `QCIAlg k a (fun _ _ ↦ 1)` and
   `TruncPoly k a = k[t_1, …, t_c] / (t_1^{a_1}, …, t_c^{a_c})`, its Artinian local complete
   intersection structure, and freeness of finite-dimensional modules `L` satisfying
   `Ext_C^2(L, L) = 0` via the Avramov--Buchweitz self-extension pillar.
2. **Intermediate algebras `B_j` and graded Zhang twist isomorphisms `φ_j`** (lines 488--531):
   step parameters `qciStepParam`, intermediate quantum complete intersections `QCIStepAlg`,
   boundary identifications at `j = 0` and `j = c - 1`, centrality of generators `x_ℓ` for
   `ℓ > j`, diagonal automorphisms `stepDiagAut`, and the `j`-th coordinate graded `k`-algebra
   isomorphism `stepTwistAlgEquiv : B_{j-1} ≃ₐ[k] B_j^{σ_j}` with ordered monomial scalar factor
   `stepMonomialFactor`.
3. **Module transport step `R_j F_{σ_j}` and induction invariants** (`eq:induction-invariants`,
   lines 534--574): restriction of scalars along algebra equivalences, explicit homogeneous
   generator and monomial action formulas on `M_{j-1}`, and one-step preservation of `k`-dimension,
   vanishing of `Ext^1` and `Ext^2`, and projectivity.
4. **Scalar extension of quantum complete intersections** (lines 583--588): canonical `K`-algebra
   isomorphism `K ⊗[k] QCIAlg k a q ≃ₐ[K] QCIAlg K a (qciBaseChangeParam k K q)`.

All declarations are proved under standard Lean axioms together with the allowlisted
Avramov--Buchweitz pillar `IsLocalRing.avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero`
used in `free_of_ext_two_zero_truncPoly` and `projective_of_ext_two_zero_truncPoly`.

## Main declarations

* `Papers.arxiv_2609_24007.TruncPoly`, `Papers.arxiv_2609_24007.qciOneEquivTruncPoly`,
  `Papers.arxiv_2609_24007.projective_of_ext_two_zero_truncPoly`,
  `Papers.arxiv_2609_24007.free_of_ext_two_zero_truncPoly`
* `Papers.arxiv_2609_24007.qciStepParam`, `Papers.arxiv_2609_24007.QCIStepAlg`,
  `Papers.arxiv_2609_24007.stepDiagAut`, `Papers.arxiv_2609_24007.stepMonomialFactor`,
  `Papers.arxiv_2609_24007.stepTwistAlgEquiv`
* `Papers.arxiv_2609_24007.restrictScalarsAlgEquiv`,
  `Papers.arxiv_2609_24007.stepGradedRestrictFunctor`,
  `Papers.arxiv_2609_24007.stepTransportObj`,
  `Papers.arxiv_2609_24007.exists_step_module_transport`
* `Papers.arxiv_2609_24007.qciBaseChangeParam`,
  `Papers.arxiv_2609_24007.qciBaseChangeAlgEquiv`

## Source correspondence

* `\label{lem:commutative}` (L460--472): `TruncPoly`, `isLocalRing_truncPoly`,
  `isArtinianRing_truncPoly`, `isCompleteIntersection_truncPoly`,
  `projective_of_ext_two_zero_truncPoly`, `free_of_ext_two_zero_truncPoly`
* Intermediate algebras & twist isomorphisms (L488--531): `qciStepParam`, `QCIStepAlg`,
  `qciStepZeroEquivTruncPoly`, `qciStepLastEquiv`, `qciStepGen_central_of_gt`, `stepDiagAut`,
  `stepMonomialFactor`, `stepTwistAlgHom_monomial`, `stepTwistAlgEquiv`
* Modules and induction invariants (`\label{eq:induction-invariants}`, L534--574):
  `stepGradedRestrictFunctor`, `stepGradedRestrictEquivalence`, `stepTransportObj`,
  `stepMod_gen_smul_of_lt`, `stepMod_gen_smul_of_le`, `stepMod_monomial_smul`,
  `exists_step_module_transport`
* Descent along scalar extension (L583--588): `qciBaseChangeParam`, `qciBaseChangeAlgEquiv`

## Formalization notes

None.
-/

public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2609_24007

open CategoryTheory CategoryTheory.Abelian

universe u

/-! ### 1. Commutative Truncated Polynomial Algebra (`lem:commutative`) -/

section CommutativeBaseCase

/-- Defining ideal `(X_0^{a_0}, …, X_{c-1}^{a_{c-1}})` of the truncated polynomial algebra. -/
noncomputable abbrev truncPolyIdeal (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) :
    Ideal (MvPolynomial (Fin c) k) :=
  Ideal.span (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i)

/-- Commutative truncated polynomial `k`-algebra
`k[t_1, …, t_c] / (t_1^{a_1}, …, t_c^{a_c})`. -/
abbrev TruncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) : Type u :=
  MvPolynomial (Fin c) k ⧸ truncPolyIdeal k a

/-- Canonical image of the `i`-th coordinate indeterminate in `TruncPoly k a`. -/
noncomputable def truncPolyGen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (i : Fin c) :
    TruncPoly k a :=
  Ideal.Quotient.mk (truncPolyIdeal k a) (MvPolynomial.X i)

theorem truncPolyGen_def (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (i : Fin c) :
    truncPolyGen k a i = Ideal.Quotient.mk (truncPolyIdeal k a) (MvPolynomial.X i) := by
  rfl

@[simp]
theorem truncPolyGen_pow_eq_zero (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (i : Fin c) :
    (truncPolyGen k a i) ^ a i = 0 := by
  rw [truncPolyGen_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

private lemma qciAlgOne_gen_comm {k : Type u} [Field k] {c : ℕ} (a : Fin c → ℕ)
    (i : Fin c) (x : QCIAlg k a (fun _ _ ↦ 1)) :
    qciGen k a (fun _ _ ↦ 1) i * x = x * qciGen k a (fun _ _ ↦ 1) i := by
  obtain ⟨f, rfl⟩ := qciMkAlgHom_surjective (k := k) (a := a) (q := fun _ _ ↦ 1) x
  refine FreeAlgebra.induction k (Fin c)
    (motive := fun g ↦
      qciGen k a (fun _ _ ↦ 1) i * qciMkAlgHom k a (fun _ _ ↦ 1) g =
        qciMkAlgHom k a (fun _ _ ↦ 1) g * qciGen k a (fun _ _ ↦ 1) i)
    (fun r ↦ by
      rw [AlgHom.commutes]
      exact (Algebra.commutes r _).symm)
    (fun j ↦ by
      rw [qciMkAlgHom_ι]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [qciGen_mul_of_lt hij, Units.val_one, one_smul]
      · rfl
      · rw [qciGen_mul_of_lt hji, Units.val_one, one_smul])
    (fun g₁ g₂ h₁ h₂ ↦ by
      rw [map_mul, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc])
    (fun g₁ g₂ h₁ h₂ ↦ by
      rw [map_add, mul_add, add_mul, h₁, h₂]) f

/-- Multiplication in `QCIAlg k a (fun _ _ ↦ 1)` is commutative. -/
theorem qciAlgOne_mul_comm {k : Type u} [Field k] {c : ℕ} (a : Fin c → ℕ)
    (x y : QCIAlg k a (fun _ _ ↦ 1)) :
    x * y = y * x := by
  obtain ⟨f, rfl⟩ := qciMkAlgHom_surjective (k := k) (a := a) (q := fun _ _ ↦ 1) x
  refine FreeAlgebra.induction k (Fin c)
    (motive := fun g ↦
      qciMkAlgHom k a (fun _ _ ↦ 1) g * y = y * qciMkAlgHom k a (fun _ _ ↦ 1) g)
    (fun r ↦ by
      rw [AlgHom.commutes]
      exact Algebra.commutes r y)
    (fun i ↦ by
      rw [qciMkAlgHom_ι]
      exact qciAlgOne_gen_comm a i y)
    (fun g₁ g₂ h₁ h₂ ↦ by
      rw [map_mul, mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc])
    (fun g₁ g₂ h₁ h₂ ↦ by
      rw [map_add, add_mul, mul_add, h₁, h₂]) f

/-- Commutative `k`-algebra structure on `QCIAlg k a (fun _ _ ↦ 1)` when all commutation
parameters equal `1`. -/
@[instance_reducible]
noncomputable def commRingQCIAlgOne (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) :
    CommRing (QCIAlg k a (fun _ _ ↦ 1)) where
  __ := (inferInstance : Ring (QCIAlg k a (fun _ _ ↦ 1)))
  mul_comm := qciAlgOne_mul_comm a

/-- Forward `k`-algebra homomorphism from `QCIAlg k a (fun _ _ ↦ 1)` to `TruncPoly k a` sending
`x_i` to the residue class of `X_i`. -/
noncomputable def qciOneToTruncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) :
    QCIAlg k a (fun _ _ ↦ 1) →ₐ[k] TruncPoly k a :=
  qciLift (truncPolyGen k a) (truncPolyGen_pow_eq_zero k a) fun i j _ ↦ by
    rw [Units.val_one, one_smul, mul_comm]

/-- Inverse `k`-algebra homomorphism from `TruncPoly k a` to `QCIAlg k a (fun _ _ ↦ 1)` sending
the residue class of `X_i` to `x_i`. -/
noncomputable def truncPolyToQCIOne (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) :
    TruncPoly k a →ₐ[k] QCIAlg k a (fun _ _ ↦ 1) :=
  let _ : CommRing (QCIAlg k a (fun _ _ ↦ 1)) := commRingQCIAlgOne k a
  Ideal.Quotient.liftₐ (truncPolyIdeal k a)
    (MvPolynomial.aeval (qciGen k a (fun _ _ ↦ 1))) fun p hp ↦ by
      have hle : truncPolyIdeal k a ≤
          RingHom.ker (MvPolynomial.aeval (qciGen k a (fun _ _ ↦ 1))).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_pow, MvPolynomial.aeval_X, qciGen_pow_eq_zero]
      exact RingHom.mem_ker.mp (hle hp)

@[simp]
theorem truncPolyToQCIOne_gen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (i : Fin c) :
    truncPolyToQCIOne k a (truncPolyGen k a i) = qciGen k a (fun _ _ ↦ 1) i := by
  let _ : CommRing (QCIAlg k a (fun _ _ ↦ 1)) := commRingQCIAlgOne k a
  rw [truncPolyToQCIOne, truncPolyGen_def, ← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

/-- Canonical `k`-algebra isomorphism between `QCIAlg k a (fun _ _ ↦ 1)` and the commutative
truncated polynomial algebra `TruncPoly k a`. -/
noncomputable def qciOneEquivTruncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) :
    QCIAlg k a (fun _ _ ↦ 1) ≃ₐ[k] TruncPoly k a :=
  AlgEquiv.ofAlgHom (qciOneToTruncPoly k a) (truncPolyToQCIOne k a)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      induction p using MvPolynomial.induction_on with
      | C r =>
        have hC : Ideal.Quotient.mk (truncPolyIdeal k a) (MvPolynomial.C r) =
            algebraMap k (TruncPoly k a) r := rfl
        rw [hC, AlgHom.commutes, AlgHom.commutes]
      | add p q ihp ihq =>
        rw [map_add, map_add, map_add, ihp, ihq]
      | mul_X p i ihp =>
        rw [map_mul, map_mul, map_mul, ihp, ← truncPolyGen_def, truncPolyToQCIOne_gen,
          qciOneToTruncPoly, qciLift_gen])
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, qciOneToTruncPoly, qciLift_gen,
        truncPolyToQCIOne_gen])

@[simp]
theorem qciOneEquivTruncPoly_gen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (i : Fin c) :
    qciOneEquivTruncPoly k a (qciGen k a (fun _ _ ↦ 1) i) = truncPolyGen k a i := by
  exact qciLift_gen _ _ _ i

@[simp]
theorem qciOneEquivTruncPoly_symm_gen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (i : Fin c) :
    (qciOneEquivTruncPoly k a).symm (truncPolyGen k a i) = qciGen k a (fun _ _ ↦ 1) i := by
  apply (qciOneEquivTruncPoly k a).injective
  rw [AlgEquiv.apply_symm_apply, qciOneEquivTruncPoly_gen]

/-- Finite-dimensionality of `TruncPoly k a` over `k` when `∀ i, 2 ≤ a i`. -/
theorem finiteDimensional_truncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (ha : ∀ i : Fin c, 2 ≤ a i) :
    FiniteDimensional k (TruncPoly k a) := by
  have : FiniteDimensional k (QCIAlg k a (fun _ _ ↦ 1)) :=
    finiteDimensional_qciAlg k a (fun _ _ ↦ 1) ha
  exact Module.Finite.equiv (qciOneEquivTruncPoly k a).toLinearEquiv

/-- Artinian ring structure on `TruncPoly k a` when `∀ i, 2 ≤ a i`. -/
theorem isArtinianRing_truncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (ha : ∀ i : Fin c, 2 ≤ a i) :
    IsArtinianRing (TruncPoly k a) := by
  have : FiniteDimensional k (TruncPoly k a) := finiteDimensional_truncPoly k a ha
  exact isArtinian_of_tower k inferInstance

/-- Local ring structure on `TruncPoly k a` when `∀ i, 2 ≤ a i`. -/
theorem isLocalRing_truncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (ha : ∀ i : Fin c, 2 ≤ a i) :
    IsLocalRing (TruncPoly k a) := by
  have : IsLocalRing (QCIAlg k a (fun _ _ ↦ 1)) := isLocalRing_qciAlg k a (fun _ _ ↦ 1) ha
  exact (qciOneEquivTruncPoly k a).toRingEquiv.isLocalRing

/-- Complete intersection property of the Artinian local ring `TruncPoly k a` when
`∀ i, 2 ≤ a i`. -/
theorem isCompleteIntersection_truncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (ha : ∀ i : Fin c, 2 ≤ a i) :
    @IsLocalRing.IsCompleteIntersection (TruncPoly k a) _ (isLocalRing_truncPoly k a ha) := by
  let _ : IsLocalRing (TruncPoly k a) := isLocalRing_truncPoly k a ha
  exact MvPolynomial.isCompleteIntersection_quotient_span_X_pow c a
    (fun i ↦ lt_of_lt_of_le zero_lt_two (ha i)) (RingEquiv.refl (TruncPoly k a))

/-- Over the commutative truncated polynomial algebra `TruncPoly k a` (`a_i ≥ 2`), any finitely
generated left module `L` with `Ext_C^2(L, L) = 0` is projective. -/
theorem projective_of_ext_two_zero_truncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (ha : ∀ i : Fin c, 2 ≤ a i) (L : ModuleCat.{u} (TruncPoly k a))
    [Module.Finite (TruncPoly k a) L] (hExt2 : Subsingleton (Ext.{u} L L 2)) :
    Projective L := by
  let _ : IsLocalRing (TruncPoly k a) := isLocalRing_truncPoly k a ha
  have _ : IsArtinianRing (TruncPoly k a) := isArtinianRing_truncPoly k a ha
  exact IsLocalRing.projective_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero
    (isCompleteIntersection_truncPoly k a ha) L 0 hExt2

/-- Over the commutative truncated polynomial algebra `TruncPoly k a` (`a_i ≥ 2`), any finitely
generated left module `L` with `Ext_C^2(L, L) = 0` is free. -/
theorem free_of_ext_two_zero_truncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (ha : ∀ i : Fin c, 2 ≤ a i) (L : ModuleCat.{u} (TruncPoly k a))
    [Module.Finite (TruncPoly k a) L] (hExt2 : Subsingleton (Ext.{u} L L 2)) :
    Module.Free (TruncPoly k a) L := by
  let _ : IsLocalRing (TruncPoly k a) := isLocalRing_truncPoly k a ha
  have _ : IsArtinianRing (TruncPoly k a) := isArtinianRing_truncPoly k a ha
  exact IsLocalRing.free_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero
    (isCompleteIntersection_truncPoly k a ha) L 0 hExt2

end CommutativeBaseCase

/-! ### 2. Intermediate Algebras `B_j`, Automorphisms `σ_j`, and Twist Isomorphisms `φ_j` -/

section IntermediateAlgebras

/-- Commutation parameter family `q^{(j)}_{uv}` at stage `j : Fin c`, equal to `q u v` when
`v ≤ j` and `1` when `j < v`. -/
def qciStepParam {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ) (j u v : Fin c) : kˣ :=
  if v ≤ j then q u v else 1

theorem qciStepParam_def {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ) (j : Fin c) :
    qciStepParam q j = fun u v ↦ if v ≤ j then q u v else 1 := by
  rfl

@[simp, grind =]
theorem qciStepParam_apply {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (j u v : Fin c) :
    qciStepParam q j u v = if v ≤ j then q u v else 1 := by
  rfl

/-- Stage-`j` intermediate quantum complete intersection `B_j = A(a, q^{(j)})`. -/
abbrev QCIStepAlg (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ)
    (j : Fin c) : Type u :=
  QCIAlg k a (qciStepParam q j)

/-- At the final index `j = ⟨c - 1, _⟩`, the stage parameter `qciStepParam q j` equals `q`. -/
theorem qciStepParam_last {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (hc : 0 < c) :
    qciStepParam q ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩ = q := by
  ext u v
  have hv : v ≤ ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩ := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt v.2)
  rw [qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- Canonical `k`-algebra isomorphism `B_{c-1} ≃ₐ[k] A(a, q)` at the top stage index. -/
noncomputable def qciStepLastEquiv (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (hc : 0 < c) :
    QCIStepAlg k a q ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩ ≃ₐ[k] QCIAlg k a q :=
  AlgEquiv.ofAlgHom
    (qciLift (qciGen k a q) (qciGen_pow_eq_zero) fun u v huv ↦ by
      have hv : v ≤ ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt v.2)
      rw [qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
      exact qciGen_mul_of_lt huv)
    (qciLift (qciGen k a (qciStepParam q ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩))
      (qciGen_pow_eq_zero) fun u v huv ↦ by
        have hv : v ≤ ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩ :=
          Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt v.2)
        rw [qciGen_mul_of_lt huv, qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h])
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, qciLift_gen])
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, qciLift_gen])

@[simp]
theorem qciStepLastEquiv_gen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (hc : 0 < c) (i : Fin c) :
    qciStepLastEquiv k a q hc
        (qciGen k a (qciStepParam q ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩) i) =
      qciGen k a q i := by
  exact qciLift_gen _ _ _ i

/-- Canonical `k`-algebra isomorphism between `B_0` (`j = ⟨0, hc⟩`) and
`QCIAlg k a (fun _ _ ↦ 1)`. -/
noncomputable def qciStepZeroEquivOne (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (hc : 0 < c) :
    QCIStepAlg k a q ⟨0, hc⟩ ≃ₐ[k] QCIAlg k a (fun _ _ ↦ 1) :=
  AlgEquiv.ofAlgHom
    (qciLift (qciGen k a (fun _ _ ↦ 1)) (qciGen_pow_eq_zero) fun u v huv ↦ by
      have hv0 : (⟨0, hc⟩ : Fin c) < v :=
        Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_lt (Nat.zero_le u.1) huv)
      have hnv : ¬ v ≤ ⟨0, hc⟩ := not_le_of_gt hv0
      rw [qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnv]
      exact qciGen_mul_of_lt huv)
    (qciLift (qciGen k a (qciStepParam q ⟨0, hc⟩)) (qciGen_pow_eq_zero) fun u v huv ↦ by
      have hv0 : (⟨0, hc⟩ : Fin c) < v :=
        Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_lt (Nat.zero_le u.1) huv)
      have hnv : ¬ v ≤ ⟨0, hc⟩ := not_le_of_gt hv0
      rw [qciGen_mul_of_lt huv, qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnv])
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, qciLift_gen])
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, qciLift_gen])

/-- Canonical `k`-algebra isomorphism `B_0 ≃ₐ[k] TruncPoly k a` identifying the initial
intermediate algebra with the commutative truncated polynomial algebra. -/
noncomputable def qciStepZeroEquivTruncPoly (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (hc : 0 < c) :
    QCIStepAlg k a q ⟨0, hc⟩ ≃ₐ[k] TruncPoly k a :=
  (qciStepZeroEquivOne k a q hc).trans (qciOneEquivTruncPoly k a)

@[simp]
theorem qciStepZeroEquivTruncPoly_gen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (hc : 0 < c) (i : Fin c) :
    qciStepZeroEquivTruncPoly k a q hc (qciGen k a (qciStepParam q ⟨0, hc⟩) i) =
      truncPolyGen k a i := by
  change qciOneEquivTruncPoly k a (qciStepZeroEquivOne k a q hc _) = _
  rw [qciStepZeroEquivOne, AlgEquiv.ofAlgHom_apply, qciLift_gen, qciOneEquivTruncPoly_gen]

/-- Every generator `x_ℓ` with `j < ℓ` is central in the intermediate algebra `B_j`. -/
theorem qciStepGen_central_of_gt {k : Type u} [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) {j ℓ : Fin c} (hℓ : j < ℓ) (x : QCIStepAlg k a q j) :
    qciGen k a (qciStepParam q j) ℓ * x = x * qciGen k a (qciStepParam q j) ℓ := by
  obtain ⟨f, rfl⟩ := qciMkAlgHom_surjective (k := k) (a := a) (q := qciStepParam q j) x
  refine FreeAlgebra.induction k (Fin c)
    (motive := fun g ↦
      qciGen k a (qciStepParam q j) ℓ * qciMkAlgHom k a (qciStepParam q j) g =
        qciMkAlgHom k a (qciStepParam q j) g * qciGen k a (qciStepParam q j) ℓ)
    (fun r ↦ by
      rw [AlgHom.commutes]
      exact (Algebra.commutes r _).symm)
    (fun i ↦ by
      rw [qciMkAlgHom_ι]
      rcases lt_trichotomy i ℓ with hiℓ | rfl | hℓi
      · have hnℓ : ¬ ℓ ≤ j := not_le_of_gt hℓ
        have hcomm := qciGen_mul_of_lt (k := k) (a := a) (q := qciStepParam q j) hiℓ
        rw [qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnℓ,
          Units.val_one, one_smul] at hcomm
        exact hcomm.symm
      · rfl
      · have hni : ¬ i ≤ j := not_le_of_gt (lt_trans hℓ hℓi)
        have hcomm := qciGen_mul_of_lt (k := k) (a := a) (q := qciStepParam q j) hℓi
        rw [qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hni,
          Units.val_one, one_smul] at hcomm
        exact hcomm)
    (fun g₁ g₂ h₁ h₂ ↦ by
      rw [map_mul, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc])
    (fun g₁ g₂ h₁ h₂ ↦ by
      rw [map_add, mul_add, add_mul, h₁, h₂]) f

/-- Diagonal scaling parameter for `σ_j`, equal to `(q i j)⁻¹` when `i < j` and `1` when
`j ≤ i`. -/
def stepDiagAutParam {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ) (j i : Fin c) : kˣ :=
  if i < j then (q i j)⁻¹ else 1

theorem stepDiagAutParam_def {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (j : Fin c) :
    stepDiagAutParam q j = fun i ↦ if i < j then (q i j)⁻¹ else 1 := by
  rfl

@[simp, grind =]
theorem stepDiagAutParam_apply {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (j i : Fin c) :
    stepDiagAutParam q j i = if i < j then (q i j)⁻¹ else 1 := by
  rfl

/-- Graded diagonal `k`-algebra automorphism `σ_j : B_j ≃ₐ[k] B_j` sending `x_i ↦ q_{ij}^{-1} x_i`
for `i < j` and fixing `x_i` for `j ≤ i`. -/
noncomputable def stepDiagAut (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (j : Fin c) :
    QCIStepAlg k a q j ≃ₐ[k] QCIStepAlg k a q j :=
  qciDiagAut k a (qciStepParam q j) (stepDiagAutParam q j)

theorem stepDiagAut_def (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (j : Fin c) :
    stepDiagAut k a q j = qciDiagAut k a (qciStepParam q j) (stepDiagAutParam q j) := by
  rfl

@[simp]
theorem stepDiagAut_gen_of_lt (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) {j i : Fin c} (hi : i < j) :
    stepDiagAut k a q j (qciGen k a (qciStepParam q j) i) =
      ((q i j)⁻¹ : kˣ) • qciGen k a (qciStepParam q j) i := by
  rw [stepDiagAut_def, qciDiagAut_gen, stepDiagAutParam_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h, Units.smul_def]

@[simp]
theorem stepDiagAut_gen_of_le (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) {j i : Fin c} (hi : j ≤ i) :
    stepDiagAut k a q j (qciGen k a (qciStepParam q j) i) =
      qciGen k a (qciStepParam q j) i := by
  rw [stepDiagAut_def, qciDiagAut_gen, stepDiagAutParam_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hi), Units.val_one, one_smul]

/-- Every integer power `σ_j ^ d` equals the diagonal automorphism with parameter
`stepDiagAutParam q j ^ d`. -/
theorem stepDiagAut_zpow (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (j : Fin c) (d : ℤ) :
    (stepDiagAut k a q j) ^ d = qciDiagAut k a (qciStepParam q j) (stepDiagAutParam q j ^ d) := by
  rw [stepDiagAut_def, qciDiagAut_zpow]

/-- `stepDiagAut` preserves every homogeneous piece of the `j`-th coordinate `ℤ`-grading on
`QCIStepAlg k a q j`. -/
theorem stepDiagAut_mem_coordPiece (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (j : Fin c) (d : ℤ) {x : QCIStepAlg k a q j}
    (hx : x ∈ qciCoordPiece k a (qciStepParam q j) j d) :
    stepDiagAut k a q j x ∈ qciCoordPiece k a (qciStepParam q j) j d :=
  qciDiagAut_mem_coordPiece k a (qciStepParam q j) (stepDiagAutParam q j) j hx

/-- Canonical `i`-th generator `⟨x_i⟩` in the left Zhang twist `B_j^{σ_j}` with respect to the
`j`-th coordinate grading. -/
@[expose]
noncomputable def stepTwistGen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j i : Fin c) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    LeftZhangTwist (qciCoordPiece k a (qciStepParam q j) j)
      (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j) :=
  let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
    qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  ⟨qciGen k a (qciStepParam q j) i⟩

@[simp]
theorem stepTwistGen_val (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j i : Fin c) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    (stepTwistGen k a q ha j i).val = qciGen k a (qciStepParam q j) i := by
  rfl

private lemma qciGen_pow_mem_coordPiece_zero {k : Type u} [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {j i : Fin c} (hij : i ≠ j) (n : ℕ) :
    (qciGen k a q i) ^ n ∈ qciCoordPiece k a q j 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact one_mem_qciCoordPiece_zero k a q (fun l ↦ lt_of_lt_of_le zero_lt_two (ha l)) j
  | succ n ih =>
    rw [pow_succ, ← add_zero (0 : ℤ)]
    refine mul_mem_qciCoordPiece k a q j ih ?_
    have hmem := qciGen_mem_coordPiece k a q ha j i
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hmem

private lemma qciGen_pow_mem_coordPiece_same {k : Type u} [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) (n : ℕ) :
    (qciGen k a q j) ^ n ∈ qciCoordPiece k a q j (n : ℤ) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact one_mem_qciCoordPiece_zero k a q (fun l ↦ lt_of_lt_of_le zero_lt_two (ha l)) j
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    refine mul_mem_qciCoordPiece k a q j ih ?_
    have hmem := qciGen_mem_coordPiece k a q ha j j
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hmem

private lemma stepTwist_mul_gen_val_of_ne (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {j i : Fin c} (hij : i ≠ j) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    ∀ y : LeftZhangTwist (qciCoordPiece k a (qciStepParam q j) j)
        (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j),
      (y * stepTwistGen k a q ha j i).val = y.val * qciGen k a (qciStepParam q j) i := by
  intro _ y
  have hmem := qciGen_mem_coordPiece k a (qciStepParam q j) ha j i
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hmem
  rw [stepTwistGen, leftZhangTwist_mul_val_of_mem _ _ _ y hmem, zpow_zero, AlgEquiv.one_apply]

private lemma stepTwist_mul_gen_same_val (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    ∀ y : LeftZhangTwist (qciCoordPiece k a (qciStepParam q j) j)
        (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j),
      (y * stepTwistGen k a q ha j j).val =
        stepDiagAut k a q j y.val * qciGen k a (qciStepParam q j) j := by
  intro _ y
  have hmem := qciGen_mem_coordPiece k a (qciStepParam q j) ha j j
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hmem
  rw [stepTwistGen, leftZhangTwist_mul_val_of_mem _ _ _ y hmem, zpow_one]

/-- Twisted powers of any generator `⟨x_i⟩` in `B_j^{σ_j}` agree with untwisted powers in `B_j`. -/
theorem stepTwistGen_pow_val (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j i : Fin c) (n : ℕ) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    ((stepTwistGen k a q ha j i) ^ n).val = (qciGen k a (qciStepParam q j) i) ^ n := by
  intro _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    by_cases hij : i = j
    · subst hij
      rw [stepTwist_mul_gen_same_val k a q ha i, ih, map_pow, stepDiagAut_gen_of_le _ _ _ le_rfl]
    · rw [stepTwist_mul_gen_val_of_ne k a q ha hij, ih]

/-- All power relations `⟨x_i⟩^{a_i} = 0` hold in the left Zhang twist `B_j^{σ_j}`. -/
@[simp]
theorem stepTwistGen_pow_eq_zero (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j i : Fin c) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    (stepTwistGen k a q ha j i) ^ a i = 0 := by
  intro _
  ext
  rw [stepTwistGen_pow_val k a q ha j i (a i), qciGen_pow_eq_zero, leftZhangTwist_zero_val]

/-- For `i < j`, `⟨x_i⟩` and `⟨x_j⟩` commute in the left Zhang twist `B_j^{σ_j}`. -/
theorem stepTwistGen_mul_same_of_lt (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {j i : Fin c} (hi : i < j) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    stepTwistGen k a q ha j i * stepTwistGen k a q ha j j =
      stepTwistGen k a q ha j j * stepTwistGen k a q ha j i := by
  intro _
  ext
  rw [stepTwist_mul_gen_same_val k a q ha j, stepTwist_mul_gen_val_of_ne k a q ha hi.ne,
    stepTwistGen_val, stepTwistGen_val, stepDiagAut_gen_of_lt k a q hi, smul_mul_assoc,
    qciGen_mul_of_lt hi, qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _),
    one_smul]

/-- Generator skew-commutation relations of `B_{j-1}` hold in `B_j^{σ_j}` for all `u < v`. -/
theorem stepTwistGen_mul_of_lt (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    {u v : Fin c} (huv : u < v) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    stepTwistGen k a q ha j u * stepTwistGen k a q ha j v =
      (qciStepParam q j_prev u v : k) •
        (stepTwistGen k a q ha j v * stepTwistGen k a q ha j u) := by
  intro j j_prev _
  by_cases hv : v ≤ j_prev
  · have hvj : v < j := Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hv)
    have huj : u < j := lt_trans huv hvj
    ext
    rw [qciStepParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h, leftZhangTwist_smul_val,
      stepTwist_mul_gen_val_of_ne k a q ha hvj.ne, stepTwist_mul_gen_val_of_ne k a q ha huj.ne,
      stepTwistGen_val, stepTwistGen_val, qciGen_mul_of_lt huv, qciStepParam_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hvj.le h]
  · have hjv : j ≤ v := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (not_le.mp hv))
    rw [qciStepParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hv, Units.val_one, one_smul]
    rcases eq_or_lt_of_le hjv with rfl | hjltv
    · exact stepTwistGen_mul_same_of_lt k a q ha huv
    · ext
      by_cases huj : u = j
      · subst huj
        rw [stepTwist_mul_gen_val_of_ne k a q ha hjltv.ne',
          stepTwist_mul_gen_same_val k a q ha j, stepTwistGen_val, stepTwistGen_val,
          stepDiagAut_gen_of_le k a q hjltv.le, qciStepGen_central_of_gt a q hjltv]
      · rw [stepTwist_mul_gen_val_of_ne k a q ha hjltv.ne',
          stepTwist_mul_gen_val_of_ne k a q ha huj, stepTwistGen_val, stepTwistGen_val,
          (qciStepGen_central_of_gt a q hjltv _).symm]

/-- Stage-transition `k`-algebra homomorphism `φ_j : B_{j-1} →ₐ[k] B_j^{σ_j}` sending `x_i` to
`⟨x_i⟩`. -/
noncomputable def stepTwistAlgHom (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    QCIStepAlg k a q j_prev →ₐ[k]
      LeftZhangTwist (qciCoordPiece k a (qciStepParam q j) j)
        (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j) :=
  let j : Fin c := ⟨m + 1, hm⟩
  let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
    qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  qciLift (stepTwistGen k a q ha j) (stepTwistGen_pow_eq_zero k a q ha j) fun _ _ huv ↦
    stepTwistGen_mul_of_lt k a q ha hm huv

@[simp]
theorem stepTwistAlgHom_gen (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (i : Fin c) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    stepTwistAlgHom k a q ha hm (qciGen k a (qciStepParam q j_prev) i) =
      stepTwistGen k a q ha j i := by
  intro j _ _
  exact qciLift_gen _ _ _ i

/-- Scalar factor `λ_j(α) = ∏_{i < j} q_{ij}^{-α_i α_j} ∈ kˣ` appearing in the image of an ordered
monomial `x^α` under `φ_j`. -/
def stepMonomialFactor {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ) (j : Fin c)
    (α : Fin c → ℕ) : kˣ :=
  ∏ i ∈ Finset.univ.filter (· < j), (q i j) ^ (-((α i : ℤ) * (α j : ℤ)))

theorem stepMonomialFactor_def {k : Type u} [Field k] {c : ℕ} (q : Fin c → Fin c → kˣ)
    (j : Fin c) (α : Fin c → ℕ) :
    stepMonomialFactor q j α =
      ∏ i ∈ Finset.univ.filter (· < j), (q i j) ^ (-((α i : ℤ) * (α j : ℤ))) := by
  rfl

private lemma stepTwist_list_prod_val_of_not_mem (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) (j : Fin c) (α : Fin c → ℕ) :
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    ∀ (L : List (Fin c)), j ∉ L →
      ((L.map fun i ↦ (stepTwistGen k a q ha j i) ^ (α i)).prod).val =
        (L.map fun i ↦ (qciGen k a (qciStepParam q j) i) ^ (α i)).prod ∧
      (L.map fun i ↦ (qciGen k a (qciStepParam q j) i) ^ (α i)).prod ∈
        qciCoordPiece k a (qciStepParam q j) j 0 := by
  intro _ L hjL
  induction L with
  | nil =>
    simp [one_mem_qciCoordPiece_zero k a (qciStepParam q j)
      (fun l ↦ lt_of_lt_of_le zero_lt_two (ha l)) j]
  | cons i is ih =>
    rw [List.mem_cons, not_or] at hjL
    obtain ⟨ih_val, ih_mem⟩ := ih hjL.2
    have hi_pow := stepTwistGen_pow_val k a q ha j i (α i)
    have hi_mem := qciGen_pow_mem_coordPiece_zero a (qciStepParam q j) ha (Ne.symm hjL.1) (α i)
    constructor
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      have hhead : ((is.map fun l ↦ (stepTwistGen k a q ha j l) ^ (α l)).prod) =
          ⟨(is.map fun l ↦ (qciGen k a (qciStepParam q j) l) ^ (α l)).prod⟩ := by
        ext; exact ih_val
      rw [hhead, leftZhangTwist_mul_val_of_mem _ _ _ _ ih_mem, zpow_zero, AlgEquiv.one_apply,
        hi_pow]
    · rw [List.map_cons, List.prod_cons, ← add_zero (0 : ℤ)]
      exact mul_mem_qciCoordPiece k a (qciStepParam q j) j hi_mem ih_mem

private lemma stepDiagAut_zpow_take_prod (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (j : Fin c) (α : Fin c → ℕ) (r : ℤ) :
    ((stepDiagAut k a q j) ^ r)
        ((((List.finRange c).take j.1).map fun i ↦
          (qciGen k a (qciStepParam q j) i) ^ (α i)).prod) =
      (∏ i ∈ Finset.univ.filter (· < j), (q i j) ^ (-((α i : ℤ) * r))) •
        ((((List.finRange c).take j.1).map fun i ↦
          (qciGen k a (qciStepParam q j) i) ^ (α i)).prod) := by
  have hlt : ∀ i ∈ (List.finRange c).take j.1, i < j := by
    intro i hi
    rw [List.mem_iff_getElem] at hi
    obtain ⟨idx, hidx, rfl⟩ := hi
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt j.2)] at hidx
    rw [List.getElem_take, List.getElem_finRange]
    exact Fin.mk_lt_mk.mpr hidx
  have hnd : ((List.finRange c).take j.1).Nodup :=
    (List.nodup_finRange c).sublist (List.take_sublist _ _)
  have htoFinset : Finset.univ.filter (· < j) = ((List.finRange c).take j.1).toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun hij ↦ ?_, hlt i⟩
    have hidx : i.1 < ((List.finRange c).take j.1).length := by
      rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt j.2)]
      exact hij
    have hget : ((List.finRange c).take j.1)[i.1] = i := by
      simp [List.getElem_take]
    exact hget ▸ List.getElem_mem hidx
  rw [htoFinset]
  generalize (List.finRange c).take j.1 = M at hlt hnd ⊢
  induction M with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at hnd
    have hi_lt : i < j := hlt i List.mem_cons_self
    have his_lt : ∀ x ∈ is, x < j := fun x hx ↦ hlt x (List.mem_cons_of_mem i hx)
    rw [List.toFinset_cons, Finset.prod_insert (mt List.mem_toFinset.mp hnd.1),
      List.map_cons, List.prod_cons, map_mul, ih his_lt hnd.2, stepDiagAut_zpow,
      map_pow, qciDiagAut_gen, Pi.pow_apply, stepDiagAutParam_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hi_lt h, inv_zpow, ← zpow_neg, smul_pow,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
      show -r * (α i : ℤ) = -((α i : ℤ) * r) by ring,
      ← Units.smul_def, smul_mul_smul_comm]

/-- Ordered monomial formula `(x^α) φ_j = λ_j(α) • x^α` for the graded twist homomorphism `φ_j`. -/
theorem stepTwistAlgHom_monomial (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (α : Fin c → ℕ) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    (stepTwistAlgHom k a q ha hm (qciMonomial k a (qciStepParam q j_prev) α)).val =
      (stepMonomialFactor q j α : kˣ) • qciMonomial k a (qciStepParam q j) α := by
  intro j j_prev _
  have hsplit : List.finRange c =
      (List.finRange c).take j.1 ++ (j :: (List.finRange c).drop (j.1 + 1)) := by
    have hdrop : (List.finRange c).drop j.1 = j :: (List.finRange c).drop (j.1 + 1) := by
      have hlen : j.1 < (List.finRange c).length := (List.length_finRange (n := c)).symm ▸ j.2
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      simp [j]
    rw [← hdrop, List.take_append_drop]
  have hmap : stepTwistAlgHom k a q ha hm (qciMonomial k a (qciStepParam q j_prev) α) =
      (((List.finRange c).map fun i ↦ (stepTwistGen k a q ha j i) ^ (α i)).prod) := by
    rw [qciMonomial_def, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, map_pow, stepTwistAlgHom_gen]
  rw [hmap, hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← mul_assoc]
  have hj_not_take : j ∉ (List.finRange c).take j.1 := by
    intro hj
    rw [List.mem_iff_getElem] at hj
    obtain ⟨idx, hidx, heq⟩ := hj
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt j.2)] at hidx
    rw [List.getElem_take, List.getElem_finRange] at heq
    have hval : idx = j.1 := congrArg Fin.val heq
    omega
  have hj_not_drop : j ∉ (List.finRange c).drop (j.1 + 1) := by
    intro hj
    rw [List.mem_iff_getElem] at hj
    obtain ⟨idx, _, heq⟩ := hj
    rw [List.getElem_drop, List.getElem_finRange] at heq
    have hval : j.1 + 1 + idx = j.1 := congrArg Fin.val heq
    omega
  obtain ⟨htake_val, _⟩ := stepTwist_list_prod_val_of_not_mem k a q ha j α _ hj_not_take
  obtain ⟨hdrop_val, hdrop_mem⟩ := stepTwist_list_prod_val_of_not_mem k a q ha j α _ hj_not_drop
  have hj_pow : (stepTwistGen k a q ha j j) ^ (α j) =
      ⟨(qciGen k a (qciStepParam q j) j) ^ (α j)⟩ := by
    ext
    exact stepTwistGen_pow_val k a q ha j j (α j)
  have hdrop_eq : (((List.finRange c).drop (j.1 + 1)).map fun i ↦
      (stepTwistGen k a q ha j i) ^ (α i)).prod =
      ⟨(((List.finRange c).drop (j.1 + 1)).map fun i ↦
        (qciGen k a (qciStepParam q j) i) ^ (α i)).prod⟩ := by
    ext
    exact hdrop_val
  have hj_mem := qciGen_pow_mem_coordPiece_same a (qciStepParam q j) ha j (α j)
  rw [hdrop_eq, leftZhangTwist_mul_val_of_mem _ _ _ _ hdrop_mem, zpow_zero, AlgEquiv.one_apply,
    hj_pow, leftZhangTwist_mul_val_of_mem _ _ _ _ hj_mem, htake_val,
    stepDiagAut_zpow_take_prod k a q j α (α j : ℤ), smul_mul_assoc, smul_mul_assoc,
    ← stepMonomialFactor_def]
  congr 1
  rw [qciMonomial_def]
  conv_rhs => rw [hsplit]
  rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons, ← mul_assoc]

/-- Bijectivity of the stage-transition `k`-algebra homomorphism `φ_j : B_{j-1} →ₐ[k] B_j^{σ_j}`. -/
theorem stepTwistAlgHom_bijective (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c) :
    let j : Fin c := ⟨m + 1, hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    Function.Bijective (stepTwistAlgHom k a q ha hm) := by
  intro j _
  let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let b_prev := qciBasis k a (qciStepParam q j_prev) ha
  let b_curr := qciBasis k a (qciStepParam q j) ha
  let eTwist := leftZhangTwistLinearEquiv 𝒜_j (stepDiagAut k a q j)
    (stepDiagAut_mem_coordPiece k a q j)
  let ψ : QCIStepAlg k a q j_prev →ₗ[k] QCIStepAlg k a q j :=
    eTwist.symm.toLinearMap.comp (stepTwistAlgHom k a q ha hm).toLinearMap
  let ψ_inv : QCIStepAlg k a q j →ₗ[k] QCIStepAlg k a q j_prev :=
    b_curr.constr k fun α ↦ (((stepMonomialFactor q j α.1)⁻¹ : kˣ) : k) • b_prev α
  have hψ_basis : ∀ α : QCIExp a,
      ψ (b_prev α) = ((stepMonomialFactor q j α.1 : kˣ) : k) • b_curr α := by
    intro α
    dsimp only [ψ, eTwist, b_prev, b_curr, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
    rw [leftZhangTwistLinearEquiv_symm_apply, qciBasis_apply, qciBasis_apply,
      stepTwistAlgHom_monomial k a q ha hm α.1, Units.smul_def]
  have hleft : ψ_inv.comp ψ = LinearMap.id := by
    apply b_prev.ext
    intro α
    rw [LinearMap.comp_apply, LinearMap.id_apply, hψ_basis α, map_smul]
    dsimp only [ψ_inv]
    rw [Module.Basis.constr_basis, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul]
  have hright : ψ.comp ψ_inv = LinearMap.id := by
    apply b_curr.ext
    intro α
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    dsimp only [ψ_inv]
    rw [Module.Basis.constr_basis, map_smul, hψ_basis α, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]
  have hbij_ψ : Function.Bijective ψ := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨ψ_inv y, LinearMap.congr_fun hright y⟩⟩
    have h1 : ψ_inv (ψ x) = x := LinearMap.congr_fun hleft x
    have h2 : ψ_inv (ψ y) = y := LinearMap.congr_fun hleft y
    exact h1.symm.trans ((congrArg ψ_inv hxy).trans h2)
  have hcomp : (stepTwistAlgHom k a q ha hm : QCIStepAlg k a q j_prev → _) = eTwist ∘ ψ := by
    funext x
    ext
    dsimp only [Function.comp_apply, eTwist, ψ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
    simp
  rw [hcomp]
  exact eTwist.bijective.comp hbij_ψ

/-- Stage-transition `k`-algebra isomorphism `φ_j : B_{j-1} ≃ₐ[k] B_j^{σ_j}`. -/
noncomputable def stepTwistAlgEquiv (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    QCIStepAlg k a q j_prev ≃ₐ[k]
      LeftZhangTwist (qciCoordPiece k a (qciStepParam q j) j)
        (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j) :=
  let j : Fin c := ⟨m + 1, hm⟩
  let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
    qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  AlgEquiv.ofBijective (stepTwistAlgHom k a q ha hm) (stepTwistAlgHom_bijective k a q ha hm)

@[simp]
theorem stepTwistAlgEquiv_apply (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (x : QCIStepAlg k a q ⟨m, Nat.lt_of_succ_lt hm⟩) :
    let j : Fin c := ⟨m + 1, hm⟩
    let _ : GradedAlgebra (qciCoordPiece k a (qciStepParam q j) j) :=
      qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    stepTwistAlgEquiv k a q ha hm x = stepTwistAlgHom k a q ha hm x := by
  rfl

/-- `stepTwistAlgEquiv` preserves and reflects the `j`-th coordinate `ℤ`-grading. -/
theorem stepTwistAlgEquiv_mem_piece_iff (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    {d : ℤ} {x : QCIStepAlg k a q ⟨m, Nat.lt_of_succ_lt hm⟩} :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
    let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    stepTwistAlgEquiv k a q ha hm x ∈
        leftZhangTwistPiece 𝒜_j (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j) d ↔
      x ∈ qciCoordPiece k a (qciStepParam q j_prev) j d := by
  intro j j_prev 𝒜_j _
  let 𝒜_prev := qciCoordPiece k a (qciStepParam q j_prev) j
  let _ : GradedAlgebra 𝒜_prev := qciCoordGradedAlgebra k a (qciStepParam q j_prev) ha j
  let ℬ_j := leftZhangTwistPiece 𝒜_j (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j)
  let b_prev := qciBasis k a (qciStepParam q j_prev) ha
  let proj_prev (e : ℤ) : QCIStepAlg k a q j_prev →ₗ[k] QCIStepAlg k a q j_prev :=
    (𝒜_prev e).subtype.comp
      ((DirectSum.component k ℤ (fun t ↦ 𝒜_prev t) e).comp
        (DirectSum.decomposeLinearEquiv 𝒜_prev).toLinearMap)
  let proj_curr (e : ℤ) : QCIStepAlg k a q j →ₗ[k] QCIStepAlg k a q j :=
    (𝒜_j e).subtype.comp
      ((DirectSum.component k ℤ (fun t ↦ 𝒜_j t) e).comp
        (DirectSum.decomposeLinearEquiv 𝒜_j).toLinearMap)
  have hproj_prev_apply (e : ℤ) (y : QCIStepAlg k a q j_prev) :
      proj_prev e y = (DirectSum.decompose 𝒜_prev y e : QCIStepAlg k a q j_prev) := rfl
  have hproj_curr_apply (e : ℤ) (y : QCIStepAlg k a q j) :
      proj_curr e y = (DirectSum.decompose 𝒜_j y e : QCIStepAlg k a q j) := rfl
  have hproj_prev_basis (e : ℤ) (α : QCIExp a) :
      proj_prev e (b_prev α) = if (α.1 j : ℤ) = e then b_prev α else 0 := by
    rw [hproj_prev_apply]
    dsimp only [b_prev]
    rw [qciBasis_apply]
    by_cases hαe : (α.1 j : ℤ) = e
    · subst hαe
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        DirectSum.decompose_of_mem_same 𝒜_prev
          (qciMonomial_mem_coordPiece k a (qciStepParam q j_prev) j α)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαe,
        DirectSum.decompose_of_mem_ne 𝒜_prev
          (qciMonomial_mem_coordPiece k a (qciStepParam q j_prev) j α) hαe]
  have hfwd : ∀ {e : ℤ} {y : QCIStepAlg k a q j_prev},
      y ∈ 𝒜_prev e → stepTwistAlgEquiv k a q ha hm y ∈ ℬ_j e := by
    intro e y hy
    have hy_eq : proj_prev e y = y := by
      rw [hproj_prev_apply, DirectSum.decompose_of_mem_same 𝒜_prev hy]
    rw [← hy_eq, ← b_prev.sum_repr y, map_sum, map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [hproj_prev_basis]
    by_cases hαe : (α.1 j : ℤ) = e
    · subst hαe
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      dsimp only [b_prev]
      rw [qciBasis_apply, mem_leftZhangTwistPiece_iff, stepTwistAlgEquiv_apply,
        stepTwistAlgHom_monomial]
      exact Submodule.smul_mem _ _ (qciMonomial_mem_coordPiece k a (qciStepParam q j) j α)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαe, map_zero]
      exact Submodule.zero_mem _
  refine ⟨fun hx ↦ ?_, hfwd⟩
  have hxd_mem : proj_prev d x ∈ 𝒜_prev d := (DirectSum.decompose 𝒜_prev x d).2
  suffices hxeq : x = proj_prev d x by
    rwa [hxeq]
  apply (stepTwistAlgEquiv k a q ha hm).injective
  ext
  have hx_val : (stepTwistAlgEquiv k a q ha hm x).val ∈ 𝒜_j d :=
    (mem_leftZhangTwistPiece_iff _ _ _).mp hx
  have hval_proj : proj_curr d (stepTwistAlgEquiv k a q ha hm x).val =
      (stepTwistAlgEquiv k a q ha hm x).val := by
    rw [hproj_curr_apply, DirectSum.decompose_of_mem_same 𝒜_j hx_val]
  rw [← hval_proj]
  conv_lhs => rw [← b_prev.sum_repr x]
  conv_rhs => rw [← b_prev.sum_repr x]
  let valMap : QCIStepAlg k a q j_prev →ₗ[k] QCIStepAlg k a q j :=
    (leftZhangTwistLinearEquiv 𝒜_j (stepDiagAut k a q j)
      (stepDiagAut_mem_coordPiece k a q j)).symm.toLinearMap.comp
      (stepTwistAlgEquiv k a q ha hm).toLinearMap
  have hval_eq (y : QCIStepAlg k a q j_prev) :
      (stepTwistAlgEquiv k a q ha hm y).val = valMap y := by
    dsimp only [valMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      LinearEquiv.coe_toLinearMap]
    rw [leftZhangTwistLinearEquiv_symm_apply]
  rw [hval_eq, hval_eq, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [hproj_prev_basis]
  have hval_basis : valMap (b_prev α) =
      ((stepMonomialFactor q j α.1 : kˣ) : k) • qciMonomial k a (qciStepParam q j) α.1 := by
    rw [← hval_eq]
    dsimp only [b_prev]
    rw [qciBasis_apply, stepTwistAlgEquiv_apply, stepTwistAlgHom_monomial, Units.smul_def]
  by_cases hαd : (α.1 j : ℤ) = d
  · subst hαd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hval_basis, map_smul, hproj_curr_apply,
      DirectSum.decompose_of_mem_same 𝒜_j
        (qciMonomial_mem_coordPiece k a (qciStepParam q j) j α)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαd, map_zero, hval_basis, map_smul,
      hproj_curr_apply,
      DirectSum.decompose_of_mem_ne 𝒜_j
        (qciMonomial_mem_coordPiece k a (qciStepParam q j) j α) hαd,
      smul_zero]

end IntermediateAlgebras

/-! ### 3. Module Transport Step `R_j F_{σ_j}` and Induction Invariants
(`eq:induction-invariants`) -/

section ModuleTransport

section RestrictScalarsAlgEquiv

variable {k : Type u} [Field k] {A' B' : Type u} [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']

/-- Equivalence of module categories `ModuleCat B' ≌ ModuleCat A'` induced by restriction of
scalars along a `k`-algebra equivalence `φ : A' ≃ₐ[k] B'`. -/
noncomputable abbrev restrictScalarsAlgEquiv (φ : A' ≃ₐ[k] B') :
    ModuleCat.{u} B' ≌ ModuleCat.{u} A' :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv φ.toRingEquiv

/-- Restriction of scalars along a `k`-algebra homomorphism is `k`-linear. -/
scoped instance instLinearRestrictScalarsAlgHom (f : A' →ₐ[k] B') :
    (ModuleCat.restrictScalars.{u} f.toRingHom).Linear k where
  map_smul {M _} g r := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change algebraMap k B' r • g.hom (show M from x) =
      f (algebraMap k A' r) • g.hom (show M from x)
    rw [f.commutes]

/-- Restriction of scalars along a `k`-algebra equivalence preserves and reflects finite
generation. -/
theorem finite_restrictScalarsAlgEquiv_iff (φ : A' ≃ₐ[k] B') (M : ModuleCat.{u} B') :
    Module.Finite A' ((ModuleCat.restrictScalars φ.toRingHom).obj M) ↔ Module.Finite B' M :=
  φ.toRingHom.finite_restrictScalars_iff φ.surjective M

/-- Restriction of scalars along a `k`-algebra equivalence preserves `k`-vector space dimension. -/
theorem finrank_restrictScalarsAlgEquiv (φ : A' ≃ₐ[k] B') (M : ModuleCat.{u} B') :
    Module.finrank k
        ((ModuleCat.restrictScalars (algebraMap k A')).obj
          ((ModuleCat.restrictScalars φ.toRingHom).obj M)) =
      Module.finrank k ((ModuleCat.restrictScalars (algebraMap k B')).obj M) := by
  have hcomp : algebraMap k B' = φ.toRingHom.comp (algebraMap k A') := by
    ext r
    exact (φ.commutes r).symm
  exact (ModuleCat.restrictScalarsComp'App (algebraMap k A') φ.toRingHom (algebraMap k B')
    hcomp M).toLinearEquiv.symm.finrank_eq

/-- Restriction of scalars along a `k`-algebra equivalence preserves and reflects projectivity. -/
theorem projective_restrictScalarsAlgEquiv_iff (φ : A' ≃ₐ[k] B') (M : ModuleCat.{u} B') :
    Projective ((ModuleCat.restrictScalars φ.toRingHom).obj M) ↔ Projective M := by
  rw [← IsProjective.iff_projective, ← IsProjective.iff_projective]
  exact φ.toRingEquiv.projective_restrictScalars_iff M

/-- `k`-linear `Ext` isomorphism induced by restriction of scalars along `φ : A' ≃ₐ[k] B'`. -/
noncomputable def extRestrictScalarsAlgEquiv (φ : A' ≃ₐ[k] B') (M N : ModuleCat.{u} B')
    (n : ℕ) :
    Ext.{u} M N n ≃ₗ[k]
      Ext.{u} ((ModuleCat.restrictScalars φ.toRingHom).obj M)
        ((ModuleCat.restrictScalars φ.toRingHom).obj N) n :=
  TauCeti.extLinearEquivOfEquivalence k (restrictScalarsAlgEquiv φ) M N n

/-- Vanishing of `Ext^n` is preserved and reflected under restriction of scalars along a
`k`-algebra equivalence. -/
theorem subsingleton_ext_restrictScalarsAlgEquiv_iff (φ : A' ≃ₐ[k] B')
    (M N : ModuleCat.{u} B') (n : ℕ) :
    Subsingleton (Ext.{u} ((ModuleCat.restrictScalars φ.toRingHom).obj M)
        ((ModuleCat.restrictScalars φ.toRingHom).obj N) n) ↔
      Subsingleton (Ext.{u} M N n) :=
  (extRestrictScalarsAlgEquiv φ M N n).symm.toEquiv.subsingleton_congr

end RestrictScalarsAlgEquiv

/-- Graded restriction functor `R_j : gmod(B_j^{σ_j}) ⥤ gmod(B_{j-1})` (with respect to the `j`-th
coordinate grading) obtained by restricting scalars along `stepTwistAlgEquiv`. -/
noncomputable def stepGradedRestrictFunctor (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
    let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    TauCeti.GradedModuleCat.{u}
        (leftZhangTwistPiece 𝒜_j (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j)) ⥤
      TauCeti.GradedModuleCat.{u} (qciCoordPiece k a (qciStepParam q j_prev) j) :=
  let j : Fin c := ⟨m + 1, hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  TauCeti.GradedModuleCat.restrictScalars
    (stepTwistAlgEquiv k a q ha hm).toAlgHom
    (TauCeti.GradedModuleCat.map_mem_of_algEquiv
      (fun _ _ ↦ stepTwistAlgEquiv_mem_piece_iff k a q ha hm))

/-- Graded module category equivalence `R_j : gmod(B_j^{σ_j}) ≌ gmod(B_{j-1})` (with respect to the
`j`-th coordinate grading) induced by `stepTwistAlgEquiv`. -/
noncomputable def stepGradedRestrictEquivalence (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c) :
    let j : Fin c := ⟨m + 1, hm⟩
    let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
    let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
    let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    TauCeti.GradedModuleCat.{u}
        (leftZhangTwistPiece 𝒜_j (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j)) ≌
      TauCeti.GradedModuleCat.{u} (qciCoordPiece k a (qciStepParam q j_prev) j) :=
  let j : Fin c := ⟨m + 1, hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  TauCeti.GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv
    (stepTwistAlgEquiv k a q ha hm)
    (fun _ _ ↦ stepTwistAlgEquiv_mem_piece_iff k a q ha hm)

theorem stepGradedRestrictEquivalence_functor (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c) :
    (stepGradedRestrictEquivalence k a q ha hm).functor =
      stepGradedRestrictFunctor k a q ha hm := by
  let j : Fin c := ⟨m + 1, hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  exact TauCeti.GradedModuleCat.restrictScalarsEquivalenceOfAlgEquiv_functor
    (e := stepTwistAlgEquiv k a q ha hm)
    (he := fun _ _ ↦ stepTwistAlgEquiv_mem_piece_iff k a q ha hm)

/-- Ordinary `B_{j-1}`-module `M_{j-1}` underlying `R_j F_{σ_j}(M̃_j)` for a `j`-th coordinate
graded `B_j`-module `M̃_j`. -/
@[expose]
noncomputable def stepTransportObj (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (M : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q ⟨m + 1, hm⟩) ⟨m + 1, hm⟩)) :
    ModuleCat.{u} (QCIStepAlg k a q ⟨m, Nat.lt_of_succ_lt hm⟩) :=
  let j : Fin c := ⟨m + 1, hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  (ModuleCat.restrictScalars (stepTwistAlgEquiv k a q ha hm).toRingHom).obj
    (TauCeti.GradedModuleCat.toModuleCat.obj
      ((leftZhangTwistFunctor 𝒜_j (stepDiagAut k a q j)
        (stepDiagAut_mem_coordPiece k a q j)).obj M))

/-- Canonical `B_{j-1}`-module isomorphism identifying the ungraded module underlying
`(stepGradedRestrictFunctor ...).obj (F_{σ_j}(M̃_j))` with `stepTransportObj`. -/
noncomputable def toModuleCatStepGradedRestrictIso (k : Type u) [Field k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ}
    (hm : m + 1 < c)
    (M : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q ⟨m + 1, hm⟩) ⟨m + 1, hm⟩)) :
    let j : Fin c := ⟨m + 1, hm⟩
    let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
    let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
    TauCeti.GradedModuleCat.toModuleCat.obj
      ((stepGradedRestrictFunctor k a q ha hm).obj
        ((leftZhangTwistFunctor 𝒜_j (stepDiagAut k a q j)
          (stepDiagAut_mem_coordPiece k a q j)).obj M)) ≅
      stepTransportObj k a q ha hm M := by
  intro j 𝒜_j _
  rw [stepGradedRestrictFunctor, TauCeti.GradedModuleCat.restrictScalars_obj]
  exact (TauCeti.GradedModuleCat.restrictScalarsObjLinearEquiv
    (stepTwistAlgEquiv k a q ha hm).toAlgHom
    (TauCeti.GradedModuleCat.map_mem_of_algEquiv
      (fun _ _ ↦ stepTwistAlgEquiv_mem_piece_iff k a q ha hm))
    ((leftZhangTwistFunctor 𝒜_j (stepDiagAut k a q j)
      (stepDiagAut_mem_coordPiece k a q j)).obj M)).toModuleIso

/-- Homogeneous generator action on `M_{j-1}` for `i < j`: on degree-`r` elements `x ∈ (M̃_j)_r`,
`x_i` acts as `q_{ij}^{-r} • (x_i • x)`. -/
theorem stepMod_gen_smul_of_lt (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (M : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q ⟨m + 1, hm⟩) ⟨m + 1, hm⟩))
    {r : ℤ} {x : M} (hx : x ∈ M.grading.piece r) {i : Fin c} (hi : i < ⟨m + 1, hm⟩) :
    ((qciGen k a (qciStepParam q ⟨m, Nat.lt_of_succ_lt hm⟩) i •
        (show stepTransportObj k a q ha hm M from x)) : M) =
      ((q i ⟨m + 1, hm⟩) ^ (-r) : kˣ) •
        (qciGen k a (qciStepParam q ⟨m + 1, hm⟩) i • x) := by
  let j : Fin c := ⟨m + 1, hm⟩
  let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  change ((stepTwistAlgEquiv k a q ha hm (qciGen k a (qciStepParam q j_prev) i)) •
    (show leftZhangTwistObj 𝒜_j (stepDiagAut k a q j)
      (stepDiagAut_mem_coordPiece k a q j) M from x) : M) = _
  rw [leftZhangTwistObj_smul_of_mem _ _ _ M _ hx, stepTwistAlgEquiv_apply, stepTwistAlgHom_gen,
    stepTwistGen_val, stepDiagAut_zpow, qciDiagAut_gen, Pi.pow_apply, stepDiagAutParam_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h, inv_zpow, ← zpow_neg, ← Units.smul_def, smul_assoc]

/-- Homogeneous generator action on `M_{j-1}` for `j ≤ i`: on degree-`r` elements `x ∈ (M̃_j)_r`,
`x_i` acts unchanged as `x_i • x`. -/
theorem stepMod_gen_smul_of_le (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (M : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q ⟨m + 1, hm⟩) ⟨m + 1, hm⟩))
    {r : ℤ} {x : M} (hx : x ∈ M.grading.piece r) {i : Fin c} (hi : ⟨m + 1, hm⟩ ≤ i) :
    ((qciGen k a (qciStepParam q ⟨m, Nat.lt_of_succ_lt hm⟩) i •
        (show stepTransportObj k a q ha hm M from x)) : M) =
      qciGen k a (qciStepParam q ⟨m + 1, hm⟩) i • x := by
  let j : Fin c := ⟨m + 1, hm⟩
  let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  change ((stepTwistAlgEquiv k a q ha hm (qciGen k a (qciStepParam q j_prev) i)) •
    (show leftZhangTwistObj 𝒜_j (stepDiagAut k a q j)
      (stepDiagAut_mem_coordPiece k a q j) M from x) : M) = _
  rw [leftZhangTwistObj_smul_of_mem _ _ _ M _ hx, stepTwistAlgEquiv_apply, stepTwistAlgHom_gen,
    stepTwistGen_val, stepDiagAut_zpow, qciDiagAut_gen, Pi.pow_apply, stepDiagAutParam_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hi), one_zpow, Units.val_one, one_smul]

/-- Full ordered monomial action formula on `M_{j-1}`: on `x ∈ (M̃_j)_r`, the ordered monomial `x^α`
in `B_{j-1}` acts as `(∏_{i < j} q_{ij}^{-α_i (r + α_j)}) • (x^α • x)`. -/
theorem stepMod_monomial_smul (k : Type u) [Field k] {c : ℕ} (a : Fin c → ℕ)
    (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ} (hm : m + 1 < c)
    (M : TauCeti.GradedModuleCat.{u}
      (qciCoordPiece k a (qciStepParam q ⟨m + 1, hm⟩) ⟨m + 1, hm⟩))
    {r : ℤ} {x : M} (hx : x ∈ M.grading.piece r) (α : Fin c → ℕ) :
    ((qciMonomial k a (qciStepParam q ⟨m, Nat.lt_of_succ_lt hm⟩) α •
        (show stepTransportObj k a q ha hm M from x)) : M) =
      (∏ i ∈ Finset.univ.filter (· < (⟨m + 1, hm⟩ : Fin c)),
        (q i ⟨m + 1, hm⟩) ^ (-((α i : ℤ) * (r + (α ⟨m + 1, hm⟩ : ℤ))))) •
        (qciMonomial k a (qciStepParam q ⟨m + 1, hm⟩) α • x) := by
  let j : Fin c := ⟨m + 1, hm⟩
  let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  change ((stepTwistAlgEquiv k a q ha hm (qciMonomial k a (qciStepParam q j_prev) α)) •
    (show leftZhangTwistObj 𝒜_j (stepDiagAut k a q j)
      (stepDiagAut_mem_coordPiece k a q j) M from x) : M) = _
  rw [leftZhangTwistObj_smul_of_mem _ _ _ M _ hx, stepTwistAlgEquiv_apply,
    stepTwistAlgHom_monomial k a q ha hm α, Units.smul_def, map_smul, ← Units.smul_def,
    stepDiagAut_zpow, qciDiagAut_monomial, smul_smul, smul_assoc]
  congr 1
  have hprod_r : (∏ i : Fin c, ((stepDiagAutParam q j ^ r) i) ^ (α i)) =
      ∏ i ∈ Finset.univ.filter (· < j), (q i j) ^ (-((α i : ℤ) * r)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.filter (· < j)))]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hi).2
      rw [Pi.pow_apply, stepDiagAutParam_apply, ite_eq_left_iff.mpr fun h ↦ absurd hij h,
        inv_zpow, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    · intro i _ hi
      have hnij : ¬ i < j := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      rw [Pi.pow_apply, stepDiagAutParam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnij,
        one_zpow, one_pow]
  rw [hprod_r, stepMonomialFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_add]
  congr 1
  ring

/-- Over an algebraically closed field `k`, given a finite-dimensional left `B_j`-module `M_j` with
`Ext_{B_j}^1(M_j, M_j) = 0` and `Ext_{B_j}^2(M_j, M_j) = 0`, one-step graded Zhang twist and
restriction along `φ_j` produces a finite-dimensional left `B_{j-1}`-module `M_{j-1}` having the
same `k`-dimension, vanishing `Ext^1` and `Ext^2`, and equivalent projectivity. -/
theorem exists_step_module_transport (k : Type u) [Field k] [IsAlgClosed k] {c : ℕ}
    (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (ha : ∀ i : Fin c, 2 ≤ a i) {m : ℕ}
    (hm : m + 1 < c)
    (M_j : ModuleCat.{u} (QCIStepAlg k a q ⟨m + 1, hm⟩))
    [Module.Finite (QCIStepAlg k a q ⟨m + 1, hm⟩) M_j]
    (hExt1 : Subsingleton (Ext.{u} M_j M_j 1))
    (hExt2 : Subsingleton (Ext.{u} M_j M_j 2)) :
    ∃ (M_prev : ModuleCat.{u} (QCIStepAlg k a q ⟨m, Nat.lt_of_succ_lt hm⟩))
      (_ : Module.Finite (QCIStepAlg k a q ⟨m, Nat.lt_of_succ_lt hm⟩) M_prev),
      Module.finrank k
          ((ModuleCat.restrictScalars
            (algebraMap k (QCIStepAlg k a q ⟨m, Nat.lt_of_succ_lt hm⟩))).obj M_prev) =
        Module.finrank k
          ((ModuleCat.restrictScalars
            (algebraMap k (QCIStepAlg k a q ⟨m + 1, hm⟩))).obj M_j) ∧
      Subsingleton (Ext.{u} M_prev M_prev 1) ∧
      Subsingleton (Ext.{u} M_prev M_prev 2) ∧
      (Projective M_prev ↔ Projective M_j) := by
  let j : Fin c := ⟨m + 1, hm⟩
  let j_prev : Fin c := ⟨m, Nat.lt_of_succ_lt hm⟩
  let 𝒜_j := qciCoordPiece k a (qciStepParam q j) j
  let _ : GradedAlgebra 𝒜_j := qciCoordGradedAlgebra k a (qciStepParam q j) ha j
  have _ : FiniteDimensional k (QCIStepAlg k a q j) :=
    finiteDimensional_qciAlg k a (qciStepParam q j) ha
  obtain ⟨X, hX_fin, ⟨eX⟩⟩ :=
    exists_compatible_grading_of_isRigid 𝒜_j M_j ((isRigidModule_iff M_j).mpr hExt1)
  let U := TauCeti.GradedModuleCat.toModuleCat.obj X
  have hU_fin : Module.Finite (QCIStepAlg k a q j) U := hX_fin
  have hU_ext1 : Subsingleton (Ext.{u} U U 1) :=
    (TauCeti.extLinearEquivOfIso k eX eX 1).toEquiv.subsingleton_congr.mpr hExt1
  have hU_ext2 : Subsingleton (Ext.{u} U U 2) :=
    (TauCeti.extLinearEquivOfIso k eX eX 2).toEquiv.subsingleton_congr.mpr hExt2
  have htwist : ∀ d : ℤ,
      Nonempty ((algAutTwistFunctor (stepDiagAut k a q j ^ d)).obj U ≅ U) := by
    intro d
    obtain ⟨ed⟩ := rigid_qciDiagAut_twist_iso a (qciStepParam q j) ha U
      ((isRigidModule_iff U).mpr hU_ext1) (stepDiagAutParam q j ^ d)
    exact ⟨eqToIso (by rw [stepDiagAut_zpow]) ≪≫ ed⟩
  have hS : ∀ n ∈ ({1, 2} : Set ℕ), Subsingleton (Ext.{u} U U n) := by
    intro n hn
    rcases hn with rfl | rfl
    · exact hU_ext1
    · exact hU_ext2
  obtain ⟨htrans_ext, htrans_proj⟩ := transport_leftZhangTwist_ext_and_projective
    𝒜_j (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j) X ({1, 2} : Set ℕ) hS htwist
  let FX := (leftZhangTwistFunctor 𝒜_j (stepDiagAut k a q j)
    (stepDiagAut_mem_coordPiece k a q j)).obj X
  let N := TauCeti.GradedModuleCat.toModuleCat.obj FX
  let M_prev : ModuleCat.{u} (QCIStepAlg k a q j_prev) := stepTransportObj k a q ha hm X
  have hN_fin : Module.Finite _ N :=
    finite_leftZhangTwistFunctor_obj 𝒜_j (stepDiagAut k a q j)
      (stepDiagAut_mem_coordPiece k a q j) X
  have hM_prev_fin : Module.Finite (QCIStepAlg k a q j_prev) M_prev :=
    (finite_restrictScalarsAlgEquiv_iff (stepTwistAlgEquiv k a q ha hm) N).mpr hN_fin
  refine ⟨M_prev, hM_prev_fin, ?_, ?_, ?_, ?_⟩
  · have hfr1 : Module.finrank k
        ((ModuleCat.restrictScalars (algebraMap k (QCIStepAlg k a q j_prev))).obj M_prev) =
        Module.finrank k ((ModuleCat.restrictScalars (algebraMap k _)).obj N) :=
      finrank_restrictScalarsAlgEquiv (stepTwistAlgEquiv k a q ha hm) N
    have hfrN : Module.finrank k ((ModuleCat.restrictScalars (algebraMap k _)).obj N) =
        Module.finrank k FX :=
      (ModuleCat.restrictScalarsAlgebraMapIso (R := k) FX).toLinearEquiv.finrank_eq
    have hfrFX : Module.finrank k FX = Module.finrank k X :=
      finrank_leftZhangTwist_eq 𝒜_j (stepDiagAut k a q j) (stepDiagAut_mem_coordPiece k a q j) X
    have hfrU : Module.finrank k X =
        Module.finrank k ((ModuleCat.restrictScalars (algebraMap k _)).obj U) :=
      (ModuleCat.restrictScalarsAlgebraMapIso (R := k) X).toLinearEquiv.symm.finrank_eq
    have hfrMj : Module.finrank k ((ModuleCat.restrictScalars (algebraMap k _)).obj U) =
        Module.finrank k ((ModuleCat.restrictScalars (algebraMap k _)).obj M_j) :=
      ((ModuleCat.restrictScalars (algebraMap k (QCIStepAlg k a q j))).mapIso
        eX).toLinearEquiv.finrank_eq
    exact hfr1.trans (hfrN.trans (hfrFX.trans (hfrU.trans hfrMj)))
  · exact (subsingleton_ext_restrictScalarsAlgEquiv_iff
      (stepTwistAlgEquiv k a q ha hm) N N 1).mpr (htrans_ext 1 (by simp))
  · exact (subsingleton_ext_restrictScalarsAlgEquiv_iff
      (stepTwistAlgEquiv k a q ha hm) N N 2).mpr (htrans_ext 2 (by simp))
  · rw [show Projective M_prev ↔ Projective N from
        projective_restrictScalarsAlgEquiv_iff (stepTwistAlgEquiv k a q ha hm) N,
      htrans_proj]
    exact ⟨Projective.of_iso eX, Projective.of_iso eX.symm⟩

end ModuleTransport

/-! ### 4. Scalar Extension Isomorphism of Quantum Complete Intersections -/

section ScalarExtension

/-- Image of the commutation parameter matrix `q : Fin c → Fin c → kˣ` in `Kˣ` along a field
extension `K / k`. -/
def qciBaseChangeParam (k K : Type u) [Field k] [Field K] [Algebra k K] {c : ℕ}
    (q : Fin c → Fin c → kˣ) : Fin c → Fin c → Kˣ :=
  fun u v ↦ Units.map (algebraMap k K).toMonoidHom (q u v)

theorem qciBaseChangeParam_def (k K : Type u) [Field k] [Field K] [Algebra k K] {c : ℕ}
    (q : Fin c → Fin c → kˣ) :
    qciBaseChangeParam k K q = fun u v ↦ Units.map (algebraMap k K).toMonoidHom (q u v) := by
  rfl

@[simp, grind =]
theorem qciBaseChangeParam_apply (k K : Type u) [Field k] [Field K] [Algebra k K] {c : ℕ}
    (q : Fin c → Fin c → kˣ) (u v : Fin c) :
    qciBaseChangeParam k K q u v = Units.map (algebraMap k K).toMonoidHom (q u v) := by
  rfl

theorem coe_qciBaseChangeParam (k K : Type u) [Field k] [Field K] [Algebra k K] {c : ℕ}
    (q : Fin c → Fin c → kˣ) (u v : Fin c) :
    ((qciBaseChangeParam k K q u v : Kˣ) : K) = algebraMap k K (q u v) := by
  rfl

private noncomputable def qciBaseChangeToAlgHom (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) :
    K ⊗[k] QCIAlg k a q →ₐ[K] QCIAlg K a (qciBaseChangeParam k K q) :=
  let qK := qciBaseChangeParam k K q
  let C := QCIAlg K a qK
  let _ : Algebra k C := ((algebraMap K C).comp (algebraMap k K)).toAlgebra' fun r x ↦
    Algebra.commutes (algebraMap k K r) x
  let _ : IsScalarTower k K C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : QCIAlg k a q →ₐ[k] C :=
    qciLift (qciGen K a qK) (qciGen_pow_eq_zero) fun u v huv ↦ by
      rw [qciGen_mul_of_lt huv, coe_qciBaseChangeParam, IsScalarTower.algebraMap_smul]
  Algebra.TensorProduct.lift (Algebra.ofId K C) g fun s y ↦
    show Commute ((Algebra.ofId K C) s) (g y) from Algebra.commutes s (g y)

private lemma qciBaseChangeToAlgHom_tmul_gen (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (s : K) (i : Fin c) :
    qciBaseChangeToAlgHom k K a q (s ⊗ₜ[k] qciGen k a q i) =
      s • qciGen K a (qciBaseChangeParam k K q) i := by
  let qK := qciBaseChangeParam k K q
  let C := QCIAlg K a qK
  let _ : Algebra k C := ((algebraMap K C).comp (algebraMap k K)).toAlgebra' fun r x ↦
    Algebra.commutes (algebraMap k K r) x
  let _ : IsScalarTower k K C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [qciBaseChangeToAlgHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, qciLift_gen,
    ← Algebra.smul_def]

private noncomputable def qciBaseChangeFromAlgHom (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) :
    QCIAlg K a (qciBaseChangeParam k K q) →ₐ[K] K ⊗[k] QCIAlg k a q :=
  qciLift (fun i ↦ (1 : K) ⊗ₜ[k] qciGen k a q i)
    (fun i ↦ by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, qciGen_pow_eq_zero, TensorProduct.tmul_zero])
    (fun u v huv ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        qciGen_mul_of_lt huv, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        coe_qciBaseChangeParam, TensorProduct.smul_tmul', smul_eq_mul, mul_one])

private lemma qciBaseChangeFromAlgHom_gen (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (i : Fin c) :
    qciBaseChangeFromAlgHom k K a q (qciGen K a (qciBaseChangeParam k K q) i) =
      (1 : K) ⊗ₜ[k] qciGen k a q i := by
  exact qciLift_gen _ _ _ i

/-- Canonical `K`-algebra isomorphism `K ⊗[k] QCIAlg k a q ≃ₐ[K] QCIAlg K a q_K` identifying the
scalar extension of a quantum complete intersection over `k` with the quantum complete intersection
over `K` having the same exponents and mapped commutation parameters. -/
noncomputable def qciBaseChangeAlgEquiv (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) :
    K ⊗[k] QCIAlg k a q ≃ₐ[K] QCIAlg K a (qciBaseChangeParam k K q) :=
  AlgEquiv.ofAlgHom (qciBaseChangeToAlgHom k K a q) (qciBaseChangeFromAlgHom k K a q)
    (by
      ext i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, qciBaseChangeFromAlgHom_gen,
        qciBaseChangeToAlgHom_tmul_gen, one_smul])
    (by
      apply Algebra.TensorProduct.ext_ring
      ext i
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply,
        Algebra.TensorProduct.includeRight_apply, qciBaseChangeToAlgHom_tmul_gen, one_smul,
        qciBaseChangeFromAlgHom_gen])

@[simp]
theorem qciBaseChangeAlgEquiv_tmul_gen (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (s : K) (i : Fin c) :
    qciBaseChangeAlgEquiv k K a q (s ⊗ₜ[k] qciGen k a q i) =
      s • qciGen K a (qciBaseChangeParam k K q) i := by
  exact qciBaseChangeToAlgHom_tmul_gen k K a q s i

@[simp]
theorem qciBaseChangeAlgEquiv_symm_gen (k K : Type u) [Field k] [Field K] [Algebra k K]
    {c : ℕ} (a : Fin c → ℕ) (q : Fin c → Fin c → kˣ) (i : Fin c) :
    (qciBaseChangeAlgEquiv k K a q).symm (qciGen K a (qciBaseChangeParam k K q) i) =
      (1 : K) ⊗ₜ[k] qciGen k a q i := by
  apply (qciBaseChangeAlgEquiv k K a q).injective
  rw [AlgEquiv.apply_symm_apply, qciBaseChangeAlgEquiv_tmul_gen, one_smul]

end ScalarExtension

end Papers.arxiv_2609_24007
