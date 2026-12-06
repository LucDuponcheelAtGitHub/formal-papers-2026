module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Arskyi and Oksana Bezushchak,
   "When Is a Bogolyubov Automorphism Inner?", arXiv:2602.03993 (2026-02-03),
   https://arxiv.org/abs/2602.03993v1. Original paper copyright (c) 2026 Nikita Arskyi and
   Oksana Bezushchak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Core definitions for Bogolyubov automorphisms

This module provides the core definitions and basic API for studying when a Bogolyubov
automorphism of a Clifford algebra is inner (`arXiv:2602.03993v1`, Section 1).
All results use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_03993.negSelf`: negation `x ↦ -(φ x)` of a self-isometry, with
  `negSelf_def`, `negSelf_apply`, `toLinearMap_negSelf`, `negSelf_negSelf`, `negSelf_symm`, and
  `eq_negSelf_refl_iff`.
* `Papers.arxiv_2602_03993.restrictInvariant`: restriction of a self-isometry to a
  finite-dimensional invariant subspace, with `restrictInvariant_def`,
  `coe_restrictInvariant_apply`, and `toLinearMap_restrictInvariant`.
* `Papers.arxiv_2602_03993.IsInner`: inner algebra automorphisms, with `isInner_def`,
  `isInner_refl`, `isInner_symm`, and `isInner_trans`.
* `Papers.arxiv_2602_03993.bogolyubov_unique` and
  `Papers.arxiv_2602_03993.bogolyubov_existsUnique`: uniqueness and existence-uniqueness of the
  Bogolyubov automorphism extending a quadratic self-isometry.
* `Papers.arxiv_2602_03993.IsFinitary`: finite codimension of the `1`-eigenspace, with
  `isFinitary_def`, `eigenspace_invariant`, and `eigenspace_neg_one_eq_neg_eigenspace_one`.
-/

public section

namespace Papers.arxiv_2602_03993

open QuadraticMap CliffordAlgebra

section IsometryHelpers

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {Q : QuadraticMap R M N}

/-- Negation of a self-isometry `φ`, sending `x ↦ -(φ x)`. -/
def negSelf (φ : Q.IsometryEquiv Q) : Q.IsometryEquiv Q where
  toLinearEquiv := φ.toLinearEquiv.trans (LinearEquiv.neg R)
  map_app' m := by simp

/-- Definitional characterization of `negSelf`. -/
theorem negSelf_def (φ : Q.IsometryEquiv Q) :
    (negSelf φ).toLinearEquiv = φ.toLinearEquiv.trans (LinearEquiv.neg R) :=
  (rfl)

@[simp]
theorem negSelf_apply (φ : Q.IsometryEquiv Q) (m : M) : negSelf φ m = -(φ m) :=
  (rfl)

@[simp]
theorem toLinearMap_negSelf (φ : Q.IsometryEquiv Q) :
    (negSelf φ).toLinearMap = -φ.toLinearMap := by
  ext m
  simp

@[simp]
theorem negSelf_negSelf (φ : Q.IsometryEquiv Q) : negSelf (negSelf φ) = φ := by
  apply DFunLike.ext
  intro m
  simp

@[simp]
theorem negSelf_symm (φ : Q.IsometryEquiv Q) : (negSelf φ).symm = negSelf φ.symm := by
  apply DFunLike.ext
  intro m
  rw [IsometryEquiv.symm_apply_eq]
  simp

end IsometryHelpers

section QuadraticFormHelpers

/-- A self-isometry equals `-id` as an isometry if and only if its underlying linear map is
`-LinearMap.id`. -/
theorem eq_negSelf_refl_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (φ : Q.IsometryEquiv Q) :
    φ = negSelf (QuadraticMap.IsometryEquiv.refl Q) ↔ φ.toLinearMap = -LinearMap.id := by
  constructor
  · rintro rfl
    ext m
    simp
    rfl
  · intro h
    apply DFunLike.ext
    intro m
    have hm : φ m = -m := by simpa using LinearMap.congr_fun h m
    rw [negSelf_apply]
    exact hm

/-- Restricting a self-isometry of a quadratic form to a finite-dimensional invariant subspace. -/
def restrictInvariant {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : QuadraticForm F V} (φ : f.IsometryEquiv f) {W : Submodule F V}
    [FiniteDimensional F W] (hW : ∀ v ∈ W, φ v ∈ W) :
    (f.restrict W).IsometryEquiv (f.restrict W) where
  toLinearEquiv := φ.toLinearEquiv.ofSubmodules W W
    (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hW)
      (φ.toLinearEquiv.finrank_map_eq W))
  map_app' w := by
    simp only [QuadraticMap.restrict_apply, LinearEquiv.toFun_eq_coe,
      LinearEquiv.ofSubmodules_apply]
    exact φ.map_app w

/-- Definitional characterization of `restrictInvariant`. -/
theorem restrictInvariant_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : QuadraticForm F V} (φ : f.IsometryEquiv f) {W : Submodule F V}
    [FiniteDimensional F W] (hW : ∀ v ∈ W, φ v ∈ W) :
    (restrictInvariant φ hW).toLinearEquiv =
      φ.toLinearEquiv.ofSubmodules W W
        (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hW)
          (φ.toLinearEquiv.finrank_map_eq W)) :=
  (rfl)

@[simp]
theorem coe_restrictInvariant_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : QuadraticForm F V} (φ : f.IsometryEquiv f) {W : Submodule F V}
    [FiniteDimensional F W] (hW : ∀ v ∈ W, φ v ∈ W) (w : W) :
    (restrictInvariant φ hW w : V) = φ w :=
  (rfl)

@[simp]
theorem toLinearMap_restrictInvariant {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f : QuadraticForm F V} (φ : f.IsometryEquiv f) {W : Submodule F V}
    [FiniteDimensional F W] (hW : ∀ v ∈ W, φ v ∈ W) :
    (restrictInvariant φ hW).toLinearMap = φ.toLinearMap.restrict hW := by
  ext w
  rfl

end QuadraticFormHelpers

section InnerAutomorphisms

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An algebra automorphism `e : A ≃ₐ[R] A` is **inner** if it is given by conjugation by an
invertible element `x : Aˣ`. -/
def IsInner (e : A ≃ₐ[R] A) : Prop :=
  ∃ x : Aˣ, ∀ a : A, e a = (x : A) * a * (↑x⁻¹ : A)

/-- Unfolding lemma for `IsInner`. -/
theorem isInner_def (e : A ≃ₐ[R] A) :
    IsInner e ↔ ∃ x : Aˣ, ∀ a : A, e a = (x : A) * a * (↑x⁻¹ : A) :=
  Iff.rfl

@[simp]
theorem isInner_refl : IsInner (AlgEquiv.refl : A ≃ₐ[R] A) :=
  ⟨1, fun a ↦ by simp⟩

/-- The inverse of an inner algebra automorphism is inner. -/
theorem isInner_symm {e : A ≃ₐ[R] A} (he : IsInner e) : IsInner e.symm := by
  obtain ⟨x, hx⟩ := he
  refine ⟨x⁻¹, fun a ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, hx, inv_inv]
  simp only [mul_assoc, Units.mul_inv, mul_one]
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- The composition of two inner algebra automorphisms is inner. -/
theorem isInner_trans {e₁ e₂ : A ≃ₐ[R] A} (he₁ : IsInner e₁) (he₂ : IsInner e₂) :
    IsInner (e₁.trans e₂) := by
  obtain ⟨x, hx⟩ := he₁
  obtain ⟨y, hy⟩ := he₂
  refine ⟨y * x, fun a ↦ ?_⟩
  rw [AlgEquiv.trans_apply, hx, hy, Units.val_mul, mul_inv_rev, Units.val_mul]
  simp only [mul_assoc]

end InnerAutomorphisms

section BogolyubovUniqueness

/-- Uniqueness of the Bogolyubov automorphism extending a quadratic self-isometry `φ`. -/
theorem bogolyubov_unique {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : QuadraticForm R M} (φ : f.IsometryEquiv f)
    (e : CliffordAlgebra f ≃ₐ[R] CliffordAlgebra f)
    (he : ∀ m : M, e (ι f m) = ι f (φ m)) :
    e = equivOfIsometry φ := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext m
  simpa using he m

/-- Existence and uniqueness of the Bogolyubov automorphism extending a quadratic self-isometry
`φ`. -/
theorem bogolyubov_existsUnique {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : QuadraticForm R M} (φ : f.IsometryEquiv f) :
    ∃! e : CliffordAlgebra f ≃ₐ[R] CliffordAlgebra f, ∀ m : M, e (ι f m) = ι f (φ m) :=
  ⟨equivOfIsometry φ, fun m ↦ by simp, fun e he ↦ bogolyubov_unique φ e he⟩

end BogolyubovUniqueness

section EndomorphismHelpers

/-- A linear endomorphism `φ` is **finitary** if its `1`-eigenspace has finite codimension. -/
def IsFinitary {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Module.End F V) : Prop :=
  Module.Finite F (V ⧸ φ.eigenspace 1)

/-- Unfolding lemma for `IsFinitary`. -/
theorem isFinitary_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (φ : Module.End F V) :
    IsFinitary φ ↔ Module.Finite F (V ⧸ φ.eigenspace 1) :=
  Iff.rfl

/-- Every eigenspace of an endomorphism is invariant under that endomorphism. -/
theorem eigenspace_invariant {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : Module.End R M) (α : R) :
    φ.eigenspace α ≤ (φ.eigenspace α).comap φ := by
  intro x hx
  rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
  conv_lhs => rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]

/-- The `1`-eigenspace of `-φ` coincides with the `(-1)`-eigenspace of `φ`. -/
theorem eigenspace_neg_one_eq_neg_eigenspace_one {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (φ : Module.End R M) :
    (-φ).eigenspace 1 = φ.eigenspace (-1) := by
  ext x
  simp [neg_eq_iff_eq_neg]

end EndomorphismHelpers

end Papers.arxiv_2602_03993
