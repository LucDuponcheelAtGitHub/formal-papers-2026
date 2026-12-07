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

public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.SymmetricPower.Grading
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Analysis.MvPolynomial.FischerInner.Orthogonal
import PaperLib.RingTheory.MvPolynomial.Apolarity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Section 1 (Part 1): Bosonic Fock Space, Fischer–Bargmann Unitary, and Ladder Operators

This module formalizes the foundational bosonic Fock-space structures and operators from Section 1
of Trung Hoa Dinh, *Fock-Space Geometry and Demailly's Conjecture* (`arXiv:2609.05866v2`), under
standard Lean axioms:

1. **One-particle Hilbert space, bosonic sectors, and Fock space**: the mode space
   `OneParticleSpace n` (`ℂ^{n+1}` with orthonormal mode basis `modeBasis n`), the homogeneous
   Fischer–Bombieri sector `FischerHomogeneous n d`, the `d`-boson symmetric tensor sector
   `BosonicSector n d` (`Sym^d(ℂ^{n+1})`), and the full symmetric bosonic Fock space
   `BosonicFockSpace n` (`ℓ²`-direct sum of all particle-number sectors) with vacuum `fockVacuum n`.
2. **Finite-degree Fischer–Bargmann unitary, occupation kets, and ladder/number operators**:
   the isometric isomorphism `fischerBargmannUnitary n d` (`U_d`), normalized occupation states
   `occupationKet n d α` (`|α⟩`), creation and annihilation operators `creationOp` (`a_j†`) and
   `annihilationOp` (`a_j`) intertwined with coordinate multiplication and partial differentiation,
   and the boson number identity `numberOp n d = d • id`.
-/

public section

namespace Papers.arxiv_2609_05866

open MvPolynomial QuantumInformation
open scoped InnerProductSpace TensorProduct

/-! ### 1. One-Particle Mode Space, Homogeneous Fischer Sector, and Bosonic Fock Space -/

/-- One-particle Hilbert space `ℋ ≃ ℂ^{n+1}` for projective dimension `n`. -/
abbrev OneParticleSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin (n + 1))

/-- Standard orthonormal mode basis `{|e_0⟩, ..., |e_n⟩}` of `OneParticleSpace n`. -/
noncomputable def modeBasis (n : ℕ) : OrthonormalBasis (Fin (n + 1)) ℂ (OneParticleSpace n) :=
  EuclideanSpace.basisFun (Fin (n + 1)) ℂ

/-- Evaluating `modeBasis n` on mode `j` yields `EuclideanSpace.single j 1`. -/
@[simp, grind =]
theorem modeBasis_apply (n : ℕ) (j : Fin (n + 1)) :
    modeBasis n j = EuclideanSpace.single j 1 :=
  EuclideanSpace.basisFun_apply (Fin (n + 1)) ℂ j

/-- Coordinates of `ψ : OneParticleSpace n` in `(modeBasis n).toBasis` agree with `ψ.ofLp`. -/
theorem modeBasis_repr_apply (n : ℕ) (ψ : OneParticleSpace n) (j : Fin (n + 1)) :
    (modeBasis n).toBasis.repr ψ j = ψ.ofLp j := by
  simp [modeBasis]

/-- Degree-`d` homogeneous polynomial subspace inside
`MvPolynomial.FischerSpace (Fin (n + 1)) ℂ`. -/
noncomputable def FischerHomogeneous (n d : ℕ) :
    Submodule ℂ (FischerSpace (Fin (n + 1)) ℂ) :=
  (homogeneousSubmodule (Fin (n + 1)) ℂ d).map FischerSpace.equiv.toLinearMap

/-- Definitional expansion of `FischerHomogeneous n d`. -/
theorem fischerHomogeneous_def (n d : ℕ) :
    FischerHomogeneous n d =
      (homogeneousSubmodule (Fin (n + 1)) ℂ d).map FischerSpace.equiv.toLinearMap := (rfl)

/-- Membership in `FischerHomogeneous n d` holds iff the underlying polynomial is homogeneous of
degree `d`. -/
@[simp, grind =]
theorem mem_fischerHomogeneous_iff {n d : ℕ} {u : FischerSpace (Fin (n + 1)) ℂ} :
    u ∈ FischerHomogeneous n d ↔ u.ofFischer ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d := by
  rw [fischerHomogeneous_def, Submodule.mem_map]
  exact ⟨fun ⟨p, hp, hpu⟩ ↦ by simpa [← hpu] using hp,
    fun hu ↦ ⟨u.ofFischer, hu, FischerSpace.toFischer_ofFischer u⟩⟩

/-- Canonical `ℂ`-linear equivalence between `homogeneousSubmodule (Fin (n + 1)) ℂ d` and
`FischerHomogeneous n d`. -/
noncomputable def fischerHomogeneousEquiv (n d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d ≃ₗ[ℂ] FischerHomogeneous n d :=
  Submodule.equivMapOfInjective FischerSpace.equiv.toLinearMap FischerSpace.equiv.injective _

@[simp, grind =]
theorem coe_fischerHomogeneousEquiv_apply (n d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (fischerHomogeneousEquiv n d p : FischerSpace (Fin (n + 1)) ℂ) =
      FischerSpace.toFischer p.1 := (rfl)

@[simp, grind =]
theorem coe_fischerHomogeneousEquiv_symm_apply (n d : ℕ) (u : FischerHomogeneous n d) :
    ((fischerHomogeneousEquiv n d).symm u : MvPolynomial (Fin (n + 1)) ℂ) = u.1.ofFischer :=
  congrArg (fun x : FischerHomogeneous n d ↦ x.1.ofFischer)
    ((fischerHomogeneousEquiv n d).apply_symm_apply u)

/-- Algebraic identification of `Sym[ℂ]^d(OneParticleSpace n)` with degree-`d` homogeneous
polynomials in the mode basis. -/
noncomputable def symToHomogeneousPoly (n d : ℕ) :
    Sym[ℂ]^d(OneParticleSpace n) ≃ₗ[ℂ] homogeneousSubmodule (Fin (n + 1)) ℂ d :=
  (TauCeti.SymmetricPower.equivHomogeneous (R := ℂ) (M := OneParticleSpace n) d).trans
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial ℂ (OneParticleSpace n)
      (modeBasis n).toBasis d)

/-- Underlying polynomial of `symToHomogeneousPoly n d x`. -/
theorem coe_symToHomogeneousPoly_apply (n d : ℕ) (x : Sym[ℂ]^d(OneParticleSpace n)) :
    (symToHomogeneousPoly n d x : MvPolynomial (Fin (n + 1)) ℂ) =
      SymmetricAlgebra.equivMvPolynomial (modeBasis n).toBasis
        (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (OneParticleSpace n) d x) := by
  rw [symToHomogeneousPoly, LinearEquiv.trans_apply,
    TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleEquivMvPolynomial_apply,
    TauCeti.SymmetricPower.coe_equivHomogeneous_apply]

private theorem equivMvPolynomial_modeBasis_ι (n : ℕ) (ψ : OneParticleSpace n) :
    SymmetricAlgebra.equivMvPolynomial (modeBasis n).toBasis
        (SymmetricAlgebra.ι ℂ (OneParticleSpace n) ψ) =
      linearForm ψ.ofLp := by
  rw [SymmetricAlgebra.equivMvPolynomial_ι, Module.Basis.constr_apply_fintype, linearForm_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Module.Basis.equivFun_apply, modeBasis_repr_apply, smul_eq_C_mul]

private theorem sqrt_factorial_pos (d : ℕ) : 0 < Real.sqrt (d.factorial : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))

private theorem sqrt_factorial_ne_zero (d : ℕ) : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sqrt_factorial_pos d).ne'

/-- Symmetric `d`-boson Hilbert sector `ℋ_d = Sym^d(ℋ)` over `OneParticleSpace n`. -/
@[ext]
structure BosonicSector (n d : ℕ) where
  /-- Underlying symmetric `d`-tensor in `Sym[ℂ]^d(OneParticleSpace n)`. -/
  ofSym : Sym[ℂ]^d(OneParticleSpace n)

namespace BosonicSector

/-- Canonical constructor wrapping a symmetric tensor into `BosonicSector n d`. -/
@[expose] def toSym {n d : ℕ} (x : Sym[ℂ]^d(OneParticleSpace n)) : BosonicSector n d := ⟨x⟩

@[simp, grind =]
theorem ofSym_toSym {n d : ℕ} (x : Sym[ℂ]^d(OneParticleSpace n)) : (toSym x).ofSym = x := rfl

@[simp, grind =]
theorem toSym_ofSym {n d : ℕ} (x : BosonicSector n d) : toSym x.ofSym = x := rfl

/-- `ofSym` is injective on `BosonicSector n d`. -/
theorem ofSym_injective (n d : ℕ) : Function.Injective (ofSym (n := n) (d := d)) :=
  fun _ _ ↦ BosonicSector.ext

noncomputable instance instZero (n d : ℕ) : Zero (BosonicSector n d) := ⟨⟨0⟩⟩
noncomputable instance instAdd (n d : ℕ) : Add (BosonicSector n d) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
noncomputable instance instNeg (n d : ℕ) : Neg (BosonicSector n d) := ⟨fun x ↦ ⟨-x.1⟩⟩
noncomputable instance instSub (n d : ℕ) : Sub (BosonicSector n d) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
noncomputable instance instSMul (n d : ℕ) {M : Type*} [SMul M (Sym[ℂ]^d(OneParticleSpace n))] :
    SMul M (BosonicSector n d) := ⟨fun c x ↦ ⟨c • x.1⟩⟩

noncomputable instance instAddCommGroup (n d : ℕ) : AddCommGroup (BosonicSector n d) :=
  (ofSym_injective n d).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule (n d : ℕ) : Module ℂ (BosonicSector n d) :=
  Function.Injective.module ℂ ⟨⟨ofSym, rfl⟩, fun _ _ ↦ rfl⟩ (ofSym_injective n d) (fun _ _ ↦ rfl)

@[simp, grind =] theorem ofSym_zero (n d : ℕ) : (0 : BosonicSector n d).ofSym = 0 := rfl
@[simp, grind =] theorem ofSym_add {n d : ℕ} (x y : BosonicSector n d) :
    (x + y).ofSym = x.ofSym + y.ofSym := rfl
@[simp, grind =] theorem ofSym_neg {n d : ℕ} (x : BosonicSector n d) :
    (-x).ofSym = -x.ofSym := rfl
@[simp, grind =] theorem ofSym_sub {n d : ℕ} (x y : BosonicSector n d) :
    (x - y).ofSym = x.ofSym - y.ofSym := rfl
@[simp, grind =] theorem ofSym_smul {n d : ℕ} (c : ℂ) (x : BosonicSector n d) :
    (c • x).ofSym = c • x.ofSym := rfl

@[simp, grind =] theorem ofSym_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BosonicSector n d) :
    (∑ i ∈ s, f i).ofSym = ∑ i ∈ s, (f i).ofSym :=
  map_sum ({ toFun := ofSym, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    BosonicSector n d →+ Sym[ℂ]^d(OneParticleSpace n)) f s

@[simp, grind =] theorem toSym_zero (n d : ℕ) : toSym (0 : Sym[ℂ]^d(OneParticleSpace n)) = 0 := rfl
@[simp, grind =] theorem toSym_add {n d : ℕ} (x y : Sym[ℂ]^d(OneParticleSpace n)) :
    toSym (x + y) = toSym x + toSym y := rfl
@[simp, grind =] theorem toSym_smul {n d : ℕ} (c : ℂ) (x : Sym[ℂ]^d(OneParticleSpace n)) :
    toSym (c • x) = c • toSym x := rfl

/-- Canonical `ℂ`-linear equivalence `Sym[ℂ]^d(OneParticleSpace n) ≃ₗ[ℂ] BosonicSector n d`. -/
noncomputable def symEquiv (n d : ℕ) :
    Sym[ℂ]^d(OneParticleSpace n) ≃ₗ[ℂ] BosonicSector n d where
  toFun := toSym
  invFun := ofSym
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem symEquiv_apply (n d : ℕ) (x : Sym[ℂ]^d(OneParticleSpace n)) :
    symEquiv n d x = toSym x := (rfl)

@[simp, grind =] theorem symEquiv_symm_apply (n d : ℕ) (x : BosonicSector n d) :
    (symEquiv n d).symm x = x.ofSym := (rfl)

end BosonicSector

/-- Inverse Fischer–Bargmann polynomial realization `U_d⁻¹ : ℋ_d ≃ₗ[ℂ] S_d`, mapping a pure
product state `|ψ⟩^{⊗ d}` to `L_ψ^d / √(d!)`. -/
noncomputable def bosonicToPoly (n d : ℕ) :
    BosonicSector n d ≃ₗ[ℂ] homogeneousSubmodule (Fin (n + 1)) ℂ d where
  toFun x := (Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ • symToHomogeneousPoly n d x.ofSym
  invFun p := BosonicSector.toSym ((symToHomogeneousPoly n d).symm
    ((Real.sqrt (d.factorial : ℝ) : ℂ) • p))
  left_inv x := by
    apply (BosonicSector.ofSym_injective n d)
    simp only [BosonicSector.ofSym_toSym, LinearEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (sqrt_factorial_ne_zero d), one_smul]
  right_inv p := by
    simp only [BosonicSector.ofSym_toSym, map_smul, LinearEquiv.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ (sqrt_factorial_ne_zero d), one_smul]
  map_add' x y := by simp
  map_smul' c x := by simp [smul_comm c]

/-- Fischer–Bargmann polynomial-to-boson realization `U_d : S_d ≃ₗ[ℂ] ℋ_d`. -/
noncomputable def polyToBosonic (n d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d ≃ₗ[ℂ] BosonicSector n d :=
  (bosonicToPoly n d).symm

theorem bosonicToPoly_apply (n d : ℕ) (x : BosonicSector n d) :
    bosonicToPoly n d x = (Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ • symToHomogeneousPoly n d x.ofSym :=
  (rfl)

theorem polyToBosonic_apply (n d : ℕ) (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    polyToBosonic n d p = BosonicSector.toSym ((symToHomogeneousPoly n d).symm
      ((Real.sqrt (d.factorial : ℝ) : ℂ) • p)) := (rfl)

theorem polyToBosonic_symm (n d : ℕ) : (polyToBosonic n d).symm = bosonicToPoly n d := (rfl)

namespace BosonicSector

/-- `InnerProductSpace.Core` witness on `BosonicSector n d` induced by `bosonicToPoly` and
`fischerInner`. -/
@[instance_reducible]
noncomputable def innerCore (n d : ℕ) : InnerProductSpace.Core ℂ (BosonicSector n d) where
  inner x y := fischerInner (bosonicToPoly n d x).1 (bosonicToPoly n d y).1
  conj_inner_symm x y := by
    rw [← RCLike.star_def]
    exact fischerInner_conj_symm _ _
  re_inner_nonneg x :=
    fischerNorm_sq_eq_re_fischerInner (bosonicToPoly n d x).1 ▸ sq_nonneg _
  add_left x y z := by
    rw [map_add, Submodule.coe_add, fischerInner_add_left]
  smul_left x y c := by
    rw [map_smul, Submodule.coe_smul, ← RCLike.star_def, fischerInner_smul_left]
  definite x hx :=
    (bosonicToPoly n d).injective
      ((Subtype.ext (fischerInner_self_eq_zero_iff.mp hx)).trans
        (map_zero (bosonicToPoly n d)).symm)

noncomputable instance instNormedAddCommGroup (n d : ℕ) :
    NormedAddCommGroup (BosonicSector n d) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (BosonicSector n d) _ _ _ (innerCore n d)

noncomputable instance instInnerProductSpace (n d : ℕ) :
    InnerProductSpace ℂ (BosonicSector n d) :=
  @InnerProductSpace.ofCore ℂ (BosonicSector n d) _ _ _ (innerCore n d).toCore

noncomputable instance instModuleFinite (n d : ℕ) : Module.Finite ℂ (BosonicSector n d) :=
  Module.Finite.equiv (polyToBosonic n d)

noncomputable instance instNontrivial (n d : ℕ) : Nontrivial (BosonicSector n d) :=
  ⟨⟨0, polyToBosonic n d ⟨X 0 ^ d, by
    simpa only [mem_homogeneousSubmodule, one_mul] using
      (isHomogeneous_X ℂ (0 : Fin (n + 1))).pow d⟩,
    fun h ↦ by
      have h0 := congrArg (fun x ↦ ((bosonicToPoly n d x).1 : MvPolynomial (Fin (n + 1)) ℂ)) h
      rw [map_zero, ZeroMemClass.coe_zero, ← polyToBosonic_symm,
        LinearEquiv.symm_apply_apply] at h0
      exact pow_ne_zero d (X_ne_zero (0 : Fin (n + 1))) h0.symm⟩⟩

end BosonicSector

/-- Inner product of two states in `BosonicSector n d` equals `fischerInner` of their polynomial
representatives. -/
theorem inner_bosonicSector (n d : ℕ) (x y : BosonicSector n d) :
    ⟪x, y⟫_ℂ = fischerInner (bosonicToPoly n d x).1 (bosonicToPoly n d y).1 := (rfl)

/-- `polyToBosonic n d` preserves the Fischer–Bombieri inner product. -/
@[simp, grind =]
theorem inner_polyToBosonic (n d : ℕ) (p q : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    ⟪polyToBosonic n d p, polyToBosonic n d q⟫_ℂ = fischerInner p.1 q.1 := by
  rw [inner_bosonicSector, ← polyToBosonic_symm, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- `polyToBosonic n d` preserves the Fischer–Bombieri norm. -/
@[simp, grind =]
theorem norm_polyToBosonic (n d : ℕ) (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    ‖polyToBosonic n d p‖ = fischerNorm p.1 := by
  change Real.sqrt (RCLike.re ⟪polyToBosonic n d p, polyToBosonic n d p⟫_ℂ) = fischerNorm p.1
  rw [inner_polyToBosonic, ← fischerNorm_sq_eq_re_fischerInner,
    Real.sqrt_sq (fischerNorm_nonneg p.1)]

/-- Dimension of the `d`-boson sector: `dim ℋ_d = (n + 1).multichoose d = (n + d choose d)`. -/
@[simp, grind =]
theorem finrank_bosonicSector (n d : ℕ) :
    Module.finrank ℂ (BosonicSector n d) = (n + 1).multichoose d := by
  rw [LinearEquiv.finrank_eq (bosonicToPoly n d),
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]

/-- Full symmetric bosonic Fock space `ℱ_+(ℋ) = ⊕_{d ≥ 0} ℋ_d` realized as the Hilbert `ℓ²`-direct
sum of all fixed-particle-number sectors `BosonicSector n d`. -/
abbrev BosonicFockSpace (n : ℕ) : Type := lp (fun d : ℕ ↦ BosonicSector n d) 2

/-- Isometric embedding of the `d`-particle sector `ℋ_d` into `BosonicFockSpace n`. -/
noncomputable def fockSectorIsometry (n d : ℕ) :
    BosonicSector n d →ₗᵢ[ℂ] BosonicFockSpace n :=
  let toLp : BosonicSector n d →ₗ[ℂ] BosonicFockSpace n :=
    { toFun := lp.single 2 d
      map_add' := lp.single_add 2 d
      map_smul' := fun c x ↦ by
        ext k
        simp only [lp.coeFn_single, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hk : k = d
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk] }
  LinearMap.isometryOfInner toLp fun x y ↦ by
    change ⟪lp.single 2 d x, lp.single 2 d y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [lp.inner_single_left, lp.single_apply_self]

@[simp, grind =]
theorem fockSectorIsometry_apply (n d : ℕ) (x : BosonicSector n d) :
    fockSectorIsometry n d x = lp.single 2 d x := (rfl)

/-- Distinct particle-number sectors embed orthogonally into `BosonicFockSpace n`. -/
theorem inner_fockSectorIsometry_of_ne {n d₁ d₂ : ℕ} (hd : d₁ ≠ d₂)
    (x : BosonicSector n d₁) (y : BosonicSector n d₂) :
    ⟪fockSectorIsometry n d₁ x, fockSectorIsometry n d₂ y⟫_ℂ = 0 := by
  change ⟪lp.single 2 d₁ x, lp.single 2 d₂ y⟫_ℂ = 0
  rw [lp.inner_single_left, lp.single_apply_ne 2 d₂ y hd, inner_zero_right]

/-- Fock vacuum state `|Ω⟩` in the zero-particle sector `ℋ_0`. -/
noncomputable def fockVacuum (n : ℕ) : BosonicSector n 0 :=
  BosonicSector.toSym (⨂ₛ[ℂ] i : Fin 0, isEmptyElim i)

theorem polyToBosonic_one_eq_fockVacuum (n : ℕ) :
    polyToBosonic n 0 ⟨1, (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_one _ _)⟩ =
      fockVacuum n := by
  apply (bosonicToPoly n 0).injective
  rw [← polyToBosonic_symm, LinearEquiv.symm_apply_apply, polyToBosonic_symm]
  ext1
  simp [fockVacuum, coe_symToHomogeneousPoly_apply, bosonicToPoly_apply]

/-- The Fock vacuum state has unit norm: `‖|Ω⟩‖ = 1`. -/
@[simp, grind =]
theorem norm_fockVacuum (n : ℕ) : ‖fockVacuum n‖ = 1 := by
  rw [← polyToBosonic_one_eq_fockVacuum, norm_polyToBosonic, fischerNorm_def]
  simp

/-- The Fock vacuum state is a normalized quantum state. -/
theorem isNormalizedState_fockVacuum (n : ℕ) : IsNormalizedState (fockVacuum n) :=
  norm_fockVacuum n

/-! ### 2. Fischer–Bargmann Unitary `U_d`, Occupation Basis, and Ladder / Number Operators -/

/-- Finite-degree Fischer–Bargmann unitary isomorphism `U_d : S_d ≃ₗᵢ[ℂ] ℋ_d` from
`FischerHomogeneous n d` onto `BosonicSector n d`. -/
noncomputable def fischerBargmannUnitary (n d : ℕ) :
    FischerHomogeneous n d ≃ₗᵢ[ℂ] BosonicSector n d :=
  LinearEquiv.isometryOfInner
    ((fischerHomogeneousEquiv n d).symm.trans (polyToBosonic n d))
    (fun u v ↦ by
      simp only [LinearEquiv.trans_apply, inner_polyToBosonic,
        coe_fischerHomogeneousEquiv_symm_apply]
      rfl)

@[simp, grind =]
theorem fischerBargmannUnitary_apply (n d : ℕ) (u : FischerHomogeneous n d) :
    fischerBargmannUnitary n d u = polyToBosonic n d ((fischerHomogeneousEquiv n d).symm u) :=
  (rfl)

/-- Normalized occupation-number state `|α⟩ = U_d(y^α / √(α!))` in `BosonicSector n d`. -/
noncomputable def occupationKet (n d : ℕ) (α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}) :
    BosonicSector n d :=
  polyToBosonic n d
    ⟨((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹) • monomial α.1 1,
      Submodule.smul_mem _ _ ((mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 α.2))⟩

/-- `fischerBargmannUnitary` sends the normalized monomial `y^α / √(α!)` to `|α⟩`. -/
theorem fischerBargmann_normalized_monomial (n d : ℕ)
    (α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}) :
    fischerBargmannUnitary n d
      ⟨FischerSpace.toFischer (((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹) • monomial α.1 1),
        mem_fischerHomogeneous_iff.mpr
          (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule d _).mpr
            (isHomogeneous_monomial 1 α.2)))⟩ =
      occupationKet n d α := by
  rw [fischerBargmannUnitary_apply, occupationKet]
  congr 1
  ext1
  rw [coe_fischerHomogeneousEquiv_symm_apply]
  rfl

/-- Overlap of occupation-number states: `⟪|α⟩, |β⟩⟫_ℂ = δ_{α, β}`. -/
theorem inner_occupationKet (n d : ℕ)
    (α β : {α : Fin (n + 1) →₀ ℕ // α.degree = d}) :
    ⟪occupationKet n d α, occupationKet n d β⟫_ℂ = if α = β then 1 else 0 := by
  rw [occupationKet, occupationKet, inner_polyToBosonic, fischerInner_smul_left,
    fischerInner_smul_right, fischerInner_monomial]
  by_cases h : α = β
  · subst h
    have hpos : (0 : ℝ) < multiFactorial α.1 := Nat.cast_pos.mpr (multiFactorial_pos α.1)
    have hne : (Real.sqrt (multiFactorial α.1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (Real.sqrt (multiFactorial α.1 : ℝ) : ℂ) *
        (Real.sqrt (multiFactorial α.1 : ℝ) : ℂ) = (multiFactorial α.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos.le
    rw [ite_eq_left rfl, ite_eq_left rfl, star_one, mul_one, mul_one, RCLike.star_def, map_inv₀,
      Complex.conj_ofReal]
    calc (Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹ * (multiFactorial α.1 : ℂ))
        = ((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ) *
            (Real.sqrt (multiFactorial α.1 : ℝ) : ℂ))⁻¹ * (multiFactorial α.1 : ℂ) := by
          rw [mul_inv, ← mul_assoc]
      _ = (multiFactorial α.1 : ℂ)⁻¹ * (multiFactorial α.1 : ℂ) := by rw [hsq]
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α.1))
  · have hne : α.1 ≠ β.1 := fun h1 ↦ h (Subtype.ext h1)
    simp [h, hne]

/-- The occupation-number states `{|α⟩ : |α| = d}` are orthonormal in `BosonicSector n d`. -/
theorem orthonormal_occupationKet (n d : ℕ) : Orthonormal ℂ (occupationKet n d) := by
  rw [orthonormal_iff_ite]
  exact inner_occupationKet n d

/-- Finite enumeration of degree-`d` occupation multi-indices in `n + 1` modes. -/
noncomputable scoped instance instFintypeDegMultiIndex (n d : ℕ) :
    Fintype {α : Fin (n + 1) →₀ ℕ // α.degree = d} :=
  Fintype.ofEquiv (Finset.univ.finsuppAntidiag d : Finset (Fin (n + 1) →₀ ℕ))
    (Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]).symm

/-- Unnormalized monomial basis of `BosonicSector n d` scaled to `occupationKet`. -/
noncomputable def unnormalizedOccupationBasis (n d : ℕ) :
    Module.Basis {α : Fin (n + 1) →₀ ℕ // α.degree = d} ℂ (BosonicSector n d) :=
  ((TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := ℂ) d).unitsSMul
    (fun α ↦ Units.mk0 ((Real.sqrt (multiFactorial α.1 : ℝ) : ℂ)⁻¹)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (multiFactorial_pos α.1))).ne')))).map
    (polyToBosonic n d)

private theorem unnormalizedOccupationBasis_apply (n d : ℕ)
    (α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}) :
    unnormalizedOccupationBasis n d α = occupationKet n d α := by
  rw [unnormalizedOccupationBasis, Module.Basis.map_apply, Module.Basis.unitsSMul_apply,
    occupationKet]
  congr 1
  ext1
  simp [TauCeti.coe_homogeneousMonomialBasis]

/-- Orthonormal occupation-number basis `{|α⟩ : |α| = d}` of `BosonicSector n d`. -/
noncomputable def occupationOrthonormalBasis (n d : ℕ) :
    OrthonormalBasis {α : Fin (n + 1) →₀ ℕ // α.degree = d} ℂ (BosonicSector n d) :=
  (unnormalizedOccupationBasis n d).toOrthonormalBasis
    (by
      have h := orthonormal_occupationKet n d
      rwa [← funext (unnormalizedOccupationBasis_apply n d)] at h)

@[simp, grind =]
theorem occupationOrthonormalBasis_apply (n d : ℕ)
    (α : {α : Fin (n + 1) →₀ ℕ // α.degree = d}) :
    occupationOrthonormalBasis n d α = occupationKet n d α := by
  rw [occupationOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    unnormalizedOccupationBasis_apply]

/-- Bosonic creation operator `a_j† : ℋ_d →ₗ[ℂ] ℋ_{d+1}` for mode `j`. -/
noncomputable def creationOp (n d : ℕ) (j : Fin (n + 1)) :
    BosonicSector n d →ₗ[ℂ] BosonicSector n (d + 1) :=
  (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) •
    ((BosonicSector.symEquiv n (d + 1)).toLinearMap ∘ₗ
      SymmetricPower.consMul ℂ (OneParticleSpace n) d (modeBasis n j) ∘ₗ
      (BosonicSector.symEquiv n d).symm.toLinearMap)

/-- Multiplication by a degree-`e` homogeneous polynomial as a linear map `S_d →ₗ[ℂ] S_{e + d}`. -/
noncomputable def mulPolyHom (n d e : ℕ)
    (g : homogeneousSubmodule (Fin (n + 1)) ℂ e) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ (e + d) where
  toFun p := ⟨g.1 * p.1, (mem_homogeneousSubmodule (e + d) _).mpr
    (((mem_homogeneousSubmodule e g.1).mp g.2).mul ((mem_homogeneousSubmodule d p.1).mp p.2))⟩
  map_add' p q := Subtype.ext (mul_add g.1 p.1 q.1)
  map_smul' c p := Subtype.ext (mul_smul_comm c g.1 p.1)

@[simp, grind =]
theorem mulPolyHom_apply (n d e : ℕ) (g : homogeneousSubmodule (Fin (n + 1)) ℂ e)
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (mulPolyHom n d e g p : MvPolynomial (Fin (n + 1)) ℂ) = g.1 * p.1 := (rfl)

/-- Multiplication by coordinate `X j` as a linear map `S_d →ₗ[ℂ] S_{d + 1}`. -/
noncomputable def mulXHom (n d : ℕ) (j : Fin (n + 1)) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) where
  toFun p := ⟨X j * p.1, (mem_homogeneousSubmodule (d + 1) _).mpr (by
    rw [Nat.add_comm d 1]
    exact (isHomogeneous_X ℂ j).mul ((mem_homogeneousSubmodule d p.1).mp p.2))⟩
  map_add' p q := Subtype.ext (mul_add (X j) p.1 q.1)
  map_smul' c p := Subtype.ext (mul_smul_comm c (X j) p.1)

@[simp, grind =]
theorem mulXHom_apply (n d : ℕ) (j : Fin (n + 1))
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (mulXHom n d j p : MvPolynomial (Fin (n + 1)) ℂ) = X j * p.1 := (rfl)

/-- Formal partial differentiation `∂/∂y_j` as a linear map `S_d →ₗ[ℂ] S_{d - 1}`. -/
noncomputable def pderivHom (n d : ℕ) (j : Fin (n + 1)) :
    homogeneousSubmodule (Fin (n + 1)) ℂ d →ₗ[ℂ]
      homogeneousSubmodule (Fin (n + 1)) ℂ (d - 1) where
  toFun p := ⟨pderiv j p.1, (mem_homogeneousSubmodule (d - 1) _).mpr
    (((mem_homogeneousSubmodule d p.1).mp p.2).pderiv)⟩
  map_add' p q := Subtype.ext (map_add (pderiv j) p.1 q.1)
  map_smul' c p := Subtype.ext ((pderiv j).map_smul c p.1)

@[simp, grind =]
theorem pderivHom_apply (n d : ℕ) (j : Fin (n + 1))
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (pderivHom n d j p : MvPolynomial (Fin (n + 1)) ℂ) = pderiv j p.1 := (rfl)

/-- Intertwining of `creationOp` with coordinate multiplication:
`a_j† (U_d p) = U_{d+1} (y_j * p)`. -/
theorem creationOp_polyToBosonic (n d : ℕ) (j : Fin (n + 1))
    (p : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    creationOp n d j (polyToBosonic n d p) = polyToBosonic n (d + 1) (mulXHom n d j p) := by
  apply (bosonicToPoly n (d + 1)).injective
  rw [← polyToBosonic_symm, LinearEquiv.symm_apply_apply]
  ext1
  have hfac : ((d + 1).factorial : ℝ) = (d + 1 : ℕ) * (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ d
  have hsqrt : (Real.sqrt (((d + 1).factorial : ℕ) : ℝ) : ℂ) =
      (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (d.factorial : ℝ) : ℂ) := by
    rw [hfac, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have hne : (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos d))).ne'
  have hlin : linearForm (modeBasis n j).ofLp = (X j : MvPolynomial (Fin (n + 1)) ℂ) := by
    rw [modeBasis_apply, PiLp.ofLp_single, linearForm_def, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hsym : SymmetricAlgebra.equivMvPolynomial (modeBasis n).toBasis
      (TauCeti.SymmetricPower.toSymmetricAlgebra ℂ (OneParticleSpace n) d
        ((symToHomogeneousPoly n d).symm ((Real.sqrt (d.factorial : ℝ) : ℂ) • p))) =
      ((Real.sqrt (d.factorial : ℝ) : ℂ) • p : homogeneousSubmodule (Fin (n + 1)) ℂ d).1 := by
    rw [← coe_symToHomogeneousPoly_apply]
    exact congrArg Subtype.val ((symToHomogeneousPoly n d).apply_symm_apply _)
  rw [polyToBosonic_symm, bosonicToPoly_apply, Submodule.coe_smul, creationOp,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    BosonicSector.symEquiv_symm_apply, BosonicSector.symEquiv_apply,
    BosonicSector.ofSym_smul, BosonicSector.ofSym_toSym,
    polyToBosonic_apply, BosonicSector.ofSym_toSym,
    coe_symToHomogeneousPoly_apply, map_smul, SymmetricPower.toSymmetricAlgebra_consMul,
    map_smul, map_mul, equivMvPolynomial_modeBasis_ι, hlin, hsym, Submodule.coe_smul,
    hsqrt, mul_inv, mulXHom_apply]
  simp only [smul_eq_C_mul, map_mul]
  calc C (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ)⁻¹ * C (Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ *
        (C (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ) *
          (X j * (C (Real.sqrt (d.factorial : ℝ) : ℂ) * p.1)))
      = (C ((Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((d + 1 : ℕ) : ℝ) : ℂ)) *
          C ((Real.sqrt (d.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (d.factorial : ℝ) : ℂ))) *
          (X j * p.1) := by
        simp only [map_mul]
        ring
    _ = X j * p.1 := by
        rw [inv_mul_cancel₀ hne, inv_mul_cancel₀ (sqrt_factorial_ne_zero d), map_one, one_mul,
          one_mul]

/-- Bosonic creation operator intertwined with coordinate multiplication:
`U_{d+1} ∘ M_{y_j} ∘ U_d⁻¹ = a_j†`. -/
theorem creationOp_eq_conj_mul_X (n d : ℕ) (j : Fin (n + 1)) :
    (polyToBosonic n (d + 1)).toLinearMap ∘ₗ mulXHom n d j ∘ₗ
      (polyToBosonic n d).symm.toLinearMap = creationOp n d j := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := (polyToBosonic n d).surjective x
  simp [creationOp_polyToBosonic]

/-- Bosonic annihilation operator `a_j : ℋ_d →ₗ[ℂ] ℋ_{d-1}` (`0` on `ℋ_0`, `(a_j†)†` on
`ℋ_{k+1}`). -/
noncomputable def annihilationOp (n : ℕ) :
    ∀ d : ℕ, Fin (n + 1) → BosonicSector n d →ₗ[ℂ] BosonicSector n (d - 1)
  | 0, _ => 0
  | k + 1, j => (creationOp n k j).adjoint

/-- Annihilation is the Hilbert-space adjoint of creation: `(a_j†)† = a_j`. -/
@[simp, grind =]
theorem creationOp_adjoint (n d : ℕ) (j : Fin (n + 1)) :
    (creationOp n d j).adjoint = annihilationOp n (d + 1) j := (rfl)

/-- Intertwining of `annihilationOp` with formal partial differentiation:
`a_j (U_d q) = U_{d-1} (∂_{y_j} q)` for all `d : ℕ`. -/
theorem annihilationOp_polyToBosonic (n : ℕ) :
    ∀ (d : ℕ) (j : Fin (n + 1)) (q : homogeneousSubmodule (Fin (n + 1)) ℂ d),
      annihilationOp n d j (polyToBosonic n d q) = polyToBosonic n (d - 1) (pderivHom n d j q)
  | 0, j, q => by
    have hq0 : pderivHom n 0 j q = 0 := by
      ext1
      have h0 : q.1.IsHomogeneous 0 := (mem_homogeneousSubmodule 0 q.1).mp q.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h0
      rw [pderivHom_apply, h0, pderiv_C, ZeroMemClass.coe_zero]
    rw [annihilationOp, LinearMap.zero_apply, hq0, map_zero]
  | k + 1, j, q => by
    apply ext_inner_left ℂ
    intro x
    obtain ⟨p, rfl⟩ := (polyToBosonic n k).surjective x
    change ⟪polyToBosonic n k p, annihilationOp n (k + 1) j (polyToBosonic n (k + 1) q)⟫_ℂ =
      ⟪polyToBosonic n k p, polyToBosonic n k ⟨(pderivHom n (k + 1) j q).1,
        (pderivHom n (k + 1) j q).2⟩⟫_ℂ
    rw [annihilationOp, LinearMap.adjoint_inner_right, creationOp_polyToBosonic,
      inner_polyToBosonic, inner_polyToBosonic]
    exact fischerInner_X_mul_left j p.1 q.1

/-- Bosonic annihilation operator intertwined with partial differentiation:
`U_{d-1} ∘ ∂_{y_j} ∘ U_d⁻¹ = a_j` for all `d : ℕ`. -/
theorem annihilationOp_eq_conj_pderiv (n d : ℕ) (j : Fin (n + 1)) :
    (polyToBosonic n (d - 1)).toLinearMap ∘ₗ pderivHom n d j ∘ₗ
      (polyToBosonic n d).symm.toLinearMap = annihilationOp n d j := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨q, rfl⟩ := (polyToBosonic n d).surjective x
  simp [annihilationOp_polyToBosonic]

/-- Boson number operator `N = ∑_j a_j† a_j` acting on `BosonicSector n d`. -/
noncomputable def numberOp (n : ℕ) :
    ∀ d : ℕ, BosonicSector n d →ₗ[ℂ] BosonicSector n d
  | 0 => 0
  | k + 1 => ∑ j : Fin (n + 1), creationOp n k j ∘ₗ annihilationOp n (k + 1) j

/-- On the `d`-boson sector `ℋ_d`, the number operator acts as scalar multiplication by `d`:
`N|_{ℋ_d} = d I`. -/
theorem numberOp_eq_smul_id (n d : ℕ) :
    numberOp n d = (d : ℂ) • LinearMap.id := by
  cases d with
  | zero => simp [numberOp]
  | succ k =>
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨q, rfl⟩ := (polyToBosonic n (k + 1)).surjective x
    have hterm (j : Fin (n + 1)) :
        (creationOp n k j ∘ₗ annihilationOp n (k + 1) j) (polyToBosonic n (k + 1) q) =
          polyToBosonic n (k + 1)
            (mulXHom n k j ⟨(pderivHom n (k + 1) j q).1, (pderivHom n (k + 1) j q).2⟩) := by
      rw [LinearMap.comp_apply, annihilationOp_polyToBosonic]
      exact creationOp_polyToBosonic n k j ⟨(pderivHom n (k + 1) j q).1, _⟩
    rw [numberOp.eq_2, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ ↦ hterm j, ← map_sum,
      LinearMap.smul_apply, LinearMap.id_apply, ← map_smul]
    congr 1
    ext1
    have hq : q.1.IsHomogeneous (k + 1) := (mem_homogeneousSubmodule (k + 1) q.1).mp q.2
    have hsum : (∑ j : Fin (n + 1),
        (mulXHom n k j ⟨(pderivHom n (k + 1) j q).1, (pderivHom n (k + 1) j q).2⟩ :
          MvPolynomial (Fin (n + 1)) ℂ)) =
        ∑ j : Fin (n + 1), X j * pderiv j q.1 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mulXHom_apply]
        exact congrArg (X j * ·) (pderivHom_apply n (k + 1) j q)
    rw [Submodule.coe_sum, hsum, SetLike.val_smul, smul_eq_C_mul, hq.sum_X_mul_pderiv]
    simp

end Papers.arxiv_2609_05866
