module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aranya Chakraborty, Daniel Gottesman,
   "No-Go Theorem on Fault Tolerant Gadgets for Multiple Logical Qubits", arXiv:2602.13395,
   https://arxiv.org/abs/2602.13395, DOI: https://doi.org/10.1103/y14y-7kp3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2602_13395.CliffordGroup

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Stabilizer Code Logical Gadgets, Logical Symplectic Space, and Lemma 1 (Order Lemma)

This module defines logical Clifford gadgets for a stabilizer code `C : StabilizerCode ι`,
constructs the $2k$-dimensional logical binary symplectic space $\mathcal{S}^\perp / \mathcal{S}$,
establishes the induced logical projective Clifford homomorphism into $\mathrm{Sp}(2k, 2)$, and
proves Lemma 1 (Order Lemma) and its prime-order Corollary from §II.D and §III.A of
Aranya Chakraborty and Daniel Gottesman, *"No-Go Theorem on Fault Tolerant Gadgets for Multiple
Logical Qubits"* (`arXiv:2602.13395`).

## Main definitions

* `Papers.arxiv_2602_13395.logicalCliffordSubgroup`: subgroup of `CliffordGroup ι` preserving
  `C.stabilizer`.
* `Papers.arxiv_2602_13395.symplecticCodeAut`: subgroup of `Matrix.symplecticGroup ι (ZMod 2)`
  preserving `C.symplecticSubspace`.
* `Papers.arxiv_2602_13395.LogicalSymplecticSpace`,
  `Papers.arxiv_2602_13395.logicalSymplecticForm`,
  `Papers.arxiv_2602_13395.LogicalEncoding`: the $2k$-dimensional logical symplectic space and
  canonical logical Pauli encodings.
* `Papers.arxiv_2602_13395.inducedLogicalFromSymplectic`,
  `Papers.arxiv_2602_13395.inducedLogicalSymplectic`,
  `Papers.arxiv_2602_13395.ImplementsFullLogicalClifford`.

## Main results

* `Papers.arxiv_2602_13395.mapsTo_codeSubspace_of_mem_logicalCliffordSubgroup`: logical Clifford
  gadgets preserve `C.codeSubspace`.
* `Papers.arxiv_2602_13395.nonempty_logicalEncoding`: every stabilizer code admits a canonical
  logical symplectic encoding.
* `Papers.arxiv_2602_13395.orderOf_inducedLogicalSymplectic_dvd`,
  `Papers.arxiv_2602_13395.orderOf_inducedLogicalSymplectic_dvd_physicalSymplectic`:
  **Lemma 1 (Order Lemma)** (`main.tex:276`).
* `Papers.arxiv_2602_13395.orderOf_inducedLogicalSymplectic_eq_or_one_of_prime`:
  **Corollary to Lemma 1** (`main.tex:288`).
* `Papers.arxiv_2602_13395.implementsFullLogicalClifford_iff_of_encoding`: invariance of full
  logical Clifford realizability under change of logical encoding.
-/

public section

noncomputable section

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2602_13395

section LogicalGadgets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subgroup of physical Clifford gadgets preserving a stabilizer code `C` (§II.D, Eq. (197)). -/
def logicalCliffordSubgroup (C : StabilizerCode ι) : Subgroup (CliffordGroup ι) where
  carrier := { U | ∀ P ∈ C.stabilizer, cliffordConjPauli U P ∈ C.stabilizer }
  one_mem' P hP := by simpa using hP
  mul_mem' {U V} hU hV P hP := by rw [cliffordConjPauli_mul_left]; exact hU _ (hV P hP)
  inv_mem' {U} hU Q hQ := by
    let f : C.stabilizer → C.stabilizer := fun P ↦ ⟨cliffordConjPauli U P.1, hU P.1 P.2⟩
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ h12
      apply Subtype.ext
      have := congrArg (cliffordConjPauli U⁻¹) (congrArg Subtype.val h12)
      simpa [f] using this
    obtain ⟨⟨P, hP⟩, hPQ⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨Q, hQ⟩
    have hval : cliffordConjPauli U P = Q := congrArg Subtype.val hPQ
    rw [← hval, cliffordConjPauli_inv_mul]
    exact hP

/-- Membership characterization for `logicalCliffordSubgroup C`. -/
theorem mem_logicalCliffordSubgroup_iff {C : StabilizerCode ι} {U : CliffordGroup ι} :
    U ∈ logicalCliffordSubgroup C ↔
      ∀ P ∈ C.stabilizer, cliffordConjPauli U P ∈ C.stabilizer :=
  Iff.rfl

private lemma clifford_inv_val_mat (U : CliffordGroup ι) : (U⁻¹).1.1 = U.1.1ᴴ := by
  change (star U.1).1 = U.1.1ᴴ
  rfl

/-- Membership in `logicalCliffordSubgroup C` matches `U† S U ∈ C.stabilizer`
(§II.D, Eq. (197)). -/
theorem mem_logicalCliffordSubgroup_iff_conjTranspose {C : StabilizerCode ι} {U : CliffordGroup ι} :
    U ∈ logicalCliffordSubgroup C ↔
      ∀ P ∈ C.stabilizer, ∃ Q ∈ C.stabilizer, U.1.1ᴴ * P.toMatrix * U.1.1 = Q.toMatrix := by
  have hinv_mat : (U⁻¹).1.1 = U.1.1ᴴ := clifford_inv_val_mat U
  constructor
  · intro hU P hP
    have hinv : U⁻¹ ∈ logicalCliffordSubgroup C := (logicalCliffordSubgroup C).inv_mem hU
    refine ⟨cliffordConjPauli U⁻¹ P, hinv P hP, ?_⟩
    have hm := (cliffordConjPauli_toMatrix U⁻¹ P).symm
    rwa [hinv_mat, Matrix.conjTranspose_conjTranspose] at hm
  · intro h
    have hinv : U⁻¹ ∈ logicalCliffordSubgroup C := by
      intro P hP
      obtain ⟨Q, hQ, hmat⟩ := h P hP
      have heq : cliffordConjPauli U⁻¹ P = Q := by
        rw [cliffordConjPauli_eq_iff, hinv_mat, Matrix.conjTranspose_conjTranspose]; exact hmat
      exact heq ▸ hQ
    simpa using (logicalCliffordSubgroup C).inv_mem hinv

/-- Every logical Clifford gadget preserves the code subspace `C.codeSubspace` (§II.D, line 194). -/
theorem mapsTo_codeSubspace_of_mem_logicalCliffordSubgroup {C : StabilizerCode ι}
    {U : CliffordGroup ι} (hU : U ∈ logicalCliffordSubgroup C) {ψ : QubitHilbert ι}
    (hψ : ψ ∈ C.codeSubspace) :
    Matrix.toEuclideanLin U.1.1 ψ ∈ C.codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff] at hψ ⊢
  intro P hP
  obtain ⟨Q, hQ, hmat⟩ := mem_logicalCliffordSubgroup_iff_conjTranspose.mp hU P hP
  have hE := Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ) (m := ι → ZMod 2) (n := ι → ZMod 2)
  have hUU : U.1.1 * U.1.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2
  have hPU : P.toMatrix * U.1.1 = U.1.1 * Q.toMatrix := by
    calc P.toMatrix * U.1.1
        = (U.1.1 * U.1.1ᴴ) * P.toMatrix * U.1.1 := by rw [hUU, Matrix.one_mul]
      _ = U.1.1 * (U.1.1ᴴ * P.toMatrix * U.1.1) := by simp [Matrix.mul_assoc]
      _ = U.1.1 * Q.toMatrix := by rw [hmat]
  have hlin : P.toLin ∘ₗ Matrix.toEuclideanLin U.1.1 = Matrix.toEuclideanLin U.1.1 ∘ₗ Q.toLin := by
    rw [PauliOp.toLin_def, PauliOp.toLin_def, hE, ← Matrix.toLin_mul, ← Matrix.toLin_mul, hPU]
  calc P.toLin (Matrix.toEuclideanLin U.1.1 ψ)
      = (P.toLin ∘ₗ Matrix.toEuclideanLin U.1.1) ψ := rfl
    _ = (Matrix.toEuclideanLin U.1.1 ∘ₗ Q.toLin) ψ := by rw [hlin]
    _ = Matrix.toEuclideanLin U.1.1 (Q.toLin ψ) := rfl
    _ = Matrix.toEuclideanLin U.1.1 ψ := by rw [hψ Q hQ]

/-- Subgroup of binary symplectic matrices preserving `C.symplecticSubspace`. -/
def symplecticCodeAut (C : StabilizerCode ι) : Subgroup (Matrix.symplecticGroup ι (ZMod 2)) where
  carrier := { M | ∀ v ∈ C.symplecticSubspace, symplecticAction M v ∈ C.symplecticSubspace }
  one_mem' v hv := by simpa using hv
  mul_mem' {M N} hM hN v hv := by rw [symplecticAction_mul]; exact hM _ (hN v hv)
  inv_mem' {M} hM v hv := by
    let f : C.symplecticSubspace → C.symplecticSubspace :=
      fun x ↦ ⟨symplecticAction M x.1, hM x.1 x.2⟩
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ h12
      exact Subtype.ext ((symplecticAction M).injective (congrArg Subtype.val h12))
    obtain ⟨⟨u, hu⟩, huv⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨v, hv⟩
    have hval : symplecticAction M u = v := congrArg Subtype.val huv
    rw [← hval, ← symplecticAction_mul, inv_mul_cancel, symplecticAction_one]
    exact hu

/-- Membership characterization for `symplecticCodeAut C`. -/
theorem mem_symplecticCodeAut_iff {C : StabilizerCode ι} {M : Matrix.symplecticGroup ι (ZMod 2)} :
    M ∈ symplecticCodeAut C ↔
      ∀ v ∈ C.symplecticSubspace, symplecticAction M v ∈ C.symplecticSubspace :=
  Iff.rfl

/-- Homomorphism sending a logical Clifford gadget `U` to its binary symplectic matrix in
`symplecticCodeAut C`. -/
def logicalCliffordToSymplecticAut (C : StabilizerCode ι) :
    logicalCliffordSubgroup C →* symplecticCodeAut C where
  toFun U := ⟨cliffordToSymplectic U.1, by
    intro v hv
    rw [StabilizerCode.mem_symplecticSubspace_iff] at hv ⊢
    rcases hv with ⟨P, hP, rfl⟩
    rw [symplecticAction_cliffordToSymplectic]
    exact ⟨cliffordConjPauli U.1 P, U.2 P hP, rfl⟩⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' U V := by apply Subtype.ext; exact map_mul _ U.1 V.1

/-- Underlying symplectic matrix of `logicalCliffordToSymplecticAut C U`. -/
@[simp]
theorem coe_logicalCliffordToSymplecticAut (C : StabilizerCode ι) (U : logicalCliffordSubgroup C) :
    (logicalCliffordToSymplecticAut C U).1 = cliffordToSymplectic U.1 := by
  rfl

/-- Symplectic orthogonal complement `C.symplecticSubspace⊥` (binary vectors of `C.centralizer`). -/
abbrev symplecticOrtho (C : StabilizerCode ι) : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  PauliOp.symplecticBilin.orthogonal C.symplecticSubspace

/-- `C.symplecticSubspace` viewed as a submodule of `symplecticOrtho C`. -/
abbrev stabInOrtho (C : StabilizerCode ι) : Submodule (ZMod 2) (symplecticOrtho C) :=
  C.symplecticSubspace.submoduleOf (symplecticOrtho C)

/-- The $2k$-dimensional logical binary symplectic space $\mathcal{S}^\perp / \mathcal{S}$
of a stabilizer code `C`. -/
abbrev LogicalSymplecticSpace (C : StabilizerCode ι) :=
  symplecticOrtho C ⧸ stabInOrtho C

/-- Dimension of `LogicalSymplecticSpace C` equals `2 * C.numLogicalQubits`. -/
theorem finrank_logicalSymplecticSpace (C : StabilizerCode ι) :
    Module.finrank (ZMod 2) (LogicalSymplecticSpace C) = 2 * C.numLogicalQubits := by
  have hV : Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  have horth : Module.finrank (ZMod 2) (symplecticOrtho C) =
      2 * Fintype.card ι - Module.finrank (ZMod 2) C.symplecticSubspace := by
    rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin, hV]
  have hquot : Module.finrank (ZMod 2) (LogicalSymplecticSpace C) +
      Module.finrank (ZMod 2) (stabInOrtho C) = Module.finrank (ZMod 2) (symplecticOrtho C) :=
    Submodule.finrank_quotient_add_finrank (stabInOrtho C)
  have hsub : Module.finrank (ZMod 2) (stabInOrtho C) =
      Module.finrank (ZMod 2) C.symplecticSubspace := by
    let e : stabInOrtho C ≃ₗ[ZMod 2] C.symplecticSubspace :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, C.symplecticSubspace_le_orthogonal x.2⟩, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  have hle_card := C.finrank_symplecticSubspace_le_card
  rw [StabilizerCode.numLogicalQubits_def]
  omega

/-- Induced alternating bilinear form on `LogicalSymplecticSpace C = S⊥ / S`. -/
def logicalSymplecticForm (C : StabilizerCode ι) :
    LinearMap.BilinForm (ZMod 2) (LogicalSymplecticSpace C) :=
  Submodule.liftQ (stabInOrtho C)
    ((Submodule.liftQ (stabInOrtho C)
        (LinearMap.mk₂ (ZMod 2)
          (fun y x : symplecticOrtho C ↦ PauliOp.symplecticBilin x.1 y.1)
          (fun y₁ y₂ x ↦ map_add (PauliOp.symplecticBilin x.1) y₁.1 y₂.1)
          (fun c y x ↦ map_smul (PauliOp.symplecticBilin x.1) c y.1)
          (fun y x₁ x₂ ↦ by rw [Submodule.coe_add, map_add, LinearMap.add_apply])
          (fun c y x ↦ by rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply]))
        (by
          intro y hy
          ext x
          simp only [LinearMap.mk₂_apply, LinearMap.zero_apply]
          rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_comm,
            ← PauliOp.symplecticBilin_apply]
          exact x.2 y.1 hy)).flip)
    (by
      intro x hx
      ext y
      change PauliOp.symplecticBilin x.1 y.1 = 0
      exact y.2 x.1 hx)

@[simp]
theorem logicalSymplecticForm_mk (C : StabilizerCode ι) (x y : symplecticOrtho C) :
    logicalSymplecticForm C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      PauliOp.symplecticInner x.1 y.1 := by
  simp [logicalSymplecticForm, PauliOp.symplecticBilin_apply]

theorem isAlt_logicalSymplecticForm (C : StabilizerCode ι) :
    (logicalSymplecticForm C).IsAlt := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [logicalSymplecticForm_mk, symplecticInner_eq_stdSympForm, stdSympForm_self]

theorem nondegenerate_logicalSymplecticForm (C : StabilizerCode ι) :
    (logicalSymplecticForm C).Nondegenerate := by
  have hleft : ∀ q : LogicalSymplecticSpace C,
      (∀ r : LogicalSymplecticSpace C, logicalSymplecticForm C q r = 0) → q = 0 := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.Quotient.mk_eq_zero]
      change x.1 ∈ C.symplecticSubspace
      rw [← PauliOp.symplecticBilin.orthogonal_orthogonal PauliOp.nondegenerate_symplecticBilin
        PauliOp.isRefl_symplecticBilin C.symplecticSubspace]
      intro y hy
      have := hq (Submodule.Quotient.mk ⟨y, hy⟩)
      rw [logicalSymplecticForm_mk, PauliOp.symplecticInner_comm] at this
      rw [PauliOp.symplecticBilin_apply]
      exact this
  refine ⟨hleft, fun r hr ↦ hleft r fun q ↦ ?_⟩
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    induction r using Submodule.Quotient.induction_on with
    | H y =>
      have := hr (Submodule.Quotient.mk x)
      simpa [logicalSymplecticForm_mk, PauliOp.symplecticInner_comm] using this

/-- A choice of canonical logical Pauli basis (encoding) for a stabilizer code `C`: a symplectic
basis of `LogicalSymplecticSpace C` indexed by `Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits`. -/
@[ext]
structure LogicalEncoding (C : StabilizerCode ι) where
  /-- Symplectic basis of the $2k$-dimensional logical symplectic space. -/
  basis : Module.Basis (Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits) (ZMod 2)
    (LogicalSymplecticSpace C)
  /-- The Gram matrix of `logicalSymplecticForm C` in `basis` is the standard `J`. -/
  toMatrix_eq_J :
    LinearMap.BilinForm.toMatrix basis (logicalSymplecticForm C) =
      Matrix.J (Fin C.numLogicalQubits) (ZMod 2)

/-- Every stabilizer code `C` admits a canonical `LogicalEncoding C`. -/
theorem nonempty_logicalEncoding (C : StabilizerCode ι) : Nonempty (LogicalEncoding C) := by
  obtain ⟨m, b, hb⟩ :=
    (isAlt_logicalSymplecticForm C).exists_basis_toMatrix_eq_J
      (nondegenerate_logicalSymplecticForm C)
  have hm : m = C.numLogicalQubits := by
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_logicalSymplecticSpace, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  subst hm
  exact ⟨⟨b, hb⟩⟩

/-- Every code automorphism in `symplecticCodeAut C` preserves `symplecticOrtho C`. -/
theorem mem_symplecticOrtho_symplecticAction (C : StabilizerCode ι)
    (M : symplecticCodeAut C) (x : symplecticOrtho C) :
    symplecticAction M.1 x.1 ∈ symplecticOrtho C := by
  intro v hv
  have hv' : symplecticAction M⁻¹.1 v ∈ C.symplecticSubspace := M⁻¹.2 v hv
  rw [PauliOp.symplecticBilin_apply,
    ← symplecticInner_symplecticAction M⁻¹.1 v (symplecticAction M.1 x.1),
    ← symplecticAction_mul, Subgroup.coe_inv, inv_mul_cancel, symplecticAction_one,
    ← PauliOp.symplecticBilin_apply, ← Subgroup.coe_inv]
  exact x.2 (symplecticAction M⁻¹.1 v) hv'

/-- Linear automorphism of `LogicalSymplecticSpace C` induced by `M ∈ symplecticCodeAut C`. -/
def logicalSymplecticEquiv (C : StabilizerCode ι) (M : symplecticCodeAut C) :
    LogicalSymplecticSpace C ≃ₗ[ZMod 2] LogicalSymplecticSpace C := by
  let f : symplecticCodeAut C → (symplecticOrtho C →ₗ[ZMod 2] symplecticOrtho C) := fun N ↦
    { toFun := fun x ↦ ⟨symplecticAction N.1 x.1, mem_symplecticOrtho_symplecticAction C N x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  let qf : symplecticCodeAut C → (LogicalSymplecticSpace C →ₗ[ZMod 2] LogicalSymplecticSpace C) :=
    fun N ↦ Submodule.mapQ (stabInOrtho C) (stabInOrtho C) (f N) (by
      intro x hx; exact N.2 x.1 hx)
  exact
    { toFun := qf M
      invFun := qf M⁻¹
      map_add' := map_add (qf M)
      map_smul' := map_smul (qf M)
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk (f M⁻¹ (f M x)) = Submodule.Quotient.mk x
          congr 1; apply Subtype.ext
          change symplecticAction M⁻¹.1 (symplecticAction M.1 x.1) = x.1
          rw [← symplecticAction_mul, Subgroup.coe_inv, inv_mul_cancel, symplecticAction_one]
      right_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk (f M (f M⁻¹ x)) = Submodule.Quotient.mk x
          congr 1; apply Subtype.ext
          change symplecticAction M.1 (symplecticAction M⁻¹.1 x.1) = x.1
          rw [← symplecticAction_mul, Subgroup.coe_inv, mul_inv_cancel, symplecticAction_one] }

@[simp]
theorem logicalSymplecticEquiv_mk (C : StabilizerCode ι) (M : symplecticCodeAut C)
    (x : symplecticOrtho C) :
    logicalSymplecticEquiv C M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨symplecticAction M.1 x.1, mem_symplecticOrtho_symplecticAction C M x⟩ := by rfl

theorem logicalSymplecticEquiv_one (C : StabilizerCode ι) (q : LogicalSymplecticSpace C) :
    logicalSymplecticEquiv C 1 q = q := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [logicalSymplecticEquiv_mk]; congr 1; apply Subtype.ext; exact symplecticAction_one x.1

theorem logicalSymplecticEquiv_mul (C : StabilizerCode ι) (M N : symplecticCodeAut C)
    (q : LogicalSymplecticSpace C) :
    logicalSymplecticEquiv C (M * N) q =
      logicalSymplecticEquiv C M (logicalSymplecticEquiv C N q) := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [logicalSymplecticEquiv_mk, logicalSymplecticEquiv_mk, logicalSymplecticEquiv_mk]
    congr 1; apply Subtype.ext; exact symplecticAction_mul M.1 N.1 x.1

theorem logicalSymplecticForm_logicalSymplecticEquiv (C : StabilizerCode ι)
    (M : symplecticCodeAut C) (q r : LogicalSymplecticSpace C) :
    logicalSymplecticForm C (logicalSymplecticEquiv C M q) (logicalSymplecticEquiv C M r) =
      logicalSymplecticForm C q r := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    induction r using Submodule.Quotient.induction_on with
    | H y =>
      rw [logicalSymplecticEquiv_mk, logicalSymplecticEquiv_mk, logicalSymplecticForm_mk,
        logicalSymplecticForm_mk]
      exact symplecticInner_symplecticAction M.1 x.1 y.1

/-- Induced logical projective Clifford homomorphism `symplecticCodeAut C →* Sp(2k, 2)`
with respect to a `LogicalEncoding C`. -/
def inducedLogicalFromSymplectic (C : StabilizerCode ι) (enc : LogicalEncoding C) :
    symplecticCodeAut C →* Matrix.symplecticGroup (Fin C.numLogicalQubits) (ZMod 2) where
  toFun M :=
    ⟨LinearMap.toMatrix enc.basis enc.basis (logicalSymplecticEquiv C M).toLinearMap, by
      rw [SymplecticGroup.mem_iff']
      have hcomp : (logicalSymplecticForm C).comp
          (logicalSymplecticEquiv C M).toLinearMap (logicalSymplecticEquiv C M).toLinearMap =
          logicalSymplecticForm C :=
        LinearMap.ext fun q ↦ LinearMap.ext fun r ↦
          logicalSymplecticForm_logicalSymplecticEquiv C M q r
      have htm := LinearMap.BilinForm.toMatrix_comp enc.basis enc.basis (logicalSymplecticForm C)
        (logicalSymplecticEquiv C M).toLinearMap (logicalSymplecticEquiv C M).toLinearMap
      rw [hcomp, enc.toMatrix_eq_J] at htm
      exact htm.symm⟩
  map_one' := by
    apply Subtype.ext
    have h1 : (logicalSymplecticEquiv C 1).toLinearMap = LinearMap.id :=
      LinearMap.ext fun q ↦ logicalSymplecticEquiv_one C q
    change LinearMap.toMatrix enc.basis enc.basis (logicalSymplecticEquiv C 1).toLinearMap = 1
    rw [h1, LinearMap.toMatrix_id]
  map_mul' M N := by
    apply Subtype.ext
    have hmul : (logicalSymplecticEquiv C (M * N)).toLinearMap =
        (logicalSymplecticEquiv C M).toLinearMap.comp (logicalSymplecticEquiv C N).toLinearMap :=
      LinearMap.ext fun q ↦ logicalSymplecticEquiv_mul C M N q
    have hmat := LinearMap.toMatrix_comp enc.basis enc.basis enc.basis
      (logicalSymplecticEquiv C M).toLinearMap (logicalSymplecticEquiv C N).toLinearMap
    change LinearMap.toMatrix enc.basis enc.basis (logicalSymplecticEquiv C (M * N)).toLinearMap =
      LinearMap.toMatrix enc.basis enc.basis (logicalSymplecticEquiv C M).toLinearMap *
      LinearMap.toMatrix enc.basis enc.basis (logicalSymplecticEquiv C N).toLinearMap
    rw [hmul, hmat]

/-- Underlying symplectic matrix of `inducedLogicalFromSymplectic C enc M`. -/
theorem coe_inducedLogicalFromSymplectic (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (M : symplecticCodeAut C) :
    (inducedLogicalFromSymplectic C enc M).1 =
      LinearMap.toMatrix enc.basis enc.basis (logicalSymplecticEquiv C M).toLinearMap := by rfl

/-- Induced logical projective Clifford homomorphism `logicalCliffordSubgroup C →* Sp(2k, 2)`
for a stabilizer code `C` and logical encoding `enc`. -/
def inducedLogicalSymplectic (C : StabilizerCode ι) (enc : LogicalEncoding C) :
    logicalCliffordSubgroup C →* Matrix.symplecticGroup (Fin C.numLogicalQubits) (ZMod 2) :=
  (inducedLogicalFromSymplectic C enc).comp (logicalCliffordToSymplecticAut C)

/-- `inducedLogicalSymplectic` evaluates via `inducedLogicalFromSymplectic` and
`logicalCliffordToSymplecticAut`. -/
theorem inducedLogicalSymplectic_apply (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (U : logicalCliffordSubgroup C) :
    inducedLogicalSymplectic C enc U =
      inducedLogicalFromSymplectic C enc (logicalCliffordToSymplecticAut C U) := by rfl

/-- `inducedLogicalSymplectic` factors through `cliffordToSymplectic` (§III.A, line 297). -/
theorem inducedLogicalSymplectic_eq_one_of_mem_ker (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (U : logicalCliffordSubgroup C) (hker : U.1 ∈ (cliffordToSymplectic (ι := ι)).ker) :
    inducedLogicalSymplectic C enc U = 1 := by
  have h1 : logicalCliffordToSymplecticAut C U = 1 := by
    apply Subtype.ext
    exact MonoidHom.mem_ker.mp hker
  change inducedLogicalFromSymplectic C enc (logicalCliffordToSymplecticAut C U) = 1
  rw [h1, map_one]

/-- **Lemma 1 (Order Lemma, unitary level)** (`main.tex:276`): the order of the induced logical
action of a physical Clifford gadget divides the order of the physical gadget. -/
theorem orderOf_inducedLogicalSymplectic_dvd (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (U : logicalCliffordSubgroup C) :
    orderOf (inducedLogicalSymplectic C enc U) ∣ orderOf U :=
  orderOf_map_dvd (inducedLogicalSymplectic C enc) U

/-- **Lemma 1 (Order Lemma, projective level)** (`main.tex:276`): the order of the induced logical
projective Clifford action divides the order of the physical projective Clifford gadget. -/
theorem orderOf_inducedLogicalFromSymplectic_dvd (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (M : symplecticCodeAut C) :
    orderOf (inducedLogicalFromSymplectic C enc M) ∣ orderOf M :=
  orderOf_map_dvd (inducedLogicalFromSymplectic C enc) M

/-- **Lemma 1 (Order Lemma, factoring through physical projective order)** (`main.tex:276, 297`):
the order of the induced logical action divides the order of `cliffordToSymplectic U.1`. -/
theorem orderOf_inducedLogicalSymplectic_dvd_physicalSymplectic (C : StabilizerCode ι)
    (enc : LogicalEncoding C) (U : logicalCliffordSubgroup C) :
    orderOf (inducedLogicalSymplectic C enc U) ∣ orderOf (cliffordToSymplectic U.1) := by
  have h1 := orderOf_inducedLogicalFromSymplectic_dvd C enc (logicalCliffordToSymplecticAut C U)
  have h2 : orderOf (logicalCliffordToSymplecticAut C U) = orderOf (cliffordToSymplectic U.1) :=
    (Subgroup.orderOf_coe (logicalCliffordToSymplecticAut C U)).symm
  simpa [inducedLogicalSymplectic, h2] using h1

/-- **Corollary to Lemma 1** (`main.tex:288`): if the order of the physical gadget is prime `p`,
then the induced logical action either has order `p` or is trivial (order `1`). -/
theorem orderOf_inducedLogicalSymplectic_eq_or_one_of_prime (C : StabilizerCode ι)
    (enc : LogicalEncoding C) (U : logicalCliffordSubgroup C) {p : ℕ} (hp : p.Prime)
    (hU : orderOf U = p) :
    orderOf (inducedLogicalSymplectic C enc U) = p ∨
      inducedLogicalSymplectic C enc U = 1 := by
  have hdvd : orderOf (inducedLogicalSymplectic C enc U) ∣ p :=
    hU ▸ orderOf_inducedLogicalSymplectic_dvd C enc U
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · right; exact orderOf_eq_one_iff.mp h1
  · left; exact hp'

/-- **Corollary to Lemma 1 (projective level)** (`main.tex:288`): if the physical projective
Clifford gadget has prime order `p`, its induced logical action has order `p` or is trivial. -/
theorem orderOf_inducedLogicalFromSymplectic_eq_or_one_of_prime (C : StabilizerCode ι)
    (enc : LogicalEncoding C) (M : symplecticCodeAut C) {p : ℕ} (hp : p.Prime)
    (hM : orderOf M = p) :
    orderOf (inducedLogicalFromSymplectic C enc M) = p ∨
      inducedLogicalFromSymplectic C enc M = 1 := by
  have hdvd : orderOf (inducedLogicalFromSymplectic C enc M) ∣ p :=
    hM ▸ orderOf_inducedLogicalFromSymplectic_dvd C enc M
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · right; exact orderOf_eq_one_iff.mp h1
  · left; exact hp'

/-- A set `G` of physical logical Clifford gadgets implements the full logical projective Clifford
group on `C` (with respect to `enc`) if every logical symplectic operator in `Sp(2k, 2)` is
realized by some gadget in `G`. -/
def ImplementsFullLogicalClifford (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (G : Set (logicalCliffordSubgroup C)) : Prop :=
  ∀ M : Matrix.symplecticGroup (Fin C.numLogicalQubits) (ZMod 2),
    ∃ U ∈ G, inducedLogicalSymplectic C enc U = M

/-- Characterization of `ImplementsFullLogicalClifford`. -/
theorem implementsFullLogicalClifford_iff (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (G : Set (logicalCliffordSubgroup C)) :
    ImplementsFullLogicalClifford C enc G ↔
      Set.range (fun U : G ↦ inducedLogicalSymplectic C enc U.1) = Set.univ := by
  constructor
  · intro h
    ext M
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨U, hUG, hU⟩ := h M
    exact ⟨⟨U, hUG⟩, hU⟩
  · intro h M
    have hM : M ∈ Set.range (fun U : G ↦ inducedLogicalSymplectic C enc U.1) := by
      rw [h]; exact Set.mem_univ M
    simpa [Set.mem_range] using hM

/-- Independence of `ImplementsFullLogicalClifford` from the choice of `LogicalEncoding C`. -/
theorem implementsFullLogicalClifford_iff_of_encoding (C : StabilizerCode ι)
    (enc₁ enc₂ : LogicalEncoding C) (G : Set (logicalCliffordSubgroup C)) :
    ImplementsFullLogicalClifford C enc₁ G ↔ ImplementsFullLogicalClifford C enc₂ G := by
  let Pmat : Matrix (Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits)
      (Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits) (ZMod 2) :=
    enc₁.basis.toMatrix enc₂.basis
  have hPmem : Pmat ∈ Matrix.symplecticGroup (Fin C.numLogicalQubits) (ZMod 2) := by
    rw [SymplecticGroup.mem_iff']
    have htm := LinearMap.BilinForm.toMatrix_comp enc₁.basis enc₂.basis (logicalSymplecticForm C)
      LinearMap.id LinearMap.id
    have hcomp : (logicalSymplecticForm C).comp LinearMap.id LinearMap.id =
        logicalSymplecticForm C := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
    rw [hcomp, enc₂.toMatrix_eq_J, enc₁.toMatrix_eq_J,
      LinearMap.toMatrix_id_eq_basis_toMatrix] at htm
    exact htm.symm
  let P : Matrix.symplecticGroup (Fin C.numLogicalQubits) (ZMod 2) := ⟨Pmat, hPmem⟩
  have hconj : ∀ U : logicalCliffordSubgroup C,
      inducedLogicalSymplectic C enc₂ U = P⁻¹ * inducedLogicalSymplectic C enc₁ U * P := by
    intro U
    apply Subtype.ext
    have hinv : P⁻¹.1 = enc₂.basis.toMatrix enc₁.basis := by
      have h1 : P⁻¹.1 * P.1 = 1 := congrArg Subtype.val (inv_mul_cancel P)
      calc P⁻¹.1 = P⁻¹.1 * 1 := (Matrix.mul_one _).symm
        _ = P⁻¹.1 * (P.1 * enc₂.basis.toMatrix enc₁.basis) := by
          rw [show P.1 * enc₂.basis.toMatrix enc₁.basis = 1 from
            enc₁.basis.toMatrix_mul_toMatrix_flip enc₂.basis]
        _ = (P⁻¹.1 * P.1) * enc₂.basis.toMatrix enc₁.basis := by rw [Matrix.mul_assoc]
        _ = enc₂.basis.toMatrix enc₁.basis := by rw [h1, Matrix.one_mul]
    set f := (logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C U)).toLinearMap
    change LinearMap.toMatrix enc₂.basis enc₂.basis f =
      P⁻¹.1 * LinearMap.toMatrix enc₁.basis enc₁.basis f * P.1
    rw [hinv]
    calc LinearMap.toMatrix enc₂.basis enc₂.basis f
        = LinearMap.toMatrix enc₂.basis enc₂.basis ((LinearMap.id.comp f).comp LinearMap.id) := by
          simp
      _ = LinearMap.toMatrix enc₁.basis enc₂.basis (LinearMap.id.comp f) *
            LinearMap.toMatrix enc₂.basis enc₁.basis LinearMap.id :=
          LinearMap.toMatrix_comp enc₂.basis enc₁.basis enc₂.basis (LinearMap.id.comp f)
            LinearMap.id
      _ = (LinearMap.toMatrix enc₁.basis enc₂.basis LinearMap.id *
            LinearMap.toMatrix enc₁.basis enc₁.basis f) *
            LinearMap.toMatrix enc₂.basis enc₁.basis LinearMap.id := by
          rw [LinearMap.toMatrix_comp enc₁.basis enc₁.basis enc₂.basis LinearMap.id f]
      _ = enc₂.basis.toMatrix enc₁.basis * LinearMap.toMatrix enc₁.basis enc₁.basis f *
            enc₁.basis.toMatrix enc₂.basis := by
          rw [LinearMap.toMatrix_id_eq_basis_toMatrix, LinearMap.toMatrix_id_eq_basis_toMatrix]
  constructor
  · intro h M
    obtain ⟨U, hUG, hU⟩ := h (P * M * P⁻¹)
    exact ⟨U, hUG, by rw [hconj, hU]; group⟩
  · intro h M
    obtain ⟨U, hUG, hU⟩ := h (P⁻¹ * M * P)
    refine ⟨U, hUG, ?_⟩
    have := hconj U
    rw [hU] at this
    calc inducedLogicalSymplectic C enc₁ U
        = P * (P⁻¹ * inducedLogicalSymplectic C enc₁ U * P) * P⁻¹ := by group
      _ = P * (P⁻¹ * M * P) * P⁻¹ := by rw [← this]
      _ = M := by group

end LogicalGadgets

end Papers.arxiv_2602_13395
