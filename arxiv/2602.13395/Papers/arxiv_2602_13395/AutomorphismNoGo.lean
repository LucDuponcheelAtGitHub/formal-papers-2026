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

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import Papers.arxiv_2602_13395.BellGate
public import Papers.arxiv_2602_13395.CodeAutomorphisms
public import Papers.arxiv_2602_13395.LogicalGadgets

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Theorem 2: No-Go Theorem for Code Automorphisms and Lemma 7 (§III, §IV.B)

This module formalizes the pure-$Z$ logical Lagrangian subspace and Gottesman standard form,
proves **Lemma 7** (Permutation Lemma) and its **Corollary** (no-go for physical qubit permutations
for all $k \ge 1$), constructs the conjugated code $V^\dagger \mathcal{S} V$, and proves
**Theorem 2** (`main.tex:264`): no stabilizer code encoding $k \ge 2$ logical qubits admits the
logical Bell gate (or full logical Clifford group) via code automorphisms.

## Main definitions

* `Papers.arxiv_2602_13395.pureZSubmodule`, `Papers.arxiv_2602_13395.pureZLagrangian`:
  the pure-$Z$ logical Lagrangian subspace of a stabilizer code (`main.tex:589-599`).
* `Papers.arxiv_2602_13395.conjCode`, `Papers.arxiv_2602_13395.conjLogicalEncoding`:
  equivalent stabilizer code $V^\dagger \mathcal{S} V$ (`main.tex:553-557`).

## Main results

* `Papers.arxiv_2602_13395.finrank_pureZLagrangian`,
  `Papers.arxiv_2602_13395.exists_pureZ_logicalEncoding`,
  `Papers.arxiv_2602_13395.lemma_seven_permutation`: **Lemma 7** (`main.tex:574`).
* `Papers.arxiv_2602_13395.corollary_permutation_nogo`: **Corollary to Lemma 7**
  (`main.tex:605`, for all $k \ge 1$).
* `Papers.arxiv_2602_13395.bell_gate_not_codeAutomorphism`,
  `Papers.arxiv_2602_13395.theorem_two_automorphism_nogo`: **Theorem 2** (`main.tex:264`).
* `Papers.arxiv_2602_13395.fourTwoTwo_nontrivial_codeAutomorphism`,
  `Papers.arxiv_2602_13395.lemma_six_order_hyp_necessary`,
  `Papers.arxiv_2602_13395.order_25_power_trivial_witness`: non-vacuity and Formalization
  Notes witnesses.
-/

public section

noncomputable section

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2602_13395

/-! ### 3. Pure-`Z` Lagrangian, Gottesman Standard Form, Lemma 7, and Its Corollary -/

section PermutationLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subspace of pure-$Z$ binary symplectic vectors `(0, z) : ι → ZMod 2 × ZMod 2`. -/
def pureZSubmodule (ι : Type*) : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) where
  carrier := { v | ∀ q : ι, (v q).1 = 0 }
  add_mem' {u v} hu hv q := by simp [hu q, hv q]
  zero_mem' _ := rfl
  smul_mem' c {v} hv q := by simp [hv q]

/-- The pure-$Z$ logical Lagrangian subspace of `LogicalSymplecticSpace C` (image in
$\mathcal{S}^\perp / \mathcal{S}$ of all pure-$Z$ centralizer vectors, `main.tex:589-599`). -/
def pureZLagrangian (C : StabilizerCode ι) : Submodule (ZMod 2) (LogicalSymplecticSpace C) :=
  ((pureZSubmodule ι ⊓ symplecticOrtho C).submoduleOf (symplecticOrtho C)).map
    (stabInOrtho C).mkQ

/-- Every stabilizer code `C` has a pure-$Z$ logical Lagrangian of dimension `C.numLogicalQubits`
(the column space of $L_z$ in Gottesman's standard form Eq. (589)). -/
theorem finrank_pureZLagrangian (C : StabilizerCode ι) :
    Module.finrank (ZMod 2) (pureZLagrangian C) = C.numLogicalQubits := by
  let πX : (ι → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun v q ↦ (v q).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let XS : Submodule (ZMod 2) (ι → ZMod 2) := C.symplecticSubspace.map πX
  let r := Module.finrank (ZMod 2) XS
  -- Rank-nullity for πX restricted to C.symplecticSubspace:
  -- finrank XS + finrank (S ∩ pureZ) = finrank S.
  have h1 : r + Module.finrank (ZMod 2) (C.symplecticSubspace ⊓ pureZSubmodule ι :
      Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) =
      Module.finrank (ZMod 2) C.symplecticSubspace := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (πX.domRestrict C.symplecticSubspace)
    have hrange : LinearMap.range (πX.domRestrict C.symplecticSubspace) = XS := by
      ext x; simp [XS, Submodule.mem_map]
    have hker : Module.finrank (ZMod 2) (LinearMap.ker (πX.domRestrict C.symplecticSubspace)) =
        Module.finrank (ZMod 2) (C.symplecticSubspace ⊓ pureZSubmodule ι :
          Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) := by
      let e : LinearMap.ker (πX.domRestrict C.symplecticSubspace) ≃ₗ[ZMod 2]
          (C.symplecticSubspace ⊓ pureZSubmodule ι : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun q ↦ congrFun x.2 q⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, funext y.2.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.finrank_eq
    rw [hrange, hker] at hrn
    exact hrn
  -- Identify (pureZ ∩ S⊥) with the dot-product orthogonal complement of XS, of dim |ι| - r.
  let dotB : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) dotProduct
      (fun u₁ u₂ v ↦ add_dotProduct u₁ u₂ v)
      (fun c u v ↦ smul_dotProduct c u v)
      (fun u v₁ v₂ ↦ dotProduct_add u v₁ v₂)
      (fun c u v ↦ dotProduct_smul c u v)
  have hdot_nondeg : dotB.Nondegenerate := by
    have hsep : LinearMap.SeparatingLeft dotB := by
      intro z hz
      ext q
      have hq := hz (Pi.single q 1)
      simpa [dotB, dotProduct, Pi.single_apply] using hq
    exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
      have h := hy x
      simpa [dotB, dotProduct_comm] using h⟩
  have h2 : Module.finrank (ZMod 2) (pureZSubmodule ι ⊓ symplecticOrtho C :
      Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) = Fintype.card ι - r := by
    let e : (pureZSubmodule ι ⊓ symplecticOrtho C :
        Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) ≃ₗ[ZMod 2] dotB.orthogonal XS :=
      { toFun := fun v ↦ ⟨fun q ↦ (v.1 q).2, by
          rintro _ ⟨w, hw, rfl⟩
          have hv := v.2.2 w hw
          rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def] at hv
          change dotProduct (fun q ↦ (w q).1) (fun q ↦ (v.1 q).2) = 0
          rw [dotProduct]
          have hv1 : ∀ q : ι, (v.1 q).1 = 0 := v.2.1
          simpa [hv1] using hv⟩
        invFun := fun z ↦ ⟨fun q ↦ (0, z.1 q), fun _ ↦ rfl, by
          intro w hw
          rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
          have hz := z.2 (πX w) ⟨w, hw, rfl⟩
          simpa [dotB, dotProduct, πX] using hz⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨v, hvZ, _⟩ ↦ by
          apply Subtype.ext; ext q
          · exact (hvZ q).symm
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, dotB.finrank_orthogonal hdot_nondeg XS, Module.finrank_pi]
  -- Rank-nullity for mkQ restricted to (pureZ ∩ S⊥) inside S⊥:
  -- finrank pureZLagrangian + finrank (S ∩ pureZ) = finrank (pureZ ∩ S⊥).
  let A : Submodule (ZMod 2) (symplecticOrtho C) :=
    (pureZSubmodule ι ⊓ symplecticOrtho C).submoduleOf (symplecticOrtho C)
  have h3 : Module.finrank (ZMod 2) (pureZLagrangian C) +
      Module.finrank (ZMod 2) (C.symplecticSubspace ⊓ pureZSubmodule ι :
        Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) =
      Module.finrank (ZMod 2) (pureZSubmodule ι ⊓ symplecticOrtho C :
        Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((stabInOrtho C).mkQ.domRestrict A)
    have hrange : LinearMap.range ((stabInOrtho C).mkQ.domRestrict A) = pureZLagrangian C := by
      ext q; simp [pureZLagrangian, A, Submodule.mem_map]
    have hA : Module.finrank (ZMod 2) A =
        Module.finrank (ZMod 2) (pureZSubmodule ι ⊓ symplecticOrtho C :
          Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) := by
      let eA : A ≃ₗ[ZMod 2] (pureZSubmodule ι ⊓ symplecticOrtho C :
          Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact eA.finrank_eq
    have hker : Module.finrank (ZMod 2) (LinearMap.ker ((stabInOrtho C).mkQ.domRestrict A)) =
        Module.finrank (ZMod 2) (C.symplecticSubspace ⊓ pureZSubmodule ι :
          Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) := by
      let eK : LinearMap.ker ((stabInOrtho C).mkQ.domRestrict A) ≃ₗ[ZMod 2]
          (C.symplecticSubspace ⊓ pureZSubmodule ι : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :=
        { toFun := fun x ↦ ⟨x.1.1.1, by
            have hmem : x.1.1 ∈ stabInOrtho C := (Submodule.Quotient.mk_eq_zero _).mp x.2
            exact ⟨hmem, x.1.2.1⟩⟩
          invFun := fun y ↦ ⟨⟨⟨y.1, C.symplecticSubspace_le_orthogonal y.2.1⟩, y.2.2,
            C.symplecticSubspace_le_orthogonal y.2.1⟩,
            (Submodule.Quotient.mk_eq_zero _).mpr y.2.1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact eK.finrank_eq
    rw [hrange, hker, hA] at hrn
    exact hrn
  have hr_le : r ≤ Fintype.card ι := by
    have := Submodule.finrank_le XS
    rwa [Module.finrank_pi] at this
  have hS_le := C.finrank_symplecticSubspace_le_card
  rw [StabilizerCode.numLogicalQubits_def]
  omega

/-- `pureZLagrangian C` is isotropic under `logicalSymplecticForm C`. -/
theorem isotropic_pureZLagrangian (C : StabilizerCode ι) :
    ∀ u ∈ pureZLagrangian C, ∀ v ∈ pureZLagrangian C, logicalSymplecticForm C u v = 0 := by
  rintro _ ⟨⟨u, huO⟩, ⟨huZ, _⟩, rfl⟩ _ ⟨⟨v, hvO⟩, ⟨hvZ, _⟩, rfl⟩
  change logicalSymplecticForm C (Submodule.Quotient.mk ⟨u, huO⟩)
    (Submodule.Quotient.mk ⟨v, hvO⟩) = 0
  rw [logicalSymplecticForm_mk, PauliOp.symplecticInner_def]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hu1 : (u q).1 = 0 := huZ q
  have hv1 : (v q).1 = 0 := hvZ q
  simp [hu1, hv1]

/-- Every code-preserving qubit permutation leaves `pureZLagrangian C` invariant. -/
theorem pureZLagrangian_invariant_of_perm (C : StabilizerCode ι) (σ : Equiv.Perm ι)
    (hσ : cliffordToSymplectic (qubitPermClifford σ) ∈ symplecticCodeAut C) :
    ∀ q ∈ pureZLagrangian C,
      logicalSymplecticEquiv C ⟨cliffordToSymplectic (qubitPermClifford σ), hσ⟩ q ∈
        pureZLagrangian C := by
  rintro _ ⟨⟨u, huO⟩, ⟨huZ, _⟩, rfl⟩
  let M : symplecticCodeAut C := ⟨cliffordToSymplectic (qubitPermClifford σ), hσ⟩
  change logicalSymplecticEquiv C M (Submodule.Quotient.mk ⟨u, huO⟩) ∈ pureZLagrangian C
  rw [logicalSymplecticEquiv_mk]
  refine ⟨⟨symplecticAction (cliffordToSymplectic (qubitPermClifford σ)) u,
    mem_symplecticOrtho_symplecticAction C M ⟨u, huO⟩⟩,
    ⟨?_, mem_symplecticOrtho_symplecticAction C M ⟨u, huO⟩⟩, rfl⟩
  intro q
  change (symplecticAction (cliffordToSymplectic (qubitPermClifford σ)) u q).1 = 0
  rw [symplecticAction_qubitPermClifford]
  exact huZ (σ⁻¹ q)

/-- **Gottesman standard-form logical encoding** (`main.tex:589`): every stabilizer code `C` admits
a `LogicalEncoding C` whose logical `Z` basis elements `enc.basis (.inr i)` all lie in
`pureZLagrangian C` (and are therefore represented by pure-$Z$ Paulis `PauliOp.pauliZ (z i)`). -/
theorem exists_pureZ_logicalEncoding (C : StabilizerCode ι) :
    ∃ enc : LogicalEncoding C,
      ∀ i : Fin C.numLogicalQubits, enc.basis (.inr i) ∈ pureZLagrangian C := by
  classical
  let k := C.numLogicalQubits
  let L := pureZLagrangian C
  have hdimL : Module.finrank (ZMod 2) L = k := finrank_pureZLagrangian C
  have hdimV : Module.finrank (ZMod 2) (LogicalSymplecticSpace C) = 2 * k :=
    finrank_logicalSymplecticSpace C
  let bL : Module.Basis (Fin k) (ZMod 2) L :=
    (Module.finBasis (ZMod 2) L).reindex (finCongr hdimL)
  let B := logicalSymplecticForm C
  -- Nondegeneracy of logicalSymplecticForm C via any existing LogicalEncoding C.
  obtain ⟨enc₀⟩ := nonempty_logicalEncoding C
  have hB_self : ∀ q : LogicalSymplecticSpace C, B q q = 0 := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [show B (Submodule.Quotient.mk x) (Submodule.Quotient.mk x) =
        logicalSymplecticForm C (Submodule.Quotient.mk x) (Submodule.Quotient.mk x) from rfl,
        logicalSymplecticForm_mk, PauliOp.symplecticInner_def]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [mul_comm (x.1 q).2, CharTwo.add_self_eq_zero]
  have hB_comm : ∀ q r : LogicalSymplecticSpace C, B q r = B r q := fun q r ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      induction r using Submodule.Quotient.induction_on with
      | H y =>
        rw [show B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
          logicalSymplecticForm C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) from rfl,
          show B (Submodule.Quotient.mk y) (Submodule.Quotient.mk x) =
          logicalSymplecticForm C (Submodule.Quotient.mk y) (Submodule.Quotient.mk x) from rfl,
          logicalSymplecticForm_mk, logicalSymplecticForm_mk]
        exact PauliOp.symplecticInner_comm x.1 y.1
  have hB_nondeg : B.Nondegenerate := by
    have hsep : LinearMap.SeparatingLeft B := by
      intro q hq
      apply enc₀.basis.repr.injective
      ext idx
      rw [map_zero, Finsupp.zero_apply]
      let mate : Fin k ⊕ Fin k := match idx with | .inl i => .inr i | .inr i => .inl i
      have h0 := hq (enc₀.basis mate)
      have hsum := (enc₀.basis.sum_repr q).symm
      rw [hsum, map_sum, LinearMap.sum_apply] at h0
      simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
      have hentry : ∀ a : Fin k ⊕ Fin k,
          B (enc₀.basis a) (enc₀.basis mate) = if a = idx then 1 else 0 := fun a ↦ by
        have hJ := congrFun (congrFun enc₀.toMatrix_eq_J a) mate
        rw [LinearMap.BilinForm.toMatrix_apply] at hJ
        rw [hJ]
        have hneg1 : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
          ext i j; simp [Matrix.neg_apply]
        cases idx with
        | inl i =>
          cases a with
          | inl i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₁₂, hneg1, Matrix.one_apply]
          | inr i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₂₂]
        | inr i =>
          cases a with
          | inl i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₁₁]
          | inr i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₂₁, hneg1, Matrix.one_apply]
      simp_rw [hentry] at h0
      simpa using h0
    exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ (hB_comm y x).trans (hy x)⟩
  -- The restriction map φ : V →ₗ Dual L sending v ↦ (x ↦ B v x.1) is surjective.
  let φ : LogicalSymplecticSpace C →ₗ[ZMod 2] Module.Dual (ZMod 2) L :=
    { toFun := fun v ↦ (B v).comp L.subtype
      map_add' := fun v₁ v₂ ↦ by ext x; simp
      map_smul' := fun c v ↦ by ext x; simp }
  have hφ_surj : Function.Surjective φ := by
    have hker_le : LinearMap.ker φ = B.orthogonal L := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, φ,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.ext_iff, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.zero_apply]
      constructor
      · intro h u hu; rw [hB_comm]; exact h ⟨u, hu⟩
      · intro h ⟨u, hu⟩; rw [hB_comm]; exact h u hu
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker_le, B.finrank_orthogonal hB_nondeg L, hdimV, hdimL] at hrn
    have hdual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) L) = k := by
      rw [Subspace.dual_finrank_eq, hdimL]
    have hrange_eq : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    exact LinearMap.range_eq_top.mp hrange_eq
  -- Choose preimages x₀ i with B (x₀ i) (bL j) = δ_{ij}, then adjust within L to make x isotropic.
  let x₀ : Fin k → LogicalSymplecticSpace C := fun i ↦ (hφ_surj (bL.dualBasis i)).choose
  have hx₀ : ∀ i j : Fin k, B (x₀ i) (bL j).1 = if i = j then 1 else 0 := fun i j ↦ by
    have hspec := (hφ_surj (bL.dualBasis i)).choose_spec
    have hj := congrFun (congrArg DFunLike.coe hspec) (bL j)
    change B (x₀ i) (bL j).1 = bL.dualBasis i (bL j) at hj
    rw [hj, Module.Basis.dualBasis_apply_self]
    simp only [eq_comm]
  let x : Fin k → LogicalSymplecticSpace C := fun i ↦
    x₀ i + ∑ j : Fin k, (if j < i then B (x₀ i) (x₀ j) else 0) • (bL j).1
  have hx_bL : ∀ i j : Fin k, B (x i) (bL j).1 = if i = j then 1 else 0 := fun i j ↦ by
    simp only [x, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    have hsum0 : ∑ l : Fin k, (if l < i then B (x₀ i) (x₀ l) else 0) * B (bL l).1 (bL j).1 = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [isotropic_pureZLagrangian C (bL l).1 (bL l).2 (bL j).1 (bL j).2, mul_zero]
    rw [hsum0, add_zero, hx₀ i j]
  have hx_x : ∀ i m : Fin k, B (x i) (x m) = 0 := by
    have hlt : ∀ {i m : Fin k}, m < i → B (x i) (x m) = 0 := by
      intro i m hmi
      have h1 : B (x i) (x m) = B (x i) (x₀ m) +
          ∑ l : Fin k, (if l < m then B (x₀ m) (x₀ l) else 0) * B (x i) (bL l).1 := by
        simp only [x, map_add, map_sum, map_smul, smul_eq_mul]
      have hsum1 : ∑ l : Fin k, (if l < m then B (x₀ m) (x₀ l) else 0) * B (x i) (bL l).1 = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [hx_bL i l]
        by_cases hlm : l < m
        · have hne : i ≠ l := ne_of_gt (lt_trans hlm hmi)
          simp [hlm, hne]
        · simp [hlm]
      rw [h1, hsum1, add_zero]
      simp only [x, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      have hsum2 : ∑ j : Fin k, (if j < i then B (x₀ i) (x₀ j) else 0) * B (bL j).1 (x₀ m) =
          B (x₀ i) (x₀ m) := by
        rw [Finset.sum_eq_single m]
        · rw [hB_comm (bL m).1 (x₀ m), hx₀ m m]; simp [hmi]
        · intro j _ hjm
          rw [hB_comm (bL j).1 (x₀ m), hx₀ m j]; simp [Ne.symm hjm]
        · intro h; exact (h (Finset.mem_univ m)).elim
      rw [hsum2, CharTwo.add_self_eq_zero]
    intro i m
    rcases lt_trichotomy m i with hmi | rfl | him
    · exact hlt hmi
    · exact hB_self (x m)
    · rw [hB_comm]; exact hlt him
  let vec : Fin k ⊕ Fin k → LogicalSymplecticSpace C := fun idx ↦
    match idx with
    | .inl i => x i
    | .inr i => (bL i).1
  have hBvec : ∀ a b : Fin k ⊕ Fin k, B (vec a) (vec b) = Matrix.J (Fin k) (ZMod 2) a b := by
    intro a b
    have hneg1 : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
      ext i j; simp [Matrix.neg_apply]
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [vec, hx_x, Matrix.J, Matrix.fromBlocks_apply₁₁]
      | inr j => simp [vec, hx_bL, Matrix.J, Matrix.fromBlocks_apply₁₂, hneg1, Matrix.one_apply]
    | inr i =>
      cases b with
      | inl j =>
        rw [show vec (.inr i) = (bL i).1 from rfl, show vec (.inl j) = x j from rfl,
          hB_comm, hx_bL j i]
        simp [Matrix.J, Matrix.fromBlocks_apply₂₁, hneg1, Matrix.one_apply, eq_comm]
      | inr j =>
        simp only [vec, Matrix.J, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        exact isotropic_pureZLagrangian C (bL i).1 (bL i).2 (bL j).1 (bL j).2
  have hli : LinearIndependent (ZMod 2) vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg idx
    let mate : Fin k ⊕ Fin k := match idx with | .inl i => .inr i | .inr i => .inl i
    have h0 := congrArg (fun q ↦ B q (vec mate)) hg
    rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at h0
    simp_rw [map_smul, LinearMap.smul_apply, hBvec, smul_eq_mul] at h0
    have hJmate : ∀ a : Fin k ⊕ Fin k,
        Matrix.J (Fin k) (ZMod 2) a mate = if a = idx then 1 else 0 := fun a ↦ by
      have hneg1 : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
        ext i j; simp [Matrix.neg_apply]
      cases idx with
      | inl i =>
        cases a with
        | inl i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₁₂, hneg1, Matrix.one_apply]
        | inr i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₂₂]
      | inr i =>
        cases a with
        | inl i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₁₁]
        | inr i' => simp [mate, Matrix.J, Matrix.fromBlocks_apply₂₁, hneg1, Matrix.one_apply]
    simp_rw [hJmate] at h0
    simpa using h0
  have hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range vec) := by
    have hfin : Module.finrank (ZMod 2) (LogicalSymplecticSpace C) =
        Fintype.card (Fin k ⊕ Fin k) := by
      rw [hdimV, Fintype.card_sum, Fintype.card_fin, two_mul]
    exact (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans hfin.symm)).symm.le
  let b : Module.Basis (Fin k ⊕ Fin k) (ZMod 2) (LogicalSymplecticSpace C) :=
    Module.Basis.mk hli hspan
  refine ⟨⟨b, ?_⟩, fun i ↦ ?_⟩
  · ext a c
    rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.mk_apply, Module.Basis.mk_apply]
    exact hBvec a c
  · change b (.inr i) ∈ L
    rw [Module.Basis.mk_apply]
    exact (bL i).2

/-- **Lemma 7 (Permutation Lemma)** (`main.tex:574`): every stabilizer code `C` admits a choice of
logical $Z$ Pauli operators `Zbar : Fin C.numLogicalQubits → PauliOp ι` forming a pure-$Z$ logical
Lagrangian basis (`enc.basis (.inr i) = ⟦Zbar i⟧`) such that for every physical qubit permutation
`σ`, `σ(Zbar j)` commutes with `Zbar i` for all `i, j` (in particular `[Zbar i, σ(Zbar i)] = 0`). -/
theorem lemma_seven_permutation (C : StabilizerCode ι) :
    ∃ (enc : LogicalEncoding C) (Zbar : Fin C.numLogicalQubits → PauliOp ι),
      (∀ i, Zbar i ∈ C.centralizer ∧ (Zbar i).xVec = 0) ∧
      (∀ i (h : (Zbar i).symplecticVec ∈ symplecticOrtho C),
        enc.basis (.inr i) = Submodule.Quotient.mk ⟨(Zbar i).symplecticVec, h⟩) ∧
      (∀ (σ : Equiv.Perm ι) (i j : Fin C.numLogicalQubits),
        Commute (Zbar i) (cliffordConjPauli (qubitPermClifford σ) (Zbar j))) := by
  obtain ⟨enc, henc⟩ := exists_pureZ_logicalEncoding C
  have hex : ∀ i : Fin C.numLogicalQubits,
      ∃ (z : ι → ZMod 2) (h : (PauliOp.pauliZ z).symplecticVec ∈ symplecticOrtho C),
        enc.basis (.inr i) = Submodule.Quotient.mk ⟨(PauliOp.pauliZ z).symplecticVec, h⟩ := by
    intro i
    rcases henc i with ⟨⟨u, huO⟩, ⟨huZ, _⟩, huEq⟩
    have hvec : (PauliOp.pauliZ (fun q ↦ (u q).2)).symplecticVec = u := by
      ext q
      · have hu1 : (u q).1 = 0 := huZ q
        simp [PauliOp.symplecticVec_apply, hu1]
      · simp [PauliOp.symplecticVec_apply]
    refine ⟨fun q ↦ (u q).2, hvec.symm ▸ huO, ?_⟩
    rw [← huEq]
    change (Submodule.Quotient.mk ⟨u, huO⟩ : LogicalSymplecticSpace C) = _
    congr 1
    exact Subtype.ext hvec.symm
  let Zbar : Fin C.numLogicalQubits → PauliOp ι := fun i ↦ PauliOp.pauliZ (hex i).choose
  refine ⟨enc, Zbar, fun i ↦ ?_, fun i h ↦ ?_, fun σ i j ↦ ?_⟩
  · refine ⟨C.mem_centralizer_iff_mem_orthogonal.mpr (hex i).choose_spec.choose,
      PauliOp.xVec_pauliZ _⟩
  · exact (hex i).choose_spec.choose_spec
  · rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [cliffordConjPauli_qubitPermClifford]
    simp [Zbar, PauliOp.symplecticVec_apply]

/-- **Corollary to Lemma 7** (`main.tex:605`): no stabilizer code encoding at least one logical
qubit ($k \ge 1$) admits the full logical Clifford group using only physical qubit permutations. -/
theorem corollary_permutation_nogo (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (hk : 1 ≤ C.numLogicalQubits) (G : Set (logicalCliffordSubgroup C))
    (hperm : ∀ U ∈ G, ∃ σ : Equiv.Perm ι, U.1 = qubitPermClifford σ) :
    ¬ ImplementsFullLogicalClifford C enc G := by
  intro hfull
  obtain ⟨encZ, hencZ⟩ := exists_pureZ_logicalEncoding C
  have hfullZ : ImplementsFullLogicalClifford C encZ G :=
    (implementsFullLogicalClifford_iff_of_encoding C enc encZ G).mp hfull
  -- Construct logical Hadamard on logical qubit 0 (identity on remaining logical qubits).
  let k := C.numLogicalQubits
  let q0 : Fin k := ⟨0, hk⟩
  let H0Mat : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) :=
    Matrix.of fun a b ↦
      match a, b with
      | .inl i, .inl j => if i = q0 then 0 else if i = j then 1 else 0
      | .inl i, .inr j => if i = q0 ∧ j = q0 then 1 else 0
      | .inr i, .inl j => if i = q0 ∧ j = q0 then 1 else 0
      | .inr i, .inr j => if i = q0 then 0 else if i = j then 1 else 0
  have hH0_mulVec : ∀ v : Fin k ⊕ Fin k → ZMod 2,
      (∀ i : Fin k,
        (H0Mat *ᵥ v) (.inl i) = (if i = q0 then v (.inr q0) else v (.inl i)) ∧
        (H0Mat *ᵥ v) (.inr i) = (if i = q0 then v (.inl q0) else v (.inr i))) := by
    intro v i
    by_cases hi : i = q0
    · subst hi
      constructor
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, H0Mat, Matrix.of_apply,
          ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add, true_and]
        rw [Finset.sum_eq_single q0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ q0)).elim
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, H0Mat, Matrix.of_apply,
          ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, true_and]
        rw [Finset.sum_eq_single q0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ q0)).elim
    · constructor
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, H0Mat, Matrix.of_apply,
          hi, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, H0Mat, Matrix.of_apply,
          hi, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
  let H0 : Matrix.symplecticGroup (Fin k) (ZMod 2) :=
    ⟨H0Mat, by
      rw [mem_symplecticGroup_iff_stdSympForm]
      intro u v
      rw [stdSympForm_eq_sum, stdSympForm_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hH0_mulVec u i).1, (hH0_mulVec u i).2, (hH0_mulVec v i).1, (hH0_mulVec v i).2]
      by_cases hi : i = q0
      · subst hi; simp only [↓reduceIte]; ring
      · simp only [hi, ↓reduceIte]⟩
  obtain ⟨⟨U, hUG⟩, hU_log⟩ := Set.mem_range.mp
    ((implementsFullLogicalClifford_iff C encZ G).mp hfullZ ▸ Set.mem_univ H0)
  obtain ⟨σ, hUσ⟩ := hperm U hUG
  have hσ_mem : cliffordToSymplectic (qubitPermClifford σ) ∈ symplecticCodeAut C := by
    have hmem := (logicalCliffordToSymplecticAut C U).2
    rw [coe_logicalCliffordToSymplecticAut, hUσ] at hmem
    exact hmem
  have hEqAut : logicalCliffordToSymplecticAut C U =
      ⟨cliffordToSymplectic (qubitPermClifford σ), hσ_mem⟩ := by
    apply Subtype.ext; rw [coe_logicalCliffordToSymplecticAut, hUσ]
  -- Compute image of encZ.basis (.inr q0) under U: it equals encZ.basis (.inl q0).
  have himg : logicalSymplecticEquiv C ⟨cliffordToSymplectic (qubitPermClifford σ), hσ_mem⟩
      (encZ.basis (.inr q0)) = encZ.basis (.inl q0) := by
    apply encZ.basis.repr.injective
    ext x
    have hmat := congrFun (congrFun (congrArg Subtype.val hU_log) x) (.inr q0)
    rw [inducedLogicalSymplectic_apply, coe_inducedLogicalFromSymplectic, hEqAut,
      LinearMap.toMatrix_apply] at hmat
    simp only [LinearEquiv.coe_coe] at hmat
    change (encZ.basis.repr (logicalSymplecticEquiv C _ (encZ.basis (.inr q0)))) x =
      (encZ.basis.repr (encZ.basis (.inl q0))) x
    rw [hmat, encZ.basis.repr_self, Finsupp.single_apply]
    cases x with
    | inl i => simp [H0, H0Mat, eq_comm]
    | inr i => simp [H0, H0Mat]
  have hinl_mem : encZ.basis (.inl q0) ∈ pureZLagrangian C := by
    rw [← himg]
    exact pureZLagrangian_invariant_of_perm C σ hσ_mem _ (hencZ q0)
  have hzero : logicalSymplecticForm C (encZ.basis (.inl q0)) (encZ.basis (.inr q0)) = 0 :=
    isotropic_pureZLagrangian C _ hinl_mem _ (hencZ q0)
  have hone : logicalSymplecticForm C (encZ.basis (.inl q0)) (encZ.basis (.inr q0)) = 1 := by
    have hJ := congrFun (congrFun encZ.toMatrix_eq_J (.inl q0)) (.inr q0)
    rw [LinearMap.BilinForm.toMatrix_apply] at hJ
    have hneg1 : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
      ext i j; simp [Matrix.neg_apply]
    simpa [Matrix.J, Matrix.fromBlocks_apply₁₂, hneg1, Matrix.one_apply] using hJ
  rw [hzero] at hone
  revert hone; decide

end PermutationLemma

/-! ### 4. Equivalent Code `conjCode` and Theorem 2 (Code Automorphism No-Go) -/

section TheoremTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def cliffordConjPauliHom (V : CliffordGroup ι) : PauliOp ι →* PauliOp ι where
  toFun := cliffordConjPauli V
  map_one' := cliffordConjPauli_one_right V
  map_mul' := cliffordConjPauli_mul_right V

/-- Equivalent stabilizer code $V^\dagger \mathcal{S} V$ obtained by conjugating the stabilizer
group of `C` by a physical Clifford unitary `V` (`main.tex:553`). -/
def conjCode (V : CliffordGroup ι) (C : StabilizerCode ι) : StabilizerCode ι where
  stabilizer := C.stabilizer.map (cliffordConjPauliHom V⁻¹)
  comm_stabilizer := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact (cliffordConjPauli_commute_iff V⁻¹ P Q).mpr (C.comm_stabilizer hP hQ)
  negOne_notMem := by
    rintro ⟨P, hP, hPeq⟩
    have h1 : P = PauliOp.negOne := by
      have := congrArg (cliffordConjPauli V) hPeq
      simpa [cliffordConjPauliHom] using this
    exact C.negOne_notMem (h1 ▸ hP)

/-- Membership in `(conjCode V C).stabilizer`. -/
theorem mem_stabilizer_conjCode (V : CliffordGroup ι) (C : StabilizerCode ι) (P : PauliOp ι) :
    P ∈ (conjCode V C).stabilizer ↔ cliffordConjPauli V P ∈ C.stabilizer := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    simpa [cliffordConjPauliHom] using hQ
  · intro hP
    exact ⟨cliffordConjPauli V P, hP, by simp [cliffordConjPauliHom]⟩

/-- Membership in `(conjCode V C).symplecticSubspace`. -/
theorem mem_symplecticSubspace_conjCode (V : CliffordGroup ι) (C : StabilizerCode ι)
    (v : ι → ZMod 2 × ZMod 2) :
    v ∈ (conjCode V C).symplecticSubspace ↔
      symplecticAction (cliffordToSymplectic V) v ∈ C.symplecticSubspace := by
  rw [StabilizerCode.mem_symplecticSubspace_iff, StabilizerCode.mem_symplecticSubspace_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rw [symplecticAction_cliffordToSymplectic]
    exact ⟨cliffordConjPauli V P, (mem_stabilizer_conjCode V C P).mp hP, rfl⟩
  · rintro ⟨Q, hQ, hQv⟩
    refine ⟨cliffordConjPauli V⁻¹ Q, (mem_stabilizer_conjCode V C _).mpr (by simpa using hQ), ?_⟩
    rw [← symplecticAction_cliffordToSymplectic, map_inv, hQv, ← symplecticAction_mul,
      inv_mul_cancel, symplecticAction_one]

/-- Conjugating a stabilizer code by a Clifford unitary preserves `numLogicalQubits`. -/
theorem numLogicalQubits_conjCode (V : CliffordGroup ι) (C : StabilizerCode ι) :
    (conjCode V C).numLogicalQubits = C.numLogicalQubits := by
  rw [StabilizerCode.numLogicalQubits_def, StabilizerCode.numLogicalQubits_def]
  let eS : (conjCode V C).symplecticSubspace ≃ₗ[ZMod 2] C.symplecticSubspace :=
    { toFun := fun v ↦ ⟨symplecticAction (cliffordToSymplectic V) v.1,
        (mem_symplecticSubspace_conjCode V C v.1).mp v.2⟩
      invFun := fun w ↦ ⟨symplecticAction (cliffordToSymplectic V⁻¹) w.1,
        (mem_symplecticSubspace_conjCode V C _).mpr (by
          rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
          exact w.2)⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by apply Subtype.ext; exact map_smul _ _ _
      left_inv := fun v ↦ by
        apply Subtype.ext
        dsimp only
        rw [← symplecticAction_mul, ← map_mul, inv_mul_cancel, map_one, symplecticAction_one]
      right_inv := fun w ↦ by
        apply Subtype.ext
        dsimp only
        rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one] }
  rw [eS.finrank_eq]

private lemma mem_symplecticOrtho_conjCode (V : CliffordGroup ι) (C : StabilizerCode ι)
    (v : ι → ZMod 2 × ZMod 2) :
    v ∈ symplecticOrtho (conjCode V C) ↔
      symplecticAction (cliffordToSymplectic V) v ∈ symplecticOrtho C := by
  constructor
  · intro hv w hw
    have hw' : symplecticAction (cliffordToSymplectic V⁻¹) w ∈ (conjCode V C).symplecticSubspace :=
      (mem_symplecticSubspace_conjCode V C _).mpr (by
        rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
        exact hw)
    have h0 := hv _ hw'
    rw [PauliOp.symplecticBilin_apply] at h0 ⊢
    have hact := symplecticInner_symplecticAction (cliffordToSymplectic V)
      (symplecticAction (cliffordToSymplectic V⁻¹) w) v
    rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one] at hact
    rw [hact]
    exact h0
  · intro hv w hw
    have hw' := (mem_symplecticSubspace_conjCode V C w).mp hw
    have h0 := hv _ hw'
    rw [PauliOp.symplecticBilin_apply] at h0 ⊢
    rw [← symplecticInner_symplecticAction (cliffordToSymplectic V) w v]
    exact h0

private def conjLogicalEquiv (V : CliffordGroup ι) (C : StabilizerCode ι) :
    LogicalSymplecticSpace C ≃ₗ[ZMod 2] LogicalSymplecticSpace (conjCode V C) :=
  Submodule.Quotient.equiv (stabInOrtho C) (stabInOrtho (conjCode V C))
    { toFun := fun x ↦ ⟨symplecticAction (cliffordToSymplectic V⁻¹) x.1,
        (mem_symplecticOrtho_conjCode V C _).mpr (by
          rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
          exact x.2)⟩
      invFun := fun y ↦ ⟨symplecticAction (cliffordToSymplectic V) y.1,
        (mem_symplecticOrtho_conjCode V C y.1).mp y.2⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by apply Subtype.ext; exact map_smul _ _ _
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        rw [← symplecticAction_mul, ← map_mul, inv_mul_cancel, map_one, symplecticAction_one] }
    (by
      ext ⟨y, hyO⟩
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨⟨x, hxO⟩, hxS, hxy⟩
        have hval : symplecticAction (cliffordToSymplectic V⁻¹) x = y := congrArg Subtype.val hxy
        change y ∈ (conjCode V C).symplecticSubspace
        rw [← hval]
        exact (mem_symplecticSubspace_conjCode V C _).mpr (by
          rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
          exact hxS)
      · intro hyS
        refine ⟨⟨symplecticAction (cliffordToSymplectic V) y,
          (mem_symplecticOrtho_conjCode V C y).mp hyO⟩,
          (mem_symplecticSubspace_conjCode V C y).mp hyS, ?_⟩
        apply Subtype.ext
        change symplecticAction (cliffordToSymplectic V⁻¹)
          (symplecticAction (cliffordToSymplectic V) y) = y
        rw [← symplecticAction_mul, ← map_mul, inv_mul_cancel, map_one, symplecticAction_one])

private lemma conjLogicalEquiv_mk (V : CliffordGroup ι) (C : StabilizerCode ι)
    (x : symplecticOrtho C) (hx : symplecticAction (cliffordToSymplectic V⁻¹) x.1 ∈
      symplecticOrtho (conjCode V C)) :
    conjLogicalEquiv V C (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨symplecticAction (cliffordToSymplectic V⁻¹) x.1, hx⟩ := by
  rfl

/-- Transport of a `LogicalEncoding C` to the equivalent code `conjCode V C` (`main.tex:559`). -/
def conjLogicalEncoding (V : CliffordGroup ι) (C : StabilizerCode ι) (enc : LogicalEncoding C) :
    LogicalEncoding (conjCode V C) :=
  let eIdx : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits ≃
      Fin (conjCode V C).numLogicalQubits ⊕ Fin (conjCode V C).numLogicalQubits :=
    Equiv.sumCongr (finCongr (numLogicalQubits_conjCode V C).symm)
      (finCongr (numLogicalQubits_conjCode V C).symm)
  let b := (enc.basis.map (conjLogicalEquiv V C)).reindex eIdx
  { basis := b
    toMatrix_eq_J := by
      have hform : ∀ q r : LogicalSymplecticSpace C,
          logicalSymplecticForm (conjCode V C) (conjLogicalEquiv V C q) (conjLogicalEquiv V C r) =
            logicalSymplecticForm C q r := fun q r ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          induction r using Submodule.Quotient.induction_on with
          | H y =>
            change logicalSymplecticForm (conjCode V C)
              (Submodule.Quotient.mk ⟨symplecticAction (cliffordToSymplectic V⁻¹) x.1, _⟩)
              (Submodule.Quotient.mk ⟨symplecticAction (cliffordToSymplectic V⁻¹) y.1, _⟩) =
              logicalSymplecticForm C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
            rw [logicalSymplecticForm_mk, logicalSymplecticForm_mk]
            exact symplecticInner_symplecticAction (cliffordToSymplectic V⁻¹) x.1 y.1
      ext x y
      rw [LinearMap.BilinForm.toMatrix_apply]
      have hbx : b x = conjLogicalEquiv V C (enc.basis (eIdx.symm x)) := by
        simp [b, Module.Basis.reindex_apply, Module.Basis.map_apply]
      have hby : b y = conjLogicalEquiv V C (enc.basis (eIdx.symm y)) := by
        simp [b, Module.Basis.reindex_apply, Module.Basis.map_apply]
      rw [hbx, hby, hform]
      have hJ := congrFun (congrFun enc.toMatrix_eq_J (eIdx.symm x)) (eIdx.symm y)
      rw [LinearMap.BilinForm.toMatrix_apply] at hJ
      rw [hJ]
      have hneg1 : ∀ m, (-1 : Matrix (Fin m) (Fin m) (ZMod 2)) = 1 := fun m ↦ by
        ext i j; simp [Matrix.neg_apply]
      cases x <;> cases y <;> simp [eIdx, Matrix.J, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        hneg1, Matrix.one_apply, Fin.ext_iff] }

private lemma conj_logical_symplectic_eq (V : CliffordGroup ι) (C : StabilizerCode ι)
    (enc : LogicalEncoding C) (U : logicalCliffordSubgroup C) :
    have hU' : V⁻¹ * U.1 * V ∈ logicalCliffordSubgroup (conjCode V C) := by
      rw [mem_logicalCliffordSubgroup_iff]
      intro P hP
      rw [mem_stabilizer_conjCode] at hP ⊢
      rw [cliffordConjPauli_mul_left, cliffordConjPauli_mul_left, cliffordConjPauli_mul_inv]
      exact (mem_logicalCliffordSubgroup_iff.mp U.2) _ hP
    symplecticGroupCongr (finCongr (numLogicalQubits_conjCode V C))
      (inducedLogicalSymplectic (conjCode V C) (conjLogicalEncoding V C enc)
        ⟨V⁻¹ * U.1 * V, hU'⟩) =
      inducedLogicalSymplectic C enc U := by
  intro hU'
  let eC := conjLogicalEquiv V C
  let eIdx : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits ≃
      Fin (conjCode V C).numLogicalQubits ⊕ Fin (conjCode V C).numLogicalQubits :=
    Equiv.sumCongr (finCongr (numLogicalQubits_conjCode V C).symm)
      (finCongr (numLogicalQubits_conjCode V C).symm)
  have hintertwine : ∀ q : LogicalSymplecticSpace C,
      logicalSymplecticEquiv (conjCode V C)
        (logicalCliffordToSymplecticAut (conjCode V C) ⟨V⁻¹ * U.1 * V, hU'⟩) (eC q) =
      eC (logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C U) q) := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      have hx' : symplecticAction (cliffordToSymplectic V⁻¹) x.1 ∈
          symplecticOrtho (conjCode V C) :=
        (mem_symplecticOrtho_conjCode V C _).mpr (by
          rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
          exact x.2)
      have hUx' : symplecticAction (cliffordToSymplectic V⁻¹)
          (symplecticAction (logicalCliffordToSymplecticAut C U).1 x.1) ∈
          symplecticOrtho (conjCode V C) :=
        (mem_symplecticOrtho_conjCode V C _).mpr (by
          rw [← symplecticAction_mul, ← map_mul, mul_inv_cancel, map_one, symplecticAction_one]
          exact mem_symplecticOrtho_symplecticAction C (logicalCliffordToSymplecticAut C U) x)
      rw [show eC (Submodule.Quotient.mk x) = conjLogicalEquiv V C (Submodule.Quotient.mk x)
        from rfl, conjLogicalEquiv_mk V C x hx', logicalSymplecticEquiv_mk,
        logicalSymplecticEquiv_mk, show eC (Submodule.Quotient.mk _) =
        conjLogicalEquiv V C (Submodule.Quotient.mk _) from rfl,
        conjLogicalEquiv_mk V C _ hUx']
      congr 1
      apply Subtype.ext
      simp only [coe_logicalCliffordToSymplecticAut, map_mul, map_inv]
      rw [← symplecticAction_mul, ← symplecticAction_mul]
      congr 1
      group
  apply Subtype.ext
  ext x y
  rw [coe_symplecticGroupCongr, inducedLogicalSymplectic_apply, coe_inducedLogicalFromSymplectic,
    inducedLogicalSymplectic_apply, coe_inducedLogicalFromSymplectic,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have heSymm : (Equiv.sumCongr (finCongr (numLogicalQubits_conjCode V C))
      (finCongr (numLogicalQubits_conjCode V C))).symm = eIdx := by
    ext z; cases z <;> rfl
  rw [heSymm]
  have hby : (conjLogicalEncoding V C enc).basis (eIdx y) = eC (enc.basis y) := by
    simp only [conjLogicalEncoding, Module.Basis.reindex_apply, Module.Basis.map_apply, eIdx, eC]
    congr 2
    cases y <;> rfl
  change ((conjLogicalEncoding V C enc).basis.repr
    (logicalSymplecticEquiv (conjCode V C)
      (logicalCliffordToSymplecticAut (conjCode V C) ⟨V⁻¹ * U.1 * V, hU'⟩)
      ((conjLogicalEncoding V C enc).basis (eIdx y)))) (eIdx x) =
    (enc.basis.repr (logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C U) (enc.basis y))) x
  rw [hby, hintertwine]
  have hrepr : ∀ q : LogicalSymplecticSpace C,
      ((conjLogicalEncoding V C enc).basis.repr (eC q)) (eIdx x) = (enc.basis.repr q) x := by
    intro q
    simp only [conjLogicalEncoding, Module.Basis.repr_reindex_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, eIdx, eC]
    congr 1
    cases x <;> rfl
  exact hrepr _

/-- **No-go for the logical Bell gate via code automorphisms** (`main.tex:506-608`): no stabilizer
code encoding $k \ge 2$ logical qubits admits a code automorphism implementing the logical Bell
gate `embedBellSymplectic C.numLogicalQubits hk`. -/
theorem bell_gate_not_codeAutomorphism (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (hk : 2 ≤ C.numLogicalQubits) (U : logicalCliffordSubgroup C)
    (haut : IsCodeAutomorphism U.1) :
    inducedLogicalSymplectic C enc U ≠ embedBellSymplectic C.numLogicalQubits hk := by
  intro hBell
  -- Step 1: By Lemma 1, 5 divides the projective order N of U.
  let N := orderOf (cliffordToSymplectic U.1)
  have h5_dvd : 5 ∣ N := by
    have h1 := orderOf_inducedLogicalSymplectic_dvd_physicalSymplectic C enc U
    rwa [hBell, orderOf_embedBellSymplectic C.numLogicalQubits hk] at h1
  have hN_ne : N ≠ 0 := (orderOf_pos (cliffordToSymplectic U.1)).ne'
  -- Step 2: Take b = ordCompl[5] N, so 5 ∤ b and U' = U^b has projective order 5^a (a ≥ 1).
  let b := ordCompl[5] N
  let a := N.factorization 5
  have h5_prime : Nat.Prime 5 := by decide
  have hb_ndvd : ¬ 5 ∣ b := by
    have hcop := Nat.coprime_ordCompl h5_prime hN_ne
    exact h5_prime.coprime_iff_not_dvd.mp hcop
  have h5a_b : 5 ^ a * b = N := Nat.ordProj_mul_ordCompl_eq_self N 5
  let U' : logicalCliffordSubgroup C := U ^ b
  have hU'_aut : IsCodeAutomorphism U'.1 := by
    rw [← mem_automorphismCliffordSubgroup_iff]
    have hcoe : U'.1 = U.1 ^ b := SubmonoidClass.coe_pow U b
    rw [hcoe]
    exact automorphismCliffordSubgroup.pow_mem (mem_automorphismCliffordSubgroup_iff.mpr haut) b
  have hU'_ord : orderOf (cliffordToSymplectic U'.1) = 5 ^ a := by
    have hcoe : U'.1 = U.1 ^ b := SubmonoidClass.coe_pow U b
    rw [hcoe, map_pow, orderOf_pow' _ (Nat.pos_of_ne_zero (fun hb0 ↦ by
      rw [hb0, mul_zero] at h5a_b; exact hN_ne h5a_b.symm)).ne']
    have hgcd : Nat.gcd N b = b := Nat.gcd_eq_right ⟨5 ^ a, by rw [mul_comm]; exact h5a_b.symm⟩
    rw [hgcd]
    change N / b = 5 ^ a
    rw [← h5a_b, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (fun hb0 ↦ by
      rw [hb0, mul_zero] at h5a_b; exact hN_ne h5a_b.symm))]
  have hU'_log : inducedLogicalSymplectic C enc U' =
      (embedBellSymplectic C.numLogicalQubits hk) ^ b := by
    rw [map_pow, hBell]
  -- Step 3: Apply prime-power Lemma 6 to conjugate U' projectively to a qubit permutation σ.
  rcases isCodeAutomorphism_iff.mp hU'_aut with ⟨u, σ, hU'_eq⟩
  have hU'_ord' : orderOf (cliffordToSymplectic (transversalClifford u * qubitPermClifford σ)) =
      5 ^ a := by rw [← hU'_eq]; exact hU'_ord
  obtain ⟨v, hv⟩ := lemma_six_prime_power h5_prime (by omega) u σ hU'_ord'
  let V : CliffordGroup ι := transversalClifford v
  have hv' : cliffordToSymplectic (V⁻¹ * U'.1 * V) =
      cliffordToSymplectic (qubitPermClifford σ) := by
    rw [hU'_eq]; exact hv
  -- Step 4: Pass to the equivalent stabilizer code C' = conjCode V C where σ acts as BELL^b.
  let C' := conjCode V C
  let enc' := conjLogicalEncoding V C enc
  have hUnew_mem : V⁻¹ * U'.1 * V ∈ logicalCliffordSubgroup C' := by
    rw [mem_logicalCliffordSubgroup_iff]
    intro P hP
    rw [mem_stabilizer_conjCode] at hP ⊢
    rw [cliffordConjPauli_mul_left, cliffordConjPauli_mul_left, cliffordConjPauli_mul_inv]
    exact (mem_logicalCliffordSubgroup_iff.mp U'.2) _ hP
  let Unew : logicalCliffordSubgroup C' := ⟨V⁻¹ * U'.1 * V, hUnew_mem⟩
  have hσ_mem : cliffordToSymplectic (qubitPermClifford σ) ∈ symplecticCodeAut C' := by
    have hmem := (logicalCliffordToSymplecticAut C' Unew).2
    rw [coe_logicalCliffordToSymplecticAut, hv'] at hmem
    exact hmem
  have hEqAut : logicalCliffordToSymplecticAut C' Unew =
      ⟨cliffordToSymplectic (qubitPermClifford σ), hσ_mem⟩ := by
    apply Subtype.ext; rw [coe_logicalCliffordToSymplecticAut]; exact hv'
  have hUnew_log := conj_logical_symplectic_eq V C enc U'
  rw [hU'_log] at hUnew_log
  -- Step 5: Transport pureZLagrangian C' via enc'.basis.repr and finCongr to F_2^{2k}.
  let eK : Fin C'.numLogicalQubits ⊕ Fin C'.numLogicalQubits ≃
      Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits :=
    Equiv.sumCongr (finCongr (numLogicalQubits_conjCode V C))
      (finCongr (numLogicalQubits_conjCode V C))
  let coordEquiv : LogicalSymplecticSpace C' ≃ₗ[ZMod 2]
      (Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits → ZMod 2) :=
    enc'.basis.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eK.symm)
  let L : Submodule (ZMod 2) (Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits → ZMod 2) :=
    (pureZLagrangian C').map coordEquiv.toLinearMap
  have hdimL : Module.finrank (ZMod 2) L = C.numLogicalQubits := by
    rw [LinearEquiv.finrank_map_eq, finrank_pureZLagrangian C', numLogicalQubits_conjCode]
  have hisoL : ∀ x ∈ L, ∀ y ∈ L, stdSympForm x y = 0 := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    have h0 := isotropic_pureZLagrangian C' q₁ hq₁ q₂ hq₂
    -- Express logicalSymplecticForm C' q₁ q₂ via enc'.toMatrix_eq_J = J.
    have hbil : stdSympForm (coordEquiv q₁) (coordEquiv q₂) =
        logicalSymplecticForm C' q₁ q₂ := by
      have h1 := (enc'.basis.sum_repr q₁).symm
      have h2 := (enc'.basis.sum_repr q₂).symm
      have hform_sum : logicalSymplecticForm C' q₁ q₂ =
          ∑ a : Fin C'.numLogicalQubits ⊕ Fin C'.numLogicalQubits,
            ∑ c : Fin C'.numLogicalQubits ⊕ Fin C'.numLogicalQubits,
              enc'.basis.repr q₁ a * (Matrix.J (Fin C'.numLogicalQubits) (ZMod 2) a c *
                enc'.basis.repr q₂ c) := by
        conv_lhs => rw [h1]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        conv_lhs => rw [h2]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        have hJ := congrFun (congrFun enc'.toMatrix_eq_J a) c
        rw [LinearMap.BilinForm.toMatrix_apply] at hJ
        rw [hJ]; ring
      rw [hform_sum, stdSympForm_eq_sum]
      have hJsum : ∀ f g : Fin C'.numLogicalQubits ⊕ Fin C'.numLogicalQubits → ZMod 2,
          (∑ a, ∑ c, f a * (Matrix.J (Fin C'.numLogicalQubits) (ZMod 2) a c * g c)) =
            ∑ q : Fin C'.numLogicalQubits, (f (.inl q) * g (.inr q) + f (.inr q) * g (.inl q)) := by
        intro f g
        have hneg1 : (-1 : Matrix (Fin C'.numLogicalQubits) (Fin C'.numLogicalQubits) (ZMod 2)) =
            1 := by ext i j; simp [Matrix.neg_apply]
        rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_sum_type]
          simp only [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, hneg1,
            Matrix.one_apply, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
            zero_add]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_sum_type]
          simp only [Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hneg1,
            Matrix.one_apply, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
            add_zero]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hJsum]
      exact (Fintype.sum_equiv (finCongr (numLogicalQubits_conjCode V C)) _ _ fun q ↦ by
        simp [coordEquiv, eK, LinearEquiv.funCongrLeft_apply]).symm
    simp only [LinearEquiv.coe_coe]
    rw [hbil, h0]
  have hinvL : ∀ x ∈ L, ((embedBellSymplectic C.numLogicalQubits hk) ^ b).1 *ᵥ x ∈ L := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨logicalSymplecticEquiv C' ⟨cliffordToSymplectic (qubitPermClifford σ), hσ_mem⟩ q,
      pureZLagrangian_invariant_of_perm C' σ hσ_mem q hq, ?_⟩
    ext i
    rw [← hUnew_log]
    simp only [Matrix.mulVec, dotProduct]
    have heq_f : logicalSymplecticEquiv C' ⟨cliffordToSymplectic (qubitPermClifford σ), hσ_mem⟩ q =
        logicalSymplecticEquiv C' (logicalCliffordToSymplecticAut C' Unew) q := by rw [hEqAut]
    rw [heq_f]
    have hmul_coord :
        (enc'.basis.repr (logicalSymplecticEquiv C' (logicalCliffordToSymplecticAut C' Unew) q))
          (eK.symm i) =
        ∑ j : Fin C'.numLogicalQubits ⊕ Fin C'.numLogicalQubits,
          (inducedLogicalSymplectic C' enc' Unew).1 (eK.symm i) j * (enc'.basis.repr q) j := by
      rw [inducedLogicalSymplectic_apply, coe_inducedLogicalFromSymplectic]
      have hsum := (enc'.basis.sum_repr q).symm
      conv_lhs => rw [hsum]
      rw [map_sum, map_sum]
      change Finsupp.lapply (R := ZMod 2) (eK.symm i)
        (∑ j, enc'.basis.repr
          (logicalSymplecticEquiv C' _ (enc'.basis.repr q j • enc'.basis j))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.lapply_apply, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        LinearMap.toMatrix_apply, mul_comm]
      rfl
    apply Eq.symm
    change (∑ j : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits,
        (symplecticGroupCongr (finCongr (numLogicalQubits_conjCode V C))
          (inducedLogicalSymplectic C' enc' Unew)).1 i j * (enc'.basis.repr q) (eK.symm j)) =
      (enc'.basis.repr (logicalSymplecticEquiv C' (logicalCliffordToSymplecticAut C' Unew) q))
        (eK.symm i)
    rw [hmul_coord]
    refine (Fintype.sum_equiv eK _ _ fun j ↦ ?_).symm
    rw [coe_symplecticGroupCongr]
    change (inducedLogicalSymplectic C' enc' Unew).1 (eK.symm i) j * (enc'.basis.repr q) j =
      (inducedLogicalSymplectic C' enc' Unew).1 (eK.symm i) (eK.symm (eK j)) *
        (enc'.basis.repr q) (eK.symm (eK j))
    rw [eK.symm_apply_apply]
  exact no_invariant_lagrangian_embedBell_pow hk hb_ndvd L hisoL hdimL hinvL

/-- **Theorem 2** (`main.tex:264`): there exists no stabilizer code encoding multiple logical
qubits ($k \ge 2$) that admits the full logical Clifford group implemented using code
automorphisms. -/
theorem theorem_two_automorphism_nogo (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (hk : 2 ≤ C.numLogicalQubits) (G : Set (logicalCliffordSubgroup C))
    (haut : ∀ U ∈ G, IsCodeAutomorphism U.1) :
    ¬ ImplementsFullLogicalClifford C enc G := by
  intro hfull
  obtain ⟨⟨U, hUG⟩, hU_log⟩ := Set.mem_range.mp
    ((implementsFullLogicalClifford_iff C enc G).mp hfull ▸
      Set.mem_univ (embedBellSymplectic C.numLogicalQubits hk))
  exact bell_gate_not_codeAutomorphism C enc hk U (haut U hUG) hU_log

end TheoremTwo

/-! ### 5. Non-Vacuity and Formalization Notes Witnesses -/

section Witnesses

private def fourTwoTwoCSS : CSSCode (Fin 1) (Fin 1) (Fin 4) where
  hX := Matrix.of fun _ _ ↦ 1
  hZ := Matrix.of fun _ _ ↦ 1
  orth := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      Matrix.zero_apply, Fin.sum_univ_four]
    rfl

private lemma rank_allOnes_fin4 :
    (Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ZMod 2)).rank = 1 := by
  set M := Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ZMod 2)
  refine le_antisymm ((M.rank_le_card_height).trans (by simp)) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  rw [← Matrix.finrank_generatedBy, Submodule.finrank_eq_zero] at h0
  have hrow := M.row_mem_generatedBy 0
  rw [h0, Submodule.mem_bot] at hrow
  exact one_ne_zero (congrFun hrow 0)

/-- **Non-vacuity witness for Theorem 2**: the $[[4, 2, 2]]$ error-detecting CSS code
encodes `2` logical qubits (minimum distance `2`) and admits a nontrivial code automorphism
(qubit swap `0 ↔ 1`) acting nontrivially on its logical space. -/
theorem fourTwoTwo_nontrivial_codeAutomorphism :
    ∃ (C : StabilizerCode (Fin 4)) (enc : LogicalEncoding C) (U : logicalCliffordSubgroup C),
      2 ≤ C.numLogicalQubits ∧ C.minDist = 2 ∧
      IsCodeAutomorphism U.1 ∧ inducedLogicalSymplectic C enc U ≠ 1 := by
  let C := fourTwoTwoCSS.toStabilizerCode
  have hk : C.numLogicalQubits = 2 := by
    rw [fourTwoTwoCSS.numLogicalQubits_toStabilizerCode]
    simp [fourTwoTwoCSS, rank_allOnes_fin4]
  have hd : C.minDist = 2 := by
    have hkpos : 0 < C.numLogicalQubits := by omega
    have hle : C.minDist ≤ 2 := by
      simpa [C, fourTwoTwoCSS, rank_allOnes_fin4] using
        fourTwoTwoCSS.minDist_le_min_rank_add_one hkpos
    have hge : 2 ≤ C.minDist := by
      rw [fourTwoTwoCSS.minDist_toStabilizerCode hkpos, le_min_iff, CSSCode.distX_def,
        CSSCode.distZ_def]
      have hno1 : ∀ v : Fin 4 → ZMod 2, (∑ q : Fin 4, v q) = 0 → v ≠ 0 → 2 ≤ hammingNorm v := by
        decide
      obtain ⟨z₀, hz₀, hz₀_not⟩ := fourTwoTwoCSS.exists_mem_ker_HX_notMem_generatedBy_HZ hkpos
      obtain ⟨z, hz, hz_not, hwt⟩ := Nat.sInf_mem
        (s := {w | ∃ z, fourTwoTwoCSS.hX *ᵥ z = 0 ∧
          z ∉ fourTwoTwoCSS.hZ.generatedBy ∧ hammingNorm z = w})
        ⟨hammingNorm z₀, z₀, hz₀, hz₀_not, rfl⟩
      have hd' : 2 ≤ sInf {w | ∃ z, fourTwoTwoCSS.hX *ᵥ z = 0 ∧
          z ∉ fourTwoTwoCSS.hZ.generatedBy ∧ hammingNorm z = w} := by
        rw [← hwt]
        exact hno1 z (by simpa [fourTwoTwoCSS, Matrix.mulVec, dotProduct] using congrFun hz 0)
          fun h0 ↦ hz_not (h0 ▸ fourTwoTwoCSS.hZ.generatedBy.zero_mem)
      exact ⟨hd', hd'⟩
    omega
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hmem : qubitPermClifford σ ∈ logicalCliffordSubgroup C := by
    rw [mem_logicalCliffordSubgroup_iff]
    intro P hP
    rw [CSSCode.mem_stabilizer_toStabilizerCode_iff] at hP ⊢
    rw [cliffordConjPauli_qubitPermClifford]
    refine ⟨hP.1, ?_, ?_⟩
    · rcases Matrix.mem_generatedBy_iff.mp hP.2.1 with ⟨a, ha⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨a, ?_⟩
      ext q
      have hq := congrFun ha (σ⁻¹ q)
      simpa [fourTwoTwoCSS, Matrix.vecMul, dotProduct] using hq
    · rcases Matrix.mem_generatedBy_iff.mp hP.2.2 with ⟨a, ha⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨a, ?_⟩
      ext q
      have hq := congrFun ha (σ⁻¹ q)
      simpa [fourTwoTwoCSS, Matrix.vecMul, dotProduct] using hq
  obtain ⟨enc⟩ := nonempty_logicalEncoding C
  let U : logicalCliffordSubgroup C := ⟨qubitPermClifford σ, hmem⟩
  refine ⟨C, enc, U, by omega, hd, isCodeAutomorphism_iff.mpr ⟨1, σ, by simp [U]⟩, ?_⟩
  intro htriv
  let v : Fin 4 → ZMod 2 × ZMod 2 := fun q ↦ (if q = 1 ∨ q = 2 then 1 else 0, 0)
  have hvO : v ∈ symplecticOrtho C := by
    intro w hw
    rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hw
    rcases Matrix.mem_generatedBy_iff.mp hw.2 with ⟨cz, hcz⟩
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def]
    have hwz : ∀ q : Fin 4, (w q).2 = cz 0 := fun q ↦ by
      have := congrFun hcz q
      simpa [fourTwoTwoCSS, Matrix.vecMul, dotProduct, Fin.sum_univ_one] using this.symm
    simp only [v, mul_zero, zero_add, hwz, Fin.sum_univ_four]
    have h2 : cz 0 + cz 0 = 0 := CharTwo.add_self_eq_zero _
    simp [h2]
  have hact_eq : logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C U)
      (Submodule.Quotient.mk ⟨v, hvO⟩) = Submodule.Quotient.mk ⟨v, hvO⟩ := by
    have hM1 : (inducedLogicalSymplectic C enc U).1 = 1 := congrArg Subtype.val htriv
    rw [inducedLogicalSymplectic_apply, coe_inducedLogicalFromSymplectic] at hM1
    have hlin : (logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C U)).toLinearMap =
        LinearMap.id :=
      (LinearMap.toMatrix enc.basis enc.basis).injective (by rw [hM1, LinearMap.toMatrix_id])
    exact LinearMap.congr_fun hlin _
  rw [logicalSymplecticEquiv_mk] at hact_eq
  have hdiff : symplecticAction (logicalCliffordToSymplecticAut C U).1 v - v ∈
      C.symplecticSubspace := by
    have hq := (Submodule.Quotient.eq (stabInOrtho C)).mp hact_eq
    exact hq
  rw [coe_logicalCliffordToSymplecticAut, show U.1 = qubitPermClifford σ from rfl,
    symplecticAction_qubitPermClifford,
    CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hdiff
  rcases Matrix.mem_generatedBy_iff.mp hdiff.1 with ⟨cx, hcx⟩
  have h0 := congrFun hcx 0
  have h2 := congrFun hcx 2
  simp only [fourTwoTwoCSS, Matrix.vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    mul_one, Pi.sub_apply, Function.comp_apply, σ, Equiv.swap_inv, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
    v, Prod.fst_sub] at h0 h2
  have h0' : cx 0 = 1 := by simpa using h0
  have h2' : cx 0 = 0 := by simpa using h2
  rw [h0'] at h2'; revert h2'; decide

/-- **Formalization Note witness for Lemma 6** (`main.tex:521, 529`): the $5$-local automorphism
`U = (H ⊗ I ⊗ I ⊗ I ⊗ I) * (0 1 2 3 4)` on `Fin 5` satisfies the literal definition of a $5$-local
automorphism (all permutation cycles have order $5$ and no qubit is fixed), yet has projective
order $10$ (not $5$) and is NOT conjugate by any transversal Clifford gadget to any physical qubit
permutation. This confirms that the prime-order hypothesis $\mathrm{ord}(U') = p$ used on line 529
is essential in Lemma 6. -/
theorem lemma_six_order_hyp_necessary :
    let σ : Equiv.Perm (Fin 5) := Equiv.addRight (1 : Fin 5)
    let u : Fin 5 → CliffordGroup (Fin 1) := fun q ↦ if q = 0 then hadamardClifford else 1
    let U : CliffordGroup (Fin 5) := transversalClifford u * qubitPermClifford σ
    IsPLocalAutomorphism 5 U ∧
    orderOf (cliffordToSymplectic U) = 10 ∧
    ∀ (v : Fin 5 → CliffordGroup (Fin 1)) (τ : Equiv.Perm (Fin 5)),
      cliffordToSymplectic ((transversalClifford v)⁻¹ * U * transversalClifford v) ≠
        cliffordToSymplectic (qubitPermClifford τ) := by
  intro σ u U
  have hσ_fix : ∀ q : Fin 5, σ q ≠ q := by decide
  have hσ5 : σ ^ 5 = 1 := by decide
  have hσ_cyc : ∀ q : Fin 5, orderOf (σ.cycleOf q) = 5 := by
    intro q
    have hne : σ.cycleOf q ≠ 1 := by
      intro h1; exact hσ_fix q ((Equiv.Perm.cycleOf_eq_one_iff σ).mp h1)
    have hdvd : orderOf (σ.cycleOf q) ∣ 5 :=
      dvd_trans (Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ q) (orderOf_dvd_of_pow_eq_one hσ5)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h5
  have hploc : IsPLocalAutomorphism 5 U :=
    isPLocalAutomorphism_iff.mpr
      ⟨u, σ, rfl, fun q ↦ Or.inr (hσ_cyc q), fun q hq ↦ absurd hq (hσ_fix q)⟩
  have hinv : ∀ r : Fin 5, σ⁻¹ r = r - 1 := by decide
  have hcyc_all : ∀ q : Fin 5, cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ 5 q = sympH := by
    intro q
    simp only [cycleProd_succ, cycleProd_zero, hinv, u]
    have h0 : (0 : Fin 5) - 1 = 4 := by decide
    have h4 : (4 : Fin 5) - 1 = 3 := by decide
    have h3 : (3 : Fin 5) - 1 = 2 := by decide
    have h2 : (2 : Fin 5) - 1 = 1 := by decide
    fin_cases q <;> simp [h0, h4, h3, h2, cliffordToSymplectic_hadamard]
  have hcyc0 : cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ 5 0 = sympH := hcyc_all 0
  have hU10 : cliffordToSymplectic U ^ 10 = 1 := by
    rw [← map_pow]
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    let vec := (pauliSymplecticEquiv (Fin 5)).symm (Pi.single j 1)
    have hveq : pauliSymplecticEquiv (Fin 5) vec = Pi.single j 1 :=
      (pauliSymplecticEquiv (Fin 5)).apply_symm_apply _
    rw [← hveq, ← pauliSymplecticEquiv_symplecticAction, Submonoid.coe_one, Matrix.one_mulVec]
    congr 1
    funext q
    rw [symplecticAction_automorphism_pow]
    have hper5 : (σ⁻¹ ^ 5) q = q := by revert q; decide
    have hper10 : (σ⁻¹ ^ 10) q = q := by revert q; decide
    have hc10 : cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ 10 q = 1 := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, cycleProd_mul_period _ σ hper5 2, hcyc_all q]
      have hH2 := pow_orderOf_eq_one sympH
      rwa [orderOf_sympH] at hH2
    rw [hper10, hc10, symplecticAction_one]
  have hU5_ne : cliffordToSymplectic U ^ 5 ≠ 1 := by
    intro h5
    rw [← map_pow] at h5
    have hcyc1 := (pow_eq_one_of_cliffordToSymplectic_aut_pow_eq_one u σ h5).2 0
    rw [hcyc0] at hcyc1
    have hord := orderOf_sympH
    rw [hcyc1, orderOf_one] at hord
    omega
  have hU2_ne : cliffordToSymplectic U ^ 2 ≠ 1 := by
    intro h2
    rw [← map_pow] at h2
    have hσ2 := (pow_eq_one_of_cliffordToSymplectic_aut_pow_eq_one u σ h2).1
    revert hσ2; decide
  have hord10 : orderOf (cliffordToSymplectic U) = 10 := by
    have hdvd : orderOf (cliffordToSymplectic U) ∣ 10 := orderOf_dvd_of_pow_eq_one hU10
    have hpos : 0 < orderOf (cliffordToSymplectic U) := orderOf_pos _
    have hle : orderOf (cliffordToSymplectic U) ≤ 10 := Nat.le_of_dvd (by omega) hdvd
    have hnot_dvd5 : ¬ orderOf (cliffordToSymplectic U) ∣ 5 := fun h ↦
      hU5_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot_dvd2 : ¬ orderOf (cliffordToSymplectic U) ∣ 2 := fun h ↦
      hU2_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    interval_cases h : orderOf (cliffordToSymplectic U) <;> simp_all
  refine ⟨hploc, hord10, fun v τ hconj ↦ ?_⟩
  -- Conjugation preserves order, so τ would have order 10 in S_5, which is impossible.
  have hord_conj : orderOf (cliffordToSymplectic (qubitPermClifford τ)) = 10 := by
    rw [← hconj, map_mul, map_mul, map_inv]
    have hinv' : (cliffordToSymplectic (transversalClifford v))⁻¹ * cliffordToSymplectic U *
        cliffordToSymplectic (transversalClifford v) =
        MulAut.conj (cliffordToSymplectic (transversalClifford v))⁻¹ (cliffordToSymplectic U) := by
      simp
    rw [hinv', MulEquiv.orderOf_eq, hord10]
  have hτ_ord10 : τ ^ 10 = 1 ∧ τ ^ 5 ≠ 1 ∧ τ ^ 2 ≠ 1 := by
    refine ⟨?_, ?_, ?_⟩
    · have h10 : cliffordToSymplectic ((qubitPermClifford τ) ^ 10) = 1 := by
        rw [map_pow, ← hord_conj, pow_orderOf_eq_one]
      have h10' : cliffordToSymplectic ((transversalClifford (1 : Fin 5 → CliffordGroup (Fin 1)) *
          qubitPermClifford τ) ^ 10) = 1 := by simpa using h10
      exact (pow_eq_one_of_cliffordToSymplectic_aut_pow_eq_one 1 τ h10').1
    · intro h5
      have : cliffordToSymplectic (qubitPermClifford τ) ^ 5 = 1 := by
        rw [← map_pow, ← map_pow, h5, map_one, map_one]
      have hd := orderOf_dvd_of_pow_eq_one this
      rw [hord_conj] at hd; omega
    · intro h2
      have : cliffordToSymplectic (qubitPermClifford τ) ^ 2 = 1 := by
        rw [← map_pow, ← map_pow, h2, map_one, map_one]
      have hd := orderOf_dvd_of_pow_eq_one this
      rw [hord_conj] at hd; omega
  -- In S_5, every cycle length is ≤ 5 and divides 10; if any cycle has length 5, τ is a 5-cycle
  -- so τ^5 = 1, otherwise every cycle has length 1 or 2 so τ^2 = 1.
  obtain ⟨hτ10, hτ5, hτ2⟩ := hτ_ord10
  have hτ_ord : orderOf τ = 10 := by
    have hdvd : orderOf τ ∣ 10 := orderOf_dvd_of_pow_eq_one hτ10
    have hpos : 0 < orderOf τ := orderOf_pos τ
    have hle : orderOf τ ≤ 10 := Nat.le_of_dvd (by omega) hdvd
    have hnd5 : ¬ orderOf τ ∣ 5 := fun h ↦ hτ5 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd2 : ¬ orderOf τ ∣ 2 := fun h ↦ hτ2 (orderOf_dvd_iff_pow_eq_one.mp h)
    interval_cases h : orderOf τ <;> simp_all
  have hcyc_le : ∀ q : Fin 5, orderOf (τ.cycleOf q) ≤ 5 := fun q ↦ by
    by_cases hfix : τ q = q
    · have : τ.cycleOf q = 1 := (Equiv.Perm.cycleOf_eq_one_iff τ).mpr hfix
      rw [this, orderOf_one]; omega
    · have hcard := (Equiv.Perm.isCycle_cycleOf τ hfix).orderOf
      rw [hcard]
      exact (Finset.card_le_univ _).trans (by simp)
  by_cases hex5 : ∃ q : Fin 5, orderOf (τ.cycleOf q) = 5
  · obtain ⟨q₀, hq₀⟩ := hex5
    have hfix : τ q₀ ≠ q₀ := fun hf ↦ by
      rw [(Equiv.Perm.cycleOf_eq_one_iff τ).mpr hf, orderOf_one] at hq₀; omega
    have hsupp_card : (τ.cycleOf q₀).support.card = 5 := by
      rw [← (Equiv.Perm.isCycle_cycleOf τ hfix).orderOf, hq₀]
    have hsupp_univ : (τ.cycleOf q₀).support = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hsupp_card)
    have hτ_eq : τ = τ.cycleOf q₀ := by
      ext x
      have hx : x ∈ (τ.cycleOf q₀).support := hsupp_univ ▸ Finset.mem_univ x
      have hsame : τ.SameCycle q₀ x := (Equiv.Perm.mem_support_cycleOf_iff.mp hx).1
      simp only [Equiv.Perm.cycleOf_apply, hsame, ↓reduceIte]
    have h5 : τ ^ 5 = 1 := by
      rw [hτ_eq]
      simpa [hq₀] using pow_orderOf_eq_one (τ.cycleOf q₀)
    exact hτ5 h5
  · apply hτ2
    ext q
    have hdvd : orderOf (τ.cycleOf q) ∣ 10 := by
      rw [← hτ_ord]; exact Equiv.Perm.orderOf_cycleOf_dvd_orderOf τ q
    have hle5 := hcyc_le q
    have hne5 : orderOf (τ.cycleOf q) ≠ 5 := fun h ↦ hex5 ⟨q, h⟩
    have hpos : 0 < orderOf (τ.cycleOf q) := orderOf_pos _
    have hdv2 : orderOf (τ.cycleOf q) ∣ 2 := by
      interval_cases h : orderOf (τ.cycleOf q) <;> simp_all
    have hpow2 : (τ.cycleOf q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdv2
    have happly : (τ ^ 2) q = ((τ.cycleOf q) ^ 2) q := by
      simp
    rw [happly, hpow2]

/-- **Formalization Note witness for line 506** (`main.tex:506`): an automorphism `U` of order
`25 = 5 * 5` raised to the `m = 5`-th power yields an order-`5` automorphism `U' = U^5`, whereas
`M_BELL ^ 5 = 1` (trivial logical action). Replacing `m = ord(U) / 5` by `b = ordCompl[5] (ord U)`
(as in `bell_gate_not_codeAutomorphism`) keeps `5 ∤ b` and yields projective order `5^a`,
which is handled by `lemma_six_prime_power`. -/
theorem order_25_power_trivial_witness :
    let σ : Equiv.Perm (Fin 25) := Equiv.addRight (1 : Fin 25)
    let U : CliffordGroup (Fin 25) := qubitPermClifford σ
    IsCodeAutomorphism U ∧
    orderOf (cliffordToSymplectic U) = 5 * 5 ∧
    orderOf (cliffordToSymplectic (U ^ 5)) = 5 ∧
    (embedBellSymplectic 2 (le_refl 2)) ^ 5 = 1 := by
  intro σ U
  have hσ25 : σ ^ 25 = 1 := by decide
  have hσ5_ne : σ ^ 5 ≠ 1 := by decide
  have hord25 : orderOf (cliffordToSymplectic U) = 25 := by
    have hU25 : cliffordToSymplectic U ^ 25 = 1 := by
      rw [← map_pow, ← map_pow, hσ25, map_one, map_one]
    have hU5_ne : cliffordToSymplectic U ^ 5 ≠ 1 := by
      intro h5
      rw [← map_pow] at h5
      have h5' : cliffordToSymplectic ((transversalClifford (1 : Fin 25 → CliffordGroup (Fin 1)) *
          qubitPermClifford σ) ^ 5) = 1 := by simpa [U] using h5
      exact hσ5_ne (pow_eq_one_of_cliffordToSymplectic_aut_pow_eq_one 1 σ h5').1
    have hdvd : orderOf (cliffordToSymplectic U) ∣ 25 := orderOf_dvd_of_pow_eq_one hU25
    have hpos : 0 < orderOf (cliffordToSymplectic U) := orderOf_pos _
    have hle : orderOf (cliffordToSymplectic U) ≤ 25 := Nat.le_of_dvd (by omega) hdvd
    have hnd5 : ¬ orderOf (cliffordToSymplectic U) ∣ 5 := fun h ↦
      hU5_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    interval_cases h : orderOf (cliffordToSymplectic U) <;> simp_all
  refine ⟨isCodeAutomorphism_iff.mpr ⟨1, σ, by simp [U]⟩, hord25, ?_, ?_⟩
  · rw [map_pow, orderOf_pow' _ (by omega : (5 : ℕ) ≠ 0), hord25]
    norm_num
  · have := pow_orderOf_eq_one (embedBellSymplectic 2 (le_refl 2))
    rwa [orderOf_embedBellSymplectic 2 (le_refl 2)] at this

end Witnesses

end Papers.arxiv_2602_13395
