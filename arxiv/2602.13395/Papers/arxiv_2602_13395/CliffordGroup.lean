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

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2602_13395.SymplecticGeometry

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Clifford Group, Projective Isomorphism, and Single-Qubit Examples

This module defines the multi-qubit Clifford group $\mathrm{Cl}_n$ as the normalizer of
`InformationTheory.Coding.PauliOp` inside `Matrix.unitaryGroup (ι → ZMod 2) ℂ`, constructs the
surjective symplectic representation $\mathrm{Cl}_n \to \mathrm{Sp}(2n, 2)$ with kernel
$U(1) \cdot \mathcal{P}_n$, establishes the isomorphism
$\mathrm{Proj\ Cl}_n \cong \mathrm{Sp}(2n, 2)$, and verifies the single-qubit examples $H$, $S$,
$HS$ and order classification $\{1, 2, 3\}$ from §II.B of Aranya Chakraborty and Daniel Gottesman,
*"No-Go Theorem on Fault Tolerant Gadgets for Multiple Logical Qubits"* (`arXiv:2602.13395`).

## Main definitions

* `Papers.arxiv_2602_13395.CliffordGroup`: normalizer of `PauliOp ι` in `unitaryGroup`.
* `Papers.arxiv_2602_13395.cliffordConjPauli`: conjugation action of `CliffordGroup ι` on
  `PauliOp ι`.
* `Papers.arxiv_2602_13395.cliffordToSymplectic`: homomorphism
  `CliffordGroup ι →* Matrix.symplecticGroup ι (ZMod 2)`.
* `Papers.arxiv_2602_13395.ProjectiveCliffordGroup`,
  `Papers.arxiv_2602_13395.projectiveCliffordEquivSymplectic`: projective Clifford group and its
  canonical isomorphism with `Matrix.symplecticGroup ι (ZMod 2)`.
* `Papers.arxiv_2602_13395.hadamardClifford`, `Papers.arxiv_2602_13395.phaseClifford`,
  `Papers.arxiv_2602_13395.sympH`, `Papers.arxiv_2602_13395.sympS`.

## Main results

* `Papers.arxiv_2602_13395.cliffordToSymplectic_surjective`: surjectivity onto `Sp(2n, 2)`.
* `Papers.arxiv_2602_13395.mem_ker_cliffordToSymplectic_iff`: exact kernel
  $U(1) \cdot \mathcal{P}_n$.
* `Papers.arxiv_2602_13395.cliffordToSymplectic_hadamard`,
  `Papers.arxiv_2602_13395.cliffordToSymplectic_phase`,
  `Papers.arxiv_2602_13395.orderOf_symplectic_fin_one_mem`.
-/

public section

noncomputable section

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2602_13395

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod4_cases' (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

section CliffordGroupDef

private lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup (ι → ZMod 2) ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup (ι → ZMod 2) ℂ) : U.1ᴴ * U.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

/-- The multi-qubit Clifford group $\mathrm{Cl}_n$ on qubit index set `ι`: the normalizer of
the Pauli group `PauliOp ι` inside `Matrix.unitaryGroup (ι → ZMod 2) ℂ` (§II.B, Eq. (113)). -/
def CliffordGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ) where
  carrier := { U | ∀ P : PauliOp ι, ∃ Q : PauliOp ι, U.1 * P.toMatrix * U.1ᴴ = Q.toMatrix }
  one_mem' P := ⟨P, by simp⟩
  mul_mem' {U V} hU hV P := by
    obtain ⟨Q, hQ⟩ := hV P
    obtain ⟨R, hR⟩ := hU Q
    refine ⟨R, ?_⟩
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc U.1 * V.1 * P.toMatrix * (V.1ᴴ * U.1ᴴ)
        = U.1 * (V.1 * P.toMatrix * V.1ᴴ) * U.1ᴴ := by simp [Matrix.mul_assoc]
      _ = U.1 * Q.toMatrix * U.1ᴴ := by rw [hQ]
      _ = R.toMatrix := hR
  inv_mem' {U} hU Q := by
    let f : PauliOp ι → PauliOp ι := fun P ↦ (hU P).choose
    have hf_spec : ∀ P : PauliOp ι, U.1 * P.toMatrix * U.1ᴴ = (f P).toMatrix :=
      fun P ↦ (hU P).choose_spec
    have hU'U : U.1ᴴ * U.1 = 1 := unitary_conjTranspose_mul U
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ h12
      apply PauliOp.toMatrix_injective
      have hmat : U.1 * P₁.toMatrix * U.1ᴴ = U.1 * P₂.toMatrix * U.1ᴴ := by
        rw [hf_spec P₁, hf_spec P₂, h12]
      calc P₁.toMatrix
          = (U.1ᴴ * U.1) * P₁.toMatrix * (U.1ᴴ * U.1) := by rw [hU'U]; simp
        _ = U.1ᴴ * (U.1 * P₁.toMatrix * U.1ᴴ) * U.1 := by simp [Matrix.mul_assoc]
        _ = U.1ᴴ * (U.1 * P₂.toMatrix * U.1ᴴ) * U.1 := by rw [hmat]
        _ = (U.1ᴴ * U.1) * P₂.toMatrix * (U.1ᴴ * U.1) := by simp [Matrix.mul_assoc]
        _ = P₂.toMatrix := by rw [hU'U]; simp
    obtain ⟨P, hP⟩ := (Finite.injective_iff_surjective.mp hf_inj) Q
    refine ⟨P, ?_⟩
    have hinv_coe : ((U⁻¹ : Matrix.unitaryGroup (ι → ZMod 2) ℂ) : Matrix _ _ ℂ) = U.1ᴴ := rfl
    rw [hinv_coe, Matrix.conjTranspose_conjTranspose, ← hP, ← hf_spec P]
    calc U.1ᴴ * (U.1 * P.toMatrix * U.1ᴴ) * U.1
        = (U.1ᴴ * U.1) * P.toMatrix * (U.1ᴴ * U.1) := by simp [Matrix.mul_assoc]
      _ = P.toMatrix := by rw [hU'U]; simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership characterization for `CliffordGroup ι`. -/
theorem mem_cliffordGroup_iff {U : Matrix.unitaryGroup (ι → ZMod 2) ℂ} :
    U ∈ CliffordGroup ι ↔
      ∀ P : PauliOp ι, ∃ Q : PauliOp ι, U.1 * P.toMatrix * U.1ᴴ = Q.toMatrix :=
  Iff.rfl

/-- Conjugation action of a Clifford unitary `U : CliffordGroup ι` on `PauliOp ι`: the unique
Pauli operator `Q` with `U P Uᴴ = Q`. -/
def cliffordConjPauli (U : CliffordGroup ι) (P : PauliOp ι) : PauliOp ι :=
  (U.2 P).choose

theorem cliffordConjPauli_toMatrix (U : CliffordGroup ι) (P : PauliOp ι) :
    (cliffordConjPauli U P).toMatrix = U.1.1 * P.toMatrix * U.1.1ᴴ :=
  (U.2 P).choose_spec.symm

theorem cliffordConjPauli_eq_iff (U : CliffordGroup ι) (P Q : PauliOp ι) :
    cliffordConjPauli U P = Q ↔ U.1.1 * P.toMatrix * U.1.1ᴴ = Q.toMatrix := by
  constructor
  · rintro rfl; exact (cliffordConjPauli_toMatrix U P).symm
  · intro h
    apply PauliOp.toMatrix_injective
    rw [cliffordConjPauli_toMatrix, h]

@[simp]
theorem cliffordConjPauli_one_right (U : CliffordGroup ι) :
    cliffordConjPauli U 1 = 1 := by
  rw [cliffordConjPauli_eq_iff, PauliOp.toMatrix_one, Matrix.mul_one]
  exact unitary_mul_conjTranspose U.1

@[simp]
theorem cliffordConjPauli_mul_right (U : CliffordGroup ι) (P Q : PauliOp ι) :
    cliffordConjPauli U (P * Q) = cliffordConjPauli U P * cliffordConjPauli U Q := by
  apply PauliOp.toMatrix_injective
  rw [PauliOp.toMatrix_mul, cliffordConjPauli_toMatrix, cliffordConjPauli_toMatrix,
    cliffordConjPauli_toMatrix, PauliOp.toMatrix_mul]
  have hU'U : U.1.1ᴴ * U.1.1 = 1 := unitary_conjTranspose_mul U.1
  calc U.1.1 * (P.toMatrix * Q.toMatrix) * U.1.1ᴴ
      = U.1.1 * P.toMatrix * (U.1.1ᴴ * U.1.1) * Q.toMatrix * U.1.1ᴴ := by
        rw [hU'U]; simp [Matrix.mul_assoc]
    _ = (U.1.1 * P.toMatrix * U.1.1ᴴ) * (U.1.1 * Q.toMatrix * U.1.1ᴴ) := by
        simp [Matrix.mul_assoc]

@[simp]
theorem cliffordConjPauli_one_left (P : PauliOp ι) :
    cliffordConjPauli (1 : CliffordGroup ι) P = P := by
  rw [cliffordConjPauli_eq_iff]; simp

@[simp]
theorem cliffordConjPauli_mul_left (U V : CliffordGroup ι) (P : PauliOp ι) :
    cliffordConjPauli (U * V) P = cliffordConjPauli U (cliffordConjPauli V P) := by
  apply PauliOp.toMatrix_injective
  rw [cliffordConjPauli_toMatrix, cliffordConjPauli_toMatrix, cliffordConjPauli_toMatrix]
  change (U.1.1 * V.1.1) * P.toMatrix * (U.1.1 * V.1.1)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

@[simp]
theorem cliffordConjPauli_inv_mul (U : CliffordGroup ι) (P : PauliOp ι) :
    cliffordConjPauli U⁻¹ (cliffordConjPauli U P) = P := by
  rw [← cliffordConjPauli_mul_left, inv_mul_cancel, cliffordConjPauli_one_left]

@[simp]
theorem cliffordConjPauli_mul_inv (U : CliffordGroup ι) (P : PauliOp ι) :
    cliffordConjPauli U (cliffordConjPauli U⁻¹ P) = P := by
  rw [← cliffordConjPauli_mul_left, mul_inv_cancel, cliffordConjPauli_one_left]

@[simp]
theorem cliffordConjPauli_negOne (U : CliffordGroup ι) :
    cliffordConjPauli U PauliOp.negOne = PauliOp.negOne := by
  rw [cliffordConjPauli_eq_iff, PauliOp.toMatrix_negOne]
  simp [unitary_mul_conjTranspose U.1]

@[simp]
theorem cliffordConjPauli_phase (U : CliffordGroup ι) (α : ZMod 4) :
    cliffordConjPauli U ⟨α, 0, 0⟩ = ⟨α, 0, 0⟩ := by
  rw [cliffordConjPauli_eq_iff]
  have hmat : (PauliOp.mk (ι := ι) α 0 0).toMatrix = (Complex.I ^ α.val) • (1 : Matrix _ _ ℂ) := by
    ext u v
    by_cases huv : u = v <;> simp [PauliOp.toMatrix_apply, huv]
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose U.1]

theorem cliffordConjPauli_commute_iff (U : CliffordGroup ι) (P Q : PauliOp ι) :
    Commute (cliffordConjPauli U P) (cliffordConjPauli U Q) ↔ Commute P Q := by
  constructor
  · intro h
    have := congrArg (cliffordConjPauli U⁻¹) h.eq
    simpa [cliffordConjPauli_mul_right, cliffordConjPauli_inv_mul, commute_iff_eq] using this
  · intro h
    rw [commute_iff_eq, ← cliffordConjPauli_mul_right, h.eq, cliffordConjPauli_mul_right]

private def basisPauli (j : ι ⊕ ι) : PauliOp ι :=
  match j with
  | .inl q => PauliOp.pauliX (Pi.single q 1)
  | .inr q => PauliOp.pauliZ (Pi.single q 1)

omit [Fintype ι] in
private lemma pauliSymplecticEquiv_basisPauli (j : ι ⊕ ι) :
    pauliSymplecticEquiv ι (basisPauli j).symplecticVec = Pi.single j 1 := by
  cases j with
  | inl q =>
    ext x; cases x <;> simp [basisPauli, Pi.single_apply]
  | inr q =>
    ext x; cases x <;> simp [basisPauli, Pi.single_apply]

private lemma symplecticVec_cliffordConjPauli_eq_of_symplecticVec_eq (U : CliffordGroup ι)
    {P Q : PauliOp ι} (hPQ : P.symplecticVec = Q.symplecticVec) :
    (cliffordConjPauli U P).symplecticVec = (cliffordConjPauli U Q).symplecticVec := by
  have hx : P.xVec = Q.xVec := funext fun q ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hPQ q)
  have hz : P.zVec = Q.zVec := funext fun q ↦ by
    simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hPQ q)
  have hrel : P = PauliOp.mk (P.phase - Q.phase) 0 0 * Q := by
    ext <;> simp [hx, hz]
  rw [hrel, cliffordConjPauli_mul_right, cliffordConjPauli_phase, PauliOp.symplecticVec_mul]
  ext q <;> simp

private lemma cliffordConjPauli_symplecticVec_linear (U : CliffordGroup ι) (P : PauliOp ι) :
    pauliSymplecticEquiv ι (cliffordConjPauli U P).symplecticVec =
      (Matrix.of fun i j ↦
        pauliSymplecticEquiv ι (cliffordConjPauli U (basisPauli j)).symplecticVec i) *ᵥ
        pauliSymplecticEquiv ι P.symplecticVec := by
  classical
  have hprod : ∀ (s : Finset (ι ⊕ ι)) (c : ι ⊕ ι → ZMod 2),
      ∃ α : ZMod 4,
        pauliSymplecticEquiv ι (cliffordConjPauli U (PauliOp.mk α
          (fun q ↦ if .inl q ∈ s then c (.inl q) else 0)
          (fun q ↦ if .inr q ∈ s then c (.inr q) else 0))).symplecticVec =
        ∑ j ∈ s, c j •
          pauliSymplecticEquiv ι (cliffordConjPauli U (basisPauli j)).symplecticVec := by
    intro s c
    induction s using Finset.induction with
    | empty =>
      refine ⟨0, ?_⟩
      have h1 : PauliOp.mk (ι := ι) 0
          (fun q ↦ if Sum.inl q ∈ (∅ : Finset (ι ⊕ ι)) then c (Sum.inl q) else 0)
          (fun q ↦ if Sum.inr q ∈ (∅ : Finset (ι ⊕ ι)) then c (Sum.inr q) else 0) = 1 := by
        ext <;> simp
      rw [h1, cliffordConjPauli_one_right, PauliOp.symplecticVec_one, map_zero, Finset.sum_empty]
    | insert a t hat ih =>
      obtain ⟨α, hα⟩ := ih
      let Pt : PauliOp ι := PauliOp.mk α
        (fun q ↦ if .inl q ∈ t then c (.inl q) else 0)
        (fun q ↦ if .inr q ∈ t then c (.inr q) else 0)
      let Pa : PauliOp ι := if c a = 0 then 1 else basisPauli a
      refine ⟨(Pa * Pt).phase, ?_⟩
      have hvec : (Pa * Pt).symplecticVec =
          (PauliOp.mk (Pa * Pt).phase
            (fun q ↦ if .inl q ∈ insert a t then c (.inl q) else 0)
            (fun q ↦ if .inr q ∈ insert a t then c (.inr q) else 0)).symplecticVec := by
        ext q
        · cases a with
          | inl r =>
            by_cases hqr : q = r
            · subst hqr
              have hnot : Sum.inl q ∉ t := hat
              rcases zmod2_cases' (c (.inl q)) with hc | hc <;>
                simp [Pa, Pt, basisPauli, hc, hnot]
            · rcases zmod2_cases' (c (.inl r)) with hc | hc <;>
                simp [Pa, Pt, basisPauli, hc, hqr]
          | inr r =>
            rcases zmod2_cases' (c (.inr r)) with hc | hc <;> simp [Pa, Pt, basisPauli, hc]
        · cases a with
          | inl r =>
            rcases zmod2_cases' (c (.inl r)) with hc | hc <;> simp [Pa, Pt, basisPauli, hc]
          | inr r =>
            by_cases hqr : q = r
            · subst hqr
              have hnot : Sum.inr q ∉ t := hat
              rcases zmod2_cases' (c (.inr q)) with hc | hc <;>
                simp [Pa, Pt, basisPauli, hc, hnot]
            · rcases zmod2_cases' (c (.inr r)) with hc | hc <;>
                simp [Pa, Pt, basisPauli, hc, hqr]
      rw [← symplecticVec_cliffordConjPauli_eq_of_symplecticVec_eq U hvec,
        cliffordConjPauli_mul_right, PauliOp.symplecticVec_mul, map_add, hα,
        Finset.sum_insert hat]
      congr 1
      rcases zmod2_cases' (c a) with hc | hc <;> simp [Pa, hc]
  obtain ⟨α, hα⟩ := hprod Finset.univ (pauliSymplecticEquiv ι P.symplecticVec)
  have hvec : P.symplecticVec =
      (PauliOp.mk α
        (fun q ↦ if .inl q ∈ (Finset.univ : Finset (ι ⊕ ι))
          then pauliSymplecticEquiv ι P.symplecticVec (.inl q) else 0)
        (fun q ↦ if .inr q ∈ (Finset.univ : Finset (ι ⊕ ι))
          then pauliSymplecticEquiv ι P.symplecticVec (.inr q) else 0)).symplecticVec := by
    ext q <;> simp
  rw [symplecticVec_cliffordConjPauli_eq_of_symplecticVec_eq U hvec, hα]
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Group homomorphism `cliffordToSymplectic : CliffordGroup ι →* Matrix.symplecticGroup ι (ZMod 2)`
mapping each Clifford unitary `U` to its binary symplectic matrix `M_U` (§II.B, Eq. (120)). -/
def cliffordToSymplectic : CliffordGroup ι →* Matrix.symplecticGroup ι (ZMod 2) where
  toFun U :=
    ⟨Matrix.of fun i j ↦
      pauliSymplecticEquiv ι (cliffordConjPauli U (basisPauli j)).symplecticVec i, by
      rw [mem_symplecticGroup_iff_stdSympForm]
      intro u v
      let Pu : PauliOp ι := ⟨0, fun q ↦ u (.inl q), fun q ↦ u (.inr q)⟩
      let Pv : PauliOp ι := ⟨0, fun q ↦ v (.inl q), fun q ↦ v (.inr q)⟩
      have hu : pauliSymplecticEquiv ι Pu.symplecticVec = u := by
        ext x; cases x <;> simp [Pu]
      have hv : pauliSymplecticEquiv ι Pv.symplecticVec = v := by
        ext x; cases x <;> simp [Pv]
      rw [← hu, ← hv, ← cliffordConjPauli_symplecticVec_linear U Pu,
        ← cliffordConjPauli_symplecticVec_linear U Pv, ← symplecticInner_eq_stdSympForm,
        ← symplecticInner_eq_stdSympForm]
      have hcomm := cliffordConjPauli_commute_iff U Pu Pv
      rw [PauliOp.commute_iff_symplecticInner_eq_zero,
        PauliOp.commute_iff_symplecticInner_eq_zero] at hcomm
      rcases zmod2_cases' (PauliOp.symplecticInner Pu.symplecticVec Pv.symplecticVec) with h0 | h1
      · exact hcomm.mpr h0 |>.trans h0.symm
      · have hne : PauliOp.symplecticInner (cliffordConjPauli U Pu).symplecticVec
            (cliffordConjPauli U Pv).symplecticVec ≠ 0 := by
          intro h0; exact (by decide : (1 : ZMod 2) ≠ 0) (h1 ▸ hcomm.mp h0)
        exact ((zmod2_cases' _).resolve_left hne).trans h1.symm⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    simp [cliffordConjPauli_one_left, pauliSymplecticEquiv_basisPauli, Matrix.one_apply,
      Pi.single_apply]
  map_mul' U V := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← pauliSymplecticEquiv_basisPauli j,
      ← cliffordConjPauli_symplecticVec_linear (U * V),
      ← cliffordConjPauli_symplecticVec_linear V,
      ← cliffordConjPauli_symplecticVec_linear U, cliffordConjPauli_mul_left]

/-- Fundamental intertwining identity for `cliffordToSymplectic` (§II.B, Eq. (120)). -/
theorem cliffordToSymplectic_mulVec (U : CliffordGroup ι) (P : PauliOp ι) :
    (cliffordToSymplectic U).1 *ᵥ pauliSymplecticEquiv ι P.symplecticVec =
      pauliSymplecticEquiv ι (cliffordConjPauli U P).symplecticVec :=
  (cliffordConjPauli_symplecticVec_linear U P).symm

/-- Intertwining identity in terms of `symplecticAction`. -/
theorem symplecticAction_cliffordToSymplectic (U : CliffordGroup ι) (P : PauliOp ι) :
    symplecticAction (cliffordToSymplectic U) P.symplecticVec =
      (cliffordConjPauli U P).symplecticVec := by
  apply (pauliSymplecticEquiv ι).injective
  rw [pauliSymplecticEquiv_symplecticAction, cliffordToSymplectic_mulVec]

private lemma pauliOp_mul_anticomm_toMatrix {P Q : PauliOp ι} (h : ¬ Commute P Q) :
    P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) := by
  have h1 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1 :=
    (zmod2_cases' _).resolve_left (fun h0 ↦
      h ((PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h0))
  have hPQ : P * Q = PauliOp.negOne * (Q * P) := by
    ext
    · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.xVec_mul,
        PauliOp.zVec_negOne, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
        Nat.cast_zero, mul_zero, add_zero]
      have hdiff : (∑ q : ι, P.zVec q * Q.xVec q) = (∑ q : ι, Q.zVec q * P.xVec q) + 1 := by
        rw [PauliOp.symplecticInner_def] at h1
        have hsum : (∑ q : ι, Q.zVec q * P.xVec q) + (∑ q : ι, P.zVec q * Q.xVec q) = 1 := by
          rw [← Finset.sum_add_distrib]
          simpa only [PauliOp.symplecticVec_apply, mul_comm (Q.zVec _) (P.xVec _)] using h1
        calc (∑ q : ι, P.zVec q * Q.xVec q)
            = (∑ q : ι, Q.zVec q * P.xVec q) +
                ((∑ q : ι, Q.zVec q * P.xVec q) + (∑ q : ι, P.zVec q * Q.xVec q)) := by
              rw [← add_assoc, zmod2_add_self', zero_add]
          _ = (∑ q : ι, Q.zVec q * P.xVec q) + 1 := by rw [hsum]
      rw [hdiff]
      have hstep : ∀ a : ZMod 2, 2 * ((a + 1).val : ZMod 4) = 2 + 2 * (a.val : ZMod 4) := by decide
      rw [hstep]
      ring
    · simp [add_comm]
    · simp [add_comm]
  have hmat := congrArg PauliOp.toMatrix hPQ
  simpa [PauliOp.toMatrix_mul, PauliOp.toMatrix_negOne] using hmat

private def transvectionPauli (v : ι ⊕ ι → ZMod 2) : PauliOp ι :=
  PauliOp.ofLocalFactors 0 ((pauliSymplecticEquiv ι).symm v)

private def transvectionMat (v : ι ⊕ ι → ZMod 2) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + Complex.I • (transvectionPauli v).toMatrix)

private lemma transvectionMat_props (v : ι ⊕ ι → ZMod 2) :
    (transvectionMat v)ᴴ * transvectionMat v = 1 ∧
      (∀ Q : PauliOp ι, Commute (transvectionPauli v) Q →
        transvectionMat v * Q.toMatrix * (transvectionMat v)ᴴ = Q.toMatrix) ∧
      (∀ Q : PauliOp ι, ¬ Commute (transvectionPauli v) Q →
        transvectionMat v * Q.toMatrix * (transvectionMat v)ᴴ =
          (PauliOp.mk 1 0 0 * (transvectionPauli v * Q)).toMatrix) := by
  set P := transvectionPauli v
  have hP2_op : P * P = 1 := PauliOp.ofLocalFactors_zero_mul_self _
  have hP2 : P.toMatrix * P.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hP2_op, PauliOp.toMatrix_one]
  have hPherm : P.toMatrixᴴ = P.toMatrix := by
    calc P.toMatrixᴴ = P.toMatrixᴴ * (P.toMatrix * P.toMatrix) := by rw [hP2, Matrix.mul_one]
      _ = (P.toMatrixᴴ * P.toMatrix) * P.toMatrix := by rw [Matrix.mul_assoc]
      _ = P.toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_real : star c = c := by simp [c]
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    simp only [c, ← mul_inv]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hUdag : (transvectionMat v)ᴴ = c • (1 - Complex.I • P.toMatrix) := by
    simp only [transvectionMat, P, c, Matrix.conjTranspose_smul, hc_real, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hPherm, star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hprod_sub :
      (1 - Complex.I • P.toMatrix) * (1 + Complex.I • P.toMatrix) = (2 : ℂ) • 1 := by
    calc (1 - Complex.I • P.toMatrix) * (1 + Complex.I • P.toMatrix)
        = 1 * (1 + Complex.I • P.toMatrix) -
            (Complex.I • P.toMatrix) * (1 + Complex.I • P.toMatrix) := Matrix.sub_mul _ _ _
      _ = (1 + Complex.I • P.toMatrix) -
            (Complex.I • P.toMatrix + (Complex.I * Complex.I) • (P.toMatrix * P.toMatrix)) := by
          rw [Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (1 + Complex.I • P.toMatrix) - (Complex.I • P.toMatrix + (-1 : ℂ) • 1) := by
          rw [Complex.I_mul_I, hP2]
      _ = (2 : ℂ) • 1 := by ext x y; simp; ring
  have hunit' : (transvectionMat v)ᴴ * transvectionMat v = 1 := by
    rw [hUdag]
    change (c • (1 - Complex.I • P.toMatrix)) * (c • (1 + Complex.I • P.toMatrix)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hprod_sub, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hunit : transvectionMat v * (transvectionMat v)ᴴ = 1 := by
    have hmem : transvectionMat v ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; exact hunit'
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  refine ⟨hunit', fun Q hcomm ↦ ?_, fun Q hcomm ↦ ?_⟩
  · have hPQ : P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix := by
      rw [← PauliOp.toMatrix_mul, hcomm.eq, PauliOp.toMatrix_mul]
    have hUQ : transvectionMat v * Q.toMatrix = Q.toMatrix * transvectionMat v := by
      simp only [transvectionMat, P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hPQ]
    rw [hUQ, Matrix.mul_assoc, hunit, Matrix.mul_one]
  · have hanti : P.toMatrix * Q.toMatrix = -(Q.toMatrix * P.toMatrix) :=
      pauliOp_mul_anticomm_toMatrix hcomm
    have hQU : Q.toMatrix * (transvectionMat v)ᴴ = transvectionMat v * Q.toMatrix := by
      rw [hUdag]
      change Q.toMatrix * (c • (1 - Complex.I • P.toMatrix)) =
        (c • (1 + Complex.I • P.toMatrix)) * Q.toMatrix
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hanti, smul_neg, sub_eq_add_neg]
    have hprod_add :
        (1 + Complex.I • P.toMatrix) * (1 + Complex.I • P.toMatrix) =
          (2 : ℂ) • (Complex.I • P.toMatrix) := by
      calc (1 + Complex.I • P.toMatrix) * (1 + Complex.I • P.toMatrix)
          = (1 + Complex.I • P.toMatrix) +
              (Complex.I • P.toMatrix + (Complex.I * Complex.I) • (P.toMatrix * P.toMatrix)) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (1 + Complex.I • P.toMatrix) + (Complex.I • P.toMatrix + (-1 : ℂ) • 1) := by
            rw [Complex.I_mul_I, hP2]
        _ = (2 : ℂ) • (Complex.I • P.toMatrix) := by ext x y; simp; split_ifs <;> ring
    have hU2 : transvectionMat v * transvectionMat v = Complex.I • P.toMatrix := by
      change (c • (1 + Complex.I • P.toMatrix)) * (c • (1 + Complex.I • P.toMatrix)) = _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, hprod_add, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hI : (PauliOp.mk (ι := ι) 1 0 0).toMatrix = Complex.I • (1 : Matrix _ _ ℂ) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        have h1 : (1 : ZMod 4).val = 1 := by decide
        simp [PauliOp.toMatrix_apply, h1]
      · simp [PauliOp.toMatrix_apply, hxy]
    rw [Matrix.mul_assoc, hQU, ← Matrix.mul_assoc, hU2, PauliOp.toMatrix_mul, PauliOp.toMatrix_mul,
      hI, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

private def transvectionClifford (v : ι ⊕ ι → ZMod 2) : CliffordGroup ι :=
  ⟨⟨transvectionMat v, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      exact (transvectionMat_props v).1⟩,
    fun Q ↦ by
      by_cases hcomm : Commute (transvectionPauli v) Q
      · exact ⟨Q, (transvectionMat_props v).2.1 Q hcomm⟩
      · exact ⟨PauliOp.mk 1 0 0 * (transvectionPauli v * Q),
          (transvectionMat_props v).2.2 Q hcomm⟩⟩

private lemma cliffordToSymplectic_transvectionClifford (v : ι ⊕ ι → ZMod 2) :
    cliffordToSymplectic (transvectionClifford v) = symplecticTransvection v := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← pauliSymplecticEquiv_basisPauli j, cliffordToSymplectic_mulVec,
    symplecticTransvection_mulVec, pauliSymplecticEquiv_basisPauli]
  set P := transvectionPauli v
  set Q := basisPauli j
  have hPv : pauliSymplecticEquiv ι P.symplecticVec = v := by simp [P, transvectionPauli]
  have hQ : pauliSymplecticEquiv ι Q.symplecticVec = Pi.single j 1 :=
    pauliSymplecticEquiv_basisPauli j
  by_cases hcomm : Commute P Q
  · have hpair : stdSympForm (Pi.single j 1) v = 0 := by
      rw [← hQ, ← hPv, ← symplecticInner_eq_stdSympForm, PauliOp.symplecticInner_comm,
        ← PauliOp.commute_iff_symplecticInner_eq_zero]
      exact hcomm
    have hconj : cliffordConjPauli (transvectionClifford v) Q = Q := by
      rw [cliffordConjPauli_eq_iff]
      exact (transvectionMat_props v).2.1 Q hcomm
    rw [hconj, hQ, hpair, zero_smul, add_zero]
  · have hpair : stdSympForm (Pi.single j 1) v = 1 := by
      rw [← hQ, ← hPv, ← symplecticInner_eq_stdSympForm, PauliOp.symplecticInner_comm]
      exact (zmod2_cases' _).resolve_left fun h0 ↦
        hcomm ((PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h0)
    have hconj : cliffordConjPauli (transvectionClifford v) Q = PauliOp.mk 1 0 0 * (P * Q) := by
      rw [cliffordConjPauli_eq_iff]
      exact (transvectionMat_props v).2.2 Q hcomm
    have hph0 : (PauliOp.mk (ι := ι) 1 0 0).symplecticVec = 0 := by ext q <;> simp
    rw [hconj, PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul, hph0, zero_add, map_add,
      hPv, hQ, hpair, one_smul, add_comm]

/-- Surjectivity of `cliffordToSymplectic : CliffordGroup ι →* Sp(2n, 2)`. -/
theorem cliffordToSymplectic_surjective :
    Function.Surjective (cliffordToSymplectic (ι := ι)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← symplecticGroup_eq_closure_transvections,
    Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  exact ⟨transvectionClifford v, cliffordToSymplectic_transvectionClifford v⟩

/-- Exact kernel of `cliffordToSymplectic`: scalar phases times multi-qubit Pauli operators
$U(1) \cdot \mathcal{P}_n$ (§II.B, Eq. (116)). -/
theorem mem_ker_cliffordToSymplectic_iff (U : CliffordGroup ι) :
    U ∈ (cliffordToSymplectic (ι := ι)).ker ↔
      ∃ (c : ℂ) (P : PauliOp ι), ‖c‖ = 1 ∧ U.1.1 = c • P.toMatrix := by
  have hcancel2 : ∀ x y : ZMod 2, x + (y + x) = y := by decide
  constructor
  · intro hU
    rw [MonoidHom.mem_ker] at hU
    have hfix : ∀ P : PauliOp ι, (cliffordConjPauli U P).symplecticVec = P.symplecticVec := by
      intro P
      rw [← symplecticAction_cliffordToSymplectic, hU, symplecticAction_one]
    have hsign_X : ∀ q : ι, ∃ b : ZMod 2,
        cliffordConjPauli U (PauliOp.pauliX (Pi.single q 1)) =
          (if b = 0 then 1 else PauliOp.negOne) * PauliOp.pauliX (Pi.single q 1) := by
      intro q
      set Q := cliffordConjPauli U (PauliOp.pauliX (Pi.single q 1))
      have hvec := hfix (PauliOp.pauliX (Pi.single q 1))
      have hx : Q.xVec = Pi.single q 1 := funext fun r ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hvec r)
      have hz : Q.zVec = 0 := funext fun r ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hvec r)
      have hQ2 : Q * Q = 1 := by
        rw [← cliffordConjPauli_mul_right]
        have hX2 : PauliOp.pauliX (Pi.single q (1 : ZMod 2)) *
            PauliOp.pauliX (Pi.single q 1) = 1 := by
          rw [PauliOp.pauliX_mul_pauliX]
          have h0 : (Pi.single q (1 : ZMod 2) : ι → ZMod 2) + Pi.single q 1 = 0 :=
            funext fun r ↦ zmod2_add_self' _
          rw [h0, PauliOp.pauliX_zero]
        rw [hX2, cliffordConjPauli_one_right]
      have hph := congrArg PauliOp.phase hQ2
      simp only [PauliOp.phase_mul, hz, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, PauliOp.phase_one] at hph
      rcases zmod4_cases' Q.phase with h0 | h1 | h2 | h3
      · exact ⟨0, by ext <;> simp [h0, hx, hz]⟩
      · exfalso; rw [h1] at hph; revert hph; decide
      · exact ⟨1, by ext <;> simp [h2, hx, hz]⟩
      · exfalso; rw [h3] at hph; revert hph; decide
    have hsign_Z : ∀ q : ι, ∃ a : ZMod 2,
        cliffordConjPauli U (PauliOp.pauliZ (Pi.single q 1)) =
          (if a = 0 then 1 else PauliOp.negOne) * PauliOp.pauliZ (Pi.single q 1) := by
      intro q
      set Q := cliffordConjPauli U (PauliOp.pauliZ (Pi.single q 1))
      have hvec := hfix (PauliOp.pauliZ (Pi.single q 1))
      have hx : Q.xVec = 0 := funext fun r ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.fst (congrFun hvec r)
      have hz : Q.zVec = Pi.single q 1 := funext fun r ↦ by
        simpa [PauliOp.symplecticVec_apply] using congrArg Prod.snd (congrFun hvec r)
      have hQ2 : Q * Q = 1 := by
        rw [← cliffordConjPauli_mul_right]
        have hZ2 : PauliOp.pauliZ (Pi.single q (1 : ZMod 2)) *
            PauliOp.pauliZ (Pi.single q 1) = 1 := by
          rw [PauliOp.pauliZ_mul_pauliZ]
          have h0 : (Pi.single q (1 : ZMod 2) : ι → ZMod 2) + Pi.single q 1 = 0 :=
            funext fun r ↦ zmod2_add_self' _
          rw [h0, PauliOp.pauliZ_zero]
        rw [hZ2, cliffordConjPauli_one_right]
      have hph := congrArg PauliOp.phase hQ2
      simp only [PauliOp.phase_mul, hx, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hph
      rcases zmod4_cases' Q.phase with h0 | h1 | h2 | h3
      · exact ⟨0, by ext <;> simp [h0, hx, hz]⟩
      · exfalso; rw [h1] at hph; revert hph; decide
      · exact ⟨1, by ext <;> simp [h2, hx, hz]⟩
      · exfalso; rw [h3] at hph; revert hph; decide
    let a : ι → ZMod 2 := fun q ↦ (hsign_Z q).choose
    let b : ι → ZMod 2 := fun q ↦ (hsign_X q).choose
    let P : PauliOp ι := ⟨0, a, b⟩
    let W : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := P.toMatrixᴴ * U.1.1
    have hW_unit : Wᴴ * W = 1 := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U.1.1ᴴ * P.toMatrix * (P.toMatrixᴴ * U.1.1)
          = U.1.1ᴴ * (P.toMatrix * P.toMatrixᴴ) * U.1.1 := by
            simp only [Matrix.mul_assoc]
        _ = U.1.1ᴴ * U.1.1 := by rw [PauliOp.toMatrix_mul_conjTranspose, Matrix.mul_one]
        _ = 1 := unitary_conjTranspose_mul U.1
    have hPinv : P.toMatrixᴴ = (P⁻¹).toMatrix := by
      calc P.toMatrixᴴ = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
        _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
          rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
        _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
    have hP_conj_X : ∀ q : ι, P.toMatrix * (PauliOp.pauliX (Pi.single q 1)).toMatrix * P.toMatrixᴴ =
        (cliffordConjPauli U (PauliOp.pauliX (Pi.single q 1))).toMatrix := by
      intro q
      rw [(hsign_X q).choose_spec]
      change _ = ((if b q = 0 then 1 else PauliOp.negOne) *
        PauliOp.pauliX (Pi.single q 1)).toMatrix
      rw [hPinv, ← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul]
      congr 1
      ext
      · simp only [PauliOp.phase_mul, PauliOp.phase_inv, PauliOp.phase_pauliX,
          PauliOp.zVec_mul, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_inv, P]
        have hsum1 : (∑ r : ι, b r * (Pi.single q (1 : ZMod 2) : ι → ZMod 2) r) = b q := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact (h (mem_univ q)).elim
        simp only [add_zero]
        rw [hsum1]
        rcases zmod2_cases' (b q) with hbq | hbq
        · simp only [hbq, ↓reduceIte, PauliOp.phase_one, PauliOp.zVec_one, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, add_zero]
          set c : ZMod 4 := ((∑ r : ι, b r * a r).val : ZMod 4)
          have h4 : (4 : ZMod 4) = 0 := by decide
          trans (4 : ZMod 4) * c
          · ring
          · rw [h4, zero_mul]
        · simp only [hbq, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte, PauliOp.phase_negOne,
            PauliOp.zVec_negOne, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero,
            Nat.cast_zero, mul_zero, add_zero, ZMod.val_one, Nat.cast_one, mul_one]
          set c : ZMod 4 := ((∑ r : ι, b r * a r).val : ZMod 4)
          have h4 : (4 : ZMod 4) = 0 := by decide
          trans (2 : ZMod 4) + (4 : ZMod 4) * c
          · ring
          · rw [h4, zero_mul, add_zero]
      · rcases zmod2_cases' (b q) with hbq | hbq <;>
          simp [P, hbq, Pi.add_apply, add_assoc, hcancel2]
      · rcases zmod2_cases' (b q) with hbq | hbq <;>
          simp [P, hbq, Pi.add_apply, zmod2_add_self']
    have hP_conj_Z : ∀ q : ι, P.toMatrix * (PauliOp.pauliZ (Pi.single q 1)).toMatrix * P.toMatrixᴴ =
        (cliffordConjPauli U (PauliOp.pauliZ (Pi.single q 1))).toMatrix := by
      intro q
      rw [(hsign_Z q).choose_spec]
      change _ = ((if a q = 0 then 1 else PauliOp.negOne) *
        PauliOp.pauliZ (Pi.single q 1)).toMatrix
      rw [hPinv, ← PauliOp.toMatrix_mul, ← PauliOp.toMatrix_mul]
      congr 1
      ext
      · simp only [PauliOp.phase_mul, PauliOp.phase_inv, PauliOp.phase_pauliZ,
          PauliOp.zVec_mul, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_inv, P]
        have hsum1 : (∑ r : ι, (b r + (Pi.single q (1 : ZMod 2) : ι → ZMod 2) r) * a r) =
            (∑ r : ι, b r * a r) + a q := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact (h (mem_univ q)).elim
        simp only [Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        rw [hsum1]
        have hadd2 : ∀ x y : ZMod 2,
            2 * ((x + y).val : ZMod 4) = 2 * (x.val : ZMod 4) + 2 * (y.val : ZMod 4) := by decide
        rw [hadd2]
        rcases zmod2_cases' (a q) with haq | haq
        · simp only [haq, ↓reduceIte, PauliOp.phase_one, ZMod.val_zero, Nat.cast_zero, mul_zero,
            zero_add, add_zero]
          set c : ZMod 4 := ((∑ r : ι, b r * a r).val : ZMod 4)
          have h4 : (4 : ZMod 4) = 0 := by decide
          trans (4 : ZMod 4) * c
          · ring
          · rw [h4, zero_mul]
        · simp only [haq, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte, PauliOp.phase_negOne,
            ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, ZMod.val_one, Nat.cast_one, mul_one]
          set c : ZMod 4 := ((∑ r : ι, b r * a r).val : ZMod 4)
          have h4 : (4 : ZMod 4) = 0 := by decide
          trans (2 : ZMod 4) + (4 : ZMod 4) * c
          · ring
          · rw [h4, zero_mul, add_zero]
      · rcases zmod2_cases' (a q) with haq | haq <;>
          simp [P, haq, Pi.add_apply, zmod2_add_self']
      · rcases zmod2_cases' (a q) with haq | haq <;>
          simp [P, haq, Pi.add_apply, add_assoc, hcancel2]
    have hW_comm_Z : ∀ q : ι, W * (PauliOp.pauliZ (Pi.single q 1)).toMatrix =
        (PauliOp.pauliZ (Pi.single q 1)).toMatrix * W := by
      intro q
      have h1 := (hP_conj_Z q).trans (cliffordConjPauli_toMatrix U _)
      calc W * (PauliOp.pauliZ (Pi.single q 1)).toMatrix
          = P.toMatrixᴴ * (U.1.1 * (PauliOp.pauliZ (Pi.single q 1)).toMatrix * U.1.1ᴴ) * U.1.1 := by
            simp only [W, Matrix.mul_assoc, unitary_conjTranspose_mul U.1, Matrix.mul_one]
        _ = P.toMatrixᴴ * (P.toMatrix * (PauliOp.pauliZ (Pi.single q 1)).toMatrix * P.toMatrixᴴ) *
              U.1.1 := by rw [← h1]
        _ = (P.toMatrixᴴ * P.toMatrix) * ((PauliOp.pauliZ (Pi.single q 1)).toMatrix * W) := by
            simp only [W, Matrix.mul_assoc]
        _ = (PauliOp.pauliZ (Pi.single q 1)).toMatrix * W := by
            rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
    have hW_comm_X : ∀ q : ι, W * (PauliOp.pauliX (Pi.single q 1)).toMatrix =
        (PauliOp.pauliX (Pi.single q 1)).toMatrix * W := by
      intro q
      have h1 := (hP_conj_X q).trans (cliffordConjPauli_toMatrix U _)
      calc W * (PauliOp.pauliX (Pi.single q 1)).toMatrix
          = P.toMatrixᴴ * (U.1.1 * (PauliOp.pauliX (Pi.single q 1)).toMatrix * U.1.1ᴴ) * U.1.1 := by
            simp only [W, Matrix.mul_assoc, unitary_conjTranspose_mul U.1, Matrix.mul_one]
        _ = P.toMatrixᴴ * (P.toMatrix * (PauliOp.pauliX (Pi.single q 1)).toMatrix * P.toMatrixᴴ) *
              U.1.1 := by rw [← h1]
        _ = (P.toMatrixᴴ * P.toMatrix) * ((PauliOp.pauliX (Pi.single q 1)).toMatrix * W) := by
            simp only [W, Matrix.mul_assoc]
        _ = (PauliOp.pauliX (Pi.single q 1)).toMatrix * W := by
            rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
    have hW_diag : ∀ u v : ι → ZMod 2, u ≠ v → W u v = 0 := by
      intro u v huv
      obtain ⟨q, hq⟩ := Function.ne_iff.mp huv
      have hmat := congrFun₂ (hW_comm_Z q) u v
      have hZq : ∀ x : ι → ZMod 2,
          (PauliOp.pauliZ (Pi.single q (1 : ZMod 2))).toMatrix x x = (-1 : ℂ) ^ (x q).val := by
        intro x
        simp only [PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, add_zero, ↓reduceIte,
          PauliOp.phase_pauliZ, ZMod.val_zero, pow_zero, one_mul, PauliOp.zVec_pauliZ]
        rw [Finset.prod_eq_single q]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact (h (mem_univ q)).elim
      have hLHS : (W * (PauliOp.pauliZ (Pi.single q 1)).toMatrix) u v =
          W u v * (-1 : ℂ) ^ (v q).val := by
        rw [Matrix.mul_apply, Finset.sum_eq_single v]
        · rw [hZq]
        · intro x _ hx; simp [PauliOp.toMatrix_apply, hx]
        · intro h; exact (h (mem_univ v)).elim
      have hRHS : ((PauliOp.pauliZ (Pi.single q 1)).toMatrix * W) u v =
          (-1 : ℂ) ^ (u q).val * W u v := by
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · rw [hZq]
        · intro x _ hx; simp [PauliOp.toMatrix_apply, hx.symm]
        · intro h; exact (h (mem_univ u)).elim
      rw [hLHS, hRHS] at hmat
      rcases zmod2_cases' (u q) with huq | huq <;> rcases zmod2_cases' (v q) with hvq | hvq
      · exact (hq (huq.trans hvq.symm)).elim
      · rw [huq, hvq] at hmat
        simp only [ZMod.val_zero, pow_zero, ZMod.val_one, pow_one, one_mul, mul_neg_one] at hmat
        linear_combination -(1 / 2 : ℂ) * hmat
      · rw [huq, hvq] at hmat
        simp only [ZMod.val_zero, pow_zero, ZMod.val_one, pow_one, mul_one, neg_one_mul] at hmat
        linear_combination (1 / 2 : ℂ) * hmat
      · exact (hq (huq.trans hvq.symm)).elim
    have hW_const : ∀ u : ι → ZMod 2, W u u = W 0 0 := by
      intro u
      have hstep : ∀ (x : ι → ZMod 2) (q : ι),
          W (x + Pi.single q 1) (x + Pi.single q 1) = W x x := by
        intro x q
        have hmat := congrFun₂ (hW_comm_X q) (x + Pi.single q 1) x
        have hLHS : (W * (PauliOp.pauliX (Pi.single q 1)).toMatrix) (x + Pi.single q 1) x =
            W (x + Pi.single q 1) (x + Pi.single q 1) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (x + Pi.single q 1)]
          · simp [PauliOp.toMatrix_apply]
          · intro y _ hy; simp [PauliOp.toMatrix_apply, hy]
          · intro h; exact (h (mem_univ _)).elim
        have hRHS : ((PauliOp.pauliX (Pi.single q 1)).toMatrix * W) (x + Pi.single q 1) x =
            W x x := by
          rw [Matrix.mul_apply, Finset.sum_eq_single x]
          · simp [PauliOp.toMatrix_apply]
          · intro y _ hy
            have hne : x + Pi.single q (1 : ZMod 2) ≠ y + Pi.single q 1 :=
              fun heq ↦ hy (add_right_cancel heq).symm
            simp [PauliOp.toMatrix_apply, hne]
          · intro h; exact (h (mem_univ _)).elim
        rw [hLHS, hRHS] at hmat
        exact hmat
      suffices hsupp : ∀ (s : Finset ι) (x : ι → ZMod 2),
          (∀ q, q ∉ s → x q = 0) → W x x = W 0 0 from
        hsupp Finset.univ u (fun _ h ↦ (h (mem_univ _)).elim)
      intro s
      induction s using Finset.induction with
      | empty =>
        intro x hx
        have hx0 : x = 0 := funext fun q ↦ hx q (by simp)
        rw [hx0]
      | insert q t hqt ih =>
        intro x hx
        rcases zmod2_cases' (x q) with hxq | hxq
        · refine ih x fun r hr ↦ ?_
          by_cases hrq : r = q
          · exact hrq ▸ hxq
          · exact hx r (by simp [hrq, hr])
        · let x' : ι → ZMod 2 := x + Pi.single q 1
          have hx' : x = x' + Pi.single q 1 := by
            ext r; simp only [x', Pi.add_apply, add_assoc, zmod2_add_self', add_zero]
          rw [hx', hstep x' q]
          refine ih x' fun r hr ↦ ?_
          by_cases hrq : r = q
          · subst hrq; simp [x', hxq, zmod2_add_self']
          · simp [x', Pi.single_eq_of_ne hrq, hx r (by simp [hrq, hr])]
    have hW_eq : W = (W 0 0) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp [hW_const]
      · simp [hW_diag u v huv, Matrix.one_apply_ne huv]
    refine ⟨W 0 0, P, ?_, ?_⟩
    · have h00 := congrFun₂ hW_unit 0 0
      rw [hW_eq] at h00
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_def] at h00
      have hsq : ‖W 0 0‖ ^ 2 = 1 := by
        have h1 : ((‖W 0 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj']; exact h00
        exact_mod_cast h1
      nlinarith [norm_nonneg (W 0 0)]
    · calc U.1.1 = (P.toMatrix * P.toMatrixᴴ) * U.1.1 := by
            rw [PauliOp.toMatrix_mul_conjTranspose, Matrix.one_mul]
        _ = P.toMatrix * W := by rw [Matrix.mul_assoc]
        _ = P.toMatrix * ((W 0 0) • (1 : Matrix _ _ ℂ)) := by conv_lhs => rw [hW_eq]
        _ = (W 0 0) • P.toMatrix := by rw [Matrix.mul_smul, Matrix.mul_one]
  · rintro ⟨c, P, hc, hU⟩
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← pauliSymplecticEquiv_basisPauli j, cliffordToSymplectic_mulVec, Submonoid.coe_one,
      Matrix.one_mulVec]
    have hcc : c * star c = 1 := by
      rw [star_def, Complex.mul_conj', hc]; norm_num
    have hPinv : P.toMatrixᴴ = (P⁻¹).toMatrix := by
      calc P.toMatrixᴴ = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
        _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
          rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
        _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
    have hconj : cliffordConjPauli U (basisPauli j) = P * basisPauli j * P⁻¹ := by
      rw [cliffordConjPauli_eq_iff, hU, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star c) c, hcc, one_smul, hPinv,
        PauliOp.toMatrix_mul, PauliOp.toMatrix_mul]
    rw [hconj, PauliOp.symplecticVec_mul, PauliOp.symplecticVec_mul, PauliOp.symplecticVec_inv,
      map_add, map_add]
    ext x
    simp only [Pi.add_apply]
    rw [add_assoc]
    exact hcancel2 _ _

end CliffordGroupDef

/-- The projective Clifford group
$\mathrm{Proj\ Cl}_n := \mathrm{Cl}_n / (U(1) \cdot \mathcal{P}_n)$ (§II.B, Eq. (116)). -/
abbrev ProjectiveCliffordGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  CliffordGroup ι ⧸ (cliffordToSymplectic (ι := ι)).ker

/-- Canonical group isomorphism $\mathrm{Proj\ Cl}_n \cong \mathrm{Sp}(2n, 2)$
(§II.B, Eq. (117)). -/
def projectiveCliffordEquivSymplectic {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ProjectiveCliffordGroup ι ≃* Matrix.symplecticGroup ι (ZMod 2) :=
  QuotientGroup.quotientKerEquivOfSurjective (cliffordToSymplectic (ι := ι))
    cliffordToSymplectic_surjective

/-! ### 4. Single-qubit Clifford examples (`H`, `S`, `HS`) and orders in `Sp(2, 2)` -/

section SingleQubitExamples

/-- Single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]` (§II.B, Eq. (132)). -/
def hadamardMatrix : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (u 0 * v 0).val

/-- Single-qubit phase matrix `S = [[1, 0], [0, i]]` (§II.B, Eq. (136)). -/
def phaseMatrix : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ if u = v then (if u 0 = 0 then 1 else Complex.I) else 0

/-- Symplectic matrix `M_H = [[0, 1], [1, 0]]` of Hadamard (§II.B, Eq. (134)). -/
def sympH : Matrix.symplecticGroup (Fin 1) (ZMod 2) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | .inl _, .inr _ => 1
    | .inr _, .inl _ => 1
    | _, _ => 0, by
    rw [SymplecticGroup.mem_iff']; decide⟩

/-- Symplectic matrix `M_S = [[1, 0], [1, 1]]` of the phase gate (§II.B, Eq. (138)). -/
def sympS : Matrix.symplecticGroup (Fin 1) (ZMod 2) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | .inl _, .inl _ => 1
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 1
    | _, _ => 0, by
    rw [SymplecticGroup.mem_iff']; decide⟩

private lemma fin1_fun_cases (u : Fin 1 → ZMod 2) :
    u = (fun _ ↦ 0) ∨ u = (fun _ ↦ 1) := by
  rcases zmod2_cases' (u 0) with h | h
  · left; ext i; fin_cases i; exact h
  · right; ext i; fin_cases i; exact h

/-- `hadamardMatrix` is unitary. -/
theorem hadamardMatrix_mem_unitaryGroup :
    hadamardMatrix ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u v
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
    intro h; have := congrFun h 0; revert this; decide
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext x; simp [fin1_fun_cases x]
  rw [Matrix.mul_apply, huniv, Finset.sum_pair h01]
  rcases fin1_fun_cases u with rfl | rfl <;> rcases fin1_fun_cases v with rfl | rfl <;>
    simp only [hadamardMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      star_neg, star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one,
      Matrix.one_apply, ↓reduceIte, h01, h01.symm]
  · linear_combination 2 * hsq
  · ring
  · ring
  · linear_combination 2 * hsq

/-- `phaseMatrix` is unitary. -/
theorem phaseMatrix_mem_unitaryGroup :
    phaseMatrix ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u v
  have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
    intro h; have := congrFun h 0; revert this; decide
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext x; simp [fin1_fun_cases x]
  rw [Matrix.mul_apply, huniv, Finset.sum_pair h01]
  rcases fin1_fun_cases u with rfl | rfl <;> rcases fin1_fun_cases v with rfl | rfl <;>
    simp [phaseMatrix, h01, h01.symm]

private lemma pauli_fin1_decomp (P : PauliOp (Fin 1)) :
    P = PauliOp.mk P.phase 0 0 *
      (if P.xVec 0 = 0 then 1 else PauliOp.pauliX (fun _ ↦ 1)) *
      (if P.zVec 0 = 0 then 1 else PauliOp.pauliZ (fun _ ↦ 1)) := by
  rcases fin1_fun_cases P.xVec with hx | hx <;> rcases fin1_fun_cases P.zVec with hz | hz <;>
    (ext <;> simp [hx, hz])

private lemma fin1_conj_apply (U A : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ)
    (u v : Fin 1 → ZMod 2) :
    (U * A * Uᴴ) u v =
      (U u (fun _ ↦ 0) * A (fun _ ↦ 0) (fun _ ↦ 0) +
        U u (fun _ ↦ 1) * A (fun _ ↦ 1) (fun _ ↦ 0)) * star (U v (fun _ ↦ 0)) +
      (U u (fun _ ↦ 0) * A (fun _ ↦ 0) (fun _ ↦ 1) +
        U u (fun _ ↦ 1) * A (fun _ ↦ 1) (fun _ ↦ 1)) * star (U v (fun _ ↦ 1)) := by
  have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
    intro h; have := congrFun h 0; revert this; decide
  have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext x; simp [fin1_fun_cases x]
  rw [Matrix.mul_apply, huniv, Finset.sum_pair h01, Matrix.mul_apply, Matrix.mul_apply,
    huniv, Finset.sum_pair h01, Finset.sum_pair h01, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply]

private lemma hadamardMatrix_conj_X :
    hadamardMatrix * (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix * hadamardMatrixᴴ =
      (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
    intro h; have := congrFun h 0; revert this; decide
  have h0p1 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 1) = (fun _ ↦ 1) := by ext; simp
  have h1p1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = (fun _ ↦ 0) := by
    ext; exact zmod2_add_self' 1
  ext u v
  rw [fin1_conj_apply]
  rcases fin1_fun_cases u with rfl | rfl <;> rcases fin1_fun_cases v with rfl | rfl <;>
    simp only [hadamardMatrix, Matrix.of_apply, PauliOp.toMatrix_apply,
      PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
      PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      Pi.zero_apply, h0p1, h1p1, add_zero, h01, h01.symm, ↓reduceIte, Fin.prod_univ_one,
      ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one,
      star_mul', star_neg, star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      one_mul, zero_add]
  · linear_combination 2 * hsq
  · ring
  · ring
  · linear_combination -2 * hsq

private lemma hadamardMatrix_conj_Z :
    hadamardMatrix * (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix * hadamardMatrixᴴ =
      (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix := by
  have hHdag : hadamardMatrixᴴ = hadamardMatrix := by
    ext u v; simp [hadamardMatrix, mul_comm]
  have hH2 : hadamardMatrix * hadamardMatrix = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp hadamardMatrix_mem_unitaryGroup
    rw [Matrix.star_eq_conjTranspose, hHdag] at hu
    exact hu
  have hX' : hadamardMatrix * (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix * hadamardMatrix =
      (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix := by
    simpa [hHdag] using hadamardMatrix_conj_X
  rw [hHdag]
  calc hadamardMatrix * (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix * hadamardMatrix
      = hadamardMatrix * (hadamardMatrix * (PauliOp.pauliX (fun _ ↦ 1)).toMatrix * hadamardMatrix) *
          hadamardMatrix := by rw [← hX']
    _ = (hadamardMatrix * hadamardMatrix) * (PauliOp.pauliX (fun _ ↦ 1)).toMatrix *
          (hadamardMatrix * hadamardMatrix) := by simp only [Matrix.mul_assoc]
    _ = (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix := by rw [hH2, Matrix.one_mul, Matrix.mul_one]

private lemma phaseMatrix_conj_X :
    phaseMatrix * (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix * phaseMatrixᴴ =
      (PauliOp.mk 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)).toMatrix := by
  have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
    intro h; have := congrFun h 0; revert this; decide
  have h0p1 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 1) = (fun _ ↦ 1) := by ext; simp
  have h1p1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = (fun _ ↦ 0) := by
    ext; exact zmod2_add_self' 1
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  have hv1_2 : (1 : ZMod 2).val = 1 := by decide
  ext u v
  rw [fin1_conj_apply]
  rcases fin1_fun_cases u with rfl | rfl <;> rcases fin1_fun_cases v with rfl | rfl <;>
    simp [phaseMatrix, PauliOp.toMatrix_apply, h01, h01.symm, h0p1, h1p1, hv1, hv1_2,
      Complex.conj_I]

private lemma phaseMatrix_conj_Z :
    phaseMatrix * (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix * phaseMatrixᴴ =
      (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix := by
  have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ 1) := by
    intro h; have := congrFun h 0; revert this; decide
  have hv1_2 : (1 : ZMod 2).val = 1 := by decide
  ext u v
  rw [fin1_conj_apply]
  rcases fin1_fun_cases u with rfl | rfl <;> rcases fin1_fun_cases v with rfl | rfl <;>
    simp [phaseMatrix, PauliOp.toMatrix_apply, h01, h01.symm, hv1_2, Complex.conj_I,
      Complex.I_mul_I]

private lemma mem_clifford_fin1_of_gen {U : Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ}
    {QX QZ : PauliOp (Fin 1)}
    (hX : U.1 * (PauliOp.pauliX (fun _ : Fin 1 ↦ 1)).toMatrix * U.1ᴴ = QX.toMatrix)
    (hZ : U.1 * (PauliOp.pauliZ (fun _ : Fin 1 ↦ 1)).toMatrix * U.1ᴴ = QZ.toMatrix) :
    U ∈ CliffordGroup (Fin 1) := by
  intro P
  have hUU : U.1 * U.1ᴴ = 1 := unitary_mul_conjTranspose U
  have hU'U : U.1ᴴ * U.1 = 1 := unitary_conjTranspose_mul U
  have hph : U.1 * (PauliOp.mk (ι := Fin 1) P.phase 0 0).toMatrix * U.1ᴴ =
      (PauliOp.mk (ι := Fin 1) P.phase 0 0).toMatrix := by
    have hmat : (PauliOp.mk (ι := Fin 1) P.phase 0 0).toMatrix =
        (Complex.I ^ P.phase.val) • (1 : Matrix _ _ ℂ) := by
      ext u v; by_cases huv : u = v <;> simp [PauliOp.toMatrix_apply, huv]
    rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hmul : ∀ A B : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ,
      U.1 * (A * B) * U.1ᴴ = (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) := fun A B ↦ by
    calc U.1 * (A * B) * U.1ᴴ
        = U.1 * A * (U.1ᴴ * U.1) * B * U.1ᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
      _ = (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) := by simp [Matrix.mul_assoc]
  refine ⟨PauliOp.mk P.phase 0 0 * (if P.xVec 0 = 0 then 1 else QX) *
      (if P.zVec 0 = 0 then 1 else QZ), ?_⟩
  conv_lhs => rw [pauli_fin1_decomp P]
  rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, hmul, hmul, hph, PauliOp.toMatrix_mul,
    PauliOp.toMatrix_mul]
  congr 1
  · congr 1
    split_ifs <;> simp [hX, hUU]
  · split_ifs <;> simp [hZ, hUU]

/-- `hadamardMatrix` belongs to `CliffordGroup (Fin 1)` (§II.B, Eq. (132)). -/
theorem hadamard_mem_cliffordGroup :
    ⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩ ∈ CliffordGroup (Fin 1) :=
  mem_clifford_fin1_of_gen hadamardMatrix_conj_X hadamardMatrix_conj_Z

/-- `phaseMatrix` belongs to `CliffordGroup (Fin 1)` (§II.B, Eq. (136)). -/
theorem phase_mem_cliffordGroup :
    ⟨phaseMatrix, phaseMatrix_mem_unitaryGroup⟩ ∈ CliffordGroup (Fin 1) :=
  mem_clifford_fin1_of_gen phaseMatrix_conj_X phaseMatrix_conj_Z

/-- The Hadamard gate as an element of `CliffordGroup (Fin 1)`. -/
def hadamardClifford : CliffordGroup (Fin 1) :=
  ⟨⟨hadamardMatrix, hadamardMatrix_mem_unitaryGroup⟩, hadamard_mem_cliffordGroup⟩

/-- The phase gate `S` as an element of `CliffordGroup (Fin 1)`. -/
def phaseClifford : CliffordGroup (Fin 1) :=
  ⟨⟨phaseMatrix, phaseMatrix_mem_unitaryGroup⟩, phase_mem_cliffordGroup⟩

private lemma basisPauli_fin1_inl :
    basisPauli (.inl (0 : Fin 1)) = PauliOp.pauliX (fun _ : Fin 1 ↦ 1) := by
  ext
  · simp [basisPauli]
  · rename_i i; fin_cases i; simp [basisPauli]
  · rename_i i; fin_cases i; simp [basisPauli]

private lemma basisPauli_fin1_inr :
    basisPauli (.inr (0 : Fin 1)) = PauliOp.pauliZ (fun _ : Fin 1 ↦ 1) := by
  ext
  · simp [basisPauli]
  · rename_i i; fin_cases i; simp [basisPauli]
  · rename_i i; fin_cases i; simp [basisPauli]

/-- `cliffordToSymplectic hadamardClifford = sympH` (§II.B, Eq. (134)). -/
theorem cliffordToSymplectic_hadamard :
    cliffordToSymplectic hadamardClifford = sympH := by
  have hX : cliffordConjPauli hadamardClifford (basisPauli (.inl 0)) =
      PauliOp.pauliZ (fun _ : Fin 1 ↦ 1) := by
    rw [cliffordConjPauli_eq_iff, basisPauli_fin1_inl]; exact hadamardMatrix_conj_X
  have hZ : cliffordConjPauli hadamardClifford (basisPauli (.inr 0)) =
      PauliOp.pauliX (fun _ : Fin 1 ↦ 1) := by
    rw [cliffordConjPauli_eq_iff, basisPauli_fin1_inr]; exact hadamardMatrix_conj_Z
  apply Subtype.ext
  ext i j
  change pauliSymplecticEquiv (Fin 1)
      (cliffordConjPauli hadamardClifford (basisPauli j)).symplecticVec i = sympH.1 i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [hX, hZ, sympH]

/-- `cliffordToSymplectic phaseClifford = sympS` (§II.B, Eq. (138)). -/
theorem cliffordToSymplectic_phase :
    cliffordToSymplectic phaseClifford = sympS := by
  have hX : cliffordConjPauli phaseClifford (basisPauli (.inl 0)) =
      PauliOp.mk 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) := by
    rw [cliffordConjPauli_eq_iff, basisPauli_fin1_inl]; exact phaseMatrix_conj_X
  have hZ : cliffordConjPauli phaseClifford (basisPauli (.inr 0)) =
      PauliOp.pauliZ (fun _ : Fin 1 ↦ 1) := by
    rw [cliffordConjPauli_eq_iff, basisPauli_fin1_inr]; exact phaseMatrix_conj_Z
  apply Subtype.ext
  ext i j
  change pauliSymplecticEquiv (Fin 1)
      (cliffordConjPauli phaseClifford (basisPauli j)).symplecticVec i = sympS.1 i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [hX, hZ, sympS]

/-- The single-qubit Hadamard gate `H` has projective order `2` (§II.B, line 147). -/
theorem orderOf_sympH : orderOf sympH = 2 := by
  refine orderOf_eq_prime (by apply Subtype.ext; decide)
    (by intro h; have := congrArg Subtype.val h; revert this; decide)

/-- The single-qubit phase gate `S` has projective order `2` (§II.B, line 147). -/
theorem orderOf_sympS : orderOf sympS = 2 := by
  refine orderOf_eq_prime (by apply Subtype.ext; decide)
    (by intro h; have := congrArg Subtype.val h; revert this; decide)

/-- The product `HS` has projective order `3` (§II.B, line 147). -/
theorem orderOf_sympH_mul_sympS : orderOf (sympH * sympS) = 3 := by
  refine orderOf_eq_prime (by apply Subtype.ext; decide)
    (by intro h; have := congrArg Subtype.val h; revert this; decide)

/-- Every element of `Matrix.symplecticGroup (Fin 1) (ZMod 2)` has order `1`, `2`, or `3`
(§II.B, line 147). -/
theorem orderOf_symplectic_fin_one_mem (M : Matrix.symplecticGroup (Fin 1) (ZMod 2)) :
    orderOf M = 1 ∨ orderOf M = 2 ∨ orderOf M = 3 := by
  have hcases : M.1 = (1 : Matrix _ _ _) ∨ M.1 ^ 2 = 1 ∨ M.1 ^ 3 = 1 := by
    have hmem := SymplecticGroup.mem_iff'.mp M.2
    revert hmem
    generalize M.1 = A
    decide +revert
  rcases hcases with h1 | h2 | h3
  · left; rw [orderOf_eq_one_iff]; exact Subtype.ext h1
  · by_cases hM1 : M = 1
    · left; rw [hM1, orderOf_one]
    · right; left; exact orderOf_eq_prime (Subtype.ext (by simpa using h2)) hM1
  · by_cases hM1 : M = 1
    · left; rw [hM1, orderOf_one]
    · right; right; exact orderOf_eq_prime (Subtype.ext (by simpa using h3)) hM1

/-- Every element of `Matrix.symplecticGroup (Fin 1) (ZMod 2)` satisfies `M ^ 6 = 1`. -/
theorem symplectic_fin_one_pow_six (M : Matrix.symplecticGroup (Fin 1) (ZMod 2)) : M ^ 6 = 1 := by
  rcases orderOf_symplectic_fin_one_mem M with h | h | h
  · rw [orderOf_eq_one_iff.mp h, one_pow]
  · have hM2 : M ^ 2 = 1 := by have hp := pow_orderOf_eq_one M; rwa [h] at hp
    calc M ^ 6 = (M ^ 2) ^ 3 := by rw [← pow_mul]
      _ = 1 ^ 3 := by rw [hM2]
      _ = 1 := one_pow 3
  · have hM3 : M ^ 3 = 1 := by have hp := pow_orderOf_eq_one M; rwa [h] at hp
    calc M ^ 6 = (M ^ 3) ^ 2 := by rw [← pow_mul]
      _ = 1 ^ 2 := by rw [hM3]
      _ = 1 := one_pow 2

end SingleQubitExamples

end Papers.arxiv_2602_13395
