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

public import Mathlib.Order.Partition.Finpartition
public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import Papers.arxiv_2602_13395.LogicalGadgets
public import Papers.arxiv_2602_13395.SymplecticOrder

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Theorem 1: No-Go Theorem for Clifford $k$-Fold Transversal Gadgets and Tightness Witness

This module formalizes $r$-fold transversal, transversal ($r = 1$), and fold-transversal ($r = 2$)
Clifford gadgets, proves **Theorem 1** and its **Corollary** from §III and §IV.A of
Aranya Chakraborty and Daniel Gottesman, *"No-Go Theorem on Fault Tolerant Gadgets for Multiple
Logical Qubits"* (`arXiv:2602.13395`), and constructs the $[[7k, k, 3]]$ replicated Steane code
tightness witness from `main.tex:258`.

## Main definitions

* `Papers.arxiv_2602_13395.blockTensorMatrix`, `Papers.arxiv_2602_13395.blockTensorClifford`,
  `Papers.arxiv_2602_13395.partitionCliffordSubgroup`: tensor-product Clifford unitaries
  respecting a disjoint qubit partition `P : Finpartition Finset.univ` (`main.tex:233-249`).
* `Papers.arxiv_2602_13395.IsRFoldTransversalClifford`,
  `Papers.arxiv_2602_13395.IsRFoldTransversalSet`: Clifford $r$-fold transversal gadgets
  (`main.tex:233-246`).
* `Papers.arxiv_2602_13395.IsTransversalClifford`, `Papers.arxiv_2602_13395.foldPartition`,
  `Papers.arxiv_2602_13395.IsFoldTransversalClifford`: transversal ($r = 1$) and fold-transversal
  ($r = 2$) specializations (`main.tex:200-210`).
* `Papers.arxiv_2602_13395.steaneCode`, `Papers.arxiv_2602_13395.steaneCodeReplicated`:
  the $[[7, 1, 3]]$ Steane code and its $[[7k, k, 3]]$ $k$-block replication (`main.tex:258`).

## Main results

* `Papers.arxiv_2602_13395.theorem_one_k_fold_transversal_nogo_per_gadget`,
  `Papers.arxiv_2602_13395.theorem_one_k_fold_transversal_nogo`: **Theorem 1** (`main.tex:252`).
* `Papers.arxiv_2602_13395.corollary_transversal_nogo`,
  `Papers.arxiv_2602_13395.corollary_fold_transversal_nogo`: **Corollary to Theorem 1**
  (`main.tex:255`).
* `Papers.arxiv_2602_13395.numLogicalQubits_steaneCode`,
  `Papers.arxiv_2602_13395.minDist_steaneCode`,
  `Papers.arxiv_2602_13395.steaneCodeReplicated_tightness`: $[[7k, k, 3]]$ tightness and
  non-vacuity witness (`main.tex:258`).
-/

public section

noncomputable section

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2602_13395

/-! ### 1. Partitioned Tensor-Product Clifford Group -/

section PartitionClifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma finpartition_part_apply {P : Finpartition (Finset.univ : Finset ι)}
    (f : ∀ s : P.parts, s.1 → ZMod 2) (t : P.parts) (p : t.1) :
    f ⟨P.part p.1, P.part_mem.mpr (Finset.mem_univ p.1)⟩
      ⟨p.1, P.mem_part_self.mpr (Finset.mem_univ p.1)⟩ = f t p := by
  rcases t with ⟨s, hs⟩
  rcases p with ⟨q, hq⟩
  have hpart : P.part q = s := P.part_eq_of_mem hs hq
  subst hpart
  rfl

/-- Equivalence splitting a bitstring `ι → ZMod 2` into its restrictions on each block of a
qubit partition `P : Finpartition (Finset.univ : Finset ι)`. -/
def partitionBitstringEquiv (P : Finpartition (Finset.univ : Finset ι)) :
    (ι → ZMod 2) ≃ (∀ s : P.parts, s.1 → ZMod 2) where
  toFun x s q := x q.1
  invFun f q := f ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩ ⟨q, P.mem_part_self.mpr
    (Finset.mem_univ q)⟩
  left_inv x := by ext q; rfl
  right_inv f := by
    ext ⟨s, hs⟩ ⟨q, hq⟩
    exact finpartition_part_apply f ⟨s, hs⟩ ⟨q, hq⟩

/-- Tensor product of block matrices `U s` over a disjoint partition `P` of `ι`
(`main.tex:244`). -/
def blockTensorMatrix (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, Matrix (s.1 → ZMod 2) (s.1 → ZMod 2) ℂ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ ∏ s : P.parts, (U s) (fun q ↦ x q.1) (fun q ↦ y q.1)

/-- Entrywise formula for `blockTensorMatrix`. -/
theorem blockTensorMatrix_apply (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, Matrix (s.1 → ZMod 2) (s.1 → ZMod 2) ℂ) (x y : ι → ZMod 2) :
    blockTensorMatrix P U x y = ∏ s : P.parts, (U s) (fun q ↦ x q.1) (fun q ↦ y q.1) := by
  rfl

/-- The block tensor product of identity matrices is the identity matrix. -/
theorem blockTensorMatrix_one (P : Finpartition (Finset.univ : Finset ι)) :
    blockTensorMatrix P (fun _ ↦ 1) = 1 := by
  ext x y
  simp only [blockTensorMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ q : ι, x q ≠ y q := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨q, hq⟩ := hex
    let s : P.parts := ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩
    have hne : (fun r : s.1 ↦ x r.1) ≠ (fun r : s.1 ↦ y r.1) := fun heq ↦
      hq (congrFun heq ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hne])

/-- Multiplication of block tensor matrices is performed blockwise. -/
theorem blockTensorMatrix_mul (P : Finpartition (Finset.univ : Finset ι))
    (U V : ∀ s : P.parts, Matrix (s.1 → ZMod 2) (s.1 → ZMod 2) ℂ) :
    blockTensorMatrix P U * blockTensorMatrix P V =
      blockTensorMatrix P (fun s ↦ U s * V s) := by
  ext x y
  simp only [blockTensorMatrix, Matrix.mul_apply, Matrix.of_apply]
  trans ∑ z : ι → ZMod 2, ∏ s : P.parts,
      (U s (fun q ↦ x q.1) (fun q ↦ z q.1) * V s (fun q ↦ z q.1) (fun q ↦ y q.1))
  · refine Finset.sum_congr rfl fun z _ ↦ (Finset.prod_mul_distrib).symm
  · have heq : ∑ z : ι → ZMod 2, ∏ s : P.parts,
        (U s (fun q ↦ x q.1) (fun q ↦ z q.1) * V s (fun q ↦ z q.1) (fun q ↦ y q.1)) =
        ∑ f : (∀ s : P.parts, s.1 → ZMod 2), ∏ s : P.parts,
          (U s (fun q ↦ x q.1) (f s) * V s (f s) (fun q ↦ y q.1)) :=
      Fintype.sum_equiv (partitionBitstringEquiv P) _ _ (fun _ ↦ rfl)
    rw [heq]
    exact (Fintype.prod_sum fun s zs ↦
      U s (fun q ↦ x q.1) zs * V s zs (fun q ↦ y q.1)).symm

/-- Conjugate transpose of a block tensor matrix is performed blockwise. -/
theorem blockTensorMatrix_conjTranspose (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, Matrix (s.1 → ZMod 2) (s.1 → ZMod 2) ℂ) :
    (blockTensorMatrix P U)ᴴ = blockTensorMatrix P (fun s ↦ (U s)ᴴ) := by
  ext x y
  simp only [blockTensorMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- A block tensor product of unitary matrices is unitary. -/
theorem blockTensorMatrix_mem_unitaryGroup (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, Matrix.unitaryGroup (s.1 → ZMod 2) ℂ) :
    blockTensorMatrix P (fun s ↦ (U s).1) ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockTensorMatrix_conjTranspose,
    blockTensorMatrix_mul]
  have h1 : (fun s : P.parts ↦ (U s).1 * (U s).1ᴴ) = fun _ ↦ 1 := by
    ext s x y
    have hs : (U s).1 * (U s).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U s).2
    rw [hs]
  rw [h1, blockTensorMatrix_one]

/-- Restriction of a `PauliOp ι` to a qubit subset `s : Finset ι` (with zero phase). -/
def restrictPauli (s : Finset ι) (Q : PauliOp ι) : PauliOp s :=
  ⟨0, fun q ↦ Q.xVec q.1, fun q ↦ Q.zVec q.1⟩

private lemma pauli_toMatrix_eq_blockTensor (P : Finpartition (Finset.univ : Finset ι))
    (Q : PauliOp ι) :
    Q.toMatrix = (Complex.I ^ Q.phase.val) •
      blockTensorMatrix P (fun s ↦ (restrictPauli s.1 Q).toMatrix) := by
  ext x y
  simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, blockTensorMatrix, Matrix.of_apply,
    restrictPauli, ZMod.val_zero, pow_zero, one_mul, smul_eq_mul]
  have hiff : (∀ s : P.parts, (fun q : s.1 ↦ x q.1) = (fun q : s.1 ↦ y q.1) +
      fun q : s.1 ↦ Q.xVec q.1) ↔ x = y + Q.xVec := by
    constructor
    · intro h; ext q
      have hq := congrFun (h ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩)
        ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩
      simpa [Pi.add_apply] using hq
    · intro h s; ext q; simpa [Pi.add_apply] using congrFun h q.1
  by_cases hxy : x = y + Q.xVec
  · subst hxy
    simp only [↓reduceIte]
    have hprod_ite : (∏ s : P.parts,
        if (fun q : s.1 ↦ (y + Q.xVec) q.1) = (fun q : s.1 ↦ y q.1) + fun q : s.1 ↦ Q.xVec q.1 then
          ∏ q : s.1, (-1 : ℂ) ^ (Q.zVec q.1 * y q.1).val else 0) =
        ∏ s : P.parts, ∏ q : s.1, (-1 : ℂ) ^ (Q.zVec q.1 * y q.1).val := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have heq : (fun q : s.1 ↦ (y + Q.xVec) q.1) =
          (fun q : s.1 ↦ y q.1) + fun q : s.1 ↦ Q.xVec q.1 := rfl
      simp only [heq, ↓reduceIte]
    rw [hprod_ite]
    congr 1
    let e : (Σ s : P.parts, s.1) ≃ ι :=
      ((P.equivSigmaParts).trans (Equiv.refl _)).symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
    have hprod : ∏ s : P.parts, ∏ q : s.1, (-1 : ℂ) ^ (Q.zVec q.1 * y q.1).val =
        ∏ q : ι, (-1 : ℂ) ^ (Q.zVec q * y q).val :=
      (Fintype.prod_sigma (fun p : Σ s : P.parts, s.1 ↦
        (-1 : ℂ) ^ (Q.zVec p.2.1 * y p.2.1).val)).symm.trans
        (Fintype.prod_equiv e (fun p ↦ (-1 : ℂ) ^ (Q.zVec p.2.1 * y p.2.1).val)
          (fun q ↦ (-1 : ℂ) ^ (Q.zVec q * y q).val) (fun ⟨s, ⟨q, hq⟩⟩ ↦ by
            have he : e ⟨s, ⟨q, hq⟩⟩ = q := rfl
            rw [he]))
    exact hprod.symm
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ s : P.parts, (fun q : s.1 ↦ x q.1) ≠
        (fun q : s.1 ↦ y q.1) + fun q : s.1 ↦ Q.xVec q.1 := by
      by_contra h; push Not at h; exact hxy (hiff.mp h)
    obtain ⟨s, hs⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]

private lemma zmod4_val_add_I_pow (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  have h4 : (a + b).val = (a.val + b.val) % 4 := by revert a b; decide
  have hpow4 : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, show Complex.I ^ 4 = 1 by
      calc Complex.I ^ 4 = (Complex.I * Complex.I) * (Complex.I * Complex.I) := by ring
        _ = (-1) * (-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring, one_pow, one_mul]
  rw [h4, ← hpow4, pow_add]

private lemma zmod4_val_sum_I_pow {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    Complex.I ^ (∑ a ∈ s, f a).val = ∏ a ∈ s, Complex.I ^ (f a).val := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zmod4_val_add_I_pow, ih]

private lemma blockTensorMatrix_conj_pauli (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, CliffordGroup s.1) (Q : PauliOp ι) :
    let Qs : ∀ s : P.parts, PauliOp s.1 := fun s ↦ cliffordConjPauli (U s) (restrictPauli s.1 Q)
    let Q' : PauliOp ι :=
      ⟨Q.phase + ∑ s : P.parts, (Qs s).phase,
        fun q ↦ (Qs ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩).xVec
          ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩,
        fun q ↦ (Qs ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩).zVec
          ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩⟩
    blockTensorMatrix P (fun s ↦ (U s).1.1) * Q.toMatrix *
      (blockTensorMatrix P (fun s ↦ (U s).1.1))ᴴ = Q'.toMatrix := by
  intro Qs Q'
  rw [pauli_toMatrix_eq_blockTensor P Q, pauli_toMatrix_eq_blockTensor P Q',
    Matrix.mul_smul, Matrix.smul_mul, blockTensorMatrix_conjTranspose,
    blockTensorMatrix_mul, blockTensorMatrix_mul]
  have hconj_s : ∀ s : P.parts,
      (U s).1.1 * (restrictPauli s.1 Q).toMatrix * (U s).1.1ᴴ =
        (Complex.I ^ (Qs s).phase.val) • (restrictPauli s.1 Q').toMatrix := by
    intro s
    rw [← cliffordConjPauli_toMatrix (U s) (restrictPauli s.1 Q)]
    have hEq : restrictPauli s.1 Q' = ⟨0, (Qs s).xVec, (Qs s).zVec⟩ := by
      ext
      · rfl
      · rename_i q; exact finpartition_part_apply (fun t ↦ (Qs t).xVec) s q
      · rename_i q; exact finpartition_part_apply (fun t ↦ (Qs t).zVec) s q
    rw [hEq]
    ext x y
    simp [Qs, PauliOp.toMatrix_apply, mul_ite, mul_zero]
  have hblock : blockTensorMatrix P (fun s ↦
        (U s).1.1 * (restrictPauli s.1 Q).toMatrix * (U s).1.1ᴴ) =
      (∏ s : P.parts, Complex.I ^ (Qs s).phase.val) •
        blockTensorMatrix P (fun s ↦ (restrictPauli s.1 Q').toMatrix) := by
    ext x y
    simp only [blockTensorMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hconj_s,
      Finset.prod_mul_distrib]
  rw [hblock, smul_smul]
  congr 1
  change Complex.I ^ Q.phase.val * ∏ s : P.parts, Complex.I ^ (Qs s).phase.val =
    Complex.I ^ (Q.phase + ∑ s : P.parts, (Qs s).phase).val
  rw [zmod4_val_add_I_pow, zmod4_val_sum_I_pow]

/-- Homomorphism embedding a tuple of block Clifford unitaries `(∀ s : P.parts, CliffordGroup s.1)`
into `CliffordGroup ι` as their tensor product (`main.tex:244-249`). -/
def blockTensorClifford (P : Finpartition (Finset.univ : Finset ι)) :
    (∀ s : P.parts, CliffordGroup s.1) →* CliffordGroup ι where
  toFun U :=
    ⟨⟨blockTensorMatrix P (fun s ↦ (U s).1.1),
      blockTensorMatrix_mem_unitaryGroup P (fun s ↦ (U s).1)⟩, by
      rw [mem_cliffordGroup_iff]
      intro Q
      exact ⟨_, blockTensorMatrix_conj_pauli P U Q⟩⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    exact blockTensorMatrix_one P
  map_mul' U V := by
    apply Subtype.ext; apply Subtype.ext
    exact (blockTensorMatrix_mul P (fun s ↦ (U s).1.1) (fun s ↦ (V s).1.1)).symm

/-- Underlying matrix of `blockTensorClifford P U`. -/
theorem coe_blockTensorClifford (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, CliffordGroup s.1) :
    (blockTensorClifford P U).1.1 = blockTensorMatrix P (fun s ↦ (U s).1.1) := by
  rfl

private lemma cliffordConjPauli_blockTensorClifford (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, CliffordGroup s.1) (Q : PauliOp ι) :
    let Qs : ∀ s : P.parts, PauliOp s.1 := fun s ↦ cliffordConjPauli (U s) (restrictPauli s.1 Q)
    cliffordConjPauli (blockTensorClifford P U) Q =
      ⟨Q.phase + ∑ s : P.parts, (Qs s).phase,
        fun q ↦ (Qs ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩).xVec
          ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩,
        fun q ↦ (Qs ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩).zVec
          ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩⟩ := by
  rw [cliffordConjPauli_eq_iff]
  exact blockTensorMatrix_conj_pauli P U Q

/-- Subgroup of Clifford gadgets respecting a fixed qubit partition `P` (`main.tex:249`). -/
def partitionCliffordSubgroup (P : Finpartition (Finset.univ : Finset ι)) :
    Subgroup (CliffordGroup ι) :=
  (blockTensorClifford P).range

/-- Membership characterization for `partitionCliffordSubgroup P`. -/
theorem mem_partitionCliffordSubgroup_iff {P : Finpartition (Finset.univ : Finset ι)}
    {U : CliffordGroup ι} :
    U ∈ partitionCliffordSubgroup P ↔
      ∃ u : ∀ s : P.parts, CliffordGroup s.1, blockTensorClifford P u = U := by
  rfl

/-- Block-diagonal symplectic action of `blockTensorClifford P U`. -/
theorem symplecticAction_blockTensorClifford (P : Finpartition (Finset.univ : Finset ι))
    (U : ∀ s : P.parts, CliffordGroup s.1) (v : ι → ZMod 2 × ZMod 2) (s : P.parts) (q : s.1) :
    symplecticAction (cliffordToSymplectic (blockTensorClifford P U)) v q.1 =
      symplecticAction (cliffordToSymplectic (U s)) (fun r : s.1 ↦ v r.1) q := by
  let Q : PauliOp ι := ⟨0, fun r ↦ (v r).1, fun r ↦ (v r).2⟩
  have hQv : Q.symplecticVec = v := by ext r <;> simp [Q, PauliOp.symplecticVec_apply]
  have hQs : (restrictPauli s.1 Q).symplecticVec = fun r : s.1 ↦ v r.1 := by
    ext r <;> simp [restrictPauli, Q, PauliOp.symplecticVec_apply]
  conv_lhs => rw [← hQv]
  rw [symplecticAction_cliffordToSymplectic, ← hQs, symplecticAction_cliffordToSymplectic,
    cliffordConjPauli_blockTensorClifford]
  dsimp only
  ext
  · simp only [PauliOp.symplecticVec_apply]
    exact finpartition_part_apply (fun t ↦ (cliffordConjPauli (U t) (restrictPauli t.1 Q)).xVec) s q
  · simp only [PauliOp.symplecticVec_apply]
    exact finpartition_part_apply (fun t ↦ (cliffordConjPauli (U t) (restrictPauli t.1 Q)).zVec) s q

/-- The projective order of `blockTensorClifford P U` divides the product of the projective orders
of its block components `U s`. -/
theorem orderOf_cliffordToSymplectic_blockTensorClifford_dvd_prod
    (P : Finpartition (Finset.univ : Finset ι)) (U : ∀ s : P.parts, CliffordGroup s.1) :
    orderOf (cliffordToSymplectic (blockTensorClifford P U)) ∣
      ∏ s : P.parts, orderOf (cliffordToSymplectic (U s)) := by
  let L := ∏ s : P.parts, orderOf (cliffordToSymplectic (U s))
  rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← map_pow]
  have hpow : ∀ s : P.parts, cliffordToSymplectic ((U s) ^ L) = 1 := by
    intro s
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let hv := (pauliSymplecticEquiv ι).symm (Pi.single j 1)
  have hveq : pauliSymplecticEquiv ι hv = Pi.single j 1 :=
    (pauliSymplecticEquiv ι).apply_symm_apply _
  rw [← hveq, ← pauliSymplecticEquiv_symplecticAction, Submonoid.coe_one, Matrix.one_mulVec]
  congr 1
  funext q
  let s : P.parts := ⟨P.part q, P.part_mem.mpr (Finset.mem_univ q)⟩
  let qs : s.1 := ⟨q, P.mem_part_self.mpr (Finset.mem_univ q)⟩
  have hact := symplecticAction_blockTensorClifford P (fun t ↦ (U t) ^ L) hv s qs
  rw [show (fun t : P.parts ↦ (U t) ^ L) = U ^ L from rfl] at hact
  rw [hact, hpow s, symplecticAction_one]

/-- A Clifford unitary `U ∈ CliffordGroup ι` is $r$-fold transversal if it respects some disjoint
qubit partition with all parts of size at most `r` (`main.tex:233-246`). -/
def IsRFoldTransversalClifford (r : ℕ) (U : CliffordGroup ι) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset ι),
    (∀ s ∈ P.parts, s.card ≤ r) ∧ U ∈ partitionCliffordSubgroup P

/-- A set `G` of logical Clifford gadgets is $r$-fold transversal if there exists a single disjoint
qubit partition of part size at most `r` respected by every gadget in `G` (`main.tex:233-246`). -/
def IsRFoldTransversalSet {C : StabilizerCode ι} (r : ℕ)
    (G : Set (logicalCliffordSubgroup C)) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset ι),
    (∀ s ∈ P.parts, s.card ≤ r) ∧ ∀ U ∈ G, U.1 ∈ partitionCliffordSubgroup P

/-- A Clifford unitary is transversal (`1`-fold transversal) if it respects the discrete singleton
partition `⊥` (`main.tex:200-204`). -/
def IsTransversalClifford (U : CliffordGroup ι) : Prop :=
  U ∈ partitionCliffordSubgroup (⊥ : Finpartition (Finset.univ : Finset ι))

/-- Characterization of `IsTransversalClifford`. -/
theorem isTransversalClifford_iff {U : CliffordGroup ι} :
    IsTransversalClifford U ↔
      U ∈ partitionCliffordSubgroup (⊥ : Finpartition (Finset.univ : Finset ι)) := by
  rfl

/-- Every transversal Clifford unitary is $1$-fold transversal. -/
theorem isTransversalClifford_implies_one_fold {U : CliffordGroup ι}
    (h : IsTransversalClifford U) : IsRFoldTransversalClifford 1 U := by
  refine ⟨⊥, ?_, h⟩
  intro s hs
  obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hs
  simp

private def foldSetoid (τ : ι → ι) (hτ : Function.Involutive τ) : Setoid ι where
  r a b := b = a ∨ b = τ a
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun {_ _} h ↦ by
       rcases h with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr (hτ _).symm,
     fun {_ _ _} h1 h2 ↦ by
       rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
       · exact Or.inr rfl
       · exact Or.inl (hτ _)⟩

private local instance instDecidableRelFoldSetoid (τ : ι → ι) (hτ : Function.Involutive τ) :
    DecidableRel (foldSetoid τ hτ).r :=
  fun a b ↦ inferInstanceAs (Decidable (b = a ∨ b = τ a))

/-- The qubit partition into orbits `{q, τ q}` of an involution `τ : ι → ι` (`main.tex:210`). -/
def foldPartition (τ : ι → ι) (hτ : Function.Involutive τ) :
    Finpartition (Finset.univ : Finset ι) :=
  Finpartition.ofSetoid (foldSetoid τ hτ)

/-- Every part of `foldPartition τ hτ` has cardinality at most `2`. -/
theorem card_le_two_of_mem_foldPartition {τ : ι → ι} (hτ : Function.Involutive τ)
    {s : Finset ι} (hs : s ∈ (foldPartition τ hτ).parts) : s.card ≤ 2 := by
  obtain ⟨a, ha⟩ := (foldPartition τ hτ).nonempty_of_mem_parts hs
  have hpart : (foldPartition τ hτ).part a = s := (foldPartition τ hτ).part_eq_of_mem hs ha
  rw [← hpart]
  have hsub : (foldPartition τ hτ).part a ⊆ {a, τ a} := by
    intro b hb
    have hrel : (foldSetoid τ hτ).r a b := Finpartition.mem_part_ofSetoid_iff_rel.mp hb
    rcases hrel with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- A Clifford unitary is fold-transversal with respect to an involution `τ` if it respects
`foldPartition τ hτ` (`main.tex:210`). -/
def IsFoldTransversalClifford (τ : ι → ι) (hτ : Function.Involutive τ)
    (U : CliffordGroup ι) : Prop :=
  U ∈ partitionCliffordSubgroup (foldPartition τ hτ)

/-- Every fold-transversal Clifford unitary is $2$-fold transversal. -/
theorem isFoldTransversalClifford_implies_two_fold {τ : ι → ι} (hτ : Function.Involutive τ)
    {U : CliffordGroup ι} (h : IsFoldTransversalClifford τ hτ U) :
    IsRFoldTransversalClifford 2 U :=
  ⟨foldPartition τ hτ, fun _ hs ↦ card_le_two_of_mem_foldPartition hτ hs, h⟩

end PartitionClifford

/-! ### 2. Theorem 1 and Its Corollaries -/

section TheoremOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma prime_dvd_finset_prod_parts {α : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset α} {f : α → ℕ} (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by have := hp.two_le; omega)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self _ _, hfa⟩
    · obtain ⟨b, hb, hfb⟩ := ih hfs
      exact ⟨b, Finset.mem_insert_of_mem hb, hfb⟩

/-- **Theorem 1 (per-gadget form)** (`main.tex:252`): if a set `G` of logical Clifford gadgets
on a stabilizer code `C` implements the full logical Clifford group and every gadget in `G` is
$r$-fold transversal (even allowing different partitions per gadget), then
`C.numLogicalQubits ≤ r`. -/
theorem theorem_one_k_fold_transversal_nogo_per_gadget (C : StabilizerCode ι)
    (enc : LogicalEncoding C) (r : ℕ) (G : Set (logicalCliffordSubgroup C))
    (hfull : ImplementsFullLogicalClifford C enc G)
    (hfold : ∀ U ∈ G, IsRFoldTransversalClifford r U.1) :
    C.numLogicalQubits ≤ r := by
  by_contra hlt
  push Not at hlt
  have hk : 1 ≤ C.numLogicalQubits := by omega
  obtain ⟨p, hp, hdvd, hprim⟩ := exists_zsigmondy_prime_even hk
  have hp2 : p ≠ 2 := (prime_ne_two_and_dvd_sub_or_add hk hp hdvd).1
  obtain ⟨M, hM_ord⟩ := exists_symplectic_order_prime_of_dvd hk hp hdvd
  obtain ⟨⟨U, hUG⟩, hU_log⟩ := Set.mem_range.mp
    ((implementsFullLogicalClifford_iff C enc G).mp hfull ▸ Set.mem_univ M)
  have hord_dvd : p ∣ orderOf (cliffordToSymplectic U.1) := by
    have h1 := orderOf_inducedLogicalSymplectic_dvd_physicalSymplectic C enc U
    rwa [hU_log, hM_ord] at h1
  obtain ⟨P, hP_card, Us, hUs⟩ := hfold U hUG
  have hprod_dvd : p ∣ ∏ s : P.parts, orderOf (cliffordToSymplectic (Us s)) := by
    rw [← hUs] at hord_dvd
    exact dvd_trans hord_dvd (orderOf_cliffordToSymplectic_blockTensorClifford_dvd_prod P Us)
  obtain ⟨s, _, hps⟩ := prime_dvd_finset_prod_parts hp hprod_dvd
  let e : s.1 ≃ Fin s.1.card := Fintype.equivFinOfCardEq (Fintype.card_coe s.1)
  let Ms : Matrix.symplecticGroup (Fin s.1.card) (ZMod 2) :=
    symplecticGroupCongr e (cliffordToSymplectic (Us s))
  have hMs_ord : orderOf Ms = orderOf (cliffordToSymplectic (Us s)) :=
    MulEquiv.orderOf_eq (symplecticGroupCongr e) _
  have hscard_lt : s.1.card < C.numLogicalQubits := lt_of_le_of_lt (hP_card s.1 s.2) hlt
  exact not_dvd_orderOf_symplectic_of_lt hp hp2 hprim hscard_lt Ms (hMs_ord ▸ hps)

/-- **Theorem 1** (`main.tex:252`): in order to implement the full logical Clifford group on a
stabilizer code `C` encoding $k = \text{C.numLogicalQubits}$ logical qubits using an $r$-fold
transversal set of Clifford gadgets, one must have $k \le r$. -/
theorem theorem_one_k_fold_transversal_nogo (C : StabilizerCode ι)
    (enc : LogicalEncoding C) (r : ℕ) (G : Set (logicalCliffordSubgroup C))
    (hfull : ImplementsFullLogicalClifford C enc G)
    (hfold : IsRFoldTransversalSet r G) :
    C.numLogicalQubits ≤ r := by
  rcases hfold with ⟨P, hP_card, hPG⟩
  exact theorem_one_k_fold_transversal_nogo_per_gadget C enc r G hfull
    fun U hU ↦ ⟨P, hP_card, hPG U hU⟩

/-- **Corollary to Theorem 1 (transversal case)** (`main.tex:255`): no stabilizer code with
multiple logical qubits ($k \ge 2$) admits a Clifford transversal implementation of the full
logical Clifford group. -/
theorem corollary_transversal_nogo (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (hk : 2 ≤ C.numLogicalQubits) (G : Set (logicalCliffordSubgroup C))
    (htrans : ∀ U ∈ G, IsTransversalClifford U.1) :
    ¬ ImplementsFullLogicalClifford C enc G := by
  intro hfull
  have hle := theorem_one_k_fold_transversal_nogo_per_gadget C enc 1 G hfull
    fun U hU ↦ isTransversalClifford_implies_one_fold (htrans U hU)
  omega

/-- **Corollary to Theorem 1 (fold-transversal case)** (`main.tex:255`): no stabilizer code with
more than two logical qubits ($k \ge 3$) admits a Clifford fold-transversal implementation (for
any involution `τ`) of the full logical Clifford group. -/
theorem corollary_fold_transversal_nogo (C : StabilizerCode ι) (enc : LogicalEncoding C)
    (hk : 3 ≤ C.numLogicalQubits) (τ : ι → ι) (hτ : Function.Involutive τ)
    (G : Set (logicalCliffordSubgroup C))
    (hfold : ∀ U ∈ G, IsFoldTransversalClifford τ hτ U.1) :
    ¬ ImplementsFullLogicalClifford C enc G := by
  intro hfull
  have hle := theorem_one_k_fold_transversal_nogo_per_gadget C enc 2 G hfull
    fun U hU ↦ isFoldTransversalClifford_implies_two_fold hτ (hfold U hU)
  omega

end TheoremOne

/-! ### 3. Tightness and Non-Vacuity Witness: Replicated `[[7k, k, 3]]` Steane Code -/

section SteaneTightness

/-- The $3 \times 7$ parity-check matrix of the classical $[7, 4, 3]$ Hamming code. -/
def hammingCheckMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun r j ↦ match r, j with
    | 0, 0 => 1 | 0, 2 => 1 | 0, 4 => 1 | 0, 6 => 1
    | 1, 1 => 1 | 1, 2 => 1 | 1, 5 => 1 | 1, 6 => 1
    | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 1
    | _, _ => 0

/-- The $[[7, 1, 3]]$ Steane CSS code (`main.tex:258`). -/
def steaneCode : CSSCode (Fin 3) (Fin 3) (Fin 7) where
  hX := hammingCheckMatrix
  hZ := hammingCheckMatrix
  orth := by decide

private lemma rank_hammingCheckMatrix : hammingCheckMatrix.rank = 3 := by
  refine le_antisymm ((hammingCheckMatrix.rank_le_card_height).trans (by simp)) ?_
  rw [← Matrix.finrank_generatedBy]
  have hli : LinearIndependent (ZMod 2) (fun r : Fin 3 ↦ hammingCheckMatrix r) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h3 := congrFun hg 3
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      hammingCheckMatrix, Matrix.of_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h3
    intro i; fin_cases i <;> assumption
  have hli' : LinearIndependent (ZMod 2)
      (fun r : Fin 3 ↦ (⟨hammingCheckMatrix r, hammingCheckMatrix.row_mem_generatedBy r⟩ :
        hammingCheckMatrix.generatedBy)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    exact Fintype.linearIndependent_iff.mp hli g (by
      have := congrArg Subtype.val hg; simpa using this)
  have hcard := LinearIndependent.fintype_card_le_finrank hli'
  simpa using hcard

/-- The Steane code encodes `1` logical qubit (`[[7, 1, 3]]`). -/
theorem numLogicalQubits_steaneCode : steaneCode.toStabilizerCode.numLogicalQubits = 1 := by
  rw [steaneCode.numLogicalQubits_toStabilizerCode]
  simp [steaneCode, rank_hammingCheckMatrix]

/-- The Steane code has minimum distance `3` (`[[7, 1, 3]]`). -/
theorem minDist_steaneCode : steaneCode.toStabilizerCode.minDist = 3 := by
  have hk : 0 < steaneCode.toStabilizerCode.numLogicalQubits := by
    rw [numLogicalQubits_steaneCode]; omega
  rw [steaneCode.minDist_toStabilizerCode hk]
  have hdist : steaneCode.distX = 3 := by
    rw [steaneCode.distX_def]
    have hmem3 : 3 ∈ {w : ℕ | ∃ z : Fin 7 → ZMod 2, steaneCode.hX *ᵥ z = 0 ∧
        z ∉ steaneCode.hZ.generatedBy ∧ hammingNorm z = w} := by
      refine ⟨fun j ↦ if j ∈ ({0, 1, 2} : Finset (Fin 7)) then 1 else 0, by decide, ?_, by decide⟩
      intro hgen
      have hall : ∀ v : Fin 7 → ZMod 2, v ∈ hammingCheckMatrix.generatedBy →
          v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 = 0 := by
        intro v hv
        rw [Matrix.mem_generatedBy_iff] at hv
        rcases hv with ⟨c, rfl⟩
        have h : ∀ x0 x1 x2 : ZMod 2,
            let f : Fin 3 → ZMod 2 := ![x0, x1, x2]
            (f ᵥ* hammingCheckMatrix) 0 + (f ᵥ* hammingCheckMatrix) 1 +
              (f ᵥ* hammingCheckMatrix) 2 + (f ᵥ* hammingCheckMatrix) 3 +
              (f ᵥ* hammingCheckMatrix) 4 + (f ᵥ* hammingCheckMatrix) 5 +
              (f ᵥ* hammingCheckMatrix) 6 = 0 := by decide
        have hfc : c = ![c 0, c 1, c 2] := by ext r; fin_cases r <;> rfl
        rw [hfc]; exact h (c 0) (c 1) (c 2)
      have := hall _ hgen
      revert this; decide
    refine le_antisymm (Nat.sInf_le hmem3) (le_csInf ⟨3, hmem3⟩ ?_)
    rintro w ⟨z, hz, hz_not, rfl⟩
    have hz_ne : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ steaneCode.hZ.generatedBy.zero_mem)
    -- The columns of hammingCheckMatrix are nonzero and pairwise distinct, so no nonzero
    -- codeword has Hamming weight 1 or 2.
    have hcol_ne : ∀ j : Fin 7, ∃ r : Fin 3, hammingCheckMatrix r j ≠ 0 := by decide
    have hcol_inj : ∀ j₁ j₂ : Fin 7, j₁ ≠ j₂ →
        ∃ r : Fin 3, hammingCheckMatrix r j₁ ≠ hammingCheckMatrix r j₂ := by decide
    have hz01 : ∀ j : Fin 7, z j ≠ 0 → z j = 1 := fun j hj ↦ by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (z j) with h | h
      · exact (hj h).elim
      · exact h
    set supp : Finset (Fin 7) := Finset.univ.filter (fun j ↦ z j ≠ 0)
    have hnorm : hammingNorm z = supp.card := rfl
    rw [hnorm]
    have hsupp_ne : supp.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hz_ne; ext j
      by_contra hj
      have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [h] at this; exact Finset.notMem_empty _ this
    by_contra hlt
    push Not at hlt
    have hcard_pos : 0 < supp.card := Finset.card_pos.mpr hsupp_ne
    have hmul_supp : ∀ r : Fin 3, ∑ j ∈ supp, hammingCheckMatrix r j = 0 := fun r ↦ by
      have hr := congrFun hz r
      simp only [steaneCode, Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
      rw [← Finset.sum_subset (Finset.subset_univ supp)] at hr
      · rw [← hr]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hz01 j (Finset.mem_filter.mp hj).2, mul_one]
      · intro j _ hj
        have hzj : z j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [hzj, mul_zero]
    interval_cases hcard : supp.card
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨r, hr⟩ := hcol_ne j
      have h0 := hmul_supp r
      rw [hj, Finset.sum_singleton] at h0
      exact hr h0
    · obtain ⟨j₁, j₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨r, hr⟩ := hcol_inj j₁ j₂ hne
      have h0 := hmul_supp r
      rw [hpair, Finset.sum_pair hne] at h0
      have heq : hammingCheckMatrix r j₁ = hammingCheckMatrix r j₂ := by
        have h1 := congrArg (· + hammingCheckMatrix r j₂) h0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using h1
      exact hr heq
  have hdistZ : steaneCode.distZ = steaneCode.distX := by
    rw [steaneCode.distZ_def, steaneCode.distX_def]; rfl
  rw [hdistZ, hdist, min_self]

/-- The $[[7k, k, 3]]$ aggregate stabilizer code obtained by replicating the Steane code across
`k` logical blocks (`main.tex:258`). -/
def steaneCodeReplicated (k : ℕ) : CSSCode (Fin k × Fin 3) (Fin k × Fin 3) (Fin k × Fin 7) :=
  steaneCode.replicate (Fin k)

/-- `steaneCodeReplicated k` encodes `k` logical qubits (`main.tex:258`). -/
theorem numLogicalQubits_steaneCodeReplicated (k : ℕ) :
    (steaneCodeReplicated k).toStabilizerCode.numLogicalQubits = k := by
  rw [steaneCodeReplicated, CSSCode.numLogicalQubits_replicate, numLogicalQubits_steaneCode]
  simp

/-- `steaneCodeReplicated k` has minimum distance `3` for every `1 ≤ k` (`main.tex:258`). -/
theorem minDist_steaneCodeReplicated {k : ℕ} (hk : 1 ≤ k) :
    (steaneCodeReplicated k).toStabilizerCode.minDist = 3 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [steaneCodeReplicated, CSSCode.minDist_replicate, minDist_steaneCode]

private lemma matrix_reindex_mul {m n p m' n' p' : Type*} [Fintype n] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (ep : p ≃ p') (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    Matrix.reindex em ep (A * B) = Matrix.reindex em en A * Matrix.reindex en ep B := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv en (fun j ↦ A (em.symm x) j * B j (ep.symm y))
    (fun j' ↦ A (em.symm x) (en.symm j') * B (en.symm j') (ep.symm y)) (fun j ↦ by simp)

private lemma pauli_toMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Q : PauliOp β) :
    let eB : (α → ZMod 2) ≃ (β → ZMod 2) := Equiv.arrowCongr e (Equiv.refl (ZMod 2))
    (PauliOp.mk Q.phase (Q.xVec ∘ e) (Q.zVec ∘ e)).toMatrix =
      Matrix.reindex eB.symm eB.symm Q.toMatrix := by
  classical
  intro eB
  ext x y
  simp only [PauliOp.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, eB,
    Equiv.symm_symm, Function.comp_apply]
  have hiff : x = y + (Q.xVec ∘ e) ↔
      (e.arrowCongr (Equiv.refl (ZMod 2))) x = (e.arrowCongr (Equiv.refl (ZMod 2))) y + Q.xVec := by
    constructor
    · intro h; ext b
      simpa [Equiv.arrowCongr_apply, Pi.add_apply] using congrFun h (e.symm b)
    · intro h; ext a
      simpa [Equiv.arrowCongr_apply, Pi.add_apply] using congrFun h (e a)
  by_cases hxy : x = y + (Q.xVec ∘ e)
  · have hxy' := hiff.mp hxy
    simp only [hxy, ↓reduceIte]
    rw [← hxy]
    simp only [hxy', ↓reduceIte]
    congr 1
    exact Fintype.prod_equiv e (fun a ↦ (-1 : ℂ) ^ (Q.zVec (e a) * y a).val)
      (fun b ↦ (-1 : ℂ) ^ (Q.zVec b * (e.arrowCongr (Equiv.refl (ZMod 2))) y b).val)
      (fun a ↦ by simp [Equiv.arrowCongr_apply])
  · have hxy' := mt hiff.mpr hxy
    simp only [hxy, hxy', ↓reduceIte]

private lemma cliffordCongr_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (U : CliffordGroup β) :
    let eB : (α → ZMod 2) ≃ (β → ZMod 2) := Equiv.arrowCongr e (Equiv.refl (ZMod 2))
    (Matrix.reindex eB.symm eB.symm U.1.1) ∈ Matrix.unitaryGroup (α → ZMod 2) ℂ := by
  intro eB
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    ← matrix_reindex_mul eB.symm eB.symm eB.symm]
  have hUU : U.1.1 * U.1.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.1.2
  rw [hUU]
  ext x y
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Reindexing a Clifford unitary along a qubit bijection `e : α ≃ β`. -/
def cliffordCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (U : CliffordGroup β) : CliffordGroup α :=
  let eB : (α → ZMod 2) ≃ (β → ZMod 2) := Equiv.arrowCongr e (Equiv.refl (ZMod 2))
  ⟨⟨Matrix.reindex eB.symm eB.symm U.1.1, cliffordCongr_mem e U⟩, by
    rw [mem_cliffordGroup_iff]
    intro P
    let Pb : PauliOp β := ⟨P.phase, P.xVec ∘ e.symm, P.zVec ∘ e.symm⟩
    let Qb : PauliOp β := cliffordConjPauli U Pb
    let Q : PauliOp α := ⟨Qb.phase, Qb.xVec ∘ e, Qb.zVec ∘ e⟩
    have hPeq : P = ⟨Pb.phase, Pb.xVec ∘ e, Pb.zVec ∘ e⟩ := by
      ext <;> simp [Pb]
    have hPmat : P.toMatrix = Matrix.reindex eB.symm eB.symm Pb.toMatrix := by
      rw [hPeq]; exact pauli_toMatrix_reindex e Pb
    have hQmat : Q.toMatrix = Matrix.reindex eB.symm eB.symm Qb.toMatrix :=
      pauli_toMatrix_reindex e Qb
    refine ⟨Q, ?_⟩
    rw [hPmat, hQmat, Matrix.conjTranspose_reindex, ← matrix_reindex_mul eB.symm eB.symm eB.symm,
      ← matrix_reindex_mul eB.symm eB.symm eB.symm, cliffordConjPauli_toMatrix]⟩

/-- Entry evaluation for `cliffordCongr e U`. -/
theorem coe_cliffordCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (U : CliffordGroup β) (a b : α → ZMod 2) :
    (cliffordCongr e U).1.1 a b = U.1.1 (fun i ↦ a (e.symm i)) (fun i ↦ b (e.symm i)) := by
  rfl

private lemma cliffordConjPauli_cliffordCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (U : CliffordGroup β) (P : PauliOp α) :
    let Pb : PauliOp β := ⟨P.phase, P.xVec ∘ e.symm, P.zVec ∘ e.symm⟩
    let Qb : PauliOp β := cliffordConjPauli U Pb
    cliffordConjPauli (cliffordCongr e U) P = ⟨Qb.phase, Qb.xVec ∘ e, Qb.zVec ∘ e⟩ := by
  intro Pb Qb
  rw [cliffordConjPauli_eq_iff]
  let eB : (α → ZMod 2) ≃ (β → ZMod 2) := Equiv.arrowCongr e (Equiv.refl (ZMod 2))
  have hPeq : P = ⟨Pb.phase, Pb.xVec ∘ e, Pb.zVec ∘ e⟩ := by ext <;> simp [Pb]
  have hPmat : P.toMatrix = Matrix.reindex eB.symm eB.symm Pb.toMatrix := by
    rw [hPeq]; exact pauli_toMatrix_reindex e Pb
  have hQmat : (PauliOp.mk Qb.phase (Qb.xVec ∘ e) (Qb.zVec ∘ e)).toMatrix =
      Matrix.reindex eB.symm eB.symm Qb.toMatrix := pauli_toMatrix_reindex e Qb
  change Matrix.reindex eB.symm eB.symm U.1.1 * P.toMatrix *
      (Matrix.reindex eB.symm eB.symm U.1.1)ᴴ = _
  rw [hPmat, hQmat, Matrix.conjTranspose_reindex, ← matrix_reindex_mul eB.symm eB.symm eB.symm,
    ← matrix_reindex_mul eB.symm eB.symm eB.symm, cliffordConjPauli_toMatrix]

private def sndSetoid (k : ℕ) : Setoid (Fin k × Fin 7) :=
  Setoid.ker Prod.snd

private local instance instDecidableRelSndSetoid (k : ℕ) : DecidableRel (sndSetoid k).r :=
  fun a b ↦ inferInstanceAs (Decidable (a.2 = b.2))

/-- **Tightness and non-vacuity witness for Theorem 1** (`main.tex:258`): for every $k \ge 1$, the
$[[7k, k, 3]]$ replicated Steane code admits a $k$-fold transversal implementation of the full
logical Clifford group `Sp(2k, 2)`. -/
theorem steaneCodeReplicated_tightness (k : ℕ) (hk : 1 ≤ k) :
    ∃ (enc : LogicalEncoding (steaneCodeReplicated k).toStabilizerCode)
      (G : Set (logicalCliffordSubgroup (steaneCodeReplicated k).toStabilizerCode)),
      IsRFoldTransversalSet k G ∧
      ImplementsFullLogicalClifford (steaneCodeReplicated k).toStabilizerCode enc G := by
  let C := (steaneCodeReplicated k).toStabilizerCode
  have hk_eq : C.numLogicalQubits = k := numLogicalQubits_steaneCodeReplicated k
  -- Partition Fin k × Fin 7 into the 7 vertical slices s_j = {(i, j) | i : Fin k}, each of size k.
  let P : Finpartition (Finset.univ : Finset (Fin k × Fin 7)) :=
    Finpartition.ofSetoid (sndSetoid k)
  have hpart_eq : ∀ (j : Fin 7) (i : Fin k),
      P.part (i, j) = Finset.univ.filter (fun p : Fin k × Fin 7 ↦ p.2 = j) := by
    intro j i
    ext p
    simp only [P, Finpartition.mem_part_ofSetoid_iff_rel, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact eq_comm
  have hpart_card : ∀ s ∈ P.parts, s.card ≤ k := by
    intro s hs
    obtain ⟨⟨i, j⟩, hij⟩ := P.nonempty_of_mem_parts hs
    rw [← P.part_eq_of_mem hs hij, hpart_eq j i]
    let S : Finset (Fin k × Fin 7) := Finset.univ.filter (fun p : Fin k × Fin 7 ↦ p.2 = j)
    let e : Fin k ≃ S :=
      { toFun := fun i' ↦ ⟨(i', j), by simp [S]⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨i', j'⟩, hmem⟩ ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          subst hmem; rfl }
    have hcard : S.card = k := by
      rw [← Fintype.card_coe]; simpa using (Fintype.card_congr e).symm
    exact le_of_eq hcard
  -- Equivalence from any block s : P.parts to Fin k via the first coordinate.
  have hs_snd : ∀ s : P.parts, ∃ j : Fin 7, ∀ p : s.1, p.1.2 = j := by
    intro s
    obtain ⟨⟨i, j⟩, hij⟩ := P.nonempty_of_mem_parts s.2
    refine ⟨j, fun p ↦ ?_⟩
    have hmem : p.1 ∈ P.part (i, j) := by rw [P.part_eq_of_mem s.2 hij]; exact p.2
    rw [hpart_eq j i, Finset.mem_filter] at hmem
    exact hmem.2
  let sliceEquiv : ∀ s : P.parts, s.1 ≃ Fin k := fun s ↦
    let j := (hs_snd s).choose
    have hj := (hs_snd s).choose_spec
    have hs_eq : s.1 = Finset.univ.filter (fun p : Fin k × Fin 7 ↦ p.2 = j) := by
      obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := P.nonempty_of_mem_parts s.2
      have hjj : j₀ = j := hj ⟨(i₀, j₀), hij₀⟩
      subst hjj
      rw [← P.part_eq_of_mem s.2 hij₀, hpart_eq j i₀]
    { toFun := fun p ↦ p.1.1
      invFun := fun i ↦ ⟨(i, j), by rw [hs_eq]; simp⟩
      left_inv := fun p ↦ by apply Subtype.ext; exact Prod.ext rfl (hj p).symm
      right_inv := fun _ ↦ rfl }
  let e7 : P.parts ≃ Fin 7 :=
    { toFun := fun s ↦ (hs_snd s).choose
      invFun := fun j ↦ ⟨P.part (⟨0, hk⟩, j), P.part_mem.mpr (Finset.mem_univ _)⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        let j := (hs_snd s).choose
        have hj := (hs_snd s).choose_spec
        obtain ⟨⟨i₁, j₁⟩, hij₁⟩ := P.nonempty_of_mem_parts s.2
        have hjj : j₁ = j := hj ⟨(i₁, j₁), hij₁⟩
        subst hjj
        change P.part (⟨0, hk⟩, j) = s.1
        rw [← P.part_eq_of_mem s.2 hij₁, hpart_eq j i₁, hpart_eq j ⟨0, hk⟩]
      right_inv := fun j ↦ by
        have h := (hs_snd ⟨P.part (⟨0, hk⟩, j), P.part_mem.mpr (Finset.mem_univ _)⟩).choose_spec
          ⟨(⟨0, hk⟩, j), P.mem_part_self.mpr (Finset.mem_univ _)⟩
        exact h.symm }
  -- Map each U : CliffordGroup (Fin k) to the 7-fold replicated k-fold transversal Clifford U^{⊗7}.
  let liftU : CliffordGroup (Fin k) → CliffordGroup (Fin k × Fin 7) := fun U ↦
    blockTensorClifford P (fun s ↦ cliffordCongr (sliceEquiv s) U)
  have hrow_card : ∀ r : Fin 3, (Finset.univ.filter (fun j : Fin 7 ↦
      hammingCheckMatrix r j = 1)).card = 4 := by decide
  have hrow_01 : ∀ (r : Fin 3) (j : Fin 7),
      hammingCheckMatrix r j = 0 ∨ hammingCheckMatrix r j = 1 := fun r j ↦
    (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (hammingCheckMatrix r j)
  -- Helper: any slice-replicated zero-phase Pauli along row r of H is mapped into C.stabilizer.
  have hgen_slice : ∀ (U : CliffordGroup (Fin k)) (r : Fin 3) (G : PauliOp (Fin k × Fin 7))
      (Q₀ : PauliOp (Fin k)), G.phase = 0 →
      (∀ s : P.parts,
        (hammingCheckMatrix r (e7 s) = 0 →
          (PauliOp.mk (restrictPauli s.1 G).phase
            ((restrictPauli s.1 G).xVec ∘ (sliceEquiv s).symm)
            ((restrictPauli s.1 G).zVec ∘ (sliceEquiv s).symm)) = 1) ∧
        (hammingCheckMatrix r (e7 s) = 1 →
          (PauliOp.mk (restrictPauli s.1 G).phase
            ((restrictPauli s.1 G).xVec ∘ (sliceEquiv s).symm)
            ((restrictPauli s.1 G).zVec ∘ (sliceEquiv s).symm)) = Q₀)) →
      cliffordConjPauli (liftU U) G ∈ C.stabilizer := by
    intro U r G Q₀ hGphase hslice
    let Q : PauliOp (Fin k) := cliffordConjPauli U Q₀
    let Qs : ∀ s : P.parts, PauliOp s.1 := fun s ↦
      cliffordConjPauli (cliffordCongr (sliceEquiv s) U) (restrictPauli s.1 G)
    have hQs_val : ∀ s : P.parts,
        (hammingCheckMatrix r (e7 s) = 0 → Qs s = 1) ∧
        (hammingCheckMatrix r (e7 s) = 1 →
          Qs s = ⟨Q.phase, Q.xVec ∘ sliceEquiv s, Q.zVec ∘ sliceEquiv s⟩) := by
      intro s
      have hEq_s := cliffordConjPauli_cliffordCongr (sliceEquiv s) U (restrictPauli s.1 G)
      dsimp only at hEq_s
      constructor
      · intro h0
        change cliffordConjPauli (cliffordCongr (sliceEquiv s) U) (restrictPauli s.1 G) = 1
        rw [hEq_s, (hslice s).1 h0, cliffordConjPauli_one_right]
        ext <;> rfl
      · intro h1
        change cliffordConjPauli (cliffordCongr (sliceEquiv s) U) (restrictPauli s.1 G) = _
        rw [hEq_s, (hslice s).2 h1]
    rw [cliffordConjPauli_blockTensorClifford]
    dsimp only
    rw [CSSCode.mem_stabilizer_toStabilizerCode_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hGphase, zero_add]
      have hterm : ∀ s : P.parts,
          (Qs s).phase = if hammingCheckMatrix r (e7 s) = 1 then Q.phase else 0 := by
        intro s
        rcases hrow_01 r (e7 s) with h0 | h1
        · have hne : hammingCheckMatrix r (e7 s) ≠ 1 := by rw [h0]; decide
          simp only [hne, ↓reduceIte]
          rw [(hQs_val s).1 h0]; rfl
        · simp only [h1, ↓reduceIte]
          rw [(hQs_val s).2 h1]
      change ∑ s : P.parts, (Qs s).phase = 0
      simp_rw [hterm]
      rw [Fintype.sum_equiv e7 _ (fun j ↦ if hammingCheckMatrix r j = 1 then Q.phase else 0)
        (fun _ ↦ rfl), Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        hrow_card r, nsmul_eq_mul]
      have h4 : (4 : ZMod 4) = 0 := by decide
      rw [Nat.cast_ofNat, h4, zero_mul]
    · rw [Matrix.mem_generatedBy_iff]
      refine ⟨fun ir ↦ if ir.2 = r then Q.xVec ir.1 else 0, ?_⟩
      ext ⟨i, j⟩
      simp only [Matrix.vecMul, dotProduct, steaneCodeReplicated, CSSCode.hX_replicate,
        Matrix.of_apply, steaneCode]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          let s : P.parts := ⟨P.part (i, j), P.part_mem.mpr (Finset.mem_univ _)⟩
          have hsj : e7 s = j :=
            ((hs_snd s).choose_spec ⟨(i, j), P.mem_part_self.mpr (Finset.mem_univ _)⟩).symm
          change (Q.xVec i) * hammingCheckMatrix r j =
            (Qs s).xVec ⟨(i, j), P.mem_part_self.mpr (Finset.mem_univ _)⟩
          rcases hrow_01 r j with h0 | h1
          · rw [h0, mul_zero, (hQs_val s).1 (by rw [hsj]; exact h0)]; rfl
          · rw [h1, mul_one, (hQs_val s).2 (by rw [hsj]; exact h1)]; rfl
        · intro r' _ hr'; simp [hr']
        · intro h; exact (h (Finset.mem_univ r)).elim
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
    · rw [Matrix.mem_generatedBy_iff]
      refine ⟨fun ir ↦ if ir.2 = r then Q.zVec ir.1 else 0, ?_⟩
      ext ⟨i, j⟩
      simp only [Matrix.vecMul, dotProduct, steaneCodeReplicated, CSSCode.hZ_replicate,
        Matrix.of_apply, steaneCode]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single r]
        · simp only [↓reduceIte]
          let s : P.parts := ⟨P.part (i, j), P.part_mem.mpr (Finset.mem_univ _)⟩
          have hsj : e7 s = j :=
            ((hs_snd s).choose_spec ⟨(i, j), P.mem_part_self.mpr (Finset.mem_univ _)⟩).symm
          change (Q.zVec i) * hammingCheckMatrix r j =
            (Qs s).zVec ⟨(i, j), P.mem_part_self.mpr (Finset.mem_univ _)⟩
          rcases hrow_01 r j with h0 | h1
          · rw [h0, mul_zero, (hQs_val s).1 (by rw [hsj]; exact h0)]; rfl
          · rw [h1, mul_one, (hQs_val s).2 (by rw [hsj]; exact h1)]; rfl
        · intro r' _ hr'; simp [hr']
        · intro h; exact (h (Finset.mem_univ r)).elim
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
  -- Show liftU U preserves C.stabilizer for every U : CliffordGroup (Fin k).
  have hlift_mem : ∀ U : CliffordGroup (Fin k), liftU U ∈ logicalCliffordSubgroup C := by
    intro U
    rw [mem_logicalCliffordSubgroup_iff]
    intro R hR
    rw [CSSCode.stabilizer_toStabilizerCode_eq_closure] at hR
    refine Subgroup.closure_induction
      (p := fun x _ ↦ cliffordConjPauli (liftU U) x ∈ C.stabilizer) ?_ ?_ ?_ ?_ hR
    · rintro x (⟨⟨i₀, r⟩, rfl⟩ | ⟨⟨i₀, r⟩, rfl⟩)
      · refine hgen_slice U r _ (PauliOp.pauliX (Pi.single i₀ 1)) (PauliOp.phase_pauliX _)
            fun s ↦ ⟨?_, ?_⟩
        · intro h0
          dsimp only [e7, Equiv.coe_fn_mk] at h0
          ext
          · simp [restrictPauli]
          · rename_i i'
            simp only [restrictPauli, PauliOp.xVec_pauliX, steaneCodeReplicated,
              CSSCode.hX_replicate, Matrix.of_apply, Function.comp_apply, steaneCode,
              PauliOp.xVec_one, Pi.zero_apply]
            rw [(hs_snd s).choose_spec ((sliceEquiv s).symm i'), h0]; split_ifs <;> rfl
          · rename_i i'; simp [restrictPauli]
        · intro h1
          dsimp only [e7, Equiv.coe_fn_mk] at h1
          ext
          · simp [restrictPauli]
          · rename_i i'
            have hfst : ((sliceEquiv s).symm i').1.1 = i' := (sliceEquiv s).apply_symm_apply i'
            simp only [restrictPauli, PauliOp.xVec_pauliX, steaneCodeReplicated,
              CSSCode.hX_replicate, Matrix.of_apply, Function.comp_apply, steaneCode,
              Pi.single_apply]
            rw [(hs_snd s).choose_spec ((sliceEquiv s).symm i'), h1, hfst]
            simp only [eq_comm]
          · rename_i i'; simp [restrictPauli]
      · refine hgen_slice U r _ (PauliOp.pauliZ (Pi.single i₀ 1)) (PauliOp.phase_pauliZ _)
            fun s ↦ ⟨?_, ?_⟩
        · intro h0
          dsimp only [e7, Equiv.coe_fn_mk] at h0
          ext
          · simp [restrictPauli]
          · rename_i i'; simp [restrictPauli]
          · rename_i i'
            simp only [restrictPauli, PauliOp.zVec_pauliZ, steaneCodeReplicated,
              CSSCode.hZ_replicate, Matrix.of_apply, Function.comp_apply, steaneCode,
              PauliOp.zVec_one, Pi.zero_apply]
            rw [(hs_snd s).choose_spec ((sliceEquiv s).symm i'), h0]; split_ifs <;> rfl
        · intro h1
          dsimp only [e7, Equiv.coe_fn_mk] at h1
          ext
          · simp [restrictPauli]
          · rename_i i'; simp [restrictPauli]
          · rename_i i'
            have hfst : ((sliceEquiv s).symm i').1.1 = i' := (sliceEquiv s).apply_symm_apply i'
            simp only [restrictPauli, PauliOp.zVec_pauliZ, steaneCodeReplicated,
              CSSCode.hZ_replicate, Matrix.of_apply, Function.comp_apply, steaneCode,
              Pi.single_apply]
            rw [(hs_snd s).choose_spec ((sliceEquiv s).symm i'), h1, hfst]
            simp only [eq_comm]
    · rw [cliffordConjPauli_one_right]; exact C.stabilizer.one_mem
    · intro x y _ _ hx hy; rw [cliffordConjPauli_mul_right]; exact C.stabilizer.mul_mem hx hy
    · intro x _ hx
      have hinv : cliffordConjPauli (liftU U) x⁻¹ = (cliffordConjPauli (liftU U) x)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← cliffordConjPauli_mul_right, inv_mul_cancel, cliffordConjPauli_one_right])
      rw [hinv]; exact C.stabilizer.inv_mem hx
  -- Construct canonical logical symplectic basis {X̄_i, Z̄_i} supported on all 7 qubits of block i.
  let logicalVec : Fin k ⊕ Fin k → (Fin k × Fin 7 → ZMod 2 × ZMod 2) := fun idx p ↦
    match idx with
    | .inl i => (if p.1 = i then 1 else 0, 0)
    | .inr i => (0, if p.1 = i then 1 else 0)
  have hrow_sum_zero : ∀ r : Fin 3, ∑ j : Fin 7, hammingCheckMatrix r j = 0 := by decide
  have hlog_ortho : ∀ idx : Fin k ⊕ Fin k, logicalVec idx ∈ symplecticOrtho C := by
    intro idx v hv
    rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hv
    rcases Matrix.mem_generatedBy_iff.mp hv.1 with ⟨cx, hcx⟩
    rcases Matrix.mem_generatedBy_iff.mp hv.2 with ⟨cz, hcz⟩
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Fintype.sum_prod_type]
    cases idx with
    | inl i =>
      have h1 : ∀ i' : Fin k, ∀ j : Fin 7,
          ((v (i', j)).1 * (logicalVec (.inl i) (i', j)).2 +
            (v (i', j)).2 * (logicalVec (.inl i) (i', j)).1) =
          if i' = i then (v (i', j)).2 else 0 := fun i' j ↦ by
        simp only [logicalVec, mul_zero, zero_add]; split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hvz : ∀ j : Fin 7, (v (i, j)).2 = ∑ r : Fin 3, cz (i, r) * hammingCheckMatrix r j :=
          fun j ↦ by
            have := congrFun hcz (i, j)
            simp only [Matrix.vecMul, dotProduct, steaneCodeReplicated, CSSCode.hZ_replicate,
              Matrix.of_apply, steaneCode] at this
            rw [Fintype.sum_prod_type, Finset.sum_eq_single i] at this
            · simpa using this.symm
            · intro i' _ hi'; simp [hi']
            · intro h; exact (h (Finset.mem_univ i)).elim
        simp_rw [hvz]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [← Finset.mul_sum, hrow_sum_zero r, mul_zero]
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
    | inr i =>
      have h1 : ∀ i' : Fin k, ∀ j : Fin 7,
          ((v (i', j)).1 * (logicalVec (.inr i) (i', j)).2 +
            (v (i', j)).2 * (logicalVec (.inr i) (i', j)).1) =
          if i' = i then (v (i', j)).1 else 0 := fun i' j ↦ by
        simp only [logicalVec, mul_zero, add_zero]; split_ifs <;> simp
      simp_rw [h1]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hvx : ∀ j : Fin 7, (v (i, j)).1 = ∑ r : Fin 3, cx (i, r) * hammingCheckMatrix r j :=
          fun j ↦ by
            have := congrFun hcx (i, j)
            simp only [Matrix.vecMul, dotProduct, steaneCodeReplicated, CSSCode.hX_replicate,
              Matrix.of_apply, steaneCode] at this
            rw [Fintype.sum_prod_type, Finset.sum_eq_single i] at this
            · simpa using this.symm
            · intro i' _ hi'; simp [hi']
            · intro h; exact (h (Finset.mem_univ i)).elim
        simp_rw [hvx]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [← Finset.mul_sum, hrow_sum_zero r, mul_zero]
      · intro i' _ hi'; simp [hi']
      · intro h; exact (h (Finset.mem_univ i)).elim
  let qVec : Fin k ⊕ Fin k → LogicalSymplecticSpace C :=
    fun idx ↦ Submodule.Quotient.mk ⟨logicalVec idx, hlog_ortho idx⟩
  have hsum7 : (∑ _ : Fin 7, (1 : ZMod 2)) = 1 := by decide
  have hqForm : ∀ a b : Fin k ⊕ Fin k,
      logicalSymplecticForm C (qVec a) (qVec b) = Matrix.J (Fin k) (ZMod 2) a b := by
    intro a b
    rw [logicalSymplecticForm_mk, PauliOp.symplecticInner_def, Fintype.sum_prod_type]
    have hneg1 : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
      ext i j; simp [Matrix.neg_apply]
    cases a with
    | inl i₁ =>
      cases b with
      | inl i₂ => simp [logicalVec, Matrix.J, Matrix.fromBlocks_apply₁₁]
      | inr i₂ =>
        simp only [logicalVec, Matrix.J, Matrix.fromBlocks_apply₁₂, hneg1, Matrix.one_apply,
          mul_zero, add_zero]
        by_cases h12 : i₁ = i₂
        · subst h12
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single i₁]
          · simpa using hsum7
          · intro i' _ hi'; simp [hi']
          · intro h; exact (h (Finset.mem_univ i₁)).elim
        · simp only [h12, ↓reduceIte]
          refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hi1 : i' = i₁
          · subst hi1; simp [h12]
          · simp [hi1]
    | inr i₁ =>
      cases b with
      | inl i₂ =>
        simp only [logicalVec, Matrix.J, Matrix.fromBlocks_apply₂₁, hneg1, Matrix.one_apply,
          mul_zero, zero_add]
        by_cases h12 : i₁ = i₂
        · subst h12
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single i₁]
          · simpa using hsum7
          · intro i' _ hi'; simp [hi']
          · intro h; exact (h (Finset.mem_univ i₁)).elim
        · simp only [h12, ↓reduceIte]
          refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hi1 : i' = i₁
          · subst hi1; simp [h12]
          · simp [hi1]
      | inr i₂ => simp [logicalVec, Matrix.J, Matrix.fromBlocks_apply₂₂]
  have hli : LinearIndependent (ZMod 2) qVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg idx
    let mate : Fin k ⊕ Fin k := match idx with | .inl i => .inr i | .inr i => .inl i
    have h0 := congrArg (fun q ↦ logicalSymplecticForm C q (qVec mate)) hg
    rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at h0
    simp_rw [map_smul, LinearMap.smul_apply, hqForm, smul_eq_mul] at h0
    have hJmate : ∀ a : Fin k ⊕ Fin k,
        Matrix.J (Fin k) (ZMod 2) a mate = if a = idx then 1 else 0 := by
      intro a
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
  have hspan : ⊤ ≤ Submodule.span (ZMod 2) (Set.range qVec) := by
    have hfin_eq : Module.finrank (ZMod 2) (LogicalSymplecticSpace C) =
        Fintype.card (Fin k ⊕ Fin k) := by
      rw [finrank_logicalSymplecticSpace, hk_eq, Fintype.card_sum, Fintype.card_fin, two_mul]
    have htop := Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hli).trans hfin_eq.symm)
    exact htop.symm.le
  let b0 : Module.Basis (Fin k ⊕ Fin k) (ZMod 2) (LogicalSymplecticSpace C) :=
    Module.Basis.mk hli hspan
  let eIdx : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits ≃ Fin k ⊕ Fin k :=
    Equiv.sumCongr (finCongr hk_eq) (finCongr hk_eq)
  let b : Module.Basis (Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits) (ZMod 2)
      (LogicalSymplecticSpace C) := b0.reindex eIdx.symm
  have hb_app : ∀ z, b z = qVec (eIdx z) := fun z ↦ by
    simp [b, b0, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hb_J : LinearMap.BilinForm.toMatrix b (logicalSymplecticForm C) =
      Matrix.J (Fin C.numLogicalQubits) (ZMod 2) := by
    ext x y
    rw [LinearMap.BilinForm.toMatrix_apply, hb_app x, hb_app y, hqForm]
    have hneg1 : ∀ m, (-1 : Matrix (Fin m) (Fin m) (ZMod 2)) = 1 := fun m ↦ by
      ext i j; simp [Matrix.neg_apply]
    cases x <;> cases y <;> simp [eIdx, Matrix.J, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      hneg1, Matrix.one_apply, Fin.ext_iff]
  let enc : LogicalEncoding C := ⟨b, hb_J⟩
  let G : Set (logicalCliffordSubgroup C) :=
    Set.range (fun U : CliffordGroup (Fin k) ↦ ⟨liftU U, hlift_mem U⟩)
  refine ⟨enc, G, ⟨P, hpart_card, ?_⟩, ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact ⟨fun s ↦ cliffordCongr (sliceEquiv s) U, rfl⟩
  · rw [implementsFullLogicalClifford_iff, Set.eq_univ_iff_forall]
    intro M
    let M' : Matrix.symplecticGroup (Fin k) (ZMod 2) := symplecticGroupCongr (finCongr hk_eq) M
    obtain ⟨U, hU⟩ := cliffordToSymplectic_surjective (ι := Fin k) M'
    let Ug : logicalCliffordSubgroup C := ⟨liftU U, hlift_mem U⟩
    refine ⟨⟨Ug, ⟨U, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    ext x y
    change (inducedLogicalSymplectic C enc Ug).1 x y = M.1 x y
    rw [inducedLogicalSymplectic_apply, coe_inducedLogicalFromSymplectic, LinearMap.toMatrix_apply]
    have hact_log : symplecticAction (cliffordToSymplectic (liftU U)) (logicalVec (eIdx y)) =
        ∑ z : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits,
          M.1 z y • logicalVec (eIdx z) := by
      funext ⟨i, j⟩
      let s : P.parts := ⟨P.part (i, j), P.part_mem.mpr (Finset.mem_univ _)⟩
      let p : s.1 := ⟨(i, j), P.mem_part_self.mpr (Finset.mem_univ _)⟩
      have hblock := symplecticAction_blockTensorClifford P
        (fun t ↦ cliffordCongr (sliceEquiv t) U) (logicalVec (eIdx y)) s p
      have hcongr_act : symplecticAction (cliffordToSymplectic (cliffordCongr (sliceEquiv s) U))
          (fun r : s.1 ↦ logicalVec (eIdx y) r.1) p =
          symplecticAction M' (fun i' : Fin k ↦ logicalVec (eIdx y) (i', j)) i := by
        let Qs : PauliOp s.1 := ⟨0, fun r ↦ (logicalVec (eIdx y) r.1).1,
          fun r ↦ (logicalVec (eIdx y) r.1).2⟩
        have hQsv : Qs.symplecticVec = fun r : s.1 ↦ logicalVec (eIdx y) r.1 := by
          ext r <;> simp [Qs, PauliOp.symplecticVec_apply]
        let Qk : PauliOp (Fin k) := ⟨0, fun i' ↦ (logicalVec (eIdx y) (i', j)).1,
          fun i' ↦ (logicalVec (eIdx y) (i', j)).2⟩
        have hQkv : Qk.symplecticVec = fun i' : Fin k ↦ logicalVec (eIdx y) (i', j) := by
          ext i' <;> simp [Qk, PauliOp.symplecticVec_apply]
        have hPb : PauliOp.mk Qs.phase (Qs.xVec ∘ (sliceEquiv s).symm)
            (Qs.zVec ∘ (sliceEquiv s).symm) = Qk := by
          ext
          · rfl
          · rename_i i'
            have hfst : ((sliceEquiv s).symm i').1.1 = i' := (sliceEquiv s).apply_symm_apply i'
            simp [Qs, Qk, logicalVec, hfst]
          · rename_i i'
            have hfst : ((sliceEquiv s).symm i').1.1 = i' := (sliceEquiv s).apply_symm_apply i'
            simp [Qs, Qk, logicalVec, hfst]
        rw [← hQsv, symplecticAction_cliffordToSymplectic, ← hU, ← hQkv,
          symplecticAction_cliffordToSymplectic, cliffordConjPauli_cliffordCongr]
        rw [hPb]
        have hp1 : sliceEquiv s p = i := rfl
        ext <;> simp [PauliOp.symplecticVec_apply, hp1]
      rw [hblock, hcongr_act]
      have hvec_single :
          pauliSymplecticEquiv (Fin k) (fun i' : Fin k ↦ logicalVec (eIdx y) (i', j)) =
            Pi.single (eIdx y) 1 := by
        ext z
        cases eIdx y with
        | inl a => cases z <;> simp [logicalVec, Pi.single_apply, eq_comm]
        | inr a => cases z <;> simp [logicalVec, Pi.single_apply, eq_comm]
      have hM'vec : symplecticAction M' (fun i' : Fin k ↦ logicalVec (eIdx y) (i', j)) i =
          (M'.1 (.inl i) (eIdx y), M'.1 (.inr i) (eIdx y)) := by
        have hpv := pauliSymplecticEquiv_symplecticAction M'
          (fun i' : Fin k ↦ logicalVec (eIdx y) (i', j))
        rw [hvec_single] at hpv
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hpv
        have h1 := congrFun hpv (.inl i)
        have h2 := congrFun hpv (.inr i)
        simp only [pauliSymplecticEquiv_inl, pauliSymplecticEquiv_inr, Matrix.col_apply] at h1 h2
        exact Prod.ext h1 h2
      rw [hM'vec]
      have hM'entry : ∀ z : Fin k ⊕ Fin k, M'.1 z (eIdx y) = M.1 (eIdx.symm z) y := fun z ↦ by
        rw [coe_symplecticGroupCongr]
        change M.1 (eIdx.symm z) (eIdx.symm (eIdx y)) = M.1 (eIdx.symm z) y
        rw [eIdx.symm_apply_apply]
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Fintype.sum_equiv eIdx _ (fun z ↦ M.1 (eIdx.symm z) y • logicalVec z (i, j))
        (fun z ↦ by simp)]
      rw [Fintype.sum_sum_type]
      have hsum_inl : ∑ a : Fin k, M.1 (eIdx.symm (.inl a)) y • logicalVec (.inl a) (i, j) =
          (M.1 (eIdx.symm (.inl i)) y, 0) := by
        rw [Finset.sum_eq_single i]
        · simp [logicalVec]
        · intro a _ ha; simp [logicalVec, Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hsum_inr : ∑ a : Fin k, M.1 (eIdx.symm (.inr a)) y • logicalVec (.inr a) (i, j) =
          (0, M.1 (eIdx.symm (.inr i)) y) := by
        rw [Finset.sum_eq_single i]
        · simp [logicalVec]
        · intro a _ ha; simp [logicalVec, Ne.symm ha]
        · intro h; exact (h (Finset.mem_univ i)).elim
      ext
      · simp [hM'entry, hsum_inl, hsum_inr]
      · simp [hM'entry, hsum_inl, hsum_inr]
    have hquot_eq : logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C Ug) (enc.basis y) =
        ∑ z : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits, M.1 z y • enc.basis z := by
      change logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C Ug) (b y) = _
      rw [hb_app y, logicalSymplecticEquiv_mk]
      have hsub_eq :
          (⟨symplecticAction (logicalCliffordToSymplecticAut C Ug).1 (logicalVec (eIdx y)),
            mem_symplecticOrtho_symplecticAction C (logicalCliffordToSymplecticAut C Ug)
              ⟨logicalVec (eIdx y), hlog_ortho (eIdx y)⟩⟩ : symplecticOrtho C) =
          ∑ z : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits,
            M.1 z y • ⟨logicalVec (eIdx z), hlog_ortho (eIdx z)⟩ := by
        apply Subtype.ext
        simpa [Ug] using hact_log
      rw [hsub_eq]
      change (stabInOrtho C).mkQ
        (∑ z : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits,
          M.1 z y • ⟨logicalVec (eIdx z), hlog_ortho (eIdx z)⟩) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [map_smul]; change _ = M.1 z y • b z; rw [hb_app z]; rfl
    change (enc.basis.repr
      (logicalSymplecticEquiv C (logicalCliffordToSymplecticAut C Ug) (enc.basis y))) x = M.1 x y
    rw [hquot_eq, map_sum]
    change Finsupp.lapply (R := ZMod 2) x
      (∑ z : Fin C.numLogicalQubits ⊕ Fin C.numLogicalQubits,
        enc.basis.repr (M.1 z y • enc.basis z)) = M.1 x y
    rw [map_sum]
    simp_rw [Finsupp.lapply_apply, map_smul, Finsupp.smul_apply, enc.basis.repr_self, smul_eq_mul,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ x)).elim

end SteaneTightness

end Papers.arxiv_2602_13395
