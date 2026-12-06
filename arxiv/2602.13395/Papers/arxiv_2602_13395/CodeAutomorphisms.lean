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

public import Papers.arxiv_2602_13395.FoldTransversalNoGo

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases

/-!
# Code Automorphisms, Locality Lemma (Lemma 5), and Equivalence Lemma (Lemma 6)

This module formalizes physical qubit permutations, transversal single-qubit Clifford gates,
code automorphisms (`main.tex:213, 506-550`), wreath-product orbit products, **Lemma 5**
(Locality Lemma), and **Lemma 6** (Equivalence Lemma, including its prime-power and exact
unitary telescoping forms).

## Main definitions

* `Papers.arxiv_2602_13395.qubitPermMatrix`, `Papers.arxiv_2602_13395.qubitPermClifford`:
  physical qubit permutation operators in `CliffordGroup ι`.
* `Papers.arxiv_2602_13395.transversalMatrix`,
  `Papers.arxiv_2602_13395.transversalClifford`: transversal single-qubit Clifford operators.
* `Papers.arxiv_2602_13395.IsCodeAutomorphism`,
  `Papers.arxiv_2602_13395.automorphismCliffordSubgroup`,
  `Papers.arxiv_2602_13395.IsPLocalAutomorphism`: code automorphisms and $p$-local automorphisms
  (`main.tex:213, 506`).
* `Papers.arxiv_2602_13395.cycleProd`: ordered single-qubit product along a permutation orbit.

## Main results

* `Papers.arxiv_2602_13395.lemma_five_locality`,
  `Papers.arxiv_2602_13395.lemma_five_prime_power`: **Lemma 5** (`main.tex:509`).
* `Papers.arxiv_2602_13395.lemma_six_equivalence`,
  `Papers.arxiv_2602_13395.lemma_six_prime_power`,
  `Papers.arxiv_2602_13395.lemma_six_unitary`: **Lemma 6** (`main.tex:521`).
-/

public section

noncomputable section

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2602_13395

/-! ### 1. Qubit Permutations, Transversal Clifford Gates, and Code Automorphisms -/

section CodeAutomorphisms

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary matrix permuting physical qubits by `σ : Equiv.Perm ι` (`|y⟩ ↦ |y ∘ σ⁻¹⟩`). -/
def qubitPermMatrix (σ : Equiv.Perm ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ if x = y ∘ ⇑σ⁻¹ then 1 else 0

omit [DecidableEq ι] in
private lemma qubitPermMatrix_one : qubitPermMatrix (1 : Equiv.Perm ι) = 1 := by
  classical
  ext x y
  simp [qubitPermMatrix, Matrix.one_apply]

private lemma qubitPermMatrix_mul (σ τ : Equiv.Perm ι) :
    qubitPermMatrix (σ * τ) = qubitPermMatrix σ * qubitPermMatrix τ := by
  ext x y
  simp only [qubitPermMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (y ∘ ⇑τ⁻¹)]
  · simp only [↓reduceIte, mul_one]
    have hcomp : (y ∘ ⇑τ⁻¹) ∘ ⇑σ⁻¹ = y ∘ ⇑(σ * τ)⁻¹ := by
      ext q; simp [Equiv.Perm.mul_def]
    rw [hcomp]
  · intro z _ hz; simp only [hz, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [DecidableEq ι] in
private lemma qubitPermMatrix_conjTranspose (σ : Equiv.Perm ι) :
    (qubitPermMatrix σ)ᴴ = qubitPermMatrix σ⁻¹ := by
  classical
  ext x y
  simp only [qubitPermMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have hiff : y = x ∘ ⇑σ⁻¹ ↔ x = y ∘ ⇑σ := by
    constructor
    · intro h; ext q; simpa using (congrFun h (σ q)).symm
    · intro h; ext q; simpa using (congrFun h (σ⁻¹ q)).symm
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · exact star_zero ℂ

private lemma qubitPermMatrix_mem_unitaryGroup (σ : Equiv.Perm ι) :
    qubitPermMatrix σ ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitPermMatrix_conjTranspose,
    ← qubitPermMatrix_mul, mul_inv_cancel, qubitPermMatrix_one]

private lemma qubitPermMatrix_conj_pauli (σ : Equiv.Perm ι) (P : PauliOp ι) :
    qubitPermMatrix σ * P.toMatrix * (qubitPermMatrix σ)ᴴ =
      (PauliOp.mk P.phase (P.xVec ∘ ⇑σ⁻¹) (P.zVec ∘ ⇑σ⁻¹)).toMatrix := by
  rw [qubitPermMatrix_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, qubitPermMatrix, Matrix.of_apply, inv_inv]
  have hmul_left : ∀ a : ι → ZMod 2,
      (∑ z : ι → ZMod 2, (if x = z ∘ ⇑σ⁻¹ then (1 : ℂ) else 0) * P.toMatrix z a) =
        P.toMatrix (x ∘ ⇑σ) a := fun a ↦ by
    rw [Finset.sum_eq_single (x ∘ ⇑σ)]
    · have hx : (x ∘ ⇑σ) ∘ ⇑σ⁻¹ = x := by ext q; simp
      simp only [hx, ↓reduceIte, one_mul]
    · intro z _ hz
      have hne : x ≠ z ∘ ⇑σ⁻¹ := fun h ↦ hz (by ext q; simpa using (congrFun h (σ q)).symm)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hmul_left]
  rw [Finset.sum_eq_single (y ∘ ⇑σ)]
  · simp only [↓reduceIte, mul_one, PauliOp.toMatrix_apply, Function.comp_apply]
    have hiff : x ∘ ⇑σ = y ∘ ⇑σ + P.xVec ↔ x = y + P.xVec ∘ ⇑σ⁻¹ := by
      constructor
      · intro h; ext q
        have hq := congrFun h (σ⁻¹ q)
        simpa [Pi.add_apply] using hq
      · intro h; ext q
        have hq := congrFun h (σ q)
        simpa [Pi.add_apply] using hq
    split_ifs with h1 h2 h3
    · congr 1
      exact Fintype.prod_equiv σ
        (fun q ↦ (-1 : ℂ) ^ (P.zVec q * y (σ q)).val)
        (fun q ↦ (-1 : ℂ) ^ (P.zVec (σ⁻¹ q) * y q).val)
        (fun q ↦ by simp)
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  · intro b _ hb; simp only [hb, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Homomorphism embedding physical qubit permutations `Equiv.Perm ι` into `CliffordGroup ι`. -/
def qubitPermClifford : Equiv.Perm ι →* CliffordGroup ι where
  toFun σ := ⟨⟨qubitPermMatrix σ, qubitPermMatrix_mem_unitaryGroup σ⟩, by
    rw [mem_cliffordGroup_iff]
    intro P
    exact ⟨⟨P.phase, P.xVec ∘ ⇑σ⁻¹, P.zVec ∘ ⇑σ⁻¹⟩, qubitPermMatrix_conj_pauli σ P⟩⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; exact qubitPermMatrix_one
  map_mul' σ τ := by apply Subtype.ext; apply Subtype.ext; exact qubitPermMatrix_mul σ τ

/-- Conjugation action of `qubitPermClifford σ` on a Pauli operator `P`. -/
theorem cliffordConjPauli_qubitPermClifford (σ : Equiv.Perm ι) (P : PauliOp ι) :
    cliffordConjPauli (qubitPermClifford σ) P = ⟨P.phase, P.xVec ∘ ⇑σ⁻¹, P.zVec ∘ ⇑σ⁻¹⟩ := by
  rw [cliffordConjPauli_eq_iff]
  exact qubitPermMatrix_conj_pauli σ P

/-- Symplectic action of `qubitPermClifford σ`: `v ↦ v ∘ σ⁻¹`. -/
theorem symplecticAction_qubitPermClifford (σ : Equiv.Perm ι) (v : ι → ZMod 2 × ZMod 2) :
    symplecticAction (cliffordToSymplectic (qubitPermClifford σ)) v = v ∘ ⇑σ⁻¹ := by
  let P : PauliOp ι := ⟨0, fun q ↦ (v q).1, fun q ↦ (v q).2⟩
  have hPv : P.symplecticVec = v := by ext q <;> simp [P, PauliOp.symplecticVec_apply]
  conv_lhs => rw [← hPv]
  rw [symplecticAction_cliffordToSymplectic, cliffordConjPauli_qubitPermClifford]
  ext q <;> simp [P, PauliOp.symplecticVec_apply]

/-- Tensor-product unitary matrix of single-qubit operators
`u : ι → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ`. -/
def transversalMatrix (u : ι → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ ∏ q : ι, u q (fun _ ↦ x q) (fun _ ↦ y q)

omit [DecidableEq ι] in
private lemma transversalMatrix_one : transversalMatrix (fun _ : ι ↦ (1 : Matrix _ _ ℂ)) = 1 := by
  classical
  ext x y
  simp only [transversalMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ q : ι, x q ≠ y q := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨q, hq⟩ := hex
    have hne : (fun _ : Fin 1 ↦ x q) ≠ (fun _ : Fin 1 ↦ y q) := fun h ↦ hq (congrFun h 0)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hne])

private lemma transversalMatrix_mul
    (u v : ι → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) :
    transversalMatrix u * transversalMatrix v = transversalMatrix (fun q ↦ u q * v q) := by
  ext x y
  simp only [transversalMatrix, Matrix.mul_apply, Matrix.of_apply]
  let e : (ι → ZMod 2) ≃ (ι → Fin 1 → ZMod 2) :=
    { toFun := fun z q _ ↦ z q
      invFun := fun f q ↦ f q 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext q i; fin_cases i; rfl }
  trans ∑ z : ι → ZMod 2, ∏ q : ι,
      (u q (fun _ ↦ x q) (fun _ ↦ z q) * v q (fun _ ↦ z q) (fun _ ↦ y q))
  · refine Finset.sum_congr rfl fun z _ ↦ Finset.prod_mul_distrib.symm
  · have heq := Fintype.sum_equiv e
      (fun z ↦ ∏ q : ι, (u q (fun _ ↦ x q) (fun _ ↦ z q) * v q (fun _ ↦ z q) (fun _ ↦ y q)))
      (fun f ↦ ∏ q : ι, (u q (fun _ ↦ x q) (f q) * v q (f q) (fun _ ↦ y q)))
      (fun _ ↦ rfl)
    rw [heq]
    exact (Fintype.prod_sum fun q zq ↦ u q (fun _ ↦ x q) zq * v q zq (fun _ ↦ y q)).symm

omit [DecidableEq ι] in
private lemma transversalMatrix_conjTranspose
    (u : ι → Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) :
    (transversalMatrix u)ᴴ = transversalMatrix (fun q ↦ (u q)ᴴ) := by
  ext x y
  simp only [transversalMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

private lemma transversalMatrix_mem_unitaryGroup
    (u : ι → Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ) :
    transversalMatrix (fun q ↦ (u q).1) ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, transversalMatrix_conjTranspose,
    transversalMatrix_mul]
  have h1 : (fun q : ι ↦ (u q).1 * (u q).1ᴴ) = fun _ ↦ 1 := by
    ext q x y
    have hq : (u q).1 * (u q).1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (u q).2
    rw [hq]
  rw [h1, transversalMatrix_one]

private def singlePauli (P : PauliOp ι) (q : ι) : PauliOp (Fin 1) :=
  ⟨0, fun _ ↦ P.xVec q, fun _ ↦ P.zVec q⟩

omit [DecidableEq ι] in
private lemma pauli_toMatrix_eq_transversal (P : PauliOp ι) :
    P.toMatrix = (Complex.I ^ P.phase.val) •
      transversalMatrix (fun q ↦ (singlePauli P q).toMatrix) := by
  classical
  ext x y
  simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, transversalMatrix, Matrix.of_apply,
    singlePauli, ZMod.val_zero, pow_zero, one_mul, smul_eq_mul, Fin.prod_univ_one]
  by_cases hxy : x = y + P.xVec
  · subst hxy
    simp only [↓reduceIte]
    have hall : ∀ q : ι, (fun _ : Fin 1 ↦ (y + P.xVec) q) =
        (fun _ : Fin 1 ↦ y q) + fun _ : Fin 1 ↦ P.xVec q := fun _ ↦ rfl
    simp only [hall, ↓reduceIte]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ q : ι, x q ≠ y q + P.xVec q := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨q, hq⟩ := hex
    have hne : (fun _ : Fin 1 ↦ x q) ≠ (fun _ : Fin 1 ↦ y q) + fun _ : Fin 1 ↦ P.xVec q :=
      fun h ↦ hq (congrFun h 0)
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hne]), mul_zero]

private lemma zmod4_val_sum_I_pow' {α : Type*} (s : Finset α) (f : α → ZMod 4) :
    Complex.I ^ (∑ a ∈ s, f a).val = ∏ a ∈ s, Complex.I ^ (f a).val := by
  have hadd : ∀ a b : ZMod 4, Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
    intro a b
    have h4 : (a + b).val = (a.val + b.val) % 4 := by revert a b; decide
    have hpow4 : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [h4, ← hpow4, pow_add]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, hadd, ih]

private lemma transversalMatrix_conj_pauli (u : ι → CliffordGroup (Fin 1)) (P : PauliOp ι) :
    let Qq : ι → PauliOp (Fin 1) := fun q ↦ cliffordConjPauli (u q) (singlePauli P q)
    let Q' : PauliOp ι := ⟨P.phase + ∑ q : ι, (Qq q).phase, fun q ↦ (Qq q).xVec 0,
      fun q ↦ (Qq q).zVec 0⟩
    transversalMatrix (fun q ↦ (u q).1.1) * P.toMatrix *
      (transversalMatrix (fun q ↦ (u q).1.1))ᴴ = Q'.toMatrix := by
  intro Qq Q'
  rw [pauli_toMatrix_eq_transversal P, pauli_toMatrix_eq_transversal Q', Matrix.mul_smul,
    Matrix.smul_mul, transversalMatrix_conjTranspose, transversalMatrix_mul, transversalMatrix_mul]
  have hconj_q : ∀ q : ι,
      (u q).1.1 * (singlePauli P q).toMatrix * (u q).1.1ᴴ =
        (Complex.I ^ (Qq q).phase.val) • (singlePauli Q' q).toMatrix := by
    intro q
    rw [← cliffordConjPauli_toMatrix (u q) (singlePauli P q)]
    have hEq : singlePauli Q' q = ⟨0, (Qq q).xVec, (Qq q).zVec⟩ := by
      ext
      · rfl
      · rename_i i; fin_cases i; rfl
      · rename_i i; fin_cases i; rfl
    rw [hEq]
    ext x y
    simp [Qq, PauliOp.toMatrix_apply, mul_ite, mul_zero]
  have hblock : transversalMatrix (fun q ↦ (u q).1.1 * (singlePauli P q).toMatrix * (u q).1.1ᴴ) =
      (∏ q : ι, Complex.I ^ (Qq q).phase.val) •
        transversalMatrix (fun q ↦ (singlePauli Q' q).toMatrix) := by
    ext x y
    simp only [transversalMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hconj_q,
      Finset.prod_mul_distrib]
  rw [hblock, smul_smul]
  congr 1
  have hadd : ∀ a b : ZMod 4, Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
    intro a b
    have h4 : (a + b).val = (a.val + b.val) % 4 := by revert a b; decide
    have hpow4 : ∀ n : ℕ, Complex.I ^ n = Complex.I ^ (n % 4) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [h4, ← hpow4, pow_add]
  change Complex.I ^ P.phase.val * ∏ q : ι, Complex.I ^ (Qq q).phase.val =
    Complex.I ^ (P.phase + ∑ q : ι, (Qq q).phase).val
  rw [hadd, zmod4_val_sum_I_pow']

/-- Homomorphism embedding tuples of single-qubit Cliffords `ι → CliffordGroup (Fin 1)` into
`CliffordGroup ι` as transversal gates. -/
def transversalClifford : (ι → CliffordGroup (Fin 1)) →* CliffordGroup ι where
  toFun u := ⟨⟨transversalMatrix (fun q ↦ (u q).1.1),
      transversalMatrix_mem_unitaryGroup (fun q ↦ (u q).1)⟩, by
    rw [mem_cliffordGroup_iff]
    intro P
    exact ⟨_, transversalMatrix_conj_pauli u P⟩⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; exact transversalMatrix_one
  map_mul' u v := by
    apply Subtype.ext; apply Subtype.ext
    exact (transversalMatrix_mul (fun q ↦ (u q).1.1) (fun q ↦ (v q).1.1)).symm

/-- Every `transversalClifford u` satisfies `IsTransversalClifford` (respects partition `⊥`). -/
theorem isTransversalClifford_transversalClifford (u : ι → CliffordGroup (Fin 1)) :
    IsTransversalClifford (transversalClifford u) := by
  rw [isTransversalClifford_iff, mem_partitionCliffordSubgroup_iff]
  let P : Finpartition (Finset.univ : Finset ι) := ⊥
  have hcard1 : ∀ s : P.parts, ∃ q : ι, s.1 = {q} := fun s ↦ by
    obtain ⟨q, _, hq⟩ := Finpartition.mem_bot_iff.mp s.2
    exact ⟨q, hq.symm⟩
  let eq1 : ∀ s : P.parts, s.1 ≃ Fin 1 := fun s ↦
    let q₀ := (hcard1 s).choose
    have hq₀ : s.1 = {q₀} := (hcard1 s).choose_spec
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨q₀, by rw [hq₀]; simp⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        apply Subtype.ext
        rw [hq₀, Finset.mem_singleton] at ha
        exact ha.symm
      right_inv := fun i ↦ by fin_cases i; rfl }
  refine ⟨fun s ↦ cliffordCongr (eq1 s) (u (hcard1 s).choose), ?_⟩
  apply Subtype.ext; apply Subtype.ext
  ext x y
  rw [coe_blockTensorClifford, blockTensorMatrix_apply]
  change (∏ s : P.parts, (cliffordCongr (eq1 s) (u (hcard1 s).choose)).1.1
      (fun q ↦ x q.1) (fun q ↦ y q.1)) =
    (transversalMatrix (fun q ↦ (u q).1.1)) x y
  simp only [transversalMatrix, Matrix.of_apply]
  let eP : P.parts ≃ ι :=
    { toFun := fun s ↦ (hcard1 s).choose
      invFun := fun q ↦ ⟨{q}, Finpartition.mem_bot_iff.mpr ⟨q, Finset.mem_univ q, rfl⟩⟩
      left_inv := fun s ↦ Subtype.ext ((hcard1 s).choose_spec).symm
      right_inv := fun q ↦ by
        have h :=
          (hcard1 ⟨{q}, Finpartition.mem_bot_iff.mpr ⟨q, Finset.mem_univ q, rfl⟩⟩).choose_spec
        exact (Finset.singleton_injective h).symm }
  exact Fintype.prod_equiv eP _ _ fun s ↦ by
    rw [coe_cliffordCongr]
    rfl

/-- Coordinatewise symplectic action of `transversalClifford u`. -/
theorem symplecticAction_transversalClifford (u : ι → CliffordGroup (Fin 1))
    (v : ι → ZMod 2 × ZMod 2) (q : ι) :
    symplecticAction (cliffordToSymplectic (transversalClifford u)) v q =
      symplecticAction (cliffordToSymplectic (u q)) (fun _ : Fin 1 ↦ v q) 0 := by
  let P : PauliOp ι := ⟨0, fun r ↦ (v r).1, fun r ↦ (v r).2⟩
  have hPv : P.symplecticVec = v := by ext r <;> simp [P, PauliOp.symplecticVec_apply]
  have hPq : (singlePauli P q).symplecticVec = fun _ : Fin 1 ↦ v q := by
    ext i <;> simp [singlePauli, P, PauliOp.symplecticVec_apply]
  conv_lhs => rw [← hPv]
  rw [symplecticAction_cliffordToSymplectic, ← hPq, symplecticAction_cliffordToSymplectic]
  have hconj : cliffordConjPauli (transversalClifford u) P =
      ⟨P.phase + ∑ r : ι, (cliffordConjPauli (u r) (singlePauli P r)).phase,
        fun r ↦ (cliffordConjPauli (u r) (singlePauli P r)).xVec 0,
        fun r ↦ (cliffordConjPauli (u r) (singlePauli P r)).zVec 0⟩ := by
    rw [cliffordConjPauli_eq_iff]
    exact transversalMatrix_conj_pauli u P
  rw [hconj]
  ext <;> simp [PauliOp.symplecticVec_apply]

/-- Wreath-product commutation relation: permuting qubits conjugates a transversal gate by
reindexing its single-qubit components (`main.tex:540`). -/
theorem qubitPermClifford_mul_transversalClifford (σ : Equiv.Perm ι)
    (u : ι → CliffordGroup (Fin 1)) :
    qubitPermClifford σ * transversalClifford u =
      transversalClifford (u ∘ ⇑σ⁻¹) * qubitPermClifford σ := by
  apply Subtype.ext; apply Subtype.ext
  have hconj : qubitPermMatrix σ * transversalMatrix (fun q ↦ (u q).1.1) * (qubitPermMatrix σ)ᴴ =
      transversalMatrix (fun q ↦ (u (σ⁻¹ q)).1.1) := by
    rw [qubitPermMatrix_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, qubitPermMatrix, Matrix.of_apply, inv_inv]
    have hL : ∀ a : ι → ZMod 2,
        (∑ z : ι → ZMod 2, (if x = z ∘ ⇑σ⁻¹ then (1 : ℂ) else 0) *
          transversalMatrix (fun q ↦ (u q).1.1) z a) =
          transversalMatrix (fun q ↦ (u q).1.1) (x ∘ ⇑σ) a := fun a ↦ by
      rw [Finset.sum_eq_single (x ∘ ⇑σ)]
      · have hx : (x ∘ ⇑σ) ∘ ⇑σ⁻¹ = x := by ext q; simp
        simp only [hx, ↓reduceIte, one_mul]
      · intro z _ hz
        have hne : x ≠ z ∘ ⇑σ⁻¹ := fun h ↦ hz (by ext q; simpa using (congrFun h (σ q)).symm)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hL]
    rw [Finset.sum_eq_single (y ∘ ⇑σ)]
    · simp only [↓reduceIte, mul_one, transversalMatrix, Matrix.of_apply, Function.comp_apply]
      exact Fintype.prod_equiv σ
        (fun q ↦ (u q).1.1 (fun _ ↦ x (σ q)) (fun _ ↦ y (σ q)))
        (fun q ↦ (u (σ⁻¹ q)).1.1 (fun _ ↦ x q) (fun _ ↦ y q))
        (fun q ↦ by simp)
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change qubitPermMatrix σ * transversalMatrix (fun q ↦ (u q).1.1) =
    transversalMatrix (fun q ↦ (u (σ⁻¹ q)).1.1) * qubitPermMatrix σ
  rw [← hconj, Matrix.mul_assoc, qubitPermMatrix_conjTranspose, ← qubitPermMatrix_mul,
    inv_mul_cancel, qubitPermMatrix_one, Matrix.mul_one]

/-- A Clifford unitary `U ∈ CliffordGroup ι` is a *code automorphism* (physical gadget composed of
transversal single-qubit Cliffords and a physical qubit permutation, `main.tex:213, 512`). -/
def IsCodeAutomorphism (U : CliffordGroup ι) : Prop :=
  ∃ (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι),
    U = transversalClifford u * qubitPermClifford σ

/-- Unfolding characterization of `IsCodeAutomorphism`. -/
theorem isCodeAutomorphism_iff {U : CliffordGroup ι} :
    IsCodeAutomorphism U ↔
      ∃ (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι),
        U = transversalClifford u * qubitPermClifford σ := by
  rfl

/-- Equivalence between the two factorizations `transversal * perm` (`main.tex:512`) and
`perm * transversal` (`main.tex:213`). -/
theorem isCodeAutomorphism_iff_perm_mul_transversal {U : CliffordGroup ι} :
    IsCodeAutomorphism U ↔
      ∃ (σ : Equiv.Perm ι) (u : ι → CliffordGroup (Fin 1)),
        U = qubitPermClifford σ * transversalClifford u := by
  constructor
  · rintro ⟨u, σ, rfl⟩
    refine ⟨σ, u ∘ ⇑σ, ?_⟩
    rw [qubitPermClifford_mul_transversalClifford]
    have hcomp : (u ∘ ⇑σ) ∘ ⇑σ⁻¹ = u := by ext q; simp
    rw [hcomp]
  · rintro ⟨σ, u, rfl⟩
    exact ⟨u ∘ ⇑σ⁻¹, σ, qubitPermClifford_mul_transversalClifford σ u⟩

/-- The subgroup of all code automorphisms inside `CliffordGroup ι` (`main.tex:506`). -/
def automorphismCliffordSubgroup : Subgroup (CliffordGroup ι) where
  carrier := { U | IsCodeAutomorphism U }
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, σ₁, rfl⟩ ⟨u₂, σ₂, rfl⟩
    refine ⟨u₁ * (u₂ ∘ ⇑σ₁⁻¹), σ₁ * σ₂, ?_⟩
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (qubitPermClifford σ₁),
      qubitPermClifford_mul_transversalClifford, mul_assoc, mul_assoc]
  inv_mem' := by
    rintro _ ⟨u, σ, rfl⟩
    refine ⟨(u ∘ ⇑σ)⁻¹, σ⁻¹, ?_⟩
    rw [_root_.mul_inv_rev, ← map_inv, ← map_inv, qubitPermClifford_mul_transversalClifford,
      inv_inv]
    rfl

/-- Membership in `automorphismCliffordSubgroup` is `IsCodeAutomorphism`. -/
theorem mem_automorphismCliffordSubgroup_iff {U : CliffordGroup ι} :
    U ∈ automorphismCliffordSubgroup ↔ IsCodeAutomorphism U := by
  rfl

/-- A Clifford automorphism `U` is a *$p$-local automorphism* (`main.tex:506`) if its qubit
permutation has only cycles of order `1` or `p` and its transversal part acts projectively
trivially on every fixed qubit. -/
def IsPLocalAutomorphism (p : ℕ) (U : CliffordGroup ι) : Prop :=
  ∃ (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι),
    U = transversalClifford u * qubitPermClifford σ ∧
    (∀ q : ι, orderOf (σ.cycleOf q) = 1 ∨ orderOf (σ.cycleOf q) = p) ∧
    (∀ q : ι, σ q = q → cliffordToSymplectic (u q) = 1)

/-- Unfolding characterization of `IsPLocalAutomorphism`. -/
theorem isPLocalAutomorphism_iff {p : ℕ} {U : CliffordGroup ι} :
    IsPLocalAutomorphism p U ↔
      ∃ (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι),
        U = transversalClifford u * qubitPermClifford σ ∧
        (∀ q : ι, orderOf (σ.cycleOf q) = 1 ∨ orderOf (σ.cycleOf q) = p) ∧
        (∀ q : ι, σ q = q → cliffordToSymplectic (u q) = 1) := by
  rfl

/-! ### 2. Wreath-Product Powers, Lemma 5 (Locality), and Lemma 6 (Equivalence) -/

/-- Ordered product `m q * m (σ⁻¹ q) * ⋯ * m (σ^{-(n-1)} q)` along the `σ⁻¹`-orbit of `q`. -/
def cycleProd {G : Type*} [Monoid G] (m : ι → G) (σ : Equiv.Perm ι) : ℕ → ι → G
  | 0, _ => 1
  | n + 1, q => m q * cycleProd m σ n (σ⁻¹ q)

omit [Fintype ι] [DecidableEq ι] in
/-- Base case of `cycleProd`. -/
theorem cycleProd_zero {G : Type*} [Monoid G] (m : ι → G) (σ : Equiv.Perm ι) (q : ι) :
    cycleProd m σ 0 q = 1 := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Step recurrence for `cycleProd`. -/
theorem cycleProd_succ {G : Type*} [Monoid G] (m : ι → G) (σ : Equiv.Perm ι) (n : ℕ) (q : ι) :
    cycleProd m σ (n + 1) q = m q * cycleProd m σ n (σ⁻¹ q) := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma cycleProd_add {G : Type*} [Monoid G] (m : ι → G) (σ : Equiv.Perm ι)
    (a b : ℕ) (q : ι) :
    cycleProd m σ (a + b) q = cycleProd m σ a q * cycleProd m σ b ((σ⁻¹ ^ a) q) := by
  induction a generalizing q with
  | zero => simp [cycleProd]
  | succ a ih =>
    rw [Nat.succ_add, cycleProd, cycleProd, ih (σ⁻¹ q), mul_assoc, pow_succ, Equiv.Perm.mul_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- Iterating `cycleProd` over multiples of an orbit period yields a power. -/
theorem cycleProd_mul_period {G : Type*} [Monoid G] (m : ι → G) (σ : Equiv.Perm ι)
    {L : ℕ} {q : ι} (hper : (σ⁻¹ ^ L) q = q) (d : ℕ) :
    cycleProd m σ (d * L) q = (cycleProd m σ L q) ^ d := by
  induction d with
  | zero => simp [cycleProd]
  | succ d ih =>
    rw [Nat.succ_mul, add_comm, cycleProd_add, hper, ih, pow_succ']

/-- Coordinatewise symplectic action of powers of a code automorphism. -/
theorem symplecticAction_automorphism_pow (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι)
    (n : ℕ) (v : ι → ZMod 2 × ZMod 2) (q : ι) :
    symplecticAction
      (cliffordToSymplectic ((transversalClifford u * qubitPermClifford σ) ^ n)) v q =
    symplecticAction (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ n q)
      (fun _ : Fin 1 ↦ v ((σ⁻¹ ^ n) q)) 0 := by
  induction n generalizing v q with
  | zero => simp [cycleProd, symplecticAction_one]
  | succ n ih =>
    rw [pow_succ', map_mul, symplecticAction_mul, map_mul, symplecticAction_mul,
      symplecticAction_transversalClifford, symplecticAction_qubitPermClifford,
      Function.comp_apply]
    have hinner : (fun _ : Fin 1 ↦
        symplecticAction
          (cliffordToSymplectic ((transversalClifford u * qubitPermClifford σ) ^ n)) v (σ⁻¹ q)) =
      symplecticAction (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ n (σ⁻¹ q))
        (fun _ : Fin 1 ↦ v ((σ⁻¹ ^ n) (σ⁻¹ q))) := by
      funext i; fin_cases i; exact ih v (σ⁻¹ q)
    rw [hinner, ← symplecticAction_mul, cycleProd, pow_succ, Equiv.Perm.mul_apply]

/-- A power of a code automorphism acting trivially symplectically fixes the permutation and every
cycle product. -/
theorem pow_eq_one_of_cliffordToSymplectic_aut_pow_eq_one
    (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι) {N : ℕ}
    (hN : cliffordToSymplectic ((transversalClifford u * qubitPermClifford σ) ^ N) = 1) :
    σ ^ N = 1 ∧
      ∀ q : ι, cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ N q = 1 := by
  have hperm_inv : ∀ q : ι, (σ⁻¹ ^ N) q = q := by
    intro q
    by_contra hne
    let v : ι → ZMod 2 × ZMod 2 := fun r ↦ if r = (σ⁻¹ ^ N) q then (1, 0) else (0, 0)
    have hact := symplecticAction_automorphism_pow u σ N v q
    rw [hN, symplecticAction_one] at hact
    have hvq : v q = (0, 0) := by simp only [v, Ne.symm hne, ↓reduceIte]
    have hv_img : (fun _ : Fin 1 ↦ v ((σ⁻¹ ^ N) q)) = fun _ : Fin 1 ↦ (1, 0) := by
      funext i; simp only [v, ↓reduceIte]
    rw [hvq, hv_img] at hact
    have hinj := (symplecticAction (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ N q)).injective
    have hzero : symplecticAction (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ N q)
        (fun _ : Fin 1 ↦ (1, 0)) = 0 := by
      funext i; fin_cases i; exact hact.symm
    have h10 : (fun _ : Fin 1 ↦ ((1 : ZMod 2), (0 : ZMod 2))) = 0 := by
      apply hinj; rw [hzero, map_zero]
    have h1 : (1 : ZMod 2) = 0 := congrArg Prod.fst (congrFun h10 0)
    revert h1; decide
  have hσN : σ ^ N = 1 := by
    have hinv : σ⁻¹ ^ N = 1 := Equiv.Perm.ext hperm_inv
    rw [inv_pow] at hinv
    exact inv_eq_one.mp hinv
  refine ⟨hσN, fun q ↦ ?_⟩
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let w : Fin 1 → ZMod 2 × ZMod 2 := (pauliSymplecticEquiv (Fin 1)).symm (Pi.single j 1)
  have hweq : pauliSymplecticEquiv (Fin 1) w = Pi.single j 1 :=
    (pauliSymplecticEquiv (Fin 1)).apply_symm_apply _
  let v : ι → ZMod 2 × ZMod 2 := fun _ ↦ w 0
  have hact := symplecticAction_automorphism_pow u σ N v q
  rw [hN, symplecticAction_one, hperm_inv q] at hact
  have hw_eq : (fun _ : Fin 1 ↦ v q) = w := by funext i; fin_cases i; rfl
  rw [hw_eq] at hact
  have hsymp_w : symplecticAction (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ N q) w = w := by
    funext i; fin_cases i; exact hact.symm
  rw [← hweq, ← pauliSymplecticEquiv_symplecticAction, hsymp_w, Submonoid.coe_one,
    Matrix.one_mulVec]

/-- **Prime-power Locality Lemma (generalizing Lemma 5)**: if a code automorphism
`U = transversalClifford u * qubitPermClifford σ` has projective order `p ^ a` for a prime `p > 3`
and `a ≥ 1`, then every cycle length `L` of `σ` divides `p ^ a`, the cycle product
`cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ L q` equals `1` on every qubit `q`, and in
particular `u q` is projectively trivial on every fixed qubit of `σ`. -/
theorem lemma_five_prime_power {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι)
    (hord : orderOf (cliffordToSymplectic (transversalClifford u * qubitPermClifford σ)) = p ^ a) :
    (∀ q : ι, orderOf (σ.cycleOf q) ∣ p ^ a) ∧
    (∀ q : ι,
      cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ (orderOf (σ.cycleOf q)) q = 1) ∧
    (∀ q : ι, σ q = q → cliffordToSymplectic (u q) = 1) := by
  have hpow1 :
      cliffordToSymplectic ((transversalClifford u * qubitPermClifford σ) ^ (p ^ a)) = 1 := by
    rw [map_pow, ← hord, pow_orderOf_eq_one]
  obtain ⟨hσpow, hcyc_pa⟩ := pow_eq_one_of_cliffordToSymplectic_aut_pow_eq_one u σ hpow1
  have hσ_dvd : orderOf σ ∣ p ^ a := orderOf_dvd_of_pow_eq_one hσpow
  have hL_dvd : ∀ q : ι, orderOf (σ.cycleOf q) ∣ p ^ a := fun q ↦
    dvd_trans (Equiv.Perm.orderOf_cycleOf_dvd_orderOf σ q) hσ_dvd
  have hcyc_L : ∀ q : ι,
      cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ (orderOf (σ.cycleOf q)) q = 1 := by
    intro q
    classical
    let L := orderOf (σ.cycleOf q)
    have hLq : (σ ^ L) q = q := by
      have := Equiv.Perm.pow_mod_orderOf_cycleOf_apply σ L q
      simpa [L, Nat.mod_self] using this.symm
    have hLinv : (σ⁻¹ ^ L) q = q := by
      rw [inv_pow]
      exact (Equiv.Perm.inv_eq_iff_eq (f := σ ^ L)).mpr hLq.symm
    obtain ⟨d, hd⟩ := hL_dvd q
    have hpow_d : (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ L q) ^ d = 1 := by
      rw [← cycleProd_mul_period _ σ hLinv d, mul_comm, ← hd]
      exact hcyc_pa q
    have hpow6 : (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ L q) ^ 6 = 1 :=
      symplectic_fin_one_pow_six _
    have hcop_6p : Nat.Coprime 6 p := by
      rw [Nat.coprime_comm]
      have h2 : ¬ p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      have h3 : ¬ p ∣ 3 := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      have h6 : ¬ p ∣ 6 := fun h ↦ by
        rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from h) with h' | h'
        · exact h2 h'
        · exact h3 h'
      exact hp.coprime_iff_not_dvd.mpr h6
    have hcop_6d : Nat.Coprime 6 d :=
      Nat.Coprime.coprime_dvd_right ⟨L, by rw [mul_comm]; exact hd⟩ (hcop_6p.pow_right a)
    have hord_dvd1 : orderOf (cycleProd (fun r ↦ cliffordToSymplectic (u r)) σ L q) ∣ 1 := by
      have hdvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow6) (orderOf_dvd_of_pow_eq_one hpow_d)
      rwa [hcop_6d.gcd_eq_one] at hdvd
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord_dvd1)
  refine ⟨hL_dvd, hcyc_L, fun q hfix ↦ ?_⟩
  have hcyc1 : σ.cycleOf q = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hfix
  have h1 := hcyc_L q
  rw [hcyc1, orderOf_one] at h1
  simpa [cycleProd] using h1

/-- **Lemma 5 (Locality Lemma)** (`main.tex:509`): any code automorphism of prime projective order
`p > 3` is a `p`-local automorphism. -/
theorem lemma_five_locality {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {U : CliffordGroup ι}
    (haut : IsCodeAutomorphism U) (hord : orderOf (cliffordToSymplectic U) = p) :
    IsPLocalAutomorphism p U := by
  rcases haut with ⟨u, σ, rfl⟩
  have hord1 : orderOf (cliffordToSymplectic (transversalClifford u * qubitPermClifford σ)) =
      p ^ 1 := by simpa using hord
  obtain ⟨hL_dvd, _, hfix⟩ := lemma_five_prime_power hp hp3 u σ hord1
  refine ⟨u, σ, rfl, fun q ↦ ?_, hfix⟩
  have hd := hL_dvd q
  rw [pow_one] at hd
  exact (Nat.dvd_prime hp).mp hd

private lemma exists_telescoping_conjugator {G : Type*} [Group G] (m : ι → G) (σ : Equiv.Perm ι)
    (hcyc : ∀ q : ι, cycleProd m σ (orderOf (σ.cycleOf q)) q = 1) :
    ∃ w : ι → G, ∀ q : ι, (w q)⁻¹ * m q * w (σ⁻¹ q) = 1 := by
  classical
  -- Group qubits into σ⁻¹-orbits and choose a canonical basepoint in each orbit.
  let orbSetoid : Setoid ι := Equiv.Perm.SameCycle.setoid σ⁻¹
  let orbRep : ι → ι := fun q ↦ Quotient.out (Quotient.mk orbSetoid q)
  have horb_same : ∀ q : ι, σ⁻¹.SameCycle (orbRep q) q := fun q ↦ by
    have heq : Quotient.mk orbSetoid (orbRep q) = Quotient.mk orbSetoid q := Quotient.out_eq _
    exact Quotient.exact heq
  have horb_inv : ∀ q : ι, orbRep (σ⁻¹ q) = orbRep q := fun q ↦ by
    have hsc : σ⁻¹.SameCycle (σ⁻¹ q) q := ⟨-1, by simp⟩
    have hmk : Quotient.mk orbSetoid (σ⁻¹ q) = Quotient.mk orbSetoid q := Quotient.sound hsc
    exact congrArg Quotient.out hmk
  -- Every pair in the same σ⁻¹-orbit is connected by a natural-number power of σ⁻¹.
  have hex_nat : ∀ q : ι, ∃ j : ℕ, (σ⁻¹ ^ j) (orbRep q) = q := fun q ↦ by
    obtain ⟨z, hz⟩ := horb_same q
    have hpos : 0 < orderOf σ⁻¹ := orderOf_pos σ⁻¹
    let k : ℕ := (z % (orderOf σ⁻¹ : ℤ)).toNat
    have hk_eq : (k : ℤ) = z % (orderOf σ⁻¹ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (Int.ofNat_ne_zero.mpr hpos.ne'))
    refine ⟨k, ?_⟩
    rw [← zpow_natCast, hk_eq, zpow_mod_orderOf, hz]
  let idx : ι → ℕ := fun q ↦ Nat.find (hex_nat q)
  have hidx_spec : ∀ q : ι, (σ⁻¹ ^ idx q) (orbRep q) = q := fun q ↦ Nat.find_spec (hex_nat q)
  have hidx_min : ∀ q : ι, ∀ k < idx q, (σ⁻¹ ^ k) (orbRep q) ≠ q := fun q k hk ↦
    Nat.find_min (hex_nat q) hk
  -- Orbit period L(q₀) equals orderOf (σ.cycleOf q₀) and is minimal positive period of σ⁻¹ on q₀.
  have hL_pos : ∀ q₀ : ι, 0 < orderOf (σ.cycleOf q₀) := fun q₀ ↦ orderOf_pos _
  have hL_per : ∀ q₀ : ι, (σ⁻¹ ^ orderOf (σ.cycleOf q₀)) q₀ = q₀ := fun q₀ ↦ by
    have hq : (σ ^ orderOf (σ.cycleOf q₀)) q₀ = q₀ := by
      have := Equiv.Perm.pow_mod_orderOf_cycleOf_apply σ (orderOf (σ.cycleOf q₀)) q₀
      simpa [Nat.mod_self] using this.symm
    rw [inv_pow]
    exact (Equiv.Perm.inv_eq_iff_eq (f := σ ^ orderOf (σ.cycleOf q₀))).mpr hq.symm
  have hL_min : ∀ q₀ : ι, ∀ d : ℕ, 0 < d → d < orderOf (σ.cycleOf q₀) → (σ⁻¹ ^ d) q₀ ≠ q₀ := by
    intro q₀ d hd0 hdL heq
    have hpos : (σ ^ d) q₀ = q₀ := by
      rw [inv_pow] at heq
      exact ((Equiv.Perm.inv_eq_iff_eq (f := σ ^ d)).mp heq).symm
    have hcyc_pow : (σ.cycleOf q₀) ^ d = 1 := by
      ext y
      by_cases hy : y ∈ (σ.cycleOf q₀).support
      · have hfix : σ q₀ ≠ q₀ := by
          intro hq0
          have h1 : σ.cycleOf q₀ = 1 := (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hq0
          rw [h1] at hy; simp at hy
        obtain ⟨k, rfl⟩ := (Equiv.Perm.mem_support_cycleOf_iff' hfix).mp hy
        have hpow_apply : ∀ n : ℕ, ((σ.cycleOf q₀) ^ n) ((σ ^ k) q₀) = (σ ^ (k + n)) q₀ := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih,
              Equiv.Perm.cycleOf_apply_apply_zpow_self σ q₀ (k + n),
              show k + (n + 1 : ℕ) = (k + n) + 1 by omega]
        rw [hpow_apply d]
        have hcomm : (σ ^ (k + (d : ℤ))) q₀ = (σ ^ k) ((σ ^ d) q₀) := by
          rw [_root_.zpow_add, zpow_natCast, Equiv.Perm.mul_apply]
        rw [hcomm, hpos]; rfl
      · rw [Equiv.Perm.notMem_support] at hy
        have hfix_n : ∀ n : ℕ, ((σ.cycleOf q₀) ^ n) y = y := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hy]
        exact hfix_n d
    have hdvd : orderOf (σ.cycleOf q₀) ∣ d := orderOf_dvd_of_pow_eq_one hcyc_pow
    exact absurd (Nat.le_of_dvd hd0 hdvd) (by omega)
  have hidx_lt : ∀ q : ι, idx q < orderOf (σ.cycleOf (orbRep q)) := by
    intro q
    by_contra hge
    push Not at hge
    let L := orderOf (σ.cycleOf (orbRep q))
    have hlt : idx q - L < idx q := by have := hL_pos (orbRep q); omega
    have heq : (σ⁻¹ ^ (idx q - L)) (orbRep q) = q := by
      have h1 : (σ⁻¹ ^ (idx q - L + L)) (orbRep q) = q := by
        rw [Nat.sub_add_cancel hge]; exact hidx_spec q
      rw [pow_add, Equiv.Perm.mul_apply, hL_per (orbRep q)] at h1
      exact h1
    exact hidx_min q (idx q - L) hlt heq
  let w : ι → G := fun q ↦ (cycleProd m σ (idx q) (orbRep q))⁻¹
  refine ⟨w, fun q ↦ ?_⟩
  let q₀ := orbRep q
  let L := orderOf (σ.cycleOf q₀)
  have hq0_eq : orbRep (σ⁻¹ q) = q₀ := horb_inv q
  have hstep : (σ⁻¹ ^ (idx q + 1)) q₀ = σ⁻¹ q := by
    rw [pow_succ', Equiv.Perm.mul_apply, hidx_spec q]
  have hprod_step : cycleProd m σ (idx q) q₀ * m q = cycleProd m σ (idx q + 1) q₀ := by
    rw [cycleProd_add, hidx_spec q]
    simp [cycleProd]
  by_cases hlast : idx q + 1 < L
  · have hidx_next : idx (σ⁻¹ q) = idx q + 1 := by
      have hle : idx (σ⁻¹ q) ≤ idx q + 1 := by
        apply Nat.find_min' (hex_nat (σ⁻¹ q))
        rwa [hq0_eq]
      by_contra hne
      have hlt : idx (σ⁻¹ q) < idx q + 1 := lt_of_le_of_ne hle hne
      have heq : (σ⁻¹ ^ idx (σ⁻¹ q)) q₀ = (σ⁻¹ ^ (idx q + 1)) q₀ := by
        rw [hstep, ← hq0_eq]
        exact hidx_spec (σ⁻¹ q)
      have hdiff : (σ⁻¹ ^ (idx q + 1 - idx (σ⁻¹ q))) q₀ = q₀ := by
        have h1 : (σ⁻¹ ^ idx (σ⁻¹ q)) ((σ⁻¹ ^ (idx q + 1 - idx (σ⁻¹ q))) q₀) =
            (σ⁻¹ ^ idx (σ⁻¹ q)) q₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
        exact (σ⁻¹ ^ idx (σ⁻¹ q)).injective h1
      exact hL_min q₀ (idx q + 1 - idx (σ⁻¹ q)) (by omega) (by omega) hdiff
    simp only [w, inv_inv, hq0_eq, hidx_next]
    rw [hprod_step, mul_inv_cancel]
  · have hltL : idx q < L := hidx_lt q
    have hEqL : idx q + 1 = L := by omega
    have hnext_q0 : σ⁻¹ q = q₀ := by rw [← hstep, hEqL, hL_per q₀]
    have hrep0 : orbRep q₀ = q₀ := by
      calc orbRep q₀ = orbRep (σ⁻¹ q) := congrArg orbRep hnext_q0.symm
        _ = q₀ := horb_inv q
    have hidx0 : idx q₀ = 0 := by
      have hle : idx q₀ ≤ 0 := by
        apply Nat.find_min' (hex_nat q₀)
        simp [hrep0]
      omega
    simp only [w, inv_inv, hnext_q0]
    rw [hrep0, hidx0, cycleProd, inv_one, mul_one, hprod_step, hEqL]
    exact hcyc q₀

/-- **Prime-power Equivalence Lemma (generalizing Lemma 6)**: if a code automorphism
`U = transversalClifford u * qubitPermClifford σ` has projective order `p ^ a` for a prime `p > 3`,
then there exists a transversal Clifford gadget `V` such that `V⁻¹ * U * V` has the exact same
symplectic action as the pure qubit permutation `qubitPermClifford σ`. -/
theorem lemma_six_prime_power {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι)
    (hord : orderOf (cliffordToSymplectic (transversalClifford u * qubitPermClifford σ)) = p ^ a) :
    ∃ v : ι → CliffordGroup (Fin 1),
      cliffordToSymplectic
        ((transversalClifford v)⁻¹ * (transversalClifford u * qubitPermClifford σ) *
          transversalClifford v) =
      cliffordToSymplectic (qubitPermClifford σ) := by
  obtain ⟨_, hcyc, _⟩ := lemma_five_prime_power hp hp3 u σ hord
  obtain ⟨w, hw⟩ := exists_telescoping_conjugator (fun r ↦ cliffordToSymplectic (u r)) σ hcyc
  let v : ι → CliffordGroup (Fin 1) := fun q ↦ (cliffordToSymplectic_surjective (w q)).choose
  have hv : ∀ q : ι, cliffordToSymplectic (v q) = w q := fun q ↦
    (cliffordToSymplectic_surjective (w q)).choose_spec
  refine ⟨v, ?_⟩
  have hconj : (transversalClifford v)⁻¹ * (transversalClifford u * qubitPermClifford σ) *
      transversalClifford v =
      transversalClifford (fun q ↦ (v q)⁻¹ * u q * v (σ⁻¹ q)) * qubitPermClifford σ := by
    have hperm := qubitPermClifford_mul_transversalClifford σ v
    rw [mul_assoc (transversalClifford v)⁻¹, mul_assoc (transversalClifford u), hperm,
      ← mul_assoc (transversalClifford u), ← mul_assoc (transversalClifford v)⁻¹,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1; congr 1; funext q; simp [mul_assoc]
  rw [hconj, map_mul]
  have htriv : cliffordToSymplectic
      (transversalClifford (fun q ↦ (v q)⁻¹ * u q * v (σ⁻¹ q))) = 1 := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    let vec := (pauliSymplecticEquiv ι).symm (Pi.single j 1)
    have hveq : pauliSymplecticEquiv ι vec = Pi.single j 1 :=
      (pauliSymplecticEquiv ι).apply_symm_apply _
    rw [← hveq, ← pauliSymplecticEquiv_symplecticAction, Submonoid.coe_one, Matrix.one_mulVec]
    congr 1
    funext q
    rw [symplecticAction_transversalClifford]
    have hm1 : cliffordToSymplectic ((v q)⁻¹ * u q * v (σ⁻¹ q)) = 1 := by
      rw [map_mul, map_mul, map_inv, hv q, hv (σ⁻¹ q)]
      exact hw q
    rw [hm1, symplecticAction_one]
  rw [htriv, one_mul]

/-- **Lemma 6 (Equivalence Lemma, projective form)** (`main.tex:521`): for any code automorphism
`U` of prime projective order `p > 3` (hence `p`-local by Lemma 5), there exists a transversal
Clifford gadget `V` such that `V⁻¹ * U * V` is projectively a pure qubit permutation. -/
theorem lemma_six_equivalence {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {U : CliffordGroup ι}
    (haut : IsCodeAutomorphism U) (hord : orderOf (cliffordToSymplectic U) = p) :
    ∃ (v : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι),
      cliffordToSymplectic ((transversalClifford v)⁻¹ * U * transversalClifford v) =
        cliffordToSymplectic (qubitPermClifford σ) := by
  rcases haut with ⟨u, σ, rfl⟩
  obtain ⟨v, hv⟩ := lemma_six_prime_power hp hp3 u σ (by simpa using hord : _ = p ^ 1)
  exact ⟨v, σ, hv⟩

/-- **Lemma 6 (exact unitary telescoping form)** (`main.tex:527-549`): if a code automorphism
`U = transversalClifford u * qubitPermClifford σ` has trivial cycle products
`∏_{i=1}^L u_i = 1` in `CliffordGroup (Fin 1)` on every orbit of `σ` (as in Eq. (532)), then there
exists a transversal Clifford gadget `V` such that `V⁻¹ * U * V = qubitPermClifford σ` literally
as a unitary operator (Eq. (547)). -/
theorem lemma_six_unitary (u : ι → CliffordGroup (Fin 1)) (σ : Equiv.Perm ι)
    (hcyc : ∀ q : ι, cycleProd u σ (orderOf (σ.cycleOf q)) q = 1) :
    ∃ v : ι → CliffordGroup (Fin 1),
      (transversalClifford v)⁻¹ * (transversalClifford u * qubitPermClifford σ) *
        transversalClifford v = qubitPermClifford σ := by
  obtain ⟨v, hv⟩ := exists_telescoping_conjugator u σ hcyc
  refine ⟨v, ?_⟩
  have hconj : (transversalClifford v)⁻¹ * (transversalClifford u * qubitPermClifford σ) *
      transversalClifford v =
      transversalClifford (fun q ↦ (v q)⁻¹ * u q * v (σ⁻¹ q)) * qubitPermClifford σ := by
    have hperm := qubitPermClifford_mul_transversalClifford σ v
    rw [mul_assoc (transversalClifford v)⁻¹, mul_assoc (transversalClifford u), hperm,
      ← mul_assoc (transversalClifford u), ← mul_assoc (transversalClifford v)⁻¹,
      ← map_inv, ← map_mul, ← map_mul]
    congr 1; congr 1; funext q; simp [mul_assoc]
  rw [hconj, show (fun q ↦ (v q)⁻¹ * u q * v (σ⁻¹ q)) = 1 from funext hv, map_one, one_mul]

end CodeAutomorphisms

end Papers.arxiv_2602_13395
