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

public import Papers.arxiv_2602_13395.CliffordGroup

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Two-Qubit Bell Gate and Its Symplectic Lagrangian Obstruction (§IV.B)

This module formalizes the two-qubit Clifford Bell gate `BELL` (`main.tex:467-505`), its binary
symplectic matrix `M_BELL` (`main.tex:481`), its Pauli conjugation rules (`main.tex:494-495`),
its two key properties (`main.tex:501-504`), its embedding into `Sp(2k, 2)` for $k \ge 2$
(`main.tex:490`), and the basis-independent Lagrangian invariance obstruction used in **Theorem 2**.

## Main definitions

* `Papers.arxiv_2602_13395.bellPhase`, `Papers.arxiv_2602_13395.bellMatrix`,
  `Papers.arxiv_2602_13395.bellClifford`: the two-qubit Bell gate unitary (`main.tex:470`).
* `Papers.arxiv_2602_13395.bellSymplectic`: the binary symplectic matrix $M_{\mathrm{BELL}}$
  (`main.tex:481`).
* `Papers.arxiv_2602_13395.embedBellSymplectic`: embedding of $M_{\mathrm{BELL}}$ into
  `Sp(2k, 2)` for $k \ge 2$ (`main.tex:490`).

## Main results

* `Papers.arxiv_2602_13395.bellPhase_eq_exp_div_sqrt`: exact identity
  $e^{3\pi i / 4} / \sqrt{2} = (-1 + i)/2$.
* `Papers.arxiv_2602_13395.bellMatrix_pow_five`,
  `Papers.arxiv_2602_13395.orderOf_bellSymplectic`: Property 1 ($\mathrm{BELL}^5 = I$,
  $\mathrm{ord}(M_{\mathrm{BELL}}) = 5$, `main.tex:502`).
* `Papers.arxiv_2602_13395.bellClifford_conj_XI`,
  `Papers.arxiv_2602_13395.bellClifford_conj_IX`,
  `Papers.arxiv_2602_13395.bellClifford_conj_ZI`,
  `Papers.arxiv_2602_13395.bellClifford_conj_IZ`: Pauli conjugation formulas (`main.tex:494-495`).
* `Papers.arxiv_2602_13395.bell_anticomm_IZ`,
  `Papers.arxiv_2602_13395.bell_inv_anticomm_IZ`: Property 2 for all $5 \nmid m$
  (`main.tex:503`), plus `Papers.arxiv_2602_13395.bell_anticomm_false_at_five` witnessing the
  `5 ∤ m` boundary condition.
* `Papers.arxiv_2602_13395.no_invariant_lagrangian_embedBell_pow`: no $k$-dimensional
  isotropic (Lagrangian) subspace of $\mathbb{F}_2^{2k}$ is invariant under
  $(M_{\mathrm{BELL}} \oplus I_{2k-4})^b$ for any $5 \nmid b$.
-/

public section

noncomputable section

open Complex Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2602_13395

section BellGate

/-! ### 1. Exact Phase Factor and Unitary Matrix of `BELL` -/

/-- Exact Gaussian-rational value of the scalar prefactor $e^{3\pi i/4}/\sqrt{2}$ in Eq. (470). -/
def bellPhase : ℂ := (-1 + Complex.I) / 2

/-- Identity `bellPhase = exp (3πi / 4) / √2` matching Eq. (470) of `main.tex`. -/
theorem bellPhase_eq_exp_div_sqrt :
    bellPhase = Complex.exp (3 * Real.pi * Complex.I / 4) / (Real.sqrt 2 : ℂ) := by
  have harg : (3 * Real.pi * Complex.I / 4 : ℂ) = ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [bellPhase]
  field_simp [hsqrt_ne]
  push_cast
  ring

private def fin2BitsEquiv : (Fin 2 → ZMod 2) ≃ Fin 4 where
  toFun b := ⟨2 * (b 0).val + (b 1).val, by
    have h0 : (b 0).val < 2 := ZMod.val_lt _
    have h1 : (b 1).val < 2 := ZMod.val_lt _
    omega⟩
  invFun k := match k with
    | 0 => ![0, 0]
    | 1 => ![0, 1]
    | 2 => ![1, 0]
    | 3 => ![1, 1]
  left_inv b := by
    ext i
    have hval1 : (1 : ZMod 2).val = 1 := by decide
    have h0 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b 0)
    have h1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (b 1)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      fin_cases i <;> simp [h0, h1, hval1]
  right_inv k := by fin_cases k <;> decide

private def giToC (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

private def giAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)

private def giMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def giConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1, -x.2)

private lemma giToC_add (x y : ℤ × ℤ) : giToC (giAdd x y) = giToC x + giToC y := by
  simp only [giToC, giAdd, Int.cast_add]; ring

private lemma giToC_mul (x y : ℤ × ℤ) : giToC (giMul x y) = giToC x * giToC y := by
  simp only [giToC, giMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * hI

private lemma giToC_conj (x : ℤ × ℤ) : giToC (giConj x) = star (giToC x) := by
  simp only [giToC, giConj, Int.cast_neg, star_add, star_mul', Complex.star_def,
    Complex.conj_I, map_intCast]
  ring

private def matGiToC (A : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ giToC (A i j)

private def matGiMul (A B : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  Matrix.of fun i j ↦
    giAdd (giAdd (giMul (A i 0) (B 0 j)) (giMul (A i 1) (B 1 j)))
      (giAdd (giMul (A i 2) (B 2 j)) (giMul (A i 3) (B 3 j)))

private def matGiConjTranspose (A : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) :
    Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ giConj (A j i)

private lemma matGiToC_mul (A B : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) :
    matGiToC A * matGiToC B = matGiToC (matGiMul A B) := by
  ext i j
  simp only [matGiToC, matGiMul, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four,
    giToC_add, giToC_mul]
  ring

private lemma matGiToC_conjTranspose (A : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) :
    (matGiToC A)ᴴ = matGiToC (matGiConjTranspose A) := by
  ext i j
  simp only [matGiToC, matGiConjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
    giToC_conj]

private def bellRawGI : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1, 0) | 0, 1 => (0, 1)
    | 1, 2 => (0, 1) | 1, 3 => (1, 0)
    | 2, 2 => (0, 1) | 2, 3 => (-1, 0)
    | 3, 0 => (1, 0) | 3, 1 => (0, -1)
    | _, _ => (0, 0)

private def bellRawMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  matGiToC bellRawGI

/-- The $4 \times 4$ unitary matrix of the two-qubit Bell gate (`main.tex:470`) indexed by
computational basis bitstrings `Fin 2 → ZMod 2`. -/
def bellMatrix : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  bellPhase • Matrix.of fun x y ↦ bellRawMatrix (fin2BitsEquiv x) (fin2BitsEquiv y)

private lemma bellMatrix_eq_reindex :
    bellMatrix =
      bellPhase • Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm bellRawMatrix := by
  ext x y
  simp [bellMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma bellRaw_mul_conjTranspose : bellRawMatrix * bellRawMatrixᴴ = (2 : ℂ) • 1 := by
  rw [bellRawMatrix, matGiToC_conjTranspose, matGiToC_mul]
  have hgi : matGiMul bellRawGI (matGiConjTranspose bellRawGI) =
      Matrix.of fun i j : Fin 4 ↦ if i = j then (2, 0) else (0, 0) := by decide
  rw [hgi]
  ext i j
  by_cases hij : i = j <;> simp [matGiToC, giToC, hij]

/-- `bellMatrix` is unitary (`bellMatrix ∈ U(4)`). -/
theorem bellMatrix_mem_unitaryGroup :
    bellMatrix ∈ Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, bellMatrix_eq_reindex,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_reindex, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  have hmul : Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm bellRawMatrix *
      Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm bellRawMatrixᴴ =
      Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm (bellRawMatrix * bellRawMatrixᴴ) := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Fintype.sum_equiv fin2BitsEquiv
      (fun z ↦ bellRawMatrix (fin2BitsEquiv x) (fin2BitsEquiv z) *
        bellRawMatrixᴴ (fin2BitsEquiv z) (fin2BitsEquiv y))
      (fun k ↦ bellRawMatrix (fin2BitsEquiv x) k * bellRawMatrixᴴ k (fin2BitsEquiv y))
      (fun _ ↦ rfl))
  rw [hmul, bellRaw_mul_conjTranspose]
  have hc : bellPhase * star bellPhase * (2 : ℂ) = 1 := by
    simp only [bellPhase, star_div₀, star_add, star_neg, star_one, Complex.star_def,
      Complex.conj_I, star_ofNat]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-1 / 2 : ℂ) * hI
  ext x y
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simpa [mul_assoc] using hc
  · simp [hxy]

private lemma bellRaw_pow_five : bellRawMatrix ^ 5 = (4 + 4 * Complex.I : ℂ) • 1 := by
  have h5 : bellRawMatrix ^ 5 =
      matGiToC (matGiMul (matGiMul (matGiMul (matGiMul bellRawGI bellRawGI) bellRawGI) bellRawGI)
        bellRawGI) := by
    simp only [pow_succ, pow_zero, one_mul, bellRawMatrix, matGiToC_mul]
  have hgi : matGiMul (matGiMul (matGiMul (matGiMul bellRawGI bellRawGI) bellRawGI) bellRawGI)
      bellRawGI = Matrix.of fun i j : Fin 4 ↦ if i = j then (4, 4) else (0, 0) := by decide
  rw [h5, hgi]
  ext i j
  by_cases hij : i = j <;> simp [matGiToC, giToC, hij]

/-- **Property 1 (exact matrix form)** (`main.tex:502`): $\mathrm{BELL}^5 = I_4$. -/
theorem bellMatrix_pow_five : bellMatrix ^ 5 = 1 := by
  have hreind : ∀ n : ℕ,
      (Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm bellRawMatrix) ^ n =
        Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm (bellRawMatrix ^ n) := by
    intro n
    induction n with
    | zero =>
      ext x y; simp [Matrix.reindex_apply, Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv fin2BitsEquiv
        (fun z ↦ (bellRawMatrix ^ n) (fin2BitsEquiv x) (fin2BitsEquiv z) *
          bellRawMatrix (fin2BitsEquiv z) (fin2BitsEquiv y))
        (fun k ↦ (bellRawMatrix ^ n) (fin2BitsEquiv x) k * bellRawMatrix k (fin2BitsEquiv y))
        (fun _ ↦ rfl))
  rw [bellMatrix_eq_reindex, smul_pow, hreind, bellRaw_pow_five]
  have hphase5 : bellPhase ^ 5 * (4 + 4 * Complex.I : ℂ) = 1 := by
    simp only [bellPhase]
    ring_nf
    simp [Complex.I_sq, Complex.I_pow_four]
    ring
  ext x y
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simpa using hphase5
  · simp [hxy]

/-! ### 2. Pauli Conjugation Rules and Clifford Membership -/

private def pauliToFin4 (P : PauliOp (Fin 2)) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex fin2BitsEquiv fin2BitsEquiv P.toMatrix

private lemma bellMatrix_conj_iff (P Q : PauliOp (Fin 2)) :
    bellMatrix * P.toMatrix * bellMatrixᴴ = Q.toMatrix ↔
      bellRawMatrix * pauliToFin4 P * bellRawMatrixᴴ = (2 : ℂ) • pauliToFin4 Q := by
  have hmul : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ,
      Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm A *
        Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm B =
        Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm (A * B) := fun A B ↦ by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv fin2BitsEquiv
      (fun z ↦ A (fin2BitsEquiv x) (fin2BitsEquiv z) * B (fin2BitsEquiv z) (fin2BitsEquiv y))
      (fun k ↦ A (fin2BitsEquiv x) k * B k (fin2BitsEquiv y))
      (fun _ ↦ rfl)
  have hP : P.toMatrix = Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm (pauliToFin4 P) := by
    ext x y; simp [pauliToFin4, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hQ : Q.toMatrix = Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm (pauliToFin4 Q) := by
    ext x y; simp [pauliToFin4, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [bellMatrix_eq_reindex, Matrix.conjTranspose_smul, Matrix.conjTranspose_reindex,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hP, hQ, hmul, hmul]
  have hhalf : star bellPhase * bellPhase = (1 / 2 : ℂ) := by
    simp only [bellPhase, star_div₀, star_add, star_neg, star_one, Complex.star_def,
      Complex.conj_I, star_ofNat]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-1 / 4 : ℂ) * hI
  rw [hhalf]
  constructor
  · intro h
    have h' : Matrix.reindex fin2BitsEquiv fin2BitsEquiv
        ((1 / 2 : ℂ) • Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm
          (bellRawMatrix * pauliToFin4 P * bellRawMatrixᴴ)) =
        Matrix.reindex fin2BitsEquiv fin2BitsEquiv
          (Matrix.reindex fin2BitsEquiv.symm fin2BitsEquiv.symm (pauliToFin4 Q)) :=
      congrArg (Matrix.reindex fin2BitsEquiv fin2BitsEquiv) h
    have heq : (1 / 2 : ℂ) • (bellRawMatrix * pauliToFin4 P * bellRawMatrixᴴ) = pauliToFin4 Q := by
      ext i j
      have := congrFun (congrFun h' i) j
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using this
    rw [← heq, smul_smul]
    norm_num
  · intro h
    rw [h]
    ext x y
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
    ring

private lemma pauliToFin4_eval (P : PauliOp (Fin 2)) (i j : Fin 4) :
    pauliToFin4 P i j =
      if fin2BitsEquiv.symm i = fin2BitsEquiv.symm j + P.xVec then
        Complex.I ^ P.phase.val *
          (-1 : ℂ) ^ (P.zVec 0 * fin2BitsEquiv.symm j 0).val *
          (-1 : ℂ) ^ (P.zVec 1 * fin2BitsEquiv.symm j 1).val
      else 0 := by
  simp only [pauliToFin4, Matrix.reindex_apply, Matrix.submatrix_apply, PauliOp.toMatrix_apply,
    Fin.prod_univ_two, mul_assoc]

private lemma bellMatrix_conj_of_gi (P Q : PauliOp (Fin 2))
    (Pg Qg : Matrix (Fin 4) (Fin 4) (ℤ × ℤ))
    (hP : pauliToFin4 P = matGiToC Pg) (hQ : pauliToFin4 Q = matGiToC Qg)
    (hgi : matGiMul (matGiMul bellRawGI Pg) (matGiConjTranspose bellRawGI) =
      Matrix.of fun i j ↦ giMul (2, 0) (Qg i j)) :
    bellMatrix * P.toMatrix * bellMatrixᴴ = Q.toMatrix := by
  rw [bellMatrix_conj_iff, hP, hQ, bellRawMatrix, matGiToC_conjTranspose, matGiToC_mul,
    matGiToC_mul, hgi]
  ext i j
  simp only [matGiToC, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, giToC_mul]
  simp [giToC]

private def giPhase (k : ZMod 4) : ℤ × ℤ :=
  match k.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private lemma giToC_giPhase (k : ZMod 4) : giToC (giPhase k) = Complex.I ^ k.val := by
  have hk : k.val < 4 := ZMod.val_lt k
  unfold giPhase giToC
  generalize k.val = n at hk ⊢
  interval_cases n
  · simp
  · simp
  · simp [Complex.I_sq]
  · simp [Complex.I_pow_three]

private def pauliToGi (P : PauliOp (Fin 2)) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  Matrix.of fun i j ↦
    let x := fin2BitsEquiv.symm i
    let y := fin2BitsEquiv.symm j
    if x = y + P.xVec then
      let s : ℤ := (-1) ^ ((P.zVec 0 * y 0).val + (P.zVec 1 * y 1).val)
      giMul (giPhase P.phase) (s, 0)
    else (0, 0)

private lemma pauliToFin4_eq_matGiToC (P : PauliOp (Fin 2)) :
    pauliToFin4 P = matGiToC (pauliToGi P) := by
  ext i j
  rw [pauliToFin4_eval]
  simp only [matGiToC, pauliToGi, Matrix.of_apply]
  split_ifs with h
  · rw [giToC_mul, giToC_giPhase, mul_assoc]
    congr 1
    simp [giToC, pow_add]
  · simp [giToC]

private lemma bellMatrix_conj_pauli_by_gi {P Q : PauliOp (Fin 2)}
    (p₁ : ZMod 4) (x₁ z₁ : Fin 2 → ZMod 2) (p₂ : ZMod 4) (x₂ z₂ : Fin 2 → ZMod 2)
    (hP : P = ⟨p₁, x₁, z₁⟩) (hQ : Q = ⟨p₂, x₂, z₂⟩)
    (hgi : matGiMul (matGiMul bellRawGI (pauliToGi ⟨p₁, x₁, z₁⟩)) (matGiConjTranspose bellRawGI) =
      Matrix.of fun i j ↦ giMul (2, 0) (pauliToGi ⟨p₂, x₂, z₂⟩ i j)) :
    bellMatrix * P.toMatrix * bellMatrixᴴ = Q.toMatrix := by
  subst hP; subst hQ
  exact bellMatrix_conj_of_gi _ _ (pauliToGi _) (pauliToGi _)
    (pauliToFin4_eq_matGiToC _) (pauliToFin4_eq_matGiToC _) hgi

private lemma bellMatrix_conj_XI_raw :
    bellMatrix * (PauliOp.pauliX ![1, 0]).toMatrix * bellMatrixᴴ =
      (PauliOp.mk 1 ![1, 0] ![1, 1]).toMatrix :=
  bellMatrix_conj_pauli_by_gi 0 ![1, 0] 0 1 ![1, 0] ![1, 1] (by ext <;> simp) rfl (by decide)

private lemma bellMatrix_conj_IX_raw :
    bellMatrix * (PauliOp.pauliX ![0, 1]).toMatrix * bellMatrixᴴ =
      (PauliOp.mk 3 ![1, 1] ![0, 1]).toMatrix :=
  bellMatrix_conj_pauli_by_gi 0 ![0, 1] 0 3 ![1, 1] ![0, 1] (by ext <;> simp) rfl (by decide)

private lemma bellMatrix_conj_ZI_raw :
    bellMatrix * (PauliOp.pauliZ ![1, 0]).toMatrix * bellMatrixᴴ =
      (PauliOp.pauliZ ![1, 1]).toMatrix :=
  bellMatrix_conj_pauli_by_gi 0 0 ![1, 0] 0 0 ![1, 1] (by ext <;> simp) (by ext <;> simp)
    (by decide)

private lemma bellMatrix_conj_IZ_raw :
    bellMatrix * (PauliOp.pauliZ ![0, 1]).toMatrix * bellMatrixᴴ =
      (PauliOp.pauliX ![1, 1]).toMatrix :=
  bellMatrix_conj_pauli_by_gi 0 0 ![0, 1] 0 ![1, 1] 0 (by ext <;> simp) (by ext <;> simp)
    (by decide)

/-- The two-qubit Bell gate as an element of `CliffordGroup (Fin 2)` (`main.tex:470`). -/
def bellClifford : CliffordGroup (Fin 2) :=
  ⟨⟨bellMatrix, bellMatrix_mem_unitaryGroup⟩, by
    rw [mem_cliffordGroup_iff]
    have hUU : bellMatrix * bellMatrixᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp bellMatrix_mem_unitaryGroup
    have hU'U : bellMatrixᴴ * bellMatrix = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp bellMatrix_mem_unitaryGroup
    have hmul_cl : ∀ {P₁ P₂ : PauliOp (Fin 2)},
        (∃ Q₁ : PauliOp (Fin 2), bellMatrix * P₁.toMatrix * bellMatrixᴴ = Q₁.toMatrix) →
        (∃ Q₂ : PauliOp (Fin 2), bellMatrix * P₂.toMatrix * bellMatrixᴴ = Q₂.toMatrix) →
        ∃ Q : PauliOp (Fin 2), bellMatrix * (P₁ * P₂).toMatrix * bellMatrixᴴ = Q.toMatrix := by
      rintro P₁ P₂ ⟨Q₁, h1⟩ ⟨Q₂, h2⟩
      refine ⟨Q₁ * Q₂, ?_⟩
      rw [PauliOp.toMatrix_mul, PauliOp.toMatrix_mul, ← h1, ← h2]
      calc bellMatrix * (P₁.toMatrix * P₂.toMatrix) * bellMatrixᴴ
          = bellMatrix * P₁.toMatrix * (bellMatrixᴴ * bellMatrix) * P₂.toMatrix * bellMatrixᴴ := by
            rw [hU'U]; simp [Matrix.mul_assoc]
        _ = (bellMatrix * P₁.toMatrix * bellMatrixᴴ) *
              (bellMatrix * P₂.toMatrix * bellMatrixᴴ) := by
            simp [Matrix.mul_assoc]
    have hphase : ∀ α : ZMod 4, ∃ Q : PauliOp (Fin 2),
        bellMatrix * (PauliOp.mk (ι := Fin 2) α 0 0).toMatrix * bellMatrixᴴ = Q.toMatrix := by
      intro α
      refine ⟨⟨α, 0, 0⟩, ?_⟩
      have hm : (PauliOp.mk (ι := Fin 2) α 0 0).toMatrix = (Complex.I ^ α.val) • 1 := by
        ext u v; by_cases huv : u = v <;> simp [PauliOp.toMatrix_apply, huv]
      rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hpow : ∀ {P : PauliOp (Fin 2)} (b : ZMod 2),
        (∃ Q : PauliOp (Fin 2), bellMatrix * P.toMatrix * bellMatrixᴴ = Q.toMatrix) →
        ∃ Q : PauliOp (Fin 2),
          bellMatrix * (if b = 0 then (1 : PauliOp (Fin 2)) else P).toMatrix * bellMatrixᴴ =
            Q.toMatrix := by
      intro P b hP
      by_cases hb : b = 0
      · simp only [hb, ↓reduceIte]
        exact ⟨1, by rw [PauliOp.toMatrix_one, Matrix.mul_one, hUU]⟩
      · simpa [hb] using hP
    intro P
    let Px0 : PauliOp (Fin 2) := if P.xVec 0 = 0 then 1 else PauliOp.pauliX ![1, 0]
    let Px1 : PauliOp (Fin 2) := if P.xVec 1 = 0 then 1 else PauliOp.pauliX ![0, 1]
    let Pz0 : PauliOp (Fin 2) := if P.zVec 0 = 0 then 1 else PauliOp.pauliZ ![1, 0]
    let Pz1 : PauliOp (Fin 2) := if P.zVec 1 = 0 then 1 else PauliOp.pauliZ ![0, 1]
    let prod4 : PauliOp (Fin 2) := Px0 * Px1 * Pz0 * Pz1
    have hdecomp : P = PauliOp.mk (P.phase - prod4.phase) 0 0 * prod4 := by
      have hPz0_x : Pz0.xVec = 0 := by dsimp [Pz0]; split_ifs <;> simp
      have hPz1_x : Pz1.xVec = 0 := by dsimp [Pz1]; split_ifs <;> simp
      have hPx0_z : Px0.zVec = 0 := by dsimp [Px0]; split_ifs <;> simp
      have hPx1_z : Px1.zVec = 0 := by dsimp [Px1]; split_ifs <;> simp
      have hx : prod4.xVec = P.xVec := by
        simp only [prod4, PauliOp.xVec_mul, hPz0_x, hPz1_x, add_zero]
        ext i
        have h0 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.xVec 0)
        have h1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.xVec 1)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          fin_cases i <;> simp [Px0, Px1, h0, h1]
      have hz : prod4.zVec = P.zVec := by
        simp only [prod4, PauliOp.zVec_mul, hPx0_z, hPx1_z, zero_add]
        ext i
        have h0 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.zVec 0)
        have h1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P.zVec 1)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          fin_cases i <;> simp [Pz0, Pz1, h0, h1]
      ext
      · simp [PauliOp.phase_mul]
      · simp [hx]
      · simp [hz]
    rw [hdecomp]
    exact hmul_cl (hphase _)
      (hmul_cl (hmul_cl (hmul_cl (hpow _ ⟨_, bellMatrix_conj_XI_raw⟩)
        (hpow _ ⟨_, bellMatrix_conj_IX_raw⟩))
        (hpow _ ⟨_, bellMatrix_conj_ZI_raw⟩))
        (hpow _ ⟨_, bellMatrix_conj_IZ_raw⟩))⟩

/-- `BELL (X ⊗ I) BELL† = Y ⊗ Z` (`main.tex:494`). -/
theorem bellClifford_conj_XI :
    cliffordConjPauli bellClifford (PauliOp.pauliX ![1, 0]) = PauliOp.mk 1 ![1, 0] ![1, 1] := by
  rw [cliffordConjPauli_eq_iff]; exact bellMatrix_conj_XI_raw

/-- `BELL (I ⊗ X) BELL† = -(X ⊗ Y)` (`main.tex:495`, up to global Pauli sign; symplectic image
matches Eq. (481) exactly). -/
theorem bellClifford_conj_IX :
    cliffordConjPauli bellClifford (PauliOp.pauliX ![0, 1]) = PauliOp.mk 3 ![1, 1] ![0, 1] := by
  rw [cliffordConjPauli_eq_iff]; exact bellMatrix_conj_IX_raw

/-- `BELL (Z ⊗ I) BELL† = Z ⊗ Z` (`main.tex:494`). -/
theorem bellClifford_conj_ZI :
    cliffordConjPauli bellClifford (PauliOp.pauliZ ![1, 0]) = PauliOp.pauliZ ![1, 1] := by
  rw [cliffordConjPauli_eq_iff]; exact bellMatrix_conj_ZI_raw

/-- `BELL (I ⊗ Z) BELL† = X ⊗ X` (`main.tex:495`). -/
theorem bellClifford_conj_IZ :
    cliffordConjPauli bellClifford (PauliOp.pauliZ ![0, 1]) = PauliOp.pauliX ![1, 1] := by
  rw [cliffordConjPauli_eq_iff]; exact bellMatrix_conj_IZ_raw

/-- The $4 \times 4$ binary symplectic matrix $M_{\mathrm{BELL}} \in \mathrm{Sp}(4, 2)$ from
Eq. (481) of `main.tex`. -/
def bellSymplectic : Matrix.symplecticGroup (Fin 2) (ZMod 2) :=
  ⟨Matrix.of fun i j : Fin 2 ⊕ Fin 2 ↦ match i, j with
    | .inl 0, .inl 0 => 1 | .inl 0, .inl 1 => 1 | .inl 0, .inr 0 => 0 | .inl 0, .inr 1 => 1
    | .inl 1, .inl 0 => 0 | .inl 1, .inl 1 => 1 | .inl 1, .inr 0 => 0 | .inl 1, .inr 1 => 1
    | .inr 0, .inl 0 => 1 | .inr 0, .inl 1 => 0 | .inr 0, .inr 0 => 1 | .inr 0, .inr 1 => 0
    | .inr 1, .inl 0 => 1 | .inr 1, .inl 1 => 1 | .inr 1, .inr 0 => 1 | .inr 1, .inr 1 => 0,
    by rw [SymplecticGroup.mem_iff']; decide⟩

/-- The symplectic representation of `bellClifford` is `bellSymplectic` (Eq. (481)). -/
theorem cliffordToSymplectic_bellClifford :
    cliffordToSymplectic bellClifford = bellSymplectic := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  cases j with
  | inl q =>
    fin_cases q
    · have h := pauliSymplecticEquiv_symplecticAction (cliffordToSymplectic bellClifford)
        (PauliOp.pauliX ![1, 0]).symplecticVec
      rw [symplecticAction_cliffordToSymplectic, bellClifford_conj_XI] at h
      have hv : pauliSymplecticEquiv (Fin 2) (PauliOp.pauliX ![1, 0]).symplecticVec =
          Pi.single (.inl 0) 1 := by
        ext x; cases x with
        | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
        | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
      rw [hv] at h
      change (cliffordToSymplectic bellClifford).1 *ᵥ Pi.single (.inl 0) 1 =
        bellSymplectic.1 *ᵥ Pi.single (.inl 0) 1
      rw [← h]
      ext x; cases x with
      | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h := pauliSymplecticEquiv_symplecticAction (cliffordToSymplectic bellClifford)
        (PauliOp.pauliX ![0, 1]).symplecticVec
      rw [symplecticAction_cliffordToSymplectic, bellClifford_conj_IX] at h
      have hv : pauliSymplecticEquiv (Fin 2) (PauliOp.pauliX ![0, 1]).symplecticVec =
          Pi.single (.inl 1) 1 := by
        ext x; cases x with
        | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
        | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
      rw [hv] at h
      change (cliffordToSymplectic bellClifford).1 *ᵥ Pi.single (.inl 1) 1 =
        bellSymplectic.1 *ᵥ Pi.single (.inl 1) 1
      rw [← h]
      ext x; cases x with
      | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | inr q =>
    fin_cases q
    · have h := pauliSymplecticEquiv_symplecticAction (cliffordToSymplectic bellClifford)
        (PauliOp.pauliZ ![1, 0]).symplecticVec
      rw [symplecticAction_cliffordToSymplectic, bellClifford_conj_ZI] at h
      have hv : pauliSymplecticEquiv (Fin 2) (PauliOp.pauliZ ![1, 0]).symplecticVec =
          Pi.single (.inr 0) 1 := by
        ext x; cases x with
        | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
        | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
      rw [hv] at h
      change (cliffordToSymplectic bellClifford).1 *ᵥ Pi.single (.inr 0) 1 =
        bellSymplectic.1 *ᵥ Pi.single (.inr 0) 1
      rw [← h]
      ext x; cases x with
      | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h := pauliSymplecticEquiv_symplecticAction (cliffordToSymplectic bellClifford)
        (PauliOp.pauliZ ![0, 1]).symplecticVec
      rw [symplecticAction_cliffordToSymplectic, bellClifford_conj_IZ] at h
      have hv : pauliSymplecticEquiv (Fin 2) (PauliOp.pauliZ ![0, 1]).symplecticVec =
          Pi.single (.inr 1) 1 := by
        ext x; cases x with
        | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
        | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
      rw [hv] at h
      change (cliffordToSymplectic bellClifford).1 *ᵥ Pi.single (.inr 1) 1 =
        bellSymplectic.1 *ᵥ Pi.single (.inr 1) 1
      rw [← h]
      ext x; cases x with
      | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply, bellSymplectic,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Property 1** (`main.tex:502`): the projective Bell gate `bellSymplectic` has order `5`. -/
theorem orderOf_bellSymplectic : orderOf bellSymplectic = 5 := by
  have h5 : bellSymplectic ^ 5 = 1 := by apply Subtype.ext; decide
  have hne1 : bellSymplectic ≠ 1 := by
    intro h
    have := congrArg (fun M : Matrix.symplecticGroup (Fin 2) (ZMod 2) ↦ M.1 (.inl 0) (.inl 1)) h
    revert this; decide
  exact @orderOf_eq_prime _ _ _ 5 ⟨by decide⟩ h5 hne1

/-- The unitary Bell gate `bellClifford` also has exact order `5` in `CliffordGroup (Fin 2)`. -/
theorem orderOf_bellClifford : orderOf bellClifford = 5 := by
  have h5 : bellClifford ^ 5 = 1 := by
    apply Subtype.ext; apply Subtype.ext
    change bellMatrix ^ 5 = 1
    exact bellMatrix_pow_five
  have hne1 : bellClifford ≠ 1 := by
    intro h
    have := congrArg cliffordToSymplectic h
    rw [cliffordToSymplectic_bellClifford, map_one] at this
    have hord := orderOf_bellSymplectic
    rw [this, orderOf_one] at hord
    omega
  exact @orderOf_eq_prime _ _ _ 5 ⟨by decide⟩ h5 hne1

/-! ### 3. Property 2 (Anticommutation of `I ⊗ Z` with Bell Conjugates) -/

/-- **Property 2 (forward conjugation)** (`main.tex:503`): for every `m` not divisible by `5`,
`BELL^m (I ⊗ Z) (BELL†)^m` anticommutes with `I ⊗ Z`. -/
theorem bell_anticomm_IZ {m : ℕ} (hm : ¬ 5 ∣ m) :
    ¬ Commute (cliffordConjPauli (bellClifford ^ m) (PauliOp.pauliZ ![0, 1]))
      (PauliOp.pauliZ ![0, 1]) := by
  intro hcomm
  rw [PauliOp.commute_iff_symplecticInner_eq_zero] at hcomm
  have hsymp : (cliffordConjPauli (bellClifford ^ m) (PauliOp.pauliZ ![0, 1])).symplecticVec =
      symplecticAction (bellSymplectic ^ m) (PauliOp.pauliZ ![0, 1]).symplecticVec := by
    rw [← symplecticAction_cliffordToSymplectic, map_pow, cliffordToSymplectic_bellClifford]
  rw [hsymp] at hcomm
  have hinner : stdSympForm
      ((bellSymplectic ^ m).1 *ᵥ
        pauliSymplecticEquiv (Fin 2) (PauliOp.pauliZ ![0, 1]).symplecticVec)
      (pauliSymplecticEquiv (Fin 2) (PauliOp.pauliZ ![0, 1]).symplecticVec) = 0 := by
    rw [← pauliSymplecticEquiv_symplecticAction, ← symplecticInner_eq_stdSympForm]
    exact hcomm
  have hpow : bellSymplectic ^ m = bellSymplectic ^ (m % 5) := by
    rw [← orderOf_bellSymplectic, pow_mod_orderOf]
  rw [hpow] at hinner
  have hmod_pos : 0 < m % 5 := Nat.pos_of_ne_zero (fun h0 ↦ hm (Nat.dvd_of_mod_eq_zero h0))
  have hmod_lt : m % 5 < 5 := Nat.mod_lt m (by omega)
  have hcheck : ∀ r : Fin 4,
      stdSympForm
        ((bellSymplectic.1 ^ (r.1 + 1)) *ᵥ Pi.single (.inr 1) 1)
        (Pi.single (.inr 1) 1) = 1 := by
    simp only [stdSympForm_eq_sum]; decide
  have hv : pauliSymplecticEquiv (Fin 2) (PauliOp.pauliZ ![0, 1]).symplecticVec =
      Pi.single (.inr 1) 1 := by
    ext x; cases x with
    | inl a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
    | inr a => fin_cases a <;> simp [PauliOp.symplecticVec_apply]
  rw [hv] at hinner
  have hcoe : (bellSymplectic ^ (m % 5)).1 = bellSymplectic.1 ^ (m % 5) := by
    induction (m % 5) with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, Submonoid.coe_mul, ih]
  rw [hcoe] at hinner
  have hr := hcheck ⟨m % 5 - 1, by omega⟩
  rw [show (m % 5 - 1) + 1 = m % 5 by omega, hinner] at hr
  revert hr; decide

/-- **Property 2 (inverse conjugation)** (`main.tex:503`): for every `m` not divisible by `5`,
`(BELL†)^m (I ⊗ Z) BELL^m` anticommutes with `I ⊗ Z`. -/
theorem bell_inv_anticomm_IZ {m : ℕ} (hm : ¬ 5 ∣ m) :
    ¬ Commute (cliffordConjPauli (bellClifford⁻¹ ^ m) (PauliOp.pauliZ ![0, 1]))
      (PauliOp.pauliZ ![0, 1]) := by
  have hinv : bellClifford⁻¹ = bellClifford ^ 4 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']
    have := pow_orderOf_eq_one bellClifford
    rwa [orderOf_bellClifford] at this
  rw [hinv, ← pow_mul]
  refine bell_anticomm_IZ ?_
  intro h5
  have hcop : Nat.Coprime 5 4 := by decide
  exact hm (hcop.dvd_of_dvd_mul_left h5)

/-- **Formalization Note witness** (`main.tex:503`): the anticommutation Property 2 fails when
`5 ∣ m` (e.g. `m = 5`), since `(BELL†)^5 (I ⊗ Z) BELL^5 = I ⊗ Z` commutes with `I ⊗ Z`. -/
theorem bell_anticomm_false_at_five :
    Commute (cliffordConjPauli (bellClifford⁻¹ ^ 5) (PauliOp.pauliZ ![0, 1]))
      (PauliOp.pauliZ ![0, 1]) := by
  have h5 : bellClifford⁻¹ ^ 5 = 1 := by
    rw [inv_pow, show bellClifford ^ 5 = 1 by
      have := pow_orderOf_eq_one bellClifford; rwa [orderOf_bellClifford] at this, inv_one]
  rw [h5, cliffordConjPauli_one_left]

/-! ### 4. Embedding of `M_BELL` in `Sp(2k, 2)` and Lagrangian Invariance Obstruction -/

private def embedBellMat (k : ℕ) (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i, j with
    | .inl a, .inl b =>
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then M (.inl ⟨a.1, ha⟩) (.inl ⟨b.1, hb⟩) else 0
      else if a = b then 1 else 0
    | .inl a, .inr b =>
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then M (.inl ⟨a.1, ha⟩) (.inr ⟨b.1, hb⟩) else 0
      else 0
    | .inr a, .inl b =>
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then M (.inr ⟨a.1, ha⟩) (.inl ⟨b.1, hb⟩) else 0
      else 0
    | .inr a, .inr b =>
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then M (.inr ⟨a.1, ha⟩) (.inr ⟨b.1, hb⟩) else 0
      else if a = b then 1 else 0

private def proj2Vec {k : ℕ} (hk : 2 ≤ k) (v : Fin k ⊕ Fin k → ZMod 2) :
    Fin 2 ⊕ Fin 2 → ZMod 2
  | .inl a => v (.inl ⟨a.1, lt_of_lt_of_le a.2 hk⟩)
  | .inr a => v (.inr ⟨a.1, lt_of_lt_of_le a.2 hk⟩)

private lemma embedBellMat_mulVec {k : ℕ} (hk : 2 ≤ k)
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) (v : Fin k ⊕ Fin k → ZMod 2) :
    (∀ a : Fin 2,
      (embedBellMat k M *ᵥ v) (.inl ⟨a.1, lt_of_lt_of_le a.2 hk⟩) =
        (M *ᵥ proj2Vec hk v) (.inl a) ∧
      (embedBellMat k M *ᵥ v) (.inr ⟨a.1, lt_of_lt_of_le a.2 hk⟩) =
        (M *ᵥ proj2Vec hk v) (.inr a)) ∧
    (∀ a : Fin k, 2 ≤ a.1 →
      (embedBellMat k M *ᵥ v) (.inl a) = v (.inl a) ∧
      (embedBellMat k M *ᵥ v) (.inr a) = v (.inr a)) := by
  have hsum_lt2 : ∀ f : ∀ b : Fin k, b.1 < 2 → ZMod 2,
      (∑ b : Fin k, if hb : b.1 < 2 then f b hb else 0) =
        ∑ b : Fin 2, f ⟨b.1, lt_of_lt_of_le b.2 hk⟩ b.2 := fun f ↦ by
    rw [Fin.sum_univ_two]
    have hsplit : ∑ b : Fin k, (if hb : b.1 < 2 then f b hb else 0) =
        ∑ b ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)),
          if hb : b.1 < 2 then f b hb else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hb
      have hge : ¬ b.1 < 2 := by omega
      simp [hge]
    rw [hsplit, Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
    simp
  constructor
  · intro a
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, embedBellMat, Matrix.of_apply,
        a.2, ↓reduceDIte]
      have h1 : (∑ x : Fin k, (if hx : x.1 < 2 then M (.inl a) (.inl ⟨x.1, hx⟩) else 0) *
          v (.inl x)) =
          ∑ x : Fin k, if hx : x.1 < 2 then M (.inl a) (.inl ⟨x.1, hx⟩) * v (.inl x) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      have h2 : (∑ x : Fin k, (if hx : x.1 < 2 then M (.inl a) (.inr ⟨x.1, hx⟩) else 0) *
          v (.inr x)) =
          ∑ x : Fin k, if hx : x.1 < 2 then M (.inl a) (.inr ⟨x.1, hx⟩) * v (.inr x) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      rw [h1, h2, hsum_lt2 (fun x hx ↦ M (.inl a) (.inl ⟨x.1, hx⟩) * v (.inl x)),
        hsum_lt2 (fun x hx ↦ M (.inl a) (.inr ⟨x.1, hx⟩) * v (.inr x))]
      rfl
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, embedBellMat, Matrix.of_apply,
        a.2, ↓reduceDIte]
      have h1 : (∑ x : Fin k, (if hx : x.1 < 2 then M (.inr a) (.inl ⟨x.1, hx⟩) else 0) *
          v (.inl x)) =
          ∑ x : Fin k, if hx : x.1 < 2 then M (.inr a) (.inl ⟨x.1, hx⟩) * v (.inl x) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      have h2 : (∑ x : Fin k, (if hx : x.1 < 2 then M (.inr a) (.inr ⟨x.1, hx⟩) else 0) *
          v (.inr x)) =
          ∑ x : Fin k, if hx : x.1 < 2 then M (.inr a) (.inr ⟨x.1, hx⟩) * v (.inr x) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      rw [h1, h2, hsum_lt2 (fun x hx ↦ M (.inr a) (.inl ⟨x.1, hx⟩) * v (.inl x)),
        hsum_lt2 (fun x hx ↦ M (.inr a) (.inr ⟨x.1, hx⟩) * v (.inr x))]
      rfl
  · intro a ha
    have hnot : ¬ a.1 < 2 := by omega
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, embedBellMat, Matrix.of_apply,
        hnot, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, embedBellMat, Matrix.of_apply,
        hnot, ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ a)).elim

private lemma embedBellMat_mul {k : ℕ} (hk : 2 ≤ k)
    (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)) :
    embedBellMat k M * embedBellMat k N = embedBellMat k (M * N) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  ext x
  cases x with
  | inl a =>
    by_cases ha : a.1 < 2
    · have h1 := (embedBellMat_mulVec hk M (embedBellMat k N *ᵥ Pi.single j 1)).1 ⟨a.1, ha⟩
      have h2 := (embedBellMat_mulVec hk (M * N) (Pi.single j 1)).1 ⟨a.1, ha⟩
      have hp : proj2Vec hk (embedBellMat k N *ᵥ Pi.single j 1) =
          N *ᵥ proj2Vec hk (Pi.single j 1) := by
        ext z
        cases z with
        | inl c => exact ((embedBellMat_mulVec hk N (Pi.single j 1)).1 c).1
        | inr c => exact ((embedBellMat_mulVec hk N (Pi.single j 1)).1 c).2
      change (embedBellMat k M *ᵥ (embedBellMat k N *ᵥ Pi.single j 1))
          (.inl ⟨a.1, lt_of_lt_of_le ha hk⟩) =
        (embedBellMat k (M * N) *ᵥ Pi.single j 1) (.inl ⟨a.1, lt_of_lt_of_le ha hk⟩)
      rw [h1.1, h2.1, hp, Matrix.mulVec_mulVec]
    · have hge : 2 ≤ a.1 := by omega
      rw [((embedBellMat_mulVec hk M _).2 a hge).1,
        ((embedBellMat_mulVec hk N _).2 a hge).1,
        ((embedBellMat_mulVec hk (M * N) _).2 a hge).1]
  | inr a =>
    by_cases ha : a.1 < 2
    · have h1 := (embedBellMat_mulVec hk M (embedBellMat k N *ᵥ Pi.single j 1)).1 ⟨a.1, ha⟩
      have h2 := (embedBellMat_mulVec hk (M * N) (Pi.single j 1)).1 ⟨a.1, ha⟩
      have hp : proj2Vec hk (embedBellMat k N *ᵥ Pi.single j 1) =
          N *ᵥ proj2Vec hk (Pi.single j 1) := by
        ext z
        cases z with
        | inl c => exact ((embedBellMat_mulVec hk N (Pi.single j 1)).1 c).1
        | inr c => exact ((embedBellMat_mulVec hk N (Pi.single j 1)).1 c).2
      change (embedBellMat k M *ᵥ (embedBellMat k N *ᵥ Pi.single j 1))
          (.inr ⟨a.1, lt_of_lt_of_le ha hk⟩) =
        (embedBellMat k (M * N) *ᵥ Pi.single j 1) (.inr ⟨a.1, lt_of_lt_of_le ha hk⟩)
      rw [h1.2, h2.2, hp, Matrix.mulVec_mulVec]
    · have hge : 2 ≤ a.1 := by omega
      rw [((embedBellMat_mulVec hk M _).2 a hge).2,
        ((embedBellMat_mulVec hk N _).2 a hge).2,
        ((embedBellMat_mulVec hk (M * N) _).2 a hge).2]

private lemma embedBellMat_one {k : ℕ} : embedBellMat k 1 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [embedBellMat, Matrix.one_apply, Fin.ext_iff] <;> omega

/-- Embedding of the two-qubit Bell gate symplectic matrix `bellSymplectic` into `Sp(2k, 2)` for
every `2 ≤ k`, acting as `M_BELL` on qubits `0, 1` and as the identity on qubits `2..k-1`
(`main.tex:490`). -/
def embedBellSymplectic (k : ℕ) (hk : 2 ≤ k) : Matrix.symplecticGroup (Fin k) (ZMod 2) :=
  ⟨embedBellMat k bellSymplectic.1, by
    rw [mem_symplecticGroup_iff_stdSympForm]
    intro u v
    rw [stdSympForm_eq_sum, stdSympForm_eq_sum]
    let S : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S]
    congr 1
    · have hsum2 : ∀ w₁ w₂ : Fin k ⊕ Fin k → ZMod 2,
          ∑ q ∈ S, (w₁ (.inl q) * w₂ (.inr q) + w₁ (.inr q) * w₂ (.inl q)) =
            stdSympForm (proj2Vec hk w₁) (proj2Vec hk w₂) := fun w₁ w₂ ↦ by
        rw [stdSympForm_eq_sum, Fin.sum_univ_two,
          Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
        rfl
      rw [hsum2, hsum2]
      have hpu : proj2Vec hk (embedBellMat k bellSymplectic.1 *ᵥ u) =
          bellSymplectic.1 *ᵥ proj2Vec hk u := by
        ext z
        cases z with
        | inl c => exact ((embedBellMat_mulVec hk bellSymplectic.1 u).1 c).1
        | inr c => exact ((embedBellMat_mulVec hk bellSymplectic.1 u).1 c).2
      have hpv : proj2Vec hk (embedBellMat k bellSymplectic.1 *ᵥ v) =
          bellSymplectic.1 *ᵥ proj2Vec hk v := by
        ext z
        cases z with
        | inl c => exact ((embedBellMat_mulVec hk bellSymplectic.1 v).1 c).1
        | inr c => exact ((embedBellMat_mulVec hk bellSymplectic.1 v).1 c).2
      rw [hpu, hpv]
      exact mem_symplecticGroup_iff_stdSympForm.mp bellSymplectic.2 _ _
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        not_or] at hq
      have hge : 2 ≤ q.1 := by omega
      rw [((embedBellMat_mulVec hk bellSymplectic.1 u).2 q hge).1,
        ((embedBellMat_mulVec hk bellSymplectic.1 u).2 q hge).2,
        ((embedBellMat_mulVec hk bellSymplectic.1 v).2 q hge).1,
        ((embedBellMat_mulVec hk bellSymplectic.1 v).2 q hge).2]⟩

private lemma coe_embedBellSymplectic_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((embedBellSymplectic k hk) ^ n).1 = embedBellMat k (bellSymplectic.1 ^ n) := by
  induction n with
  | zero => simp [embedBellMat_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, Submonoid.coe_mul, ih]
    exact embedBellMat_mul hk _ _

/-- `embedBellSymplectic k hk` has order `5` in `Sp(2k, 2)` for every `2 ≤ k`. -/
theorem orderOf_embedBellSymplectic (k : ℕ) (hk : 2 ≤ k) :
    orderOf (embedBellSymplectic k hk) = 5 := by
  have h5 : (embedBellSymplectic k hk) ^ 5 = 1 := by
    apply Subtype.ext
    rw [coe_embedBellSymplectic_pow]
    have hb5 : bellSymplectic.1 ^ 5 = 1 := by decide
    rw [hb5, embedBellMat_one]; rfl
  have hne1 : embedBellSymplectic k hk ≠ 1 := by
    intro h
    have h01 := congrArg
      (fun M : Matrix.symplecticGroup (Fin k) (ZMod 2) ↦
        M.1 (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩)) h
    simp only [embedBellSymplectic, embedBellMat, Matrix.of_apply, show (0 : ℕ) < 2 by omega,
      show (1 : ℕ) < 2 by omega, ↓reduceDIte, Submonoid.coe_one, Matrix.one_apply] at h01
    have hneq : (Sum.inl ⟨0, by omega⟩ : Fin k ⊕ Fin k) ≠ Sum.inl ⟨1, by omega⟩ := by
      intro heq; simp [Fin.ext_iff] at heq
    simp only [hneq, ↓reduceIte] at h01
    have h10 : bellSymplectic.1 (.inl 0) (.inl 1) = 1 := by decide
    change bellSymplectic.1 (.inl 0) (.inl 1) = 0 at h01
    rw [h10] at h01; revert h01; decide
  exact @orderOf_eq_prime _ _ _ 5 ⟨by decide⟩ h5 hne1

/-- **Lagrangian invariance obstruction for powers of the Bell gate**: for every `2 ≤ k` and every
`b` not divisible by `5`, there is no `k`-dimensional isotropic (Lagrangian) subspace
`L ≤ (Fin k ⊕ Fin k → ZMod 2)` invariant under `(embedBellSymplectic k hk) ^ b`. -/
theorem no_invariant_lagrangian_embedBell_pow {k : ℕ} (hk : 2 ≤ k) {b : ℕ} (hb : ¬ 5 ∣ b)
    (L : Submodule (ZMod 2) (Fin k ⊕ Fin k → ZMod 2))
    (hiso : ∀ u ∈ L, ∀ v ∈ L, stdSympForm u v = 0)
    (hdim : Module.finrank (ZMod 2) L = k)
    (hinv : ∀ v ∈ L, ((embedBellSymplectic k hk) ^ b).1 *ᵥ v ∈ L) :
    False := by
  have hbell_orbit : ∀ r : Fin 4, ∀ w : Fin 2 ⊕ Fin 2 → ZMod 2,
      (∀ j : Fin 5, stdSympForm w ((bellSymplectic.1 ^ (r.1 + 1)) ^ j.1 *ᵥ w) = 0) →
        w = 0 := by
    simp only [stdSympForm_eq_sum]; decide
  have hbell_fix : ∀ r : Fin 4, ∀ v : Fin 2 ⊕ Fin 2 → ZMod 2,
      bellSymplectic.1 ^ (r.1 + 1) *ᵥ v = v → v = 0 := by decide
  have hmod_pos : 0 < b % 5 := Nat.pos_of_ne_zero (fun h0 ↦ hb (Nat.dvd_of_mod_eq_zero h0))
  have hmod_lt : b % 5 < 5 := Nat.mod_lt b (by omega)
  let r : Fin 4 := ⟨b % 5 - 1, by omega⟩
  have hr_eq : r.1 + 1 = b % 5 := by dsimp [r]; omega
  have hMb : ((embedBellSymplectic k hk) ^ b).1 =
      embedBellMat k (bellSymplectic.1 ^ (r.1 + 1)) := by
    have hpow : (embedBellSymplectic k hk) ^ b = (embedBellSymplectic k hk) ^ (b % 5) := by
      rw [← orderOf_embedBellSymplectic k hk, pow_mod_orderOf]
    rw [hpow, coe_embedBellSymplectic_pow, hr_eq]
  -- Every v ∈ L vanishes on qubits 0 and 1.
  have hvanish : ∀ v ∈ L, proj2Vec hk v = 0 := by
    intro v hv
    let M := ((embedBellSymplectic k hk) ^ b).1
    let w := M *ᵥ v + v
    have hwL : w ∈ L := L.add_mem (hinv v hv) hv
    have hw_pow_L : ∀ j : ℕ, M ^ j *ᵥ w ∈ L := fun j ↦ by
      induction j with
      | zero => simpa using hwL
      | succ j ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact hinv _ ih
    have hMpow : ∀ j : ℕ, M ^ j = embedBellMat k ((bellSymplectic.1 ^ (r.1 + 1)) ^ j) := by
      intro j
      induction j with
      | zero => simp [embedBellMat_one]
      | succ j ih =>
        rw [pow_succ, pow_succ, ih]
        change embedBellMat k _ * ((embedBellSymplectic k hk) ^ b).1 = _
        rw [hMb]
        exact embedBellMat_mul hk _ _
    have hw_ge2 : ∀ q : Fin k, 2 ≤ q.1 → w (.inl q) = 0 ∧ w (.inr q) = 0 := fun q hq ↦ by
      have hMv := (embedBellMat_mulVec hk (bellSymplectic.1 ^ (r.1 + 1)) v).2 q hq
      constructor
      · simp only [w, M, hMb, Pi.add_apply, hMv.1, CharTwo.add_self_eq_zero]
      · simp only [w, M, hMb, Pi.add_apply, hMv.2, CharTwo.add_self_eq_zero]
    have hproj_w : proj2Vec hk w = 0 := by
      apply hbell_orbit r (proj2Vec hk w)
      intro j
      have horth : stdSympForm w (M ^ j.1 *ᵥ w) = 0 := hiso w hwL _ (hw_pow_L j.1)
      have hproj_Mj : proj2Vec hk (M ^ j.1 *ᵥ w) =
          (bellSymplectic.1 ^ (r.1 + 1)) ^ j.1 *ᵥ proj2Vec hk w := by
        ext z
        cases z with
        | inl c =>
          rw [hMpow j.1]; exact ((embedBellMat_mulVec hk _ w).1 c).1
        | inr c =>
          rw [hMpow j.1]; exact ((embedBellMat_mulVec hk _ w).1 c).2
      rw [← hproj_Mj, ← horth, stdSympForm_eq_sum, stdSympForm_eq_sum]
      let S : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      rw [← Finset.sum_add_sum_compl S]
      have hcompl : ∑ q ∈ Sᶜ,
          (w (.inl q) * (M ^ j.1 *ᵥ w) (.inr q) + w (.inr q) * (M ^ j.1 *ᵥ w) (.inl q)) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
          not_or] at hq
        have hge : 2 ≤ q.1 := by omega
        rw [(hw_ge2 q hge).1, (hw_ge2 q hge).2, zero_mul, zero_mul, add_zero]
      rw [hcompl, add_zero, Fin.sum_univ_two,
        Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
      rfl
    apply hbell_fix r (proj2Vec hk v)
    ext z
    have hz := congrFun hproj_w z
    have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h ↦ by
      have := congrArg (· + b) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    cases z with
    | inl c =>
      have h1 := ((embedBellMat_mulVec hk (bellSymplectic.1 ^ (r.1 + 1)) v).1 c).1
      simp only [proj2Vec, w, M, hMb, Pi.add_apply, Pi.zero_apply] at hz
      rw [h1] at hz
      exact hadd _ _ hz
    | inr c =>
      have h2 := ((embedBellMat_mulVec hk (bellSymplectic.1 ^ (r.1 + 1)) v).1 c).2
      simp only [proj2Vec, w, M, hMb, Pi.add_apply, Pi.zero_apply] at hz
      rw [h2] at hz
      exact hadd _ _ hz
  -- Hence L embeds as an isotropic subspace of the symplectic space on the remaining k - 2 qubits.
  let ι₂ := { q : Fin k // 2 ≤ q.1 }
  let res : (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] (ι₂ ⊕ ι₂ → ZMod 2) :=
    { toFun := fun v z ↦ match z with
        | .inl q => v (.inl q.1)
        | .inr q => v (.inr q.1)
      map_add' := fun u v ↦ by ext z; cases z <;> rfl
      map_smul' := fun c v ↦ by ext z; cases z <;> rfl }
  let L₂ : Submodule (ZMod 2) (ι₂ ⊕ ι₂ → ZMod 2) := L.map res
  have hinj : ∀ v ∈ L, res v = 0 → v = 0 := by
    intro v hv hres
    have hp := hvanish v hv
    ext z
    cases z with
    | inl q =>
      by_cases hq : q.1 < 2
      · exact congrFun hp (.inl ⟨q.1, hq⟩)
      · exact congrFun hres (.inl ⟨q, by omega⟩)
    | inr q =>
      by_cases hq : q.1 < 2
      · exact congrFun hp (.inr ⟨q.1, hq⟩)
      · exact congrFun hres (.inr ⟨q, by omega⟩)
  have hdim_L₂ : Module.finrank (ZMod 2) L₂ = k := by
    rw [← hdim]
    have hker : LinearMap.ker (res.domRestrict L) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ hkv
      exact Subtype.ext (hinj v hv hkv)
    have hrange : LinearMap.range (res.domRestrict L) = L₂ := by
      ext y; simp [L₂, Submodule.mem_map]
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
  have hiso_L₂ : ∀ u ∈ L₂, ∀ v ∈ L₂, stdSympForm u v = 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have huv := hiso u hu v hv
    rw [stdSympForm_eq_sum] at huv ⊢
    let S : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    rw [← Finset.sum_add_sum_compl S] at huv
    have hS0 : ∑ q ∈ S, (u (.inl q) * v (.inr q) + u (.inr q) * v (.inl q)) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      have hpu := hvanish u hu
      rcases hq with rfl | rfl
      · have h1 : u (.inl ⟨0, by omega⟩) = 0 := congrFun hpu (.inl 0)
        have h2 : u (.inr ⟨0, by omega⟩) = 0 := congrFun hpu (.inr 0)
        rw [h1, h2, zero_mul, zero_mul, add_zero]
      · have h1 : u (.inl ⟨1, by omega⟩) = 0 := congrFun hpu (.inl 1)
        have h2 : u (.inr ⟨1, by omega⟩) = 0 := congrFun hpu (.inr 1)
        rw [h1, h2, zero_mul, zero_mul, add_zero]
    rw [hS0, zero_add] at huv
    let eC : ι₂ ≃ { q : Fin k // q ∈ Sᶜ } :=
      { toFun := fun q ↦ ⟨q.1, by
          simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            not_or]
          have := q.2; omega⟩
        invFun := fun q ↦ ⟨q.1, by
          have hq := q.2
          simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            not_or] at hq
          omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← huv]
    rw [← Finset.sum_coe_sort Sᶜ]
    exact Fintype.sum_equiv eC _ _ fun _ ↦ rfl
  -- An isotropic subspace of F_2^{2(k-2)} has dimension at most k - 2.
  let L₂' : Submodule (ZMod 2) (ι₂ → ZMod 2 × ZMod 2) :=
    L₂.map (pauliSymplecticEquiv ι₂).symm.toLinearMap
  have hdim_L₂' : Module.finrank (ZMod 2) L₂' = k := by
    rw [← hdim_L₂]
    exact LinearEquiv.finrank_map_eq (pauliSymplecticEquiv ι₂).symm L₂
  have hle_orth : L₂' ≤ PauliOp.symplecticBilin.orthogonal L₂' := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [PauliOp.symplecticBilin_apply, symplecticInner_eq_stdSympForm]
    simpa using hiso_L₂ v hv u hu
  have hfin_orth := PauliOp.symplecticBilin.finrank_orthogonal
    PauliOp.nondegenerate_symplecticBilin L₂'
  have hfin_le := Submodule.finrank_mono hle_orth
  have hfin_tot : Module.finrank (ZMod 2) (ι₂ → ZMod 2 × ZMod 2) = 2 * Fintype.card ι₂ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]; omega
  have hcard_ι₂ : Fintype.card ι₂ = k - 2 := by
    have heq : Fintype.card ι₂ = (Finset.univ.filter (fun q : Fin k ↦ 2 ≤ q.1)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun q ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩⟩,
         fun q ↦ ⟨q.1, (Finset.mem_filter.mp q.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq]
    let S : Finset (Fin k) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hfilt : Finset.univ.filter (fun q : Fin k ↦ 2 ≤ q.1) = Sᶜ := by
      ext q
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]
      omega
    rw [hfilt, Finset.card_compl, Fintype.card_fin,
      Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
  omega

end BellGate

end Papers.arxiv_2602_13395
