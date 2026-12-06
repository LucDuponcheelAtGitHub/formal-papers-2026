module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Yue Xin, "The
   $ϕ$-conjugation of quaternionic matrices and generalized Autonne-Takagi factorization",
   arXiv:2609.22825, https://arxiv.org/abs/2609.22825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22825.Defs
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint
public import TauCeti.Analysis.Quaternion.UnitaryMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring


/-!
# Quaternionic Schur Triangularization and Normal / $\phi$-Normal Diagonalization

This module formalizes the Schur triangularization and normal diagonalization corollaries in
Section 3 (lines 614–647) of Cailing Yao, Bingzhe Hou, and Yue Xin, *The $\phi$-conjugation of
quaternionic matrices and generalized Autonne-Takagi factorization* (`arXiv:2609.22825`), together
with foundational characterization lemmas for unitary and normal matrices.

## Main declarations

* `mem_unitary_iff_conjTranspose_mul`, `conjTranspose_mem_unitary`, `complex_mul_eq_one_comm`,
  `quat_mem_unitary_of_conjTranspose_mul_eq_one`, `quat_mul_eq_one_comm`,
  `isStarNormal_quat_iff`, `isStarNormal_of_unitary_conj_diagonal`: helper characterizations for
  unitary and star-normal complex and quaternionic matrices.
* `exists_unitary_upperTriangular_quat`: Lemma 3.6 (`\cite{Z}`), quaternionic
  Schur triangularization with upper-half-plane complex diagonal right eigenvalues.
* `isStarNormal_iff_exists_unitary_diagonal`, `isHermitian_iff_exists_unitary_diagonal_real`:
  Corollary 3.7 (`\cite{Z}`, lines 617–623), unitary diagonalization of normal and Hermitian
  quaternionic matrices.
* `exists_unitary_phiUpperTriangular`: Corollary 3.8 (lines 625–627), unitary $\phi$-upper
  triangularization for $\phi \in \mathbb{S}^3$.
* `isPhiConjugateNormal_iff_exists_areUnitaryPhiCongruent_diagonal`,
  `exists_unitary_phiDiagonal_canonical_of_isPhiConjugateNormal`,
  `phiDiagonal_canonical_unique_perm`, `areUnitaryPhiCongruent_phiDiagonal_canonical_unique_perm`:
  Corollary 3.9 and Remark 3.10 (lines 629–647), diagonalization and
  canonical form (existence and uniqueness up to permutation) for $\phi \in \mathbb{S}$.

## Source correspondence

* `The_phi-conjugation_of_quaternionic_matrices.tex`:
  - Section 3 (lines 614–647): Lemma 3.6, normal/Hermitian diagonalization
    Corollary 3.7, $\phi$-upper triangularization Corollary 3.8, Corollary 3.9, and
    Remark 3.10.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2609_22825

/-! ### Helper lemmas for unitary and star-normal matrices -/

section UnitaryAndNormalHelpers

/-- A matrix `U` belongs to `unitary (Matrix n n R)` if and only if `Uᴴ * U = 1 ∧ U * Uᴴ = 1`. -/
theorem mem_unitary_iff_conjTranspose_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] (U : Matrix n n R) :
    U ∈ unitary (Matrix n n R) ↔ Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]

/-- The conjugate transpose of a unitary matrix is unitary. -/
theorem conjTranspose_mem_unitary {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [StarRing R] {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) :
    Uᴴ ∈ unitary (Matrix n n R) := by
  rw [mem_unitary_iff_conjTranspose_mul] at hU ⊢
  simpa using ⟨hU.2, hU.1⟩

/-- A right inverse of a finite square complex matrix is also a left inverse. -/
theorem complex_mul_eq_one_comm {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (h : P * Q = 1) : Q * P = 1 := by
  let f : (n → ℂ) →ₗ[ℂ] (n → ℂ) := Matrix.mulVecLin Q
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : (P * Q) *ᵥ x = (P * Q) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec P) hxy
    simpa [h] using h1
  have hf_surj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf_inj
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨x, hx⟩ := hf_surj (Pi.single j 1)
  change Q *ᵥ x = Pi.single j 1 at hx
  have hcol : (Q * P) *ᵥ Pi.single j 1 = Pi.single j 1 := by
    calc
      (Q * P) *ᵥ Pi.single j 1 = (Q * P) *ᵥ (Q *ᵥ x) := by rw [← hx]
      _ = Q *ᵥ ((P * Q) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Q *ᵥ x := by rw [h, Matrix.one_mulVec]
      _ = Pi.single j 1 := hx
  have hi := congr_fun hcol i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hi

/-- A finite square quaternionic matrix `U` satisfying `Uᴴ * U = 1` is unitary. -/
theorem quat_mem_unitary_of_conjTranspose_mul_eq_one {n : Type*} [Fintype n]
    [DecidableEq n] {U : Matrix n n ℍ[ℝ]} (h : Uᴴ * U = 1) :
    U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [mem_unitary_iff_conjTranspose_mul]
  refine ⟨h, ?_⟩
  apply Matrix.quatToComplex_injective
  rw [Matrix.quatToComplex_mul, Matrix.quatToComplex_conjTranspose, Matrix.quatToComplex_one]
  apply complex_mul_eq_one_comm
  rw [← Matrix.quatToComplex_conjTranspose, ← Matrix.quatToComplex_mul, h,
    Matrix.quatToComplex_one]

/-- A right inverse of a finite square quaternionic matrix is also a left inverse. -/
theorem quat_mul_eq_one_comm {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℍ[ℝ]} (h : P * Q = 1) : Q * P = 1 := by
  apply Matrix.quatToComplex_injective
  rw [Matrix.quatToComplex_mul, Matrix.quatToComplex_one]
  apply complex_mul_eq_one_comm
  rw [← Matrix.quatToComplex_mul, h, Matrix.quatToComplex_one]

/-- A quaternionic matrix `A` is star-normal if and only if `Aᴴ * A = A * Aᴴ`. -/
theorem isStarNormal_quat_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    IsStarNormal A ↔ Aᴴ * A = A * Aᴴ := by
  rw [isStarNormal_iff, Commute, SemiconjBy, Matrix.star_eq_conjTranspose]

private theorem quat_mul_star_self (q : ℍ[ℝ]) : q * star q = star q * q := by
  have h1 : star (star q) * star q = ((Quaternion.normSq (star q) : ℝ) : ℍ[ℝ]) :=
    Quaternion.star_mul_self (star q)
  rw [star_star, Quaternion.normSq_star, ← Quaternion.star_mul_self] at h1
  exact h1

private theorem quat_sum_re {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Any quaternionic matrix unitarily equivalent to a diagonal matrix is star-normal. -/
theorem isStarNormal_of_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A U : Matrix n n ℍ[ℝ]} {d : n → ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ]))
    (hUAU : U * A * Uᴴ = Matrix.diagonal d) :
    IsStarNormal A := by
  rw [mem_unitary_iff_conjTranspose_mul] at hU
  rw [isStarNormal_quat_iff]
  set D : Matrix n n ℍ[ℝ] := Matrix.diagonal d
  have hD_norm : Dᴴ * D = D * Dᴴ := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [D, quat_mul_star_self]
    · simp [D, hij]
  have hA_eq : A = Uᴴ * D * U := by
    calc
      A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * D * U := by rw [hUAU]
  rw [hA_eq]
  calc
    (Uᴴ * D * U)ᴴ * (Uᴴ * D * U) = Uᴴ * Dᴴ * (U * Uᴴ) * D * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Uᴴ * (Dᴴ * D) * U := by rw [hU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * (D * Dᴴ) * U := by rw [hD_norm]
    _ = Uᴴ * D * (U * Uᴴ) * Dᴴ * U := by rw [hU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Uᴴ * D * U) * (Uᴴ * D * U)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end UnitaryAndNormalHelpers

/-! ### Lemma 3.6 and Corollaries: Quaternionic Schur triangularization and
normal/Hermitian diagonalization -/

section SchurAndNormalDiagonalization

/-- Every diagonal entry of an upper triangular quaternionic matrix with upper-half-plane
complex diagonal entries is a right eigenvalue. -/
private theorem coeComplex_diag_mem_rightEigenvalues_of_upperTriangular {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} (d : Fin n → ℂ) (hd : ∀ i, 0 ≤ (d i).im)
    (hT_tri : ∀ i j : Fin n, j < i → T i j = 0)
    (hT_diag : ∀ i : Fin n, T i i = ((d i : ℂ) : ℍ[ℝ])) (k : Fin n) :
    ((d k : ℂ) : ℍ[ℝ]) ∈ Matrix.rightEigenvalues T := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    let T' : Matrix (Fin n) (Fin n) ℍ[ℝ] := T.submatrix Fin.succ Fin.succ
    have hT'_tri : ∀ i j : Fin n, j < i → T' i j = 0 := fun i j hji ↦
      hT_tri i.succ j.succ (Fin.succ_lt_succ_iff.mpr hji)
    have hT'_diag : ∀ i : Fin n, T' i i = ((d i.succ : ℂ) : ℍ[ℝ]) := fun i ↦ hT_diag i.succ
    have he0 : ((d 0 : ℂ) : ℍ[ℝ]) ∈ Matrix.rightEigenvalues T := by
      simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff]
      refine ⟨Pi.single 0 1, ?_, ?_⟩
      · intro h0
        have := congr_fun h0 0
        simp at this
      · funext i
        refine Fin.cases ?_ ?_ i
        · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
          · simp [hT_diag 0]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        · intro i'
          have hi0 : T i'.succ 0 = 0 := hT_tri i'.succ 0 (Fin.succ_pos i')
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
          · simp [hi0]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
    refine Fin.cases he0 ?_ k
    intro k'
    have hih := ih (fun i ↦ d i.succ) (fun i ↦ hd i.succ) hT'_tri hT'_diag k'
    simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hih
    obtain ⟨w, hw0, hw⟩ := hih
    by_cases hdk : d k'.succ = d 0
    · rw [hdk]
      exact he0
    · let z0 : ℍ[ℝ] := ((d 0 : ℂ) : ℍ[ℝ])
      let zk : ℍ[ℝ] := ((d k'.succ : ℂ) : ℍ[ℝ])
      let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
        { toFun := fun y ↦ y * zk - z0 * y
          map_add' := fun x y ↦ by noncomm_ring
          map_smul' := fun r y ↦ by
            simp only [RingHom.id_apply, Algebra.smul_def]
            ext <;> simp <;> ring }
      have hL_inj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro y hy
        rw [LinearMap.mem_ker] at hy
        by_contra hy0
        have heq : z0 * y = y * zk := (sub_eq_zero.mp hy).symm
        have hsim : Quaternion.IsQuatSimilar z0 zk := by
          rw [Quaternion.isQuatSimilar_iff]
          refine ⟨y, hy0, ?_⟩
          calc
            zk = y⁻¹ * (y * zk) := by rw [← mul_assoc, inv_mul_cancel₀ hy0, one_mul]
            _ = y⁻¹ * (z0 * y) := by rw [heq]
            _ = y⁻¹ * z0 * y := by rw [mul_assoc]
        have h1 := Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar (hd 0) hsim
        have h2 := Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar (hd k'.succ)
          (Quaternion.IsQuatSimilar.refl zk)
        exact hdk (h2.trans h1.symm)
      have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
      obtain ⟨y, hy⟩ := hL_surj (∑ j' : Fin n, T 0 j'.succ * w j')
      let v : Fin (n + 1) → ℍ[ℝ] := Fin.cases y w
      simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff]
      refine ⟨v, ?_, ?_⟩
      · intro hv0
        apply hw0
        funext j'
        exact congr_fun hv0 j'.succ
      · funext i
        refine Fin.cases ?_ ?_ i
        · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, hT_diag 0]
          have hy' : y * zk - z0 * y = ∑ j' : Fin n, T 0 j'.succ * w j' := hy
          calc
            z0 * y + ∑ j' : Fin n, T 0 j'.succ * w j'
                = z0 * y + (y * zk - z0 * y) := by rw [hy']
            _ = y * zk := add_sub_cancel _ _
        · intro i'
          have hi0 : T i'.succ 0 = 0 := hT_tri i'.succ 0 (Fin.succ_pos i')
          have hwi := congr_fun hw i'
          simp only [T', Matrix.submatrix_apply, Matrix.mulVec, dotProduct] at hwi
          simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero,
            Fin.cases_succ, hi0, zero_mul, zero_add]
          exact hwi

/-- Lemma 3.6 (`\cite{Z}`, quaternionic Schur triangularization): for any
$A \in M_n(\mathbb{H})$, there exist a unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ and
complex numbers $d_1, \dots, d_n \in \mathbb{C}$ with $\mathrm{Im}(d_t) \ge 0$ such that
$U A U^*$ is upper triangular with diagonal entries $d_1, \dots, d_n$, and each $d_t$ is a right
eigenvalue of $A$. -/
theorem exists_unitary_upperTriangular_quat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℂ),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
        (∀ i, 0 ≤ (d i).im) ∧
        (∀ i, ((d i : ℂ) : ℍ[ℝ]) ∈ Matrix.rightEigenvalues A) ∧
        (∀ i j : Fin n, j < i → (U * A * Uᴴ) i j = 0) ∧
        (∀ i : Fin n, (U * A * Uᴴ) i i = ((d i : ℂ) : ℍ[ℝ])) := by
  induction n with
  | zero =>
    exact ⟨1, Fin.elim0, one_mem _, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨z0, hz0_im, hz0_eig⟩ := Matrix.exists_coeComplex_mem_rightEigenvalues A
    simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff] at hz0_eig
    obtain ⟨v, hv0, hv⟩ := hz0_eig
    let x0 : PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ[ℝ]) := WithLp.toLp 2 v
    have hx0_ne : x0 ≠ 0 := fun h0 ↦ hv0 (congrArg WithLp.ofLp h0)
    have hnorm_ne : ‖x0‖ ≠ 0 := norm_ne_zero_iff.mpr hx0_ne
    let x : PiLp 2 (fun _ : Fin (n + 1) ↦ ℍ[ℝ]) := (‖x0‖⁻¹ : ℝ) • x0
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x0)),
        inv_mul_cancel₀ hnorm_ne]
    obtain ⟨W, hW_apply⟩ :=
      TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (n + 1)) hx_norm
    have hW_col0 : W.1 *ᵥ Pi.single 0 1 = WithLp.ofLp x := by
      simpa [TauCeti.quaternionUnitaryIsometry_apply] using congrArg WithLp.ofLp hW_apply
    have hW_unit : W.1 ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := W.property
    have hW_star_unit : W.1ᴴ ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :=
      conjTranspose_mem_unitary hW_unit
    have hW_mul : W.1ᴴ * W.1 = 1 :=
      (mem_unitary_iff_conjTranspose_mul W.1).mp hW_unit |>.1
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := W.1ᴴ * A * W.1
    have hx_eig : A *ᵥ WithLp.ofLp x = fun i ↦ WithLp.ofLp x i * ((z0 : ℂ) : ℍ[ℝ]) := by
      funext i
      let r : ℝ := ‖x0‖⁻¹
      let c : ℍ[ℝ] := (r : ℍ[ℝ])
      have hx_entry : ∀ j : Fin (n + 1), WithLp.ofLp x j = v j * c := fun j ↦ by
        have h1 : WithLp.ofLp x j = r • v j := rfl
        rw [h1, Algebra.smul_def]
        ext <;> simp [c] <;> ring
      have hvi : ∑ j, A i j * v j = v i * ((z0 : ℂ) : ℍ[ℝ]) := congr_fun hv i
      calc
        (A *ᵥ WithLp.ofLp x) i = ∑ j, A i j * (v j * c) := by
          simp only [Matrix.mulVec, dotProduct, hx_entry]
        _ = (∑ j, A i j * v j) * c := by simp only [Finset.sum_mul, mul_assoc]
        _ = (v i * ((z0 : ℂ) : ℍ[ℝ])) * c := by rw [hvi]
        _ = (v i * c) * ((z0 : ℂ) : ℍ[ℝ]) := by ext <;> simp [c] <;> ring
        _ = WithLp.ofLp x i * ((z0 : ℂ) : ℍ[ℝ]) := by rw [← hx_entry i]
    have hB_col0 : ∀ i : Fin (n + 1),
        B i 0 = (Pi.single 0 (1 : ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ]) i * ((z0 : ℂ) : ℍ[ℝ]) := by
      intro i
      have h1 : B i 0 = (B *ᵥ Pi.single 0 1) i := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hB_eq : B = W.1ᴴ * (A * W.1) := Matrix.mul_assoc W.1ᴴ A W.1
      rw [h1, hB_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hW_col0, hx_eig]
      have h3 : W.1ᴴ *ᵥ (fun j ↦ WithLp.ofLp x j * ((z0 : ℂ) : ℍ[ℝ])) =
          fun r ↦ (W.1ᴴ *ᵥ WithLp.ofLp x) r * ((z0 : ℂ) : ℍ[ℝ]) := by
        funext r
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      have h4 : W.1ᴴ *ᵥ WithLp.ofLp x = Pi.single 0 1 := by
        rw [← hW_col0, Matrix.mulVec_mulVec, hW_mul, Matrix.one_mulVec]
      rw [h3, h4]
    let B' : Matrix (Fin n) (Fin n) ℍ[ℝ] := B.submatrix Fin.succ Fin.succ
    obtain ⟨U', d', hU'_unit, hd'_im, _, hU'_tri, hU'_diag⟩ := ih B'
    rw [mem_unitary_iff_conjTranspose_mul] at hU'_unit
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U' i' j') j) i
    have hV_unit : V ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := by
      apply quat_mem_unitary_of_conjTranspose_mul_eq_one
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, V,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply]
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp
        · intro j'
          simp [(Fin.succ_ne_zero j').symm]
      · intro i'
        refine Fin.cases ?_ ?_ j
        · simp
        · intro j'
          have hentry := congr_fun₂ hU'_unit.1 i' j'
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry
    have hVB_zero : ∀ k : Fin (n + 1), (V * B) 0 k = B 0 k := fun k ↦ by
      simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
    have hVB_succ : ∀ (i' : Fin n) (k : Fin (n + 1)),
        (V * B) i'.succ k = ∑ l' : Fin n, U' i' l' * B l'.succ k := fun i' k ↦ by
      simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
    have hVBV_00 : (V * B * Vᴴ) 0 0 = ((z0 : ℂ) : ℍ[ℝ]) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, V, hVB_zero,
        hB_col0 0]
    have hVBV_succ0 : ∀ i' : Fin n, (V * B * Vᴴ) i'.succ 0 = 0 := fun i' ↦ by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, V, hVB_succ, hB_col0]
    have hVBV_succ : ∀ i' j' : Fin n, (V * B * Vᴴ) i'.succ j'.succ = (U' * B' * U'ᴴ) i' j' :=
      fun i' j' ↦ by
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, hVB_succ,
          V, B', Finset.sum_mul]
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := V * W.1ᴴ
    let d : Fin (n + 1) → ℂ := Fin.cases z0 d'
    have hU_unit : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :=
      Submonoid.mul_mem _ hV_unit hW_star_unit
    have hUAU : U * A * Uᴴ = V * B * Vᴴ := by
      calc
        (V * W.1ᴴ) * A * (V * W.1ᴴ)ᴴ = V * (W.1ᴴ * A * W.1) * Vᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = V * B * Vᴴ := rfl
    have hT_tri : ∀ i j : Fin (n + 1), j < i → (U * A * Uᴴ) i j = 0 := by
      intro i j hji
      rw [hUAU]
      revert j
      refine Fin.cases ?_ ?_ i
      · intro j hji
        exact absurd hji (Fin.not_lt_zero j)
      · intro i' j
        refine Fin.cases ?_ ?_ j
        · intro _
          exact hVBV_succ0 i'
        · intro j' hji
          rw [hVBV_succ]
          exact hU'_tri i' j' (Fin.succ_lt_succ_iff.mp hji)
    have hT_diag : ∀ i : Fin (n + 1), (U * A * Uᴴ) i i = ((d i : ℂ) : ℍ[ℝ]) := by
      intro i
      rw [hUAU]
      refine Fin.cases hVBV_00 (fun i' ↦ ?_) i
      rw [hVBV_succ]
      exact hU'_diag i'
    have hd_im : ∀ i : Fin (n + 1), 0 ≤ (d i).im := fun i ↦ Fin.cases hz0_im hd'_im i
    have hU_mul := (mem_unitary_iff_conjTranspose_mul U).mp hU_unit
    have hd_eig : ∀ i : Fin (n + 1), ((d i : ℂ) : ℍ[ℝ]) ∈ Matrix.rightEigenvalues A := by
      intro i
      have hi_eig :=
        coeComplex_diag_mem_rightEigenvalues_of_upperTriangular d hd_im hT_tri hT_diag i
      rwa [Matrix.rightEigenvalues_conj_of_mul_eq_one A hU_mul.2 hU_mul.1] at hi_eig
    exact ⟨U, d, hU_unit, hd_im, hd_eig, hT_tri, hT_diag⟩

/-- Corollary (`\cite{Z}`, lines 617–622): a quaternionic matrix $A \in M_n(\mathbb{H})$ is
normal (`IsStarNormal A`) if and only if there exist $U \in \mathrm{U}_n(\mathbb{H})$ and
$d_1, \dots, d_n \in \mathbb{C}$ with $\mathrm{Im}(d_t) \ge 0$ such that
$U A U^* = \mathrm{diag}(d_1, \dots, d_n)$. -/
theorem isStarNormal_iff_exists_unitary_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsStarNormal A ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℂ),
        U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
          (∀ i, 0 ≤ (d i).im) ∧
          U * A * Uᴴ = Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ]) := by
  constructor
  · intro hA_norm
    rw [isStarNormal_quat_iff] at hA_norm
    obtain ⟨U, d, hU, hd_im, _, hT_tri, hT_diag⟩ := exists_unitary_upperTriangular_quat A
    have hU' := (mem_unitary_iff_conjTranspose_mul U).mp hU
    set T : Matrix (Fin n) (Fin n) ℍ[ℝ] := U * A * Uᴴ
    have hT_norm : Tᴴ * T = T * Tᴴ := by
      calc
        (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * Aᴴ * (Uᴴ * U) * A * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U * (Aᴴ * A) * Uᴴ := by rw [hU'.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (A * Aᴴ) * Uᴴ := by rw [hA_norm]
        _ = U * A * (Uᴴ * U) * Aᴴ * Uᴴ := by
          rw [hU'.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * A * Uᴴ) * (U * A * Uᴴ)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hT_off : ∀ (k : ℕ) (hk : k < n) (j : Fin n), j ≠ ⟨k, hk⟩ → T ⟨k, hk⟩ j = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        let i0 : Fin n := ⟨k, hk⟩
        have hcol_zero : ∀ r : Fin n, r ≠ i0 → T r i0 = 0 := by
          intro r hr
          by_cases hlt : i0 < r
          · exact hT_tri r i0 hlt
          · exact ih r.1 (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hr (Fin.ext h))) r.2 i0 hr.symm
        have hdiag_eq := congr_fun₂ hT_norm i0 i0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag_eq
        have hLHS : ∑ r : Fin n, star (T r i0) * T r i0 = star (T i0 i0) * T i0 i0 := by
          rw [Finset.sum_eq_single i0]
          · intro r _ hr
            rw [hcol_zero r hr, star_zero, zero_mul]
          · intro hi0
            exact absurd (Finset.mem_univ i0) hi0
        have hRHS : ∑ r : Fin n, T i0 r * star (T i0 r) =
            star (T i0 i0) * T i0 i0 + ∑ r ∈ Finset.univ.erase i0, T i0 r * star (T i0 r) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), quat_mul_star_self]
        rw [hLHS, hRHS] at hdiag_eq
        have hre : (star (T i0 i0) * T i0 i0).re =
            (star (T i0 i0) * T i0 i0).re +
              (∑ r ∈ Finset.univ.erase i0, T i0 r * star (T i0 r)).re :=
          congrArg QuaternionAlgebra.re hdiag_eq
        rw [quat_sum_re] at hre
        have hre' : Quaternion.normSq (T i0 i0) = ∑ r : Fin n, Quaternion.normSq (T i0 r) := by
          simpa [quat_mul_star_self, Quaternion.star_mul_self] using hre
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ Quaternion.normSq (T i0 r))
          (Finset.mem_univ i0)] at hre'
        have hsum_zero : ∑ r ∈ Finset.univ.erase i0, Quaternion.normSq (T i0 r) = 0 := by linarith
        intro j hj
        have hj_mem : j ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hnorm_zero : Quaternion.normSq (T i0 j) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
            Quaternion.normSq_nonneg).mp hsum_zero j hj_mem
        exact Quaternion.normSq_eq_zero.mp hnorm_zero
    refine ⟨U, d, hU, hd_im, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa using hT_diag i
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact hT_off i.1 i.2 j (Ne.symm hij)
  · rintro ⟨U, _, hU, _, hUAU⟩
    exact isStarNormal_of_unitary_conj_diagonal hU hUAU

/-- Corollary (`\cite{Z}`, line 622): a quaternionic matrix $A \in M_n(\mathbb{H})$ is Hermitian
if and only if there exist $U \in \mathrm{U}_n(\mathbb{H})$ and $d_1, \dots, d_n \in \mathbb{R}$
such that $U A U^* = \mathrm{diag}(d_1, \dots, d_n)$. -/
theorem isHermitian_iff_exists_unitary_diagonal_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    A.IsHermitian ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (d : Fin n → ℝ),
        U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
          U * A * Uᴴ = Matrix.diagonal fun i ↦ (d i : ℍ[ℝ]) := by
  constructor
  · intro hA
    have hA_norm : IsStarNormal A := by
      rw [isStarNormal_quat_iff, hA.eq]
    obtain ⟨U, d, hU, _, hUAU⟩ := (isStarNormal_iff_exists_unitary_diagonal A).mp hA_norm
    refine ⟨U, fun i ↦ (d i).re, hU, ?_⟩
    have hD_herm : (Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ]))ᴴ =
        Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ]) := by
      calc
        (Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ]))ᴴ = (U * A * Uᴴ)ᴴ := by rw [hUAU]
        _ = U * Aᴴ * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = U * A * Uᴴ := by rw [hA.eq]
        _ = Matrix.diagonal fun i ↦ ((d i : ℂ) : ℍ[ℝ]) := hUAU
    rw [hUAU]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hi := congr_fun₂ hD_herm i i
      simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_apply_eq, Pi.star_def] at hi
      have him : (d i).im = 0 := by
        have him' := congrArg QuaternionAlgebra.imI hi
        simp at him'
        linarith
      simp only [Matrix.diagonal_apply_eq]
      ext <;> simp [him]
    · simp [hij]
  · rintro ⟨U, d, hU, hUAU⟩
    rw [mem_unitary_iff_conjTranspose_mul] at hU
    set D : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ (d i : ℍ[ℝ])
    have hD_herm : Dᴴ = D := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hA_eq : A = Uᴴ * D * U := by
      calc
        A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * D * U := by rw [hUAU]
    rw [Matrix.IsHermitian, hA_eq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
      Matrix.mul_assoc]

end SchurAndNormalDiagonalization

/-! ### Section 3 Corollaries (lines 625–647): $\phi$-upper triangularization and $\phi$-conjugate
normal diagonalization -/

section PhiTriangularAndNormal

/-- Corollary (lines 625–627): for any $A \in M_n(\mathbb{H})$ and $\phi \in \mathbb{S}^3$, there
exists a unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ such that $U A U^{*\phi}$ is upper
triangular. -/
theorem exists_unitary_phiUpperTriangular {n : ℕ} {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions)
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    ∃ U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
      ∀ i j : Fin n, j < i → (U * A * phiConjTranspose φ U) i j = 0 := by
  obtain ⟨U, _, hU, _, _, htri, _⟩ :=
    exists_unitary_upperTriangular_quat (rightScalarMul A (star φ))
  refine ⟨U, hU, fun i j hji ↦ ?_⟩
  have hij := htri i j hji
  rw [← mul_phiConjTranspose_eq_rightScalarMul hφ U A, rightScalarMul_apply] at hij
  calc
    (U * A * phiConjTranspose φ U) i j =
        ((U * A * phiConjTranspose φ U) i j * star φ) * φ := by
      rw [mul_assoc ((U * A * phiConjTranspose φ U) i j),
        star_mul_self_of_mem_unitQuaternions hφ, mul_one]
    _ = 0 * φ := by rw [hij]
    _ = 0 := zero_mul φ

/-- Helper: for $\phi \in \mathbb{S}$, $A \in M_n(\mathbb{H})$ is $\phi$-conjugate normal if and
only if $\phi A$ is star-normal. -/
private theorem isPhiConjugateNormal_iff_isStarNormal_leftScalarMul {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsPhiConjugateNormal φ A ↔ IsStarNormal (leftScalarMul φ A) := by
  have hstar : star φ = -φ := star_eq_neg_of_mem_pureUnitQuaternions hφ
  have hmul_left : (leftScalarMul φ A)ᴴ * leftScalarMul φ A = Aᴴ * A := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leftScalarMul_apply, star_mul, hstar]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg_sq : (-φ) * φ = 1 := by
      rw [← hstar]
      exact star_mul_self_of_mem_unitQuaternions hφ.1
    calc
      (star (A k i) * (-φ)) * (φ * A k j) = star (A k i) * ((-φ) * φ) * A k j := by
        simp only [mul_assoc]
      _ = star (A k i) * A k j := by rw [hneg_sq, mul_one]
  have hmul_right : leftScalarMul φ A * (leftScalarMul φ A)ᴴ = phiConj φ (A * Aᴴ) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leftScalarMul_apply, star_mul, hstar,
      phiConj_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (φ * A i k) * (star (A j k) * (-φ)) = (-φ) * (A i k * star (A j k)) * φ := by
      noncomm_ring
    exact hk
  rw [isPhiConjugateNormal_iff, isStarNormal_quat_iff, hmul_left, hmul_right]
  constructor
  · intro h
    have h' := congrArg (phiConj φ) h
    rwa [phiConj_phiConj_of_mem_pure hφ] at h'
  · intro h
    have h' := congrArg (phiConj φ) h
    rwa [phiConj_phiConj_of_mem_pure hφ] at h'

/-- Helper: `leftScalarMul φ` is injective when `φ ∈ unitQuaternions`. -/
private theorem leftScalarMul_injective {m n : Type*} {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuaternions) :
    Function.Injective (leftScalarMul (m := m) (n := n) φ) := by
  intro A B hAB
  refine Matrix.ext fun i j ↦ ?_
  have hij := congr_fun₂ hAB i j
  simp only [leftScalarMul_apply] at hij
  calc
    A i j = (star φ * φ) * A i j := by rw [star_mul_self_of_mem_unitQuaternions hφ, one_mul]
    _ = star φ * (φ * A i j) := by rw [mul_assoc]
    _ = star φ * (φ * B i j) := by rw [hij]
    _ = B i j := by rw [← mul_assoc, star_mul_self_of_mem_unitQuaternions hφ, one_mul]

/-- Helper identity: `U * leftScalarMul φ A * Uᴴ = leftScalarMul φ (phiConj φ U * A * Uᴴ)` for
$\phi \in \mathbb{S}^3$. -/
private theorem mul_leftScalarMul_eq_leftScalarMul_phiConj {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuaternions) (U A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    U * leftScalarMul φ A * Uᴴ = leftScalarMul φ (phiConj φ U * A * Uᴴ) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, leftScalarMul_apply, phiConj_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    U i k * (φ * A k l) * Uᴴ l j = 1 * (U i k * (φ * A k l) * Uᴴ l j) := (one_mul _).symm
    _ = (φ * star φ) * (U i k * (φ * A k l) * Uᴴ l j) := by
      rw [mul_star_self_of_mem_unitQuaternions hφ]
    _ = φ * ((star φ * U i k * φ) * A k l * Uᴴ l j) := by simp only [mul_assoc]

/-- Remark 3.10 (lines 637–647): for $\phi \in \mathbb{S}$, every $\phi$-conjugate
normal quaternionic matrix $A \in M_n(\mathbb{H})$ is unitarily $\phi$-congruent to a diagonal
canonical form $\mathrm{diag}(\lambda_1, \dots, \lambda_n)$ where $\phi \lambda_s \in \mathbb{C}$
has $\mathrm{Im}(\phi \lambda_s) \ge 0$ for each $1 \le s \le n$:
$\overline{U}^{\phi} A U^* = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$. -/
theorem exists_unitary_phiDiagonal_canonical_of_isPhiConjugateNormal {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    (hA : IsPhiConjugateNormal φ A) :
    ∃ (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : Fin n → ℍ[ℝ]),
      U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) ∧
        (∀ s : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ φ * lam s = (z : ℍ[ℝ])) ∧
        phiConj φ U * A * Uᴴ = Matrix.diagonal lam := by
  have hφA : IsStarNormal (leftScalarMul φ A) :=
    (isPhiConjugateNormal_iff_isStarNormal_leftScalarMul hφ A).mp hA
  obtain ⟨U, z, hU, hz_im, hUφA⟩ :=
    (isStarNormal_iff_exists_unitary_diagonal (leftScalarMul φ A)).mp hφA
  let lam : Fin n → ℍ[ℝ] := fun s ↦ star φ * ((z s : ℂ) : ℍ[ℝ])
  have hφ_lam : ∀ s : Fin n, φ * lam s = ((z s : ℂ) : ℍ[ℝ]) := fun s ↦ by
    simp only [lam, ← mul_assoc, mul_star_self_of_mem_unitQuaternions hφ.1, one_mul]
  have hdiag : (Matrix.diagonal fun s ↦ ((z s : ℂ) : ℍ[ℝ])) =
      leftScalarMul φ (Matrix.diagonal lam) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hφ_lam i]
    · simp [hij]
  rw [mul_leftScalarMul_eq_leftScalarMul_phiConj hφ.1 U A, hdiag] at hUφA
  exact ⟨U, lam, hU, fun s ↦ ⟨z s, hz_im s, hφ_lam s⟩,
    leftScalarMul_injective hφ.1 hUφA⟩

/-- Helper for Remark 3.10: if two complex diagonal matrices with upper-half-plane
entries (`0 ≤ (z₁ i).im`, `0 ≤ (z₂ i).im`) are unitarily equivalent over `ℍ[ℝ]`, then their
diagonal entries agree up to a permutation `π : Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_unitaryEquiv_diag_coeComplex {n : ℕ} {z₁ z₂ : Fin n → ℂ}
    (hz₁ : ∀ i, 0 ≤ (z₁ i).im) (hz₂ : ∀ i, 0 ≤ (z₂ i).im)
    (heq : AreUnitaryEquiv
      (Matrix.diagonal fun i ↦ ((z₁ i : ℂ) : ℍ[ℝ]))
      (Matrix.diagonal fun i ↦ ((z₂ i : ℂ) : ℍ[ℝ]))) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, z₂ j = z₁ (π j) := by
  classical
  obtain ⟨W, hW, hWD⟩ := heq
  have hW_mul : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
    simpa [Unitary.mem_iff, Matrix.star_eq_conjTranspose] using hW
  set D₁ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ ((z₁ i : ℂ) : ℍ[ℝ])
  set D₂ : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun i ↦ ((z₂ i : ℂ) : ℍ[ℝ])
  have hWDW : W * D₁ = D₂ * W := by
    calc
      W * D₁ = (W * D₁ * Wᴴ) * W := by simp only [Matrix.mul_assoc, hW_mul.1, Matrix.mul_one]
      _ = D₂ * W := by rw [hWD]
  have hzero : ∀ (j i : Fin n), z₁ i ≠ z₂ j → W j i = 0 := by
    intro j i hne
    by_contra hW0
    have hentry := congr_fun₂ hWDW j i
    simp only [D₁, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hsim : Quaternion.IsQuatSimilar ((z₂ j : ℂ) : ℍ[ℝ]) ((z₁ i : ℂ) : ℍ[ℝ]) := by
      rw [Quaternion.isQuatSimilar_iff]
      refine ⟨W j i, hW0, ?_⟩
      calc
        ((z₁ i : ℂ) : ℍ[ℝ])
            = (W j i)⁻¹ * (W j i * ((z₁ i : ℂ) : ℍ[ℝ])) := by
              rw [← mul_assoc, inv_mul_cancel₀ hW0, one_mul]
        _ = (W j i)⁻¹ * ((z₂ j : ℂ) : ℍ[ℝ]) * W j i := by
              rw [hentry, mul_assoc]
    have h1 := Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar (hz₁ i) hsim.symm
    have h2 := Quaternion.eq_stdUpperHalfRep_of_isQuatSimilar (hz₂ j)
      (Quaternion.IsQuatSimilar.refl _)
    exact hne (h1.trans h2.symm)
  have hcard : ∀ c : ℂ,
      (Finset.univ.filter fun i : Fin n ↦ z₁ i = c).card =
        (Finset.univ.filter fun j : Fin n ↦ z₂ j = c).card := by
    intro c
    let E := Finset.univ.filter fun i : Fin n ↦ z₁ i = c
    let F := Finset.univ.filter fun j : Fin n ↦ z₂ j = c
    have hsum_re : ∀ (s : Finset (Fin n)) (g : Fin n → ℍ[ℝ]),
        (∑ k ∈ s, g k).re = ∑ k ∈ s, (g k).re := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hmul_star_re : ∀ q : ℍ[ℝ], (q * star q).re = Quaternion.normSq q := fun q ↦ by
      simp [Quaternion.normSq_def']
      ring
    have hstar_mul_re : ∀ q : ℍ[ℝ], (star q * q).re = Quaternion.normSq q := fun q ↦ by
      rw [Quaternion.star_mul_self]
      rfl
    have hsumE : (E.card : ℝ) = ∑ i ∈ E, ∑ j ∈ F, Quaternion.normSq (W j i) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have h1 : (Wᴴ * W) i i = 1 := by simp [hW_mul.1]
      have hre : ((Wᴴ * W) i i).re = 1 := by simp [h1]
      rw [Nat.cast_one]
      calc
        (1 : ℝ) = ((Wᴴ * W) i i).re := hre.symm
        _ = ∑ j : Fin n, Quaternion.normSq (W j i) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hsum_re, hstar_mul_re]
        _ = ∑ j ∈ F, Quaternion.normSq (W j i) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjF ↦ ?_
              have hz2j : z₂ j ≠ c := by simpa [F] using hjF
              have hz1i : z₁ i = c := (Finset.mem_filter.mp hi).2
              rw [hzero j i (by rw [hz1i]; exact Ne.symm hz2j), map_zero]
    have hsumF : (F.card : ℝ) = ∑ j ∈ F, ∑ i ∈ E, Quaternion.normSq (W j i) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h1 : (W * Wᴴ) j j = 1 := by simp [hW_mul.2]
      have hre : ((W * Wᴴ) j j).re = 1 := by simp [h1]
      rw [Nat.cast_one]
      calc
        (1 : ℝ) = ((W * Wᴴ) j j).re := hre.symm
        _ = ∑ i : Fin n, Quaternion.normSq (W j i) := by
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hsum_re, hmul_star_re]
        _ = ∑ i ∈ E, Quaternion.normSq (W j i) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiE ↦ ?_
              have hz1i : z₁ i ≠ c := by simpa [E] using hiE
              have hz2j : z₂ j = c := (Finset.mem_filter.mp hj).2
              rw [hzero j i (by rw [hz2j]; exact hz1i), map_zero]
    have hswap :
        ∑ i ∈ E, ∑ j ∈ F, Quaternion.normSq (W j i) =
          ∑ j ∈ F, ∑ i ∈ E, Quaternion.normSq (W j i) := Finset.sum_comm
    exact Nat.cast_injective (hsumE.trans (hswap.trans hsumF.symm))
  have hex_fiber : ∀ c : ℂ,
      Nonempty ((Finset.univ.filter fun j : Fin n ↦ z₂ j = c) ≃
        (Finset.univ.filter fun i : Fin n ↦ z₁ i = c)) := fun c ↦
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact (hcard c).symm)⟩
  let f : ∀ c : ℂ,
      (Finset.univ.filter fun j : Fin n ↦ z₂ j = c) ≃
        (Finset.univ.filter fun i : Fin n ↦ z₁ i = c) := fun c ↦ Classical.choice (hex_fiber c)
  have hfib_left : ∀ (c₁ c₂ : ℂ) (hc : c₁ = c₂)
      (x : Finset.univ.filter fun j : Fin n ↦ z₂ j = c₂),
      ((f c₁).symm ⟨(f c₂ x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp (f c₂ x).2).2).trans hc.symm⟩⟩).1 = x.1 := by
    intro c₁ c₂ hc x
    subst hc
    simp
  have hfib_right : ∀ (c₁ c₂ : ℂ) (hc : c₁ = c₂)
      (y : Finset.univ.filter fun i : Fin n ↦ z₁ i = c₂),
      (f c₁ ⟨((f c₂).symm y).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp ((f c₂).symm y).2).2).trans hc.symm⟩⟩).1 = y.1 := by
    intro c₁ c₂ hc y
    subst hc
    simp
  refine ⟨
    { toFun := fun j ↦ (f (z₂ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).1
      invFun := fun i ↦ ((f (z₁ i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).1
      left_inv := fun j ↦ by
        have hj := (f (z₂ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).2
        exact hfib_left _ _ (Finset.mem_filter.mp hj).2
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      right_inv := fun i ↦ by
        have hi := ((f (z₁ i)).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩).2
        exact hfib_right _ _ (Finset.mem_filter.mp hi).2
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩ },
    fun j ↦ ?_⟩
  have hj := (f (z₂ j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩).2
  exact ((Finset.mem_filter.mp hj).2).symm

/-- Remark 3.10 (uniqueness up to permutation): for $\phi \in \mathbb{S}$, any two
canonical diagonal forms $\mathrm{diag}(\lambda_1, \dots, \lambda_n)$ and
$\mathrm{diag}(\mu_1, \dots, \mu_n)$ of $A \in M_n(\mathbb{H})$ satisfying
$\overline{U_1}^{\phi} A U_1^* = \mathrm{diag}(\lambda)$ and
$\overline{U_2}^{\phi} A U_2^* = \mathrm{diag}(\mu)$ with
$\phi \lambda_s, \phi \mu_s \in \mathbb{C}$ having nonnegative imaginary parts agree up to a
permutation of diagonal entries. -/
theorem phiDiagonal_canonical_unique_perm {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {U₁ U₂ : Matrix (Fin n) (Fin n) ℍ[ℝ]} {lam₁ lam₂ : Fin n → ℍ[ℝ]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))
    (hlam₁ : ∀ s : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ φ * lam₁ s = (z : ℍ[ℝ]))
    (hlam₂ : ∀ s : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ φ * lam₂ s = (z : ℍ[ℝ]))
    (hA₁ : phiConj φ U₁ * A * U₁ᴴ = Matrix.diagonal lam₁)
    (hA₂ : phiConj φ U₂ * A * U₂ᴴ = Matrix.diagonal lam₂) :
    ∃ π : Equiv.Perm (Fin n), ∀ s : Fin n, lam₂ s = lam₁ (π s) := by
  choose z₁ hz₁ hφ₁ using hlam₁
  choose z₂ hz₂ hφ₂ using hlam₂
  have hdiag₁ : leftScalarMul φ (Matrix.diagonal lam₁) =
      Matrix.diagonal fun s ↦ ((z₁ s : ℂ) : ℍ[ℝ]) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hφ₁ i]
    · simp [hij]
  have hdiag₂ : leftScalarMul φ (Matrix.diagonal lam₂) =
      Matrix.diagonal fun s ↦ ((z₂ s : ℂ) : ℍ[ℝ]) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hφ₂ i]
    · simp [hij]
  have heq₁ : AreUnitaryEquiv (leftScalarMul φ A)
      (Matrix.diagonal fun s ↦ ((z₁ s : ℂ) : ℍ[ℝ])) := by
    refine ⟨U₁, hU₁, ?_⟩
    rw [mul_leftScalarMul_eq_leftScalarMul_phiConj hφ.1 U₁ A, hA₁, hdiag₁]
  have heq₂ : AreUnitaryEquiv (leftScalarMul φ A)
      (Matrix.diagonal fun s ↦ ((z₂ s : ℂ) : ℍ[ℝ])) := by
    refine ⟨U₂, hU₂, ?_⟩
    rw [mul_leftScalarMul_eq_leftScalarMul_phiConj hφ.1 U₂ A, hA₂, hdiag₂]
  obtain ⟨π, hπ⟩ := exists_perm_of_unitaryEquiv_diag_coeComplex hz₁ hz₂ (heq₁.symm.trans heq₂)
  refine ⟨π, fun s ↦ ?_⟩
  have hmul : φ * lam₂ s = φ * lam₁ (π s) := by
    rw [hφ₂ s, hφ₁ (π s), hπ s]
  calc
    lam₂ s = (star φ * φ) * lam₂ s := by
      rw [star_mul_self_of_mem_unitQuaternions hφ.1, one_mul]
    _ = star φ * (φ * lam₂ s) := by rw [mul_assoc]
    _ = star φ * (φ * lam₁ (π s)) := by rw [hmul]
    _ = lam₁ (π s) := by
      rw [← mul_assoc, star_mul_self_of_mem_unitQuaternions hφ.1, one_mul]

/-- Remark 3.10 (uniqueness up to permutation via `AreUnitaryPhiCongruent`): for
$\phi \in \mathbb{S}$, any two canonical diagonal forms of $A$ unitarily $\phi$-congruent to $A$
agree up to a permutation of diagonal entries. -/
theorem areUnitaryPhiCongruent_phiDiagonal_canonical_unique_perm {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) {A : Matrix (Fin n) (Fin n) ℍ[ℝ]}
    {lam₁ lam₂ : Fin n → ℍ[ℝ]}
    (hlam₁ : ∀ s : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ φ * lam₁ s = (z : ℍ[ℝ]))
    (hlam₂ : ∀ s : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ φ * lam₂ s = (z : ℍ[ℝ]))
    (hA₁ : AreUnitaryPhiCongruent φ A (Matrix.diagonal lam₁))
    (hA₂ : AreUnitaryPhiCongruent φ A (Matrix.diagonal lam₂)) :
    ∃ π : Equiv.Perm (Fin n), ∀ s : Fin n, lam₂ s = lam₁ (π s) := by
  obtain ⟨V₁, hV₁, hAV₁⟩ := hA₁
  obtain ⟨V₂, hV₂, hAV₂⟩ := hA₂
  have hU₁ : phiConj φ V₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
    phiConj_mem_unitary hφ.1 hV₁
  have hU₂ : phiConj φ V₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
    phiConj_mem_unitary hφ.1 hV₂
  have h1 : phiConj φ (phiConj φ V₁) * A * (phiConj φ V₁)ᴴ = Matrix.diagonal lam₁ := by
    rw [phiConj_phiConj_of_mem_pure hφ, phiConj_conjTranspose]
    exact hAV₁
  have h2 : phiConj φ (phiConj φ V₂) * A * (phiConj φ V₂)ᴴ = Matrix.diagonal lam₂ := by
    rw [phiConj_phiConj_of_mem_pure hφ, phiConj_conjTranspose]
    exact hAV₂
  exact phiDiagonal_canonical_unique_perm hφ hU₁ hU₂ hlam₁ hlam₂ h1 h2

/-- Corollary 3.9 (lines 629–631): for $A \in M_n(\mathbb{H})$ and
$\phi \in \mathbb{S}$, $A$ is $\phi$-conjugate normal (`IsPhiConjugateNormal φ A`) if and only
if $A$ is unitarily $\phi$-congruent (`AreUnitaryPhiCongruent φ A (Matrix.diagonal d)`) to a
diagonal matrix. -/
theorem isPhiConjugateNormal_iff_exists_areUnitaryPhiCongruent_diagonal {n : ℕ} {φ : ℍ[ℝ]}
    (hφ : φ ∈ pureUnitQuaternions) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    IsPhiConjugateNormal φ A ↔
      ∃ d : Fin n → ℍ[ℝ], AreUnitaryPhiCongruent φ A (Matrix.diagonal d) := by
  constructor
  · intro hA
    obtain ⟨U, lam, hU, _, hdiag⟩ :=
      exists_unitary_phiDiagonal_canonical_of_isPhiConjugateNormal hφ hA
    refine ⟨lam, phiConj φ U, phiConj_mem_unitary hφ.1 hU, ?_⟩
    have hU_star : phiConjTranspose φ (phiConj φ U) = Uᴴ := by
      rw [← phiConj_conjTranspose, phiConj_phiConj_of_mem_pure hφ]
    rw [hU_star]
    exact hdiag
  · rintro ⟨d, hcong⟩
    obtain ⟨U, hU, hUAB⟩ :=
      (areUnitaryPhiCongruent_iff_leftScalarMul_of_mem_pure hφ A (Matrix.diagonal d)).mp hcong
    rw [isPhiConjugateNormal_iff_isStarNormal_leftScalarMul hφ]
    have hdiag_eq : leftScalarMul φ (Matrix.diagonal d) =
        Matrix.diagonal fun i ↦ φ * d i := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hdiag_eq] at hUAB
    exact isStarNormal_of_unitary_conj_diagonal hU hUAB

end PhiTriangularAndNormal

end Papers.arxiv_2609_22825
