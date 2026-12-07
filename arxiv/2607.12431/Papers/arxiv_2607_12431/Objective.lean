module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, "Local Maxima of the Entrywise
   $\ell_4$ Norm on the Orthogonal Group", arXiv:2607.12431 (v2),
   https://arxiv.org/abs/2607.12431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.LocalExtr

/-!
# Entrywise $\ell_4^4$ Objective, Skew-Symmetry, and Signed Permutations on $\mathrm{O}(r)$

This module sets up the algebraic and topological foundation for classifying the local maximizers
of the entrywise fourth-power objective $f_r(Q) = \sum_{i,j=1}^r q_{ij}^4$ on the real
orthogonal group $\mathrm{O}(r)$, formalized under standard Lean axioms.

## Main declarations

* `entrywiseSq`, `entrywiseCube`, `l4FourthPower`: entrywise square $Q^{\circ 2}$, entrywise cube
  $Q^{\circ 3}$, and the fourth-power objective $f_r(Q) = \|Q\|_4^4$, together with continuity and
  invariance under transpose and signed permutations.
* `IsSkewSymm`, `stationarityMatrix`, `riemannianHessian`: skew-symmetric matrices
  $\Omega^\top = -\Omega$, the stationarity matrix $A = Q^\top Q^{\circ 3}$, and the Riemannian
  Hessian quadratic form $\mathcal{H}_Q(\Omega)$ on $T_Q\mathrm{O}(r)$.
* `IsSignedPermutation`: signed permutation matrices $Q = \mathrm{diag}(s) P_\sigma$ with
  $s_i \in \{1, -1\}$, closure properties, equivariance of `stationarityMatrix` and
  `riemannianHessian`, and strict negative definiteness of $\mathcal{H}_Q$ on nonzero skew
  directions.
* `l4FourthPower_le_card`, `l4FourthPower_eq_card_iff`, `IsStrictLocalMaxOn`,
  `isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation`: the global upper bound $f_r(Q) \le r$,
  equality characterization at signed permutations, and strict local maximality of every signed
  permutation in $\mathrm{O}(r)$ (including the isolated-point case $r = 1$).

## Source correspondence

* Section 1 and Problem Setup: `entrywiseSq`, `entrywiseCube`, `l4FourthPower`.
* Sections 4–5: `IsSkewSymm`, `stationarityMatrix`, `riemannianHessian`.
* Section 3, Section 6.4, and Section 7(a): `IsSignedPermutation`, `orthogonalGroup_fin_one_eq`,
  `l4FourthPower_le_card`, `l4FourthPower_eq_card_iff`,
  `isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation`.
-/

@[expose] public section

namespace Papers.arxiv_2607_12431

open scoped Topology Matrix

variable {r : ℕ}

/-! ### Entrywise powers and the fourth-power objective -/

/-- Entrywise square $Q^{\circ 2} = (q_{ij}^2)$ of a real square matrix. -/
def entrywiseSq (Q : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (Q i j) ^ 2

/-- Unfolding identity for `entrywiseSq`. -/
theorem entrywiseSq_def (Q : Matrix (Fin r) (Fin r) ℝ) :
    entrywiseSq Q = Matrix.of fun i j ↦ (Q i j) ^ 2 :=
  rfl

/-- Entrywise evaluation of `entrywiseSq`. -/
@[simp, grind =]
theorem entrywiseSq_apply (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    entrywiseSq Q i j = (Q i j) ^ 2 :=
  rfl

/-- Every entry of `entrywiseSq Q` is nonnegative. -/
theorem entrywiseSq_nonneg (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    0 ≤ entrywiseSq Q i j :=
  sq_nonneg (Q i j)

/-- Entrywise squaring commutes with matrix transposition. -/
theorem entrywiseSq_transpose (Q : Matrix (Fin r) (Fin r) ℝ) :
    entrywiseSq Qᵀ = (entrywiseSq Q)ᵀ := by
  ext i j
  simp

/-- The entrywise square of the identity matrix is the identity matrix. -/
theorem entrywiseSq_one : entrywiseSq (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Entrywise cube $Q^{\circ 3} = (q_{ij}^3)$ of a real square matrix. -/
def entrywiseCube (Q : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ (Q i j) ^ 3

/-- Unfolding identity for `entrywiseCube`. -/
theorem entrywiseCube_def (Q : Matrix (Fin r) (Fin r) ℝ) :
    entrywiseCube Q = Matrix.of fun i j ↦ (Q i j) ^ 3 :=
  rfl

/-- Entrywise evaluation of `entrywiseCube`. -/
@[simp, grind =]
theorem entrywiseCube_apply (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    entrywiseCube Q i j = (Q i j) ^ 3 :=
  rfl

/-- Entrywise cubing commutes with matrix transposition. -/
theorem entrywiseCube_transpose (Q : Matrix (Fin r) (Fin r) ℝ) :
    entrywiseCube Qᵀ = (entrywiseCube Q)ᵀ := by
  ext i j
  simp

/-- The entrywise cube of the identity matrix is the identity matrix. -/
theorem entrywiseCube_one : entrywiseCube (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Entrywise fourth-power objective $f_r(Q) = \|Q\|_4^4 = \sum_{i,j} q_{ij}^4$. -/
def l4FourthPower (Q : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4

/-- Unfolding identity for `l4FourthPower`. -/
theorem l4FourthPower_def (Q : Matrix (Fin r) (Fin r) ℝ) :
    l4FourthPower Q = ∑ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4 :=
  rfl

/-- The entrywise fourth-power objective is nonnegative. -/
theorem l4FourthPower_nonneg (Q : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ l4FourthPower Q := by
  rw [l4FourthPower_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Transposition preserves the entrywise fourth-power objective. -/
theorem l4FourthPower_transpose (Q : Matrix (Fin r) (Fin r) ℝ) :
    l4FourthPower Qᵀ = l4FourthPower Q := by
  rw [l4FourthPower_def, l4FourthPower_def]
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The entrywise fourth-power objective at the $r \times r$ identity matrix equals $r$. -/
theorem l4FourthPower_one : l4FourthPower (1 : Matrix (Fin r) (Fin r) ℝ) = r := by
  rw [l4FourthPower_def]
  have hrow : ∀ i : Fin r, ∑ j : Fin r, ((1 : Matrix (Fin r) (Fin r) ℝ) i j) ^ 4 = 1 := by
    intro i
    simp [Matrix.one_apply]
  simp [hrow]

/-- The entrywise fourth-power objective `l4FourthPower` is continuous on real matrices. -/
theorem continuous_l4FourthPower : Continuous (l4FourthPower (r := r)) := by
  change Continuous fun Q : Matrix (Fin r) (Fin r) ℝ ↦ ∑ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ((continuous_id.matrix_elem i j).pow 4)

/-! ### Skew-symmetry, stationarity matrix, and Riemannian Hessian -/

/-- A real square matrix $\Omega$ is skew-symmetric when $\Omega^\top = -\Omega$. -/
def IsSkewSymm (Ω : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Ωᵀ = -Ω

/-- Unfolding equivalence for `IsSkewSymm`. -/
theorem isSkewSymm_def (Ω : Matrix (Fin r) (Fin r) ℝ) : IsSkewSymm Ω ↔ Ωᵀ = -Ω :=
  Iff.rfl

/-- Characterization of skew-symmetry via transpose negation. -/
@[simp, grind =]
theorem isSkewSymm_iff (Ω : Matrix (Fin r) (Fin r) ℝ) : IsSkewSymm Ω ↔ Ωᵀ = -Ω :=
  Iff.rfl

/-- Transpose equality for a skew-symmetric matrix. -/
theorem IsSkewSymm.eq {Ω : Matrix (Fin r) (Fin r) ℝ} (h : IsSkewSymm Ω) : Ωᵀ = -Ω :=
  h

/-- Entrywise characterization of skew-symmetry. -/
theorem IsSkewSymm.ext_iff {Ω : Matrix (Fin r) (Fin r) ℝ} :
    IsSkewSymm Ω ↔ ∀ i j : Fin r, Ω j i = -Ω i j := by
  rw [isSkewSymm_iff, ← Matrix.ext_iff]
  simp [Matrix.transpose_apply]

/-- Entrywise transposition formula for a skew-symmetric matrix. -/
theorem IsSkewSymm.apply {Ω : Matrix (Fin r) (Fin r) ℝ} (h : IsSkewSymm Ω) (i j : Fin r) :
    Ω j i = -Ω i j :=
  IsSkewSymm.ext_iff.mp h i j

/-- Every diagonal entry of a skew-symmetric matrix vanishes. -/
theorem IsSkewSymm.diag_eq_zero {Ω : Matrix (Fin r) (Fin r) ℝ} (h : IsSkewSymm Ω) (i : Fin r) :
    Ω i i = 0 := by
  have hi := h.apply i i
  linarith

/-- The zero matrix is skew-symmetric. -/
theorem IsSkewSymm.zero : IsSkewSymm (0 : Matrix (Fin r) (Fin r) ℝ) := by
  simp

/-- The negation of a skew-symmetric matrix is skew-symmetric. -/
theorem IsSkewSymm.neg {Ω : Matrix (Fin r) (Fin r) ℝ} (h : IsSkewSymm Ω) :
    IsSkewSymm (-Ω) := by
  simp [h.eq]

/-- The sum of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymm.add {Ω₁ Ω₂ : Matrix (Fin r) (Fin r) ℝ} (h₁ : IsSkewSymm Ω₁)
    (h₂ : IsSkewSymm Ω₂) : IsSkewSymm (Ω₁ + Ω₂) := by
  simp [h₁.eq, h₂.eq, add_comm]

/-- A scalar multiple of a skew-symmetric matrix is skew-symmetric. -/
theorem IsSkewSymm.smul {Ω : Matrix (Fin r) (Fin r) ℝ} (c : ℝ) (h : IsSkewSymm Ω) :
    IsSkewSymm (c • Ω) := by
  simp [h.eq]

/-- Transpose conjugation $S \Omega S^\top$ preserves skew-symmetry. -/
theorem IsSkewSymm.mul_conj_transpose {S Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω) :
    IsSkewSymm (S * Ω * Sᵀ) := by
  rw [isSkewSymm_iff, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hΩ.eq, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Orthogonal conjugation preserves nonvanishing of a matrix. -/
theorem IsSkewSymm.mul_conj_transpose_ne_zero {S Ω : Matrix (Fin r) (Fin r) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hΩ_ne : Ω ≠ 0) : S * Ω * Sᵀ ≠ 0 := by
  intro h0
  have hStS : Sᵀ * S = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hS
  have hΩ0 : Ω = 0 := by
    calc
      Ω = 1 * Ω * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Sᵀ * S) * Ω * (Sᵀ * S) := by rw [hStS]
      _ = Sᵀ * (S * Ω * Sᵀ) * S := by simp only [Matrix.mul_assoc]
      _ = Sᵀ * 0 * S := by rw [h0]
      _ = 0 := by simp
  exact hΩ_ne hΩ0

/-- Stationarity matrix $A(Q) = Q^\top Q^{\circ 3}$ for the $\ell_4^4$ objective on
$\mathrm{O}(r)$. -/
def stationarityMatrix (Q : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Qᵀ * entrywiseCube Q

/-- Unfolding identity for `stationarityMatrix`. -/
theorem stationarityMatrix_def (Q : Matrix (Fin r) (Fin r) ℝ) :
    stationarityMatrix Q = Qᵀ * entrywiseCube Q :=
  rfl

/-- The stationarity matrix at the identity matrix is the identity matrix. -/
theorem stationarityMatrix_one :
    stationarityMatrix (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  rw [stationarityMatrix_def, entrywiseCube_one, Matrix.transpose_one, Matrix.one_mul]

/-- The Riemannian Hessian quadratic form $\mathcal{H}_Q(\Omega) = 3 \sum_{k,l} q_{kl}^2
(Q\Omega)_{kl}^2 - \mathrm{tr}(A(Q)\Omega^\top \Omega)$ (which equals $\frac{1}{4}
\left.\frac{d^2}{dt^2} f_r(Q e^{t\Omega})\right|_{t=0}$ at stationary points). -/
def riemannianHessian (Q Ω : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  3 * (∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2) -
    (stationarityMatrix Q * Ωᵀ * Ω).trace

/-- Unfolding identity for `riemannianHessian`. -/
theorem riemannianHessian_def (Q Ω : Matrix (Fin r) (Fin r) ℝ) :
    riemannianHessian Q Ω =
      3 * (∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2) -
        (stationarityMatrix Q * Ωᵀ * Ω).trace :=
  rfl

/-- At the identity matrix, the Riemannian Hessian on a skew-symmetric matrix $\Omega$ equals
$-\|\Omega\|_F^2 = -\sum_{k,l} \Omega_{kl}^2$. -/
theorem riemannianHessian_one_eq_neg_sum_sq {Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω) :
    riemannianHessian 1 Ω = -∑ k : Fin r, ∑ l : Fin r, (Ω k l) ^ 2 := by
  rw [riemannianHessian_def, stationarityMatrix_one, Matrix.one_mul, Matrix.one_mul]
  have hfirst :
      ∑ k : Fin r, ∑ l : Fin r, ((1 : Matrix (Fin r) (Fin r) ℝ) k l) ^ 2 * Ω k l ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hkl : k = l
    · subst hkl
      simp [hΩ.diag_eq_zero k]
    · simp [hkl]
  have htrace : (Ωᵀ * Ω).trace = ∑ k : Fin r, ∑ l : Fin r, (Ω k l) ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  rw [hfirst, htrace, mul_zero, zero_sub]

/-- At the identity matrix, the Riemannian Hessian is strictly negative on every nonzero
skew-symmetric direction. -/
theorem riemannianHessian_one_lt_zero {Ω : Matrix (Fin r) (Fin r) ℝ} (hΩ : IsSkewSymm Ω)
    (hΩ0 : Ω ≠ 0) : riemannianHessian 1 Ω < 0 := by
  rw [riemannianHessian_one_eq_neg_sum_sq hΩ, neg_lt_zero]
  have hne : ∃ k l : Fin r, Ω k l ≠ 0 := by
    by_contra! hall
    exact hΩ0 (Matrix.ext fun k l ↦ hall k l)
  rcases hne with ⟨k, l, hkl⟩
  have hpos : 0 < (Ω k l) ^ 2 := sq_pos_of_ne_zero hkl
  have hrow : (Ω k l) ^ 2 ≤ ∑ b : Fin r, (Ω k b) ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (Ω k b)) (Finset.mem_univ l)
  have htot : ∑ b : Fin r, (Ω k b) ^ 2 ≤ ∑ a : Fin r, ∑ b : Fin r, (Ω a b) ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (Ω a b))
      (Finset.mem_univ k)
  exact lt_of_lt_of_le hpos (hrow.trans htot)

/-! ### Orthogonal row/column norm identities -/

private theorem row_sum_sq_eq_one {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (i : Fin r) :
    ∑ j : Fin r, (Q i j) ^ 2 = 1 := by
  have hmul : (Q * Qᵀ) i i = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ, Matrix.one_apply_eq]
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul

/-! ### Signed permutation matrices -/

/-- A real square matrix $Q$ is a signed permutation matrix when $Q = \mathrm{diag}(s) P_\sigma$
for some sign vector $s_i \in \{1, -1\}$ and permutation $\sigma \in S_r$. -/
def IsSignedPermutation (Q : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∃ (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r)),
    (∀ i, s i = 1 ∨ s i = -1) ∧ Q = Matrix.diagonal s * σ.permMatrix ℝ

/-- Unfolding equivalence for `IsSignedPermutation`. -/
theorem isSignedPermutation_def (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsSignedPermutation Q ↔
      ∃ (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r)),
        (∀ i, s i = 1 ∨ s i = -1) ∧ Q = Matrix.diagonal s * σ.permMatrix ℝ :=
  Iff.rfl

/-- Characterization of signed permutation matrices. -/
theorem isSignedPermutation_iff (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsSignedPermutation Q ↔
      ∃ (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r)),
        (∀ i, s i = 1 ∨ s i = -1) ∧ Q = Matrix.diagonal s * σ.permMatrix ℝ :=
  Iff.rfl

private theorem permMatrix_apply (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]

private theorem permMatrix_mul_left_apply (σ : Equiv.Perm (Fin r)) (M : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin r) : (σ.permMatrix ℝ * M) i j = M (σ i) j := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

private theorem mul_permMatrix_apply (M : Matrix (Fin r) (Fin r) ℝ) (σ : Equiv.Perm (Fin r))
    (i j : Fin r) : (M * σ.permMatrix ℝ) i j = M i (σ.symm j) := by
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq]

private theorem diagonal_mul_permMatrix_apply (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r))
    (i j : Fin r) : (Matrix.diagonal s * σ.permMatrix ℝ) i j = if σ i = j then s i else 0 := by
  rw [Matrix.diagonal_mul, permMatrix_apply]
  split_ifs <;> simp

private theorem permMatrix_mul_diagonal (σ : Equiv.Perm (Fin r)) (s : Fin r → ℝ) :
    σ.permMatrix ℝ * Matrix.diagonal s = Matrix.diagonal (s ∘ σ) * σ.permMatrix ℝ := by
  ext i j
  rw [permMatrix_mul_left_apply, diagonal_mul_permMatrix_apply, Matrix.diagonal_apply,
    Function.comp_apply]

private theorem sign_sq_eq_one {a : ℝ} (ha : a = 1 ∨ a = -1) : a ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

private theorem sign_cube_eq_self {a : ℝ} (ha : a = 1 ∨ a = -1) : a ^ 3 = a := by
  rcases ha with rfl | rfl <;> norm_num

private theorem sign_pow_four_eq_one {a : ℝ} (ha : a = 1 ∨ a = -1) : a ^ 4 = 1 := by
  rcases ha with rfl | rfl <;> norm_num

/-- The identity matrix is a signed permutation matrix. -/
theorem isSignedPermutation_one : IsSignedPermutation (1 : Matrix (Fin r) (Fin r) ℝ) :=
  ⟨fun _ ↦ 1, 1, fun _ ↦ Or.inl rfl, by simp⟩

/-- The transpose of a signed permutation matrix is a signed permutation matrix. -/
theorem isSignedPermutation_transpose {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : IsSignedPermutation Q) : IsSignedPermutation Qᵀ := by
  rcases hQ with ⟨s, σ, hs, rfl⟩
  refine ⟨s ∘ (σ⁻¹ : Equiv.Perm (Fin r)), σ⁻¹, fun i ↦ hs (σ⁻¹ i), ?_⟩
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_permMatrix,
    permMatrix_mul_diagonal]

/-- The product of two signed permutation matrices is a signed permutation matrix. -/
theorem isSignedPermutation_mul {P Q : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsSignedPermutation P) (hQ : IsSignedPermutation Q) :
    IsSignedPermutation (P * Q) := by
  rcases hP with ⟨s, σ, hs, rfl⟩
  rcases hQ with ⟨t, τ, ht, rfl⟩
  refine ⟨fun i ↦ s i * t (σ i), τ * σ, fun i ↦ ?_, ?_⟩
  · rcases hs i with hi | hi <;> rcases ht (σ i) with hti | hti <;> simp [hi, hti]
  · calc
      Matrix.diagonal s * σ.permMatrix ℝ * (Matrix.diagonal t * τ.permMatrix ℝ) =
          Matrix.diagonal s * (σ.permMatrix ℝ * Matrix.diagonal t) * τ.permMatrix ℝ := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal s * (Matrix.diagonal (t ∘ σ) * σ.permMatrix ℝ) * τ.permMatrix ℝ := by
        rw [permMatrix_mul_diagonal]
      _ = (Matrix.diagonal s * Matrix.diagonal (t ∘ σ)) * (σ.permMatrix ℝ * τ.permMatrix ℝ) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ s i * t (σ i)) * (τ * σ).permMatrix ℝ := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.permMatrix_mul]
        rfl

/-- Every signed permutation matrix belongs to the real orthogonal group. -/
theorem isSignedPermutation_mem_orthogonalGroup {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : IsSignedPermutation Q) : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rcases hQ with ⟨s, σ, hs, rfl⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  have hss : (fun i ↦ s i * s i) = fun _ ↦ 1 := by
    ext i
    simpa [sq] using sign_sq_eq_one (hs i)
  calc
    Matrix.diagonal s * σ.permMatrix ℝ * (Matrix.diagonal s * σ.permMatrix ℝ)ᵀ =
        Matrix.diagonal s * (σ.permMatrix ℝ * σ⁻¹.permMatrix ℝ) * Matrix.diagonal s := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_permMatrix]
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal s * (1 : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal s := by
      rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = 1 := by rw [hss, Matrix.diagonal_one]

/-- A matrix is a signed permutation matrix iff it factors as $P_\sigma \mathrm{diag}(s)$ with
$s_j \in \{1, -1\}$. -/
theorem isSignedPermutation_iff_permMatrix_mul_diagonal (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsSignedPermutation Q ↔
      ∃ (σ : Equiv.Perm (Fin r)) (s : Fin r → ℝ),
        (∀ j, s j = 1 ∨ s j = -1) ∧ Q = σ.permMatrix ℝ * Matrix.diagonal s := by
  constructor
  · rintro ⟨s, σ, hs, rfl⟩
    refine ⟨σ, s ∘ σ.symm, fun j ↦ hs (σ.symm j), ?_⟩
    have hcomp : (s ∘ σ.symm) ∘ σ = s := funext fun i ↦ by simp
    rw [permMatrix_mul_diagonal, hcomp]
  · rintro ⟨σ, s, hs, rfl⟩
    refine ⟨s ∘ σ, σ, fun i ↦ hs (σ i), ?_⟩
    rw [permMatrix_mul_diagonal]

/-- An orthogonal matrix is a signed permutation iff every row contains a $\pm 1$ entry. -/
theorem isSignedPermutation_iff_forall_exists_sq_eq_one {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    IsSignedPermutation Q ↔ ∀ i : Fin r, ∃ j : Fin r, (Q i j) ^ 2 = 1 := by
  classical
  constructor
  · rintro ⟨s, σ, hs, rfl⟩ i
    refine ⟨σ i, ?_⟩
    simp [sign_sq_eq_one (hs i)]
  · intro hex
    choose f hf using hex
    have hzero : ∀ i j : Fin r, j ≠ f i → Q i j = 0 := by
      intro i j hij
      have hrow := row_sum_sq_eq_one hQ i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i)), hf i] at hrow
      have hrem : ∑ k ∈ Finset.univ.erase (f i), (Q i k) ^ 2 = 0 := by linarith
      have hjmem : j ∈ Finset.univ.erase (f i) :=
        Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
      have hjsq : (Q i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (Q i k))).mp hrem j hjmem
      exact sq_eq_zero_iff.mp hjsq
    have hinj : Function.Injective f := by
      intro i₁ i₂ hfeq
      by_contra hne
      have hdot : (Q * Qᵀ) i₁ i₂ = 0 := by
        rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ, Matrix.one_apply_ne hne]
      have hsum : ∑ j : Fin r, Q i₁ j * Q i₂ j = 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hdot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i₁))] at hsum
      have hrest : ∑ j ∈ Finset.univ.erase (f i₁), Q i₁ j * Q i₂ j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hzero i₁ j (Finset.mem_erase.mp hj).1, zero_mul]
      rw [hrest, add_zero, hfeq] at hsum
      have hsqprod : (Q i₁ (f i₂)) ^ 2 * (Q i₂ (f i₂)) ^ 2 = 0 := by
        have h0 := congrArg (fun x : ℝ ↦ x ^ 2) hsum
        simpa [mul_pow] using h0
      rw [← hfeq, hf i₁, hfeq, hf i₂] at hsqprod
      norm_num at hsqprod
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f hbij
    let s : Fin r → ℝ := fun i ↦ Q i (σ i)
    refine ⟨s, σ, fun i ↦ sq_eq_one_iff.mp (hf i), ?_⟩
    ext i j
    rw [diagonal_mul_permMatrix_apply]
    by_cases hσ : σ i = j
    · subst hσ
      simp [s]
    · simp [hσ, hzero i j (Ne.symm hσ)]

/-- An orthogonal matrix is a signed permutation iff every squared entry lies in $\{0, 1\}$. -/
theorem isSignedPermutation_iff_sq_eq_zero_or_one {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    IsSignedPermutation Q ↔ ∀ i j : Fin r, (Q i j) ^ 2 = 0 ∨ (Q i j) ^ 2 = 1 := by
  constructor
  · rintro ⟨s, σ, hs, rfl⟩ i j
    rw [diagonal_mul_permMatrix_apply]
    split_ifs
    · exact Or.inr (sign_sq_eq_one (hs i))
    · simp
  · intro h01
    rw [isSignedPermutation_iff_forall_exists_sq_eq_one hQ]
    intro i
    by_contra! hno
    have hrow : ∑ j : Fin r, (Q i j) ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rcases h01 i j with h0 | h1
      · exact h0
      · exact False.elim (hno j h1)
    have h1 := row_sum_sq_eq_one hQ i
    linarith

/-- Every $1 \times 1$ orthogonal matrix is a signed permutation matrix. -/
theorem isSignedPermutation_of_mem_orthogonalGroup_fin_one
    {Q : Matrix (Fin 1) (Fin 1) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 1) ℝ) :
    IsSignedPermutation Q := by
  rw [isSignedPermutation_iff_forall_exists_sq_eq_one hQ]
  intro i
  refine ⟨0, ?_⟩
  have hrow := row_sum_sq_eq_one hQ i
  simpa [Fin.sum_univ_one] using hrow

/-- Membership characterization of $\mathrm{O}(1)$ as $\{1, -1\}$. -/
theorem mem_orthogonalGroup_fin_one_iff {Q : Matrix (Fin 1) (Fin 1) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin 1) ℝ ↔ Q = 1 ∨ Q = -1 := by
  constructor
  · intro hQ
    have h00 : (Q 0 0) ^ 2 = 1 := by
      have hrow := row_sum_sq_eq_one hQ 0
      simpa [Fin.sum_univ_one] using hrow
    rcases sq_eq_one_iff.mp h00 with h1 | h1
    · left
      ext i j
      fin_cases i
      fin_cases j
      simpa using h1
    · right
      ext i j
      fin_cases i
      fin_cases j
      simpa using h1
  · rintro (rfl | rfl) <;> simp [Matrix.mem_orthogonalGroup_iff]

/-- The $1 \times 1$ real orthogonal group equals $\{1, -1\}$. -/
theorem orthogonalGroup_fin_one_eq :
    (Matrix.orthogonalGroup (Fin 1) ℝ : Set (Matrix (Fin 1) (Fin 1) ℝ)) = {1, -1} := by
  ext Q
  simpa [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using
    (mem_orthogonalGroup_fin_one_iff (Q := Q))

/-- Left multiplication by a signed permutation preserves `l4FourthPower`. -/
theorem l4FourthPower_signedPerm_mul {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsSignedPermutation P) (Q : Matrix (Fin r) (Fin r) ℝ) :
    l4FourthPower (P * Q) = l4FourthPower Q := by
  rcases hP with ⟨s, σ, hs, rfl⟩
  rw [l4FourthPower_def, l4FourthPower_def]
  have hmul : ∀ i j : Fin r,
      ((Matrix.diagonal s * σ.permMatrix ℝ * Q) i j) ^ 4 = (Q (σ i) j) ^ 4 := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, permMatrix_mul_left_apply, mul_pow,
      sign_pow_four_eq_one (hs i), one_mul]
  simp_rw [hmul]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Right multiplication by a signed permutation preserves `l4FourthPower`. -/
theorem l4FourthPower_mul_signedPerm (Q : Matrix (Fin r) (Fin r) ℝ)
    {P : Matrix (Fin r) (Fin r) ℝ} (hP : IsSignedPermutation P) :
    l4FourthPower (Q * P) = l4FourthPower Q := by
  rw [← l4FourthPower_transpose (Q * P), Matrix.transpose_mul,
    l4FourthPower_signedPerm_mul (isSignedPermutation_transpose hP), l4FourthPower_transpose]

/-- The objective `l4FourthPower` equals $r$ at every signed permutation matrix. -/
theorem l4FourthPower_of_isSignedPermutation {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : IsSignedPermutation Q) : l4FourthPower Q = r := by
  rw [← mul_one Q, l4FourthPower_signedPerm_mul hQ 1, l4FourthPower_one]

private theorem entrywiseCube_signedPerm_mul {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsSignedPermutation P) (Q : Matrix (Fin r) (Fin r) ℝ) :
    entrywiseCube (P * Q) = P * entrywiseCube Q := by
  rcases hP with ⟨s, σ, hs, rfl⟩
  ext i j
  rw [entrywiseCube_apply, Matrix.mul_assoc, Matrix.diagonal_mul, permMatrix_mul_left_apply,
    mul_pow, sign_cube_eq_self (hs i), Matrix.mul_assoc, Matrix.diagonal_mul,
    permMatrix_mul_left_apply, entrywiseCube_apply]

private theorem entrywiseCube_mul_signedPerm (Q : Matrix (Fin r) (Fin r) ℝ)
    {P : Matrix (Fin r) (Fin r) ℝ} (hP : IsSignedPermutation P) :
    entrywiseCube (Q * P) = entrywiseCube Q * P := by
  calc
    entrywiseCube (Q * P) = (entrywiseCube (Q * P))ᵀᵀ := (Matrix.transpose_transpose _).symm
    _ = (entrywiseCube (Pᵀ * Qᵀ))ᵀ := by rw [← entrywiseCube_transpose, Matrix.transpose_mul]
    _ = (Pᵀ * entrywiseCube Qᵀ)ᵀ := by
      rw [entrywiseCube_signedPerm_mul (isSignedPermutation_transpose hP)]
    _ = entrywiseCube Q * P := by
      rw [Matrix.transpose_mul, entrywiseCube_transpose, Matrix.transpose_transpose,
        Matrix.transpose_transpose]

/-- Right multiplication by a signed permutation conjugates the stationarity matrix. -/
theorem stationarityMatrix_mul_signedPerm (Q : Matrix (Fin r) (Fin r) ℝ)
    {P : Matrix (Fin r) (Fin r) ℝ} (hP : IsSignedPermutation P) :
    stationarityMatrix (Q * P) = Pᵀ * stationarityMatrix Q * P := by
  rw [stationarityMatrix_def, stationarityMatrix_def, Matrix.transpose_mul,
    entrywiseCube_mul_signedPerm Q hP]
  simp only [Matrix.mul_assoc]

/-- Left multiplication by a signed permutation leaves the stationarity matrix invariant. -/
theorem stationarityMatrix_signedPerm_mul {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsSignedPermutation P) (Q : Matrix (Fin r) (Fin r) ℝ) :
    stationarityMatrix (P * Q) = stationarityMatrix Q := by
  rw [stationarityMatrix_def, stationarityMatrix_def, Matrix.transpose_mul,
    entrywiseCube_signedPerm_mul hP Q]
  have hPtP : Pᵀ * P = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp (isSignedPermutation_mem_orthogonalGroup hP)
  calc
    Qᵀ * Pᵀ * (P * entrywiseCube Q) = Qᵀ * (Pᵀ * P) * entrywiseCube Q := by
      simp only [Matrix.mul_assoc]
    _ = Qᵀ * entrywiseCube Q := by rw [hPtP, Matrix.mul_one]

/-- Left multiplication by a signed permutation leaves the Riemannian Hessian invariant. -/
theorem riemannianHessian_signedPerm_mul {P : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsSignedPermutation P) (Q Ω : Matrix (Fin r) (Fin r) ℝ) :
    riemannianHessian (P * Q) Ω = riemannianHessian Q Ω := by
  rcases hP with ⟨s, σ, hs, rfl⟩
  have hP' : IsSignedPermutation (Matrix.diagonal s * σ.permMatrix ℝ) := ⟨s, σ, hs, rfl⟩
  rw [riemannianHessian_def, riemannianHessian_def, stationarityMatrix_signedPerm_mul hP' Q]
  have hsum :
      ∑ k : Fin r, ∑ l : Fin r,
          ((Matrix.diagonal s * σ.permMatrix ℝ * Q) k l) ^ 2 *
            ((Matrix.diagonal s * σ.permMatrix ℝ * Q) * Ω) k l ^ 2 =
        ∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * Ω) k l ^ 2 := by
    have hterm : ∀ k l : Fin r,
        ((Matrix.diagonal s * σ.permMatrix ℝ * Q) k l) ^ 2 *
          ((Matrix.diagonal s * σ.permMatrix ℝ * Q) * Ω) k l ^ 2 =
        (Q (σ k) l) ^ 2 * (Q * Ω) (σ k) l ^ 2 := by
      intro k l
      rw [Matrix.mul_assoc (Matrix.diagonal s), Matrix.mul_assoc (Matrix.diagonal s),
        Matrix.mul_assoc (σ.permMatrix ℝ) Q Ω, Matrix.diagonal_mul, permMatrix_mul_left_apply,
        Matrix.diagonal_mul, permMatrix_mul_left_apply, mul_pow, mul_pow,
        sign_sq_eq_one (hs k), one_mul, one_mul]
    simp_rw [hterm]
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  rw [hsum]

/-- Right multiplication by a signed permutation transforms the Riemannian Hessian by orthogonal
conjugation of the tangent direction. -/
theorem riemannianHessian_mul_signedPerm (Q : Matrix (Fin r) (Fin r) ℝ)
    {P : Matrix (Fin r) (Fin r) ℝ} (hP : IsSignedPermutation P)
    (Ω : Matrix (Fin r) (Fin r) ℝ) :
    riemannianHessian (Q * P) Ω = riemannianHessian Q (P * Ω * Pᵀ) := by
  have hPorth : P ∈ Matrix.orthogonalGroup (Fin r) ℝ := isSignedPermutation_mem_orthogonalGroup hP
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hPorth
  rw [riemannianHessian_def, riemannianHessian_def, stationarityMatrix_mul_signedPerm Q hP]
  have hΩconj : Q * P * Ω = Q * (P * Ω * Pᵀ) * P := by
    calc
      Q * P * Ω = Q * (P * Ω) * 1 := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = Q * (P * Ω) * (Pᵀ * P) := by rw [hPtP]
      _ = Q * (P * Ω * Pᵀ) * P := by simp only [Matrix.mul_assoc]
  have hsum :
      ∑ k : Fin r, ∑ l : Fin r, ((Q * P) k l) ^ 2 * ((Q * P) * Ω) k l ^ 2 =
        ∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * (P * Ω * Pᵀ)) k l ^ 2 := by
    rcases (isSignedPermutation_iff_permMatrix_mul_diagonal P).mp hP with ⟨σ, s, hs, rfl⟩
    rw [hΩconj]
    have hterm : ∀ k l : Fin r,
        ((Q * (σ.permMatrix ℝ * Matrix.diagonal s)) k l) ^ 2 *
            ((Q * (σ.permMatrix ℝ * Matrix.diagonal s * Ω *
              (σ.permMatrix ℝ * Matrix.diagonal s)ᵀ) *
              (σ.permMatrix ℝ * Matrix.diagonal s)) k l) ^ 2 =
          (Q k (σ.symm l)) ^ 2 *
            (Q * (σ.permMatrix ℝ * Matrix.diagonal s * Ω *
              (σ.permMatrix ℝ * Matrix.diagonal s)ᵀ)) k (σ.symm l) ^ 2 := by
      intro k l
      rw [← Matrix.mul_assoc Q, Matrix.mul_diagonal, mul_permMatrix_apply,
        ← Matrix.mul_assoc (Q * _), Matrix.mul_diagonal, mul_permMatrix_apply,
        mul_pow, mul_pow, sign_sq_eq_one (hs l), mul_one, mul_one]
    simp_rw [hterm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
  have htrace :
      (Pᵀ * stationarityMatrix Q * P * Ωᵀ * Ω).trace =
        (stationarityMatrix Q * (P * Ω * Pᵀ)ᵀ * (P * Ω * Pᵀ)).trace := by
    have hconj : (P * Ω * Pᵀ)ᵀ * (P * Ω * Pᵀ) = P * Ωᵀ * Ω * Pᵀ := by
      calc
        (P * Ω * Pᵀ)ᵀ * (P * Ω * Pᵀ) =
            (P * Ωᵀ * Pᵀ) * (P * Ω * Pᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = P * Ωᵀ * (Pᵀ * P) * Ω * Pᵀ := by simp only [Matrix.mul_assoc]
        _ = P * Ωᵀ * Ω * Pᵀ := by rw [hPtP, Matrix.mul_one]
    calc
      (Pᵀ * stationarityMatrix Q * P * Ωᵀ * Ω).trace =
          (Pᵀ * (stationarityMatrix Q * P * Ωᵀ * Ω)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((stationarityMatrix Q * P * Ωᵀ * Ω) * Pᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (stationarityMatrix Q * (P * Ωᵀ * Ω * Pᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (stationarityMatrix Q * ((P * Ω * Pᵀ)ᵀ * (P * Ω * Pᵀ))).trace := by rw [hconj]
      _ = (stationarityMatrix Q * (P * Ω * Pᵀ)ᵀ * (P * Ω * Pᵀ)).trace := by
        simp only [Matrix.mul_assoc]
  rw [hsum, htrace]

/-- At every signed permutation matrix, the Riemannian Hessian is strictly negative on every
nonzero skew-symmetric direction. -/
theorem riemannianHessian_lt_zero_of_isSignedPermutation {Q Ω : Matrix (Fin r) (Fin r) ℝ}
    (hQ : IsSignedPermutation Q) (hΩ : IsSkewSymm Ω) (hΩ0 : Ω ≠ 0) :
    riemannianHessian Q Ω < 0 := by
  rw [← mul_one Q, riemannianHessian_signedPerm_mul hQ 1 Ω]
  exact riemannianHessian_one_lt_zero hΩ hΩ0

/-! ### Global optimality and strict local maximality -/

private theorem entry_pow_four_le_sq {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (i j : Fin r) : (Q i j) ^ 4 ≤ (Q i j) ^ 2 := by
  have hsq_le : (Q i j) ^ 2 ≤ 1 := by
    calc
      (Q i j) ^ 2 ≤ ∑ k : Fin r, (Q i k) ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (Q i k)) (Finset.mem_univ j)
      _ = 1 := row_sum_sq_eq_one hQ i
  calc
    (Q i j) ^ 4 = (Q i j) ^ 2 * (Q i j) ^ 2 := by ring
    _ ≤ 1 * (Q i j) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (Q i j))
    _ = (Q i j) ^ 2 := one_mul _

/-- Global upper bound: for every orthogonal matrix $Q \in \mathrm{O}(r)$, $f_r(Q) \le r$. -/
theorem l4FourthPower_le_card {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : l4FourthPower Q ≤ r := by
  rw [l4FourthPower_def]
  have hrow : ∀ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4 ≤ 1 := fun i ↦
    (Finset.sum_le_sum fun j _ ↦ entry_pow_four_le_sq hQ i j).trans_eq (row_sum_sq_eq_one hQ i)
  calc
    ∑ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4 ≤ ∑ _ : Fin r, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hrow i
    _ = r := by simp

/-- Global equality characterization: an orthogonal matrix $Q \in \mathrm{O}(r)$ satisfies
$f_r(Q) = r$ if and only if $Q$ is a signed permutation matrix. -/
theorem l4FourthPower_eq_card_iff {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    l4FourthPower Q = r ↔ IsSignedPermutation Q := by
  constructor
  · intro heq
    have hrow_le : ∀ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4 ≤ 1 := fun i ↦
      (Finset.sum_le_sum fun j _ ↦ entry_pow_four_le_sq hQ i j).trans_eq (row_sum_sq_eq_one hQ i)
    have hsum_eq : ∑ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4 = ∑ _ : Fin r, (1 : ℝ) := by
      simpa [l4FourthPower_def] using heq
    have hrow_eq : ∀ i : Fin r, ∑ j : Fin r, (Q i j) ^ 4 = 1 := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ hrow_le k)).mp hsum_eq i (Finset.mem_univ i)
    have h01 : ∀ i j : Fin r, (Q i j) ^ 2 = 0 ∨ (Q i j) ^ 2 = 1 := by
      intro i j
      have hrow' : ∑ k : Fin r, (Q i k) ^ 4 = ∑ k : Fin r, (Q i k) ^ 2 := by
        rw [hrow_eq i, row_sum_sq_eq_one hQ i]
      have hpow4 : (Q i j) ^ 4 = (Q i j) ^ 2 :=
        (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ entry_pow_four_le_sq hQ i k)).mp hrow' j
          (Finset.mem_univ j)
      have hfac : (Q i j) ^ 2 * ((Q i j) ^ 2 - 1) = 0 := by
        calc
          (Q i j) ^ 2 * ((Q i j) ^ 2 - 1) = (Q i j) ^ 4 - (Q i j) ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr hpow4
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    exact (isSignedPermutation_iff_sq_eq_zero_or_one hQ).mpr h01
  · exact l4FourthPower_of_isSignedPermutation

/-- `IsStrictLocalMaxOn f s x` asserts that $x \in s$ has a neighborhood $u$ in the ambient space
such that $f(y) < f(x)$ for every $y \in u \cap s$ with $y \neq x$. -/
def IsStrictLocalMaxOn {α : Type*} [TopologicalSpace α] (f : α → ℝ) (s : Set α)
    (x : α) : Prop :=
  x ∈ s ∧ ∃ u ∈ 𝓝 x, ∀ y ∈ u ∩ s, y ≠ x → f y < f x

/-- Unfolding equivalence for `IsStrictLocalMaxOn`. -/
theorem isStrictLocalMaxOn_def {α : Type*} [TopologicalSpace α] (f : α → ℝ) (s : Set α)
    (x : α) :
    IsStrictLocalMaxOn f s x ↔ x ∈ s ∧ ∃ u ∈ 𝓝 x, ∀ y ∈ u ∩ s, y ≠ x → f y < f x :=
  Iff.rfl

/-- Every strict local maximizer on a set `s` is a local maximizer on `s`. -/
theorem IsStrictLocalMaxOn.isLocalMaxOn {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    {s : Set α} {x : α} (h : IsStrictLocalMaxOn f s x) : IsLocalMaxOn f s x := by
  rcases h with ⟨_, u, hu, hlt⟩
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  filter_upwards [hu] with y hyu hys
  by_cases hyx : y = x
  · simp [hyx]
  · exact (hlt y ⟨hyu, hys⟩ hyx).le

private theorem isSignedPermutation_entry_cases {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : IsSignedPermutation Q) (i j : Fin r) : Q i j = 0 ∨ Q i j = 1 ∨ Q i j = -1 := by
  rcases hQ with ⟨s, σ, hs, rfl⟩
  rw [diagonal_mul_permMatrix_apply]
  split_ifs
  · exact Or.inr (hs i)
  · exact Or.inl rfl

/-- Distinct signed permutation matrices differ by at least $1$ in some entry. -/
theorem abs_sub_ge_one_of_isSignedPermutation_ne {P Q : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsSignedPermutation P) (hQ : IsSignedPermutation Q) (hne : P ≠ Q) :
    ∃ i j : Fin r, 1 ≤ |P i j - Q i j| := by
  have hex : ∃ i j : Fin r, P i j ≠ Q i j := by
    by_contra! hall
    exact hne (Matrix.ext fun i j ↦ hall i j)
  rcases hex with ⟨i, j, hij⟩
  refine ⟨i, j, ?_⟩
  rcases isSignedPermutation_entry_cases hP i j with hP0 | hP1 | hPm1 <;>
    rcases isSignedPermutation_entry_cases hQ i j with hQ0 | hQ1 | hQm1 <;>
    simp_all <;> norm_num

/-- Every signed permutation matrix is a strict local maximizer of `l4FourthPower` on
$\mathrm{O}(r)$ (vacuously an isolated-point strict maximum when $r = 1$). -/
theorem isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : IsSignedPermutation Q) :
    IsStrictLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q := by
  refine ⟨isSignedPermutation_mem_orthogonalGroup hQ,
    {P : Matrix (Fin r) (Fin r) ℝ | ∀ i j : Fin r, |P i j - Q i j| < 1}, ?_, ?_⟩
  · change ∀ᶠ P : Matrix (Fin r) (Fin r) ℝ in 𝓝 Q, ∀ i j : Fin r, |P i j - Q i j| < 1
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous fun P : Matrix (Fin r) (Fin r) ℝ ↦ |P i j - Q i j| :=
      ((continuous_id.matrix_elem i j).sub continuous_const).abs
    have hlt : |Q i j - Q i j| < 1 := by simp
    exact (hc.tendsto Q).eventually (gt_mem_nhds hlt)
  · rintro P ⟨hPu, hPorth⟩ hPQ
    have hPnot : ¬ IsSignedPermutation P := by
      intro hP
      rcases abs_sub_ge_one_of_isSignedPermutation_ne hP hQ hPQ with ⟨i, j, hge⟩
      have hlt : |P i j - Q i j| < 1 := hPu i j
      linarith
    have hle : l4FourthPower P ≤ r := l4FourthPower_le_card hPorth
    have hne : l4FourthPower P ≠ r := (l4FourthPower_eq_card_iff hPorth).not.mpr hPnot
    rw [l4FourthPower_of_isSignedPermutation hQ]
    exact lt_of_le_of_ne hle hne

end Papers.arxiv_2607_12431
