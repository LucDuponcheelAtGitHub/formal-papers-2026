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

public import Papers.arxiv_2607_12431.Objective
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Maximum-Entry Orthostochastic Pivot and Escaping Directions on $\mathrm{O}(r)$

This module formalizes the exact orthostochastic pivot identity, the quantitative positivity
estimates at a largest squared entry, singleton block peeling, and the explicit rank-two escaping
direction for non-signed-permutation stationary points of the $\ell_4^4$ objective on the real
orthogonal group $\mathrm{O}(r)$, under standard Lean axioms.

## Main declarations

* `entrywiseSq_mem_doublyStochastic`, `rowSqNorm`, `colSqNorm`, `cubeGram`: orthostochasticity of
  $M = Q^{\circ 2}$, row and column squared norms $s_i, t_j$, and the cubic Gram matrix
  $C = M M^\top M$.
* `pivotRowVec`, `pivotOrthVec`, `pivotDirection`, `rank_pivotDirection`: the explicit rank-two
  skew-symmetric pivot tangent direction $\Omega = x v^\top - v x^\top$ associated with an index
  pair $(i, j)$ satisfying $q_{ij}^2 < 1$.
* `riemannianHessian_pivotDirection`, `pivotNumerator`: exact evaluation of
  $\mathcal{H}_Q(\Omega) = N_{ij} / (1 - M_{ij})$ at a stationary point $Q \in \mathrm{O}(r)$.
* `riemannianHessian_pivotDirection_ge_of_one_third_le`,
  `riemannianHessian_pivotDirection_ge_of_le_one_third`,
  `riemannianHessian_pivotDirection_pos_of_forall_lt_one`: quantitative lower bounds and strict
  positivity of $\mathcal{H}_Q(\Omega)$ at a largest squared entry when all entries satisfy
  $q_{kl}^2 < 1$.
* `singleton_block_peel`, `nonUnitRows`, `nonUnitCols`, `blockLift`, `escapingDirection`,
  `exists_escaping_direction_of_not_isSignedPermutation`: singleton block peeling, restriction to
  the non-unit orthogonal block, and lifting to a nonzero rank-two skew-symmetric direction with
  $\mathcal{H}_Q(\Omega) > 0$ for every stationary matrix that is not a signed permutation.

## Source correspondence

* Section 6 (opening paragraph): `entrywiseSq_mem_doublyStochastic`, `rowSqNorm`, `colSqNorm`,
  `cubeGram`.
* Section 6.1: `pivotRowVec`, `pivotOrthVec`, `pivotDirection`, `rank_pivotDirection`,
  `mul_pivotDirection_apply`, `sum_sq_mul_pivotDirection_sq`,
  `stationarityMatrix_mulVec_pivotRowVec`, `trace_stationarityMatrix_mul_pivotDirection_sq`,
  `pivotNumerator`, `riemannianHessian_pivotDirection`.
* Section 6.2: `pivotRemainder`, `cubeGram_eq_pivot_decomp`, `pivotNumerator_eq_base`,
  `pivotNumerator_eq_large`, `pivotNumerator_eq_small`,
  `riemannianHessian_pivotDirection_ge_of_one_third_le`,
  `riemannianHessian_pivotDirection_ge_of_le_one_third`,
  `riemannianHessian_pivotDirection_pos_of_forall_lt_one`.
* Section 6.3: `singleton_block_peel`, `nonUnitRows`, `nonUnitCols`, `blockLift`,
  `escapingDirection`, `isSkewSymm_escapingDirection`, `escapingDirection_ne_zero`,
  `rank_escapingDirection_eq_two`, `riemannianHessian_escapingDirection_pos`,
  `exists_escaping_direction_of_not_isSignedPermutation`.
-/

@[expose] public section

namespace Papers.arxiv_2607_12431

open scoped Matrix

variable {r : ℕ}

/-! ### Orthostochastic matrix and squared sums -/

private theorem row_sum_sq_eq_one_of_orth {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (i : Fin r) :
    ∑ j : Fin r, (Q i j) ^ 2 = 1 := by
  have hmul : (Q * Qᵀ) i i = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ, Matrix.one_apply_eq]
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul

private theorem col_sum_sq_eq_one_of_orth {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (j : Fin r) :
    ∑ i : Fin r, (Q i j) ^ 2 = 1 := by
  have hmul : (Qᵀ * Q) j j = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ, Matrix.one_apply_eq]
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul

/-- The entrywise square $M = Q^{\circ 2}$ of a real orthogonal matrix $Q \in \mathrm{O}(r)$ is
doubly stochastic. -/
theorem entrywiseSq_mem_doublyStochastic {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    entrywiseSq Q ∈ doublyStochastic ℝ (Fin r) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ entrywiseSq_nonneg Q i j, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [entrywiseSq_apply] using row_sum_sq_eq_one_of_orth hQ i
  · simpa [entrywiseSq_apply] using col_sum_sq_eq_one_of_orth hQ j

/-- Squared Euclidean norm $s_i = \sum_l M_{il}^2$ of row $i$ of a square matrix $M$. -/
def rowSqNorm (M : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) : ℝ :=
  ∑ l : Fin r, (M i l) ^ 2

/-- Unfolding identity for `rowSqNorm`. -/
theorem rowSqNorm_def (M : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    rowSqNorm M i = ∑ l : Fin r, (M i l) ^ 2 :=
  rfl

/-- Every row squared norm `rowSqNorm M i` is nonnegative. -/
theorem rowSqNorm_nonneg (M : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    0 ≤ rowSqNorm M i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean norm $t_j = \sum_k M_{kj}^2$ of column $j$ of a square matrix $M$. -/
def colSqNorm (M : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) : ℝ :=
  ∑ k : Fin r, (M k j) ^ 2

/-- Unfolding identity for `colSqNorm`. -/
theorem colSqNorm_def (M : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) :
    colSqNorm M j = ∑ k : Fin r, (M k j) ^ 2 :=
  rfl

/-- Every column squared norm `colSqNorm M j` is nonnegative. -/
theorem colSqNorm_nonneg (M : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) :
    0 ≤ colSqNorm M j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The cubic Gram matrix $C = M M^\top M$ of a square matrix $M$. -/
def cubeGram (M : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  M * Mᵀ * M

/-- Unfolding identity for `cubeGram`. -/
theorem cubeGram_def (M : Matrix (Fin r) (Fin r) ℝ) :
    cubeGram M = M * Mᵀ * M :=
  rfl

/-- Entrywise expansion of $C = M M^\top M$:
$C_{ij} = \sum_{k,l} M_{il} M_{kl} M_{kj}$. -/
theorem cubeGram_apply (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    cubeGram M i j = ∑ k : Fin r, ∑ l : Fin r, M i l * M k l * M k j := by
  rw [cubeGram_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply]

/-! ### Pivot direction construction and exact pivot identity -/

/-- The unit row vector $x = Q^\top e_i$ (the $i$-th row of $Q$ viewed as a column vector). -/
def pivotRowVec (Q : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) : Fin r → ℝ :=
  fun k ↦ Q i k

/-- Unfolding identity for `pivotRowVec`. -/
theorem pivotRowVec_def (Q : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    pivotRowVec Q i = fun k ↦ Q i k :=
  rfl

/-- Entrywise evaluation of `pivotRowVec`. -/
@[simp, grind =]
theorem pivotRowVec_apply (Q : Matrix (Fin r) (Fin r) ℝ) (i k : Fin r) :
    pivotRowVec Q i k = Q i k :=
  rfl

/-- The normalized orthogonal complement vector
$v = (e_j - q_{ij} x) / \sqrt{1 - q_{ij}^2}$ used to build the pivot direction. -/
noncomputable def pivotOrthVec (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) : Fin r → ℝ :=
  (Real.sqrt (1 - (Q i j) ^ 2))⁻¹ • (Pi.single j 1 - Q i j • pivotRowVec Q i)

/-- Unfolding identity for `pivotOrthVec`. -/
theorem pivotOrthVec_def (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotOrthVec Q i j =
      (Real.sqrt (1 - (Q i j) ^ 2))⁻¹ • (Pi.single j 1 - Q i j • pivotRowVec Q i) :=
  rfl

/-- Entrywise evaluation of `pivotOrthVec`. -/
theorem pivotOrthVec_apply (Q : Matrix (Fin r) (Fin r) ℝ) (i j k : Fin r) :
    pivotOrthVec Q i j k =
      (Real.sqrt (1 - (Q i j) ^ 2))⁻¹ * ((if k = j then 1 else 0) - Q i j * Q i k) := by
  simp [pivotOrthVec_def, Pi.single_apply]

/-- The rank-two skew-symmetric pivot direction $\Omega = x v^\top - v x^\top$ associated with
indices $(i, j)$. -/
noncomputable def pivotDirection (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.vecMulVec (pivotRowVec Q i) (pivotOrthVec Q i j) -
    Matrix.vecMulVec (pivotOrthVec Q i j) (pivotRowVec Q i)

/-- Unfolding identity for `pivotDirection`. -/
theorem pivotDirection_def (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotDirection Q i j =
      Matrix.vecMulVec (pivotRowVec Q i) (pivotOrthVec Q i j) -
        Matrix.vecMulVec (pivotOrthVec Q i j) (pivotRowVec Q i) :=
  rfl

/-- For an orthogonal matrix $Q$, the pivot row vector $x = Q^\top e_i$ has unit Euclidean
norm: $x \cdot x = 1$. -/
theorem pivotRowVec_dot_self {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (i : Fin r) :
    pivotRowVec Q i ⬝ᵥ pivotRowVec Q i = 1 := by
  simpa [dotProduct, pivotRowVec_apply, sq] using row_sum_sq_eq_one_of_orth hQ i

/-- For an orthogonal matrix $Q$, $x = Q^\top e_i$ is orthogonal to the pivot complement
vector $v$: $x \cdot v = 0$. -/
theorem pivotRowVec_dot_pivotOrthVec {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (i j : Fin r) :
    pivotRowVec Q i ⬝ᵥ pivotOrthVec Q i j = 0 := by
  have hx : pivotRowVec Q i ⬝ᵥ pivotRowVec Q i = 1 := pivotRowVec_dot_self hQ i
  have he : pivotRowVec Q i ⬝ᵥ (Pi.single j (1 : ℝ)) = Q i j := by
    simp [dotProduct, Pi.single_apply]
  rw [pivotOrthVec_def, dotProduct_smul, dotProduct_sub, dotProduct_smul, he, hx]
  simp

/-- When $Q \in \mathrm{O}(r)$ and $q_{ij}^2 < 1$, the pivot complement vector $v$ has unit
Euclidean norm: $v \cdot v = 1$. -/
theorem pivotOrthVec_dot_self {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r} (hp : (Q i j) ^ 2 < 1) :
    pivotOrthVec Q i j ⬝ᵥ pivotOrthVec Q i j = 1 := by
  have hpos : 0 < 1 - (Q i j) ^ 2 := sub_pos.mpr hp
  have hs_ne : Real.sqrt (1 - (Q i j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : Real.sqrt (1 - (Q i j) ^ 2) ^ 2 = 1 - (Q i j) ^ 2 := Real.sq_sqrt hpos.le
  have hx : pivotRowVec Q i ⬝ᵥ pivotRowVec Q i = 1 := pivotRowVec_dot_self hQ i
  have he_self : (Pi.single j (1 : ℝ)) ⬝ᵥ (Pi.single j (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have he_x : (Pi.single j (1 : ℝ)) ⬝ᵥ pivotRowVec Q i = Q i j := by
    simp [dotProduct, Pi.single_apply]
  have hx_e : pivotRowVec Q i ⬝ᵥ (Pi.single j (1 : ℝ)) = Q i j := by
    simp [dotProduct, Pi.single_apply]
  have hnorm :
      (Pi.single j (1 : ℝ) - Q i j • pivotRowVec Q i) ⬝ᵥ
          (Pi.single j (1 : ℝ) - Q i j • pivotRowVec Q i) =
        1 - (Q i j) ^ 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, he_self, he_x, hx_e, hx]
    simp only [smul_eq_mul]
    ring
  rw [pivotOrthVec_def, smul_dotProduct, dotProduct_smul, hnorm]
  simp only [smul_eq_mul]
  field_simp
  exact hs2.symm

/-- The pivot direction $\Omega = x v^\top - v x^\top$ is skew-symmetric. -/
theorem isSkewSymm_pivotDirection (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    IsSkewSymm (pivotDirection Q i j) := by
  rw [isSkewSymm_iff, pivotDirection_def, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, neg_sub]

/-- Action of `pivotDirection Q i j` on a vector $w \in \mathbb{R}^r$:
$\Omega w = (v \cdot w) x - (x \cdot w) v$. -/
private theorem pivotDirection_mulVec (Q : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r)
    (w : Fin r → ℝ) :
    pivotDirection Q i j *ᵥ w =
      (pivotOrthVec Q i j ⬝ᵥ w) • pivotRowVec Q i -
        (pivotRowVec Q i ⬝ᵥ w) • pivotOrthVec Q i j := by
  rw [pivotDirection_def, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  simp

/-- When $Q \in \mathrm{O}(r)$ and $q_{ij}^2 < 1$, the pivot direction `pivotDirection Q i j` is
nonzero. -/
theorem pivotDirection_ne_zero {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r} (hp : (Q i j) ^ 2 < 1) :
    pivotDirection Q i j ≠ 0 := by
  intro hzero
  have hmul : pivotDirection Q i j *ᵥ pivotOrthVec Q i j = pivotRowVec Q i := by
    rw [pivotDirection_mulVec, pivotOrthVec_dot_self hQ hp, pivotRowVec_dot_pivotOrthVec hQ i j,
      one_smul, zero_smul, sub_zero]
  rw [hzero, Matrix.zero_mulVec] at hmul
  have hx := pivotRowVec_dot_self hQ i
  rw [← hmul, dotProduct_zero] at hx
  linarith

/-- When $Q \in \mathrm{O}(r)$ and $q_{ij}^2 < 1$, the pivot direction `pivotDirection Q i j` has
rank exactly $2$. -/
theorem rank_pivotDirection {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r} (hp : (Q i j) ^ 2 < 1) :
    (pivotDirection Q i j).rank = 2 := by
  let x := pivotRowVec Q i
  let v := pivotOrthVec Q i j
  let b : Fin 2 → Fin r → ℝ := ![x, v]
  have hx : x ⬝ᵥ x = 1 := pivotRowVec_dot_self hQ i
  have hxv : x ⬝ᵥ v = 0 := pivotRowVec_dot_pivotOrthVec hQ i j
  have hvx : v ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxv]
  have hv : v ⬝ᵥ v = 1 := pivotOrthVec_dot_self hQ hp
  have hrange :
      LinearMap.range (pivotDirection Q i j).mulVecLin = Submodule.span ℝ (Set.range b) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, pivotDirection_mulVec]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      fin_cases c
      · refine ⟨v, ?_⟩
        rw [Matrix.mulVecLin_apply, pivotDirection_mulVec]
        change (v ⬝ᵥ v) • x - (x ⬝ᵥ v) • v = b 0
        rw [hv, hxv, one_smul, zero_smul, sub_zero]
        rfl
      · refine ⟨-x, ?_⟩
        rw [Matrix.mulVecLin_apply, pivotDirection_mulVec]
        change (v ⬝ᵥ (-x)) • x - (x ⬝ᵥ (-x)) • v = b 1
        rw [dotProduct_neg, dotProduct_neg, hvx, hx, neg_zero, zero_smul, zero_sub, neg_smul,
          one_smul, neg_neg]
        rfl
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have hsum : g 0 • x + g 1 • v = 0 := by
      simpa [b, Fin.sum_univ_two] using hg
    have hdx : x ⬝ᵥ (g 0 • x + g 1 • v) = 0 := by rw [hsum, dotProduct_zero]
    have hdv : v ⬝ᵥ (g 0 • x + g 1 • v) = 0 := by rw [hsum, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hx, hxv, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero] at hdx
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hvx, hv, smul_eq_mul, smul_eq_mul,
      mul_zero, mul_one, zero_add] at hdv
    fin_cases c
    · exact hdx
    · exact hdv
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact entrywise formula for $Q \Omega$:
$(Q\Omega)_{kl} = (\delta_{ki}\delta_{lj} - q_{kj} q_{il}) / \sqrt{1 - q_{ij}^2}$. -/
theorem mul_pivotDirection_apply {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r} (hp : (Q i j) ^ 2 < 1)
    (k l : Fin r) :
    (Q * pivotDirection Q i j) k l =
      ((if k = i ∧ l = j then (1 : ℝ) else 0) - Q k j * Q i l) /
        Real.sqrt (1 - (Q i j) ^ 2) := by
  have hpos : 0 < 1 - (Q i j) ^ 2 := sub_pos.mpr hp
  have hs_ne : Real.sqrt (1 - (Q i j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hQQT : ∀ a b : Fin r, ∑ m : Fin r, Q a m * Q b m = if a = b then 1 else 0 := by
    intro a b
    have hmul : (Q * Qᵀ) a b = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hmul
  have hQx : (Q *ᵥ pivotRowVec Q i) k = if k = i then 1 else 0 := by
    simpa [Matrix.mulVec, dotProduct, pivotRowVec_apply] using hQQT k i
  have hQv :
      (Q *ᵥ pivotOrthVec Q i j) k =
        (Real.sqrt (1 - (Q i j) ^ 2))⁻¹ * (Q k j - Q i j * if k = i then 1 else 0) := by
    rw [pivotOrthVec_def, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.smul_apply,
      Pi.sub_apply, Pi.smul_apply, hQx]
    have hQe : (Q *ᵥ (Pi.single j (1 : ℝ))) k = Q k j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hQe]
    simp [smul_eq_mul]
  rw [pivotDirection_def, Matrix.mul_sub, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec,
    Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, hQx, hQv,
    pivotOrthVec_apply, pivotRowVec_apply]
  by_cases hki : k = i <;> by_cases hlj : l = j <;> simp [hki, hlj] <;> field_simp

/-- Weighted sum of squared entries of $Q\Omega$:
$\sum_{k,l} q_{kl}^2 (Q\Omega)_{kl}^2 = (C_{ij} + q_{ij}^2 - 2 q_{ij}^4) / (1 - q_{ij}^2)$
with $C = M M^\top M$ and $M = Q^{\circ 2}$. -/
theorem sum_sq_mul_pivotDirection_sq {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r} (hp : (Q i j) ^ 2 < 1) :
    ∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (Q * pivotDirection Q i j) k l ^ 2 =
      (cubeGram (entrywiseSq Q) i j + (Q i j) ^ 2 - 2 * (Q i j) ^ 4) / (1 - (Q i j) ^ 2) := by
  have hpos : 0 < 1 - (Q i j) ^ 2 := sub_pos.mpr hp
  have hs2 : Real.sqrt (1 - (Q i j) ^ 2) ^ 2 = 1 - (Q i j) ^ 2 := Real.sq_sqrt hpos.le
  have hterm :
      ∀ k l : Fin r,
        (Q k l) ^ 2 * (Q * pivotDirection Q i j) k l ^ 2 =
          ((Q k l) ^ 2 * ((if k = i ∧ l = j then (1 : ℝ) else 0) - Q k j * Q i l) ^ 2) /
            (1 - (Q i j) ^ 2) := by
    intro k l
    rw [mul_pivotDirection_apply hQ hp k l, div_pow, hs2, mul_div_assoc']
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  have hexp :
      ∀ k l : Fin r,
        (Q k l) ^ 2 * ((if k = i ∧ l = j then (1 : ℝ) else 0) - Q k j * Q i l) ^ 2 =
          (Q k l) ^ 2 * (if k = i ∧ l = j then (1 : ℝ) else 0) +
            (Q i l) ^ 2 * (Q k l) ^ 2 * (Q k j) ^ 2 -
            2 * (Q k l) ^ 2 * Q k j * Q i l * (if k = i ∧ l = j then (1 : ℝ) else 0) := by
    intro k l
    by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl] <;> ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      ∑ k : Fin r, ∑ l : Fin r, (Q k l) ^ 2 * (if k = i ∧ l = j then (1 : ℝ) else 0) =
        (Q i j) ^ 2 := by
    have hinner :
        ∀ k : Fin r,
          ∑ l : Fin r, (Q k l) ^ 2 * (if k = i ∧ l = j then (1 : ℝ) else 0) =
            if k = i then (Q i j) ^ 2 else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp
      · simp [hk]
    simp_rw [hinner]
    simp
  have h2 :
      ∑ k : Fin r, ∑ l : Fin r,
          2 * (Q k l) ^ 2 * Q k j * Q i l * (if k = i ∧ l = j then (1 : ℝ) else 0) =
        2 * (Q i j) ^ 4 := by
    have hinner :
        ∀ k : Fin r,
          ∑ l : Fin r,
              2 * (Q k l) ^ 2 * Q k j * Q i l * (if k = i ∧ l = j then (1 : ℝ) else 0) =
            if k = i then 2 * (Q i j) ^ 4 else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ]
        ring
      · simp [hk]
    simp_rw [hinner]
    simp
  have h3 :
      ∑ k : Fin r, ∑ l : Fin r, (Q i l) ^ 2 * (Q k l) ^ 2 * (Q k j) ^ 2 =
        cubeGram (entrywiseSq Q) i j := by
    rw [cubeGram_apply]
    simp [entrywiseSq_apply]
  rw [h1, h2, h3]
  ring

/-- At a stationary orthogonal matrix $Q$ ($A = Q^\top Q^{\circ 3}$ symmetric), the stationarity
matrix acts on $x = Q^\top e_i$ by entrywise cubing: $Ax = x^{\circ 3}$. -/
theorem stationarityMatrix_mulVec_pivotRowVec {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    (i : Fin r) :
    stationarityMatrix Q *ᵥ pivotRowVec Q i = fun k ↦ (pivotRowVec Q i k) ^ 3 := by
  have hQx : Q *ᵥ pivotRowVec Q i = Pi.single i 1 := by
    ext k
    have hmul : (Q * Qᵀ) k i = (1 : Matrix (Fin r) (Fin r) ℝ) k i := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ]
    simpa [Matrix.mulVec, dotProduct, pivotRowVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hmul
  calc
    stationarityMatrix Q *ᵥ pivotRowVec Q i = (stationarityMatrix Q)ᵀ *ᵥ pivotRowVec Q i := by
      rw [hA.eq]
    _ = ((entrywiseCube Q)ᵀ * Q) *ᵥ pivotRowVec Q i := by
      rw [stationarityMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (entrywiseCube Q)ᵀ *ᵥ (Q *ᵥ pivotRowVec Q i) := by
      rw [Matrix.mulVec_mulVec]
    _ = (entrywiseCube Q)ᵀ *ᵥ Pi.single i 1 := by
      rw [hQx]
    _ = fun k ↦ (pivotRowVec Q i k) ^ 3 := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, entrywiseCube_apply, pivotRowVec_apply]

/-- Multiplier trace identity at a stationary orthogonal matrix $Q$ for the pivot direction
$\Omega$: $\mathrm{tr}(A\Omega^\top\Omega) = (s_i + t_j - 2 q_{ij}^4) / (1 - q_{ij}^2)$. -/
theorem trace_stationarityMatrix_mul_pivotDirection_sq {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    {i j : Fin r} (hp : (Q i j) ^ 2 < 1) :
    (stationarityMatrix Q * (pivotDirection Q i j)ᵀ * pivotDirection Q i j).trace =
      (rowSqNorm (entrywiseSq Q) i + colSqNorm (entrywiseSq Q) j - 2 * (Q i j) ^ 4) /
        (1 - (Q i j) ^ 2) := by
  let A := stationarityMatrix Q
  let x := pivotRowVec Q i
  let v := pivotOrthVec Q i j
  let Ω := pivotDirection Q i j
  have hpos : 0 < 1 - (Q i j) ^ 2 := sub_pos.mpr hp
  have hs_ne : Real.sqrt (1 - (Q i j) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : Real.sqrt (1 - (Q i j) ^ 2) ^ 2 = 1 - (Q i j) ^ 2 := Real.sq_sqrt hpos.le
  have hx : x ⬝ᵥ x = 1 := pivotRowVec_dot_self hQ i
  have hxv : x ⬝ᵥ v = 0 := pivotRowVec_dot_pivotOrthVec hQ i j
  have hvx : v ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxv]
  have hv : v ⬝ᵥ v = 1 := pivotOrthVec_dot_self hQ hp
  have hΩtΩ : Ωᵀ * Ω = Matrix.vecMulVec x x + Matrix.vecMulVec v v := by
    change (pivotDirection Q i j)ᵀ * pivotDirection Q i j = _
    rw [pivotDirection_def, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
      Matrix.transpose_vecMulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
      Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
      hx, hxv, hvx, hv, one_smul, one_smul, zero_smul, Matrix.vecMulVec_zero, sub_zero,
      zero_smul, Matrix.vecMulVec_zero, zero_sub, sub_neg_eq_add, add_comm]
  have hAx : A *ᵥ x = fun k ↦ (x k) ^ 3 := stationarityMatrix_mulVec_pivotRowVec hQ hA i
  have hAxx : (A *ᵥ x) ⬝ᵥ x = rowSqNorm (entrywiseSq Q) i := by
    rw [hAx, rowSqNorm_def]
    simp only [dotProduct, x, pivotRowVec_apply, entrywiseSq_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hAee : (A *ᵥ (Pi.single j (1 : ℝ))) ⬝ᵥ (Pi.single j (1 : ℝ)) =
      colSqNorm (entrywiseSq Q) j := by
    have hdot : (A *ᵥ (Pi.single j (1 : ℝ))) ⬝ᵥ (Pi.single j (1 : ℝ)) = A j j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hdot, colSqNorm_def]
    simp only [A, stationarityMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      entrywiseCube_apply, entrywiseSq_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hAxe : (A *ᵥ x) ⬝ᵥ (Pi.single j (1 : ℝ)) = (Q i j) ^ 3 := by
    rw [hAx]
    simp [dotProduct, Pi.single_apply, x, pivotRowVec_apply]
  have hAex : (A *ᵥ (Pi.single j (1 : ℝ))) ⬝ᵥ x = (Q i j) ^ 3 := by
    have hAt : A = Aᵀ := hA.eq.symm
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, hAt, Matrix.vecMul_transpose, hAxe]
  have hAvv :
      (A *ᵥ v) ⬝ᵥ v =
        (colSqNorm (entrywiseSq Q) j - 2 * (Q i j) ^ 4 +
            (Q i j) ^ 2 * rowSqNorm (entrywiseSq Q) i) /
          (1 - (Q i j) ^ 2) := by
    change (A *ᵥ pivotOrthVec Q i j) ⬝ᵥ pivotOrthVec Q i j = _
    rw [pivotOrthVec_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      hAee, hAxe, hAex, hAxx]
    simp only [smul_eq_mul]
    field_simp
    rw [hs2]
    ring
  have htr : (A * Ωᵀ * Ω).trace = (A *ᵥ x) ⬝ᵥ x + (A *ᵥ v) ⬝ᵥ v := by
    rw [Matrix.mul_assoc, hΩtΩ, Matrix.mul_add, Matrix.trace_add, Matrix.mul_vecMulVec,
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec]
  rw [htr, hAxx, hAvv]
  have h1mp : 1 - (Q i j) ^ 2 ≠ 0 := hpos.ne'
  field_simp
  ring

/-- The pivot numerator
$N_{ij}(M) = 3(MM^\top M)_{ij} + 3M_{ij} - 4M_{ij}^2 - s_i - t_j$. -/
def pivotNumerator (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) : ℝ :=
  3 * cubeGram M i j + 3 * M i j - 4 * (M i j) ^ 2 - rowSqNorm M i - colSqNorm M j

/-- Unfolding identity for `pivotNumerator`. -/
theorem pivotNumerator_def (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotNumerator M i j =
      3 * cubeGram M i j + 3 * M i j - 4 * (M i j) ^ 2 - rowSqNorm M i - colSqNorm M j :=
  rfl

/-- Exact pivot identity at a stationary orthogonal matrix $Q \in \mathrm{O}(r)$:
$\mathcal{H}_Q(\Omega) = N_{ij}(Q^{\circ 2}) / (1 - q_{ij}^2)$. -/
theorem riemannianHessian_pivotDirection {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    {i j : Fin r} (hp : (Q i j) ^ 2 < 1) :
    riemannianHessian Q (pivotDirection Q i j) =
      pivotNumerator (entrywiseSq Q) i j / (1 - (Q i j) ^ 2) := by
  have hpos : 0 < 1 - (Q i j) ^ 2 := sub_pos.mpr hp
  have hne : 1 - (Q i j) ^ 2 ≠ 0 := hpos.ne'
  rw [riemannianHessian_def, sum_sq_mul_pivotDirection_sq hQ hp,
    trace_stationarityMatrix_mul_pivotDirection_sq hQ hA hp, pivotNumerator_def,
    entrywiseSq_apply]
  field_simp
  ring

/-! ### Strict positivity at a largest squared entry -/

/-- The off-row/off-column remainder
$R_{ij}(M) = \sum_{k \ne i} \sum_{l \ne j} M_{il} M_{kl} M_{kj}$. -/
def pivotRemainder (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, M i l * M k l * M k j

/-- Unfolding identity for `pivotRemainder`. -/
theorem pivotRemainder_def (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotRemainder M i j =
      ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, M i l * M k l * M k j :=
  rfl

/-- Nonnegativity of `pivotRemainder M i j` when all entries of $M$ are nonnegative. -/
theorem pivotRemainder_nonneg {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : ∀ a b : Fin r, 0 ≤ M a b) (i j : Fin r) :
    0 ≤ pivotRemainder M i j := by
  rw [pivotRemainder_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (hM i l) (hM k l)) (hM k j)

/-- Disjoint decomposition of the cubic Gram entry $C_{ij}$:
$C_{ij} = M_{ij}(s_i + t_j) - M_{ij}^3 + R_{ij}$. -/
theorem cubeGram_eq_pivot_decomp (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    cubeGram M i j =
      M i j * (rowSqNorm M i + colSqNorm M j) - (M i j) ^ 3 + pivotRemainder M i j := by
  rw [cubeGram_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrow : ∑ l : Fin r, M i l * M i l * M i j = M i j * rowSqNorm M i := by
    rw [rowSqNorm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hsplit :
      ∑ k ∈ Finset.univ.erase i, ∑ l : Fin r, M i l * M k l * M k j =
        ∑ k ∈ Finset.univ.erase i, M i j * M k j * M k j + pivotRemainder M i j := by
    have hinner :
        ∀ k ∈ Finset.univ.erase i,
          ∑ l : Fin r, M i l * M k l * M k j =
            M i j * M k j * M k j + ∑ l ∈ Finset.univ.erase j, M i l * M k l * M k j :=
      fun k _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, pivotRemainder_def]
  have hcol :
      ∑ k ∈ Finset.univ.erase i, M i j * M k j * M k j =
        M i j * (colSqNorm M j - (M i j) ^ 2) := by
    rw [colSqNorm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsub :
        (M i j) ^ 2 + ∑ k ∈ Finset.univ.erase i, (M k j) ^ 2 - (M i j) ^ 2 =
          ∑ k ∈ Finset.univ.erase i, (M k j) ^ 2 := by
      ring
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrow, hsplit, hcol]
  ring

/-- Base formula for `pivotNumerator`:
$N_{ij} = 3 R_{ij} + (3M_{ij} - 1)(s_i + t_j) + 3M_{ij} - 4M_{ij}^2 - 3M_{ij}^3$. -/
theorem pivotNumerator_eq_base (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotNumerator M i j =
      3 * pivotRemainder M i j + (3 * M i j - 1) * (rowSqNorm M i + colSqNorm M j) +
        3 * M i j - 4 * (M i j) ^ 2 - 3 * (M i j) ^ 3 := by
  rw [pivotNumerator_def, cubeGram_eq_pivot_decomp]
  ring

/-- Large-entry algebraic identity for `pivotNumerator` ($m \ge 1/3$ branch). -/
theorem pivotNumerator_eq_large (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotNumerator M i j =
      3 * pivotRemainder M i j +
        (3 * M i j - 1) *
          (∑ l ∈ Finset.univ.erase j, (M i l) ^ 2 + ∑ k ∈ Finset.univ.erase i, (M k j) ^ 2) +
        3 * M i j * (1 - M i j) ^ 2 := by
  have hs : rowSqNorm M i = (M i j) ^ 2 + ∑ l ∈ Finset.univ.erase j, (M i l) ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have ht : colSqNorm M j = (M i j) ^ 2 + ∑ k ∈ Finset.univ.erase i, (M k j) ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [pivotNumerator_eq_base, hs, ht]
  ring

/-- Small-entry algebraic identity for `pivotNumerator` ($m \le 1/3$ branch). -/
theorem pivotNumerator_eq_small (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    pivotNumerator M i j =
      3 * pivotRemainder M i j +
        (1 - 3 * M i j) * ((M i j - rowSqNorm M i) + (M i j - colSqNorm M j)) +
        M i j * (1 - M i j) * (1 + 3 * M i j) := by
  rw [pivotNumerator_eq_base]
  ring

/-- Quantitative Hessian lower bound in the regime $1/3 \le q_{ij}^2 < 1$:
$\mathcal{H}_Q(\Omega) \ge 3 q_{ij}^2 (1 - q_{ij}^2)$. -/
theorem riemannianHessian_pivotDirection_ge_of_one_third_le
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hA : (stationarityMatrix Q).IsSymm) {i j : Fin r}
    (hp : entrywiseSq Q i j < 1) (hm : 1 / 3 ≤ entrywiseSq Q i j) :
    3 * entrywiseSq Q i j * (1 - entrywiseSq Q i j) ≤
      riemannianHessian Q (pivotDirection Q i j) := by
  let M := entrywiseSq Q
  have hp' : (Q i j) ^ 2 < 1 := hp
  have hpos : 0 < 1 - M i j := sub_pos.mpr hp
  have hN : 3 * M i j * (1 - M i j) ^ 2 ≤ pivotNumerator M i j := by
    rw [pivotNumerator_eq_large]
    have hR : 0 ≤ pivotRemainder M i j :=
      pivotRemainder_nonneg (fun a b ↦ entrywiseSq_nonneg Q a b) i j
    have hD : 0 ≤ ∑ l ∈ Finset.univ.erase j, (M i l) ^ 2 +
        ∑ k ∈ Finset.univ.erase i, (M k j) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hm' : 0 ≤ 3 * M i j - 1 := by linarith
    have hmul : 0 ≤ (3 * M i j - 1) *
        (∑ l ∈ Finset.univ.erase j, (M i l) ^ 2 + ∑ k ∈ Finset.univ.erase i, (M k j) ^ 2) :=
      mul_nonneg hm' hD
    linarith
  rw [riemannianHessian_pivotDirection hQ hA hp']
  change 3 * M i j * (1 - M i j) ≤ pivotNumerator M i j / (1 - M i j)
  rw [le_div_iff₀ hpos]
  calc
    3 * M i j * (1 - M i j) * (1 - M i j) = 3 * M i j * (1 - M i j) ^ 2 := by ring
    _ ≤ pivotNumerator M i j := hN

private theorem rowSqNorm_le_of_isMax {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r}
    (hmax : ∀ k l : Fin r, entrywiseSq Q k l ≤ entrywiseSq Q i j) :
    rowSqNorm (entrywiseSq Q) i ≤ entrywiseSq Q i j := by
  have hds := entrywiseSq_mem_doublyStochastic hQ
  calc
    rowSqNorm (entrywiseSq Q) i = ∑ l : Fin r, entrywiseSq Q i l * entrywiseSq Q i l := by
      simp [rowSqNorm_def, sq]
    _ ≤ ∑ l : Fin r, entrywiseSq Q i j * entrywiseSq Q i l := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hmax i l) (entrywiseSq_nonneg Q i l)
    _ = entrywiseSq Q i j * ∑ l : Fin r, entrywiseSq Q i l := by rw [← Finset.mul_sum]
    _ = entrywiseSq Q i j := by rw [sum_row_of_mem_doublyStochastic hds i, mul_one]

private theorem colSqNorm_le_of_isMax {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r}
    (hmax : ∀ k l : Fin r, entrywiseSq Q k l ≤ entrywiseSq Q i j) :
    colSqNorm (entrywiseSq Q) j ≤ entrywiseSq Q i j := by
  have hds := entrywiseSq_mem_doublyStochastic hQ
  calc
    colSqNorm (entrywiseSq Q) j = ∑ k : Fin r, entrywiseSq Q k j * entrywiseSq Q k j := by
      simp [colSqNorm_def, sq]
    _ ≤ ∑ k : Fin r, entrywiseSq Q i j * entrywiseSq Q k j := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hmax k j) (entrywiseSq_nonneg Q k j)
    _ = entrywiseSq Q i j * ∑ k : Fin r, entrywiseSq Q k j := by rw [← Finset.mul_sum]
    _ = entrywiseSq Q i j := by rw [sum_col_of_mem_doublyStochastic hds j, mul_one]

/-- Quantitative Hessian lower bound at a largest squared entry in the regime
$q_{ij}^2 \le 1/3$:
$\mathcal{H}_Q(\Omega) \ge q_{ij}^2 (1 + 3 q_{ij}^2)$. -/
theorem riemannianHessian_pivotDirection_ge_of_le_one_third
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hA : (stationarityMatrix Q).IsSymm) {i j : Fin r}
    (hmax : ∀ k l : Fin r, entrywiseSq Q k l ≤ entrywiseSq Q i j)
    (hp : entrywiseSq Q i j < 1) (hm : entrywiseSq Q i j ≤ 1 / 3) :
    entrywiseSq Q i j * (1 + 3 * entrywiseSq Q i j) ≤
      riemannianHessian Q (pivotDirection Q i j) := by
  let M := entrywiseSq Q
  have hp' : (Q i j) ^ 2 < 1 := hp
  have hpos : 0 < 1 - M i j := sub_pos.mpr hp
  have hN : M i j * (1 - M i j) * (1 + 3 * M i j) ≤ pivotNumerator M i j := by
    rw [pivotNumerator_eq_small]
    have hR : 0 ≤ pivotRemainder M i j :=
      pivotRemainder_nonneg (fun a b ↦ entrywiseSq_nonneg Q a b) i j
    have hs : 0 ≤ M i j - rowSqNorm M i := sub_nonneg.mpr (rowSqNorm_le_of_isMax hQ hmax)
    have ht : 0 ≤ M i j - colSqNorm M j := sub_nonneg.mpr (colSqNorm_le_of_isMax hQ hmax)
    have hm' : 0 ≤ 1 - 3 * M i j := by linarith
    have hmul : 0 ≤ (1 - 3 * M i j) * ((M i j - rowSqNorm M i) + (M i j - colSqNorm M j)) :=
      mul_nonneg hm' (add_nonneg hs ht)
    linarith
  rw [riemannianHessian_pivotDirection hQ hA hp']
  change M i j * (1 + 3 * M i j) ≤ pivotNumerator M i j / (1 - M i j)
  rw [le_div_iff₀ hpos]
  calc
    M i j * (1 + 3 * M i j) * (1 - M i j) = M i j * (1 - M i j) * (1 + 3 * M i j) := by ring
    _ ≤ pivotNumerator M i j := hN

/-- A largest entry of $M = Q^{\circ 2}$ for $Q \in \mathrm{O}(r)$ (with $r \ge 1$ witnessed by
$i, j : \mathrm{Fin}\,r$) is strictly positive. -/
theorem entrywiseSq_pos_of_isMax {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i j : Fin r}
    (hmax : ∀ k l : Fin r, entrywiseSq Q k l ≤ entrywiseSq Q i j) :
    0 < entrywiseSq Q i j := by
  have hds := entrywiseSq_mem_doublyStochastic hQ
  have hsum : (1 : ℝ) ≤ (r : ℝ) * entrywiseSq Q i j := by
    calc
      (1 : ℝ) = ∑ l : Fin r, entrywiseSq Q i l := (sum_row_of_mem_doublyStochastic hds i).symm
      _ ≤ ∑ _ : Fin r, entrywiseSq Q i j := Finset.sum_le_sum fun l _ ↦ hmax i l
      _ = (r : ℝ) * entrywiseSq Q i j := by simp
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr i.pos
  nlinarith

/-- Strict positivity of the Riemannian Hessian along `pivotDirection Q i j` at a largest
squared entry $(i, j)$ when $q_{ij}^2 < 1$. -/
theorem riemannianHessian_pivotDirection_pos_of_forall_lt_one
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hA : (stationarityMatrix Q).IsSymm) {i j : Fin r}
    (hmax : ∀ k l : Fin r, entrywiseSq Q k l ≤ entrywiseSq Q i j)
    (hp : entrywiseSq Q i j < 1) :
    0 < riemannianHessian Q (pivotDirection Q i j) := by
  have hm_pos : 0 < entrywiseSq Q i j := entrywiseSq_pos_of_isMax hQ hmax
  have h1mp : 0 < 1 - entrywiseSq Q i j := sub_pos.mpr hp
  rcases le_total (1 / 3 : ℝ) (entrywiseSq Q i j) with hm | hm
  · exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hm_pos) h1mp)
      (riemannianHessian_pivotDirection_ge_of_one_third_le hQ hA hp hm)
  · exact lt_of_lt_of_le (mul_pos hm_pos (by linarith))
      (riemannianHessian_pivotDirection_ge_of_le_one_third hQ hA hmax hp hm)

/-! ### Entries of magnitude one: block peeling and explicit lifting -/

/-- When an entry $(i_0, j_0)$ of an orthogonal matrix $Q$ has square $1$, every other entry in
row $i_0$ vanishes. -/
theorem row_eq_zero_of_sq_eq_one {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i₀ j₀ : Fin r} (hunit : (Q i₀ j₀) ^ 2 = 1)
    {l : Fin r} (hl : l ≠ j₀) : Q i₀ l = 0 := by
  have hrow := row_sum_sq_eq_one_of_orth hQ i₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hunit] at hrow
  have hrem : ∑ m ∈ Finset.univ.erase j₀, (Q i₀ m) ^ 2 = 0 := by linarith
  have hl_mem : l ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩
  have hlsq : (Q i₀ l) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg (Q i₀ m))).mp hrem l hl_mem
  exact sq_eq_zero_iff.mp hlsq

/-- When an entry $(i_0, j_0)$ of an orthogonal matrix $Q$ has square $1$, every other entry in
column $j_0$ vanishes. -/
theorem col_eq_zero_of_sq_eq_one {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i₀ j₀ : Fin r} (hunit : (Q i₀ j₀) ^ 2 = 1)
    {k : Fin r} (hk : k ≠ i₀) : Q k j₀ = 0 := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
    Matrix.transpose_mem_unitaryGroup_iff.mpr hQ
  simpa using row_eq_zero_of_sq_eq_one hQt (i₀ := j₀) (j₀ := i₀) hunit hk

private theorem blockSubmatrix_mem_orthogonalGroup {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (I J : Finset (Fin r)) {k : ℕ} (eI : Fin k ≃ I) (eJ : Fin k ≃ J)
    (hIJ_row : ∀ i ∈ I, ∀ j ∉ J, Q i j = 0) :
    Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1) ∈
      Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hQQT : (Q * Qᵀ) (eI a).1 (eI b).1 = if (eI a).1 = (eI b).1 then 1 else 0 := by
    rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ, Matrix.one_apply]
  have hsum :
      ∑ j : Fin r, Q (eI a).1 j * Q (eI b).1 j =
        ∑ d : Fin k, Q (eI a).1 (eJ d).1 * Q (eI b).1 (eJ d).1 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ J)]
    have hzero : ∑ j ∈ Finset.univ \ J, Q (eI a).1 j * Q (eI b).1 j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hIJ_row (eI a).1 (eI a).2 j (Finset.mem_sdiff.mp hj).2, zero_mul]
    rw [hzero, zero_add, ← Finset.sum_coe_sort J]
    exact (Equiv.sum_comp eJ fun j : J ↦ Q (eI a).1 j.1 * Q (eI b).1 j.1).symm
  have heq : ((eI a).1 = (eI b).1) ↔ a = b := by
    constructor
    · intro h
      exact eI.injective (Subtype.ext h)
    · intro h
      subst h
      rfl
  simpa [Matrix.mul_apply, Matrix.transpose_apply, heq] using hsum.symm.trans hQQT

private theorem blockSubmatrix_stationarityMatrix_eq {Q : Matrix (Fin r) (Fin r) ℝ}
    (I J : Finset (Fin r)) {k : ℕ} (eI : Fin k ≃ I) (eJ : Fin k ≃ J)
    (hIJ_col : ∀ i ∉ I, ∀ j ∈ J, Q i j = 0) (c d : Fin k) :
    stationarityMatrix (Q.submatrix (fun a ↦ (eI a).1) (fun b ↦ (eJ b).1)) c d =
      stationarityMatrix Q (eJ c).1 (eJ d).1 := by
  simp only [stationarityMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, entrywiseCube_apply]
  symm
  rw [← Finset.sum_sdiff (Finset.subset_univ I)]
  have hzero : ∑ i ∈ Finset.univ \ I, Q i (eJ c).1 * (Q i (eJ d).1) ^ 3 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hIJ_col i (Finset.mem_sdiff.mp hi).2 (eJ c).1 (eJ c).2, zero_mul]
  rw [hzero, zero_add, ← Finset.sum_coe_sort I]
  exact (Equiv.sum_comp eI fun i : I ↦ Q i.1 (eJ c).1 * (Q i.1 (eJ d).1) ^ 3).symm

private theorem blockSubmatrix_stationarityMatrix_isSymm {Q : Matrix (Fin r) (Fin r) ℝ}
    (hA : (stationarityMatrix Q).IsSymm)
    (I J : Finset (Fin r)) {k : ℕ} (eI : Fin k ≃ I) (eJ : Fin k ≃ J)
    (hIJ_col : ∀ i ∉ I, ∀ j ∈ J, Q i j = 0) :
    (stationarityMatrix (Q.submatrix (fun a ↦ (eI a).1) (fun b ↦ (eJ b).1))).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro a b
  rw [blockSubmatrix_stationarityMatrix_eq I J eI eJ hIJ_col b a,
    blockSubmatrix_stationarityMatrix_eq I J eI eJ hIJ_col a b, hA.apply]

/-- Singleton block peeling: when $Q \in \mathrm{O}(r)$ is stationary and $q_{i_0 j_0}^2 = 1$,
row $i_0$ and column $j_0$ vanish away from $(i_0, j_0)$, and deleting row $i_0$ and column $j_0$
produces a stationary orthogonal matrix $Q' \in \mathrm{O}(r - 1)$. -/
theorem singleton_block_peel {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    {i₀ j₀ : Fin r} (hunit : (Q i₀ j₀) ^ 2 = 1)
    (eI : {i : Fin r // i ≠ i₀} ≃ Fin (r - 1))
    (eJ : {j : Fin r // j ≠ j₀} ≃ Fin (r - 1)) :
    (∀ l : Fin r, l ≠ j₀ → Q i₀ l = 0) ∧
      (∀ k : Fin r, k ≠ i₀ → Q k j₀ = 0) ∧
      Q.submatrix (fun a ↦ (eI.symm a).1) (fun b ↦ (eJ.symm b).1) ∈
        Matrix.orthogonalGroup (Fin (r - 1)) ℝ ∧
      (stationarityMatrix
        (Q.submatrix (fun a ↦ (eI.symm a).1) (fun b ↦ (eJ.symm b).1))).IsSymm := by
  refine ⟨fun l hl ↦ row_eq_zero_of_sq_eq_one hQ hunit hl,
    fun k hk ↦ col_eq_zero_of_sq_eq_one hQ hunit hk, ?_, ?_⟩
  · let I := Finset.univ.erase i₀
    let J := Finset.univ.erase j₀
    let fI : Fin (r - 1) ≃ I :=
      { toFun := fun a ↦ ⟨(eI.symm a).1, Finset.mem_erase.mpr ⟨(eI.symm a).2, Finset.mem_univ _⟩⟩
        invFun := fun i ↦ eI ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
        left_inv := fun a ↦ by simp
        right_inv := fun i ↦ by simp }
    let fJ : Fin (r - 1) ≃ J :=
      { toFun := fun b ↦ ⟨(eJ.symm b).1, Finset.mem_erase.mpr ⟨(eJ.symm b).2, Finset.mem_univ _⟩⟩
        invFun := fun j ↦ eJ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun b ↦ by simp
        right_inv := fun j ↦ by simp }
    have hIJ_row : ∀ i ∈ I, ∀ j ∉ J, Q i j = 0 := by
      intro i hi j hj
      have hj' : j = j₀ := by
        by_contra hne
        exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      subst hj'
      exact col_eq_zero_of_sq_eq_one hQ hunit (Finset.mem_erase.mp hi).1
    exact blockSubmatrix_mem_orthogonalGroup hQ I J fI fJ hIJ_row
  · let I := Finset.univ.erase i₀
    let J := Finset.univ.erase j₀
    let fI : Fin (r - 1) ≃ I :=
      { toFun := fun a ↦ ⟨(eI.symm a).1, Finset.mem_erase.mpr ⟨(eI.symm a).2, Finset.mem_univ _⟩⟩
        invFun := fun i ↦ eI ⟨i.1, (Finset.mem_erase.mp i.2).1⟩
        left_inv := fun a ↦ by simp
        right_inv := fun i ↦ by simp }
    let fJ : Fin (r - 1) ≃ J :=
      { toFun := fun b ↦ ⟨(eJ.symm b).1, Finset.mem_erase.mpr ⟨(eJ.symm b).2, Finset.mem_univ _⟩⟩
        invFun := fun j ↦ eJ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun b ↦ by simp
        right_inv := fun j ↦ by simp }
    have hIJ_col : ∀ i ∉ I, ∀ j ∈ J, Q i j = 0 := by
      intro i hi j hj
      have hi' : i = i₀ := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      subst hi'
      exact row_eq_zero_of_sq_eq_one hQ hunit (Finset.mem_erase.mp hj).1
    exact blockSubmatrix_stationarityMatrix_isSymm hA I J fI fJ hIJ_col

/-- Finset of rows of $Q$ whose entries all satisfy $q_{ij}^2 < 1$. -/
noncomputable def nonUnitRows (Q : Matrix (Fin r) (Fin r) ℝ) : Finset (Fin r) :=
  @Finset.filter (Fin r) (fun i ↦ ∀ j : Fin r, (Q i j) ^ 2 < 1) (Classical.decPred _) Finset.univ

/-- Membership characterization for `nonUnitRows`. -/
@[simp, grind =]
theorem mem_nonUnitRows_iff {Q : Matrix (Fin r) (Fin r) ℝ} {i : Fin r} :
    i ∈ nonUnitRows Q ↔ ∀ j : Fin r, (Q i j) ^ 2 < 1 := by
  simp [nonUnitRows]

/-- Finset of columns of $Q$ whose entries all satisfy $q_{ij}^2 < 1$. -/
noncomputable def nonUnitCols (Q : Matrix (Fin r) (Fin r) ℝ) : Finset (Fin r) :=
  @Finset.filter (Fin r) (fun j ↦ ∀ i : Fin r, (Q i j) ^ 2 < 1) (Classical.decPred _) Finset.univ

/-- Membership characterization for `nonUnitCols`. -/
@[simp, grind =]
theorem mem_nonUnitCols_iff {Q : Matrix (Fin r) (Fin r) ℝ} {j : Fin r} :
    j ∈ nonUnitCols Q ↔ ∀ i : Fin r, (Q i j) ^ 2 < 1 := by
  simp [nonUnitCols]

private theorem sq_le_one_of_orth {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (i j : Fin r) : (Q i j) ^ 2 ≤ 1 := by
  simpa [entrywiseSq_apply] using
    le_one_of_mem_doublyStochastic (entrywiseSq_mem_doublyStochastic hQ) (i := i) (j := j)

private theorem notMem_nonUnitRows_iff {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {i : Fin r} :
    i ∉ nonUnitRows Q ↔ ∃ j : Fin r, (Q i j) ^ 2 = 1 := by
  rw [mem_nonUnitRows_iff]
  push Not
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, le_antisymm (sq_le_one_of_orth hQ i j) hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.ge⟩

private theorem notMem_nonUnitCols_iff {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {j : Fin r} :
    j ∉ nonUnitCols Q ↔ ∃ i : Fin r, (Q i j) ^ 2 = 1 := by
  rw [mem_nonUnitCols_iff]
  push Not
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, le_antisymm (sq_le_one_of_orth hQ i j) hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.ge⟩

/-- If $Q \in \mathrm{O}(r)$ is not a signed permutation, then `nonUnitRows Q` is nonempty. -/
theorem nonUnitRows_nonempty {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hnot : ¬ IsSignedPermutation Q) :
    (nonUnitRows Q).Nonempty := by
  have hex : ∃ i : Fin r, ∀ j : Fin r, (Q i j) ^ 2 ≠ 1 := by
    have h := (isSignedPermutation_iff_forall_exists_sq_eq_one hQ).not.mp hnot
    push Not at h
    exact h
  rcases hex with ⟨i, hi⟩
  refine ⟨i, mem_nonUnitRows_iff.mpr fun j ↦ ?_⟩
  exact lt_of_le_of_ne (sq_le_one_of_orth hQ i j) (hi j)

/-- For $Q \in \mathrm{O}(r)$, the number of non-unit rows equals the number of non-unit
columns. -/
theorem card_nonUnitRows_eq_card_nonUnitCols {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    (nonUnitRows Q).card = (nonUnitCols Q).card := by
  have hcompl :
      (Finset.univ \ nonUnitRows Q).card = (Finset.univ \ nonUnitCols Q).card := by
    let f : ∀ i ∈ Finset.univ \ nonUnitRows Q, Fin r := fun i hi ↦
      Classical.choose ((notMem_nonUnitRows_iff hQ).mp (Finset.mem_sdiff.mp hi).2)
    have hf_spec : ∀ (i : Fin r) (hi : i ∈ Finset.univ \ nonUnitRows Q),
        (Q i (f i hi)) ^ 2 = 1 := fun i hi ↦
      Classical.choose_spec ((notMem_nonUnitRows_iff hQ).mp (Finset.mem_sdiff.mp hi).2)
    refine Finset.card_bij f (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hfeq ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, (notMem_nonUnitCols_iff hQ).mpr ⟨i, hf_spec i hi⟩⟩
    · by_contra hne
      have h0 : Q i₂ (f i₂ hi₂) = 0 := by
        rw [← hfeq]
        exact col_eq_zero_of_sq_eq_one hQ (hf_spec i₁ hi₁) (Ne.symm hne)
      have h1 := hf_spec i₂ hi₂
      rw [h0] at h1
      norm_num at h1
    · rcases (notMem_nonUnitCols_iff hQ).mp (Finset.mem_sdiff.mp hj).2 with ⟨i, hi1⟩
      have hi_mem : i ∈ Finset.univ \ nonUnitRows Q :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (notMem_nonUnitRows_iff hQ).mpr ⟨j, hi1⟩⟩
      refine ⟨i, hi_mem, ?_⟩
      by_contra hne
      have h0 : Q i (f i hi_mem) = 0 := row_eq_zero_of_sq_eq_one hQ hi1 hne
      have h1 := hf_spec i hi_mem
      rw [h0] at h1
      norm_num at h1
  have hr1 : (Finset.univ \ nonUnitRows Q).card + (nonUnitRows Q).card = r := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nonUnitRows Q))
  have hr2 : (Finset.univ \ nonUnitCols Q).card + (nonUnitCols Q).card = r := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (nonUnitCols Q))
  omega

private theorem entry_eq_zero_of_mem_nonUnitRows_notMem_nonUnitCols
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    {i j : Fin r} (hi : i ∈ nonUnitRows Q) (hj : j ∉ nonUnitCols Q) : Q i j = 0 := by
  rcases (notMem_nonUnitCols_iff hQ).mp hj with ⟨i₀, hi₀⟩
  have hne : i ≠ i₀ := by
    intro heq
    subst heq
    have hlt := mem_nonUnitRows_iff.mp hi j
    linarith
  exact col_eq_zero_of_sq_eq_one hQ hi₀ hne

private theorem entry_eq_zero_of_notMem_nonUnitRows_mem_nonUnitCols
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    {i j : Fin r} (hi : i ∉ nonUnitRows Q) (hj : j ∈ nonUnitCols Q) : Q i j = 0 := by
  rcases (notMem_nonUnitRows_iff hQ).mp hi with ⟨j₀, hj₀⟩
  have hne : j ≠ j₀ := by
    intro heq
    subst heq
    have hlt := mem_nonUnitCols_iff.mp hj i
    linarith
  exact row_eq_zero_of_sq_eq_one hQ hj₀ hne

/-- Orthogonality of the restricted non-unit block $Q''$ of $Q \in \mathrm{O}(r)$. -/
theorem nonUnitBlock_mem_orthogonalGroup {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) {k : ℕ}
    (eI : Fin k ≃ nonUnitRows Q) (eJ : Fin k ≃ nonUnitCols Q) :
    Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1) ∈
      Matrix.orthogonalGroup (Fin k) ℝ :=
  blockSubmatrix_mem_orthogonalGroup hQ (nonUnitRows Q) (nonUnitCols Q) eI eJ
    fun _ hi _ hj ↦ entry_eq_zero_of_mem_nonUnitRows_notMem_nonUnitCols hQ hi hj

/-- Stationarity of the restricted non-unit block $Q''$ when $Q \in \mathrm{O}(r)$ is
stationary. -/
theorem nonUnitBlock_stationarityMatrix_isSymm {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    {k : ℕ} (eI : Fin k ≃ nonUnitRows Q) (eJ : Fin k ≃ nonUnitCols Q) :
    (stationarityMatrix (Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1))).IsSymm :=
  blockSubmatrix_stationarityMatrix_isSymm hA (nonUnitRows Q) (nonUnitCols Q) eI eJ
    fun _ hi _ hj ↦ entry_eq_zero_of_notMem_nonUnitRows_mem_nonUnitCols hQ hi hj

/-- Every squared entry of the restricted non-unit block $Q''$ is strictly below $1$. -/
theorem nonUnitBlock_sq_lt_one (Q : Matrix (Fin r) (Fin r) ℝ)
    {k : ℕ} (eI : Fin k ≃ nonUnitRows Q) (eJ : Fin k ≃ nonUnitCols Q) (c d : Fin k) :
    (Q.submatrix (fun a ↦ (eI a).1) (fun b ↦ (eJ b).1) c d) ^ 2 < 1 :=
  mem_nonUnitRows_iff.mp (eI c).2 (eJ d).1

/-- When $Q \in \mathrm{O}(r)$ is not a signed permutation, the non-unit block has size at
least $2$. -/
theorem two_le_card_nonUnitRows {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hnot : ¬ IsSignedPermutation Q) :
    2 ≤ (nonUnitRows Q).card := by
  have hpos : 1 ≤ (nonUnitRows Q).card := (nonUnitRows_nonempty hQ hnot).card_pos
  by_contra! hlt
  have hcard1 : (nonUnitRows Q).card = 1 := by omega
  have hcard_eq : (nonUnitRows Q).card = (nonUnitCols Q).card :=
    card_nonUnitRows_eq_card_nonUnitCols hQ
  let eI : Fin 1 ≃ nonUnitRows Q := (finCongr hcard1.symm).trans (nonUnitRows Q).equivFin.symm
  let eJ : Fin 1 ≃ nonUnitCols Q :=
    (finCongr (hcard1.symm.trans hcard_eq)).trans (nonUnitCols Q).equivFin.symm
  let Q'' := Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1)
  have hQ'' : Q'' ∈ Matrix.orthogonalGroup (Fin 1) ℝ :=
    nonUnitBlock_mem_orthogonalGroup hQ eI eJ
  have hsq1 : (Q'' 0 0) ^ 2 = 1 := by
    simpa [Fin.sum_univ_one] using row_sum_sq_eq_one_of_orth hQ'' 0
  have hsq_lt : (Q'' 0 0) ^ 2 < 1 := nonUnitBlock_sq_lt_one Q eI eJ 0 0
  linarith

/-- Zero-extension of a $k \times k$ matrix $\Omega''$ supported on $J \times J$ via an
enumeration $e_J : \mathrm{Fin}\,k \simeq J$. -/
def blockLift (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    (Ω'' : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b ↦
    if ha : a ∈ J then
      if hb : b ∈ J then Ω'' (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩) else 0
    else 0

/-- Unfolding identity for `blockLift`. -/
theorem blockLift_def (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    (Ω'' : Matrix (Fin k) (Fin k) ℝ) :
    blockLift J eJ Ω'' =
      Matrix.of fun a b ↦
        if ha : a ∈ J then
          if hb : b ∈ J then Ω'' (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩) else 0
        else 0 :=
  rfl

/-- Entrywise evaluation of `blockLift`. -/
theorem blockLift_apply (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    (Ω'' : Matrix (Fin k) (Fin k) ℝ) (a b : Fin r) :
    blockLift J eJ Ω'' a b =
      if ha : a ∈ J then
        if hb : b ∈ J then Ω'' (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩) else 0
      else 0 :=
  rfl

/-- Evaluating `blockLift` on indices in $J$ recovers $\Omega''$. -/
@[simp]
theorem blockLift_apply_equiv (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    (Ω'' : Matrix (Fin k) (Fin k) ℝ) (c d : Fin k) :
    blockLift J eJ Ω'' (eJ c).1 (eJ d).1 = Ω'' c d := by
  simp [blockLift_apply, (eJ c).2, (eJ d).2]

/-- Zero-extension preserves skew-symmetry. -/
theorem isSkewSymm_blockLift (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    {Ω'' : Matrix (Fin k) (Fin k) ℝ} (hΩ'' : IsSkewSymm Ω'') :
    IsSkewSymm (blockLift J eJ Ω'') := by
  rw [IsSkewSymm.ext_iff]
  intro a b
  rw [blockLift_apply, blockLift_apply]
  split_ifs with hb ha ha'
  · exact hΩ''.apply (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  · simp
  · simp
  · simp

/-- Zero-extension preserves nonvanishing. -/
theorem blockLift_ne_zero (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    {Ω'' : Matrix (Fin k) (Fin k) ℝ} (hΩ'' : Ω'' ≠ 0) :
    blockLift J eJ Ω'' ≠ 0 := by
  have hex : ∃ c d : Fin k, Ω'' c d ≠ 0 := by
    by_contra! hall
    exact hΩ'' (Matrix.ext fun c d ↦ hall c d)
  rcases hex with ⟨c, d, hcd⟩
  intro hzero
  have hval := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M (eJ c).1 (eJ d).1) hzero
  simp only [blockLift_apply_equiv, Matrix.zero_apply] at hval
  exact hcd hval

/-- Zero-extension preserves matrix rank. -/
theorem rank_blockLift (J : Finset (Fin r)) {k : ℕ} (eJ : Fin k ≃ J)
    (Ω'' : Matrix (Fin k) (Fin k) ℝ) :
    (blockLift J eJ Ω'').rank = Ω''.rank := by
  let extLin : (Fin k → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun u a ↦ if ha : a ∈ J then u (eJ.symm ⟨a, ha⟩) else 0
      map_add' := fun u v ↦ by
        ext a
        by_cases ha : a ∈ J <;> simp [ha]
      map_smul' := fun s u ↦ by
        ext a
        by_cases ha : a ∈ J <;> simp [ha] }
  let resLin : (Fin r → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v c ↦ v (eJ c).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hre : ∀ u : Fin k → ℝ, resLin (extLin u) = u := by
    intro u
    ext c
    simp [resLin, extLin, (eJ c).2]
  have he_inj : Function.Injective extLin := fun u₁ u₂ h ↦ by
    have h' := congrArg resLin h
    simpa [hre] using h'
  have hr_top : LinearMap.range resLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    exact ⟨extLin u, hre u⟩
  have hcomp : (blockLift J eJ Ω'').mulVecLin = extLin.comp (Ω''.mulVecLin.comp resLin) := by
    apply LinearMap.ext
    intro v
    ext a
    rw [Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec]
    by_cases ha : a ∈ J
    · have hsum :
          ∑ b : Fin r, blockLift J eJ Ω'' a b * v b =
            ∑ d : Fin k, Ω'' (eJ.symm ⟨a, ha⟩) d * v (eJ d).1 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ J)]
        have hzero : ∑ b ∈ Finset.univ \ J, blockLift J eJ Ω'' a b * v b = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb_not : b ∉ J := (Finset.mem_sdiff.mp hb).2
          simp [blockLift_apply, ha, hb_not]
        rw [hzero, zero_add, ← Finset.sum_coe_sort J]
        refine (Equiv.sum_comp eJ fun b : J ↦ blockLift J eJ Ω'' a b.1 * v b.1).symm.trans ?_
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [blockLift_apply, ha, (eJ d).2]
      simpa [dotProduct, extLin, resLin, ha, Matrix.mulVec] using hsum
    · have hsum : ∑ b : Fin r, blockLift J eJ Ω'' a b * v b = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [blockLift_apply, ha]
      simpa [dotProduct, extLin, ha] using hsum
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ hr_top]
  exact (Submodule.equivMapOfInjective extLin he_inj
    (LinearMap.range Ω''.mulVecLin)).finrank_eq.symm

/-- Under block decoupling on $I \times J$, zero-extension preserves the Riemannian Hessian:
$\mathcal{H}_Q(\mathrm{lift}(\Omega'')) = \mathcal{H}_{Q''}(\Omega'')$. -/
theorem riemannianHessian_blockLift {Q : Matrix (Fin r) (Fin r) ℝ}
    (I J : Finset (Fin r)) {k : ℕ} (eI : Fin k ≃ I) (eJ : Fin k ≃ J)
    (hIJ_col : ∀ i ∉ I, ∀ j ∈ J, Q i j = 0)
    (Ω'' : Matrix (Fin k) (Fin k) ℝ) :
    riemannianHessian Q (blockLift J eJ Ω'') =
      riemannianHessian (Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1)) Ω'' := by
  let Q'' := Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1)
  let Ω := blockLift J eJ Ω''
  have hQΩ_notJ : ∀ a b : Fin r, b ∉ J → (Q * Ω) a b = 0 := by
    intro a b hb
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [Ω, blockLift_apply, hb]
  have hQΩ_notI : ∀ a b : Fin r, a ∉ I → b ∈ J → (Q * Ω) a b = 0 := by
    intro a b ha hb
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ J
    · rw [hIJ_col a ha x hx, zero_mul]
    · simp [Ω, blockLift_apply, hx]
  have hQΩ_mem : ∀ c d : Fin k, (Q * Ω) (eI c).1 (eJ d).1 = (Q'' * Ω'') c d := by
    intro c d
    rw [Matrix.mul_apply, ← Finset.sum_sdiff (Finset.subset_univ J)]
    have hzero : ∑ x ∈ Finset.univ \ J, Q (eI c).1 x * Ω x (eJ d).1 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_not : x ∉ J := (Finset.mem_sdiff.mp hx).2
      simp [Ω, blockLift_apply, hx_not]
    rw [hzero, zero_add, ← Finset.sum_coe_sort J]
    refine (Equiv.sum_comp eJ fun x : J ↦ Q (eI c).1 x.1 * Ω x.1 (eJ d).1).symm.trans ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Q'', Ω]
  have hsum_sq :
      ∑ a : Fin r, ∑ b : Fin r, (Q a b) ^ 2 * (Q * Ω) a b ^ 2 =
        ∑ c : Fin k, ∑ d : Fin k, (Q'' c d) ^ 2 * (Q'' * Ω'') c d ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I)]
    have houter : ∑ a ∈ Finset.univ \ I, ∑ b : Fin r, (Q a b) ^ 2 * (Q * Ω) a b ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have ha_not : a ∉ I := (Finset.mem_sdiff.mp ha).2
      by_cases hb : b ∈ J
      · rw [hQΩ_notI a b ha_not hb]
        simp
      · rw [hQΩ_notJ a b hb]
        simp
    rw [houter, zero_add, ← Finset.sum_coe_sort I]
    refine (Equiv.sum_comp eI fun a : I ↦
      ∑ b : Fin r, (Q a.1 b) ^ 2 * (Q * Ω) a.1 b ^ 2).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ J)]
    have hinner : ∑ b ∈ Finset.univ \ J, (Q (eI c).1 b) ^ 2 * (Q * Ω) (eI c).1 b ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [hQΩ_notJ (eI c).1 b (Finset.mem_sdiff.mp hb).2]
      simp
    rw [hinner, zero_add, ← Finset.sum_coe_sort J]
    refine (Equiv.sum_comp eJ fun b : J ↦
      (Q (eI c).1 b.1) ^ 2 * (Q * Ω) (eI c).1 b.1 ^ 2).symm.trans ?_
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hQΩ_mem c d]
    rfl
  have htrace :
      (stationarityMatrix Q * Ωᵀ * Ω).trace = (stationarityMatrix Q'' * Ω''ᵀ * Ω'').trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ J)]
    have ha_zero :
        ∑ a ∈ Finset.univ \ J,
          ∑ x : Fin r, (∑ y : Fin r, stationarityMatrix Q a y * Ω x y) * Ω x a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      have ha_not : a ∉ J := (Finset.mem_sdiff.mp ha).2
      simp [Ω, blockLift_apply, ha_not]
    rw [ha_zero, zero_add, ← Finset.sum_coe_sort J]
    refine (Equiv.sum_comp eJ fun a : J ↦
      ∑ x : Fin r, (∑ y : Fin r, stationarityMatrix Q a.1 y * Ω x y) * Ω x a.1).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ J)]
    have hx_zero :
        ∑ x ∈ Finset.univ \ J,
          (∑ y : Fin r, stationarityMatrix Q (eJ c).1 y * Ω x y) * Ω x (eJ c).1 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_not : x ∉ J := (Finset.mem_sdiff.mp hx).2
      simp [Ω, blockLift_apply, hx_not]
    rw [hx_zero, zero_add, ← Finset.sum_coe_sort J]
    refine (Equiv.sum_comp eJ fun x : J ↦
      (∑ y : Fin r, stationarityMatrix Q (eJ c).1 y * Ω x.1 y) * Ω x.1 (eJ c).1).symm.trans ?_
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    · rw [← Finset.sum_sdiff (Finset.subset_univ J)]
      have hy_zero :
          ∑ y ∈ Finset.univ \ J, stationarityMatrix Q (eJ c).1 y * Ω (eJ d).1 y = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hy_not : y ∉ J := (Finset.mem_sdiff.mp hy).2
        simp [Ω, blockLift_apply, hy_not]
      rw [hy_zero, zero_add, ← Finset.sum_coe_sort J]
      refine (Equiv.sum_comp eJ fun y : J ↦
        stationarityMatrix Q (eJ c).1 y.1 * Ω (eJ d).1 y.1).symm.trans ?_
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← blockSubmatrix_stationarityMatrix_eq I J eI eJ hIJ_col c e]
      simp [Q'', Ω]
    · simp [Ω]
  rw [riemannianHessian_def, riemannianHessian_def, hsum_sq, htrace]

/-- Explicit rank-two skew-symmetric escaping direction for a non-signed-permutation orthogonal
matrix $Q \in \mathrm{O}(r)$ (returning $0$ when $Q \notin \mathrm{O}(r)$ or $Q$ is a signed
permutation). -/
noncomputable def escapingDirection (Q : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  @dite (Matrix (Fin r) (Fin r) ℝ)
    (Q ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ ¬ IsSignedPermutation Q)
    (Classical.propDecidable _)
    (fun h ↦
      let I := nonUnitRows Q
      let J := nonUnitCols Q
      let hcard : I.card = J.card := card_nonUnitRows_eq_card_nonUnitCols h.1
      let hk : 0 < I.card := (nonUnitRows_nonempty h.1 h.2).card_pos
      let eI : Fin I.card ≃ I := I.equivFin.symm
      let eJ : Fin I.card ≃ J := (finCongr hcard).trans J.equivFin.symm
      let Q'' := Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1)
      let hex := Finset.exists_max_image (Finset.univ : Finset (Fin I.card × Fin I.card))
        (fun p ↦ entrywiseSq Q'' p.1 p.2) ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
      let p := Classical.choose hex
      blockLift J eJ (pivotDirection Q'' p.1 p.2))
    (fun _ ↦ 0)

/-- The escaping direction `escapingDirection Q` is always skew-symmetric. -/
theorem isSkewSymm_escapingDirection (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsSkewSymm (escapingDirection Q) := by
  rw [escapingDirection]
  split_ifs with h
  · exact isSkewSymm_blockLift _ _ (isSkewSymm_pivotDirection _ _ _)
  · exact IsSkewSymm.zero

private theorem escapingDirection_props {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hnot : ¬ IsSignedPermutation Q) :
    escapingDirection Q ≠ 0 ∧ (escapingDirection Q).rank = 2 ∧
      ((stationarityMatrix Q).IsSymm → 0 < riemannianHessian Q (escapingDirection Q)) := by
  have hcond : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧ ¬ IsSignedPermutation Q := ⟨hQ, hnot⟩
  rw [escapingDirection, dite_eq_left_of_eq_true (eq_true hcond)]
  dsimp only
  let I := nonUnitRows Q
  let J := nonUnitCols Q
  let hcard : I.card = J.card := card_nonUnitRows_eq_card_nonUnitCols hQ
  let hk : 0 < I.card := (nonUnitRows_nonempty hQ hnot).card_pos
  let eI : Fin I.card ≃ I := I.equivFin.symm
  let eJ : Fin I.card ≃ J := (finCongr hcard).trans J.equivFin.symm
  let Q'' := Q.submatrix (fun c ↦ (eI c).1) (fun d ↦ (eJ d).1)
  let hex := Finset.exists_max_image (Finset.univ : Finset (Fin I.card × Fin I.card))
    (fun p ↦ entrywiseSq Q'' p.1 p.2) ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  let p := Classical.choose hex
  have hQ'' : Q'' ∈ Matrix.orthogonalGroup (Fin I.card) ℝ :=
    nonUnitBlock_mem_orthogonalGroup hQ eI eJ
  have hp : (Q'' p.1 p.2) ^ 2 < 1 := nonUnitBlock_sq_lt_one Q eI eJ p.1 p.2
  refine ⟨blockLift_ne_zero J eJ (pivotDirection_ne_zero hQ'' hp), ?_, fun hA ↦ ?_⟩
  · rw [rank_blockLift J eJ (pivotDirection Q'' p.1 p.2)]
    exact rank_pivotDirection hQ'' hp
  · have hA'' : (stationarityMatrix Q'').IsSymm :=
      nonUnitBlock_stationarityMatrix_isSymm hQ hA eI eJ
    have hmax : ∀ a b : Fin I.card, entrywiseSq Q'' a b ≤ entrywiseSq Q'' p.1 p.2 :=
      fun a b ↦ (Classical.choose_spec hex).2 (a, b) (Finset.mem_univ (a, b))
    have hIJ_col : ∀ i ∉ I, ∀ j ∈ J, Q i j = 0 :=
      fun _ hi _ hj ↦ entry_eq_zero_of_notMem_nonUnitRows_mem_nonUnitCols hQ hi hj
    rw [riemannianHessian_blockLift I J eI eJ hIJ_col (pivotDirection Q'' p.1 p.2)]
    exact riemannianHessian_pivotDirection_pos_of_forall_lt_one hQ'' hA'' hmax hp

/-- When $Q \in \mathrm{O}(r)$ is not a signed permutation, `escapingDirection Q` is nonzero. -/
theorem escapingDirection_ne_zero {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hnot : ¬ IsSignedPermutation Q) :
    escapingDirection Q ≠ 0 :=
  (escapingDirection_props hQ hnot).1

/-- When $Q \in \mathrm{O}(r)$ is not a signed permutation, `escapingDirection Q` has rank $2$. -/
theorem rank_escapingDirection_eq_two {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hnot : ¬ IsSignedPermutation Q) :
    (escapingDirection Q).rank = 2 :=
  (escapingDirection_props hQ hnot).2.1

/-- At any stationary orthogonal matrix $Q \in \mathrm{O}(r)$ that is not a signed permutation,
the Riemannian Hessian is strictly positive in the direction `escapingDirection Q`. -/
theorem riemannianHessian_escapingDirection_pos {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    (hnot : ¬ IsSignedPermutation Q) :
    0 < riemannianHessian Q (escapingDirection Q) :=
  (escapingDirection_props hQ hnot).2.2 hA

/-- Every stationary orthogonal matrix $Q \in \mathrm{O}(r)$ that is not a signed permutation
admits a nonzero rank-two skew-symmetric tangent direction $\Omega$ with strictly positive
Riemannian Hessian $\mathcal{H}_Q(\Omega) > 0$. -/
theorem exists_escaping_direction_of_not_isSignedPermutation {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hA : (stationarityMatrix Q).IsSymm)
    (hnot : ¬ IsSignedPermutation Q) :
    ∃ Ω : Matrix (Fin r) (Fin r) ℝ,
      IsSkewSymm Ω ∧ Ω ≠ 0 ∧ Ω.rank = 2 ∧ 0 < riemannianHessian Q Ω :=
  ⟨escapingDirection Q, isSkewSymm_escapingDirection Q,
    escapingDirection_ne_zero hQ hnot, rank_escapingDirection_eq_two hQ hnot,
    riemannianHessian_escapingDirection_pos hQ hA hnot⟩

end Papers.arxiv_2607_12431
