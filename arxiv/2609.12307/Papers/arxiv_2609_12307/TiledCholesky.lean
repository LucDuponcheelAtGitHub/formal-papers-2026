module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Demmel, Greg Henry, Igor Kozachenko,
   Julien Langou, Xiaoye Sherry Li, Jason Riedy, Jackson Vanover, "How to grade the accuracy of
   the BLAS", arXiv:2609.12307 (v1), https://arxiv.org/abs/2609.12307. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12307.CholeskyBounds
public import Papers.arxiv_2609_12307.Equivalence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tiled Cholesky Factorization and Accuracy Grading (Algorithm 1 and Theorem 2)

Formalization of Algorithm 1 and Theorem 2 (`main_v3_long-version.tex` lines 2669–2848) of Demmel
et al., "How to grade the accuracy of the BLAS" (`arXiv:2609.12307v1`), proved under standard Lean
axioms.

## Main declarations
- **Algorithm 1**: `tileSplitEquiv`, `tileBlock11`, `tileBlock21`, `tileBlock22`, `tileSchurUpdate`,
  `tiledCholesky`, `TiledCholeskyCompletes`, `tiledCholeskySolve`,
  `tiledCholesky_isLowerTriangular`, `tiledCholesky_diag_pos`, and `tiledCholesky_isUnit`.
- **Grade `B` / `A` & `C` Theorem 2**: `rowNorm`, `tiledCholeskyAlpha`,
  `tiledCholesky_entrywise_rowNorm_bound`, `theorem_two_tiledCholesky_gradeB`,
  `theorem_two_tiledCholesky_gradeA`, `l2_opNorm_submatrix_le`, `tiledCholesky_normwise_bound`, and
  `theorem_two_tiledCholesky_gradeC`.

## Source correspondence
- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8
  (`\label{sec:LUQRChol}`), lines 2669–2848: Algorithm 1 and Theorem 2.

## Formalization notes
- Under Grade `C` (`\label{eqn:CholBndC}`, lines 2626 and 2817), the diagonal block base bound
  contributes `O(b² u)` and `maxNorm`-to-spectral conversions contribute factors `b` and `N * b`,
  absorbed in the polynomial factor `f(n)`.
-/

public section

namespace Papers.arxiv_2609_12307
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open FloatingPoint

/-- Order-preserving index equivalence splitting `Fin ((N + 1) * b)` into `Fin b ⊕ Fin (N * b)`. -/
def tileSplitEquiv (N b : ℕ) : Fin b ⊕ Fin (N * b) ≃ Fin ((N + 1) * b) :=
  finSumFinEquiv.trans (finCongr (by ring))
/-- Definitional expansion of `tileSplitEquiv`. -/
theorem tileSplitEquiv_def (N b : ℕ) :
    tileSplitEquiv N b = finSumFinEquiv.trans (finCongr (by ring)) := by rfl
/-- Underlying index of `tileSplitEquiv N b (Sum.inl i)`. -/
@[simp, grind =] theorem val_tileSplitEquiv_inl (N b : ℕ) (i : Fin b) :
    (tileSplitEquiv N b (.inl i)).val = i.val := by simp [tileSplitEquiv_def]
/-- Underlying index of `tileSplitEquiv N b (Sum.inr j)`. -/
@[simp, grind =] theorem val_tileSplitEquiv_inr (N b : ℕ) (j : Fin (N * b)) :
    (tileSplitEquiv N b (.inr j)).val = b + j.val := by simp [tileSplitEquiv_def]
private theorem tileSplitEquiv_strictMono {N b : ℕ} (x y : Fin b ⊕ Fin (N * b)) :
    tileSplitEquiv N b x < tileSplitEquiv N b y ↔ match x, y with
      | .inl i, .inl j => i < j | .inl _, .inr _ => True
      | .inr _, .inl _ => False | .inr i, .inr j => i < j := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [Fin.lt_def, val_tileSplitEquiv_inl,
    val_tileSplitEquiv_inr, add_lt_add_iff_left, iff_true, iff_false, not_lt]
  · exact lt_of_lt_of_le i.isLt (Nat.le_add_right b j.val)
  · exact le_trans (le_of_lt j.isLt) (Nat.le_add_right b i.val)
/-- Top-left `b × b` block `A₁₁` extracted along `tileSplitEquiv N b`. -/
def tileBlock11 {N b : ℕ} (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun i j ↦ A (tileSplitEquiv N b (.inl i)) (tileSplitEquiv N b (.inl j))
/-- Entrywise expansion of `tileBlock11`. -/
@[simp, grind =] theorem tileBlock11_apply {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i j : Fin b) :
    tileBlock11 A i j = A (tileSplitEquiv N b (.inl i)) (tileSplitEquiv N b (.inl j)) := by rfl
/-- Subdiagonal `(N * b) × b` panel `A₂₁` extracted along `tileSplitEquiv N b`. -/
def tileBlock21 {N b : ℕ} (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) :
    Matrix (Fin (N * b)) (Fin b) ℝ :=
  Matrix.of fun i j ↦ A (tileSplitEquiv N b (.inr i)) (tileSplitEquiv N b (.inl j))
/-- Entrywise expansion of `tileBlock21`. -/
@[simp, grind =] theorem tileBlock21_apply {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i : Fin (N * b)) (j : Fin b) :
    tileBlock21 A i j = A (tileSplitEquiv N b (.inr i)) (tileSplitEquiv N b (.inl j)) := by rfl
/-- Trailing `(N * b) × (N * b)` submatrix `A₂₂` extracted along `tileSplitEquiv N b`. -/
def tileBlock22 {N b : ℕ} (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) :
    Matrix (Fin (N * b)) (Fin (N * b)) ℝ :=
  Matrix.of fun i j ↦ A (tileSplitEquiv N b (.inr i)) (tileSplitEquiv N b (.inr j))
/-- Entrywise expansion of `tileBlock22`. -/
@[simp, grind =] theorem tileBlock22_apply {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i j : Fin (N * b)) :
    tileBlock22 A i j = A (tileSplitEquiv N b (.inr i)) (tileSplitEquiv N b (.inr j)) := by rfl
private def assembleLowerTile {N b : ℕ} (L₁₁ : Matrix (Fin b) (Fin b) ℝ)
    (L₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) (L₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) :
    Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ :=
  let e := tileSplitEquiv N b; Matrix.of fun r s ↦ match e.symm r, e.symm s with
    | .inl i, .inl j => L₁₁ i j | .inl _, .inr _ => 0
    | .inr i, .inl j => L₂₁ i j | .inr i, .inr j => L₂₂ i j

/-- Euclidean `ℓ₂` norm of row `i` of a rectangular matrix `M`. -/
noncomputable def rowNorm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) : ℝ :=
  Real.sqrt (∑ k : Fin p, (M i k) ^ 2)
/-- Definitional expansion of `rowNorm`. -/
theorem rowNorm_def {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) :
    rowNorm M i = Real.sqrt (∑ k : Fin p, (M i k) ^ 2) := by rfl
/-- Nonnegativity of `rowNorm M i`. -/
theorem rowNorm_nonneg {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) :
    0 ≤ rowNorm M i := Real.sqrt_nonneg _
/-- Squared `rowNorm M i` equals the diagonal entry `(M * Mᵀ) i i`. -/
theorem rowNorm_sq {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) :
    rowNorm M i ^ 2 = (M * Mᵀ) i i := by
  rw [rowNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (M i k)), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.transpose_apply, sq]
private theorem entryAbs_mul_transpose_le_rowNorm {m n p : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (K : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin n) :
    (Matrix.entryAbs M * Matrix.entryAbs Kᵀ) i j ≤ rowNorm M i * rowNorm K j := by
  have hcs : ((Matrix.entryAbs M * Matrix.entryAbs Kᵀ) i j) ^ 2 ≤
      (∑ k : Fin p, (M i k) ^ 2) * (∑ k : Fin p, (K j k) ^ 2) := by
    simpa only [Matrix.mul_apply, Matrix.entryAbs_apply, Matrix.transpose_apply, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ |M i k|) (fun k ↦ |K j k|)
  have hnn : 0 ≤ (Matrix.entryAbs M * Matrix.entryAbs Kᵀ) i j := by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Matrix.entryAbs_nonneg _ _ _) (Matrix.entryAbs_nonneg _ _ _)
  have h1 := Real.sqrt_le_sqrt hcs; rwa [Real.sqrt_sq hnn, Real.sqrt_mul
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg (M i k)), ← rowNorm_def, ← rowNorm_def] at h1
private theorem abs_mul_transpose_le_rowNorm {m p : ℕ}
    (M : Matrix (Fin m) (Fin p) ℝ) (i j : Fin m) : |(M * Mᵀ) i j| ≤ rowNorm M i * rowNorm M j :=
  (Matrix.entryAbs_apply _ i j).symm.le.trans
    ((Matrix.entryAbs_mul_le M Mᵀ i j).trans (entryAbs_mul_transpose_le_rowNorm M M i j))
private theorem abs_entry_le_rowNorm {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (i : Fin m) (k : Fin p) : |M i k| ≤ rowNorm M i := by
  rw [rowNorm_def, ← Real.sqrt_sq (abs_nonneg (M i k)), sq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (M i j)) (Finset.mem_univ k))
private theorem rowmax_entryAbs_le_rowNorm {m p : ℕ} [NeZero p]
    (M : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) : rowmax (Matrix.entryAbs M) i ≤ rowNorm M i :=
  rowmax_le_iff.mpr fun k ↦ (Matrix.entryAbs_apply M i k).le.trans (abs_entry_le_rowNorm M i k)
private theorem colmax_entryAbs_transpose_le_rowNorm {m p : ℕ} [NeZero p]
    (M : Matrix (Fin m) (Fin p) ℝ) (i : Fin m) : colmax (Matrix.entryAbs Mᵀ) i ≤ rowNorm M i :=
  colmax_le_iff.mpr fun k ↦ by
    rw [Matrix.entryAbs_apply, Matrix.transpose_apply]; exact abs_entry_le_rowNorm M i k
private theorem tileBlock11_isSymm {N b : ℕ}
    {M : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ} (hM : M.IsSymm) :
    (tileBlock11 M).IsSymm := by ext i j; exact congrFun (congrFun hM.eq _) _
private theorem tileBlock22_isSymm {N b : ℕ}
    {M : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ} (hM : M.IsSymm) :
    (tileBlock22 M).IsSymm := by ext i j; exact congrFun (congrFun hM.eq _) _
private theorem isSymm_sub_mul_transpose {m p : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (L : Matrix (Fin m) (Fin p) ℝ) : (M - L * Lᵀ).IsSymm := by
  ext r s; simp only [Matrix.transpose_apply, Matrix.sub_apply, hM.apply s r, Matrix.mul_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
private theorem assembleLowerTile_mul_transpose {N b : ℕ} (L₁₁ : Matrix (Fin b) (Fin b) ℝ)
    (L₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) (L₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) :
    let L := assembleLowerTile L₁₁ L₂₁ L₂₂; let e := tileSplitEquiv N b
    (∀ i j, (L * Lᵀ) (e (.inl i)) (e (.inl j)) = (L₁₁ * L₁₁ᵀ) i j) ∧
      (∀ i j, (L * Lᵀ) (e (.inr i)) (e (.inl j)) = (L₂₁ * L₁₁ᵀ) i j) ∧
      (∀ i j, (L * Lᵀ) (e (.inr i)) (e (.inr j)) = (L₂₁ * L₂₁ᵀ) i j + (L₂₂ * L₂₂ᵀ) i j) := by
  intro L e; refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    (rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type];
     simp [L, e, assembleLowerTile, Matrix.mul_apply])
private theorem rowNorm_assembleLowerTile {N b : ℕ} (L₁₁ : Matrix (Fin b) (Fin b) ℝ)
    (L₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) (L₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) :
    let L := assembleLowerTile L₁₁ L₂₁ L₂₂; let e := tileSplitEquiv N b
    (∀ i, rowNorm L (e (.inl i)) = rowNorm L₁₁ i) ∧ (∀ i, rowNorm L₂₁ i ≤ rowNorm L (e (.inr i))) ∧
      (∀ i, rowNorm L₂₂ i ≤ rowNorm L (e (.inr i))) := by
  intro L e; obtain ⟨h11, -, h22⟩ := assembleLowerTile_mul_transpose L₁₁ L₂₁ L₂₂
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsq := h11 i i; rw [← rowNorm_sq, ← rowNorm_sq] at hsq
    nlinarith [rowNorm_nonneg L (e (.inl i)), rowNorm_nonneg L₁₁ i]
  · have hsq := h22 i i; rw [← rowNorm_sq, ← rowNorm_sq, ← rowNorm_sq] at hsq
    nlinarith [sq_nonneg (rowNorm L₂₂ i), rowNorm_nonneg L₂₁ i, rowNorm_nonneg L (e (.inr i))]
  · have hsq := h22 i i; rw [← rowNorm_sq, ← rowNorm_sq, ← rowNorm_sq] at hsq
    nlinarith [sq_nonneg (rowNorm L₂₁ i), rowNorm_nonneg L₂₂ i, rowNorm_nonneg L (e (.inr i))]

/-- Inductive error-growth sequence `α₀ = 0`, `α_{k+1} = (1 + 2 u) α_k + β` for tiled Cholesky. -/
def tiledCholeskyAlpha (u β : ℝ) : ℕ → ℝ
  | 0 => 0 | k + 1 => (1 + 2 * u) * tiledCholeskyAlpha u β k + β
/-- Base value `tiledCholeskyAlpha u β 0 = 0`. -/
@[simp, grind =] theorem tiledCholeskyAlpha_zero (u β : ℝ) : tiledCholeskyAlpha u β 0 = 0 := by rfl
/-- Step recurrence of `tiledCholeskyAlpha`. -/
@[simp, grind =] theorem tiledCholeskyAlpha_succ (u β : ℝ) (k : ℕ) :
    tiledCholeskyAlpha u β (k + 1) = (1 + 2 * u) * tiledCholeskyAlpha u β k + β := by rfl
/-- Nonnegativity of `tiledCholeskyAlpha u β k` for `0 ≤ u` and `0 ≤ β`. -/
theorem tiledCholeskyAlpha_nonneg {u β : ℝ} (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    ∀ k : ℕ, 0 ≤ tiledCholeskyAlpha u β k
  | 0 => le_rfl
  | k + 1 => add_nonneg (mul_nonneg (by linarith) (tiledCholeskyAlpha_nonneg hu hβ k)) hβ
private theorem tiledCholeskyAlpha_le_mul_pow {u β : ℝ} (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    ∀ k : ℕ, tiledCholeskyAlpha u β k ≤ (k : ℝ) * (1 + 2 * u) ^ k * β
  | 0 => by simp
  | k + 1 => by
    have ih := tiledCholeskyAlpha_le_mul_pow hu hβ k
    have hpow : 1 ≤ (1 + 2 * u) ^ (k + 1) := one_le_pow₀ (by linarith)
    exact (add_le_add (mul_le_mul_of_nonneg_left ih (by linarith))
      ((one_mul β).symm.le.trans (mul_le_mul_of_nonneg_right hpow hβ))).trans_eq
      (by rw [pow_succ]; push_cast; ring)
/-- Linear growth bound `tiledCholeskyAlpha u β k ≤ 2 * k * β` when `2 * k * u ≤ 1 / 2`. -/
theorem tiledCholeskyAlpha_le_two_mul {u β : ℝ} (hu : 0 ≤ u) (hβ : 0 ≤ β) {k : ℕ}
    (hku : 2 * (k : ℝ) * u ≤ 1 / 2) : tiledCholeskyAlpha u β k ≤ 2 * (k : ℝ) * β := by
  have hgam := one_add_pow_sub_one_le_two_mul (n := k) (u := 2 * u) (by linarith) (by linarith)
  exact (tiledCholeskyAlpha_le_mul_pow hu hβ k).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : (1 + 2 * u) ^ k ≤ 2) (Nat.cast_nonneg k))
    hβ).trans_eq (by ring))

private def injProj {m p : ℕ} (f : Fin p → Fin m) : Matrix (Fin p) (Fin m) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ).submatrix f id
private theorem l2_opNorm_injProj_le {m p : ℕ} {f : Fin p → Fin m} (hf : Function.Injective f) :
    ‖injProj f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  change ‖(injProj f).toEuclideanLin u‖ ≤ ‖u‖
  have hact : (injProj f).toEuclideanLin u = WithLp.toLp 2 (fun i : Fin p ↦ u.ofLp (f i)) := by
    apply WithLp.ofLp_injective 2; ext i; change ((injProj f) *ᵥ u.ofLp) i = u.ofLp (f i)
    simp [injProj, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hact, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using
    (Finset.sum_le_univ_sum_of_nonneg fun r : Fin m ↦ sq_nonneg ‖u.ofLp r‖ :
      ∑ r ∈ Finset.univ.map ⟨f, hf⟩, ‖u.ofLp r‖ ^ 2 ≤ ∑ r : Fin m, ‖u.ofLp r‖ ^ 2)
private theorem l2_opNorm_mul3_le {m n p q : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin q) ℝ) (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) :
    ‖A * B * C‖ ≤ ‖B‖ :=
  (Matrix.l2_opNorm_mul _ C).trans ((mul_le_mul ((Matrix.l2_opNorm_mul A B).trans
    ((mul_le_mul_of_nonneg_right hA (norm_nonneg B)).trans_eq (one_mul _))) hC (norm_nonneg _)
    (norm_nonneg _)).trans_eq (mul_one _))
/-- Submatrix extraction along injective row/column maps does not increase `ℓ₂` operator norm. -/
theorem l2_opNorm_submatrix_le {m n p q : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {f : Fin p → Fin m} {g : Fin q → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖M.submatrix f g‖ ≤ ‖M‖ := by
  have heq : M.submatrix f g = injProj f * M * (injProj g)ᵀ := by
    ext i l; simp [injProj, Matrix.mul_apply, Matrix.one_apply]
  exact heq ▸ l2_opNorm_mul3_le _ M _ (l2_opNorm_injProj_le hf)
    ((Matrix.l2_opNorm_transpose _).le.trans (l2_opNorm_injProj_le hg))
private theorem l2_opNorm_assembleLowerTile_blocks {N b : ℕ} (L₁₁ : Matrix (Fin b) (Fin b) ℝ)
    (L₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) (L₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) :
    let L := assembleLowerTile L₁₁ L₂₁ L₂₂; ‖L₁₁‖ ≤ ‖L‖ ∧ ‖L₂₁‖ ≤ ‖L‖ ∧ ‖L₂₂‖ ≤ ‖L‖ := by
  intro L; let e := tileSplitEquiv N b
  have hinl : Function.Injective (e ∘ Sum.inl) := e.injective.comp Sum.inl_injective
  have hinr : Function.Injective (e ∘ Sum.inr) := e.injective.comp Sum.inr_injective
  have h11 : L₁₁ = L.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := by ext; simp [L, e, assembleLowerTile]
  have h21 : L₂₁ = L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) := by ext; simp [L, e, assembleLowerTile]
  have h22 : L₂₂ = L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) := by ext; simp [L, e, assembleLowerTile]
  exact ⟨h11 ▸ l2_opNorm_submatrix_le L hinl hinl, h21 ▸ l2_opNorm_submatrix_le L hinr hinl,
    h22 ▸ l2_opNorm_submatrix_le L hinr hinr⟩
private theorem l2_opNorm_symm_tileBlocks_le {N b : ℕ}
    (X : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (hX : X.IsSymm) :
    ‖X‖ ≤ ‖tileBlock11 X‖ + 2 * ‖tileBlock21 X‖ + ‖tileBlock22 X‖ := by
  let e := tileSplitEquiv N b; let E₁ := injProj (e ∘ Sum.inl); let E₂ := injProj (e ∘ Sum.inr)
  have hE1 : ‖E₁‖ ≤ 1 := l2_opNorm_injProj_le (e.injective.comp Sum.inl_injective)
  have hE2 : ‖E₂‖ ≤ 1 := l2_opNorm_injProj_le (e.injective.comp Sum.inr_injective)
  have hE1T : ‖E₁ᵀ‖ ≤ 1 := (Matrix.l2_opNorm_transpose _).le.trans hE1
  have hE2T : ‖E₂ᵀ‖ ≤ 1 := (Matrix.l2_opNorm_transpose _).le.trans hE2
  have hsym : ∀ i j, X (e (.inl i)) (e (.inr j)) = X (e (.inr j)) (e (.inl i)) :=
    fun i j ↦ hX.apply (e (.inr j)) (e (.inl i))
  have hdecomp : X = E₁ᵀ * tileBlock11 X * E₁ + E₂ᵀ * tileBlock21 X * E₁ +
      E₁ᵀ * (tileBlock21 X)ᵀ * E₂ + E₂ᵀ * tileBlock22 X * E₂ := by
    ext r s; obtain ⟨x, rfl⟩ := e.surjective r; obtain ⟨y, rfl⟩ := e.surjective s
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, E₁, E₂, injProj,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Function.comp_apply, e.injective.eq_iff]
    rcases x with i | i <;> rcases y with j | j <;> simp [e, hsym]
  have hb3 := (l2_opNorm_mul3_le E₁ᵀ (tileBlock21 X)ᵀ E₂ hE1T hE2).trans_eq
    (Matrix.l2_opNorm_transpose _)
  conv_lhs => rw [hdecomp]
  linarith [l2_opNorm_mul3_le E₁ᵀ (tileBlock11 X) E₁ hE1T hE1,
    l2_opNorm_mul3_le E₂ᵀ (tileBlock21 X) E₁ hE2T hE1, hb3,
    l2_opNorm_mul3_le E₂ᵀ (tileBlock22 X) E₂ hE2T hE2,
    norm_add_le (E₁ᵀ * tileBlock11 X * E₁ + E₂ᵀ * tileBlock21 X * E₁ +
      E₁ᵀ * (tileBlock21 X)ᵀ * E₂) (E₂ᵀ * tileBlock22 X * E₂),
    norm_add_le (E₁ᵀ * tileBlock11 X * E₁ + E₂ᵀ * tileBlock21 X * E₁) (E₁ᵀ * (tileBlock21 X)ᵀ * E₂),
    norm_add_le (E₁ᵀ * tileBlock11 X * E₁) (E₂ᵀ * tileBlock21 X * E₁)]
private theorem l2_opNorm_mul_transpose_self {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖M * Mᵀ‖ = ‖M‖ ^ 2 := by
  rw [show M * Mᵀ = (Mᵀ)ᵀ * Mᵀ by rw [Matrix.transpose_transpose],
    Matrix.l2_opNorm_transpose_mul_self Mᵀ, Matrix.l2_opNorm_transpose]
private theorem rowNorm_le_l2_opNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    rowNorm M i ≤ ‖M‖ := by
  have h1 := Real.sqrt_le_sqrt (show rowNorm M i ^ 2 ≤ ‖M‖ ^ 2 by
    rw [rowNorm_sq]; exact (le_abs_self _).trans
      ((abs_apply_le_l2_opNorm (M * Mᵀ) i i).trans_eq (l2_opNorm_mul_transpose_self M)))
  rwa [Real.sqrt_sq (rowNorm_nonneg M i), Real.sqrt_sq (norm_nonneg M)] at h1
private theorem sqrt_nat_cast_le (m : ℕ) : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (Nat.cast_nonneg m))
  rcases eq_or_ne m 0 with rfl | hne; · simp
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  nlinarith
private theorem l2_opNorm_le_of_maxNorm_le {m n K : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {c : ℝ}
    (hm : (m : ℝ) ≤ (K : ℝ)) (hn : (n : ℝ) ≤ (K : ℝ)) (h : X.maxNorm ≤ c) : ‖X‖ ≤ (K : ℝ) * c := by
  have hrt : Real.sqrt ((m : ℝ) * (n : ℝ)) ≤ (K : ℝ) :=
    (Real.sqrt_le_sqrt (show (m : ℝ) * (n : ℝ) ≤ (K : ℝ) ^ 2 by
      rw [sq]; exact mul_le_mul hm hn (Nat.cast_nonneg n) (Nat.cast_nonneg K))).trans_eq
      (Real.sqrt_sq (Nat.cast_nonneg K))
  exact (l2_opNorm_le_sqrt_mul_maxNorm X).trans
    (mul_le_mul hrt h (Matrix.maxNorm_nonneg X) (Nat.cast_nonneg K))
private theorem maxNorm_mul_le_sq {m p q r : ℕ} (X : Matrix (Fin m) (Fin p) ℝ)
    (Y : Matrix (Fin q) (Fin r) ℝ) {B : ℝ} (hB : 0 ≤ B) (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    X.maxNorm * Y.maxNorm ≤ B ^ 2 :=
  (mul_le_mul ((maxNorm_le_l2_opNorm X).trans hX) ((maxNorm_le_l2_opNorm Y).trans hY)
    (Matrix.maxNorm_nonneg Y) hB).trans_eq (sq B).symm
private theorem combine_tile_norm_bounds {a a₁ a₂ a₃ c₁ c₂ c₃ c s : ℝ} (hs : 0 ≤ s)
    (hsum : a ≤ a₁ + 2 * a₂ + a₃) (h1 : a₁ ≤ c₁ * s) (h2 : a₂ ≤ c₂ * s) (h3 : a₃ ≤ c₃ * s)
    (hc : c₁ + 2 * c₂ + c₃ ≤ c) : a ≤ c * s :=
  (by linarith : a ≤ (c₁ + 2 * c₂ + c₃) * s).trans (mul_le_mul_of_nonneg_right hc hs)
private theorem cond_frac_le_two_mul {κ η d B : ℝ} (hκ : 0 ≤ κ) (hη0 : 0 ≤ η) (hd : 1 ≤ d)
    (hηB : η ≤ B) (hκB : κ * B ≤ 1 / 2) : (κ / (1 - κ * (η / d))) * η ≤ 2 * B * κ := by
  have hdiv_le : η / d ≤ B := (div_le_div₀ (hη0.trans hηB) hηB zero_lt_one hd).trans_eq (div_one B)
  have hden : (1 / 2 : ℝ) ≤ 1 - κ * (η / d) := by linarith [mul_le_mul_of_nonneg_left hdiv_le hκ]
  exact (mul_le_mul ((div_le_div_of_nonneg_left hκ (by norm_num) hden).trans_eq (by ring)) hηB hη0
    (mul_nonneg zero_le_two hκ)).trans_eq (by ring)
private theorem size_u_bounds {N b : ℕ} [NeZero N] [NeZero b] {u : ℝ} (hu : 0 ≤ u)
    (h : (N : ℝ) * ((b : ℝ) + 3) * u ≤ 1 / 4) :
    ((b : ℝ) + 3) * u ≤ 1 / 2 ∧ 2 * (N : ℝ) * u ≤ 1 / 2 ∧
      (((N * b : ℕ) : ℝ) + 3) * u ≤ (N : ℝ) * ((b : ℝ) + 3) * u ∧
      (((N * b : ℕ) : ℝ) + 3) * u ≤ 1 / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hNbu_le : (((N * b : ℕ) : ℝ) + 3) * u ≤ (N : ℝ) * ((b : ℝ) + 3) * u :=
    mul_le_mul_of_nonneg_right (by rw [Nat.cast_mul]; nlinarith) hu
  exact ⟨by nlinarith, by nlinarith, hNbu_le, by linarith⟩

/-! ### Algorithm 1 (`tiledCholesky`) and Theorem 2 (`A`, `B`, `C` Grades) -/
section TiledCholeskyAlgorithmAndBounds
variable (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ)
  (trsm : ∀ {p q : ℕ}, Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin q) ℝ →
    Matrix (Fin p) (Fin q) ℝ)
  (gemm : ∀ {p q r : ℕ}, Matrix (Fin p) (Fin q) ℝ → Matrix (Fin q) (Fin r) ℝ →
    Matrix (Fin p) (Fin r) ℝ)

/-- Lower-triangle-only Schur-complement update `Ahat₂₂` from Algorithm 1 line 5. -/
def tileSchurUpdate {N b : ℕ} (A₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ)
    (Lhat₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) : Matrix (Fin (N * b)) (Fin (N * b)) ℝ :=
  symmetrizeLower (Matrix.of fun i j ↦ flSub (A₂₂ i j) (syrk gemm Lhat₂₁ i j))
/-- Entrywise expansion of `tileSchurUpdate`. -/
@[simp, grind =] theorem tileSchurUpdate_apply {N b : ℕ}
    (A₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) (Lhat₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ)
    (i j : Fin (N * b)) : tileSchurUpdate flSub gemm A₂₂ Lhat₂₁ i j =
      if j ≤ i then flSub (A₂₂ i j) (syrk gemm Lhat₂₁ i j)
      else flSub (A₂₂ j i) (syrk gemm Lhat₂₁ j i) := by simp [tileSchurUpdate]
/-- `tileSchurUpdate` always produces a symmetric matrix. -/
theorem tileSchurUpdate_isSymm {N b : ℕ} (A₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ)
    (Lhat₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) :
    (tileSchurUpdate flSub gemm A₂₂ Lhat₂₁).IsSymm := symmetrizeLower_isSymm _
private theorem schurSub_rounding_error_le {N b : ℕ}
    (M₂₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) (hM22 : M₂₂.IsSymm)
    (Lhat₂₁ : Matrix (Fin (N * b)) (Fin b) ℝ) {u : ℝ} (hu : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    (hflSub : ∀ a c, IsFloatRound u (a - c) (flSub a c)) :
    let P := syrk gemm Lhat₂₁; let Ahat₂₂ := tileSchurUpdate flSub gemm M₂₂ Lhat₂₁
    ∀ i j : Fin (N * b), |Ahat₂₂ i j - (M₂₂ i j - P i j)| ≤ 2 * u * |Ahat₂₂ i j| := by
  intro P Ahat₂₂; have hlow : ∀ i j : Fin (N * b), j ≤ i →
      |Ahat₂₂ i j - (M₂₂ i j - P i j)| ≤ 2 * u * |Ahat₂₂ i j| := fun i j hji ↦ by
    have hAhat : Ahat₂₂ i j = flSub (M₂₂ i j) (P i j) := by simp [Ahat₂₂, P, hji]
    obtain ⟨δ, hδ, hsub⟩ := (isFloatRound_iff _ _ _).mp (hflSub (M₂₂ i j) (P i j))
    have hpos : (1 / 2 : ℝ) ≤ 1 + δ := by linarith [(abs_le.mp hδ).1]
    have hpos0 : 0 < 1 + δ := by linarith
    have hMsubP : M₂₂ i j - P i j = Ahat₂₂ i j * (1 + δ)⁻¹ := by
      rw [hAhat, hsub, mul_inv_cancel_right₀ hpos0.ne']
    have hinv : |1 - (1 + δ)⁻¹| ≤ 2 * u := by
      rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp [hpos0.ne']; ring, abs_div,
        abs_of_pos hpos0]; exact (div_le_div₀ hu hδ (by norm_num) hpos).trans_eq (by ring)
    rw [hMsubP, show Ahat₂₂ i j - Ahat₂₂ i j * (1 + δ)⁻¹ = Ahat₂₂ i j * (1 - (1 + δ)⁻¹) by ring,
      abs_mul, mul_comm |Ahat₂₂ i j|]; exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  intro i j; rcases le_or_gt j i with hji | hij; · exact hlow i j hji
  rw [show Ahat₂₂ i j = Ahat₂₂ j i from (tileSchurUpdate_isSymm flSub gemm M₂₂ Lhat₂₁).apply j i,
    hM22.apply j i, show P i j = P j i from (syrk_isSymm gemm Lhat₂₁).apply j i]
  exact hlow j i hij.le

/-- **Algorithm 1 (`tiledCholesky`)**: right-looking tiled Cholesky factorization with tile `b`. -/
def tiledCholesky : ∀ {N b : ℕ},
    Matrix (Fin (N * b)) (Fin (N * b)) ℝ → Matrix (Fin (N * b)) (Fin (N * b)) ℝ
  | 0, _, _ => 0
  | _ + 1, _, A =>
    let Lhat₁₁ := unblockedCholesky flAdd flSub flMul flDiv flSqrt (tileBlock11 A)
    let Lhat₂₁ := (trsm Lhat₁₁ (tileBlock21 A)ᵀ)ᵀ
    assembleLowerTile Lhat₁₁ Lhat₂₁
      (tiledCholesky (tileSchurUpdate flSub gemm (tileBlock22 A) Lhat₂₁))
/-- Base case `N = 0` of `tiledCholesky`. -/
@[simp, grind =] theorem tiledCholesky_zero {b : ℕ} (A : Matrix (Fin (0 * b)) (Fin (0 * b)) ℝ) :
    tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A = 0 := by rfl
/-- Top-left `(1, 1)` block of `tiledCholesky` at `N + 1`. -/
@[simp, grind =] theorem tiledCholesky_succ_inl_inl {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i j : Fin b) :
    tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
      (tileSplitEquiv N b (.inl i)) (tileSplitEquiv N b (.inl j)) =
      unblockedCholesky flAdd flSub flMul flDiv flSqrt (tileBlock11 A) i j := by
  simp [tiledCholesky, assembleLowerTile]
/-- Top-right `(1, 2)` zero block of `tiledCholesky` at `N + 1`. -/
@[simp, grind =] theorem tiledCholesky_succ_inl_inr {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i : Fin b) (j : Fin (N * b)) :
    tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
      (tileSplitEquiv N b (.inl i)) (tileSplitEquiv N b (.inr j)) = 0 := by
  simp [tiledCholesky, assembleLowerTile]
/-- Subdiagonal `(2, 1)` panel of `tiledCholesky` at `N + 1`. -/
@[simp, grind =] theorem tiledCholesky_succ_inr_inl {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i : Fin (N * b)) (j : Fin b) :
    tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
      (tileSplitEquiv N b (.inr i)) (tileSplitEquiv N b (.inl j)) =
      ((trsm (unblockedCholesky flAdd flSub flMul flDiv flSqrt (tileBlock11 A))
        (tileBlock21 A)ᵀ)ᵀ) i j := by simp [tiledCholesky, assembleLowerTile]
/-- Trailing `(2, 2)` recursive block of `tiledCholesky` at `N + 1`. -/
@[simp, grind =] theorem tiledCholesky_succ_inr_inr {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) (i j : Fin (N * b)) :
    tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
      (tileSplitEquiv N b (.inr i)) (tileSplitEquiv N b (.inr j)) =
      tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm (tileSchurUpdate flSub gemm
        (tileBlock22 A) ((trsm (unblockedCholesky flAdd flSub flMul flDiv flSqrt (tileBlock11 A))
          (tileBlock21 A)ᵀ)ᵀ)) i j := by simp [tiledCholesky, assembleLowerTile]

/-- Completion predicate for `tiledCholesky`: positive radicands on all diagonal blocks. -/
def TiledCholeskyCompletes : ∀ {N b : ℕ}, Matrix (Fin (N * b)) (Fin (N * b)) ℝ → Prop
  | 0, _, _ => True
  | _ + 1, _, A =>
    let Lhat₁₁ := unblockedCholesky flAdd flSub flMul flDiv flSqrt (tileBlock11 A)
    UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt (tileBlock11 A) ∧
      TiledCholeskyCompletes
        (tileSchurUpdate flSub gemm (tileBlock22 A) (trsm Lhat₁₁ (tileBlock21 A)ᵀ)ᵀ)
/-- Base case `N = 0` of `TiledCholeskyCompletes`. -/
@[simp, grind =] theorem tiledCholeskyCompletes_zero {b : ℕ}
    (A : Matrix (Fin (0 * b)) (Fin (0 * b)) ℝ) :
    TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A ↔ True := by rfl
/-- Recursive unfolding of `TiledCholeskyCompletes` at `N + 1`. -/
@[simp, grind =] theorem tiledCholeskyCompletes_succ {N b : ℕ}
    (A : Matrix (Fin ((N + 1) * b)) (Fin ((N + 1) * b)) ℝ) :
    TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A ↔
      UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt (tileBlock11 A) ∧
        TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm (tileSchurUpdate flSub gemm
          (tileBlock22 A) ((trsm (unblockedCholesky flAdd flSub flMul flDiv flSqrt (tileBlock11 A))
            (tileBlock21 A)ᵀ)ᵀ)) := by rfl
/-- **Algorithm 1 linear solver (`tiledCholeskySolve`)**: factors `A` via `tiledCholesky` and
solves via scalar `forwardSubst` and `backSubst`. -/
def tiledCholeskySolve {N b : ℕ} (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ)
    (rhs : Fin (N * b) → ℝ) : Fin (N * b) → ℝ :=
  let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
  backSubst flAdd flSub flMul flDiv Lhatᵀ (forwardSubst flAdd flSub flMul flDiv Lhat rhs)
/-- Definitional expansion of `tiledCholeskySolve`. -/
theorem tiledCholeskySolve_def {N b : ℕ} (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ)
    (rhs : Fin (N * b) → ℝ) : tiledCholeskySolve flAdd flSub flMul flDiv flSqrt trsm gemm A rhs =
      let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
      backSubst flAdd flSub flMul flDiv Lhatᵀ
        (forwardSubst flAdd flSub flMul flDiv Lhat rhs) := by rfl

/-- `tiledCholesky` unconditionally produces a lower triangular matrix. -/
theorem tiledCholesky_isLowerTriangular : ∀ {N b : ℕ} (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ),
    (tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A).IsLowerTriangular
  | 0, _, _ => fun _ _ _ ↦ rfl
  | N + 1, b, A => by
    intro r s hrs; obtain ⟨x, rfl⟩ := (tileSplitEquiv N b).surjective r
    obtain ⟨y, rfl⟩ := (tileSplitEquiv N b).surjective s
    have hrs' : tileSplitEquiv N b x < tileSplitEquiv N b y := hrs
    rw [tileSplitEquiv_strictMono] at hrs'; rcases x with i | i <;> rcases y with j | j
    · exact (tiledCholesky_succ_inl_inl flAdd flSub flMul flDiv flSqrt trsm gemm A i j).trans
        (unblockedCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt _ hrs')
    · exact tiledCholesky_succ_inl_inr flAdd flSub flMul flDiv flSqrt trsm gemm A i j
    · exact False.elim hrs'
    · exact (tiledCholesky_succ_inr_inr flAdd flSub flMul flDiv flSqrt trsm gemm A i j).trans
        (tiledCholesky_isLowerTriangular _ hrs')
/-- Under completion and `u < 1`, every diagonal entry of `tiledCholesky` is strictly positive. -/
theorem tiledCholesky_diag_pos {u : ℝ} (hu1 : u < 1)
    (hflSqrt : ∀ x, 0 < x → IsFloatRound u (Real.sqrt x) (flSqrt x)) :
    ∀ {N b : ℕ} (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ),
      TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A →
      ∀ r : Fin (N * b), 0 < tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A r r
  | 0, _, _, _, r => Fin.elim0 (Fin.cast (Nat.zero_mul _) r)
  | N + 1, b, A, hcomp, r => by
    rw [tiledCholeskyCompletes_succ] at hcomp; obtain ⟨hcomp11, hcomp22⟩ := hcomp
    obtain ⟨x, rfl⟩ := (tileSplitEquiv N b).surjective r; rcases x with i | i
    · rw [tiledCholesky_succ_inl_inl]
      exact unblockedCholesky_diag_pos flAdd flSub flMul flDiv flSqrt _ hu1 hflSqrt hcomp11 i
    · rw [tiledCholesky_succ_inr_inr]; exact tiledCholesky_diag_pos hu1 hflSqrt _ hcomp22 i
/-- Under completion and `u < 1`, `tiledCholesky` returns an invertible matrix. -/
theorem tiledCholesky_isUnit {N b : ℕ} (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) {u : ℝ}
    (hu1 : u < 1) (hflSqrt : ∀ x, 0 < x → IsFloatRound u (Real.sqrt x) (flSqrt x))
    (hcomp : TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A) :
    IsUnit (tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _
    (tiledCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt trsm gemm A)]
  exact (Finset.prod_ne_zero_iff.mpr fun r _ ↦
    (tiledCholesky_diag_pos flAdd flSub flMul flDiv flSqrt trsm gemm hu1 hflSqrt A hcomp r
      ).ne').isUnit
private theorem tiledCholeskySolve_backward_errors {N b : ℕ}
    (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) (rhs : Fin (N * b) → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hNbu : (((N * b : ℕ) : ℝ) + 3) * u ≤ 1 / 2)
  (ha : ∀ x y, IsFloatRound u (x + y) (flAdd x y)) (hs : ∀ x y, IsFloatRound u (x - y) (flSub x y))
  (hm : ∀ x y, IsFloatRound u (x * y) (flMul x y)) (hq : ∀ x, 0 < x → IsFloatRound u √x (flSqrt x))
    (hd : ∀ x y, y ≠ 0 → IsFloatRound u (x / y) (flDiv x y))
    (hcomp : TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A) :
    let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
    let yhat := forwardSubst flAdd flSub flMul flDiv Lhat rhs
    let xhat := tiledCholeskySolve flAdd flSub flMul flDiv flSqrt trsm gemm A rhs
    ∃ ΔL₁ ΔL₂ : Matrix (Fin (N * b)) (Fin (N * b)) ℝ,
      (Lhat + ΔL₁) *ᵥ yhat = rhs ∧ (Lhatᵀ + ΔL₂) *ᵥ xhat = yhat ∧
      (∀ i j, |ΔL₁ i j| ≤ 2 * (((N * b : ℕ) : ℝ) + 2) * u * |Lhat i j|) ∧
      (∀ i j, |ΔL₂ i j| ≤ 2 * (((N * b : ℕ) : ℝ) + 2) * u * |Lhatᵀ i j|) := by
  intro Lhat yhat xhat
  have h3 : (3 : ℝ) ≤ ((N * b : ℕ) : ℝ) + 3 := by exact_mod_cast (show 3 ≤ N * b + 3 by omega)
  have hu1 : u < 1 := by nlinarith
  have hLtri := tiledCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt trsm gemm A
  have hLdiag : ∀ r, Lhat r r ≠ 0 := fun r ↦
    (tiledCholesky_diag_pos flAdd flSub flMul flDiv flSqrt trsm gemm hu1 hq A hcomp r).ne'
  obtain ⟨ΔL₁, hs1, hb1⟩ := forwardSubst_backward_error flAdd flSub flMul flDiv Lhat rhs
    hLtri hLdiag hu hNbu ha hs hm hd
  obtain ⟨ΔL₂, hs2, hb2⟩ := backSubst_backward_error flAdd flSub flMul flDiv Lhatᵀ yhat
    (fun r s hrs ↦ hLtri hrs) hLdiag hu hNbu ha hs hm hd
  exact ⟨ΔL₁, ΔL₂, hs1, hs2, hb1, hb2⟩
private theorem hu_from_hbu {b : ℕ} {u : ℝ} (hbu : ((b : ℝ) + 3) * u ≤ 1 / 2) :
    u ≤ 1 / 2 ∧ u < 1 := by
  have h3b : (3 : ℝ) ≤ (b : ℝ) + 3 := by exact_mod_cast (show 3 ≤ b + 3 by omega)
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Core inductive factor-residual bound for Grade `B` tiled Cholesky**: every entry `(r, s)` of
`M - Lhat * Lhatᵀ` is bounded by `tiledCholeskyAlpha u β N * (rowNorm Lhat r * rowNorm Lhat s)`. -/
theorem tiledCholesky_entrywise_rowNorm_bound {b : ℕ} [NeZero b] {u eps gB fB : ℝ}
    (hu : 0 ≤ u) (heps : 0 ≤ eps) (hbu : ((b : ℝ) + 3) * u ≤ 1 / 2) (hgB : 0 ≤ gB) (hfB : 0 ≤ fB)
  (ha : ∀ x y, IsFloatRound u (x + y) (flAdd x y)) (hs : ∀ x y, IsFloatRound u (x - y) (flSub x y))
  (hm : ∀ x y, IsFloatRound u (x * y) (flMul x y)) (hq : ∀ x, 0 < x → IsFloatRound u √x (flSqrt x))
    (hd : ∀ x y, y ≠ 0 → IsFloatRound u (x / y) (flDiv x y)) :
    let β := 2 * ((b : ℝ) + 3) * u + (gB + fB) * eps
    ∀ {N : ℕ} (M : Matrix (Fin (N * b)) (Fin (N * b)) ℝ), M.IsSymm →
      (∀ {m : ℕ}, m ≤ N * b → ∀ (L : Matrix (Fin b) (Fin b) ℝ) (B : Matrix (Fin b) (Fin m) ℝ),
        L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeB gB eps L B (trsm L B)) →
      (∀ {m : ℕ}, m ≤ N * b → ∀ (X : Matrix (Fin m) (Fin b) ℝ),
        IsGemmGradeB fB eps X Xᵀ (gemm X Xᵀ)) →
      TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm M →
      let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm M
      ∀ r s : Fin (N * b), |(M - Lhat * Lhatᵀ) r s| ≤
        tiledCholeskyAlpha u β N * (rowNorm Lhat r * rowNorm Lhat s) := by
  intro β N; have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  obtain ⟨hu2, hu1⟩ := hu_from_hbu hbu
  induction N with
  | zero => intro M _ _ _ _ _ r; exact Fin.elim0 (Fin.cast (Nat.zero_mul _) r)
  | succ N ih =>
    intro M hMsymm htrsm hgemm hcomp Lhat
    rw [tiledCholeskyCompletes_succ] at hcomp; obtain ⟨hcomp11, hcomp22⟩ := hcomp
    let e := tileSplitEquiv N b; let M₁₁ := tileBlock11 M; let M₂₁ := tileBlock21 M
    let M₂₂ := tileBlock22 M; let Lhat₁₁ := unblockedCholesky flAdd flSub flMul flDiv flSqrt M₁₁
    let Lhat₂₁ := (trsm Lhat₁₁ M₂₁ᵀ)ᵀ; let Ahat₂₂ := tileSchurUpdate flSub gemm M₂₂ Lhat₂₁
    let Lhat₂₂ := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm Ahat₂₂
    have hLhat_eq : Lhat = assembleLowerTile Lhat₁₁ Lhat₂₁ Lhat₂₂ := rfl
    obtain ⟨hmul11, hmul21, hmul22⟩ := assembleLowerTile_mul_transpose Lhat₁₁ Lhat₂₁ Lhat₂₂
    obtain ⟨hnorm11, hnorm21, hnorm22⟩ := rowNorm_assembleLowerTile Lhat₁₁ Lhat₂₁ Lhat₂₂
    rw [← hLhat_eq] at hmul11 hmul21 hmul22 hnorm11 hnorm21 hnorm22
    have hα_nn : 0 ≤ tiledCholeskyAlpha u β N := tiledCholeskyAlpha_nonneg hu hβ_nn N
    have hα_ge : β ≤ tiledCholeskyAlpha u β (N + 1) := by rw [tiledCholeskyAlpha_succ]; nlinarith
    have hm_le : N * b ≤ (N + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ N)
    have hbnd11 : ∀ i j : Fin b, |(M - Lhat * Lhatᵀ) (e (.inl i)) (e (.inl j))| ≤
        tiledCholeskyAlpha u β (N + 1) * (rowNorm Lhat (e (.inl i)) * rowNorm Lhat (e (.inl j))) :=
      fun i j ↦ by
      have herr11 := unblockedCholesky_entrywise_error flAdd flSub flMul flDiv flSqrt M₁₁
        (tileBlock11_isSymm hMsymm) hu hbu ha hs hm hd hq hcomp11 i j
      have hsub : (M - Lhat * Lhatᵀ) (e (.inl i)) (e (.inl j)) = -(Lhat₁₁ * Lhat₁₁ᵀ - M₁₁) i j := by
        rw [Matrix.sub_apply, Matrix.sub_apply, hmul11 i j]; simp only [e, M₁₁, tileBlock11_apply]
        ring
      have hc : 2 * ((b : ℝ) + 3) * u ≤ tiledCholeskyAlpha u β (N + 1) := by
        dsimp only [β] at hα_ge; nlinarith
      rw [hsub, abs_neg, hnorm11 i, hnorm11 j]; exact (herr11.trans (mul_le_mul_of_nonneg_left
        (entryAbs_mul_transpose_le_rowNorm Lhat₁₁ Lhat₁₁ i j) (by positivity))).trans
        (mul_le_mul_of_nonneg_right hc (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)))
    have hbnd21 : ∀ (i : Fin (N * b)) (j : Fin b),
        |(M - Lhat * Lhatᵀ) (e (.inr i)) (e (.inl j))| ≤ tiledCholeskyAlpha u β (N + 1) *
          (rowNorm Lhat (e (.inr i)) * rowNorm Lhat (e (.inl j))) := fun i j ↦ by
      have htr := (isTrsmGradeB_iff gB eps Lhat₁₁ M₂₁ᵀ (trsm Lhat₁₁ M₂₁ᵀ)).mp (htrsm hm_le Lhat₁₁
        M₂₁ᵀ (unblockedCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt M₁₁) fun k ↦
          (unblockedCholesky_diag_pos flAdd flSub flMul flDiv flSqrt M₁₁ hu1 hq hcomp11 k).ne') j i
      have hres_eq : (M - Lhat * Lhatᵀ) (e (.inr i)) (e (.inl j)) =
          trsmResidual Lhat₁₁ M₂₁ᵀ (trsm Lhat₁₁ M₂₁ᵀ) j i := by
        rw [Matrix.sub_apply, hmul21 i j, trsmResidual_apply]
        simp only [e, M₂₁, tileBlock21_apply, Lhat₂₁, Matrix.mul_apply, Matrix.transpose_apply]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hrm : rowmax (Matrix.entryAbs Lhat₁₁) j ≤ rowNorm Lhat (e (.inl j)) := by
        rw [hnorm11 j]; exact rowmax_entryAbs_le_rowNorm Lhat₁₁ j
      have hcm : colmax (Matrix.entryAbs (trsm Lhat₁₁ M₂₁ᵀ)) i ≤ rowNorm Lhat (e (.inr i)) := by
        have h1 := colmax_entryAbs_transpose_le_rowNorm Lhat₂₁ i
        rw [show Lhat₂₁ᵀ = trsm Lhat₁₁ M₂₁ᵀ from Matrix.transpose_transpose _] at h1
        exact h1.trans (hnorm21 i)
      have hc : gB * eps ≤ tiledCholeskyAlpha u β (N + 1) := by dsimp only [β] at hα_ge; nlinarith
      rw [hres_eq]; exact ((htr.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hrm hcm (colmax_entryAbs_nonneg _ _) (rowNorm_nonneg _ _))
        (mul_nonneg hgB heps))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hc (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)))
    have hbnd22 : ∀ i j : Fin (N * b), |(M - Lhat * Lhatᵀ) (e (.inr i)) (e (.inr j))| ≤
        tiledCholeskyAlpha u β (N + 1) *
          (rowNorm Lhat (e (.inr i)) * rowNorm Lhat (e (.inr j))) := by
      have hIH := ih Ahat₂₂ (tileSchurUpdate_isSymm flSub gemm M₂₂ Lhat₂₁)
        (fun hm' ↦ htrsm (le_trans hm' hm_le)) (fun hm' ↦ hgemm (le_trans hm' hm_le)) hcomp22
      have hsyrk := (syrk_error_bounds gemm Lhat₂₁).2.1 (hgemm hm_le Lhat₂₁)
      have hschur := schurSub_rounding_error_le flSub gemm M₂₂ (tileBlock22_isSymm hMsymm) Lhat₂₁
        hu hu2 hs; let P := syrk gemm Lhat₂₁; intro i j
      have hAhat_abs : |Ahat₂₂ i j| ≤ (tiledCholeskyAlpha u β N + 1) *
          (rowNorm Lhat (e (.inr i)) * rowNorm Lhat (e (.inr j))) := by
        have htri : |Ahat₂₂ i j| ≤
            |(Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) i j| + |(Lhat₂₂ * Lhat₂₂ᵀ) i j| := by
          rw [show Ahat₂₂ i j = (Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) i j + (Lhat₂₂ * Lhat₂₂ᵀ) i j by
            simp [Matrix.sub_apply]]; exact abs_add_le _ _
        exact ((by linarith [htri, hIH i j, abs_mul_transpose_le_rowNorm Lhat₂₂ i j] :
          |Ahat₂₂ i j| ≤ (tiledCholeskyAlpha u β N + 1) * (rowNorm Lhat₂₂ i * rowNorm Lhat₂₂ j))
          ).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hnorm22 i) (hnorm22 j)
            (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)) (by linarith))
      have hP_err : |P i j - (Lhat₂₁ * Lhat₂₁ᵀ) i j| ≤
          fB * eps * (rowNorm Lhat (e (.inr i)) * rowNorm Lhat (e (.inr j))) :=
        (hsyrk i j).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul ((rowmax_entryAbs_le_rowNorm Lhat₂₁ i).trans (hnorm21 i))
            ((colmax_entryAbs_transpose_le_rowNorm Lhat₂₁ j).trans (hnorm21 j))
            (colmax_entryAbs_nonneg _ _) (rowNorm_nonneg _ _)) (mul_nonneg hfB heps))
      have hIH_ij : |(Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) i j| ≤ tiledCholeskyAlpha u β N *
          (rowNorm Lhat (e (.inr i)) * rowNorm Lhat (e (.inr j))) :=
        (hIH i j).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hnorm22 i) (hnorm22 j) (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)) hα_nn)
      have hdecomp : (M - Lhat * Lhatᵀ) (e (.inr i)) (e (.inr j)) =
          (Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) i j - (Ahat₂₂ i j - (M₂₂ i j - P i j)) +
            (P i j - (Lhat₂₁ * Lhat₂₁ᵀ) i j) := by
        rw [Matrix.sub_apply, Matrix.sub_apply, hmul22 i j]; simp only [e, M₂₂, tileBlock22_apply]
        ring
      have h3 := (hschur i j).trans (mul_le_mul_of_nonneg_left hAhat_abs (by positivity))
      have hc : tiledCholeskyAlpha u β N + 2 * u * (tiledCholeskyAlpha u β N + 1) + fB * eps ≤
          tiledCholeskyAlpha u β (N + 1) := by
        rw [tiledCholeskyAlpha_succ]; dsimp only [β]; nlinarith
      rw [hdecomp]; exact ((by
        linarith [abs_add_le ((Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) i j - (Ahat₂₂ i j - (M₂₂ i j - P i j)))
          (P i j - (Lhat₂₁ * Lhat₂₁ᵀ) i j), abs_sub ((Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) i j)
          (Ahat₂₂ i j - (M₂₂ i j - P i j))] : _ ≤ (tiledCholeskyAlpha u β N +
          2 * u * (tiledCholeskyAlpha u β N + 1) + fB * eps) *
          (rowNorm Lhat (e (.inr i)) * rowNorm Lhat (e (.inr j))))).trans
        (mul_le_mul_of_nonneg_right hc (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)))
    intro r s; obtain ⟨xr, rfl⟩ := e.surjective r; obtain ⟨xs, rfl⟩ := e.surjective s
    rcases xr with i | i <;> rcases xs with j | j
    · exact hbnd11 i j
    · rw [(isSymm_sub_mul_transpose hMsymm Lhat).apply (e (.inr j)) (e (.inl i)),
        mul_comm (rowNorm Lhat (e (.inl i)))]; exact hbnd21 j i
    · exact hbnd21 i j
    · exact hbnd22 i j

/-- **Tiled Cholesky (Grade `B` BLAS → Grade `A` Cholesky, `eqn:CholBndA`)**: Grade `B` panel
updates suffice for Grade `A` entrywise backward and `cholScaled A` forward solve bounds. -/
theorem theorem_two_tiledCholesky_gradeB {N b : ℕ} [NeZero N] [NeZero b]
    (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) (hA : A.PosDef) (x rhs : Fin (N * b) → ℝ)
    (hAx : A *ᵥ x = rhs) (hrhs : rhs ≠ 0) {u eps gB fB : ℝ}
    (hu : 0 ≤ u) (heps : 0 ≤ eps) (hgB : 0 ≤ gB) (hfB : 0 ≤ fB)
  (ha : ∀ x y, IsFloatRound u (x + y) (flAdd x y)) (hs : ∀ x y, IsFloatRound u (x - y) (flSub x y))
  (hm : ∀ x y, IsFloatRound u (x * y) (flMul x y)) (hq : ∀ x, 0 < x → IsFloatRound u √x (flSqrt x))
    (hd : ∀ x y, y ≠ 0 → IsFloatRound u (x / y) (flDiv x y))
    (htrsm : ∀ {m : ℕ}, m ≤ N * b → ∀ (L : Matrix (Fin b) (Fin b) ℝ) (B : Matrix (Fin b) (Fin m) ℝ),
      L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeB gB eps L B (trsm L B))
    (hgemm : ∀ {m : ℕ}, m ≤ N * b → ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      IsGemmGradeB fB eps X Xᵀ (gemm X Xᵀ))
    (hcomp : TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A)
    (hcondH : (cholScaled A).l2CondNumber *
      (16 * ((N * b : ℕ) : ℝ) * (N : ℝ) * (2 * ((b : ℝ) + 3) * u + (gB + fB) * eps)) ≤ 1 / 2) :
    let β := 2 * ((b : ℝ) + 3) * u + (gB + fB) * eps
    let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
    let xhat := tiledCholeskySolve flAdd flSub flMul flDiv flSqrt trsm gemm A rhs
    let E := Lhat * Lhatᵀ - A; let D := cholDiag A; let H := cholScaled A
    (∀ r s, |E r s| ≤ 4 * (N : ℝ) * β * Real.sqrt (A r r * A s s)) ∧
      ‖WithLp.toLp 2 (D *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (D *ᵥ x)‖ ≤
        32 * ((N * b : ℕ) : ℝ) * (N : ℝ) * β * H.l2CondNumber := by
  intro β Lhat xhat E D H
  let instNb : NeZero (N * b) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne b)⟩
  have hNb1 : (1 : ℝ) ≤ ((N * b : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero instNb.out
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hkH_ge : 1 ≤ H.l2CondNumber := Matrix.one_le_l2CondNumber (cholScaled_posDef hA).isUnit
  have hNβ_le : (N : ℝ) * β ≤ 1 / 32 := by
    have h1 : 16 * (N : ℝ) * β ≤ 16 * ((N * b : ℕ) : ℝ) * (N : ℝ) * β := by
      linarith [mul_le_mul_of_nonneg_right hNb1 (mul_nonneg (Nat.cast_nonneg N) hβ_nn)]
    have h2 := mul_le_mul hkH_ge h1 (by positivity) (le_trans zero_le_one hkH_ge)
    change H.l2CondNumber * (16 * ((N * b : ℕ) : ℝ) * (N : ℝ) * β) ≤ 1 / 2 at hcondH; linarith
  have hNbu_quarter : (N : ℝ) * ((b : ℝ) + 3) * u ≤ 1 / 4 := by
    have : 2 * ((b : ℝ) + 3) * u ≤ β := by dsimp only [β]; nlinarith
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨hbu, h2Nu, hNbu_le, hNbu⟩ := size_u_bounds hu hNbu_quarter
  have hraw := tiledCholesky_entrywise_rowNorm_bound flAdd flSub flMul flDiv flSqrt trsm gemm
    hu heps hbu hgB hfB ha hs hm hq hd A (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) htrsm
    hgemm hcomp
  let α := tiledCholeskyAlpha u β N
  have hα_le : α ≤ 2 * (N : ℝ) * β := tiledCholeskyAlpha_le_two_mul hu hβ_nn h2Nu
  have hdiag_le : ∀ r, (Lhat * Lhatᵀ) r r ≤ 2 * A r r := fun r ↦ by
    have h1 := (abs_le.mp (hraw r r)).1
    rw [Matrix.sub_apply, show rowNorm Lhat r * rowNorm Lhat r = (Lhat * Lhatᵀ) r r by
      rw [← sq, rowNorm_sq]] at h1
    nlinarith [show 0 ≤ (Lhat * Lhatᵀ) r r by rw [← rowNorm_sq]; positivity]
  have hrow_prod : ∀ r s, rowNorm Lhat r * rowNorm Lhat s ≤ 2 * Real.sqrt (A r r * A s s) :=
    fun r s ↦ by
    have h1 := Real.sqrt_le_sqrt (show (rowNorm Lhat r * rowNorm Lhat s) ^ 2 ≤
        (2 * Real.sqrt (A r r * A s s)) ^ 2 by
      rw [mul_pow, rowNorm_sq, rowNorm_sq, mul_pow,
        Real.sq_sqrt (mul_nonneg (hA.diag_pos (i := r)).le (hA.diag_pos (i := s)).le)]
      exact (mul_le_mul (hdiag_le r) (hdiag_le s)
        (by rw [← rowNorm_sq]; positivity) (by linarith [hA.diag_pos (i := r)])).trans_eq (by ring))
    rwa [Real.sqrt_sq (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)),
      Real.sqrt_sq (mul_nonneg zero_le_two (Real.sqrt_nonneg _))] at h1
  have hE_A : ∀ r s, |E r s| ≤ 4 * (N : ℝ) * β * Real.sqrt (A r r * A s s) := fun r s ↦ by
    have hr := hraw r s
    rw [show (A - Lhat * Lhatᵀ) r s = -E r s by simp [E, Matrix.sub_apply], abs_neg] at hr
    exact (hr.trans (mul_le_mul hα_le (hrow_prod r s)
      (mul_nonneg (rowNorm_nonneg _ _) (rowNorm_nonneg _ _)) (by positivity))).trans_eq (by ring)
  obtain ⟨ΔL₁, ΔL₂, hsolve1, hsolve2, hbnd1, hbnd2⟩ := tiledCholeskySolve_backward_errors flAdd
    flSub flMul flDiv flSqrt trsm gemm A rhs hu hNbu ha hs hm hq hd hcomp
  let η₁ := 4 * (N : ℝ) * β; let γ₂ := 2 * (((N * b : ℕ) : ℝ) + 2) * u
  let η_A := η₁ + 2 * (2 * γ₂ + γ₂ ^ 2); have hγ₂_nn : 0 ≤ γ₂ := by dsimp only [γ₂]; positivity
  have hγ₂_le : γ₂ ≤ (N : ℝ) * β := by
    have h1 : (((N * b : ℕ) : ℝ) + 2) * u ≤ (N : ℝ) * ((b : ℝ) + 3) * u :=
      (mul_le_mul_of_nonneg_right (by linarith) hu).trans hNbu_le
    have h2 : 2 * ((b : ℝ) + 3) * u ≤ β := by dsimp only [β]; nlinarith
    dsimp only [γ₂]; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hnηA_le : ((N * b : ℕ) : ℝ) * η_A ≤ 16 * ((N * b : ℕ) : ℝ) * (N : ℝ) * β :=
    (mul_le_mul_of_nonneg_left (show η_A ≤ 16 * (N : ℝ) * β by dsimp only [η_A, η₁]; nlinarith)
      (by positivity)).trans_eq (by ring)
  have hH_ge1 : 1 ≤ ‖H‖ := one_le_l2_opNorm_cholScaled hA
  have hcondH_lt : H.l2CondNumber * (((N * b : ℕ) : ℝ) * η_A) < ‖H‖ :=
    ((mul_le_mul_of_nonneg_left hnηA_le H.l2CondNumber_nonneg).trans hcondH).trans_lt (by linarith)
  have hη₁_nn : 0 ≤ η₁ := by dsimp only [η₁]; positivity
  have hnηA_nn : 0 ≤ ((N * b : ℕ) : ℝ) * η_A := by dsimp only [η_A, η₁]; positivity
  refine ⟨hE_A, ((chol_solve_bndA_of_diag_bound hA hAx hrhs hsolve1 hsolve2 hη₁_nn zero_le_two
    hγ₂_nn hE_A hdiag_le hbnd1 hbnd2 hcondH_lt).trans (cond_frac_le_two_mul H.l2CondNumber_nonneg
      hnηA_nn hH_ge1 hnηA_le hcondH)).trans_eq ?_⟩; generalize H.l2CondNumber = κ; ring

/-- **Tiled Cholesky (Grade `A` BLAS → Grade `A` Cholesky, `eqn:CholBndA`)**: deduced from
`theorem_two_tiledCholesky_gradeB` via `IsTrsmGradeA.isTrsmGradeB` & `IsGemmGradeA.isGemmGradeB`. -/
theorem theorem_two_tiledCholesky_gradeA {N b : ℕ} [NeZero N] [NeZero b]
    (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) (hA : A.PosDef) (x rhs : Fin (N * b) → ℝ)
    (hAx : A *ᵥ x = rhs) (hrhs : rhs ≠ 0) {u eps gA fA : ℝ}
    (hu : 0 ≤ u) (heps : 0 ≤ eps) (hgA : 0 ≤ gA) (hfA : 0 ≤ fA)
  (ha : ∀ x y, IsFloatRound u (x + y) (flAdd x y)) (hs : ∀ x y, IsFloatRound u (x - y) (flSub x y))
  (hm : ∀ x y, IsFloatRound u (x * y) (flMul x y)) (hq : ∀ x, 0 < x → IsFloatRound u √x (flSqrt x))
    (hd : ∀ x y, y ≠ 0 → IsFloatRound u (x / y) (flDiv x y))
    (htrsm : ∀ {m : ℕ}, m ≤ N * b → ∀ (L : Matrix (Fin b) (Fin b) ℝ) (B : Matrix (Fin b) (Fin m) ℝ),
      L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeA gA eps L B (trsm L B))
    (hgemm : ∀ {m : ℕ}, m ≤ N * b → ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      IsGemmGradeA fA eps X Xᵀ (gemm X Xᵀ))
    (hcomp : TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A)
    (hcondH : (cholScaled A).l2CondNumber * (16 * ((N * b : ℕ) : ℝ) * (N : ℝ) *
      (2 * ((b : ℝ) + 3) * u + ((b : ℝ) * gA + (b : ℝ) * fA) * eps)) ≤ 1 / 2) :
    let β := 2 * ((b : ℝ) + 3) * u + ((b : ℝ) * gA + (b : ℝ) * fA) * eps
    let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
    let xhat := tiledCholeskySolve flAdd flSub flMul flDiv flSqrt trsm gemm A rhs
    let E := Lhat * Lhatᵀ - A; let D := cholDiag A; let H := cholScaled A
    (∀ r s, |E r s| ≤ 4 * (N : ℝ) * β * Real.sqrt (A r r * A s s)) ∧
      ‖WithLp.toLp 2 (D *ᵥ (x - xhat))‖ / ‖WithLp.toLp 2 (D *ᵥ x)‖ ≤
        32 * ((N * b : ℕ) : ℝ) * (N : ℝ) * β * H.l2CondNumber := by
  exact theorem_two_tiledCholesky_gradeB flAdd flSub flMul flDiv flSqrt trsm gemm A hA x rhs hAx
    hrhs hu heps (by positivity) (by positivity) ha hs hm hq hd
    (fun hm' L B htri hdiag ↦ by
      simpa [Fintype.card_fin] using (htrsm hm' L B htri hdiag).isTrsmGradeB hgA heps)
    (fun hm' X ↦ by simpa [Fintype.card_fin] using (hgemm hm' X).isGemmGradeB hfA heps) hcomp hcondH

/-- **Core inductive spectral-norm bound for Grade `C` tiled Cholesky**: on any symmetric `M`
(`N ≤ N_max`), `‖M - Lhat * Lhatᵀ‖ ≤ tiledCholeskyAlpha (√(N_max * b) * u) β_C N * ‖Lhat‖ ^ 2`. -/
theorem tiledCholesky_normwise_bound {N_max b : ℕ} {u eps gC fC : ℝ}
    (hu : 0 ≤ u) (heps : 0 ≤ eps) (hbu : ((b : ℝ) + 3) * u ≤ 1 / 2) (hgC : 0 ≤ gC) (hfC : 0 ≤ fC)
  (ha : ∀ x y, IsFloatRound u (x + y) (flAdd x y)) (hs : ∀ x y, IsFloatRound u (x - y) (flSub x y))
  (hm : ∀ x y, IsFloatRound u (x * y) (flMul x y)) (hq : ∀ x, 0 < x → IsFloatRound u √x (flSqrt x))
    (hd : ∀ x y, y ≠ 0 → IsFloatRound u (x / y) (flDiv x y)) :
    let u_C := Real.sqrt ((N_max * b : ℕ) : ℝ) * u
    let β_C := 4 * ((N_max * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u +
      ((N_max * b : ℕ) : ℝ) * (2 * gC + fC) * eps
    ∀ {N : ℕ}, N ≤ N_max → ∀ (M : Matrix (Fin (N * b)) (Fin (N * b)) ℝ), M.IsSymm →
      (∀ {m : ℕ}, m ≤ N * b → ∀ (L : Matrix (Fin b) (Fin b) ℝ) (B : Matrix (Fin b) (Fin m) ℝ),
        L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeC gC eps L B (trsm L B)) →
      (∀ {m : ℕ}, m ≤ N * b → ∀ (X : Matrix (Fin m) (Fin b) ℝ),
        IsGemmGradeC fC eps X Xᵀ (gemm X Xᵀ)) →
      TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm M →
      let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm M
      ‖M - Lhat * Lhatᵀ‖ ≤ tiledCholeskyAlpha u_C β_C N * ‖Lhat‖ ^ 2 := by
  intro u_C β_C N; have huC_nn : 0 ≤ u_C := by dsimp only [u_C]; positivity
  have hβC_nn : 0 ≤ β_C := by dsimp only [β_C]; positivity
  obtain ⟨hu2, hu1⟩ := hu_from_hbu hbu
  induction N with
  | zero =>
    intro _ M _ _ _ _ Lhat
    have h0 : M - Lhat * Lhatᵀ = 0 := by ext r; exact Fin.elim0 (Fin.cast (Nat.zero_mul _) r)
    rw [h0, norm_zero, tiledCholeskyAlpha_zero, zero_mul]
  | succ N ih =>
    intro hN_max M hMsymm htrsm hgemm hcomp Lhat
    rw [tiledCholeskyCompletes_succ] at hcomp; obtain ⟨hcomp11, hcomp22⟩ := hcomp
    let M₁₁ := tileBlock11 M; let M₂₁ := tileBlock21 M; let M₂₂ := tileBlock22 M
    let Lhat₁₁ := unblockedCholesky flAdd flSub flMul flDiv flSqrt M₁₁
    let Lhat₂₁ := (trsm Lhat₁₁ M₂₁ᵀ)ᵀ; let Ahat₂₂ := tileSchurUpdate flSub gemm M₂₂ Lhat₂₁
    let Lhat₂₂ := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm Ahat₂₂
    have hLhat_eq : Lhat = assembleLowerTile Lhat₁₁ Lhat₂₁ Lhat₂₂ := rfl
    obtain ⟨hmul11, hmul21, hmul22⟩ := assembleLowerTile_mul_transpose Lhat₁₁ Lhat₂₁ Lhat₂₂
    obtain ⟨hL11_le, hL21_le, hL22_le⟩ := l2_opNorm_assembleLowerTile_blocks Lhat₁₁ Lhat₂₁ Lhat₂₂
    rw [← hLhat_eq] at hmul11 hmul21 hmul22 hL11_le hL21_le hL22_le
    have hL11_sq : ‖Lhat₁₁‖ ^ 2 ≤ ‖Lhat‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL11_le 2
    have hL22_sq : ‖Lhat₂₂‖ ^ 2 ≤ ‖Lhat‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL22_le 2
    have hm_le : N * b ≤ (N + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ N)
    have hb_le_max : (b : ℝ) ≤ ((N_max * b : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_trans (Nat.le_add_left b (N * b))
        (by simpa [Nat.succ_mul, add_comm] using Nat.mul_le_mul_right b hN_max)
    have hNb_le_max : ((N * b : ℕ) : ℝ) ≤ ((N_max * b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right b (Nat.le_of_succ_le hN_max)
    have hX11_norm : ‖tileBlock11 (M - Lhat * Lhatᵀ)‖ ≤
        (2 * (b : ℝ) * ((b : ℝ) + 3) * u) * ‖Lhat‖ ^ 2 := by
      have herr11 := unblockedCholesky_entrywise_error flAdd flSub flMul flDiv flSqrt M₁₁
        (tileBlock11_isSymm hMsymm) hu hbu ha hs hm hd hq hcomp11
      have hmax11 : Matrix.maxNorm (tileBlock11 (M - Lhat * Lhatᵀ)) ≤
          2 * ((b : ℝ) + 3) * u * ‖Lhat‖ ^ 2 :=
        (Matrix.maxNorm_le_iff (by positivity)).mpr fun i j ↦ by
          rw [show tileBlock11 (M - Lhat * Lhatᵀ) i j = -(Lhat₁₁ * Lhat₁₁ᵀ - M₁₁) i j by
            simp only [tileBlock11_apply, Matrix.sub_apply, hmul11 i j, M₁₁]; ring, abs_neg]
          exact (herr11 i j).trans (mul_le_mul_of_nonneg_left
            ((entryAbs_mul_transpose_le_rowNorm Lhat₁₁ Lhat₁₁ i j).trans
              ((mul_le_mul (rowNorm_le_l2_opNorm Lhat₁₁ i) (rowNorm_le_l2_opNorm Lhat₁₁ j)
                (rowNorm_nonneg _ _) (norm_nonneg _)).trans (by rw [← sq]; exact hL11_sq)))
            (by positivity))
      exact (l2_opNorm_le_of_maxNorm_le _ le_rfl le_rfl hmax11).trans_eq
        (by generalize ‖Lhat‖ ^ 2 = s; ring)
    have hX21_norm : ‖tileBlock21 (M - Lhat * Lhatᵀ)‖ ≤
        (((N_max * b : ℕ) : ℝ) * gC * eps) * ‖Lhat‖ ^ 2 := by
      have htr := (isTrsmGradeC_iff gC eps Lhat₁₁ M₂₁ᵀ (trsm Lhat₁₁ M₂₁ᵀ)).mp (htrsm hm_le Lhat₁₁
        M₂₁ᵀ (unblockedCholesky_isLowerTriangular flAdd flSub flMul flDiv flSqrt M₁₁) fun k ↦
          (unblockedCholesky_diag_pos flAdd flSub flMul flDiv flSqrt M₁₁ hu1 hq hcomp11 k).ne')
      have heq_tr : (tileBlock21 (M - Lhat * Lhatᵀ))ᵀ =
          trsmResidual Lhat₁₁ M₂₁ᵀ (trsm Lhat₁₁ M₂₁ᵀ) := by
        ext j i; simp only [Matrix.transpose_apply, tileBlock21_apply, Matrix.sub_apply,
          hmul21 i j, trsmResidual_apply, M₂₁, Lhat₂₁, Matrix.mul_apply]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hmax_prod := maxNorm_mul_le_sq Lhat₁₁ (trsm Lhat₁₁ M₂₁ᵀ) (norm_nonneg Lhat) hL11_le
        (by rw [show trsm Lhat₁₁ M₂₁ᵀ = Lhat₂₁ᵀ from (Matrix.transpose_transpose _).symm,
              Matrix.l2_opNorm_transpose]; exact hL21_le)
      rw [← Matrix.l2_opNorm_transpose (tileBlock21 (M - Lhat * Lhatᵀ)), heq_tr]
      exact (l2_opNorm_le_of_maxNorm_le _ hb_le_max hNb_le_max
        (htr.trans (mul_le_mul_of_nonneg_left hmax_prod (mul_nonneg hgC heps)))).trans_eq
        (by generalize ‖Lhat‖ ^ 2 = s; ring)
    have hX22_norm : ‖tileBlock22 (M - Lhat * Lhatᵀ)‖ ≤
        (tiledCholeskyAlpha u_C β_C N + 2 * u_C * (tiledCholeskyAlpha u_C β_C N + 1) +
          ((N_max * b : ℕ) : ℝ) * fC * eps) * ‖Lhat‖ ^ 2 := by
      have hIH := ih (Nat.le_of_succ_le hN_max) Ahat₂₂
        (tileSchurUpdate_isSymm flSub gemm M₂₂ Lhat₂₁)
        (fun hm' ↦ htrsm (le_trans hm' hm_le)) (fun hm' ↦ hgemm (le_trans hm' hm_le)) hcomp22
      have hθ_nn : 0 ≤ tiledCholeskyAlpha u_C β_C N := tiledCholeskyAlpha_nonneg huC_nn hβC_nn N
      let P := syrk gemm Lhat₂₁; let Δsub := Ahat₂₂ - (M₂₂ - P)
      have hΔsub_entry := schurSub_rounding_error_le flSub gemm M₂₂ (tileBlock22_isSymm hMsymm)
        Lhat₂₁ hu hu2 hs
      have hΔsub_norm : ‖Δsub‖ ≤ 2 * u_C * ‖Ahat₂₂‖ :=
        ((@l2_opNorm_le_of_abs_le_mul_abs (N * b) (N * b) Δsub Ahat₂₂ (2 * u)
          (by positivity) fun i j ↦ hΔsub_entry i j).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNb_le_max) (by positivity))
            (norm_nonneg _))).trans_eq (by dsimp only [u_C]; generalize ‖Ahat₂₂‖ = s; ring)
      have hAhat_norm : ‖Ahat₂₂‖ ≤ (tiledCholeskyAlpha u_C β_C N + 1) * ‖Lhat‖ ^ 2 := by
        have htri : ‖Ahat₂₂‖ ≤ ‖Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ‖ + ‖Lhat₂₂ * Lhat₂₂ᵀ‖ := by
          conv_lhs => rw [show Ahat₂₂ = (Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) + Lhat₂₂ * Lhat₂₂ᵀ by abel]
          exact norm_add_le _ _
        exact ((by linarith [htri, hIH, l2_opNorm_mul_transpose_self Lhat₂₂] :
          ‖Ahat₂₂‖ ≤ (tiledCholeskyAlpha u_C β_C N + 1) * ‖Lhat₂₂‖ ^ 2)).trans
          (mul_le_mul_of_nonneg_left hL22_sq (by linarith))
      have hP_norm : ‖P - Lhat₂₁ * Lhat₂₁ᵀ‖ ≤
          (((N_max * b : ℕ) : ℝ) * fC * eps) * ‖Lhat‖ ^ 2 := by
        have hsyrkC := (syrk_error_bounds gemm Lhat₂₁).2.2 (hgemm hm_le Lhat₂₁)
        have hmax_prod := maxNorm_mul_le_sq Lhat₂₁ Lhat₂₁ᵀ (norm_nonneg Lhat) hL21_le
          ((Matrix.l2_opNorm_transpose Lhat₂₁).le.trans hL21_le)
        exact (l2_opNorm_le_of_maxNorm_le _ hNb_le_max hNb_le_max
          (hsyrkC.trans (mul_le_mul_of_nonneg_left hmax_prod (mul_nonneg hfC heps)))).trans_eq
          (by generalize ‖Lhat‖ ^ 2 = s; ring)
      have hdecomp : tileBlock22 (M - Lhat * Lhatᵀ) =
          (Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) - Δsub + (P - Lhat₂₁ * Lhat₂₁ᵀ) := by
        ext i j; simp only [tileBlock22_apply, Matrix.sub_apply, Matrix.add_apply,
          hmul22 i j, Δsub, M₂₂]; ring
      have ht1 := norm_add_le ((Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) - Δsub) (P - Lhat₂₁ * Lhat₂₁ᵀ)
      have ht2 := norm_sub_le (Ahat₂₂ - Lhat₂₂ * Lhat₂₂ᵀ) Δsub
      have hIH_L := hIH.trans (mul_le_mul_of_nonneg_left hL22_sq hθ_nn)
      have hΔ_L : ‖Δsub‖ ≤ (2 * u_C * (tiledCholeskyAlpha u_C β_C N + 1)) * ‖Lhat‖ ^ 2 :=
        (hΔsub_norm.trans (mul_le_mul_of_nonneg_left hAhat_norm (by positivity))).trans_eq
          (by generalize ‖Lhat‖ ^ 2 = s; ring)
      rw [hdecomp]; generalize ‖Lhat‖ ^ 2 = s at hIH_L hΔ_L hP_norm ⊢; linarith
    have h2uC_le : 2 * u_C ≤ 2 * ((N_max * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u := by
      have h1 : u_C ≤ ((N_max * b : ℕ) : ℝ) * u :=
        mul_le_mul_of_nonneg_right (sqrt_nat_cast_le _) hu
      have h2 : ((N_max * b : ℕ) : ℝ) ≤ ((N_max * b : ℕ) : ℝ) * ((b : ℝ) + 3) := by
        nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b),
          (Nat.cast_nonneg (N_max * b) : (0 : ℝ) ≤ ((N_max * b : ℕ) : ℝ))]
      linarith [mul_le_mul_of_nonneg_right h2 hu]
    have h2b_le : 2 * (b : ℝ) * ((b : ℝ) + 3) * u ≤
        2 * ((N_max * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hu
    have hcoef_le : (2 * (b : ℝ) * ((b : ℝ) + 3) * u) + 2 * (((N_max * b : ℕ) : ℝ) * gC * eps) +
        (tiledCholeskyAlpha u_C β_C N + 2 * u_C * (tiledCholeskyAlpha u_C β_C N + 1) +
          ((N_max * b : ℕ) : ℝ) * fC * eps) ≤ tiledCholeskyAlpha u_C β_C (N + 1) := by
      rw [tiledCholeskyAlpha_succ]; dsimp only [β_C]; linarith
    exact combine_tile_norm_bounds (sq_nonneg ‖Lhat‖)
      (l2_opNorm_symm_tileBlocks_le (M - Lhat * Lhatᵀ) (isSymm_sub_mul_transpose hMsymm Lhat))
      hX11_norm hX21_norm hX22_norm hcoef_le

/-- **Tiled Cholesky (Grade `C` BLAS → Grade `C` Cholesky, `eqn:CholBndC`)**: Grade `C` panel
updates yield the spectral backward and `A.l2CondNumber` forward solve bounds. -/
theorem theorem_two_tiledCholesky_gradeC {N b : ℕ} [NeZero N] [NeZero b]
    (A : Matrix (Fin (N * b)) (Fin (N * b)) ℝ) (hA : A.PosDef) (x rhs : Fin (N * b) → ℝ)
    (hAx : A *ᵥ x = rhs) (hrhs : rhs ≠ 0) {u eps gC fC : ℝ}
    (hu : 0 ≤ u) (heps : 0 ≤ eps) (hgC : 0 ≤ gC) (hfC : 0 ≤ fC)
  (ha : ∀ x y, IsFloatRound u (x + y) (flAdd x y)) (hs : ∀ x y, IsFloatRound u (x - y) (flSub x y))
  (hm : ∀ x y, IsFloatRound u (x * y) (flMul x y)) (hq : ∀ x, 0 < x → IsFloatRound u √x (flSqrt x))
    (hd : ∀ x y, y ≠ 0 → IsFloatRound u (x / y) (flDiv x y))
    (htrsm : ∀ {m : ℕ}, m ≤ N * b → ∀ (L : Matrix (Fin b) (Fin b) ℝ) (B : Matrix (Fin b) (Fin m) ℝ),
      L.IsLowerTriangular → (∀ i, L i i ≠ 0) → IsTrsmGradeC gC eps L B (trsm L B))
    (hgemm : ∀ {m : ℕ}, m ≤ N * b → ∀ (X : Matrix (Fin m) (Fin b) ℝ),
      IsGemmGradeC fC eps X Xᵀ (gemm X Xᵀ))
    (hcomp : TiledCholeskyCompletes flAdd flSub flMul flDiv flSqrt trsm gemm A)
    (hcondA : A.l2CondNumber * (16 * (N : ℝ) * (4 * ((N * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u +
      ((N * b : ℕ) : ℝ) * (2 * gC + fC) * eps)) ≤ 1 / 2) :
    let β_C := 4 * ((N * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u + ((N * b : ℕ) : ℝ) * (2 * gC + fC) * eps
    let Lhat := tiledCholesky flAdd flSub flMul flDiv flSqrt trsm gemm A
    let xhat := tiledCholeskySolve flAdd flSub flMul flDiv flSqrt trsm gemm A rhs
    let E := Lhat * Lhatᵀ - A; ‖E‖ ≤ 4 * (N : ℝ) * β_C * ‖A‖ ∧
      ‖WithLp.toLp 2 (x - xhat)‖ / ‖WithLp.toLp 2 x‖ ≤ 32 * (N : ℝ) * β_C * A.l2CondNumber := by
  intro β_C Lhat xhat E
  let instNb : NeZero (N * b) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne b)⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hβC_nn : 0 ≤ β_C := by dsimp only [β_C]; positivity
  have hkA_ge : 1 ≤ A.l2CondNumber := Matrix.one_le_l2CondNumber hA.isUnit
  have hNβ_le : (N : ℝ) * β_C ≤ 1 / 32 := by
    have h1 := mul_le_mul hkA_ge (le_rfl : 16 * (N : ℝ) * β_C ≤ 16 * (N : ℝ) * β_C)
      (by positivity) (le_trans zero_le_one hkA_ge)
    change A.l2CondNumber * (16 * (N : ℝ) * β_C) ≤ 1 / 2 at hcondA; linarith
  have h4Nbu_le : 4 * ((N * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u ≤ β_C := by
    dsimp only [β_C]; linarith [show 0 ≤ ((N * b : ℕ) : ℝ) * (2 * gC + fC) * eps by positivity]
  have hNbu_quarter : (N : ℝ) * ((b : ℝ) + 3) * u ≤ 1 / 4 := by
    have hNl : (N : ℝ) ≤ ((N * b : ℕ) : ℝ) := by rw [Nat.cast_mul]; nlinarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNl (by linarith : (0 : ℝ) ≤ (b : ℝ) + 3)) hu; nlinarith
  obtain ⟨hbu, -, hNbu_le, hNbu⟩ := size_u_bounds hu hNbu_quarter
  have hsqrt_le : Real.sqrt ((N * b : ℕ) : ℝ) ≤ ((N * b : ℕ) : ℝ) := sqrt_nat_cast_le (N * b)
  let u_C := Real.sqrt ((N * b : ℕ) : ℝ) * u
  have huC_nn : 0 ≤ u_C := by dsimp only [u_C]; positivity
  have h2NuC : 2 * (N : ℝ) * u_C ≤ 1 / 2 := by
    have h1 : u_C ≤ ((N * b : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_right hsqrt_le hu
    have h2 : ((N * b : ℕ) : ℝ) ≤ ((N * b : ℕ) : ℝ) * ((b : ℝ) + 3) := by
      nlinarith [(Nat.cast_nonneg (N * b) : (0 : ℝ) ≤ ((N * b : ℕ) : ℝ))]
    have h3 : u_C ≤ β_C / 4 := by linarith [mul_le_mul_of_nonneg_right h2 hu]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)]
  have hraw := tiledCholesky_normwise_bound flAdd flSub flMul flDiv flSqrt trsm gemm
    hu heps hbu hgC hfC ha hs hm hq hd le_rfl A (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
    htrsm hgemm hcomp
  let θ := tiledCholeskyAlpha u_C β_C N
  have hθ_le : θ ≤ 2 * (N : ℝ) * β_C := tiledCholeskyAlpha_le_two_mul huC_nn hβC_nn h2NuC
  have hE_swap : ‖E‖ = ‖A - Lhat * Lhatᵀ‖ := by
    rw [show E = -(A - Lhat * Lhatᵀ) by dsimp only [E]; abel, norm_neg]
  have hLsq_le : ‖Lhat‖ ^ 2 ≤ 2 * ‖A‖ := by
    have htri : ‖Lhat * Lhatᵀ‖ ≤ ‖E‖ + ‖A‖ := by
      conv_lhs => rw [show Lhat * Lhatᵀ = E + A by dsimp only [E]; abel]
      exact norm_add_le _ _
    rw [l2_opNorm_mul_transpose_self Lhat, hE_swap] at htri; nlinarith [sq_nonneg ‖Lhat‖, hraw]
  have hE_C : ‖E‖ ≤ 4 * (N : ℝ) * β_C * ‖A‖ := by
    rw [hE_swap]; exact (hraw.trans (mul_le_mul hθ_le hLsq_le (sq_nonneg _)
      (by positivity))).trans_eq (by generalize ‖A‖ = s; ring)
  obtain ⟨ΔL₁, ΔL₂, hsolve1, hsolve2, hbnd1, hbnd2⟩ := tiledCholeskySolve_backward_errors flAdd
    flSub flMul flDiv flSqrt trsm gemm A rhs hu hNbu ha hs hm hq hd hcomp
  let γ₁' := 4 * (N : ℝ) * β_C; let γ₂ := 2 * (((N * b : ℕ) : ℝ) + 2) * u
  let η_C := γ₁' + (2 * γ₂ * Real.sqrt ((N * b : ℕ) : ℝ) + γ₂ ^ 2 * ((N * b : ℕ) : ℝ)) * (1 + γ₁')
  have hγ₂_nn : 0 ≤ γ₂ := by dsimp only [γ₂]; positivity
  have hγ₂Nb_le : γ₂ * ((N * b : ℕ) : ℝ) ≤ (N : ℝ) * β_C := by
    have h23 : (((N * b : ℕ) : ℝ) + 2) * u ≤ (N : ℝ) * ((b : ℝ) + 3) * u :=
      (mul_le_mul_of_nonneg_right (by linarith) hu).trans hNbu_le
    have hprod := mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg (N * b))
    have : 2 * ((N * b : ℕ) : ℝ) * ((b : ℝ) + 3) * u ≤ β_C := by linarith
    dsimp only [γ₂]; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg N)]
  have hηC_le : η_C ≤ 16 * (N : ℝ) * β_C := by
    have h1 : 2 * γ₂ * Real.sqrt ((N * b : ℕ) : ℝ) ≤ 2 * (N : ℝ) * β_C := by
      have := mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg zero_le_two hγ₂_nn); linarith
    have h2 : γ₂ ^ 2 * ((N * b : ℕ) : ℝ) ≤ (N : ℝ) * β_C := by
      have : γ₂ * (γ₂ * ((N * b : ℕ) : ℝ)) ≤ 1 * ((N : ℝ) * β_C) :=
        mul_le_mul (by dsimp only [γ₂]; linarith) hγ₂Nb_le (by positivity) zero_le_one
      linarith [show γ₂ ^ 2 * ((N * b : ℕ) : ℝ) = γ₂ * (γ₂ * ((N * b : ℕ) : ℝ)) by ring]
    have hprod : (2 * γ₂ * Real.sqrt ((N * b : ℕ) : ℝ) + γ₂ ^ 2 * ((N * b : ℕ) : ℝ)) *
        (1 + γ₁') ≤ (3 * (N : ℝ) * β_C) * 2 :=
      mul_le_mul (by linarith) (by dsimp only [γ₁']; linarith) (by positivity) (by positivity)
    dsimp only [η_C, γ₁'] at hprod ⊢; linarith [mul_nonneg (Nat.cast_nonneg N) hβC_nn]
  have hcondC_lt : A.l2CondNumber * η_C < 1 :=
    ((mul_le_mul_of_nonneg_left hηC_le A.l2CondNumber_nonneg).trans hcondA).trans_lt (by norm_num)
  have hηC_nn : 0 ≤ η_C := by dsimp only [η_C, γ₁']; positivity
  have hfwd_raw : ‖WithLp.toLp 2 (x - xhat)‖ / ‖WithLp.toLp 2 x‖ ≤
      (A.l2CondNumber / (1 - A.l2CondNumber * (η_C / 1))) * η_C := by
    rw [div_one]
    exact chol_solve_bndC hA hAx hrhs hsolve1 hsolve2 hγ₂_nn hE_C hbnd1 hbnd2 hcondC_lt
  refine ⟨hE_C, (hfwd_raw.trans (cond_frac_le_two_mul A.l2CondNumber_nonneg hηC_nn le_rfl
    hηC_le hcondA)).trans_eq ?_⟩; generalize A.l2CondNumber = κ; ring

end TiledCholeskyAlgorithmAndBounds
end Papers.arxiv_2609_12307
