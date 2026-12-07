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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sylvester–Hadamard Counterexample Refuting Literal Linear Normwise Cholesky Error

Genuine-carrier SPD counterexample family based on Sylvester–Hadamard projections showing that
under all hypotheses of Theorem 1 (`theorem_one_unblockedCholesky`), no universal constant `C : ℝ`
satisfies `‖Lhat * Lhatᵀ - A‖₂ ≤ C * n * u * ‖A‖₂` across all dimensions `n`, SPD matrices `A`,
and `IsFloatRound u` operations, proved under standard Lean axioms.

## Main declarations
- `sylvesterHadamard`, `sylvesterHadamard_zero`, `sylvesterHadamard_isSymm`,
  `abs_sylvesterHadamard_apply`, `sylvesterHadamard_mul_self`, `sylvesterHadamard_mul_transpose`.
- `not_forall_unblockedCholesky_linear_bndC`.

## Source correspondence
- `main_v3_long-version.tex` (`arXiv:2609.12307v1`), Section 8.1
  (`\label{sec:LUQRChol}`), Theorem 1 (`\label{eqn:CholBndC}`, line 2626).

## Formalization notes
- Theorem 1 (`\label{eqn:CholBndC}`, line 2626) states `‖E‖₂ = O(n ε) ‖A‖₂` for conventional
  Cholesky factorization; `not_forall_unblockedCholesky_linear_bndC` constructs SPD matrices `A`
  (`‖A‖₂ ≤ 9`, `κ₂(A) ≤ 81`) with `‖Lhat * Lhatᵀ - A‖₂ ≥ Ω(n^(3/2) u) ‖A‖₂` (`O(n² u) ‖A‖₂` holds
  by `theorem_one_unblockedCholesky`).
-/

public section
namespace Papers.arxiv_2609_12307
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

section SylvesterHadamard
private abbrev m2 (r : ℕ) : ℕ := 2 ^ (2 * r)
private abbrev n4 (r : ℕ) : ℕ := 4 * 2 ^ (2 * r)
private def splitEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Recursive `2 ^ k × 2 ^ k` Sylvester–Hadamard matrix with `±1` entries. -/
noncomputable def sylvesterHadamard : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0 => 1
  | k + 1 => Matrix.of fun i j ↦
      match (splitEquiv k).symm i, (splitEquiv k).symm j with
      | .inl a, .inl b | .inl a, .inr b | .inr a, .inl b => sylvesterHadamard k a b
      | .inr a, .inr b => -sylvesterHadamard k a b

@[simp, grind =] theorem sylvesterHadamard_zero :
    sylvesterHadamard 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Every Sylvester–Hadamard matrix is symmetric. -/
theorem sylvesterHadamard_isSymm (k : ℕ) : (sylvesterHadamard k).IsSymm := by
  induction k with
  | zero => exact Matrix.isSymm_one
  | succ k ih =>
    have hsym : ∀ a b, sylvesterHadamard k b a = sylvesterHadamard k a b := fun a b ↦ by
      simpa [Matrix.transpose_apply] using congrFun (congrFun ih.eq a) b
    ext i j; dsimp only [sylvesterHadamard, Matrix.transpose_apply, Matrix.of_apply]
    rcases (splitEquiv k).symm i with a | a <;> rcases (splitEquiv k).symm j with b | b <;>
      simp [hsym]

/-- Every entry of `sylvesterHadamard k` has absolute value `1`. -/
theorem abs_sylvesterHadamard_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    |sylvesterHadamard k i j| = 1 := by
  induction k with
  | zero => fin_cases i; fin_cases j; simp
  | succ k ih =>
    dsimp only [sylvesterHadamard, Matrix.of_apply]
    rcases (splitEquiv k).symm i with a | a <;>
      rcases (splitEquiv k).symm j with b | b <;> simp [ih]

/-- Orthogonality identity `H_k * H_k = (2 ^ k : ℝ) • 1`. -/
theorem sylvesterHadamard_mul_self (k : ℕ) :
    sylvesterHadamard k * sylvesterHadamard k = ((2 : ℝ) ^ k) • 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext i j; rw [Matrix.mul_apply, ← (splitEquiv k).sum_comp, Fintype.sum_sum_type]
    dsimp only [sylvesterHadamard, Matrix.of_apply]; simp only [Equiv.symm_apply_apply]
    have hmul : ∀ a b : Fin (2 ^ k), ∑ c, sylvesterHadamard k a c * sylvesterHadamard k c b =
        (2 : ℝ) ^ k * (1 : Matrix _ _ ℝ) a b := fun a b ↦ by
      rw [← Matrix.mul_apply, ih, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      ← (splitEquiv k).symm.injective.eq_iff]
    rcases (splitEquiv k).symm i with a | a <;> rcases (splitEquiv k).symm j with b | b <;>
      simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib, hmul, Matrix.one_apply,
        reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] <;>
      by_cases hab : a = b <;> simp [hab] <;> ring

/-- Orthogonality identity `H_k * H_kᵀ = (2 ^ k : ℝ) • 1`. -/
theorem sylvesterHadamard_mul_transpose (k : ℕ) :
    sylvesterHadamard k * (sylvesterHadamard k)ᵀ = ((2 : ℝ) ^ k) • 1 := by
  rw [(sylvesterHadamard_isSymm k).eq, sylvesterHadamard_mul_self]

private theorem opNorm_one_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le zero_le_one fun x ↦ ?_
  have hx : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by ext i; simp
  rw [hx, one_mul]
private noncomputable def orthoH (r : ℕ) : Matrix (Fin (m2 r)) (Fin (m2 r)) ℝ :=
  ((2 : ℝ) ^ r)⁻¹ • sylvesterHadamard (2 * r)
private theorem orthoH_isSymm (r : ℕ) : (orthoH r).IsSymm := by
  rw [Matrix.IsSymm, orthoH, Matrix.transpose_smul, (sylvesterHadamard_isSymm _).eq]
private theorem orthoH_mul_self (r : ℕ) : orthoH r * orthoH r = 1 := by
  rw [orthoH, Matrix.smul_mul, Matrix.mul_smul, sylvesterHadamard_mul_self]
  have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, pow_mul']; field_simp [hpos]
private theorem opNorm_orthoH_le (r : ℕ) : ‖orthoH r‖ ≤ 1 := by
  have hsq : ‖orthoH r‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← Matrix.l2_opNorm_transpose_mul_self (orthoH r), (orthoH_isSymm r).eq,
      orthoH_mul_self, one_pow]; exact opNorm_one_le _
  nlinarith [norm_nonneg (orthoH r)]
private theorem abs_orthoH_apply (r : ℕ) (p q : Fin (m2 r)) : |orthoH r p q| = ((2 : ℝ) ^ r)⁻¹ := by
  rw [orthoH, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_sylvesterHadamard_apply, mul_one,
    abs_of_pos (by positivity)]
private noncomputable def projH (s : ℝ) (r : ℕ) : Matrix (Fin (m2 r)) (Fin (m2 r)) ℝ :=
  (1 / 2 : ℝ) • (1 + s • orthoH r)
private theorem projH_isSymm (s : ℝ) (r : ℕ) : (projH s r).IsSymm := by
  rw [Matrix.IsSymm, projH, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, (orthoH_isSymm r).eq]
private theorem projH_pos_add_neg (r : ℕ) : projH 1 r + projH (-1) r = 1 := by
  ext p q; simp only [projH, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
private theorem projH_mul_self {s : ℝ} (hs : s ^ 2 = 1) (r : ℕ) :
    projH s r * projH s r = projH s r := by
  rw [projH, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, orthoH_mul_self]
  ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  linear_combination (1 / 4 : ℝ) * (1 : Matrix _ _ ℝ) p q * hs
private theorem opNorm_projH_le {s : ℝ} (hs : |s| ≤ 1) (r : ℕ) : ‖projH s r‖ ≤ 1 := by
  rw [projH, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := norm_add_le (1 : Matrix (Fin (m2 r)) _ ℝ) (s • orthoH r)
  have h2 : ‖s • orthoH r‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hs (opNorm_orthoH_le r) (norm_nonneg _) zero_le_one).trans (by norm_num)
  linarith [opNorm_one_le (m2 r)]
private theorem abs_projH_offDiag {s : ℝ} (hs : |s| = 1) {r : ℕ} {p q : Fin (m2 r)} (hpq : p ≠ q) :
    |projH s r p q| = 1 / (2 * (2 : ℝ) ^ r) := by
  have hoff : projH s r p q = (s / 2) * orthoH r p q := by
    simp only [projH, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hpq, ↓reduceIte,
      smul_eq_mul]; ring
  rw [hoff, abs_mul, abs_div, hs, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_orthoH_apply]; ring
private theorem projH_ne_zero {s : ℝ} (hs : |s| = 1) {r : ℕ} (hr : 1 ≤ r) (p q : Fin (m2 r)) :
    projH s r p q ≠ 0 := by
  by_cases hpq : p = q
  · subst hpq; have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by simpa using pow_le_pow_right₀ (by norm_num) hr
    have habs : |s * orthoH r p p| ≤ 1 / 2 := by
      rw [abs_mul, hs, one_mul, abs_orthoH_apply, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2r
    simp only [projH, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
    linarith [(abs_le.mp habs).1]
  · intro h0; have habs := abs_projH_offDiag hs hpq; rw [h0, abs_zero] at habs
    linarith [show (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ r) by positivity]
end SylvesterHadamard

section BlockFourMatrix
private def blk4Equiv {m : ℕ} (hm : 0 < m) : Fin 4 × Fin m ≃ Fin (4 * m) where
  toFun bp := ⟨bp.1.val * m + bp.2.val, by have := bp.1.isLt; have := bp.2.isLt; nlinarith⟩
  invFun i := (⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by linarith [i.isLt])⟩,
    ⟨i.val % m, Nat.mod_lt i.val hm⟩)
  left_inv bp := by
    ext <;> dsimp only
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt bp.2.isLt, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bp.2.isLt]
  right_inv i := by ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
private def blk4Mat {m : ℕ} (hm : 0 < m) (B : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ :=
  Matrix.reindex (blk4Equiv hm) (blk4Equiv hm) (Matrix.of fun ap bq ↦ B ap.1 bq.1 ap.2 bq.2)
private theorem blk4Mat_apply {m : ℕ} (hm : 0 < m) (B : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℝ)
    (a b : Fin 4) (p q : Fin m) :
    blk4Mat hm B (blk4Equiv hm (a, p)) (blk4Equiv hm (b, q)) = B a b p q := by simp [blk4Mat]
private theorem blk4Mat_one {m : ℕ} (hm : 0 < m) :
    blk4Mat hm (fun a b ↦ if a = b then 1 else 0) = 1 := by
  ext i j; obtain ⟨⟨a, p⟩, rfl⟩ := (blk4Equiv hm).surjective i
  obtain ⟨⟨b, q⟩, rfl⟩ := (blk4Equiv hm).surjective j
  rw [blk4Mat_apply]; simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
private theorem blk4Mat_add {m : ℕ} (hm : 0 < m) (B C : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℝ) :
    blk4Mat hm B + blk4Mat hm C = blk4Mat hm (fun a b ↦ B a b + C a b) := by
  ext i j; simp [blk4Mat, Matrix.add_apply]
private theorem blk4Mat_transpose {m : ℕ} (hm : 0 < m)
    (B : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℝ) :
    (blk4Mat hm B)ᵀ = blk4Mat hm (fun a b ↦ (B b a)ᵀ) := by
  ext i j; simp [blk4Mat, Matrix.transpose_apply]
private theorem blk4Mat_mul {m : ℕ} (hm : 0 < m) (B C : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℝ) :
    blk4Mat hm B * blk4Mat hm C = blk4Mat hm (fun a c ↦ ∑ b : Fin 4, B a b * C b c) := by
  ext i j; obtain ⟨⟨a, p⟩, rfl⟩ := (blk4Equiv hm).surjective i
  obtain ⟨⟨c, r⟩, rfl⟩ := (blk4Equiv hm).surjective j
  rw [blk4Mat_apply, Matrix.mul_apply, ← (blk4Equiv hm).sum_comp]
  simp only [blk4Mat_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply]
private def singleBlk4 {m : ℕ} (hm : 0 < m) (a₀ b₀ : Fin 4) (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) ℝ :=
  blk4Mat hm (fun a b ↦ if a = a₀ ∧ b = b₀ then M else 0)
private theorem opNorm_singleBlk4_le {m : ℕ} (hm : 0 < m) (a₀ b₀ : Fin 4)
    (M : Matrix (Fin m) (Fin m) ℝ) : ‖singleBlk4 hm a₀ b₀ M‖ ≤ ‖M‖ := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg M) fun x ↦ ?_
  let xb : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun q ↦ x.ofLp (blk4Equiv hm (b₀, q))
  have hact : ∀ a : Fin 4, ∀ p : Fin m, ((singleBlk4 hm a₀ b₀ M).toEuclideanLin x).ofLp
      (blk4Equiv hm (a, p)) = if a = a₀ then (M.toEuclideanLin xb).ofLp p else 0 := fun a p ↦ by
    change ((singleBlk4 hm a₀ b₀ M) *ᵥ x.ofLp) (blk4Equiv hm (a, p)) = _
    rw [Matrix.mulVec, dotProduct, ← (blk4Equiv hm).sum_comp, Fintype.sum_prod_type]
    simp only [singleBlk4, blk4Mat_apply]; by_cases ha : a = a₀
    · subst ha; simp only [↓reduceIte, true_and]
      rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ b₀) h)]; simp only [↓reduceIte]; rfl
    · simp only [ha, ↓reduceIte, false_and]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
  have hnl : ‖(singleBlk4 hm a₀ b₀ M).toEuclideanLin x‖ ^ 2 = ‖M.toEuclideanLin xb‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← (blk4Equiv hm).sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hact a p, ha])
        (fun h ↦ absurd (Finset.mem_univ a₀) h), EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [hact a₀ p]
  have hxb_le : ‖xb‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← (blk4Equiv hm).sum_comp,
      Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a : Fin 4 ↦ ∑ q, ‖x.ofLp (blk4Equiv hm (a, q))‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b₀)
  have hsq : ‖(singleBlk4 hm a₀ b₀ M).toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    rw [hnl]; exact (pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le M xb) 2).trans
      (by rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left hxb_le (sq_nonneg _))
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
private noncomputable def facBlocks (s : ℝ) (r : ℕ) (a b : Fin 4) :
    Matrix (Fin (m2 r)) (Fin (m2 r)) ℝ :=
  if a = b then 1 else if a = 3 ∧ b = 0 then s • projH 1 r
  else if a = 3 ∧ b = 2 then s • projH (-1) r else 0
private noncomputable def facL (s : ℝ) (r : ℕ) : Matrix (Fin (n4 r)) (Fin (n4 r)) ℝ :=
  blk4Mat (by positivity) (facBlocks s r)
private noncomputable def matA (r : ℕ) : Matrix (Fin (n4 r)) (Fin (n4 r)) ℝ :=
  facL 1 r * (facL 1 r)ᵀ
private theorem facL_mul_neg (s : ℝ) (r : ℕ) : facL s r * facL (-s) r = 1 := by
  rw [facL, facL, blk4Mat_mul, ← blk4Mat_one (by positivity)]
  congr 1; ext a c p q; rw [Fin.sum_univ_four]; fin_cases a <;> fin_cases c <;> simp [facBlocks]
private theorem opNorm_facL_le {s : ℝ} (hs : |s| ≤ 1) (r : ℕ) : ‖facL s r‖ ≤ 3 := by
  have hm : 0 < m2 r := by positivity
  have hdecomp : facL s r = 1 + singleBlk4 hm 3 0 (s • projH 1 r) +
      singleBlk4 hm 3 2 (s • projH (-1) r) := by
    rw [facL, ← blk4Mat_one hm, singleBlk4, singleBlk4, blk4Mat_add, blk4Mat_add]
    congr 1; ext a b p q; fin_cases a <;> fin_cases b <;> simp [facBlocks]
  have hb : ∀ (b : Fin 4) (σ : ℝ), |σ| ≤ 1 → ‖singleBlk4 hm 3 b (s • projH σ r)‖ ≤ 1 :=
    fun b σ hσ ↦ (opNorm_singleBlk4_le hm 3 b _).trans (by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hs (opNorm_projH_le hσ r) (norm_nonneg _) zero_le_one).trans (by norm_num))
  rw [hdecomp]
  linarith [norm_add_le ((1 : Matrix (Fin (n4 r)) _ ℝ) + singleBlk4 hm 3 0 (s • projH 1 r))
      (singleBlk4 hm 3 2 (s • projH (-1) r)),
    norm_add_le (1 : Matrix (Fin (n4 r)) _ ℝ) (singleBlk4 hm 3 0 (s • projH 1 r)),
    hb 0 1 (by norm_num), hb 2 (-1) (by norm_num), opNorm_one_le (n4 r)]
private theorem matA_isSymm (r : ℕ) : (matA r).IsSymm := by
  rw [Matrix.IsSymm, matA, Matrix.transpose_mul, Matrix.transpose_transpose]
private theorem matA_posDef (r : ℕ) : (matA r).PosDef := by
  let L := facL 1 r; let Linv := facL (-1) r
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (matA_isSymm r)) fun x hx ↦ ?_
  let y : Fin (n4 r) → ℝ := Lᵀ *ᵥ x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by
    calc x = (Linvᵀ * Lᵀ) *ᵥ x := by
          rw [← Matrix.transpose_mul, show L * Linv = 1 from facL_mul_neg 1 r,
            Matrix.transpose_one, Matrix.one_mulVec]
      _ = Linvᵀ *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hy0, Matrix.mulVec_zero])
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
  have hv : x ᵥ* L = y := by ext j; simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [star_trivial, matA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hv]
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (y i))
    ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
private theorem matA_norm_cond (r : ℕ) :
    ‖matA r‖ ≤ 9 ∧ (matA r).l2CondNumber ≤ 81 ∧
      (cholScaled (matA r)).l2CondNumber ≤ 81 * (4 * 2 ^ (2 * r) : ℝ) := by
  let L := facL 1 r; let Linv := facL (-1) r; let A := matA r
  have hAnorm : ‖A‖ ≤ 9 := by
    have hsq : ‖A‖ = ‖L‖ ^ 2 := by
      change ‖L * Lᵀ‖ = ‖L‖ ^ 2; rw [show L * Lᵀ = (Lᵀ)ᵀ * Lᵀ by rw [Matrix.transpose_transpose],
        Matrix.l2_opNorm_transpose_mul_self Lᵀ, Matrix.l2_opNorm_transpose]
    rw [hsq]; nlinarith [opNorm_facL_le (s := 1) (by norm_num) r, norm_nonneg L]
  have hAinv_eq : A⁻¹ = Linvᵀ * Linv := Matrix.inv_eq_right_inv <| by
    have hLiL : Linv * L = 1 := by simpa using facL_mul_neg (-1) r
    calc (L * Lᵀ) * (Linvᵀ * Linv) = L * (Linv * L)ᵀ * Linv := by
          simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = 1 := by rw [hLiL, Matrix.transpose_one, Matrix.mul_one]; exact facL_mul_neg 1 r
  have hAinv_norm : ‖A⁻¹‖ ≤ 9 := by
    rw [hAinv_eq, Matrix.l2_opNorm_transpose_mul_self]
    nlinarith [opNorm_facL_le (s := -1) (by norm_num) r, norm_nonneg Linv]
  have hcondA : A.l2CondNumber ≤ 81 := by
    rw [A.l2CondNumber_def]
    exact (mul_le_mul hAnorm hAinv_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hvds := l2CondNumber_cholScaled_le (matA_posDef r) (d' := fun _ ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero)
  rw [Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one] at hvds
  exact ⟨hAnorm, hcondA, (hvds.trans (mul_le_mul_of_nonneg_left hcondA
    (Nat.cast_nonneg _))).trans_eq (by dsimp only [n4]; push_cast; ring)⟩
private noncomputable def matABlocks (r : ℕ) (a c : Fin 4) : Matrix (Fin (m2 r)) (Fin (m2 r)) ℝ :=
  if a = 3 ∧ c = 3 then (2 : ℝ) • 1 else if a = c then 1
  else if (a = 3 ∧ c = 0) ∨ (a = 0 ∧ c = 3) then projH 1 r
  else if (a = 3 ∧ c = 2) ∨ (a = 2 ∧ c = 3) then projH (-1) r else 0
private theorem matA_eq_blocks (r : ℕ) : matA r = blk4Mat (by positivity) (matABlocks r) := by
  rw [matA, facL, blk4Mat_transpose, blk4Mat_mul]; congr 1; ext a c p q
  have hPs := (projH_isSymm 1 r).eq; have hNs := (projH_isSymm (-1) r).eq
  have hP2 := projH_mul_self (s := 1) (by norm_num) r
  have hN2 := projH_mul_self (s := -1) (by norm_num) r
  have hPN := congrFun (congrFun (projH_pos_add_neg r) p) q
  simp only [Matrix.add_apply] at hPN; rw [Fin.sum_univ_four]
  fin_cases a <;> fin_cases c <;> simp [facBlocks, matABlocks, hPs, hNs, hP2, hN2]; linarith
end BlockFourMatrix

section ZeroDriftModel
private noncomputable def zdAdd (u a c : ℝ) : ℝ := if c = 0 then a + u * |a| else a + c
private theorem isFloatRound_zdAdd {u : ℝ} (hu : 0 ≤ u) (a c : ℝ) :
    FloatingPoint.IsFloatRound u (a + c) (zdAdd u a c) := by
  rw [FloatingPoint.isFloatRound_iff]; dsimp only [zdAdd]; split_ifs with hc
  · subst hc; rcases le_or_gt 0 a with ha | ha
    · exact ⟨u, by rw [abs_of_nonneg hu], by rw [abs_of_nonneg ha]; ring⟩
    · exact ⟨-u, by rw [abs_neg, abs_of_nonneg hu], by rw [abs_of_neg ha]; ring⟩
  · exact ⟨0, by simpa using hu, by ring⟩
private theorem zdAdd_zero_left (u c : ℝ) : zdAdd u 0 c = c := by
  dsimp only [zdAdd]; split_ifs with hc <;> simp [hc]
private theorem abs_zdAdd_sub_le {u : ℝ} (hu : 0 ≤ u) (a c : ℝ) :
    |zdAdd u a c - (a + c)| ≤ u * |a| := by
  dsimp only [zdAdd]; split_ifs with hc
  · subst hc; rw [add_zero, add_sub_cancel_left, abs_mul, abs_abs, abs_of_nonneg hu]
  · rw [sub_self, abs_zero]; positivity
private theorem abs_zdAdd_le {u : ℝ} (hu : 0 ≤ u) (a c : ℝ) :
    |zdAdd u a c| ≤ (1 + u) * |a| + |c| := by
  have h1 := abs_add_le (a + c) (zdAdd u a c - (a + c)); rw [add_sub_cancel] at h1
  linarith [abs_add_le a c, abs_zdAdd_sub_le hu a c]
private def foldStep (f : ℝ → ℝ → ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => f (foldStep f g k) (g k)
private theorem flDotFin_foldStep (u : ℝ) :
    ∀ {k : ℕ} (x y : Fin k → ℝ) (g : ℕ → ℝ), (∀ i : Fin k, g i.val = x i * y i) →
      flDotFin (zdAdd u) (· * ·) x y = foldStep (zdAdd u) g k
  | 0, _, _, _, _ => by simp [foldStep]
  | 1, x, y, g, hg => by simp [flDotFin_one, foldStep, zdAdd_zero_left, ← hg 0]
  | k + 2, x, y, g, hg => by
    have hlast : g (k + 1) = x (Fin.last (k + 1)) * y (Fin.last (k + 1)) := hg (Fin.last (k + 1))
    rw [flDotFin_succ_succ, foldStep,
      flDotFin_foldStep u (Fin.init x) (Fin.init y) g (fun i ↦ hg i.castSucc), hlast]
private theorem foldStep_eq_zero (u : ℝ) (g : ℕ → ℝ) :
    ∀ (k : ℕ), (∀ t < k, g t = 0) → foldStep (zdAdd u) g k = 0
  | 0, _ => rfl
  | k + 1, hg => by
    rw [foldStep, foldStep_eq_zero u g k (fun t ht ↦ hg t (by omega)), zdAdd_zero_left]
    exact hg k (by omega)
private theorem foldStep_add_ne_zero (u : ℝ) (g : ℕ → ℝ) (a : ℕ) :
    ∀ (b : ℕ), (∀ t < b, g (a + t) ≠ 0) →
      foldStep (zdAdd u) g (a + b) = foldStep (zdAdd u) g a + ∑ t ∈ Finset.range b, g (a + t)
  | 0, _ => by simp
  | b + 1, hg => by
    rw [Nat.add_succ, foldStep, foldStep_add_ne_zero u g a b (fun t ht ↦ hg t (by omega)),
      Finset.sum_range_succ]; simp [zdAdd, hg b (by omega), add_assoc]
private theorem one_sub_pow_le_half {b : ℕ} {u : ℝ} (hu : 0 ≤ u) (hbu : (b : ℝ) * u ≤ 1 / 2) :
    (1 - u) ^ b ≤ 1 - (b : ℝ) * u / 2 := by
  induction b with
  | zero => simp
  | succ k ih =>
    have hku : (k : ℝ) * u ≤ 1 / 2 := le_trans (by push_cast; nlinarith) hbu
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    calc (1 - u) ^ (k + 1) ≤ (1 - (k : ℝ) * u / 2) * (1 - u) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right (ih hku) (by nlinarith)
      _ ≤ 1 - ((k + 1 : ℕ) : ℝ) * u / 2 := by push_cast; nlinarith
private theorem one_add_mul_le_pow {b : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    1 + (b : ℝ) * u ≤ (1 + u) ^ b := by
  induction b with
  | zero => simp
  | succ k ih =>
    have hnn : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)
    calc 1 + ((k + 1 : ℕ) : ℝ) * u ≤ (1 + (k : ℝ) * u) * (1 + u) := by push_cast; linarith
      _ ≤ (1 + u) ^ (k + 1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
private theorem foldStep_zero_drift {u : ℝ} (hu : 0 ≤ u) (g : ℕ → ℝ) (a b : ℕ)
    (hbu : (b : ℝ) * u ≤ 1 / 2) (hg : ∀ t < b, g (a + t) = 0) :
    let s₀ := foldStep (zdAdd u) g a
    (b : ℝ) * u * |s₀| / 2 ≤ foldStep (zdAdd u) g (a + b) - s₀ ∧
      foldStep (zdAdd u) g (a + b) - s₀ ≤ 2 * (b : ℝ) * u * |s₀| := by
  intro s₀; rcases eq_or_ne b 0 with rfl | hb0
  · simp [s₀]
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hu1 : u ≤ 1 := by nlinarith
  have hbu_nn : 0 ≤ (b : ℝ) * u := by positivity
  rcases le_or_gt 0 s₀ with hs | hs
  · have heq : ∀ t ≤ b, foldStep (zdAdd u) g (a + t) = s₀ * (1 + u) ^ t := fun t ht ↦ by
      induction t with
      | zero => simp [s₀]
      | succ t ih =>
        have hnn : 0 ≤ s₀ * (1 + u) ^ t := mul_nonneg hs (pow_nonneg (by linarith) t)
        rw [Nat.add_succ, foldStep, hg t (by omega), ih (by omega)]
        simp only [zdAdd, ↓reduceIte, abs_of_nonneg hnn, pow_succ]; ring
    rw [heq b le_rfl, abs_of_nonneg hs, show s₀ * (1 + u) ^ b - s₀ = s₀ * ((1 + u) ^ b - 1) by ring]
    exact ⟨by nlinarith [one_add_mul_le_pow (b := b) hu],
      by nlinarith [one_add_pow_sub_one_le_two_mul hu hbu]⟩
  · have heq : ∀ t ≤ b, foldStep (zdAdd u) g (a + t) = s₀ * (1 - u) ^ t := fun t ht ↦ by
      induction t with
      | zero => simp [s₀]
      | succ t ih =>
        have hnp := mul_nonpos_of_nonpos_of_nonneg hs.le (pow_nonneg (by linarith : 0 ≤ 1 - u) t)
        rw [Nat.add_succ, foldStep, hg t (by omega), ih (by omega)]
        simp only [zdAdd, ↓reduceIte, abs_of_nonpos hnp, pow_succ]; ring
    rw [heq b le_rfl, abs_of_neg hs, show s₀ * (1 - u) ^ b - s₀ = (-s₀) * (1 - (1 - u) ^ b) by ring]
    exact ⟨by nlinarith [one_sub_pow_le_half hu hbu],
      by nlinarith [one_sub_mul_le_one_sub_pow (k := b) hu1]⟩
private theorem foldStep_tail_le {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) (g : ℕ → ℝ) (a b : ℕ)
    (hbu : (b : ℝ) * u ≤ 1 / 2) (hg : ∀ t < b, |g (a + t)| ≤ B) :
    |(∑ t ∈ Finset.range b, g (a + t)) - (foldStep (zdAdd u) g (a + b) - foldStep (zdAdd u) g a)| ≤
      2 * (b : ℝ) * u * (|foldStep (zdAdd u) g a| + (b : ℝ) * B) := by
  let M₀ := |foldStep (zdAdd u) g a|
  have habs_rec : ∀ t ≤ b, |foldStep (zdAdd u) g (a + t)| ≤ (1 + u) ^ t * (M₀ + (t : ℝ) * B) :=
    fun t ht ↦ by
      induction t with
      | zero => simp [M₀]
      | succ t ih =>
        have hgt : |g (a + t)| ≤ (1 + u) ^ (t + 1) * B := (hg t (by omega)).trans
          (by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (n := t + 1) (by linarith)) hB)
        rw [Nat.add_succ, foldStep]; exact ((abs_zdAdd_le hu _ _).trans (add_le_add
          (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)) hgt)).trans_eq
          (by rw [pow_succ]; push_cast; ring)
  have hst : ∀ t < b, |foldStep (zdAdd u) g (a + t)| ≤ 2 * (M₀ + (b : ℝ) * B) := fun t htb ↦ by
    have htb_r : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast htb.le
    have htu : (t : ℝ) * u ≤ 1 / 2 := by nlinarith
    have hpow : (1 + u) ^ t ≤ 2 := by linarith [one_add_pow_sub_one_le_two_mul hu htu]
    exact (habs_rec t htb.le).trans (mul_le_mul hpow (by nlinarith) (by positivity) zero_le_two)
  suffices hrec : ∀ t ≤ b, |(∑ j ∈ Finset.range t, g (a + j)) -
      (foldStep (zdAdd u) g (a + t) - foldStep (zdAdd u) g a)| ≤
      2 * (t : ℝ) * u * (M₀ + (b : ℝ) * B) from hrec b le_rfl
  intro t ht; induction t with
  | zero => simp
  | succ t ih =>
    let st := foldStep (zdAdd u) g (a + t)
    have hdiff : |(st + g (a + t)) - zdAdd u st (g (a + t))| ≤ 2 * u * (M₀ + (b : ℝ) * B) := by
      rw [abs_sub_comm]; exact (abs_zdAdd_sub_le hu st _).trans (by nlinarith [hst t (by omega)])
    rw [show (∑ j ∈ Finset.range (t + 1), g (a + j)) -
        (foldStep (zdAdd u) g (a + (t + 1)) - foldStep (zdAdd u) g a) =
      ((∑ j ∈ Finset.range t, g (a + j)) - (st - foldStep (zdAdd u) g a)) +
        ((st + g (a + t)) - zdAdd u st (g (a + t))) by
      rw [Finset.sum_range_succ, Nat.add_succ, foldStep]; ring]
    exact ((abs_add_le _ _).trans (add_le_add (ih (by omega)) hdiff)).trans_eq (by push_cast; ring)
end ZeroDriftModel

section CounterexampleProof
private abbrev idx4 (r : ℕ) (a : Fin 4) (p : Fin (m2 r)) : Fin (n4 r) :=
  blk4Equiv (pow_pos (by norm_num) (2 * r)) (a, p)
private noncomputable def uStep (r : ℕ) : ℝ := ((1048576 : ℝ) * ((n4 r : ℕ) : ℝ) ^ 4)⁻¹
private noncomputable abbrev cholH (r : ℕ) : Matrix (Fin (n4 r)) (Fin (n4 r)) ℝ :=
  unblockedCholesky (zdAdd (uStep r)) (· - ·) (· * ·) (· / ·) Real.sqrt (matA r)
private noncomputable abbrev cholRad (r : ℕ) :=
  cholStepRadicand (zdAdd (uStep r)) (· - ·) (· * ·) (· / ·) Real.sqrt (matA r)
private theorem cholH_lowerTri (r : ℕ) : (cholH r).IsLowerTriangular :=
  unblockedCholesky_isLowerTriangular _ _ _ _ _ _
private theorem cholH_diag (r : ℕ) (i : Fin (n4 r)) : cholH r i i = Real.sqrt (cholRad r i) :=
  unblockedCholesky_apply_diag _ _ _ _ _ _ i
private theorem cholH_lt (r : ℕ) {i j : Fin (n4 r)} (hji : j < i) :
    cholH r i j = (matA r i j - flDotFin (zdAdd (uStep r)) (· * ·)
      (fun k : Fin j.val ↦ cholH r i ⟨k.val, lt_trans k.isLt (lt_trans hji i.isLt)⟩)
      (fun k : Fin j.val ↦ cholH r j ⟨k.val, lt_trans k.isLt j.isLt⟩)) / cholH r j j :=
  unblockedCholesky_apply_lt _ _ _ _ _ _ hji
private theorem uStep_bounds (r : ℕ) :
    0 < uStep r ∧ ((n4 r : ℕ) : ℝ) ^ 3 * uStep r ≤ 1 / 1048576 ∧
      ((n4 r : ℕ) : ℝ) ^ 2 * uStep r ≤ 1 / 1048576 ∧ ((n4 r : ℕ) : ℝ) * uStep r ≤ 1 / 1048576 := by
  let n : ℝ := ((n4 r : ℕ) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by
    dsimp only [n]; exact_mod_cast Nat.succ_le_of_lt (by positivity : 0 < n4 r)
  have hu_pos : 0 < uStep r := by rw [uStep]; positivity
  have hn4 : n ^ 4 * uStep r = 1 / 1048576 := by dsimp only [n]; rw [uStep]; field_simp
  have hpow : ∀ k ≤ 4, n ^ k * uStep r ≤ 1 / 1048576 := fun k hk ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 hk) hu_pos.le).trans_eq hn4
  have h1 := hpow 1 (by omega); rw [pow_one] at h1
  exact ⟨hu_pos, hpow 3 (by omega), hpow 2 (by omega), h1⟩
private theorem cholH_first3 (r : ℕ) :
    (∀ j : Fin (n4 r), j.val < 3 * m2 r →
      (∀ k : Fin (n4 r), k < j → cholH r j k = 0) ∧ cholRad r j = 1 ∧ cholH r j j = 1) ∧
    (∀ i j : Fin (n4 r), j < i → j.val < 3 * m2 r → cholH r i j = matA r i j) := by
  have hm : 0 < m2 r := pow_pos (by norm_num) (2 * r)
  have hdot0 : ∀ {k : ℕ} (x y : Fin k → ℝ), (∀ s, y s = 0) →
      flDotFin (zdAdd (uStep r)) (· * ·) x y = 0 := fun x y hy ↦
    (flDotFin_foldStep _ x y (fun _ ↦ 0) fun s ↦ by rw [hy s, mul_zero]).trans
      (foldStep_eq_zero _ _ _ fun _ _ ↦ rfl)
  have hA_lt3 : ∀ i j : Fin (n4 r), i.val < 3 * m2 r → j ≤ i →
      matA r i j = (1 : Matrix _ _ ℝ) i j := fun i j hi hji ↦ by
    obtain ⟨⟨a, p⟩, rfl⟩ := (blk4Equiv hm).surjective i
    obtain ⟨⟨b, q⟩, rfl⟩ := (blk4Equiv hm).surjective j
    have hj_lt : (blk4Equiv hm (b, q)).val < 3 * m2 r := lt_of_le_of_lt hji hi
    have ha3 : a ≠ 3 := fun ha ↦ by subst ha; dsimp [blk4Equiv, m2] at hi; omega
    have hb3 : b ≠ 3 := fun hb ↦ by subst hb; dsimp [blk4Equiv, m2] at hj_lt; omega
    rw [matA_eq_blocks r, blk4Mat_apply]
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hab : a = b <;> by_cases hpq : p = q <;>
      simp [matABlocks, Matrix.one_apply, hab, hpq, ha3, hb3]
  have hmain : ∀ v : ℕ, ∀ j : Fin (n4 r), j.val = v → j.val < 3 * m2 r →
      (∀ k : Fin (n4 r), k < j → cholH r j k = 0) ∧ cholRad r j = 1 ∧ cholH r j j = 1 := by
    intro v; induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro j hjv hj3
      have hzero : ∀ k : Fin (n4 r), k < j → cholH r j k = 0 := fun k hkj ↦ by
        obtain ⟨hk_off, -, hk_diag⟩ := ih k.val (hjv ▸ hkj) k rfl (lt_trans hkj hj3)
        rw [cholH_lt r hkj, hdot0 _ _ fun s ↦ hk_off ⟨s.val, lt_trans s.isLt k.isLt⟩ s.isLt,
          hA_lt3 j k hj3 hkj.le, Matrix.one_apply_ne hkj.ne', hk_diag]; norm_num
      have hrad : cholRad r j = 1 := by
        rw [cholRad, cholStepRadicand_def]; dsimp only
        rw [hdot0 _ _ fun s ↦ hzero ⟨s.val, lt_trans s.isLt j.isLt⟩ s.isLt,
          hA_lt3 j j hj3 le_rfl, Matrix.one_apply_eq, sub_zero]
      exact ⟨hzero, hrad, by rw [cholH_diag, hrad, Real.sqrt_one]⟩
  refine ⟨fun j hj3 ↦ hmain j.val j rfl hj3, fun i j hji hj3 ↦ ?_⟩
  obtain ⟨hj_off, -, hj_diag⟩ := hmain j.val j rfl hj3
  rw [cholH_lt r hji, hdot0 _ _ fun s ↦ hj_off ⟨s.val, lt_trans s.isLt j.isLt⟩ s.isLt,
    hj_diag, sub_zero, div_one]
private theorem cholH_row3 (r : ℕ) (p t : Fin (m2 r)) :
    cholH r (idx4 r 3 p) (idx4 r 0 t) = projH 1 r p t ∧ cholH r (idx4 r 3 p) (idx4 r 1 t) = 0 ∧
      cholH r (idx4 r 3 p) (idx4 r 2 t) = projH (-1) r p t := by
  obtain ⟨-, hL_eq⟩ := cholH_first3 r
  have heval : ∀ a : Fin 4, a.val < 3 → cholH r (idx4 r 3 p) (idx4 r a t) = matABlocks r 3 a p t :=
    fun a ha ↦ by
      have hj3 : (idx4 r a t).val < 3 * m2 r := by
        change a.val * m2 r + t.val < 3 * m2 r; have := t.isLt; nlinarith
      have hlt : idx4 r a t < idx4 r 3 p := by change (idx4 r a t).val < 3 * m2 r + p.val; omega
      rw [hL_eq _ _ hlt hj3, matA_eq_blocks r]; exact blk4Mat_apply _ _ 3 a p t
  exact ⟨(heval 0 (by decide)).trans (by simp [matABlocks]),
    (heval 1 (by decide)).trans (by simp [matABlocks]),
    (heval 2 (by decide)).trans (by simp [matABlocks])⟩
private noncomputable def row3Pair (r : ℕ) (p q : Fin (m2 r)) (s : ℕ) : ℝ :=
  if hs : s < n4 r then cholH r (idx4 r 3 p) ⟨s, hs⟩ * cholH r (idx4 r 3 q) ⟨s, hs⟩ else 0
private theorem row3Pair_eq {r : ℕ} (p q : Fin (m2 r)) {s : ℕ} (hs : s < n4 r) :
    row3Pair r p q s = cholH r (idx4 r 3 p) ⟨s, hs⟩ * cholH r (idx4 r 3 q) ⟨s, hs⟩ := by
  simp only [row3Pair, hs, ↓reduceDIte]
private theorem row3Pair_blocks (r : ℕ) (p q : Fin (m2 r)) :
    (∀ t : Fin (m2 r), row3Pair r p q t.val = projH 1 r p t * projH 1 r q t) ∧
      (∀ t < m2 r, row3Pair r p q (m2 r + t) = 0) ∧
      (∀ t : Fin (m2 r), row3Pair r p q (2 * m2 r + t.val) = projH (-1) r p t * projH (-1) r q t) ∧
      (∑ t ∈ Finset.range (m2 r), row3Pair r p q t = projH 1 r p q) ∧
      (∑ t ∈ Finset.range (m2 r), row3Pair r p q (2 * m2 r + t) = projH (-1) r p q) ∧
      (∑ s ∈ Finset.range (3 * m2 r), row3Pair r p q s = (1 : Matrix _ _ ℝ) p q) := by
  let m := m2 r
  have hg0 : ∀ t : Fin m, row3Pair r p q t.val = projH 1 r p t * projH 1 r q t := fun t ↦ by
    have ht4 : t.val < 4 * m := by have := t.isLt; omega
    have hidx : (⟨t.val, ht4⟩ : Fin (4 * m)) = idx4 r 0 t := by
      ext; dsimp [idx4, blk4Equiv, m, m2]; omega
    rw [row3Pair_eq p q ht4, hidx, (cholH_row3 r p t).1, (cholH_row3 r q t).1]
  have hg1 : ∀ t < m, row3Pair r p q (m + t) = 0 := fun t htm ↦ by
    have ht4 : m + t < 4 * m := by omega
    have hidx : (⟨m + t, ht4⟩ : Fin (4 * m)) = idx4 r 1 ⟨t, htm⟩ := by
      ext; dsimp [idx4, blk4Equiv, m, m2]; omega
    rw [row3Pair_eq p q ht4, hidx, (cholH_row3 r p ⟨t, htm⟩).2.1, zero_mul]
  have hg2 : ∀ t : Fin m, row3Pair r p q (2 * m + t.val) = projH (-1) r p t * projH (-1) r q t :=
    fun t ↦ by
      have ht4 : 2 * m + t.val < 4 * m := by have := t.isLt; omega
      rw [row3Pair_eq p q ht4, show (⟨2 * m + t.val, ht4⟩ : Fin (4 * m)) = idx4 r 2 t from rfl,
        (cholH_row3 r p t).2.2, (cholH_row3 r q t).2.2]
  have hs_eval : ∀ (k : ℕ) (σ : ℝ), σ ^ 2 = 1 →
      (∀ t : Fin m, row3Pair r p q (k + t.val) = projH σ r p t * projH σ r q t) →
      ∑ t ∈ Finset.range m, row3Pair r p q (k + t) = projH σ r p q := fun k σ hσ hgk ↦ by
    rw [← Fin.sum_univ_eq_sum_range, show (∑ t : Fin m, row3Pair r p q (k + t.val)) =
        ∑ t : Fin m, projH σ r p t * (projH σ r)ᵀ t q from Finset.sum_congr rfl fun t _ ↦ hgk t,
      ← Matrix.mul_apply, (projH_isSymm σ r).eq, projH_mul_self hσ r]
  have hs0 : ∑ t ∈ Finset.range m, row3Pair r p q t = projH 1 r p q := by
    simpa using hs_eval 0 1 (by norm_num) (by simpa using hg0)
  have hs2 := hs_eval (2 * m) (-1) (by norm_num) hg2
  refine ⟨hg0, hg1, hg2, hs0, hs2, ?_⟩
  rw [show 3 * m = (m + m) + m by ring, Finset.sum_range_add, Finset.sum_range_add, hs0,
    Finset.sum_eq_zero fun t ht ↦ hg1 t (Finset.mem_range.mp ht), add_zero,
    show (∑ t ∈ Finset.range m, row3Pair r p q (m + m + t)) =
      ∑ t ∈ Finset.range m, row3Pair r p q (2 * m + t) from
      Finset.sum_congr rfl fun t _ ↦ by rw [Nat.two_mul],
    hs2, ← Matrix.add_apply, projH_pos_add_neg r]
private theorem row3_fold3 {r : ℕ} (hr : 1 ≤ r) (d p : Fin (m2 r)) :
    ((m2 r : ℕ) : ℝ) * uStep r * |projH 1 r d p| / 2 ≤
        foldStep (zdAdd (uStep r)) (row3Pair r d p) (3 * m2 r) - (1 : Matrix _ _ ℝ) d p ∧
      foldStep (zdAdd (uStep r)) (row3Pair r d p) (3 * m2 r) - (1 : Matrix _ _ ℝ) d p ≤
        2 * ((m2 r : ℕ) : ℝ) * uStep r * |projH 1 r d p| := by
  obtain ⟨hu_pos, -, -, hnu_le⟩ := uStep_bounds r
  obtain ⟨hg0, hg1, hg2, hs0_sum, hs2_sum, -⟩ := row3Pair_blocks r d p
  have hs_m : foldStep (zdAdd (uStep r)) (row3Pair r d p) (m2 r) = projH 1 r d p := by
    have hstep := foldStep_add_ne_zero (uStep r) (row3Pair r d p) 0 (m2 r) fun t htm ↦ by
      rw [Nat.zero_add, hg0 ⟨t, htm⟩]; exact mul_ne_zero (projH_ne_zero (by norm_num) hr d ⟨t, htm⟩)
        (projH_ne_zero (by norm_num) hr p ⟨t, htm⟩)
    simp only [foldStep, zero_add] at hstep; exact hstep.trans hs0_sum
  have hle : ((m2 r : ℕ) : ℝ) ≤ ((n4 r : ℕ) : ℝ) := by
    exact_mod_cast (show m2 r ≤ n4 r by dsimp [m2, n4]; omega)
  obtain ⟨hlo, hhi⟩ := foldStep_zero_drift hu_pos.le (row3Pair r d p) (m2 r) (m2 r)
    (by nlinarith) hg1
  have hstep2 := foldStep_add_ne_zero (uStep r) (row3Pair r d p) (2 * m2 r) (m2 r) fun t htm ↦ by
    rw [hg2 ⟨t, htm⟩]; exact mul_ne_zero (projH_ne_zero (by norm_num) hr d ⟨t, htm⟩)
      (projH_ne_zero (by norm_num) hr p ⟨t, htm⟩)
  have hPN := congrFun (congrFun (projH_pos_add_neg r) d) p; simp only [Matrix.add_apply] at hPN
  have h3 : foldStep (zdAdd (uStep r)) (row3Pair r d p) (3 * m2 r) - (1 : Matrix _ _ ℝ) d p =
      foldStep (zdAdd (uStep r)) (row3Pair r d p) (m2 r + m2 r) - projH 1 r d p := by
    rw [show 3 * m2 r = 2 * m2 r + m2 r by ring, hstep2, hs2_sum,
      show 2 * m2 r = m2 r + m2 r by ring, ← hPN]; ring
  rw [hs_m] at hlo hhi; rw [h3]; exact ⟨hlo, hhi⟩
private theorem row3Pair_tail_le (r : ℕ) (a b : Fin (m2 r)) {t : ℕ} (htm : t < m2 r)
    (ha : |cholH r (idx4 r 3 a) (idx4 r 3 ⟨t, htm⟩)| ≤ 16 * ((n4 r : ℕ) : ℝ) * uStep r)
    (hb : |cholH r (idx4 r 3 b) (idx4 r 3 ⟨t, htm⟩)| ≤ 16 * ((n4 r : ℕ) : ℝ) * uStep r) :
    |row3Pair r a b (3 * m2 r + t)| ≤ uStep r := by
  obtain ⟨hu_pos, -, hn2u_le, -⟩ := uStep_bounds r
  have htn : 3 * m2 r + t < n4 r := by dsimp [m2, n4] at htm ⊢; omega
  rw [row3Pair_eq a b htn, show (⟨3 * m2 r + t, htn⟩ : Fin (n4 r)) = idx4 r 3 ⟨t, htm⟩ from rfl,
    abs_mul]
  have hprod := (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq
    (by ring : (16 * ((n4 r : ℕ) : ℝ) * uStep r) * (16 * ((n4 r : ℕ) : ℝ) * uStep r) =
      256 * (((n4 r : ℕ) : ℝ) ^ 2 * uStep r) * uStep r)
  nlinarith [mul_le_mul_of_nonneg_right
    (show 256 * (((n4 r : ℕ) : ℝ) ^ 2 * uStep r) ≤ 1 by linarith) hu_pos.le]
private theorem cholH_dot_row3 (r : ℕ) {p d : Fin (m2 r)}
    (hd : (idx4 r 3 p).val ≤ (idx4 r 3 d).val) :
    flDotFin (zdAdd (uStep r)) (· * ·)
      (fun k : Fin (idx4 r 3 p).val ↦
        cholH r (idx4 r 3 d) ⟨k.val, lt_trans k.isLt (lt_of_le_of_lt hd (idx4 r 3 d).isLt)⟩)
      (fun k : Fin (idx4 r 3 p).val ↦
        cholH r (idx4 r 3 p) ⟨k.val, lt_trans k.isLt (idx4 r 3 p).isLt⟩) =
      foldStep (zdAdd (uStep r)) (row3Pair r d p) (idx4 r 3 p).val :=
  flDotFin_foldStep _ _ _ _ fun k ↦ row3Pair_eq d p (lt_trans k.isLt (idx4 r 3 p).isLt)
private theorem cholH_block4 {r : ℕ} (hr : 1 ≤ r) :
    UnblockedCholeskyCompletes (zdAdd (uStep r)) (· - ·) (· * ·) (· / ·) Real.sqrt (matA r) ∧
      ∀ p : Fin (m2 r), (1 / 2 : ℝ) ≤ cholH r (idx4 r 3 p) (idx4 r 3 p) ∧
        ∀ d : Fin (m2 r), p < d →
          |cholH r (idx4 r 3 d) (idx4 r 3 p)| ≤ 16 * ((n4 r : ℕ) : ℝ) * uStep r := by
  let m := m2 r; have hm : 0 < m := pow_pos (by norm_num) (2 * r)
  let n : ℝ := ((n4 r : ℕ) : ℝ); let u := uStep r
  obtain ⟨hu_pos, -, -, hnu_le⟩ := uStep_bounds r; obtain ⟨hfirst, -⟩ := cholH_first3 r
  have hind : ∀ pv : ℕ, (hp : pv < m) →
      (1 / 4 : ℝ) ≤ cholRad r (idx4 r 3 ⟨pv, hp⟩) ∧
        (1 / 2 : ℝ) ≤ cholH r (idx4 r 3 ⟨pv, hp⟩) (idx4 r 3 ⟨pv, hp⟩) ∧
        ∀ d : Fin m, pv < d.val → |cholH r (idx4 r 3 d) (idx4 r 3 ⟨pv, hp⟩)| ≤ 16 * n * u := by
    intro pv; induction pv using Nat.strong_induction_on with
    | ind pv ih =>
      intro hp; let p : Fin m := ⟨pv, hp⟩; let ip := idx4 r 3 p
      have hpv_n : (pv : ℝ) ≤ n := by
        dsimp only [n]; exact_mod_cast (show pv ≤ n4 r by dsimp [m, m2, n4] at hp ⊢; omega)
      have hfold_near : ∀ (d : Fin m), pv ≤ d.val →
          |foldStep (zdAdd u) (row3Pair r d p) ip.val - (1 : Matrix _ _ ℝ) d p| ≤ 8 * n * u :=
        fun d hpd ↦ by
          have hgtail : ∀ t < pv, |row3Pair r d p (3 * m + t)| ≤ u := fun t htpv ↦
            row3Pair_tail_le r d p (lt_trans htpv hp)
              ((ih t htpv (lt_trans htpv hp)).2.2 d (lt_of_lt_of_le htpv hpd))
              ((ih t htpv (lt_trans htpv hp)).2.2 p htpv)
          obtain ⟨h3lo, h3hi⟩ := row3_fold3 hr d p
          have hP_le1 :=
            (abs_apply_le_l2_opNorm _ d p).trans (opNorm_projH_le (s := 1) (by norm_num) r)
          have h2m_n : 2 * ((m : ℕ) : ℝ) ≤ n := by
            dsimp only [n]; exact_mod_cast (show 2 * m ≤ n4 r by dsimp [m, m2, n4]; omega)
          have hs3_diff : |foldStep (zdAdd u) (row3Pair r d p) (3 * m) -
              (1 : Matrix _ _ ℝ) d p| ≤ n * u := by
            have h1 := mul_le_mul_of_nonneg_left hP_le1
              (by positivity : 0 ≤ 2 * ((m2 r : ℕ) : ℝ) * uStep r)
            have h2 := mul_le_mul_of_nonneg_right h2m_n hu_pos.le
            have hlo_0 : 0 ≤ ((m2 r : ℕ) : ℝ) * uStep r * |projH 1 r d p| / 2 := by positivity
            have hnu_0 : 0 ≤ n * uStep r := by positivity
            dsimp only [m] at h2; dsimp only [m, u]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
          have hone : |(1 : Matrix (Fin m) (Fin m) ℝ) d p| ≤ 1 := by
            by_cases h : d = p <;> simp [Matrix.one_apply, h]
          have hs3_abs : |foldStep (zdAdd u) (row3Pair r d p) (3 * m)| ≤ 2 := by
            dsimp only [n, m, u] at hs3_diff ⊢; rw [abs_le] at hs3_diff hone ⊢
            exact ⟨by linarith, by linarith⟩
          have hsum_le : |∑ t ∈ Finset.range pv, row3Pair r d p (3 * m + t)| ≤ n * u :=
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦
              hgtail t (Finset.mem_range.mp ht))).trans
              (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right hpv_n hu_pos.le)
          have hpvu_le : (pv : ℝ) * u ≤ n * u := mul_le_mul_of_nonneg_right hpv_n hu_pos.le
          have htail := (foldStep_tail_le hu_pos.le hu_pos.le (row3Pair r d p)
            (3 * m) pv (by dsimp only [n, m, u] at hpvu_le; linarith) hgtail).trans
            ((mul_le_mul (show 2 * (pv : ℝ) * u ≤ 2 * n * u by linarith)
              (show |foldStep (zdAdd u) (row3Pair r d p) (3 * m)| + (pv : ℝ) * u ≤ 3 by
                dsimp only [n, m, u] at hpvu_le; linarith)
              (by positivity) (by positivity)).trans_eq (by ring : 2 * n * u * 3 = 6 * n * u))
          change |foldStep (zdAdd u) (row3Pair r d p) (3 * m + pv) - (1 : Matrix _ _ ℝ) d p| ≤
            8 * n * u
          rw [abs_le] at hs3_diff hsum_le htail ⊢; exact ⟨by linarith, by linarith⟩
      have hrad_ge : (1 / 4 : ℝ) ≤ cholRad r ip := by
        rw [cholRad, cholStepRadicand_def]; dsimp only
        have hAii : matA r ip ip = 2 := by
          rw [matA_eq_blocks r]; exact (blk4Mat_apply _ _ 3 3 p p).trans (by simp [matABlocks])
        have hp_near := hfold_near p le_rfl; simp only [Matrix.one_apply_eq] at hp_near
        rw [hAii, cholH_dot_row3 r le_rfl]; dsimp only [n, m, u] at hp_near ⊢
        linarith [(abs_le.mp hp_near).2]
      have hdiag_ge : (1 / 2 : ℝ) ≤ cholH r ip ip := by
        rw [cholH_diag]; exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith))
      refine ⟨hrad_ge, hdiag_ge, fun d hpd ↦ ?_⟩
      have hlt_ip : ip < idx4 r 3 d := by change 3 * m + pv < 3 * m + d.val; omega
      have hdp_ne : d ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hpd
      have hA_dp : matA r (idx4 r 3 d) ip = 0 := by
        rw [matA_eq_blocks r]
        exact (blk4Mat_apply _ _ 3 3 d p).trans (by simp [matABlocks, hdp_ne])
      have hd_near := hfold_near d hpd.le
      simp only [Matrix.one_apply, hdp_ne, ↓reduceIte, sub_zero] at hd_near
      rw [cholH_lt r hlt_ip, hA_dp, zero_sub, neg_div, abs_neg, abs_div,
        abs_of_pos (lt_of_lt_of_le (by norm_num) hdiag_ge),
        div_le_iff₀ (lt_of_lt_of_le (by norm_num) hdiag_ge), cholH_dot_row3 r hlt_ip.le]
      exact hd_near.trans ((by ring : 8 * n * u = 16 * n * u * (1 / 2)).trans_le
        (mul_le_mul_of_nonneg_left hdiag_ge (by positivity)))
  refine ⟨(unblockedCholeskyCompletes_iff _ _ _ _ _ _).mpr fun i ↦ ?_,
    fun p ↦ ⟨(hind p.val p.isLt).2.1, fun d hpd ↦ (hind p.val p.isLt).2.2 d hpd⟩⟩
  by_cases hi3 : i.val < 3 * m
  · change 0 < cholRad r i; rw [(hfirst i hi3).2.1]; norm_num
  · obtain ⟨⟨a, p⟩, rfl⟩ := (blk4Equiv hm).surjective i
    have ha3 : a = 3 := by
      by_contra ha; have : a.val ≤ 2 := by omega
      dsimp [blk4Equiv] at hi3; have := p.isLt; nlinarith
    subst ha3; change 0 < cholRad r (idx4 r 3 p); linarith [(hind p.val p.isLt).1]
private theorem sum_lt_add_diag {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (i j : Fin n) :
    (L * Lᵀ) i j =
      (∑ s ∈ Finset.range j.val, if hs : s < n then L i ⟨s, hs⟩ * L j ⟨s, hs⟩ else 0) +
        L i j * L j j := by
  have hrw : (L * Lᵀ) i j =
      ∑ s ∈ Finset.range n, if hs : s < n then L i ⟨s, hs⟩ * L j ⟨s, hs⟩ else 0 := by
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  rw [hrw, ← Finset.sum_range_add_sum_Ico _ j.isLt.le]; congr 1
  refine (Finset.sum_eq_single j.val (fun s hs hne ↦ ?_) (fun h ↦ ?_)).trans (by simp [j.isLt])
  · obtain ⟨hjs, hsn⟩ := Finset.mem_Ico.mp hs
    have hgt : j < (⟨s, hsn⟩ : Fin n) := lt_of_le_of_ne hjs fun h ↦ hne (congrArg Fin.val h).symm
    simp [hsn, hL hgt]
  · exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, j.isLt⟩) h
private theorem block4_offDiag_le {r : ℕ} (hr : 1 ≤ r) (p q : Fin (m2 r)) (hpq : p ≠ q) :
    (cholH r * (cholH r)ᵀ - matA r) (idx4 r 3 p) (idx4 r 3 q) ≤ -((2 : ℝ) ^ r * uStep r / 8) := by
  let m := m2 r; let n : ℝ := ((n4 r : ℕ) : ℝ); let u := uStep r
  obtain ⟨hu_pos, -, hn2u_le, hnu_le⟩ := uStep_bounds r; obtain ⟨-, hfourth⟩ := cholH_block4 hr
  have hlow : ∀ a b : Fin m, b < a →
      (cholH r * (cholH r)ᵀ - matA r) (idx4 r 3 a) (idx4 r 3 b) ≤ -((2 : ℝ) ^ r * u / 8) :=
    fun a b hba ↦ by
      have hab : a ≠ b := ne_of_gt hba; let ia := idx4 r 3 a; let ib := idx4 r 3 b
      have hib_lt : ib < ia := Nat.add_lt_add_left hba (3 * m)
      have hE_eq : (cholH r * (cholH r)ᵀ - matA r) ia ib =
          (∑ s ∈ Finset.range ib.val, row3Pair r a b s) -
            foldStep (zdAdd u) (row3Pair r a b) ib.val := by
        have hdiag_ne : cholH r ib ib ≠ 0 := by linarith [(hfourth b).1]
        rw [Matrix.sub_apply, sum_lt_add_diag (cholH_lowerTri r) ia ib, cholH_lt r hib_lt,
          cholH_dot_row3 r hib_lt.le, div_mul_cancel₀ _ hdiag_ne]
        dsimp only [row3Pair, ia, ib, u]; ring
      obtain ⟨h3lo, h3hi⟩ := row3_fold3 hr a b
      simp only [Matrix.one_apply, hab, ↓reduceIte, sub_zero,
        abs_projH_offDiag (s := 1) (by norm_num) hab] at h3lo h3hi
      have hm_cast : ((m2 r : ℕ) : ℝ) = ((2 : ℝ) ^ r) ^ 2 := by
        dsimp only [m2]; push_cast; rw [pow_mul']
      have hpos2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hv : ((m2 r : ℕ) : ℝ) * uStep r * (1 / (2 * (2 : ℝ) ^ r)) = (2 : ℝ) ^ r * u / 2 := by
        rw [hm_cast]; dsimp only [u]; field_simp [hpos2r]
      have hs3m_lo : (2 : ℝ) ^ r * u / 4 ≤ foldStep (zdAdd u) (row3Pair r a b) (3 * m) := by
        dsimp only [m, u]; linarith
      have hs3m_hi : foldStep (zdAdd u) (row3Pair r a b) (3 * m) ≤ (2 : ℝ) ^ r * u := by
        dsimp only [m, u]; linarith
      have hs3m_abs : |foldStep (zdAdd u) (row3Pair r a b) (3 * m)| ≤ n * u := by
        rw [abs_of_nonneg (le_trans (by positivity) hs3m_lo)]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have hn_eq : n = 4 * ((2 : ℝ) ^ r) ^ 2 := by dsimp only [n, n4]; push_cast; rw [pow_mul']
        exact hs3m_hi.trans (mul_le_mul_of_nonneg_right (by nlinarith) hu_pos.le)
      have hgtail : ∀ t < b.val, |row3Pair r a b (3 * m + t)| ≤ u := fun t htb ↦
        row3Pair_tail_le r a b (lt_trans htb b.isLt)
          ((hfourth ⟨t, lt_trans htb b.isLt⟩).2 a (lt_trans htb hba))
          ((hfourth ⟨t, lt_trans htb b.isLt⟩).2 b htb)
      have hbn : (b.val : ℝ) ≤ n := by
        dsimp only [n]
        exact_mod_cast (show b.val ≤ n4 r by have := b.isLt; dsimp [m, m2, n4] at *; omega)
      have htail_small : |(∑ t ∈ Finset.range b.val, row3Pair r a b (3 * m + t)) -
          (foldStep (zdAdd u) (row3Pair r a b) (3 * m + b.val) -
            foldStep (zdAdd u) (row3Pair r a b) (3 * m))| ≤ (2 : ℝ) ^ r * u / 8 := by
        have h1 : 2 * (b.val : ℝ) * u *
            (|foldStep (zdAdd u) (row3Pair r a b) (3 * m)| + (b.val : ℝ) * u) ≤
            4 * (n ^ 2 * u) * u :=
          (mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)).trans_eq
            (by ring : 2 * n * u * (2 * n * u) = 4 * (n ^ 2 * u) * u)
        have h2r_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by simpa using pow_le_pow_right₀ (by norm_num) hr
        exact (foldStep_tail_le hu_pos.le hu_pos.le (row3Pair r a b) (3 * m) b.val
          (by dsimp only [n, m, u] at hnu_le ⊢; nlinarith) hgtail).trans (h1.trans
          ((mul_le_mul_of_nonneg_right (show 4 * (n ^ 2 * u) ≤ 4 / 1048576 by
            dsimp only [n, m, u]; linarith) hu_pos.le).trans (by nlinarith)))
      have hpref0 : ∑ s ∈ Finset.range (3 * m), row3Pair r a b s = 0 := by
        simpa only [Matrix.one_apply, hab, ↓reduceIte] using (row3Pair_blocks r a b).2.2.2.2.2
      rw [hE_eq, show ib.val = 3 * m + b.val from rfl, Finset.sum_range_add, hpref0, zero_add]
      linarith [(abs_le.mp htail_small).2]
  rcases lt_trichotomy q p with hqp | rfl | hpq_lt
  · exact hlow p q hqp
  · exact absurd rfl hpq
  · have hLL : (cholH r * (cholH r)ᵀ) (idx4 r 3 p) (idx4 r 3 q) =
        (cholH r * (cholH r)ᵀ) (idx4 r 3 q) (idx4 r 3 p) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.transpose_apply]; ring
    have hAs := congrFun (congrFun (matA_isSymm r).eq (idx4 r 3 q)) (idx4 r 3 p)
    simp only [Matrix.transpose_apply] at hAs
    rw [Matrix.sub_apply, hLL, hAs, ← Matrix.sub_apply]; exact hlow q p hpq_lt

/-- **Sylvester–Hadamard counterexample to literal `O(n ε)` in `eqn:CholBndC`**:
for every real constant `C`, there exist a positive dimension `n`, an `n × n` SPD matrix `A`,
vectors `x, b` with `A *ᵥ x = b` and `b ≠ 0`, a positive unit roundoff `u`, and
`IsFloatRound u`-compliant operations satisfying every hypothesis of
`theorem_one_unblockedCholesky` such that the computed Cholesky factor `Lhat` violates
`‖Lhat * Lhatᵀ - A‖ ≤ C * n * u * ‖A‖`. -/
theorem not_forall_unblockedCholesky_linear_bndC (C : ℝ) :
    ∃ (n : ℕ) (_ : NeZero n) (A : Matrix (Fin n) (Fin n) ℝ) (x b : Fin n → ℝ) (u : ℝ)
      (flAdd flSub flMul flDiv : ℝ → ℝ → ℝ) (flSqrt : ℝ → ℝ),
      A.PosDef ∧ A *ᵥ x = b ∧ b ≠ 0 ∧ 0 < u ∧
      (∀ a c, FloatingPoint.IsFloatRound u (a + c) (flAdd a c)) ∧
      (∀ a c, FloatingPoint.IsFloatRound u (a - c) (flSub a c)) ∧
      (∀ a c, FloatingPoint.IsFloatRound u (a * c) (flMul a c)) ∧
      (∀ a c, c ≠ 0 → FloatingPoint.IsFloatRound u (a / c) (flDiv a c)) ∧
      (∀ a, 0 < a → FloatingPoint.IsFloatRound u (Real.sqrt a) (flSqrt a)) ∧
      UnblockedCholeskyCompletes flAdd flSub flMul flDiv flSqrt A ∧
      A.l2CondNumber * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) ≤ 1 / 2 ∧
      (cholScaled A).l2CondNumber * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) ≤ 1 / 2 ∧
      let Lhat := unblockedCholesky flAdd flSub flMul flDiv flSqrt A
      C * (n : ℝ) * u * ‖A‖ < ‖Lhat * Lhatᵀ - A‖ := by
  let r : ℕ := max 10 (Nat.ceil (576 * max C 0) + 1)
  have hr10 : 10 ≤ r := le_max_left _ _; have hr1 : 1 ≤ r := by omega
  let m : ℕ := m2 r; have hm : 0 < m := pow_pos (by norm_num) (2 * r)
  let n : ℕ := n4 r; have hn_pos : 0 < n := by positivity
  let instNeZero : NeZero n := ⟨hn_pos.ne'⟩; let A := matA r
  let x : Fin n → ℝ := fun _ ↦ 1; let b : Fin n → ℝ := A *ᵥ x; let u := uStep r
  obtain ⟨hu_pos, hn3u_le, -, hn1u_le⟩ := uStep_bounds r; have hA_pd : A.PosDef := matA_posDef r
  obtain ⟨hAnorm, hcondA_81, hcondH_81⟩ := matA_norm_cond r; obtain ⟨hcomp, -⟩ := cholH_block4 hr1
  have hb_ne : b ≠ 0 := fun hb0 ↦
    (fun hx0 : x = 0 ↦ by have h0 := congrFun hx0 ⟨0, hn_pos⟩; simp [x] at h0)
      ((Matrix.mulVec_injective_iff_isUnit.mpr hA_pd.isUnit)
        (hb0.trans (Matrix.mulVec_zero A).symm))
  let s : ℝ := (2 : ℝ) ^ r; have hs_pos : 0 < s := by positivity
  have hs_ge1024 : (1024 : ℝ) ≤ s :=
    (by norm_num : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ)).trans_le (pow_le_pow_right₀ (by norm_num) hr10)
  have hm_eq : (m : ℝ) = s ^ 2 := by dsimp only [m, m2, s]; push_cast; rw [pow_mul']
  have hn_eq : (n : ℝ) = 4 * s ^ 2 := by dsimp only [n, n4, s]; push_cast; rw [pow_mul']
  have hn_ge16 : (16 : ℝ) ≤ (n : ℝ) := by rw [hn_eq]; nlinarith
  have hnu_le : ((n : ℝ) + 3) * u ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (show (n : ℝ) + 3 ≤ 2 * (n : ℝ) by linarith) hu_pos.le
    dsimp only [n, u] at h1 ⊢; linarith
  have h81_bound : (81 * (n : ℝ)) * (16 * (n : ℝ) * ((n : ℝ) + 3) * u) ≤ 1 / 2 := by
    have h16_le : 16 * (n : ℝ) * ((n : ℝ) + 3) * u ≤ 32 * (n : ℝ) ^ 2 * u :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show (n : ℝ) + 3 ≤ 2 * (n : ℝ) by linarith) (by positivity)) hu_pos.le).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left h16_le (by positivity)).trans_eq
      (by ring : (81 * (n : ℝ)) * (32 * (n : ℝ) ^ 2 * u) = 2592 * ((n : ℝ) ^ 3 * u))).trans
      (by dsimp only [n, u]; linarith)
  have hcondH_n : (cholScaled A).l2CondNumber ≤ 81 * (n : ℝ) := by
    simpa only [n, n4, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hcondH_81
  have hcondH_bound := (mul_le_mul_of_nonneg_right hcondH_n (by positivity)).trans h81_bound
  have hcondA_bound := (mul_le_mul_of_nonneg_right
    (show A.l2CondNumber ≤ 81 * (n : ℝ) by linarith) (by positivity)).trans h81_bound
  have hflAdd := isFloatRound_zdAdd (u := u) hu_pos.le
  have hself := FloatingPoint.isFloatRound_self (u := u) hu_pos.le
  obtain ⟨hE_A, -⟩ := unblockedCholesky_bndA_bndC (zdAdd u) (· - ·) (· * ·) (· / ·) Real.sqrt A
    hA_pd hu_pos.le hnu_le hflAdd (fun a c ↦ hself _) (fun a c ↦ hself _)
    (fun a c _ ↦ hself _) (fun a _ ↦ hself _) hcomp
  let E := cholH r * (cholH r)ᵀ - A
  have hEdiag : ∀ p : Fin m, |E (idx4 r 3 p) (idx4 r 3 p)| ≤ 8 * ((n : ℝ) + 3) * u := fun p ↦ by
    have hAii : A (idx4 r 3 p) (idx4 r 3 p) = 2 := by
      rw [show A = _ from matA_eq_blocks r]
      exact (blk4Mat_apply _ _ 3 3 p p).trans (by simp [matABlocks])
    have hb := hE_A (idx4 r 3 p) (idx4 r 3 p)
    rw [hAii, Real.sqrt_mul_self zero_le_two] at hb; linarith
  let e4 := blk4Equiv hm
  have hsum3 : ∀ f : Fin n → ℝ, (∀ a : Fin 4, a ≠ 3 → ∀ p : Fin m, f (e4 (a, p)) = 0) →
      ∑ i : Fin n, f i = ∑ p : Fin m, f (idx4 r 3 p) := fun f hf ↦ by
    rw [← e4.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single 3 (fun a _ ha ↦ Finset.sum_eq_zero fun p _ ↦ hf a ha p)
        (fun h ↦ absurd (Finset.mem_univ 3) h)]
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if (e4.symm i).1 = 3 then 1 else 0
  have hv_norm : ‖v‖ = s := by
    have hv_sq : ‖v‖ ^ 2 = s ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum3 _ fun a ha _ ↦ by simp [v, ha]]
      have h1 : ∀ p : Fin m, v.ofLp (idx4 r 3 p) = 1 := fun p ↦ by
        change v.ofLp (e4 (3, p)) = 1; simp [v]
      simp only [Real.norm_eq_abs, h1, abs_one, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hm_eq]
    have h := Real.sqrt_sq (norm_nonneg v); rw [hv_sq, Real.sqrt_sq hs_pos.le] at h; exact h.symm
  have hEv_coord : ∀ p : Fin m, s ^ 3 * u / 16 ≤ -((E.toEuclideanLin v).ofLp (idx4 r 3 p)) :=
    fun p ↦ by
      have hexp : (E.toEuclideanLin v).ofLp (idx4 r 3 p) =
          ∑ q : Fin m, E (idx4 r 3 p) (idx4 r 3 q) := by
        change (E *ᵥ v.ofLp) (idx4 r 3 p) = _
        rw [Matrix.mulVec, dotProduct, hsum3 _ fun a ha q ↦ by simp [v, ha]]
        exact Finset.sum_congr rfl fun q _ ↦ by change E _ _ * v.ofLp (e4 (3, q)) = _; simp [v]
      have herase : ∑ q ∈ Finset.univ.erase p, E (idx4 r 3 p) (idx4 r 3 q) ≤
          -((s ^ 2 - 1) * (s * u / 8)) :=
        (Finset.sum_le_sum fun q hq ↦ block4_offDiag_le hr1 p q
          (Finset.mem_erase.mp hq).1.symm).trans_eq (by
          simp only [Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub hm, hm_eq, Nat.cast_one]; dsimp only [s, u]; ring)
      have h1 : 0 ≤ (s - 513) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
      have h2 : 0 ≤ s ^ 2 - 2 * s - 384 := by nlinarith
      have hgap : s ^ 3 * u / 16 ≤ (s ^ 2 - 1) * (s * u / 8) - 8 * ((n : ℝ) + 3) * u := by
        have h3 := mul_nonneg (show 0 ≤ (s - 513) * s ^ 2 + (s ^ 2 - 2 * s - 384) by linarith)
          (show 0 ≤ u / 16 by positivity)
        rw [hn_eq]; linarith [show ((s - 513) * s ^ 2 + (s ^ 2 - 2 * s - 384)) * (u / 16) =
          (s ^ 2 - 1) * (s * u / 8) - 8 * (4 * s ^ 2 + 3) * u - s ^ 3 * u / 16 by ring]
      rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
      linarith [(abs_le.mp (hEdiag p)).2]
  have hEnorm_ge : s ^ 3 * u / 16 ≤ ‖E‖ := by
    have hEv_sq : (s ^ 4 * u / 16) ^ 2 ≤ ‖E.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e4.sum_comp, Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun a : Fin 4 ↦ ∑ p : Fin m, ‖(E.toEuclideanLin v).ofLp (e4 (a, p))‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 3))
      calc (s ^ 4 * u / 16) ^ 2 = ∑ _p : Fin m, (s ^ 3 * u / 16) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, hm_eq]; ring
        _ ≤ ∑ p : Fin m, ‖(E.toEuclideanLin v).ofLp (e4 (3, p))‖ ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [Real.norm_eq_abs, ← abs_neg]
              exact pow_le_pow_left₀ (by positivity) ((hEv_coord p).trans (le_abs_self _)) 2
    have hsqrt := Real.sqrt_le_sqrt hEv_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hle := hsqrt.trans (by simpa [hv_norm] using Matrix.norm_toEuclideanLin_le E v)
    exact le_of_mul_le_mul_right
      (by linarith [show s ^ 4 * u / 16 = (s ^ 3 * u / 16) * s by ring]) hs_pos
  have hC_lt_s : 576 * max C 0 < s := by
    have h1 : (Nat.ceil (576 * max C 0) : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast le_max_right 10 (Nat.ceil (576 * max C 0) + 1)
    have h3 : (r : ℝ) ≤ s := by dsimp only [s]; exact_mod_cast Nat.le_of_lt r.lt_two_pow_self
    linarith [Nat.le_ceil (576 * max C 0)]
  have hstrict : C * (n : ℝ) * u * ‖A‖ < ‖E‖ :=
    calc C * (n : ℝ) * u * ‖A‖
        ≤ max C 0 * (n : ℝ) * u * ‖A‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n)) hu_pos.le)
            (norm_nonneg A)
      _ ≤ max C 0 * (4 * s ^ 2) * u * 9 := by
          rw [hn_eq]; exact mul_le_mul_of_nonneg_left hAnorm (by positivity)
      _ = (576 * max C 0) * (s ^ 2 * u / 16) := by ring
      _ < s * (s ^ 2 * u / 16) := mul_lt_mul_of_pos_right hC_lt_s (by positivity)
      _ = s ^ 3 * u / 16 := by ring
      _ ≤ ‖E‖ := hEnorm_ge
  exact ⟨n, instNeZero, A, x, b, u, zdAdd u, (· - ·), (· * ·), (· / ·), Real.sqrt, hA_pd, rfl,
    hb_ne, hu_pos, hflAdd, fun _ _ ↦ hself _, fun _ _ ↦ hself _, fun _ _ _ ↦ hself _,
    fun _ _ ↦ hself _, hcomp, hcondA_bound, hcondH_bound, hstrict⟩
end CounterexampleProof
end Papers.arxiv_2609_12307
