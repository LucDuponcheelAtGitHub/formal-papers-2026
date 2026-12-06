module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Ferretti, Michel Mehrenberger,
   "Stability of the P_2 semi-Lagrangian scheme", arXiv:2610.19806,
   https://arxiv.org/abs/2610.19806. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19806.BlockCirculant
public import Papers.arxiv_2610_19806.SymbolDiagonalization
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Semi-Lagrangian Scheme Matrix Operators on Periodic Grids

This module formalizes the discrete evolution matrices of the $\mathbb{P}_2$ semi-Lagrangian
advection scheme on a periodic grid of $2N$ nodes (`ZMod (2 * N)`) from Sections 3.1–3.3 of
Ferretti and Mehrenberger.

## Main Definitions

* `Papers.arxiv_2610_19806.gridBlockEquiv`: the index equivalence
  `ZMod N × Fin 2 ≃ ZMod (2 * N)` identifying block indices `(m, α)` with grid nodes `2m + α`.
* `Papers.arxiv_2610_19806.negSpeedBlocks` and `Papers.arxiv_2610_19806.negSpeedMatrix`:
  the $2 \times 2$ generating blocks $A_0, A_1$ and block-circulant matrix $A(\lambda)$ for
  negative advection speed ($a < 0$, $0 \le \lambda \le 1$).
* `Papers.arxiv_2610_19806.reverseRestPerm` and `Papers.arxiv_2610_19806.reverseRestMatrix`:
  the node-reversal permutation fixing $0$ and reversing $1, \dots, 2N-1$, and its symmetric
  unitary permutation matrix $Q$.
* `Papers.arxiv_2610_19806.posSpeedMatrix`: the evolution matrix $B(\lambda)$ for positive
  advection speed ($a > 0$, $0 \le \lambda \le 1$).
* `Papers.arxiv_2610_19806.evenShiftBlocks`, `Papers.arxiv_2610_19806.evenShiftMatrix`, and
  `Papers.arxiv_2610_19806.oddUnitShiftMatrix`: the even-position circular shift $R(k)$ by $2k$
  nodes and the odd unit circular shift by $1$ node.

## Main Results

* `Papers.arxiv_2610_19806.fourierSymbol_negSpeedBlocks`,
  `Papers.arxiv_2610_19806.discreteFourierBlock_negSpeedBlocks`, and
  `Papers.arxiv_2610_19806.l2_opNorm_negSpeedMatrix_pow_le`: identification of the Fourier
  symbol of $A(\lambda)$ with $\mathcal{A}_\omega(\lambda)$ and uniform $L^2$ stability
  $\|A(\lambda)^n\|_2 \le 100$.
* `Papers.arxiv_2610_19806.posSpeedMatrix_eq_conj` and
  `Papers.arxiv_2610_19806.l2_opNorm_posSpeedMatrix_pow_le`: similarity $B(\lambda) = Q^{-1}
  A(\lambda) Q$ with $\kappa_2(Q) = 1$, yielding $\|B(\lambda)^n\|_2 \le 100$.
* `Papers.arxiv_2610_19806.lemma4_commute_evenShift`,
  `Papers.arxiv_2610_19806.not_commute_negSpeed_oddUnitShift`,
  `Papers.arxiv_2610_19806.l2_opNorm_negSpeed_mul_evenShift_pow_le`, and
  `Papers.arxiv_2610_19806.l2_opNorm_posSpeed_mul_evenShift_pow_le`: Lemma 4 commutativity of
  $A(\lambda)$ and $B(\lambda)$ with even shifts $R(k)$, failure of commutativity for odd shifts,
  and uniform $L^2$ power bounds $\|(A(\lambda) R(k))^n\|_2 \le 100$ and
  $\|(B(\lambda) R(k))^n\|_2 \le 100$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_19806

open scoped Matrix Matrix.Norms.L2Operator

section GridBlockIndex

/-- Equivalence identifying block-node pairs `(m, α) : ZMod N × Fin 2` with grid indices
`2m + α : ZMod (2 * N)`. -/
@[expose] def gridBlockEquiv (N : ℕ) [NeZero N] : ZMod N × Fin 2 ≃ ZMod (2 * N) where
  toFun p := ((2 * p.1.val + p.2.val : ℕ) : ZMod (2 * N))
  invFun j := (((j.val / 2 : ℕ) : ZMod N), ⟨j.val % 2, Nat.mod_lt j.val (by omega)⟩)
  left_inv p := by
    rcases p with ⟨m, α⟩
    have hm : m.val < N := ZMod.val_lt m
    have hα : α.val < 2 := α.isLt
    have hlt : 2 * m.val + α.val < 2 * N := by omega
    have hval : ((2 * m.val + α.val : ℕ) : ZMod (2 * N)).val = 2 * m.val + α.val :=
      ZMod.val_cast_of_lt hlt
    ext
    · simp only [hval]
      have hdiv : (2 * m.val + α.val) / 2 = m.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · simp only [hval]
      omega
  right_inv j := by
    have hj : j.val < 2 * N := ZMod.val_lt j
    have hdiv_lt : j.val / 2 < N := by omega
    have hm_val : ((j.val / 2 : ℕ) : ZMod N).val = j.val / 2 := ZMod.val_cast_of_lt hdiv_lt
    dsimp only
    rw [hm_val]
    have heq : 2 * (j.val / 2) + j.val % 2 = j.val := by omega
    rw [heq, ZMod.natCast_zmod_val]

@[simp]
theorem gridBlockEquiv_apply (N : ℕ) [NeZero N] (m : ZMod N) (α : Fin 2) :
    gridBlockEquiv N (m, α) = ((2 * m.val + α.val : ℕ) : ZMod (2 * N)) :=
  rfl

@[simp]
theorem gridBlockEquiv_symm_apply (N : ℕ) [NeZero N] (j : ZMod (2 * N)) :
    (gridBlockEquiv N).symm j =
      (((j.val / 2 : ℕ) : ZMod N), ⟨j.val % 2, Nat.mod_lt j.val (by omega)⟩) :=
  rfl

private lemma reindex_one_self {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = (1 : Matrix β β ℂ) := by
  ext i j
  simp [Matrix.one_apply]

private lemma reindex_mul_self {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp fun p ↦ A (e.symm i) p * B p (e.symm j)).symm

/-- Matrix powers commute with conjugation by `gridBlockEquiv N`. -/
theorem reindex_gridBlockEquiv_pow (N : ℕ) [NeZero N]
    (A : Matrix (ZMod N × Fin 2) (ZMod N × Fin 2) ℂ) (n : ℕ) :
    (Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) A) ^ n =
      Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, reindex_one_self]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih, reindex_mul_self]

private lemma l2_opNorm_reindex_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  set T := Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) (Matrix.reindex e e A)
  set TA := Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A
  rw [Matrix.cstar_norm_def]
  refine T.opNorm_le_bound (norm_nonneg A) fun x ↦ ?_
  let y : EuclideanSpace ℂ α := WithLp.toLp 2 fun p ↦ WithLp.ofLp x (e p)
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp ?_
    simp only [y, EuclideanSpace.norm_sq_eq]
    exact e.sum_comp fun b ↦ ‖WithLp.ofLp x b‖ ^ 2
  have hTy_norm : ‖T x‖ = ‖TA y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg (T x)) (norm_nonneg (TA y))).mp ?_
    simp only [T, TA, y, EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
    refine (e.sum_comp fun b ↦ ‖(Matrix.reindex e e A *ᵥ WithLp.ofLp x) b‖ ^ 2).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    have hsum := (e.sum_comp fun b ↦ A p (e.symm b) * WithLp.ofLp x b).symm
    simpa only [Equiv.symm_apply_apply] using hsum
  calc
    ‖T x‖ = ‖TA y‖ := hTy_norm
    _ ≤ ‖TA‖ * ‖y‖ := TA.le_opNorm y
    _ = ‖A‖ * ‖x‖ := by rw [hy_norm]; rfl

/-- Conjugating a matrix by `gridBlockEquiv N` preserves the $L^2$ operator norm. -/
theorem l2_opNorm_reindex_gridBlockEquiv (N : ℕ) [NeZero N]
    (A : Matrix (ZMod N × Fin 2) (ZMod N × Fin 2) ℂ) :
    ‖Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) A‖ = ‖A‖ := by
  apply le_antisymm (l2_opNorm_reindex_le (gridBlockEquiv N) A)
  have h := l2_opNorm_reindex_le (gridBlockEquiv N).symm
    (Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) A)
  have hre :
      Matrix.reindex (gridBlockEquiv N).symm (gridBlockEquiv N).symm
        (Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) A) = A := by
    ext p q
    simp
  rwa [hre] at h

private lemma two_mul_zmod_add_cast {N : ℕ} [NeZero N] (m : ZMod N) (k : ℕ) :
    ((2 * (m + (k : ZMod N)).val : ℕ) : ZMod (2 * N)) =
      ((2 * m.val + 2 * k : ℕ) : ZMod (2 * N)) := by
  have hmodN : (m + (k : ZMod N)).val ≡ m.val + k [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp hmodN
  have hmod2N : 2 * (m + (k : ZMod N)).val ≡ 2 * m.val + 2 * k [MOD 2 * N] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨q, ?_⟩
    push_cast at hq ⊢
    linarith
  exact (ZMod.natCast_eq_natCast_iff _ _ (2 * N)).mpr hmod2N

end GridBlockIndex

section NegativeSpeedOperator

/-- The $2 \times 2$ block sequence $A_0, A_1, 0, \dots, 0$ generating the block circulant
evolution matrix $A(\lambda)$ for negative advection speed ($a < 0$, $0 \le \lambda \le 1$). -/
@[expose] noncomputable def negSpeedBlocks (N : ℕ) (lam : ℝ) (r : ZMod N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (if r = 0 then blockA0 lam else 0) + (if r = 1 then blockA1 lam else 0)

theorem negSpeedBlocks_def (N : ℕ) (lam : ℝ) :
    negSpeedBlocks N lam = fun r ↦
      (if r = 0 then blockA0 lam else 0) + (if r = 1 then blockA1 lam else 0) :=
  rfl

@[simp, grind =]
theorem negSpeedBlocks_apply (N : ℕ) (lam : ℝ) (r : ZMod N) :
    negSpeedBlocks N lam r =
      (if r = 0 then blockA0 lam else 0) + (if r = 1 then blockA1 lam else 0) :=
  rfl

/-- For $N \ge 2$, the continuous Fourier symbol of `negSpeedBlocks N lam` equals
`symbolMatrix lam omega` for all $\omega \in \mathbb{R}$. -/
theorem fourierSymbol_negSpeedBlocks {N : ℕ} [NeZero N] (hN : 2 ≤ N) (lam omega : ℝ) :
    fourierSymbol (negSpeedBlocks N lam) omega = symbolMatrix lam omega := by
  have h1val : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  rw [fourierSymbol_def, symbolMatrix_def]
  simp_rw [negSpeedBlocks_apply, smul_add]
  rw [Finset.sum_add_distrib]
  have hs0 :
      (∑ j : ZMod N,
          Complex.exp (Complex.I * (j.val : ℂ) * (omega : ℂ)) •
            if j = 0 then blockA0 lam else 0) =
        blockA0 lam := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [hj0]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hs1 :
      (∑ j : ZMod N,
          Complex.exp (Complex.I * (j.val : ℂ) * (omega : ℂ)) •
            if j = 1 then blockA1 lam else 0) =
        Complex.exp (Complex.I * (omega : ℂ)) • blockA1 lam := by
    rw [Finset.sum_eq_single 1]
    · simp [h1val]
    · intro j _ hj1
      simp [hj1]
    · intro h1
      exact absurd (Finset.mem_univ 1) h1
  rw [hs0, hs1]

/-- For every $N \ge 1$ (including $N = 1$), the $k$-th discrete Fourier block of
`negSpeedBlocks N lam` equals `symbolMatrix lam (2 * Real.pi * k.val / N)`. -/
theorem discreteFourierBlock_negSpeedBlocks {N : ℕ} [NeZero N] (lam : ℝ) (k : ZMod N) :
    discreteFourierBlock (negSpeedBlocks N lam) k =
      symbolMatrix lam (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) := by
  by_cases hN1 : N = 1
  · subst hN1
    have hz1 : ∀ x : ZMod 1, x = 0 := fun x ↦ Subsingleton.elim x 0
    rw [discreteFourierBlock_def, symbolMatrix_def, fourierSymbol_def]
    simp [Finset.univ_unique, hz1]
  · have hN2 : 2 ≤ N := by
      have h0 := NeZero.ne N
      omega
    rw [discreteFourierBlock_def, fourierSymbol_negSpeedBlocks hN2]

/-- The $2N \times 2N$ evolution matrix $A(\lambda)$ of the $\mathbb{P}_2$ semi-Lagrangian scheme
for negative advection speed ($a < 0$, $0 \le \lambda \le 1$). -/
@[expose] noncomputable def negSpeedMatrix (N : ℕ) [NeZero N] (lam : ℝ) :
    Matrix (ZMod (2 * N)) (ZMod (2 * N)) ℂ :=
  Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) (blockCirculant (negSpeedBlocks N lam))

theorem negSpeedMatrix_def (N : ℕ) [NeZero N] (lam : ℝ) :
    negSpeedMatrix N lam =
      Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N)
        (blockCirculant (negSpeedBlocks N lam)) :=
  rfl

@[simp]
theorem negSpeedMatrix_apply (N : ℕ) [NeZero N] (lam : ℝ) (i j : ZMod (2 * N)) :
    negSpeedMatrix N lam i j =
      blockCirculant (negSpeedBlocks N lam)
        ((gridBlockEquiv N).symm i) ((gridBlockEquiv N).symm j) :=
  rfl

private lemma negSpeedMatrix_mulVec_block (N : ℕ) [NeZero N] (lam : ℝ)
    (v : ZMod (2 * N) → ℂ) (m : ZMod N) (α : Fin 2) :
    (negSpeedMatrix N lam *ᵥ v) (gridBlockEquiv N (m, α)) =
      blockA0 lam α 0 * v (gridBlockEquiv N (m, 0)) +
        blockA0 lam α 1 * v (gridBlockEquiv N (m, 1)) +
        blockA1 lam α 0 * v (gridBlockEquiv N (m + 1, 0)) := by
  have hmul :
      (negSpeedMatrix N lam *ᵥ v) (gridBlockEquiv N (m, α)) =
        (blockCirculant (negSpeedBlocks N lam) *ᵥ fun p ↦ v (gridBlockEquiv N p)) (m, α) := by
    simp only [Matrix.mulVec, dotProduct, negSpeedMatrix_apply, Equiv.symm_apply_apply]
    have hsum := ((gridBlockEquiv N).sum_comp fun j ↦
      blockCirculant (negSpeedBlocks N lam) (m, α) ((gridBlockEquiv N).symm j) * v j).symm
    simpa only [Equiv.symm_apply_apply] using hsum
  rw [hmul, blockCirculant_mulVec]
  simp only [negSpeedBlocks_apply, Matrix.add_mulVec, Pi.add_apply]
  rw [Finset.sum_add_distrib]
  have hs0 :
      (∑ j : ZMod N, ((if j - m = 0 then blockA0 lam else 0) *ᵥ fun β ↦
          v (gridBlockEquiv N (j, β))) α) =
        blockA0 lam α 0 * v (gridBlockEquiv N (m, 0)) +
          blockA0 lam α 1 * v (gridBlockEquiv N (m, 1)) := by
    rw [Finset.sum_eq_single m]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro j _ hjm
      have hne : j - m ≠ 0 := sub_ne_zero.mpr hjm
      simp [hne]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  have hs1 :
      (∑ j : ZMod N, ((if j - m = 1 then blockA1 lam else 0) *ᵥ fun β ↦
          v (gridBlockEquiv N (j, β))) α) =
        blockA1 lam α 0 * v (gridBlockEquiv N (m + 1, 0)) := by
    rw [Finset.sum_eq_single (m + 1)]
    · simp only [add_sub_cancel_left, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases α <;> simp [blockA1_apply_zero_one, blockA1_apply_one_one]
    · intro j _ hjm1
      have hne : j - m ≠ 1 := fun h ↦ hjm1 (eq_add_of_sub_eq' (by simpa [add_comm] using h))
      simp [hne]
    · intro hm1
      exact absurd (Finset.mem_univ (m + 1)) hm1
  rw [hs0, hs1]

/-- Update formula of $A(\lambda)$ at even grid nodes ($i$ even). -/
theorem negSpeedMatrix_mulVec_even (N : ℕ) [NeZero N] (lam : ℝ)
    (v : ZMod (2 * N) → ℂ) {i : ZMod (2 * N)} (hi : Even i.val) :
    (negSpeedMatrix N lam *ᵥ v) i =
      (lagrangeP2_0 lam : ℂ) * v i +
        (lagrangeP2_1 lam : ℂ) * v (i + 1) +
        (lagrangeP2_2 lam : ℂ) * v (i + 2) := by
  rcases hi with ⟨k, hk⟩
  let m : ZMod N := ((i.val / 2 : ℕ) : ZMod N)
  have hi_lt : i.val < 2 * N := ZMod.val_lt i
  have hm_val : m.val = i.val / 2 := ZMod.val_cast_of_lt (by omega)
  have h2m : 2 * m.val = i.val := by omega
  have heq0 : gridBlockEquiv N (m, 0) = i := by
    simp [gridBlockEquiv_apply, h2m]
  have heq1 : gridBlockEquiv N (m, 1) = i + 1 := by
    simp only [gridBlockEquiv_apply, Fin.val_one, h2m, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_zmod_val]
  have heq2 : gridBlockEquiv N (m + 1, 0) = i + 2 := by
    have h1 : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := by simp
    simp only [gridBlockEquiv_apply, Fin.val_zero, add_zero, h1, two_mul_zmod_add_cast, h2m]
    push_cast
    simp
  have h0 := negSpeedMatrix_mulVec_block N lam v m 0
  rw [heq0, heq1, heq2, blockA0_apply_zero_zero, blockA0_apply_zero_one,
    blockA1_apply_zero_zero] at h0
  exact h0

/-- Update formula of $A(\lambda)$ at odd grid nodes ($i$ odd). -/
theorem negSpeedMatrix_mulVec_odd (N : ℕ) [NeZero N] (lam : ℝ)
    (v : ZMod (2 * N) → ℂ) {i : ZMod (2 * N)} (hi : Odd i.val) :
    (negSpeedMatrix N lam *ᵥ v) i =
      (lagrangeP2_0 (1 + lam) : ℂ) * v (i - 1) +
        (lagrangeP2_1 (1 + lam) : ℂ) * v i +
        (lagrangeP2_2 (1 + lam) : ℂ) * v (i + 1) := by
  rcases hi with ⟨k, hk⟩
  let m : ZMod N := ((i.val / 2 : ℕ) : ZMod N)
  have hi_lt : i.val < 2 * N := ZMod.val_lt i
  have hm_val : m.val = i.val / 2 := ZMod.val_cast_of_lt (by omega)
  have h2m : 2 * m.val + 1 = i.val := by omega
  have heq0 : gridBlockEquiv N (m, 0) = i - 1 := by
    have hsub1 : ((2 * m.val : ℕ) : ZMod (2 * N)) + 1 = i := by
      have : ((2 * m.val + 1 : ℕ) : ZMod (2 * N)) = i := by
        rw [h2m, ZMod.natCast_zmod_val]
      simpa [Nat.cast_add] using this
    simp only [gridBlockEquiv_apply, Fin.val_zero, add_zero]
    exact eq_sub_of_add_eq hsub1
  have heq1 : gridBlockEquiv N (m, 1) = i := by
    simp [gridBlockEquiv_apply, h2m]
  have heq2 : gridBlockEquiv N (m + 1, 0) = i + 1 := by
    have h1 : (1 : ZMod N) = ((1 : ℕ) : ZMod N) := by simp
    simp only [gridBlockEquiv_apply, Fin.val_zero, add_zero, h1, two_mul_zmod_add_cast]
    have h2 : 2 * m.val + 2 * 1 = i.val + 1 := by omega
    rw [h2]
    push_cast
    simp
  have h1 := negSpeedMatrix_mulVec_block N lam v m 1
  rw [heq0, heq1, heq2, blockA0_apply_one_zero, blockA0_apply_one_one,
    blockA1_apply_one_zero] at h1
  exact h1

/-- Uniform $L^2$ operator norm bound $\|A(\lambda)^n\|_2 \le 100$ for all $N \ge 1$,
$\lambda \in [0, 1]$, and $n \in \mathbb{N}$. -/
theorem l2_opNorm_negSpeedMatrix_pow_le {N : ℕ} [NeZero N] {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ‖(negSpeedMatrix N lam) ^ n‖ ≤ 100 := by
  rw [negSpeedMatrix_def, reindex_gridBlockEquiv_pow, l2_opNorm_reindex_gridBlockEquiv,
    blockCirculant_pow_eq_conj_blockDiag]
  have hdiag :
      ‖blockDiagReindex
          (fun k ↦ (discreteFourierBlock (negSpeedBlocks N lam) k) ^ n)‖ ≤ 100 := by
    refine l2_opNorm_blockDiagReindex_le _ (by norm_num) fun k ↦ ?_
    rw [discreteFourierBlock_negSpeedBlocks]
    exact (l2_opNorm_symbolMatrix_pow_le_l2CondNumber hlam _ n).trans
      (l2CondNumber_eigenvectorMatrix_le hlam _)
  have hU : ‖unitaryBlockDftMatrix N (Fin 2)‖ ≤ 1 := l2_opNorm_unitaryBlockDftMatrix_le N (Fin 2)
  have hUstar : ‖(unitaryBlockDftMatrix N (Fin 2))ᴴ‖ ≤ 1 :=
    l2_opNorm_conjTranspose_unitaryBlockDftMatrix_le N (Fin 2)
  calc
    ‖(unitaryBlockDftMatrix N (Fin 2))ᴴ *
        blockDiagReindex (fun k ↦ (discreteFourierBlock (negSpeedBlocks N lam) k) ^ n) *
        unitaryBlockDftMatrix N (Fin 2)‖
      ≤ ‖(unitaryBlockDftMatrix N (Fin 2))ᴴ *
          blockDiagReindex (fun k ↦ (discreteFourierBlock (negSpeedBlocks N lam) k) ^ n)‖ *
        ‖unitaryBlockDftMatrix N (Fin 2)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(unitaryBlockDftMatrix N (Fin 2))ᴴ‖ *
          ‖blockDiagReindex (fun k ↦ (discreteFourierBlock (negSpeedBlocks N lam) k) ^ n)‖) *
        ‖unitaryBlockDftMatrix N (Fin 2)‖ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * 100) * 1 := by
      gcongr
    _ = 100 := by ring

end NegativeSpeedOperator

section PositiveSpeedOperator

/-- The node-reversal permutation $j \mapsto -j$ on `ZMod (2 * N)`, fixing $0$ and reversing
$1, \dots, 2N - 1$. -/
@[expose] def reverseRestPerm (N : ℕ) : Equiv.Perm (ZMod (2 * N)) :=
  Equiv.neg (ZMod (2 * N))

theorem reverseRestPerm_def (N : ℕ) :
    reverseRestPerm N = Equiv.neg (ZMod (2 * N)) :=
  rfl

@[simp]
theorem reverseRestPerm_apply (N : ℕ) (j : ZMod (2 * N)) :
    reverseRestPerm N j = -j :=
  rfl

/-- The symmetric unitary permutation matrix $Q$ associated with `reverseRestPerm N`. -/
@[expose] def reverseRestMatrix (N : ℕ) : Matrix (ZMod (2 * N)) (ZMod (2 * N)) ℂ :=
  Matrix.of fun i j ↦ if -i = j then 1 else 0

theorem reverseRestMatrix_def (N : ℕ) :
    reverseRestMatrix N = Matrix.of fun i j ↦ if -i = j then 1 else 0 :=
  rfl

@[simp]
theorem reverseRestMatrix_apply (N : ℕ) (i j : ZMod (2 * N)) :
    reverseRestMatrix N i j = if -i = j then 1 else 0 :=
  rfl

theorem reverseRestMatrix_transpose (N : ℕ) :
    (reverseRestMatrix N)ᵀ = reverseRestMatrix N := by
  ext i j
  simp only [Matrix.transpose_apply, reverseRestMatrix_apply]
  have h : -j = i ↔ -i = j := by
    constructor <;> intro h <;> simp [← h]
  simp [h]

theorem reverseRestMatrix_conjTranspose (N : ℕ) :
    (reverseRestMatrix N)ᴴ = reverseRestMatrix N := by
  ext i j
  simp only [Matrix.conjTranspose_apply, reverseRestMatrix_apply]
  have h : -j = i ↔ -i = j := by
    constructor <;> intro h <;> simp [← h]
  by_cases hij : -i = j
  · simp [hij, h.mpr hij]
  · have hji : ¬ -j = i := fun h' ↦ hij (h.mp h')
    simp [hij, hji]

theorem reverseRestMatrix_mul_self (N : ℕ) [NeZero N] :
    reverseRestMatrix N * reverseRestMatrix N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, reverseRestMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-i)]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro k _ hki
    have hne : -i ≠ k := Ne.symm hki
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ (-i)) hi

theorem reverseRestMatrix_inv (N : ℕ) [NeZero N] :
    (reverseRestMatrix N)⁻¹ = reverseRestMatrix N :=
  Matrix.inv_eq_right_inv (reverseRestMatrix_mul_self N)

theorem reverseRestMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    reverseRestMatrix N ∈ Matrix.unitaryGroup (ZMod (2 * N)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change reverseRestMatrix N * (reverseRestMatrix N)ᴴ = 1
  rw [reverseRestMatrix_conjTranspose, reverseRestMatrix_mul_self]

theorem l2_opNorm_reverseRestMatrix (N : ℕ) [NeZero N] :
    ‖reverseRestMatrix N‖ = 1 := by
  have h1 : (reverseRestMatrix N)ᴴ * reverseRestMatrix N = 1 := by
    rw [reverseRestMatrix_conjTranspose, reverseRestMatrix_mul_self]
  have hsq : ‖reverseRestMatrix N‖ * ‖reverseRestMatrix N‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h1, norm_one]
  nlinarith [norm_nonneg (reverseRestMatrix N)]

theorem l2CondNumber_reverseRestMatrix (N : ℕ) [NeZero N] :
    (reverseRestMatrix N).l2CondNumber = 1 :=
  Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (reverseRestMatrix_mem_unitaryGroup N)

/-- The $2N \times 2N$ evolution matrix $B(\lambda)$ of the $\mathbb{P}_2$ semi-Lagrangian scheme
for positive advection speed ($a > 0$, $0 \le \lambda \le 1$). -/
@[expose] noncomputable def posSpeedMatrix (N : ℕ) (lam : ℝ) :
    Matrix (ZMod (2 * N)) (ZMod (2 * N)) ℂ :=
  Matrix.of fun i j ↦
    if Even i.val then
      (if j = i then (lagrangeP2_0 lam : ℂ) else 0) +
        (if j = i - 1 then (lagrangeP2_1 lam : ℂ) else 0) +
        (if j = i - 2 then (lagrangeP2_2 lam : ℂ) else 0)
    else
      (if j = i - 1 then (lagrangeP2_0 (1 - lam) : ℂ) else 0) +
        (if j = i then (lagrangeP2_1 (1 - lam) : ℂ) else 0) +
        (if j = i + 1 then (lagrangeP2_2 (1 - lam) : ℂ) else 0)

theorem posSpeedMatrix_def (N : ℕ) (lam : ℝ) :
    posSpeedMatrix N lam =
      Matrix.of fun i j ↦
        if Even i.val then
          (if j = i then (lagrangeP2_0 lam : ℂ) else 0) +
            (if j = i - 1 then (lagrangeP2_1 lam : ℂ) else 0) +
            (if j = i - 2 then (lagrangeP2_2 lam : ℂ) else 0)
        else
          (if j = i - 1 then (lagrangeP2_0 (1 - lam) : ℂ) else 0) +
            (if j = i then (lagrangeP2_1 (1 - lam) : ℂ) else 0) +
            (if j = i + 1 then (lagrangeP2_2 (1 - lam) : ℂ) else 0) :=
  rfl

@[simp]
theorem posSpeedMatrix_apply (N : ℕ) (lam : ℝ) (i j : ZMod (2 * N)) :
    posSpeedMatrix N lam i j =
      if Even i.val then
        (if j = i then (lagrangeP2_0 lam : ℂ) else 0) +
          (if j = i - 1 then (lagrangeP2_1 lam : ℂ) else 0) +
          (if j = i - 2 then (lagrangeP2_2 lam : ℂ) else 0)
      else
        (if j = i - 1 then (lagrangeP2_0 (1 - lam) : ℂ) else 0) +
          (if j = i then (lagrangeP2_1 (1 - lam) : ℂ) else 0) +
          (if j = i + 1 then (lagrangeP2_2 (1 - lam) : ℂ) else 0) :=
  rfl

/-- Update formula of $B(\lambda)$ at even grid nodes ($i$ even). -/
theorem posSpeedMatrix_mulVec_even (N : ℕ) [NeZero N] (lam : ℝ)
    (v : ZMod (2 * N) → ℂ) {i : ZMod (2 * N)} (hi : Even i.val) :
    (posSpeedMatrix N lam *ᵥ v) i =
      (lagrangeP2_0 lam : ℂ) * v i +
        (lagrangeP2_1 lam : ℂ) * v (i - 1) +
        (lagrangeP2_2 lam : ℂ) * v (i - 2) := by
  simp only [Matrix.mulVec, dotProduct, posSpeedMatrix_apply, hi, ↓reduceIte, add_mul, ite_mul,
    zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

/-- Update formula of $B(\lambda)$ at odd grid nodes ($i$ odd). -/
theorem posSpeedMatrix_mulVec_odd (N : ℕ) [NeZero N] (lam : ℝ)
    (v : ZMod (2 * N) → ℂ) {i : ZMod (2 * N)} (hi : Odd i.val) :
    (posSpeedMatrix N lam *ᵥ v) i =
      (lagrangeP2_0 (1 - lam) : ℂ) * v (i - 1) +
        (lagrangeP2_1 (1 - lam) : ℂ) * v i +
        (lagrangeP2_2 (1 - lam) : ℂ) * v (i + 1) := by
  have hnot : ¬ Even i.val := Nat.not_even_iff_odd.mpr hi
  simp only [Matrix.mulVec, dotProduct, posSpeedMatrix_apply, hnot, ↓reduceIte, add_mul, ite_mul,
    zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

private lemma even_val_neg_zmod_two_mul {N : ℕ} [NeZero N] (i : ZMod (2 * N)) :
    Even (-i).val ↔ Even i.val := by
  by_cases hi : i = 0
  · subst hi
    simp
  · have : NeZero i := ⟨hi⟩
    have hval : (-i).val = 2 * N - i.val := ZMod.val_neg_of_ne_zero i
    have hlt : i.val < 2 * N := ZMod.val_lt i
    have hsum : (2 * N - i.val) + i.val = 2 * N := Nat.sub_add_cancel hlt.le
    have hevsum : Even ((2 * N - i.val) + i.val) := hsum.symm ▸ even_two_mul N
    rw [hval]
    exact Nat.even_add.mp hevsum

private lemma negSpeedMatrix_entry_eq (N : ℕ) [NeZero N] (lam : ℝ) (i j : ZMod (2 * N)) :
    negSpeedMatrix N lam i j =
      if Even i.val then
        (if j = i then (lagrangeP2_0 lam : ℂ) else 0) +
          (if j = i + 1 then (lagrangeP2_1 lam : ℂ) else 0) +
          (if j = i + 2 then (lagrangeP2_2 lam : ℂ) else 0)
      else
        (if j = i - 1 then (lagrangeP2_0 (1 + lam) : ℂ) else 0) +
          (if j = i then (lagrangeP2_1 (1 + lam) : ℂ) else 0) +
          (if j = i + 1 then (lagrangeP2_2 (1 + lam) : ℂ) else 0) := by
  let v : ZMod (2 * N) → ℂ := fun k ↦ if k = j then 1 else 0
  have hv : negSpeedMatrix N lam i j = (negSpeedMatrix N lam *ᵥ v) i := by
    simp [Matrix.mulVec, dotProduct, v]
  rw [hv]
  by_cases hi : Even i.val
  · simp only [hi, ↓reduceIte]
    rw [negSpeedMatrix_mulVec_even N lam v hi]
    simp [v, eq_comm]
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hi
    simp only [hi, ↓reduceIte]
    rw [negSpeedMatrix_mulVec_odd N lam v hodd]
    simp [v, eq_comm]

/-- Similarity relation $B(\lambda) = Q^{-1} A(\lambda) Q$ connecting the positive-speed and
negative-speed evolution matrices. -/
theorem posSpeedMatrix_eq_conj (N : ℕ) [NeZero N] (lam : ℝ) :
    posSpeedMatrix N lam =
      (reverseRestMatrix N)⁻¹ * negSpeedMatrix N lam * reverseRestMatrix N := by
  rw [reverseRestMatrix_inv]
  ext i j
  have hconj :
      (reverseRestMatrix N * negSpeedMatrix N lam * reverseRestMatrix N) i j =
        negSpeedMatrix N lam (-i) (-j) := by
    simp only [Matrix.mul_apply, reverseRestMatrix_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single (-j)]
    · simp
    · intro k _ hkj
      have hne : -k ≠ j := fun h ↦ hkj (by simpa using congrArg Neg.neg h)
      simp [hne]
    · intro hj
      exact absurd (Finset.mem_univ (-j)) hj
  rw [hconj, negSpeedMatrix_entry_eq, posSpeedMatrix_apply]
  by_cases hi : Even i.val
  · have hneg_i : Even (-i).val := (even_val_neg_zmod_two_mul i).mpr hi
    simp only [hi, hneg_i, ↓reduceIte]
    have h0 : (-j = -i) ↔ (j = i) := neg_inj
    have h1 : (-j = -i + 1) ↔ (j = i - 1) := by
      constructor <;> intro h
      · calc
          j = -(-j) := (neg_neg j).symm
          _ = -(-i + 1) := by rw [h]
          _ = i - 1 := by ring
      · rw [h]
        ring
    have h2 : (-j = -i + 2) ↔ (j = i - 2) := by
      constructor <;> intro h
      · calc
          j = -(-j) := (neg_neg j).symm
          _ = -(-i + 2) := by rw [h]
          _ = i - 2 := by ring
      · rw [h]
        ring
    simp [h0, h1, h2]
  · have hneg_i : ¬ Even (-i).val := fun h ↦ hi ((even_val_neg_zmod_two_mul i).mp h)
    simp only [hi, hneg_i, ↓reduceIte, lagrangeP2_0_one_sub, lagrangeP2_1_one_sub,
      lagrangeP2_2_one_sub]
    have h0 : (-j = -i) ↔ (j = i) := neg_inj
    have h1 : (-j = -i - 1) ↔ (j = i + 1) := by
      constructor <;> intro h
      · calc
          j = -(-j) := (neg_neg j).symm
          _ = -(-i - 1) := by rw [h]
          _ = i + 1 := by ring
      · rw [h]
        ring
    have h2 : (-j = -i + 1) ↔ (j = i - 1) := by
      constructor <;> intro h
      · calc
          j = -(-j) := (neg_neg j).symm
          _ = -(-i + 1) := by rw [h]
          _ = i - 1 := by ring
      · rw [h]
        ring
    simp only [h0, h1, h2]
    ring

/-- Uniform $L^2$ operator norm bound $\|B(\lambda)^n\|_2 \le 100$ for all $N \ge 1$,
$\lambda \in [0, 1]$, and $n \in \mathbb{N}$. -/
theorem l2_opNorm_posSpeedMatrix_pow_le {N : ℕ} [NeZero N] {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ‖(posSpeedMatrix N lam) ^ n‖ ≤ 100 := by
  have hpow :
      (posSpeedMatrix N lam) ^ n =
        (reverseRestMatrix N)⁻¹ * (negSpeedMatrix N lam) ^ n * reverseRestMatrix N := by
    induction n with
    | zero =>
      simp [reverseRestMatrix_inv, reverseRestMatrix_mul_self]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, posSpeedMatrix_eq_conj]
      calc
        ((reverseRestMatrix N)⁻¹ * (negSpeedMatrix N lam) ^ n * reverseRestMatrix N) *
              ((reverseRestMatrix N)⁻¹ * negSpeedMatrix N lam * reverseRestMatrix N)
          = (reverseRestMatrix N)⁻¹ * (negSpeedMatrix N lam) ^ n *
              (reverseRestMatrix N * (reverseRestMatrix N)⁻¹) *
              negSpeedMatrix N lam * reverseRestMatrix N := by
            simp only [Matrix.mul_assoc]
        _ = (reverseRestMatrix N)⁻¹ *
              ((negSpeedMatrix N lam) ^ n * negSpeedMatrix N lam) *
              reverseRestMatrix N := by
            rw [reverseRestMatrix_inv, reverseRestMatrix_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hpow, reverseRestMatrix_inv]
  have hQ : ‖reverseRestMatrix N‖ = 1 := l2_opNorm_reverseRestMatrix N
  have hA : ‖(negSpeedMatrix N lam) ^ n‖ ≤ 100 := l2_opNorm_negSpeedMatrix_pow_le hlam n
  calc
    ‖reverseRestMatrix N * (negSpeedMatrix N lam) ^ n * reverseRestMatrix N‖
      ≤ ‖reverseRestMatrix N * (negSpeedMatrix N lam) ^ n‖ * ‖reverseRestMatrix N‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖reverseRestMatrix N‖ * ‖(negSpeedMatrix N lam) ^ n‖) * ‖reverseRestMatrix N‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * 100) * 1 := by
        rw [hQ]
        gcongr
    _ = 100 := by ring

end PositiveSpeedOperator

section EvenShiftAndCommutativity

/-- The $2 \times 2$ block sequence $R_0, \dots, R_{N-1}$ with $R_k = I_2$ and $R_l = 0$ for
$l \ne k$, generating the even-position shift matrix $R(k)$. -/
@[expose] def evenShiftBlocks (N : ℕ) (k : ZMod N) (r : ZMod N) : Matrix (Fin 2) (Fin 2) ℂ :=
  if r = k then 1 else 0

theorem evenShiftBlocks_def (N : ℕ) (k : ZMod N) :
    evenShiftBlocks N k = fun r ↦ if r = k then 1 else 0 :=
  rfl

@[simp, grind =]
theorem evenShiftBlocks_apply (N : ℕ) (k r : ZMod N) :
    evenShiftBlocks N k r = if r = k then 1 else 0 :=
  rfl

/-- The $2N \times 2N$ block-circulant permutation matrix $R(k)$ performing a circular shift of
$2k$ positions on the periodic grid `ZMod (2 * N)`. -/
@[expose] def evenShiftMatrix (N : ℕ) [NeZero N] (k : ZMod N) :
    Matrix (ZMod (2 * N)) (ZMod (2 * N)) ℂ :=
  Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N) (blockCirculant (evenShiftBlocks N k))

theorem evenShiftMatrix_def (N : ℕ) [NeZero N] (k : ZMod N) :
    evenShiftMatrix N k =
      Matrix.reindex (gridBlockEquiv N) (gridBlockEquiv N)
        (blockCirculant (evenShiftBlocks N k)) :=
  rfl

@[simp]
theorem evenShiftMatrix_apply (N : ℕ) [NeZero N] (k : ZMod N) (i j : ZMod (2 * N)) :
    evenShiftMatrix N k i j =
      blockCirculant (evenShiftBlocks N k)
        ((gridBlockEquiv N).symm i) ((gridBlockEquiv N).symm j) :=
  rfl

private lemma evenShiftMatrix_entry_eq (N : ℕ) [NeZero N] (k : ZMod N) (i j : ZMod (2 * N)) :
    evenShiftMatrix N k i j = if j = i + ((2 * k.val : ℕ) : ZMod (2 * N)) then 1 else 0 := by
  let m : ZMod N := ((i.val / 2 : ℕ) : ZMod N)
  let α : Fin 2 := ⟨i.val % 2, Nat.mod_lt i.val (by omega)⟩
  have hsymm_i : (gridBlockEquiv N).symm i = (m, α) := rfl
  have hi_eq : gridBlockEquiv N (m, α) = i := (gridBlockEquiv N).apply_symm_apply i
  have hm_lt : m.val < N := ZMod.val_lt m
  have hα_lt : α.val < 2 := α.isLt
  have hval2 : ((2 * m.val + α.val : ℕ) : ZMod (2 * N)).val = 2 * m.val + α.val :=
    ZMod.val_cast_of_lt (by omega)
  have hi_val : 2 * m.val + α.val = i.val := by
    rw [← hval2, ← gridBlockEquiv_apply, hi_eq]
  have hshift : gridBlockEquiv N (m + k, α) = i + ((2 * k.val : ℕ) : ZMod (2 * N)) := by
    have hk_add : m + k = m + ((k.val : ℕ) : ZMod N) := by rw [ZMod.natCast_zmod_val]
    rw [gridBlockEquiv_apply, hk_add, Nat.cast_add, two_mul_zmod_add_cast]
    have harith : 2 * m.val + 2 * k.val + α.val = i.val + 2 * k.val := by omega
    rw [← Nat.cast_add, harith, Nat.cast_add, ZMod.natCast_zmod_val]
  by_cases hj : j = i + ((2 * k.val : ℕ) : ZMod (2 * N))
  · subst hj
    rw [← hshift, evenShiftMatrix_apply, hsymm_i, Equiv.symm_apply_apply]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, evenShiftMatrix_apply, hsymm_i,
      blockCirculant_apply, evenShiftBlocks_apply]
    set q := (gridBlockEquiv N).symm j
    by_cases hq1 : q.1 - m = k
    · have hq1_eq : q.1 = m + k := (eq_add_of_sub_eq hq1).trans (add_comm k m)
      have hq2 : q.2 ≠ α := by
        intro hq2
        have hq_eq : q = (m + k, α) := Prod.ext hq1_eq hq2
        apply hj
        calc
          j = gridBlockEquiv N q := ((gridBlockEquiv N).apply_symm_apply j).symm
          _ = gridBlockEquiv N (m + k, α) := by rw [hq_eq]
          _ = i + ((2 * k.val : ℕ) : ZMod (2 * N)) := hshift
      simp [hq1, Ne.symm hq2]
    · simp [hq1]

/-- Action of $R(k)$ on vectors: $(R(k) v)_i = v_{i + 2k}$. -/
theorem evenShiftMatrix_mulVec {N : ℕ} [NeZero N] (k : ZMod N) (v : ZMod (2 * N) → ℂ)
    (i : ZMod (2 * N)) :
    (evenShiftMatrix N k *ᵥ v) i = v (i + ((2 * k.val : ℕ) : ZMod (2 * N))) := by
  simp only [Matrix.mulVec, dotProduct, evenShiftMatrix_entry_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- $R(k)$ is a unitary matrix on `ZMod (2 * N)`. -/
theorem evenShiftMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] (k : ZMod N) :
    evenShiftMatrix N k ∈ Matrix.unitaryGroup (ZMod (2 * N)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, evenShiftMatrix_entry_eq]
  rw [Finset.sum_eq_single (i + ((2 * k.val : ℕ) : ZMod (2 * N)))]
  · by_cases hij : i = j <;> simp [hij]
  · intro x _ hx
    simp only [hx, ↓reduceIte, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Every power $R(k)^n$ of the even shift matrix has $L^2$ operator norm at most $1$. -/
theorem l2_opNorm_evenShiftMatrix_pow_le (N : ℕ) [NeZero N] (k : ZMod N) (n : ℕ) :
    ‖(evenShiftMatrix N k) ^ n‖ ≤ 1 := by
  have hmem : (evenShiftMatrix N k) ^ n ∈ Matrix.unitaryGroup (ZMod (2 * N)) ℂ :=
    pow_mem (evenShiftMatrix_mem_unitaryGroup N k) n
  have h1 : ((evenShiftMatrix N k) ^ n)ᴴ * (evenShiftMatrix N k) ^ n = 1 :=
    Unitary.star_mul_self_of_mem hmem
  have hsq : ‖(evenShiftMatrix N k) ^ n‖ * ‖(evenShiftMatrix N k) ^ n‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h1]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg ((evenShiftMatrix N k) ^ n)]

/-- Lemma 4 (part 1): $A(\lambda)$ commutes with $R(k)$ for all $\lambda \in \mathbb{R}$ and
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem lemma4_commute_negSpeed_evenShift {N : ℕ} [NeZero N] (lam : ℝ) (k : ZMod N) :
    Commute (negSpeedMatrix N lam) (evenShiftMatrix N k) := by
  unfold Commute SemiconjBy
  rw [negSpeedMatrix_def, evenShiftMatrix_def, ← reindex_mul_self, ← reindex_mul_self]
  congr 1
  refine blockCirculant_comm_of_blocks_comm _ _ fun r s ↦ ?_
  simp only [evenShiftBlocks_apply]
  split_ifs <;> simp

/-- Lemma 4 (part 2): $B(\lambda)$ commutes with $R(k)$ for all $\lambda \in \mathbb{R}$ and
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem lemma4_commute_posSpeed_evenShift {N : ℕ} [NeZero N] (lam : ℝ) (k : ZMod N) :
    Commute (posSpeedMatrix N lam) (evenShiftMatrix N k) := by
  unfold Commute SemiconjBy
  ext i j
  set s : ZMod (2 * N) := ((2 * k.val : ℕ) : ZMod (2 * N))
  have hlhs :
      (posSpeedMatrix N lam * evenShiftMatrix N k) i j = posSpeedMatrix N lam i (j - s) := by
    simp only [Matrix.mul_apply, evenShiftMatrix_entry_eq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (j - s)]
    · have hself : j = j - s + s := (sub_add_cancel j s).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hself h]
    · intro r _ hrs
      have hne : ¬ (j = r + s) := fun h ↦ hrs (eq_sub_of_add_eq h.symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · intro hjs
      exact absurd (Finset.mem_univ (j - s)) hjs
  have hrhs :
      (evenShiftMatrix N k * posSpeedMatrix N lam) i j = posSpeedMatrix N lam (i + s) j := by
    simp only [Matrix.mul_apply, evenShiftMatrix_entry_eq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, s]
  rw [hlhs, hrhs]
  have heven_s : Even s.val := by
    have hs_lt : 2 * k.val < 2 * N := by
      have := ZMod.val_lt k
      omega
    have hs_val : s.val = 2 * k.val := ZMod.val_cast_of_lt hs_lt
    exact ⟨k.val, by omega⟩
  have heven_add : Even (i + s).val ↔ Even i.val := by
    have hmod : (i + s).val ≡ i.val + s.val [MOD 2 * N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp hmod
    push_cast at hq
    rcases heven_s with ⟨c, hc⟩
    have hlin : ((i + s).val : ℤ) = (i.val : ℤ) + 2 * ((c : ℤ) - (N : ℤ) * q) := by
      linarith
    have hpar : ((i + s).val : ℤ) % 2 = (i.val : ℤ) % 2 := by omega
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨i.val / 2, by omega⟩
    · rintro ⟨a, ha⟩
      exact ⟨(i + s).val / 2, by omega⟩
  have hc0 : (j - s = i) ↔ (j = i + s) := sub_eq_iff_eq_add
  have hc1 : (j - s = i - 1) ↔ (j = (i + s) - 1) := by
    constructor <;> intro h
    · calc
        j = (j - s) + s := (sub_add_cancel j s).symm
        _ = (i - 1) + s := by rw [h]
        _ = (i + s) - 1 := by ring
    · rw [h]
      ring
  have hc2 : (j - s = i - 2) ↔ (j = (i + s) - 2) := by
    constructor <;> intro h
    · calc
        j = (j - s) + s := (sub_add_cancel j s).symm
        _ = (i - 2) + s := by rw [h]
        _ = (i + s) - 2 := by ring
    · rw [h]
      ring
  have hc3 : (j - s = i + 1) ↔ (j = (i + s) + 1) := by
    constructor <;> intro h
    · calc
        j = (j - s) + s := (sub_add_cancel j s).symm
        _ = (i + 1) + s := by rw [h]
        _ = (i + s) + 1 := by ring
    · rw [h]
      ring
  simp only [posSpeedMatrix_apply, heven_add, hc0, hc1, hc2, hc3]

/-- Lemma 4: both $A(\lambda)$ and $B(\lambda)$ commute with $R(k)$. -/
theorem lemma4_commute_evenShift {N : ℕ} [NeZero N] (lam : ℝ) (k : ZMod N) :
    Commute (negSpeedMatrix N lam) (evenShiftMatrix N k) ∧
      Commute (posSpeedMatrix N lam) (evenShiftMatrix N k) :=
  ⟨lemma4_commute_negSpeed_evenShift lam k, lemma4_commute_posSpeed_evenShift lam k⟩

/-- The circular unit shift matrix on `ZMod (2 * N)` shifting indices by $+1$ modulo $2N$. -/
@[expose] def oddUnitShiftMatrix (N : ℕ) : Matrix (ZMod (2 * N)) (ZMod (2 * N)) ℂ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

theorem oddUnitShiftMatrix_def (N : ℕ) :
    oddUnitShiftMatrix N = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 :=
  rfl

@[simp]
theorem oddUnitShiftMatrix_apply (N : ℕ) (i j : ZMod (2 * N)) :
    oddUnitShiftMatrix N i j = if j = i + 1 then 1 else 0 :=
  rfl

/-- Commutativity fails in general for an odd circular shift: for $N \ge 2$ and $\lambda = 1/2$,
$A(1/2)$ does not commute with `oddUnitShiftMatrix N`. -/
theorem not_commute_negSpeed_oddUnitShift {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ¬ Commute (negSpeedMatrix N (1 / 2)) (oddUnitShiftMatrix N) := by
  intro hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  have hlhs :
      (negSpeedMatrix N (1 / 2) * oddUnitShiftMatrix N) 0 1 = negSpeedMatrix N (1 / 2) 0 0 := by
    simp only [Matrix.mul_apply, oddUnitShiftMatrix_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have hne : (1 : ZMod (2 * N)) ≠ k + 1 := fun h ↦ hk0 (by linear_combination -h)
      simp [hne]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hrhs :
      (oddUnitShiftMatrix N * negSpeedMatrix N (1 / 2)) 0 1 = negSpeedMatrix N (1 / 2) 1 1 := by
    simp only [Matrix.mul_apply, oddUnitShiftMatrix_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
  have h1_val : (1 : ZMod (2 * N)).val = 1 := ZMod.val_one'' (by omega)
  have h2_val : (2 : ZMod (2 * N)).val = 2 := by
    have h2 : (2 : ZMod (2 * N)) = ((2 : ℕ) : ZMod (2 * N)) := by simp
    rw [h2]
    exact ZMod.val_cast_of_lt (by omega)
  have h1_ne_0 : (1 : ZMod (2 * N)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [h1_val, ZMod.val_zero] at hv
    omega
  have h2_ne_0 : (2 : ZMod (2 * N)) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [h2_val, ZMod.val_zero] at hv
    omega
  have h0_ne_2 : (0 : ZMod (2 * N)) ≠ 2 := h2_ne_0.symm
  have h0_ne_1 : (0 : ZMod (2 * N)) ≠ 1 := h1_ne_0.symm
  have h1_ne_2 : (1 : ZMod (2 * N)) ≠ 2 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [h1_val, h2_val] at hv
    omega
  have hA00 : negSpeedMatrix N (1 / 2) 0 0 = (3 / 8 : ℂ) := by
    rw [negSpeedMatrix_entry_eq]
    simp only [ZMod.val_zero, Even.zero, ↓reduceIte, zero_add, h0_ne_1, h0_ne_2,
      lagrangeP2_0_apply]
    norm_num
  have hA11 : negSpeedMatrix N (1 / 2) 1 1 = (3 / 4 : ℂ) := by
    rw [negSpeedMatrix_entry_eq]
    have hnot : ¬ Even (1 : ZMod (2 * N)).val := by simp [h1_val]
    have h10 : ¬ ((1 : ZMod (2 * N)) = 1 - 1) := by
      rw [sub_self]
      exact h1_ne_0
    have h12 : ¬ ((1 : ZMod (2 * N)) = 1 + 1) := by
      rw [one_add_one_eq_two]
      exact h1_ne_2
    simp only [hnot, h10, h12, ↓reduceIte, lagrangeP2_1_apply]
    norm_num
  rw [hlhs, hrhs, hA00, hA11] at h01
  norm_num at h01

/-- Uniform $L^2$ operator norm bound $\|(A(\lambda) R(k))^n\|_2 \le 100$. -/
theorem l2_opNorm_negSpeed_mul_evenShift_pow_le {N : ℕ} [NeZero N] {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (k : ZMod N) (n : ℕ) :
    ‖(negSpeedMatrix N lam * evenShiftMatrix N k) ^ n‖ ≤ 100 := by
  rw [(lemma4_commute_negSpeed_evenShift lam k).mul_pow]
  calc
    ‖(negSpeedMatrix N lam) ^ n * (evenShiftMatrix N k) ^ n‖
      ≤ ‖(negSpeedMatrix N lam) ^ n‖ * ‖(evenShiftMatrix N k) ^ n‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ 100 * 1 := by
        gcongr
        · exact l2_opNorm_negSpeedMatrix_pow_le hlam n
        · exact l2_opNorm_evenShiftMatrix_pow_le N k n
    _ = 100 := by ring

/-- Uniform $L^2$ operator norm bound $\|(B(\lambda) R(k))^n\|_2 \le 100$. -/
theorem l2_opNorm_posSpeed_mul_evenShift_pow_le {N : ℕ} [NeZero N] {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (k : ZMod N) (n : ℕ) :
    ‖(posSpeedMatrix N lam * evenShiftMatrix N k) ^ n‖ ≤ 100 := by
  rw [(lemma4_commute_posSpeed_evenShift lam k).mul_pow]
  calc
    ‖(posSpeedMatrix N lam) ^ n * (evenShiftMatrix N k) ^ n‖
      ≤ ‖(posSpeedMatrix N lam) ^ n‖ * ‖(evenShiftMatrix N k) ^ n‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ 100 * 1 := by
        gcongr
        · exact l2_opNorm_posSpeedMatrix_pow_le hlam n
        · exact l2_opNorm_evenShiftMatrix_pow_le N k n
    _ = 100 := by ring

end EvenShiftAndCommutativity

end Papers.arxiv_2610_19806
