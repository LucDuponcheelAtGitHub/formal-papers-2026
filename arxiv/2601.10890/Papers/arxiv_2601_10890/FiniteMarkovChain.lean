module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10890.MarkovPrelims
public import Papers.arxiv_2601_10890.SpectralFavard
public import Papers.arxiv_2601_10890.StochFactorization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite Markov Chains via Doob h-Transform of Truncated Banded Matrices

Spectral theory of finite Markov chains obtained by the discrete-time Doob `h`-transform
`T̂^{[N]} = (λ₀^{[N]})⁻¹ δ(u₀^{⟨N⟩})⁻¹ T^{[N]} δ(u₀^{⟨N⟩})` of leading principal truncations
of semi-infinite matrices admitting a normalized positive bidiagonal factorization, for
*Spectral theory for Markov chains with transition matrix admitting a stochastic bidiagonal
factorization* (`arXiv:2601.10890`). All declarations are proved under standard Lean axioms.

## Main declarations

* Doob `h`-transform and structural properties: `hatTruncMat`, `hatTruncMat_pow_eq`,
  `hatTruncMat_pow_apply`, `hatTruncMat_mulVec_ones`, `isStochasticMatrix_hatTruncMat`,
  `kernel_isStochasticMatrix_hatTruncMat`, `exists_hatTruncMat_pow_pos`,
  `isIrreducible_hatTruncMat`, `hatTruncMat_diag_pos`, `isAperiodic_hatTruncMat`,
  `matrix_isAperiodic_hatTruncMat`, `hatTruncMat_finNormPosBidiagFactorization`,
  `hatTruncMat_finPosBidiagFactorization`, `hatTruncMat_finStochBidiagFactorization`.
* Spectral representation and generating functions: `hatTruncMat_pow_spectral_integral`,
  `hatTruncMat_pow_spectral_sum`, `hatTruncMat_pow_spectral_split`, `transGenFun_hatTruncMat`,
  `transGenFun_hatTruncMat_eq_sum`, `transGenFun_hatTruncMat_self_eq_sum`,
  `firstPassageGenFun_hatTruncMat_of_ne`, `firstPassageGenFun_hatTruncMat_self`.
* Recurrence, ergodicity, stationary state, and return times:
  `tendsto_transGenFun_hatTruncMat_self_atTop`, `tendsto_firstPassageGenFun_hatTruncMat_self`,
  `isRecurrent_hatTruncMat`, `isPositiveRecurrent_hatTruncMat`, `isErgodic_hatTruncMat`,
  `finStationary`, `finStationary_pos`, `sum_finStationary_eq_one`,
  `finStationary_vecMul_hatTruncMat`, `isStationaryMeasure_finStationary`,
  `invariant_stationaryMeasureOfVec_finStationary`, `finStationary_eq_sum_christoffel`,
  `detRightEigvec_mul_detLeftEigvec_eq_detPoly`, `finStationary_eq_detPoly`,
  `finStationary_unique`, `meanReturnTime_hatTruncMat_toReal`, `meanReturnTime_hatTruncMat`,
  `meanReturnTime_hatTruncMat_toReal_eq_inv_sum_christoffel`,
  `meanReturnTime_hatTruncMat_toReal_eq_detPoly`.
* Convergence, geometric rate, time reversal, and detailed balance: `tendsto_hatTruncMat_pow`,
  `tendsto_vecMul_hatTruncMat_pow`, `tendsto_hatTruncMat_pow_sub_div_ratio`,
  `tendsto_hatTruncMat_pow_self_sub_div_ratio`, `tildeTruncMat`,
  `tildeTruncMat_eq_timeReversedMatrix`, `isStochasticMatrix_tildeTruncMat`,
  `tildeTruncMat_mulVec_ones`, `transitionKernelOfMatrix_tildeTruncMat`,
  `hatTruncMat_detailed_balance`.
-/

public section

namespace Papers.arxiv_2601_10890

open Filter Function Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal Matrix Polynomial Topology

/-! ### Private algebraic helpers -/

private lemma inv_diagonal_eq_diagonal_inv {N : ℕ} {h : Fin (N + 1) → ℝ} (hh : ∀ i, 0 < h i) :
    (Matrix.diagonal h)⁻¹ = Matrix.diagonal (fun i ↦ (h i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ (h i)⁻¹ * h i) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ inv_mul_cancel₀ (ne_of_gt (hh i))
  rw [h1, Matrix.diagonal_one]

private lemma diagonal_mul_diagonal_inv_eq_one {N : ℕ} {h : Fin (N + 1) → ℝ}
    (hh : ∀ i, 0 < h i) :
    Matrix.diagonal h * Matrix.diagonal (fun i ↦ (h i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ h i * (h i)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (ne_of_gt (hh i))
  rw [h1, Matrix.diagonal_one]

private lemma diagonal_inv_mul_diagonal_eq_one {N : ℕ} {h : Fin (N + 1) → ℝ}
    (hh : ∀ i, 0 < h i) :
    Matrix.diagonal (fun i ↦ (h i)⁻¹) * Matrix.diagonal h = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i ↦ (h i)⁻¹ * h i) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ inv_mul_cancel₀ (ne_of_gt (hh i))
  rw [h1, Matrix.diagonal_one]

private lemma transGenFun_self_ne_zero_of_abs_lt_one {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (m : V) {s : ℝ} (hs : |s| < 1) :
    transGenFun P m m s ≠ 0 := by
  have h := transGenFun_self_eq_one_add_mul hP m hs
  intro h0
  rw [h0, mul_zero, add_zero] at h
  exact zero_ne_one h

private lemma charPolyN_derivative_eval_truncEig_ne_zero {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (k : Fin (N + 1)) :
    (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N k) ≠ 0 :=
  charPolyN_derivative_eval_ne_zero_of_distinct_roots N (truncEig_injective F hp hq N)
    (charPolyN_eval_truncEig F hp hq N) k

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### 1. Doob h-transform, stochasticity, irreducibility, aperiodicity, and SBF -/

/-- The finite Markov transition matrix `T̂^{[N]}` obtained by the discrete-time Doob
`h`-transform of the leading principal truncation `T^{[N]}` with respect to its dominant Perron
eigenvalue `λ₀^{[N]}` and positive right eigenvector `u₀^{⟨N⟩}`. -/
noncomputable def hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (truncEig F hp hq N 0)⁻¹ •
    (Matrix.diagonal
        (fun i ↦ (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) i)⁻¹) *
      truncMat N T *
      Matrix.diagonal (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0)))

/-- Unapplied definitional unfolding of `hatTruncMat`. -/
theorem hatTruncMat_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    hatTruncMat F hp hq N =
      (truncEig F hp hq N 0)⁻¹ •
        (Matrix.diagonal
            (fun i ↦ (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) i)⁻¹) *
          truncMat N T *
          Matrix.diagonal (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0))) := by
  rfl

/-- Entrywise evaluation of `hatTruncMat`. -/
@[simp] theorem hatTruncMat_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin (N + 1)) :
    hatTruncMat F hp hq N i j =
      (truncEig F hp hq N 0)⁻¹ *
        ((detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) i)⁻¹ *
          truncMat N T i j *
          detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) j) := by
  simp [hatTruncMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Matrix power identity for `hatTruncMat`: conjugation by the diagonal matrix `δ(u₀)` and
scaling by `(λ₀)⁻¹` commute with taking powers. -/
theorem hatTruncMat_pow_eq {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N k : ℕ) :
    (hatTruncMat F hp hq N) ^ k =
      ((truncEig F hp hq N 0) ^ k)⁻¹ •
        (Matrix.diagonal
            (fun i ↦ (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) i)⁻¹) *
          (truncMat N T) ^ k *
          Matrix.diagonal (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0))) := by
  set lam0 := truncEig F hp hq N 0
  set u0 := detRightEigvec q T (canonXi F) N lam0
  have hu0_pos : ∀ i, 0 < u0 i :=
    detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N
  induction k with
  | zero =>
    simp only [pow_zero, inv_one, one_smul, Matrix.mul_one]
    exact (diagonal_inv_mul_diagonal_eq_one hu0_pos).symm
  | succ k ih =>
    rw [pow_succ, ih, hatTruncMat_def, smul_mul_smul_comm]
    have hmul :
        (Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * (truncMat N T) ^ k * Matrix.diagonal u0) *
          (Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * truncMat N T * Matrix.diagonal u0) =
        Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * ((truncMat N T) ^ (k + 1)) *
          Matrix.diagonal u0 := by
      calc (Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * (truncMat N T) ^ k * Matrix.diagonal u0) *
              (Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * truncMat N T * Matrix.diagonal u0)
          = Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * (truncMat N T) ^ k *
              (Matrix.diagonal u0 * Matrix.diagonal (fun i ↦ (u0 i)⁻¹)) *
              truncMat N T * Matrix.diagonal u0 := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * ((truncMat N T) ^ k * truncMat N T) *
              Matrix.diagonal u0 := by
            rw [diagonal_mul_diagonal_inv_eq_one hu0_pos, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (u0 i)⁻¹) * (truncMat N T) ^ (k + 1) *
              Matrix.diagonal u0 := by rw [← pow_succ]
    rw [hmul, ← mul_inv, ← pow_succ]

/-- Entrywise power formula for `hatTruncMat`:
`((T̂^{[N]})^k)_{n,m} = (λ₀^k)⁻¹ (u_{0,m} / u_{0,n}) ((T^{[N]})^k)_{n,m}`. -/
theorem hatTruncMat_pow_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N k : ℕ)
    (n m : Fin (N + 1)) :
    ((hatTruncMat F hp hq N) ^ k) n m =
      ((truncEig F hp hq N 0) ^ k)⁻¹ *
        (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m /
          detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n) *
        ((truncMat N T) ^ k) n m := by
  rw [hatTruncMat_pow_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    div_eq_mul_inv]
  ring

/-- Every entry of `hatTruncMat F hp hq N` is nonnegative. -/
theorem hatTruncMat_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin (N + 1)) : 0 ≤ hatTruncMat F hp hq N i j := by
  rw [hatTruncMat_apply]
  have hlam : 0 < truncEig F hp hq N 0 := truncEig_pos F hp hq N 0
  have hu : ∀ k, 0 < detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) k :=
    detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N
  exact mul_nonneg (inv_nonneg.mpr hlam.le)
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hu i).le) ((F.truncMat N).entry_nonneg i j))
      (hu j).le)

/-- The all-ones vector is a right eigenvector of `hatTruncMat` with eigenvalue `1`. -/
theorem hatTruncMat_mulVec_ones {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    hatTruncMat F hp hq N *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  set lam0 := truncEig F hp hq N 0
  set u0 := detRightEigvec q T (canonXi F) N lam0
  have hlam0_ne : lam0 ≠ 0 := ne_of_gt (truncEig_pos F hp hq N 0)
  have hu0_ne : ∀ i, u0 i ≠ 0 := fun i ↦
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N i)
  have heig : truncMat N T *ᵥ u0 = lam0 • u0 :=
    truncMat_mulVec_detRightEigvec hq F.isBanded (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m))
      (isLowerUnitriangular_canonXi F) N (charPolyN_eval_truncEig F hp hq N 0)
  have hdiag_ones : Matrix.diagonal u0 *ᵥ (fun _ ↦ (1 : ℝ)) = u0 := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [hatTruncMat_def, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hdiag_ones, heig, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ hlam0_ne, one_smul]
  ext i
  rw [Matrix.mulVec_diagonal]
  exact inv_mul_cancel₀ (hu0_ne i)

/-- The Doob `h`-transform `hatTruncMat F hp hq N` is a finite stochastic matrix. -/
theorem isStochasticMatrix_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (hatTruncMat F hp hq N) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨hatTruncMat_nonneg F hp hq N, fun i ↦ ?_⟩
  have h := congrFun (hatTruncMat_mulVec_ones F hp hq N) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- Kernel-stochasticity of `hatTruncMat F hp hq N`. -/
theorem kernel_isStochasticMatrix_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Kernel.IsStochasticMatrix (hatTruncMat F hp hq N) :=
  isStochasticMatrix_to_kernel (isStochasticMatrix_hatTruncMat F hp hq N)

/-- `transitionKernelOfMatrix (hatTruncMat F hp hq N)` is a Markov kernel. -/
instance instIsMarkovKernel_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    IsMarkovKernel (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)) :=
  Kernel.isMarkovKernel_transitionKernelOfMatrix (kernel_isStochasticMatrix_hatTruncMat F hp hq N)

/-- For every pair of states `i, j`, some power of `hatTruncMat F hp hq N` has strictly positive
`(i, j)`-entry. -/
theorem exists_hatTruncMat_pow_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin (N + 1)) : ∃ k : ℕ, 0 < ((hatTruncMat F hp hq N) ^ k) i j := by
  obtain ⟨k, _, hk⟩ := (F.truncMat N).exists_pow_entry_pos hp hq i j
  refine ⟨k, ?_⟩
  rw [hatTruncMat_pow_apply]
  have hlam : 0 < truncEig F hp hq N 0 := truncEig_pos F hp hq N 0
  have hu := detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N
  exact mul_pos (mul_pos (inv_pos.mpr (pow_pos hlam k)) (div_pos (hu j) (hu i))) hk

/-- The finite Markov chain with transition matrix `hatTruncMat F hp hq N` is irreducible. -/
theorem isIrreducible_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Kernel.IsIrreducible Measure.count
      (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)) :=
  (isIrreducible_transitionKernelOfMatrix_iff_pow (isStochasticMatrix_hatTruncMat F hp hq N)).mpr
    (exists_hatTruncMat_pow_pos F hp hq N)

/-- Every diagonal entry of `hatTruncMat F hp hq N` is strictly positive. -/
theorem hatTruncMat_diag_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i : Fin (N + 1)) : 0 < hatTruncMat F hp hq N i i := by
  rw [hatTruncMat_apply]
  have hlam : 0 < truncEig F hp hq N 0 := truncEig_pos F hp hq N 0
  have hu := detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N
  exact mul_pos (inv_pos.mpr hlam)
    (mul_pos (mul_pos (inv_pos.mpr (hu i)) ((F.truncMat N).diag_pos i)) (hu i))

/-- The finite Markov chain with transition matrix `hatTruncMat F hp hq N` is aperiodic. -/
theorem isAperiodic_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).IsAperiodic :=
  isAperiodic_of_forall_pos_diag (hatTruncMat_diag_pos F hp hq N)

/-- Matrix-level aperiodicity of `hatTruncMat F hp hq N`: every diagonal entry of every power
is strictly positive. -/
theorem matrix_isAperiodic_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    (hatTruncMat F hp hq N).IsAperiodic := by
  rw [Matrix.isAperiodic_iff]
  have hpow_nn : ∀ k i j, 0 ≤ ((hatTruncMat F hp hq N) ^ k) i j := fun k ↦
    ((isStochasticMatrix_hatTruncMat F hp hq N).pow k).nonneg
  have hdiag : ∀ k (i : Fin (N + 1)), 0 < ((hatTruncMat F hp hq N) ^ k) i i := fun k i ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos ih (hatTruncMat_diag_pos F hp hq N i))
        (Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hpow_nn k i j) (hatTruncMat_nonneg F hp hq N j i))
          (Finset.mem_univ i))
  exact fun i ↦ ⟨0, fun k _ ↦ hdiag k i⟩

/-- Normalized positive bidiagonal factorization of `hatTruncMat F hp hq N`. -/
noncomputable def hatTruncMat_finNormPosBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    FinNormPosBidiagFactorization N p q (hatTruncMat F hp hq N) := by
  have hu0_pos : ∀ i, 0 < detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) i :=
    detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N
  have hlam0_pos : 0 < (truncEig F hp hq N 0)⁻¹ := inv_pos.mpr (truncEig_pos F hp hq N 0)
  have heq :
      (truncEig F hp hq N 0)⁻¹ •
        ((Matrix.diagonal (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0)))⁻¹ *
          truncMat N T *
          Matrix.diagonal (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0))) =
      hatTruncMat F hp hq N := by
    rw [hatTruncMat_def, inv_diagonal_eq_diagonal_inv hu0_pos]
  exact heq ▸ (F.truncMat N).smul_diagConj hu0_pos hlam0_pos

/-- Positive bidiagonal factorization of `hatTruncMat F hp hq N`. -/
noncomputable def hatTruncMat_finPosBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    FinPosBidiagFactorization N p q (hatTruncMat F hp hq N) :=
  (hatTruncMat_finNormPosBidiagFactorization F hp hq N).toFinPosBidiagFactorization (Or.inl hp)

/-- Stochastic bidiagonal factorization of `hatTruncMat F hp hq N`. -/
noncomputable def hatTruncMat_finStochBidiagFactorization {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    FinStochBidiagFactorization N p q (hatTruncMat F hp hq N) :=
  (hatTruncMat_finPosBidiagFactorization F hp hq N).toFinStochBidiagFactorization
    (isStochasticMatrix_hatTruncMat F hp hq N)

/-! ### 2. Spectral representation and generating functions -/

/-- Karlin–McGregor integral spectral representation of `(hatTruncMat F hp hq N) ^ k` with respect
to the discrete spectral measure matrix `discreteSpectralMeasure F hp hq N`. -/
theorem hatTruncMat_pow_spectral_integral {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N k : ℕ) (n m : Fin (N + 1)) :
    ((hatTruncMat F hp hq N) ^ k) n m =
      (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m /
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n) *
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b n.1).eval x *
          (x / truncEig F hp hq N 0) ^ k *
          (leftRecPoly p T (canonNu F) a m.1).eval x
          ∂(discreteSpectralMeasure F hp hq N b a) := by
  rw [hatTruncMat_pow_apply, discrete_spectral_representation F hp hq N k n m,
    mul_comm (((truncEig F hp hq N 0) ^ k)⁻¹), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [div_pow, div_eq_mul_inv]
  ring

/-- Eigenvalue sum spectral representation of `(hatTruncMat F hp hq N) ^ k`. -/
theorem hatTruncMat_pow_spectral_sum {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N k : ℕ) (n m : Fin (N + 1)) :
    ((hatTruncMat F hp hq N) ^ k) n m =
      (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m /
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n) *
      ∑ j : Fin (N + 1),
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N j) n *
          (truncEig F hp hq N j / truncEig F hp hq N 0) ^ k *
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N j) m := by
  have hpow := congrFun (congrFun
    (truncMat_pow_eq_eigvecMatU_mul_diagonal_mul_eigvecMatW hp hq F.isBanded
      (fun r ↦ ne_of_gt (F.extreme_subdiag_pos r)) (fun r ↦ ne_of_gt (F.extreme_superdiag_pos r))
      (isLowerUnitriangular_canonNu F) (isLowerUnitriangular_canonXi F) N
      (truncEig_injective F hp hq N) (charPolyN_eval_truncEig F hp hq N)
      (charPolyN_eval_truncEig_ne_zero F hp hq N) k) n) m
  rw [Matrix.mul_apply] at hpow
  simp only [Matrix.mul_diagonal, eigvecMatU_apply, eigvecMatW_apply] at hpow
  rw [hatTruncMat_pow_apply, hpow, mul_comm (((truncEig F hp hq N 0) ^ k)⁻¹), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_pow, div_eq_mul_inv]
  ring

/-- Spectral decomposition of `(hatTruncMat F hp hq N) ^ k` separating the stationary `j = 0`
mode from the decaying subdominant modes `j ≥ 1`. -/
theorem hatTruncMat_pow_spectral_split {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    (N k : ℕ) (n m : Fin (N + 1)) :
    ((hatTruncMat F hp hq N) ^ k) n m =
      detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m *
        detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) m +
      (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m /
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n) *
      ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N j) n *
          (truncEig F hp hq N j / truncEig F hp hq N 0) ^ k *
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N j) m := by
  rw [hatTruncMat_pow_spectral_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1))), mul_add]
  have hlam0_ne : truncEig F hp hq N 0 ≠ 0 := ne_of_gt (truncEig_pos F hp hq N 0)
  have hu0_ne : detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n ≠ 0 :=
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N n)
  rw [div_self hlam0_ne, one_pow, mul_one]
  congr 1
  field_simp [hu0_ne]

/-- Eigenvalue sum representation of the transition probability generating function of
`hatTruncMat F hp hq N` for `|s| < 1`. -/
theorem transGenFun_hatTruncMat_eq_sum {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m n : Fin (N + 1)) {s : ℝ} (hs : |s| < 1) :
    transGenFun (hatTruncMat F hp hq N) m n s =
      (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n /
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m) *
      ∑ j : Fin (N + 1),
        (1 - s * (truncEig F hp hq N j / truncEig F hp hq N 0))⁻¹ *
          (detRightEigvec q T (canonXi F) N (truncEig F hp hq N j) m *
            detLeftEigvec p T (canonNu F) N (truncEig F hp hq N j) n) := by
  rw [transGenFun_eq_tsum_pow (isStochasticMatrix_hatTruncMat F hp hq N) m n s]
  set lam := truncEig F hp hq N
  set u := fun j ↦ detRightEigvec q T (canonXi F) N (lam j)
  set w := fun j ↦ detLeftEigvec p T (canonNu F) N (lam j)
  have hratio_abs : ∀ j : Fin (N + 1), |s * (lam j / lam 0)| < 1 := fun j ↦ by
    have hlam0 : 0 < lam 0 := truncEig_pos F hp hq N 0
    have hlamj : 0 < lam j := truncEig_pos F hp hq N j
    have hle : lam j / lam 0 ≤ 1 :=
      (div_le_one hlam0).mpr ((truncEig_strictAnti F hp hq N).antitone (Fin.zero_le j))
    rw [abs_mul, abs_of_pos (div_pos hlamj hlam0)]
    calc |s| * (lam j / lam 0) ≤ |s| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg s)
      _ = |s| := mul_one _
      _ < 1 := hs
  have hterm : ∀ k : ℕ, ((hatTruncMat F hp hq N) ^ k) m n * s ^ k =
      (u 0 n / u 0 m) * ∑ j : Fin (N + 1),
        (u j m * w j n) * (s * (lam j / lam 0)) ^ k := fun k ↦ by
    rw [hatTruncMat_pow_spectral_sum F hp hq N k m n, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hsumm : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      Summable (fun k : ℕ ↦ (u j m * w j n) * (s * (lam j / lam 0)) ^ k) := fun j _ ↦
    (summable_geometric_of_abs_lt_one (hratio_abs j)).mul_left _
  rw [Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (hratio_abs j), mul_comm]

/-- Integral representation of the transition probability generating function of
`hatTruncMat F hp hq N` for `|s| < 1`. -/
theorem transGenFun_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m n : Fin (N + 1)) {s : ℝ} (hs : |s| < 1) :
    transGenFun (hatTruncMat F hp hq N) m n s =
      (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n /
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m) *
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x *
          (1 - s * (x / truncEig F hp hq N 0))⁻¹ *
          (leftRecPoly p T (canonNu F) a n.1).eval x
          ∂(discreteSpectralMeasure F hp hq N b a) := by
  rw [transGenFun_hatTruncMat_eq_sum F hp hq N m n hs]
  congr 1
  set lam := truncEig F hp hq N
  simp_rw [integral_discreteSpectralMeasure F hp hq N]
  calc ∑ j : Fin (N + 1),
          (1 - s * (lam j / lam 0))⁻¹ *
            (detRightEigvec q T (canonXi F) N (lam j) m *
              detLeftEigvec p T (canonNu F) N (lam j) n)
      = ∑ j : Fin (N + 1), ∑ a : Fin p, ∑ b : Fin q,
          (christoffelRho q T (canonXi F) N (lam j) b *
            christoffelMu p T (canonNu F) N (lam j) a) *
          ((rightRecPoly q T (canonXi F) b m.1).eval (lam j) *
            (1 - s * (lam j / lam 0))⁻¹ *
            (leftRecPoly p T (canonNu F) a n.1).eval (lam j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [detRightEigvec_eq_sum_christoffelRho hq F.isBanded
            (fun r ↦ ne_of_gt (F.extreme_superdiag_pos r)) (isLowerUnitriangular_canonXi F) N
            (charPolyN_eval_truncEig F hp hq N j) m,
          detLeftEigvec_eq_sum_christoffelMu hp F.isBanded
            (fun r ↦ ne_of_gt (F.extreme_subdiag_pos r)) (isLowerUnitriangular_canonNu F) N
            (charPolyN_eval_truncEig F hp hq N j) n]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a : Fin p, ∑ b : Fin q, ∑ j : Fin (N + 1),
          (christoffelRho q T (canonXi F) N (lam j) b *
            christoffelMu p T (canonNu F) N (lam j) a) *
          ((rightRecPoly q T (canonXi F) b m.1).eval (lam j) *
            (1 - s * (lam j / lam 0))⁻¹ *
            (leftRecPoly p T (canonNu F) a n.1).eval (lam j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Diagonal integral representation of `transGenFun (hatTruncMat F hp hq N) m m s` for
`|s| < 1`. -/
theorem transGenFun_hatTruncMat_self {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) {s : ℝ} (hs : |s| < 1) :
    transGenFun (hatTruncMat F hp hq N) m m s =
      ∑ a : Fin p, ∑ b : Fin q,
        ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x *
          (1 - s * (x / truncEig F hp hq N 0))⁻¹ *
          (leftRecPoly p T (canonNu F) a m.1).eval x
          ∂(discreteSpectralMeasure F hp hq N b a) := by
  have hu0_ne : detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m ≠ 0 :=
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N m)
  rw [transGenFun_hatTruncMat F hp hq N m m hs, div_self hu0_ne, one_mul]

/-- Partial-fraction expansion of the diagonal transition probability generating function
`P_{m,m}(s)` separating the pole at `s = 1` from the analytic subdominant terms. -/
theorem transGenFun_hatTruncMat_self_eq_sum {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) {s : ℝ} (hs : |s| < 1) :
    transGenFun (hatTruncMat F hp hq N) m m s =
      (1 - s)⁻¹ *
        (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m *
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) m) +
      ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
        (1 - s * (truncEig F hp hq N j / truncEig F hp hq N 0))⁻¹ *
          (detRightEigvec q T (canonXi F) N (truncEig F hp hq N j) m *
            detLeftEigvec p T (canonNu F) N (truncEig F hp hq N j) m) := by
  have hu0_ne : detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m ≠ 0 :=
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N m)
  have hlam0_ne : truncEig F hp hq N 0 ≠ 0 := ne_of_gt (truncEig_pos F hp hq N 0)
  rw [transGenFun_hatTruncMat_eq_sum F hp hq N m m hs, div_self hu0_ne, one_mul,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1))), div_self hlam0_ne, mul_one]

/-- Off-diagonal ratio formula for the first-passage generating function `F_{m,n}^{[N]}(s)` for
`m ≠ n` and `|s| < 1`. -/
theorem firstPassageGenFun_hatTruncMat_of_ne {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    {m n : Fin (N + 1)} (hmn : m ≠ n) {s : ℝ} (hs : |s| < 1) :
    firstPassageGenFun (hatTruncMat F hp hq N) m n s =
      (detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n /
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m) *
      ((∑ a : Fin p, ∑ b : Fin q,
          ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x *
            (1 - s * (x / truncEig F hp hq N 0))⁻¹ *
            (leftRecPoly p T (canonNu F) a n.1).eval x
            ∂(discreteSpectralMeasure F hp hq N b a)) /
       (∑ a : Fin p, ∑ b : Fin q,
          ∫ x, (rightRecPoly q T (canonXi F) b n.1).eval x *
            (1 - s * (x / truncEig F hp hq N 0))⁻¹ *
            (leftRecPoly p T (canonNu F) a n.1).eval x
            ∂(discreteSpectralMeasure F hp hq N b a))) := by
  have hP := kernel_isStochasticMatrix_hatTruncMat F hp hq N
  rw [firstPassageGenFun_eq_div_of_ne hP hmn hs (transGenFun_self_ne_zero_of_abs_lt_one hP n hs),
    transGenFun_hatTruncMat F hp hq N m n hs, transGenFun_hatTruncMat_self F hp hq N n hs,
    mul_div_assoc]

/-- Diagonal formula for the first-passage generating function `F_{m,m}^{[N]}(s)` for
`|s| < 1`. -/
theorem firstPassageGenFun_hatTruncMat_self {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) {s : ℝ} (hs : |s| < 1) :
    firstPassageGenFun (hatTruncMat F hp hq N) m m s =
      1 - (∑ a : Fin p, ∑ b : Fin q,
          ∫ x, (rightRecPoly q T (canonXi F) b m.1).eval x *
            (1 - s * (x / truncEig F hp hq N 0))⁻¹ *
            (leftRecPoly p T (canonNu F) a m.1).eval x
            ∂(discreteSpectralMeasure F hp hq N b a))⁻¹ := by
  have hP := kernel_isStochasticMatrix_hatTruncMat F hp hq N
  rw [firstPassageGenFun_self_eq_one_sub_inv hP m hs
    (transGenFun_self_ne_zero_of_abs_lt_one hP m hs), one_div,
    transGenFun_hatTruncMat_self F hp hq N m hs]

/-! ### 3. Recurrence and ergodicity -/

/-- Divergence of the diagonal transition generating function `P_{m,m}(s) → +∞` as `s → 1⁻`,
proved via the simple pole at `s = 1` with positive Perron residue `u_{0,m} w_{0,m}`. -/
theorem tendsto_transGenFun_hatTruncMat_self_atTop {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    Tendsto (transGenFun (hatTruncMat F hp hq N) m m) (𝓝[<] (1 : ℝ)) atTop := by
  set lam := truncEig F hp hq N
  set u := fun j ↦ detRightEigvec q T (canonXi F) N (lam j)
  set w := fun j ↦ detLeftEigvec p T (canonNu F) N (lam j)
  have hres_pos : 0 < u 0 m * w 0 m :=
    mul_pos (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N m)
      (detLeftEigvec_zero_pos F hp hq (isLowerUnitriangular_canonNu F) N m)
  have hsub_nhds : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have hsub_pos : ∀ᶠ s : ℝ in 𝓝[<] (1 : ℝ), 0 < 1 - s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr hs
  have hpole : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹ * (u 0 m * w 0 m)) (𝓝[<] (1 : ℝ)) atTop := by
    have hinv : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds hsub_pos)
    exact hinv.atTop_mul_const hres_pos
  have htail : Tendsto
      (fun s : ℝ ↦ ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
        (1 - s * (lam j / lam 0))⁻¹ * (u j m * w j m))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
        (1 - 1 * (lam j / lam 0))⁻¹ * (u j m * w j m))) := by
    refine tendsto_finset_sum_real _ fun j hj ↦ ?_
    have hj0 : (0 : Fin (N + 1)) < j :=
      lt_of_le_of_ne (Fin.zero_le j) (Ne.symm (Finset.mem_erase.mp hj).1)
    have hlt : lam j / lam 0 < 1 :=
      (div_lt_one (truncEig_pos F hp hq N 0)).mpr (truncEig_strictAnti F hp hq N hj0)
    have hne : 1 - 1 * (lam j / lam 0) ≠ 0 := by linarith
    have hcont : ContinuousAt (fun s : ℝ ↦ (1 - s * (lam j / lam 0))⁻¹ * (u j m * w j m)) 1 :=
      ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).inv₀ hne).mul
        continuousAt_const
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hpole.atTop_add htail
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (a := (0 : ℝ)) zero_lt_one] with s hs
  have habs : |s| < 1 := by rw [abs_of_nonneg (le_of_lt hs.1)]; exact hs.2
  exact (transGenFun_hatTruncMat_self_eq_sum F hp hq N m habs).symm

/-- Radial limit `lim_{s → 1⁻} F_{m,m}^{[N]}(s) = 1` for every state `m`. -/
theorem tendsto_firstPassageGenFun_hatTruncMat_self {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    Tendsto (firstPassageGenFun (hatTruncMat F hp hq N) m m) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hP := kernel_isStochasticMatrix_hatTruncMat F hp hq N
  have hinv : Tendsto (fun s : ℝ ↦ 1 - (transGenFun (hatTruncMat F hp hq N) m m s)⁻¹)
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ (transGenFun (hatTruncMat F hp hq N) m m s)⁻¹)
        (𝓝[<] (1 : ℝ)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_transGenFun_hatTruncMat_self_atTop F hp hq N m)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (a := (0 : ℝ)) zero_lt_one] with s hs
  have habs : |s| < 1 := by rw [abs_of_nonneg (le_of_lt hs.1)]; exact hs.2
  rw [firstPassageGenFun_self_eq_one_sub_inv hP m habs
    (transGenFun_self_ne_zero_of_abs_lt_one hP m habs), one_div]

/-- Every state of the finite Markov chain with transition matrix `hatTruncMat F hp hq N` is
recurrent. -/
theorem isRecurrent_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).IsRecurrent m :=
  (isRecurrent_iff_tendsto_firstPassageGenFun_one
    (kernel_isStochasticMatrix_hatTruncMat F hp hq N) m).mpr
    (tendsto_firstPassageGenFun_hatTruncMat_self F hp hq N m)

/-- Every state of the finite Markov chain with transition matrix `hatTruncMat F hp hq N` is
positive recurrent. -/
theorem isPositiveRecurrent_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).IsPositiveRecurrent m :=
  (isRecurrent_hatTruncMat F hp hq N m).isPositiveRecurrent_of_finite

/-- Ergodicity of the finite Markov chain with transition matrix `hatTruncMat F hp hq N`: it is
irreducible, aperiodic, recurrent, and positive recurrent. -/
theorem isErgodic_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Kernel.IsIrreducible Measure.count
        (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)) ∧
      (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).IsAperiodic ∧
      (∀ m : Fin (N + 1),
        (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).IsRecurrent m) ∧
      (∀ m : Fin (N + 1),
        (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).IsPositiveRecurrent m) :=
  ⟨isIrreducible_hatTruncMat F hp hq N, isAperiodic_hatTruncMat F hp hq N,
    isRecurrent_hatTruncMat F hp hq N, isPositiveRecurrent_hatTruncMat F hp hq N⟩

/-! ### 4. Stationary state, uniqueness, and expected return times -/

/-- Stationary probability vector `π^{[N]}_m = u_{0,m}^{⟨N⟩} w_{0,m}^{⟨N⟩}` of the finite Markov
chain `hatTruncMat F hp hq N`. -/
noncomputable def finStationary {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Fin (N + 1) → ℝ :=
  fun m ↦
    detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m *
      detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) m

/-- Unapplied definitional unfolding of `finStationary`. -/
theorem finStationary_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    finStationary F hp hq N =
      fun m ↦
        detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m *
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) m := by
  rfl

/-- Entrywise evaluation of `finStationary`. -/
@[simp] theorem finStationary_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    finStationary F hp hq N m =
      detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m *
        detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) m := by
  rfl

/-- Every entry of `finStationary F hp hq N` is strictly positive. -/
theorem finStationary_pos {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) : 0 < finStationary F hp hq N m :=
  mul_pos (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N m)
    (detLeftEigvec_zero_pos F hp hq (isLowerUnitriangular_canonNu F) N m)

/-- Every entry of `finStationary F hp hq N` is nonnegative. -/
theorem finStationary_nonneg {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) : 0 ≤ finStationary F hp hq N m :=
  (finStationary_pos F hp hq N m).le

/-- The entries of `finStationary F hp hq N` sum to `1`. -/
theorem sum_finStationary_eq_one {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ∑ m : Fin (N + 1), finStationary F hp hq N m = 1 := by
  have hdot := detLeftEigvec_dotProduct_detRightEigvec_self hp hq F.isBanded
    (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m)) (fun m ↦ ne_of_gt (F.extreme_superdiag_pos m))
    (isLowerUnitriangular_canonNu F) (isLowerUnitriangular_canonXi F) N
    (charPolyN_eval_truncEig F hp hq N 0) (charPolyN_eval_truncEig_ne_zero F hp hq N 0)
    (charPolyN_derivative_eval_truncEig_ne_zero F hp hq N 0)
  rw [dotProduct] at hdot
  rw [← hdot]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Left-eigenvector stationarity equation `π^{[N]} T̂^{[N]} = π^{[N]}`. -/
theorem finStationary_vecMul_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    finStationary F hp hq N ᵥ* hatTruncMat F hp hq N = finStationary F hp hq N := by
  set lam0 := truncEig F hp hq N 0
  set u0 := detRightEigvec q T (canonXi F) N lam0
  set w0 := detLeftEigvec p T (canonNu F) N lam0
  have hlam0_ne : lam0 ≠ 0 := ne_of_gt (truncEig_pos F hp hq N 0)
  have hu0_ne : ∀ i, u0 i ≠ 0 := fun i ↦
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N i)
  have hweig : w0 ᵥ* truncMat N T = lam0 • w0 :=
    detLeftEigvec_vecMul_truncMat hp F.isBanded (fun m ↦ ne_of_gt (F.extreme_subdiag_pos m))
      (isLowerUnitriangular_canonNu F) N (charPolyN_eval_truncEig F hp hq N 0)
  ext m
  have hw_m : ∑ i : Fin (N + 1), w0 i * truncMat N T i m = lam0 * w0 m := by
    simpa [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hweig m
  rw [Matrix.vecMul, dotProduct]
  calc ∑ i : Fin (N + 1), finStationary F hp hq N i * hatTruncMat F hp hq N i m
      = ∑ i : Fin (N + 1), lam0⁻¹ * (w0 i * truncMat N T i m) * u0 m := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [finStationary_apply, hatTruncMat_apply]
        change (u0 i * w0 i) * (lam0⁻¹ * ((u0 i)⁻¹ * truncMat N T i m * u0 m)) = _
        field_simp [hu0_ne i, hlam0_ne]
    _ = lam0⁻¹ * (∑ i : Fin (N + 1), w0 i * truncMat N T i m) * u0 m := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = lam0⁻¹ * (lam0 * w0 m) * u0 m := by rw [hw_m]
    _ = finStationary F hp hq N m := by
        rw [finStationary_apply]
        change lam0⁻¹ * (lam0 * w0 m) * u0 m = u0 m * w0 m
        field_simp [hlam0_ne]

/-- `finStationary F hp hq N` is a stationary distribution of `hatTruncMat F hp hq N`. -/
theorem isStationaryMeasure_finStationary {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ProbabilityTheory.IsStationaryMeasure (hatTruncMat F hp hq N) (finStationary F hp hq N) :=
  (ProbabilityTheory.isStationaryMeasure_iff _ _).mpr (finStationary_vecMul_hatTruncMat F hp hq N)

/-- The measure `stationaryMeasureOfVec (finStationary F hp hq N)` is a probability measure. -/
theorem isProbabilityMeasure_stationaryMeasureOfVec_finStationary {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    IsProbabilityMeasure (stationaryMeasureOfVec (finStationary F hp hq N)) :=
  isProbabilityMeasure_stationaryMeasureOfVec_fin (finStationary_nonneg F hp hq N)
    (sum_finStationary_eq_one F hp hq N)

/-- The measure `stationaryMeasureOfVec (finStationary F hp hq N)` is invariant for the transition
kernel of `hatTruncMat F hp hq N`. -/
theorem invariant_stationaryMeasureOfVec_finStationary {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).Invariant
      (stationaryMeasureOfVec (finStationary F hp hq N)) :=
  (invariant_stationaryMeasureOfVec_iff_fin (isStochasticMatrix_hatTruncMat F hp hq N)
    (finStationary_nonneg F hp hq N)).mpr (isStationaryMeasure_finStationary F hp hq N)

/-- Christoffel–polynomial expansion of the stationary state `finStationary F hp hq N`. -/
theorem finStationary_eq_sum_christoffel {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    finStationary F hp hq N m =
      ∑ a : Fin p, ∑ b : Fin q,
        (rightRecPoly q T (canonXi F) b m.1).eval (truncEig F hp hq N 0) *
          (leftRecPoly p T (canonNu F) a m.1).eval (truncEig F hp hq N 0) *
          christoffelRho q T (canonXi F) N (truncEig F hp hq N 0) b *
          christoffelMu p T (canonNu F) N (truncEig F hp hq N 0) a := by
  rw [finStationary_apply,
    detRightEigvec_eq_sum_christoffelRho hq F.isBanded
      (fun r ↦ ne_of_gt (F.extreme_superdiag_pos r)) (isLowerUnitriangular_canonXi F) N
      (charPolyN_eval_truncEig F hp hq N 0) m,
    detLeftEigvec_eq_sum_christoffelMu hp F.isBanded
      (fun r ↦ ne_of_gt (F.extreme_subdiag_pos r)) (isLowerUnitriangular_canonNu F) N
      (charPolyN_eval_truncEig F hp hq N 0) m]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Determinantal-polynomial formula for the biorthogonal eigenvector product
`u_{j,m}^{⟨N⟩} w_{j,m}^{⟨N⟩}` at any eigenvalue `λ_j^{[N]}`. -/
theorem detRightEigvec_mul_detLeftEigvec_eq_detPoly {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (j m : Fin (N + 1)) :
    detRightEigvec q T (canonXi F) N (truncEig F hp hq N j) m *
      detLeftEigvec p T (canonNu F) N (truncEig F hp hq N j) m =
      (alphaConst T p N * betaConst T q N *
        (detPolyQ p T (canonNu F) m.1 N).eval (truncEig F hp hq N j) *
        (detPolyR q T (canonXi F) m.1 N).eval (truncEig F hp hq N j)) /
      ((charPolyN T N).eval (truncEig F hp hq N j) *
        (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N j)) := by
  rw [detRightEigvec_apply, detLeftEigvec_apply]
  ring

/-- Determinantal-polynomial representation of the stationary state `finStationary F hp hq N`,
including both normalization constants `alphaConst T p N` and `betaConst T q N`. -/
theorem finStationary_eq_detPoly {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    finStationary F hp hq N m =
      (alphaConst T p N * betaConst T q N *
        (detPolyQ p T (canonNu F) m.1 N).eval (truncEig F hp hq N 0) *
        (detPolyR q T (canonXi F) m.1 N).eval (truncEig F hp hq N 0)) /
      ((charPolyN T N).eval (truncEig F hp hq N 0) *
        (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N 0)) :=
  detRightEigvec_mul_detLeftEigvec_eq_detPoly F hp hq N 0 m

/-- Uniqueness of the stationary probability vector of `hatTruncMat F hp hq N`. -/
theorem finStationary_unique {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    {π : Fin (N + 1) → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_one : ∑ i, π i = 1)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure (hatTruncMat F hp hq N) π) :
    π = finStationary F hp hq N := by
  have := isIrreducible_hatTruncMat F hp hq N
  rcases (fin_existsUnique_stationary_of_isIrreducible
    (isStochasticMatrix_hatTruncMat F hp hq N)).2 with ⟨π₀, _, huniq⟩
  have h1 := huniq π ⟨hπ_nn, hπ_one, hπ_stat⟩
  have h2 := huniq (finStationary F hp hq N)
    ⟨finStationary_nonneg F hp hq N, sum_finStationary_eq_one F hp hq N,
      isStationaryMeasure_finStationary F hp hq N⟩
  exact h1.trans h2.symm

/-- Expected return time identity (real-valued): the mean return time to state `m` equals
`(finStationary F hp hq N m)⁻¹`. -/
theorem meanReturnTime_hatTruncMat_toReal {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    ((Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).meanReturnTime m).toReal =
      (finStationary F hp hq N m)⁻¹ := by
  have := isIrreducible_hatTruncMat F hp hq N
  have h := (fin_stationary_eq_inv_meanReturnTime (isStochasticMatrix_hatTruncMat F hp hq N)
    (finStationary_nonneg F hp hq N) (sum_finStationary_eq_one F hp hq N)
    (isStationaryMeasure_finStationary F hp hq N)).2.2 m
  simpa only [one_div] using h

/-- Expected return time identity in `ℝ≥0∞`:
`meanReturnTime m = ENNReal.ofReal (finStationary F hp hq N m)⁻¹`. -/
theorem meanReturnTime_hatTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).meanReturnTime m =
      ENNReal.ofReal (finStationary F hp hq N m)⁻¹ := by
  have hne : (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).meanReturnTime m ≠ ∞ :=
    (isPositiveRecurrent_hatTruncMat F hp hq N m).meanReturnTime_ne_top
  rw [← ENNReal.ofReal_toReal hne, meanReturnTime_hatTruncMat_toReal]

/-- Expected return time expressed as the reciprocal of the Christoffel–polynomial sum. -/
theorem meanReturnTime_hatTruncMat_toReal_eq_inv_sum_christoffel {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    ((Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).meanReturnTime m).toReal =
      (∑ a : Fin p, ∑ b : Fin q,
        (rightRecPoly q T (canonXi F) b m.1).eval (truncEig F hp hq N 0) *
          (leftRecPoly p T (canonNu F) a m.1).eval (truncEig F hp hq N 0) *
          christoffelRho q T (canonXi F) N (truncEig F hp hq N 0) b *
          christoffelMu p T (canonNu F) N (truncEig F hp hq N 0) a)⁻¹ := by
  rw [meanReturnTime_hatTruncMat_toReal, finStationary_eq_sum_christoffel]

/-- Expected return time expressed as a ratio of characteristic and determinantal polynomials. -/
theorem meanReturnTime_hatTruncMat_toReal_eq_detPoly {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (m : Fin (N + 1)) :
    ((Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).meanReturnTime m).toReal =
      ((charPolyN T N).eval (truncEig F hp hq N 0) *
        (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N 0)) /
      (alphaConst T p N * betaConst T q N *
        (detPolyQ p T (canonNu F) m.1 N).eval (truncEig F hp hq N 0) *
        (detPolyR q T (canonXi F) m.1 N).eval (truncEig F hp hq N 0)) := by
  rw [meanReturnTime_hatTruncMat_toReal, finStationary_eq_detPoly, inv_div]

/-! ### 5. Convergence to stationarity and geometric rate -/

/-- Convergence of iterated transition probabilities `((T̂^{[N]})^k)_{n,m} → π^{[N]}_m` as
`k → ∞`. -/
theorem tendsto_hatTruncMat_pow {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (n m : Fin (N + 1)) :
    Tendsto (fun k : ℕ ↦ ((hatTruncMat F hp hq N) ^ k) n m) atTop
      (𝓝 (finStationary F hp hq N m)) := by
  set lam := truncEig F hp hq N
  set u := fun j ↦ detRightEigvec q T (canonXi F) N (lam j)
  set w := fun j ↦ detLeftEigvec p T (canonNu F) N (lam j)
  have htail : Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
        u j n * (lam j / lam 0) ^ k * w j m)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.univ.erase (0 : Fin (N + 1)), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum_real _ fun j hj ↦ ?_
    have hj0 : (0 : Fin (N + 1)) < j :=
      lt_of_le_of_ne (Fin.zero_le j) (Ne.symm (Finset.mem_erase.mp hj).1)
    have hpow : Tendsto (fun k : ℕ ↦ (lam j / lam 0) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (truncEig_pos F hp hq N j).le (truncEig_pos F hp hq N 0).le)
        ((div_lt_one (truncEig_pos F hp hq N 0)).mpr (truncEig_strictAnti F hp hq N hj0))
    simpa using ((tendsto_const_nhds (x := u j n)).mul hpow).mul (tendsto_const_nhds (x := w j m))
  have hlim : Tendsto
      (fun k : ℕ ↦ finStationary F hp hq N m +
        (u 0 m / u 0 n) * ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
          u j n * (lam j / lam 0) ^ k * w j m)
      atTop (𝓝 (finStationary F hp hq N m)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := u 0 m / u 0 n)).mul htail)
  refine hlim.congr fun k ↦ ?_
  exact (hatTruncMat_pow_spectral_split F hp hq N k n m).symm

/-- Convergence of any initial distribution `π₀` with `∑ i, π₀ i = 1` under iteration of
`hatTruncMat F hp hq N` to the stationary state `finStationary F hp hq N`. -/
theorem tendsto_vecMul_hatTruncMat_pow {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    {π₀ : Fin (N + 1) → ℝ} (hπ₀_one : ∑ i, π₀ i = 1) (m : Fin (N + 1)) :
    Tendsto (fun k : ℕ ↦ (π₀ ᵥ* (hatTruncMat F hp hq N) ^ k) m) atTop
      (𝓝 (finStationary F hp hq N m)) :=
  tendsto_vecMul_pow_of_tendsto hπ₀_one (fun i ↦ tendsto_hatTruncMat_pow F hp hq N i m)

/-- Exact geometric convergence rate in terms of the second largest eigenvalue `λ₁^{[N]}` (for
`1 ≤ N`): `(((T̂^{[N]})^k)_{n,m} - π^{[N]}_m) / (λ₁^{[N]} / λ₀^{[N]})^k` converges to
`(u_{0,m} / u_{0,n}) u_{1,n} w_{1,m}`. -/
theorem tendsto_hatTruncMat_pow_sub_div_ratio {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    {N : ℕ} (hN : 1 ≤ N) (n m : Fin (N + 1)) :
    Tendsto
      (fun k : ℕ ↦
        (((hatTruncMat F hp hq N) ^ k) n m - finStationary F hp hq N m) /
          (truncEig F hp hq N ⟨1, by omega⟩ / truncEig F hp hq N 0) ^ k)
      atTop
      (𝓝 ((detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m /
            detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) n) *
          detRightEigvec q T (canonXi F) N (truncEig F hp hq N ⟨1, by omega⟩) n *
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N ⟨1, by omega⟩) m)) := by
  set lam := truncEig F hp hq N
  set u := fun j ↦ detRightEigvec q T (canonXi F) N (lam j)
  set w := fun j ↦ detLeftEigvec p T (canonNu F) N (lam j)
  let j1 : Fin (N + 1) := ⟨1, by omega⟩
  have hlam0_pos : 0 < lam 0 := truncEig_pos F hp hq N 0
  have hlam1_pos : 0 < lam j1 := truncEig_pos F hp hq N j1
  have hr1_ne : lam j1 / lam 0 ≠ 0 := ne_of_gt (div_pos hlam1_pos hlam0_pos)
  have hj1_mem : j1 ∈ Finset.univ.erase (0 : Fin (N + 1)) := by
    simp [Finset.mem_erase, j1, Fin.ext_iff]
  have htail : Tendsto
      (fun k : ℕ ↦ ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j1,
        u j n * (lam j / lam j1) ^ k * w j m)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j1, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum_real _ fun j hj ↦ ?_
    have hj_ne1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
    have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj1_lt : j1 < j := by
      have h0' : j.1 ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
      have h1' : j.1 ≠ 1 := fun h ↦ hj_ne1 (Fin.ext h)
      exact Fin.mk_lt_mk.mpr (by omega)
    have hpow : Tendsto (fun k : ℕ ↦ (lam j / lam j1) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (truncEig_pos F hp hq N j).le hlam1_pos.le)
        ((div_lt_one hlam1_pos).mpr (truncEig_strictAnti F hp hq N hj1_lt))
    simpa using ((tendsto_const_nhds (x := u j n)).mul hpow).mul (tendsto_const_nhds (x := w j m))
  have hlim : Tendsto
      (fun k : ℕ ↦ (u 0 m / u 0 n) *
        (u j1 n * w j1 m +
          ∑ j ∈ (Finset.univ.erase (0 : Fin (N + 1))).erase j1,
            u j n * (lam j / lam j1) ^ k * w j m))
      atTop (𝓝 ((u 0 m / u 0 n) * u j1 n * w j1 m)) := by
    have h := (tendsto_const_nhds (x := u 0 m / u 0 n)).mul
      ((tendsto_const_nhds (x := u j1 n * w j1 m)).add htail)
    simpa [add_zero, mul_assoc] using h
  refine hlim.congr fun k ↦ ?_
  rw [hatTruncMat_pow_spectral_split F hp hq N k n m, finStationary_apply, add_sub_cancel_left,
    mul_div_assoc, Finset.sum_div, ← Finset.add_sum_erase _ _ hj1_mem]
  congr 1
  have hfirst : u j1 n * (lam j1 / lam 0) ^ k * w j1 m / (lam j1 / lam 0) ^ k =
      u j1 n * w j1 m := by
    have hpow_ne : (lam j1 / lam 0) ^ k ≠ 0 := pow_ne_zero k hr1_ne
    field_simp [hpow_ne]
  rw [hfirst]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hratio : (lam j / lam 0) ^ k / (lam j1 / lam 0) ^ k = (lam j / lam j1) ^ k := by
    rw [← div_pow, div_div_div_cancel_right₀ (ne_of_gt hlam0_pos)]
  calc u j n * (lam j / lam j1) ^ k * w j m
      = u j n * ((lam j / lam 0) ^ k / (lam j1 / lam 0) ^ k) * w j m := by rw [hratio]
    _ = u j n * (lam j / lam 0) ^ k * w j m / (lam j1 / lam 0) ^ k := by ring

/-- Diagonal (`n = m`) geometric convergence rate with the leading coefficient expressed via
determinantal polynomials at the second largest eigenvalue `λ₁^{[N]}`. -/
theorem tendsto_hatTruncMat_pow_self_sub_div_ratio {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q)
    {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1)) :
    Tendsto
      (fun k : ℕ ↦
        (((hatTruncMat F hp hq N) ^ k) m m - finStationary F hp hq N m) /
          (truncEig F hp hq N ⟨1, by omega⟩ / truncEig F hp hq N 0) ^ k)
      atTop
      (𝓝 ((alphaConst T p N * betaConst T q N *
            (detPolyQ p T (canonNu F) m.1 N).eval (truncEig F hp hq N ⟨1, by omega⟩) *
            (detPolyR q T (canonXi F) m.1 N).eval (truncEig F hp hq N ⟨1, by omega⟩)) /
          ((charPolyN T N).eval (truncEig F hp hq N ⟨1, by omega⟩) *
            (charPolyN T (N + 1)).derivative.eval (truncEig F hp hq N ⟨1, by omega⟩)))) := by
  have hu0_ne : detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) m ≠ 0 :=
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N m)
  have h := tendsto_hatTruncMat_pow_sub_div_ratio F hp hq hN m m
  rw [div_self hu0_ne, one_mul,
    detRightEigvec_mul_detLeftEigvec_eq_detPoly F hp hq N ⟨1, by omega⟩ m] at h
  exact h

/-! ### 6. Time reversal and detailed balance -/

/-- The time-reversed finite transition matrix
`T̃^{[N]} = (λ₀^{[N]})⁻¹ δ(w₀^{⟨N⟩})⁻¹ (T^{[N]})ᵀ δ(w₀^{⟨N⟩})`. -/
noncomputable def tildeTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (truncEig F hp hq N 0)⁻¹ •
    (Matrix.diagonal
        (fun i ↦ (detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) i)⁻¹) *
      (truncMat N T)ᵀ *
      Matrix.diagonal (detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0)))

/-- Unapplied definitional unfolding of `tildeTruncMat`. -/
theorem tildeTruncMat_def {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    tildeTruncMat F hp hq N =
      (truncEig F hp hq N 0)⁻¹ •
        (Matrix.diagonal
            (fun i ↦ (detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) i)⁻¹) *
          (truncMat N T)ᵀ *
          Matrix.diagonal (detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0))) := by
  rfl

/-- Entrywise evaluation of `tildeTruncMat`. -/
@[simp] theorem tildeTruncMat_apply {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin (N + 1)) :
    tildeTruncMat F hp hq N i j =
      (truncEig F hp hq N 0)⁻¹ *
        ((detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) i)⁻¹ *
          truncMat N T j i *
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) j) := by
  simp [tildeTruncMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Entrywise ratio form `(T̃^{[N]})_{i,j} = (λ₀^{[N]})⁻¹ (w_{0,j} / w_{0,i}) (T^{[N]})_{j,i}`. -/
theorem tildeTruncMat_apply_div {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin (N + 1)) :
    tildeTruncMat F hp hq N i j =
      (truncEig F hp hq N 0)⁻¹ *
        (detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) j /
          detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) i) *
        truncMat N T j i := by
  rw [tildeTruncMat_apply, div_eq_mul_inv]
  ring

/-- `tildeTruncMat F hp hq N` coincides with the time reversal of `hatTruncMat F hp hq N` with
respect to `finStationary F hp hq N`. -/
theorem tildeTruncMat_eq_timeReversedMatrix {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    tildeTruncMat F hp hq N =
      timeReversedMatrix (hatTruncMat F hp hq N) (finStationary F hp hq N) := by
  ext i j
  have hlam0_ne : truncEig F hp hq N 0 ≠ 0 := ne_of_gt (truncEig_pos F hp hq N 0)
  have hu_ne : ∀ k, detRightEigvec q T (canonXi F) N (truncEig F hp hq N 0) k ≠ 0 := fun k ↦
    ne_of_gt (detRightEigvec_zero_pos F hp hq (isLowerUnitriangular_canonXi F) N k)
  have hw_ne : ∀ k, detLeftEigvec p T (canonNu F) N (truncEig F hp hq N 0) k ≠ 0 := fun k ↦
    ne_of_gt (detLeftEigvec_zero_pos F hp hq (isLowerUnitriangular_canonNu F) N k)
  rw [tildeTruncMat_apply, timeReversedMatrix_apply, finStationary_apply, finStationary_apply,
    hatTruncMat_apply]
  field_simp [hlam0_ne, hu_ne i, hu_ne j, hw_ne i]
  rw [div_eq_div_iff (hw_ne i) (mul_ne_zero (mul_ne_zero (hw_ne i) (hu_ne j)) (hu_ne i))]
  ring

/-- The time-reversed transition matrix `tildeTruncMat F hp hq N` is stochastic. -/
theorem isStochasticMatrix_tildeTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (tildeTruncMat F hp hq N) := by
  rw [tildeTruncMat_eq_timeReversedMatrix]
  exact isStochasticMatrix_timeReversedMatrix (isStochasticMatrix_hatTruncMat F hp hq N)
    (finStationary_pos F hp hq N) (isStationaryMeasure_finStationary F hp hq N)

/-- Kernel-stochasticity of `tildeTruncMat F hp hq N`. -/
theorem kernel_isStochasticMatrix_tildeTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Kernel.IsStochasticMatrix (tildeTruncMat F hp hq N) :=
  isStochasticMatrix_to_kernel (isStochasticMatrix_tildeTruncMat F hp hq N)

/-- The all-ones vector is a right eigenvector of `tildeTruncMat` with eigenvalue `1`. -/
theorem tildeTruncMat_mulVec_ones {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    tildeTruncMat F hp hq N *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext i
  simpa [Matrix.mulVec, dotProduct] using (isStochasticMatrix_tildeTruncMat F hp hq N).row_sum i

/-- The transition kernel of `tildeTruncMat F hp hq N` equals the kernel-level time reversal of
`hatTruncMat F hp hq N` with respect to `stationaryMeasureOfVec (finStationary F hp hq N)`. -/
theorem transitionKernelOfMatrix_tildeTruncMat {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    Kernel.transitionKernelOfMatrix (tildeTruncMat F hp hq N) =
      (Kernel.transitionKernelOfMatrix (hatTruncMat F hp hq N)).timeReversed
        (stationaryMeasureOfVec (finStationary F hp hq N)) := by
  rw [tildeTruncMat_eq_timeReversedMatrix]
  exact transitionKernelOfMatrix_timeReversedMatrix (hatTruncMat F hp hq N)
    (finStationary_pos F hp hq N)

/-- Detailed balance equation between `hatTruncMat` and its time reversal `tildeTruncMat`:
`π^{[N]}_i (T̂^{[N]})_{i,j} = π^{[N]}_j (T̃^{[N]})_{j,i}`. -/
theorem hatTruncMat_detailed_balance {p q : ℕ} {T : ℕ → ℕ → ℝ}
    (F : NormPosBidiagFactorization p q T) (hp : 0 < p) (hq : 0 < q) (N : ℕ)
    (i j : Fin (N + 1)) :
    finStationary F hp hq N i * hatTruncMat F hp hq N i j =
      finStationary F hp hq N j * tildeTruncMat F hp hq N j i := by
  rw [tildeTruncMat_eq_timeReversedMatrix]
  exact (timeReversedMatrix_detailed_balance (hatTruncMat F hp hq N)
    (fun k ↦ ne_of_gt (finStationary_pos F hp hq N k)) j i).symm

end Papers.arxiv_2601_10890
