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

public import Papers.arxiv_2601_10890.FiniteMarkovChain
public import Papers.arxiv_2601_10890.CountableMarkovChain

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Concrete Stochastic Bidiagonal Examples, Non-Vacuity Witnesses, and Errata Counterexamples

Concrete non-degenerate semi-infinite stochastic Markov chains admitting positive and stochastic
bidiagonal factorizations for *Spectral theory for Markov chains with transition matrix admitting
a stochastic bidiagonal factorization* (`arXiv:2601.10890`), together with joint non-vacuity
witnesses for the finite and countable spectral theorems and genuine-carrier counterexamples to
three formula discrepancies in the source preprint. All declarations are proved under standard
Lean axioms.

## Main declarations

* Building blocks: `stochLowerConst`, `isPosLowerBidiag_stochLowerConst`,
  `isStochasticMatrix_stochLowerConst`, `stochUpperConst`, `isPosUpperBidiag_stochUpperConst`,
  `isStochasticMatrix_stochUpperConst`.
* Positive-recurrent `(1, 1)` witness: `biasedBirthDeath`, `biasedBirthDeath_sbf`,
  `biasedBirthDeath_isStoch`, `biasedBirthDeath_normPBF`, `biasedStationaryVec`,
  `biasedStationaryVec_invariant`, `biasedBirthDeath_positiveRecurrent`,
  `biasedBirthDeath_massAtOne_pos`.
* Higher-order `(2, 1)` witness: `higherOrderChain`, `higherOrderChain_sbf`,
  `higherOrderChain_isStoch`, `higherOrderChain_normPBF`,
  `higherOrderChain_has_spectralMeasureMatrix`, `higherOrderChain_irreducible`,
  `higherOrderChain_aperiodic`, `higherOrderChain_fin_ergodic`.
* Counterexamples to source discrepancies: `erratum1_transGenFun_counterexample`,
  `erratum1_firstPassageGenFun_counterexample`, `erratum2_stationary_detPoly_counterexample`,
  `erratum3_iterated_diff_counterexample`, `erratum3_leading_coeff_counterexample`.
-/

public section

namespace Papers.arxiv_2601_10890

open Filter Function Matrix MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Polynomial

/-! ### 1. Concrete Stochastic Bidiagonal Building Blocks -/

/-- Semi-infinite lower bidiagonal stochastic matrix with constant subdiagonal `a` and diagonal
`1` at row `0` and `1 - a` at rows `i ≥ 1`. -/
def stochLowerConst (a : ℝ) : ℕ → ℕ → ℝ :=
  lowerBidiag (fun i ↦ if i = 0 then 1 else 1 - a) (fun _ ↦ a)

/-- Unapplied definitional unfolding of `stochLowerConst`. -/
theorem stochLowerConst_def (a : ℝ) :
    stochLowerConst a = lowerBidiag (fun i ↦ if i = 0 then 1 else 1 - a) (fun _ ↦ a) := by
  rfl

/-- Entrywise evaluation of `stochLowerConst`. -/
@[simp] theorem stochLowerConst_apply (a : ℝ) (i j : ℕ) :
    stochLowerConst a i j =
      if i = j then (if i = 0 then 1 else 1 - a) else if i = j + 1 then a else 0 := by
  rfl

/-- For `a ∈ (0, 1)`, `stochLowerConst a` is a positive lower bidiagonal matrix. -/
theorem isPosLowerBidiag_stochLowerConst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsPosLowerBidiag (stochLowerConst a) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · simp only [stochLowerConst_apply, ↓reduceIte]
    split_ifs <;> linarith
  · simp [stochLowerConst_apply, ha0]
  · simp [stochLowerConst_apply, h1, h2]

/-- For `a ∈ (0, 1)`, `stochLowerConst a` is a stochastic semi-infinite matrix. -/
theorem isStochasticMatrix_stochLowerConst {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Kernel.IsStochasticMatrix (stochLowerConst a) := by
  have hpos := isPosLowerBidiag_stochLowerConst ha0 ha1
  rw [isStochasticMatrix_iff_semiMulVec_ones hpos.isRowFiniteMatrix]
  refine ⟨hpos.nonneg, funext fun i ↦ ?_⟩
  rw [semiMulVec_apply, onesVec_apply]
  cases i with
  | zero =>
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [stochLowerConst_apply, Ne.symm hj]
  | succ k =>
    have hne : k ≠ k + 1 := by omega
    rw [tsum_eq_sum (s := ({k, k + 1} : Finset ℕ))]
    · rw [Finset.sum_pair hne]
      simp [stochLowerConst_apply]
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [stochLowerConst_apply, show k + 1 ≠ j by omega, show k ≠ j by omega]

/-- Semi-infinite upper bidiagonal stochastic matrix with constant diagonal `1 - b` and
superdiagonal `b`. -/
def stochUpperConst (b : ℝ) : ℕ → ℕ → ℝ :=
  upperBidiag (fun _ ↦ 1 - b) (fun _ ↦ b)

/-- Unapplied definitional unfolding of `stochUpperConst`. -/
theorem stochUpperConst_def (b : ℝ) :
    stochUpperConst b = upperBidiag (fun _ ↦ 1 - b) (fun _ ↦ b) := by
  rfl

/-- Entrywise evaluation of `stochUpperConst`. -/
@[simp] theorem stochUpperConst_apply (b : ℝ) (i j : ℕ) :
    stochUpperConst b i j = if i = j then 1 - b else if j = i + 1 then b else 0 := by
  rfl

/-- For `b ∈ (0, 1)`, `stochUpperConst b` is a positive upper bidiagonal matrix. -/
theorem isPosUpperBidiag_stochUpperConst {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    IsPosUpperBidiag (stochUpperConst b) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j h1 h2 ↦ ?_⟩
  · simp only [stochUpperConst_apply, ↓reduceIte]; linarith
  · simp [stochUpperConst_apply, hb0]
  · simp [stochUpperConst_apply, h1, h2]

/-- For `b ∈ (0, 1)`, `stochUpperConst b` is a stochastic semi-infinite matrix. -/
theorem isStochasticMatrix_stochUpperConst {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Kernel.IsStochasticMatrix (stochUpperConst b) := by
  have hpos := isPosUpperBidiag_stochUpperConst hb0 hb1
  rw [isStochasticMatrix_iff_semiMulVec_ones hpos.isRowFiniteMatrix]
  refine ⟨hpos.nonneg, funext fun i ↦ ?_⟩
  rw [semiMulVec_apply, onesVec_apply]
  have hne : i ≠ i + 1 := by omega
  rw [tsum_eq_sum (s := ({i, i + 1} : Finset ℕ))]
  · rw [Finset.sum_pair hne]
    simp [stochUpperConst_apply]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [stochUpperConst_apply, show i ≠ j by omega, show j ≠ i + 1 by omega]

/-! ### 2. Concrete Positive-Recurrent `(p = 1, q = 1)` Witness (`biasedBirthDeath`) -/

/-- Asymmetric birth-death transition matrix admitting a `(1, 1)` stochastic bidiagonal
factorization `L(2/3) U(1/3)`. -/
noncomputable def biasedBirthDeath : ℕ → ℕ → ℝ :=
  semiMul (stochLowerConst (2 / 3)) (stochUpperConst (1 / 3))

/-- Definitional unfolding of `biasedBirthDeath`. -/
theorem biasedBirthDeath_def :
    biasedBirthDeath = semiMul (stochLowerConst (2 / 3)) (stochUpperConst (1 / 3)) := by
  rfl

/-- Row `0` formula for `biasedBirthDeath`. -/
theorem biasedBirthDeath_zero (j : ℕ) :
    biasedBirthDeath 0 j = stochUpperConst (1 / 3) 0 j := by
  rw [biasedBirthDeath_def, semiMul_apply, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [stochLowerConst_apply, Ne.symm hk]

/-- Positive-row formula for `biasedBirthDeath`: for `n ≥ 1`, row `n` is the convex combination
`(2/3)` of row `n - 1` and `(1/3)` of row `n` of `stochUpperConst (1/3)`. -/
theorem biasedBirthDeath_succ (k j : ℕ) :
    biasedBirthDeath (k + 1) j =
      (2 / 3 : ℝ) * stochUpperConst (1 / 3) k j +
        (1 / 3 : ℝ) * stochUpperConst (1 / 3) (k + 1) j := by
  rw [biasedBirthDeath_def, semiMul_apply]
  have hne : k ≠ k + 1 := by omega
  rw [tsum_eq_sum (s := ({k, k + 1} : Finset ℕ))]
  · rw [Finset.sum_pair hne]
    simp only [stochLowerConst_apply, hne.symm, ↓reduceIte, Nat.succ_ne_zero]
    ring
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [stochLowerConst_apply, show k + 1 ≠ r by omega, show k ≠ r by omega]

/-- Explicit entry `biasedBirthDeath 0 0 = 2 / 3`. -/
theorem biasedBirthDeath_zero_zero : biasedBirthDeath 0 0 = 2 / 3 := by
  rw [biasedBirthDeath_zero]; norm_num [stochUpperConst_apply]

/-- Explicit entry `biasedBirthDeath 0 1 = 1 / 3`. -/
theorem biasedBirthDeath_zero_one : biasedBirthDeath 0 1 = 1 / 3 := by
  rw [biasedBirthDeath_zero]; norm_num [stochUpperConst_apply]

/-- Explicit entry `biasedBirthDeath 1 0 = 4 / 9`. -/
theorem biasedBirthDeath_one_zero : biasedBirthDeath 1 0 = 4 / 9 := by
  rw [biasedBirthDeath_succ 0 0]; norm_num [stochUpperConst_apply]

/-- Explicit subdiagonal entries `biasedBirthDeath n (n - 1) = 4 / 9` for `n ≥ 1`. -/
theorem biasedBirthDeath_subdiag {n : ℕ} (hn : 1 ≤ n) :
    biasedBirthDeath n (n - 1) = 4 / 9 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [biasedBirthDeath_succ]
    simp only [stochUpperConst_apply, ↓reduceIte, show k + 1 ≠ k by omega,
      show k ≠ k + 1 + 1 by omega]
    norm_num

/-- Explicit diagonal entries `biasedBirthDeath n n = 4 / 9` for `n ≥ 1`. -/
theorem biasedBirthDeath_diag_of_pos {n : ℕ} (hn : 1 ≤ n) :
    biasedBirthDeath n n = 4 / 9 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [biasedBirthDeath_succ]
    simp only [stochUpperConst_apply, ↓reduceIte, show k ≠ k + 1 by omega]
    norm_num

/-- Explicit superdiagonal entries `biasedBirthDeath n (n + 1) = 1 / 9` for `n ≥ 1`. -/
theorem biasedBirthDeath_superdiag_of_pos {n : ℕ} (hn : 1 ≤ n) :
    biasedBirthDeath n (n + 1) = 1 / 9 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [biasedBirthDeath_succ]
    simp only [stochUpperConst_apply, show k ≠ k + 1 + 1 by omega, show k + 1 + 1 ≠ k + 1 by omega,
      show k + 1 ≠ k + 1 + 1 by omega, ↓reduceIte]
    norm_num

/-- Concrete `(1, 1)` stochastic bidiagonal factorization of `biasedBirthDeath`. -/
noncomputable def biasedBirthDeath_sbf : StochBidiagFactorization 1 1 biasedBirthDeath where
  L := fun _ ↦ stochLowerConst (2 / 3)
  U := fun _ ↦ stochUpperConst (1 / 3)
  hL := fun _ ↦ isPosLowerBidiag_stochLowerConst (by norm_num) (by norm_num)
  hU := fun _ ↦ isPosUpperBidiag_stochUpperConst (by norm_num) (by norm_num)
  factor_eq := by
    rw [biasedBirthDeath_def]
    simp [List.ofFn_succ]
  hL_stoch := fun _ ↦ isStochasticMatrix_stochLowerConst (by norm_num) (by norm_num)
  hU_stoch := fun _ ↦ isStochasticMatrix_stochUpperConst (by norm_num) (by norm_num)

/-- `biasedBirthDeath` is a stochastic semi-infinite transition matrix. -/
theorem biasedBirthDeath_isStoch : Kernel.IsStochasticMatrix biasedBirthDeath :=
  biasedBirthDeath_sbf.isStochasticMatrix

/-- `transitionKernelOfMatrix biasedBirthDeath` is a Markov kernel. -/
instance instIsMarkovKernel_biasedBirthDeath :
    IsMarkovKernel (Kernel.transitionKernelOfMatrix biasedBirthDeath) :=
  Kernel.isMarkovKernel_transitionKernelOfMatrix biasedBirthDeath_isStoch

/-- Normalized `(1, 1)` positive bidiagonal factorization of `biasedBirthDeath`. -/
noncomputable def biasedBirthDeath_normPBF : NormPosBidiagFactorization 1 1 biasedBirthDeath :=
  biasedBirthDeath_sbf.toPosBidiagFactorization.toNormPosBidiagFactorization

/-- Explicit geometric stationary probability vector for `biasedBirthDeath`. -/
noncomputable def biasedStationaryVec (n : ℕ) : ℝ :=
  if n = 0 then 1 / 2 else (3 / 8) * (1 / 4 : ℝ) ^ (n - 1)

/-- Unapplied definitional unfolding of `biasedStationaryVec`. -/
theorem biasedStationaryVec_def :
    biasedStationaryVec = fun n ↦ if n = 0 then 1 / 2 else (3 / 8) * (1 / 4 : ℝ) ^ (n - 1) := by
  rfl

/-- Pointwise evaluation of `biasedStationaryVec`. -/
@[simp] theorem biasedStationaryVec_apply (n : ℕ) :
    biasedStationaryVec n = if n = 0 then 1 / 2 else (3 / 8) * (1 / 4 : ℝ) ^ (n - 1) := by
  rfl

/-- Every entry of `biasedStationaryVec` is strictly positive. -/
theorem biasedStationaryVec_pos (n : ℕ) : 0 < biasedStationaryVec n := by
  rw [biasedStationaryVec_apply]
  split_ifs
  · norm_num
  · positivity

/-- `biasedStationaryVec` is summable over `ℕ`. -/
theorem biasedStationaryVec_summable : Summable biasedStationaryVec := by
  rw [← summable_nat_add_iff 1]
  have hfun : (fun n : ℕ ↦ biasedStationaryVec (n + 1)) =
      fun n : ℕ ↦ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ n := by
    ext n; simp [biasedStationaryVec_apply]
  rw [hfun]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- The total mass of `biasedStationaryVec` is `1`. -/
theorem biasedStationaryVec_tsum : ∑' n : ℕ, biasedStationaryVec n = 1 := by
  rw [biasedStationaryVec_summable.tsum_eq_zero_add]
  have hfun : (fun n : ℕ ↦ biasedStationaryVec (n + 1)) =
      fun n : ℕ ↦ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ n := by
    ext n; simp [biasedStationaryVec_apply]
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  simp only [biasedStationaryVec_apply, ↓reduceIte]
  norm_num

/-- Left-invariance `biasedStationaryVec * biasedBirthDeath = biasedStationaryVec`. -/
theorem biasedStationaryVec_invariant :
    semiVecMul biasedStationaryVec biasedBirthDeath = biasedStationaryVec := by
  have hB : IsBanded 1 1 biasedBirthDeath := biasedBirthDeath_normPBF.isBanded
  ext j
  rw [semiVecMul_apply]
  rcases j with _ | _ | k
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), biasedBirthDeath_zero_zero,
        biasedBirthDeath_one_zero]
      simp only [biasedStationaryVec_apply]
      norm_num
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hB.eq_zero_of_add_lt_left (by omega : 0 + 1 < i), mul_zero]
  · rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega : (1 : ℕ) ≠ 2),
        biasedBirthDeath_zero_one, biasedBirthDeath_diag_of_pos (by omega),
        biasedBirthDeath_subdiag (by omega)]
      simp only [biasedStationaryVec_apply]
      norm_num
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hB.eq_zero_of_add_lt_left (by omega : 1 + 1 < i), mul_zero]
  · have hmem1 : k + 1 ∉ ({k + 2, k + 3} : Finset ℕ) := by simp
    have hsup : biasedBirthDeath (k + 1) (k + 2) = 1 / 9 :=
      biasedBirthDeath_superdiag_of_pos (by omega : 1 ≤ k + 1)
    have hdiag : biasedBirthDeath (k + 2) (k + 2) = 4 / 9 :=
      biasedBirthDeath_diag_of_pos (by omega : 1 ≤ k + 2)
    have hsub : biasedBirthDeath (k + 3) (k + 2) = 4 / 9 :=
      biasedBirthDeath_subdiag (by omega : 1 ≤ k + 3)
    rw [show k + 1 + 1 = k + 2 by omega, tsum_eq_sum (s := ({k + 1, k + 2, k + 3} : Finset ℕ))]
    · rw [Finset.sum_insert hmem1, Finset.sum_pair (by omega : k + 2 ≠ k + 3), hsup, hdiag, hsub]
      simp only [biasedStationaryVec_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
      have h1 : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
      have h2 : (1 / 4 : ℝ) ^ (k + 2) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
      rw [h1, h2]
      ring
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hlt : i + 1 < k + 2
      · rw [hB.eq_zero_of_add_lt_right hlt, mul_zero]
      · rw [hB.eq_zero_of_add_lt_left (by omega : (k + 2) + 1 < i), mul_zero]

/-- Every state of `biasedBirthDeath` is positive recurrent. -/
theorem biasedBirthDeath_positiveRecurrent :
    ∀ m : ℕ, (Kernel.transitionKernelOfMatrix biasedBirthDeath).IsPositiveRecurrent m := by
  have : Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix biasedBirthDeath) :=
    isIrreducible_of_normPBF biasedBirthDeath_normPBF (by omega) (by omega) biasedBirthDeath_isStoch
  exact (unique_stationary_and_recurrent_of_isIrreducible biasedBirthDeath_isStoch
    (fun n ↦ (biasedStationaryVec_pos n).le) biasedStationaryVec_summable biasedStationaryVec_tsum
    (fun j ↦ congrFun biasedStationaryVec_invariant j)).2.2.1

/-- Non-vacuity of `SpectralMeasureMatrix` on `biasedBirthDeath_normPBF`. -/
theorem biasedBirthDeath_has_spectralMeasureMatrix :
    Nonempty (SpectralMeasureMatrix biasedBirthDeath_normPBF) :=
  exists_spectralMeasureMatrix biasedBirthDeath_normPBF (by omega) (by omega)
    biasedBirthDeath_isStoch

/-- Joint verification of the countable spectral criteria on `biasedBirthDeath`: for every spectral
measure matrix `S`, the point mass at `1` is strictly positive, the spectral stationary vector
equals `biasedStationaryVec`, and the recurrence integral diverges to `⊤`. -/
theorem biasedBirthDeath_massAtOne_pos (S : SpectralMeasureMatrix biasedBirthDeath_normPBF) :
    0 < spectralMassAtOne S ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      spectralStationaryVec S = biasedStationaryVec ∧
      ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂(S.meas ⟨0, by omega⟩ ⟨0, by omega⟩) = ⊤ := by
  have hpos : 0 < spectralMassAtOne S ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    (isPositiveRecurrent_iff_massAtOne_pos biasedBirthDeath_normPBF (by omega) (by omega)
      biasedBirthDeath_isStoch S).mp biasedBirthDeath_positiveRecurrent
  have hstat := spectralStationaryVec_eq_unique_stationary biasedBirthDeath_normPBF
    (by omega) (by omega) biasedBirthDeath_isStoch S hpos
  have hvec : spectralStationaryVec S = biasedStationaryVec :=
    (hstat.2.2.2.2.2.2.1 biasedStationaryVec (fun n ↦ (biasedStationaryVec_pos n).le)
      biasedStationaryVec_summable biasedStationaryVec_tsum biasedStationaryVec_invariant).symm
  have hrec : ∀ m : ℕ, (Kernel.transitionKernelOfMatrix biasedBirthDeath).IsRecurrent m :=
    fun m ↦ (biasedBirthDeath_positiveRecurrent m).isRecurrent
  have hlint : ∫⁻ x in Set.Icc (0 : ℝ) 1, invOneSubENN x ∂(S.meas ⟨0, by omega⟩ ⟨0, by omega⟩) =
      ⊤ :=
    (isRecurrent_iff_lintegral_eq_top biasedBirthDeath_normPBF (by omega) (by omega)
      biasedBirthDeath_isStoch S).mp hrec
  exact ⟨hpos, hvec, hlint⟩

/-! ### 3. Concrete Higher-Order Non-Tridiagonal `(p = 2, q = 1)` Witness (`higherOrderChain`) -/

/-- Higher-order non-tridiagonal semi-infinite stochastic matrix admitting a `(2, 1)` stochastic
bidiagonal factorization `L(1/2) L(1/2) U(1/2)`. -/
noncomputable def higherOrderChain : ℕ → ℕ → ℝ :=
  semiListProd [stochLowerConst (1 / 2), stochLowerConst (1 / 2), stochUpperConst (1 / 2)]

/-- Definitional unfolding of `higherOrderChain`. -/
theorem higherOrderChain_def :
    higherOrderChain =
      semiListProd [stochLowerConst (1 / 2), stochLowerConst (1 / 2), stochUpperConst (1 / 2)] := by
  rfl

/-- Concrete `(2, 1)` stochastic bidiagonal factorization of `higherOrderChain`. -/
noncomputable def higherOrderChain_sbf : StochBidiagFactorization 2 1 higherOrderChain where
  L := fun _ ↦ stochLowerConst (1 / 2)
  U := fun _ ↦ stochUpperConst (1 / 2)
  hL := fun _ ↦ isPosLowerBidiag_stochLowerConst (by norm_num) (by norm_num)
  hU := fun _ ↦ isPosUpperBidiag_stochUpperConst (by norm_num) (by norm_num)
  factor_eq := by
    have hLf : Kernel.IsRowFiniteMatrix (stochLowerConst (1 / 2)) :=
      (isPosLowerBidiag_stochLowerConst (a := 1 / 2) (by norm_num) (by norm_num)).isRowFiniteMatrix
    rw [higherOrderChain_def]
    simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, semiListProd_cons, semiListProd_nil, semiMul_one]
    exact (semiMul_assoc hLf hLf).symm
  hL_stoch := fun _ ↦ isStochasticMatrix_stochLowerConst (by norm_num) (by norm_num)
  hU_stoch := fun _ ↦ isStochasticMatrix_stochUpperConst (by norm_num) (by norm_num)

/-- `higherOrderChain` is a stochastic semi-infinite transition matrix. -/
theorem higherOrderChain_isStoch : Kernel.IsStochasticMatrix higherOrderChain :=
  higherOrderChain_sbf.isStochasticMatrix

/-- Normalized `(2, 1)` positive bidiagonal factorization of `higherOrderChain`. -/
noncomputable def higherOrderChain_normPBF : NormPosBidiagFactorization 2 1 higherOrderChain :=
  higherOrderChain_sbf.toPosBidiagFactorization.toNormPosBidiagFactorization

/-- Non-vacuity of `SpectralMeasureMatrix` on the non-tridiagonal `(2, 1)` chain
`higherOrderChain`. -/
theorem higherOrderChain_has_spectralMeasureMatrix :
    Nonempty (SpectralMeasureMatrix higherOrderChain_normPBF) :=
  exists_spectralMeasureMatrix higherOrderChain_normPBF (by omega) (by omega)
    higherOrderChain_isStoch

/-- `higherOrderChain` is irreducible. -/
theorem higherOrderChain_irreducible :
    Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix higherOrderChain) :=
  isIrreducible_of_normPBF higherOrderChain_normPBF (by omega) (by omega) higherOrderChain_isStoch

/-- `higherOrderChain` is aperiodic. -/
theorem higherOrderChain_aperiodic :
    (Kernel.transitionKernelOfMatrix higherOrderChain).IsAperiodic :=
  isAperiodic_of_normPBF higherOrderChain_normPBF

/-- Joint instantiation of the finite Markov chain theorems on the `(2, 1)` truncation
`hatTruncMat higherOrderChain_normPBF`: stochasticity, irreducibility, aperiodicity, recurrence,
positive recurrence, and finite stochastic bidiagonal factorization for every truncation size
`N`. -/
theorem higherOrderChain_fin_ergodic (N : ℕ) :
    ProbabilityTheory.IsStochasticMatrix
        (hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N) ∧
      Kernel.IsIrreducible Measure.count
        (Kernel.transitionKernelOfMatrix
          (hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N)) ∧
      (Kernel.transitionKernelOfMatrix
        (hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N)).IsAperiodic ∧
      (∀ m : Fin (N + 1),
        (Kernel.transitionKernelOfMatrix
          (hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N)).IsRecurrent m) ∧
      (∀ m : Fin (N + 1),
        (Kernel.transitionKernelOfMatrix
          (hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N)).IsPositiveRecurrent m) ∧
      Nonempty (FinStochBidiagFactorization N 2 1
        (hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N)) := by
  have herg := isErgodic_hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N
  exact ⟨isStochasticMatrix_hatTruncMat higherOrderChain_normPBF (by omega) (by omega) N,
    herg.1, herg.2.1, herg.2.2.1, herg.2.2.2,
    ⟨hatTruncMat_finStochBidiagFactorization higherOrderChain_normPBF (by omega) (by omega) N⟩⟩

/-! ### 4. Genuine-Carrier Counterexamples to Verified Source Discrepancies -/

section ErrataCounterexamples

private lemma biased_recPoly_swap_ratio (x : ℝ) :
    (rightRecPoly 1 biasedBirthDeath (canonXi biasedBirthDeath_normPBF) 0 1).eval x *
        (leftRecPoly 1 biasedBirthDeath (canonNu biasedBirthDeath_normPBF) 0 0).eval x =
      (4 / 3 : ℝ) *
        ((rightRecPoly 1 biasedBirthDeath (canonXi biasedBirthDeath_normPBF) 0 0).eval x *
          (leftRecPoly 1 biasedBirthDeath (canonNu biasedBirthDeath_normPBF) 0 1).eval x) := by
  have hB0 : rightRecPoly 1 biasedBirthDeath (canonXi biasedBirthDeath_normPBF) 0 0 = 1 := by
    simp [rightRecPoly_zero (isLowerUnitriangular_canonXi biasedBirthDeath_normPBF)]
  have hA0 : leftRecPoly 1 biasedBirthDeath (canonNu biasedBirthDeath_normPBF) 0 0 = 1 := by
    simp [leftRecPoly_zero (isLowerUnitriangular_canonNu biasedBirthDeath_normPBF)]
  have hB1 : rightRecPoly 1 biasedBirthDeath (canonXi biasedBirthDeath_normPBF) 0 1 =
      Polynomial.C (biasedBirthDeath 0 1)⁻¹ *
        (Polynomial.X - Polynomial.C (biasedBirthDeath 0 0)) := by
    simpa [hB0] using
      rightRecPoly_add_q (q := 1) (T := biasedBirthDeath)
        (ξ := canonXi biasedBirthDeath_normPBF) 0 0
  have hA1 : leftRecPoly 1 biasedBirthDeath (canonNu biasedBirthDeath_normPBF) 0 1 =
      Polynomial.C (biasedBirthDeath 1 0)⁻¹ *
        (Polynomial.X - Polynomial.C (biasedBirthDeath 0 0)) := by
    simpa [hA0] using
      leftRecPoly_add_p (p := 1) (T := biasedBirthDeath)
        (ν := canonNu biasedBirthDeath_normPBF) 0 0
  rw [hB0, hA0, hB1, hA1, biasedBirthDeath_zero_one, biasedBirthDeath_one_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

private lemma biased_hatTruncMat_transGenFun_zero_one_pos :
    0 < transGenFun (hatTruncMat biasedBirthDeath_normPBF (by omega) (by omega) 1)
      (0 : Fin 2) (1 : Fin 2) (1 / 2) := by
  let F := biasedBirthDeath_normPBF
  let P := hatTruncMat F (by omega) (by omega) 1
  have hP : ProbabilityTheory.IsStochasticMatrix P :=
    isStochasticMatrix_hatTruncMat F (by omega) (by omega) 1
  rw [transGenFun_eq_tsum_pow hP]
  have hnn : ∀ r : ℕ, 0 ≤ (P ^ r) 0 1 * (1 / 2 : ℝ) ^ r := fun r ↦
    mul_nonneg ((hP.pow r).nonneg 0 1) (by positivity)
  have hsumm : Summable (fun r : ℕ ↦ (P ^ r) 0 1 * (1 / 2 : ℝ) ^ r) := by
    refine Summable.of_nonneg_of_le hnn (fun r ↦ ?_)
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hle1 : (P ^ r) 0 1 ≤ 1 := by
      calc (P ^ r) 0 1 ≤ ∑ j : Fin 2, (P ^ r) 0 j :=
            Finset.single_le_sum (fun j _ ↦ (hP.pow r).nonneg 0 j) (Finset.mem_univ 1)
        _ = 1 := (ProbabilityTheory.isStochasticMatrix_iff _).mp (hP.pow r) |>.2 0
    simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r)
  have hP01_pos : 0 < P 0 1 := by
    change 0 < hatTruncMat F (by omega) (by omega) 1 0 1
    rw [hatTruncMat_apply, truncMat_apply, Fin.val_zero, Fin.val_one, biasedBirthDeath_zero_one]
    have hlam : 0 < truncEig F (by omega) (by omega) 1 0 := truncEig_pos F (by omega) (by omega) 1 0
    have hu := detRightEigvec_zero_pos F (by omega) (by omega) (isLowerUnitriangular_canonXi F) 1
    exact mul_pos (inv_pos.mpr hlam)
      (mul_pos (mul_pos (inv_pos.mpr (hu 0)) (by norm_num)) (hu 1))
  have hterm1 : 0 < (P ^ 1) 0 1 * (1 / 2 : ℝ) ^ 1 := by
    rw [pow_one, pow_one]; positivity
  exact lt_of_lt_of_le hterm1 (hsumm.le_tsum 1 fun r _ ↦ hnn r)

private lemma biased_hatTruncMat_transGenFun_one_one_pos :
    0 < transGenFun (hatTruncMat biasedBirthDeath_normPBF (by omega) (by omega) 1)
      (1 : Fin 2) (1 : Fin 2) (1 / 2) := by
  let F := biasedBirthDeath_normPBF
  let P := hatTruncMat F (by omega) (by omega) 1
  have hP : ProbabilityTheory.IsStochasticMatrix P :=
    isStochasticMatrix_hatTruncMat F (by omega) (by omega) 1
  rw [transGenFun_eq_tsum_pow hP]
  have hnn : ∀ r : ℕ, 0 ≤ (P ^ r) 1 1 * (1 / 2 : ℝ) ^ r := fun r ↦
    mul_nonneg ((hP.pow r).nonneg 1 1) (by positivity)
  have hsumm : Summable (fun r : ℕ ↦ (P ^ r) 1 1 * (1 / 2 : ℝ) ^ r) := by
    refine Summable.of_nonneg_of_le hnn (fun r ↦ ?_)
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hle1 : (P ^ r) 1 1 ≤ 1 := by
      calc (P ^ r) 1 1 ≤ ∑ j : Fin 2, (P ^ r) 1 j :=
            Finset.single_le_sum (fun j _ ↦ (hP.pow r).nonneg 1 j) (Finset.mem_univ 1)
        _ = 1 := (ProbabilityTheory.isStochasticMatrix_iff _).mp (hP.pow r) |>.2 1
    simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r)
  have hterm0 : 0 < (P ^ 0) 1 1 * (1 / 2 : ℝ) ^ 0 := by simp
  exact lt_of_lt_of_le hterm0 (hsumm.le_tsum 0 fun r _ ↦ hnn r)

/-- Counterexample to Erratum 1 (transition probability generating function): swapping the state
indices `(m, n)` inside the spectral integral fails on `biasedBirthDeath_normPBF` at `N = 1`,
`m = 0`, `n = 1`, `s = 1 / 2`. -/
theorem erratum1_transGenFun_counterexample :
    let F := biasedBirthDeath_normPBF
    let lam0 := truncEig F (by omega) (by omega) 1 0
    let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
    let m : Fin 2 := 0
    let n : Fin 2 := 1
    let s : ℝ := 1 / 2
    transGenFun (hatTruncMat F (by omega) (by omega) 1) m n s ≠
      (u0 n / u0 m) *
        ∑ a : Fin 1, ∑ b : Fin 1,
          ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b n.1).eval x *
            (1 - s * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) a m.1).eval x
            ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a) := by
  dsimp only
  let F := biasedBirthDeath_normPBF
  let lam0 := truncEig F (by omega) (by omega) 1 0
  let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
  have hs : |(1 / 2 : ℝ)| < 1 := by norm_num
  have htrue := transGenFun_hatTruncMat F (by omega) (by omega) 1 (0 : Fin 2) (1 : Fin 2) hs
  have hpos := biased_hatTruncMat_transGenFun_zero_one_pos
  have hrhs :
      (u0 1 / u0 0) *
        ∑ a : Fin 1, ∑ b : Fin 1,
          ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b (1 : Fin 2).1).eval x *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) a (0 : Fin 2).1).eval x
            ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a) =
      (4 / 3 : ℝ) * transGenFun (hatTruncMat F (by omega) (by omega) 1) 0 1 (1 / 2) := by
    rw [htrue, ← mul_assoc, mul_comm (4 / 3 : ℝ), mul_assoc]
    congr 1
    simp only [Fin.sum_univ_one, Fin.val_zero, Fin.val_one]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsw := biased_recPoly_swap_ratio x
    calc (rightRecPoly 1 biasedBirthDeath (canonXi F) 0 1).eval x *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 0).eval x
        = ((rightRecPoly 1 biasedBirthDeath (canonXi F) 0 1).eval x *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 0).eval x) *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ := by ring
      _ = ((4 / 3 : ℝ) *
            ((rightRecPoly 1 biasedBirthDeath (canonXi F) 0 0).eval x *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 1).eval x)) *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ := by rw [hsw]
      _ = (4 / 3 : ℝ) *
            ((rightRecPoly 1 biasedBirthDeath (canonXi F) 0 0).eval x *
              (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 1).eval x) := by ring
  rw [hrhs]
  linarith

/-- Counterexample to Erratum 1 (off-diagonal first-passage generating function): swapping the
state indices `(m, n)` in the numerator integral fails on `biasedBirthDeath_normPBF` at `N = 1`,
`m = 0`, `n = 1`, `s = 1 / 2`. -/
theorem erratum1_firstPassageGenFun_counterexample :
    let F := biasedBirthDeath_normPBF
    let lam0 := truncEig F (by omega) (by omega) 1 0
    let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
    let m : Fin 2 := 0
    let n : Fin 2 := 1
    let s : ℝ := 1 / 2
    firstPassageGenFun (hatTruncMat F (by omega) (by omega) 1) m n s ≠
      (u0 n / u0 m) *
        ((∑ a : Fin 1, ∑ b : Fin 1,
            ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b n.1).eval x *
              (1 - s * (x / lam0))⁻¹ *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) a m.1).eval x
              ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a)) /
         (∑ a : Fin 1, ∑ b : Fin 1,
            ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b n.1).eval x *
              (1 - s * (x / lam0))⁻¹ *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) a n.1).eval x
              ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a))) := by
  dsimp only
  let F := biasedBirthDeath_normPBF
  let lam0 := truncEig F (by omega) (by omega) 1 0
  let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
  have hs : |(1 / 2 : ℝ)| < 1 := by norm_num
  have htrue := firstPassageGenFun_hatTruncMat_of_ne F (by omega) (by omega) 1
    (by decide : (0 : Fin 2) ≠ (1 : Fin 2)) hs
  have hden :
      (∑ a : Fin 1, ∑ b : Fin 1,
          ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b (1 : Fin 2).1).eval x *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) a (1 : Fin 2).1).eval x
            ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a)) =
        transGenFun (hatTruncMat F (by omega) (by omega) 1) 1 1 (1 / 2) :=
    (transGenFun_hatTruncMat_self F (by omega) (by omega) 1 (1 : Fin 2) hs).symm
  have hnum_swap :
      (∑ a : Fin 1, ∑ b : Fin 1,
          ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b (1 : Fin 2).1).eval x *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) a (0 : Fin 2).1).eval x
            ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a)) =
      (4 / 3 : ℝ) *
        (∑ a : Fin 1, ∑ b : Fin 1,
          ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b (0 : Fin 2).1).eval x *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) a (1 : Fin 2).1).eval x
            ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a)) := by
    simp only [Fin.sum_univ_one, Fin.val_zero, Fin.val_one]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsw := biased_recPoly_swap_ratio x
    calc (rightRecPoly 1 biasedBirthDeath (canonXi F) 0 1).eval x *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 0).eval x
        = ((rightRecPoly 1 biasedBirthDeath (canonXi F) 0 1).eval x *
            (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 0).eval x) *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ := by ring
      _ = ((4 / 3 : ℝ) *
            ((rightRecPoly 1 biasedBirthDeath (canonXi F) 0 0).eval x *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 1).eval x)) *
            (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ := by rw [hsw]
      _ = (4 / 3 : ℝ) *
            ((rightRecPoly 1 biasedBirthDeath (canonXi F) 0 0).eval x *
              (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) 0 1).eval x) := by ring
  have hfp_pos : 0 < firstPassageGenFun (hatTruncMat F (by omega) (by omega) 1) 0 1 (1 / 2) := by
    rw [htrue, hden, ← mul_div_assoc,
      ← transGenFun_hatTruncMat F (by omega) (by omega) 1 (0 : Fin 2) (1 : Fin 2) hs]
    exact div_pos biased_hatTruncMat_transGenFun_zero_one_pos
      biased_hatTruncMat_transGenFun_one_one_pos
  have hrhs :
      (u0 1 / u0 0) *
        ((∑ a : Fin 1, ∑ b : Fin 1,
            ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b (1 : Fin 2).1).eval x *
              (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) a (0 : Fin 2).1).eval x
              ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a)) /
         (∑ a : Fin 1, ∑ b : Fin 1,
            ∫ x, (rightRecPoly 1 biasedBirthDeath (canonXi F) b (1 : Fin 2).1).eval x *
              (1 - (1 / 2 : ℝ) * (x / lam0))⁻¹ *
              (leftRecPoly 1 biasedBirthDeath (canonNu F) a (1 : Fin 2).1).eval x
              ∂(discreteSpectralMeasure F (by omega) (by omega) 1 b a))) =
      (4 / 3 : ℝ) * firstPassageGenFun (hatTruncMat F (by omega) (by omega) 1) 0 1 (1 / 2) := by
    rw [htrue, hnum_swap]
    ring
  rw [hrhs]
  linarith

/-- Counterexample to Erratum 2 (omitted `β_N` factor in the determinantal stationary distribution
formula): on `biasedBirthDeath_normPBF` at `N = 1` and `m = 0`, `β_1 = 1 / 3 ≠ 1`, so omitting
`β_1` produces a strictly incorrect value. -/
theorem erratum2_stationary_detPoly_counterexample :
    let F := biasedBirthDeath_normPBF
    let lam0 := truncEig F (by omega) (by omega) 1 0
    let m : Fin 2 := 0
    finStationary F (by omega) (by omega) 1 m ≠
      (alphaConst biasedBirthDeath 1 1 *
        (detPolyQ 1 biasedBirthDeath (canonNu F) m.1 1).eval lam0 *
        (detPolyR 1 biasedBirthDeath (canonXi F) m.1 1).eval lam0) /
      ((charPolyN biasedBirthDeath 1).eval lam0 *
        (charPolyN biasedBirthDeath 2).derivative.eval lam0) := by
  dsimp only
  let F := biasedBirthDeath_normPBF
  let lam0 := truncEig F (by omega) (by omega) 1 0
  have hbeta : betaConst biasedBirthDeath 1 1 = 1 / 3 := by
    rw [betaConst_def]
    simp [biasedBirthDeath_zero_one]
  have htrue := finStationary_eq_detPoly F (by omega) (by omega) 1 (0 : Fin 2)
  have hpos : 0 < finStationary F (by omega) (by omega) 1 (0 : Fin 2) :=
    finStationary_pos F (by omega) (by omega) 1 (0 : Fin 2)
  set rhs :=
    (alphaConst biasedBirthDeath 1 1 *
      (detPolyQ 1 biasedBirthDeath (canonNu F) (0 : Fin 2).1 1).eval lam0 *
      (detPolyR 1 biasedBirthDeath (canonXi F) (0 : Fin 2).1 1).eval lam0) /
    ((charPolyN biasedBirthDeath 1).eval lam0 *
      (charPolyN biasedBirthDeath 2).derivative.eval lam0)
  have hrel : finStationary F (by omega) (by omega) 1 (0 : Fin 2) = (1 / 3 : ℝ) * rhs := by
    rw [htrue, hbeta]
    dsimp only [rhs]
    ring
  rw [hrel] at hpos ⊢
  linarith

private lemma fin2_erase_zero : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by
  decide

/-- Counterexample to Erratum 3 (leading coefficient of geometric convergence): for `N = 1`,
`n = 0`, `m = 1`, the true leading coefficient `(u_{0,1} / u_{0,0}) u_{1,0} w_{1,1}` is strictly
negative while the claimed coefficient `u_{1,1} w_{1,1}` is strictly positive, hence unequal. -/
theorem erratum3_leading_coeff_counterexample :
    let F := biasedBirthDeath_normPBF
    let lam0 := truncEig F (by omega) (by omega) 1 0
    let lam1 := truncEig F (by omega) (by omega) 1 1
    let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
    let u1 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam1
    let w1 := detLeftEigvec 1 biasedBirthDeath (canonNu F) 1 lam1
    let n : Fin 2 := 0
    let m : Fin 2 := 1
    (u0 m / u0 n) * u1 n * w1 m < 0 ∧
      0 < u1 m * w1 m ∧
      (u0 m / u0 n) * u1 n * w1 m ≠ u1 m * w1 m := by
  dsimp only
  let F := biasedBirthDeath_normPBF
  let lam0 := truncEig F (by omega) (by omega) 1 0
  let lam1 := truncEig F (by omega) (by omega) 1 1
  let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
  let u1 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam1
  let w1 := detLeftEigvec 1 biasedBirthDeath (canonNu F) 1 lam1
  have hsplit01 :=
    hatTruncMat_pow_spectral_split F (by omega) (by omega) 1 0 (0 : Fin 2) (1 : Fin 2)
  have hsplit11 :=
    hatTruncMat_pow_spectral_split F (by omega) (by omega) 1 0 (1 : Fin 2) (1 : Fin 2)
  rw [fin2_erase_zero, Finset.sum_singleton] at hsplit01 hsplit11
  simp only [pow_zero, Matrix.one_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
    mul_one] at hsplit01 hsplit11
  have hu01_ne : u0 1 ≠ 0 :=
    ne_of_gt (detRightEigvec_zero_pos F (by omega) (by omega) (isLowerUnitriangular_canonXi F) 1 1)
  have hcoeff01 : (u0 1 / u0 0) * u1 0 * w1 1 = -finStationary F (by omega) (by omega) 1 1 := by
    rw [finStationary_apply]
    change (u0 1 / u0 0) * u1 0 * w1 1 =
      -(u0 1 * detLeftEigvec 1 biasedBirthDeath (canonNu F) 1 lam0 1)
    linarith [hsplit01]
  have hcoeff11 : u1 1 * w1 1 = 1 - finStationary F (by omega) (by omega) 1 1 := by
    rw [finStationary_apply]
    have hdiv : u0 1 / u0 1 = 1 := div_self hu01_ne
    change u1 1 * w1 1 = 1 - u0 1 * detLeftEigvec 1 biasedBirthDeath (canonNu F) 1 lam0 1
    rw [hdiv, one_mul] at hsplit11
    linarith [hsplit11]
  have hpi0_pos : 0 < finStationary F (by omega) (by omega) 1 0 :=
    finStationary_pos F (by omega) (by omega) 1 0
  have hpi1_pos : 0 < finStationary F (by omega) (by omega) 1 1 :=
    finStationary_pos F (by omega) (by omega) 1 1
  have hsum : finStationary F (by omega) (by omega) 1 0 +
      finStationary F (by omega) (by omega) 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_finStationary_eq_one F (by omega) (by omega) 1
  have hneg : (u0 1 / u0 0) * u1 0 * w1 1 < 0 := by linarith
  have hpos : 0 < u1 1 * w1 1 := by linarith
  exact ⟨hneg, hpos, ne_of_lt (hneg.trans hpos)⟩

/-- Counterexample to Erratum 3 (iterated probability difference formula): on
`biasedBirthDeath_normPBF` at `N = 1`, `n = 0`, `m = 1`, the difference
`((T̂^{[1]})^k)_{0,1} - π^{[1]}_1` is strictly negative for every `k : ℕ`, whereas the claimed
formula `(λ₁ / λ₀)^k u_{1,1} w_{1,1}` is strictly positive for every `k : ℕ`. -/
theorem erratum3_iterated_diff_counterexample (k : ℕ) :
    let F := biasedBirthDeath_normPBF
    let lam0 := truncEig F (by omega) (by omega) 1 0
    let lam1 := truncEig F (by omega) (by omega) 1 1
    let u1 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam1
    let w1 := detLeftEigvec 1 biasedBirthDeath (canonNu F) 1 lam1
    let n : Fin 2 := 0
    let m : Fin 2 := 1
    ((hatTruncMat F (by omega) (by omega) 1) ^ k) n m -
        finStationary F (by omega) (by omega) 1 m ≠
      (lam1 / lam0) ^ k * u1 m * w1 m := by
  dsimp only
  let F := biasedBirthDeath_normPBF
  let lam0 := truncEig F (by omega) (by omega) 1 0
  let lam1 := truncEig F (by omega) (by omega) 1 1
  let u0 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam0
  let u1 := detRightEigvec 1 biasedBirthDeath (canonXi F) 1 lam1
  let w1 := detLeftEigvec 1 biasedBirthDeath (canonNu F) 1 lam1
  have hsplit := hatTruncMat_pow_spectral_split F (by omega) (by omega) 1 k (0 : Fin 2) (1 : Fin 2)
  rw [fin2_erase_zero, Finset.sum_singleton] at hsplit
  have hdiff : ((hatTruncMat F (by omega) (by omega) 1) ^ k) 0 1 -
      finStationary F (by omega) (by omega) 1 1 =
      ((u0 1 / u0 0) * u1 0 * w1 1) * (lam1 / lam0) ^ k := by
    rw [hsplit, finStationary_apply]
    ring
  have hratio_pos : 0 < (lam1 / lam0) ^ k :=
    pow_pos (div_pos (truncEig_pos F (by omega) (by omega) 1 1)
      (truncEig_pos F (by omega) (by omega) 1 0)) k
  obtain ⟨hneg, hpos, _⟩ := erratum3_leading_coeff_counterexample
  have hlhs_neg : ((hatTruncMat F (by omega) (by omega) 1) ^ k) 0 1 -
      finStationary F (by omega) (by omega) 1 1 < 0 := by
    rw [hdiff]
    exact mul_neg_of_neg_of_pos hneg hratio_pos
  have hrhs_pos : 0 < (lam1 / lam0) ^ k * u1 1 * w1 1 := by
    rw [mul_assoc]
    exact mul_pos hratio_pos hpos
  exact ne_of_lt (hlhs_neg.trans hrhs_pos)

end ErrataCounterexamples

end Papers.arxiv_2601_10890
