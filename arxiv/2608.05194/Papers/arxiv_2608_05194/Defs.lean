module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean
   Cauchy-Schwarz Angle-Length and Chebyshev Arithmetic Mean Inequalities", arXiv:2608.05194
   (v1), https://arxiv.org/abs/2608.05194. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Definitions and Algebraic Identities for Non-Archimedean Cauchy-Schwarz and Chebyshev Inequalities

This module defines arithmetic means, finite pairwise maxima over strictly ordered index pairs,
infinite pairwise suprema, and the Lagrange, Korkin, weighted Korkin, and Cauchy-Binet algebraic
identities over arbitrary commutative rings used throughout the formalization.

## Main declarations

- `Papers.arxiv_2608_05194.arithmeticMean`: arithmetic mean `(∑_{j=1}^n a_j) / n` of a finite
  tuple.
- `Papers.arxiv_2608_05194.strictOrderPairs`: finite set of pairs `(j, k)` in `Fin n × Fin n`
  with `j < k`.
- `Papers.arxiv_2608_05194.maxEntryNorm`, `Papers.arxiv_2608_05194.maxPairNormSq`,
  `Papers.arxiv_2608_05194.maxDiffPairNorm`, `Papers.arxiv_2608_05194.maxWeightedDiffPairNorm`,
  `Papers.arxiv_2608_05194.maxWeightedDiffProdNorm`: finite maxima of norms over `Fin n` and
  `strictOrderPairs n`.
- `Papers.arxiv_2608_05194.iSupPairNormSq`,
  `Papers.arxiv_2608_05194.iSupWeightedDiffPairNorm`,
  `Papers.arxiv_2608_05194.iSupWeightedDiffProdNorm`: suprema over strictly ordered pairs in
  `ℕ × ℕ`.
- `Papers.arxiv_2608_05194.lagrange_identity`, `Papers.arxiv_2608_05194.korkin_identity`,
  `Papers.arxiv_2608_05194.weighted_korkin_identity`,
  `Papers.arxiv_2608_05194.cauchy_binet_identity`: characteristic-free ring identities.

## Source correspondence

- `CHEBYSHEV.tex` (arXiv:2608.05194v1):
  - Section 1 (eq. line 127): `arithmeticMean`.
  - Section 2 (proof of Theorem `NACS`, lines 266-269): `lagrange_identity`.
  - Section 2 (proof of Theorem line 321, lines 333-349): `korkin_identity`.
  - Section 2 (proof of Theorem `NACAMI`, lines 367-383): `weighted_korkin_identity`.
  - Section 3 (eq. line 477): `cauchy_binet_identity`.

The characteristic-free forms of the Lagrange, Korkin, and weighted Korkin identities avoid
dividing by `2` so they hold in arbitrary commutative rings, including characteristic `2`.
-/

public section

open Filter

open scoped NNReal Topology

namespace Papers.arxiv_2608_05194

section ArithmeticMean

/-- The arithmetic mean `(∑ j : Fin n, a j) / n` of a finite family `a : Fin n → K`. -/
def arithmeticMean {K : Type*} [DivisionSemiring K] (n : ℕ) (a : Fin n → K) : K :=
  (∑ j : Fin n, a j) / (n : K)

/-- Unfolding lemma for `arithmeticMean`. -/
theorem arithmeticMean_def {K : Type*} [DivisionSemiring K] (n : ℕ) (a : Fin n → K) :
    arithmeticMean n a = (∑ j : Fin n, a j) / (n : K) :=
  by rfl

@[simp]
theorem arithmeticMean_zero {K : Type*} [DivisionSemiring K] (a : Fin 0 → K) :
    arithmeticMean 0 a = 0 := by
  simp [arithmeticMean]

/-- When `(n : K) = 0`, the totalized division in `arithmeticMean n a` evaluates to `0`. -/
theorem arithmeticMean_eq_zero_of_natCast_eq_zero {K : Type*} [DivisionSemiring K]
    {n : ℕ} (hn : (n : K) = 0) (a : Fin n → K) :
    arithmeticMean n a = 0 := by
  simp [arithmeticMean, hn]

/-- Norm of the arithmetic mean in a normed field. -/
theorem norm_arithmeticMean {K : Type*} [NormedField K] (n : ℕ) (a : Fin n → K) :
    ‖arithmeticMean n a‖ = ‖∑ j : Fin n, a j‖ / ‖(n : K)‖ := by
  rw [arithmeticMean_def, norm_div]

end ArithmeticMean

section FiniteMax

/-- The finite set of strictly ordered pairs `(j, k)` in `Fin n × Fin n` with `j < k`. -/
def strictOrderPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2

/-- Unfolding lemma for `strictOrderPairs`. -/
theorem strictOrderPairs_def (n : ℕ) :
    strictOrderPairs n = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
  by rfl

@[simp]
theorem mem_strictOrderPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ strictOrderPairs n ↔ p.1 < p.2 := by
  simp [strictOrderPairs]

@[simp]
theorem strictOrderPairs_zero : strictOrderPairs 0 = ∅ := by
  ext p
  exact Fin.elim0 p.1

@[simp]
theorem strictOrderPairs_one : strictOrderPairs 1 = ∅ := by
  ext ⟨j, k⟩
  simp [Fin.eq_zero j, Fin.eq_zero k]

/-- Maximum norm `max_{1 ≤ j ≤ n} ‖a j‖` of the entries of a finite tuple (defaulting to `0` when
`n = 0`). -/
def maxEntryNorm {K : Type*} [SeminormedRing K] (n : ℕ) (a : Fin n → K) : ℝ :=
  (Finset.univ.sup fun j : Fin n ↦ ‖a j‖₊).toReal

/-- Unfolding lemma for `maxEntryNorm`. -/
theorem maxEntryNorm_def {K : Type*} [SeminormedRing K] (n : ℕ) (a : Fin n → K) :
    maxEntryNorm n a = (Finset.univ.sup fun j : Fin n ↦ ‖a j‖₊).toReal :=
  by rfl

/-- `maxEntryNorm` is always nonnegative. -/
theorem maxEntryNorm_nonneg {K : Type*} [SeminormedRing K] (n : ℕ) (a : Fin n → K) :
    0 ≤ maxEntryNorm n a :=
  NNReal.coe_nonneg _

@[simp]
theorem maxEntryNorm_zero {K : Type*} [SeminormedRing K] (a : Fin 0 → K) :
    maxEntryNorm 0 a = 0 := by
  simp [maxEntryNorm]

/-- Each entry norm is bounded by `maxEntryNorm`. -/
theorem norm_apply_le_maxEntryNorm {K : Type*} [SeminormedRing K]
    (n : ℕ) (a : Fin n → K) (j : Fin n) :
    ‖a j‖ ≤ maxEntryNorm n a := by
  rw [maxEntryNorm_def]
  exact_mod_cast Finset.le_sup (f := fun i : Fin n ↦ ‖a i‖₊) (Finset.mem_univ j)

/-- Upper bound criterion for `maxEntryNorm`. -/
theorem maxEntryNorm_le {K : Type*} [SeminormedRing K] {n : ℕ} {a : Fin n → K} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ j : Fin n, ‖a j‖ ≤ C) :
    maxEntryNorm n a ≤ C := by
  lift C to ℝ≥0 using hC
  rw [maxEntryNorm_def]
  exact_mod_cast Finset.sup_le fun j _ ↦ show ‖a j‖₊ ≤ C from h j

/-- Maximum squared determinant norm `max_{1 ≤ j < k ≤ n} ‖a j * b k - a k * b j‖ ^ 2` (defaulting
to `0` when `n ≤ 1`). -/
def maxPairNormSq {K : Type*} [SeminormedRing K] (n : ℕ) (a b : Fin n → K) : ℝ :=
  ((strictOrderPairs n).sup fun p ↦ ‖a p.1 * b p.2 - a p.2 * b p.1‖₊ ^ 2).toReal

/-- Unfolding lemma for `maxPairNormSq`. -/
theorem maxPairNormSq_def {K : Type*} [SeminormedRing K] (n : ℕ) (a b : Fin n → K) :
    maxPairNormSq n a b =
      ((strictOrderPairs n).sup fun p ↦ ‖a p.1 * b p.2 - a p.2 * b p.1‖₊ ^ 2).toReal :=
  by rfl

/-- `maxPairNormSq` is always nonnegative. -/
theorem maxPairNormSq_nonneg {K : Type*} [SeminormedRing K] (n : ℕ) (a b : Fin n → K) :
    0 ≤ maxPairNormSq n a b :=
  NNReal.coe_nonneg _

@[simp]
theorem maxPairNormSq_zero {K : Type*} [SeminormedRing K] (a b : Fin 0 → K) :
    maxPairNormSq 0 a b = 0 := by
  simp [maxPairNormSq]

@[simp]
theorem maxPairNormSq_one {K : Type*} [SeminormedRing K] (a b : Fin 1 → K) :
    maxPairNormSq 1 a b = 0 := by
  simp [maxPairNormSq]

/-- Every strictly ordered pair `(j, k)` satisfies `‖a j * b k - a k * b j‖ ^ 2 ≤ maxPairNormSq`. -/
theorem norm_det_sq_le_maxPairNormSq {K : Type*} [SeminormedRing K]
    {n : ℕ} (a b : Fin n → K) {j k : Fin n} (hjk : j < k) :
    ‖a j * b k - a k * b j‖ ^ 2 ≤ maxPairNormSq n a b := by
  have hp : (j, k) ∈ strictOrderPairs n := mem_strictOrderPairs.mpr hjk
  rw [maxPairNormSq_def, ← coe_nnNorm, ← NNReal.coe_pow]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖a p.1 * b p.2 - a p.2 * b p.1‖₊ ^ 2) hp)

/-- Upper bound criterion for `maxPairNormSq`. -/
theorem maxPairNormSq_le {K : Type*} [SeminormedRing K]
    {n : ℕ} {a b : Fin n → K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j k : Fin n, j < k → ‖a j * b k - a k * b j‖ ^ 2 ≤ C) :
    maxPairNormSq n a b ≤ C := by
  lift C to ℝ≥0 using hC
  rw [maxPairNormSq_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.mp ?_)
  simpa only [NNReal.coe_pow, coe_nnNorm] using h p.1 p.2 (mem_strictOrderPairs.mp hp)

/-- Maximum pairwise difference product norm `max_{1 ≤ j < k ≤ n} ‖a j - a k‖ * ‖b j - b k‖`. -/
def maxDiffPairNorm {K : Type*} [SeminormedRing K] (n : ℕ) (a b : Fin n → K) : ℝ :=
  ((strictOrderPairs n).sup fun p ↦ ‖a p.1 - a p.2‖₊ * ‖b p.1 - b p.2‖₊).toReal

/-- Unfolding lemma for `maxDiffPairNorm`. -/
theorem maxDiffPairNorm_def {K : Type*} [SeminormedRing K] (n : ℕ) (a b : Fin n → K) :
    maxDiffPairNorm n a b =
      ((strictOrderPairs n).sup fun p ↦ ‖a p.1 - a p.2‖₊ * ‖b p.1 - b p.2‖₊).toReal :=
  by rfl

/-- `maxDiffPairNorm` is always nonnegative. -/
theorem maxDiffPairNorm_nonneg {K : Type*} [SeminormedRing K] (n : ℕ) (a b : Fin n → K) :
    0 ≤ maxDiffPairNorm n a b :=
  NNReal.coe_nonneg _

@[simp]
theorem maxDiffPairNorm_zero {K : Type*} [SeminormedRing K] (a b : Fin 0 → K) :
    maxDiffPairNorm 0 a b = 0 := by
  simp [maxDiffPairNorm]

@[simp]
theorem maxDiffPairNorm_one {K : Type*} [SeminormedRing K] (a b : Fin 1 → K) :
    maxDiffPairNorm 1 a b = 0 := by
  simp [maxDiffPairNorm]

/-- Every strictly ordered pair `(j, k)` satisfies
`‖a j - a k‖ * ‖b j - b k‖ ≤ maxDiffPairNorm`. -/
theorem norm_diff_mul_le_maxDiffPairNorm {K : Type*} [SeminormedRing K]
    {n : ℕ} (a b : Fin n → K) {j k : Fin n} (hjk : j < k) :
    ‖a j - a k‖ * ‖b j - b k‖ ≤ maxDiffPairNorm n a b := by
  have hp : (j, k) ∈ strictOrderPairs n := mem_strictOrderPairs.mpr hjk
  rw [maxDiffPairNorm_def, ← coe_nnNorm, ← coe_nnNorm, ← NNReal.coe_mul]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖a p.1 - a p.2‖₊ * ‖b p.1 - b p.2‖₊) hp)

/-- Upper bound criterion for `maxDiffPairNorm`. -/
theorem maxDiffPairNorm_le {K : Type*} [SeminormedRing K]
    {n : ℕ} {a b : Fin n → K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j k : Fin n, j < k → ‖a j - a k‖ * ‖b j - b k‖ ≤ C) :
    maxDiffPairNorm n a b ≤ C := by
  lift C to ℝ≥0 using hC
  rw [maxDiffPairNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.mp ?_)
  simpa only [NNReal.coe_mul, coe_nnNorm] using h p.1 p.2 (mem_strictOrderPairs.mp hp)

/-- Maximum weighted pairwise difference norm
`max_{1 ≤ j < k ≤ n} ‖r j‖ * ‖r k‖ * ‖a j - a k‖ * ‖b j - b k‖`. -/
def maxWeightedDiffPairNorm {K : Type*} [SeminormedRing K] (n : ℕ) (r a b : Fin n → K) : ℝ :=
  ((strictOrderPairs n).sup fun p ↦
    ‖r p.1‖₊ * ‖r p.2‖₊ * ‖a p.1 - a p.2‖₊ * ‖b p.1 - b p.2‖₊).toReal

/-- Unfolding lemma for `maxWeightedDiffPairNorm`. -/
theorem maxWeightedDiffPairNorm_def {K : Type*} [SeminormedRing K] (n : ℕ) (r a b : Fin n → K) :
    maxWeightedDiffPairNorm n r a b =
      ((strictOrderPairs n).sup fun p ↦
        ‖r p.1‖₊ * ‖r p.2‖₊ * ‖a p.1 - a p.2‖₊ * ‖b p.1 - b p.2‖₊).toReal :=
  by rfl

/-- `maxWeightedDiffPairNorm` is always nonnegative. -/
theorem maxWeightedDiffPairNorm_nonneg {K : Type*} [SeminormedRing K] (n : ℕ) (r a b : Fin n → K) :
    0 ≤ maxWeightedDiffPairNorm n r a b :=
  NNReal.coe_nonneg _

@[simp]
theorem maxWeightedDiffPairNorm_zero {K : Type*} [SeminormedRing K] (r a b : Fin 0 → K) :
    maxWeightedDiffPairNorm 0 r a b = 0 := by
  simp [maxWeightedDiffPairNorm]

@[simp]
theorem maxWeightedDiffPairNorm_one {K : Type*} [SeminormedRing K] (r a b : Fin 1 → K) :
    maxWeightedDiffPairNorm 1 r a b = 0 := by
  simp [maxWeightedDiffPairNorm]

/-- Every strictly ordered pair `(j, k)` satisfies
`‖r j‖ * ‖r k‖ * ‖a j - a k‖ * ‖b j - b k‖ ≤ maxWeightedDiffPairNorm`. -/
theorem norm_weighted_diff_le_maxWeightedDiffPairNorm {K : Type*} [SeminormedRing K]
    {n : ℕ} (r a b : Fin n → K) {j k : Fin n} (hjk : j < k) :
    ‖r j‖ * ‖r k‖ * ‖a j - a k‖ * ‖b j - b k‖ ≤ maxWeightedDiffPairNorm n r a b := by
  have hp : (j, k) ∈ strictOrderPairs n := mem_strictOrderPairs.mpr hjk
  rw [maxWeightedDiffPairNorm_def, ← coe_nnNorm, ← coe_nnNorm, ← coe_nnNorm, ← coe_nnNorm,
    ← NNReal.coe_mul, ← NNReal.coe_mul, ← NNReal.coe_mul]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup
      (f := fun p : Fin n × Fin n ↦ ‖r p.1‖₊ * ‖r p.2‖₊ * ‖a p.1 - a p.2‖₊ * ‖b p.1 - b p.2‖₊) hp)

/-- Upper bound criterion for `maxWeightedDiffPairNorm`. -/
theorem maxWeightedDiffPairNorm_le {K : Type*} [SeminormedRing K]
    {n : ℕ} {r a b : Fin n → K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j k : Fin n, j < k → ‖r j‖ * ‖r k‖ * ‖a j - a k‖ * ‖b j - b k‖ ≤ C) :
    maxWeightedDiffPairNorm n r a b ≤ C := by
  lift C to ℝ≥0 using hC
  rw [maxWeightedDiffPairNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.mp ?_)
  simpa only [NNReal.coe_mul, coe_nnNorm] using h p.1 p.2 (mem_strictOrderPairs.mp hp)

/-- Maximum weighted pairwise difference product norm
`max_{1 ≤ j < k ≤ n} ‖r j * r k * (a j - a k) * (b j - b k)‖`. -/
def maxWeightedDiffProdNorm {K : Type*} [SeminormedRing K] (n : ℕ) (r a b : Fin n → K) : ℝ :=
  ((strictOrderPairs n).sup fun p ↦
    ‖r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2)‖₊).toReal

/-- Unfolding lemma for `maxWeightedDiffProdNorm`. -/
theorem maxWeightedDiffProdNorm_def {K : Type*} [SeminormedRing K] (n : ℕ) (r a b : Fin n → K) :
    maxWeightedDiffProdNorm n r a b =
      ((strictOrderPairs n).sup fun p ↦
        ‖r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2)‖₊).toReal :=
  by rfl

/-- `maxWeightedDiffProdNorm` is always nonnegative. -/
theorem maxWeightedDiffProdNorm_nonneg {K : Type*} [SeminormedRing K] (n : ℕ) (r a b : Fin n → K) :
    0 ≤ maxWeightedDiffProdNorm n r a b :=
  NNReal.coe_nonneg _

@[simp]
theorem maxWeightedDiffProdNorm_zero {K : Type*} [SeminormedRing K] (r a b : Fin 0 → K) :
    maxWeightedDiffProdNorm 0 r a b = 0 := by
  simp [maxWeightedDiffProdNorm]

@[simp]
theorem maxWeightedDiffProdNorm_one {K : Type*} [SeminormedRing K] (r a b : Fin 1 → K) :
    maxWeightedDiffProdNorm 1 r a b = 0 := by
  simp [maxWeightedDiffProdNorm]

/-- Every strictly ordered pair `(j, k)` satisfies
`‖r j * r k * (a j - a k) * (b j - b k)‖ ≤ maxWeightedDiffProdNorm`. -/
theorem norm_weighted_diff_prod_le_maxWeightedDiffProdNorm {K : Type*} [SeminormedRing K]
    {n : ℕ} (r a b : Fin n → K) {j k : Fin n} (hjk : j < k) :
    ‖r j * r k * (a j - a k) * (b j - b k)‖ ≤ maxWeightedDiffProdNorm n r a b := by
  have hp : (j, k) ∈ strictOrderPairs n := mem_strictOrderPairs.mpr hjk
  rw [maxWeightedDiffProdNorm_def, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup
      (f := fun p : Fin n × Fin n ↦ ‖r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2)‖₊) hp)

/-- Upper bound criterion for `maxWeightedDiffProdNorm`. -/
theorem maxWeightedDiffProdNorm_le {K : Type*} [SeminormedRing K]
    {n : ℕ} {r a b : Fin n → K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j k : Fin n, j < k → ‖r j * r k * (a j - a k) * (b j - b k)‖ ≤ C) :
    maxWeightedDiffProdNorm n r a b ≤ C := by
  lift C to ℝ≥0 using hC
  rw [maxWeightedDiffProdNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p hp ↦ NNReal.coe_le_coe.mp ?_)
  simpa only [coe_nnNorm] using h p.1 p.2 (mem_strictOrderPairs.mp hp)

end FiniteMax

section InfiniteSup

/-- Supremum `⨆ (j < k), ‖a j * b k - a k * b j‖ ^ 2` over strictly ordered pairs in `ℕ × ℕ`. -/
noncomputable def iSupPairNormSq {K : Type*} [SeminormedRing K] (a b : ℕ → K) : ℝ :=
  ⨆ p : {p : ℕ × ℕ // p.1 < p.2}, ‖a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1‖ ^ 2

/-- Unfolding lemma for `iSupPairNormSq`. -/
theorem iSupPairNormSq_def {K : Type*} [SeminormedRing K] (a b : ℕ → K) :
    iSupPairNormSq a b =
      ⨆ p : {p : ℕ × ℕ // p.1 < p.2}, ‖a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1‖ ^ 2 :=
  by rfl

/-- Supremum `⨆ (j < k), ‖r j‖ * ‖r k‖ * ‖a j - a k‖ * ‖b j - b k‖` over strictly ordered pairs
in `ℕ × ℕ`. -/
noncomputable def iSupWeightedDiffPairNorm {K : Type*} [SeminormedRing K]
    (r a b : ℕ → K) : ℝ :=
  ⨆ p : {p : ℕ × ℕ // p.1 < p.2},
    ‖r p.1.1‖ * ‖r p.1.2‖ * ‖a p.1.1 - a p.1.2‖ * ‖b p.1.1 - b p.1.2‖

/-- Unfolding lemma for `iSupWeightedDiffPairNorm`. -/
theorem iSupWeightedDiffPairNorm_def {K : Type*} [SeminormedRing K] (r a b : ℕ → K) :
    iSupWeightedDiffPairNorm r a b =
      ⨆ p : {p : ℕ × ℕ // p.1 < p.2},
        ‖r p.1.1‖ * ‖r p.1.2‖ * ‖a p.1.1 - a p.1.2‖ * ‖b p.1.1 - b p.1.2‖ :=
  by rfl

/-- Supremum `⨆ (j < k), ‖r j * r k * (a j - a k) * (b j - b k)‖` over strictly ordered pairs
in `ℕ × ℕ`. -/
noncomputable def iSupWeightedDiffProdNorm {K : Type*} [SeminormedRing K]
    (r a b : ℕ → K) : ℝ :=
  ⨆ p : {p : ℕ × ℕ // p.1 < p.2},
    ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)‖

/-- Unfolding lemma for `iSupWeightedDiffProdNorm`. -/
theorem iSupWeightedDiffProdNorm_def {K : Type*} [SeminormedRing K] (r a b : ℕ → K) :
    iSupWeightedDiffProdNorm r a b =
      ⨆ p : {p : ℕ × ℕ // p.1 < p.2},
        ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)‖ :=
  by rfl

private lemma exists_norm_bound_of_tendsto_zero {K : Type*} [SeminormedAddCommGroup K]
    {a : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, ‖a j‖ ≤ M := by
  obtain ⟨C, hC⟩ := (ha.cauchySeq.isBounded_range).subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun j ↦ ?_⟩
  have hj : a j ∈ Metric.closedBall (0 : K) C := hC (Set.mem_range_self j)
  rw [Metric.mem_closedBall, dist_zero_right] at hj
  exact hj.trans (le_max_left _ _)

/-- Boundedness of `‖a j * b k - a k * b j‖ ^ 2` when `a, b → 0`. -/
theorem bddAbove_pairNormSq_of_tendsto_zero {K : Type*} [SeminormedRing K]
    {a b : ℕ → K} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
      ‖a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1‖ ^ 2) := by
  obtain ⟨Ma, hMa0, hMa⟩ := exists_norm_bound_of_tendsto_zero ha
  obtain ⟨Mb, hMb0, hMb⟩ := exists_norm_bound_of_tendsto_zero hb
  refine ⟨(2 * (Ma * Mb)) ^ 2, ?_⟩
  rintro _ ⟨⟨⟨j, k⟩, _⟩, rfl⟩
  have h1 : ‖a j * b k - a k * b j‖ ≤ 2 * (Ma * Mb) := by
    calc ‖a j * b k - a k * b j‖
        ≤ ‖a j * b k‖ + ‖a k * b j‖ := norm_sub_le _ _
      _ ≤ ‖a j‖ * ‖b k‖ + ‖a k‖ * ‖b j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ Ma * Mb + Ma * Mb :=
          add_le_add (mul_le_mul (hMa j) (hMb k) (norm_nonneg _) hMa0)
            (mul_le_mul (hMa k) (hMb j) (norm_nonneg _) hMa0)
      _ = 2 * (Ma * Mb) := by ring
  exact sq_le_sq.mpr
    (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact h1)

/-- Boundedness of `‖r j‖ * ‖r k‖ * ‖a j - a k‖ * ‖b j - b k‖` when `r, a, b → 0`. -/
theorem bddAbove_weightedDiffPairNorm_of_tendsto_zero {K : Type*} [SeminormedRing K]
    {r a b : ℕ → K} (hr : Tendsto r atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
      ‖r p.1.1‖ * ‖r p.1.2‖ * ‖a p.1.1 - a p.1.2‖ * ‖b p.1.1 - b p.1.2‖) := by
  obtain ⟨Mr, hMr0, hMr⟩ := exists_norm_bound_of_tendsto_zero hr
  obtain ⟨Ma, hMa0, hMa⟩ := exists_norm_bound_of_tendsto_zero ha
  obtain ⟨Mb, hMb0, hMb⟩ := exists_norm_bound_of_tendsto_zero hb
  refine ⟨Mr * Mr * (2 * Ma) * (2 * Mb), ?_⟩
  rintro _ ⟨⟨⟨j, k⟩, _⟩, rfl⟩
  have hda : ‖a j - a k‖ ≤ 2 * Ma := by
    calc ‖a j - a k‖ ≤ ‖a j‖ + ‖a k‖ := norm_sub_le _ _
      _ ≤ Ma + Ma := add_le_add (hMa j) (hMa k)
      _ = 2 * Ma := by ring
  have hdb : ‖b j - b k‖ ≤ 2 * Mb := by
    calc ‖b j - b k‖ ≤ ‖b j‖ + ‖b k‖ := norm_sub_le _ _
      _ ≤ Mb + Mb := add_le_add (hMb j) (hMb k)
      _ = 2 * Mb := by ring
  have h12 : ‖r j‖ * ‖r k‖ ≤ Mr * Mr :=
    mul_le_mul (hMr j) (hMr k) (norm_nonneg _) hMr0
  have h123 : ‖r j‖ * ‖r k‖ * ‖a j - a k‖ ≤ Mr * Mr * (2 * Ma) :=
    mul_le_mul h12 hda (norm_nonneg _) (by positivity)
  exact mul_le_mul h123 hdb (norm_nonneg _) (by positivity)

/-- Boundedness of `‖r j * r k * (a j - a k) * (b j - b k)‖` when `r, a, b → 0`. -/
theorem bddAbove_weightedDiffProdNorm_of_tendsto_zero {K : Type*} [SeminormedRing K]
    {r a b : ℕ → K} (hr : Tendsto r atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
      ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)‖) := by
  obtain ⟨C, hC⟩ := bddAbove_weightedDiffPairNorm_of_tendsto_zero hr ha hb
  refine ⟨C, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hmul : ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)‖ ≤
      ‖r p.1.1‖ * ‖r p.1.2‖ * ‖a p.1.1 - a p.1.2‖ * ‖b p.1.1 - b p.1.2‖ := by
    calc ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)‖
        ≤ ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2)‖ * ‖b p.1.1 - b p.1.2‖ := norm_mul_le _ _
      _ ≤ (‖r p.1.1 * r p.1.2‖ * ‖a p.1.1 - a p.1.2‖) * ‖b p.1.1 - b p.1.2‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖r p.1.1‖ * ‖r p.1.2‖ * ‖a p.1.1 - a p.1.2‖) * ‖b p.1.1 - b p.1.2‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
  exact hmul.trans (hC ⟨p, rfl⟩)

/-- `iSupPairNormSq` is always nonnegative. -/
theorem iSupPairNormSq_nonneg {K : Type*} [SeminormedRing K] (a b : ℕ → K) :
    0 ≤ iSupPairNormSq a b := by
  rw [iSupPairNormSq_def]
  exact Real.iSup_nonneg fun _ ↦ sq_nonneg _

/-- `iSupWeightedDiffPairNorm` is always nonnegative. -/
theorem iSupWeightedDiffPairNorm_nonneg {K : Type*} [SeminormedRing K] (r a b : ℕ → K) :
    0 ≤ iSupWeightedDiffPairNorm r a b := by
  rw [iSupWeightedDiffPairNorm_def]
  exact Real.iSup_nonneg fun _ ↦ by positivity

/-- `iSupWeightedDiffProdNorm` is always nonnegative. -/
theorem iSupWeightedDiffProdNorm_nonneg {K : Type*} [SeminormedRing K] (r a b : ℕ → K) :
    0 ≤ iSupWeightedDiffProdNorm r a b := by
  rw [iSupWeightedDiffProdNorm_def]
  exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Finite prefix bound for `maxPairNormSq` in terms of `iSupPairNormSq`. -/
theorem maxPairNormSq_le_iSupPairNormSq {K : Type*} [SeminormedRing K]
    {a b : ℕ → K}
    (hbdd : BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
      ‖a p.1.1 * b p.1.2 - a p.1.2 * b p.1.1‖ ^ 2))
    (n : ℕ) :
    maxPairNormSq n (fun j : Fin n ↦ a j) (fun j : Fin n ↦ b j) ≤ iSupPairNormSq a b := by
  refine maxPairNormSq_le (iSupPairNormSq_nonneg a b) fun j k hjk ↦ ?_
  rw [iSupPairNormSq_def]
  exact le_ciSup hbdd ⟨(j.1, k.1), hjk⟩

/-- Finite prefix bound for `maxWeightedDiffPairNorm` in terms of `iSupWeightedDiffPairNorm`. -/
theorem maxWeightedDiffPairNorm_le_iSupWeightedDiffPairNorm {K : Type*} [SeminormedRing K]
    {r a b : ℕ → K}
    (hbdd : BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
      ‖r p.1.1‖ * ‖r p.1.2‖ * ‖a p.1.1 - a p.1.2‖ * ‖b p.1.1 - b p.1.2‖))
    (n : ℕ) :
    maxWeightedDiffPairNorm n (fun j : Fin n ↦ r j) (fun j : Fin n ↦ a j)
      (fun j : Fin n ↦ b j) ≤ iSupWeightedDiffPairNorm r a b := by
  refine maxWeightedDiffPairNorm_le (iSupWeightedDiffPairNorm_nonneg r a b) fun j k hjk ↦ ?_
  rw [iSupWeightedDiffPairNorm_def]
  exact le_ciSup hbdd ⟨(j.1, k.1), hjk⟩

/-- Finite prefix bound for `maxWeightedDiffProdNorm` in terms of `iSupWeightedDiffProdNorm`. -/
theorem maxWeightedDiffProdNorm_le_iSupWeightedDiffProdNorm {K : Type*} [SeminormedRing K]
    {r a b : ℕ → K}
    (hbdd : BddAbove (Set.range fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
      ‖r p.1.1 * r p.1.2 * (a p.1.1 - a p.1.2) * (b p.1.1 - b p.1.2)‖))
    (n : ℕ) :
    maxWeightedDiffProdNorm n (fun j : Fin n ↦ r j) (fun j : Fin n ↦ a j)
      (fun j : Fin n ↦ b j) ≤ iSupWeightedDiffProdNorm r a b := by
  refine maxWeightedDiffProdNorm_le (iSupWeightedDiffProdNorm_nonneg r a b) fun j k hjk ↦ ?_
  rw [iSupWeightedDiffProdNorm_def]
  exact le_ciSup hbdd ⟨(j.1, k.1), hjk⟩

end InfiniteSup

section RingIdentities

private lemma sum_swap_strictOrderPairs {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Fin n → Fin n → R) :
    (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1, f p.1 p.2) =
      ∑ p ∈ strictOrderPairs n, f p.2 p.1 := by
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact mem_strictOrderPairs.mpr hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_strictOrderPairs.mp hq
  · intro _ _
    rfl

private lemma sum_diag_fin {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Fin n → Fin n → R) :
    (∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2).filter
      fun p : Fin n × Fin n ↦ ¬ p.2 < p.1, f p.1 p.2) =
      ∑ j : Fin n, f j j := by
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp₁ hp₂
    exact Prod.ext h ((le_antisymm hp₁.1 hp₁.2).trans (h.trans (le_antisymm hp₂.2 hp₂.1)))
  · intro j _
    refine ⟨(j, j), ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    rw [le_antisymm hp.2 hp.1]

/-- Decomposition of any double sum over `Fin n × Fin n` into diagonal and strictly ordered
off-diagonal pairs, without requiring division by `2`. -/
theorem sum_double_eq_diag_add_strictOrderPairs {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Fin n → Fin n → R) :
    (∑ j : Fin n, ∑ k : Fin n, f j k) =
      (∑ j : Fin n, f j j) + ∑ p ∈ strictOrderPairs n, (f p.1 p.2 + f p.2 p.1) := by
  have hprod : (∑ j : Fin n, ∑ k : Fin n, f j k) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ f p.1 p.2)).symm
  have hsplit1 : (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), f p.1 p.2) =
      (∑ p ∈ strictOrderPairs n, f p.1 p.2) +
        ∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2, f p.1 p.2 := by
    rw [strictOrderPairs_def]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit2 : (∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2, f p.1 p.2) =
      (∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2).filter
        fun p : Fin n × Fin n ↦ p.2 < p.1, f p.1 p.2) +
      ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2).filter
        fun p : Fin n × Fin n ↦ ¬ p.2 < p.1, f p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hf1 : ((Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2).filter
      fun p : Fin n × Fin n ↦ p.2 < p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨not_lt.mpr h.le, h⟩⟩
  rw [hprod, hsplit1, hsplit2, hf1, sum_swap_strictOrderPairs, sum_diag_fin,
    Finset.sum_add_distrib]
  ac_rfl

/-- Characteristic-free **Lagrange identity** in an arbitrary commutative ring `R`:
`(∑ j, a j ^ 2) * (∑ k, b k ^ 2) - (∑ j, a j * b j) ^ 2 = ∑_{j < k} (a j * b k - a k * b j) ^ 2`.
-/
theorem lagrange_identity {R : Type*} [CommRing R] (n : ℕ) (a b : Fin n → R) :
    (∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) - (∑ j : Fin n, a j * b j) ^ 2 =
      ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 := by
  have hdbl : (∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) - (∑ j : Fin n, a j * b j) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, (a j ^ 2 * b k ^ 2 - a j * b j * (a k * b k)) := by
    rw [Finset.sum_mul, sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdbl, sum_double_eq_diag_add_strictOrderPairs]
  have hdiag : (∑ j : Fin n, (a j ^ 2 * b j ^ 2 - a j * b j * (a j * b j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Characteristic-free **weighted Korkin identity** in an arbitrary commutative ring `R`:
`(∑ k, r k) * (∑ j, r j * a j * b j) - (∑ j, r j * a j) * (∑ k, r k * b k) =
  ∑_{j < k} r j * r k * (a j - a k) * (b j - b k)`. -/
theorem weighted_korkin_identity {R : Type*} [CommRing R] (n : ℕ) (r a b : Fin n → R) :
    (∑ k : Fin n, r k) * (∑ j : Fin n, r j * a j * b j) -
        (∑ j : Fin n, r j * a j) * (∑ k : Fin n, r k * b k) =
      ∑ p ∈ strictOrderPairs n, r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2) := by
  have hdbl : (∑ k : Fin n, r k) * (∑ j : Fin n, r j * a j * b j) -
        (∑ j : Fin n, r j * a j) * (∑ k : Fin n, r k * b k) =
      ∑ j : Fin n, ∑ k : Fin n, (r k * (r j * a j * b j) - (r j * a j) * (r k * b k)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdbl, sum_double_eq_diag_add_strictOrderPairs]
  have hdiag : (∑ j : Fin n, (r j * (r j * a j * b j) - (r j * a j) * (r j * b j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Characteristic-free **Korkin identity** (specialization of `weighted_korkin_identity` to
`r = 1`) in an arbitrary commutative ring `R`:
`n * (∑ j, a j * b j) - (∑ j, a j) * (∑ k, b k) = ∑_{j < k} (a j - a k) * (b j - b k)`. -/
theorem korkin_identity {R : Type*} [CommRing R] (n : ℕ) (a b : Fin n → R) :
    (n : R) * (∑ j : Fin n, a j * b j) - (∑ j : Fin n, a j) * (∑ k : Fin n, b k) =
      ∑ p ∈ strictOrderPairs n, (a p.1 - a p.2) * (b p.1 - b p.2) := by
  have h := weighted_korkin_identity n (fun _ : Fin n ↦ (1 : R)) a b
  simpa using h

/-- Characteristic-free **Cauchy-Binet identity** (Section 3, eq. line 477) in an arbitrary
commutative ring `R`:
`(∑ j, a j * c j) * (∑ k, b k * d k) - (∑ j, a j * d j) * (∑ k, b k * c k) =
  ∑_{j < k} (a j * b k - b j * a k) * (c j * d k - d j * c k)`. -/
theorem cauchy_binet_identity {R : Type*} [CommRing R] (n : ℕ) (a b c d : Fin n → R) :
    (∑ j : Fin n, a j * c j) * (∑ k : Fin n, b k * d k) -
        (∑ j : Fin n, a j * d j) * (∑ k : Fin n, b k * c k) =
      ∑ p ∈ strictOrderPairs n,
        (a p.1 * b p.2 - b p.1 * a p.2) * (c p.1 * d p.2 - d p.1 * c p.2) := by
  have hdbl : (∑ j : Fin n, a j * c j) * (∑ k : Fin n, b k * d k) -
        (∑ j : Fin n, a j * d j) * (∑ k : Fin n, b k * c k) =
      ∑ j : Fin n, ∑ k : Fin n,
        ((a j * c j) * (b k * d k) - (a j * d j) * (b k * c k)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdbl, sum_double_eq_diag_add_strictOrderPairs]
  have hdiag : (∑ j : Fin n,
      ((a j * c j) * (b j * d j) - (a j * d j) * (b j * c j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hdiag, zero_add]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

end RingIdentities

end Papers.arxiv_2608_05194
