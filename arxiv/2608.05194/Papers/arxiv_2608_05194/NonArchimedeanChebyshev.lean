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

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Papers.arxiv_2608_05194.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Non-Archimedean Chebyshev Arithmetic Mean Inequalities

This module formalizes the finite, weighted finite, infinite series, and reverse non-Archimedean
Chebyshev arithmetic mean inequalities of Section 2 of K. Mahesh Krishna's paper, together with
concrete `2`-adic counterexamples demonstrating the necessity of unit weight normalization in the
infinite series theorems, a characteristic-`2` witness showing `(n : K) = 0` can occur for
positive `n` (so `(n : K) ≠ 0` is required when dividing by `n`), and a non-degenerate `2`-adic
witness.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_finite`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_arithmeticMean_finite`: unweighted finite
  non-Archimedean Chebyshev inequalities.
- `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_finite`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_finite_general`: normalized and
  general weighted finite non-Archimedean Chebyshev inequalities.
- `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_infinite_general_of_summable`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_infinite_of_summable`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_weighted_infinite_general_of_summable`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_weighted_infinite_of_summable`:
  completeness-free infinite series weighted Chebyshev inequalities for summable sequences.
- `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_infinite`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_weighted_infinite_general`: normalized and
  general weighted infinite series non-Archimedean Chebyshev inequalities over complete fields.
- `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_weighted_infinite_general`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_weighted_infinite`: reverse weighted
  infinite series non-Archimedean Chebyshev inequalities over complete fields.
- `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_finite_unscaled`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_finite`,
  `Papers.arxiv_2608_05194.nonarchimedean_chebyshev_reverse_arithmeticMean_finite`: finite
  reverse non-Archimedean Chebyshev inequalities.
- `Papers.arxiv_2608_05194.counterexample_unnormalized_weighted_infinite`,
  `Papers.arxiv_2608_05194.counterexample_unnormalized_reverse_weighted_infinite`,
  `Papers.arxiv_2608_05194.witness_positive_char_natCast_zero`,
  `Papers.arxiv_2608_05194.nonvacuity_padic_witness`: concrete `2`-adic and characteristic-`2`
  counterexamples and non-vacuity benchmarks.

## Source correspondence

- `CHEBYSHEV.tex` (`arXiv:2608.05194v1`):
  - Section 2 (Theorem 2.5, lines 321-358): `nonarchimedean_chebyshev_finite` and
    `nonarchimedean_chebyshev_arithmeticMean_finite`.
  - Section 2 (Theorem 2.6, lines 359-391): `nonarchimedean_chebyshev_weighted_finite`.
  - Section 2 (Corollary 2.7, lines 392-398): `nonarchimedean_chebyshev_weighted_finite_general`.
  - Section 2 (Theorem 2.8, lines 399-408): `nonarchimedean_chebyshev_weighted_infinite`.
  - Section 2 (Corollary 2.9, lines 409-418): `nonarchimedean_chebyshev_weighted_infinite_general`.
  - Section 2 (Theorem 2.10, lines 419-449): `nonarchimedean_chebyshev_reverse_weighted_infinite`
    and `nonarchimedean_chebyshev_reverse_weighted_infinite_general`.
  - Section 2 (Corollary 2.11, lines 450-462): `nonarchimedean_chebyshev_reverse_finite_unscaled`,
    `nonarchimedean_chebyshev_reverse_finite`, and
    `nonarchimedean_chebyshev_reverse_arithmeticMean_finite`.
-/

public section

namespace Papers.arxiv_2608_05194

open Filter
open scoped NNReal Topology

section FiniteChebyshev

/-- **Non-Archimedean Chebyshev Arithmetic Mean Inequality (finite sum form)**.
For `a b : Fin n → K` over a non-Archimedean normed field `K`,
`‖∑ j, a j‖ * ‖∑ k, b k‖ ≤ max (‖(n : K)‖ * ‖∑ j, a j * b j‖) (maxDiffPairNorm n a b)`. -/
theorem nonarchimedean_chebyshev_finite {K : Type*} [NormedField K] [IsUltrametricDist K]
    (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j‖ * ‖∑ k : Fin n, b k‖ ≤
      max (‖(n : K)‖ * ‖∑ j : Fin n, a j * b j‖) (maxDiffPairNorm n a b) := by
  have hk := korkin_identity n a b
  have hprod : (∑ j : Fin n, a j) * (∑ k : Fin n, b k) =
      (n : K) * (∑ j : Fin n, a j * b j) -
        ∑ p ∈ strictOrderPairs n, (a p.1 - a p.2) * (b p.1 - b p.2) := by
    rw [← hk, sub_sub_self]
  rw [← norm_mul, hprod, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
  · rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (maxDiffPairNorm_nonneg n a b) ?_
    intro p hp
    rw [norm_mul]
    exact norm_diff_mul_le_maxDiffPairNorm a b (mem_strictOrderPairs.mp hp)

/-- **Non-Archimedean Chebyshev Arithmetic Mean Inequality (mean form)**.
For `a b : Fin n → K` over a non-Archimedean normed field `K` with `(n : K) ≠ 0`,
`‖arithmeticMean n a‖ * ‖arithmeticMean n b‖ ≤`
`max ‖arithmeticMean n (fun j ↦ a j * b j)‖ ((1 / ‖(n : K)‖ ^ 2) * maxDiffPairNorm n a b)`. -/
theorem nonarchimedean_chebyshev_arithmeticMean_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (hn : (n : K) ≠ 0) (a b : Fin n → K) :
    ‖arithmeticMean n a‖ * ‖arithmeticMean n b‖ ≤
      max ‖arithmeticMean n (fun j ↦ a j * b j)‖
        ((1 / ‖(n : K)‖ ^ 2) * maxDiffPairNorm n a b) := by
  have hn_norm : ‖(n : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hc_nonneg : 0 ≤ 1 / ‖(n : K)‖ ^ 2 := by positivity
  have hmul : ‖arithmeticMean n a‖ * ‖arithmeticMean n b‖ =
      (1 / ‖(n : K)‖ ^ 2) * (‖∑ j : Fin n, a j‖ * ‖∑ k : Fin n, b k‖) := by
    simp only [norm_arithmeticMean]
    field_simp [hn_norm]
  rw [hmul]
  refine (mul_le_mul_of_nonneg_left (nonarchimedean_chebyshev_finite n a b) hc_nonneg).trans ?_
  rw [mul_max_of_nonneg _ _ hc_nonneg]
  refine max_le_max ?_ le_rfl
  rw [norm_arithmeticMean]
  have hcancel : (1 / ‖(n : K)‖ ^ 2) * (‖(n : K)‖ * ‖∑ j : Fin n, a j * b j‖) =
      ‖∑ j : Fin n, a j * b j‖ / ‖(n : K)‖ := by
    field_simp [hn_norm]
  exact hcancel.le

/-- **General Weighted Finite Non-Archimedean Chebyshev Inequality**.
For arbitrary weights `r : Fin n → K` and tuples `a b : Fin n → K`,
`‖∑ j, r j * a j‖ * ‖∑ k, r k * b k‖ ≤`
`max (‖∑ k, r k‖ * ‖∑ j, r j * a j * b j‖) (maxWeightedDiffPairNorm n r a b)`. -/
theorem nonarchimedean_chebyshev_weighted_finite_general {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (r a b : Fin n → K) :
    ‖∑ j : Fin n, r j * a j‖ * ‖∑ k : Fin n, r k * b k‖ ≤
      max (‖∑ k : Fin n, r k‖ * ‖∑ j : Fin n, r j * a j * b j‖)
        (maxWeightedDiffPairNorm n r a b) := by
  have hwk := weighted_korkin_identity n r a b
  have hprod : (∑ j : Fin n, r j * a j) * (∑ k : Fin n, r k * b k) =
      (∑ k : Fin n, r k) * (∑ j : Fin n, r j * a j * b j) -
        ∑ p ∈ strictOrderPairs n, r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2) := by
    rw [← hwk, sub_sub_self]
  rw [← norm_mul, hprod, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
  · rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (maxWeightedDiffPairNorm_nonneg n r a b) ?_
    intro p hp
    rw [norm_mul, norm_mul, norm_mul]
    exact norm_weighted_diff_le_maxWeightedDiffPairNorm r a b (mem_strictOrderPairs.mp hp)

/-- **Normalized Weighted Finite Non-Archimedean Chebyshev Inequality** (`NACAMI`).
When `∑ j, r j = 1`,
`‖∑ j, r j * a j‖ * ‖∑ k, r k * b k‖ ≤`
`max ‖∑ j, r j * a j * b j‖ (maxWeightedDiffPairNorm n r a b)`. -/
theorem nonarchimedean_chebyshev_weighted_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (r a b : Fin n → K) (hr1 : ∑ j : Fin n, r j = 1) :
    ‖∑ j : Fin n, r j * a j‖ * ‖∑ k : Fin n, r k * b k‖ ≤
      max ‖∑ j : Fin n, r j * a j * b j‖ (maxWeightedDiffPairNorm n r a b) := by
  have h := nonarchimedean_chebyshev_weighted_finite_general n r a b
  simpa [hr1] using h

end FiniteChebyshev

section InfiniteChebyshev

private lemma summable_of_tendsto_zero {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {f : ℕ → K} (hf : Tendsto f atTop (𝓝 0)) : Summable f :=
  (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f).mpr
    (by rwa [Nat.cofinite_eq_atTop])

private lemma tendsto_fin_sum_norm_of_summable {K : Type*} [NormedField K]
    {f : ℕ → K} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ‖∑ j : Fin n, f j‖) atTop (𝓝 ‖∑' j : ℕ, f j‖) := by
  have hsum : Tendsto (fun n : ℕ ↦ ∑ j : Fin n, f j) atTop (𝓝 (∑' j : ℕ, f j)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hf.hasSum.tendsto_sum_nat
  exact hsum.norm

private lemma tendsto_mul_zero_of_tendsto_zero {K : Type*} [NormedField K]
    {f g : ℕ → K} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun j : ℕ ↦ f j * g j) atTop (𝓝 0) := by
  simpa only [mul_zero] using hf.mul hg

/-- **General Weighted Infinite Series Non-Archimedean Chebyshev Inequality** (completeness-free
form): for null sequences `a, b : ℕ → K` and weights `r : ℕ → K` in an arbitrary non-Archimedean
normed field `K` such that `r`, `r * a`, `r * b`, and `r * a * b` are summable,
`‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖ ≤`
`max (‖∑' k, r k‖ * ‖∑' j, r j * a j * b j‖) (iSupWeightedDiffPairNorm r a b)`. -/
theorem nonarchimedean_chebyshev_weighted_infinite_general_of_summable {K : Type*} [NormedField K]
    [IsUltrametricDist K] (r a b : ℕ → K)
    (hr_sum : Summable r) (hra_sum : Summable (fun j : ℕ ↦ r j * a j))
    (hrb_sum : Summable (fun k : ℕ ↦ r k * b k))
    (hrab_sum : Summable (fun j : ℕ ↦ r j * a j * b j))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖ ≤
      max (‖∑' k : ℕ, r k‖ * ‖∑' j : ℕ, r j * a j * b j‖) (iSupWeightedDiffPairNorm r a b) := by
  have hr : Tendsto r atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hr_sum.tendsto_cofinite_zero
  have hlim_lhs :
      Tendsto (fun n : ℕ ↦ ‖∑ j : Fin n, r j * a j‖ * ‖∑ k : Fin n, r k * b k‖)
        atTop (𝓝 (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖)) :=
    (tendsto_fin_sum_norm_of_summable hra_sum).mul (tendsto_fin_sum_norm_of_summable hrb_sum)
  have hlim_rhs :
      Tendsto
        (fun n : ℕ ↦
          max (‖∑ k : Fin n, r k‖ * ‖∑ j : Fin n, r j * a j * b j‖)
            (iSupWeightedDiffPairNorm r a b))
        atTop
        (𝓝 (max (‖∑' k : ℕ, r k‖ * ‖∑' j : ℕ, r j * a j * b j‖)
          (iSupWeightedDiffPairNorm r a b))) :=
    ((tendsto_fin_sum_norm_of_summable hr_sum).mul
      (tendsto_fin_sum_norm_of_summable hrab_sum)).max tendsto_const_nhds
  have hbdd := bddAbove_weightedDiffPairNorm_of_tendsto_zero hr ha hb
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun n ↦ ?_)
  exact (nonarchimedean_chebyshev_weighted_finite_general n
    (fun j : Fin n ↦ r j) (fun j : Fin n ↦ a j) (fun j : Fin n ↦ b j)).trans
    (max_le_max le_rfl (maxWeightedDiffPairNorm_le_iSupWeightedDiffPairNorm hbdd n))

/-- **Normalized Weighted Infinite Series Non-Archimedean Chebyshev Inequality** (completeness-free
form): when `HasSum r 1`, `r * a`, `r * b`, and `r * a * b` are summable, and `a, b → 0`,
`‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖ ≤`
`max ‖∑' j, r j * a j * b j‖ (iSupWeightedDiffPairNorm r a b)`. -/
theorem nonarchimedean_chebyshev_weighted_infinite_of_summable {K : Type*} [NormedField K]
    [IsUltrametricDist K] (r a b : ℕ → K)
    (hr1 : HasSum r 1) (hra_sum : Summable (fun j : ℕ ↦ r j * a j))
    (hrb_sum : Summable (fun k : ℕ ↦ r k * b k))
    (hrab_sum : Summable (fun j : ℕ ↦ r j * a j * b j))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖ ≤
      max ‖∑' j : ℕ, r j * a j * b j‖ (iSupWeightedDiffPairNorm r a b) := by
  have h := nonarchimedean_chebyshev_weighted_infinite_general_of_summable r a b
    hr1.summable hra_sum hrb_sum hrab_sum ha hb
  simpa [hr1.tsum_eq] using h

/-- **General Weighted Infinite Series Non-Archimedean Chebyshev Inequality**.
For null sequences `r, a, b : ℕ → K` in a complete non-Archimedean normed field `K`,
`‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖ ≤`
`max (‖∑' k, r k‖ * ‖∑' j, r j * a j * b j‖) (iSupWeightedDiffPairNorm r a b)`. -/
theorem nonarchimedean_chebyshev_weighted_infinite_general {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (r a b : ℕ → K)
    (hr : Tendsto r atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖ ≤
      max (‖∑' k : ℕ, r k‖ * ‖∑' j : ℕ, r j * a j * b j‖) (iSupWeightedDiffPairNorm r a b) := by
  have hra : Tendsto (fun j ↦ r j * a j) atTop (𝓝 0) := tendsto_mul_zero_of_tendsto_zero hr ha
  have hrb : Tendsto (fun j ↦ r j * b j) atTop (𝓝 0) := tendsto_mul_zero_of_tendsto_zero hr hb
  have hrab : Tendsto (fun j ↦ r j * a j * b j) atTop (𝓝 0) :=
    tendsto_mul_zero_of_tendsto_zero hra hb
  exact nonarchimedean_chebyshev_weighted_infinite_general_of_summable r a b
    (summable_of_tendsto_zero hr) (summable_of_tendsto_zero hra)
    (summable_of_tendsto_zero hrb) (summable_of_tendsto_zero hrab) ha hb

/-- **Normalized Weighted Infinite Series Non-Archimedean Chebyshev Inequality**.
When `HasSum r 1` and `a, b → 0`,
`‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖ ≤`
`max ‖∑' j, r j * a j * b j‖ (iSupWeightedDiffPairNorm r a b)`. -/
theorem nonarchimedean_chebyshev_weighted_infinite {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (r a b : ℕ → K)
    (hr1 : HasSum r 1) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖ ≤
      max ‖∑' j : ℕ, r j * a j * b j‖ (iSupWeightedDiffPairNorm r a b) := by
  have hr : Tendsto r atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hr1.summable.tendsto_cofinite_zero
  have h := nonarchimedean_chebyshev_weighted_infinite_general r a b hr ha hb
  simpa [hr1.tsum_eq] using h

end InfiniteChebyshev

section ReverseChebyshev

/-- **General Reverse Weighted Infinite Series Non-Archimedean Chebyshev Inequality**
(completeness-free form): for null sequences `a, b : ℕ → K` and weights `r : ℕ → K` in an
arbitrary non-Archimedean normed field `K` such that `r`, `r * a`, `r * b`, and `r * a * b` are
summable,
`‖∑' k, r k‖ * ‖∑' j, r j * a j * b j‖ ≤`
`max (‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖) (iSupWeightedDiffProdNorm r a b)`. -/
theorem nonarchimedean_chebyshev_reverse_weighted_infinite_general_of_summable {K : Type*}
    [NormedField K] [IsUltrametricDist K] (r a b : ℕ → K)
    (hr_sum : Summable r) (hra_sum : Summable (fun j : ℕ ↦ r j * a j))
    (hrb_sum : Summable (fun k : ℕ ↦ r k * b k))
    (hrab_sum : Summable (fun j : ℕ ↦ r j * a j * b j))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' k : ℕ, r k‖ * ‖∑' j : ℕ, r j * a j * b j‖ ≤
      max (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖) (iSupWeightedDiffProdNorm r a b) := by
  have hr : Tendsto r atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hr_sum.tendsto_cofinite_zero
  have hlim_lhs :
      Tendsto (fun n : ℕ ↦ ‖∑ k : Fin n, r k‖ * ‖∑ j : Fin n, r j * a j * b j‖)
        atTop (𝓝 (‖∑' k : ℕ, r k‖ * ‖∑' j : ℕ, r j * a j * b j‖)) :=
    (tendsto_fin_sum_norm_of_summable hr_sum).mul (tendsto_fin_sum_norm_of_summable hrab_sum)
  have hlim_rhs :
      Tendsto
        (fun n : ℕ ↦
          max (‖∑ j : Fin n, r j * a j‖ * ‖∑ k : Fin n, r k * b k‖)
            (iSupWeightedDiffProdNorm r a b))
        atTop
        (𝓝 (max (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖)
          (iSupWeightedDiffProdNorm r a b))) :=
    ((tendsto_fin_sum_norm_of_summable hra_sum).mul
      (tendsto_fin_sum_norm_of_summable hrb_sum)).max tendsto_const_nhds
  have hbdd := bddAbove_weightedDiffProdNorm_of_tendsto_zero hr ha hb
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hwk := weighted_korkin_identity n
    (fun j : Fin n ↦ r j) (fun j : Fin n ↦ a j) (fun j : Fin n ↦ b j)
  have hprod : (∑ k : Fin n, r k) * (∑ j : Fin n, r j * a j * b j) =
      (∑ j : Fin n, r j * a j) * (∑ k : Fin n, r k * b k) +
        ∑ p ∈ strictOrderPairs n, r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2) :=
    sub_eq_iff_eq_add'.mp hwk
  rw [← norm_mul, hprod]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
  · refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (maxWeightedDiffProdNorm_nonneg n (fun j : Fin n ↦ r j) (fun j : Fin n ↦ a j)
        (fun j : Fin n ↦ b j)) ?_).trans
      (maxWeightedDiffProdNorm_le_iSupWeightedDiffProdNorm (r := r) (a := a) (b := b) hbdd n)
    intro p hp
    exact norm_weighted_diff_prod_le_maxWeightedDiffProdNorm
      (fun j : Fin n ↦ r j) (fun j : Fin n ↦ a j) (fun j : Fin n ↦ b j)
      (mem_strictOrderPairs.mp hp)

/-- **Normalized Reverse Weighted Infinite Series Non-Archimedean Chebyshev Inequality**
(completeness-free form): when `HasSum r 1`, `r * a`, `r * b`, and `r * a * b` are summable, and
`a, b → 0`,
`‖∑' j, r j * a j * b j‖ ≤`
`max (‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖) (iSupWeightedDiffProdNorm r a b)`. -/
theorem nonarchimedean_chebyshev_reverse_weighted_infinite_of_summable {K : Type*} [NormedField K]
    [IsUltrametricDist K] (r a b : ℕ → K)
    (hr1 : HasSum r 1) (hra_sum : Summable (fun j : ℕ ↦ r j * a j))
    (hrb_sum : Summable (fun k : ℕ ↦ r k * b k))
    (hrab_sum : Summable (fun j : ℕ ↦ r j * a j * b j))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, r j * a j * b j‖ ≤
      max (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖) (iSupWeightedDiffProdNorm r a b) := by
  have h := nonarchimedean_chebyshev_reverse_weighted_infinite_general_of_summable r a b
    hr1.summable hra_sum hrb_sum hrab_sum ha hb
  simpa [hr1.tsum_eq] using h

/-- **General Reverse Weighted Infinite Series Non-Archimedean Chebyshev Inequality**.
For null sequences `r, a, b : ℕ → K` in a complete non-Archimedean normed field `K`,
`‖∑' k, r k‖ * ‖∑' j, r j * a j * b j‖ ≤`
`max (‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖) (iSupWeightedDiffProdNorm r a b)`. -/
theorem nonarchimedean_chebyshev_reverse_weighted_infinite_general {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (r a b : ℕ → K)
    (hr : Tendsto r atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' k : ℕ, r k‖ * ‖∑' j : ℕ, r j * a j * b j‖ ≤
      max (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖) (iSupWeightedDiffProdNorm r a b) := by
  have hra : Tendsto (fun j ↦ r j * a j) atTop (𝓝 0) := tendsto_mul_zero_of_tendsto_zero hr ha
  have hrb : Tendsto (fun j ↦ r j * b j) atTop (𝓝 0) := tendsto_mul_zero_of_tendsto_zero hr hb
  have hrab : Tendsto (fun j ↦ r j * a j * b j) atTop (𝓝 0) :=
    tendsto_mul_zero_of_tendsto_zero hra hb
  exact nonarchimedean_chebyshev_reverse_weighted_infinite_general_of_summable r a b
    (summable_of_tendsto_zero hr) (summable_of_tendsto_zero hra)
    (summable_of_tendsto_zero hrb) (summable_of_tendsto_zero hrab) ha hb

/-- **Normalized Reverse Weighted Infinite Series Non-Archimedean Chebyshev Inequality**.
When `HasSum r 1` and `a, b → 0`,
`‖∑' j, r j * a j * b j‖ ≤`
`max (‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖) (iSupWeightedDiffProdNorm r a b)`. -/
theorem nonarchimedean_chebyshev_reverse_weighted_infinite {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (r a b : ℕ → K)
    (hr1 : HasSum r 1) (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, r j * a j * b j‖ ≤
      max (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖) (iSupWeightedDiffProdNorm r a b) := by
  have hr : Tendsto r atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ hr1.summable.tendsto_cofinite_zero
  have h := nonarchimedean_chebyshev_reverse_weighted_infinite_general r a b hr ha hb
  simpa [hr1.tsum_eq] using h

/-- **Unscaled Finite Reverse Non-Archimedean Chebyshev Inequality**.
For `a b : Fin n → K`,
`‖(n : K)‖ * ‖∑ j, a j * b j‖ ≤ max (‖∑ j, a j‖ * ‖∑ k, b k‖) (maxDiffPairNorm n a b)`. -/
theorem nonarchimedean_chebyshev_reverse_finite_unscaled {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖(n : K)‖ * ‖∑ j : Fin n, a j * b j‖ ≤
      max (‖∑ j : Fin n, a j‖ * ‖∑ k : Fin n, b k‖) (maxDiffPairNorm n a b) := by
  have hk := korkin_identity n a b
  have hprod : (n : K) * (∑ j : Fin n, a j * b j) =
      (∑ j : Fin n, a j) * (∑ k : Fin n, b k) +
        ∑ p ∈ strictOrderPairs n, (a p.1 - a p.2) * (b p.1 - b p.2) :=
    sub_eq_iff_eq_add'.mp hk
  rw [← norm_mul, hprod]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_mul]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (maxDiffPairNorm_nonneg n a b) ?_
    intro p hp
    rw [norm_mul]
    exact norm_diff_mul_le_maxDiffPairNorm a b (mem_strictOrderPairs.mp hp)

/-- **Scaled Finite Reverse Non-Archimedean Chebyshev Inequality**.
When `(n : K) ≠ 0`,
`‖∑ j, a j * b j‖ ≤ (1 / ‖(n : K)‖) * max (‖∑ j, a j‖ * ‖∑ k, b k‖) (maxDiffPairNorm n a b)`. -/
theorem nonarchimedean_chebyshev_reverse_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (hn : (n : K) ≠ 0) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j * b j‖ ≤
      (1 / ‖(n : K)‖) *
        max (‖∑ j : Fin n, a j‖ * ‖∑ k : Fin n, b k‖) (maxDiffPairNorm n a b) := by
  have hn_norm : ‖(n : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hc_nonneg : 0 ≤ 1 / ‖(n : K)‖ := by positivity
  have hcancel : ‖∑ j : Fin n, a j * b j‖ =
      (1 / ‖(n : K)‖) * (‖(n : K)‖ * ‖∑ j : Fin n, a j * b j‖) := by
    field_simp [hn_norm]
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left
    (nonarchimedean_chebyshev_reverse_finite_unscaled n a b) hc_nonneg

/-- **Finite Reverse Non-Archimedean Chebyshev Arithmetic Mean Inequality**.
For `a b : Fin n → K` over a non-Archimedean normed field `K` with `(n : K) ≠ 0`,
`‖arithmeticMean n (fun j ↦ a j * b j)‖ ≤`
`max (‖arithmeticMean n a‖ * ‖arithmeticMean n b‖)`
`((1 / ‖(n : K)‖ ^ 2) * maxDiffPairNorm n a b)`. -/
theorem nonarchimedean_chebyshev_reverse_arithmeticMean_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (hn : (n : K) ≠ 0) (a b : Fin n → K) :
    ‖arithmeticMean n (fun j ↦ a j * b j)‖ ≤
      max (‖arithmeticMean n a‖ * ‖arithmeticMean n b‖)
        ((1 / ‖(n : K)‖ ^ 2) * maxDiffPairNorm n a b) := by
  have hn_norm : ‖(n : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hc_nonneg : 0 ≤ 1 / ‖(n : K)‖ ^ 2 := by positivity
  have hmul : ‖arithmeticMean n (fun j ↦ a j * b j)‖ =
      (1 / ‖(n : K)‖ ^ 2) * (‖(n : K)‖ * ‖∑ j : Fin n, a j * b j‖) := by
    simp only [norm_arithmeticMean]
    field_simp [hn_norm]
  rw [hmul]
  refine (mul_le_mul_of_nonneg_left
    (nonarchimedean_chebyshev_reverse_finite_unscaled n a b) hc_nonneg).trans ?_
  rw [mul_max_of_nonneg _ _ hc_nonneg]
  refine max_le_max ?_ le_rfl
  simp only [norm_arithmeticMean]
  have hcancel : (1 / ‖(n : K)‖ ^ 2) * (‖∑ j : Fin n, a j‖ * ‖∑ k : Fin n, b k‖) =
      (‖∑ j : Fin n, a j‖ / ‖(n : K)‖) * (‖∑ k : Fin n, b k‖ / ‖(n : K)‖) := by
    field_simp [hn_norm]
  exact hcancel.le

end ReverseChebyshev

section PadicCounterexamplesAndWitnesses

/-- **Counterexample to unnormalized infinite weighted Chebyshev inequality
(`README.md#formalization-notes`)**.
In `ℚ_[2]`, taking `r = (1/2, 0, 0, ...)` (`Summable r`, `∑' j, r j = 1/2 ≠ 1`) and
`a = b = (1, 0, 0, ...)` gives
`max ‖∑' j, r j * a j * b j‖ (iSupWeightedDiffPairNorm r a b) = 2 < 4`
`= ‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖`. -/
theorem counterexample_unnormalized_weighted_infinite :
    let r : ℕ → ℚ_[2] := fun j ↦ if j = 0 then (2 : ℚ_[2])⁻¹ else 0
    let a : ℕ → ℚ_[2] := fun j ↦ if j = 0 then (1 : ℚ_[2]) else 0
    let b : ℕ → ℚ_[2] := fun j ↦ if j = 0 then (1 : ℚ_[2]) else 0
    Summable r ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      max ‖∑' j : ℕ, r j * a j * b j‖ (iSupWeightedDiffPairNorm r a b) <
        ‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖ := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : Nonempty {p : ℕ × ℕ // p.1 < p.2} := ⟨⟨(0, 1), Nat.zero_lt_one⟩⟩
  have ha0 : Tendsto (fun j : ℕ ↦ if j = 0 then (1 : ℚ_[2]) else 0) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ (hasSum_ite_eq 0 (1 : ℚ_[2])).summable.tendsto_cofinite_zero
  refine ⟨(hasSum_ite_eq 0 ((2 : ℚ_[2])⁻¹)).summable, ha0, ha0, ?_⟩
  have hra : (fun j : ℕ ↦ (if j = 0 then (2 : ℚ_[2])⁻¹ else 0) *
      (if j = 0 then (1 : ℚ_[2]) else 0)) =
      fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2])⁻¹ else 0 := by
    ext j
    split_ifs <;> simp
  have hrab : (fun j : ℕ ↦ (if j = 0 then (2 : ℚ_[2])⁻¹ else 0) *
      (if j = 0 then (1 : ℚ_[2]) else 0) * (if j = 0 then (1 : ℚ_[2]) else 0)) =
      fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2])⁻¹ else 0 := by
    ext j
    split_ifs <;> simp
  have hsup : iSupWeightedDiffPairNorm
      (fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2])⁻¹ else 0)
      (fun j : ℕ ↦ if j = 0 then (1 : ℚ_[2]) else 0)
      (fun j : ℕ ↦ if j = 0 then (1 : ℚ_[2]) else 0) = 0 := by
    rw [iSupWeightedDiffPairNorm_def]
    have hzero : (fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
        ‖if p.1.1 = 0 then (2 : ℚ_[2])⁻¹ else 0‖ *
          ‖if p.1.2 = 0 then (2 : ℚ_[2])⁻¹ else 0‖ *
          ‖(if p.1.1 = 0 then (1 : ℚ_[2]) else 0) -
            (if p.1.2 = 0 then (1 : ℚ_[2]) else 0)‖ *
          ‖(if p.1.1 = 0 then (1 : ℚ_[2]) else 0) -
            (if p.1.2 = 0 then (1 : ℚ_[2]) else 0)‖) = fun _ ↦ 0 := by
      ext ⟨⟨j, k⟩, hjk⟩
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    rw [hzero, ciSup_const]
  have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
    norm_num
  rw [hra, hrab, hsup, tsum_ite_eq, norm_inv, h2]
  norm_num

/-- **Counterexample to unnormalized infinite reverse weighted Chebyshev inequality**
(`README.md#formalization-notes`). In `ℚ_[2]`, taking `r = (2, 0, 0, ...)` (`Summable r`,
`∑' j, r j = 2 ≠ 1`) and
`a = b = (1, 0, 0, ...)` gives
`max (‖∑' j, r j * a j‖ * ‖∑' k, r k * b k‖) (iSupWeightedDiffProdNorm r a b) = 1/4 < 1/2`
`= ‖∑' j, r j * a j * b j‖`. -/
theorem counterexample_unnormalized_reverse_weighted_infinite :
    let r : ℕ → ℚ_[2] := fun j ↦ if j = 0 then (2 : ℚ_[2]) else 0
    let a : ℕ → ℚ_[2] := fun j ↦ if j = 0 then (1 : ℚ_[2]) else 0
    let b : ℕ → ℚ_[2] := fun j ↦ if j = 0 then (1 : ℚ_[2]) else 0
    Tendsto r atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      max (‖∑' j : ℕ, r j * a j‖ * ‖∑' k : ℕ, r k * b k‖) (iSupWeightedDiffProdNorm r a b) <
        ‖∑' j : ℕ, r j * a j * b j‖ := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : Nonempty {p : ℕ × ℕ // p.1 < p.2} := ⟨⟨(0, 1), Nat.zero_lt_one⟩⟩
  have hr0 : Tendsto (fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2]) else 0) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ (hasSum_ite_eq 0 (2 : ℚ_[2])).summable.tendsto_cofinite_zero
  have ha0 : Tendsto (fun j : ℕ ↦ if j = 0 then (1 : ℚ_[2]) else 0) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ (hasSum_ite_eq 0 (1 : ℚ_[2])).summable.tendsto_cofinite_zero
  refine ⟨hr0, ha0, ha0, ?_⟩
  have hra : (fun j : ℕ ↦ (if j = 0 then (2 : ℚ_[2]) else 0) *
      (if j = 0 then (1 : ℚ_[2]) else 0)) =
      fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2]) else 0 := by
    ext j
    split_ifs <;> simp
  have hrab : (fun j : ℕ ↦ (if j = 0 then (2 : ℚ_[2]) else 0) *
      (if j = 0 then (1 : ℚ_[2]) else 0) * (if j = 0 then (1 : ℚ_[2]) else 0)) =
      fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2]) else 0 := by
    ext j
    split_ifs <;> simp
  have hsup : iSupWeightedDiffProdNorm
      (fun j : ℕ ↦ if j = 0 then (2 : ℚ_[2]) else 0)
      (fun j : ℕ ↦ if j = 0 then (1 : ℚ_[2]) else 0)
      (fun j : ℕ ↦ if j = 0 then (1 : ℚ_[2]) else 0) = 0 := by
    rw [iSupWeightedDiffProdNorm_def]
    have hzero : (fun p : {p : ℕ × ℕ // p.1 < p.2} ↦
        ‖(if p.1.1 = 0 then (2 : ℚ_[2]) else 0) *
          (if p.1.2 = 0 then (2 : ℚ_[2]) else 0) *
          ((if p.1.1 = 0 then (1 : ℚ_[2]) else 0) -
            (if p.1.2 = 0 then (1 : ℚ_[2]) else 0)) *
          ((if p.1.1 = 0 then (1 : ℚ_[2]) else 0) -
            (if p.1.2 = 0 then (1 : ℚ_[2]) else 0))‖) = fun _ ↦ 0 := by
      ext ⟨⟨j, k⟩, hjk⟩
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    rw [hzero, ciSup_const]
  have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
    norm_num
  rw [hra, hrab, hsup, tsum_ite_eq, h2]
  norm_num

/-- **Positive-characteristic witness showing `(n : K) ≠ 0` is a genuine restriction
(`README.md#formalization-notes`)**: over the characteristic-`2` non-Archimedean valued field
`ZMod 2` equipped with the trivial valuation (`n = 2`), `0 < n` while `(n : K) = 0`, so `1 / |n|`
and `arithmeticMean` are undefined for positive `n` in positive characteristic without dividing by
`0`. -/
theorem witness_positive_char_natCast_zero :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (n : ℕ),
      0 < n ∧ (n : K) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : AbsoluteValue (ZMod 2) ℝ := AbsoluteValue.trivial
  let K := WithAbs v
  have hnat_le : ∀ m : ℕ, ‖(m : K)‖ ≤ 1 := by
    intro m
    rw [WithAbs.norm_eq_apply_ofAbs]
    change v (m : ZMod 2) ≤ 1
    dsimp [v, AbsoluteValue.trivial]
    split_ifs <;> norm_num
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one hnat_le
  have h2zero : ((2 : ℕ) : K) = 0 := by
    change WithAbs.toAbs v ((2 : ℕ) : ZMod 2) = 0
    rw [WithAbs.toAbs_eq_zero]
    exact ZMod.natCast_self 2
  exact ⟨K, inferInstance, inferInstance, 2, by decide, h2zero⟩

/-- **Non-vacuity benchmark in `ℚ_[2]` (`n = 3`)**.
Exhibits non-degenerate `2`-adic triples `a, b : Fin 3 → ℚ_[2]` with `‖(3 : ℚ_[2])‖ ≠ 0`,
`0 < maxDiffPairNorm 3 a b`, and `0 < maxPairNormSq 3 a b`. -/
theorem nonvacuity_padic_witness :
    ∃ (a b : Fin 3 → ℚ_[2]),
      ‖(3 : ℚ_[2])‖ ≠ 0 ∧ 0 < maxDiffPairNorm 3 a b ∧ 0 < maxPairNormSq 3 a b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a : Fin 3 → ℚ_[2] := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0
  let b : Fin 3 → ℚ_[2] := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 2
  refine ⟨a, b, ?_, ?_, ?_⟩
  · have h3 : ‖(3 : ℚ_[2])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 3)
    rw [h3]
    exact one_ne_zero
  · have h01 : (0 : Fin 3) < 1 := by decide
    have hdiff : ‖a 0 - a 1‖ * ‖b 0 - b 1‖ ≤ maxDiffPairNorm 3 a b :=
      norm_diff_mul_le_maxDiffPairNorm a b h01
    have ha01 : a 0 - a 1 = -(1 : ℚ_[2]) := by
      dsimp only [a]
      norm_num
    have hb01 : b 0 - b 1 = -(1 : ℚ_[2]) := by
      dsimp only [b]
      norm_num
    rw [ha01, hb01, norm_neg, norm_one, mul_one] at hdiff
    exact zero_lt_one.trans_le hdiff
  · have h01 : (0 : Fin 3) < 1 := by decide
    have hdet : ‖a 0 * b 1 - a 1 * b 0‖ ^ 2 ≤ maxPairNormSq 3 a b :=
      norm_det_sq_le_maxPairNormSq a b h01
    have hd01 : a 0 * b 1 - a 1 * b 0 = (1 : ℚ_[2]) := by
      dsimp only [a, b]
      norm_num
    rw [hd01, norm_one, one_pow] at hdet
    exact zero_lt_one.trans_le hdet

end PadicCounterexamplesAndWitnesses

end Papers.arxiv_2608_05194
