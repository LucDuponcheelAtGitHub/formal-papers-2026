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

public import Papers.arxiv_2608_05194.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Non-Archimedean Cauchy-Schwarz Angle-Length Inequalities

This module formalizes the finite and infinite non-Archimedean Cauchy-Schwarz angle-length
inequalities and their reverse forms over non-Archimedean valued fields.

## Main declarations

- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_finite_left`: finite non-Archimedean
  Cauchy-Schwarz upper bound on `‖∑ j, a j * b j‖ ^ 2`.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_finite_right`: entrywise maximum bound
  on `max (‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖) (maxPairNormSq n a b)`.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_finite`: two-step finite
  non-Archimedean Cauchy-Schwarz angle-length inequality.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_reverse_finite`: finite reverse
  non-Archimedean Cauchy-Schwarz inequality bounding `‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖`.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_infinite_of_summable`,
  `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_reverse_infinite_of_summable`:
  completeness-free infinite series Cauchy-Schwarz inequalities for summable sequences.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_infinite`: infinite series version of
  the non-Archimedean Cauchy-Schwarz angle-length inequality for null sequences over a complete
  non-Archimedean valued field.
- `Papers.arxiv_2608_05194.nonarchimedean_cauchy_schwarz_reverse_infinite`: infinite series
  reverse non-Archimedean Cauchy-Schwarz inequality for null sequences over a complete
  non-Archimedean valued field.
- `Papers.arxiv_2608_05194.witness_incomplete_non_summable_null_product`:
  witness over `ℚ` with the `2`-adic norm showing that null sequences need not have a summable
  product when `[CompleteSpace K]` is omitted.

## Source correspondence

- `CHEBYSHEV.tex` (`arXiv:2608.05194v1`):
  - Section 2, Theorem 2.1 (lines 258-280):
    `nonarchimedean_cauchy_schwarz_finite`, `nonarchimedean_cauchy_schwarz_finite_left`,
    `nonarchimedean_cauchy_schwarz_finite_right`.
  - Section 2, Theorem 2.2 (lines 281-298): `nonarchimedean_cauchy_schwarz_reverse_finite`.
  - Section 2, Theorem 2.3 (lines 300-309): `nonarchimedean_cauchy_schwarz_infinite`.
  - Section 2, Theorem 2.4 (lines 310-319): `nonarchimedean_cauchy_schwarz_reverse_infinite`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter

open scoped Topology

namespace Papers.arxiv_2608_05194

section UltrametricHelpers

private lemma norm_sub_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.isNonarchimedean_norm x (-y)).trans_eq (by simp [norm_neg])

private lemma norm_finset_sum_le {ι K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.isNonarchimedean_norm (f a) (∑ i ∈ s, f i)).trans ?_
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sum_strictOrder_det_sq_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (n : ℕ) (a b : Fin n → K) :
    ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ ≤ maxPairNormSq n a b := by
  refine norm_finset_sum_le (strictOrderPairs n) _ (maxPairNormSq_nonneg n a b) fun p hp ↦ ?_
  rw [norm_pow]
  exact norm_det_sq_le_maxPairNormSq a b (mem_strictOrderPairs.mp hp)

end UltrametricHelpers

section FiniteCauchySchwarz

/-- First inequality of Theorem `NACS`: for `a, b : Fin n → K` over a non-Archimedean valued
field `K`,
`‖∑ j, a j * b j‖ ^ 2 ≤ max (‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖) (maxPairNormSq n a b)`. -/
theorem nonarchimedean_cauchy_schwarz_finite_left {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j * b j‖ ^ 2 ≤
      max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) := by
  have hlag : (∑ j : Fin n, a j * b j) ^ 2 =
      (∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) -
        ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 :=
    eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp (lagrange_identity n a b)).symm)
  calc ‖∑ j : Fin n, a j * b j‖ ^ 2
      = ‖(∑ j : Fin n, a j * b j) ^ 2‖ := (norm_pow _ 2).symm
    _ = ‖(∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) -
          ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [hlag]
    _ ≤ max ‖(∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2)‖
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ :=
        norm_sub_le_max _ _
    _ = max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖)
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [norm_mul]
    _ ≤ max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) :=
        max_le_max_left _ (norm_sum_strictOrder_det_sq_le n a b)

/-- Second inequality of Theorem `NACS`: the upper bound in the finite non-Archimedean
Cauchy-Schwarz inequality is bounded by `maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2`. -/
theorem nonarchimedean_cauchy_schwarz_finite_right {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) ≤
      maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2 := by
  refine max_le ?_ ?_
  · have ha : ‖∑ j : Fin n, a j ^ 2‖ ≤ maxEntryNorm n a ^ 2 := by
      refine norm_finset_sum_le Finset.univ _ (sq_nonneg _) fun j _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_maxEntryNorm n a j) 2
    have hb : ‖∑ k : Fin n, b k ^ 2‖ ≤ maxEntryNorm n b ^ 2 := by
      refine norm_finset_sum_le Finset.univ _ (sq_nonneg _) fun k _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_maxEntryNorm n b k) 2
    exact mul_le_mul ha hb (norm_nonneg _) (sq_nonneg _)
  · refine maxPairNormSq_le (by positivity) fun j k _ ↦ ?_
    have h1 : ‖a j * b k‖ ≤ maxEntryNorm n a * maxEntryNorm n b := by
      rw [norm_mul]
      exact mul_le_mul (norm_apply_le_maxEntryNorm n a j) (norm_apply_le_maxEntryNorm n b k)
        (norm_nonneg _) (maxEntryNorm_nonneg n a)
    have h2 : ‖a k * b j‖ ≤ maxEntryNorm n a * maxEntryNorm n b := by
      rw [norm_mul]
      exact mul_le_mul (norm_apply_le_maxEntryNorm n a k) (norm_apply_le_maxEntryNorm n b j)
        (norm_nonneg _) (maxEntryNorm_nonneg n a)
    have hdiff : ‖a j * b k - a k * b j‖ ≤ maxEntryNorm n a * maxEntryNorm n b :=
      (norm_sub_le_max _ _).trans (max_le h1 h2)
    calc ‖a j * b k - a k * b j‖ ^ 2
        ≤ (maxEntryNorm n a * maxEntryNorm n b) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      _ = maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2 := mul_pow _ _ 2

/-- **Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (finite form, Theorem `NACS`):
for `a, b : Fin n → K` over a non-Archimedean valued field `K`,
`‖∑ j, a j * b j‖ ^ 2 ≤ max (‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖) (maxPairNormSq n a b) ≤
  maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2`. -/
theorem nonarchimedean_cauchy_schwarz_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j * b j‖ ^ 2 ≤
        max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) ∧
      max (‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖) (maxPairNormSq n a b) ≤
        maxEntryNorm n a ^ 2 * maxEntryNorm n b ^ 2 :=
  ⟨nonarchimedean_cauchy_schwarz_finite_left n a b,
    nonarchimedean_cauchy_schwarz_finite_right n a b⟩

/-- **Reverse Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (finite form):
for `a, b : Fin n → K` over a non-Archimedean valued field `K`,
`‖∑ j, a j ^ 2‖ * ‖∑ k, b k ^ 2‖ ≤ max (‖∑ j, a j * b j‖ ^ 2) (maxPairNormSq n a b)`. -/
theorem nonarchimedean_cauchy_schwarz_reverse_finite {K : Type*} [NormedField K]
    [IsUltrametricDist K] (n : ℕ) (a b : Fin n → K) :
    ‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖ ≤
      max (‖∑ j : Fin n, a j * b j‖ ^ 2) (maxPairNormSq n a b) := by
  have hlag : (∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2) =
      (∑ j : Fin n, a j * b j) ^ 2 +
        ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 :=
    (sub_eq_iff_eq_add.mp (lagrange_identity n a b)).trans (add_comm _ _)
  calc ‖∑ j : Fin n, a j ^ 2‖ * ‖∑ k : Fin n, b k ^ 2‖
      = ‖(∑ j : Fin n, a j ^ 2) * (∑ k : Fin n, b k ^ 2)‖ := (norm_mul _ _).symm
    _ = ‖(∑ j : Fin n, a j * b j) ^ 2 +
          ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [hlag]
    _ ≤ max ‖(∑ j : Fin n, a j * b j) ^ 2‖
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ :=
        IsUltrametricDist.isNonarchimedean_norm _ _
    _ = max (‖∑ j : Fin n, a j * b j‖ ^ 2)
          ‖∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2‖ := by
        rw [norm_pow]
    _ ≤ max (‖∑ j : Fin n, a j * b j‖ ^ 2) (maxPairNormSq n a b) :=
        max_le_max_left _ (norm_sum_strictOrder_det_sq_le n a b)

end FiniteCauchySchwarz

section InfiniteCauchySchwarz

private lemma summable_of_tendsto_atTop_zero {K : Type*} [NormedAddCommGroup K]
    [IsUltrametricDist K] [CompleteSpace K] {f : ℕ → K} (hf : Tendsto f atTop (𝓝 0)) :
    Summable f := by
  rw [← Nat.cofinite_eq_atTop] at hf
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf

private lemma tendsto_zero_of_summable_sq {K : Type*} [NormedField K] {f : ℕ → K}
    (hf : Summable (fun j : ℕ ↦ f j ^ 2)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun j : ℕ ↦ ‖f j‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_pow] using tendsto_zero_iff_norm_tendsto_zero.mp hf.tendsto_atTop_zero
  have hsqrt : Tendsto (fun j : ℕ ↦ Real.sqrt (‖f j‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private lemma tendsto_fin_sum_norm_sq {K : Type*} [NormedAddCommGroup K] {f : ℕ → K}
    (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ‖∑ j : Fin N, f j‖ ^ 2) atTop (𝓝 (‖∑' j : ℕ, f j‖ ^ 2)) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ j : Fin N, f j) atTop (𝓝 (∑' j : ℕ, f j)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hf.hasSum.tendsto_sum_nat
  exact (h1.norm).pow 2

private lemma tendsto_fin_sum_norm_mul {K : Type*} [NormedAddCommGroup K] {f g : ℕ → K}
    (hf : Summable f) (hg : Summable g) :
    Tendsto (fun N : ℕ ↦ ‖∑ j : Fin N, f j‖ * ‖∑ k : Fin N, g k‖) atTop
      (𝓝 (‖∑' j : ℕ, f j‖ * ‖∑' k : ℕ, g k‖)) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∑ j : Fin N, f j) atTop (𝓝 (∑' j : ℕ, f j)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hf.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ ↦ ∑ k : Fin N, g k) atTop (𝓝 (∑' k : ℕ, g k)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hg.hasSum.tendsto_sum_nat
  exact h1.norm.mul h2.norm

/-- **Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (completeness-free infinite series
form): for sequences `a, b : ℕ → K` in an arbitrary non-Archimedean valued field `K` such that
`a * b`, `a ^ 2`, and `b ^ 2` are summable,
`‖∑' j, a j * b j‖ ^ 2 ≤ max (‖∑' j, a j ^ 2‖ * ‖∑' k, b k ^ 2‖) (iSupPairNormSq a b)`. -/
theorem nonarchimedean_cauchy_schwarz_infinite_of_summable {K : Type*} [NormedField K]
    [IsUltrametricDist K] (a b : ℕ → K)
    (hab_sum : Summable (fun j : ℕ ↦ a j * b j))
    (ha2_sum : Summable (fun j : ℕ ↦ a j ^ 2))
    (hb2_sum : Summable (fun k : ℕ ↦ b k ^ 2)) :
    ‖∑' j : ℕ, a j * b j‖ ^ 2 ≤
      max (‖∑' j : ℕ, a j ^ 2‖ * ‖∑' k : ℕ, b k ^ 2‖) (iSupPairNormSq a b) := by
  have ha : Tendsto a atTop (𝓝 0) := tendsto_zero_of_summable_sq ha2_sum
  have hb : Tendsto b atTop (𝓝 0) := tendsto_zero_of_summable_sq hb2_sum
  have hbdd := bddAbove_pairNormSq_of_tendsto_zero ha hb
  refine le_of_tendsto_of_tendsto (tendsto_fin_sum_norm_sq hab_sum)
    ((tendsto_fin_sum_norm_mul ha2_sum hb2_sum).max tendsto_const_nhds)
    (Eventually.of_forall fun N ↦ ?_)
  exact (nonarchimedean_cauchy_schwarz_finite_left N (fun j : Fin N ↦ a j)
    (fun j : Fin N ↦ b j)).trans
    (max_le_max_left _ (maxPairNormSq_le_iSupPairNormSq hbdd N))

/-- **Reverse Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (completeness-free infinite
series form): for sequences `a, b : ℕ → K` in an arbitrary non-Archimedean valued field `K` such
that `a * b`, `a ^ 2`, and `b ^ 2` are summable,
`‖∑' j, a j ^ 2‖ * ‖∑' k, b k ^ 2‖ ≤ max (‖∑' j, a j * b j‖ ^ 2) (iSupPairNormSq a b)`. -/
theorem nonarchimedean_cauchy_schwarz_reverse_infinite_of_summable {K : Type*} [NormedField K]
    [IsUltrametricDist K] (a b : ℕ → K)
    (hab_sum : Summable (fun j : ℕ ↦ a j * b j))
    (ha2_sum : Summable (fun j : ℕ ↦ a j ^ 2))
    (hb2_sum : Summable (fun k : ℕ ↦ b k ^ 2)) :
    ‖∑' j : ℕ, a j ^ 2‖ * ‖∑' k : ℕ, b k ^ 2‖ ≤
      max (‖∑' j : ℕ, a j * b j‖ ^ 2) (iSupPairNormSq a b) := by
  have ha : Tendsto a atTop (𝓝 0) := tendsto_zero_of_summable_sq ha2_sum
  have hb : Tendsto b atTop (𝓝 0) := tendsto_zero_of_summable_sq hb2_sum
  have hbdd := bddAbove_pairNormSq_of_tendsto_zero ha hb
  refine le_of_tendsto_of_tendsto (tendsto_fin_sum_norm_mul ha2_sum hb2_sum)
    ((tendsto_fin_sum_norm_sq hab_sum).max tendsto_const_nhds)
    (Eventually.of_forall fun N ↦ ?_)
  exact (nonarchimedean_cauchy_schwarz_reverse_finite N (fun j : Fin N ↦ a j)
    (fun j : Fin N ↦ b j)).trans
    (max_le_max_left _ (maxPairNormSq_le_iSupPairNormSq hbdd N))

/-- **Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (infinite series form):
for null sequences `a, b : ℕ → K` in a complete non-Archimedean valued field `K`,
`‖∑' j, a j * b j‖ ^ 2 ≤ max (‖∑' j, a j ^ 2‖ * ‖∑' k, b k ^ 2‖) (iSupPairNormSq a b)`. -/
theorem nonarchimedean_cauchy_schwarz_infinite {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a b : ℕ → K)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, a j * b j‖ ^ 2 ≤
      max (‖∑' j : ℕ, a j ^ 2‖ * ‖∑' k : ℕ, b k ^ 2‖) (iSupPairNormSq a b) := by
  have hab_lim : Tendsto (fun j : ℕ ↦ a j * b j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.mul hb
  have ha2_lim : Tendsto (fun j : ℕ ↦ a j ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ha.pow 2
  have hb2_lim : Tendsto (fun k : ℕ ↦ b k ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hb.pow 2
  exact nonarchimedean_cauchy_schwarz_infinite_of_summable a b
    (summable_of_tendsto_atTop_zero hab_lim)
    (summable_of_tendsto_atTop_zero ha2_lim)
    (summable_of_tendsto_atTop_zero hb2_lim)

/-- **Reverse Non-Archimedean Cauchy-Schwarz Angle-Length Inequality** (infinite series form):
for null sequences `a, b : ℕ → K` in a complete non-Archimedean valued field `K`,
`‖∑' j, a j ^ 2‖ * ‖∑' k, b k ^ 2‖ ≤ max (‖∑' j, a j * b j‖ ^ 2) (iSupPairNormSq a b)`. -/
theorem nonarchimedean_cauchy_schwarz_reverse_infinite {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a b : ℕ → K)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ‖∑' j : ℕ, a j ^ 2‖ * ‖∑' k : ℕ, b k ^ 2‖ ≤
      max (‖∑' j : ℕ, a j * b j‖ ^ 2) (iSupPairNormSq a b) := by
  have hab_lim : Tendsto (fun j : ℕ ↦ a j * b j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.mul hb
  have ha2_lim : Tendsto (fun j : ℕ ↦ a j ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ha.pow 2
  have hb2_lim : Tendsto (fun k : ℕ ↦ b k ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hb.pow 2
  exact nonarchimedean_cauchy_schwarz_reverse_infinite_of_summable a b
    (summable_of_tendsto_atTop_zero hab_lim)
    (summable_of_tendsto_atTop_zero ha2_lim)
    (summable_of_tendsto_atTop_zero hb2_lim)

end InfiniteCauchySchwarz

section IncompleteCounterexample

private noncomputable def padicTwoAbs : AbsoluteValue ℚ ℝ where
  toFun q := (padicNorm 2 q : ℝ)
  nonneg' q := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact_mod_cast padicNorm.nonneg q
  eq_zero' q := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact_mod_cast IsAbsoluteValue.abv_eq_zero (abv := padicNorm 2)
  add_le' q r := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact_mod_cast padicNorm.triangle_ineq q r
  map_mul' q r := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact_mod_cast padicNorm.mul q r

private lemma norm_natCast_padicTwo_le_one (n : ℕ) :
    ‖(n : WithAbs padicTwoAbs)‖ ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [WithAbs.norm_eq_apply_ofAbs]
  change (padicNorm 2 ((n : ℤ) : ℚ) : ℝ) ≤ 1
  exact_mod_cast padicNorm.of_int (p := 2) (n : ℤ)

private lemma norm_two_padicTwo :
    ‖(2 : WithAbs padicTwoAbs)‖ = (2 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [WithAbs.norm_eq_apply_ofAbs]
  change (padicNorm 2 ((2 : ℕ) : ℚ) : ℝ) = (2 : ℝ)⁻¹
  rw [padicNorm.padicNorm_p_of_prime]
  norm_num

private lemma norm_finset_sum_le_padicTwo {ι : Type*} (s : Finset ι)
    (f : ι → WithAbs padicTwoAbs) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  let : IsUltrametricDist (WithAbs padicTwoAbs) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one norm_natCast_padicTwo_le_one
  exact norm_finset_sum_le s f hC hf

private lemma hasSum_four_pow_padicTwo :
    HasSum (fun j : ℕ ↦ (4 : WithAbs padicTwoAbs) ^ j) (-(3 : WithAbs padicTwoAbs)⁻¹) := by
  have h4norm : ‖(4 : WithAbs padicTwoAbs)‖ = (4 : ℝ)⁻¹ := by
    rw [show (4 : WithAbs padicTwoAbs) = (2 : WithAbs padicTwoAbs) ^ 2 by norm_num, norm_pow,
      norm_two_padicTwo]
    norm_num
  have h3norm : ‖(-3 : WithAbs padicTwoAbs)‖ = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [WithAbs.norm_eq_apply_ofAbs]
    change (padicNorm 2 ((-3 : ℤ) : ℚ) : ℝ) = 1
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, Int.cast_neg, padicNorm.neg, Int.cast_natCast,
      padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by decide)]
    norm_num
  have h3ne0 : (3 : WithAbs padicTwoAbs) ≠ 0 := by
    intro h
    have hnorm0 : ‖(3 : WithAbs padicTwoAbs)‖ = 0 := by rw [h, norm_zero]
    rw [← norm_neg (3 : WithAbs padicTwoAbs), h3norm] at hnorm0
    norm_num at hnorm0
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have hpow : Tendsto (fun N : ℕ ↦ ((4 : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgeo : (∑ j ∈ Finset.range n, (4 : WithAbs padicTwoAbs) ^ j) -
        (-(3 : WithAbs padicTwoAbs)⁻¹) =
        (4 : WithAbs padicTwoAbs) ^ n * (3 : WithAbs padicTwoAbs)⁻¹ := by
      have h3ne : (1 - (4 : WithAbs padicTwoAbs)) ≠ 0 := by
        rw [show (1 - (4 : WithAbs padicTwoAbs)) = -(3 : WithAbs padicTwoAbs) by norm_num]
        exact neg_ne_zero.mpr h3ne0
      apply mul_left_cancel₀ h3ne
      calc (1 - (4 : WithAbs padicTwoAbs)) *
            ((∑ j ∈ Finset.range n, (4 : WithAbs padicTwoAbs) ^ j) -
              (-(3 : WithAbs padicTwoAbs)⁻¹))
          = (∑ j ∈ Finset.range n, (4 : WithAbs padicTwoAbs) ^ j) *
              (1 - (4 : WithAbs padicTwoAbs)) -
            (1 - (4 : WithAbs padicTwoAbs)) * (-(3 : WithAbs padicTwoAbs)⁻¹) := by ring
        _ = (1 - (4 : WithAbs padicTwoAbs) ^ n) - 1 := by
            rw [geom_sum_mul_neg]
            have : (1 - (4 : WithAbs padicTwoAbs)) * (-(3 : WithAbs padicTwoAbs)⁻¹) = 1 := by
              rw [show (1 - (4 : WithAbs padicTwoAbs)) = -(3 : WithAbs padicTwoAbs) by norm_num,
                neg_mul_neg, mul_inv_cancel₀ h3ne0]
            rw [this]
        _ = (1 - (4 : WithAbs padicTwoAbs)) *
              ((4 : WithAbs padicTwoAbs) ^ n * (3 : WithAbs padicTwoAbs)⁻¹) := by
            rw [show (1 - (4 : WithAbs padicTwoAbs)) = -(3 : WithAbs padicTwoAbs) by norm_num]
            calc (1 - (4 : WithAbs padicTwoAbs) ^ n) - 1
                = -(4 : WithAbs padicTwoAbs) ^ n := by ring
              _ = -(3 : WithAbs padicTwoAbs) * ((4 : WithAbs padicTwoAbs) ^ n *
                    (3 : WithAbs padicTwoAbs)⁻¹) := by
                  calc -(4 : WithAbs padicTwoAbs) ^ n
                      = -(((3 : WithAbs padicTwoAbs) * (3 : WithAbs padicTwoAbs)⁻¹) *
                          (4 : WithAbs padicTwoAbs) ^ n) := by
                        rw [mul_inv_cancel₀ h3ne0, one_mul]
                    _ = -(3 : WithAbs padicTwoAbs) * ((4 : WithAbs padicTwoAbs) ^ n *
                          (3 : WithAbs padicTwoAbs)⁻¹) := by ring
    rw [dist_eq_norm, hgeo, norm_mul, norm_pow, h4norm, norm_inv,
      ← norm_neg (3 : WithAbs padicTwoAbs), h3norm, inv_one, mul_one]
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
    exact hNn
  · simp_rw [norm_pow, h4norm]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)

/-- **Witness showing `[CompleteSpace K]` cannot be omitted when only nullness is assumed
(`README.md#formalization-notes`)**: over the incomplete `2`-adic rational field `ℚ`
(`WithAbs padicTwoAbs`), there exist null sequences `a, b : ℕ → K` for which `a ^ 2` and
`b ^ 2` are summable while `a * b` is not summable, so `∑' j, a j * b j` fails to converge
without `[CompleteSpace K]` (without evaluating `∑'` on a divergent series). -/
theorem witness_incomplete_non_summable_null_product :
    ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (a b : ℕ → K),
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
        Summable (fun j : ℕ ↦ a j ^ 2) ∧ Summable (fun k : ℕ ↦ b k ^ 2) ∧
        ¬ Summable (fun j : ℕ ↦ a j * b j) := by
  classical
  let K := WithAbs padicTwoAbs
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one norm_natCast_padicTwo_le_one
  let sgn : ℕ → K := fun j ↦ if ∃ k : ℕ, j = 2 ^ k then -1 else 1
  let a : ℕ → K := fun j ↦ sgn j * (2 : K) ^ j
  let b : ℕ → K := fun j ↦ (2 : K) ^ j
  have hsgn_norm : ∀ j : ℕ, ‖sgn j‖ = 1 := fun j ↦ by
    dsimp [sgn]
    split_ifs <;> simp
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun j : ℕ ↦ ‖a j‖) = fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j := by
      ext j
      rw [norm_mul, hsgn_norm j, one_mul, norm_pow, norm_two_padicTwo]
    rw [this]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun j : ℕ ↦ ‖b j‖) = fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j := by
      ext j
      rw [norm_pow, norm_two_padicTwo]
    rw [this]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have ha2 : (fun j : ℕ ↦ a j ^ 2) = fun j : ℕ ↦ (4 : K) ^ j := by
    ext j
    have hsgn2 : sgn j ^ 2 = 1 := by
      dsimp [sgn]
      split_ifs <;> norm_num
    calc a j ^ 2 = sgn j ^ 2 * ((2 : K) ^ j) ^ 2 := by
          dsimp [a]
          ring
      _ = ((2 : K) ^ 2) ^ j := by
          rw [hsgn2, one_mul, ← pow_mul, mul_comm j 2, pow_mul]
      _ = (4 : K) ^ j := by
          rw [show (2 : K) ^ 2 = (4 : K) by norm_num]
  have hb2 : (fun k : ℕ ↦ b k ^ 2) = fun k : ℕ ↦ (4 : K) ^ k := by
    ext k
    dsimp [b]
    rw [← pow_mul, mul_comm k 2, pow_mul, show (2 : K) ^ 2 = (4 : K) by norm_num]
  have hsum4 : HasSum (fun j : ℕ ↦ (4 : K) ^ j) (-(3 : K)⁻¹) := hasSum_four_pow_padicTwo
  have ha2_sum : Summable (fun j : ℕ ↦ a j ^ 2) := by
    rw [ha2]
    exact hsum4.summable
  have hb2_sum : Summable (fun k : ℕ ↦ b k ^ 2) := by
    rw [hb2]
    exact hsum4.summable
  refine ⟨K, inferInstance, inferInstance, a, b, ha_lim, hb_lim, ha2_sum, hb2_sum, ?_⟩
  have hnot_sum : ¬ Summable (fun j : ℕ ↦ a j * b j) := by
    rintro ⟨q, hq⟩
    have h2ne0 : (2 : K) ≠ 0 := by
      intro h
      have h0 : ‖(2 : K)‖ = 0 := by rw [h, norm_zero]
      rw [norm_two_padicTwo] at h0
      norm_num at h0
    have hdiff : HasSum (fun j : ℕ ↦ if ∃ k : ℕ, j = 2 ^ k then (4 : K) ^ j else 0)
        ((-(3 : K)⁻¹ - q) / 2) := by
      have hsub := hsum4.sub hq
      have hdiv := hsub.div_const (2 : K)
      convert hdiv using 1
      ext j
      dsimp [a, b, sgn]
      have h2j : (2 : K) ^ j * (2 : K) ^ j = (4 : K) ^ j := by
        rw [← mul_pow, show (2 : K) * 2 = 4 by norm_num]
      split_ifs
      · rw [neg_one_mul]
        calc (4 : K) ^ j = (2 * (4 : K) ^ j) / 2 := (mul_div_cancel_left₀ _ h2ne0).symm
          _ = ((4 : K) ^ j - -(2 : K) ^ j * (2 : K) ^ j) / 2 := by
              rw [neg_mul, h2j]
              ring
      · rw [one_mul, h2j, sub_self, zero_div]
    set r : ℚ := ((-(3 : K)⁻¹ - q) / 2).ofAbs
    have hr_cast : WithAbs.toAbs padicTwoAbs r = (-(3 : K)⁻¹ - q) / 2 := rfl
    rw [← hr_cast] at hdiff
    let S : ℕ → ℕ := fun N ↦ ∑ k ∈ Finset.range (N + 1), 2 ^ (2 ^ (k + 1))
    have hS_bound : ∀ N : ℕ, S N < 2 ^ (2 ^ (N + 1) + 1) := by
      intro N
      induction N with
      | zero => simp [S]
      | succ N ih =>
        dsimp [S] at ih ⊢
        rw [Finset.sum_range_succ]
        change (∑ k ∈ Finset.range (N + 1), 2 ^ 2 ^ (k + 1)) + 2 ^ 2 ^ (N + 1 + 1) <
          2 ^ (2 ^ (N + 1 + 1) + 1)
        have hlt : 2 ^ (N + 1) + 1 ≤ 2 ^ (N + 1 + 1) := by
          have : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
          calc 2 ^ (N + 1) + 1 ≤ 2 ^ (N + 1) + 2 ^ (N + 1) := Nat.add_le_add_left this _
            _ = 2 ^ (N + 1 + 1) := by ring
        have hpow_le : 2 ^ (2 ^ (N + 1) + 1) ≤ 2 ^ (2 ^ (N + 1 + 1)) :=
          Nat.pow_le_pow_right (by decide) hlt
        calc (∑ k ∈ Finset.range (N + 1), 2 ^ 2 ^ (k + 1)) + 2 ^ 2 ^ (N + 1 + 1)
            < 2 ^ (2 ^ (N + 1) + 1) + 2 ^ 2 ^ (N + 1 + 1) := Nat.add_lt_add_right ih _
          _ ≤ 2 ^ (2 ^ (N + 1 + 1)) + 2 ^ 2 ^ (N + 1 + 1) := Nat.add_le_add_right hpow_le _
          _ = 2 ^ (2 ^ (N + 1 + 1) + 1) := by ring
    have htail : ∀ N : ℕ, ‖WithAbs.toAbs padicTwoAbs r - (S N : K)‖ ≤
        ((2 : ℝ)⁻¹) ^ (2 ^ (N + 2)) := by
      intro N
      let g : ℕ → K := fun j ↦ if ∃ k : ℕ, j = 2 ^ k then (4 : K) ^ j else 0
      have hfin : (∑ j ∈ Finset.range (2 ^ N + 1), g j) = (S N : K) := by
        calc (∑ j ∈ Finset.range (2 ^ N + 1), g j)
            = ∑ j ∈ (Finset.range (N + 1)).image (fun k ↦ 2 ^ k), (4 : K) ^ j := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun j hj ↦ ?_
              · ext j
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
                constructor
                · rintro ⟨hj_lt, k, rfl⟩
                  refine ⟨k, ?_, rfl⟩
                  by_contra hk
                  have hge : N + 1 ≤ k := by omega
                  have hpow : 2 ^ (N + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
                  have h2 : 2 ^ N + 1 ≤ 2 ^ (N + 1) := by
                    have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
                    calc 2 ^ N + 1 ≤ 2 ^ N + 2 ^ N := Nat.add_le_add_left this _
                      _ = 2 ^ (N + 1) := by ring
                  omega
                · rintro ⟨k, hk, rfl⟩
                  have hpow : 2 ^ k ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
                  exact ⟨by omega, k, rfl⟩
              · rfl
          _ = ∑ k ∈ Finset.range (N + 1), (4 : K) ^ (2 ^ k) := by
              rw [Finset.sum_image]
              intro x _ y _ hxy
              exact Nat.pow_right_injective (by decide) hxy
          _ = (S N : K) := by
              dsimp [S]
              push_cast
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have : (4 : K) ^ (2 ^ k) = ((2 : K) ^ 2) ^ (2 ^ k) := by norm_num
              rw [this, ← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]
      let g_tail : ℕ → K := fun j ↦ if j ∈ Finset.range (2 ^ N + 1) then 0 else g j
      have hhas_fin : HasSum (fun j : ℕ ↦ if j ∈ Finset.range (2 ^ N + 1) then g j else 0)
          (S N : K) := by
        rw [← hfin]
        have hsum_s : HasSum (fun j : ℕ ↦ ∑ i ∈ Finset.range (2 ^ N + 1),
            if j = i then g i else 0) (∑ i ∈ Finset.range (2 ^ N + 1), g i) :=
          hasSum_sum fun i _ ↦ hasSum_ite_eq i (g i)
        convert hsum_s using 1
        ext j
        simp_rw [eq_comm (a := j)]
        rw [Finset.sum_ite_eq']
      have hhas_tail : HasSum g_tail (WithAbs.toAbs padicTwoAbs r - (S N : K)) := by
        have hsub := hdiff.sub hhas_fin
        convert hsub using 1
        ext j
        dsimp [g, g_tail]
        split_ifs <;> simp
      have hterm_le : ∀ j : ℕ, ‖g_tail j‖ ≤ ((2 : ℝ)⁻¹) ^ (2 ^ (N + 2)) := by
        intro j
        dsimp [g_tail, g]
        split_ifs with hj hpow
        · simp
        · obtain ⟨k, rfl⟩ := hpow
          have hk_ge : N + 1 ≤ k := by
            by_contra hk
            rw [Finset.mem_range] at hj
            have hpow_le : 2 ^ k ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hj_ge : 2 ^ (N + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
          have h4 : ‖(4 : K) ^ (2 ^ k)‖ = ((2 : ℝ)⁻¹) ^ (2 * 2 ^ k) := by
            rw [norm_pow, show (4 : K) = (2 : K) ^ 2 by norm_num, norm_pow, norm_two_padicTwo,
              ← pow_mul]
          rw [h4]
          refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
          calc 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by ring
            _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hj_ge
        · simp
      have hlim : Tendsto (fun s : Finset ℕ ↦ ‖∑ j ∈ s, g_tail j‖) atTop
          (𝓝 ‖WithAbs.toAbs padicTwoAbs r - (S N : K)‖) :=
        hhas_tail.norm
      exact le_of_tendsto hlim (Eventually.of_forall fun s ↦
        norm_finset_sum_le_padicTwo s g_tail (by positivity) fun j _ ↦ hterm_le j)
    let p : ℤ := r.num
    let d : ℕ := r.den
    have hd_pos : 0 < d := r.pos
    have hr_eq : (d : ℚ) * r = (p : ℚ) := by
      rw [← Rat.mul_den_eq_num]
      ring
    have hm_zero_of_large : ∀ N : ℕ, p.natAbs + 2 * d < 2 ^ (2 ^ (N + 1)) →
        (p - (d : ℤ) * (S N : ℤ)).natAbs = 0 := by
      intro N hN_large
      let m : ℤ := p - (d : ℤ) * (S N : ℤ)
      have hm_cast : (m : K) = (d : K) * (WithAbs.toAbs padicTwoAbs r - (S N : K)) := by
        have h1 : (m : K) = WithAbs.toAbs padicTwoAbs (m : ℚ) := rfl
        have h2 : (d : K) = WithAbs.toAbs padicTwoAbs (d : ℚ) := rfl
        have h3 : (S N : K) = WithAbs.toAbs padicTwoAbs (S N : ℚ) := rfl
        rw [h1, h2, h3, ← WithAbs.toAbs_sub, ← WithAbs.toAbs_mul]
        congr 1
        dsimp [m]
        push_cast
        linarith [hr_eq]
      have hm_norm_le : ‖(m : K)‖ ≤ ((2 : ℝ)⁻¹) ^ (2 ^ (N + 2)) := by
        rw [hm_cast, norm_mul]
        calc ‖(d : K)‖ * ‖WithAbs.toAbs padicTwoAbs r - (S N : K)‖
            ≤ 1 * ((2 : ℝ)⁻¹) ^ (2 ^ (N + 2)) :=
              mul_le_mul (norm_natCast_padicTwo_le_one d) (htail N) (norm_nonneg _) zero_le_one
          _ = ((2 : ℝ)⁻¹) ^ (2 ^ (N + 2)) := one_mul _
      by_contra hm_ne
      have hm_pos : 0 < m.natAbs := Nat.pos_of_ne_zero hm_ne
      have hm_q_ne : (m : ℚ) ≠ 0 := by
        intro hq0
        exact hm_ne (Int.natAbs_eq_zero.mpr (Int.cast_eq_zero.mp hq0))
      have hpadic : ‖(m : K)‖ = ((2 : ℝ) ^ (multiplicity 2 m.natAbs))⁻¹ := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [WithAbs.norm_eq_apply_ofAbs]
        change (padicNorm 2 (m : ℚ) : ℝ) = _
        have hval : padicValRat 2 (m : ℚ) = (multiplicity 2 m.natAbs : ℤ) := by
          rw [padicValRat.of_int]
          rfl
        rw [padicNorm.eq_zpow_of_ne_zero hm_q_ne, hval, zpow_neg, zpow_natCast]
        push_cast
        rfl
      have hdvd : 2 ^ multiplicity 2 m.natAbs ∣ m.natAbs := pow_multiplicity_dvd 2 m.natAbs
      have hle_abs : 2 ^ multiplicity 2 m.natAbs ≤ m.natAbs := Nat.le_of_dvd hm_pos hdvd
      have hinv_le : ((m.natAbs : ℝ)⁻¹) ≤ ‖(m : K)‖ := by
        rw [hpadic]
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ multiplicity 2 m.natAbs := by positivity
        exact inv_anti₀ hpos1 (by exact_mod_cast hle_abs)
      have hpow_le_abs : 2 ^ (2 ^ (N + 2)) ≤ m.natAbs := by
        have hinv2 : ((m.natAbs : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (2 ^ (N + 2)))⁻¹ := by
          simpa [inv_pow] using hinv_le.trans hm_norm_le
        have hreal : ((2 : ℝ) ^ (2 ^ (N + 2))) ≤ (m.natAbs : ℝ) := by
          rw [inv_le_inv₀ (by positivity) (by positivity)] at hinv2
          exact hinv2
        exact_mod_cast hreal
      have hm_le : m.natAbs ≤ p.natAbs + d * S N := by
        have h1 : m.natAbs ≤ p.natAbs + ((d : ℤ) * (S N : ℤ)).natAbs := by
          dsimp [m]
          omega
        simpa [Int.natAbs_mul] using h1
      have h2_sq : 2 ^ (2 ^ (N + 2)) = (2 ^ (2 ^ (N + 1))) ^ 2 := by
        rw [← pow_mul, show 2 ^ (N + 1) * 2 = 2 ^ (N + 2) by ring]
      have hbound : p.natAbs + d * S N < (2 ^ (2 ^ (N + 1))) ^ 2 := by
        have hpos_pow : 1 ≤ 2 ^ (2 ^ (N + 1)) := Nat.one_le_two_pow
        have hS := hS_bound N
        calc p.natAbs + d * S N
            < p.natAbs + d * 2 ^ (2 ^ (N + 1) + 1) :=
              Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hS hd_pos) p.natAbs
          _ = p.natAbs + 2 * d * 2 ^ (2 ^ (N + 1)) := by ring
          _ ≤ (p.natAbs + 2 * d) * 2 ^ (2 ^ (N + 1)) := by
              have : p.natAbs ≤ p.natAbs * 2 ^ (2 ^ (N + 1)) :=
                Nat.le_mul_of_pos_right p.natAbs hpos_pow
              nlinarith
          _ < 2 ^ (2 ^ (N + 1)) * 2 ^ (2 ^ (N + 1)) :=
              Nat.mul_lt_mul_of_pos_right hN_large hpos_pow
          _ = (2 ^ (2 ^ (N + 1))) ^ 2 := by ring
      omega
    let N0 : ℕ := p.natAbs + 2 * d
    have hN0_large : p.natAbs + 2 * d < 2 ^ (2 ^ (N0 + 1)) := by
      have h1 : N0 < 2 ^ N0 := Nat.lt_two_pow_self
      have h2 : N0 < 2 ^ (N0 + 1) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      exact lt_trans h2 Nat.lt_two_pow_self
    have hN1_large : p.natAbs + 2 * d < 2 ^ (2 ^ (N0 + 1 + 1)) :=
      lt_of_lt_of_le hN0_large
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hm0 : p - (d : ℤ) * (S N0 : ℤ) = 0 :=
      Int.natAbs_eq_zero.mp (hm_zero_of_large N0 hN0_large)
    have hm1 : p - (d : ℤ) * (S (N0 + 1) : ℤ) = 0 :=
      Int.natAbs_eq_zero.mp (hm_zero_of_large (N0 + 1) hN1_large)
    have hS_lt : S N0 < S (N0 + 1) := by
      change S N0 < ∑ k ∈ Finset.range (N0 + 1 + 1), 2 ^ (2 ^ (k + 1))
      rw [Finset.sum_range_succ]
      exact Nat.lt_add_of_pos_right (by positivity)
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    nlinarith
  exact hnot_sum

end IncompleteCounterexample

end Papers.arxiv_2608_05194
