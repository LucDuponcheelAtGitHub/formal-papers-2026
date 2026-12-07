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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2608_05194.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.Basic

/-!
# Classical Archimedean Cauchy-Schwarz, Chebyshev, and Buzano Inequalities

This module formalizes the classical real Cauchy-Schwarz, Chebyshev arithmetic mean, weighted
Chebyshev, antitone-monotone Chebyshev, and Buzano angle-length inequalities from Sections 1 and 3
of K. Mahesh Krishna's paper.

## Main declarations

- `Papers.arxiv_2608_05194.cauchy_schwarz_finite`: finite real Cauchy-Schwarz inequality.
- `Papers.arxiv_2608_05194.cauchy_schwarz_infinite`: infinite series Cauchy-Schwarz inequality.
- `Papers.arxiv_2608_05194.chebyshev_finite`,
  `Papers.arxiv_2608_05194.chebyshev_arithmeticMean_finite`: finite unweighted Chebyshev
  inequalities in sum and arithmetic-mean form.
- `Papers.arxiv_2608_05194.chebyshev_weighted_finite`,
  `Papers.arxiv_2608_05194.chebyshev_weighted_finite_general`: finite weighted Chebyshev
  inequalities for normalized and general nonnegative weights.
- `Papers.arxiv_2608_05194.chebyshev_weighted_infinite`,
  `Papers.arxiv_2608_05194.chebyshev_weighted_infinite_general`,
  `Papers.arxiv_2608_05194.chebyshev_weighted_infinite_antivary`: infinite series weighted
  Chebyshev inequalities for comonotone and oppositely ordered sequences.
- `Papers.arxiv_2608_05194.buzano_inequality`: finite real Buzano angle-length inequality.

## Source correspondence

- `CHEBYSHEV.tex` (arXiv:2608.05194v1):
  - Section 1 (Theorem `CSI`, lines 109-115): `cauchy_schwarz_finite`.
  - Section 1 (Theorem, lines 116-124): `cauchy_schwarz_infinite`.
  - Section 1 (Theorem `CI`, lines 130-148): `chebyshev_finite`,
    `chebyshev_arithmeticMean_finite`.
  - Section 1 (Theorem `CI2`, lines 150-165): `chebyshev_weighted_finite`.
  - Section 1 (Corollary, lines 166-181): `chebyshev_weighted_finite_general`.
  - Section 1 (Theorem, lines 183-201): `chebyshev_weighted_infinite`.
  - Section 1 (Corollary, lines 202-221): `chebyshev_weighted_infinite_general`.
  - Section 1 (Theorem `CR`, lines 223-242): `chebyshev_weighted_infinite_antivary`.
  - Section 3 (Theorem, lines 465-470): `buzano_inequality`.
-/

public section

open Filter

open scoped NNReal Topology

namespace Papers.arxiv_2608_05194

section CauchySchwarz

/-- Finite real **Cauchy-Schwarz angle-length inequality** deduced from the Lagrange identity. -/
theorem cauchy_schwarz_finite (n : ℕ) (a b : Fin n → ℝ) :
    (∑ j : Fin n, a j * b j) ^ 2 ≤ (∑ j : Fin n, a j ^ 2) * (∑ j : Fin n, b j ^ 2) := by
  have hlag := lagrange_identity n a b
  have hnonneg :
      0 ≤ ∑ p ∈ strictOrderPairs n, (a p.1 * b p.2 - a p.2 * b p.1) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  linarith

/-- Infinite real **Cauchy-Schwarz angle-length inequality** for square-summable sequences. -/
theorem cauchy_schwarz_infinite (a b : ℕ → ℝ)
    (ha : Summable (fun j ↦ a j ^ 2)) (hb : Summable (fun j ↦ b j ^ 2)) :
    (∑' j : ℕ, a j * b j) ^ 2 ≤ (∑' j : ℕ, a j ^ 2) * (∑' j : ℕ, b j ^ 2) := by
  have hab : Summable (fun j : ℕ ↦ a j * b j) := by
    refine Summable.of_norm_bounded ((ha.add hb).div_const 2) fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : 2 * (a j * b j) ≤ a j ^ 2 + b j ^ 2 := by nlinarith [sq_nonneg (a j - b j)]
    have h2 : -(2 * (a j * b j)) ≤ a j ^ 2 + b j ^ 2 := by nlinarith [sq_nonneg (a j + b j)]
    rcases abs_cases (a j * b j) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
  have h_lhs :
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, a j * b j) ^ 2) atTop
        (𝓝 ((∑' j : ℕ, a j * b j) ^ 2)) :=
    (hab.tendsto_sum_tsum_nat).pow 2
  have h_rhs :
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, a j ^ 2) * (∑ j ∈ Finset.range N, b j ^ 2))
        atTop (𝓝 ((∑' j : ℕ, a j ^ 2) * (∑' j : ℕ, b j ^ 2))) :=
    (ha.tendsto_sum_tsum_nat).mul (hb.tendsto_sum_tsum_nat)
  refine le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun N ↦ ?_)
  have hfin := cauchy_schwarz_finite N (fun j : Fin N ↦ a j) (fun j : Fin N ↦ b j)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ a j * b j) N,
    Fin.sum_univ_eq_sum_range (fun j ↦ a j ^ 2) N,
    Fin.sum_univ_eq_sum_range (fun j ↦ b j ^ 2) N] at hfin
  exact hfin

end CauchySchwarz

section ChebyshevFinite

private lemma comonotone_diff_prod_nonneg {α : Type*} [Preorder α] {a b : α → ℝ}
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) {j k : α} (hjk : j ≤ k) :
    0 ≤ (a j - a k) * (b j - b k) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hjk)) (sub_nonpos.mpr (hb hjk))
  · exact mul_nonneg (sub_nonneg.mpr (ha hjk)) (sub_nonneg.mpr (hb hjk))

/-- Finite unweighted **Chebyshev arithmetic mean inequality** in sum form. -/
theorem chebyshev_finite (n : ℕ) (a b : Fin n → ℝ)
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) :
    (∑ j : Fin n, a j) * (∑ j : Fin n, b j) ≤ (n : ℝ) * (∑ j : Fin n, a j * b j) := by
  have hkork := korkin_identity n a b
  have hnonneg :
      0 ≤ ∑ p ∈ strictOrderPairs n, (a p.1 - a p.2) * (b p.1 - b p.2) :=
    Finset.sum_nonneg fun p hp ↦ comonotone_diff_prod_nonneg h (mem_strictOrderPairs.mp hp).le
  linarith

/-- Finite unweighted **Chebyshev arithmetic mean inequality** in `arithmeticMean` form
(for `n ≠ 0`). -/
theorem chebyshev_arithmeticMean_finite (n : ℕ) (hn : n ≠ 0) (a b : Fin n → ℝ)
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) :
    arithmeticMean n a * arithmeticMean n b ≤ arithmeticMean n (fun j ↦ a j * b j) := by
  rw [arithmeticMean_def, arithmeticMean_def, arithmeticMean_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hfin := chebyshev_finite n a b h
  calc (∑ j : Fin n, a j) / (n : ℝ) * ((∑ j : Fin n, b j) / (n : ℝ))
      = ((∑ j : Fin n, a j) * (∑ j : Fin n, b j)) / (n : ℝ) ^ 2 := by
        rw [div_mul_div_comm, sq]
    _ ≤ ((n : ℝ) * ∑ j : Fin n, a j * b j) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hfin (sq_nonneg _)
    _ = (∑ j : Fin n, a j * b j) / (n : ℝ) := by
        rw [sq, mul_div_mul_left _ _ hn_pos.ne']

/-- Finite weighted **Chebyshev arithmetic mean inequality** for general nonnegative weights. -/
theorem chebyshev_weighted_finite_general (n : ℕ) (r a b : Fin n → ℝ)
    (hr : ∀ j : Fin n, 0 ≤ r j)
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) :
    (∑ j : Fin n, r j * a j) * (∑ k : Fin n, r k * b k) ≤
      (∑ k : Fin n, r k) * (∑ j : Fin n, r j * a j * b j) := by
  have hkork := weighted_korkin_identity n r a b
  have hnonneg :
      0 ≤ ∑ p ∈ strictOrderPairs n, r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hd := comonotone_diff_prod_nonneg h (mem_strictOrderPairs.mp hp).le
    have hrp : 0 ≤ r p.1 * r p.2 := mul_nonneg (hr p.1) (hr p.2)
    calc 0 ≤ (r p.1 * r p.2) * ((a p.1 - a p.2) * (b p.1 - b p.2)) := mul_nonneg hrp hd
      _ = r p.1 * r p.2 * (a p.1 - a p.2) * (b p.1 - b p.2) := by ring
  linarith

/-- Finite weighted **Chebyshev arithmetic mean inequality** for probability weights summing to
`1`. -/
theorem chebyshev_weighted_finite (n : ℕ) (r a b : Fin n → ℝ)
    (hr : ∀ j : Fin n, 0 ≤ r j) (hr1 : ∑ j : Fin n, r j = 1)
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) :
    (∑ j : Fin n, r j * a j) * (∑ k : Fin n, r k * b k) ≤
      ∑ j : Fin n, r j * a j * b j := by
  have hgen := chebyshev_weighted_finite_general n r a b hr h
  rwa [hr1, one_mul] at hgen

end ChebyshevFinite

section ChebyshevInfinite

private lemma exists_abs_bound_of_summable {a : ℕ → ℝ} (ha : Summable a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ, |a j| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha.tendsto_atTop_zero 1 zero_lt_one
  let B : ℝ := ((Finset.range N).sup fun j ↦ ‖a j‖₊ : ℝ≥0)
  refine ⟨max B 1, le_trans zero_le_one (le_max_right _ _), fun j ↦ ?_⟩
  by_cases hj : N ≤ j
  · have h1 := hN j hj
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.le.trans (le_max_right _ _)
  · push Not at hj
    have h2 : ‖a j‖ ≤ B := by
      exact_mod_cast Finset.le_sup (f := fun i ↦ ‖a i‖₊) (Finset.mem_range.mpr hj)
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (le_max_left _ _)

private lemma summable_mul_of_nonneg_of_summable {r a : ℕ → ℝ}
    (hr : ∀ j : ℕ, 0 ≤ r j) (hr_sum : Summable r) (ha : Summable a) :
    Summable (fun j : ℕ ↦ r j * a j) := by
  obtain ⟨Ma, hMa0, hMa⟩ := exists_abs_bound_of_summable ha
  refine Summable.of_norm_bounded (hr_sum.mul_right Ma) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr j)]
  exact mul_le_mul_of_nonneg_left (hMa j) (hr j)

private lemma summable_mul_mul_of_nonneg_of_summable {r a b : ℕ → ℝ}
    (hr : ∀ j : ℕ, 0 ≤ r j) (hr_sum : Summable r) (ha : Summable a) (hb : Summable b) :
    Summable (fun j : ℕ ↦ r j * a j * b j) := by
  obtain ⟨Ma, hMa0, hMa⟩ := exists_abs_bound_of_summable ha
  obtain ⟨Mb, hMb0, hMb⟩ := exists_abs_bound_of_summable hb
  refine Summable.of_norm_bounded (hr_sum.mul_right (Ma * Mb)) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hr j), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hMa j) (hMb j) (abs_nonneg _) hMa0) (hr j)

/-- Infinite weighted **Chebyshev arithmetic mean inequality** for general nonnegative summable
weights and comonotone summable sequences. -/
theorem chebyshev_weighted_infinite_general (r a b : ℕ → ℝ)
    (hr : ∀ j : ℕ, 0 ≤ r j) (hr_sum : Summable r)
    (ha : Summable a) (hb : Summable b)
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) :
    (∑' j : ℕ, r j * a j) * (∑' k : ℕ, r k * b k) ≤
      (∑' k : ℕ, r k) * (∑' j : ℕ, r j * a j * b j) := by
  have hra := summable_mul_of_nonneg_of_summable hr hr_sum ha
  have hrb := summable_mul_of_nonneg_of_summable hr hr_sum hb
  have hrab := summable_mul_mul_of_nonneg_of_summable hr hr_sum ha hb
  have h_lhs :
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, r j * a j) * (∑ k ∈ Finset.range N, r k * b k))
        atTop (𝓝 ((∑' j : ℕ, r j * a j) * (∑' k : ℕ, r k * b k))) :=
    (hra.tendsto_sum_tsum_nat).mul (hrb.tendsto_sum_tsum_nat)
  have h_rhs :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, r k) * (∑ j ∈ Finset.range N, r j * a j * b j))
        atTop (𝓝 ((∑' k : ℕ, r k) * (∑' j : ℕ, r j * a j * b j))) :=
    (hr_sum.tendsto_sum_tsum_nat).mul (hrab.tendsto_sum_tsum_nat)
  refine le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun N ↦ ?_)
  have hmono :
      (Monotone (fun j : Fin N ↦ a j) ∧ Monotone (fun j : Fin N ↦ b j)) ∨
        (Antitone (fun j : Fin N ↦ a j) ∧ Antitone (fun j : Fin N ↦ b j)) := by
    rcases h with ⟨ha_m, hb_m⟩ | ⟨ha_a, hb_a⟩
    · exact Or.inl ⟨fun _ _ hjk ↦ ha_m hjk, fun _ _ hjk ↦ hb_m hjk⟩
    · exact Or.inr ⟨fun _ _ hjk ↦ ha_a hjk, fun _ _ hjk ↦ hb_a hjk⟩
  have hfin := chebyshev_weighted_finite_general N
    (fun j : Fin N ↦ r j) (fun j : Fin N ↦ a j) (fun j : Fin N ↦ b j) (fun j ↦ hr j) hmono
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ r j * a j) N,
    Fin.sum_univ_eq_sum_range (fun k ↦ r k * b k) N,
    Fin.sum_univ_eq_sum_range (fun k ↦ r k) N,
    Fin.sum_univ_eq_sum_range (fun j ↦ r j * a j * b j) N] at hfin
  exact hfin

/-- Infinite weighted **Chebyshev arithmetic mean inequality** for probability weights summing to
`1`. -/
theorem chebyshev_weighted_infinite (r a b : ℕ → ℝ)
    (hr : ∀ j : ℕ, 0 ≤ r j) (hr1 : HasSum r 1)
    (ha : Summable a) (hb : Summable b)
    (h : (Monotone a ∧ Monotone b) ∨ (Antitone a ∧ Antitone b)) :
    (∑' j : ℕ, r j * a j) * (∑' k : ℕ, r k * b k) ≤
      ∑' j : ℕ, r j * a j * b j := by
  have hgen := chebyshev_weighted_infinite_general r a b hr hr1.summable ha hb h
  rwa [hr1.tsum_eq, one_mul] at hgen

/-- Infinite weighted **Chebyshev arithmetic mean inequality** for sequences ordered in opposite
directions. -/
theorem chebyshev_weighted_infinite_antivary (r a b : ℕ → ℝ)
    (hr : ∀ j : ℕ, 0 ≤ r j) (hr_sum : Summable r)
    (ha : Summable a) (hb : Summable b)
    (h : (Monotone a ∧ Antitone b) ∨ (Antitone a ∧ Monotone b)) :
    (∑' k : ℕ, r k) * (∑' j : ℕ, r j * a j * b j) ≤
      (∑' j : ℕ, r j * a j) * (∑' k : ℕ, r k * b k) := by
  have hmono :
      (Monotone a ∧ Monotone (fun j : ℕ ↦ -b j)) ∨
        (Antitone a ∧ Antitone (fun j : ℕ ↦ -b j)) := by
    rcases h with ⟨ha_m, hb_a⟩ | ⟨ha_a, hb_m⟩
    · exact Or.inl ⟨ha_m, hb_a.neg⟩
    · exact Or.inr ⟨ha_a, hb_m.neg⟩
  have hgen :=
    chebyshev_weighted_infinite_general r a (fun j : ℕ ↦ -b j) hr hr_sum ha hb.neg hmono
  have hrb : (∑' k : ℕ, r k * -b k) = -(∑' k : ℕ, r k * b k) := by
    simp_rw [mul_neg]
    exact tsum_neg
  have hrab : (∑' j : ℕ, r j * a j * -b j) = -(∑' j : ℕ, r j * a j * b j) := by
    simp_rw [mul_neg]
    exact tsum_neg
  rw [hrb, hrab, mul_neg, mul_neg] at hgen
  exact neg_le_neg_iff.mp hgen

end ChebyshevInfinite

section Buzano

private lemma sum_sq_eq_zero_iff (n : ℕ) (x : Fin n → ℝ) :
    (∑ j : Fin n, x j ^ 2) = 0 ↔ ∀ j : Fin n, x j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))]
  simp

private lemma buzano_unit_vectors (n : ℕ) (u v w : Fin n → ℝ)
    (hu : ∑ j : Fin n, u j ^ 2 = 1)
    (hv : ∑ j : Fin n, v j ^ 2 = 1)
    (hw : ∑ j : Fin n, w j ^ 2 = 1) :
    4 * ((∑ j : Fin n, u j * v j) * (∑ j : Fin n, v j * w j)) ≤
      2 + 2 * (∑ j : Fin n, u j * w j) := by
  have hamgm :
      4 * ((∑ j : Fin n, u j * v j) * (∑ j : Fin n, v j * w j)) ≤
        ((∑ j : Fin n, u j * v j) + (∑ j : Fin n, v j * w j)) ^ 2 := by
    nlinarith [sq_nonneg ((∑ j : Fin n, u j * v j) - (∑ j : Fin n, v j * w j))]
  have hlin :
      (∑ j : Fin n, u j * v j) + (∑ j : Fin n, v j * w j) =
        ∑ j : Fin n, v j * (u j + w j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs := cauchy_schwarz_finite n v (fun j ↦ u j + w j)
  have hnorm :
      (∑ j : Fin n, (u j + w j) ^ 2) = 2 + 2 * (∑ j : Fin n, u j * w j) := by
    calc ∑ j : Fin n, (u j + w j) ^ 2
        = ∑ j : Fin n, (u j ^ 2 + 2 * (u j * w j) + w j ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, u j ^ 2) + 2 * (∑ j : Fin n, u j * w j) + (∑ j : Fin n, w j ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 + 2 * (∑ j : Fin n, u j * w j) := by
          rw [hu, hw]
          ring
  rw [hv, one_mul, hnorm] at hcs
  rw [hlin] at hamgm
  exact hamgm.trans hcs

/-- Finite real **Buzano angle-length inequality** for triples of vectors in `ℝⁿ`. -/
theorem buzano_inequality (n : ℕ) (a b c : Fin n → ℝ) :
    2 * |∑ j : Fin n, a j * b j| * |∑ k : Fin n, b k * c k| ≤
      (Real.sqrt (∑ j : Fin n, a j ^ 2) * Real.sqrt (∑ k : Fin n, c k ^ 2) +
        |∑ j : Fin n, a j * c j|) * ∑ r : Fin n, b r ^ 2 := by
  set Sa : ℝ := ∑ j : Fin n, a j ^ 2
  set Sb : ℝ := ∑ j : Fin n, b j ^ 2
  set Sc : ℝ := ∑ j : Fin n, c j ^ 2
  have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hSa : Sa = 0
  · have ha : ∀ j : Fin n, a j = 0 := (sum_sq_eq_zero_iff n a).mp hSa
    have hab : (∑ j : Fin n, a j * b j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [ha j]
    rw [hab, abs_zero, mul_zero, zero_mul]
    positivity
  by_cases hSb : Sb = 0
  · have hb : ∀ j : Fin n, b j = 0 := (sum_sq_eq_zero_iff n b).mp hSb
    have hab : (∑ j : Fin n, a j * b j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hb j]
    rw [hab, abs_zero, mul_zero, zero_mul]
    positivity
  by_cases hSc : Sc = 0
  · have hc : ∀ k : Fin n, c k = 0 := (sum_sq_eq_zero_iff n c).mp hSc
    have hbc : (∑ k : Fin n, b k * c k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hc k]
    rw [hbc, abs_zero, mul_zero]
    positivity
  have hSa_pos : 0 < Sa := lt_of_le_of_ne hSa0 (Ne.symm hSa)
  have hSb_pos : 0 < Sb := lt_of_le_of_ne hSb0 (Ne.symm hSb)
  have hSc_pos : 0 < Sc := lt_of_le_of_ne hSc0 (Ne.symm hSc)
  set na : ℝ := Real.sqrt Sa
  set nb : ℝ := Real.sqrt Sb
  set nc : ℝ := Real.sqrt Sc
  have hna_pos : 0 < na := Real.sqrt_pos.mpr hSa_pos
  have hnb_pos : 0 < nb := Real.sqrt_pos.mpr hSb_pos
  have hnc_pos : 0 < nc := Real.sqrt_pos.mpr hSc_pos
  have hna_sq : na ^ 2 = Sa := Real.sq_sqrt hSa0
  have hnb_sq : nb ^ 2 = Sb := Real.sq_sqrt hSb0
  have hnc_sq : nc ^ 2 = Sc := Real.sq_sqrt hSc0
  set dab : ℝ := ∑ j : Fin n, a j * b j
  set dbc : ℝ := ∑ k : Fin n, b k * c k
  set dac : ℝ := ∑ j : Fin n, a j * c j
  set ε : ℝ := if 0 ≤ dab * dbc then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hε_abs : |ε| = 1 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hε_prod : ε * (dab * dbc) = |dab| * |dbc| := by
    rw [← abs_mul]
    dsimp [ε]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h]
      ring
  let u : Fin n → ℝ := fun j ↦ a j / na
  let v : Fin n → ℝ := fun j ↦ b j / nb
  let w : Fin n → ℝ := fun j ↦ (ε * c j) / nc
  have hu : ∑ j : Fin n, u j ^ 2 = 1 := by
    calc ∑ j : Fin n, (a j / na) ^ 2
        = ∑ j : Fin n, a j ^ 2 * (na ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, div_eq_mul_inv]
      _ = Sa * (na ^ 2)⁻¹ := by rw [← Finset.sum_mul]
      _ = 1 := by rw [hna_sq, mul_inv_cancel₀ hSa]
  have hv : ∑ j : Fin n, v j ^ 2 = 1 := by
    calc ∑ j : Fin n, (b j / nb) ^ 2
        = ∑ j : Fin n, b j ^ 2 * (nb ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, div_eq_mul_inv]
      _ = Sb * (nb ^ 2)⁻¹ := by rw [← Finset.sum_mul]
      _ = 1 := by rw [hnb_sq, mul_inv_cancel₀ hSb]
  have hw : ∑ j : Fin n, w j ^ 2 = 1 := by
    calc ∑ j : Fin n, ((ε * c j) / nc) ^ 2
        = ∑ j : Fin n, (ε ^ 2 / nc ^ 2) * c j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (ε ^ 2 / nc ^ 2) * Sc := by rw [← Finset.mul_sum]
      _ = 1 := by rw [hε_sq, hnc_sq, one_div, inv_mul_cancel₀ hSc]
  have huv : (∑ j : Fin n, u j * v j) = dab / (na * nb) := by
    calc ∑ j : Fin n, (a j / na) * (b j / nb)
        = ∑ j : Fin n, (a j * b j) * (na * nb)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [div_mul_div_comm, div_eq_mul_inv]
      _ = dab * (na * nb)⁻¹ := by rw [← Finset.sum_mul]
      _ = dab / (na * nb) := (div_eq_mul_inv _ _).symm
  have hvw : (∑ j : Fin n, v j * w j) = (ε * dbc) / (nb * nc) := by
    calc ∑ j : Fin n, (b j / nb) * ((ε * c j) / nc)
        = ∑ j : Fin n, (ε / (nb * nc)) * (b j * c j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (ε / (nb * nc)) * dbc := by rw [← Finset.mul_sum]
      _ = (ε * dbc) / (nb * nc) := by ring
  have huw : (∑ j : Fin n, u j * w j) = (ε * dac) / (na * nc) := by
    calc ∑ j : Fin n, (a j / na) * ((ε * c j) / nc)
        = ∑ j : Fin n, (ε / (na * nc)) * (a j * c j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (ε / (na * nc)) * dac := by rw [← Finset.mul_sum]
      _ = (ε * dac) / (na * nc) := by ring
  have hunit := buzano_unit_vectors n u v w hu hv hw
  rw [huv, hvw, huw] at hunit
  have h_left_eq :
      4 * ((dab / (na * nb)) * ((ε * dbc) / (nb * nc))) =
        (4 * (|dab| * |dbc|)) / (na * nc * nb ^ 2) := by
    calc 4 * ((dab / (na * nb)) * ((ε * dbc) / (nb * nc)))
        = (4 * (ε * (dab * dbc))) / (na * nc * nb ^ 2) := by ring
      _ = (4 * (|dab| * |dbc|)) / (na * nc * nb ^ 2) := by rw [hε_prod]
  have h_right_le :
      2 + 2 * ((ε * dac) / (na * nc)) ≤ (2 * (na * nc + |dac|)) / (na * nc) := by
    have hεdac : ε * dac ≤ |dac| := by
      calc ε * dac ≤ |ε * dac| := le_abs_self _
        _ = |ε| * |dac| := abs_mul ε dac
        _ = |dac| := by rw [hε_abs, one_mul]
    have hdiv : (ε * dac) / (na * nc) ≤ |dac| / (na * nc) :=
      div_le_div_of_nonneg_right hεdac (by positivity)
    calc 2 + 2 * ((ε * dac) / (na * nc))
        ≤ 2 + 2 * (|dac| / (na * nc)) := by linarith
      _ = (2 * (na * nc + |dac|)) / (na * nc) := by
          field_simp [hna_pos.ne', hnc_pos.ne']
  have hcomb :
      (4 * (|dab| * |dbc|)) / (na * nc * nb ^ 2) ≤ (2 * (na * nc + |dac|)) / (na * nc) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (show 0 ≤ (na * nc * nb ^ 2) / 2 by positivity)
  have h_l_simp :
      (4 * (|dab| * |dbc|)) / (na * nc * nb ^ 2) * ((na * nc * nb ^ 2) / 2) =
        2 * |dab| * |dbc| := by
    field_simp [hna_pos.ne', hnb_pos.ne', hnc_pos.ne']
    ring
  have h_r_simp :
      (2 * (na * nc + |dac|)) / (na * nc) * ((na * nc * nb ^ 2) / 2) =
        (na * nc + |dac|) * Sb := by
    rw [← hnb_sq]
    field_simp [hna_pos.ne', hnc_pos.ne']
  rw [h_l_simp, h_r_simp] at hmul
  exact hmul

end Buzano

end Papers.arxiv_2608_05194
