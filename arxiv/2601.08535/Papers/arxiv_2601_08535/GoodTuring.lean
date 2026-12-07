module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.EmpiricalEstimator

/-!
# Section II-B: Modified Good–Turing Total-Mass Estimator and Theorem II.2

This module formalizes the modified Good–Turing total-mass estimator
$\hat M_l(X^n) = \frac{l+1}{n-l}\phi_{l+1}(X^n)$ and its $O(1/n)$ mean-squared error bound
(Theorem II.2, lines 121–128) of Haricharan Balasundaram and Andrew
Thangaraj, *"Distribution Estimation with Side Information"* (`arXiv:2601.08535v2`), proved via
binomial leave-one-out recurrences and the Efron–Stein variance inequality.

## Main declarations

* `Papers.arxiv_2601_08535.goodTuringTotalMass`,
  `Papers.arxiv_2601_08535.goodTuringConstant`,
  `Papers.arxiv_2601_08535.symbolCountExcept`,
  `Papers.arxiv_2601_08535.iidExpect_goodTuringTotalMass_sub_freqTotalMass`,
  `Papers.arxiv_2601_08535.iidExpect_sq_sub_iidExpect_le_sum`,
  `Papers.arxiv_2601_08535.iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty`,
  `Papers.arxiv_2601_08535.iidExpect_sq_freqTotalMass_sub_goodTuring_le`,
  `Papers.arxiv_2601_08535.iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_lt`,
  `Papers.arxiv_2601_08535.iidExpect_sq_freqTotalMass_sub_goodTuring_le_of_lt`,
  `Papers.arxiv_2601_08535.iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_add_one_le`,
  `Papers.arxiv_2601_08535.iidExpect_sq_freqTotalMass_sub_goodTuring_le_of_add_one_le`,
  `Papers.arxiv_2601_08535.exists_intendedDomain_goodTuring_witness`.

## Source correspondence

* `main.tex`, Section II-B, Theorem II.2
  (eq. (9), lines 121–128).
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

section GoodTuringEstimation

/-- Good–Turing total-mass estimator $\hat M_l(x) = \frac{l + 1}{n - l}\,\phi_{l + 1}(x)$
for frequency level `l`. -/
noncomputable def goodTuringTotalMass {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) : ℝ :=
  (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) * (profileCount (l + 1) x : ℝ)

/-- Unfolding formula for `goodTuringTotalMass`. -/
lemma goodTuringTotalMass_def {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    goodTuringTotalMass l x =
      (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) * (profileCount (l + 1) x : ℝ) := by rfl

/-- Explicit constant $c_l = 60\,(l + 1)^3$ in the Good–Turing MSE bound, chosen so the same
$c_l$ satisfies both Theorem II.2 and Theorem III.6
(with $c'_l = 8l + 2 c_l$). -/
def goodTuringConstant (l : ℕ) : ℝ := 60 * ((l : ℝ) + 1) ^ 3

/-- Unfolding formula for `goodTuringConstant`. -/
lemma goodTuringConstant_def (l : ℕ) : goodTuringConstant l = 60 * ((l : ℝ) + 1) ^ 3 := by rfl

/-- `goodTuringConstant l` is strictly positive. -/
lemma goodTuringConstant_pos (l : ℕ) : 0 < goodTuringConstant l := by
  rw [goodTuringConstant_def]; positivity

/-- `goodTuringConstant l` is nonnegative. -/
lemma goodTuringConstant_nonneg (l : ℕ) : 0 ≤ goodTuringConstant l :=
  (goodTuringConstant_pos l).le

/-- Leave-one-out symbol occurrence count $N_{i, -k}(x) = \sum_{m \ne k} \mathbf{1}_{x_m = i}$.
-/
def symbolCountExcept {d n : ℕ} (k : Fin n) (i : Fin d) (x : Fin n → Fin d) : ℕ :=
  ((Finset.univ.erase k).filter fun m : Fin n ↦ x m = i).card

/-- `symbolCountExcept k i` does not depend on coordinate `k`. -/
lemma symbolCountExcept_update_self {d n : ℕ} (k : Fin n) (i : Fin d) (x : Fin n → Fin d)
    (a : Fin d) : symbolCountExcept k i (Function.update x k a) = symbolCountExcept k i x := by
  simp only [symbolCountExcept]; congr 1
  exact Finset.filter_congr fun m hm ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- Decomposing `symbolCount i x = symbolCountExcept k i x + if x k = i then 1 else 0`. -/
lemma symbolCount_eq_symbolCountExcept_add {d n : ℕ} (k : Fin n) (i : Fin d)
    (x : Fin n → Fin d) :
    symbolCount i x = symbolCountExcept k i x + if x k = i then 1 else 0 := by
  conv_lhs => rw [symbolCount_def, ← Finset.insert_erase (Finset.mem_univ k), Finset.filter_insert]
  rw [symbolCountExcept]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), add_comm]
  · rw [add_zero]

/-- When `x k ≠ i`, `symbolCount i x = symbolCountExcept k i x`. -/
lemma symbolCount_eq_symbolCountExcept_of_ne {d n : ℕ} {k : Fin n} {i : Fin d}
    {x : Fin n → Fin d} (h : x k ≠ i) : symbolCount i x = symbolCountExcept k i x := by
  rw [symbolCount_eq_symbolCountExcept_add k i x]; simp [h]

/-- When `x k = i`, `symbolCount i x = symbolCountExcept k i x + 1`. -/
lemma symbolCount_eq_symbolCountExcept_add_one_of_eq {d n : ℕ} {k : Fin n} {i : Fin d}
    {x : Fin n → Fin d} (h : x k = i) : symbolCount i x = symbolCountExcept k i x + 1 := by
  rw [symbolCount_eq_symbolCountExcept_add k i x]; simp [h]

private lemma sum_ite_eq_mul_ite_symbolCountExcept_eq {d n : ℕ} (i : Fin d) (m : ℕ)
    (x : Fin n → Fin d) :
    (∑ k : Fin n, (if x k = i then (1 : ℝ) else 0) *
      (if symbolCountExcept k i x = m then (1 : ℝ) else 0)) =
      ((m : ℝ) + 1) * (if symbolCount i x = m + 1 then (1 : ℝ) else 0) := by
  have hterm : ∀ k : Fin n,
      (if x k = i then (1 : ℝ) else 0) * (if symbolCountExcept k i x = m then (1 : ℝ) else 0) =
        (if x k = i then (1 : ℝ) else 0) * (if symbolCount i x = m + 1 then (1 : ℝ) else 0) := by
    intro k; by_cases h : x k = i
    · rw [symbolCount_eq_symbolCountExcept_add_one_of_eq h]; simp [h]
    · simp [h]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ k : Fin n, if x k = i then (1 : ℝ) else 0) = (symbolCount i x : ℝ) := by
    simp [symbolCount_eq_sum_ite]
  rw [hsum]; by_cases hm : symbolCount i x = m + 1 <;> simp [hm]

private lemma sum_ite_ne_mul_ite_symbolCountExcept_eq {d n : ℕ} (i : Fin d) (m : ℕ)
    (x : Fin n → Fin d) :
    (∑ k : Fin n, (if x k ≠ i then (1 : ℝ) else 0) *
      (if symbolCountExcept k i x = m then (1 : ℝ) else 0)) =
      ((n : ℝ) - (m : ℝ)) * (if symbolCount i x = m then (1 : ℝ) else 0) := by
  have hterm : ∀ k : Fin n,
      (if x k ≠ i then (1 : ℝ) else 0) * (if symbolCountExcept k i x = m then (1 : ℝ) else 0) =
        (if x k ≠ i then (1 : ℝ) else 0) * (if symbolCount i x = m then (1 : ℝ) else 0) := by
    intro k; by_cases h : x k = i
    · simp [h]
    · rw [symbolCount_eq_symbolCountExcept_of_ne h]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ k : Fin n, if x k ≠ i then (1 : ℝ) else 0) =
      (n : ℝ) - (symbolCount i x : ℝ) := by
    have h1 : ∀ k : Fin n,
        (if x k ≠ i then (1 : ℝ) else 0) = 1 - if x k = i then (1 : ℝ) else 0 := by
      intro k; by_cases h : x k = i <;> simp [h]
    simp_rw [h1, Finset.sum_sub_distrib]; simp [symbolCount_eq_sum_ite]
  rw [hsum]; by_cases hm : symbolCount i x = m <;> simp [hm]

/-- Fundamental binomial recurrence $(n - m)\,\pi_i\,\mathbb{P}_\pi(N_i = m) =
(1 - \pi_i)\,(m + 1)\,\mathbb{P}_\pi(N_i = m + 1)$. -/
lemma sub_mul_pi_mul_iidExpect_symbolCount_eq {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (i : Fin d) (m : ℕ) :
    ((n : ℝ) - (m : ℝ)) * π i *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m then (1 : ℝ) else 0) =
      (1 - π i) * ((m : ℝ) + 1) *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m + 1 then (1 : ℝ) else 0) := by
  let E : Fin n → ℝ := fun k ↦
    iidExpect π (fun x : Fin n → Fin d ↦ if symbolCountExcept k i x = m then (1 : ℝ) else 0)
  have hpos : ((m : ℝ) + 1) *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m + 1 then (1 : ℝ) else 0) =
      π i * ∑ k : Fin n, E k := by
    rw [← iidExpect_const_mul]; simp_rw [← sum_ite_eq_mul_ite_symbolCountExcept_eq i m]
    rw [iidExpect_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac := iidExpect_mul_of_update_eq hπ k (fun a ↦ if a = i then (1 : ℝ) else 0)
      (g := fun x ↦ if symbolCountExcept k i x = m then (1 : ℝ) else 0)
      (fun x a ↦ by simp [symbolCountExcept_update_self])
    have hsum_eq : (∑ a : Fin d, π a * if a = i then (1 : ℝ) else 0) = π i := by simp
    rw [hsum_eq] at hfac; exact hfac
  have hneg : ((n : ℝ) - (m : ℝ)) *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m then (1 : ℝ) else 0) =
      (1 - π i) * ∑ k : Fin n, E k := by
    rw [← iidExpect_const_mul]; simp_rw [← sum_ite_ne_mul_ite_symbolCountExcept_eq i m]
    rw [iidExpect_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac := iidExpect_mul_of_update_eq hπ k (fun a ↦ if a ≠ i then (1 : ℝ) else 0)
      (g := fun x ↦ if symbolCountExcept k i x = m then (1 : ℝ) else 0)
      (fun x a ↦ by simp [symbolCountExcept_update_self])
    have hsum_ne : (∑ a : Fin d, π a * if a ≠ i then (1 : ℝ) else 0) = 1 - π i := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun a ↦ π a * if a ≠ i then (1 : ℝ) else 0) (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase Finset.univ (fun a ↦ π a) (Finset.mem_univ i)
      have h3 : (∑ a ∈ Finset.univ.erase i, π a * if a ≠ i then (1 : ℝ) else 0) =
          ∑ a ∈ Finset.univ.erase i, π a :=
        Finset.sum_congr rfl fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add] at h1
      linarith [sum_eq_one_of_mem_probSimplex hπ]
    rw [hsum_ne] at hfac; exact hfac
  linear_combination π i * hneg - (1 - π i) * hpos

/-- Exact bias identity $\mathbb{E}_\pi[\hat M_l] - \mathbb{E}_\pi[M_l] =
\frac{l + 1}{n - l}\,\mathbb{E}_\pi[M_{l + 1}]$ for `l < n`. -/
theorem iidExpect_goodTuringTotalMass_sub_freqTotalMass {d n : ℕ} {l : ℕ} (hl : l < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (goodTuringTotalMass (n := n) l) - iidExpect π (freqTotalMass (n := n) l π) =
      (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) *
        iidExpect π (freqTotalMass (n := n) (l + 1) π) := by
  have hnl : (n : ℝ) - (l : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hl).ne'
  have hM : ∀ m : ℕ, iidExpect π (freqTotalMass (n := n) m π) = ∑ i : Fin d, π i *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m then (1 : ℝ) else 0) := by
    intro m; change iidExpect π (fun x ↦ freqTotalMass m π x) = _
    simp_rw [freqTotalMass_eq_sum_ite]; rw [iidExpect_sum]
    exact Finset.sum_congr rfl fun i _ ↦ iidExpect_const_mul π (π i) _
  have hGT : iidExpect π (goodTuringTotalMass (n := n) l) =
      (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) * ∑ i : Fin d,
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0) := by
    change iidExpect π (fun x ↦ goodTuringTotalMass l x) = _
    simp_rw [goodTuringTotalMass_def, profileCount_cast_eq_sum_ite]
    rw [iidExpect_const_mul, iidExpect_sum]
  rw [hGT, hM l, hM (l + 1)]
  have hsum_rec : ((n : ℝ) - (l : ℝ)) * (∑ i : Fin d, π i *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = l then (1 : ℝ) else 0)) =
      ((l : ℝ) + 1) * (∑ i : Fin d,
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0)) -
      ((l : ℝ) + 1) * (∑ i : Fin d, π i *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      linarith [sub_mul_pi_mul_iidExpect_symbolCount_eq (n := n) hπ i l]
  field_simp [hnl]; linarith

/-- Squared bias bound `iidExpect π (fun x ↦ freqTotalMass l π x - goodTuringTotalMass l x) ^ 2 ≤
((l + 1) / (n - l)) ^ 2`. -/
lemma sq_iidExpect_freqTotalMass_sub_goodTuring_le {d n : ℕ} {l : ℕ} (hl : l < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ freqTotalMass l π x - goodTuringTotalMass l x) ^ 2 ≤
      (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 := by
  have hsub : iidExpect π (fun x : Fin n → Fin d ↦ freqTotalMass l π x - goodTuringTotalMass l x) =
      -(iidExpect π (goodTuringTotalMass (n := n) l) -
        iidExpect π (freqTotalMass (n := n) l π)) := by rw [iidExpect_sub]; ring
  rw [hsub, neg_sq, iidExpect_goodTuringTotalMass_sub_freqTotalMass hl hπ, mul_pow]
  have hM_nonneg := iidExpect_freqTotalMass_nonneg (n := n) hπ (l + 1)
  have hM_le := iidExpect_freqTotalMass_le_one (n := n) hπ (l + 1)
  have hM_sq_le : iidExpect π (freqTotalMass (n := n) (l + 1) π) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ)))]

/-- Quadratic frequency-mass expectation bound `∑ i, π i ^ 2 * P(N_i = m) ≤ (m + 1) / (n - m)`. -/
lemma sum_sq_pi_mul_iidExpect_symbolCount_le {d n : ℕ} {m : ℕ} (hm : m < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    (∑ i : Fin d, π i ^ 2 *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m then (1 : ℝ) else 0)) ≤
      ((m : ℝ) + 1) / ((n : ℝ) - (m : ℝ)) := by
  have hnm_pos : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hm)
  rw [le_div_iff₀ hnm_pos, mul_comm, Finset.mul_sum]
  have hle : (∑ i : Fin d, ((n : ℝ) - (m : ℝ)) * (π i ^ 2 *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m then (1 : ℝ) else 0))) ≤
      ∑ i : Fin d, ((m : ℝ) + 1) * (π i *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m + 1 then (1 : ℝ) else 0)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrec := sub_mul_pi_mul_iidExpect_symbolCount_eq (n := n) hπ i m
    have h1 : ((n : ℝ) - (m : ℝ)) * (π i ^ 2 *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m then (1 : ℝ) else 0)) =
        (1 - π i) * (((m : ℝ) + 1) * (π i *
          iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m + 1 then (1 : ℝ) else 0))) :=
      by linear_combination π i * hrec
    rw [h1]
    have hnonneg : 0 ≤ ((m : ℝ) + 1) * (π i *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m + 1 then (1 : ℝ) else 0)) := by
      refine mul_nonneg (by positivity)
        (mul_nonneg (coord_nonneg_of_mem_probSimplex hπ i) (iidExpect_nonneg hπ fun x ↦ ?_))
      split_ifs <;> norm_num
    nlinarith [coord_nonneg_of_mem_probSimplex hπ i]
  refine hle.trans ?_
  rw [← Finset.mul_sum]
  have hM : (∑ i : Fin d, π i *
      iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = m + 1 then (1 : ℝ) else 0)) =
      iidExpect π (freqTotalMass (n := n) (m + 1) π) := by
    change _ = iidExpect π (fun x ↦ freqTotalMass (m + 1) π x)
    simp_rw [freqTotalMass_eq_sum_ite]; rw [iidExpect_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ iidExpect_const_mul π (π i) _).symm
  rw [hM]; nlinarith [iidExpect_freqTotalMass_le_one (n := n) hπ (m + 1)]

private lemma sum_pi_mul_sq_sub {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (u : Fin d → ℝ) (c : ℝ) :
    (∑ a : Fin d, π a * (u a - c) ^ 2) =
      (∑ a : Fin d, π a * (u a - ∑ b : Fin d, π b * u b) ^ 2) +
        ((∑ b : Fin d, π b * u b) - c) ^ 2 := by
  set μ : ℝ := ∑ b : Fin d, π b * u b
  have hzero : (∑ a : Fin d, π a * (u a - μ)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_eq_one_of_mem_probSimplex hπ, one_mul, μ, sub_self]
  have hconst : (∑ a : Fin d, π a * (μ - c) ^ 2) = (μ - c) ^ 2 := by
    rw [← Finset.sum_mul, sum_eq_one_of_mem_probSimplex hπ, one_mul]
  have hpoint : ∀ a : Fin d, π a * (u a - c) ^ 2 =
      π a * (u a - μ) ^ 2 + (2 * (μ - c) * (π a * (u a - μ)) + π a * (μ - c) ^ 2) := fun _ ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hzero, hconst, mul_zero, zero_add]

private lemma sum_pi_mul_sq_sub_mean_le {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (u : Fin d → ℝ) (c : ℝ) :
    (∑ a : Fin d, π a * (u a - ∑ b : Fin d, π b * u b) ^ 2) ≤ ∑ a : Fin d, π a * (u a - c) ^ 2 := by
  rw [sum_pi_mul_sq_sub hπ u c]; exact le_add_of_nonneg_right (sq_nonneg _)

private lemma sq_sum_pi_mul_le {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (u : Fin d → ℝ) :
    (∑ b : Fin d, π b * u b) ^ 2 ≤ ∑ a : Fin d, π a * u a ^ 2 := by
  have h := sum_pi_mul_sq_sub hπ u 0; simp only [sub_zero] at h
  have hnonneg : 0 ≤ ∑ a : Fin d, π a * (u a - ∑ b : Fin d, π b * u b) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (coord_nonneg_of_mem_probSimplex hπ a) (sq_nonneg _)
  linarith

/-- **Leave-One-Out Efron–Stein Variance Bound** on `Fin n → Fin d`:
$\mathbb{E}_\pi[(f(X^n) - \mathbb{E}_\pi[f])^2] \le \sum_{k=1}^n \mathbb{E}_\pi[(f(X^n) -
f_k(X^n))^2]$ whenever `fk k (Function.update x k a) = fk k x`. -/
theorem iidExpect_sq_sub_iidExpect_le_sum {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (f : (Fin n → Fin d) → ℝ)
    (fk : Fin n → (Fin n → Fin d) → ℝ)
    (hfk : ∀ (k : Fin n) (x : Fin n → Fin d) (a : Fin d), fk k (Function.update x k a) = fk k x) :
    iidExpect π (fun x ↦ (f x - iidExpect π f) ^ 2) ≤
      ∑ k : Fin n, iidExpect π (fun x ↦ (f x - fk k x) ^ 2) := by
  induction n with
  | zero =>
    have hconst : f = fun _ ↦ f Fin.elim0 := by
      ext x; exact congrArg f (Subsingleton.elim x Fin.elim0)
    have hE : iidExpect π f = f Fin.elim0 := by
      conv_lhs => rw [hconst]
      exact iidExpect_const hπ (f Fin.elim0)
    have hzero : (fun x : Fin 0 → Fin d ↦ (f x - iidExpect π f) ^ 2) = fun _ ↦ 0 := by
      ext x; rw [hE, Subsingleton.elim x Fin.elim0, sub_self, sq, zero_mul]
    simp [hzero]
  | succ n ih =>
    obtain ⟨a₀⟩ := (mem_probSimplex_iff_isProbDist.mp hπ).nonempty
    let g : (Fin n → Fin d) → ℝ := fun y ↦ ∑ a : Fin d, π a * f (Fin.cons a y)
    let gk : Fin n → (Fin n → Fin d) → ℝ :=
      fun j y ↦ ∑ a : Fin d, π a * fk j.succ (Fin.cons a y)
    have hEf : iidExpect π f = iidExpect π g := iidExpect_succ π f
    have hdecomp : iidExpect π (fun x : Fin (n + 1) → Fin d ↦ (f x - iidExpect π f) ^ 2) =
        iidExpect π (fun y : Fin n → Fin d ↦ ∑ a : Fin d, π a * (f (Fin.cons a y) - g y) ^ 2) +
          iidExpect π (fun y : Fin n → Fin d ↦ (g y - iidExpect π g) ^ 2) := by
      rw [hEf, iidExpect_succ π (fun x ↦ (f x - iidExpect π g) ^ 2), ← iidExpect_add]
      exact congrArg (iidExpect π) (funext fun y ↦
        sum_pi_mul_sq_sub hπ (fun a ↦ f (Fin.cons a y)) (iidExpect π g))
    have h0 : iidExpect π
        (fun y : Fin n → Fin d ↦ ∑ a : Fin d, π a * (f (Fin.cons a y) - g y) ^ 2) ≤
        iidExpect π (fun x : Fin (n + 1) → Fin d ↦ (f x - fk 0 x) ^ 2) := by
      rw [iidExpect_succ π (fun x ↦ (f x - fk 0 x) ^ 2)]
      refine iidExpect_mono hπ fun y ↦ ?_
      have hfk0 : ∀ a : Fin d, fk 0 (Fin.cons a y) = fk 0 (Fin.cons a₀ y) := by
        intro a
        have hup : (Fin.cons a y : Fin (n + 1) → Fin d) =
            Function.update (Fin.cons a₀ y : Fin (n + 1) → Fin d) 0 a := by
          ext m; refine Fin.cases ?_ ?_ m
          · simp
          · intro i; rw [Function.update_of_ne (Fin.succ_ne_zero i)]; simp
        rw [hup, hfk 0]
      simp_rw [hfk0]
      exact sum_pi_mul_sq_sub_mean_le hπ (fun a ↦ f (Fin.cons a y)) (fk 0 (Fin.cons a₀ y))
    have hgk_inv : ∀ (j : Fin n) (y : Fin n → Fin d) (b : Fin d),
        gk j (Function.update y j b) = gk j y := by
      intro j y b; simp only [gk]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hup : (Fin.cons a (Function.update y j b) : Fin (n + 1) → Fin d) =
          Function.update (Fin.cons a y : Fin (n + 1) → Fin d) j.succ b := by
        ext m; refine Fin.cases ?_ ?_ m
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hij)]
            simp [Function.update_of_ne hij]
      rw [hup, hfk j.succ]
    have htail : iidExpect π (fun y : Fin n → Fin d ↦ (g y - iidExpect π g) ^ 2) ≤
        ∑ j : Fin n, iidExpect π (fun x : Fin (n + 1) → Fin d ↦ (f x - fk j.succ x) ^ 2) := by
      refine (ih g gk hgk_inv).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [iidExpect_succ π (fun x ↦ (f x - fk j.succ x) ^ 2)]
      refine iidExpect_mono hπ fun y ↦ ?_
      have hsub_g : g y - gk j y =
          ∑ a : Fin d, π a * (f (Fin.cons a y) - fk j.succ (Fin.cons a y)) := by
        simp only [g, gk, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hsub_g]
      exact sq_sum_pi_mul_le hπ (fun a ↦ f (Fin.cons a y) - fk j.succ (Fin.cons a y))
    rw [hdecomp, Fin.sum_univ_succ]; exact add_le_add h0 htail

private def freqTotalMassExcept {d n : ℕ} (k : Fin n) (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) : ℝ :=
  ∑ i : Fin d, π i * if symbolCountExcept k i x = l then (1 : ℝ) else 0

private def profileCountExcept {d n : ℕ} (k : Fin n) (m : ℕ) (x : Fin n → Fin d) : ℝ :=
  ∑ i : Fin d, if symbolCountExcept k i x = m then (1 : ℝ) else 0

private noncomputable def goodTuringTotalMassExcept {d n : ℕ} (k : Fin n) (l : ℕ)
    (x : Fin n → Fin d) : ℝ :=
  (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) * profileCountExcept k (l + 1) x

private lemma freqTotalMass_sub_freqTotalMassExcept {d n : ℕ} (k : Fin n) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    freqTotalMass l π x - freqTotalMassExcept k l π x = π (x k) *
      ((if symbolCount (x k) x = l then (1 : ℝ) else 0) -
        (if symbolCountExcept k (x k) x = l then (1 : ℝ) else 0)) := by
  rw [freqTotalMass_eq_sum_ite, freqTotalMassExcept, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (x k)]
  · ring
  · intro i _ hik; rw [symbolCount_eq_symbolCountExcept_of_ne hik.symm, sub_self]
  · intro h; exact absurd (Finset.mem_univ (x k)) h

private lemma profileCount_sub_profileCountExcept {d n : ℕ} (k : Fin n) (m : ℕ)
    (x : Fin n → Fin d) :
    (profileCount m x : ℝ) - profileCountExcept k m x =
      (if symbolCount (x k) x = m then (1 : ℝ) else 0) -
        (if symbolCountExcept k (x k) x = m then (1 : ℝ) else 0) := by
  rw [profileCount_cast_eq_sum_ite, profileCountExcept, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (x k)]
  · intro i _ hik; rw [symbolCount_eq_symbolCountExcept_of_ne hik.symm, sub_self]
  · intro h; exact absurd (Finset.mem_univ (x k)) h

private lemma sq_goodTuringTotalMass_sub_except_le {d n : ℕ} (k : Fin n) (l : ℕ)
    (x : Fin n → Fin d) :
    (goodTuringTotalMass l x - goodTuringTotalMassExcept k l x) ^ 2 ≤
      (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 := by
  have hdiff : goodTuringTotalMass l x - goodTuringTotalMassExcept k l x =
      (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) *
        ((profileCount (l + 1) x : ℝ) - profileCountExcept k (l + 1) x) := by
    simp only [goodTuringTotalMass_def, goodTuringTotalMassExcept, ← mul_sub]
  rw [hdiff, mul_pow, profileCount_sub_profileCountExcept]
  have h01 : ((if symbolCount (x k) x = l + 1 then (1 : ℝ) else 0) -
      (if symbolCountExcept k (x k) x = l + 1 then (1 : ℝ) else 0)) ^ 2 ≤ 1 := by
    split_ifs <;> norm_num
  nlinarith [sq_nonneg (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ)))]

private lemma sum_sq_freqTotalMass_sub_except_le {d n : ℕ} (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    (∑ k : Fin n, (freqTotalMass l π x - freqTotalMassExcept k l π x) ^ 2) ≤
      (l : ℝ) * (∑ i : Fin d, π i ^ 2 * if symbolCount i x = l then (1 : ℝ) else 0) +
        ((l : ℝ) + 1) *
          (∑ i : Fin d, π i ^ 2 * if symbolCount i x = l + 1 then (1 : ℝ) else 0) := by
  have hcount : ∀ m : ℕ,
      (∑ k : Fin n, π (x k) ^ 2 * if symbolCount (x k) x = m then (1 : ℝ) else 0) =
        (m : ℝ) * ∑ i : Fin d, π i ^ 2 * if symbolCount i x = m then (1 : ℝ) else 0 := by
    intro m
    have h1 : ∀ k : Fin n, π (x k) ^ 2 * (if symbolCount (x k) x = m then (1 : ℝ) else 0) =
        ∑ i : Fin d, (if x k = i then (1 : ℝ) else 0) *
          (π i ^ 2 * if symbolCount i x = m then (1 : ℝ) else 0) := by
      intro k; rw [Finset.sum_eq_single (x k)]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_univ (x k)) h
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    have hsum_k : (∑ k : Fin n, if x k = i then (1 : ℝ) else 0) = (symbolCount i x : ℝ) := by
      simp [symbolCount_eq_sum_ite]
    rw [hsum_k]; by_cases hm : symbolCount i x = m <;> simp [hm]
  have hcount1 :
      (∑ k : Fin n, π (x k) ^ 2 * if symbolCount (x k) x = l + 1 then (1 : ℝ) else 0) =
        ((l : ℝ) + 1) *
          ∑ i : Fin d, π i ^ 2 * if symbolCount i x = l + 1 then (1 : ℝ) else 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using hcount (l + 1)
  rw [← hcount l, ← hcount1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [freqTotalMass_sub_freqTotalMassExcept, mul_pow]
  have h1 : symbolCount (x k) x = symbolCountExcept k (x k) x + 1 :=
    symbolCount_eq_symbolCountExcept_add_one_of_eq rfl
  have h2 : symbolCountExcept k (x k) x = l ↔ symbolCount (x k) x = l + 1 := by omega
  rw [if_congr h2 rfl rfl]
  have h01 : ((if symbolCount (x k) x = l then (1 : ℝ) else 0) -
      (if symbolCount (x k) x = l + 1 then (1 : ℝ) else 0)) ^ 2 ≤
      (if symbolCount (x k) x = l then (1 : ℝ) else 0) +
        (if symbolCount (x k) x = l + 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  nlinarith [sq_nonneg (π (x k))]

/-- Sharp Good–Turing total-mass mean-squared error bound `20 * (l + 1) ^ 3 / n` for
`l < n / 2 - 1`. -/
theorem iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty {d n : ℕ} {l : ℕ}
    (hl : (l : ℝ) < (n : ℝ) / 2 - 1) {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤
      (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) := by
  have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hnl_pos : 0 < (n : ℝ) - (l : ℝ) := by linarith
  have hnl1_pos : 0 < (n : ℝ) - ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hl_lt_n : l < n := by exact_mod_cast (by linarith : (l : ℝ) < (n : ℝ))
  have hl1_lt_n : l + 1 < n := by
    exact_mod_cast (by push_cast; linarith : ((l + 1 : ℕ) : ℝ) < (n : ℝ))
  have hrat : ((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ)) ≤ 2 * ((l : ℝ) + 1) / (n : ℝ) := by
    rw [div_le_div_iff₀ hnl_pos hn_pos]; nlinarith
  have hrat_sq : (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 ≤
      (2 * ((l : ℝ) + 1) / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hrat 2
  let f : (Fin n → Fin d) → ℝ := fun x ↦ freqTotalMass l π x - goodTuringTotalMass l x
  let fk : Fin n → (Fin n → Fin d) → ℝ :=
    fun k x ↦ freqTotalMassExcept k l π x - goodTuringTotalMassExcept k l x
  have hfk_inv : ∀ (k : Fin n) (x : Fin n → Fin d) (a : Fin d),
      fk k (Function.update x k a) = fk k x := fun k x a ↦ by
    simp only [fk, freqTotalMassExcept, goodTuringTotalMassExcept, profileCountExcept,
      symbolCountExcept_update_self]
  rw [iidExpect_sq_eq_var_add_sq hπ f]
  have hbias : iidExpect π f ^ 2 ≤ 4 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) := by
    have hb1 := (sq_iidExpect_freqTotalMass_sub_goodTuring_le hl_lt_n hπ).trans hrat_sq
    have hinv_le_one : 1 / (n : ℝ) ≤ 1 := by rw [div_le_iff₀ hn_pos]; linarith
    have hb2 : (2 * ((l : ℝ) + 1) / (n : ℝ)) ^ 2 =
        (4 * ((l : ℝ) + 1) ^ 2 / (n : ℝ)) * (1 / (n : ℝ)) := by ring
    rw [hb2] at hb1
    have hpos4 : 0 ≤ 4 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) := by positivity
    nlinarith
  have hvar : iidExpect π (fun x ↦ (f x - iidExpect π f) ^ 2) ≤
      16 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) := by
    refine (iidExpect_sq_sub_iidExpect_le_sum hπ f fk hfk_inv).trans ?_
    rw [← iidExpect_sum]
    have hpoint : ∀ x : Fin n → Fin d, (∑ k : Fin n, (f x - fk k x) ^ 2) ≤
        2 * ((l : ℝ) * (∑ i : Fin d, π i ^ 2 * if symbolCount i x = l then (1 : ℝ) else 0) +
          ((l : ℝ) + 1) *
            (∑ i : Fin d, π i ^ 2 * if symbolCount i x = l + 1 then (1 : ℝ) else 0)) +
          2 * (n : ℝ) * (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 := by
      intro x
      have hquad : ∀ k : Fin n, (f x - fk k x) ^ 2 ≤
          2 * (freqTotalMass l π x - freqTotalMassExcept k l π x) ^ 2 +
            2 * (goodTuringTotalMass l x - goodTuringTotalMassExcept k l x) ^ 2 := fun k ↦ by
        dsimp [f, fk]
        have := sq_nonneg ((freqTotalMass l π x - freqTotalMassExcept k l π x) +
          (goodTuringTotalMass l x - goodTuringTotalMassExcept k l x))
        linarith
      refine (Finset.sum_le_sum fun k _ ↦ hquad k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left (sum_sq_freqTotalMass_sub_except_le l π x)
        (by norm_num)) ?_
      have hsum_gt :
          (∑ k : Fin n, (goodTuringTotalMass l x - goodTuringTotalMassExcept k l x) ^ 2)
            ≤ (n : ℝ) * (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 := by
        calc (∑ k : Fin n, (goodTuringTotalMass l x - goodTuringTotalMassExcept k l x) ^ 2)
          _ ≤ ∑ _k : Fin n, (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ sq_goodTuringTotalMass_sub_except_le k l x
          _ = (n : ℝ) * (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 := by simp
      linarith
    refine (iidExpect_mono hπ hpoint).trans ?_
    rw [iidExpect_add, iidExpect_const hπ, iidExpect_const_mul, iidExpect_add,
      iidExpect_const_mul, iidExpect_const_mul, iidExpect_sum, iidExpect_sum]
    simp_rw [iidExpect_const_mul]
    have hM0' := (sum_sq_pi_mul_iidExpect_symbolCount_le hl_lt_n hπ).trans hrat
    have hM1' : (∑ i : Fin d, π i ^ 2 *
        iidExpect π (fun x : Fin n → Fin d ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0)) ≤
        2 * ((l : ℝ) + 2) / (n : ℝ) := by
      refine (sum_sq_pi_mul_iidExpect_symbolCount_le hl1_lt_n hπ).trans ?_
      rw [div_le_div_iff₀ hnl1_pos hn_pos]; push_cast; nlinarith
    have hGT_var : 2 * (n : ℝ) * (((l : ℝ) + 1) / ((n : ℝ) - (l : ℝ))) ^ 2 ≤
        8 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hrat_sq (by positivity)).trans (le_of_eq ?_)
      field_simp [hn_pos.ne']; ring
    have hterm1 := mul_le_mul_of_nonneg_left hM0' hl_nonneg
    have hterm2 := mul_le_mul_of_nonneg_left hM1' (by linarith : (0 : ℝ) ≤ (l : ℝ) + 1)
    have halg : 2 * ((l : ℝ) * (2 * ((l : ℝ) + 1) / (n : ℝ)) +
        ((l : ℝ) + 1) * (2 * ((l : ℝ) + 2) / (n : ℝ))) + 8 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) =
        16 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) := by ring
    linarith
  have hsum20 : 16 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) + 4 * ((l : ℝ) + 1) ^ 2 / (n : ℝ) ≤
      (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  exact (add_le_add hvar hbias).trans hsum20

/-- Good–Turing total-mass mean-squared error bound (Theorem II.2) for
`l < n / 2 - 1`:
`iidExpect π (fun x ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤`
`goodTuringConstant l / n`. -/
theorem iidExpect_sq_freqTotalMass_sub_goodTuring_le {d n : ℕ} {l : ℕ}
    (hl : (l : ℝ) < (n : ℝ) / 2 - 1) {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤
      goodTuringConstant l / (n : ℝ) := by
  refine (iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty hl hπ).trans ?_
  rw [goodTuringConstant_def]
  exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ l + 1) 3])
    (Nat.cast_nonneg n)

/-- Sharp extended Good–Turing mean-squared error bound `20 * (l + 1) ^ 3 / n` valid for all
`l < n`. -/
theorem iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_lt {d n : ℕ} {l : ℕ} (hl : l < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤
      (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) := by
  by_cases hlt : (l : ℝ) < (n : ℝ) / 2 - 1
  · exact iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty hlt hπ
  · replace hlt : (n : ℝ) / 2 - 1 ≤ (l : ℝ) := not_lt.mp hlt
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hl)
    have hn_le : (n : ℝ) ≤ 2 * ((l : ℝ) + 1) := by linarith
    have hnl_ge_one : (1 : ℝ) ≤ (n : ℝ) - (l : ℝ) := by
      have hcast : ((l + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hl
      push_cast at hcast; linarith
    have hpoint : ∀ x : Fin n → Fin d,
        (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2 ≤
          (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) := by
      intro x
      have hM0 : 0 ≤ freqTotalMass l π x := freqTotalMass_nonneg hπ l x
      have hM1 : freqTotalMass l π x ≤ 1 := freqTotalMass_le_one hπ l x
      have hGT0 : 0 ≤ goodTuringTotalMass l x := by
        rw [goodTuringTotalMass_def]
        exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (Nat.cast_nonneg _)
      have hprof_le : ((l : ℝ) + 1) * (profileCount (l + 1) x : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast mul_profileCount_le (l + 1) x
      have hGT_le : goodTuringTotalMass l x ≤ 2 * ((l : ℝ) + 1) := by
        rw [goodTuringTotalMass_def, div_mul_eq_mul_div]
        have hdiv := div_le_div₀ hn_pos.le hprof_le zero_lt_one hnl_ge_one; linarith
      have habs : |freqTotalMass l π x - goodTuringTotalMass l x| ≤ 2 * ((l : ℝ) + 1) := by
        rw [abs_le]; have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l; constructor <;> linarith
      have hsq : (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2 ≤ 4 * ((l : ℝ) + 1) ^ 2 := by
        rw [← sq_abs (freqTotalMass l π x - goodTuringTotalMass l x)]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by ring_nf; rfl)
      have h1 : 1 ≤ 2 * ((l : ℝ) + 1) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
      have hpos4 : 0 ≤ 4 * ((l : ℝ) + 1) ^ 2 := by positivity
      calc (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2
        _ ≤ (4 * ((l : ℝ) + 1) ^ 2) * (2 * ((l : ℝ) + 1) / (n : ℝ)) := by nlinarith
        _ = 8 * ((l : ℝ) + 1) ^ 3 / (n : ℝ) := by ring
        _ ≤ (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have : 0 ≤ ((l : ℝ) + 1) ^ 3 := by positivity
          linarith
    calc iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2)
      _ ≤ iidExpect (n := n) π (fun _ ↦ (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ)) :=
          iidExpect_mono hπ hpoint
      _ = (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) := iidExpect_const hπ _

/-- Extended Good–Turing mean-squared error bound valid for all `l < n`. -/
theorem iidExpect_sq_freqTotalMass_sub_goodTuring_le_of_lt {d n : ℕ} {l : ℕ} (hl : l < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤
      goodTuringConstant l / (n : ℝ) := by
  refine (iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_lt hl hπ).trans ?_
  rw [goodTuringConstant_def]
  exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ l + 1) 3])
    (Nat.cast_nonneg n)

/-- Reformulation of `iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_lt` with
`l + 1 ≤ n`. -/
theorem iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_add_one_le {d n : ℕ} {l : ℕ}
    (hl : l + 1 ≤ n) {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤
      (20 * ((l : ℝ) + 1) ^ 3) / (n : ℝ) :=
  iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_lt (Nat.lt_of_succ_le hl) hπ

/-- Reformulation of `iidExpect_sq_freqTotalMass_sub_goodTuring_le_of_lt` with `l + 1 ≤ n`. -/
theorem iidExpect_sq_freqTotalMass_sub_goodTuring_le_of_add_one_le {d n : ℕ} {l : ℕ}
    (hl : l + 1 ≤ n) {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (freqTotalMass l π x - goodTuringTotalMass l x) ^ 2) ≤
      goodTuringConstant l / (n : ℝ) :=
  iidExpect_sq_freqTotalMass_sub_goodTuring_le_of_lt (Nat.lt_of_succ_le hl) hπ

end GoodTuringEstimation

section NonVacuityWitness

/-- Explicit intended-domain joint non-vacuity witness for Theorem II.2:
on `d = 2`, `n = 4`, `l = 0`, non-uniform interior distribution
`π = (1 / 4, 3 / 4)`, and sample `x = (0, 0, 0, 1)` (with symbol `0` appearing `3` times and
symbol `1` appearing `1` time), all hypotheses of `iidExpect_sq_freqTotalMass_sub_goodTuring_le`
hold jointly, `profileCount 0 x = 0`, `profileCount 1 x = 1`, `goodTuringTotalMass 0 x = 1 / 4 > 0`,
and the Good–Turing MSE bound holds with strictly positive samplewise estimator output. -/
theorem exists_intendedDomain_goodTuring_witness :
    let d : ℕ := 2
    let n : ℕ := 4
    let l : ℕ := 0
    let π : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![(1 / 4 : ℝ), 3 / 4]
    let x : Fin n → Fin d := fun k ↦ if k.val < 3 then 0 else 1
    (l : ℝ) < (n : ℝ) / 2 - 1 ∧
      π ∈ probSimplexInt (Fin d) ∧
      π ≠ simplexBarycenter (Fin d) ∧
      profileCount l x = 0 ∧
      profileCount (l + 1) x = 1 ∧
      goodTuringTotalMass l x = 1 / 4 ∧
      0 < goodTuringTotalMass l x ∧
      iidExpect (n := n) π (fun y ↦ (freqTotalMass l π y - goodTuringTotalMass l y) ^ 2) ≤
        goodTuringConstant l / (n : ℝ) := by
  dsimp only
  let π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), 3 / 4]
  let x : Fin 4 → Fin 2 := fun k ↦ if k.val < 3 then 0 else 1
  have hπ_int : π ∈ probSimplexInt (Fin 2) := by
    rw [mem_probSimplexInt_iff, mem_probSimplex_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [π], ?_⟩,
      fun i ↦ by fin_cases i <;> norm_num [π]⟩
    simp [π, Fin.sum_univ_two]; norm_num
  have hπ_prob : π ∈ probSimplex (Fin 2) := probSimplexInt_subset_probSimplex (Fin 2) hπ_int
  have hne : π ≠ simplexBarycenter (Fin 2) := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [π, simplexBarycenter_apply] at h0
  have hl : ((0 : ℕ) : ℝ) < (4 : ℝ) / 2 - 1 := by norm_num
  have hp0 : profileCount 0 x = 0 := by
    rw [profileCount_def, freqSet_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [symbolCount_def]
    fin_cases i <;> decide
  have hp1 : profileCount 1 x = 1 := by
    have hfreq1 : freqSet 1 x = ({1} : Finset (Fin 2)) := by
      ext i
      rw [mem_freqSet_iff, symbolCount_def]
      fin_cases i <;> decide
    rw [profileCount_def, hfreq1, Finset.card_singleton]
  have hgt : goodTuringTotalMass 0 x = 1 / 4 := by
    rw [goodTuringTotalMass_def, hp1]
    norm_num
  have hgt_pos : 0 < goodTuringTotalMass 0 x := by rw [hgt]; norm_num
  exact ⟨hl, hπ_int, hne, hp0, hp1, hgt, hgt_pos,
    iidExpect_sq_freqTotalMass_sub_goodTuring_le hl hπ_prob⟩

end NonVacuityWitness

end Papers.arxiv_2601_08535
