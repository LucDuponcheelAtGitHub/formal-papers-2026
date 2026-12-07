module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.GoodTuring
public import Papers.arxiv_2601_08535.PartialOrderRegret

/-!
# Section III-B & Section VI-F: Two-Level Good–Turing Estimators and Conditional MSE Bound

This module formalizes the two-level Good–Turing estimators of Section III-B (eqs. (22)–(23),
lines 227–231), the conditional sample factorization given
$N_A(X^n) = m$, and the Section VI-F piecewise conditional mean-squared error bound (eq. (51),
lines 581–608) of Haricharan Balasundaram and Andrew Thangaraj,
*"Distribution Estimation with Side Information"* (`arXiv:2601.08535v2`), on the canonical
`EuclideanSpace ℝ (Fin d)` / `Convex.probSimplex (Fin d)` carriers.

## Main declarations (in `Papers.arxiv_2601_08535`)

* `subGoodTuringTotalMass`, `subGoodTuringFreqMass`, `scaledSubGoodTuringTotalMass`,
  `scaledSubGoodTuringFreqMass`, `twoLevelGoodTuringConstant`.
* `subProfileCount_mul_sq_subOracleFreqMass_sub_scaledSubGoodTuringFreqMass_le`,
  `subProfileCount_mul_sq_div_sub_subGoodTuringFreqMass_le`,
  `sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le`.
* `condDist`, `condDist_mem_probSimplex`, `forall_mem_of_sampleProb_condDist_ne_zero`,
  `subSymbolCountVec`, `iidExpect_ite_setCount_eq_mul_condDist`.
* `iidExpect_ite_setCount_eq_sq_le_twenty_of_add_one_le`,
  `iidExpect_ite_setCount_eq_sq_le_of_add_one_le`,
  `sq_div_sub_subGoodTuringTotalMass_le_twenty_of_setCount_le`,
  `sq_div_sub_subGoodTuringTotalMass_le_of_setCount_le`,
  `iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty_add`,
  `iidExpect_sq_div_sub_subGoodTuringTotalMass_le_add`.

## Source correspondence

* `main.tex`, Section III-B (lines 227–231): eqs. (22)–(23).
* `main.tex`, Section VI-F (lines 581–608): samplewise reduction
  (line 585), piecewise conditional Good–Turing bound eq. (51) (lines 591–602),
  and total-probability bound (line 608).

## Formalization notes

* Conditioned on $N_A = m$, the $m$ samples in $A$ are i.i.d. from $\pi|_A$, so $\hat M_l^A$
  estimates $M_l(\pi|_A) = M_l^A / \pi_A$, whereas $\pi_A\,\hat M_l^A$
  (`scaledSubGoodTuringTotalMass`) estimates $M_l^A$ (Section VI-F eq. (51) omits $\pi_A$,
  though Theorem III.6 itself still holds verbatim in `TwoLevelGoodTuring.lean`).
* In the $N_A \le l$ branch of eq. (51), $\le n_A$ holds for $l \ge 1$;
  at $l = 0, n_A = 0$, the error is $1 \le 40 / (n_A + 1) \le 2 c_0 / (n_A + 1)$, so the
  total-probability bound remains valid for all $l \ge 0$.
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

/-! ### 1. Two-Level Good–Turing Estimators and Conditional Distribution -/

section TwoLevelGoodTuringEstimators

/-- Restricted Good–Turing total-mass estimator
$\hat M_l^A(x) = \frac{l + 1}{\max(1, N_A(x) - l)}\,\phi_{l + 1}^A(x)$. -/
noncomputable def subGoodTuringTotalMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (x : Fin n → Fin d) : ℝ :=
  (((l : ℝ) + 1) / ((max 1 (setCount A x - l) : ℕ) : ℝ)) * (subProfileCount A (l + 1) x : ℝ)
/-- Unfolding formula for `subGoodTuringTotalMass`. -/
lemma subGoodTuringTotalMass_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subGoodTuringTotalMass A l x =
      (((l : ℝ) + 1) / ((max 1 (setCount A x - l) : ℕ) : ℝ)) *
        (subProfileCount A (l + 1) x : ℝ) := by rfl
/-- `subGoodTuringTotalMass A l x` is nonnegative. -/
lemma subGoodTuringTotalMass_nonneg {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    0 ≤ subGoodTuringTotalMass A l x := by rw [subGoodTuringTotalMass_def]; positivity
/-- When `setCount A x ≤ l`, `subGoodTuringTotalMass A l x = 0`. -/
lemma subGoodTuringTotalMass_eq_zero_of_setCount_le {d n : ℕ} {A : Finset (Fin d)} {l : ℕ}
    {x : Fin n → Fin d} (hl : setCount A x ≤ l) : subGoodTuringTotalMass A l x = 0 := by
  rw [subGoodTuringTotalMass_def,
    subProfileCount_eq_zero_of_setCount_lt (Nat.lt_succ_of_le hl), Nat.cast_zero, mul_zero]

/-- Restricted Good–Turing frequency-mass estimator
$\hat\pi_l^A(x) = \hat M_l^A(x) / \phi_l^A(x)$. -/
noncomputable def subGoodTuringFreqMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (x : Fin n → Fin d) : ℝ :=
  subGoodTuringTotalMass A l x / (subProfileCount A l x : ℝ)
/-- Unfolding formula for `subGoodTuringFreqMass`. -/
lemma subGoodTuringFreqMass_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subGoodTuringFreqMass A l x =
      subGoodTuringTotalMass A l x / (subProfileCount A l x : ℝ) := by rfl
/-- `subGoodTuringFreqMass A l x` is nonnegative. -/
lemma subGoodTuringFreqMass_nonneg {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    0 ≤ subGoodTuringFreqMass A l x :=
  div_nonneg (subGoodTuringTotalMass_nonneg A l x) (Nat.cast_nonneg _)

/-- Partition-mass-scaled Good–Turing total-mass estimator $\pi_A\,\hat M_l^A(x)$. -/
noncomputable def scaledSubGoodTuringTotalMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  subsetMass π A * subGoodTuringTotalMass A l x
/-- Unfolding formula for `scaledSubGoodTuringTotalMass`. -/
lemma scaledSubGoodTuringTotalMass_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    scaledSubGoodTuringTotalMass A l π x = subsetMass π A * subGoodTuringTotalMass A l x := by rfl

/-- Partition-mass-scaled Good–Turing frequency-mass estimator $\pi_A\,\hat\pi_l^A(x)$. -/
noncomputable def scaledSubGoodTuringFreqMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  subsetMass π A * subGoodTuringFreqMass A l x
/-- Unfolding formula for `scaledSubGoodTuringFreqMass`. -/
lemma scaledSubGoodTuringFreqMass_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    scaledSubGoodTuringFreqMass A l π x = subsetMass π A * subGoodTuringFreqMass A l x := by rfl

/-- Explicit constant $c'_l = 8 l + 2 c_l$ in the two-level Good–Turing MSE bound. -/
def twoLevelGoodTuringConstant (l : ℕ) : ℝ := 8 * (l : ℝ) + 2 * goodTuringConstant l
/-- Unfolding formula for `twoLevelGoodTuringConstant`. -/
lemma twoLevelGoodTuringConstant_def (l : ℕ) :
    twoLevelGoodTuringConstant l = 8 * (l : ℝ) + 2 * goodTuringConstant l := by rfl
/-- `twoLevelGoodTuringConstant l` is strictly positive. -/
lemma twoLevelGoodTuringConstant_pos (l : ℕ) : 0 < twoLevelGoodTuringConstant l := by
  rw [twoLevelGoodTuringConstant_def]; have := goodTuringConstant_pos l; positivity
/-- `twoLevelGoodTuringConstant l` is nonnegative. -/
lemma twoLevelGoodTuringConstant_nonneg (l : ℕ) : 0 ≤ twoLevelGoodTuringConstant l :=
  (twoLevelGoodTuringConstant_pos l).le

private lemma nat_cast_mul_sq_div_sub_div_le (k : ℕ) (u v : ℝ) :
    (k : ℝ) * (u / (k : ℝ) - v / (k : ℝ)) ^ 2 ≤ (u - v) ^ 2 := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero, zero_mul]; positivity
  · have hge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
    have h0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    refine (mul_le_mul_of_nonneg_right
      (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2) (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp [h0]

/-- Samplewise reduction for the scaled estimator:
`subProfileCount A l x * (subOracleFreqMass A l π x - scaledSubGoodTuringFreqMass A l π x) ^ 2 ≤`
`(subFreqTotalMass A l π x - scaledSubGoodTuringTotalMass A l π x) ^ 2`. -/
theorem subProfileCount_mul_sq_subOracleFreqMass_sub_scaledSubGoodTuringFreqMass_le {d n : ℕ}
    (A : Finset (Fin d)) (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    (subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x - scaledSubGoodTuringFreqMass A l π x) ^ 2 ≤
      (subFreqTotalMass A l π x - scaledSubGoodTuringTotalMass A l π x) ^ 2 := by
  rw [subOracleFreqMass_def, scaledSubGoodTuringFreqMass_def, subGoodTuringFreqMass_def,
    scaledSubGoodTuringTotalMass_def, ← mul_div_assoc]
  exact nat_cast_mul_sq_div_sub_div_le _ _ _

/-- Samplewise reduction for the conditional oracle mass:
`subProfileCount A l x * (subOracleFreqMass A l π x / subsetMass π A -`
`subGoodTuringFreqMass A l x) ^ 2 ≤`
`(subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2`. -/
theorem subProfileCount_mul_sq_div_sub_subGoodTuringFreqMass_le {d n : ℕ}
    (A : Finset (Fin d)) (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    (subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x / subsetMass π A - subGoodTuringFreqMass A l x) ^ 2 ≤
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 := by
  rw [subOracleFreqMass_def, subGoodTuringFreqMass_def, div_right_comm]
  exact nat_cast_mul_sq_div_sub_div_le _ _ _

/-- Since `0 ≤ subsetMass π A ≤ 1`,
`(subFreqTotalMass A l π x - scaledSubGoodTuringTotalMass A l π x) ^ 2 ≤`
`(subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2`
whenever `0 < subsetMass π A`. -/
theorem sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le {d n : ℕ}
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (l : ℕ) (x : Fin n → Fin d) :
    (subFreqTotalMass A l π x - scaledSubGoodTuringTotalMass A l π x) ^ 2 ≤
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 := by
  have hfac : subFreqTotalMass A l π x - scaledSubGoodTuringTotalMass A l π x =
      subsetMass π A *
        (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) := by
    rw [scaledSubGoodTuringTotalMass_def, mul_sub, mul_div_cancel₀ _ hπA.ne']
  have hle1 : subsetMass π A ^ 2 ≤ 1 := by
    nlinarith [subsetMass_nonneg hπ A, subsetMass_le_one hπ A]
  rw [hfac, mul_pow]
  nlinarith [sq_nonneg (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x)]

/-- Conditional distribution $\pi|_A(i) = \mathbf{1}_{i \in A}\,\pi_i / \pi_A$ in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def condDist {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) (A : Finset (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ A then π i / subsetMass π A else 0)
/-- Unfolding formula for `condDist`. -/
lemma condDist_def {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) (A : Finset (Fin d)) :
    condDist π A =
      WithLp.toLp 2 (fun i : Fin d ↦ if i ∈ A then π i / subsetMass π A else 0) := by rfl
/-- Coordinate evaluation of `condDist`. -/
@[simp, grind =]
lemma condDist_apply {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) (A : Finset (Fin d)) (i : Fin d) :
    condDist π A i = if i ∈ A then π i / subsetMass π A else 0 := by rfl
/-- For `i ∈ A`, `condDist π A i = π i / subsetMass π A`. -/
lemma condDist_of_mem {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) {A : Finset (Fin d)} {i : Fin d}
    (hi : i ∈ A) : condDist π A i = π i / subsetMass π A := by simp [hi]
/-- For `i ∉ A`, `condDist π A i = 0`. -/
lemma condDist_of_notMem {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) {A : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ A) : condDist π A i = 0 := by simp [hi]
/-- For `i ∈ A` and `0 < subsetMass π A`, `subsetMass π A * condDist π A i = π i`. -/
lemma mul_condDist_of_mem {d : ℕ} {π : EuclideanSpace ℝ (Fin d)} {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {i : Fin d} (hi : i ∈ A) :
    subsetMass π A * condDist π A i = π i := by
  rw [condDist_of_mem π hi, mul_div_cancel₀ _ hπA.ne']
/-- When `π ∈ probSimplex (Fin d)` and `0 < subsetMass π A`,
`condDist π A ∈ probSimplex (Fin d)`. -/
lemma condDist_mem_probSimplex {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)} (hπA : 0 < subsetMass π A) :
    condDist π A ∈ probSimplex (Fin d) := by
  rw [mem_probSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ A
    · rw [condDist_of_mem π hi]; exact div_nonneg (coord_nonneg_of_mem_probSimplex hπ i) hπA.le
    · rw [condDist_of_notMem π hi]
  · simp only [condDist_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sum_div, ← subsetMass_def, div_self hπA.ne']
/-- If `sampleProb (condDist π A) z ≠ 0`, then every coordinate `z k` lies in `A`. -/
lemma forall_mem_of_sampleProb_condDist_ne_zero {d m : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    {A : Finset (Fin d)} {z : Fin m → Fin d} (hz : sampleProb (condDist π A) z ≠ 0) :
    ∀ k : Fin m, z k ∈ A := by
  intro k; by_contra hk; apply hz; rw [sampleProb_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (condDist_of_notMem π hk)

end TwoLevelGoodTuringEstimators

/-! ### 2. Conditional Sample Factorization and Piecewise Conditional MSE Bound -/

section ConditionalGoodTuringBound

/-- Restricted symbol occurrence count vector $c_i^A(x) = \mathbf{1}_{i \in A}\,N_i(x)$. -/
def subSymbolCountVec {d n : ℕ} (A : Finset (Fin d)) (x : Fin n → Fin d) (i : Fin d) : ℕ :=
  if i ∈ A then symbolCount i x else 0
/-- Unfolding formula for `subSymbolCountVec`. -/
lemma subSymbolCountVec_def {d n : ℕ} (A : Finset (Fin d)) (x : Fin n → Fin d) (i : Fin d) :
    subSymbolCountVec A x i = if i ∈ A then symbolCount i x else 0 := by rfl

private lemma symbolCount_cons {d n : ℕ} (i a : Fin d) (y : Fin n → Fin d) :
    symbolCount i (Fin.cons a y) = symbolCount i y + if a = i then 1 else 0 := by
  rw [symbolCount_eq_sum_ite, Fin.sum_univ_succ, ← symbolCount_eq_sum_ite, add_comm]; simp
private lemma setCount_cons {d n : ℕ} (A : Finset (Fin d)) (a : Fin d) (y : Fin n → Fin d) :
    setCount A (Fin.cons a y) = setCount A y + if a ∈ A then 1 else 0 := by
  rw [setCount_eq_sum_ite, Fin.sum_univ_succ, ← setCount_eq_sum_ite, add_comm]; simp
private lemma subSymbolCountVec_cons_of_notMem {d n : ℕ} {A : Finset (Fin d)} {a : Fin d}
    (ha : a ∉ A) (y : Fin n → Fin d) :
    subSymbolCountVec A (Fin.cons a y) = subSymbolCountVec A y := by
  ext i; by_cases hi : i ∈ A
  · simp [subSymbolCountVec_def, hi, symbolCount_cons, show a ≠ i from fun h ↦ ha (h ▸ hi)]
  · simp [subSymbolCountVec_def, hi]
private lemma subSymbolCountVec_cons_of_mem {d n : ℕ} {A : Finset (Fin d)} {a : Fin d}
    (ha : a ∈ A) (y : Fin n → Fin d) :
    subSymbolCountVec A (Fin.cons a y) =
      fun i ↦ subSymbolCountVec A y i + if a = i then 1 else 0 := by
  ext i; by_cases hi : i ∈ A
  · simp [subSymbolCountVec_def, hi, symbolCount_cons]
  · simp [subSymbolCountVec_def, hi, show a ≠ i from fun h ↦ hi (h ▸ ha)]
private lemma sum_pi_split_condDist {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)} (hπA : 0 < subsetMass π A)
    (G : Fin d → ℝ) (c : ℝ) (hc : ∀ a ∉ A, G a = c) :
    (∑ a : Fin d, π a * G a) =
      (1 - subsetMass π A) * c + subsetMass π A * ∑ a : Fin d, condDist π A a * G a := by
  rw [← Finset.sum_add_sum_compl A]
  have hA : (∑ a ∈ A, π a * G a) = subsetMass π A * ∑ a : Fin d, condDist π A a * G a := by
    rw [← Finset.sum_add_sum_compl A (f := fun a ↦ condDist π A a * G a)]
    have hcompl0 : (∑ a ∈ Aᶜ, condDist π A a * G a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [condDist_of_notMem π (Finset.mem_compl.mp ha), zero_mul]
    rw [hcompl0, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [← mul_assoc, mul_condDist_of_mem hπA ha]
  have hAc : (∑ a ∈ Aᶜ, π a * G a) = (1 - subsetMass π A) * c := by
    have h1 : (∑ a ∈ Aᶜ, π a * G a) = (∑ a ∈ Aᶜ, π a) * c := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [hc a (Finset.mem_compl.mp ha)]
    rw [h1, ← subsetMass_def, show subsetMass π Aᶜ = 1 - subsetMass π A by
      linarith [subsetMass_add_compl hπ A]]
  linarith
private lemma iidExpect_condDist_subSymbolCountVec_succ {d m : ℕ}
    (π : EuclideanSpace ℝ (Fin d)) (A : Finset (Fin d)) (Φ : (Fin d → ℕ) → ℝ) :
    iidExpect (n := m + 1) (condDist π A) (fun z ↦ Φ (subSymbolCountVec A z)) =
      iidExpect (n := m) (condDist π A) (fun z ↦
        ∑ a : Fin d, condDist π A a *
          Φ (fun i ↦ subSymbolCountVec A z i + if a = i then 1 else 0)) := by
  rw [iidExpect_succ]
  refine congrArg (iidExpect (condDist π A)) (funext fun z ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
  by_cases ha : a ∈ A
  · rw [subSymbolCountVec_cons_of_mem ha]
  · rw [condDist_of_notMem π ha, zero_mul, zero_mul]

/-- **Conditional Sample Factorization Given `setCount A x = m`**: for any function `Φ` of
`subSymbolCountVec A x`,
`iidExpect π (fun x ↦ if setCount A x = m then Φ (subSymbolCountVec A x) else 0) =`
`iidExpect π (fun x ↦ if setCount A x = m then 1 else 0) *`
`iidExpect (condDist π A) (fun z ↦ Φ (subSymbolCountVec A z))`. -/
theorem iidExpect_ite_setCount_eq_mul_condDist {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)} (hπA : 0 < subsetMass π A) (m : ℕ)
    (Φ : (Fin d → ℕ) → ℝ) :
    iidExpect (n := n) π (fun x ↦ if setCount A x = m then Φ (subSymbolCountVec A x) else 0) =
      iidExpect (n := n) π (fun x ↦ if setCount A x = m then (1 : ℝ) else 0) *
        iidExpect (n := m) (condDist π A) (fun z ↦ Φ (subSymbolCountVec A z)) := by
  induction n generalizing m Φ with
  | zero =>
    have hset0 : ∀ x : Fin 0 → Fin d, setCount A x = 0 := fun x ↦ by simp [setCount_eq_sum_ite]
    have hvec0 : ∀ x : Fin 0 → Fin d, subSymbolCountVec A x = fun _ ↦ 0 := fun x ↦ by
      ext i; simp [subSymbolCountVec_def, symbolCount_eq_sum_ite]
    cases m with
    | zero =>
      simp_rw [hset0, hvec0, ite_true, iidExpect_const hπ,
        iidExpect_const (condDist_mem_probSimplex hπ hπA), one_mul]
    | succ m =>
      have h0 : (fun x : Fin 0 → Fin d ↦
          if setCount A x = m + 1 then Φ (subSymbolCountVec A x) else 0) = fun _ ↦ 0 :=
        funext fun x ↦ by simp [hset0 x]
      have h1 : (fun x : Fin 0 → Fin d ↦ if setCount A x = m + 1 then (1 : ℝ) else 0) =
          fun _ ↦ 0 := funext fun x ↦ by simp [hset0 x]
      rw [h0, h1, iidExpect_zero, zero_mul]
  | succ n ih =>
    cases m with
    | zero =>
      have hstep : ∀ Φ₀ : (Fin d → ℕ) → ℝ, iidExpect (n := n + 1) π
            (fun x ↦ if setCount A x = 0 then Φ₀ (subSymbolCountVec A x) else 0) =
          (1 - subsetMass π A) * iidExpect (n := n) π
            (fun y ↦ if setCount A y = 0 then Φ₀ (subSymbolCountVec A y) else 0) := fun Φ₀ ↦ by
        rw [iidExpect_succ, ← iidExpect_const_mul]
        refine congrArg (iidExpect π) (funext fun y ↦ ?_)
        have hsum := sum_pi_split_condDist hπ hπA
          (fun a ↦ if setCount A (Fin.cons a y) = 0 then
            Φ₀ (subSymbolCountVec A (Fin.cons a y)) else 0)
          (if setCount A y = 0 then Φ₀ (subSymbolCountVec A y) else 0)
          (fun a ha ↦ by simp [setCount_cons, ha, subSymbolCountVec_cons_of_notMem ha])
        have hA0 : (∑ a : Fin d, condDist π A a * (if setCount A (Fin.cons a y) = 0 then
            Φ₀ (subSymbolCountVec A (Fin.cons a y)) else 0)) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by by_cases ha : a ∈ A <;> simp [setCount_cons, ha]
        rw [hsum, hA0, mul_zero, add_zero]
      rw [hstep Φ, hstep (fun _ ↦ 1), ih 0 Φ, mul_assoc]
    | succ m =>
      let Φ' : (Fin d → ℕ) → ℝ := fun c ↦
        ∑ a : Fin d, condDist π A a * Φ (fun i ↦ c i + if a = i then 1 else 0)
      have hstep : ∀ Ψ : (Fin d → ℕ) → ℝ, iidExpect (n := n + 1) π
            (fun x ↦ if setCount A x = m + 1 then Ψ (subSymbolCountVec A x) else 0) =
          (1 - subsetMass π A) * iidExpect (n := n) π
            (fun y ↦ if setCount A y = m + 1 then Ψ (subSymbolCountVec A y) else 0) +
          subsetMass π A * iidExpect (n := n) π (fun y ↦ if setCount A y = m then
            (∑ a : Fin d, condDist π A a *
              Ψ (fun i ↦ subSymbolCountVec A y i + if a = i then 1 else 0)) else 0) := fun Ψ ↦ by
          rw [iidExpect_succ, ← iidExpect_const_mul, ← iidExpect_const_mul, ← iidExpect_add]
          refine congrArg (iidExpect π) (funext fun y ↦ ?_)
          rw [sum_pi_split_condDist hπ hπA
            (fun a ↦ if setCount A (Fin.cons a y) = m + 1 then
              Ψ (subSymbolCountVec A (Fin.cons a y)) else 0)
            (if setCount A y = m + 1 then Ψ (subSymbolCountVec A y) else 0)
            (fun a ha ↦ by simp [setCount_cons, ha, subSymbolCountVec_cons_of_notMem ha])]
          congr 2; by_cases hm : setCount A y = m
          · simp only [hm, ite_true]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            exact if ha : a ∈ A then by
              simp [setCount_cons, ha, hm, subSymbolCountVec_cons_of_mem ha]
            else by simp [ha]
          · simp only [hm, ite_false]; refine Finset.sum_eq_zero fun a _ ↦ ?_
            exact if ha : a ∈ A then by simp [setCount_cons, ha, hm] else by simp [ha]
      have h1_sum : (∑ a : Fin d, condDist π A a * (1 : ℝ)) = 1 := by
        simpa using sum_eq_one_of_mem_probSimplex (condDist_mem_probSimplex hπ hπA)
      have hstep1 := hstep (fun _ ↦ (1 : ℝ)); simp_rw [h1_sum] at hstep1
      rw [hstep Φ, hstep1, ih (m + 1) Φ, ih m Φ',
        iidExpect_condDist_subSymbolCountVec_succ π A Φ]; ring

private lemma subFreqTotalMass_eq_of_subSymbolCountVec {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    subFreqTotalMass A l π x = ∑ i ∈ A, if subSymbolCountVec A x i = l then π i else 0 := by
  rw [subFreqTotalMass_def, subFreqSet_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [subSymbolCountVec_def, hi]
private lemma subProfileCount_eq_of_subSymbolCountVec {d n : ℕ} (A : Finset (Fin d)) (m : ℕ)
    (x : Fin n → Fin d) :
    subProfileCount A m x = (A.filter fun i ↦ subSymbolCountVec A x i = m).card := by
  rw [subProfileCount_def, subFreqSet_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
  exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ by simp [subSymbolCountVec_def, hi])
private lemma setCount_eq_of_subSymbolCountVec {d n : ℕ} (A : Finset (Fin d)) (x : Fin n → Fin d) :
    setCount A x = ∑ i ∈ A, subSymbolCountVec A x i := by
  rw [setCount_eq_sum_symbolCount]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [subSymbolCountVec_def, hi]
private lemma subGoodTuringTotalMass_eq_of_subSymbolCountVec {d n : ℕ} (A : Finset (Fin d))
    (l : ℕ) (x : Fin n → Fin d) :
    subGoodTuringTotalMass A l x =
      (((l : ℝ) + 1) / ((max 1 ((∑ i ∈ A, subSymbolCountVec A x i) - l) : ℕ) : ℝ)) *
        ((A.filter fun i ↦ subSymbolCountVec A x i = l + 1).card : ℝ) := by
  rw [subGoodTuringTotalMass_def, setCount_eq_of_subSymbolCountVec,
    subProfileCount_eq_of_subSymbolCountVec]

/-- On any sample `z : Fin m → Fin d`,
`subFreqTotalMass A l π z / subsetMass π A = freqTotalMass l (condDist π A) z`. -/
lemma subFreqTotalMass_div_subsetMass_eq_freqTotalMass_condDist {d m : ℕ} (A : Finset (Fin d))
    (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (z : Fin m → Fin d) :
    subFreqTotalMass A l π z / subsetMass π A = freqTotalMass l (condDist π A) z := by
  rw [subFreqTotalMass_def, freqTotalMass_def, Finset.sum_div, subFreqSet_def,
    ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ A <;> simp [hi]

/-- If all coordinates of `z : Fin m → Fin d` lie in `A` and `l + 1 ≤ m`, then
`subGoodTuringTotalMass A l z = goodTuringTotalMass l z`. -/
lemma subGoodTuringTotalMass_eq_goodTuringTotalMass_of_forall_mem {d m : ℕ} {A : Finset (Fin d)}
    {l : ℕ} (hl : l + 1 ≤ m) {z : Fin m → Fin d} (hz : ∀ k : Fin m, z k ∈ A) :
    subGoodTuringTotalMass A l z = goodTuringTotalMass l z := by
  have hset : setCount A z = m := by rw [setCount_eq_sum_ite]; simp [hz]
  have hmax : ((max 1 (m - l) : ℕ) : ℝ) = (m : ℝ) - (l : ℝ) := by
    rw [Nat.max_eq_right (Nat.le_sub_of_add_le' hl), Nat.cast_sub (by omega)]
  have hprof : subProfileCount A (l + 1) z = profileCount (l + 1) z := by
    rw [subProfileCount_def, profileCount_def, subFreqSet_def, Finset.inter_eq_left.mpr ?_]
    intro i hi; rw [mem_freqSet_iff] at hi; by_contra hiA
    have h0 : symbolCount i z = 0 := by
      rw [symbolCount_eq_sum_ite]; exact Finset.sum_eq_zero fun k _ ↦ by
        simp [show z k ≠ i from fun h ↦ hiA (h ▸ hz k)]
    omega
  rw [subGoodTuringTotalMass_def, goodTuringTotalMass_def, hset, hmax, hprof]

/-- Sharp conditional Good–Turing MSE bound for `l + 1 ≤ m` with constant `20 * (l + 1) ^ 3`. -/
theorem iidExpect_ite_setCount_eq_sq_le_twenty_of_add_one_le {d n : ℕ}
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {l m : ℕ} (hl : l + 1 ≤ m) :
    iidExpect (n := n) π (fun x ↦ if setCount A x = m then
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 else 0) ≤
      (2 * (20 * ((l : ℝ) + 1) ^ 3) / ((m : ℝ) + 1)) *
        iidExpect (n := n) π (fun x ↦ if setCount A x = m then (1 : ℝ) else 0) := by
  let Φ : (Fin d → ℕ) → ℝ := fun c ↦
    ((∑ i ∈ A, if c i = l then π i else 0) / subsetMass π A -
      (((l : ℝ) + 1) / ((max 1 ((∑ i ∈ A, c i) - l) : ℕ) : ℝ)) *
        ((A.filter fun i ↦ c i = l + 1).card : ℝ)) ^ 2
  have hΦ : ∀ {k : ℕ} (x : Fin k → Fin d),
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 =
        Φ (subSymbolCountVec A x) := fun x ↦ by
    dsimp [Φ]; rw [← subFreqTotalMass_eq_of_subSymbolCountVec,
      ← subGoodTuringTotalMass_eq_of_subSymbolCountVec]
  simp_rw [hΦ]; rw [iidExpect_ite_setCount_eq_mul_condDist hπ hπA m Φ, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (iidExpect_nonneg hπ fun x ↦ by split_ifs <;> norm_num)
  simp_rw [← hΦ]
  have hcond_eq : iidExpect (n := m) (condDist π A) (fun z ↦
        (subFreqTotalMass A l π z / subsetMass π A - subGoodTuringTotalMass A l z) ^ 2) =
      iidExpect (n := m) (condDist π A) (fun z ↦
        (freqTotalMass l (condDist π A) z - goodTuringTotalMass l z) ^ 2) := by
    rw [iidExpect_def, iidExpect_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : sampleProb (condDist π A) z = 0
    · simp [hz]
    · rw [subFreqTotalMass_div_subsetMass_eq_freqTotalMass_condDist,
        subGoodTuringTotalMass_eq_goodTuringTotalMass_of_forall_mem hl
          (forall_mem_of_sampleProb_condDist_ne_zero hz)]
  rw [hcond_eq]
  refine (iidExpect_sq_freqTotalMass_sub_goodTuring_le_twenty_of_add_one_le hl
    (condDist_mem_probSimplex hπ hπA)).trans ?_
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  rw [div_le_div_iff₀ hm_pos hm1_pos]; nlinarith [show (0 : ℝ) ≤ 20 * ((l : ℝ) + 1) ^ 3 by
    positivity]

/-- Conditional Good–Turing MSE bound for `l + 1 ≤ m`:
`iidExpect π (fun x ↦ if setCount A x = m then`
`(subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 else 0) ≤`
`(2 * goodTuringConstant l / (m + 1)) * iidExpect π (fun x ↦ if setCount A x = m then 1 else 0)`. -/
theorem iidExpect_ite_setCount_eq_sq_le_of_add_one_le {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)} (hπA : 0 < subsetMass π A) {l m : ℕ}
    (hl : l + 1 ≤ m) :
    iidExpect (n := n) π (fun x ↦ if setCount A x = m then
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 else 0) ≤
      (2 * goodTuringConstant l / ((m : ℝ) + 1)) *
        iidExpect (n := n) π (fun x ↦ if setCount A x = m then (1 : ℝ) else 0) := by
  refine (iidExpect_ite_setCount_eq_sq_le_twenty_of_add_one_le hπ hπA hl).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (iidExpect_nonneg hπ fun x ↦ by split_ifs <;> norm_num)
  rw [goodTuringConstant_def]
  exact div_le_div_of_nonneg_right
    (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1) 3]) (by positivity)

/-- Sharp pointwise bound on `setCount A x ≤ l` with constant `20 * (l + 1) ^ 3`. -/
lemma sq_div_sub_subGoodTuringTotalMass_le_twenty_of_setCount_le {d n : ℕ}
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {l : ℕ} {x : Fin n → Fin d} (hl : setCount A x ≤ l) :
    (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 ≤
      (l : ℝ) + 2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1) := by
  rw [subGoodTuringTotalMass_eq_zero_of_setCount_le hl, sub_zero]
  have h0 := div_nonneg (subFreqTotalMass_nonneg hπ A l x) hπA.le
  have h1 := (div_le_one hπA).mpr (subFreqTotalMass_le_subsetMass hπ A l x)
  have hsq1 : (subFreqTotalMass A l π x / subsetMass π A) ^ 2 ≤ 1 := by nlinarith
  have hterm_nonneg : 0 ≤ 2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1) := by
    positivity
  cases l with
  | zero => rw [Nat.eq_zero_of_le_zero hl, Nat.cast_zero, zero_add, zero_add, div_one]; linarith
  | succ l => linarith [show (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos l]

/-- Pointwise bound on the event `setCount A x ≤ l`:
`(subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 ≤`
`l + 2 * goodTuringConstant l / (setCount A x + 1)`. -/
lemma sq_div_sub_subGoodTuringTotalMass_le_of_setCount_le {d n : ℕ}
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {l : ℕ} {x : Fin n → Fin d} (hl : setCount A x ≤ l) :
    (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 ≤
      (l : ℝ) + 2 * goodTuringConstant l / ((setCount A x : ℝ) + 1) := by
  refine (sq_div_sub_subGoodTuringTotalMass_le_twenty_of_setCount_le hπ hπA hl).trans ?_
  rw [goodTuringConstant_def]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1) 3]) (by positivity)) _

/-- Sharp total-probability MSE upper bound with constant `20 * (l + 1) ^ 3`. -/
theorem iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty_add {d n : ℕ}
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (l : ℕ) :
    iidExpect (n := n) π (fun x ↦
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2) ≤
      (l : ℝ) * iidExpect (n := n) π (fun x ↦ if setCount A x ≤ l then (1 : ℝ) else 0) +
        iidExpect (n := n) π
          (fun x ↦ 2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1)) := by
  let err : (Fin n → Fin d) → ℝ := fun x ↦
    (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2
  have hdecomp : ∀ g : (Fin n → Fin d) → ℝ, iidExpect π g = ∑ m ∈ Finset.range (n + 1),
      iidExpect π (fun x ↦ if setCount A x = m then g x else 0) := fun g ↦ by
    rw [← iidExpect_sum]; refine congrArg (iidExpect π) (funext fun x ↦ ?_)
    have hmem : setCount A x ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (setCount_le A x))
    rw [Finset.sum_eq_single (setCount A x) (fun m _ hne ↦ by simp [hne.symm])
      (fun h ↦ absurd hmem h)]; simp
  rw [hdecomp err, ← iidExpect_const_mul, ← iidExpect_add,
    hdecomp (fun x ↦ (l : ℝ) * (if setCount A x ≤ l then (1 : ℝ) else 0) +
      2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1))]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hml : m ≤ l
  · refine iidExpect_mono hπ fun x ↦ ?_
    by_cases hxm : setCount A x = m
    · have hle := sq_div_sub_subGoodTuringTotalMass_le_twenty_of_setCount_le hπ hπA (hxm ▸ hml)
      rw [hxm] at hle; simpa [err, hxm, hml] using hle
    · simp [hxm]
  · have hl1 : l + 1 ≤ m := by omega
    have hRHS : iidExpect (n := n) π (fun x ↦ if setCount A x = m then
        (l : ℝ) * (if setCount A x ≤ l then (1 : ℝ) else 0) +
          2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1) else 0) =
        (2 * (20 * ((l : ℝ) + 1) ^ 3) / ((m : ℝ) + 1)) *
          iidExpect (n := n) π (fun x ↦ if setCount A x = m then (1 : ℝ) else 0) := by
      rw [← iidExpect_const_mul]; refine congrArg (iidExpect π) (funext fun x ↦ ?_)
      by_cases hxm : setCount A x = m <;> simp [hxm, hml]
    rw [hRHS]; exact iidExpect_ite_setCount_eq_sq_le_twenty_of_add_one_le hπ hπA hl1

/-- Total-probability MSE upper bound:
`iidExpect π (fun x ↦ (subFreqTotalMass A l π x / subsetMass π A -`
`subGoodTuringTotalMass A l x) ^ 2) ≤ l * iidExpect π (fun x ↦ if setCount A x ≤ l then 1 else 0)`
`+ iidExpect π (fun x ↦ 2 * goodTuringConstant l / (setCount A x + 1))`. -/
theorem iidExpect_sq_div_sub_subGoodTuringTotalMass_le_add {d n : ℕ}
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (l : ℕ) :
    iidExpect (n := n) π (fun x ↦
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2) ≤
      (l : ℝ) * iidExpect (n := n) π (fun x ↦ if setCount A x ≤ l then (1 : ℝ) else 0) +
        iidExpect (n := n) π (fun x ↦ 2 * goodTuringConstant l / ((setCount A x : ℝ) + 1)) := by
  refine (iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty_add hπ hπA l).trans ?_
  refine add_le_add_right (iidExpect_mono hπ fun x ↦ ?_) _
  rw [goodTuringConstant_def]
  exact div_le_div_of_nonneg_right
    (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1) 3]) (by positivity)

end ConditionalGoodTuringBound

end Papers.arxiv_2601_08535
