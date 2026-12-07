module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.TwoLevelConditional

/-!
# Section III-B & Section VI-F: Two-Level Good–Turing Error Bound and Expected Gain

This module formalizes the binomial inverse-moment and lower-tail bounds of Section VI-F
(lines 608–616), Theorem III.6 (eq. (24), lines 234–241), and
the two-level expected regret lower bound and expected oracle gain of Section III-B (eqs.
(25)–(26), lines 247–257) of Haricharan Balasundaram and Andrew
Thangaraj, *"Distribution Estimation with Side Information"* (`arXiv:2601.08535v2`), on the
canonical `EuclideanSpace ℝ (Fin d)` / `Convex.probSimplex (Fin d)` carriers.

## Main declarations (in `Papers.arxiv_2601_08535`)

* `setCountExcept`, `setCountExcept_def`, `setCountExcept_update_self`,
  `setCount_eq_setCountExcept_add`.
* `iidExpect_setCount_eq_zero`, `iidExpect_one_div_setCount_add_one`,
  `iidExpect_one_div_setCount_add_one_le`, `iidExpect_sq_setCount_sub`,
  `iidExpect_setCount_le_le`.
* `iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty`,
  `iidExpect_sq_div_sub_subGoodTuringTotalMass_le`,
  `iidExpect_sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le`,
  `subProfileCount_mul_sq_subOracleFreqMass_le`,
  `iidExpect_sum_subFreqSet_sq_le`,
  `iidExpect_subProfileCount_mul_sq_subOracleFreqMass_sub_subGoodTuringFreqMass_le`,
  `iidExpect_twoLevel_goodTuring_error_le`,
  `iidExpect_twoLevel_scaledGoodTuring_error_le`,
  `iidExpect_twoLevel_conditionalGoodTuring_error_le`,
  `exists_counterexample_unscaled_subGoodTuring`.
* `twoLevelExpectedGain`, `twoLevelExpectedGain_def`, `twoLevelExpectedGain_nonneg`,
  `iidExpect_naturalFreqLoss_sub_twoLevelFreqLoss_ge`,
  `iidExpect_naturalFreqLoss_sub_twoLevelFreqLoss_scaled_ge`.

## Source correspondence

* `main.tex`, Section III-B (lines 234–241): Theorem III.6
  (eq. (24)).
* `main.tex`, Section III-B (lines 247–257): eqs. (25)–(26).
* `main.tex`, Section VI-F (lines 608–616): binomial
  inverse-moment identity and lower-tail bound.

## Formalization notes

* **Section VI-F eq. (51) vs. verbatim Theorem III.6**: Conditioned on
  $N_A = n_A$, samples in $A$ are drawn i.i.d. from $\pi|_A = (\pi_i / \pi_A)_{i \in A}$, so
  $\hat M_l^A$ estimates $M_l^A / \pi_A$ rather than $M_l^A$ (shown by the samplewise
  counterexample `exists_counterexample_unscaled_subGoodTuring` on $\pi = (1/8, 1/8, 3/4)$ at
  $n = 1$, $A = \{0, 1\}$, $x = (0)$, and the conditional MSE counterexamples in
  `TwoLevelSynthetic.lean`). Nevertheless, **Theorem III.6 itself (eq. (24))
  and eq. (25) hold verbatim** for the unscaled eqs. (22)–(23) estimator
  $\hat\pi_l^A, \hat\pi_l^B$ (`subGoodTuringFreqMass`): we prove
  `iidExpect_twoLevel_goodTuring_error_le` and `iidExpect_naturalFreqLoss_sub_twoLevelFreqLoss_ge`
  with $c_l = 60(l+1)^3$ and $c'_l = 8l + 2 c_l$ by decomposing
  $\pi_l^{(\mathrm{or}), A} - \hat\pi_l^A$ around $\pi_l^{(\mathrm{or}), A}/\pi_A$ and bounding
  the $\pi_A$-shift via Cauchy–Schwarz and the binomial recurrence
  (`sub_mul_pi_mul_iidExpect_symbolCount_eq`), alongside the $\pi_A$-scaled and conditional forms.
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

/-! ### 1. Binomial Inverse-Moment and Lower-Tail Bounds -/

section BinomialSubsetBounds

/-- Leave-one-out subset occurrence count $N_{A, -k}(x) = \sum_{m \ne k} \mathbf{1}_{x_m \in A}$. -/
def setCountExcept {d n : ℕ} (k : Fin n) (A : Finset (Fin d)) (x : Fin n → Fin d) : ℕ :=
  ((Finset.univ.erase k).filter fun m : Fin n ↦ x m ∈ A).card

/-- Unfolding formula for `setCountExcept`. -/
lemma setCountExcept_def {d n : ℕ} (k : Fin n) (A : Finset (Fin d)) (x : Fin n → Fin d) :
    setCountExcept k A x = ((Finset.univ.erase k).filter fun m : Fin n ↦ x m ∈ A).card := by rfl

/-- `setCountExcept k A` does not depend on coordinate `k`. -/
lemma setCountExcept_update_self {d n : ℕ} (k : Fin n) (A : Finset (Fin d)) (x : Fin n → Fin d)
    (a : Fin d) : setCountExcept k A (Function.update x k a) = setCountExcept k A x := by
  simp only [setCountExcept_def]; congr 1
  exact Finset.filter_congr fun m hm ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- Decomposition `setCount A x = setCountExcept k A x + if x k ∈ A then 1 else 0`. -/
lemma setCount_eq_setCountExcept_add {d n : ℕ} (k : Fin n) (A : Finset (Fin d))
    (x : Fin n → Fin d) :
    setCount A x = setCountExcept k A x + if x k ∈ A then 1 else 0 := by
  conv_lhs => rw [setCount_def, ← Finset.insert_erase (Finset.mem_univ k), Finset.filter_insert]
  rw [setCountExcept_def]; split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), add_comm]
  · rw [add_zero]

private lemma setCount_cons {d n : ℕ} (A : Finset (Fin d)) (a : Fin d) (y : Fin n → Fin d) :
    setCount A (Fin.cons a y) = setCount A y + if a ∈ A then 1 else 0 := by
  rw [setCount_eq_sum_ite, Fin.sum_univ_succ, ← setCount_eq_sum_ite, add_comm]; simp

private lemma setCountExcept_zero_cons {d n : ℕ} (A : Finset (Fin d)) (a : Fin d)
    (x : Fin n → Fin d) :
    setCountExcept (0 : Fin (n + 1)) A (Fin.cons a x) = setCount A x := by
  have h := setCount_eq_setCountExcept_add (0 : Fin (n + 1)) A (Fin.cons a x)
  have hcons := setCount_cons A a x; simp only [Fin.cons_zero] at h; omega

private lemma setCountExcept_comp_equiv {d n : ℕ} (σ : Fin n ≃ Fin n) (k : Fin n)
    (A : Finset (Fin d)) (y : Fin n → Fin d) :
    setCountExcept k A (y ∘ σ) = setCountExcept (σ k) A y := by
  rw [setCountExcept_def, setCountExcept_def, ← Finset.card_map σ.toEmbedding]
  congr 1; ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    Equiv.coe_toEmbedding, Function.comp_apply]
  refine ⟨by rintro ⟨m, ⟨hmk, hmA⟩, rfl⟩; exact ⟨σ.injective.ne hmk, hmA⟩,
    fun ⟨hj, hjA⟩ ↦ ⟨σ.symm j,
      ⟨fun h ↦ hj (by rw [← h, σ.apply_symm_apply]), by simpa using hjA⟩,
      σ.apply_symm_apply j⟩⟩

private lemma sampleProb_comp_equiv {d n : ℕ} (σ : Fin n ≃ Fin n)
    (π : EuclideanSpace ℝ (Fin d)) (y : Fin n → Fin d) :
    sampleProb π (y ∘ σ) = sampleProb π y := by
  rw [sampleProb_eq_prod, sampleProb_eq_prod]; exact σ.prod_comp (fun j ↦ π (y j))

private lemma iidExpect_setCountExcept_eq {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (k : Fin (n + 1)) (A : Finset (Fin d)) (g : ℕ → ℝ) :
    iidExpect (n := n + 1) π (fun y ↦ g (setCountExcept k A y)) =
      iidExpect (n := n) π (fun x ↦ g (setCount A x)) := by
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap k 0
  have hswap : iidExpect (n := n + 1) π (fun y ↦ g (setCountExcept k A y)) =
      iidExpect (n := n + 1) π (fun y ↦ g (setCountExcept 0 A y)) := by
    rw [iidExpect_def, iidExpect_def,
      ← (Equiv.piCongrLeft' (fun _ : Fin (n + 1) ↦ Fin d) σ).sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change sampleProb π (y ∘ σ) * g (setCountExcept k A (y ∘ σ)) =
      sampleProb π y * g (setCountExcept 0 A y)
    rw [sampleProb_comp_equiv, setCountExcept_comp_equiv]; simp [σ]
  rw [hswap, iidExpect_succ]; refine congrArg (iidExpect π) (funext fun x ↦ ?_)
  simp_rw [setCountExcept_zero_cons, ← Finset.sum_mul, sum_eq_one_of_mem_probSimplex hπ, one_mul]

/-- Exact zero-count probability $\mathbb{P}_\pi(N_A(X^n) = 0) = (1 - \pi_A)^n$. -/
lemma iidExpect_setCount_eq_zero {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) :
    iidExpect (n := n) π (fun x ↦ if setCount A x = 0 then (1 : ℝ) else 0) =
      (1 - subsetMass π A) ^ n := by
  induction n with
  | zero =>
    have h0 : (fun x : Fin 0 → Fin d ↦ if setCount A x = 0 then (1 : ℝ) else 0) = fun _ ↦ 1 :=
      funext fun x ↦ by simp [setCount_eq_sum_ite]
    rw [h0, iidExpect_const hπ, pow_zero]
  | succ n ih =>
    rw [iidExpect_succ, pow_succ', ← ih, ← iidExpect_const_mul]
    refine congrArg (iidExpect π) (funext fun y ↦ ?_)
    by_cases hy : setCount A y = 0
    · simp_rw [setCount_cons, hy, zero_add]
      have h1 : (∑ a : Fin d, π a * if (if a ∈ A then 1 else 0) = 0 then (1 : ℝ) else 0) =
          ∑ a ∈ Aᶜ, π a := by
        rw [← Finset.sum_add_sum_compl A]
        have hA0 : (∑ a ∈ A, π a * if (if a ∈ A then 1 else 0) = 0 then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by simp [ha]
        have hAc : (∑ a ∈ Aᶜ, π a * if (if a ∈ A then 1 else 0) = 0 then (1 : ℝ) else 0) =
            ∑ a ∈ Aᶜ, π a := Finset.sum_congr rfl fun a ha ↦ by simp [Finset.mem_compl.mp ha]
        rw [hA0, hAc, zero_add]
      rw [ite_true, mul_one, h1, ← subsetMass_def]; linarith [subsetMass_add_compl hπ A]
    · simp only [hy, ite_false, mul_zero]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : setCount A (Fin.cons a y) ≠ 0 := by rw [setCount_cons]; omega
      simp [hne]

/-- Exact binomial inverse-moment identity: for `π ∈ probSimplex (Fin d)` and
`0 < subsetMass π A`,
$\mathbb{E}_\pi[(N_A(X^n) + 1)^{-1}] = (1 - (1 - \pi_A)^{n + 1}) / ((n + 1)\,\pi_A)$. -/
theorem iidExpect_one_div_setCount_add_one {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)} (hπA : 0 < subsetMass π A) :
    iidExpect (n := n) π (fun x ↦ 1 / ((setCount A x : ℝ) + 1)) =
      (1 - (1 - subsetMass π A) ^ (n + 1)) / (((n : ℝ) + 1) * subsetMass π A) := by
  have hdenom : ((n : ℝ) + 1) * subsetMass π A ≠ 0 := mul_ne_zero (by positivity) hπA.ne'
  rw [eq_div_iff hdenom]
  have hpoint : ∀ y : Fin (n + 1) → Fin d,
      (∑ k : Fin (n + 1),
        (if y k ∈ A then (1 : ℝ) else 0) * (1 / ((setCountExcept k A y : ℝ) + 1))) =
      1 - if setCount A y = 0 then (1 : ℝ) else 0 := fun y ↦ by
    have hterm : ∀ k : Fin (n + 1),
        (if y k ∈ A then (1 : ℝ) else 0) * (1 / ((setCountExcept k A y : ℝ) + 1)) =
          (if y k ∈ A then (1 : ℝ) else 0) * (1 / (setCount A y : ℝ)) := fun k ↦ by
      by_cases hk : y k ∈ A
      · have hset := setCount_eq_setCountExcept_add k A y
        simp only [hk, ite_true] at hset ⊢; rw [hset]; push_cast; rfl
      · simp [hk]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum_k : (∑ k : Fin (n + 1), if y k ∈ A then (1 : ℝ) else 0) = (setCount A y : ℝ) := by
      simp [setCount_eq_sum_ite]
    rw [hsum_k]; by_cases h0 : setCount A y = 0 <;> simp [h0]
  have hLHS : iidExpect (n := n + 1) π (fun y ↦
        ∑ k : Fin (n + 1),
          (if y k ∈ A then (1 : ℝ) else 0) * (1 / ((setCountExcept k A y : ℝ) + 1))) =
      iidExpect (n := n) π (fun x ↦ 1 / ((setCount A x : ℝ) + 1)) *
        (((n : ℝ) + 1) * subsetMass π A) := by
    rw [iidExpect_sum]
    have hcoord : ∀ k : Fin (n + 1),
        iidExpect (n := n + 1) π (fun y ↦
          (if y k ∈ A then (1 : ℝ) else 0) * (1 / ((setCountExcept k A y : ℝ) + 1))) =
        subsetMass π A * iidExpect (n := n) π (fun x ↦ 1 / ((setCount A x : ℝ) + 1)) := fun k ↦ by
      have hfac := iidExpect_mul_of_update_eq hπ k (fun a ↦ if a ∈ A then (1 : ℝ) else 0)
        (g := fun y ↦ 1 / ((setCountExcept k A y : ℝ) + 1))
        (fun y a ↦ by simp [setCountExcept_update_self])
      have hsum_a : (∑ a : Fin d, π a * if a ∈ A then (1 : ℝ) else 0) = subsetMass π A := by
        rw [subsetMass_def]; simp
      rw [hfac, hsum_a, iidExpect_setCountExcept_eq hπ k A (fun m ↦ 1 / ((m : ℝ) + 1))]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; ring
  have hRHS : iidExpect (n := n + 1) π (fun y ↦ 1 - if setCount A y = 0 then (1 : ℝ) else 0) =
      1 - (1 - subsetMass π A) ^ (n + 1) := by
    rw [iidExpect_sub, iidExpect_const hπ, iidExpect_setCount_eq_zero hπ A]
  rw [← hLHS, ← hRHS]; exact congrArg (iidExpect π) (funext hpoint)

/-- Binomial inverse-moment upper bound $\mathbb{E}_\pi[(N_A(X^n) + 1)^{-1}] \le (n\,\pi_A)^{-1}$
for `0 < n` and `0 < subsetMass π A`. -/
theorem iidExpect_one_div_setCount_add_one_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) :
    iidExpect (n := n) π (fun x ↦ 1 / ((setCount A x : ℝ) + 1)) ≤
      1 / ((n : ℝ) * subsetMass π A) := by
  rw [iidExpect_one_div_setCount_add_one hπ hπA]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_nonneg := pow_nonneg (sub_nonneg.mpr (subsetMass_le_one hπ A)) (n + 1)
  calc (1 - (1 - subsetMass π A) ^ (n + 1)) / (((n : ℝ) + 1) * subsetMass π A)
      ≤ 1 / (((n : ℝ) + 1) * subsetMass π A) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / ((n : ℝ) * subsetMass π A) := by
        refine one_div_le_one_div_of_le (mul_pos hn_pos hπA) ?_; nlinarith

/-- Variance of the binomial subset occurrence count:
$\mathbb{E}_\pi[(N_A(X^n) - n\,\pi_A)^2] = n\,\pi_A\,(1 - \pi_A)$. -/
lemma iidExpect_sq_setCount_sub {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ ((setCount A x : ℝ) - (n : ℝ) * subsetMass π A) ^ 2) =
      (n : ℝ) * subsetMass π A * (1 - subsetMass π A) := by
  let δ : Fin n → (Fin n → Fin d) → ℝ :=
    fun k x ↦ (if x k ∈ A then (1 : ℝ) else 0) - subsetMass π A
  have hδ_mean : ∀ k : Fin n, iidExpect π (δ k) = 0 := fun k ↦ by
    simp [δ, iidExpect_sub, iidExpect_indicator_mem hπ, iidExpect_const hπ]
  have hδ_orth : ∀ {k m : Fin n}, k ≠ m → iidExpect π (fun x ↦ δ k x * δ m x) = 0 :=
    fun {k m} hkm ↦ by
      have hfac := iidExpect_mul_of_update_eq hπ k
        (fun a ↦ (if a ∈ A then (1 : ℝ) else 0) - subsetMass π A)
        (g := δ m) (fun x a ↦ by simp [δ, Function.update_of_ne hkm.symm])
      change iidExpect π
        (fun x ↦ ((if x k ∈ A then (1 : ℝ) else 0) - subsetMass π A) * δ m x) = 0
      rw [hfac, hδ_mean m, mul_zero]
  have hδ_sq : ∀ k : Fin n,
      iidExpect π (fun x ↦ δ k x * δ k x) = subsetMass π A * (1 - subsetMass π A) := fun k ↦ by
    have hpoint : (fun x : Fin n → Fin d ↦ δ k x * δ k x) =
        fun x ↦ (1 - 2 * subsetMass π A) * (if x k ∈ A then (1 : ℝ) else 0) +
          subsetMass π A ^ 2 := by
      ext x; dsimp [δ]; by_cases h : x k ∈ A <;> simp [h] <;> ring
    rw [hpoint, iidExpect_add, iidExpect_const_mul, iidExpect_indicator_mem hπ,
      iidExpect_const hπ]; ring
  have hsum_δ : ∀ x : Fin n → Fin d,
      ((setCount A x : ℝ) - (n : ℝ) * subsetMass π A) ^ 2 =
        ∑ k : Fin n, ∑ m : Fin n, δ k x * δ m x := fun x ↦ by
    have h1 : (setCount A x : ℝ) - (n : ℝ) * subsetMass π A = ∑ k : Fin n, δ k x := by
      simp [δ, setCount_eq_sum_ite, Finset.sum_sub_distrib]
    rw [h1, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsum_δ, iidExpect_sum]
  have hinner : ∀ k : Fin n, (∑ m : Fin n, iidExpect π (fun x ↦ δ k x * δ m x)) =
      subsetMass π A * (1 - subsetMass π A) := fun k ↦ by
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ hδ_orth hmk.symm)
      (fun hk ↦ absurd (Finset.mem_univ k) hk), hδ_sq k]
  simp [hinner, mul_assoc]

/-- Binomial lower-tail probability bound $\mathbb{P}_\pi(N_A(X^n) \le l) \le \frac{8}{n\,\pi_A}$
when $l \le n\,\pi_A / 2$. -/
theorem iidExpect_setCount_le_le {d n : ℕ} (hn : 0 < n) {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)} (hπA : 0 < subsetMass π A) {l : ℕ}
    (hl : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2) :
    iidExpect (n := n) π (fun x ↦ if setCount A x ≤ l then (1 : ℝ) else 0) ≤
      8 / ((n : ℝ) * subsetMass π A) := by
  have hnπA : 0 < (n : ℝ) * subsetMass π A := mul_pos (Nat.cast_pos.mpr hn) hπA
  have hpoint : ∀ x : Fin n → Fin d,
      ((n : ℝ) * subsetMass π A / 2) ^ 2 * (if setCount A x ≤ l then (1 : ℝ) else 0) ≤
        ((setCount A x : ℝ) - (n : ℝ) * subsetMass π A) ^ 2 := fun x ↦ by
    by_cases hxl : setCount A x ≤ l
    · simp only [hxl, ite_true, mul_one]
      nlinarith [show (setCount A x : ℝ) ≤ l by exact_mod_cast hxl]
    · simp [hxl, sq_nonneg]
  have hcheb := iidExpect_mono hπ hpoint
  rw [iidExpect_const_mul, iidExpect_sq_setCount_sub hπ A] at hcheb
  have hcheb' : ((n : ℝ) * subsetMass π A / 2) ^ 2 *
      iidExpect (n := n) π (fun x ↦ if setCount A x ≤ l then (1 : ℝ) else 0) ≤
      (n : ℝ) * subsetMass π A := hcheb.trans (by nlinarith [subsetMass_nonneg hπ A])
  have hdiv : iidExpect (n := n) π (fun x ↦ if setCount A x ≤ l then (1 : ℝ) else 0) ≤
      4 / ((n : ℝ) * subsetMass π A) := by rw [le_div_iff₀ hnπA]; nlinarith
  exact hdiv.trans (div_le_div_of_nonneg_right (by norm_num) hnπA.le)

end BinomialSubsetBounds

/-! ### 2. Two-Level Good–Turing MSE Bounds and Expected Gain -/

section TwoLevelGoodTuringMSE

/-- Sharp single-partition conditional total-mass MSE bound with constant `8 * l + 40 * (l + 1)^3`.
-/
theorem iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {l : ℕ} (hl : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2) :
    iidExpect (n := n) π (fun x ↦
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2) ≤
      (8 * (l : ℝ) + 40 * ((l : ℝ) + 1) ^ 3) / ((n : ℝ) * subsetMass π A) := by
  refine (iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty_add hπ hπA l).trans ?_
  have htail : (l : ℝ) *
      iidExpect (n := n) π (fun x ↦ if setCount A x ≤ l then (1 : ℝ) else 0) ≤
      8 * (l : ℝ) / ((n : ℝ) * subsetMass π A) :=
    (mul_le_mul_of_nonneg_left (iidExpect_setCount_le_le hn hπ hπA hl)
      (Nat.cast_nonneg l)).trans (le_of_eq (by ring))
  have hinv : iidExpect (n := n) π
        (fun x ↦ 2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1)) ≤
      40 * ((l : ℝ) + 1) ^ 3 / ((n : ℝ) * subsetMass π A) := by
    have h1 : (fun x : Fin n → Fin d ↦
          2 * (20 * ((l : ℝ) + 1) ^ 3) / ((setCount A x : ℝ) + 1)) =
        fun x ↦ (2 * (20 * ((l : ℝ) + 1) ^ 3)) * (1 / ((setCount A x : ℝ) + 1)) := by
      ext x; ring
    rw [h1, iidExpect_const_mul]
    exact (mul_le_mul_of_nonneg_left (iidExpect_one_div_setCount_add_one_le hn hπ hπA)
      (by positivity)).trans (le_of_eq (by ring))
  rw [add_div]; exact add_le_add htail hinv

/-- Single-partition conditional total-mass MSE bound: for `0 < n`, `0 < subsetMass π A`, and
$l \le n\,\pi_A / 2$, $\mathbb{E}_\pi[(M_l^A / \pi_A - \hat M_l^A)^2] \le \frac{c'_l}{n\,\pi_A}$.
-/
theorem iidExpect_sq_div_sub_subGoodTuringTotalMass_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {l : ℕ} (hl : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2) :
    iidExpect (n := n) π (fun x ↦
      (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2) ≤
      twoLevelGoodTuringConstant l / ((n : ℝ) * subsetMass π A) := by
  refine (iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty hn hπ hπA hl).trans ?_
  rw [twoLevelGoodTuringConstant_def, goodTuringConstant_def]
  exact div_le_div_of_nonneg_right
    (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1) 3])
    (mul_nonneg (Nat.cast_nonneg n) hπA.le)

/-- Single-partition scaled total-mass MSE bound: for `0 < n`, `0 < subsetMass π A`, and
$l \le n\,\pi_A / 2$, $\mathbb{E}_\pi[(M_l^A - \pi_A \hat M_l^A)^2] \le \frac{c'_l}{n\,\pi_A}$.
-/
theorem iidExpect_sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) {l : ℕ} (hl : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2) :
    iidExpect (n := n) π (fun x ↦
      (subFreqTotalMass A l π x - scaledSubGoodTuringTotalMass A l π x) ^ 2) ≤
      twoLevelGoodTuringConstant l / ((n : ℝ) * subsetMass π A) :=
  (iidExpect_mono hπ
    (sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le hπ hπA l)).trans
    (iidExpect_sq_div_sub_subGoodTuringTotalMass_le hn hπ hπA hl)

/-- Samplewise Cauchy–Schwarz bound
`subProfileCount A l x * subOracleFreqMass A l π x ^ 2 ≤ ∑ i ∈ subFreqSet A l x, π i ^ 2`. -/
lemma subProfileCount_mul_sq_subOracleFreqMass_le {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    (subProfileCount A l x : ℝ) * subOracleFreqMass A l π x ^ 2 ≤
      ∑ i ∈ subFreqSet A l x, π i ^ 2 := by
  by_cases hφ : subProfileCount A l x = 0
  · rw [hφ, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hφ_pos : (0 : ℝ) < subProfileCount A l x :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hφ)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (subFreqSet A l x) (fun _ ↦ (1 : ℝ)) π
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← subProfileCount_def, ← subFreqTotalMass_def] at hcs
    rw [subOracleFreqMass_def, div_pow, show (subProfileCount A l x : ℝ) *
        (subFreqTotalMass A l π x ^ 2 / (subProfileCount A l x : ℝ) ^ 2) =
        subFreqTotalMass A l π x ^ 2 / (subProfileCount A l x : ℝ) by
      field_simp [hφ_pos.ne']]
    exact (div_le_iff₀' hφ_pos).mpr hcs

/-- Binomial shift bound for the quadratic subset frequency mass:
for `0 < n` and `l ≤ (n / 2) * min (subsetMass π A) (subsetMass π Aᶜ)`,
`iidExpect π (fun x ↦ ∑ i ∈ subFreqSet A l x, π i ^ 2) ≤ 2 * (l + 1) * subsetMass π A / n`. -/
lemma iidExpect_sum_subFreqSet_sq_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    {l : ℕ} (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ)) :
    iidExpect (n := n) π (fun x ↦ ∑ i ∈ subFreqSet A l x, π i ^ 2) ≤
      2 * ((l : ℝ) + 1) * subsetMass π A / (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmin_le : min (subsetMass π A) (subsetMass π Aᶜ) ≤ 1 / 2 := by
    linarith [subsetMass_add_compl hπ A, min_le_left (subsetMass π A) (subsetMass π Aᶜ),
      min_le_right (subsetMass π A) (subsetMass π Aᶜ)]
  have hl_le_quarter : (l : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
  have hnl_ge_half : (n : ℝ) / 2 ≤ (n : ℝ) - (l : ℝ) := by linarith
  have hsplit : (fun x : Fin n → Fin d ↦ ∑ i ∈ subFreqSet A l x, π i ^ 2) =
      fun x ↦ ∑ i ∈ A, π i ^ 2 * if symbolCount i x = l then (1 : ℝ) else 0 := by
    ext x; rw [subFreqSet_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : symbolCount i x = l <;> simp [hi]
  rw [hsplit, iidExpect_sum]
  simp_rw [iidExpect_const_mul]
  have hmul_sum : ((n : ℝ) / 2) *
      (∑ i ∈ A, π i ^ 2 *
        iidExpect (n := n) π (fun x ↦ if symbolCount i x = l then (1 : ℝ) else 0)) ≤
      ((l : ℝ) + 1) * subsetMass π A := by
    rw [Finset.mul_sum, subsetMass_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi0 : 0 ≤ π i := coord_nonneg_of_mem_probSimplex hπ i
    have hpi1 : π i ≤ 1 := coord_le_one_of_mem_probSimplex hπ i
    have hPl0 : 0 ≤ iidExpect (n := n) π (fun x ↦ if symbolCount i x = l then (1 : ℝ) else 0) :=
      iidExpect_nonneg hπ fun x ↦ by split_ifs <;> norm_num
    have hPl1_le : iidExpect (n := n) π
        (fun x ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0) ≤ 1 :=
      (iidExpect_mono hπ fun x ↦ by split_ifs <;> norm_num).trans_eq (iidExpect_const hπ 1)
    have h1 : ((n : ℝ) / 2) * (π i ^ 2 *
          iidExpect (n := n) π (fun x ↦ if symbolCount i x = l then (1 : ℝ) else 0)) ≤
        ((n : ℝ) - (l : ℝ)) * (π i ^ 2 *
          iidExpect (n := n) π (fun x ↦ if symbolCount i x = l then (1 : ℝ) else 0)) :=
      mul_le_mul_of_nonneg_right hnl_ge_half (mul_nonneg (sq_nonneg _) hPl0)
    have hrec := sub_mul_pi_mul_iidExpect_symbolCount_eq (n := n) hπ i l
    have h2 : ((n : ℝ) - (l : ℝ)) * (π i ^ 2 *
          iidExpect (n := n) π (fun x ↦ if symbolCount i x = l then (1 : ℝ) else 0)) =
        (1 - π i) * ((l : ℝ) + 1) * π i *
          iidExpect (n := n) π (fun x ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0) := by
      linear_combination π i * hrec
    have h3 : (1 - π i) * ((l : ℝ) + 1) * π i *
          iidExpect (n := n) π (fun x ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0) ≤
        ((l : ℝ) + 1) * π i := by
      have hPl1_nn : 0 ≤ iidExpect (n := n) π
          (fun x ↦ if symbolCount i x = l + 1 then (1 : ℝ) else 0) :=
        iidExpect_nonneg hπ fun x ↦ by split_ifs <;> norm_num
      have h1mp0 : 0 ≤ 1 - π i := sub_nonneg.mpr hpi1
      have hcoeff0 : 0 ≤ (1 - π i) * ((l : ℝ) + 1) * π i := by positivity
      have h1mpi : (1 - π i) * (((l : ℝ) + 1) * π i) ≤ ((l : ℝ) + 1) * π i := by nlinarith
      nlinarith
    exact h1.trans (h2 ▸ h3)
  rw [le_div_iff₀ hn_pos]; linarith

/-- Single-partition expected error bound for the unscaled two-level estimator
`subGoodTuringFreqMass A l x` against the unconditioned oracle mass `subOracleFreqMass A l π x`,
with explicit constant `twoLevelGoodTuringConstant l = 8 * l + 120 * (l + 1) ^ 3`. -/
theorem iidExpect_subProfileCount_mul_sq_subOracleFreqMass_sub_subGoodTuringFreqMass_le
    {d n : ℕ} (hn : 0 < n) {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d))
    {A : Finset (Fin d)} (hπA : 0 < subsetMass π A) {l : ℕ}
    (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ)) :
    iidExpect (n := n) π (fun x ↦
      (subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x - subGoodTuringFreqMass A l x) ^ 2) ≤
      twoLevelGoodTuringConstant l / ((n : ℝ) * subsetMass π A) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlA : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2 := by
    nlinarith [min_le_left (subsetMass π A) (subsetMass π Aᶜ)]
  have hpt : ∀ x : Fin n → Fin d,
      (subProfileCount A l x : ℝ) *
          (subOracleFreqMass A l π x - subGoodTuringFreqMass A l x) ^ 2 ≤
        (2 * (1 - subsetMass π A) ^ 2 / subsetMass π A ^ 2) *
            (∑ i ∈ subFreqSet A l x, π i ^ 2) +
          2 * (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 := by
    intro x
    have hsplit_sq :
        (subOracleFreqMass A l π x - subGoodTuringFreqMass A l x) ^ 2 ≤
          2 * (subOracleFreqMass A l π x - subOracleFreqMass A l π x / subsetMass π A) ^ 2 +
            2 * (subOracleFreqMass A l π x / subsetMass π A -
              subGoodTuringFreqMass A l x) ^ 2 := by
      set u := subOracleFreqMass A l π x - subOracleFreqMass A l π x / subsetMass π A
      set v := subOracleFreqMass A l π x / subsetMass π A - subGoodTuringFreqMass A l x
      have huv : subOracleFreqMass A l π x - subGoodTuringFreqMass A l x = u + v := by
        dsimp [u, v]; ring
      rw [huv]; linarith [sq_nonneg (u - v)]
    have hterm1 : (subProfileCount A l x : ℝ) *
          (2 * (subOracleFreqMass A l π x - subOracleFreqMass A l π x / subsetMass π A) ^ 2) ≤
        (2 * (1 - subsetMass π A) ^ 2 / subsetMass π A ^ 2) *
          (∑ i ∈ subFreqSet A l x, π i ^ 2) := by
      have heq : (subProfileCount A l x : ℝ) *
            (2 * (subOracleFreqMass A l π x - subOracleFreqMass A l π x / subsetMass π A) ^ 2) =
          (2 * (1 - subsetMass π A) ^ 2 / subsetMass π A ^ 2) *
            ((subProfileCount A l x : ℝ) * subOracleFreqMass A l π x ^ 2) := by
        field_simp [hπA.ne']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (subProfileCount_mul_sq_subOracleFreqMass_le A l π x)
        (by positivity)
    have hterm2 : (subProfileCount A l x : ℝ) *
          (2 * (subOracleFreqMass A l π x / subsetMass π A -
            subGoodTuringFreqMass A l x) ^ 2) ≤
        2 * (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2 := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (subProfileCount_mul_sq_div_sub_subGoodTuringFreqMass_le A l π x) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hsplit_sq
      (Nat.cast_nonneg (subProfileCount A l x))
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add hterm1 hterm2)
  refine (iidExpect_mono hπ hpt).trans ?_
  rw [iidExpect_add, iidExpect_const_mul, iidExpect_const_mul]
  have h1 : (2 * (1 - subsetMass π A) ^ 2 / subsetMass π A ^ 2) *
        iidExpect (n := n) π (fun x ↦ ∑ i ∈ subFreqSet A l x, π i ^ 2) ≤
      4 * ((l : ℝ) + 1) / ((n : ℝ) * subsetMass π A) := by
    have hsq1 : (1 - subsetMass π A) ^ 2 ≤ 1 := by
      nlinarith [subsetMass_nonneg hπ A, subsetMass_le_one hπ A]
    have hcoef : 2 * (1 - subsetMass π A) ^ 2 / subsetMass π A ^ 2 ≤ 2 / subsetMass π A ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hmul := mul_le_mul hcoef (iidExpect_sum_subFreqSet_sq_le hn hπ hl)
      (iidExpect_nonneg hπ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    refine hmul.trans_eq ?_; field_simp [hn_pos.ne', hπA.ne']; ring
  have h2 : 2 * iidExpect (n := n) π (fun x ↦
        (subFreqTotalMass A l π x / subsetMass π A - subGoodTuringTotalMass A l x) ^ 2) ≤
      2 * ((8 * (l : ℝ) + 40 * ((l : ℝ) + 1) ^ 3) / ((n : ℝ) * subsetMass π A)) :=
    mul_le_mul_of_nonneg_left (iidExpect_sq_div_sub_subGoodTuringTotalMass_le_twenty hn hπ hπA hlA)
      (by norm_num)
  refine (add_le_add h1 h2).trans ?_
  rw [twoLevelGoodTuringConstant_def, goodTuringConstant_def]
  have hden : 0 < (n : ℝ) * subsetMass π A := mul_pos hn_pos hπA
  have hnum : 4 * ((l : ℝ) + 1) + 2 * (8 * (l : ℝ) + 40 * ((l : ℝ) + 1) ^ 3) ≤
      8 * (l : ℝ) + 2 * (60 * ((l : ℝ) + 1) ^ 3) := by
    nlinarith [sq_nonneg (l : ℝ)]
  rw [show 4 * ((l : ℝ) + 1) / ((n : ℝ) * subsetMass π A) +
      2 * ((8 * (l : ℝ) + 40 * ((l : ℝ) + 1) ^ 3) / ((n : ℝ) * subsetMass π A)) =
      (4 * ((l : ℝ) + 1) + 2 * (8 * (l : ℝ) + 40 * ((l : ℝ) + 1) ^ 3)) /
        ((n : ℝ) * subsetMass π A) by ring]
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Literal Theorem III.6 (eq. (24), lines 234–241): for `0 < n`,
`0 < subsetMass π A`, `0 < subsetMass π Aᶜ`, and
$l \le \frac{n}{2} \min(\pi_A, \pi_{A^{\mathrm{c}}})$, the unscaled eqs. (22)–(23) two-level
Good–Turing estimators (`subGoodTuringFreqMass`) satisfy
$\mathbb{E}_\pi[\phi_l^A (\pi_l^{(\mathrm{or}), A} - \hat\pi_l^A)^2 +
\phi_l^{A^{\mathrm{c}}} (\pi_l^{(\mathrm{or}), B} - \hat\pi_l^B)^2] \le
\frac{c'_l}{n} \left(\frac{1}{\pi_A} + \frac{1}{\pi_{A^{\mathrm{c}}}}\right)$
with $c'_l = 8 l + 2 c_l = \mathrm{twoLevelGoodTuringConstant}\,l$. -/
theorem iidExpect_twoLevel_goodTuring_error_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (hπB : 0 < subsetMass π Aᶜ) {l : ℕ}
    (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ)) :
    iidExpect (n := n) π (fun x ↦
      (subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x - subGoodTuringFreqMass A l x) ^ 2 +
      (subProfileCount Aᶜ l x : ℝ) *
        (subOracleFreqMass Aᶜ l π x - subGoodTuringFreqMass Aᶜ l x) ^ 2) ≤
      (twoLevelGoodTuringConstant l / (n : ℝ)) * (1 / subsetMass π A + 1 / subsetMass π Aᶜ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl' : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π Aᶜ) (subsetMass π (Aᶜ)ᶜ) := by
    rwa [compl_compl, min_comm]
  rw [iidExpect_add]
  have hA := iidExpect_subProfileCount_mul_sq_subOracleFreqMass_sub_subGoodTuringFreqMass_le
    hn hπ hπA hl
  have hB := iidExpect_subProfileCount_mul_sq_subOracleFreqMass_sub_subGoodTuringFreqMass_le
    hn hπ hπB hl'
  refine (add_le_add hA hB).trans (le_of_eq ?_); field_simp [hn_pos.ne', hπA.ne', hπB.ne']

/-- Two-level $\pi_A$-scaled Good–Turing estimation error bound for the unconditioned oracle
masses $\pi_l^{(\mathrm{or}), A}$ and $\pi_l^{(\mathrm{or}), B}$: for `0 < n`,
`0 < subsetMass π A`, `0 < subsetMass π Aᶜ`, and
$l \le \frac{n}{2} \min(\pi_A, \pi_{A^{\mathrm{c}}})$,
$\mathbb{E}_\pi[\phi_l^A (\pi_l^{(\mathrm{or}), A} - \pi_A \hat\pi_l^A)^2 +
\phi_l^{A^{\mathrm{c}}} (\pi_l^{(\mathrm{or}), B} - \pi_{A^{\mathrm{c}}} \hat\pi_l^B)^2] \le
\frac{c'_l}{n} \left(\frac{1}{\pi_A} + \frac{1}{\pi_{A^{\mathrm{c}}}}\right)$. -/
theorem iidExpect_twoLevel_scaledGoodTuring_error_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (hπB : 0 < subsetMass π Aᶜ) {l : ℕ}
    (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ)) :
    iidExpect (n := n) π (fun x ↦
      (subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x - scaledSubGoodTuringFreqMass A l π x) ^ 2 +
      (subProfileCount Aᶜ l x : ℝ) *
        (subOracleFreqMass Aᶜ l π x - scaledSubGoodTuringFreqMass Aᶜ l π x) ^ 2) ≤
      (twoLevelGoodTuringConstant l / (n : ℝ)) * (1 / subsetMass π A + 1 / subsetMass π Aᶜ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlA : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2 := by
    nlinarith [min_le_left (subsetMass π A) (subsetMass π Aᶜ)]
  have hlB : (l : ℝ) ≤ (n : ℝ) * subsetMass π Aᶜ / 2 := by
    nlinarith [min_le_right (subsetMass π A) (subsetMass π Aᶜ)]
  rw [iidExpect_add]
  have hA := (iidExpect_mono hπ
    (subProfileCount_mul_sq_subOracleFreqMass_sub_scaledSubGoodTuringFreqMass_le A l π)).trans
    (iidExpect_sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le hn hπ hπA hlA)
  have hB := (iidExpect_mono hπ
    (subProfileCount_mul_sq_subOracleFreqMass_sub_scaledSubGoodTuringFreqMass_le Aᶜ l π)).trans
    (iidExpect_sq_subFreqTotalMass_sub_scaledSubGoodTuringTotalMass_le hn hπ hπB hlB)
  refine (add_le_add hA hB).trans (le_of_eq ?_); field_simp [hn_pos.ne', hπA.ne', hπB.ne']

/-- Two-level unscaled Good–Turing estimation error bound for the conditional oracle masses
$\pi_l^{(\mathrm{or}), A} / \pi_A$ and $\pi_l^{(\mathrm{or}), B} / \pi_{A^{\mathrm{c}}}$:
for `0 < n`, `0 < subsetMass π A`, `0 < subsetMass π Aᶜ`, and
$l \le \frac{n}{2} \min(\pi_A, \pi_{A^{\mathrm{c}}})$,
$\mathbb{E}_\pi[\phi_l^A (\pi_l^{(\mathrm{or}), A} / \pi_A - \hat\pi_l^A)^2 +
\phi_l^{A^{\mathrm{c}}} (\pi_l^{(\mathrm{or}), B} / \pi_{A^{\mathrm{c}}} - \hat\pi_l^B)^2] \le
\frac{c'_l}{n} \left(\frac{1}{\pi_A} + \frac{1}{\pi_{A^{\mathrm{c}}}}\right)$. -/
theorem iidExpect_twoLevel_conditionalGoodTuring_error_le {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (hπB : 0 < subsetMass π Aᶜ) {l : ℕ}
    (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ)) :
    iidExpect (n := n) π (fun x ↦
      (subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x / subsetMass π A - subGoodTuringFreqMass A l x) ^ 2 +
      (subProfileCount Aᶜ l x : ℝ) *
        (subOracleFreqMass Aᶜ l π x / subsetMass π Aᶜ - subGoodTuringFreqMass Aᶜ l x) ^ 2) ≤
      (twoLevelGoodTuringConstant l / (n : ℝ)) * (1 / subsetMass π A + 1 / subsetMass π Aᶜ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlA : (l : ℝ) ≤ (n : ℝ) * subsetMass π A / 2 := by
    nlinarith [min_le_left (subsetMass π A) (subsetMass π Aᶜ)]
  have hlB : (l : ℝ) ≤ (n : ℝ) * subsetMass π Aᶜ / 2 := by
    nlinarith [min_le_right (subsetMass π A) (subsetMass π Aᶜ)]
  rw [iidExpect_add]
  have hA := (iidExpect_mono hπ
    (subProfileCount_mul_sq_div_sub_subGoodTuringFreqMass_le A l π)).trans
    (iidExpect_sq_div_sub_subGoodTuringTotalMass_le hn hπ hπA hlA)
  have hB := (iidExpect_mono hπ
    (subProfileCount_mul_sq_div_sub_subGoodTuringFreqMass_le Aᶜ l π)).trans
    (iidExpect_sq_div_sub_subGoodTuringTotalMass_le hn hπ hπB hlB)
  refine (add_le_add hA hB).trans (le_of_eq ?_); field_simp [hn_pos.ne', hπA.ne', hπB.ne']

/-- Samplewise counterexample showing that on `EuclideanSpace ℝ (Fin 3)` with interior
distribution $\pi = (1/8, 1/8, 3/4) \in \mathrm{probSimplexInt}(\mathrm{Fin}\,3)$, partition
$A = \{0, 1\}$, and sample $x = (0)$, the unscaled Good–Turing estimator $\hat M_0^A(x) = 1$
estimates $M_0^A(x) / \pi_A$ rather than $M_0^A(x) = 1/8$, giving squared error $49/64$ versus
$1/64$ for the $\pi_A$-scaled estimator $\pi_A \hat M_0^A(x) = 1/4$. -/
theorem exists_counterexample_unscaled_subGoodTuring :
    ∃ (π : EuclideanSpace ℝ (Fin 3)) (A : Finset (Fin 3)) (x : Fin 1 → Fin 3),
      π ∈ probSimplexInt (Fin 3) ∧ 0 < subsetMass π A ∧ 0 < subsetMass π Aᶜ ∧
      ((0 : ℕ) : ℝ) ≤ ((1 : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ) ∧
      setCount A x = 1 ∧ subFreqTotalMass A 0 π x = 1 / 8 ∧
      subGoodTuringTotalMass A 0 x = 1 ∧ scaledSubGoodTuringTotalMass A 0 π x = 1 / 4 ∧
      (subFreqTotalMass A 0 π x - scaledSubGoodTuringTotalMass A 0 π x) ^ 2 <
        (subFreqTotalMass A 0 π x - subGoodTuringTotalMass A 0 x) ^ 2 := by
  let π : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 8, 1 / 8, 3 / 4]
  let A : Finset (Fin 3) := {0, 1}
  let x : Fin 1 → Fin 3 := fun _ ↦ 0
  have hπ_pos : ∀ i : Fin 3, 0 < π i := fun i ↦ by fin_cases i <;> simp [π]
  have hπ_sum : ∑ i : Fin 3, π i = 1 := by
    simp [Fin.sum_univ_three, π]; norm_num
  have hπ_int : π ∈ probSimplexInt (Fin 3) := by
    rw [mem_probSimplexInt_iff, mem_probSimplex_iff]
    exact ⟨⟨fun i ↦ (hπ_pos i).le, hπ_sum⟩, hπ_pos⟩
  have hπA : subsetMass π A = 1 / 4 := by rw [subsetMass_def]; simp [A, π]; norm_num
  have hπB : subsetMass π Aᶜ = 3 / 4 := by
    rw [show Aᶜ = ({2} : Finset (Fin 3)) by decide, subsetMass_singleton]; simp [π]
  have hset : setCount A x = 1 := by rw [setCount_def]; decide
  have hM : subFreqTotalMass A 0 π x = 1 / 8 := by
    have hS0 : subFreqSet A 0 x = ({1} : Finset (Fin 3)) := by
      ext i; rw [mem_subFreqSet_iff, symbolCount_def]; fin_cases i <;> decide
    rw [subFreqTotalMass_def, hS0, Finset.sum_singleton]; simp [π]
  have hGT : subGoodTuringTotalMass A 0 x = 1 := by
    have hS1 : subProfileCount A 1 x = 1 := by
      have hset1 : subFreqSet A 1 x = ({0} : Finset (Fin 3)) := by
        ext i; rw [mem_subFreqSet_iff, symbolCount_def]; fin_cases i <;> decide
      rw [subProfileCount_def, hset1, Finset.card_singleton]
    rw [subGoodTuringTotalMass_def, hset, hS1]; norm_num
  exact ⟨π, A, x, hπ_int, by linarith, by linarith, by rw [hπA, hπB]; norm_num, hset, hM, hGT,
    by rw [scaledSubGoodTuringTotalMass_def, hπA, hGT]; norm_num,
    by rw [scaledSubGoodTuringTotalMass_def, hM, hGT, hπA]; norm_num⟩

/-- Expected oracle gain
$\mathbb{E}_\pi\left[\mathbf{1}_{\phi_l^A > 0 \wedge \phi_l^{A^{\mathrm{c}}} > 0}\,
\frac{\phi_l^A \phi_l^{A^{\mathrm{c}}}}{\phi_l}
(\pi_l^{(\mathrm{or}), A} - \pi_l^{(\mathrm{or}), B})^2\right]$ of the two-level estimator over the
one-level estimator at frequency `l`. -/
noncomputable def twoLevelExpectedGain {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iidExpect (n := n) π (fun x ↦
    if 0 < subProfileCount A l x ∧ 0 < subProfileCount Aᶜ l x then
      ((subProfileCount A l x : ℝ) * (subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) ^ 2 else 0)

/-- Unfolding formula for `twoLevelExpectedGain`. -/
lemma twoLevelExpectedGain_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) :
    twoLevelExpectedGain (n := n) A l π =
      iidExpect (n := n) π (fun x ↦
        if 0 < subProfileCount A l x ∧ 0 < subProfileCount Aᶜ l x then
          ((subProfileCount A l x : ℝ) * (subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
            (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) ^ 2 else 0) := by rfl

/-- For `π ∈ probSimplex (Fin d)`, `0 ≤ twoLevelExpectedGain A l π`. -/
lemma twoLevelExpectedGain_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) (l : ℕ) :
    0 ≤ twoLevelExpectedGain (n := n) A l π := by
  refine iidExpect_nonneg hπ fun x ↦ ?_; split_ifs <;> positivity

/-- Literal Section III-B eq. (25) expected regret lower bound for the eqs. (22)–(23) two-level
Good–Turing estimators `subGoodTuringFreqMass` (with no event-indicator restriction on the regret):
when `0 < n`, `0 < subsetMass π A`, `0 < subsetMass π Aᶜ`, and
$l \le \frac{n}{2} \min(\pi_A, \pi_{A^{\mathrm{c}}})$,
$\mathbb{E}_\pi[Q_l(\pi, \hat\pi_l) - Q_l(\pi, \hat\pi_l^A, \hat\pi_l^B)] \ge
\mathrm{twoLevelExpectedGain}(A, l, \pi) -
\frac{c'_l}{n} \left(\frac{1}{\pi_A} + \frac{1}{\pi_{A^{\mathrm{c}}}}\right)$. -/
theorem iidExpect_naturalFreqLoss_sub_twoLevelFreqLoss_ge {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (hπB : 0 < subsetMass π Aᶜ) {l : ℕ}
    (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ))
    (πhatl : (Fin n → Fin d) → ℝ) :
    twoLevelExpectedGain (n := n) A l π -
        (twoLevelGoodTuringConstant l / (n : ℝ)) *
          (1 / subsetMass π A + 1 / subsetMass π Aᶜ) ≤
      iidExpect (n := n) π (fun x ↦
        naturalFreqLoss l π (πhatl x) x -
          twoLevelFreqLoss A l π (subGoodTuringFreqMass A l x)
            (subGoodTuringFreqMass Aᶜ l x) x) := by
  have hmono := iidExpect_mono hπ fun x ↦
    naturalFreqLoss_sub_twoLevelFreqLoss_ge A l π (πhatl x)
      (subGoodTuringFreqMass A l x) (subGoodTuringFreqMass Aᶜ l x) x
  simp_rw [sub_sub, iidExpect_sub, ← twoLevelExpectedGain_def] at hmono
  rw [iidExpect_sub]
  linarith [iidExpect_twoLevel_goodTuring_error_le hn hπ hπA hπB hl]

/-- Unguarded expected regret lower bound for the $\pi_A$- and $\pi_{A^{\mathrm{c}}}$-scaled
two-level Good–Turing estimators `scaledSubGoodTuringFreqMass`. -/
theorem iidExpect_naturalFreqLoss_sub_twoLevelFreqLoss_scaled_ge {d n : ℕ} (hn : 0 < n)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) {A : Finset (Fin d)}
    (hπA : 0 < subsetMass π A) (hπB : 0 < subsetMass π Aᶜ) {l : ℕ}
    (hl : (l : ℝ) ≤ ((n : ℝ) / 2) * min (subsetMass π A) (subsetMass π Aᶜ))
    (πhatl : (Fin n → Fin d) → ℝ) :
    twoLevelExpectedGain (n := n) A l π -
        (twoLevelGoodTuringConstant l / (n : ℝ)) *
          (1 / subsetMass π A + 1 / subsetMass π Aᶜ) ≤
      iidExpect (n := n) π (fun x ↦
        naturalFreqLoss l π (πhatl x) x -
          twoLevelFreqLoss A l π (scaledSubGoodTuringFreqMass A l π x)
            (scaledSubGoodTuringFreqMass Aᶜ l π x) x) := by
  have hmono := iidExpect_mono hπ fun x ↦
    naturalFreqLoss_sub_twoLevelFreqLoss_ge A l π (πhatl x)
      (scaledSubGoodTuringFreqMass A l π x) (scaledSubGoodTuringFreqMass Aᶜ l π x) x
  simp_rw [sub_sub, iidExpect_sub, ← twoLevelExpectedGain_def] at hmono
  rw [iidExpect_sub]
  linarith [iidExpect_twoLevel_scaledGoodTuring_error_le hn hπ hπA hπB hl]

end TwoLevelGoodTuringMSE

end Papers.arxiv_2601_08535
