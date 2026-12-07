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
# Section III-B & Section VI-E: Two-Level Loss and Regret Decomposition (Model 2)

This module formalizes the two-level alphabet-partition setup, frequency-restricted loss, oracle
expansion (Section III-B, eqs. (18)–(20),
lines 193–215), and regret decomposition (Lemma III.5,
eq. (21), lines 217–225, proved in Section VI-E, eqs. (47)–(49),
lines 547–580) of
Haricharan Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side Information"*
(`arXiv:2601.08535v2`).

## Main declarations

* `Papers.arxiv_2601_08535.subFreqSet`, `Papers.arxiv_2601_08535.subProfileCount`,
  `Papers.arxiv_2601_08535.subFreqTotalMass`, `Papers.arxiv_2601_08535.subOracleFreqMass`,
  `Papers.arxiv_2601_08535.subOracleFreqError`, `Papers.arxiv_2601_08535.twoLevelFreqLoss`.
* `Papers.arxiv_2601_08535.twoLevelFreqLoss_self_eq_naturalFreqLoss`,
  `Papers.arxiv_2601_08535.twoLevelFreqLoss_eq_oracle_add_estimator`,
  `Papers.arxiv_2601_08535.profileCount_mul_oracleFreqMass_eq`.
* `Papers.arxiv_2601_08535.sum_subFreqSet_sq_sub_oracleFreqMass_sub_subOracleFreqError`,
  `Papers.arxiv_2601_08535.oracleFreqError_sub_subOracleFreqError_eq_add`,
  `Papers.arxiv_2601_08535.oracleFreqError_sub_subOracleFreqError_eq_mul_sq`,
  `Papers.arxiv_2601_08535.naturalFreqLoss_sub_twoLevelFreqLoss`,
  `Papers.arxiv_2601_08535.naturalFreqLoss_sub_twoLevelFreqLoss_uncond`,
  `Papers.arxiv_2601_08535.naturalFreqLoss_sub_twoLevelFreqLoss_ge`.

## Source correspondence

* `main.tex`, Section III-B ("Model 2", lines 193–225): eqs.
  (18)–(20) and
  Lemma III.5 (eq. (21)).
* `main.tex`, Section VI-E ("Proof of Lemma III.5", lines
  547–580): eqs. (47)–(49).
-/

public section

open scoped BigOperators
open Convex

namespace Papers.arxiv_2601_08535

/-! ### 1. Alphabet Partition, Restricted Frequency Sets $S_l^A$, and Two-Level Loss -/

section TwoLevelOracleDecomposition

/-- Restricted frequency set $S_l^A(x) = S_l(x) \cap A$ of symbols in `A` occurring `l` times. -/
def subFreqSet {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) : Finset (Fin d) :=
  freqSet l x ∩ A

/-- Unfolding formula for `subFreqSet`. -/
lemma subFreqSet_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subFreqSet A l x = freqSet l x ∩ A := by rfl

/-- Membership in `subFreqSet A l x` is equivalent to `symbolCount i x = l ∧ i ∈ A`. -/
@[simp, grind =]
lemma mem_subFreqSet_iff {d n : ℕ} {A : Finset (Fin d)} {l : ℕ}
    {x : Fin n → Fin d} {i : Fin d} :
    i ∈ subFreqSet A l x ↔ symbolCount i x = l ∧ i ∈ A := by
  rw [subFreqSet_def, Finset.mem_inter, mem_freqSet_iff]

/-- `subFreqSet A l x ⊆ freqSet l x`. -/
lemma subFreqSet_subset_freqSet {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subFreqSet A l x ⊆ freqSet l x := Finset.inter_subset_left

/-- `subFreqSet A l x ⊆ A`. -/
lemma subFreqSet_subset {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subFreqSet A l x ⊆ A := Finset.inter_subset_right

/-- `subFreqSet ∅ l x = ∅`. -/
@[simp, grind =]
lemma subFreqSet_empty {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    subFreqSet (∅ : Finset (Fin d)) l x = ∅ := by simp [subFreqSet_def]

/-- `subFreqSet Finset.univ l x = freqSet l x`. -/
@[simp, grind =]
lemma subFreqSet_univ {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    subFreqSet (Finset.univ : Finset (Fin d)) l x = freqSet l x := by simp [subFreqSet_def]

/-- `subFreqSet A l x` and `subFreqSet Aᶜ l x` are disjoint. -/
lemma disjoint_subFreqSet_compl {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    Disjoint (subFreqSet A l x) (subFreqSet Aᶜ l x) :=
  disjoint_compl_right.mono (subFreqSet_subset A l x) (subFreqSet_subset Aᶜ l x)

/-- Partition identity `subFreqSet A l x ∪ subFreqSet Aᶜ l x = freqSet l x`. -/
lemma subFreqSet_union_compl {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subFreqSet A l x ∪ subFreqSet Aᶜ l x = freqSet l x := by simp [subFreqSet_def]

/-- Restricted profile count $\phi_l^A(x) = |S_l^A(x)|$. -/
def subProfileCount {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) : ℕ :=
  (subFreqSet A l x).card

/-- Unfolding formula for `subProfileCount`. -/
lemma subProfileCount_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subProfileCount A l x = (subFreqSet A l x).card := by rfl

/-- `subProfileCount ∅ l x = 0`. -/
@[simp, grind =]
lemma subProfileCount_empty {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    subProfileCount (∅ : Finset (Fin d)) l x = 0 := by simp [subProfileCount_def]

/-- `subProfileCount Finset.univ l x = profileCount l x`. -/
@[simp, grind =]
lemma subProfileCount_univ {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    subProfileCount (Finset.univ : Finset (Fin d)) l x = profileCount l x := by
  simp [subProfileCount_def, profileCount_def]

/-- Profile partition identity $\phi_l^A(x) + \phi_l^{A^{\mathrm{c}}}(x) = \phi_l(x)$. -/
lemma subProfileCount_add_compl {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subProfileCount A l x + subProfileCount Aᶜ l x = profileCount l x := by
  rw [subProfileCount_def, subProfileCount_def, profileCount_def,
    ← Finset.card_union_of_disjoint (disjoint_subFreqSet_compl A l x), subFreqSet_union_compl]

/-- Real-cast form of `subProfileCount_add_compl`. -/
lemma subProfileCount_cast_add_compl {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    (subProfileCount A l x : ℝ) + (subProfileCount Aᶜ l x : ℝ) = (profileCount l x : ℝ) := by
  exact_mod_cast subProfileCount_add_compl A l x

/-- `subProfileCount A l x ≤ profileCount l x`. -/
lemma subProfileCount_le_profileCount {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subProfileCount A l x ≤ profileCount l x := by linarith [subProfileCount_add_compl A l x]

/-- If `0 < subProfileCount A l x`, then `0 < profileCount l x`. -/
lemma profileCount_pos_of_subProfileCount_pos {d n : ℕ} {A : Finset (Fin d)} {l : ℕ}
    {x : Fin n → Fin d} (hφA : 0 < subProfileCount A l x) : 0 < profileCount l x :=
  lt_of_lt_of_le hφA (subProfileCount_le_profileCount A l x)

/-- For every `l` and `A`, `l * subProfileCount A l x ≤ setCount A x`. -/
lemma mul_subProfileCount_le_setCount {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    l * subProfileCount A l x ≤ setCount A x := mul_card_filter_freqSet_le_setCount A l x

/-- When `setCount A x < l`, `subProfileCount A l x = 0`. -/
lemma subProfileCount_eq_zero_of_setCount_lt {d n : ℕ} {A : Finset (Fin d)} {l : ℕ}
    {x : Fin n → Fin d} (hl : setCount A x < l) : subProfileCount A l x = 0 := by
  have hle := mul_subProfileCount_le_setCount A l x; by_contra hne
  have := Nat.mul_le_mul_left l (Nat.one_le_iff_ne_zero.mpr hne); omega

/-- When `setCount A x < l`, `subFreqSet A l x = ∅`. -/
lemma subFreqSet_eq_empty_of_setCount_lt {d n : ℕ} {A : Finset (Fin d)} {l : ℕ}
    {x : Fin n → Fin d} (hl : setCount A x < l) : subFreqSet A l x = ∅ :=
  Finset.card_eq_zero.mp (subProfileCount_eq_zero_of_setCount_lt hl)

/-- Restricted frequency total mass $M_l^A(x) = \sum_{i \in S_l^A(x)} \pi_i$. -/
def subFreqTotalMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  ∑ i ∈ subFreqSet A l x, π i

/-- Unfolding formula for `subFreqTotalMass`. -/
lemma subFreqTotalMass_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    subFreqTotalMass A l π x = ∑ i ∈ subFreqSet A l x, π i := by rfl

/-- `subFreqTotalMass A l π x = subsetMass π (subFreqSet A l x)`. -/
lemma subFreqTotalMass_eq_subsetMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    subFreqTotalMass A l π x = subsetMass π (subFreqSet A l x) := by
  rw [subFreqTotalMass_def, subsetMass_def]

/-- `subFreqTotalMass ∅ l π x = 0`. -/
@[simp, grind =]
lemma subFreqTotalMass_empty {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) : subFreqTotalMass (∅ : Finset (Fin d)) l π x = 0 := by
  simp [subFreqTotalMass_def]

/-- `subFreqTotalMass Finset.univ l π x = freqTotalMass l π x`. -/
@[simp, grind =]
lemma subFreqTotalMass_univ {d n : ℕ} (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (x : Fin n → Fin d) :
    subFreqTotalMass (Finset.univ : Finset (Fin d)) l π x = freqTotalMass l π x := by
  simp [subFreqTotalMass_def, freqTotalMass_def]

/-- Total-mass partition identity $M_l^A(x) + M_l^{A^{\mathrm{c}}}(x) = M_l(x)$. -/
lemma subFreqTotalMass_add_compl {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    subFreqTotalMass A l π x + subFreqTotalMass Aᶜ l π x = freqTotalMass l π x := by
  rw [subFreqTotalMass_def, subFreqTotalMass_def, freqTotalMass_def,
    ← Finset.sum_union (disjoint_subFreqSet_compl A l x), subFreqSet_union_compl]

/-- When `setCount A x < l`, `subFreqTotalMass A l π x = 0`. -/
lemma subFreqTotalMass_eq_zero_of_setCount_lt {d n : ℕ} {A : Finset (Fin d)} {l : ℕ}
    (π : EuclideanSpace ℝ (Fin d)) {x : Fin n → Fin d} (hl : setCount A x < l) :
    subFreqTotalMass A l π x = 0 := by
  rw [subFreqTotalMass_def, subFreqSet_eq_empty_of_setCount_lt hl, Finset.sum_empty]

/-- For `π ∈ probSimplex (Fin d)`, `0 ≤ subFreqTotalMass A l π x`. -/
lemma subFreqTotalMass_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    0 ≤ subFreqTotalMass A l π x := by
  rw [subFreqTotalMass_eq_subsetMass]
  exact subsetMass_nonneg hπ (subFreqSet A l x)

/-- For `π ∈ probSimplex (Fin d)`, `subFreqTotalMass A l π x ≤ subsetMass π A`. -/
lemma subFreqTotalMass_le_subsetMass {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) (l : ℕ) (x : Fin n → Fin d) :
    subFreqTotalMass A l π x ≤ subsetMass π A := by
  rw [subFreqTotalMass_def, subsetMass_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subFreqSet_subset A l x)
    fun i _ _ ↦ coord_nonneg_of_mem_probSimplex hπ i

/-- Restricted oracle mass $\pi_l^{(\mathrm{or}), A}(x) = M_l^A(x) / \phi_l^A(x)$. -/
noncomputable def subOracleFreqMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  subFreqTotalMass A l π x / (subProfileCount A l x : ℝ)

/-- Unfolding formula for `subOracleFreqMass`. -/
lemma subOracleFreqMass_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    subOracleFreqMass A l π x = subFreqTotalMass A l π x / (subProfileCount A l x : ℝ) := by rfl

/-- When `0 < subProfileCount A l x`, `subProfileCount A l x * subOracleFreqMass = M_l^A`. -/
lemma mul_subOracleFreqMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) (hφA : 0 < subProfileCount A l x) :
    (subProfileCount A l x : ℝ) * subOracleFreqMass A l π x = subFreqTotalMass A l π x :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hφA.ne')

/-- Restricted oracle error $\sum_{i \in S_l^A(x)} (\pi_i - \pi_l^{(\mathrm{or}), A}(x))^2$. -/
noncomputable def subOracleFreqError {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  ∑ i ∈ subFreqSet A l x, (π i - subOracleFreqMass A l π x) ^ 2

/-- Unfolding formula for `subOracleFreqError`. -/
lemma subOracleFreqError_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    subOracleFreqError A l π x =
      ∑ i ∈ subFreqSet A l x, (π i - subOracleFreqMass A l π x) ^ 2 := by rfl

/-- `0 ≤ subOracleFreqError A l π x`. -/
lemma subOracleFreqError_nonneg {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    0 ≤ subOracleFreqError A l π x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Subset bias–variance decomposition around `subOracleFreqMass A l π x`. -/
lemma sum_subFreqSet_sq_sub_eq_subOracleFreqError_add {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) :
    (∑ i ∈ subFreqSet A l x, (π i - c) ^ 2) =
      subOracleFreqError A l π x +
        (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - c) ^ 2 := by
  rw [subOracleFreqError_def, subOracleFreqMass_def, subFreqTotalMass_def, subProfileCount_def]
  exact sum_sq_sub_eq_sum_sq_sub_mean_add
    (subFreqSet A l x) π c (by simpa [subProfileCount_def] using hφA)

/-- Two-level frequency-restricted squared loss
$\sum_{i \in S_l^A(x)} (\pi_i - \hat\pi_l^A)^2 +
\sum_{i \in S_l^{A^{\mathrm{c}}}(x)} (\pi_i - \hat\pi_l^B)^2$. -/
def twoLevelFreqLoss {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (πhatA πhatB : ℝ) (x : Fin n → Fin d) : ℝ :=
  (∑ i ∈ subFreqSet A l x, (π i - πhatA) ^ 2) + ∑ i ∈ subFreqSet Aᶜ l x, (π i - πhatB) ^ 2

/-- Unfolding formula for `twoLevelFreqLoss`. -/
lemma twoLevelFreqLoss_def {d n : ℕ} (A : Finset (Fin d)) (l : ℕ) (π : EuclideanSpace ℝ (Fin d))
    (πhatA πhatB : ℝ) (x : Fin n → Fin d) :
    twoLevelFreqLoss A l π πhatA πhatB x =
      (∑ i ∈ subFreqSet A l x, (π i - πhatA) ^ 2) +
        ∑ i ∈ subFreqSet Aᶜ l x, (π i - πhatB) ^ 2 := by rfl

/-- `0 ≤ twoLevelFreqLoss A l π πhatA πhatB x`. -/
lemma twoLevelFreqLoss_nonneg {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatA πhatB : ℝ) (x : Fin n → Fin d) :
    0 ≤ twoLevelFreqLoss A l π πhatA πhatB x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `πhatA = πhatB = c`, `twoLevelFreqLoss A l π c c x = naturalFreqLoss l π c x`. -/
theorem twoLevelFreqLoss_self_eq_naturalFreqLoss {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : Fin n → Fin d) :
    twoLevelFreqLoss A l π c c x = naturalFreqLoss l π c x := by
  rw [twoLevelFreqLoss_def, naturalFreqLoss_def,
    ← Finset.sum_union (disjoint_subFreqSet_compl A l x), subFreqSet_union_compl]

/-- Two-level oracle–estimator expansion when `subProfileCount A l x` and
`subProfileCount Aᶜ l x` are positive. -/
theorem twoLevelFreqLoss_eq_oracle_add_estimator {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatA πhatB : ℝ) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    twoLevelFreqLoss A l π πhatA πhatB x =
      subOracleFreqError A l π x + subOracleFreqError Aᶜ l π x +
        (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - πhatA) ^ 2 +
        (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - πhatB) ^ 2 := by
  rw [twoLevelFreqLoss_def, sum_subFreqSet_sq_sub_eq_subOracleFreqError_add A l π πhatA x hφA,
    sum_subFreqSet_sq_sub_eq_subOracleFreqError_add Aᶜ l π πhatB x hφB]; ring

/-- Two-level oracle convex-combination identity
$\phi_l\,\pi_l^{(\mathrm{or})} = \phi_l^A\,\pi_l^{(\mathrm{or}), A} +
\phi_l^{A^{\mathrm{c}}}\,\pi_l^{(\mathrm{or}), B}$. -/
theorem profileCount_mul_oracleFreqMass_eq {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    (profileCount l x : ℝ) * oracleFreqMass l π x =
      (subProfileCount A l x : ℝ) * subOracleFreqMass A l π x +
        (subProfileCount Aᶜ l x : ℝ) * subOracleFreqMass Aᶜ l π x := by
  rw [mul_oracleFreqMass l π x (profileCount_pos_of_subProfileCount_pos hφA),
    mul_subOracleFreqMass A l π x hφA, mul_subOracleFreqMass Aᶜ l π x hφB,
    subFreqTotalMass_add_compl]

end TwoLevelOracleDecomposition

/-! ### 2. Two-Level Regret Decomposition -/

section RegretDecomposition

/-- Difference between one-level oracle summands over `subFreqSet A l x` and
`subOracleFreqError A l π x`. -/
theorem sum_subFreqSet_sq_sub_oracleFreqMass_sub_subOracleFreqError {d n : ℕ}
    (A : Finset (Fin d)) (l : ℕ) (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) :
    (∑ i ∈ subFreqSet A l x,
      ((π i - oracleFreqMass l π x) ^ 2 - (π i - subOracleFreqMass A l π x) ^ 2)) =
      (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - oracleFreqMass l π x) ^ 2 := by
  rw [Finset.sum_sub_distrib,
    sum_subFreqSet_sq_sub_eq_subOracleFreqError_add A l π (oracleFreqMass l π x) x hφA,
    subOracleFreqError_def, add_sub_cancel_left]

/-- Excess of `oracleFreqError l π x` over `subOracleFreqError A l π x` and
`subOracleFreqError Aᶜ l π x` expressed as weighted squared deviations from `oracleFreqMass`. -/
theorem oracleFreqError_sub_subOracleFreqError_eq_add {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    oracleFreqError l π x - subOracleFreqError A l π x - subOracleFreqError Aᶜ l π x =
      (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - oracleFreqMass l π x) ^ 2 +
        (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - oracleFreqMass l π x) ^ 2 := by
  have hsplit : oracleFreqError l π x =
      (∑ i ∈ subFreqSet A l x, (π i - oracleFreqMass l π x) ^ 2) +
        ∑ i ∈ subFreqSet Aᶜ l x, (π i - oracleFreqMass l π x) ^ 2 := by
    rw [oracleFreqError_def, ← subFreqSet_union_compl A l x,
      Finset.sum_union (disjoint_subFreqSet_compl A l x)]
  rw [hsplit, sum_subFreqSet_sq_sub_eq_subOracleFreqError_add A l π (oracleFreqMass l π x) x hφA,
    sum_subFreqSet_sq_sub_eq_subOracleFreqError_add Aᶜ l π (oracleFreqMass l π x) x hφB]; ring

/-- Deviation of `subOracleFreqMass A l π x` from `oracleFreqMass l π x`. -/
lemma subOracleFreqMass_sub_oracleFreqMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    subOracleFreqMass A l π x - oracleFreqMass l π x =
      ((subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) := by
  have hφ0 : (profileCount l x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (profileCount_pos_of_subProfileCount_pos hφA).ne'
  have hor := profileCount_mul_oracleFreqMass_eq A l π x hφA hφB
  have hsum := subProfileCount_cast_add_compl A l x
  apply mul_left_cancel₀ hφ0
  have hmul : (profileCount l x : ℝ) * (subOracleFreqMass A l π x - oracleFreqMass l π x) =
      (subProfileCount Aᶜ l x : ℝ) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) := by
    rw [mul_sub, hor, ← hsum]; ring
  rw [hmul]; field_simp [hφ0]

/-- Deviation of `subOracleFreqMass Aᶜ l π x` from `oracleFreqMass l π x`. -/
lemma subOracleFreqMass_compl_sub_oracleFreqMass {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    subOracleFreqMass Aᶜ l π x - oracleFreqMass l π x =
      -((subProfileCount A l x : ℝ) / (profileCount l x : ℝ)) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) := by
  have hφ0 : (profileCount l x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (profileCount_pos_of_subProfileCount_pos hφA).ne'
  have hor := profileCount_mul_oracleFreqMass_eq A l π x hφA hφB
  have hsum := subProfileCount_cast_add_compl A l x
  apply mul_left_cancel₀ hφ0
  have hmul : (profileCount l x : ℝ) * (subOracleFreqMass Aᶜ l π x - oracleFreqMass l π x) =
      -(subProfileCount A l x : ℝ) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) := by
    rw [mul_sub, hor, ← hsum]; ring
  rw [hmul]; field_simp [hφ0]

/-- Exact formula for the oracle error reduction under partitioning. -/
theorem oracleFreqError_sub_subOracleFreqError_eq_mul_sq {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    oracleFreqError l π x - subOracleFreqError A l π x - subOracleFreqError Aᶜ l π x =
      ((subProfileCount A l x : ℝ) * (subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) ^ 2 := by
  have hφ0 : (profileCount l x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (profileCount_pos_of_subProfileCount_pos hφA).ne'
  have hsum := subProfileCount_cast_add_compl A l x
  rw [oracleFreqError_sub_subOracleFreqError_eq_add A l π x hφA hφB,
    subOracleFreqMass_sub_oracleFreqMass A l π x hφA hφB,
    subOracleFreqMass_compl_sub_oracleFreqMass A l π x hφA hφB, ← hsum]
  rw [← hsum] at hφ0
  field_simp [hφ0]; ring

/-- Exact two-level regret identity decomposing
`naturalFreqLoss l π πhatl x - twoLevelFreqLoss A l π πhatA πhatB x`. -/
theorem naturalFreqLoss_sub_twoLevelFreqLoss {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatl πhatA πhatB : ℝ) (x : Fin n → Fin d)
    (hφA : 0 < subProfileCount A l x) (hφB : 0 < subProfileCount Aᶜ l x) :
    naturalFreqLoss l π πhatl x - twoLevelFreqLoss A l π πhatA πhatB x =
      ((subProfileCount A l x : ℝ) * (subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) ^ 2 +
      (profileCount l x : ℝ) * (oracleFreqMass l π x - πhatl) ^ 2 -
      (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - πhatA) ^ 2 -
      (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - πhatB) ^ 2 := by
  have hφ : 0 < profileCount l x := profileCount_pos_of_subProfileCount_pos hφA
  rw [naturalFreqLoss_eq_oracle_add_estimator l π πhatl x hφ,
    twoLevelFreqLoss_eq_oracle_add_estimator A l π πhatA πhatB x hφA hφB]
  linarith [oracleFreqError_sub_subOracleFreqError_eq_mul_sq A l π x hφA hφB]

/-- Unconditional two-level regret identity holding for every `x : Fin n → Fin d`, including
the degenerate events `subProfileCount A l x = 0` and `subProfileCount Aᶜ l x = 0`. -/
theorem naturalFreqLoss_sub_twoLevelFreqLoss_uncond {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatl πhatA πhatB : ℝ) (x : Fin n → Fin d) :
    naturalFreqLoss l π πhatl x - twoLevelFreqLoss A l π πhatA πhatB x =
      (if 0 < subProfileCount A l x ∧ 0 < subProfileCount Aᶜ l x then
        ((subProfileCount A l x : ℝ) * (subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
          (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) ^ 2 else 0) +
      (profileCount l x : ℝ) * (oracleFreqMass l π x - πhatl) ^ 2 -
      (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - πhatA) ^ 2 -
      (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - πhatB) ^ 2 := by
  by_cases hφA : 0 < subProfileCount A l x <;> by_cases hφB : 0 < subProfileCount Aᶜ l x
  · simp only [hφA, hφB, and_self, ite_true]
    exact naturalFreqLoss_sub_twoLevelFreqLoss A l π πhatl πhatA πhatB x hφA hφB
  · have hB0 : subProfileCount Aᶜ l x = 0 := Nat.eq_zero_of_not_pos hφB
    have hSB : subFreqSet Aᶜ l x = ∅ := Finset.card_eq_zero.mp (by rwa [← subProfileCount_def])
    have hfreq : freqSet l x = subFreqSet A l x := by
      rw [← subFreqSet_union_compl A l x, hSB, Finset.union_empty]
    have hprof : profileCount l x = subProfileCount A l x := by
      rw [← subProfileCount_add_compl A l x, hB0, add_zero]
    have hmc : subFreqTotalMass Aᶜ l π x = 0 := by
      rw [subFreqTotalMass_def, hSB, Finset.sum_empty]
    have hmass : freqTotalMass l π x = subFreqTotalMass A l π x := by
      rw [← subFreqTotalMass_add_compl A l π x, hmc, add_zero]
    have hor : oracleFreqMass l π x = subOracleFreqMass A l π x := by
      rw [oracleFreqMass_def, subOracleFreqMass_def, hmass, hprof]
    have hnat : naturalFreqLoss l π πhatl x =
        subOracleFreqError A l π x +
          (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - πhatl) ^ 2 := by
      rw [naturalFreqLoss_def, hfreq]
      exact sum_subFreqSet_sq_sub_eq_subOracleFreqError_add A l π πhatl x hφA
    have htwo : twoLevelFreqLoss A l π πhatA πhatB x =
        subOracleFreqError A l π x +
          (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - πhatA) ^ 2 := by
      rw [twoLevelFreqLoss_def, hSB, Finset.sum_empty, add_zero]
      exact sum_subFreqSet_sq_sub_eq_subOracleFreqError_add A l π πhatA x hφA
    rw [hnat, htwo, hprof, hor]
    simp [hB0]
  · have hA0 : subProfileCount A l x = 0 := Nat.eq_zero_of_not_pos hφA
    have hSA : subFreqSet A l x = ∅ := Finset.card_eq_zero.mp (by rwa [← subProfileCount_def])
    have hfreq : freqSet l x = subFreqSet Aᶜ l x := by
      rw [← subFreqSet_union_compl A l x, hSA, Finset.empty_union]
    have hprof : profileCount l x = subProfileCount Aᶜ l x := by
      rw [← subProfileCount_add_compl A l x, hA0, zero_add]
    have hma : subFreqTotalMass A l π x = 0 := by
      rw [subFreqTotalMass_def, hSA, Finset.sum_empty]
    have hmass : freqTotalMass l π x = subFreqTotalMass Aᶜ l π x := by
      rw [← subFreqTotalMass_add_compl A l π x, hma, zero_add]
    have hor : oracleFreqMass l π x = subOracleFreqMass Aᶜ l π x := by
      rw [oracleFreqMass_def, subOracleFreqMass_def, hmass, hprof]
    have hnat : naturalFreqLoss l π πhatl x =
        subOracleFreqError Aᶜ l π x +
          (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - πhatl) ^ 2 := by
      rw [naturalFreqLoss_def, hfreq]
      exact sum_subFreqSet_sq_sub_eq_subOracleFreqError_add Aᶜ l π πhatl x hφB
    have htwo : twoLevelFreqLoss A l π πhatA πhatB x =
        subOracleFreqError Aᶜ l π x +
          (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - πhatB) ^ 2 := by
      rw [twoLevelFreqLoss_def, hSA, Finset.sum_empty, zero_add]
      exact sum_subFreqSet_sq_sub_eq_subOracleFreqError_add Aᶜ l π πhatB x hφB
    rw [hnat, htwo, hprof, hor]
    simp [hA0]
  · have hA0 : subProfileCount A l x = 0 := Nat.eq_zero_of_not_pos hφA
    have hB0 : subProfileCount Aᶜ l x = 0 := Nat.eq_zero_of_not_pos hφB
    have hSA : subFreqSet A l x = ∅ := Finset.card_eq_zero.mp (by rwa [← subProfileCount_def])
    have hSB : subFreqSet Aᶜ l x = ∅ := Finset.card_eq_zero.mp (by rwa [← subProfileCount_def])
    have hfreq : freqSet l x = ∅ := by
      rw [← subFreqSet_union_compl A l x, hSA, hSB, Finset.union_empty]
    have hprof : profileCount l x = 0 := by
      rw [← subProfileCount_add_compl A l x, hA0, hB0]
    simp [naturalFreqLoss_def, twoLevelFreqLoss_def, hfreq, hSA, hSB, hA0, hB0, hprof]

/-- Unconditional samplewise two-level regret lower bound dropping the nonnegative term
`profileCount l x * (oracleFreqMass l π x - πhatl) ^ 2`. -/
theorem naturalFreqLoss_sub_twoLevelFreqLoss_ge {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (π : EuclideanSpace ℝ (Fin d)) (πhatl πhatA πhatB : ℝ) (x : Fin n → Fin d) :
    (if 0 < subProfileCount A l x ∧ 0 < subProfileCount Aᶜ l x then
      ((subProfileCount A l x : ℝ) * (subProfileCount Aᶜ l x : ℝ) / (profileCount l x : ℝ)) *
        (subOracleFreqMass A l π x - subOracleFreqMass Aᶜ l π x) ^ 2 else 0) -
      (subProfileCount A l x : ℝ) * (subOracleFreqMass A l π x - πhatA) ^ 2 -
      (subProfileCount Aᶜ l x : ℝ) * (subOracleFreqMass Aᶜ l π x - πhatB) ^ 2 ≤
      naturalFreqLoss l π πhatl x - twoLevelFreqLoss A l π πhatA πhatB x := by
  rw [naturalFreqLoss_sub_twoLevelFreqLoss_uncond]
  linarith [mul_nonneg (Nat.cast_nonneg (profileCount l x))
    (sq_nonneg (oracleFreqMass l π x - πhatl))]

end RegretDecomposition

end Papers.arxiv_2601_08535
