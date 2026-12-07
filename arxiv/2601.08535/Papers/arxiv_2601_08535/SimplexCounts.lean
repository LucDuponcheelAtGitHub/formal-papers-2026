module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Section II-A: Probability Simplex, Euclidean Bridges, and Sample Counts

This module sets up the canonical Section II-A probability-simplex and sample-count carriers for
Haricharan Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side Information"*
(`arXiv:2601.08535v2`, lines 51–60):

* `EuclideanSpace ℝ (Fin d)` with canonical `Convex.probSimplex (Fin d)`,
  `Convex.probSimplexInt (Fin d)`, `Convex.simplexBarycenter (Fin d)`, `‖π‖`, `dist π π₀`, and
  `Metric.closedBall π₀ Δ` (`PaperLib.Analysis.Convex.SemiconvexSmooth`), bridged to
  `ProbabilityTheory.IsProbDist` (`PaperLib.Probability.ProbabilityMassFunction.Basic`).
* Subset mass `subsetMass π A`, sample occurrence counts `setCount S x` and `symbolCount i x`,
  frequency sets `freqSet l x`, and profile counts `profileCount l x`.

## Main declarations

* `Papers.arxiv_2601_08535.mem_probSimplex_iff_isProbDist`,
  `Papers.arxiv_2601_08535.mem_probSimplexInt_iff_pos_and_isProbDist`,
  `Papers.arxiv_2601_08535.norm_sq_eq_sum_sq`,
  `Papers.arxiv_2601_08535.norm_le_one_of_mem_probSimplex`,
  `Papers.arxiv_2601_08535.dist_sq_eq_sum_sq_sub`,
  `Papers.arxiv_2601_08535.subsetMass`.
* `Papers.arxiv_2601_08535.setCount`, `Papers.arxiv_2601_08535.symbolCount`,
  `Papers.arxiv_2601_08535.freqSet`, `Papers.arxiv_2601_08535.profileCount`.

## Source correspondence

* `main.tex`, Section II-A (lines 51–60).
-/

public section

open scoped BigOperators
open Convex ProbabilityTheory

namespace Papers.arxiv_2601_08535

/-! ### 1. Canonical Simplex & Euclidean $\ell_2$ Bridges -/

section SimplexAndL2

/-- A vector in `EuclideanSpace ℝ (Fin d)` lies in `Convex.probSimplex (Fin d)` iff its
coordinate function satisfies `ProbabilityTheory.IsProbDist`. -/
@[grind =]
lemma mem_probSimplex_iff_isProbDist {d : ℕ} {π : EuclideanSpace ℝ (Fin d)} :
    π ∈ probSimplex (Fin d) ↔ IsProbDist π.ofLp := by
  rw [mem_probSimplex_iff, isProbDist_iff]

/-- A vector in `EuclideanSpace ℝ (Fin d)` lies in `Convex.probSimplexInt (Fin d)` iff it is
strictly positive and sums to `1`. -/
lemma mem_probSimplexInt_iff_pos_and_isProbDist {d : ℕ} {π : EuclideanSpace ℝ (Fin d)} :
    π ∈ probSimplexInt (Fin d) ↔ (∀ i, 0 < π i) ∧ IsProbDist π.ofLp := by
  rw [mem_probSimplexInt_iff, mem_probSimplex_iff_isProbDist]; exact and_comm

/-- Every coordinate of `π ∈ probSimplexInt (Fin d)` is strictly positive. -/
lemma coord_pos_of_mem_probSimplexInt {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplexInt (Fin d)) (i : Fin d) : 0 < π i :=
  (mem_probSimplexInt_iff.mp hπ).2 i

/-- Every coordinate of `π ∈ probSimplex (Fin d)` is nonnegative. -/
lemma coord_nonneg_of_mem_probSimplex {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (i : Fin d) : 0 ≤ π i :=
  (mem_probSimplex_iff.mp hπ).1 i

/-- For `π ∈ probSimplex (Fin d)`, `∑ i, π i = 1`. -/
lemma sum_eq_one_of_mem_probSimplex {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) : ∑ i : Fin d, π i = 1 :=
  (mem_probSimplex_iff.mp hπ).2

/-- Coordinates of `π ∈ probSimplexInt (Fin d)` are strictly less than `1` when `d ≥ 2`. -/
lemma coord_lt_one_of_mem_probSimplexInt {d : ℕ} (hd : 2 ≤ d)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplexInt (Fin d)) (i : Fin d) :
    π i < 1 := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hji⟩ := exists_ne i
  have h1 : π j ≤ ∑ k ∈ Finset.univ.erase i, π k :=
    Finset.single_le_sum (fun k _ ↦ (mem_probSimplexInt_iff.mp hπ).2 k |>.le)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ π k) (Finset.mem_univ i)
  linarith [coord_pos_of_mem_probSimplexInt hπ j,
    sum_eq_one_of_mem_probSimplex (probSimplexInt_subset_probSimplex (Fin d) hπ)]

/-- Squared Euclidean norm `‖u‖ ^ 2 = ∑ i, u i ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
lemma norm_sq_eq_sum_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ sq_abs _

/-- Squared Euclidean distance `dist u v ^ 2 = ∑ i, (u i - v i) ^ 2`. -/
lemma dist_sq_eq_sum_sq_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    dist u v ^ 2 = ∑ i : Fin d, (u i - v i) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ sq_abs _

/-- Quadratic triangle inequality for squared Euclidean distance:
`dist u w ^ 2 ≤ 2 * dist u v ^ 2 + 2 * dist v w ^ 2`. -/
lemma dist_sq_le_two_mul_add {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    dist u w ^ 2 ≤ 2 * dist u v ^ 2 + 2 * dist v w ^ 2 := by
  simp only [dist_sq_eq_sum_sq_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : 0 ≤ ((u i - v i) - (v i - w i)) ^ 2 := sq_nonneg _
  linarith

/-- For any `π ∈ Convex.probSimplex (Fin d)`, `‖π‖ ^ 2 ≤ 1`. -/
lemma norm_sq_le_one_of_mem_probSimplex {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) : ‖π‖ ^ 2 ≤ 1 := by
  rw [norm_sq_eq_sum_sq, ← sum_eq_one_of_mem_probSimplex hπ]
  exact Finset.sum_le_sum fun i _ ↦ by
    nlinarith [coord_nonneg_of_mem_probSimplex hπ i, coord_le_one_of_mem_probSimplex hπ i]

/-- For any `π ∈ Convex.probSimplex (Fin d)`, `‖π‖ ≤ 1`. -/
lemma norm_le_one_of_mem_probSimplex {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) : ‖π‖ ≤ 1 := by
  nlinarith [norm_nonneg π, norm_sq_le_one_of_mem_probSimplex hπ]

/-- For `d ≥ 2` and `π ∈ Convex.probSimplexInt (Fin d)`, `‖π‖ ^ 2 < 1`. -/
lemma norm_sq_lt_one_of_mem_probSimplexInt {d : ℕ} (hd : 2 ≤ d)
    {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplexInt (Fin d)) : ‖π‖ ^ 2 < 1 := by
  rw [norm_sq_eq_sum_sq, ← sum_eq_one_of_mem_probSimplex (probSimplexInt_subset_probSimplex _ hπ)]
  have h0 : 0 < d := by omega
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, h0⟩, Finset.mem_univ _, ?_⟩
  · have hc := coord_pos_of_mem_probSimplexInt hπ i
    have hl := (coord_lt_one_of_mem_probSimplexInt hd hπ i).le
    nlinarith
  · have hc := coord_pos_of_mem_probSimplexInt hπ ⟨0, h0⟩
    have hl := coord_lt_one_of_mem_probSimplexInt hd hπ ⟨0, h0⟩
    nlinarith

/-- Probability mass $\pi_A = \sum_{i \in A} \pi_i$ of a subset `A`. -/
def subsetMass {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) (A : Finset (Fin d)) : ℝ :=
  ∑ i ∈ A, π i

/-- Unfolding formula for `subsetMass`. -/
lemma subsetMass_def {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) (A : Finset (Fin d)) :
    subsetMass π A = ∑ i ∈ A, π i := by rfl

/-- The subset mass of the empty set is `0`. -/
@[simp, grind =]
lemma subsetMass_empty {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) : subsetMass π ∅ = 0 := by
  simp [subsetMass_def]

/-- The subset mass of a singleton `{i}` is `π i`. -/
@[simp, grind =]
lemma subsetMass_singleton {d : ℕ} (π : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    subsetMass π {i} = π i := by
  simp [subsetMass_def]

/-- For `π ∈ probSimplex (Fin d)`, `subsetMass π Finset.univ = 1`. -/
@[grind =]
lemma subsetMass_univ {d : ℕ} {π : EuclideanSpace ℝ (Fin d)} (hπ : π ∈ probSimplex (Fin d)) :
    subsetMass π Finset.univ = 1 := by
  exact sum_eq_one_of_mem_probSimplex hπ

/-- For `π ∈ probSimplex (Fin d)`, `subsetMass π A + subsetMass π Aᶜ = 1`. -/
lemma subsetMass_add_compl {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) :
    subsetMass π A + subsetMass π Aᶜ = 1 := by
  rw [subsetMass_def, subsetMass_def, Finset.sum_add_sum_compl,
    sum_eq_one_of_mem_probSimplex hπ]

/-- For `π ∈ probSimplex (Fin d)`, `0 ≤ subsetMass π A`. -/
lemma subsetMass_nonneg {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) : 0 ≤ subsetMass π A := by
  exact Finset.sum_nonneg fun i _ ↦ coord_nonneg_of_mem_probSimplex hπ i

/-- For `π ∈ probSimplex (Fin d)`, `subsetMass π A ≤ 1`. -/
lemma subsetMass_le_one {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (A : Finset (Fin d)) : subsetMass π A ≤ 1 := by
  linarith [subsetMass_add_compl hπ A, subsetMass_nonneg hπ Aᶜ]

/-- For `π ∈ probSimplexInt (Fin d)` and nonempty `A`, `0 < subsetMass π A`. -/
lemma subsetMass_pos {d : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplexInt (Fin d)) {A : Finset (Fin d)} (hA : A.Nonempty) :
    0 < subsetMass π A := by
  exact Finset.sum_pos (fun i _ ↦ coord_pos_of_mem_probSimplexInt hπ i) hA

end SimplexAndL2

/-! ### 2. Sample Occurrence Counts, Frequency Sets $S_l$, and Profiles $\phi_l$ -/

section SampleCounts

/-- Number of sample occurrences $N_S(x) = \sum_{k=1}^n \mathbf{1}_{x_k \in S}$ in `S`. -/
def setCount {d n : ℕ} (S : Finset (Fin d)) (x : Fin n → Fin d) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ x k ∈ S).card

/-- Unfolding formula for `setCount`. -/
lemma setCount_def {d n : ℕ} (S : Finset (Fin d)) (x : Fin n → Fin d) :
    setCount S x = (Finset.univ.filter fun k : Fin n ↦ x k ∈ S).card := by rfl

/-- Number of occurrences $N_i(x) = \sum_{k=1}^n \mathbf{1}_{x_k = i}$ of symbol `i`. -/
def symbolCount {d n : ℕ} (i : Fin d) (x : Fin n → Fin d) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ x k = i).card

/-- Unfolding formula for `symbolCount`. -/
lemma symbolCount_def {d n : ℕ} (i : Fin d) (x : Fin n → Fin d) :
    symbolCount i x = (Finset.univ.filter fun k : Fin n ↦ x k = i).card := by rfl

/-- `setCount {i} x = symbolCount i x`. -/
@[simp, grind =]
lemma setCount_singleton {d n : ℕ} (i : Fin d) (x : Fin n → Fin d) :
    setCount {i} x = symbolCount i x := by
  simp [setCount_def, symbolCount_def]

/-- `setCount ∅ x = 0`. -/
@[simp, grind =]
lemma setCount_empty {d n : ℕ} (x : Fin n → Fin d) :
    setCount (∅ : Finset (Fin d)) x = 0 := by
  simp [setCount_def]

/-- `setCount Finset.univ x = n`. -/
@[simp, grind =]
lemma setCount_univ {d n : ℕ} (x : Fin n → Fin d) :
    setCount (Finset.univ : Finset (Fin d)) x = n := by
  simp [setCount_def]

/-- Indicator sum representation of `symbolCount`. -/
lemma symbolCount_eq_sum_ite {d n : ℕ} (i : Fin d) (x : Fin n → Fin d) :
    symbolCount i x = ∑ k : Fin n, if x k = i then 1 else 0 := by
  rw [symbolCount_def, Finset.card_filter]

/-- Indicator sum representation of `setCount`. -/
lemma setCount_eq_sum_ite {d n : ℕ} (S : Finset (Fin d)) (x : Fin n → Fin d) :
    setCount S x = ∑ k : Fin n, if x k ∈ S then 1 else 0 := by
  rw [setCount_def, Finset.card_filter]

/-- Subset occurrence count decomposition `setCount S x = ∑ i ∈ S, symbolCount i x`. -/
lemma setCount_eq_sum_symbolCount {d n : ℕ} (S : Finset (Fin d)) (x : Fin n → Fin d) :
    setCount S x = ∑ i ∈ S, symbolCount i x := by
  simp_rw [setCount_eq_sum_ite, symbolCount_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : x k ∈ S <;> simp [h]

/-- `∑ i, symbolCount i x = n`. -/
lemma sum_symbolCount_univ {d n : ℕ} (x : Fin n → Fin d) :
    ∑ i : Fin d, symbolCount i x = n := by
  rw [← setCount_eq_sum_symbolCount, setCount_univ]

/-- Every symbol count is at most `n`. -/
lemma symbolCount_le {d n : ℕ} (i : Fin d) (x : Fin n → Fin d) : symbolCount i x ≤ n := by
  simpa [symbolCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k ↦ x k = i)

/-- Every subset occurrence count is at most `n`. -/
lemma setCount_le {d n : ℕ} (S : Finset (Fin d)) (x : Fin n → Fin d) : setCount S x ≤ n := by
  simpa [setCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k ↦ x k ∈ S)

/-- `setCount A x + setCount Aᶜ x = n`. -/
lemma setCount_add_compl {d n : ℕ} (A : Finset (Fin d)) (x : Fin n → Fin d) :
    setCount A x + setCount Aᶜ x = n := by
  rw [setCount_eq_sum_symbolCount, setCount_eq_sum_symbolCount, Finset.sum_add_sum_compl,
    sum_symbolCount_univ]

/-- Frequency set $S_l(x) = \{i \in [d] : N_i(x) = l\}$ of symbols occurring `l` times. -/
def freqSet {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ symbolCount i x = l

/-- Unfolding formula for `freqSet`. -/
lemma freqSet_def {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    freqSet l x = Finset.univ.filter fun i : Fin d ↦ symbolCount i x = l := by rfl

/-- Membership in `freqSet l x` is equivalent to `symbolCount i x = l`. -/
@[simp, grind =]
lemma mem_freqSet_iff {d n : ℕ} {l : ℕ} {x : Fin n → Fin d} {i : Fin d} :
    i ∈ freqSet l x ↔ symbolCount i x = l := by
  simp [freqSet_def]

/-- Distinct frequency levels have disjoint frequency sets. -/
lemma disjoint_freqSet {d n : ℕ} {l₁ l₂ : ℕ} (h : l₁ ≠ l₂) (x : Fin n → Fin d) :
    Disjoint (freqSet l₁ x) (freqSet l₂ x) := by
  rw [Finset.disjoint_iff_ne]
  intro i hi j hj hij; subst hij
  rw [mem_freqSet_iff] at hi hj; exact h (hi.symm.trans hj)

/-- For `l > n`, `freqSet l x = ∅`. -/
lemma freqSet_eq_empty_of_lt {d n : ℕ} {l : ℕ} (hl : n < l) (x : Fin n → Fin d) :
    freqSet l x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi; rw [mem_freqSet_iff] at hi; have := symbolCount_le i x; omega

/-- Profile count $\phi_l(x) = |S_l(x)|$ of symbols occurring `l` times in `x`. -/
def profileCount {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) : ℕ :=
  (freqSet l x).card

/-- Unfolding formula for `profileCount`. -/
lemma profileCount_def {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    profileCount l x = (freqSet l x).card := by rfl

/-- For `l > n`, `profileCount l x = 0`. -/
lemma profileCount_eq_zero_of_lt {d n : ℕ} {l : ℕ} (hl : n < l) (x : Fin n → Fin d) :
    profileCount l x = 0 := by
  rw [profileCount_def, freqSet_eq_empty_of_lt hl, Finset.card_empty]

/-- Fiberwise decomposition of a sum over `Fin d` along `freqSet l x` for `0 ≤ l ≤ n`. -/
lemma sum_freqSet_range {d n : ℕ} {M : Type*} [AddCommMonoid M] (x : Fin n → Fin d)
    (g : Fin d → M) :
    ∑ l ∈ Finset.range (n + 1), ∑ i ∈ freqSet l x, g i = ∑ i : Fin d, g i := by
  apply Finset.sum_fiberwise_of_maps_to
  intro i _; rw [Finset.mem_range]; exact Nat.lt_succ_of_le (symbolCount_le i x)

/-- `∑ l ∈ Finset.range (n + 1), profileCount l x = d`. -/
lemma sum_profileCount_range {d n : ℕ} (x : Fin n → Fin d) :
    ∑ l ∈ Finset.range (n + 1), profileCount l x = d := by
  simp only [profileCount_def, Finset.card_eq_sum_ones]; rw [sum_freqSet_range]; simp

/-- `∑ l ∈ Finset.range (n + 1), l * profileCount l x = n`. -/
lemma sum_mul_profileCount_range {d n : ℕ} (x : Fin n → Fin d) :
    ∑ l ∈ Finset.range (n + 1), l * profileCount l x = n := by
  have h1 : ∀ l ∈ Finset.range (n + 1),
      l * profileCount l x = ∑ i ∈ freqSet l x, symbolCount i x := by
    intro l _
    rw [profileCount_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ (mem_freqSet_iff.mp hi).symm
  rw [Finset.sum_congr rfl h1, sum_freqSet_range, sum_symbolCount_univ]

/-- For every `l` and `A ⊆ [d]`, `l * (freqSet l x ∩ A).card ≤ setCount A x`. -/
lemma mul_card_filter_freqSet_le_setCount {d n : ℕ} (A : Finset (Fin d)) (l : ℕ)
    (x : Fin n → Fin d) : l * (freqSet l x ∩ A).card ≤ setCount A x := by
  rw [setCount_eq_sum_symbolCount, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  have h1 : ∑ i ∈ freqSet l x ∩ A, l = ∑ i ∈ freqSet l x ∩ A, symbolCount i x :=
    Finset.sum_congr rfl fun i hi ↦ (mem_freqSet_iff.mp (Finset.mem_inter.mp hi).1).symm
  rw [h1]; exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- For every frequency `l`, `l * profileCount l x ≤ n`. -/
lemma mul_profileCount_le {d n : ℕ} (l : ℕ) (x : Fin n → Fin d) :
    l * profileCount l x ≤ n := by
  simpa [profileCount_def] using
    mul_card_filter_freqSet_le_setCount (Finset.univ : Finset (Fin d)) l x

end SampleCounts

end Papers.arxiv_2601_08535
