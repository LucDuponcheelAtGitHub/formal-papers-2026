module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.IndepSet
public import Papers.arxiv_2610_12912.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# First Moment Breakdown and Forbiddance Digraph Cycle Analysis

Formalization of Section 3 of Amit et al.,
*Product and Quotient Set Dominance in Finite Groups* (`arXiv:2610.12912v1`), expressing the first
moment $M_1(G)$ via independent sets of the single-element forbiddance digraphs
`forbProdDigraph` and `forbQuotDigraph`, identifying both digraphs as functional
digraphs of permutations `forbProdPerm` and `forbQuotPerm`, computing their cycle
structures, and establishing the asymptotic bounds for the quotient and product sums.

## Main declarations

- Real numerical and power identities: `sqrt_three_pow_eq_rpow`,
  `rpow_seven_quarter_lt_sqrt_three`, `rpow_seven_quarter_lt`,
  `rpow_three_quarter_mul_seven_eighth_lt`.
- First-moment breakdown and independent-set identities:
  `forbProdDigraph_merrifieldSimmonsIndex_eq`,
  `forbQuotDigraph_merrifieldSimmonsIndex_eq`,
  `momentSum_one_eq_card_notMem`, `momentSum_one_eq`.
- Functional digraph permutations and iterate formulas:
  `forbProdPerm`, `forbProdPerm_def`, `forbProdPerm_apply`,
  `forbProdPerm_symm_apply`, `forbQuotPerm`, `forbQuotPerm_def`,
  `forbQuotPerm_apply`, `forbQuotPerm_symm_apply`,
  `forbProdDigraph_eq_ofFun`, `forbQuotDigraph_eq_ofFun`,
  `forbProdDigraph_merrifieldSimmonsIndex_eq_prod_orbit`,
  `forbQuotDigraph_merrifieldSimmonsIndex_eq_prod_orbit`,
  `forbQuotPerm_iterate`, `forbProdPerm_iterate_two_mul`,
  `forbProdPerm_iterate_two_mul_add_one`, `forbProdPerm_iterate_two_mul_sub_one`.
- Quotient forbiddance formulas and bounds:
  `minimalPeriod_forbQuotPerm`, `forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas`,
  `prod_lucas_le_rpow_seven_div_four_of_sum_eq`,
  `sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds`.
- Product forbiddance analysis (central, general centralizer bound, non-central, Jensen, sum):
  `forbProdPerm_iterate_two_of_mem_center`,
  `minimalPeriod_forbProdPerm_eq_one_iff`,
  `minimalPeriod_forbProdPerm_eq_two_iff_of_mem_center`,
  `Group.two_dvd_card_sub_squareRootCount_of_mem_center`,
  `forbProdDigraph_merrifieldSimmonsIndex_of_mem_center`,
  `forbProdDigraph_merrifieldSimmonsIndex_cast_of_mem_center`,
  `mem_centralizer_of_minimalPeriod_forbProdPerm_eq_two`,
  `card_minimalPeriod_forbProdPerm_eq_two_le_card_centralizer`,
  `forbProdDigraph_merrifieldSimmonsIndex_le_of_card_centralizer_le`,
  `Group.card_centralizer_le_half_of_notMem_center`,
  `forbProdDigraph_merrifieldSimmonsIndex_le_of_notMem_center`,
  `forbProdDigraph_merrifieldSimmonsIndex_lt_of_notMem_center`,
  `sum_forbProdDigraph_merrifieldSimmonsIndex_eq_center_add`,
  `centerCard_mul_rpow_sqrt_three_le_sum_center`,
  `sum_forbProdDigraph_merrifieldSimmonsIndex_bounds`.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`), Section 3:
- `\label{eq:exp_breakdown}`: `momentSum_one_eq_card_notMem`.
- `\label{eq:prod_indep_id}`: `forbProdDigraph_merrifieldSimmonsIndex_eq`.
- `\label{eq:quot_indep_id}`: `forbQuotDigraph_merrifieldSimmonsIndex_eq`.
- `\label{lem:M1_sum}`, `\label{eq:M1_sum}`: `momentSum_one_eq`.
- `\label{lem:disjoint_cycles}`: `forbProdPerm`, `forbQuotPerm`,
  `forbProdDigraph_eq_ofFun`, `forbQuotDigraph_eq_ofFun`.
- `\label{lem:pgqg_forms}`,
  `\label{eq:pg_even_form}`:
  `forbQuotPerm_iterate`, `forbProdPerm_iterate_two_mul`,
  `forbProdPerm_iterate_two_mul_add_one`, `forbProdPerm_iterate_two_mul_sub_one`.
- `\label{rmk:lucas_forbiddance}`, `\label{eq:indeps_in_disj_graphs}`:
  `forbProdDigraph_merrifieldSimmonsIndex_eq_prod_orbit`,
  `forbQuotDigraph_merrifieldSimmonsIndex_eq_prod_orbit`.
- `\label{lem:FQ_form}`: `forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas`.
- `\label{lem:lucas_asym}`: `prod_lucas_le_rpow_seven_div_four_of_sum_eq`.
- `\label{cor:FQ_asym}`, `\label{eq:FQ_asym}`:
  `sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds`.
- `\label{eq:noncentral_P}`: `forbProdDigraph_merrifieldSimmonsIndex_le_of_notMem_center`,
  `forbProdDigraph_merrifieldSimmonsIndex_lt_of_notMem_center`.
- `\label{eq:FP_true_sum}`: `sum_forbProdDigraph_merrifieldSimmonsIndex_eq_center_add`.
- `\label{eq:jensen}`: `centerCard_mul_rpow_sqrt_three_le_sum_center`.
- `\label{lem:FP_asym}`, `\label{eq:FP_asym}`:
  `sum_forbProdDigraph_merrifieldSimmonsIndex_bounds`.

## Formalization Notes

None.
-/

@[expose] public section


namespace Papers.arxiv_2610_12912
open scoped Finset


/-- Express `(Real.sqrt 3) ^ n` as a real power `(3 : ℝ) ^ ((n : ℝ) / 2)`. -/
theorem sqrt_three_pow_eq_rpow (n : ℕ) :
    (Real.sqrt 3) ^ n = (3 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 2)) n,
    ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- The fourth root of `7` is strictly smaller than `Real.sqrt 3`. -/
theorem rpow_seven_quarter_lt_sqrt_three : (7 : ℝ) ^ ((1 : ℝ) / 4) < Real.sqrt 3 := by
  have h4 : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (Real.sqrt 3) ^ 4 := by
    rw [← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    have hs4 : (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 := by ring
    rw [hs4, Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (Real.sqrt_nonneg 3) h4

/-- Numerical bound `(7 : ℝ) ^ ((1 : ℝ) / 4) < 1.68`. -/
theorem rpow_seven_quarter_lt : (7 : ℝ) ^ ((1 : ℝ) / 4) < (1.68 : ℝ) := by
  have h4 : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (1.68 : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4

/-- Numerical bound `(3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8) < 1.68`. -/
theorem rpow_three_quarter_mul_seven_eighth_lt :
    (3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8) < (1.68 : ℝ) := by
  have h8 : ((3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 < (1.68 : ℝ) ^ 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 4)) 8,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 8)) 8,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) h8



section FirstMomentIdentities

/-- Independent-set exclusion identity for `forbProdDigraph`:
`i(F_P(g)) = #{A : Finset G | g ∉ (prodSet A)}`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G] (g : G)
    [DecidablePred fun A : Finset G ↦ g ∉ (prodSet A)] :
    (forbProdDigraph G g).merrifieldSimmonsIndex = #{A : Finset G | g ∉ (prodSet A)} := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  congr 1
  ext A
  simp only [Digraph.mem_indepFinsets, forbProdDigraph_adj, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_prodSet_iff]
  push Not
  exact ⟨fun h x hx y hy ↦ h hx hy, fun h _ _ hx hy ↦ h _ hx _ hy⟩

/-- Independent-set exclusion identity for `forbQuotDigraph`:
`i(F_Q(g)) = #{A : Finset G | g ∉ (quotSet A)}`. -/
theorem forbQuotDigraph_merrifieldSimmonsIndex_eq {G : Type*} [Group G] [Fintype G] (g : G)
    [DecidablePred fun A : Finset G ↦ g ∉ (quotSet A)] :
    (forbQuotDigraph G g).merrifieldSimmonsIndex = #{A : Finset G | g ∉ (quotSet A)} := by
  rw [Digraph.merrifieldSimmonsIndex_def]
  congr 1
  ext A
  simp only [Digraph.mem_indepFinsets, forbQuotDigraph_adj, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_quotSet_iff]
  push Not
  exact ⟨fun h x hx y hy ↦ h hx hy, fun h _ _ hx hy ↦ h _ hx _ hy⟩

/-- Exclusion-count breakdown for the first moment `M_1(G)`:
`momentSum G 1 = ∑ g : G, (#{A : Finset G | g ∉ quotSet A} - #{A : Finset G | g ∉ prodSet A})`. -/
theorem momentSum_one_eq_card_notMem (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    momentSum G 1 =
      ∑ g : G,
        ((#{A : Finset G | g ∉ (quotSet A)} : ℤ) - (#{A : Finset G | g ∉ (prodSet A)} : ℤ)) := by
  have hcard_mem : ∀ S : Finset G, (S.card : ℤ) = ∑ g : G, if g ∈ S then (1 : ℤ) else 0 :=
    fun S ↦ by simp [Finset.sum_ite_mem]
  have hdiff : ∀ A : Finset G, (prodQuotDiff A) ^ 1 =
      ∑ g : G, ((if g ∈ (prodSet A) then (1 : ℤ) else 0) -
        if g ∈ (quotSet A) then (1 : ℤ) else 0) := by
    intro A
    rw [pow_one, prodQuotDiff_def, hcard_mem (prodSet A), hcard_mem (quotSet A),
      Finset.sum_sub_distrib]
  rw [momentSum_def]
  simp_rw [hdiff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_sub_distrib]
  have hpart_prod : #{A : Finset G | g ∈ (prodSet A)} + #{A : Finset G | g ∉ (prodSet A)} =
      2 ^ Fintype.card G := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
  have hpart_quot : #{A : Finset G | g ∈ (quotSet A)} + #{A : Finset G | g ∉ (quotSet A)} =
      2 ^ Fintype.card G := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]
  have hsum_prod : (∑ A : Finset G, if g ∈ (prodSet A) then (1 : ℤ) else 0) =
      (#{A : Finset G | g ∈ (prodSet A)} : ℤ) := by
    simp
  have hsum_quot : (∑ A : Finset G, if g ∈ (quotSet A) then (1 : ℤ) else 0) =
      (#{A : Finset G | g ∈ (quotSet A)} : ℤ) := by
    simp
  rw [hsum_prod, hsum_quot]
  omega

/-- First-moment forbiddance identity:
`M_1(G) = ∑ g : G, (i(F_Q(g)) - i(F_P(g)))`. -/
theorem momentSum_one_eq (G : Type*) [Group G] [Fintype G] :
    momentSum G 1 =
      ∑ g : G,
        (((forbQuotDigraph G g).merrifieldSimmonsIndex : ℤ) -
          ((forbProdDigraph G g).merrifieldSimmonsIndex : ℤ)) := by
  classical
  rw [momentSum_one_eq_card_notMem]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [forbQuotDigraph_merrifieldSimmonsIndex_eq, forbProdDigraph_merrifieldSimmonsIndex_eq]

end FirstMomentIdentities

section FunctionalPermutations

/-- The product-forbiddance permutation `x ↦ x⁻¹ * g` on `G`, whose functional digraph is
`forbProdDigraph G g`. -/
def forbProdPerm (G : Type*) [Group G] (g : G) : Equiv.Perm G where
  toFun x := x⁻¹ * g
  invFun x := g * x⁻¹
  left_inv x := by simp
  right_inv x := by simp

/-- Definitional unfolding of `forbProdPerm`. -/
lemma forbProdPerm_def (G : Type*) [Group G] (g : G) :
    forbProdPerm G g = ⟨fun x ↦ x⁻¹ * g, fun x ↦ g * x⁻¹, by intro x; simp, by intro x; simp⟩ :=
  rfl

/-- Evaluation of `forbProdPerm`. -/
@[simp, grind =]
theorem forbProdPerm_apply {G : Type*} [Group G] (g x : G) :
    forbProdPerm G g x = x⁻¹ * g := rfl

/-- Evaluation of `(forbProdPerm G g).symm`. -/
@[simp, grind =]
theorem forbProdPerm_symm_apply {G : Type*} [Group G] (g x : G) :
    (forbProdPerm G g).symm x = g * x⁻¹ := rfl

/-- The quotient-forbiddance permutation `x ↦ g⁻¹ * x` on `G`, whose functional digraph is
`forbQuotDigraph G g`. -/
def forbQuotPerm (G : Type*) [Group G] (g : G) : Equiv.Perm G where
  toFun x := g⁻¹ * x
  invFun x := g * x
  left_inv x := by simp
  right_inv x := by simp

/-- Definitional unfolding of `forbQuotPerm`. -/
lemma forbQuotPerm_def (G : Type*) [Group G] (g : G) :
    forbQuotPerm G g = ⟨fun x ↦ g⁻¹ * x, fun x ↦ g * x, by intro x; simp, by intro x; simp⟩ :=
  rfl

/-- Evaluation of `forbQuotPerm`. -/
@[simp, grind =]
theorem forbQuotPerm_apply {G : Type*} [Group G] (g x : G) :
    forbQuotPerm G g x = g⁻¹ * x := rfl

/-- Evaluation of `(forbQuotPerm G g).symm`. -/
@[simp, grind =]
theorem forbQuotPerm_symm_apply {G : Type*} [Group G] (g x : G) :
    (forbQuotPerm G g).symm x = g * x := rfl

/-- `forbProdDigraph G g` is the functional digraph of the permutation
`forbProdPerm G g` (and hence decomposes into disjoint cycles when `G` is finite). -/
theorem forbProdDigraph_eq_ofFun (G : Type*) [Group G] (g : G) :
    forbProdDigraph G g = Digraph.ofFun (forbProdPerm G g) := by
  ext x y
  rw [forbProdDigraph_adj, Digraph.ofFun_adj, forbProdPerm_apply]
  exact ⟨fun h ↦ eq_inv_mul_of_mul_eq h, fun h ↦ by rw [h, mul_inv_cancel_left]⟩

/-- `forbQuotDigraph G g` is the functional digraph of the permutation
`forbQuotPerm G g` (and hence decomposes into disjoint cycles when `G` is finite). -/
theorem forbQuotDigraph_eq_ofFun (G : Type*) [Group G] (g : G) :
    forbQuotDigraph G g = Digraph.ofFun (forbQuotPerm G g) := by
  ext x y
  rw [forbQuotDigraph_adj, Digraph.ofFun_adj, forbQuotPerm_apply]
  exact ⟨fun h ↦ by rw [← h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one],
    fun h ↦ by rw [h, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩

/-- Orbit-Lucas factorization of the Merrifield–Simmons index of `forbProdDigraph G g`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_eq_prod_orbit (G : Type*) [Group G] [Fintype G]
    (g : G) [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (forbProdPerm G g)) G))]
    [∀ c : Quotient (MulAction.orbitRel (Subgroup.zpowers (forbProdPerm G g)) G),
      Fintype {v : G |
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (forbProdPerm G g)) G) v = c}] :
    (forbProdDigraph G g).merrifieldSimmonsIndex =
      ∏ c : Quotient (MulAction.orbitRel (Subgroup.zpowers (forbProdPerm G g)) G),
        Nat.lucas (Fintype.card {v : G |
          Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (forbProdPerm G g)) G) v = c}) := by
  rw [forbProdDigraph_eq_ofFun]
  exact Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_orbit (forbProdPerm G g)

/-- Orbit-Lucas factorization of the Merrifield–Simmons index of `forbQuotDigraph G g`. -/
theorem forbQuotDigraph_merrifieldSimmonsIndex_eq_prod_orbit (G : Type*) [Group G] [Fintype G]
    (g : G) [Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (forbQuotPerm G g)) G))]
    [∀ c : Quotient (MulAction.orbitRel (Subgroup.zpowers (forbQuotPerm G g)) G),
      Fintype {v : G |
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (forbQuotPerm G g)) G) v = c}] :
    (forbQuotDigraph G g).merrifieldSimmonsIndex =
      ∏ c : Quotient (MulAction.orbitRel (Subgroup.zpowers (forbQuotPerm G g)) G),
        Nat.lucas (Fintype.card {v : G |
          Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (forbQuotPerm G g)) G) v = c}) := by
  rw [forbQuotDigraph_eq_ofFun]
  exact Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_orbit (forbQuotPerm G g)

/-- Explicit iterate formula for `forbQuotPerm`: `(forbQuotPerm G g)^[n] x = g⁻¹ ^ n * x`. -/
theorem forbQuotPerm_iterate {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (forbQuotPerm G g)^[n] x = g⁻¹ ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, forbQuotPerm_apply, pow_succ', mul_assoc]

private lemma forbProdPerm_iterate_even_and_odd {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (forbProdPerm G g)^[2 * n] x = g⁻¹ ^ n * x * g ^ n ∧
      (forbProdPerm G g)^[2 * n + 1] x = g⁻¹ ^ n * x⁻¹ * g ^ (n + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have heven : (forbProdPerm G g)^[2 * (n + 1)] x = g⁻¹ ^ (n + 1) * x * g ^ (n + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply', ih.2,
        forbProdPerm_apply]
      simp only [mul_inv_rev, inv_inv, inv_pow, mul_assoc]
      rw [← pow_succ, ← inv_pow, ← mul_assoc]
    have hodd : (forbProdPerm G g)^[2 * (n + 1) + 1] x =
        g⁻¹ ^ (n + 1) * x⁻¹ * g ^ (n + 1 + 1) := by
      rw [Function.iterate_succ_apply', heven, forbProdPerm_apply]
      simp only [mul_inv_rev, inv_inv, inv_pow, mul_assoc]
      rw [← pow_succ, ← inv_pow, ← mul_assoc]
    exact ⟨heven, hodd⟩

/-- Even iterate formula for `forbProdPerm`:
`(forbProdPerm G g)^[2 * n] x = g⁻¹ ^ n * x * g ^ n`. -/
theorem forbProdPerm_iterate_two_mul {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (forbProdPerm G g)^[2 * n] x = g⁻¹ ^ n * x * g ^ n :=
  (forbProdPerm_iterate_even_and_odd g x n).1

/-- Odd iterate formula for `forbProdPerm`:
`(forbProdPerm G g)^[2 * n + 1] x = g⁻¹ ^ n * x⁻¹ * g ^ (n + 1)`. -/
theorem forbProdPerm_iterate_two_mul_add_one {G : Type*} [Group G] (g x : G) (n : ℕ) :
    (forbProdPerm G g)^[2 * n + 1] x = g⁻¹ ^ n * x⁻¹ * g ^ (n + 1) :=
  (forbProdPerm_iterate_even_and_odd g x n).2

/-- Shifted odd iterate formula for `forbProdPerm` (`1 ≤ n`):
`(forbProdPerm G g)^[2 * n - 1] x = g⁻¹ ^ (n - 1) * x⁻¹ * g ^ n`. -/
theorem forbProdPerm_iterate_two_mul_sub_one {G : Type*} [Group G] (g x : G) {n : ℕ}
    (hn : 1 ≤ n) :
    (forbProdPerm G g)^[2 * n - 1] x = g⁻¹ ^ (n - 1) * x⁻¹ * g ^ n := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, forbProdPerm_iterate_two_mul_add_one,
    show n - 1 + 1 = n by omega]

end FunctionalPermutations

section QuotientForbiddance

/-- Every element `x : G` has minimal period `orderOf g` under `forbQuotPerm G g`. -/
theorem minimalPeriod_forbQuotPerm {G : Type*} [Group G] (g x : G) :
    Function.minimalPeriod (forbQuotPerm G g) x = orderOf g := by
  have hper_iff : ∀ n : ℕ, Function.IsPeriodicPt (forbQuotPerm G g) n x ↔ orderOf g ∣ n := by
    intro n
    rw [Function.IsPeriodicPt, Function.IsFixedPt, forbQuotPerm_iterate, mul_eq_right,
      inv_pow, inv_eq_one, orderOf_dvd_iff_pow_eq_one]
  refine Nat.dvd_antisymm ?_ ?_
  · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((hper_iff (orderOf g)).mpr dvd_rfl)
  · exact (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod (forbQuotPerm G g) x)

/-- Exact Lucas power formula for `forbQuotDigraph`:
`i(F_Q(g)) = Nat.lucas (orderOf g) ^ (Fintype.card G / orderOf g)`. -/
theorem forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas {G : Type*} [Group G] [Fintype G]
    (g : G) :
    (forbQuotDigraph G g).merrifieldSimmonsIndex =
      Nat.lucas (orderOf g) ^ (Fintype.card G / orderOf g) := by
  rw [forbQuotDigraph_eq_ofFun]
  exact Digraph.ofFun_merrifieldSimmonsIndex_of_forall_minimalPeriod_eq
    (forbQuotPerm G g) (orderOf_pos g) (minimalPeriod_forbQuotPerm g)

/-- Sum-constrained Lucas product bound: if positive integers `a i ≠ 2` for `i ∈ s` sum to `N`,
then `∏ i ∈ s, (Nat.lucas (a i) : ℝ) ≤ (7 : ℝ) ^ ((N : ℝ) / 4)`. -/
theorem prod_lucas_le_rpow_seven_div_four_of_sum_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    {N : ℕ} (ha : ∀ i ∈ s, 1 ≤ a i ∧ a i ≠ 2) (hsum : ∑ i ∈ s, a i = N) :
    ∏ i ∈ s, (Nat.lucas (a i) : ℝ) ≤ (7 : ℝ) ^ ((N : ℝ) / 4) := by
  have h := Real.prod_lucas_le_rpow_seven_div_four s a ha
  rwa [← Nat.cast_sum, hsum] at h

/-- Asymptotic bounds for the quotient forbiddance sum:
`T * √3^|G| ≤ ∑ g : G, i(F_Q(g)) ≤ T * √3^|G| + (|G| - T) * 7^(|G|/4)`. -/
theorem sum_forbQuotDigraph_merrifieldSimmonsIndex_bounds (G : Type*) [Group G] [Fintype G] :
    (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G ≤
      ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) ∧
    ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
        (Fintype.card G - involutionCount G : ℝ) * (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
  classical
  let s2 := Finset.univ.filter fun g : G ↦ orderOf g = 2
  let sne := Finset.univ.filter fun g : G ↦ orderOf g ≠ 2
  have hs2_card : s2.card = involutionCount G := by rw [involutionCount_def]
  have hsne_card : sne.card = Fintype.card G - involutionCount G := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (p := fun g : G ↦ orderOf g = 2)
    rw [Finset.card_univ, hs2_card] at hpart
    change involutionCount G + sne.card = Fintype.card G at hpart
    omega
  have hsplit : ∑ g : G, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) =
      ∑ g ∈ s2, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) +
        ∑ g ∈ sne, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G ↦ orderOf g = 2)
      (fun g ↦ ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ))).symm
  have hs2_sum : ∑ g ∈ s2, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) =
      (involutionCount G : ℝ) * (Real.sqrt 3) ^ Fintype.card G := by
    have hterm : ∀ g ∈ s2, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) =
        (Real.sqrt 3) ^ Fintype.card G := fun g hg ↦ by
      have hord : orderOf g = 2 := (Finset.mem_filter.mp hg).2
      have hdvd : 2 ∣ Fintype.card G := hord ▸ orderOf_dvd_card (x := g)
      rw [forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas, hord, Nat.lucas_two, Nat.cast_pow,
        Nat.cast_ofNat]
      conv_lhs =>
        rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), ← pow_mul, Nat.mul_div_cancel' hdvd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hs2_card]
  have hsne_nonneg : 0 ≤ ∑ g ∈ sne, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsne_le : ∑ g ∈ sne, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      (Fintype.card G - involutionCount G : ℝ) * (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
    have hterm : ∀ g ∈ sne, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
        (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := fun g hg ↦ by
      have hne : orderOf g ≠ 2 := (Finset.mem_filter.mp hg).2
      have hpos : 1 ≤ orderOf g := orderOf_pos g
      rw [forbQuotDigraph_merrifieldSimmonsIndex_eq_lucas]
      push_cast
      have hconst := prod_lucas_le_rpow_seven_div_four_of_sum_eq
        (Finset.univ : Finset (Fin (Fintype.card G / orderOf g))) (fun _ ↦ orderOf g)
        (N := Fintype.card G) (fun _ _ ↦ ⟨hpos, hne⟩) (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          exact Nat.mul_div_cancel' orderOf_dvd_card)
      simpa using hconst
    calc
      ∑ g ∈ sne, ((forbQuotDigraph G g).merrifieldSimmonsIndex : ℝ)
        ≤ ∑ _g ∈ sne, (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := Finset.sum_le_sum hterm
      _ = ((sne.card : ℕ) : ℝ) * (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card G - involutionCount G : ℝ) * (7 : ℝ) ^ ((Fintype.card G : ℝ) / 4) := by
          rw [hsne_card, Nat.cast_sub (involutionCount_lt_card G).le]
  rw [hsplit, hs2_sum]
  exact ⟨le_add_of_nonneg_right hsne_nonneg, add_le_add le_rfl hsne_le⟩

end QuotientForbiddance

section ProductForbiddance

/-- For a central element `g ∈ Subgroup.center G`, the second iterate of `forbProdPerm G g`
is the identity. -/
theorem forbProdPerm_iterate_two_of_mem_center {G : Type*} [Group G] {g : G}
    (hg : g ∈ Subgroup.center G) (x : G) :
    (forbProdPerm G g)^[2] x = x := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, forbProdPerm_iterate_two_mul, pow_one, pow_one, mul_assoc,
    Subgroup.mem_center_iff.mp hg x, inv_mul_cancel_left]

/-- For any `g : G`, `x` is a fixed point (`minimalPeriod = 1`) of `forbProdPerm G g` if and
only if `x ^ 2 = g`. -/
theorem minimalPeriod_forbProdPerm_eq_one_iff {G : Type*} [Group G] (g x : G) :
    Function.minimalPeriod (forbProdPerm G g) x = 1 ↔ x ^ 2 = g := by
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
  change forbProdPerm G g x = x ↔ x ^ 2 = g
  rw [forbProdPerm_apply, sq]
  exact ⟨fun h ↦ (eq_mul_of_inv_mul_eq h).symm, fun h ↦ by rw [← h, inv_mul_cancel_left]⟩

/-- For a central element `g ∈ Subgroup.center G`, `x` lies in a `2`-cycle (`minimalPeriod = 2`)
of `forbProdPerm G g` if and only if `x ^ 2 ≠ g`. -/
theorem minimalPeriod_forbProdPerm_eq_two_iff_of_mem_center {G : Type*} [Group G] [Finite G]
    {g : G} (hg : g ∈ Subgroup.center G) (x : G) :
    Function.minimalPeriod (forbProdPerm G g) x = 2 ↔ x ^ 2 ≠ g := by
  constructor
  · intro h2 hsq
    have h1 := (minimalPeriod_forbProdPerm_eq_one_iff g x).mpr hsq
    omega
  · intro hne
    have hpos : 0 < Function.minimalPeriod (forbProdPerm G g) x :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ((forbProdPerm G g).injective.mem_periodicPts x)
    have hle : Function.minimalPeriod (forbProdPerm G g) x ≤ 2 :=
      Function.IsPeriodicPt.minimalPeriod_le (by decide)
        (forbProdPerm_iterate_two_of_mem_center hg x)
    have hne1 : Function.minimalPeriod (forbProdPerm G g) x ≠ 1 :=
      fun h1 ↦ hne ((minimalPeriod_forbProdPerm_eq_one_iff g x).mp h1)
    omega

private lemma card_sq_ne_eq_card_sub_squareRootCount {G : Type*} [Group G] [Fintype G] (g : G)
    [DecidablePred fun x : G ↦ x ^ 2 ≠ g] :
    #{x : G | x ^ 2 ≠ g} = Fintype.card G - squareRootCount G g := by
  classical
  have h1 : #{x : G | x ^ 2 = g} = squareRootCount G g := by
    rw [squareRootCount_def]
  have h2 : #{x : G | x ^ 2 ≠ g} = #{x : G | ¬ x ^ 2 = g} := by congr 1
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (p := fun x : G ↦ x ^ 2 = g)
  rw [Finset.card_univ] at hpart
  omega

/-- For `g ∈ Subgroup.center G`, `Fintype.card G - squareRootCount G g` is even. -/
theorem two_dvd_card_sub_squareRootCount_of_mem_center {G : Type*} [Group G] [Fintype G]
    {g : G} (hg : g ∈ Subgroup.center G) :
    2 ∣ Fintype.card G - squareRootCount G g := by
  classical
  have hmul := Digraph.mul_permCycleLengthCount_eq (forbProdPerm G g) 2
  have hfilt : (Finset.univ.filter fun x : G ↦ Function.minimalPeriod (forbProdPerm G g) x = 2) =
      Finset.univ.filter fun x : G ↦ x ^ 2 ≠ g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      minimalPeriod_forbProdPerm_eq_two_iff_of_mem_center hg x]
  rw [hfilt, card_sq_ne_eq_card_sub_squareRootCount] at hmul
  exact ⟨Digraph.permCycleLengthCount (forbProdPerm G g) 2, hmul.symm⟩

/-- Exact formula for `i(F_P(g))` when `g ∈ Subgroup.center G`:
`i(F_P(g)) = 3 ^ ((|G| - r(g)) / 2)`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_of_mem_center {G : Type*} [Group G] [Fintype G]
    {g : G} (hg : g ∈ Subgroup.center G) :
    (forbProdDigraph G g).merrifieldSimmonsIndex =
      3 ^ ((Fintype.card G - squareRootCount G g) / 2) := by
  classical
  have hmul := Digraph.mul_permCycleLengthCount_eq (forbProdPerm G g) 2
  have hfilt : (Finset.univ.filter fun x : G ↦ Function.minimalPeriod (forbProdPerm G g) x = 2) =
      Finset.univ.filter fun x : G ↦ x ^ 2 ≠ g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      minimalPeriod_forbProdPerm_eq_two_iff_of_mem_center hg x]
  rw [hfilt, card_sq_ne_eq_card_sub_squareRootCount] at hmul
  have hc2 : Digraph.permCycleLengthCount (forbProdPerm G g) 2 =
      (Fintype.card G - squareRootCount G g) / 2 := by omega
  rw [forbProdDigraph_eq_ofFun, Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_divisors
    (forbProdPerm G g) (by decide) (forbProdPerm_iterate_two_of_mem_center hg),
    show (2 : ℕ).divisors = {1, 2} from by decide, Finset.prod_pair (by decide),
    Nat.lucas_one, Nat.lucas_two, one_pow, one_mul, hc2]

/-- Real-cast form of `forbProdDigraph_merrifieldSimmonsIndex_of_mem_center`:
`(i(F_P(g)) : ℝ) = (Real.sqrt 3) ^ (|G| - r(g))`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_cast_of_mem_center {G : Type*} [Group G] [Fintype G]
    {g : G} (hg : g ∈ Subgroup.center G) :
    ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) =
      (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g) := by
  rw [forbProdDigraph_merrifieldSimmonsIndex_of_mem_center hg]
  push_cast
  have hdvd := two_dvd_card_sub_squareRootCount_of_mem_center hg
  conv_rhs => rw [← Nat.mul_div_cancel' hdvd, pow_mul, Real.sq_sqrt (by norm_num)]

/-- Every vertex lying in a `2`-cycle of `forbProdPerm G g` commutes with `g`, hence lies in
`Subgroup.centralizer {g}`. -/
theorem mem_centralizer_of_minimalPeriod_forbProdPerm_eq_two {G : Type*} [Group G]
    {g x : G} (hx : Function.minimalPeriod (forbProdPerm G g) x = 2) :
    x ∈ Subgroup.centralizer ({g} : Set G) := by
  have h2 : (forbProdPerm G g)^[2] x = x := by
    rw [← hx]
    exact Function.iterate_minimalPeriod
  rw [show (2 : ℕ) = 2 * 1 from rfl, forbProdPerm_iterate_two_mul, pow_one, pow_one, mul_assoc]
    at h2
  rw [Subgroup.mem_centralizer_iff]
  rintro y rfl
  exact (eq_mul_of_inv_mul_eq h2).symm

/-- The number of vertices in `2`-cycles of `forbProdPerm G g` is at most
`Nat.card (Subgroup.centralizer {g})`. -/
theorem card_minimalPeriod_forbProdPerm_eq_two_le_card_centralizer {G : Type*} [Group G]
    [Fintype G] (g : G)
    [DecidablePred fun x : G ↦ Function.minimalPeriod (forbProdPerm G g) x = 2] :
    #{x : G | Function.minimalPeriod (forbProdPerm G g) x = 2} ≤
      Nat.card (Subgroup.centralizer ({g} : Set G)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact mem_centralizer_of_minimalPeriod_forbProdPerm_eq_two hx

/-- General centralizer bound on `i(F_P(g))`: if `Nat.card (Subgroup.centralizer {g}) ≤ m ≤ |G|`,
then `(i(F_P(g)) : ℝ) ≤ (Real.sqrt 3) ^ m * (7 : ℝ) ^ (((|G| - m : ℕ) : ℝ) / 4)`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_le_of_card_centralizer_le {G : Type*}
    [Group G] [Fintype G] {g : G} {m : ℕ}
    (hm : Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ m) (hmN : m ≤ Fintype.card G) :
    ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      (Real.sqrt 3) ^ m * (7 : ℝ) ^ (((Fintype.card G - m : ℕ) : ℝ) / 4) := by
  classical
  let σ : Equiv.Perm G := forbProdPerm G g
  let Q := Quotient (MulAction.orbitRel (Subgroup.zpowers σ) G)
  let len : Q → ℕ := fun c ↦ Fintype.card {v : G | Quotient.mk _ v = c}
  let Q2 := Finset.univ.filter fun c : Q ↦ len c = 2
  let Qne := Finset.univ.filter fun c : Q ↦ len c ≠ 2
  let k : ℕ := #{x : G | Function.minimalPeriod σ x = 2}
  have hk_eq : k = 2 * Digraph.permCycleLengthCount σ 2 :=
    (Digraph.mul_permCycleLengthCount_eq σ 2).symm
  have hQ2_card : Q2.card = Digraph.permCycleLengthCount σ 2 :=
    (Digraph.permCycleLengthCount_eq_card_filter σ 2).symm
  have hk_le_m : k ≤ m :=
    (card_minimalPeriod_forbProdPerm_eq_two_le_card_centralizer g).trans hm
  have hsum_all : ∑ c : Q, len c = Fintype.card G := Digraph.sum_card_permOrbit_eq_card σ
  have hsum_Q2 : ∑ c ∈ Q2, len c = k := by
    have hc : ∑ c ∈ Q2, len c = ∑ _c ∈ Q2, 2 :=
      Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2
    rw [hc, Finset.sum_const, smul_eq_mul, hQ2_card, mul_comm, hk_eq]
  have hsum_Qne : ∑ c ∈ Qne, len c = Fintype.card G - k := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Q))
      (p := fun c : Q ↦ len c = 2) len
    change ∑ c ∈ Q2, len c + ∑ c ∈ Qne, len c = ∑ c : Q, len c at hsplit
    rw [hsum_Q2, hsum_all] at hsplit
    omega
  have hprod_Q2 : ∏ c ∈ Q2, (Nat.lucas (len c) : ℝ) = (Real.sqrt 3) ^ k := by
    have hc : ∏ c ∈ Q2, (Nat.lucas (len c) : ℝ) = ∏ _c ∈ Q2, (3 : ℝ) :=
      Finset.prod_congr rfl fun c hc ↦ by
        rw [(Finset.mem_filter.mp hc).2, Nat.lucas_two]
        norm_num
    rw [hc, Finset.prod_const, hk_eq, ← hQ2_card, pow_mul, Real.sq_sqrt (by norm_num)]
  have hprod_Qne : ∏ c ∈ Qne, (Nat.lucas (len c) : ℝ) ≤
      (7 : ℝ) ^ (((Fintype.card G - k : ℕ) : ℝ) / 4) := by
    refine prod_lucas_le_rpow_seven_div_four_of_sum_eq Qne len (fun c hc ↦ ⟨?_, ?_⟩) hsum_Qne
    · exact Fintype.card_pos_iff.mpr ⟨⟨c.out, c.out_eq⟩⟩
    · exact (Finset.mem_filter.mp hc).2
  have hms_prod : ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) =
      (∏ c ∈ Q2, (Nat.lucas (len c) : ℝ)) * ∏ c ∈ Qne, (Nat.lucas (len c) : ℝ) := by
    rw [forbProdDigraph_eq_ofFun, Digraph.ofFun_merrifieldSimmonsIndex_eq_prod_orbit σ]
    push_cast
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Q ↦ len c = 2)
      (fun c : Q ↦ (Nat.lucas (len c) : ℝ))).symm
  have hstep : ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      (Real.sqrt 3) ^ k * (7 : ℝ) ^ (((Fintype.card G - k : ℕ) : ℝ) / 4) := by
    rw [hms_prod, hprod_Q2]
    exact mul_le_mul_of_nonneg_left hprod_Qne (by positivity)
  have hm_split : m = k + (m - k) := by omega
  have hsub_split : Fintype.card G - k = (Fintype.card G - m) + (m - k) := by omega
  have h7_le : (7 : ℝ) ^ (((m - k : ℕ) : ℝ) / 4) ≤ (Real.sqrt 3) ^ (m - k) := by
    rw [show (((m - k : ℕ) : ℝ) / 4) = ((1 : ℝ) / 4) * ((m - k : ℕ) : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) rpow_seven_quarter_lt_sqrt_three.le _
  calc
    ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ)
      ≤ (Real.sqrt 3) ^ k * (7 : ℝ) ^ (((Fintype.card G - k : ℕ) : ℝ) / 4) := hstep
    _ = (Real.sqrt 3) ^ k *
          ((7 : ℝ) ^ (((Fintype.card G - m : ℕ) : ℝ) / 4) *
            (7 : ℝ) ^ (((m - k : ℕ) : ℝ) / 4)) := by
        rw [hsub_split, Nat.cast_add, add_div, Real.rpow_add (by norm_num)]
    _ ≤ (Real.sqrt 3) ^ k *
          ((7 : ℝ) ^ (((Fintype.card G - m : ℕ) : ℝ) / 4) * (Real.sqrt 3) ^ (m - k)) := by
        gcongr
    _ = (Real.sqrt 3) ^ m * (7 : ℝ) ^ (((Fintype.card G - m : ℕ) : ℝ) / 4) := by
        rw [mul_comm ((7 : ℝ) ^ _), ← mul_assoc, ← pow_add, ← hm_split]

/-- For a non-central element `g ∉ Subgroup.center G`, the centralizer `Subgroup.centralizer {g}`
has cardinality at most `Fintype.card G / 2`. -/
theorem card_centralizer_le_half_of_notMem_center {G : Type*} [Group G] [Fintype G]
    {g : G} (hg : g ∉ Subgroup.center G) :
    Nat.card (Subgroup.centralizer ({g} : Set G)) ≤ Fintype.card G / 2 := by
  let H := Subgroup.centralizer ({g} : Set G)
  have hne_top : H ≠ ⊤ := by
    intro htop
    apply hg
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ H := htop ▸ Subgroup.mem_top x
    exact ((Subgroup.mem_centralizer_iff.mp hx) g (Set.mem_singleton g)).symm
  have hidx_ne1 : H.index ≠ 1 := fun h1 ↦ hne_top (Subgroup.index_eq_one.mp h1)
  have hmul : Nat.card H * H.index = Fintype.card G := by
    rw [H.card_mul_index, Nat.card_eq_fintype_card]
  have hidx_ne0 : H.index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact Fintype.card_pos.ne' hmul.symm
  have hidx_ge2 : 2 ≤ H.index := by omega
  refine Nat.le_div_iff_mul_le (by decide) |>.mpr ?_
  calc
    Nat.card H * 2 ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ hidx_ge2
    _ = Fintype.card G := hmul

/-- Non-central upper bound for `i(F_P(g))`: for `g ∉ Subgroup.center G`,
`(i(F_P(g)) : ℝ) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)) ^ Fintype.card G`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_le_of_notMem_center {G : Type*}
    [Group G] [Fintype G] {g : G} (hg : g ∉ Subgroup.center G) :
    ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      ((3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)) ^ Fintype.card G := by
  have hle := forbProdDigraph_merrifieldSimmonsIndex_le_of_card_centralizer_le
    (card_centralizer_le_half_of_notMem_center hg) (Nat.div_le_self _ 2)
  set c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4) * (7 : ℝ) ^ ((1 : ℝ) / 8)
  have hc2 : c ^ 2 = Real.sqrt 3 * (7 : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [c]
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 8)) 2,
      ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  have h7_le_c : (7 : ℝ) ^ ((1 : ℝ) / 4) ≤ c := by
    have h8 : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ 8 ≤ c ^ 8 := by
      dsimp only [c]
      rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 4)) 8,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 8)) 8,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) 8,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h8
  rcases Nat.even_or_odd' (Fintype.card G) with ⟨q, hq | hq⟩
  · have hhalf : Fintype.card G / 2 = q := by omega
    have hsub : Fintype.card G - Fintype.card G / 2 = q := by omega
    rw [hsub, hhalf] at hle
    refine hle.trans_eq ?_
    rw [hq, pow_mul, hc2, mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) q, ← Real.rpow_mul (by norm_num)]
    ring_nf
  · have hhalf : Fintype.card G / 2 = q := by omega
    have hsub : Fintype.card G - Fintype.card G / 2 = q + 1 := by omega
    rw [hsub, hhalf] at hle
    refine hle.trans ?_
    have hexp : (((q + 1 : ℕ) : ℝ) / 4) = ((q : ℝ) / 4) + (1 : ℝ) / 4 := by
      push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num), hq, pow_add, pow_one, pow_mul, hc2, mul_pow]
    have h7q : ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ q = (7 : ℝ) ^ ((q : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((7 : ℝ) ^ ((1 : ℝ) / 4)) q, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [← h7q]
    calc
      (Real.sqrt 3) ^ q * (((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ q * (7 : ℝ) ^ ((1 : ℝ) / 4))
        = (Real.sqrt 3) ^ q * ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ q * (7 : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ (Real.sqrt 3) ^ q * ((7 : ℝ) ^ ((1 : ℝ) / 4)) ^ q * c := by gcongr

/-- Strict `1.68 ^ |G|` non-central bound for `i(F_P(g))` when `g ∉ Subgroup.center G`. -/
theorem forbProdDigraph_merrifieldSimmonsIndex_lt_of_notMem_center {G : Type*}
    [Group G] [Fintype G] {g : G} (hg : g ∉ Subgroup.center G) :
    ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) < (1.68 : ℝ) ^ Fintype.card G :=
  (forbProdDigraph_merrifieldSimmonsIndex_le_of_notMem_center hg).trans_lt
    (pow_lt_pow_left₀ rpow_three_quarter_mul_seven_eighth_lt (by positivity)
      Fintype.card_pos.ne')

/-- Decomposition of `∑ g : G, i(F_P(g))` into central and non-central sums:
`∑ g : G, i(F_P(g)) = ∑ g ∈ Z(G), √3^(|G| - r(g)) + ∑ g ∉ Z(G), i(F_P(g))`. -/
theorem sum_forbProdDigraph_merrifieldSimmonsIndex_eq_center_add (G : Type*)
    [Group G] [Fintype G] [DecidablePred (· ∈ Subgroup.center G)] :
    ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) =
      ∑ g ∈ Finset.univ.filter (· ∈ Subgroup.center G),
        (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g) +
      ∑ g ∈ Finset.univ.filter (· ∉ Subgroup.center G),
        ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Subgroup.center G)
    (fun g ↦ ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ))]
  congr 1
  exact Finset.sum_congr rfl fun g hg ↦
    forbProdDigraph_merrifieldSimmonsIndex_cast_of_mem_center (Finset.mem_filter.mp hg).2

private lemma card_filter_mem_center (G : Type*) [Group G] [Fintype G]
    [DecidablePred (· ∈ Subgroup.center G)] :
    #{g : G | g ∈ Subgroup.center G} = centerCard G := by
  rw [centerCard_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Jensen lower bound over the center `Z(G)`:
`Z * √3^(|G| - R / Z) ≤ ∑ g ∈ Z(G), √3^(|G| - r(g))`. -/
theorem centerCard_mul_rpow_sqrt_three_le_sum_center (G : Type*) [Group G] [Fintype G]
    [DecidablePred (· ∈ Subgroup.center G)] :
    (centerCard G : ℝ) *
        (Real.sqrt 3) ^ ((Fintype.card G : ℝ) - (squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
      ∑ g ∈ Finset.univ.filter (· ∈ Subgroup.center G),
        (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g) := by
  let C := Finset.univ.filter (· ∈ Subgroup.center G)
  have hC_card : C.card = centerCard G := card_filter_mem_center G
  have hZ_pos : (0 : ℝ) < centerCard G := Nat.cast_pos.mpr (one_le_centerCard G)
  have hZ_ne : (centerCard G : ℝ) ≠ 0 := hZ_pos.ne'
  let f : ℝ → ℝ := fun x ↦ Real.exp (((Fintype.card G : ℝ) - x) * Real.log (Real.sqrt 3))
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : ((Fintype.card G : ℝ) - (a • x + b • y)) * Real.log (Real.sqrt 3) =
        a • (((Fintype.card G : ℝ) - x) * Real.log (Real.sqrt 3)) +
          b • (((Fintype.card G : ℝ) - y) * Real.log (Real.sqrt 3)) := by
      simp only [smul_eq_mul]
      linear_combination -((Fintype.card G : ℝ) * Real.log (Real.sqrt 3)) * hab
    change f (a • x + b • y) ≤ a • f x + b • f y
    dsimp only [f]
    rw [hlin]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hjensen := hf_conv.map_sum_le (t := C) (w := fun _ ↦ (centerCard G : ℝ)⁻¹)
    (p := fun g ↦ (squareRootCount G g : ℝ)) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, hC_card, mul_inv_cancel₀ hZ_ne])
    (fun _ _ ↦ Set.mem_univ _)
  have hsum_w : ∑ g ∈ C, (centerCard G : ℝ)⁻¹ • (squareRootCount G g : ℝ) =
      (squareCentralCount G : ℝ) / (centerCard G : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum]
    dsimp only [C]
    rw [sum_squareRootCount_center G, div_eq_inv_mul]
  have hf_eq : ∀ x : ℝ, f x = (Real.sqrt 3) ^ ((Fintype.card G : ℝ) - x) := fun x ↦ by
    dsimp only [f]
    rw [mul_comm, ← Real.rpow_def_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  have hf_nat : ∀ g : G,
      f (squareRootCount G g : ℝ) = (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g) := by
    intro g
    have hle : squareRootCount G g ≤ Fintype.card G := by
      classical
      rw [squareRootCount_def]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
    rw [hf_eq, ← Nat.cast_sub hle, Real.rpow_natCast]
  rw [hsum_w, hf_eq] at hjensen
  simp only [smul_eq_mul, hf_nat, ← Finset.mul_sum] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hZ_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hZ_ne, one_mul] at hmul

/-- Asymptotic bounds for the product forbiddance sum:
`Z * √3^(|G| - R / Z) ≤ ∑ g : G, i(F_P(g)) ≤ Z * √3^|G| + (|G| - Z) * 1.68^|G|`. -/
theorem sum_forbProdDigraph_merrifieldSimmonsIndex_bounds (G : Type*) [Group G] [Fintype G] :
    (centerCard G : ℝ) *
        (Real.sqrt 3) ^ ((Fintype.card G : ℝ) - (squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
      ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) ∧
    ∑ g : G, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      (centerCard G : ℝ) * (Real.sqrt 3) ^ Fintype.card G +
        (Fintype.card G - centerCard G : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
  classical
  let C := Finset.univ.filter (· ∈ Subgroup.center G)
  let Ccompl := Finset.univ.filter (· ∉ Subgroup.center G)
  have hC_card : C.card = centerCard G := card_filter_mem_center G
  have hCcompl_card : Ccompl.card = Fintype.card G - centerCard G := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (p := (· ∈ Subgroup.center G))
    rw [Finset.card_univ, hC_card] at hpart
    change centerCard G + Ccompl.card = Fintype.card G at hpart
    omega
  rw [sum_forbProdDigraph_merrifieldSimmonsIndex_eq_center_add G]
  have hlow : (centerCard G : ℝ) *
      (Real.sqrt 3) ^ ((Fintype.card G : ℝ) - (squareCentralCount G : ℝ) / (centerCard G : ℝ)) ≤
      ∑ g ∈ C, (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g) +
        ∑ g ∈ Ccompl, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) :=
    le_add_of_le_of_nonneg (centerCard_mul_rpow_sqrt_three_le_sum_center G)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hC_le : ∑ g ∈ C, (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g) ≤
      (centerCard G : ℝ) * (Real.sqrt 3) ^ Fintype.card G := by
    have h1_le_sqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc
      ∑ g ∈ C, (Real.sqrt 3) ^ (Fintype.card G - squareRootCount G g)
        ≤ ∑ _g ∈ C, (Real.sqrt 3) ^ Fintype.card G :=
          Finset.sum_le_sum fun g _ ↦ pow_le_pow_right₀ h1_le_sqrt3 (Nat.sub_le _ _)
      _ = ((C.card : ℕ) : ℝ) * (Real.sqrt 3) ^ Fintype.card G := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (centerCard G : ℝ) * (Real.sqrt 3) ^ Fintype.card G := by rw [hC_card]
  have hCcompl_le : ∑ g ∈ Ccompl, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ) ≤
      (Fintype.card G - centerCard G : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
    calc
      ∑ g ∈ Ccompl, ((forbProdDigraph G g).merrifieldSimmonsIndex : ℝ)
        ≤ ∑ _g ∈ Ccompl, (1.68 : ℝ) ^ Fintype.card G :=
          Finset.sum_le_sum fun g hg ↦
            (forbProdDigraph_merrifieldSimmonsIndex_lt_of_notMem_center
              (Finset.mem_filter.mp hg).2).le
      _ = ((Ccompl.card : ℕ) : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card G - centerCard G : ℝ) * (1.68 : ℝ) ^ Fintype.card G := by
          rw [hCcompl_card, Nat.cast_sub (centerCard_le_card G)]
  exact ⟨hlow, add_le_add hC_le hCcompl_le⟩

end ProductForbiddance

end Papers.arxiv_2610_12912
