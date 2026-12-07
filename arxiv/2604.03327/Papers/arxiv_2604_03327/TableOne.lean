module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "Series for $1/\pi$ arising
   from Cauchy product", arXiv:2604.03327, https://arxiv.org/abs/2604.03327. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03327.MainTheorems
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# General Hypergeometric Reduction and Table 1 Series Equivalences

Formalizes the general Cauchy-product and Euler-transformation reduction for series of the form
Eq. (1.4) (Section 1 and Table 1 of Roman Le Lan, *Series for $1/\pi$ arising from Cauchy product*,
`arXiv:2604.03327v2`):

1. **General reduction (`generalSeriesTerm_hasSum_pochhammer`,
   `generalSeriesTerm_tsum_eq_pochhammer`)**: for every $a, b \in \mathbb{Z}$ and every
   $q \in \mathbb{Q}$ with $|q| < 1$, differentiating
   $P(z) = (1 - z)^{-1/2} {}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; z)^2$ at $z = q$ and applying
   Lemma 1 (`lemma_one_real` and `central_binom_div_108_pow_eq_pochhammer`) yields
   $$\sum_{n=0}^\infty \text{generalSeriesTerm}\ a\ b\ q\ n = (1 - q)^{-3/2}
     \sum_{k=0}^\infty \left(a(1 - q)k + b(1 - q) + \frac{aq}{2}\right)
     \frac{(1/2)_k (1/3)_k (2/3)_k}{k!^3} q^k.$$
2. **Table 1 reduction and equivalence theorems**: instantiates the general reduction on each of
   the five valid additional entries in Table 1, proving unconditionally that each Table 1 identity
   holds if and only if the corresponding Guillera Table 3
   ${}_3F_2(\tfrac{1}{2}, \tfrac{1}{3}, \tfrac{2}{3}; 1, 1; q)$ identity holds
   (`table1_col1_row2_iff`, `table1_col1_row4_iff`, `table1_col1_row5_iff`,
   `table1_col2_row1_iff`, `table1_col2_row3_iff`).

## Main declarations

* `Papers.arxiv_2604_03327.pochhammerSeriesTerm`
* `Papers.arxiv_2604_03327.summable_pochhammerSeriesTerm`
* `Papers.arxiv_2604_03327.generalSeriesTerm_hasSum_pochhammer`
* `Papers.arxiv_2604_03327.generalSeriesTerm_tsum_eq_pochhammer`
* `Papers.arxiv_2604_03327.table1_col1_row2_reduction`, `table1_col1_row2_iff`
* `Papers.arxiv_2604_03327.table1_col1_row4_reduction`, `table1_col1_row4_iff`
* `Papers.arxiv_2604_03327.table1_col1_row5_reduction`, `table1_col1_row5_iff`
* `Papers.arxiv_2604_03327.table1_col2_row1_reduction`, `table1_col2_row1_iff`
* `Papers.arxiv_2604_03327.table1_col2_row3_reduction`, `table1_col2_row3_iff`

## Source correspondence

* `arXiv:2604.03327v2`, Section 1 (Eq. (1.4)), Section 2 (p. 2), and Table 1. See
  `Papers/arxiv_2604_03327/Errata.lean` and `README.md#formalization-notes` for the three
  discrepant entries in Table 1 (Col 1 Row 3, Col 2 Row 2 / unnumbered display following Eq. (5.1),
  and Col 2 Row 4).
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Filter Finset Polynomial Real Topology
open scoped Nat

noncomputable section

/-- The `k`-th summand of Guillera's ${}_3F_2(\tfrac{1}{2}, \tfrac{1}{3}, \tfrac{2}{3}; 1, 1; q)$
linear-numerator hypergeometric series:
$$(c_1 k + c_2) q^k \frac{(1/2)_k (1/3)_k (2/3)_k}{k!^3}.$$ -/
def pochhammerSeriesTerm (c₁ c₂ : ℝ) (q : ℚ) (k : ℕ) : ℝ :=
  (c₁ * (k : ℝ) + c₂) * ((q : ℝ) ^ k) *
    ((ascPochhammer ℝ k).eval (1 / 2) *
      (ascPochhammer ℝ k).eval (1 / 3) *
      (ascPochhammer ℝ k).eval (2 / 3) / (k ! : ℝ) ^ 3)

@[simp]
theorem pochhammerSeriesTerm_def (c₁ c₂ : ℝ) (q : ℚ) (k : ℕ) :
    pochhammerSeriesTerm c₁ c₂ q k =
      (c₁ * (k : ℝ) + c₂) * ((q : ℝ) ^ k) *
        ((ascPochhammer ℝ k).eval (1 / 2) *
          (ascPochhammer ℝ k).eval (1 / 3) *
          (ascPochhammer ℝ k).eval (2 / 3) / (k ! : ℝ) ^ 3) :=
  rfl

/-! ### General Reduction of Eq. (1.4) to Guillera's ${}_3F_2$ Series -/

private noncomputable def hCoeffAux (n : ℕ) : ℝ :=
  Ring.choose (-(1 / 6 : ℝ)) n * Ring.choose (-(1 / 3 : ℝ)) n

private noncomputable def fOneCoeffAux (n : ℕ) : ℝ :=
  Ring.choose (-(1 / 3 : ℝ)) n * Ring.choose (-(1 / 6 : ℝ)) n

private noncomputable def fTwoCoeffAux (n : ℕ) : ℝ :=
  Ring.choose (-(2 / 3 : ℝ)) n * Ring.choose (-(5 / 6 : ℝ)) n

private lemma real_choose_neg_mul_aux (c : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose (-c) k = (ascPochhammer ℝ k).eval c / (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : Ring.choose (-c) (k + 1) =
        Ring.choose (-c) k * (-c - (k : ℝ)) / ((k : ℝ) + 1) := by
      have h := Ring.choose_smul_choose (-c) (Nat.le_add_right k 1)
      simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] at h
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [eq_div_iff hk1]
      push_cast at h
      linarith
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hstep :
        (-1 : ℝ) ^ k * -1 * (Ring.choose (-c) k * (-c - (k : ℝ)) / ((k : ℝ) + 1)) =
        ((-1 : ℝ) ^ k * Ring.choose (-c) k) * (-(-c - (k : ℝ)) / ((k : ℝ) + 1)) := by ring
    rw [pow_succ, hrec, hstep, ih, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hk1, hfact]
    ring

private lemma ascPochhammer_eval_one_aux (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_choose_eq_hypergeomCoeff (a b : ℝ) (n : ℕ) :
    Ring.choose (-a) n * Ring.choose (-b) n = ordinaryHypergeometricCoefficient a b 1 n := by
  have h1 := real_choose_neg_mul_aux a n
  have h2 := real_choose_neg_mul_aux b n
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_eval_one_aux]
  have hprod :
      ((-1 : ℝ) ^ n * Ring.choose (-a) n) * ((-1 : ℝ) ^ n * Ring.choose (-b) n) =
      Ring.choose (-a) n * Ring.choose (-b) n := by
    calc
      ((-1 : ℝ) ^ n * Ring.choose (-a) n) * ((-1 : ℝ) ^ n * Ring.choose (-b) n)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Ring.choose (-a) n * Ring.choose (-b) n) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [← hprod, h1, h2]
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hfact]

private lemma ascPochhammer_pos_of_pos_aux {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma prod_choose_nonneg_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 ≤ Ring.choose (-a) n * Ring.choose (-b) n := by
  rw [prod_choose_eq_hypergeomCoeff]
  simp only [ordinaryHypergeometricCoefficient]
  have h1 := ascPochhammer_pos_of_pos_aux ha n
  have h2 := ascPochhammer_pos_of_pos_aux hb n
  have h3 := ascPochhammer_pos_of_pos_aux (by norm_num : (0 : ℝ) < 1) n
  positivity

private lemma hasSum_prod_choose_mul_pow (a b : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (Ring.choose (-a) n * Ring.choose (-b) n) * z ^ n)
      (ordinaryHypergeometric a b 1 z) := by
  simpa only [prod_choose_eq_hypergeomCoeff] using
    hasSum_ordinaryHypergeometric a b (1 : ℝ) (by simpa [Real.norm_eq_abs] using hz)

private lemma hasSum_n_mul_prod_choose_mul_pow (a b : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (Ring.choose (-a) n * Ring.choose (-b) n) * z ^ n)
      (z * deriv (ordinaryHypergeometric a b 1) z) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hz' : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  rw [deriv_ordinaryHypergeometric a b hc hz']
  have hmul := (hasSum_ordinaryHypergeometric (a + 1) (b + 1) (1 + 1) hz').mul_left
    (z * (a * b / 1))
  rw [show z * (a * b / 1) * ordinaryHypergeometric (a + 1) (b + 1) (1 + 1) z =
    z * (a * b / 1 * ordinaryHypergeometric (a + 1) (b + 1) (1 + 1) z) by ring] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [prod_choose_eq_hypergeomCoeff]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hp1 : (ascPochhammer ℝ n).eval (a + 1) =
      ((ascPochhammer ℝ n).comp (X + 1)).eval a := by
    rw [Polynomial.eval_comp]; simp
  have hp2 : (ascPochhammer ℝ n).eval (b + 1) =
      ((ascPochhammer ℝ n).comp (X + 1)).eval b := by
    rw [Polynomial.eval_comp]; simp
  have hp3 : (ascPochhammer ℝ n).eval (1 + 1 : ℝ) =
      ((ascPochhammer ℝ n).comp (X + 1)).eval (1 : ℝ) := by
    rw [Polynomial.eval_comp]; simp
  rw [hp1, hp2, hp3]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp3_ne : ((ascPochhammer ℝ n).comp (X + 1)).eval (1 : ℝ) ≠ 0 := by
    rw [← hp3]; exact (ascPochhammer_pos_of_pos_aux (by norm_num : (0 : ℝ) < 1 + 1) n).ne'
  field_simp [hn1, hfact, hp3_ne]

private lemma rat_cast_choose_aux (r : ℚ) (k : ℕ) :
    ((Ring.choose r k : ℚ) : ℝ) = Ring.choose (r : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq := congrArg (Rat.cast : ℚ → ℝ) (rat_choose_succ r k)
    have hr : Ring.choose (r : ℝ) (k + 1) =
        Ring.choose (r : ℝ) k * ((r : ℝ) - (k : ℝ)) / ((k : ℝ) + 1) := by
      have h := Ring.choose_smul_choose (r : ℝ) (Nat.le_add_right k 1)
      simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] at h
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [eq_div_iff hk1]
      push_cast at h
      linarith
    push_cast at hq
    rw [hq, hr, ih]

private lemma hasSum_n_mul_inner_aux {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (innerBinomCoeff n : ℝ) * z ^ n)
      (z * (deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) z *
          ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z +
        ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z *
          deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) z)) := by
  have hs1 : HasSum (fun k : ℕ ↦ fOneCoeffAux k * z ^ k)
      (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z) :=
    hasSum_prod_choose_mul_pow (1 / 3 : ℝ) (1 / 6) hz
  have hs2 : HasSum (fun k : ℕ ↦ fTwoCoeffAux k * z ^ k)
      (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z) :=
    hasSum_prod_choose_mul_pow (2 / 3 : ℝ) (5 / 6) hz
  have hd1 : HasSum (fun k : ℕ ↦ (k : ℝ) * fOneCoeffAux k * z ^ k)
      (z * deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) z) :=
    hasSum_n_mul_prod_choose_mul_pow (1 / 3 : ℝ) (1 / 6) hz
  have hd2 : HasSum (fun k : ℕ ↦ (k : ℝ) * fTwoCoeffAux k * z ^ k)
      (z * deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) z) :=
    hasSum_n_mul_prod_choose_mul_pow (2 / 3 : ℝ) (5 / 6) hz
  have hf1_nn : ∀ k : ℕ, 0 ≤ fOneCoeffAux k := fun k ↦
    prod_choose_nonneg_aux (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) k
  have hf2_nn : ∀ k : ℕ, 0 ≤ fTwoCoeffAux k := fun k ↦
    prod_choose_nonneg_aux (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num) k
  have hnorm1 : Summable (fun k : ℕ ↦ ‖fOneCoeffAux k * z ^ k‖) := by
    refine (hasSum_prod_choose_mul_pow (1 / 3 : ℝ) (1 / 6) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf1_nn k), abs_pow]; rfl
  have hnorm2 : Summable (fun k : ℕ ↦ ‖fTwoCoeffAux k * z ^ k‖) := by
    refine (hasSum_prod_choose_mul_pow (2 / 3 : ℝ) (5 / 6) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf2_nn k), abs_pow]; rfl
  have hdnorm1 : Summable (fun k : ℕ ↦ ‖(k : ℝ) * fOneCoeffAux k * z ^ k‖) := by
    refine (hasSum_n_mul_prod_choose_mul_pow (1 / 3 : ℝ) (1 / 6) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hf1_nn k), abs_pow]; rfl
  have hdnorm2 : Summable (fun k : ℕ ↦ ‖(k : ℝ) * fTwoCoeffAux k * z ^ k‖) := by
    refine (hasSum_n_mul_prod_choose_mul_pow (2 / 3 : ℝ) (5 / 6) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hf2_nn k), abs_pow]; rfl
  have hp1 := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ fTwoCoeffAux k * z ^ k)
    (g := fun k : ℕ ↦ (k : ℝ) * fOneCoeffAux k * z ^ k)
    hnorm2 hdnorm1
  have hp2 := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ fOneCoeffAux k * z ^ k)
    (g := fun k : ℕ ↦ (k : ℝ) * fTwoCoeffAux k * z ^ k)
    hnorm1 hdnorm2
  rw [hs2.tsum_eq, hd1.tsum_eq] at hp1
  rw [hs1.tsum_eq, hd2.tsum_eq] at hp2
  have hadd_sum := hp1.add hp2
  rw [show ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z *
        (z * deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) z) +
      ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z *
        (z * deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) z) =
    z * (deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) z *
        ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z +
      ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z *
        deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) z) by ring] at hadd_sum
  refine hadd_sum.congr_fun fun n ↦ ?_
  have href :
      (∑ k ∈ Finset.range (n + 1),
        (fTwoCoeffAux k * z ^ k) * (((n - k : ℕ) : ℝ) * fOneCoeffAux (n - k) * z ^ (n - k))) =
      ∑ k ∈ Finset.range (n + 1),
        (fTwoCoeffAux (n - k) * z ^ (n - k)) * ((k : ℝ) * fOneCoeffAux k * z ^ k) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2]
  have hinner : (innerBinomCoeff n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), fOneCoeffAux k * fTwoCoeffAux (n - k) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (innerBinomCoeff_def n)
    push_cast at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [fOneCoeffAux, fTwoCoeffAux, rat_cast_choose_aux]
    norm_num
    ring
  rw [href, ← Finset.sum_add_distrib, hinner, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
  rw [show (fTwoCoeffAux (n - k) * z ^ (n - k)) * ((k : ℝ) * fOneCoeffAux k * z ^ k) +
        (fOneCoeffAux k * z ^ k) * (((n - k : ℕ) : ℝ) * fTwoCoeffAux (n - k) * z ^ (n - k)) =
      ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (fOneCoeffAux k * fTwoCoeffAux (n - k)) *
        (z ^ k * z ^ (n - k)) by ring,
    hadd, ← pow_add, Nat.add_sub_of_le hkn]

private lemma diagonalBinomCoeff_eq_hCoeffAux (n : ℕ) :
    (diagonalBinomCoeff n : ℝ) = ∑ k ∈ Finset.range (n + 1), hCoeffAux k * hCoeffAux (n - k) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (diagonalBinomCoeff_def n)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hCoeffAux, rat_cast_choose_aux]
  norm_num
  ring

private lemma hasSum_diagonal_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (diagonalBinomCoeff n : ℝ) * z ^ n)
      ((ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) ^ 2) := by
  have hs : HasSum (fun n : ℕ ↦ hCoeffAux n * z ^ n)
      (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) :=
    hasSum_prod_choose_mul_pow (1 / 6 : ℝ) (1 / 3) hz
  have hh_nn : ∀ n : ℕ, 0 ≤ hCoeffAux n := fun n ↦
    prod_choose_nonneg_aux (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) n
  have hnorm : Summable (fun n : ℕ ↦ ‖hCoeffAux n * z ^ n‖) := by
    refine (hasSum_prod_choose_mul_pow (1 / 6 : ℝ) (1 / 3) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn n), abs_pow]; rfl
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ hCoeffAux k * z ^ k)
    (g := fun k : ℕ ↦ hCoeffAux k * z ^ k)
    hnorm hnorm
  rw [hs.tsum_eq, ← sq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [diagonalBinomCoeff_eq_hCoeffAux, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  symm
  calc
    (hCoeffAux k * z ^ k) * (hCoeffAux (n - k) * z ^ (n - k))
      = hCoeffAux k * hCoeffAux (n - k) * (z ^ k * z ^ (n - k)) := by ring
    _ = hCoeffAux k * hCoeffAux (n - k) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]

private lemma hasSum_n_mul_diagonal_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (diagonalBinomCoeff n : ℝ) * z ^ n)
      (2 * z * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z *
        deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z) := by
  have hs1 : HasSum (fun n : ℕ ↦ hCoeffAux n * z ^ n)
      (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) :=
    hasSum_prod_choose_mul_pow (1 / 6 : ℝ) (1 / 3) hz
  have hs2 : HasSum (fun n : ℕ ↦ (n : ℝ) * hCoeffAux n * z ^ n)
      (z * deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z) :=
    hasSum_n_mul_prod_choose_mul_pow (1 / 6 : ℝ) (1 / 3) hz
  have hh_nn : ∀ n : ℕ, 0 ≤ hCoeffAux n := fun n ↦
    prod_choose_nonneg_aux (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) n
  have hnorm1 : Summable (fun n : ℕ ↦ ‖hCoeffAux n * z ^ n‖) := by
    refine (hasSum_prod_choose_mul_pow (1 / 6 : ℝ) (1 / 3) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn n), abs_pow]; rfl
  have hnorm2 : Summable (fun n : ℕ ↦ ‖(n : ℝ) * hCoeffAux n * z ^ n‖) := by
    refine (hasSum_n_mul_prod_choose_mul_pow (1 / 6 : ℝ) (1 / 3) (z := |z|)
      (by rwa [abs_abs])).summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hh_nn n), abs_pow]; rfl
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ hCoeffAux k * z ^ k)
    (g := fun k : ℕ ↦ (k : ℝ) * hCoeffAux k * z ^ k)
    hnorm1 hnorm2
  rw [hs1.tsum_eq, hs2.tsum_eq] at hprod
  have hmul2 := hprod.mul_right (2 : ℝ)
  rw [show (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z *
      (z * deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z)) * 2 =
    2 * z * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z *
      deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) z by ring] at hmul2
  refine hmul2.congr_fun fun n ↦ ?_
  let S₁ : ℝ := ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (hCoeffAux k * hCoeffAux (n - k))
  let S₂ : ℝ := ∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) : ℝ) * (hCoeffAux k * hCoeffAux (n - k))
  have href : S₁ = S₂ := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2, mul_comm (hCoeffAux (n - k)) (hCoeffAux k)]
  have hsum12 : S₁ + S₂ = (n : ℝ) * (diagonalBinomCoeff n : ℝ) := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_add_distrib, diagonalBinomCoeff_eq_hCoeffAux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
    calc
      (k : ℝ) * (hCoeffAux k * hCoeffAux (n - k)) +
          ((n - k : ℕ) : ℝ) * (hCoeffAux k * hCoeffAux (n - k))
        = ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (hCoeffAux k * hCoeffAux (n - k)) := by ring
      _ = (n : ℝ) * (hCoeffAux k * hCoeffAux (n - k)) := by rw [hadd]
  have hS₂ : S₂ * 2 = (n : ℝ) * (diagonalBinomCoeff n : ℝ) := by linarith
  have hterm :
      (∑ k ∈ Finset.range (n + 1),
        (hCoeffAux k * z ^ k) * (((n - k : ℕ) : ℝ) * hCoeffAux (n - k) * z ^ (n - k))) =
      S₂ * z ^ n := by
    dsimp only [S₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      (hCoeffAux k * z ^ k) * (((n - k : ℕ) : ℝ) * hCoeffAux (n - k) * z ^ (n - k))
        = ((n - k : ℕ) : ℝ) * (hCoeffAux k * hCoeffAux (n - k)) * (z ^ k * z ^ (n - k)) := by ring
      _ = ((n - k : ℕ) : ℝ) * (hCoeffAux k * hCoeffAux (n - k)) * z ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hterm]
  symm
  calc
    S₂ * z ^ n * 2 = (S₂ * 2) * z ^ n := by ring
    _ = (n : ℝ) * (diagonalBinomCoeff n : ℝ) * z ^ n := by rw [hS₂]

/-- Convergence of Guillera's ${}_3F_2(1/2, 1/3, 2/3; 1, 1; q)$ linear-numerator series for
`|q| < 1`. -/
theorem summable_pochhammerSeriesTerm (c₁ c₂ : ℝ) {q : ℚ} (hq : |(q : ℝ)| < 1) :
    Summable (pochhammerSeriesTerm c₁ c₂ q) := by
  have hs0 := (hasSum_diagonal_mul_pow hq).summable.mul_left c₂
  have hs1 := (hasSum_n_mul_diagonal_mul_pow hq).summable.mul_left c₁
  refine (hs1.add hs0).congr fun k ↦ ?_
  rw [pochhammerSeriesTerm_def, ← central_binom_div_108_pow_eq_pochhammer k, ← lemma_one_real k]
  have h108 : (108 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h108]

/-- **General Hypergeometric Reduction** (Section 1, Eq. (1.4), & Section 3):
for every `a b : ℤ` and `q : ℚ` with `|(q : ℝ)| < 1`, the series `generalSeriesTerm a b q`
converges to `(1 - (q : ℝ)) ^ (-(3 / 2 : ℝ))` times the ${}_3F_2(1/2, 1/3, 2/3; 1, 1; q)$
series with linear numerator `a * (1 - q) * k + (b * (1 - q) + a * q / 2)`. -/
theorem generalSeriesTerm_hasSum_pochhammer (a b : ℤ) {q : ℚ} (hq : |(q : ℝ)| < 1) :
    HasSum (generalSeriesTerm a b q)
      ((1 - (q : ℝ)) ^ (-(3 / 2 : ℝ)) *
        ∑' k : ℕ,
          pochhammerSeriesTerm
            ((a : ℝ) * (1 - (q : ℝ)))
            ((b : ℝ) * (1 - (q : ℝ)) + (a : ℝ) * (q : ℝ) / 2) q k) := by
  let z : ℝ := (q : ℝ)
  have hz : |z| < 1 := hq
  have h1z_pos : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have h1z_ne : 1 - z ≠ 0 := h1z_pos.ne'
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let F₁ : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1
  let F₂ : ℝ → ℝ := ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1
  let H : ℝ → ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1
  have h_eq_nhd : (fun t : ℝ ↦ F₁ t * F₂ t) =ᶠ[𝓝 z]
      (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * H t ^ 2) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2] with t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ht
    rw [← generatingSeriesP_eq_cauchy_product ht_abs,
      generatingSeriesP_eq_rpow_mul_hypergeom_sq ht_abs]
  have hF₁_d : HasDerivAt F₁ (deriv F₁ z) z :=
    (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) hc
      (by simpa [Real.norm_eq_abs] using hz)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by simpa [Real.norm_eq_abs] using hz)).symm
  have hF₂_d : HasDerivAt F₂ (deriv F₂ z) z :=
    (hasDerivAt_ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) hc
      (by simpa [Real.norm_eq_abs] using hz)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by simpa [Real.norm_eq_abs] using hz)).symm
  have hH_d : HasDerivAt H (deriv H z) z :=
    (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) hc
      (by simpa [Real.norm_eq_abs] using hz)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by simpa [Real.norm_eq_abs] using hz)).symm
  have hrpow_d :
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)))
        ((1 / 2 : ℝ) * (1 - z) ^ (-(3 / 2 : ℝ))) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have h2 :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1z_ne)).comp z h1
    refine h2.congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hlhs_d : HasDerivAt (fun t : ℝ ↦ F₁ t * F₂ t)
      (deriv F₁ z * F₂ z + F₁ z * deriv F₂ z) z := hF₁_d.mul hF₂_d
  have hrhs_d : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * H t ^ 2)
      (((1 / 2 : ℝ) * (1 - z) ^ (-(3 / 2 : ℝ))) * H z ^ 2 +
        (1 - z) ^ (-(1 / 2 : ℝ)) * (2 * H z ^ 1 * deriv H z)) z :=
    hrpow_d.mul (hH_d.pow 2)
  have hderiv_eq :
      deriv F₁ z * F₂ z + F₁ z * deriv F₂ z =
      ((1 / 2 : ℝ) * (1 - z) ^ (-(3 / 2 : ℝ))) * H z ^ 2 +
        (1 - z) ^ (-(1 / 2 : ℝ)) * (2 * H z ^ 1 * deriv H z) := by
    rw [← hlhs_d.deriv, ← hrhs_d.deriv, h_eq_nhd.deriv_eq]
  have hval_eq : F₁ z * F₂ z = (1 - z) ^ (-(1 / 2 : ℝ)) * H z ^ 2 := by
    rw [← generatingSeriesP_eq_cauchy_product hz, generatingSeriesP_eq_rpow_mul_hypergeom_sq hz]
  have hrpow_rel : (1 - z) ^ (-(1 / 2 : ℝ)) = (1 - z) ^ (-(3 / 2 : ℝ)) * (1 - z) := by
    have hexp : -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 := by norm_num
    rw [hexp, Real.rpow_add h1z_pos, Real.rpow_one]
  let c₁ : ℝ := (a : ℝ) * (1 - z)
  let c₂ : ℝ := (b : ℝ) * (1 - z) + (a : ℝ) * z / 2
  have hpoch_sum :
      HasSum (pochhammerSeriesTerm c₁ c₂ q)
        (c₁ * (2 * z * H z * deriv H z) + c₂ * (H z ^ 2)) := by
    have hp0 := (hasSum_diagonal_mul_pow hz).mul_left c₂
    have hp1 := (hasSum_n_mul_diagonal_mul_pow hz).mul_left c₁
    refine (hp1.add hp0).congr_fun fun k ↦ ?_
    rw [pochhammerSeriesTerm_def, ← central_binom_div_108_pow_eq_pochhammer k, ← lemma_one_real k]
    have h108 : (108 : ℝ) ^ k ≠ 0 := by positivity
    dsimp only [z]
    field_simp [h108]
  have hgen_sum :
      HasSum (generalSeriesTerm a b q)
        ((a : ℝ) * (z * (deriv F₁ z * F₂ z + F₁ z * deriv F₂ z)) +
          (b : ℝ) * (F₁ z * F₂ z)) := by
    have hs0 := (hasSum_generatingSeriesP_cauchy_product hz).mul_left (b : ℝ)
    have hs1 := (hasSum_n_mul_inner_aux hz).mul_left (a : ℝ)
    refine (hs1.add hs0).congr_fun fun n ↦ ?_
    rw [generalSeriesTerm_def]
    dsimp only [z]
    ring
  have htarget_eq :
      (a : ℝ) * (z * (deriv F₁ z * F₂ z + F₁ z * deriv F₂ z)) +
        (b : ℝ) * (F₁ z * F₂ z) =
      (1 - z) ^ (-(3 / 2 : ℝ)) * ∑' k : ℕ, pochhammerSeriesTerm c₁ c₂ q k := by
    rw [hpoch_sum.tsum_eq, hderiv_eq, hval_eq, hrpow_rel]
    dsimp only [c₁, c₂]
    ring
  rwa [htarget_eq] at hgen_sum

/-- `tsum` form of `generalSeriesTerm_hasSum_pochhammer`. -/
theorem generalSeriesTerm_tsum_eq_pochhammer (a b : ℤ) {q : ℚ} (hq : |(q : ℝ)| < 1) :
    ∑' n : ℕ, generalSeriesTerm a b q n =
      (1 - (q : ℝ)) ^ (-(3 / 2 : ℝ)) *
        ∑' k : ℕ,
          pochhammerSeriesTerm
            ((a : ℝ) * (1 - (q : ℝ)))
            ((b : ℝ) * (1 - (q : ℝ)) + (a : ℝ) * (q : ℝ) / 2) q k :=
  (generalSeriesTerm_hasSum_pochhammer a b hq).tsum_eq

/-! ### Helper for Rational Negative-Half-Integer Powers `(1 - q) ^ (-(3/2))` -/

private lemma rpow_neg_three_halves_of_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsq : x * y ^ 2 = 1) :
    x ^ (-(3 / 2 : ℝ)) = y ^ 3 := by
  have hr12 : x ^ (-(1 / 2 : ℝ)) = y := by
    have hpos : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
    have hprod : (x ^ (-(1 / 2 : ℝ))) ^ 2 = y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      have hx_ne : x ≠ 0 := hx.ne'
      field_simp [hx_ne] at hsq ⊢
      linarith
    nlinarith
  have hexp : -(3 / 2 : ℝ) = (-(1 / 2 : ℝ)) * (3 : ℕ) := by norm_num
  rw [hexp, Real.rpow_mul hx.le, hr12, Real.rpow_natCast]

/-! ### Table 1 Valid Entries: Reductions and Equivalences -/

/-- **Table 1, Column 1, Row 2** (`a = 50, b = 19, q = -9/16`): exact reduction to Guillera's
${}_3F_2(1/2, 1/3, 2/3; 1, 1; -9/16)$ series. -/
theorem table1_col1_row2_reduction :
    ∑' n : ℕ, generalSeriesTerm 50 19 (-9 / 16) n =
      8 * ∑' k : ℕ, pochhammerSeriesTerm 5 1 (-9 / 16) k := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 50 19 (by norm_num)]
  have hr : (1 - ((-9 / 16 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) = (4 / 5 : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq <;> norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((50 : ℤ) * (1 - ((-9 / 16 : ℚ) : ℝ)))
          ((19 : ℤ) * (1 - ((-9 / 16 : ℚ) : ℝ)) + (50 : ℤ) * ((-9 / 16 : ℚ) : ℝ) / 2)
          (-9 / 16) k) =
      fun k : ℕ ↦ (125 / 8 : ℝ) * pochhammerSeriesTerm 5 1 (-9 / 16) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- **Table 1, Column 1, Row 2** (`a = 50, b = 19, q = -9/16, α = 32√3/3`): equivalence with
Guillera's Table 3 identity
$\sum_{k=0}^\infty (5k+1)(-9/16)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3} = \frac{4\sqrt{3}}{3\pi}$. -/
theorem table1_col1_row2_iff :
    ∑' n : ℕ, generalSeriesTerm 50 19 (-9 / 16) n = 32 * Real.sqrt 3 / (3 * Real.pi) ↔
      ∑' k : ℕ, pochhammerSeriesTerm 5 1 (-9 / 16) k = 4 * Real.sqrt 3 / (3 * Real.pi) := by
  rw [table1_col1_row2_reduction]
  constructor
  · intro h
    apply mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)
    rw [h]
    ring
  · intro h
    rw [h]
    ring

/-- **Table 1, Column 1, Row 4** (`a = 162, b = 19, q = -1/80`): exact reduction to Guillera's
${}_3F_2(1/2, 1/3, 2/3; 1, 1; -1/80)$ series. -/
theorem table1_col1_row4_reduction :
    ∑' n : ℕ, generalSeriesTerm 162 19 (-1 / 80) n =
      8 * Real.sqrt 5 * ∑' k : ℕ, pochhammerSeriesTerm 9 1 (-1 / 80) k := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 162 19 (by norm_num)]
  have hr : (1 - ((-1 / 80 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) = (4 * Real.sqrt 5 / 9 : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (-1 / 80 : ℝ)) * (4 * Real.sqrt 5 / 9) ^ 2
          = (81 / 80) * (16 * Real.sqrt 5 ^ 2 / 81) := by ring
        _ = (81 / 80) * (16 * 5 / 81) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((162 : ℤ) * (1 - ((-1 / 80 : ℚ) : ℝ)))
          ((19 : ℤ) * (1 - ((-1 / 80 : ℚ) : ℝ)) + (162 : ℤ) * ((-1 / 80 : ℚ) : ℝ) / 2)
          (-1 / 80) k) =
      fun k : ℕ ↦ (729 / 40 : ℝ) * pochhammerSeriesTerm 9 1 (-1 / 80) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc
    (4 * Real.sqrt 5 / 9) ^ 3 * (729 / 40 * ∑' k : ℕ, pochhammerSeriesTerm 9 1 (-1 / 80) k)
      = (64 * Real.sqrt 5 ^ 2 * Real.sqrt 5 / 729) *
          (729 / 40 * ∑' k : ℕ, pochhammerSeriesTerm 9 1 (-1 / 80) k) := by ring
    _ = (64 * 5 * Real.sqrt 5 / 729) *
          (729 / 40 * ∑' k : ℕ, pochhammerSeriesTerm 9 1 (-1 / 80) k) := by rw [hsq]
    _ = 8 * Real.sqrt 5 * ∑' k : ℕ, pochhammerSeriesTerm 9 1 (-1 / 80) k := by ring

/-- **Table 1, Column 1, Row 4** (`a = 162, b = 19, q = -1/80, α = 32√3`): equivalence with
Guillera's Table 3 identity $\sum_{k=0}^\infty (9k+1)(-1/80)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3}
= \frac{4\sqrt{15}}{5\pi}$. -/
theorem table1_col1_row4_iff :
    ∑' n : ℕ, generalSeriesTerm 162 19 (-1 / 80) n = 32 * Real.sqrt 3 / Real.pi ↔
      ∑' k : ℕ, pochhammerSeriesTerm 9 1 (-1 / 80) k = 4 * Real.sqrt 15 / (5 * Real.pi) := by
  rw [table1_col1_row4_reduction]
  have hsqrt15 : Real.sqrt 5 * Real.sqrt 15 = 5 * Real.sqrt 3 := by
    rw [show (15 : ℝ) = 5 * 3 by norm_num, Real.sqrt_mul (by norm_num), ← mul_assoc,
      Real.mul_self_sqrt (by norm_num)]
  have hfac_ne : (8 * Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hfac_ne
    rw [h, show 8 * Real.sqrt 5 * (4 * Real.sqrt 15 / (5 * Real.pi)) =
      32 * (Real.sqrt 5 * Real.sqrt 15) / (5 * Real.pi) by ring, hsqrt15]
    ring
  · intro h
    rw [h, show 8 * Real.sqrt 5 * (4 * Real.sqrt 15 / (5 * Real.pi)) =
      32 * (Real.sqrt 5 * Real.sqrt 15) / (5 * Real.pi) by ring, hsqrt15]
    ring

/-- **Table 1, Column 1, Row 5** (`a = 150, b = 13, q = -1/1024`): exact reduction to Guillera's
${}_3F_2(1/2, 1/3, 2/3; 1, 1; -1/1024)$ series. -/
theorem table1_col1_row5_reduction :
    ∑' n : ℕ, generalSeriesTerm 150 13 (-1 / 1024) n =
      64 / (41 * Real.sqrt 41) * ∑' k : ℕ, pochhammerSeriesTerm 615 53 (-1 / 1024) k := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 150 13 (by norm_num)]
  have hr : (1 - ((-1 / 1024 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) =
      (32 / (5 * Real.sqrt 41) : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (-1 / 1024 : ℝ)) * (32 / (5 * Real.sqrt 41)) ^ 2
          = (1025 / 1024) * (1024 / (25 * Real.sqrt 41 ^ 2)) := by ring
        _ = (1025 / 1024) * (1024 / (25 * 41)) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((150 : ℤ) * (1 - ((-1 / 1024 : ℚ) : ℝ)))
          ((13 : ℤ) * (1 - ((-1 / 1024 : ℚ) : ℝ)) + (150 : ℤ) * ((-1 / 1024 : ℚ) : ℝ) / 2)
          (-1 / 1024) k) =
      fun k : ℕ ↦ (125 / 512 : ℝ) * pochhammerSeriesTerm 615 53 (-1 / 1024) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs41_ne : Real.sqrt 41 ≠ 0 := by positivity
  calc
    (32 / (5 * Real.sqrt 41)) ^ 3 *
        (125 / 512 * ∑' k : ℕ, pochhammerSeriesTerm 615 53 (-1 / 1024) k)
      = (64 / (Real.sqrt 41 ^ 2 * Real.sqrt 41)) *
          ∑' k : ℕ, pochhammerSeriesTerm 615 53 (-1 / 1024) k := by
          field_simp [hs41_ne]
          ring
    _ = 64 / (41 * Real.sqrt 41) *
          ∑' k : ℕ, pochhammerSeriesTerm 615 53 (-1 / 1024) k := by rw [hsq]

/-- **Table 1, Column 1, Row 5** (`a = 150, b = 13, q = -1/1024, α = 6144√123/1681`): equivalence
with Guillera's Table 3 identity
$\sum_{k=0}^\infty (615k+53)(-1/1024)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3}
= \frac{96\sqrt{3}}{\pi}$. -/
theorem table1_col1_row5_iff :
    ∑' n : ℕ, generalSeriesTerm 150 13 (-1 / 1024) n =
        6144 * Real.sqrt 123 / (1681 * Real.pi) ↔
      ∑' k : ℕ, pochhammerSeriesTerm 615 53 (-1 / 1024) k =
        96 * Real.sqrt 3 / Real.pi := by
  rw [table1_col1_row5_reduction]
  have hsqrt123 : Real.sqrt 123 = Real.sqrt 41 * Real.sqrt 3 := by
    rw [show (123 : ℝ) = 41 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hsq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs41_ne : Real.sqrt 41 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac_ne : (64 / (41 * Real.sqrt 41) : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hfac_ne
    rw [h, hsqrt123]
    field_simp [hs41_ne, hpi_ne]
    nlinarith [hsq]
  · intro h
    rw [h, hsqrt123]
    field_simp [hs41_ne, hpi_ne]
    nlinarith [hsq]

/-- **Table 1, Column 2, Row 1** (`a = 18150, b = 1433, q = -1/3024`): exact reduction to Guillera's
${}_3F_2(1/2, 1/3, 2/3; 1, 1; -1/3024)$ series. -/
theorem table1_col2_row1_reduction :
    ∑' n : ℕ, generalSeriesTerm 18150 1433 (-1 / 3024) n =
      24 * Real.sqrt 21 * ∑' k : ℕ, pochhammerSeriesTerm 165 13 (-1 / 3024) k := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 18150 1433 (by norm_num)]
  have hr : (1 - ((-1 / 3024 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) =
      (12 * Real.sqrt 21 / 55 : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (-1 / 3024 : ℝ)) * (12 * Real.sqrt 21 / 55) ^ 2
          = (3025 / 3024) * (144 * Real.sqrt 21 ^ 2 / 3025) := by ring
        _ = (3025 / 3024) * (144 * 21 / 3025) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((18150 : ℤ) * (1 - ((-1 / 3024 : ℚ) : ℝ)))
          ((1433 : ℤ) * (1 - ((-1 / 3024 : ℚ) : ℝ)) + (18150 : ℤ) * ((-1 / 3024 : ℚ) : ℝ) / 2)
          (-1 / 3024) k) =
      fun k : ℕ ↦ (166375 / 1512 : ℝ) * pochhammerSeriesTerm 165 13 (-1 / 3024) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  calc
    (12 * Real.sqrt 21 / 55) ^ 3 *
        (166375 / 1512 * ∑' k : ℕ, pochhammerSeriesTerm 165 13 (-1 / 3024) k)
      = (1728 * Real.sqrt 21 ^ 2 * Real.sqrt 21 / 166375) *
          (166375 / 1512 * ∑' k : ℕ, pochhammerSeriesTerm 165 13 (-1 / 3024) k) := by ring
    _ = (1728 * 21 * Real.sqrt 21 / 166375) *
          (166375 / 1512 * ∑' k : ℕ, pochhammerSeriesTerm 165 13 (-1 / 3024) k) := by rw [hsq]
    _ = 24 * Real.sqrt 21 * ∑' k : ℕ, pochhammerSeriesTerm 165 13 (-1 / 3024) k := by ring

/-- **Table 1, Column 2, Row 1** (`a = 18150, b = 1433, q = -1/3024, α = 2592√3`): equivalence
with Guillera's Table 3 identity
$\sum_{k=0}^\infty (165k+13)(-1/3024)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3}
= \frac{108\sqrt{7}}{7\pi}$. -/
theorem table1_col2_row1_iff :
    ∑' n : ℕ, generalSeriesTerm 18150 1433 (-1 / 3024) n = 2592 * Real.sqrt 3 / Real.pi ↔
      ∑' k : ℕ, pochhammerSeriesTerm 165 13 (-1 / 3024) k =
        108 * Real.sqrt 7 / (7 * Real.pi) := by
  rw [table1_col2_row1_reduction]
  have hsqrt21 : Real.sqrt 21 * Real.sqrt 7 = 7 * Real.sqrt 3 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.sqrt_mul (by norm_num)]
    calc
      Real.sqrt 3 * Real.sqrt 7 * Real.sqrt 7
        = Real.sqrt 3 * (Real.sqrt 7 * Real.sqrt 7) := by ring
      _ = Real.sqrt 3 * 7 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 7 * Real.sqrt 3 := by ring
  have hfac_ne : (24 * Real.sqrt 21 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hfac_ne
    rw [h, show 24 * Real.sqrt 21 * (108 * Real.sqrt 7 / (7 * Real.pi)) =
      2592 * (Real.sqrt 21 * Real.sqrt 7) / (7 * Real.pi) by ring, hsqrt21]
    ring
  · intro h
    rw [h, show 24 * Real.sqrt 21 * (108 * Real.sqrt 7 / (7 * Real.pi)) =
      2592 * (Real.sqrt 21 * Real.sqrt 7) / (7 * Real.pi) by ring, hsqrt21]
    ring

/-- **Table 1, Column 2, Row 3** (`a = 75, b = 7, q = 2/27`): exact reduction to Guillera's
${}_3F_2(1/2, 1/3, 2/3; 1, 1; 2/27)$ series. -/
theorem table1_col2_row3_reduction :
    ∑' n : ℕ, generalSeriesTerm 75 7 (2 / 27) n =
      3 * Real.sqrt 3 * ∑' k : ℕ, pochhammerSeriesTerm 15 2 (2 / 27) k := by
  rw [generalSeriesTerm_tsum_eq_pochhammer 75 7 (by norm_num)]
  have hr : (1 - ((2 / 27 : ℚ) : ℝ)) ^ (-(3 / 2 : ℝ)) = (3 * Real.sqrt 3 / 5 : ℝ) ^ 3 := by
    apply rpow_neg_three_halves_of_sq
    · norm_num
    · positivity
    · push_cast
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        (1 - (2 / 27 : ℝ)) * (3 * Real.sqrt 3 / 5) ^ 2
          = (25 / 27) * (9 * Real.sqrt 3 ^ 2 / 25) := by ring
        _ = (25 / 27) * (9 * 3 / 25) := by rw [hsq]
        _ = 1 := by norm_num
  rw [hr]
  have hterm :
      (fun k : ℕ ↦
        pochhammerSeriesTerm
          ((75 : ℤ) * (1 - ((2 / 27 : ℚ) : ℝ)))
          ((7 : ℤ) * (1 - ((2 / 27 : ℚ) : ℝ)) + (75 : ℤ) * ((2 / 27 : ℚ) : ℝ) / 2)
          (2 / 27) k) =
      fun k : ℕ ↦ (125 / 27 : ℝ) * pochhammerSeriesTerm 15 2 (2 / 27) k := by
    ext k
    simp only [pochhammerSeriesTerm_def]
    push_cast
    ring
  rw [hterm, tsum_mul_left]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (3 * Real.sqrt 3 / 5) ^ 3 * (125 / 27 * ∑' k : ℕ, pochhammerSeriesTerm 15 2 (2 / 27) k)
      = (27 * Real.sqrt 3 ^ 2 * Real.sqrt 3 / 125) *
          (125 / 27 * ∑' k : ℕ, pochhammerSeriesTerm 15 2 (2 / 27) k) := by ring
    _ = (27 * 3 * Real.sqrt 3 / 125) *
          (125 / 27 * ∑' k : ℕ, pochhammerSeriesTerm 15 2 (2 / 27) k) := by rw [hsq]
    _ = 3 * Real.sqrt 3 * ∑' k : ℕ, pochhammerSeriesTerm 15 2 (2 / 27) k := by ring

/-- **Table 1, Column 2, Row 3** (`a = 75, b = 7, q = 2/27, α = 81√3/4`): equivalence with
Guillera's Table 3 identity
$\sum_{k=0}^\infty (15k+2)(2/27)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3} = \frac{27}{4\pi}$. -/
theorem table1_col2_row3_iff :
    ∑' n : ℕ, generalSeriesTerm 75 7 (2 / 27) n = 81 * Real.sqrt 3 / (4 * Real.pi) ↔
      ∑' k : ℕ, pochhammerSeriesTerm 15 2 (2 / 27) k = 27 / (4 * Real.pi) := by
  rw [table1_col2_row3_reduction]
  have hfac_ne : (3 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    apply mul_left_cancel₀ hfac_ne
    rw [h]
    ring
  · intro h
    rw [h]
    ring

end

end Papers.arxiv_2604_03327
