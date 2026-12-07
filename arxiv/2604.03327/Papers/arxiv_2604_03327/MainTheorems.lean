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

public import Papers.arxiv_2604_03327.Defs
public import Papers.arxiv_2604_03327.LemmaOne
public import Papers.arxiv_2604_03327.GuilleraEvaluation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proofs of Theorems 1 and 2

Complete, unconditional formalization of Sections 3 and 4 of Roman Le Lan,
*Series for $1/\pi$ arising from Cauchy product* (`arXiv:2604.03327v2`):

1. **Cauchy product and Euler transformation for $P(z)$ (`Section 3`)**:
   - `generatingSeriesP_eq_cauchy_product`:
     $P(z) = {}_2F_1(\tfrac{1}{3}, \tfrac{1}{6}; 1; z)\,{}_2F_1(\tfrac{2}{3}, \tfrac{5}{6}; 1; z)$
     for $|z| < 1$.
   - `generatingSeriesP_eq_rpow_mul_hypergeom_sq`:
     $P(z) = (1 - z)^{-1/2}\,{}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; z)^2$ for $|z| < 1$ via
     Euler's hypergeometric transformation.
   - `generatingSeriesP_eq_central_binom` (Eq. (3.2)):
     $P(z) = (1 - z)^{-1/2} \sum_{n=0}^\infty (z/108)^n \binom{2n}{n}^2 \binom{3n}{n}$ for
     $|z| < 1$.
   - `diff_op_generatingSeriesP_half`: applying $(-1 + 3z\frac{d}{dz})\big|_{z=1/2}$ to $P(z)$
     yields $\frac{\sqrt{2}}{2}\bigl(H(\tfrac{1}{2})^2 + 6 H(\tfrac{1}{2}) H'(\tfrac{1}{2})\bigr)$.
   - `theorem_one_hasSum`, `theorem_one` (Theorem 1, Eq. (1.1)):
     $$\sum_{n=0}^\infty \frac{3n - 1}{2^n}
       \sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k}
       = \frac{3\sqrt{6}}{2\pi}.$$
2. **Zeilberger recurrence and type-$S$ series (`Section 4`)**:
   - `seqA_recurrence`: the three-term recurrence
     $144(n+2)^3 a_{n+2} - 4(2n+3)(18n^2+54n+47)a_{n+1} + (n+1)(6n+5)(6n+7)a_n = 0$.
   - `seqA_cubic_sum_hasSum`, `seqA_cubic_sum_eq_zero`:
     $\sum_{n=0}^\infty (36n^3 - 108n^2 - 53n - 9) a_n = 0$.
   - `theorem_two_one_hasSum`, `theorem_two_one` (Theorem 2, Eq. (1.2)) and
     `theorem_two_two_hasSum`, `theorem_two_two` (Theorem 2, Eq. (1.3)).

## Main declarations

* `Papers.arxiv_2604_03327.generatingSeriesP_eq_cauchy_product`
* `Papers.arxiv_2604_03327.generatingSeriesP_eq_rpow_mul_hypergeom_sq`
* `Papers.arxiv_2604_03327.generatingSeriesP_eq_central_binom`
* `Papers.arxiv_2604_03327.theorem_one_hasSum`, `Papers.arxiv_2604_03327.theorem_one`
* `Papers.arxiv_2604_03327.seqA_recurrence`, `Papers.arxiv_2604_03327.seqA_cubic_sum_eq_zero`
* `Papers.arxiv_2604_03327.theorem_two_one_hasSum`, `Papers.arxiv_2604_03327.theorem_two_one`
* `Papers.arxiv_2604_03327.theorem_two_two_hasSum`, `Papers.arxiv_2604_03327.theorem_two_two`

## Source correspondence

* `arXiv:2604.03327v2`:
  - Section 3: Theorem 1 (Eq. (1.1)), Eqs. (3.1) and (3.2), and the Pochhammer evaluation display.
  - Section 4: Theorem 2 (Eqs. (1.2) and (1.3)).
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Filter Finset Polynomial Topology
open scoped Nat

noncomputable section

/-! ### Section 3: Cauchy Product and Euler Transformation for `P(z)` -/

private lemma real_choose_succ (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - (k : ℝ)) / ((k : ℝ) + 1) := by
  have h := Ring.choose_smul_choose r (Nat.le_add_right k 1)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hk1]
  push_cast at h
  linarith

private lemma rat_cast_choose (q : ℚ) (k : ℕ) :
    ((Ring.choose q k : ℚ) : ℝ) = Ring.choose (q : ℝ) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rat_choose_succ, real_choose_succ]
    push_cast
    rw [ih]

private lemma rat_choose_neg_mul_neg_one_pow (b : ℚ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-(b : ℝ)) n = (ascPochhammer ℝ n).eval (b : ℝ) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : Ring.choose (-(b : ℝ)) (n + 1) =
        Ring.choose (-(b : ℝ)) n * (-(b : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) :=
      real_choose_succ (-(b : ℝ)) n
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfact : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hstep :
        (-1 : ℝ) ^ n * -1 *
          (Ring.choose (-(b : ℝ)) n * (-(b : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)) =
        ((-1 : ℝ) ^ n * Ring.choose (-(b : ℝ)) n) *
          (-(-(b : ℝ) - (n : ℝ)) / ((n : ℝ) + 1)) := by ring
    rw [pow_succ, hrec, hstep, ih, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hn1, hfact]
    ring

private lemma ascPochhammer_eval_one_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 : ℝ) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private noncomputable def factorOneCoeff (k : ℕ) : ℝ :=
  Ring.choose (-1 / 3 : ℝ) k * Ring.choose (-1 / 6 : ℝ) k

private noncomputable def factorTwoCoeff (k : ℕ) : ℝ :=
  Ring.choose (-2 / 3 : ℝ) k * Ring.choose (-5 / 6 : ℝ) k

private lemma factorOneCoeff_eq_hg (k : ℕ) :
    factorOneCoeff k = ordinaryHypergeometricCoefficient (1 / 3 : ℝ) (1 / 6) 1 k := by
  have h1 := rat_choose_neg_mul_neg_one_pow (1 / 3) k
  have h2 := rat_choose_neg_mul_neg_one_pow (1 / 6) k
  push_cast at h1 h2
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  dsimp only [factorOneCoeff, ordinaryHypergeometricCoefficient]
  simp only [neg_div]
  rw [ascPochhammer_eval_one_factorial]
  have hprod :
      ((-1 : ℝ) ^ k * Ring.choose (-(1 / 3 : ℝ)) k) *
        ((-1 : ℝ) ^ k * Ring.choose (-(1 / 6 : ℝ)) k) =
      Ring.choose (-(1 / 3 : ℝ)) k * Ring.choose (-(1 / 6 : ℝ)) k := by
    calc
      ((-1 : ℝ) ^ k * Ring.choose (-(1 / 3 : ℝ)) k) *
          ((-1 : ℝ) ^ k * Ring.choose (-(1 / 6 : ℝ)) k)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            (Ring.choose (-(1 / 3 : ℝ)) k * Ring.choose (-(1 / 6 : ℝ)) k) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [← hprod, h1, h2]
  have hfact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfact]

private lemma factorTwoCoeff_eq_hg (k : ℕ) :
    factorTwoCoeff k = ordinaryHypergeometricCoefficient (2 / 3 : ℝ) (5 / 6) 1 k := by
  have h1 := rat_choose_neg_mul_neg_one_pow (2 / 3) k
  have h2 := rat_choose_neg_mul_neg_one_pow (5 / 6) k
  push_cast at h1 h2
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  dsimp only [factorTwoCoeff, ordinaryHypergeometricCoefficient]
  simp only [neg_div]
  rw [ascPochhammer_eval_one_factorial]
  have hprod :
      ((-1 : ℝ) ^ k * Ring.choose (-(2 / 3 : ℝ)) k) *
        ((-1 : ℝ) ^ k * Ring.choose (-(5 / 6 : ℝ)) k) =
      Ring.choose (-(2 / 3 : ℝ)) k * Ring.choose (-(5 / 6 : ℝ)) k := by
    calc
      ((-1 : ℝ) ^ k * Ring.choose (-(2 / 3 : ℝ)) k) *
          ((-1 : ℝ) ^ k * Ring.choose (-(5 / 6 : ℝ)) k)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            (Ring.choose (-(2 / 3 : ℝ)) k * Ring.choose (-(5 / 6 : ℝ)) k) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [← hprod, h1, h2]
  have hfact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfact]

private lemma factorOneCoeff_nonneg (k : ℕ) : 0 ≤ factorOneCoeff k := by
  rw [factorOneCoeff_eq_hg]
  simp only [ordinaryHypergeometricCoefficient]
  have h1 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3) k
  have h2 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6) k
  have h3 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1) k
  positivity

private lemma factorTwoCoeff_nonneg (k : ℕ) : 0 ≤ factorTwoCoeff k := by
  rw [factorTwoCoeff_eq_hg]
  simp only [ordinaryHypergeometricCoefficient]
  have h1 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) k
  have h2 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6) k
  have h3 := ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1) k
  positivity

private lemma hasSum_factorOne {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ factorOneCoeff k * z ^ k)
      (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z) := by
  simpa only [factorOneCoeff_eq_hg] using
    hasSum_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) (1 : ℝ) (by rw [Real.norm_eq_abs]; exact hz)

private lemma hasSum_factorTwo {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ factorTwoCoeff k * z ^ k)
      (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z) := by
  simpa only [factorTwoCoeff_eq_hg] using
    hasSum_ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) (1 : ℝ) (by rw [Real.norm_eq_abs]; exact hz)

private lemma summable_norm_factorOne {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ ↦ ‖factorOneCoeff k * z ^ k‖) := by
  refine (hasSum_factorOne (z := |z|) (by rwa [abs_abs])).summable.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (factorOneCoeff_nonneg k), abs_pow]

private lemma summable_norm_factorTwo {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ ↦ ‖factorTwoCoeff k * z ^ k‖) := by
  refine (hasSum_factorTwo (z := |z|) (by rwa [abs_abs])).summable.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (factorTwoCoeff_nonneg k), abs_pow]

private lemma innerBinomCoeff_eq_antidiagonal (n : ℕ) :
    (innerBinomCoeff n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), factorOneCoeff k * factorTwoCoeff (n - k) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (innerBinomCoeff_def n)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [factorOneCoeff, factorTwoCoeff, rat_cast_choose]
  push_cast
  ring

/-- **Cauchy product representation of $P(z)$** (Section 3, Eq. (3.1)):
for $|z| < 1$, $\sum_{n=0}^\infty c_n z^n = {}_2F_1(\tfrac{1}{3}, \tfrac{1}{6}; 1; z)\,
{}_2F_1(\tfrac{2}{3}, \tfrac{5}{6}; 1; z)$. -/
theorem hasSum_generatingSeriesP_cauchy_product {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (innerBinomCoeff n : ℝ) * z ^ n)
      (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z *
        ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z) := by
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ factorOneCoeff k * z ^ k)
    (g := fun k : ℕ ↦ factorTwoCoeff k * z ^ k)
    (summable_norm_factorOne hz) (summable_norm_factorTwo hz)
  rw [(hasSum_factorOne hz).tsum_eq, (hasSum_factorTwo hz).tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [innerBinomCoeff_eq_antidiagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show (factorOneCoeff k * z ^ k) * (factorTwoCoeff (n - k) * z ^ (n - k)) =
      factorOneCoeff k * factorTwoCoeff (n - k) * (z ^ k * z ^ (n - k)) by ring,
    ← pow_add, Nat.add_sub_of_le hkn]

/-- $P(z) = {}_2F_1(\tfrac{1}{3}, \tfrac{1}{6}; 1; z)\,{}_2F_1(\tfrac{2}{3}, \tfrac{5}{6}; 1; z)$
for $|z| < 1$. -/
theorem generatingSeriesP_eq_cauchy_product {z : ℝ} (hz : |z| < 1) :
    generatingSeriesP z =
      ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z *
        ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z :=
  (hasSum_generatingSeriesP_cauchy_product hz).tsum_eq

/-- **Euler transformation form of $P(z)$** (Section 3):
for $|z| < 1$, $P(z) = (1 - z)^{-1/2} \, {}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; z)^2$. -/
theorem generatingSeriesP_eq_rpow_mul_hypergeom_sq {z : ℝ} (hz : |z| < 1) :
    generatingSeriesP z =
      (1 - z) ^ (-(1 / 2 : ℝ)) * (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) ^ 2 := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  rw [generatingSeriesP_eq_cauchy_product hz,
    Real.ordinaryHypergeometric_euler_transform (2 / 3 : ℝ) (5 / 6) hc hz,
    ordinaryHypergeometric_symm (1 / 3 : ℝ) (1 / 6) 1 z]
  have h1 : (1 : ℝ) - 2 / 3 - 5 / 6 = -(1 / 2 : ℝ) := by norm_num
  have h2 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  have h3 : (1 : ℝ) - 5 / 6 = 1 / 6 := by norm_num
  rw [h1, h2, h3, ordinaryHypergeometric_symm (1 / 3 : ℝ) (1 / 6) 1 z]
  ring

/-- **Central-binomial series representation of $P(z)$** (Eq. (3.2), Section 3):
for $|z| < 1$,
$$P(z) = (1 - z)^{-1/2} \sum_{n=0}^\infty \left(\frac{z}{108}\right)^n
  \binom{2n}{n}^2 \binom{3n}{n}.$$ -/
theorem generatingSeriesP_eq_central_binom {z : ℝ} (hz : |z| < 1) :
    generatingSeriesP z =
      (1 - z) ^ (-(1 / 2 : ℝ)) *
        ∑' n : ℕ,
          (z / 108) ^ n * ((Nat.choose (2 * n) n : ℝ) ^ 2 * (Nat.choose (3 * n) n : ℝ)) := by
  rw [generatingSeriesP_eq_rpow_mul_hypergeom_sq hz]
  have hsq :
      HasSum (fun n : ℕ ↦ (diagonalBinomCoeff n : ℝ) * z ^ n)
        ((ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 z) ^ 2) := by
    have hs := hasSum_factorOne hz
    rw [ordinaryHypergeometric_symm (1 / 3 : ℝ) (1 / 6) 1 z] at hs
    have hnorm : Summable (fun n : ℕ ↦ ‖factorOneCoeff n * z ^ n‖) := summable_norm_factorOne hz
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (f := fun k : ℕ ↦ factorOneCoeff k * z ^ k)
      (g := fun k : ℕ ↦ factorOneCoeff k * z ^ k)
      hnorm hnorm
    rw [hs.tsum_eq, ← sq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    have hdiag := congrArg (Rat.cast : ℚ → ℝ) (diagonalBinomCoeff_def n)
    push_cast at hdiag
    rw [hdiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [factorOneCoeff, rat_cast_choose]
    push_cast
    simp only [neg_div]
    rw [show (Ring.choose (-(1 / 3 : ℝ)) k * Ring.choose (-(1 / 6 : ℝ)) k * z ^ k) *
          (Ring.choose (-(1 / 3 : ℝ)) (n - k) * Ring.choose (-(1 / 6 : ℝ)) (n - k) *
            z ^ (n - k)) =
        Ring.choose (-(1 / 3 : ℝ)) k * Ring.choose (-(1 / 6 : ℝ)) k *
          Ring.choose (-(1 / 3 : ℝ)) (n - k) * Ring.choose (-(1 / 6 : ℝ)) (n - k) *
          (z ^ k * z ^ (n - k)) by ring,
      ← pow_add, Nat.add_sub_of_le hkn]
  rw [← hsq.tsum_eq]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [← lemma_one_real n]
  have h108 : (108 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_pow]
  field_simp [h108]

private lemma hasSum_n_mul_factor (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (Ring.choose (-a) k * Ring.choose (-b) k) * z ^ k)
      (z * deriv (ordinaryHypergeometric a b 1) z) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hz' : ‖z‖ < 1 := by rw [Real.norm_eq_abs]; exact hz
  have real_choose_neg_mul : ∀ (c : ℝ) (k : ℕ),
      (-1 : ℝ) ^ k * Ring.choose (-c) k = (ascPochhammer ℝ k).eval c / (k ! : ℝ) := by
    intro c k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec := real_choose_succ (-c) k
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hstep :
          (-1 : ℝ) ^ k * -1 * (Ring.choose (-c) k * (-c - (k : ℝ)) / ((k : ℝ) + 1)) =
          ((-1 : ℝ) ^ k * Ring.choose (-c) k) * (-(-c - (k : ℝ)) / ((k : ℝ) + 1)) := by ring
      rw [pow_succ, hrec, hstep, ih, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp [hk1, hfact]
      ring
  have hcoeff : ∀ k : ℕ, Ring.choose (-a) k * Ring.choose (-b) k =
      ordinaryHypergeometricCoefficient a b 1 k := by
    intro k
    have h1 := real_choose_neg_mul a k
    have h2 := real_choose_neg_mul b k
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_eval_one_factorial]
    have hprod :
        ((-1 : ℝ) ^ k * Ring.choose (-a) k) * ((-1 : ℝ) ^ k * Ring.choose (-b) k) =
        Ring.choose (-a) k * Ring.choose (-b) k := by
      calc
        ((-1 : ℝ) ^ k * Ring.choose (-a) k) * ((-1 : ℝ) ^ k * Ring.choose (-b) k)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Ring.choose (-a) k * Ring.choose (-b) k) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [← hprod, h1, h2]
    have hfact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hfact]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  rw [deriv_ordinaryHypergeometric a b hc hz']
  have hmul := (hasSum_ordinaryHypergeometric (a + 1) (b + 1) (1 + 1) hz').mul_left
    (z * (a * b / 1))
  rw [show z * (a * b / 1) * ordinaryHypergeometric (a + 1) (b + 1) (1 + 1) z =
    z * (a * b / 1 * ordinaryHypergeometric (a + 1) (b + 1) (1 + 1) z) by ring] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [hcoeff]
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
    rw [← hp3]; exact (ascPochhammer_eval_pos_of_pos (by norm_num : (0 : ℝ) < 1 + 1) n).ne'
  field_simp [hn1, hfact, hp3_ne]

private lemma hasSum_n_mul_innerBinomCoeff_mul_pow {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (innerBinomCoeff n : ℝ) * z ^ n)
      (z * (deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) z *
          ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1 z +
        ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1 z *
          deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) z)) := by
  have hd1 : HasSum (fun k : ℕ ↦ (k : ℝ) * factorOneCoeff k * z ^ k)
      (z * deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) z) := by
    simpa only [factorOneCoeff, neg_div] using
      hasSum_n_mul_factor (1 / 3 : ℝ) (1 / 6) (by norm_num) (by norm_num) hz
  have hd2 : HasSum (fun k : ℕ ↦ (k : ℝ) * factorTwoCoeff k * z ^ k)
      (z * deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) z) := by
    simpa only [factorTwoCoeff, neg_div] using
      hasSum_n_mul_factor (2 / 3 : ℝ) (5 / 6) (by norm_num) (by norm_num) hz
  have hnorm1 : Summable (fun k : ℕ ↦ ‖(k : ℝ) * factorOneCoeff k * z ^ k‖) := by
    have hd1' : HasSum (fun k : ℕ ↦ (k : ℝ) * factorOneCoeff k * |z| ^ k)
        (|z| * deriv (ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1) |z|) := by
      simpa only [factorOneCoeff, neg_div] using
        hasSum_n_mul_factor (1 / 3 : ℝ) (1 / 6) (by norm_num) (by norm_num) (by rwa [abs_abs])
    refine hd1'.summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (factorOneCoeff_nonneg k),
      abs_pow]
  have hnorm2 : Summable (fun k : ℕ ↦ ‖(k : ℝ) * factorTwoCoeff k * z ^ k‖) := by
    have hd2' : HasSum (fun k : ℕ ↦ (k : ℝ) * factorTwoCoeff k * |z| ^ k)
        (|z| * deriv (ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1) |z|) := by
      simpa only [factorTwoCoeff, neg_div] using
        hasSum_n_mul_factor (2 / 3 : ℝ) (5 / 6) (by norm_num) (by norm_num) (by rwa [abs_abs])
    refine hd2'.summable.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (factorTwoCoeff_nonneg k),
      abs_pow]
  have hp1 := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ factorTwoCoeff k * z ^ k)
    (g := fun k : ℕ ↦ (k : ℝ) * factorOneCoeff k * z ^ k)
    (summable_norm_factorTwo hz) hnorm1
  have hp2 := hasSum_sum_range_mul_of_summable_norm
    (f := fun k : ℕ ↦ factorOneCoeff k * z ^ k)
    (g := fun k : ℕ ↦ (k : ℝ) * factorTwoCoeff k * z ^ k)
    (summable_norm_factorOne hz) hnorm2
  rw [(hasSum_factorTwo hz).tsum_eq, hd1.tsum_eq] at hp1
  rw [(hasSum_factorOne hz).tsum_eq, hd2.tsum_eq] at hp2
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
        (factorTwoCoeff k * z ^ k) * (((n - k : ℕ) : ℝ) * factorOneCoeff (n - k) * z ^ (n - k))) =
      ∑ k ∈ Finset.range (n + 1),
        (factorTwoCoeff (n - k) * z ^ (n - k)) * ((k : ℝ) * factorOneCoeff k * z ^ k) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : n + 1 - 1 - k = n - k := by omega
    have hsub2 : n - (n - k) = k := by omega
    rw [hsub1, hsub2]
  rw [href, ← Finset.sum_add_distrib, innerBinomCoeff_eq_antidiagonal, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
  rw [show (factorTwoCoeff (n - k) * z ^ (n - k)) * ((k : ℝ) * factorOneCoeff k * z ^ k) +
        (factorOneCoeff k * z ^ k) * (((n - k : ℕ) : ℝ) * factorTwoCoeff (n - k) * z ^ (n - k)) =
      ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (factorOneCoeff k * factorTwoCoeff (n - k)) *
        (z ^ k * z ^ (n - k)) by ring,
    hadd, ← pow_add, Nat.add_sub_of_le hkn]

/-- Evaluation of the differential operator $(-1 + 3z\frac{d}{dz})\big|_{z=1/2}$ on $P(z)$
(Section 3, proof of Theorem 1). -/
theorem diff_op_generatingSeriesP_half :
    HasSum (fun n : ℕ ↦ ((3 * (n : ℝ) - 1) / (2 : ℝ) ^ n) * (innerBinomCoeff n : ℝ))
      ((Real.sqrt 2 / 2) *
        (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) ^ 2 +
          6 * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) *
            deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) (1 / 2))) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hz : |(1 / 2 : ℝ)| < 1 := by norm_num
  let F₁ : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) 1
  let F₂ : ℝ → ℝ := ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) 1
  let H : ℝ → ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1
  -- Differentiate the identity `F₁ t * F₂ t = (1 - t) ^ (-(1 / 2)) * H t ^ 2` at `t = 1 / 2`
  have h_eq_nhd : (fun t : ℝ ↦ F₁ t * F₂ t) =ᶠ[𝓝 (1 / 2 : ℝ)]
      (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * H t ^ 2) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    have ht_abs : |t| < 1 := abs_lt.mpr ht
    rw [← generatingSeriesP_eq_cauchy_product ht_abs,
      generatingSeriesP_eq_rpow_mul_hypergeom_sq ht_abs]
  have hF₁_d : HasDerivAt F₁ (deriv F₁ (1 / 2)) (1 / 2) :=
    (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (1 / 6) hc (by norm_num)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by norm_num)).symm
  have hF₂_d : HasDerivAt F₂ (deriv F₂ (1 / 2)) (1 / 2) :=
    (hasDerivAt_ordinaryHypergeometric (2 / 3 : ℝ) (5 / 6) hc (by norm_num)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by norm_num)).symm
  have hH_d : HasDerivAt H (deriv H (1 / 2)) (1 / 2) :=
    (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) hc (by norm_num)).congr_deriv
      (deriv_ordinaryHypergeometric _ _ hc (by norm_num)).symm
  have hrpow_d :
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)))
        ((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) (1 / 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 2) :=
      ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 / 2 : ℝ))).congr_deriv
        (by ring)
    have h2 :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl (by norm_num : (1 - 1 / 2 : ℝ) ≠ 0))).comp (1 / 2 : ℝ) h1
    refine h2.congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hlhs_d : HasDerivAt (fun t : ℝ ↦ F₁ t * F₂ t)
      (deriv F₁ (1 / 2) * F₂ (1 / 2) + F₁ (1 / 2) * deriv F₂ (1 / 2)) (1 / 2) :=
    hF₁_d.mul hF₂_d
  have hrhs_d : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) * H t ^ 2)
      (((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) * H (1 / 2) ^ 2 +
        (1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * H (1 / 2) ^ 1 * deriv H (1 / 2))) (1 / 2) :=
    hrpow_d.mul (hH_d.pow 2)
  have hderiv_eq :
      deriv F₁ (1 / 2) * F₂ (1 / 2) + F₁ (1 / 2) * deriv F₂ (1 / 2) =
      ((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) * H (1 / 2) ^ 2 +
        (1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * H (1 / 2) ^ 1 * deriv H (1 / 2)) := by
    rw [← hlhs_d.deriv, ← hrhs_d.deriv, h_eq_nhd.deriv_eq]
  have hval_eq : F₁ (1 / 2) * F₂ (1 / 2) = (1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * H (1 / 2) ^ 2 := by
    rw [← generatingSeriesP_eq_cauchy_product hz, generatingSeriesP_eq_rpow_mul_hypergeom_sq hz]
  -- Evaluate `(1 - 1/2)^(-1/2) = √2` and `(1 - 1/2)^(-3/2) = 2√2`
  have hr12 : (1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
    have hpos : 0 ≤ (1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact ((Real.sqrt_eq_iff_mul_self_eq (by norm_num : (0 : ℝ) ≤ 2) hpos).mpr
      (by rw [← sq]; exact hsq.symm)).symm
  have hr32 : (1 - 1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
    have hsplit : -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), hr12]
    norm_num
  have hs0 := hasSum_generatingSeriesP_cauchy_product hz
  have hs1 := (hasSum_n_mul_innerBinomCoeff_mul_pow hz).mul_left (3 : ℝ)
  have hsum_val :
      3 * ((1 / 2 : ℝ) * (deriv F₁ (1 / 2) * F₂ (1 / 2) + F₁ (1 / 2) * deriv F₂ (1 / 2))) -
        F₁ (1 / 2) * F₂ (1 / 2) =
      (Real.sqrt 2 / 2) *
        (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) ^ 2 +
          6 * ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (1 / 2) *
            deriv (ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1) (1 / 2)) := by
    dsimp only [F₁, F₂] at hderiv_eq hval_eq
    rw [hderiv_eq, hval_eq, hr12, hr32]
    dsimp only [H]
    ring
  rw [← hsum_val]
  refine (hs1.sub hs0).congr_fun fun n ↦ ?_
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp [h2n]

/-- **Theorem 1** (Eq. (1.1) of `arXiv:2604.03327`), `HasSum` form:
$$\sum_{n=0}^\infty \frac{3n - 1}{2^n}
  \sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k}
  = \frac{3\sqrt{6}}{2\pi}.$$ -/
theorem theorem_one_hasSum :
    HasSum (fun n : ℕ ↦ ((3 * (n : ℝ) - 1) / (2 : ℝ) ^ n) * (innerBinomCoeff n : ℝ))
      (3 * Real.sqrt 6 / (2 * Real.pi)) := by
  have h := diff_op_generatingSeriesP_half
  rw [hypergeom_one_sixth_one_third_half_identity] at h
  have hval :
      (Real.sqrt 2 / 2) * (3 * Real.sqrt 3 / Real.pi) = 3 * Real.sqrt 6 / (2 * Real.pi) := by
    have hsq6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    calc
      (Real.sqrt 2 / 2) * (3 * Real.sqrt 3 / Real.pi)
        = 3 * (Real.sqrt 2 * Real.sqrt 3) / (2 * Real.pi) := by ring
      _ = 3 * Real.sqrt 6 / (2 * Real.pi) := by rw [hsq6]
  rwa [hval] at h

/-- **Theorem 1** (Eq. (1.1) of `arXiv:2604.03327`), `tsum` form. -/
theorem theorem_one :
    ∑' n : ℕ, ((3 * (n : ℝ) - 1) / (2 : ℝ) ^ n) * (innerBinomCoeff n : ℝ) =
      3 * Real.sqrt 6 / (2 * Real.pi) :=
  theorem_one_hasSum.tsum_eq

/-! ### Section 4: Zeilberger Recurrence and Proof of Theorem 2 -/

private noncomputable def summandA (n k : ℕ) : ℚ :=
  if k ≤ n then
    (1 / 2 : ℚ) ^ n *
      (Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
        Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k))
  else 0

private noncomputable def certA (n k : ℕ) : ℚ :=
  if 1 ≤ k ∧ k ≤ n then
    ((k : ℚ) ^ 2 * (3 * (n : ℚ) - 3 * (k : ℚ) + 2) * (6 * (n : ℚ) - 6 * (k : ℚ) + 5) *
        (9 * (k : ℚ) * ((n : ℚ) - (k : ℚ)) - 3 * (n : ℚ) + 20 * (k : ℚ) - 6) /
      (9 * ((n : ℚ) - (k : ℚ) + 1) ^ 2 * ((n : ℚ) - (k : ℚ) + 2) ^ 2)) * summandA n k
  else 0

private lemma summandA_of_gt {n k : ℕ} (hk : n < k) : summandA n k = 0 := by
  simp [summandA, not_le.mpr hk]

private lemma certA_zero (n : ℕ) : certA n 0 = 0 := by
  simp [certA]

private lemma summandA_shift_n1 {n k : ℕ} (hk : k ≤ n) :
    summandA (n + 1) k =
      ((3 * (n : ℚ) - 3 * (k : ℚ) + 2) * (6 * (n : ℚ) - 6 * (k : ℚ) + 5) /
        (36 * ((n : ℚ) - (k : ℚ) + 1) ^ 2)) * summandA n k := by
  have hk1 : k ≤ n + 1 := by omega
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
  have hden : ((n : ℚ) - (k : ℚ) + 1) ≠ 0 := by
    have : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    positivity
  simp only [summandA, hk, hk1, ↓reduceIte, hsub, rat_choose_succ (-2 / 3 : ℚ) (n - k),
    rat_choose_succ (-5 / 6 : ℚ) (n - k), hcast, pow_succ]
  field_simp [hden]
  ring

private lemma summandA_shift_n2 {n k : ℕ} (hk : k ≤ n) :
    summandA (n + 2) k =
      ((3 * (n : ℚ) - 3 * (k : ℚ) + 2) * (3 * (n : ℚ) - 3 * (k : ℚ) + 5) *
        (6 * (n : ℚ) - 6 * (k : ℚ) + 5) * (6 * (n : ℚ) - 6 * (k : ℚ) + 11) /
        (1296 * ((n : ℚ) - (k : ℚ) + 1) ^ 2 * ((n : ℚ) - (k : ℚ) + 2) ^ 2)) * summandA n k := by
  have hk1 : k ≤ n + 1 := by omega
  have h1 := summandA_shift_n1 (n := n + 1) (k := k) hk1
  have h0 := summandA_shift_n1 (n := n) (k := k) hk
  have hn1 : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := Nat.cast_succ n
  rw [h1, h0, hn1]
  have hden1 : ((n : ℚ) - (k : ℚ) + 1) ≠ 0 := by
    have : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    positivity
  have hden2 : ((n : ℚ) - (k : ℚ) + 2) ≠ 0 := by
    have : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    positivity
  have hden1' : ((n : ℚ) + 1 - (k : ℚ) + 1) ≠ 0 := by
    intro h; apply hden2; linear_combination h
  field_simp [hden1, hden2, hden1']
  ring

private lemma summandA_shift_k1 {n k : ℕ} (hk : k < n) :
    ((k : ℚ) + 1) ^ 2 * (3 * (n : ℚ) - 3 * (k : ℚ) - 1) * (6 * (n : ℚ) - 6 * (k : ℚ) - 1) *
        summandA n (k + 1) =
      (3 * (k : ℚ) + 1) * (6 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) ^ 2 * summandA n k := by
  have hk0 : k ≤ n := hk.le
  have hk1 : k + 1 ≤ n := hk
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hcast : ((n - (k + 1) : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk1]; push_cast; ring
  have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hnk_ne : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : n ≠ k := Nat.ne_of_gt hk
    exact sub_ne_zero.mpr (by exact_mod_cast this)
  simp only [summandA, hk0, hk1, ↓reduceIte]
  rw [rat_choose_succ (-1 / 3 : ℚ) k, rat_choose_succ (-1 / 6 : ℚ) k]
  conv_rhs =>
    rw [hsub, rat_choose_succ (-2 / 3 : ℚ) (n - (k + 1)),
      rat_choose_succ (-5 / 6 : ℚ) (n - (k + 1)), hcast]
  field_simp [hk1_ne, hnk_ne]
  ring

private lemma zeilberger_pointwise_A (n k : ℕ) (hk : k < n) :
    144 * ((n : ℚ) + 2) ^ 3 * summandA (n + 2) k -
      4 * (2 * (n : ℚ) + 3) * (18 * (n : ℚ) ^ 2 + 54 * (n : ℚ) + 47) * summandA (n + 1) k +
      ((n : ℚ) + 1) * (6 * (n : ℚ) + 5) * (6 * (n : ℚ) + 7) * summandA n k =
    certA n (k + 1) - certA n k := by
  have h1 : 1 ≤ k + 1 := by omega
  have hk1 : k + 1 ≤ n := hk
  have hden1 : ((n : ℚ) - (k : ℚ) + 1) ≠ 0 := by
    have : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hk.le)
    positivity
  have hden2 : ((n : ℚ) - (k : ℚ) + 2) ≠ 0 := by
    have : 0 ≤ (n : ℚ) - (k : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hk.le)
    positivity
  have hnk_ne : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : n ≠ k := Nat.ne_of_gt hk
    exact sub_ne_zero.mpr (by exact_mod_cast this)
  have hsk := summandA_shift_k1 hk
  have hc_next :
      certA n (k + 1) =
        (((3 * (k : ℚ) + 1) * (6 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) ^ 2 *
            (9 * ((k : ℚ) + 1) * ((n : ℚ) - ((k : ℚ) + 1)) -
              3 * (n : ℚ) + 20 * ((k : ℚ) + 1) - 6)) /
          (9 * ((n : ℚ) - (k : ℚ)) ^ 2 * ((n : ℚ) - (k : ℚ) + 1) ^ 2)) * summandA n k := by
    simp only [certA, h1, hk1, and_self, ↓reduceIte]
    push_cast
    have hnum_eq :
        ((k : ℚ) + 1) ^ 2 * (3 * (n : ℚ) - 3 * ((k : ℚ) + 1) + 2) *
          (6 * (n : ℚ) - 6 * ((k : ℚ) + 1) + 5) * summandA n (k + 1) =
        (3 * (k : ℚ) + 1) * (6 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) ^ 2 * summandA n k := by
      convert hsk using 2; ring
    have hden_eq :
        9 * ((n : ℚ) - ((k : ℚ) + 1) + 1) ^ 2 * ((n : ℚ) - ((k : ℚ) + 1) + 2) ^ 2 =
        9 * ((n : ℚ) - (k : ℚ)) ^ 2 * ((n : ℚ) - (k : ℚ) + 1) ^ 2 := by ring
    rw [hden_eq]
    calc
      (((k : ℚ) + 1) ^ 2 * (3 * (n : ℚ) - 3 * ((k : ℚ) + 1) + 2) *
            (6 * (n : ℚ) - 6 * ((k : ℚ) + 1) + 5) *
            (9 * ((k : ℚ) + 1) * ((n : ℚ) - ((k : ℚ) + 1)) - 3 * (n : ℚ) + 20 * ((k : ℚ) + 1) - 6) /
          (9 * ((n : ℚ) - (k : ℚ)) ^ 2 * ((n : ℚ) - (k : ℚ) + 1) ^ 2)) * summandA n (k + 1)
        = (9 * ((k : ℚ) + 1) * ((n : ℚ) - ((k : ℚ) + 1)) - 3 * (n : ℚ) + 20 * ((k : ℚ) + 1) - 6) /
            (9 * ((n : ℚ) - (k : ℚ)) ^ 2 * ((n : ℚ) - (k : ℚ) + 1) ^ 2) *
            (((k : ℚ) + 1) ^ 2 * (3 * (n : ℚ) - 3 * ((k : ℚ) + 1) + 2) *
              (6 * (n : ℚ) - 6 * ((k : ℚ) + 1) + 5) * summandA n (k + 1)) := by ring
      _ = _ := by rw [hnum_eq]; ring
  rw [summandA_shift_n2 hk.le, summandA_shift_n1 hk.le, hc_next]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [certA_zero, sub_zero, Nat.cast_zero]
    field_simp [hden1, hden2, hnk_ne]
    ring
  · have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    simp only [certA, hk_ge1, hk.le, and_self, ↓reduceIte]
    field_simp [hden1, hden2, hnk_ne]
    ring

private lemma zeilberger_tail_A (n : ℕ) :
    144 * ((n : ℚ) + 2) ^ 3 *
        (summandA (n + 2) n + summandA (n + 2) (n + 1) + summandA (n + 2) (n + 2)) -
      4 * (2 * (n : ℚ) + 3) * (18 * (n : ℚ) ^ 2 + 54 * (n : ℚ) + 47) *
        (summandA (n + 1) n + summandA (n + 1) (n + 1)) +
      ((n : ℚ) + 1) * (6 * (n : ℚ) + 5) * (6 * (n : ℚ) + 7) * summandA n n =
    -certA n n := by
  have hn1 : summandA (n + 1) n = (5 / 18 : ℚ) * summandA n n := by
    rw [summandA_shift_n1 (le_refl n)]; ring
  have hn2 : summandA (n + 2) n = (275 / 2592 : ℚ) * summandA n n := by
    rw [summandA_shift_n2 (le_refl n)]; ring
  have hn1_n1 : summandA (n + 1) (n + 1) =
      ((3 * (n : ℚ) + 1) * (6 * (n : ℚ) + 1) / (36 * ((n : ℚ) + 1) ^ 2)) * summandA n n := by
    simp only [summandA, le_refl, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_one,
      rat_choose_succ (-1 / 3 : ℚ) n, rat_choose_succ (-1 / 6 : ℚ) n, pow_succ]
    have hden : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hn2_n1 : summandA (n + 2) (n + 1) =
      (5 * (3 * (n : ℚ) + 1) * (6 * (n : ℚ) + 1) / (648 * ((n : ℚ) + 1) ^ 2)) * summandA n n := by
    have h := summandA_shift_n1 (n := n + 1) (k := n + 1) (le_refl (n + 1))
    rw [h, hn1_n1]
    push_cast
    have hden : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hn2_n2 : summandA (n + 2) (n + 2) =
      ((3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 4) * (6 * (n : ℚ) + 1) * (6 * (n : ℚ) + 7) /
        (1296 * ((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 2) ^ 2)) * summandA n n := by
    simp only [summandA, le_refl, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right, mul_one,
      rat_choose_succ (-1 / 3 : ℚ) (n + 1), rat_choose_succ (-1 / 6 : ℚ) (n + 1),
      rat_choose_succ (-1 / 3 : ℚ) n, rat_choose_succ (-1 / 6 : ℚ) n, pow_succ]
    push_cast
    have hd1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hd2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hd1, hd2]; ring
  rw [hn1, hn2, hn1_n1, hn2_n1, hn2_n2]
  have hd1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hd2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  by_cases hn0 : n = 0
  · subst hn0
    rw [certA_zero, neg_zero]
    simp only [Nat.cast_zero]
    ring
  · have hn_ge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    simp only [certA, hn_ge1, le_refl, and_self, ↓reduceIte]
    field_simp [hd1, hd2]
    ring

/-- **Zeilberger three-term recurrence for $a_n$** (Section 4 of `arXiv:2604.03327`):
$$144(n+2)^3 a_{n+2} - 4(2n+3)(18n^2+54n+47)a_{n+1} + (n+1)(6n+5)(6n+7)a_n = 0.$$ -/
theorem seqA_recurrence (n : ℕ) :
    144 * ((n : ℚ) + 2) ^ 3 * seqA (n + 2) -
      4 * (2 * (n : ℚ) + 3) * (18 * (n : ℚ) ^ 2 + 54 * (n : ℚ) + 47) * seqA (n + 1) +
      ((n : ℚ) + 1) * (6 * (n : ℚ) + 5) * (6 * (n : ℚ) + 7) * seqA n = 0 := by
  have hseq : ∀ m : ℕ, seqA m = ∑ k ∈ Finset.range (m + 1), summandA m k := by
    intro m
    rw [seqA_def, innerBinomCoeff_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [summandA, hkm]
  rw [hseq (n + 2), hseq (n + 1), hseq n]
  have hs0 : ∑ k ∈ Finset.range (n + 1), summandA n k =
      (∑ k ∈ Finset.range n, summandA n k) + summandA n n := Finset.sum_range_succ _ n
  have hs1 : ∑ k ∈ Finset.range (n + 2), summandA (n + 1) k =
      (∑ k ∈ Finset.range n, summandA (n + 1) k) +
        (summandA (n + 1) n + summandA (n + 1) (n + 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  have hs2 : ∑ k ∈ Finset.range (n + 3), summandA (n + 2) k =
      (∑ k ∈ Finset.range n, summandA (n + 2) k) +
        (summandA (n + 2) n + summandA (n + 2) (n + 1) + summandA (n + 2) (n + 2)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; ring
  rw [hs0, hs1, hs2]
  have hbulk :
      ∑ k ∈ Finset.range n,
        (144 * ((n : ℚ) + 2) ^ 3 * summandA (n + 2) k -
          4 * (2 * (n : ℚ) + 3) * (18 * (n : ℚ) ^ 2 + 54 * (n : ℚ) + 47) * summandA (n + 1) k +
          ((n : ℚ) + 1) * (6 * (n : ℚ) + 5) * (6 * (n : ℚ) + 7) * summandA n k) =
      certA n n := by
    calc
      ∑ k ∈ Finset.range n, _
        = ∑ k ∈ Finset.range n, (certA n (k + 1) - certA n k) :=
          Finset.sum_congr rfl fun k hk ↦ zeilberger_pointwise_A n k (Finset.mem_range.mp hk)
      _ = certA n n - certA n 0 := Finset.sum_range_sub (certA n) n
      _ = certA n n := by rw [certA_zero, sub_zero]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hbulk
  have htail := zeilberger_tail_A n
  linear_combination hbulk + htail

/-- Telescoping identity for `seqA_recurrence` (Section 4):
$$\sum_{k=0}^\infty (36k^3 - 108k^2 - 53k - 9) a_k = 0.$$ -/
theorem seqA_cubic_sum_hasSum :
    HasSum (fun n : ℕ ↦
        ((36 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 - 53 * (n : ℝ) - 9) / (2 : ℝ) ^ n) *
          (innerBinomCoeff n : ℝ)) 0 := by
  let f : ℕ → ℝ := fun n ↦
    ((36 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 - 53 * (n : ℝ) - 9) / (2 : ℝ) ^ n) *
      (innerBinomCoeff n : ℝ)
  let g₁ : ℕ → ℝ := fun n ↦ 144 * ((n : ℝ) + 1) ^ 3 * (seqA (n + 1) : ℝ)
  let g₂ : ℕ → ℝ := fun n ↦
    ((n : ℝ) + 1) * (6 * (n : ℝ) + 5) * (6 * (n : ℝ) + 7) * (seqA n : ℝ)
  let g : ℕ → ℝ := fun n ↦ g₁ n - g₂ n
  have hsum_f : Summable f := by
    refine (summable_poly_mul_innerBinomCoeff
      (P := fun n : ℕ ↦ 36 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 - 53 * (n : ℝ) - 9)
      (C := 206) (d := 3) (by norm_num) (fun n ↦ ?_)
      (z := 1 / 2) (by norm_num)).congr fun n ↦ ?_
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [abs_le]
      constructor <;> nlinarith
    · dsimp only [f]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [h2n]
  have hsum_g₁ : Summable g₁ := by
    have hs : Summable (fun m : ℕ ↦ 144 * (m : ℝ) ^ 3 * (seqA m : ℝ)) := by
      refine (summable_poly_mul_innerBinomCoeff
        (P := fun m : ℕ ↦ 144 * (m : ℝ) ^ 3)
        (C := 144) (d := 3) (by norm_num) (fun m ↦ ?_)
        (z := 1 / 2) (by norm_num)).congr fun m ↦ ?_
      · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
        rw [abs_le]
        constructor <;> nlinarith
      · rw [seqA_def]
        push_cast
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        rw [one_div, inv_pow]
        field_simp [h2m]
    exact ((summable_nat_add_iff 1).mpr hs).congr fun n ↦ by
      dsimp only [g₁]; push_cast; rfl
  have hsum_g₂ : Summable g₂ := by
    refine (summable_poly_mul_innerBinomCoeff
      (P := fun n : ℕ ↦ ((n : ℝ) + 1) * (6 * (n : ℝ) + 5) * (6 * (n : ℝ) + 7))
      (C := 286) (d := 3) (by norm_num) (fun n ↦ ?_)
      (z := 1 / 2) (by norm_num)).congr fun n ↦ ?_
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
      rw [abs_le]
      constructor <;> nlinarith
    · dsimp only [g₂]
      rw [seqA_def]
      push_cast
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [one_div, inv_pow]
      field_simp [h2n]
  have hsum_g : Summable g := hsum_g₁.sub hsum_g₂
  have hpartial : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 2), f k + g (M + 1) = 0 := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, g, g₁, g₂,
        seqA_def, show (1 + 1 : ℕ) = 2 by rfl,
        innerBinomCoeff_zero, innerBinomCoeff_one, innerBinomCoeff_two]
      norm_num
    | succ M ih =>
      have hrecM := congrArg (Rat.cast : ℚ → ℝ) (seqA_recurrence (M + 1))
      have hfM2 :
          f (M + 1 + 1) =
            (36 * ((M : ℝ) + 2) ^ 3 - 108 * ((M : ℝ) + 2) ^ 2 - 53 * ((M : ℝ) + 2) - 9) *
              (seqA (M + 1 + 1) : ℝ) := by
        dsimp only [f]
        rw [seqA_def]
        push_cast
        have h2 : (2 : ℝ) ^ (M + 1 + 1) ≠ 0 := by positivity
        rw [one_div, inv_pow]
        field_simp [h2]
        ring
      rw [Finset.sum_range_succ, hfM2]
      dsimp only [g, g₁, g₂] at ih ⊢
      push_cast at ih hrecM ⊢
      linear_combination ih + hrecM
  have htend_f : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 2), f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hsum_f.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  have htend_g : Tendsto (fun M : ℕ ↦ g (M + 1)) atTop (𝓝 0) :=
    hsum_g.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have htend_zero :
      Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 2), f k + g (M + 1)) atTop (𝓝 0) := by
    simp only [hpartial, tendsto_const_nhds]
  have htsum_zero : ∑' k : ℕ, f k = 0 := by
    have hsum_lim := htend_f.add htend_g
    rw [add_zero] at hsum_lim
    exact tendsto_nhds_unique hsum_lim htend_zero
  rw [← htsum_zero]
  exact hsum_f.hasSum

/-- `tsum` form of `seqA_cubic_sum_hasSum`. -/
theorem seqA_cubic_sum_eq_zero :
    ∑' n : ℕ,
      ((36 * (n : ℝ) ^ 3 - 108 * (n : ℝ) ^ 2 - 53 * (n : ℝ) - 9) / (2 : ℝ) ^ n) *
        (innerBinomCoeff n : ℝ) = 0 :=
  seqA_cubic_sum_hasSum.tsum_eq

/-- **Theorem 2, first identity** (Eq. (1.2) of `arXiv:2604.03327`),
`HasSum` form:
$$\sum_{n=0}^\infty \frac{9n^3 - 27n^2 - 14n - 2}{2^n}
  \sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k}
  = -\frac{3\sqrt{6}}{8\pi}.$$ -/
theorem theorem_two_one_hasSum :
    HasSum (fun n : ℕ ↦
        ((9 * (n : ℝ) ^ 3 - 27 * (n : ℝ) ^ 2 - 14 * (n : ℝ) - 2) / (2 : ℝ) ^ n) *
          (innerBinomCoeff n : ℝ))
      (-(3 * Real.sqrt 6 / (8 * Real.pi))) := by
  have hdiff := (seqA_cubic_sum_hasSum.sub theorem_one_hasSum).mul_left (1 / 4 : ℝ)
  have hval : (1 / 4 : ℝ) * (0 - 3 * Real.sqrt 6 / (2 * Real.pi)) =
      -(3 * Real.sqrt 6 / (8 * Real.pi)) := by ring
  rw [← hval]
  refine hdiff.congr_fun fun n ↦ ?_
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  ring

/-- **Theorem 2, first identity** (Eq. (1.2) of `arXiv:2604.03327`),
`tsum` form. -/
theorem theorem_two_one :
    ∑' n : ℕ,
      ((9 * (n : ℝ) ^ 3 - 27 * (n : ℝ) ^ 2 - 14 * (n : ℝ) - 2) / (2 : ℝ) ^ n) *
        (innerBinomCoeff n : ℝ) = -(3 * Real.sqrt 6 / (8 * Real.pi)) :=
  theorem_two_one_hasSum.tsum_eq

/-- **Theorem 2, second identity** (Eq. (1.3) of `arXiv:2604.03327`),
`HasSum` form:
$$\sum_{n=0}^\infty \frac{18n^3 - 54n^2 - 25n - 5}{2^n}
  \sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k}
  = \frac{3\sqrt{6}}{4\pi}.$$ -/
theorem theorem_two_two_hasSum :
    HasSum (fun n : ℕ ↦
        ((18 * (n : ℝ) ^ 3 - 54 * (n : ℝ) ^ 2 - 25 * (n : ℝ) - 5) / (2 : ℝ) ^ n) *
          (innerBinomCoeff n : ℝ))
      (3 * Real.sqrt 6 / (4 * Real.pi)) := by
  have hsum := (seqA_cubic_sum_hasSum.add theorem_one_hasSum).mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (0 + 3 * Real.sqrt 6 / (2 * Real.pi)) =
      3 * Real.sqrt 6 / (4 * Real.pi) := by ring
  rw [← hval]
  refine hsum.congr_fun fun n ↦ ?_
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  ring

/-- **Theorem 2, second identity** (Eq. (1.3) of `arXiv:2604.03327`),
`tsum` form. -/
theorem theorem_two_two :
    ∑' n : ℕ,
      ((18 * (n : ℝ) ^ 3 - 54 * (n : ℝ) ^ 2 - 25 * (n : ℝ) - 5) / (2 : ℝ) ^ n) *
        (innerBinomCoeff n : ℝ) = 3 * Real.sqrt 6 / (4 * Real.pi) :=
  theorem_two_two_hasSum.tsum_eq

end

end Papers.arxiv_2604_03327
