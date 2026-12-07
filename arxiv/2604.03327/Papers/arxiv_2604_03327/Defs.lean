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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.Binomial

/-!
# Core Definitions and Series Terms for $1/\pi$ Series via Cauchy Product

Defines the binomial convolution coefficients, generating series, recurrence sequences,
Guillera's Ramanujan-type series terms, and Z.-W. Sun's supercongruence conjecture from
Roman Le Lan, *Series for $1/\pi$ arising from Cauchy product* (`arXiv:2604.03327`).

## Main declarations

* `Papers.arxiv_2604_03327.innerBinomCoeff`: the inner binomial convolution
  $\sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k}$.
* `Papers.arxiv_2604_03327.diagonalBinomCoeff`: the symmetric binomial convolution
  $\sum_{k=0}^n \binom{-1/3}{k}\binom{-1/6}{k}\binom{-1/3}{n-k}\binom{-1/6}{n-k}$.
* `Papers.arxiv_2604_03327.generatingSeriesP`: the generating power series
  $P(z) = \sum_{n=0}^\infty c_n z^n$.
* `Papers.arxiv_2604_03327.seqA`: the sequence
  $a_n = 2^{-n} \sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k}$.
* `Papers.arxiv_2604_03327.guilleraTerm`: the $k$-th summand of Guillera's Ramanujan-type
  series for $1/\pi$.
* `Papers.arxiv_2604_03327.generalSeriesTerm`: the $n$-th summand of the general family
  $\sum_{n=0}^\infty (an + b) q^n c_n$.
* `Papers.arxiv_2604_03327.SunSupercongruenceConjecture`: Z.-W. Sun's open supercongruence
  conjecture modulo $p^2$ for primes $p > 3$.

## Source correspondence

Source: `arXiv:2604.03327v2`:
* Eq. (3.1) (Section 3): `Papers.arxiv_2604_03327.innerBinomCoeff`,
  `Papers.arxiv_2604_03327.generatingSeriesP`.
* Lemma 1, Eq. (2.1) (Section 2): `Papers.arxiv_2604_03327.diagonalBinomCoeff`.
* Lemma 2, Eq. (2.2) (Section 2): `Papers.arxiv_2604_03327.guilleraTerm`.
* Eq. (1.4) (Section 1): `Papers.arxiv_2604_03327.generalSeriesTerm`.
* Conjecture 1 (Z.-W. Sun, Section 1): `Papers.arxiv_2604_03327.SunSupercongruenceConjecture`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Finset Polynomial
open scoped Nat

/-! ### Core Binomial Convolution Coefficients and Series -/

/-- The inner binomial convolution coefficient
`c_n = ∑ k ∈ range (n + 1), C(-1/3, k) * C(-2/3, n - k) * C(-1/6, k) * C(-5/6, n - k)`. -/
noncomputable def innerBinomCoeff (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
      Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k)

/-- Definitional expansion of `innerBinomCoeff`. -/
theorem innerBinomCoeff_def (n : ℕ) :
    innerBinomCoeff n =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
          Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k) :=
  rfl

/-- The symmetric binomial convolution coefficient
`∑ k ∈ range (n + 1), C(-1/3, k) * C(-1/6, k) * C(-1/3, n - k) * C(-1/6, n - k)`
appearing in Lemma 1 (Eq. (2.1)). -/
noncomputable def diagonalBinomCoeff (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-1 / 6 : ℚ) k *
      Ring.choose (-1 / 3 : ℚ) (n - k) * Ring.choose (-1 / 6 : ℚ) (n - k)

/-- Definitional expansion of `diagonalBinomCoeff`. -/
theorem diagonalBinomCoeff_def (n : ℕ) :
    diagonalBinomCoeff n =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-1 / 6 : ℚ) k *
          Ring.choose (-1 / 3 : ℚ) (n - k) * Ring.choose (-1 / 6 : ℚ) (n - k) :=
  rfl

/-- The generating function
`P(z) = ∑' n : ℕ, (innerBinomCoeff n : ℝ) * z ^ n` (Eq. (3.1)). -/
noncomputable def generatingSeriesP (z : ℝ) : ℝ :=
  ∑' n : ℕ, (innerBinomCoeff n : ℝ) * z ^ n

/-- Definitional expansion of `generatingSeriesP`. -/
theorem generatingSeriesP_def (z : ℝ) :
    generatingSeriesP z = ∑' n : ℕ, (innerBinomCoeff n : ℝ) * z ^ n :=
  rfl

/-- The rational sequence
`a_n = (1 / 2 ^ n) * innerBinomCoeff n` used in the proof of Theorem 2 (Section 4). -/
noncomputable def seqA (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ n * innerBinomCoeff n

/-- Definitional expansion of `seqA`. -/
theorem seqA_def (n : ℕ) :
    seqA n = (1 / 2 : ℚ) ^ n * innerBinomCoeff n :=
  rfl

/-- The `k`-th term of Guillera's Ramanujan-type series (Lemma 2, Eq. (2.2)):
`(6k / (3√3) + 1 / (3√3)) * ((1/2)_k (1/3)_k (2/3)_k) / (2^k k!^3)`. -/
noncomputable def guilleraTerm (k : ℕ) : ℝ :=
  (6 * (k : ℝ) / (3 * Real.sqrt 3) + 1 / (3 * Real.sqrt 3)) *
    ((ascPochhammer ℝ k).eval (1 / 2) * (ascPochhammer ℝ k).eval (1 / 3) *
      (ascPochhammer ℝ k).eval (2 / 3) / ((2 : ℝ) ^ k * ((k ! : ℝ) ^ 3)))

/-- Definitional expansion of `guilleraTerm`. -/
theorem guilleraTerm_def (k : ℕ) :
    guilleraTerm k =
      (6 * (k : ℝ) / (3 * Real.sqrt 3) + 1 / (3 * Real.sqrt 3)) *
        ((ascPochhammer ℝ k).eval (1 / 2) * (ascPochhammer ℝ k).eval (1 / 3) *
          (ascPochhammer ℝ k).eval (2 / 3) / ((2 : ℝ) ^ k * ((k ! : ℝ) ^ 3))) :=
  rfl

/-- The `n`-th term `(a * n + b) * q ^ n * innerBinomCoeff n` of the general family
Eq. (1.4). -/
noncomputable def generalSeriesTerm (a b : ℤ) (q : ℚ) (n : ℕ) : ℝ :=
  ((a : ℝ) * (n : ℝ) + (b : ℝ)) * (q : ℝ) ^ n * (innerBinomCoeff n : ℝ)

/-- Definitional expansion of `generalSeriesTerm`. -/
theorem generalSeriesTerm_def (a b : ℤ) (q : ℚ) (n : ℕ) :
    generalSeriesTerm a b q n =
      ((a : ℝ) * (n : ℝ) + (b : ℝ)) * (q : ℝ) ^ n * (innerBinomCoeff n : ℝ) :=
  rfl

/-- **Z.-W. Sun's Supercongruence Conjecture** (Conjecture in Section 1 of `arXiv:2604.03327`,
originally proposed in Z.-W. Sun, *Conjectures and results on $x^2 \bmod p^2$ with
$4p=x^2+dy^2$*, 2013): for every prime `p > 3`,
`∑ n ∈ range p, ((3n - 1) / 2^n) * innerBinomCoeff n ≡ -p * (-6 / p) (mod p^2)`,
expressed in cleared-denominator integer form
`p^2 ∣ (S.num - S.den * (-p * legendreSym p (-6)))`. -/
def SunSupercongruenceConjecture : Prop :=
  ∀ p : ℕ, ∀ (hp : Nat.Prime p), 3 < p →
    let S : ℚ := ∑ n ∈ Finset.range p,
      ((3 * (n : ℚ) - 1) / (2 : ℚ) ^ n) * innerBinomCoeff n
    ((p : ℤ) ^ 2) ∣ (S.num - (S.den : ℤ) * (-(p : ℤ) * @legendreSym p ⟨hp⟩ (-6)))

/-- Unfolding characterization of `SunSupercongruenceConjecture`. -/
theorem sunSupercongruenceConjecture_iff :
    SunSupercongruenceConjecture ↔
      ∀ p : ℕ, ∀ (hp : Nat.Prime p), 3 < p →
        let S : ℚ := ∑ n ∈ Finset.range p,
          ((3 * (n : ℚ) - 1) / (2 : ℚ) ^ n) * innerBinomCoeff n
        ((p : ℤ) ^ 2) ∣ (S.num - (S.den : ℤ) * (-(p : ℤ) * @legendreSym p ⟨hp⟩ (-6))) :=
  Iff.rfl

/-! ### Generalized Binomial Recurrences and Small-Index Values -/

/-- Recurrence `Ring.choose r (k + 1) = Ring.choose r k * (r - k) / (k + 1)` over `ℚ`. -/
theorem rat_choose_succ (r : ℚ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - (k : ℚ)) / ((k : ℚ) + 1) := by
  have h := Ring.choose_smul_choose r (Nat.le_add_right k 1)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hk1]
  push_cast at h
  linarith

/-- Evaluation `Ring.choose r 2 = r * (r - 1) / 2`. -/
theorem rat_choose_two (r : ℚ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  rw [rat_choose_succ r 1, Ring.choose_one_right r]
  norm_num

/-- `innerBinomCoeff 0 = 1`. -/
@[simp]
theorem innerBinomCoeff_zero : innerBinomCoeff 0 = 1 := by
  simp [innerBinomCoeff_def]

/-- `innerBinomCoeff 1 = 11 / 18`. -/
@[simp]
theorem innerBinomCoeff_one : innerBinomCoeff 1 = 11 / 18 := by
  simp [innerBinomCoeff_def, Finset.sum_range_succ]
  norm_num

/-- `innerBinomCoeff 2 = 103 / 216`. -/
theorem innerBinomCoeff_two : innerBinomCoeff 2 = 103 / 216 := by
  simp [innerBinomCoeff_def, Finset.sum_range_succ, rat_choose_two]
  norm_num

/-- `diagonalBinomCoeff 0 = 1`. -/
@[simp]
theorem diagonalBinomCoeff_zero : diagonalBinomCoeff 0 = 1 := by
  simp [diagonalBinomCoeff_def]

/-- `diagonalBinomCoeff 1 = 1 / 9`. -/
@[simp]
theorem diagonalBinomCoeff_one : diagonalBinomCoeff 1 = 1 / 9 := by
  simp [diagonalBinomCoeff_def, Finset.sum_range_succ]
  norm_num

/-- `seqA 0 = 1`. -/
@[simp]
theorem seqA_zero : seqA 0 = 1 := by
  simp [seqA_def]

/-- `seqA 1 = 11 / 36`. -/
@[simp]
theorem seqA_one : seqA 1 = 11 / 36 := by
  simp [seqA_def]
  norm_num

/-- `seqA 2 = 103 / 864`. -/
theorem seqA_two : seqA 2 = 103 / 864 := by
  rw [seqA_def, innerBinomCoeff_two]
  norm_num

/-! ### Nonnegativity, Bounds, and Summability -/

/-- For `-1 ≤ r ≤ 0`, `(-1)^k * Ring.choose r k` lies in `[0, 1]`. -/
theorem neg_one_pow_mul_rat_choose_mem_Icc {r : ℚ} (hr0 : -1 ≤ r) (hr1 : r ≤ 0) (k : ℕ) :
    0 ≤ (-1 : ℚ) ^ k * Ring.choose r k ∧ (-1 : ℚ) ^ k * Ring.choose r k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rat_choose_succ]
    have hfac : 0 ≤ ((k : ℚ) - r) / ((k : ℚ) + 1) ∧ ((k : ℚ) - r) / ((k : ℚ) + 1) ≤ 1 := by
      have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      refine ⟨div_nonneg (by linarith) hk1.le, (div_le_one hk1).mpr (by linarith)⟩
    have heq :
        (-1 : ℚ) ^ k * -1 * (Ring.choose r k * (r - (k : ℚ)) / ((k : ℚ) + 1)) =
          ((-1 : ℚ) ^ k * Ring.choose r k) * (((k : ℚ) - r) / ((k : ℚ) + 1)) := by
      ring
    rw [heq]
    refine ⟨mul_nonneg ih.1 hfac.1, ?_⟩
    calc
      ((-1 : ℚ) ^ k * Ring.choose r k) * (((k : ℚ) - r) / ((k : ℚ) + 1))
          ≤ 1 * 1 := mul_le_mul ih.2 hfac.2 hfac.1 zero_le_one
      _ = 1 := one_mul 1

/-- Every coefficient `innerBinomCoeff n` satisfies `0 ≤ innerBinomCoeff n ≤ n + 1`. -/
theorem innerBinomCoeff_bounds (n : ℕ) :
    0 ≤ innerBinomCoeff n ∧ innerBinomCoeff n ≤ (n : ℚ) + 1 := by
  rw [innerBinomCoeff_def]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      0 ≤ Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
        Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k) ∧
      Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
        Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k) ≤ 1 := by
    intro k hk
    have h1 := neg_one_pow_mul_rat_choose_mem_Icc (r := -1 / 3) (by norm_num) (by norm_num) k
    have h2 := neg_one_pow_mul_rat_choose_mem_Icc (r := -2 / 3) (by norm_num) (by norm_num) (n - k)
    have h3 := neg_one_pow_mul_rat_choose_mem_Icc (r := -1 / 6) (by norm_num) (by norm_num) k
    have h4 := neg_one_pow_mul_rat_choose_mem_Icc (r := -5 / 6) (by norm_num) (by norm_num) (n - k)
    have hsign :
        ((-1 : ℚ) ^ k * Ring.choose (-1 / 3 : ℚ) k) *
          ((-1 : ℚ) ^ (n - k) * Ring.choose (-2 / 3 : ℚ) (n - k)) *
          ((-1 : ℚ) ^ k * Ring.choose (-1 / 6 : ℚ) k) *
          ((-1 : ℚ) ^ (n - k) * Ring.choose (-5 / 6 : ℚ) (n - k)) =
          Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
            Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k) := by
      have hk2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hnk2 : (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ (n - k) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        ((-1 : ℚ) ^ k * Ring.choose (-1 / 3 : ℚ) k) *
            ((-1 : ℚ) ^ (n - k) * Ring.choose (-2 / 3 : ℚ) (n - k)) *
            ((-1 : ℚ) ^ k * Ring.choose (-1 / 6 : ℚ) k) *
            ((-1 : ℚ) ^ (n - k) * Ring.choose (-5 / 6 : ℚ) (n - k))
          = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ (n - k)) *
              (Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
                Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k)) := by ring
        _ = _ := by rw [hk2, hnk2, one_mul, one_mul]
    rw [← hsign]
    have h12 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
    have h123 := mul_le_mul h12 h3.2 h3.1 (by norm_num)
    have h1234 := mul_le_mul h123 h4.2 h4.1 (by norm_num)
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg h1.1 h2.1) h3.1) h4.1, ?_⟩
    linarith
  refine ⟨Finset.sum_nonneg fun k hk ↦ (hterm k hk).1, ?_⟩
  calc
    ∑ k ∈ Finset.range (n + 1),
        Ring.choose (-1 / 3 : ℚ) k * Ring.choose (-2 / 3 : ℚ) (n - k) *
          Ring.choose (-1 / 6 : ℚ) k * Ring.choose (-5 / 6 : ℚ) (n - k)
      ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℚ) := Finset.sum_le_sum fun k hk ↦ (hterm k hk).2
    _ = (n : ℚ) + 1 := by simp

/-- Real-valued bounds `0 ≤ (innerBinomCoeff n : ℝ) ≤ n + 1`. -/
theorem innerBinomCoeff_real_bounds (n : ℕ) :
    0 ≤ (innerBinomCoeff n : ℝ) ∧ (innerBinomCoeff n : ℝ) ≤ (n : ℝ) + 1 := by
  obtain ⟨h0, h1⟩ := innerBinomCoeff_bounds n
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

/-- For any polynomial `P : ℕ → ℝ` bounded by `C * (n + 1)^d` and any `|z| < 1`,
the weighted series `n ↦ P n * (innerBinomCoeff n : ℝ) * z ^ n` is summable. -/
theorem summable_poly_mul_innerBinomCoeff {P : ℕ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hP : ∀ n : ℕ, |P n| ≤ C * ((n : ℝ) + 1) ^ d) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ P n * (innerBinomCoeff n : ℝ) * z ^ n) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  have hr_pos : 0 < |z| := abs_pos.mpr hz0
  set r : ℝ := (|z| + 1) / 2
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hr_nonneg : 0 ≤ r := by dsimp only [r]; positivity
  have hr_pos' : 0 < r := by dsimp only [r]; positivity
  set M : ℝ := C * ((d + 1 : ℕ) ! : ℝ) / (1 - |z| / r) ^ (d + 2)
  have hratio : |z| / r < 1 := by
    rw [div_lt_one hr_pos']
    dsimp only [r]; linarith
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ M * r ^ n)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left M) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
  obtain ⟨hc0, hc1⟩ := innerBinomCoeff_real_bounds n
  rw [abs_of_nonneg hc0]
  have hpoly : ((n : ℝ) + 1) ^ (d + 1) * (|z| / r) ^ n ≤
      ((d + 1 : ℕ) ! : ℝ) / (1 - |z| / r) ^ (d + 2) := by
    have hnorm_zr : ‖|z| / r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_pos.le hr_pos'.le)]
      exact hratio
    have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (d + 1) hnorm_zr
    have hterm_le := hgeom.summable.le_tsum n fun m _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hr_pos.le hr_pos'.le) m)
    rw [hgeom.tsum_eq] at hterm_le
    have hchoose : ((n : ℝ) + 1) ^ (d + 1) ≤
        ((d + 1 : ℕ) ! : ℝ) * ((n + (d + 1)).choose (d + 1) : ℝ) := by
      have hdesc : ((n + (d + 1)).descFactorial (d + 1) : ℝ) =
          ((d + 1 : ℕ) ! : ℝ) * ((n + (d + 1)).choose (d + 1) : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + (d + 1)) (d + 1)
      rw [← hdesc]
      have hnat : (n + 1) ^ (d + 1) ≤ (n + (d + 1)).descFactorial (d + 1) := by
        rw [Nat.descFactorial_eq_prod_range]
        calc
          (n + 1) ^ (d + 1) = ∏ _i ∈ Finset.range (d + 1), (n + 1) := by
            rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range (d + 1), (n + (d + 1) - i) := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            have hid : i < d + 1 := Finset.mem_range.mp hi
            omega
      exact_mod_cast hnat
    calc
      ((n : ℝ) + 1) ^ (d + 1) * (|z| / r) ^ n
          ≤ ((d + 1 : ℕ) ! : ℝ) * (((n + (d + 1)).choose (d + 1) : ℝ) * (|z| / r) ^ n) := by
            have := mul_le_mul_of_nonneg_right hchoose
              (pow_nonneg (div_nonneg hr_pos.le hr_pos'.le) n)
            linarith
      _ ≤ ((d + 1 : ℕ) ! : ℝ) * (1 / (1 - |z| / r) ^ (d + 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            simpa [show d + 1 + 1 = d + 2 by omega] using hterm_le
      _ = ((d + 1 : ℕ) ! : ℝ) / (1 - |z| / r) ^ (d + 2) := by ring
  calc
    |P n| * (innerBinomCoeff n : ℝ) * |z| ^ n
        ≤ (C * ((n : ℝ) + 1) ^ d) * ((n : ℝ) + 1) * |z| ^ n := by
          gcongr
          exact hP n
    _ = C * (((n : ℝ) + 1) ^ (d + 1) * (|z| / r) ^ n) * r ^ n := by
          rw [div_pow, pow_succ]
          field_simp [hr_pos'.ne']
    _ ≤ C * (((d + 1 : ℕ) ! : ℝ) / (1 - |z| / r) ^ (d + 2)) * r ^ n := by
          gcongr
    _ = M * r ^ n := by dsimp only [M]; ring

/-- For `|q| < 1`, `generalSeriesTerm a b q` is summable. -/
theorem summable_generalSeriesTerm (a b : ℤ) {q : ℚ} (hq : |(q : ℝ)| < 1) :
    Summable (generalSeriesTerm a b q) := by
  have hP : ∀ n : ℕ,
      |(a : ℝ) * (n : ℝ) + (b : ℝ)| ≤ (|(a : ℝ)| + |(b : ℝ)|) * ((n : ℝ) + 1) ^ 1 := by
    intro n
    rw [pow_one]
    calc
      |(a : ℝ) * (n : ℝ) + (b : ℝ)| ≤ |(a : ℝ) * (n : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| * (n : ℝ) + |(b : ℝ)| := by rw [abs_mul, Nat.abs_cast]
      _ ≤ (|(a : ℝ)| + |(b : ℝ)|) * ((n : ℝ) + 1) := by
            nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ), Nat.cast_nonneg (α := ℝ) n]
  rw [summable_congr fun n ↦ generalSeriesTerm_def a b q n]
  exact (summable_poly_mul_innerBinomCoeff (add_nonneg (abs_nonneg _) (abs_nonneg _)) hP hq).congr
    fun n ↦ by ring

end Papers.arxiv_2604_03327
