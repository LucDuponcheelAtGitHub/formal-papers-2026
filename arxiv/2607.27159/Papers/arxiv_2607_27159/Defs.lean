module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Entropy Bounds, Averaging Lemma, and Seed Counting

Core mathematical definitions and foundational lemmas for the Lean 4 formalization of Kevin Pratt,
*Breaking the $2^n$ barrier for graph $k$-coloring* (`arXiv:2607.27159`).

## Main definitions

* `Papers.arxiv_2607_27159.binEntropyBits`: base-2 binary entropy `H(x)` (`main.tex:201`).
* `Papers.arxiv_2607_27159.AdjGraph`: canonical `n`-vertex simple graph encoded by its `n × n`
  adjacency bitmatrix, with `toSimpleGraph` and `encAdjGraph`.
* `Papers.arxiv_2607_27159.Profile`, `Profile.paletteMass`, `Profile.IsEtaGood`: color class size
  profiles and `η`-good palettes (`main.tex:224-226`).
* `Papers.arxiv_2607_27159.IsRealizable`, `HasProfileColoring`,
  `HasConstrainedProfileColoring`, `HasListColoring`, `IsAlphaDeltaBounded`: realizability,
  profile-constrained coloring, list coloring, and `(α, Δ)`-boundedness (`main.tex:139, 211, 233`).
* `Papers.arxiv_2607_27159.heavyPalette`, `heavyClass`, `seenPalette`, `seenClass`:
  `Σ_T(v)`, `U_R`, and `V_R(S)` (`main.tex:154-156, 415`).

## Main results

* `Papers.arxiv_2607_27159.sum_choose_le_two_rpow_binEntropyBits`: standard binomial tail bound
  `∑_{i ≤ s} C(n, i) ≤ 2 ^ (H(s / n) * n)` for `s ≤ n / 2`.
* `Papers.arxiv_2607_27159.sum_choose_le_exp_mul_div_pow` and
  `degen_branch_exponent_lt_half`: binomial tail and parameter inequalities for `lem:degen`
  (`main.tex:327-329`).
* `Papers.arxiv_2607_27159.lemma_averaging`: the distribution averaging lemma (`lem:averaging`,
  `main.tex:340-350`).
* `Papers.arxiv_2607_27159.acceptCount_two_stage_ge`, `acceptCount_repeat_fail_le`,
  `acceptCount_chain_ge`, `card_mod_hit_ge`: finite bitstring probability bounds for one-sided
  randomized verifiers (`Cslib.Complexity.acceptCount`).
-/

public section

namespace Papers.arxiv_2607_27159

open Finset Cslib.Complexity

/-! ### Base-2 binary entropy and binomial tail bounds -/

/-- Base-2 binary entropy `H(x) = -x log₂ x - (1 - x) log₂ (1 - x)` (`main.tex:201`),
defined via Mathlib's natural-log `Real.binEntropy x / Real.log 2`. -/
noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- `binEntropyBits` is nonnegative on `[0, 1]`. -/
theorem binEntropyBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEntropyBits x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_pos (by norm_num)).le

/-- `binEntropyBits` is strictly positive on `(0, 1)`. -/
theorem binEntropyBits_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < binEntropyBits x :=
  div_pos (Real.binEntropy_pos hx0 hx1) (Real.log_pos (by norm_num))

/-- `binEntropyBits x < 1` whenever `x ≠ 1 / 2`. -/
theorem binEntropyBits_lt_one {x : ℝ} (hx : x ≠ 1 / 2) : binEntropyBits x < 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits, div_lt_one hlog]
  exact Real.binEntropy_lt_log_two.mpr (by simpa [one_div] using hx)

/-- `binEntropyBits x ≤ 1` everywhere. -/
theorem binEntropyBits_le_one (x : ℝ) : binEntropyBits x ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits, div_le_one hlog]
  exact Real.binEntropy_le_log_two

/-- `binEntropyBits` is strictly increasing on `[0, 1 / 2]`. -/
theorem binEntropyBits_strictMonoOn : StrictMonoOn binEntropyBits (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : a ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using ha
  have hb' : b ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hb
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn ha' hb' hab) hlog

/-- `binEntropyBits` is symmetric about `1 / 2`. -/
theorem binEntropyBits_one_sub (x : ℝ) : binEntropyBits (1 - x) = binEntropyBits x := by
  simp [binEntropyBits]

/-- `binEntropyBits` is continuous everywhere on `ℝ`. -/
theorem continuous_binEntropyBits : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- `2 ^ (binEntropyBits x * n) = exp (Real.binEntropy x * n)`. -/
theorem two_rpow_binEntropyBits_mul (x n : ℝ) :
    (2 : ℝ) ^ (binEntropyBits x * n) = Real.exp (Real.binEntropy x * n) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropyBits]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  congr 1
  field_simp [hlog]

/-- Standard binomial tail bound: for `0 < s`, `s ≤ n / 2` (as reals, `2 * s ≤ n`),
`∑_{i ≤ s} C(n, i) ≤ 2 ^ (H(s / n) * n)`. -/
theorem sum_choose_le_two_rpow_binEntropyBits {n s : ℕ} (hs : 0 < s) (h2s : 2 * s ≤ n) :
    ((∑ i ∈ range (s + 1), n.choose i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (binEntropyBits ((s : ℝ) / n) * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  set p : ℝ := (s : ℝ) / n
  have hp0 : 0 < p := div_pos hs_pos hn_pos
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * s ≤ n := by exact_mod_cast h2s
    linarith
  have hp1 : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hp_le_1p : p ≤ 1 - p := by linarith
  have hsum_one : ∑ i ∈ range (n + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) = 1 := by
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h.symm
    ring
  have hterm : ∀ i ∈ range (s + 1),
      (n.choose i : ℝ) * (p ^ s * (1 - p) ^ (n - s)) ≤
        (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    intro i hi
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsn : s ≤ n := by omega
    have hmul : p ^ s * (1 - p) ^ (n - s) ≤ p ^ i * (1 - p) ^ (n - i) := by
      have h1 : p ^ s = p ^ i * p ^ (s - i) := by rw [← pow_add, Nat.add_sub_of_le his]
      have h2 : (1 - p) ^ (n - i) = (1 - p) ^ (s - i) * (1 - p) ^ (n - s) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, h2]
      have h3 : p ^ (s - i) ≤ (1 - p) ^ (s - i) := pow_le_pow_left₀ hp0.le hp_le_1p (s - i)
      have h4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (pow_nonneg hp0.le i))
        (pow_nonneg h1p.le (n - s))
      linarith
    have := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (n.choose i))
    linarith
  have hbound : ((∑ i ∈ range (s + 1), n.choose i : ℕ) : ℝ) * (p ^ s * (1 - p) ^ (n - s)) ≤ 1 := by
    calc ((∑ i ∈ range (s + 1), n.choose i : ℕ) : ℝ) * (p ^ s * (1 - p) ^ (n - s))
        = ∑ i ∈ range (s + 1), (n.choose i : ℝ) * (p ^ s * (1 - p) ^ (n - s)) := by
            push_cast; rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ range (s + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun i _ _ => by positivity
      _ = 1 := hsum_one
  have hprod_pos : 0 < p ^ s * (1 - p) ^ (n - s) := by positivity
  have hprod_eq : (p ^ s * (1 - p) ^ (n - s))⁻¹ = (2 : ℝ) ^ (binEntropyBits p * n) := by
    rw [two_rpow_binEntropyBits_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hlog_eq : -Real.log (p ^ s * (1 - p) ^ (n - s)) =
        (Real.negMulLog p + Real.negMulLog (1 - p)) * n := by
      rw [Real.log_mul (pow_ne_zero s hp0.ne') (pow_ne_zero (n - s) h1p.ne'),
        Real.log_pow, Real.log_pow, Real.negMulLog_def]
      have hsn : s ≤ n := by omega
      have hns : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn
      rw [hns]
      have hp_mul : p * (n : ℝ) = s := div_mul_cancel₀ (s : ℝ) hn_pos.ne'
      have h1p_mul : (1 - p) * (n : ℝ) = (n : ℝ) - (s : ℝ) := by
        rw [sub_mul, one_mul, hp_mul]
      rw [add_mul]
      dsimp only
      rw [neg_mul, neg_mul, neg_mul, neg_mul, mul_right_comm p, hp_mul,
        mul_right_comm (1 - p), h1p_mul]
      ring
    rw [← hlog_eq, Real.exp_neg, Real.exp_log hprod_pos]
  calc ((∑ i ∈ range (s + 1), n.choose i : ℕ) : ℝ)
      = ((∑ i ∈ range (s + 1), n.choose i : ℕ) : ℝ) *
          (p ^ s * (1 - p) ^ (n - s)) * (p ^ s * (1 - p) ^ (n - s))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hprod_pos.ne', mul_one]
    _ ≤ 1 * (p ^ s * (1 - p) ^ (n - s))⁻¹ :=
          mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hprod_pos.le)
    _ = (2 : ℝ) ^ (binEntropyBits p * n) := by rw [one_mul, hprod_eq]

/-- Monotonicity form of the binomial tail bound: for `0 < η < 1 / 2` and
`(s : ℝ) ≤ (1 / 2 - η) * n`, `∑_{i ≤ s} C(n, i) ≤ 2 ^ (H(1 / 2 - η) * n)`. -/
theorem sum_choose_le_two_rpow_binEntropyBits_of_le {n s : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hs : (s : ℝ) ≤ (1 / 2 - η) * n) :
    ((∑ i ∈ range (s + 1), n.choose i : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (binEntropyBits (1 / 2 - η) * n) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num)
      (mul_nonneg (binEntropyBits_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg n))
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Nat.cast_zero, mul_zero] at hs
    have : (0 : ℝ) < s := by exact_mod_cast hs_pos
    linarith
  have hn_rpos : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have h2s : 2 * s ≤ n := by
    have : (2 * s : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hdiv : (s : ℝ) / n ≤ 1 / 2 - η := (div_le_iff₀ hn_rpos).mpr hs
  have hH_le : binEntropyBits ((s : ℝ) / n) ≤ binEntropyBits (1 / 2 - η) := by
    rcases eq_or_lt_of_le hdiv with heq | hlt
    · rw [heq]
    · exact (binEntropyBits_strictMonoOn ⟨by positivity, by linarith⟩
        ⟨by linarith, by linarith⟩ hlt).le
  exact (sum_choose_le_two_rpow_binEntropyBits hs_pos h2s).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hH_le (Nat.cast_nonneg n)))

/-- Binomial tail upper bound `∑_{i ≤ c} C(d, i) ≤ (e * d / c) ^ c` for `1 ≤ c ≤ d`
(`main.tex:328`). -/
theorem sum_choose_le_exp_mul_div_pow {d c : ℕ} (hc : 1 ≤ c) (hcd : c ≤ d) :
    ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) ≤ (Real.exp 1 * d / c) ^ c := by
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le hc hcd)
  set x : ℝ := (c : ℝ) / d
  have hx0 : 0 < x := div_pos hc_pos hd_pos
  have hx1 : x ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hcd)
  have h1 : ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) * x ^ c ≤ (1 + x) ^ d := by
    calc ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) * x ^ c
        = ∑ i ∈ range (c + 1), (d.choose i : ℝ) * x ^ c := by push_cast; rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ range (c + 1), (d.choose i : ℝ) * x ^ i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hic : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hic)
              (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (d + 1), (d.choose i : ℝ) * x ^ i := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun i _ _ => by positivity
      _ = (1 + x) ^ d := by
            rw [add_comm 1 x, add_pow]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [mul_comm]
  have h2 : (1 + x) ^ d ≤ Real.exp 1 ^ c := by
    calc (1 + x) ^ d ≤ (Real.exp x) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) d
      _ = Real.exp ((d : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (c : ℝ) := by congr 1; exact mul_div_cancel₀ (c : ℝ) hd_pos.ne'
      _ = Real.exp 1 ^ c := by rw [← Real.exp_nat_mul, mul_one]
  have hxc_pos : 0 < x ^ c := pow_pos hx0 c
  have hinv : Real.exp 1 ^ c / x ^ c = (Real.exp 1 * d / c) ^ c := by
    rw [← div_pow]
    congr 1
    dsimp only [x]
    field_simp [hc_pos.ne', hd_pos.ne']
  calc ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ)
      = ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) * x ^ c / x ^ c :=
          (mul_div_cancel_right₀ _ hxc_pos.ne').symm
    _ ≤ Real.exp 1 ^ c / x ^ c := div_le_div_of_nonneg_right (h1.trans h2) hxc_pos.le
    _ = (Real.exp 1 * d / c) ^ c := hinv

/-- Explicit parameter inequality for `lem:degen` (`main.tex:327-329`): taking
`d = 2 ^ (k + 4) * (c + 1) * (k + c + 4)`, we have
`2 ^ k * (1 + k + log₂ (∑_{i ≤ c} C(d, i))) / (d - c) < 1 / 2`. -/
theorem degen_branch_exponent_lt_half (k c : ℕ) :
    let d := 2 ^ (k + 4) * (c + 1) * (k + c + 4)
    (2 : ℝ) ^ k *
      (1 + (k : ℝ) + Real.logb 2 ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ)) /
      ((d - c : ℕ) : ℝ) < 1 / 2 := by
  intro d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_gt_2c : 2 * c < d := by
    have h16 : 16 ≤ 2 ^ (k + 4) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 4 ≤ k + c + 4 := by omega
    have hprod : 16 * (c + 1) * 4 ≤ d :=
      Nat.mul_le_mul (Nat.mul_le_mul_right (c + 1) h16) h4
    omega
  have hdc_pos : (0 : ℝ) < ((d - c : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - c by omega)
  have hdc_ge : (d : ℝ) / 2 < ((d - c : ℕ) : ℝ) := by
    have hsub : ((d - c : ℕ) : ℝ) = (d : ℝ) - (c : ℝ) := Nat.cast_sub (by omega)
    rw [hsub]
    have h2c : (2 : ℝ) * c < d := by exact_mod_cast hd_gt_2c
    linarith
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      Real.logb_one, add_zero, Nat.sub_zero]
    rw [div_lt_iff₀ (by simpa using hdc_pos)]
    have hd_eq : (d : ℝ) = (2 : ℝ) ^ k * 16 * ((k : ℝ) + 4) := by
      dsimp only [d]; push_cast; rw [pow_add]; ring
    rw [hd_eq]
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  · have hsum_pos : (0 : ℝ) < ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) := by
      have hge : 1 ≤ ∑ i ∈ range (c + 1), d.choose i := by
        have h0 : 0 ∈ range (c + 1) := Finset.mem_range.mpr (by omega)
        calc 1 = d.choose 0 := by simp
          _ ≤ ∑ i ∈ range (c + 1), d.choose i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
      exact_mod_cast hge
    have htail := sum_choose_le_exp_mul_div_pow hc_pos (by omega : c ≤ d)
    have hlog_tail : Real.logb 2 ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) ≤
        (c : ℝ) * Real.logb 2 (Real.exp 1 * d / c) := by
      calc Real.logb 2 ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ)
          ≤ Real.logb 2 ((Real.exp 1 * d / c) ^ c) :=
            Real.logb_le_logb_of_le (by norm_num) hsum_pos htail
        _ = (c : ℝ) * Real.logb 2 (Real.exp 1 * d / c) := Real.logb_pow 2 _ c
    have hexp_lt : Real.exp 1 < 4 := by
      linarith [Real.exp_one_lt_d9]
    have hdc_div : (d : ℝ) / c ≤ (2 : ℝ) ^ (k + 5) * ((k : ℝ) + c + 4) := by
      rw [div_le_iff₀ (by exact_mod_cast hc_pos : (0 : ℝ) < c)]
      have hc1 : (c : ℝ) + 1 ≤ 2 * (c : ℝ) := by
        have : (1 : ℝ) ≤ c := by exact_mod_cast hc_pos
        linarith
      have hd_eq : (d : ℝ) = (2 : ℝ) ^ (k + 4) * ((c : ℝ) + 1) * ((k : ℝ) + c + 4) := by
        dsimp only [d]; push_cast; ring
      have hpow5 : (2 : ℝ) ^ (k + 5) = (2 : ℝ) ^ (k + 4) * 2 := by rw [pow_succ]
      rw [hd_eq, hpow5]
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by positivity
      have hpos2 : (0 : ℝ) ≤ (k : ℝ) + c + 4 := by positivity
      nlinarith [mul_nonneg hpos1 hpos2]
    have hed_lt : Real.exp 1 * d / c < (2 : ℝ) ^ (k + 7) * ((k : ℝ) + c + 4) := by
      have hpos : (0 : ℝ) < (d : ℝ) / c := by positivity
      calc Real.exp 1 * d / c = Real.exp 1 * ((d : ℝ) / c) := by ring
        _ < 4 * ((2 : ℝ) ^ (k + 5) * ((k : ℝ) + c + 4)) := by
            have h1 : Real.exp 1 * ((d : ℝ) / c) < 4 * ((d : ℝ) / c) :=
              mul_lt_mul_of_pos_right hexp_lt hpos
            have h2 : 4 * ((d : ℝ) / c) ≤ 4 * ((2 : ℝ) ^ (k + 5) * ((k : ℝ) + c + 4)) :=
              mul_le_mul_of_nonneg_left hdc_div (by norm_num)
            linarith
        _ = (2 : ℝ) ^ (k + 7) * ((k : ℝ) + c + 4) := by
            rw [show k + 7 = (k + 5) + 2 by omega, pow_add]; ring
    have hlog_bound : Real.logb 2 (Real.exp 1 * d / c) ≤ (k : ℝ) + 7 + ((k : ℝ) + c + 4) := by
      have hlog_le : Real.logb 2 (Real.exp 1 * d / c) ≤
          Real.logb 2 ((2 : ℝ) ^ (k + 7) * ((k : ℝ) + c + 4)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hed_lt.le
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_le
      have hlog_self : Real.logb 2 ((k : ℝ) + c + 4) ≤ (k : ℝ) + c + 4 := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]
        have h2pow : (k : ℝ) + c + 4 ≤ (2 : ℝ) ^ (k + c + 4) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k + c + 4)).le
        have hlog_pow := Real.log_le_log (by positivity) h2pow
        rw [Real.log_pow] at hlog_pow
        push_cast at hlog_pow
        linarith
      push_cast at hlog_le
      linarith
    have hnum_le : 1 + (k : ℝ) + Real.logb 2 ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ) ≤
        1 + (k : ℝ) + (c : ℝ) * ((k : ℝ) + 7 + ((k : ℝ) + c + 4)) := by
      have := mul_le_mul_of_nonneg_left hlog_bound (Nat.cast_nonneg c)
      linarith
    have hd_eq : (d : ℝ) = (2 : ℝ) ^ k * 16 * ((c : ℝ) + 1) * ((k : ℝ) + c + 4) := by
      dsimp only [d]; push_cast; rw [pow_add]; ring
    rw [div_lt_iff₀ hdc_pos]
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h4 : 1 + (k : ℝ) + (c : ℝ) * ((k : ℝ) + 7 + ((k : ℝ) + c + 4)) <
        4 * ((c : ℝ) + 1) * ((k : ℝ) + c + 4) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) c]
    have h5 : (2 : ℝ) ^ k * (4 * ((c : ℝ) + 1) * ((k : ℝ) + c + 4)) =
        (1 / 2 : ℝ) * ((d : ℝ) / 2) := by
      rw [hd_eq]; ring
    have h6 : (2 : ℝ) ^ k *
        (1 + (k : ℝ) + Real.logb 2 ((∑ i ∈ range (c + 1), d.choose i : ℕ) : ℝ)) <
        (2 : ℝ) ^ k * (4 * ((c : ℝ) + 1) * ((k : ℝ) + c + 4)) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hnum_le h4) h2k
    linarith

/-- Any polynomial factor times `2 ^ (δ * n)` with `δ < 1` is bounded by `C * (2 - ε) ^ n`
for some `ε ∈ (0, 1)` and constant `C > 0`. -/
theorem exists_subtwo_of_exp_lt_one {δ : ℝ} (hδ : δ < 1) (e : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (2 : ℝ) ^ (δ * n) * ((n : ℝ) + 1) ^ e ≤ C * (2 - ε) ^ n := by
  set δ' : ℝ := (δ + 1) / 2
  have hδlt : δ < δ' := by dsimp only [δ']; linarith
  have hδ'lt : δ' < 1 := by dsimp only [δ']; linarith
  set δ₁ : ℝ := max δ' (1 / 2)
  have hδ₁_gt : δ < δ₁ := lt_of_lt_of_le hδlt (le_max_left _ _)
  have hδ₁_lt : δ₁ < 1 := max_lt hδ'lt (by norm_num)
  have h2δ₁_gt1 : 1 < (2 : ℝ) ^ δ₁ := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ δ₁ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
          (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have h2δ₁_lt2 : (2 : ℝ) ^ δ₁ < 2 := by
    calc (2 : ℝ) ^ δ₁ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hδ₁_lt
      _ = 2 := Real.rpow_one 2
  refine ⟨2 - (2 : ℝ) ^ δ₁, by linarith, by linarith, ?_⟩
  have hgap₁ : 0 < (δ₁ - δ) * Real.log 2 :=
    mul_pos (sub_pos.mpr hδ₁_gt) (Real.log_pos (by norm_num))
  set a : ℝ := (δ₁ - δ) * Real.log 2
  have ha : 0 < a := hgap₁
  set C : ℝ := ((e + 1 : ℕ) : ℝ) ^ e * (Nat.factorial e : ℝ) / a ^ e + (2 : ℝ) ^ e
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n => ?_⟩
  have hpow_eq : (2 - (2 - (2 : ℝ) ^ δ₁)) ^ n = (2 : ℝ) ^ (δ₁ * n) := by
    rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hpow_eq]
  have hsplit : (2 : ℝ) ^ (δ₁ * n) = (2 : ℝ) ^ (δ * n) * Real.exp (a * n) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1; dsimp only [a]; ring
  rw [hsplit, ← mul_assoc, mul_comm C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, zero_add, one_pow, mul_zero, Real.exp_zero, mul_one]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ ((e + 1 : ℕ) : ℝ) ^ e * (Nat.factorial e : ℝ) / a ^ e := by positivity
    linarith
  · have hstep : (a * n) ^ e / (Nat.factorial e : ℝ) ≤ Real.exp (a * n) :=
      Real.pow_div_factorial_le_exp (a * n) (by positivity) e
    have hne : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      linarith
    have hpow : ((n : ℝ) + 1) ^ e ≤ (2 : ℝ) ^ e * (n : ℝ) ^ e := by
      calc ((n : ℝ) + 1) ^ e ≤ (2 * (n : ℝ)) ^ e := pow_le_pow_left₀ (by positivity) hne e
        _ = (2 : ℝ) ^ e * (n : ℝ) ^ e := mul_pow 2 (n : ℝ) e
    have hCge : (2 : ℝ) ^ e * (Nat.factorial e : ℝ) / a ^ e ≤ C := by
      have h2le : (2 : ℝ) ^ e ≤ ((e + 1 : ℕ) : ℝ) ^ e := by
        rcases Nat.eq_zero_or_pos e with rfl | he
        · simp
        · exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 2 ≤ e + 1 by omega)) e
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2le (Nat.cast_nonneg (Nat.factorial e)))
        (pow_nonneg ha.le e)
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ e := by positivity
      linarith
    calc ((n : ℝ) + 1) ^ e ≤ (2 : ℝ) ^ e * (n : ℝ) ^ e := hpow
      _ = ((2 : ℝ) ^ e * (Nat.factorial e : ℝ) / a ^ e) *
            ((a * n) ^ e / (Nat.factorial e : ℝ)) := by
            rw [show (a * (n : ℝ)) ^ e = a ^ e * (n : ℝ) ^ e from mul_pow a (n : ℝ) e]
            have hfac : (Nat.factorial e : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e
            have hap : a ^ e ≠ 0 := pow_ne_zero e ha.ne'
            field_simp [hfac, hap]
      _ ≤ C * Real.exp (a * n) := by
            exact mul_le_mul hCge hstep (by positivity) hC_pos.le

/-! ### Canonical adjacency-matrix graph representation -/

/-- Canonical `n`-vertex simple graph given by a symmetric irreflexive `n × n` adjacency
bitmatrix. -/
@[ext]
structure AdjGraph where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Row-major `n × n` adjacency bitmatrix. -/
  adj : List Bool
  /-- Length of the adjacency bitmatrix is `n * n`. -/
  adj_length : adj.length = n * n
  /-- No self-loops. -/
  adj_irrefl : ∀ i < n, adj.getD (i * n + i) false = false
  /-- Symmetry of the adjacency matrix. -/
  adj_symm : ∀ i < n, ∀ j < n, adj.getD (i * n + j) false = adj.getD (j * n + i) false

namespace AdjGraph

/-- Executable adjacency query on an `AdjGraph`. -/
def adjBool (G : AdjGraph) (i j : Fin G.n) : Bool :=
  G.adj.getD (i.val * G.n + j.val) false

/-- The Mathlib `SimpleGraph (Fin G.n)` determined by `G : AdjGraph`. -/
def toSimpleGraph (G : AdjGraph) : SimpleGraph (Fin G.n) where
  Adj i j := G.adjBool i j = true
  symm := ⟨fun i j h => by
    simp only [adjBool] at h ⊢
    rwa [G.adj_symm j.val j.isLt i.val i.isLt]⟩
  loopless := ⟨fun i h => by
    simp only [adjBool] at h
    rw [G.adj_irrefl i.val i.isLt] at h
    exact Bool.false_ne_true h⟩

/-- Decidable adjacency instance for `G.toSimpleGraph`. -/
instance instDecidableRelAdj (G : AdjGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (G.adjBool i j = true))

/-- Cross-module adjacency characterization for `AdjGraph.toSimpleGraph`. -/
theorem toSimpleGraph_adj_iff (G : AdjGraph) (i j : Fin G.n) :
    G.toSimpleGraph.Adj i j ↔ G.adj.getD (i.val * G.n + j.val) false = true := by rfl

/-- Convert an `AdjGraph` to a `Cslib.Complexity.Graph` on vertices `0, …, n - 1`. -/
def toCslibGraph (G : AdjGraph) : Cslib.Complexity.Graph where
  vertices := List.range G.n
  edges := (List.range G.n).flatMap fun i =>
    ((List.range G.n).filter fun j => G.adj.getD (i * G.n + j) false).map fun j => (i, j)

private theorem getD_flatMap_range_matrix {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) (d : α) :
    ∀ (m a b : ℕ), a < m → b < n →
      ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).getD (a * n + b) d =
        f a b := by
  intro m
  induction m with
  | zero => intro a _ ha _; omega
  | succ m ih =>
    intro a b ha hb
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).length =
        m * n := by
      simp [List.length_flatMap, List.sum_replicate]
    by_cases ham : a < m
    · have hlt : a * n + b < m * n := by nlinarith
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
        List.getElem_append_left (by rw [hlen]; exact hlt),
        ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
      exact ih a b ham hb
    · have haeq : a = m := by omega
      subst haeq
      have hlen2 : ((List.range n).map fun j => f a j).length = n := by simp
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, hlen2]; omega),
        List.getElem_append_right (by rw [hlen]; omega)]
      have hsub : a * n + b - ((List.range a).flatMap fun i =>
          (List.range n).map fun j => f i j).length = b := by rw [hlen]; omega
      rw [List.getElem_map, List.getElem_range, hsub]

/-- Convert any `Cslib.Complexity.Graph` into a canonical `AdjGraph` on its `n` distinct
vertices. -/
def ofCslibGraph (G : Cslib.Complexity.Graph) : AdjGraph :=
  let vs := G.distinctVertices
  let n := vs.length
  let adj := (List.range n).flatMap fun i =>
    (List.range n).map fun j => G.adjBool (vs.getD i 0) (vs.getD j 0)
  { n := n
    adj := adj
    adj_length := by
      simp [adj, List.length_flatMap, List.sum_replicate]
    adj_irrefl := fun i hi => by
      dsimp only [adj]
      rw [getD_flatMap_range_matrix n (fun x y => G.adjBool (vs.getD x 0) (vs.getD y 0))
        false n i i hi hi]
      exact (Graph.adjBool_eq_false_iff G _ _).mpr (G.toSimpleGraph.loopless.irrefl _)
    adj_symm := fun i hi j hj => by
      dsimp only [adj]
      rw [getD_flatMap_range_matrix n (fun x y => G.adjBool (vs.getD x 0) (vs.getD y 0))
        false n i j hi hj,
        getD_flatMap_range_matrix n (fun x y => G.adjBool (vs.getD x 0) (vs.getD y 0))
        false n j i hj hi]
      rcases hb1 : G.adjBool (vs.getD i 0) (vs.getD j 0) with _ | _ <;>
        rcases hb2 : G.adjBool (vs.getD j 0) (vs.getD i 0) with _ | _
      · rfl
      · exfalso
        have htrue := (Graph.adjBool_eq_true_iff G _ _).mp hb2
        exact (Graph.adjBool_eq_false_iff G _ _).mp hb1 htrue.symm
      · exfalso
        have htrue := (Graph.adjBool_eq_true_iff G _ _).mp hb1
        exact (Graph.adjBool_eq_false_iff G _ _).mp hb2 htrue.symm
      · rfl }

/-- The vertex count of `ofCslibGraph G` equals `G.distinctVertices.length`. -/
@[simp] theorem ofCslibGraph_n (G : Cslib.Complexity.Graph) :
    (ofCslibGraph G).n = G.distinctVertices.length := by rfl

/-- Explicit row-major adjacency bitmatrix of `ofCslibGraph G`. -/
theorem ofCslibGraph_adj (G : Cslib.Complexity.Graph) :
    (ofCslibGraph G).adj =
      let vs := G.distinctVertices
      (List.range vs.length).flatMap fun i =>
        (List.range vs.length).map fun j => G.adjBool (vs.getD i 0) (vs.getD j 0) := by rfl

/-- `G.ofCslibGraph` is isomorphic as a simple graph to `G.induced`. -/
def ofCslibGraphIso (G : Cslib.Complexity.Graph) :
    (ofCslibGraph G).toSimpleGraph ≃g G.induced where
  toEquiv := (Fin.castOrderIso (ofCslibGraph_n G)).toEquiv.trans G.vertexEquiv
  map_rel_iff' := by
    intro a b
    simp only [toSimpleGraph, adjBool, Graph.induced_adj, Equiv.trans_apply,
      RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
      Graph.vertexEquiv_apply, Fin.val_cast]
    rw [← Graph.adjBool_eq_true_iff]
    change G.adjBool (G.distinctVertices.getD a.val 0) (G.distinctVertices.getD b.val 0) = true ↔
      ((List.range G.distinctVertices.length).flatMap fun i =>
        (List.range G.distinctVertices.length).map fun j =>
          G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).getD
        (a.val * G.distinctVertices.length + b.val) false = true
    rw [getD_flatMap_range_matrix G.distinctVertices.length
      (fun x y => G.adjBool (G.distinctVertices.getD x 0) (G.distinctVertices.getD y 0))
      false G.distinctVertices.length a.val b.val a.isLt b.isLt]

/-- `G ∈ KColoring k ↔ (ofCslibGraph G).toSimpleGraph.Colorable k`. -/
theorem mem_KColoring_iff_ofCslibGraph {k : ℕ} {G : Cslib.Complexity.Graph} :
    G ∈ KColoring k ↔ (ofCslibGraph G).toSimpleGraph.Colorable k := by
  rw [KColoring, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c⟩ => ⟨c.comap (ofCslibGraphIso G).toHom⟩,
    fun ⟨c⟩ => ⟨c.comap (ofCslibGraphIso G).symm.toHom⟩⟩

/-- Canonical binary encoding of `AdjGraph` as `(n, adj)` via `encPair encNat encBits`. -/
def encAdjGraph : AdjGraph ↪ List Bool where
  toFun G := Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
    (G.n, G.adj)
  inj' G₁ G₂ h := by
    have hp := (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      Turing.MultiTapeTM.encBits).injective h
    exact AdjGraph.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

/-- Explicit value of `AdjGraph.encAdjGraph`. -/
theorem encAdjGraph_apply (G : AdjGraph) :
    encAdjGraph G = Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      Turing.MultiTapeTM.encBits (G.n, G.adj) := by rfl

/-- Bit-length of `encAdjGraph G` is quadratic in `G.n`: at most `G.n ^ 2 + 2 * G.n + 5`. -/
theorem length_encAdjGraph_le (G : AdjGraph) :
    (encAdjGraph G).length ≤ G.n ^ 2 + 2 * G.n + 5 := by
  change (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
    (G.n, G.adj)).length ≤ G.n ^ 2 + 2 * G.n + 5
  simp only [Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.encBits_apply, G.adj_length]
  have hn : (Turing.MultiTapeTM.encNat G.n).length ≤ G.n + 2 := by
    have h := Turing.MultiTapeTM.length_encNat_le_log2_add_two (j := G.n) (N := G.n) (by omega)
    have hlog : Nat.log2 G.n ≤ G.n := by
      rcases Nat.eq_zero_or_pos G.n with h0 | hpos
      · simp [h0]
      · exact ((Nat.log2_lt hpos.ne').mpr Nat.lt_two_pow_self).le
    omega
  nlinarith

/-- The `k`-coloring decision language on canonical adjacency-matrix graphs. -/
def KColoringAdj (k : ℕ) : Set AdjGraph :=
  {G | G.toSimpleGraph.Colorable k}

/-- Membership characterization for `AdjGraph.KColoringAdj`. -/
theorem mem_KColoringAdj_iff {k : ℕ} {G : AdjGraph} :
    G ∈ KColoringAdj k ↔ G.toSimpleGraph.Colorable k := by rfl

end AdjGraph

/-! ### Profiles, `η`-good palettes, realizability, list coloring, and `(α, Δ)`-boundedness -/

/-- A color-class size profile on `n` vertices and `k` colors (`main.tex:137, 222`):
`counts i` vertices receive color `i`, with `∑ i, counts i = n`. -/
@[ext]
structure Profile (k n : ℕ) where
  /-- Number of vertices assigned to each color `i : Fin k`. -/
  counts : Fin k → ℕ
  /-- The class sizes sum to `n`. -/
  sum_counts : ∑ i : Fin k, counts i = n

namespace Profile

/-- Fractional mass `p_i = counts i / n` of color `i` (taking `0` when `n = 0`). -/
noncomputable def mass {k n : ℕ} (p : Profile k n) (i : Fin k) : ℝ :=
  (p.counts i : ℝ) / (n : ℝ)

/-- Total vertex count `∑_{i ∈ R} counts i` of a palette `R ⊆ [k]`. -/
def paletteCount {k n : ℕ} (p : Profile k n) (R : Finset (Fin k)) : ℕ :=
  ∑ i ∈ R, p.counts i

/-- Total fractional mass `p(R) = ∑_{i ∈ R} p(i)` of a palette `R ⊆ [k]` (`main.tex:225`). -/
noncomputable def paletteMass {k n : ℕ} (p : Profile k n) (R : Finset (Fin k)) : ℝ :=
  ∑ i ∈ R, p.mass i

/-- A palette `R ⊆ [k]` is `η`-good if `p(R) ≤ 1 / 2 - η` (`main.tex:225`). -/
def IsEtaGood {k n : ℕ} (p : Profile k n) (η : ℝ) (R : Finset (Fin k)) : Prop :=
  p.paletteMass R ≤ 1 / 2 - η

/-- Cross-module expansion of `Profile.mass`. -/
theorem mass_eq {k n : ℕ} (p : Profile k n) (i : Fin k) :
    p.mass i = (p.counts i : ℝ) / (n : ℝ) := by rfl

/-- Cross-module expansion of `Profile.paletteCount`. -/
theorem paletteCount_eq {k n : ℕ} (p : Profile k n) (R : Finset (Fin k)) :
    p.paletteCount R = ∑ i ∈ R, p.counts i := by rfl

/-- Cross-module expansion of `Profile.paletteMass`. -/
theorem paletteMass_eq {k n : ℕ} (p : Profile k n) (R : Finset (Fin k)) :
    p.paletteMass R = ∑ i ∈ R, p.mass i := by rfl

/-- Cross-module characterization of `Profile.IsEtaGood`. -/
theorem isEtaGood_iff {k n : ℕ} {p : Profile k n} {η : ℝ} {R : Finset (Fin k)} :
    p.IsEtaGood η R ↔ p.paletteMass R ≤ 1 / 2 - η := by rfl

theorem paletteMass_eq_div {k n : ℕ} (p : Profile k n) (R : Finset (Fin k)) :
    p.paletteMass R = (p.paletteCount R : ℝ) / (n : ℝ) := by
  rw [paletteMass_eq p R, paletteCount_eq p R]
  simp only [mass, Nat.cast_sum, Finset.sum_div]

theorem paletteMass_univ {k n : ℕ} (hn : 0 < n) (p : Profile k n) :
    p.paletteMass Finset.univ = 1 := by
  rw [paletteMass_eq_div, paletteCount, p.sum_counts, div_self (by exact_mod_cast hn.ne')]

theorem paletteMass_compl {k n : ℕ} (hn : 0 < n) (p : Profile k n) (R : Finset (Fin k)) :
    p.paletteMass Rᶜ = 1 - p.paletteMass R := by
  have h := Finset.sum_add_sum_compl R p.mass
  have hu : ∑ i : Fin k, p.mass i = 1 := p.paletteMass_univ hn
  linarith [show p.paletteMass R + p.paletteMass Rᶜ = 1 from h.trans hu]

theorem paletteCount_le_of_isEtaGood {k n : ℕ} {p : Profile k n} {η : ℝ} {R : Finset (Fin k)}
    (hR : p.IsEtaGood η R) : (p.paletteCount R : ℝ) ≤ (1 / 2 - η) * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : p.paletteCount R = 0 := by
      have hle : p.paletteCount R ≤ ∑ i : Fin k, p.counts i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [p.sum_counts] at hle
      omega
    simp [h0]
  · rw [IsEtaGood, paletteMass_eq_div] at hR
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp hR

end Profile

/-- A proper `k`-coloring `c` of `G` has profile `p` if each color `i` appears exactly `p.counts i`
times (`main.tex:137`). -/
def ColoringHasProfile {V : Type*} [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (c : G.Coloring (Fin k)) (p : Profile k n) : Prop :=
  ∀ i : Fin k, (Finset.univ.filter fun v : V => c v = i).card = p.counts i

/-- `G` admits a `k`-coloring with profile `p` (`main.tex:137`). -/
def HasProfileColoring {V : Type*} [Fintype V] (G : SimpleGraph V) {k n : ℕ}
    (p : Profile k n) : Prop :=
  ∃ c : G.Coloring (Fin k), ColoringHasProfile c p

/-- `G` admits a `k`-coloring with profile `p` such that every vertex `v ∈ A` receives a color
in `R` (`main.tex:233`). -/
def HasConstrainedProfileColoring {V : Type*} [Fintype V] (G : SimpleGraph V) {k n : ℕ}
    (p : Profile k n) (A : Finset V) (R : Finset (Fin k)) : Prop :=
  ∃ c : G.Coloring (Fin k), ColoringHasProfile c p ∧ ∀ v ∈ A, c v ∈ R

/-- A vertex subset `S ⊆ V` is `R`-realizable (for profile `p`) if `S` can be partitioned into
independent sets `(C_i)_{i ∈ R}` of sizes `p.counts i` (`main.tex:139`). -/
def IsRealizable {V : Type*} (G : SimpleGraph V) {k n : ℕ}
    (p : Profile k n) (R : Finset (Fin k)) (S : Finset V) : Prop :=
  ∃ c : {v // v ∈ S} → Fin k,
    (∀ v, c v ∈ R) ∧
    (∀ u v, G.Adj u.1 v.1 → c u ≠ c v) ∧
    (∀ i ∈ R, (Finset.univ.filter fun v : {v // v ∈ S} => c v = i).card = p.counts i)

/-- `G` admits a proper list coloring respecting `L : V → Finset (Fin k)` (`main.tex:214`). -/
def HasListColoring {V : Type*} (G : SimpleGraph V) {k : ℕ} (L : V → Finset (Fin k)) : Prop :=
  ∃ c : G.Coloring (Fin k), ∀ v : V, c v ∈ L v

/-- A finite graph `G` is `(α, Δ)`-bounded if at least `α * |V|` vertices have degree at most `Δ`
(`main.tex:211`). -/
def IsAlphaDeltaBounded {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (Δ : ℕ) : Prop :=
  α * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter fun v : V => G.degree v ≤ Δ).card : ℝ)

/-- Cross-module characterization of `ColoringHasProfile`. -/
theorem coloringHasProfile_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    {c : G.Coloring (Fin k)} {p : Profile k n} :
    ColoringHasProfile c p ↔
      ∀ i : Fin k, (Finset.univ.filter fun v : V => c v = i).card = p.counts i := by rfl

/-- Cross-module characterization of `HasProfileColoring`. -/
theorem hasProfileColoring_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    {p : Profile k n} :
    HasProfileColoring G p ↔ ∃ c : G.Coloring (Fin k), ColoringHasProfile c p := by rfl

/-- Cross-module characterization of `HasConstrainedProfileColoring`. -/
theorem hasConstrainedProfileColoring_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    {p : Profile k n} {A : Finset V} {R : Finset (Fin k)} :
    HasConstrainedProfileColoring G p A R ↔
      ∃ c : G.Coloring (Fin k), ColoringHasProfile c p ∧ ∀ v ∈ A, c v ∈ R := by rfl

/-- Cross-module characterization of `IsRealizable`. -/
theorem isRealizable_iff {V : Type*} {G : SimpleGraph V} {k n : ℕ}
    {p : Profile k n} {R : Finset (Fin k)} {S : Finset V} :
    IsRealizable G p R S ↔
      ∃ c : {v // v ∈ S} → Fin k,
        (∀ v, c v ∈ R) ∧
        (∀ u v, G.Adj u.1 v.1 → c u ≠ c v) ∧
        (∀ i ∈ R, (Finset.univ.filter fun v : {v // v ∈ S} => c v = i).card = p.counts i) := by
  rfl

/-- Cross-module characterization of `HasListColoring`. -/
theorem hasListColoring_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {L : V → Finset (Fin k)} :
    HasListColoring G L ↔ ∃ c : G.Coloring (Fin k), ∀ v : V, c v ∈ L v := by rfl

/-- Cross-module characterization of `IsAlphaDeltaBounded`. -/
theorem isAlphaDeltaBounded_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : ℝ} {Δ : ℕ} :
    IsAlphaDeltaBounded G α Δ ↔
      α * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter fun v : V => G.degree v ≤ Δ).card : ℝ) := by
  rfl

/-! ### Heavy palettes `Σ_T(v)`, classes `U_R`, and seen classes `V_R(S)` -/

/-- `Σ_T(v) = {i ∈ [k] : |N(v) ∩ C_i| ≥ T}` for a coloring `c` (`main.tex:154, 471`). -/
def heavyPalette {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : G.Coloring (Fin k)) (T : ℕ) (v : V) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => T ≤ ((G.neighborFinset v).filter fun u => c u = i).card

/-- `U_R = {v ∈ V : Σ_T(v) = R}` (`main.tex:156, 473`). -/
def heavyClass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (c : G.Coloring (Fin k)) (T : ℕ) (R : Finset (Fin k)) : Finset V :=
  Finset.univ.filter fun v : V => heavyPalette G c T v = R

/-- Colors of neighbors of `v` inside `S` under a coloring `cS` of `S` (`main.tex:415`). -/
def seenPalette {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (S : Finset V) (cS : V → Fin k) (v : V) : Finset (Fin k) :=
  ((G.neighborFinset v) ∩ S).image cS

/-- `V_R(S) = {v ∈ V : seenPalette G S cS v = R}` (`main.tex:415`). -/
def seenClass {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (S : Finset V) (cS : V → Fin k) (R : Finset (Fin k)) : Finset V :=
  Finset.univ.filter fun v : V => seenPalette G S cS v = R

/-- Membership in `heavyPalette`. -/
theorem mem_heavyPalette_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {c : G.Coloring (Fin k)} {T : ℕ} {v : V} {i : Fin k} :
    i ∈ heavyPalette G c T v ↔ T ≤ ((G.neighborFinset v).filter fun u => c u = i).card := by
  simp [heavyPalette]

/-- Membership in `heavyClass`. -/
theorem mem_heavyClass_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {c : G.Coloring (Fin k)} {T : ℕ} {R : Finset (Fin k)} {v : V} :
    v ∈ heavyClass G c T R ↔ heavyPalette G c T v = R := by
  simp [heavyClass]

/-- Membership in `seenPalette`. -/
theorem mem_seenPalette_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} {cS : V → Fin k} {v : V} {i : Fin k} :
    i ∈ seenPalette G S cS v ↔ ∃ u ∈ G.neighborFinset v ∩ S, cS u = i := by
  simp [seenPalette]

/-- Membership in `seenClass`. -/
theorem mem_seenClass_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} {cS : V → Fin k} {R : Finset (Fin k)} {v : V} :
    v ∈ seenClass G S cS R ↔ seenPalette G S cS v = R := by
  simp [seenClass]

/-- A vertex `v` never sees its own color in `heavyPalette G c T v` when `1 ≤ T`
(`main.tex:474`). -/
theorem color_not_mem_heavyPalette {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (c : G.Coloring (Fin k))
    {T : ℕ} (hT : 1 ≤ T) (v : V) : c v ∉ heavyPalette G c T v := by
  simp only [heavyPalette, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hempty : (G.neighborFinset v).filter (fun u => c u = c v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro u hu
    exact (c.valid ((G.mem_neighborFinset v u).mp hu)).symm
  rw [hempty, Finset.card_empty]
  omega

/-- Every vertex of degree at least `T * (k - 1) + 1` has nonempty `heavyPalette`
(`main.tex:474`). -/
theorem heavyPalette_nonempty_of_degree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (c : G.Coloring (Fin k))
    {T : ℕ} (hT : 1 ≤ T) {v : V} (hdeg : T * (k - 1) + 1 ≤ G.degree v) :
    (heavyPalette G c T v).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hlt : ∀ i : Fin k, ((G.neighborFinset v).filter fun u => c u = i).card < T := by
    intro i
    have hni : i ∉ heavyPalette G c T v := by simp [hemp]
    simp only [heavyPalette, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hni
    exact hni
  have hzero : ((G.neighborFinset v).filter fun u => c u = c v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    exact (c.valid ((G.mem_neighborFinset v u).mp hu)).symm
  have hsum : G.degree v =
      ∑ i ∈ Finset.univ.erase (c v), ((G.neighborFinset v).filter fun u => c u = i).card := by
    rw [← G.card_neighborFinset_eq_degree,
      Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c v)), hzero, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase (c v), ((G.neighborFinset v).filter fun u => c u = i).card ≤
      (Finset.univ.erase (c v)).card * (T - 1) := by
    calc _ ≤ ∑ _i ∈ Finset.univ.erase (c v), (T - 1) :=
          Finset.sum_le_sum fun i _ => by have := hlt i; omega
      _ = _ := by simp
  have hcard : (Finset.univ.erase (c v)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hle
  have hbound : (k - 1) * (T - 1) ≤ T * (k - 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right (k - 1) (Nat.sub_le T 1)
  omega

/-- Every vertex in `U_R` has fewer than `k * T` neighbors whose color is not in `R`
(`main.tex:476`). -/
theorem card_exceptional_neighbors_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (c : G.Coloring (Fin k))
    {T : ℕ} {R : Finset (Fin k)} {v : V} (hv : v ∈ heavyClass G c T R) :
    ((G.neighborFinset v).filter fun u => c u ∉ R).card ≤ k * T := by
  simp only [heavyClass, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hpart : ((G.neighborFinset v).filter fun u => c u ∉ R).card =
      ∑ i ∈ Rᶜ, ((G.neighborFinset v).filter fun u => c u = i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Rᶜ)
      (fun u hu => Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1; ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hu, _⟩, hci⟩ => ⟨hu, hci⟩,
      fun ⟨hu, hci⟩ => ⟨⟨hu, hci ▸ Finset.mem_compl.mp hi⟩, hci⟩⟩
  rw [hpart]
  calc ∑ i ∈ Rᶜ, ((G.neighborFinset v).filter fun u => c u = i).card
      ≤ ∑ _i ∈ Rᶜ, T := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hni : i ∉ heavyPalette G c T v := by rw [hv]; exact Finset.mem_compl.mp hi
        simp only [heavyPalette, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hni
        omega
    _ = Rᶜ.card * T := by simp
    _ ≤ k * T := Nat.mul_le_mul_right T (by
        have := Finset.card_le_univ Rᶜ
        simpa [Fintype.card_fin] using this)

/-! ### Lemma `lem:averaging` (`main.tex:340-350`) -/

/-- **Distribution averaging lemma (`lem:averaging`, `main.tex:340-350`)**:
Let `k ≥ 3`, `η ≤ 1 / (6 * (k - 1))`, `p : Fin k → ℝ` summing to `1` (in particular any
probability distribution on `Fin k`), `D ⊆ Fin k` nonempty with `0 < ∑_{i ∈ D} p i < 1 / 2 + η`,
and `u` a probability distribution on `D`. Then either there exist `i, j ∈ D` with
`∑_{x ∈ ({i, j} : Finset _)} u x > 1 / 2 + 1 / (6 * k)`, or there exists `i ∈ D` with
`∑_{x ∈ D.erase i} p x < 1 / 2 - η` and `∑_{x ∈ D.erase i} u x > 1 / 2 + 1 / (3 * k)`. -/
theorem lemma_averaging {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : η ≤ 1 / (6 * ((k : ℝ) - 1)))
    {p u : Fin k → ℝ} (hp_sum : ∑ i, p i = 1)
    {D : Finset (Fin k)} (hD_ne : D.Nonempty)
    (hpD_pos : 0 < ∑ i ∈ D, p i) (hpD_lt : ∑ i ∈ D, p i < 1 / 2 + η)
    (hu_nonneg : ∀ i ∈ D, 0 ≤ u i) (hu_sum : ∑ i ∈ D, u i = 1) :
    (∃ i ∈ D, ∃ j ∈ D, 1 / 2 + 1 / (6 * (k : ℝ)) < ∑ x ∈ ({i, j} : Finset (Fin k)), u x) ∨
    (∃ i ∈ D, ∑ x ∈ D.erase i, p x < 1 / 2 - η ∧
      1 / 2 + 1 / (3 * (k : ℝ)) < ∑ x ∈ D.erase i, u x) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk_ge3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℝ := 1 / (3 * (k : ℝ))
  by_cases hbig : ∃ i ∈ D, 1 / 2 - c ≤ u i
  · left
    obtain ⟨i, hiD, hui⟩ := hbig
    by_cases hcard : D.card = 1
    · refine ⟨i, hiD, i, hiD, ?_⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      have ha : i = a := Finset.mem_singleton.mp hiD
      subst ha
      simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hu_sum ⊢
      rw [hu_sum]
      have : 1 / (6 * (k : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · have hrest_ne : (D.erase i).Nonempty := by
        have h1 : 1 ≤ D.card := Finset.card_pos.mpr hD_ne
        rw [← Finset.card_pos, Finset.card_erase_of_mem hiD]
        omega
      have hrest_sum : ∑ j ∈ D.erase i, u j = 1 - u i := by
        have h := Finset.add_sum_erase D u hiD
        linarith
      obtain ⟨j, hj_er, hj_ge⟩ := Finset.exists_le_of_sum_le hrest_ne
        (show ∑ _j ∈ D.erase i, (1 - u i) / (D.erase i).card ≤ ∑ j ∈ D.erase i, u j by
          rw [Finset.sum_const, nsmul_eq_mul, hrest_sum,
            mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hrest_ne).ne')])
      have hjD : j ∈ D := Finset.mem_of_mem_erase hj_er
      have hji : j ≠ i := Finset.ne_of_mem_erase hj_er
      refine ⟨i, hiD, j, hjD, ?_⟩
      rw [Finset.sum_pair hji.symm]
      have hcard_le : ((D.erase i).card : ℝ) ≤ k := by
        have h1 : (D.erase i).card ≤ k := by
          calc (D.erase i).card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
            _ = k := Fintype.card_fin k
        exact_mod_cast h1
      have h1_sub_nonneg : 0 ≤ 1 - u i := by
        have hle : u i ≤ ∑ x ∈ D, u x := Finset.single_le_sum hu_nonneg hiD
        linarith
      have huj : (1 - u i) / k ≤ u j := by
        calc (1 - u i) / k ≤ (1 - u i) / (D.erase i).card :=
              div_le_div_of_nonneg_left h1_sub_nonneg
                (by exact_mod_cast Finset.card_pos.mpr hrest_ne) hcard_le
          _ ≤ u j := hj_ge
      have hcalc : (1 - 1 / (k : ℝ)) * (1 / 2 - c) + 1 / (k : ℝ) =
          1 / 2 + 1 / (6 * (k : ℝ)) + 1 / (3 * (k : ℝ) ^ 2) := by
        dsimp only [c]; field_simp [hk_pos.ne']; ring
      have hlin : (1 - 1 / (k : ℝ)) * (1 / 2 - c) + 1 / (k : ℝ) ≤ u i + (1 - u i) / k := by
        have h1k : 0 ≤ 1 - 1 / (k : ℝ) := by
          rw [sub_nonneg, div_le_one hk_pos]; linarith
        have hmul := mul_le_mul_of_nonneg_left hui h1k
        have heq : (1 - 1 / (k : ℝ)) * u i + 1 / (k : ℝ) = u i + (1 - u i) / k := by
          field_simp [hk_pos.ne']; ring
        linarith
      have hsq_pos : 0 < 1 / (3 * (k : ℝ) ^ 2) := by positivity
      linarith
  · right
    push Not at hbig
    -- Since ∑_{i ∈ D} p i < 1 / 2 + η < 1 = ∑_{i} p i, D cannot be univ, so |D| ≤ k - 1 < k.
    have hη_lt_half : η < 1 / 2 := by
      have : 1 / (6 * ((k : ℝ) - 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hD_ne_univ : D ≠ Finset.univ := by
      intro hU
      rw [hU, hp_sum] at hpD_lt
      linarith
    have hD_card_lt : D.card < k := by
      have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hD_ne_univ)
      simpa [Fintype.card_fin] using h
    obtain ⟨i, hiD, hi_ge⟩ := Finset.exists_le_of_sum_le hD_ne
      (show ∑ _i ∈ D, (∑ x ∈ D, p x) / D.card ≤ ∑ x ∈ D, p x by
        rw [Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hD_ne).ne')])
    refine ⟨i, hiD, ?_, ?_⟩
    · have hpi_gt : (∑ x ∈ D, p x) / k < p i := by
        have hlt : (∑ x ∈ D, p x) / k < (∑ x ∈ D, p x) / D.card :=
          div_lt_div_of_pos_left hpD_pos (by exact_mod_cast Finset.card_pos.mpr hD_ne)
            (by exact_mod_cast hD_card_lt)
        linarith
      have herase_p : ∑ x ∈ D.erase i, p x = (∑ x ∈ D, p x) - p i := by
        have h := Finset.add_sum_erase D p hiD
        linarith
      have h1k_pos : 0 < 1 - 1 / (k : ℝ) := by
        rw [sub_pos, div_lt_one hk_pos]; linarith
      have hstep1 : ∑ x ∈ D.erase i, p x < (1 / 2 + η) * (1 - 1 / (k : ℝ)) := by
        calc ∑ x ∈ D.erase i, p x = (∑ x ∈ D, p x) - p i := herase_p
          _ < (∑ x ∈ D, p x) - (∑ x ∈ D, p x) / k := by linarith
          _ = (∑ x ∈ D, p x) * (1 - 1 / (k : ℝ)) := by ring
          _ < (1 / 2 + η) * (1 - 1 / (k : ℝ)) := mul_lt_mul_of_pos_right hpD_lt h1k_pos
      have hstep2 : (1 / 2 + η) * (1 - 1 / (k : ℝ)) ≤ 1 / 2 - η := by
        have hdiff : (1 / 2 - η) - (1 / 2 + η) * (1 - 1 / (k : ℝ)) =
            (1 - η * (4 * (k : ℝ) - 2)) / (2 * (k : ℝ)) := by
          field_simp [hk_pos.ne']; ring
        have h4k : η * (4 * (k : ℝ) - 2) ≤ 1 := by
          have h1 : 4 * (k : ℝ) - 2 ≤ 6 * ((k : ℝ) - 1) := by linarith
          have h2 : 0 < 6 * ((k : ℝ) - 1) := by linarith
          calc η * (4 * (k : ℝ) - 2)
              ≤ (1 / (6 * ((k : ℝ) - 1))) * (4 * (k : ℝ) - 2) :=
                mul_le_mul_of_nonneg_right hη (by linarith)
            _ ≤ (1 / (6 * ((k : ℝ) - 1))) * (6 * ((k : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 := one_div_mul_cancel h2.ne'
        have hnum : 0 ≤ (1 - η * (4 * (k : ℝ) - 2)) / (2 * (k : ℝ)) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      linarith
    · have herase_u : ∑ x ∈ D.erase i, u x = 1 - u i := by
        have h := Finset.add_sum_erase D u hiD
        linarith
      have hui := hbig i hiD
      linarith

/-! ### Finite bitstring counting lemmas for `Cslib.Complexity.acceptCount` -/

/-- Interpret a bitstring `w` as a natural number (little-endian). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` on the empty bitlist is `0`. -/
@[simp] theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl

/-- `bitsToNat` recurrence on `b :: bs`. -/
@[simp] theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

theorem bitsToNat_lt (w : List Bool) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Bijection between `Fin b → Bool` and `Fin (2 ^ b)` via `bitsToNat`. -/
def bitsEquivFin (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) where
  toFun w := ⟨bitsToNat (List.ofFn w), by simpa using bitsToNat_lt (List.ofFn w)⟩
  invFun x i := Nat.testBit x.val i.val
  left_inv w := by
    funext i
    have haux : ∀ (n : ℕ) (f : Fin n → Bool) (j : Fin n),
        Nat.testBit (bitsToNat (List.ofFn f)) j.val = f j := by
      intro n
      induction n with
      | zero => intro f j; exact Fin.elim0 j
      | succ n ih =>
        intro f j
        rw [List.ofFn_succ, bitsToNat]
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.val_zero, Nat.testBit_zero]
          cases f 0 <;> simp
        · intro j'
          simp only [Fin.val_succ, Nat.testBit_succ]
          have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat (List.ofFn (fun k => f k.succ))) / 2 =
              bitsToNat (List.ofFn (fun k => f k.succ)) := by
            cases f 0 <;> simp
            omega
          rw [hdiv]
          exact ih (fun k => f k.succ) j'
    exact haux b w i
  right_inv x := by
    apply Fin.ext
    have haux : ∀ (n m : ℕ), m < 2 ^ n →
        bitsToNat (List.ofFn fun i : Fin n => Nat.testBit m i.val) = m := by
      intro n
      induction n with
      | zero => intro m hm; simp; omega
      | succ n ih =>
        intro m hm
        rw [List.ofFn_succ, bitsToNat]
        have hlt : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
        have htail : (fun i : Fin n => Nat.testBit m i.succ.val) =
            (fun i : Fin n => Nat.testBit (m / 2) i.val) := by
          funext i; exact Nat.testBit_succ m i.val
        rw [htail, ih (m / 2) hlt]
        simp only [Fin.val_zero, Nat.testBit_zero]
        have hmod := Nat.div_add_mod m 2
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega
    exact haux b x.val x.isLt

/-- Uniform modulo approximation: for a target subset `G ⊆ Fin m` (`0 < m`) and `b`-bit uniform
integers `r ∈ Fin (2 ^ b)`, the number of `r` with `r % m ∈ G` is at least
`G.card * (2 ^ b / m)`. -/
theorem card_mod_hit_ge {b m : ℕ} (hm : 0 < m) (G : Finset (Fin m)) :
    G.card * (2 ^ b / m) ≤
      (Finset.univ.filter fun w : Fin b → Bool =>
        (⟨bitsToNat (List.ofFn w) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ G).card := by
  have hbij : (Finset.univ.filter fun w : Fin b → Bool =>
      (⟨bitsToNat (List.ofFn w) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ G).card =
      (Finset.univ.filter fun x : Fin (2 ^ b) =>
        (⟨x.val % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ G).card := by
    refine Finset.card_bij (fun w _ => bitsEquivFin b w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitsEquivFin] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h
      exact (bitsEquivFin b).injective h
    · intro x hx
      refine ⟨(bitsEquivFin b).symm x, ?_, (bitsEquivFin b).apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have heq : bitsToNat (List.ofFn ((bitsEquivFin b).symm x)) = x.val :=
        congrArg Fin.val ((bitsEquivFin b).apply_symm_apply x)
      simpa only [heq] using hx
  rw [hbij]
  set q := 2 ^ b / m
  let f : G × Fin q → Fin (2 ^ b) := fun ⟨j, t⟩ =>
    ⟨t.val * m + j.val.val, by
      have h1 : t.val + 1 ≤ q := t.isLt
      have h2 : q * m ≤ 2 ^ b := Nat.div_mul_le_self (2 ^ b) m
      have h3 : j.val.val < m := j.val.isLt
      nlinarith⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨j₁, hj₁⟩, t₁⟩ ⟨⟨j₂, hj₂⟩, t₂⟩ h
    have hval : t₁.val * m + j₁.val = t₂.val * m + j₂.val := congrArg Fin.val h
    have hmod : j₁.val = j₂.val := by
      have h1 := congrArg (· % m) hval
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h1
      exact h1
    have hdiv : t₁.val = t₂.val := by
      have h1 : t₁.val * m = t₂.val * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm h1
    ext
    · exact hmod
    · exact hdiv
  calc G.card * q = Fintype.card (G × Fin q) := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ (Finset.univ.filter fun x : Fin (2 ^ b) =>
          (⟨x.val % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ G).card := by
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨⟨⟨j, hj⟩, t⟩, -, rfl⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        have hmod : (t.val * m + j.val) % m = j.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        simpa [Fin.ext_iff, hmod] using hj

/-- Real-valued form of `card_mod_hit_ge`: error from exact uniformity is at most
`G.card / 2 ^ b`. -/
theorem card_mod_hit_real_ge {b m : ℕ} (hm : 0 < m) (G : Finset (Fin m)) :
    ((G.card : ℝ) / m - (G.card : ℝ) / (2 : ℝ) ^ b) * (2 : ℝ) ^ b ≤
      ((Finset.univ.filter fun w : Fin b → Bool =>
        (⟨bitsToNat (List.ofFn w) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ G).card : ℝ) := by
  have h := card_mod_hit_ge (b := b) hm G
  have hq : (2 : ℝ) ^ b / m - 1 ≤ ((2 ^ b / m : ℕ) : ℝ) := by
    have hdiv := Nat.div_add_mod (2 ^ b) m
    have hmod : (2 ^ b % m : ℕ) < m := Nat.mod_lt _ hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
    have h1 : (2 : ℝ) ^ b = (m : ℝ) * (2 ^ b / m : ℕ) + (2 ^ b % m : ℕ) := by
      exact_mod_cast hdiv.symm
    have h2 : ((2 ^ b % m : ℕ) : ℝ) < m := by exact_mod_cast hmod
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg G.card)
  have hcast : ((G.card * (2 ^ b / m) : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun w : Fin b → Bool =>
        (⟨bitsToNat (List.ofFn w) % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ G).card : ℝ) := by
    exact_mod_cast h
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  calc ((G.card : ℝ) / m - (G.card : ℝ) / (2 : ℝ) ^ b) * (2 : ℝ) ^ b
      = (G.card : ℝ) * ((2 : ℝ) ^ b / m - 1) := by field_simp [h2b]
    _ ≤ (G.card : ℝ) * ((2 ^ b / m : ℕ) : ℝ) := hmul
    _ ≤ _ := by push_cast at hcast; exact hcast

/-- Two-stage conditional lower bound on `acceptCount` for concatenated bitstrings `w₁ ++ w₂`. -/
theorem acceptCount_two_stage_ge {α : Type} (V : α × List Bool → Bool) (a : α)
    (ℓ₁ ℓ₂ : ℕ) (Good₁ : Finset (Fin ℓ₁ → Bool)) (m₂ : ℕ)
    (hgood : ∀ u ∈ Good₁, m₂ ≤ acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) a ℓ₂) :
    Good₁.card * m₂ ≤ acceptCount V a (ℓ₁ + ℓ₂) := by
  rw [acceptCount_add]
  calc Good₁.card * m₂ = ∑ _u ∈ Good₁, m₂ := by simp
    _ ≤ ∑ u ∈ Good₁, acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) a ℓ₂ :=
        Finset.sum_le_sum hgood
    _ ≤ ∑ u : Fin ℓ₁ → Bool, acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) a ℓ₂ :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Independent-block disjunction failure bound: if `V` checks `m` disjoint `b`-bit blocks and
accepts whenever any single block passes a predicate `P` that rejects at most `R` blocks, then
`acceptCount (!V)` on `m * b` bits is at most `R ^ m`. -/
theorem acceptCount_repeat_blocks_fail_le {α : Type} (P : List Bool → Bool) (a : α)
    (b m : ℕ) (V : α × List Bool → Bool)
    (hV : ∀ w : List Bool, w.length = m * b →
      V (a, w) = false → ∀ i < m, P ((w.drop (i * b)).take b) = false) :
    acceptCount (fun p => !V p) a (m * b) ≤
      (Finset.univ.filter fun u : Fin b → Bool => P (List.ofFn u) = false).card ^ m := by
  induction m generalizing V with
  | zero =>
    simp only [Nat.zero_mul, pow_zero]
    exact acceptCount_le_two_pow
  | succ m ih =>
    have hsplit : (m + 1) * b = b + m * b := by ring
    rw [hsplit, acceptCount_add]
    set Bad := Finset.univ.filter fun u : Fin b → Bool => P (List.ofFn u) = false
    have hzero : ∀ u : Fin b → Bool, u ∉ Bad →
        acceptCount (fun x => !V (x.1, List.ofFn u ++ x.2)) a (m * b) = 0 := by
      intro u hu
      rw [acceptCount_eq_zero_iff]
      intro w
      simp only [Bool.not_eq_false']
      by_contra hf
      simp only [Bool.not_eq_true] at hf
      have h0 := hV (List.ofFn u ++ List.ofFn w) (by simp; omega) hf 0 (Nat.succ_pos m)
      simp only [Nat.zero_mul, List.drop_zero, List.take_left' (List.length_ofFn (f := u))] at h0
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩)
    have hstep : ∀ u ∈ Bad,
        acceptCount (fun x => !V (x.1, List.ofFn u ++ x.2)) a (m * b) ≤ Bad.card ^ m := by
      intro u _
      exact ih (fun p : α × List Bool => V (p.1, List.ofFn u ++ p.2)) fun w hw hf i hi => by
        have h := hV (List.ofFn u ++ w) (by simp [hw]; omega) hf (i + 1) (Nat.succ_lt_succ hi)
        have hdrop : (List.ofFn u ++ w).drop ((i + 1) * b) = w.drop (i * b) := by
          rw [show (i + 1) * b = b + i * b by ring, ← List.drop_drop,
            List.drop_left' (List.length_ofFn (f := u))]
        rwa [hdrop] at h
    calc ∑ u : Fin b → Bool, acceptCount (fun x => !V (x.1, List.ofFn u ++ x.2)) a (m * b)
        = ∑ u ∈ Bad, acceptCount (fun x => !V (x.1, List.ofFn u ++ x.2)) a (m * b) := by
          symm
          exact Finset.sum_subset (Finset.subset_univ Bad) fun u _ hu => hzero u hu
      _ ≤ ∑ _u ∈ Bad, Bad.card ^ m := Finset.sum_le_sum hstep
      _ = Bad.card ^ (m + 1) := by rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Standard exponential amplification bound: if `p ≤ 1` and `m * p ≥ 1`, then
`(1 - p) ^ m ≤ exp (-1)`. -/
theorem one_sub_pow_le_exp_neg_one {p : ℝ} {m : ℕ} (hp1 : p ≤ 1)
    (hm : 1 ≤ (m : ℝ) * p) : (1 - p) ^ m ≤ Real.exp (-1) := by
  calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) m
    _ = Real.exp (-((m : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)

/-- `exp (-1) < 1 / 2`. -/
theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private theorem list_foldl_eq_of_fn_eq {α β : Type*} {f g : β → α → β} (l : List α) (b : β)
    (h : ∀ st a, f st a = g st a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, h, ih]

/-- Inductive chain probability bound over `t` consecutive `b`-bit blocks: if a state transition
`next : σ → List Bool → σ` preserves a predicate `Good : σ → Prop` with at least `q` fraction
of `b`-bit blocks at each step (uniformly for all `Good s`), then starting from `s₀` with
`Good s₀`, the fraction of `t * b`-bit strings maintaining `Good` through all `t` steps is at
least `q ^ t`. -/
theorem acceptCount_chain_ge {σ : Type} (next : σ → List Bool → σ) (Good : σ → Prop)
    [DecidablePred Good] (b : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ s, Good s →
      q * (2 : ℝ) ^ b ≤
        ((Finset.univ.filter fun u : Fin b → Bool => Good (next s (List.ofFn u))).card : ℝ)) :
    ∀ (t : ℕ) (s : σ), Good s →
      q ^ t * (2 : ℝ) ^ (t * b) ≤
        ((Finset.univ.filter fun w : Fin (t * b) → Bool =>
          Good ((List.range t).foldl
            (fun st i => next st (((List.ofFn w).drop (i * b)).take b)) s)).card : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro s hs
    simp [hs]
  | succ t ih =>
    intro s hs
    let V : Unit × List Bool → Bool := fun p =>
      decide (Good ((List.range (t + 1)).foldl
        (fun st i => next st ((p.2.drop (i * b)).take b)) s))
    have hEq : (Finset.univ.filter fun w : Fin ((t + 1) * b) → Bool =>
        Good ((List.range (t + 1)).foldl
          (fun st i => next st (((List.ofFn w).drop (i * b)).take b)) s)).card =
        acceptCount V () ((t + 1) * b) := by
      simp [acceptCount, V]
    rw [hEq, show (t + 1) * b = b + t * b by ring, acceptCount_add]
    set Good₁ := Finset.univ.filter fun u : Fin b → Bool => Good (next s (List.ofFn u))
    have hinner : ∀ u ∈ Good₁,
        q ^ t * (2 : ℝ) ^ (t * b) ≤
          (acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) () (t * b) : ℝ) := by
      intro u hu
      have hgu : Good (next s (List.ofFn u)) := (Finset.mem_filter.mp hu).2
      have hfold : ∀ w : Fin (t * b) → Bool,
          (List.range (t + 1)).foldl
            (fun st i => next st (((List.ofFn u ++ List.ofFn w).drop (i * b)).take b)) s =
          (List.range t).foldl
            (fun st i => next st (((List.ofFn w).drop (i * b)).take b))
            (next s (List.ofFn u)) := by
        intro w
        rw [List.range_succ_eq_map, List.foldl_cons, Nat.zero_mul, List.drop_zero,
          List.take_left' (List.length_ofFn (f := u)), List.foldl_map]
        refine list_foldl_eq_of_fn_eq _ _ fun st i => ?_
        have hdrop : (List.ofFn u ++ List.ofFn w).drop ((i + 1) * b) =
            (List.ofFn w).drop (i * b) := by
          rw [show (i + 1) * b = b + i * b by ring, ← List.drop_drop,
            List.drop_left' (List.length_ofFn (f := u))]
        rw [hdrop]
      have hcnt : acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) () (t * b) =
          (Finset.univ.filter fun w : Fin (t * b) → Bool =>
            Good ((List.range t).foldl
              (fun st i => next st (((List.ofFn w).drop (i * b)).take b))
              (next s (List.ofFn u)))).card := by
        simp only [acceptCount, V, decide_eq_true_eq, hfold]
      rw [hcnt]
      exact ih (next s (List.ofFn u)) hgu
    calc q ^ (t + 1) * (2 : ℝ) ^ (b + t * b)
        = (q * (2 : ℝ) ^ b) * (q ^ t * (2 : ℝ) ^ (t * b)) := by rw [pow_succ', pow_add]; ring
      _ ≤ (Good₁.card : ℝ) * (q ^ t * (2 : ℝ) ^ (t * b)) :=
          mul_le_mul_of_nonneg_right (hstep s hs) (by positivity)
      _ = ∑ _u ∈ Good₁, (q ^ t * (2 : ℝ) ^ (t * b)) := by simp
      _ ≤ ∑ u ∈ Good₁, (acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) () (t * b) : ℝ) :=
          Finset.sum_le_sum hinner
      _ ≤ ∑ u : Fin b → Bool,
            (acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) () (t * b) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = ((∑ u : Fin b → Bool,
            acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) () (t * b) : ℕ) : ℝ) := by
          push_cast; rfl

end Papers.arxiv_2607_27159
