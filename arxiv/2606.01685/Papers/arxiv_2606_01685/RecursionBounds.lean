module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lior Pachter, "Optimal pebbling of the hypercube", arXiv:2606.01685 (v2),
https://arxiv.org/abs/2606.01685v2. Original paper copyright (c) 2026 Lior Pachter, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Single-Stack Stirling Bounds and Recursive Parameter Estimates

This module establishes the analytic and combinatorial estimates underlying both the single-stack
covering lower bound and the recursive product construction for optimal pebbling of the
$n$-dimensional hypercube $Q_n$:

1. **Single-stack covering minimum and Stirling lower bound**:
   We define `SimpleGraph.singleStackCoveringBound` as the minimum over $0 \le r \le n$ of the
   covering-code ratio $2^r \cdot 2^n / \sum_{i=0}^r \binom{n}{i}$, show that it coincides with
   the global infimum over all $r \in \mathbb{N}$, and prove via Stirling's factorial bounds and
   Kullback-Leibler divergence nonnegativity at $m = \lfloor (n + 1) / 3 \rfloor$ that
   $\frac{1}{4}\sqrt{n}(4/3)^n \le \text{singleStackCoveringBound}(n)$ for all $n \in \mathbb{N}$.
   Consequently $\sqrt{n}(4/3)^n = O(\text{singleStackCoveringBound}(n))$ as $n \to \infty$.

2. **Certified recursion parameters, threshold bounds, and telescoping loss**:
   We define the explicit certified cutoff $N_0 = (128 \cdot 217^2)^2 = 36\,329\,454\,321\,664$,
   the coarse factor dimension $m(n) = \lceil 80\sqrt{n \log n} \rceil$, the fiber dimension
   $a(n) = n - m(n)$, the terminal base-ratio sum $R_{\mathrm{base}}$, and the certified bound
   constant $C_{\mathrm{Lean}} = \exp(4 / N_0^2) R_{\mathrm{base}}$. For all $n \ge N_0$, we verify
   the dimension-splitting, pile-size, error-parameter, and high-demand threshold inequalities
   required by the probabilistic fiber step, and prove by strong induction that the recurrence
   $R_n \le (1 + 2 n^{-2}) R_{m(n)}$ telescopes uniformly to $R_n \le C_{\mathrm{Lean}}$.

## Main declarations

- `SimpleGraph.singleStackCoveringBound`, `SimpleGraph.singleStackCoveringBound_le`,
  `SimpleGraph.singleStackCoveringBound_eq_sInf_range`: single-stack covering minimum over
  $0 \le r \le n$ and equality with the global infimum over $r \in \mathbb{N}$.
- `SimpleGraph.quarter_mul_sqrt_mul_four_thirds_pow_le_singleStackCoveringBound`,
  `SimpleGraph.sqrt_mul_four_thirds_pow_isBigO_singleStackCoveringBound`: explicit and asymptotic
  $\Omega(\sqrt{n}(4/3)^n)$ Stirling lower bounds.
- `SimpleGraph.pebblingCertifiedCutoff`, `SimpleGraph.pebblingRecursionFactor`,
  `SimpleGraph.pebblingCoarseDim`, `SimpleGraph.pebblingFiberDim`,
  `SimpleGraph.pebblingBaseRatioSum`, `SimpleGraph.pebblingCertifiedConst`: explicit recursion
  parameters $N_0$, $K = 80$, $m(n)$, $a(n)$, $R_{\mathrm{base}}$, and $C_{\mathrm{Lean}}$.
- `SimpleGraph.pebblingCoarseDim_le_div_four`, `SimpleGraph.ten_pow_eight_le_pebblingFiberDim`,
  `SimpleGraph.pebblingFiberDim_inv_cube_le`, `SimpleGraph.inv_sq_le_half_of_cutoff`,
  `SimpleGraph.div_five_le_pebblingFiberDim_div_three`,
  `SimpleGraph.demand_threshold_le_two_pow_coarseDim_div_five`: threshold inequalities above $N_0$.
- `SimpleGraph.ratio_le_pebblingCertifiedConst_of_recurrence`: uniform telescoping bound
  $R_n \le C_{\mathrm{Lean}}$.

## Source correspondence

- `\label{prop:covering}`: `SimpleGraph.singleStackCoveringBound`,
  `SimpleGraph.singleStackCoveringBound_le`,
  `SimpleGraph.singleStackCoveringBound_eq_sInf_range`,
  `SimpleGraph.quarter_mul_sqrt_mul_four_thirds_pow_le_singleStackCoveringBound`,
  `SimpleGraph.sqrt_mul_four_thirds_pow_isBigO_singleStackCoveringBound`.
- `\label{def:parameters}`: `SimpleGraph.pebblingRecursionFactor`,
  `SimpleGraph.pebblingCoarseDim`, `SimpleGraph.pebblingFiberDim`,
  `SimpleGraph.pebblingCoarseDim_le_div_four`, `SimpleGraph.pebblingCoarseDim_lt`,
  `SimpleGraph.pebblingFiberDim_add_coarseDim`, `SimpleGraph.ten_pow_eight_le_pebblingFiberDim`,
  `SimpleGraph.pebblingFiberDim_inv_cube_le`, `SimpleGraph.inv_sq_le_half_of_cutoff`,
  `SimpleGraph.div_five_le_pebblingFiberDim_div_three`,
  `SimpleGraph.demand_threshold_le_two_pow_coarseDim_div_five`.
- `\label{lem:loss}`: `SimpleGraph.pebblingBaseRatioSum`,
  `SimpleGraph.two_pow_div_five_mul_three_halves_pow_le_pebblingBaseRatioSum`,
  `SimpleGraph.ratio_le_pebblingCertifiedConst_of_recurrence`.
- `\label{const:clean}`: `SimpleGraph.pebblingCertifiedCutoff`,
  `SimpleGraph.pebblingCertifiedCutoff_eq`, `SimpleGraph.pebblingCertifiedConst`,
  `SimpleGraph.pebblingCertifiedConst_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Section 1: Single-stack covering minimum and Stirling lower bound -/

/-- Minimum single-stack covering ratio
$\min_{0 \le r \le n} 2^r \cdot 2^n / \sum_{i=0}^r \binom{n}{i}$ for the $n$-dimensional
hypercube. -/
noncomputable def singleStackCoveringBound (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun r ↦
    (2 : ℝ) ^ r * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ))

/-- Explicit formula for `singleStackCoveringBound`. -/
theorem singleStackCoveringBound_def (n : ℕ) :
    singleStackCoveringBound n =
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one fun r ↦
        (2 : ℝ) ^ r * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) :=
  rfl

private lemma one_le_hammingBallSum (n r : ℕ) :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) := by
  have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ r)
  simpa using Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (n.choose i)) h0

private lemma hammingBallSum_pos (n r : ℕ) :
    (0 : ℝ) < ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) :=
  lt_of_lt_of_le zero_lt_one (one_le_hammingBallSum n r)

private lemma singleStackRatio_pos (n r : ℕ) :
    0 < (2 : ℝ) ^ r * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) :=
  div_pos (by positivity) (hammingBallSum_pos n r)

/-- At dimension $0$, the single-stack covering ratio equals $1$. -/
@[simp]
theorem singleStackCoveringBound_zero : singleStackCoveringBound 0 = 1 := by
  simp [singleStackCoveringBound]

/-- For every dimension $n$, `singleStackCoveringBound n` is strictly positive. -/
theorem singleStackCoveringBound_pos (n : ℕ) : 0 < singleStackCoveringBound n := by
  rw [singleStackCoveringBound, Finset.lt_inf'_iff]
  exact fun r _ ↦ singleStackRatio_pos n r

/-- For every dimension $n$, `singleStackCoveringBound n` is nonnegative. -/
theorem singleStackCoveringBound_nonneg (n : ℕ) : 0 ≤ singleStackCoveringBound n :=
  (singleStackCoveringBound_pos n).le

/-- The finite minimum `singleStackCoveringBound n` over $0 \le r \le n$ bounds the covering ratio
$2^r \cdot 2^n / \sum_{i=0}^r \binom{n}{i}$ from below for every $r \in \mathbb{N}$. -/
theorem singleStackCoveringBound_le (n r : ℕ) :
    singleStackCoveringBound n ≤
      (2 : ℝ) ^ r * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) := by
  rcases le_or_gt r n with hr | hr
  · exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  · have hinf : singleStackCoveringBound n ≤
        (2 : ℝ) ^ n * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) :=
      Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hsum : (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni ↦ ?_
      rw [Finset.mem_range] at hi hni
      simp [Nat.choose_eq_zero_of_lt (by omega : n < i)]
    refine hinf.trans ?_
    rw [hsum]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr.le) (by positivity))
      (hammingBallSum_pos n n).le

/-- `singleStackCoveringBound n` coincides with the infimum of the single-stack covering ratio over
all radii $r \in \mathbb{N}$. -/
theorem singleStackCoveringBound_eq_sInf_range (n : ℕ) :
    singleStackCoveringBound n =
      sInf (Set.range fun r : ℕ ↦
        (2 : ℝ) ^ r * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ))) := by
  let g : ℕ → ℝ := fun r ↦
    (2 : ℝ) ^ r * (2 : ℝ) ^ n / (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ))
  refine le_antisymm (le_csInf (Set.range_nonempty g) ?_) ?_
  · rintro _ ⟨r, rfl⟩
    exact singleStackCoveringBound_le n r
  · obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one g
    have hbdd : BddBelow (Set.range g) :=
      ⟨0, by rintro _ ⟨r, rfl⟩; exact (singleStackRatio_pos n r).le⟩
    exact (csInf_le hbdd ⟨r₀, rfl⟩).trans_eq hr₀.symm

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
  linarith

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  exact (mul_le_mul exp_half_le_two exp_half_le_two (Real.exp_pos _).le (by norm_num)).trans_eq
    (by norm_num)

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hanti : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    simpa [Function.comp_def, Nat.sub_add_cancel hn] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hanti
  refine hanti.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num) n]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2]

private lemma sqrt_mul_choose_mul_pow_le_stirling {n m : ℕ} (hm0 : 1 ≤ m) (hmn : m < n) :
    Real.sqrt n * ((n.choose m : ℝ) * (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m))) ≤
      Real.exp 1 / (2 * Real.pi * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) := by
  have hn1 : 1 ≤ n := hm0.trans hmn.le
  have hn0 : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnmm : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmn)
  have h1m : 1 - (m : ℝ) / n = ((n - m : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hmn.le]; field_simp [hn0.ne']
  have hch_eq :
      (n.choose m : ℝ) = (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hmn.le)
    push_cast at h; rw [eq_div_iff (by positivity)]; linarith
  have hbound : (n.choose m : ℝ) ≤
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
      ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
        (Real.sqrt (2 * Real.pi * (n - m : ℕ)) * (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) := by
    rw [hch_eq]
    exact div_le_div₀ (by positivity) (factorial_le_stirling_upper hn1) (by positivity)
      (mul_le_mul (Stirling.le_factorial_stirling m) (Stirling.le_factorial_stirling (n - m))
        (by positivity) (by positivity))
  have hexp_pow : (Real.exp 1) ^ n = (Real.exp 1) ^ m * (Real.exp 1) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  have hsqrt_prod :
      Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (n - m : ℕ)) =
        (2 * Real.pi) * (Real.sqrt n * Real.sqrt n *
          Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) := by
    have hprod_eq : (2 * Real.pi * m) * (2 * Real.pi * (n - m : ℕ)) =
        (2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 * (((m : ℝ) / n) * (((n - m : ℕ) : ℝ) / n))) := by
      field_simp [hn0.ne']
    rw [← Real.sqrt_mul (by positivity), h1m, hprod_eq,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq hn0.le]
    exact congrArg
      (fun x ↦ 2 * Real.pi * (x * Real.sqrt (((m : ℝ) / n) * (((n - m : ℕ) : ℝ) / n))))
      (Real.mul_self_sqrt hn0.le).symm
  have hw_nonneg : 0 ≤ ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by rw [h1m]; positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbound hw_nonneg) (Real.sqrt_nonneg n)).trans_eq ?_
  rw [h1m, div_pow, div_pow, div_pow, div_pow, div_pow, hexp_pow, hn_pow]
  have hsqrt_rearr :
      Real.sqrt (2 * Real.pi * m) * ((m : ℝ) ^ m / Real.exp 1 ^ m) *
        (Real.sqrt (2 * Real.pi * (n - m : ℕ)) *
          (((n - m : ℕ) : ℝ) ^ (n - m) / Real.exp 1 ^ (n - m))) =
      (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (n - m : ℕ))) *
        (((m : ℝ) ^ m / Real.exp 1 ^ m) *
          (((n - m : ℕ) : ℝ) ^ (n - m) / Real.exp 1 ^ (n - m))) := by ring
  rw [hsqrt_rearr, hsqrt_prod, h1m]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_m : Real.exp 1 ^ m ≠ 0 := by positivity
  have hexp_nm : Real.exp 1 ^ (n - m) ≠ 0 := by positivity
  have hsqrtn : Real.sqrt n ≠ 0 := by positivity
  have hsqrtp : Real.sqrt ((m : ℝ) / n * (((n - m : ℕ) : ℝ) / n)) ≠ 0 := by positivity
  have hm_pow : (m : ℝ) ^ m ≠ 0 := by positivity
  have hnm_pow : ((n - m : ℕ) : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hn_pow_m : (n : ℝ) ^ m ≠ 0 := by positivity
  have hn_pow_nm : (n : ℝ) ^ (n - m) ≠ 0 := by positivity
  field_simp [hpi, hexp_m, hexp_nm, hsqrtn, hsqrtp, hm_pow, hnm_pow, hn_pow_m, hn_pow_nm]

private lemma third_pow_mul_two_thirds_pow_le_empirical {n m : ℕ} (hm0 : 1 ≤ m) (hmn : m < n) :
    (1 / 3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (n - m) ≤
      ((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hm0.trans hmn.le)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hmn)
  set q : ℝ := (m : ℝ) / n
  have hq_pos : 0 < q := by positivity
  have h1q_eq : 1 - q = ((n - m : ℕ) : ℝ) / n := by
    dsimp [q]; rw [Nat.cast_sub hmn.le]; field_simp [hn0.ne']
  have h1q_pos : 0 < 1 - q := by rw [h1q_eq]; positivity
  have hu1 : (1 / 3 : ℝ) / q ≤ Real.exp ((1 / 3 : ℝ) / q - 1) := by
    simpa using Real.add_one_le_exp ((1 / 3 : ℝ) / q - 1)
  have hu2 : (2 / 3 : ℝ) / (1 - q) ≤ Real.exp ((2 / 3 : ℝ) / (1 - q) - 1) := by
    simpa using Real.add_one_le_exp ((2 / 3 : ℝ) / (1 - q) - 1)
  have hp1 : ((1 / 3 : ℝ) / q) ^ m ≤ Real.exp ((m : ℝ) * ((1 / 3 : ℝ) / q - 1)) :=
    (pow_le_pow_left₀ (by positivity) hu1 m).trans_eq (Real.exp_nat_mul _ m).symm
  have hp2 : ((2 / 3 : ℝ) / (1 - q)) ^ (n - m) ≤
      Real.exp (((n - m : ℕ) : ℝ) * ((2 / 3 : ℝ) / (1 - q) - 1)) :=
    (pow_le_pow_left₀ (by positivity) hu2 (n - m)).trans_eq (Real.exp_nat_mul _ (n - m)).symm
  have hexp_zero :
      (m : ℝ) * ((1 / 3 : ℝ) / q - 1) + ((n - m : ℕ) : ℝ) * ((2 / 3 : ℝ) / (1 - q) - 1) = 0 := by
    rw [h1q_eq]; dsimp [q]
    have hsub : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
    field_simp [hn0.ne', hm_pos.ne', hnm_pos.ne']
    linarith
  have hprod : ((1 / 3 : ℝ) / q) ^ m * ((2 / 3 : ℝ) / (1 - q)) ^ (n - m) ≤ 1 := by
    calc
      ((1 / 3 : ℝ) / q) ^ m * ((2 / 3 : ℝ) / (1 - q)) ^ (n - m) ≤
          Real.exp ((m : ℝ) * ((1 / 3 : ℝ) / q - 1)) *
            Real.exp (((n - m : ℕ) : ℝ) * ((2 / 3 : ℝ) / (1 - q) - 1)) :=
        mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = Real.exp ((m : ℝ) * ((1 / 3 : ℝ) / q - 1) +
            ((n - m : ℕ) : ℝ) * ((2 / 3 : ℝ) / (1 - q) - 1)) := (Real.exp_add _ _).symm
      _ = 1 := by rw [hexp_zero, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hprod (show 0 ≤ q ^ m * (1 - q) ^ (n - m) by positivity)
  refine (le_of_eq ?_).trans (hmul.trans_eq (by ring))
  rw [div_pow (1 / 3 : ℝ) q m, div_pow (2 / 3 : ℝ) (1 - q) (n - m), div_mul_div_comm,
    div_mul_cancel₀ _ (by positivity)]

private noncomputable def binomThirdTerm (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) * (1 / 3 : ℝ) ^ i * (2 / 3 : ℝ) ^ (n - i)

private lemma binomThirdTerm_nonneg (n i : ℕ) : 0 ≤ binomThirdTerm n i := by
  unfold binomThirdTerm; positivity

private lemma binomThirdTerm_step {n j : ℕ} (hj : j + 1 ≤ n) :
    2 * ((j : ℝ) + 1) * binomThirdTerm n (j + 1) = ((n : ℝ) - j) * binomThirdTerm n j := by
  have hchoose_nat : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hj
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hj)
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    rw [Nat.factorial_succ j] at h1
    rw [hsub, Nat.factorial_succ (n - (j + 1))] at h2
    refine Nat.eq_of_mul_eq_mul_right
      (show 0 < j.factorial * (n - (j + 1)).factorial by positivity) ?_
    calc
      (n.choose (j + 1) * (j + 1)) * (j.factorial * (n - (j + 1)).factorial) =
          n.choose (j + 1) * ((j + 1) * j.factorial) * (n - (j + 1)).factorial := by ring
      _ = n.factorial := h1
      _ = n.choose j * j.factorial * ((n - (j + 1) + 1) * (n - (j + 1)).factorial) := h2.symm
      _ = (n.choose j * (n - j)) * (j.factorial * (n - (j + 1)).factorial) := by rw [← hsub]; ring
  have hchoose : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (n.choose j : ℝ) * ((n : ℝ) - j) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hchoose_nat
    push_cast at hcast
    rwa [Nat.cast_sub (Nat.le_of_succ_le hj)] at hcast
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  unfold binomThirdTerm
  rw [hsub, pow_succ, pow_succ]
  linear_combination (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ j * (2 / 3 : ℝ) ^ (n - (j + 1)) * hchoose

private lemma binomThirdTerm_le_mode {n i : ℕ} (hi : i ≤ n) :
    binomThirdTerm n i ≤ binomThirdTerm n ((n + 1) / 3) := by
  set m := (n + 1) / 3
  rcases le_or_gt i m with him | hmi
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le him
    rw [hd]
    have hbound : i + d ≤ m := by omega
    have hbd_n : i + d ≤ n := by omega
    clear hd him hi
    induction d generalizing i with
    | zero => simp
    | succ d ih =>
      have hstep := binomThirdTerm_step (show i + 1 ≤ n by omega)
      have hcoef : 2 * ((i : ℝ) + 1) ≤ (n : ℝ) - i := by
        have hreal : (3 : ℝ) * i + 2 ≤ n := by exact_mod_cast (show 3 * i + 2 ≤ n by omega)
        linarith
      have hle : binomThirdTerm n i ≤ binomThirdTerm n (i + 1) := by
        refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * ((i : ℝ) + 1) by positivity)
        exact (mul_le_mul_of_nonneg_right hcoef (binomThirdTerm_nonneg n i)).trans_eq hstep.symm
      have hmv : i + (d + 1) = (i + 1) + d := by omega
      rw [hmv]
      exact hle.trans (ih (by omega) (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmi.le
    clear hmi
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := binomThirdTerm_step (show m + d + 1 ≤ n by omega)
      have hcoef : (n : ℝ) - (m + d : ℕ) ≤ 2 * (((m + d : ℕ) : ℝ) + 1) := by
        have hreal : (n : ℝ) ≤ 3 * ((m + d : ℕ) : ℝ) + 2 := by
          exact_mod_cast (show n ≤ 3 * (m + d) + 2 by omega)
        linarith
      have hle : binomThirdTerm n (m + d + 1) ≤ binomThirdTerm n (m + d) := by
        refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * (((m + d : ℕ) : ℝ) + 1) by positivity)
        exact hstep.trans_le (mul_le_mul_of_nonneg_right hcoef (binomThirdTerm_nonneg n (m + d)))
      exact hle.trans (ih (by omega))

private lemma sqrt_mul_binomThirdTerm_le_two {n i : ℕ} (hi : i ≤ n) :
    Real.sqrt n * binomThirdTerm n i ≤ 2 := by
  rcases le_or_gt n 4 with hn4 | hn4
  · have hp_le_one : binomThirdTerm n i ≤ 1 := by
      have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hpow := add_pow (1 / 3 : ℝ) (2 / 3 : ℝ) n
      norm_num at hpow
      have hsum : ∑ j ∈ Finset.range (n + 1), binomThirdTerm n j = 1 := by
        simpa [binomThirdTerm, mul_comm, mul_left_comm, mul_assoc] using hpow.symm
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ ↦ binomThirdTerm_nonneg n j) hmem
    have hsqrt_le : Real.sqrt n ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [show (n : ℝ) ≤ 4 by exact_mod_cast hn4]⟩
    linarith [mul_le_mul hsqrt_le hp_le_one (binomThirdTerm_nonneg n i) (by norm_num)]
  · set m := (n + 1) / 3
    have hm1 : 1 ≤ m := by omega
    have hmn : m < n := by omega
    have hn0 : (0 : ℝ) < n := by positivity
    have hm_lower : (1 / 4 : ℝ) ≤ (m : ℝ) / n := by
      rw [div_le_div_iff₀ (by norm_num) hn0]
      linarith [show (n : ℝ) ≤ 4 * (m : ℝ) by exact_mod_cast (show n ≤ 4 * m by omega)]
    have hm_upper : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) / n := by
      have hdiv : (m : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn0 (by norm_num)]
        linarith [show 2 * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 * m ≤ n by omega)]
      linarith
    have hprod_ge : (1 / 8 : ℝ) ≤ ((m : ℝ) / n) * (1 - (m : ℝ) / n) :=
      (by norm_num : (1 / 8 : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ)).trans_le
        (mul_le_mul hm_lower hm_upper (by norm_num) (by linarith))
    have hmode_le :
        Real.sqrt n * binomThirdTerm n m ≤
          Real.exp 1 / (2 * Real.pi * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) := by
      refine (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg n)).trans
        (sqrt_mul_choose_mul_pow_le_stirling hm1 hmn)
      unfold binomThirdTerm
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (third_pow_mul_two_thirds_pow_le_empirical hm1 hmn) (Nat.cast_nonneg _)
    have hconst_le :
        Real.exp 1 / (2 * Real.pi * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) ≤ 2 := by
      have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 :=
        (by norm_num : (9 : ℝ) = 3 ^ 2).trans_le
          (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2)
      have hexp_sq : Real.exp 1 ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four 2).trans_eq (by norm_num)
      have hsqrt_pos : 0 < Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n)) :=
        Real.sqrt_pos.mpr (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have hsq : Real.exp 1 ^ 2 ≤
          (2 * (2 * Real.pi * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n)))) ^ 2 := by
        have hsq_rhs :
            (2 * (2 * Real.pi * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n)))) ^ 2 =
              16 * Real.pi ^ 2 * (((m : ℝ) / n) * (1 - (m : ℝ) / n)) := by
          calc
            (2 * (2 * Real.pi * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n)))) ^ 2 =
                16 * Real.pi ^ 2 * (Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) ^ 2 := by ring
            _ = 16 * Real.pi ^ 2 * (((m : ℝ) / n) * (1 - (m : ℝ) / n)) := by
              rw [Real.sq_sqrt (by linarith)]
        rw [hsq_rhs]
        have h18 : (18 : ℝ) ≤ 16 * Real.pi ^ 2 * (((m : ℝ) / n) * (1 - (m : ℝ) / n)) := by
          have h144 : (144 : ℝ) ≤ 16 * Real.pi ^ 2 := by linarith
          exact (by norm_num : (18 : ℝ) = 144 * (1 / 8 : ℝ)).trans_le
            (mul_le_mul h144 hprod_ge (by norm_num) (by positivity))
        linarith
      exact (sq_le_sq₀ (Real.exp_pos 1).le (by positivity)).mp hsq
    exact (mul_le_mul_of_nonneg_left (binomThirdTerm_le_mode hi) (Real.sqrt_nonneg n)).trans
      (hmode_le.trans hconst_le)

/-- Explicit non-asymptotic Stirling lower bound for the single-stack covering minimum:
for every $n \in \mathbb{N}$,
$\frac{1}{4}\sqrt{n}\left(\frac{4}{3}\right)^n \le \text{singleStackCoveringBound}(n)$. -/
theorem quarter_mul_sqrt_mul_four_thirds_pow_le_singleStackCoveringBound (n : ℕ) :
    (1 / 4 : ℝ) * Real.sqrt n * ((4 : ℝ) / 3) ^ n ≤ singleStackCoveringBound n := by
  rw [singleStackCoveringBound, Finset.le_inf'_iff]
  intro r hr_mem
  have hr : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  have hsum_ident :
      Real.sqrt n *
          ((∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) * (1 / 2 : ℝ) ^ r * (2 / 3 : ℝ) ^ n) =
        ∑ i ∈ Finset.range (r + 1),
          (1 / 2 : ℝ) ^ (r - i) * (Real.sqrt n * binomThirdTerm n i) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
    have hi_le_r : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hi_le_n : i ≤ n := hi_le_r.trans hr
    have hr_split : (1 / 2 : ℝ) ^ r = (1 / 2 : ℝ) ^ (r - i) * (1 / 2 : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le_r]
    have hn_split : (2 / 3 : ℝ) ^ n = (2 / 3 : ℝ) ^ i * (2 / 3 : ℝ) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le_n]
    have hthird : (1 / 2 : ℝ) ^ i * (2 / 3 : ℝ) ^ i = (1 / 3 : ℝ) ^ i := by
      rw [← mul_pow]; norm_num
    unfold binomThirdTerm
    rw [hr_split, hn_split]
    calc
      Real.sqrt n * ((n.choose i : ℝ) * ((1 / 2 : ℝ) ^ (r - i) * (1 / 2 : ℝ) ^ i) *
          ((2 / 3 : ℝ) ^ i * (2 / 3 : ℝ) ^ (n - i))) =
        (1 / 2 : ℝ) ^ (r - i) * (Real.sqrt n * ((n.choose i : ℝ) *
          ((1 / 2 : ℝ) ^ i * (2 / 3 : ℝ) ^ i) * (2 / 3 : ℝ) ^ (n - i))) := by ring
      _ = (1 / 2 : ℝ) ^ (r - i) *
          (Real.sqrt n * ((n.choose i : ℝ) * (1 / 3 : ℝ) ^ i * (2 / 3 : ℝ) ^ (n - i))) := by
        rw [hthird]
  have hgeom : ∑ i ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (r - i) ≤ 2 := by
    have hrefl : (∑ i ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (r - i)) =
        ∑ j ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ j := by
      simpa using (Finset.sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (r + 1))
    rw [hrefl, geom_sum_eq (by norm_num)]
    have hsimp : ((1 / 2 : ℝ) ^ (r + 1) - 1) / ((1 / 2 : ℝ) - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (r + 1) := by ring
    rw [hsimp]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) by positivity]
  have hsum_bound :
      Real.sqrt n *
        ((∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) * (1 / 2 : ℝ) ^ r * (2 / 3 : ℝ) ^ n) ≤
          4 := by
    rw [hsum_ident]
    calc
      ∑ i ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (r - i) * (Real.sqrt n * binomThirdTerm n i) ≤
          ∑ i ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (r - i) * 2 := by
        refine Finset.sum_le_sum fun i hi_mem ↦ ?_
        have hi_le_n : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)).trans hr
        exact mul_le_mul_of_nonneg_left (sqrt_mul_binomThirdTerm_le_two hi_le_n) (by positivity)
      _ = (∑ i ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (r - i)) * 2 := (Finset.sum_mul _ _ 2).symm
      _ ≤ 4 := by linarith
  rw [le_div_iff₀ (hammingBallSum_pos n r)]
  have hscale := mul_le_mul_of_nonneg_left hsum_bound
    (show (0 : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ r * (2 : ℝ) ^ n by positivity)
  have hpow_cancel_r : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
  have hpow_four_thirds : (2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = ((4 : ℝ) / 3) ^ n := by
    rw [← mul_pow]; norm_num
  refine (le_of_eq ?_).trans (hscale.trans_eq (by ring))
  calc
    (1 / 4 : ℝ) * Real.sqrt n * ((4 : ℝ) / 3) ^ n * ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) =
        (1 / 4 : ℝ) * ((2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r) * ((2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n) *
          Real.sqrt n * ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) := by
        rw [hpow_cancel_r, hpow_four_thirds]; ring
    _ = (1 / 4 : ℝ) * (2 : ℝ) ^ r * (2 : ℝ) ^ n *
          (Real.sqrt n * ((∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) *
            (1 / 2 : ℝ) ^ r * (2 / 3 : ℝ) ^ n)) := by ring

/-- Asymptotic single-stack covering lower bound:
$\sqrt{n}(4/3)^n = O(\text{singleStackCoveringBound}(n))$ as $n \to \infty$, i.e., the single-stack
covering minimum grows as $\Omega(\sqrt{n}(4/3)^n)$. -/
theorem sqrt_mul_four_thirds_pow_isBigO_singleStackCoveringBound :
    (fun n : ℕ ↦ Real.sqrt n * ((4 : ℝ) / 3) ^ n) =O[Filter.atTop] singleStackCoveringBound := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (singleStackCoveringBound_nonneg n)]
  linarith [quarter_mul_sqrt_mul_four_thirds_pow_le_singleStackCoveringBound n]

/-! ### Section 2: Certified recursion parameters, threshold bounds, and telescoping loss -/

/-- Certified dimension cutoff $N_0 = (128 \cdot 217^2)^2$ above which the recursive product step
applies. -/
def pebblingCertifiedCutoff : ℕ := (128 * 217 ^ 2) ^ 2

/-- Definitional formula for `pebblingCertifiedCutoff`. -/
theorem pebblingCertifiedCutoff_def : pebblingCertifiedCutoff = (128 * 217 ^ 2) ^ 2 := rfl

/-- Explicit decimal value $N_0 = 36\,329\,454\,321\,664$ of `pebblingCertifiedCutoff`. -/
theorem pebblingCertifiedCutoff_eq : pebblingCertifiedCutoff = 36329454321664 := by decide

/-- The certified dimension cutoff $N_0$ is strictly positive. -/
theorem pebblingCertifiedCutoff_pos : 0 < pebblingCertifiedCutoff := by
  rw [pebblingCertifiedCutoff_eq]; norm_num

/-- Multiplier $K = 80$ governing the coarse hypercube dimension
$m(n) = \lceil K\sqrt{n\log n} \rceil$. -/
def pebblingRecursionFactor : ℝ := 80

/-- Definitional value $K = 80$ of `pebblingRecursionFactor`. -/
theorem pebblingRecursionFactor_def : pebblingRecursionFactor = 80 := rfl

/-- Coarse factor dimension $m(n) = \lceil 80 \sqrt{n \log n} \rceil$ in the Cartesian
decomposition $Q_n = Q_{a(n)} \mathbin{\square} Q_{m(n)}$. -/
noncomputable def pebblingCoarseDim (n : ℕ) : ℕ :=
  ⌈pebblingRecursionFactor * Real.sqrt ((n : ℝ) * Real.log n)⌉₊

/-- Definitional formula for `pebblingCoarseDim`. -/
theorem pebblingCoarseDim_def (n : ℕ) :
    pebblingCoarseDim n = ⌈pebblingRecursionFactor * Real.sqrt ((n : ℝ) * Real.log n)⌉₊ := rfl

/-- Fiber factor dimension $a(n) = n - m(n)$ in the Cartesian decomposition
$Q_n = Q_{a(n)} \mathbin{\square} Q_{m(n)}$. -/
noncomputable def pebblingFiberDim (n : ℕ) : ℕ := n - pebblingCoarseDim n

/-- Definitional formula for `pebblingFiberDim`. -/
theorem pebblingFiberDim_def (n : ℕ) : pebblingFiberDim n = n - pebblingCoarseDim n := rfl

/-- Sum $R_{\mathrm{base}} = \sum_{j=0}^{N_0 - 1} 2^{\lfloor j/5 \rfloor} (3/2)^j$ bounding the
normalized pebbling ratios of all base dimensions below `pebblingCertifiedCutoff`. -/
noncomputable def pebblingBaseRatioSum : ℝ :=
  ∑ j ∈ Finset.range pebblingCertifiedCutoff, (2 : ℝ) ^ (j / 5) * ((3 : ℝ) / 2) ^ j

/-- Definitional formula for `pebblingBaseRatioSum`. -/
theorem pebblingBaseRatioSum_def :
    pebblingBaseRatioSum =
      ∑ j ∈ Finset.range pebblingCertifiedCutoff, (2 : ℝ) ^ (j / 5) * ((3 : ℝ) / 2) ^ j := rfl

/-- The base normalized-ratio sum $R_{\mathrm{base}}$ is strictly positive. -/
theorem pebblingBaseRatioSum_pos : 0 < pebblingBaseRatioSum := by
  rw [pebblingBaseRatioSum]
  exact Finset.sum_pos (fun j _ ↦ by positivity)
    (Finset.nonempty_range_iff.mpr pebblingCertifiedCutoff_pos.ne')

/-- Every base ratio $2^{\lfloor b/5 \rfloor} (3/2)^b$ with $b < N_0$ is bounded above by
`pebblingBaseRatioSum`. -/
theorem two_pow_div_five_mul_three_halves_pow_le_pebblingBaseRatioSum
    {b : ℕ} (hb : b < pebblingCertifiedCutoff) :
    (2 : ℝ) ^ (b / 5) * ((3 : ℝ) / 2) ^ b ≤ pebblingBaseRatioSum := by
  rw [pebblingBaseRatioSum]
  exact Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ (j / 5) * ((3 : ℝ) / 2) ^ j)
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr hb)

/-- Explicit certified constant $C_{\mathrm{Lean}} = \exp(4 / N_0^2) R_{\mathrm{base}}$ bounding
the normalized optimal pebbling ratio $o(Q_n) / (4/3)^n$ for all $n \in \mathbb{N}$. -/
noncomputable def pebblingCertifiedConst : ℝ :=
  Real.exp (4 / (pebblingCertifiedCutoff : ℝ) ^ 2) * pebblingBaseRatioSum

/-- Definitional formula for `pebblingCertifiedConst`. -/
theorem pebblingCertifiedConst_def :
    pebblingCertifiedConst =
      Real.exp (4 / (pebblingCertifiedCutoff : ℝ) ^ 2) * pebblingBaseRatioSum := rfl

/-- The certified constant $C_{\mathrm{Lean}}$ is strictly positive. -/
theorem pebblingCertifiedConst_pos : 0 < pebblingCertifiedConst :=
  mul_pos (Real.exp_pos _) pebblingBaseRatioSum_pos

/-- Above `pebblingCertifiedCutoff`, the coarse dimension satisfies
$m(n) \le \lfloor n / 4 \rfloor$. -/
theorem pebblingCoarseDim_le_div_four {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    pebblingCoarseDim n ≤ n / 4 := by
  rw [pebblingCertifiedCutoff_eq] at hn
  rw [pebblingCoarseDim, pebblingRecursionFactor, Nat.ceil_le]
  set s : ℝ := Real.sqrt (Real.sqrt n)
  have hs_sq : s ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
  have hs_pow4 : s ^ 4 = (n : ℝ) := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt n) ^ 2 := by rw [hs_sq]
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hs_ge : (800 : ℝ) ≤ s := by
    have hn_ge : ((800 ^ 2 : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have hreal : ((800 : ℝ) ^ 4) ≤ (n : ℝ) := by exact_mod_cast (show 800 ^ 4 ≤ n by omega)
      linarith
    exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le hn_ge)
  have hs_pos : 0 < s := by linarith
  have hlog_s : Real.log s ≤ s := by
    have h2 : s ≤ Real.exp (s - 1) := by linarith [Real.add_one_le_exp (s - 1)]
    linarith [(Real.log_le_iff_le_exp hs_pos).mpr h2]
  have hlog_n : Real.log n ≤ 4 * s := by
    rw [← hs_pow4, Real.log_pow]
    push_cast
    linarith
  have hnlog : (n : ℝ) * Real.log n ≤ (2 * s ^ 3) ^ 2 := by
    calc
      (n : ℝ) * Real.log n ≤ s ^ 4 * (4 * s) :=
        (mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg n)).trans_eq (by rw [hs_pow4])
      _ = 4 * s ^ 5 := by ring
      _ ≤ 4 * (s ^ 5 * s) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by linarith))
          (by norm_num)
      _ = (2 * s ^ 3) ^ 2 := by ring
  have hsqrt_nlog : Real.sqrt ((n : ℝ) * Real.log n) ≤ 2 * s ^ 3 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, hnlog⟩
  have h800 : 800 * s ^ 3 ≤ (n : ℝ) := by
    calc
      800 * s ^ 3 ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right hs_ge (by positivity)
      _ = (n : ℝ) := by linear_combination hs_pow4
  have hdiv : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 5 * (n / 4) by omega)
  linarith

/-- Above `pebblingCertifiedCutoff`, the coarse dimension satisfies $m(n) < n$. -/
theorem pebblingCoarseDim_lt {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    pebblingCoarseDim n < n := by
  have hm := pebblingCoarseDim_le_div_four hn
  rw [pebblingCertifiedCutoff_eq] at hn
  omega

/-- Above `pebblingCertifiedCutoff`, the fiber and coarse dimensions partition $n$:
$a(n) + m(n) = n$. -/
theorem pebblingFiberDim_add_coarseDim {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    pebblingFiberDim n + pebblingCoarseDim n = n := by
  have hlt := pebblingCoarseDim_lt hn
  rw [pebblingFiberDim]
  omega

/-- Above `pebblingCertifiedCutoff`, the fiber dimension satisfies $10^8 \le a(n)$. -/
theorem ten_pow_eight_le_pebblingFiberDim {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    10 ^ 8 ≤ pebblingFiberDim n := by
  have hm := pebblingCoarseDim_le_div_four hn
  rw [pebblingCertifiedCutoff_eq] at hn
  rw [pebblingFiberDim]
  have h10 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
  omega

/-- Above `pebblingCertifiedCutoff`, the fiber dimension satisfies $a(n)^{-3} \le n^{-2}$. -/
theorem pebblingFiberDim_inv_cube_le {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    ((pebblingFiberDim n : ℝ) ^ (-3 : ℤ)) ≤ (n : ℝ) ^ (-2 : ℤ) := by
  set a := pebblingFiberDim n
  have hm := pebblingCoarseDim_le_div_four hn
  rw [pebblingCertifiedCutoff_eq] at hn
  have h2a : (n : ℝ) ≤ 2 * (a : ℝ) := by
    exact_mod_cast (show n ≤ 2 * a by dsimp [a, pebblingFiberDim]; omega)
  have ha4 : (4 : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (show 4 ≤ a by dsimp [a, pebblingFiberDim]; omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : 1 ≤ n := by omega
    positivity
  have hpow : (n : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 := by
    calc
      (n : ℝ) ^ 2 ≤ (2 * (a : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h2a 2
      _ = 4 * (a : ℝ) ^ 2 := by ring
      _ ≤ (a : ℝ) * (a : ℝ) ^ 2 := mul_le_mul_of_nonneg_right ha4 (by positivity)
      _ = (a : ℝ) ^ 3 := by ring
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
    show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  exact inv_anti₀ hn_pos hpow

/-- Above `pebblingCertifiedCutoff`, the step loss parameter $\delta = n^{-2}$ satisfies
$n^{-2} \le 1/2$. -/
theorem inv_sq_le_half_of_cutoff {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    (n : ℝ) ^ (-2 : ℤ) ≤ 1 / 2 := by
  rw [pebblingCertifiedCutoff_eq] at hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (by norm_num)
    ((by norm_num : (2 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hn2 2))

/-- Above `pebblingCertifiedCutoff`, the pile-size exponent invariant is preserved across a
recursion step: $\lfloor n / 5 \rfloor \le \lfloor a(n) / 3 \rfloor$. -/
theorem div_five_le_pebblingFiberDim_div_three {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    n / 5 ≤ pebblingFiberDim n / 3 := by
  have hm := pebblingCoarseDim_le_div_four hn
  rw [pebblingCertifiedCutoff_eq] at hn
  rw [pebblingFiberDim]
  omega

/-- Above `pebblingCertifiedCutoff`, the coarse-factor pile size $2^{\lfloor m(n)/5 \rfloor}$
dominates the fiber high-demand threshold
$16384 \, \delta^{-2} a(n) \, 2^{7 \sqrt{a(n) \log(2 / \delta)}}$ at $\delta = n^{-2}$. -/
theorem demand_threshold_le_two_pow_coarseDim_div_five
    {n : ℕ} (hn : pebblingCertifiedCutoff ≤ n) :
    16384 * ((n : ℝ) ^ (-2 : ℤ)) ^ (-2 : ℤ) * (pebblingFiberDim n : ℝ) *
        (2 : ℝ) ^ (7 * Real.sqrt ((pebblingFiberDim n : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ)))) ≤
      ((2 ^ (pebblingCoarseDim n / 5) : ℕ) : ℝ) := by
  have hn_cut : 36329454321664 ≤ n := by rwa [pebblingCertifiedCutoff_eq] at hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge_four : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  set m := pebblingCoarseDim n
  set a := pebblingFiberDim n
  have ha_le_n : (a : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
  have hzpow4 : ((n : ℝ) ^ (-2 : ℤ)) ^ (-2 : ℤ) = (n : ℝ) ^ 4 := by rw [← zpow_mul]; norm_num
  have htwo_div : 2 / (n : ℝ) ^ (-2 : ℤ) = 2 * (n : ℝ) ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, div_inv_eq_mul]
  have hlog_nonneg : 0 ≤ Real.log (2 / (n : ℝ) ^ (-2 : ℤ)) := by
    have hn2_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    rw [htwo_div]; exact Real.log_nonneg (by linarith)
  have hlog_le : Real.log (2 / (n : ℝ) ^ (-2 : ℤ)) ≤ 3 * Real.log n := by
    rw [htwo_div]
    have h2n3 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ n) (by positivity)).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) h2n3).trans_eq (by rw [Real.log_pow]; push_cast; ring)
  have hlog_n_ge_one : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn_pos]
    linarith [exp_one_le_four]
  set x : ℝ := (n : ℝ) * Real.log n
  have hx_nonneg : 0 ≤ x := mul_nonneg hn_pos.le (by linarith)
  have hexp_rad :
      7 * Real.sqrt ((a : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ))) ≤ 13 * Real.sqrt x := by
    have hrad_le : (a : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ)) ≤ 3 * x := by
      calc
        (a : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ)) ≤ (n : ℝ) * (3 * Real.log n) :=
          mul_le_mul ha_le_n hlog_le hlog_nonneg hn_pos.le
        _ = 3 * x := by dsimp [x]; ring
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7), ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hm_ge : 80 * Real.sqrt x ≤ (m : ℝ) := by
    simpa [m, pebblingCoarseDim, pebblingRecursionFactor, x] using
      Nat.le_ceil (80 * Real.sqrt ((n : ℝ) * Real.log n))
  have hk_ge : 16 * Real.sqrt x - 1 ≤ ((m / 5 : ℕ) : ℝ) := by
    have hdiv_real : (m : ℝ) ≤ 5 * ((m / 5 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (show m ≤ 5 * (m / 5) + 4 by omega)
    linarith
  set u : ℝ := Real.sqrt n
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hu_ge_one : 1 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hu_le_sqrtx : u ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hn_pos.le hlog_n_ge_one)
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr exp_half_le_two
  have hpoly_le_pow : 16384 * (n : ℝ) ^ 5 ≤ (2 : ℝ) ^ (3 * u - 1) := by
    have htu : u ≤ Real.log 2 * (3 * u - 1) := by
      calc
        u = (1 / 2 : ℝ) * (2 * u) := by ring
        _ ≤ Real.log 2 * (3 * u - 1) :=
          mul_le_mul hlog2_ge_half (by linarith) (by linarith) (by linarith)
    have h2pow_ge_exp : Real.exp u ≤ (2 : ℝ) ^ (3 * u - 1) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr htu
    have h12 : u ^ 12 / (Nat.factorial 12 : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp (x := u) (by linarith) 12
    have hfac : (Nat.factorial 12 : ℝ) = 479001600 := by
      exact_mod_cast (rfl : Nat.factorial 12 = 479001600)
    have hu2_ge : 16384 * (479001600 : ℝ) ≤ u ^ 2 := by
      rw [hu_sq]; exact_mod_cast (show 16384 * 479001600 ≤ n by omega)
    have hpoly : 16384 * (n : ℝ) ^ 5 ≤ u ^ 12 / (Nat.factorial 12 : ℝ) := by
      rw [← hu_sq, hfac]
      linarith [mul_le_mul_of_nonneg_right hu2_ge (show 0 ≤ u ^ 10 by positivity)]
    exact hpoly.trans (h12.trans h2pow_ge_exp)
  have hcoef_le : 16384 * ((n : ℝ) ^ (-2 : ℤ)) ^ (-2 : ℤ) * (a : ℝ) ≤ 16384 * (n : ℝ) ^ 5 := by
    rw [hzpow4]
    exact (mul_le_mul_of_nonneg_left ha_le_n (by positivity)).trans_eq (by ring)
  have hrpow_mono :
      (2 : ℝ) ^ (7 * Real.sqrt ((a : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ)))) ≤
        (2 : ℝ) ^ (13 * Real.sqrt x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_rad
  calc
    16384 * ((n : ℝ) ^ (-2 : ℤ)) ^ (-2 : ℤ) * (a : ℝ) *
        (2 : ℝ) ^ (7 * Real.sqrt ((a : ℝ) * Real.log (2 / (n : ℝ) ^ (-2 : ℤ)))) ≤
        (16384 * (n : ℝ) ^ 5) * (2 : ℝ) ^ (13 * Real.sqrt x) :=
      mul_le_mul hcoef_le hrpow_mono (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (3 * u - 1) * (2 : ℝ) ^ (13 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_right hpoly_le_pow (by positivity)
    _ = (2 : ℝ) ^ ((3 * u - 1) + 13 * Real.sqrt x) :=
      (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (((m / 5 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((2 ^ (m / 5) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast

/-- Telescoping geometric-loss bound: any nonnegative sequence $R : \mathbb{N} \to \mathbb{R}$
bounded by `pebblingBaseRatioSum` below `pebblingCertifiedCutoff` and satisfying the multiplicative
recurrence $R_n \le (1 + 2 n^{-2}) R_{m(n)}$ for $n \ge \text{pebblingCertifiedCutoff}$ is bounded
uniformly by `pebblingCertifiedConst` for all $n \in \mathbb{N}$. -/
theorem ratio_le_pebblingCertifiedConst_of_recurrence {R : ℕ → ℝ}
    (hR_nonneg : ∀ n, 0 ≤ R n)
    (hR_base : ∀ b < pebblingCertifiedCutoff, R b ≤ pebblingBaseRatioSum)
    (hR_step : ∀ n, pebblingCertifiedCutoff ≤ n →
      R n ≤ (1 + 2 * (n : ℝ) ^ (-2 : ℤ)) * R (pebblingCoarseDim n)) :
    ∀ n : ℕ, R n ≤ pebblingCertifiedConst := by
  let E : ℕ → ℝ := fun k ↦
    if k < pebblingCertifiedCutoff then 0
    else (32 / 15 : ℝ) * ((pebblingCertifiedCutoff : ℝ) ^ 2)⁻¹ - (2 / 15 : ℝ) * ((k : ℝ) ^ 2)⁻¹
  have hrec : ∀ n : ℕ, R n ≤ pebblingBaseRatioSum * Real.exp (E n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < pebblingCertifiedCutoff
      · simpa [E, hn] using hR_base n hn
      · have hn_ge : pebblingCertifiedCutoff ≤ n := Nat.le_of_not_lt hn
        set m := pebblingCoarseDim n
        have hm_lt : m < n := pebblingCoarseDim_lt hn_ge
        have h1_exp : 1 + 2 * (n : ℝ) ^ (-2 : ℤ) ≤ Real.exp (2 * ((n : ℝ) ^ 2)⁻¹) := by
          rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
          simpa [add_comm] using Real.add_one_le_exp (2 * ((n : ℝ) ^ 2)⁻¹)
        have hexp_step : 2 * ((n : ℝ) ^ 2)⁻¹ + E m ≤ E n := by
          have hn_pos : (0 : ℝ) < n :=
            Nat.cast_pos.mpr (lt_of_lt_of_le pebblingCertifiedCutoff_pos hn_ge)
          have hcut_pos : (0 : ℝ) < pebblingCertifiedCutoff :=
            Nat.cast_pos.mpr pebblingCertifiedCutoff_pos
          by_cases hm_cut : m < pebblingCertifiedCutoff
          · simp only [E, hm_cut, ↓reduceIte, hn, add_zero]
            have hinv : ((n : ℝ) ^ 2)⁻¹ ≤ ((pebblingCertifiedCutoff : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_left₀ hcut_pos.le (Nat.cast_le.mpr hn_ge) 2)
            linarith
          · simp only [E, hm_cut, ↓reduceIte, hn]
            have hm_ge : pebblingCertifiedCutoff ≤ m := Nat.le_of_not_lt hm_cut
            have hm_pos : (0 : ℝ) < m :=
              Nat.cast_pos.mpr (lt_of_lt_of_le pebblingCertifiedCutoff_pos hm_ge)
            have h4m : 4 * (m : ℝ) ≤ (n : ℝ) := by
              have hdiv := pebblingCoarseDim_le_div_four hn_ge
              exact_mod_cast (show 4 * m ≤ n by omega)
            have h16 : 16 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
              (by ring : 16 * (m : ℝ) ^ 2 = (4 * (m : ℝ)) ^ 2).trans_le
                (pow_le_pow_left₀ (by positivity) h4m 2)
            have hinv : 16 * ((n : ℝ) ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ := by
              have hdiv : 16 / (n : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
              simpa [div_eq_mul_inv] using hdiv
            linarith
        calc
          R n ≤ (1 + 2 * (n : ℝ) ^ (-2 : ℤ)) * R m := hR_step n hn_ge
          _ ≤ Real.exp (2 * ((n : ℝ) ^ 2)⁻¹) * (pebblingBaseRatioSum * Real.exp (E m)) :=
            mul_le_mul h1_exp (ih m hm_lt) (hR_nonneg m) (Real.exp_pos _).le
          _ = pebblingBaseRatioSum * Real.exp (2 * ((n : ℝ) ^ 2)⁻¹ + E m) := by
            rw [Real.exp_add]; ring
          _ ≤ pebblingBaseRatioSum * Real.exp (E n) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_step) pebblingBaseRatioSum_pos.le
  intro n
  have hE_le : E n ≤ 4 / (pebblingCertifiedCutoff : ℝ) ^ 2 := by
    by_cases hn : n < pebblingCertifiedCutoff
    · simp only [E, hn, ↓reduceIte]; positivity
    · simp only [E, hn, ↓reduceIte, div_eq_mul_inv]
      linarith [show 0 ≤ ((n : ℝ) ^ 2)⁻¹ by positivity,
        show 0 ≤ ((pebblingCertifiedCutoff : ℝ) ^ 2)⁻¹ by positivity]
  calc
    R n ≤ pebblingBaseRatioSum * Real.exp (E n) := hrec n
    _ ≤ pebblingBaseRatioSum * Real.exp (4 / (pebblingCertifiedCutoff : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE_le) pebblingBaseRatioSum_pos.le
    _ = pebblingCertifiedConst := by rw [pebblingCertifiedConst, mul_comm]

end SimpleGraph
