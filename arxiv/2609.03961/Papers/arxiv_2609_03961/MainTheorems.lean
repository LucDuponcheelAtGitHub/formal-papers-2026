module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2609_03961.AuxiliaryLemmas
import Papers.arxiv_2609_03961.SquareSieve

/-!
# Minor-Arc and Rational-Approximation Bounds for Squarefree Exponential Sums

This module formalizes Sections 4 and 5 (`sec:minor` and `sec:rational`) of Nicolas Robles,
Alexandru Zaharescu, and Dirk Zeindler, *On the exponential sum over squarefree integers*
(`arXiv:2609.03961v1`) in Lean with standard axioms:

- **Pointwise minor-arc approximation estimate**:
  `exists_sqfreeExpSum_minor_approx_bound` combines the dyadic decomposition of
  $S(\alpha; N) = \sum_{d \le \sqrt{N}} \mu(d) \sum_{m \le N/d^2} e(\alpha d^2 m)$ over
  four ranges ($D > Q$, $D^2 < Q/64$, $Q/64 \le D^2 < N/Q$, and $N/Q \le D^2 \le Q^2$) with
  the square-sieve bound `exists_squareSieve_bound`, the modular distinct-residue bound, and
  the spacing estimate `sum_min_inv_two_distInt_le` to obtain
  $\|S(\alpha; N)\| \le C (N / Q) \log(2N)^5$.
- **Minor-arc theorems**: `exists_sqfreeExpSum_minorArcs_pointwise_bound` and
  `exists_sqfreeExpSum_minorArcs_bound` deduce the pointwise and supremum bounds over
  `minorArcs Q N` for all $1 \le Q \le \sqrt{N}$ via Dirichlet rational approximation
  `exists_coprime_rat_approx`.
- **Main rational-approximation theorem**: `exists_sqfreeExpSum_rat_approx_bound` establishes
  $\|S(\alpha; N)\| \le C (N / q + q) \log(2N)^5$ for all $\alpha \in \mathbb{R}$ and all
  reduced fractions $a / q$ ($q \ge 1$) with $|\alpha - a/q| \le q^{-2}$.
- **Joint non-vacuity witnesses**: explicit numerical witnesses confirming that the hypotheses
  of all three main estimates are jointly inhabited on non-degenerate parameters.

## Main declarations

- `Papers.arxiv_2609_03961.exists_sqfreeExpSum_minor_approx_bound`
- `Papers.arxiv_2609_03961.exists_sqfreeExpSum_minorArcs_pointwise_bound`
- `Papers.arxiv_2609_03961.exists_sqfreeExpSum_minorArcs_bound`
- `Papers.arxiv_2609_03961.exists_sqfreeExpSum_rat_approx_bound`
- `Papers.arxiv_2609_03961.minor_approx_hyp_witness`,
  `Papers.arxiv_2609_03961.minorArcs_hyp_witness`,
  `Papers.arxiv_2609_03961.rat_approx_hyp_witness`

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 4, `sec:minor`):
  - `prop:minor` (`eq:minor-prop`): `exists_sqfreeExpSum_minor_approx_bound`.
  - `thm:minor` (`eq:minor-bound`): `exists_sqfreeExpSum_minorArcs_pointwise_bound`,
    `exists_sqfreeExpSum_minorArcs_bound`.
- `squarefree_rzz_arxiv.tex` (Section 5, `sec:rational`):
  - `thm:main` (`eq:main-bound`): `exists_sqfreeExpSum_rat_approx_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open scoped ArithmeticFunction.Moebius BigOperators

/-! ### Elementary growth, dyadic, and geometric-sum helpers -/

private lemma exists_mul_logScale_le_sqrt (C₀ : ℝ) (hC₀ : 0 < C₀) (N₀ : ℝ) :
    ∃ N₁ : ℝ, N₀ ≤ N₁ ∧ 2 ≤ N₁ ∧ ∀ N : ℝ, N₁ ≤ N → C₀ * logScale N ≤ Real.sqrt N := by
  refine ⟨max N₀ (max 2 (512 * C₀ ^ 4)), le_max_left _ _,
    (le_max_left 2 _).trans (le_max_right _ _), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := ((le_max_left 2 _).trans (le_max_right _ _)).trans hN
  have hN_pow : 512 * C₀ ^ 4 ≤ N := ((le_max_right 2 _).trans (le_max_right _ _)).trans hN
  let u : ℝ := Real.sqrt (Real.sqrt (2 * N))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hN2]))
  have hu4 : u ^ 4 = 2 * N := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (2 * N)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = 2 * N := Real.sq_sqrt (by linarith only [hN2])
  have hlog_u : logScale N ≤ 4 * u := by
    rw [logScale_def, ← hu4, Real.log_pow]; push_cast
    linarith only [Real.log_le_sub_one_of_pos hu_pos]
  have h4C0_pow : (4 * C₀ * u) ^ 4 ≤ (Real.sqrt N) ^ 4 := by
    have hsqrt2 : (Real.sqrt N) ^ 4 = N ^ 2 := by
      calc (Real.sqrt N) ^ 4 = ((Real.sqrt N) ^ 2) ^ 2 := by ring
        _ = N ^ 2 := by rw [Real.sq_sqrt (by linarith only [hN2])]
    calc (4 * C₀ * u) ^ 4 = 256 * C₀ ^ 4 * u ^ 4 := by ring
      _ = (512 * C₀ ^ 4) * N := by rw [hu4]; ring
      _ ≤ N * N := mul_le_mul_of_nonneg_right hN_pow (by linarith only [hN2])
      _ = (Real.sqrt N) ^ 4 := by rw [hsqrt2, sq]
  have hle : 4 * C₀ * u ≤ Real.sqrt N :=
    (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) (by norm_num : 4 ≠ 0)).mp h4C0_pow
  exact (mul_le_mul_of_nonneg_left hlog_u hC₀.le).trans (by linarith only [hle])

private lemma nat_add_one_le_four_pow (k : ℕ) : (k + 1 : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; nlinarith only [ih, hk, h4]

private noncomputable def dyadicD (j : ℕ) : ℝ := (2 : ℝ) ^ j / 2

private lemma dyadicD_pos (j : ℕ) : 0 < dyadicD j := by
  dsimp [dyadicD]; positivity

private lemma dyadicD_zero : dyadicD 0 = 1 / 2 := by
  norm_num [dyadicD]

private lemma dyadicD_succ (j : ℕ) : dyadicD (j + 1) = (2 : ℝ) ^ j := by
  dsimp [dyadicD]; rw [pow_succ]; ring

private lemma dyadicD_of_pos {j : ℕ} (hj : 1 ≤ j) : dyadicD j = ((2 ^ (j - 1) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 1 + k = k + 1 by omega, dyadicD_succ]; simp

private lemma floor_dyadicD_zero : ⌊dyadicD 0⌋₊ = 0 := by
  rw [dyadicD_zero]; norm_num

private lemma floor_dyadicD_of_pos {j : ℕ} (hj : 1 ≤ j) : ⌊dyadicD j⌋₊ = 2 ^ (j - 1) := by
  rw [dyadicD_of_pos hj, Nat.floor_natCast]

private lemma floor_two_mul_dyadicD (j : ℕ) : ⌊2 * dyadicD j⌋₊ = 2 ^ j := by
  rw [show 2 * dyadicD j = ((2 ^ j : ℕ) : ℝ) by dsimp [dyadicD]; push_cast; ring,
    Nat.floor_natCast]

private lemma dyadicD_sub {j₀ j : ℕ} (h : j₀ ≤ j) :
    dyadicD j = dyadicD j₀ * (2 : ℝ) ^ (j - j₀) := by
  dsimp [dyadicD]
  conv_lhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

private lemma dyadicD_sq_sub {j₀ j : ℕ} (h : j₀ ≤ j) :
    dyadicD j ^ 2 = dyadicD j₀ ^ 2 * (4 : ℝ) ^ (j - j₀) := by
  rw [dyadicD_sub h, mul_pow, pow_right_comm]; norm_num

private lemma sum_pow_le_of_injOn {S : Finset ℕ} {f : ℕ → ℕ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hinj : Set.InjOn f (S : Set ℕ)) :
    ∑ j ∈ S, q ^ f j ≤ (1 - q)⁻¹ := by
  let K : ℕ := S.sup f + 1
  have hsub : S.image f ⊆ Finset.range K := fun k hk ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  have hgeom : ∑ k ∈ Finset.range K, q ^ k ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq1.ne]
    have hqK : 0 ≤ q ^ K := pow_nonneg hq0 K
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    rw [show (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) by
      have : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne
      have : 1 - q ≠ 0 := h1q.ne'
      field_simp; ring]
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (by linarith only [hqK])
  calc ∑ j ∈ S, q ^ f j = ∑ k ∈ S.image f, q ^ k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.range K, q ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hq0 _
    _ ≤ (1 - q)⁻¹ := hgeom

private lemma sum_half_pow_sub_le (S : Finset ℕ) (j₀ : ℕ) (hmin : ∀ j ∈ S, j₀ ≤ j) :
    ∑ j ∈ S, (1 / 2 : ℝ) ^ (j - j₀) ≤ 2 := by
  have hinj : Set.InjOn (fun j ↦ j - j₀) (S : Set ℕ) := fun a ha b hb heq ↦ by
    have ha0 := hmin a (Finset.mem_coe.mp ha)
    have hb0 := hmin b (Finset.mem_coe.mp hb)
    dsimp only at heq; omega
  exact (sum_pow_le_of_injOn (by norm_num) (by norm_num) hinj).trans_eq (by norm_num)

private lemma sum_quarter_pow_sub_le (S : Finset ℕ) (j₀ : ℕ) (hmin : ∀ j ∈ S, j₀ ≤ j) :
    ∑ j ∈ S, (1 / 4 : ℝ) ^ (j - j₀) ≤ 2 := by
  have hinj : Set.InjOn (fun j ↦ j - j₀) (S : Set ℕ) := fun a ha b hb heq ↦ by
    have ha0 := hmin a (Finset.mem_coe.mp ha)
    have hb0 := hmin b (Finset.mem_coe.mp hb)
    dsimp only at heq; omega
  exact (sum_pow_le_of_injOn (by norm_num) (by norm_num) hinj).trans (by norm_num)

private lemma sum_quarter_pow_rsub_le (S : Finset ℕ) (j₁ : ℕ) (hmax : ∀ j ∈ S, j ≤ j₁) :
    ∑ j ∈ S, (1 / 4 : ℝ) ^ (j₁ - j) ≤ 2 := by
  have hinj : Set.InjOn (fun j ↦ j₁ - j) (S : Set ℕ) := fun a ha b hb heq ↦ by
    have ha1 := hmax a (Finset.mem_coe.mp ha)
    have hb1 := hmax b (Finset.mem_coe.mp hb)
    dsimp only at heq; omega
  exact (sum_pow_le_of_injOn (by norm_num) (by norm_num) hinj).trans (by norm_num)

private lemma sum_abs_inv_Icc_filter_ne_zero_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ s ∈ (Finset.Icc (-(K : ℤ)) K).filter (· ≠ 0), (1 / |(s : ℝ)|) ≤
      2 * (1 + Real.log K) := by
  have hsplit : (Finset.Icc (-(K : ℤ)) K).filter (· ≠ 0) =
      Finset.Icc (1 : ℤ) K ∪ Finset.Icc (-(K : ℤ)) (-1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) K) (Finset.Icc (-(K : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hpos_eq : ∑ s ∈ Finset.Icc (1 : ℤ) K, (1 / |(s : ℝ)|) =
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ :=
    Finset.sum_nbij' Int.toNat (Nat.cast : ℕ → ℤ)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs; exact Int.toNat_of_nonneg (by omega))
      (fun k _ ↦ Int.toNat_natCast k)
      fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 0 ≤ s)
        have hcast : (s : ℝ) = ((s.toNat : ℕ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
        rw [abs_of_nonneg hs0, hcast, one_div]
  have hneg_eq : ∑ s ∈ Finset.Icc (-(K : ℤ)) (-1), (1 / |(s : ℝ)|) =
      ∑ s ∈ Finset.Icc (1 : ℤ) K, (1 / |(s : ℝ)|) :=
    Finset.sum_nbij' Neg.neg Neg.neg
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun _ _ ↦ by simp)
  have hharm : ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ ≤ 1 + Real.log K := by
    have h1 := harmonic_le_one_add_log K
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h1
    simpa using h1
  have _ := hK
  rw [hsplit, Finset.sum_union hdisj, hneg_eq, hpos_eq]
  linarith only [hharm]

/-! ### Dyadic decomposition of `sqfreeExpSum` -/

private noncomputable def dyadicPieceSum (α N D : ℝ) : ℝ :=
  ∑ d ∈ Finset.Ioc ⌊D⌋₊ (min ⌊2 * D⌋₊ ⌊Real.sqrt N⌋₊),
    halfDistCap (N / D ^ 2) (α * (d : ℝ) ^ 2)

private lemma dyadicPieceSum_nonneg {N D : ℝ} (hN : 0 ≤ N) (α : ℝ) :
    0 ≤ dyadicPieceSum α N D :=
  Finset.sum_nonneg fun _ _ ↦ halfDistCap_nonneg (div_nonneg hN (sq_nonneg _)) _

private lemma dyadicD_lt_sqrt {N : ℝ} (hN : 2 ≤ N) {j : ℕ}
    (hj : j ∈ Finset.range (Nat.clog 2 ⌊Real.sqrt N⌋₊ + 1)) :
    dyadicD j < Real.sqrt N := by
  let M : ℕ := ⌊Real.sqrt N⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr (by linarith only [hN]))
  have hMR : (M : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hj_le : j ≤ Nat.clog 2 M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0; rw [dyadicD_zero]; linarith only [Real.one_le_sqrt.mpr (by linarith only [hN])]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hJ1 : 1 ≤ Nat.clog 2 M := hj1.trans hj_le
    have hnot : ¬ (M ≤ 2 ^ (Nat.clog 2 M - 1)) := fun hle ↦ by
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 M - 1) < M := by omega
    have hj_pow : dyadicD j ≤ ((2 ^ (Nat.clog 2 M - 1) : ℕ) : ℝ) := by
      rw [dyadicD_of_pos hj1]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_ltR : ((2 ^ (Nat.clog 2 M - 1) : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hpow_lt
    linarith only [hj_pow, hpow_ltR, hMR]

private lemma clog_sqrt_add_one_le_logScale {N : ℝ} (hN : 2 ≤ N) :
    ((Nat.clog 2 ⌊Real.sqrt N⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * logScale N := by
  let M : ℕ := ⌊Real.sqrt N⌋₊
  let J : ℕ := Nat.clog 2 M
  have hL1 : 1 ≤ logScale N := one_le_logScale hN
  by_cases hJ0 : J = 0
  · change ((J + 1 : ℕ) : ℝ) ≤ 4 * logScale N
    rw [hJ0]; norm_num; linarith only [hL1]
  · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    have hnot : ¬ (M ≤ 2 ^ (J - 1)) := fun hle ↦ by
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hpow_lt : (2 : ℝ) ^ (J - 1) < Real.sqrt N := by
      have h1 : ((2 ^ (J - 1) : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 2 ^ (J - 1) < M)
      have h2 : (M : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
      push_cast at h1; linarith only [h1, h2]
    have hsqrt_le : Real.sqrt N ≤ N :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hN], by nlinarith only [hN]⟩
    have hlog_pow : ((J - 1 : ℕ) : ℝ) * Real.log 2 ≤ logScale N := by
      rw [← Real.log_pow, logScale_def]
      exact Real.log_le_log (by positivity) (by linarith only [hpow_lt, hsqrt_le, hN])
    have hlog2 := Real.log_two_gt_d9
    have hJm1 : ((J - 1 : ℕ) : ℝ) ≤ 2 * logScale N := by nlinarith only [hlog_pow, hlog2]
    have hJ_cast : ((J + 1 : ℕ) : ℝ) = ((J - 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : J + 1 = (J - 1) + 2)
    change ((J + 1 : ℕ) : ℝ) ≤ 4 * logScale N
    linarith only [hJ_cast, hJm1, hL1]

private lemma norm_sqfreeExpSum_le_sum_dyadicPieceSum (α : ℝ) {N : ℝ} (hN : 2 ≤ N) :
    ‖sqfreeExpSum α N‖ ≤
      ∑ j ∈ Finset.range (Nat.clog 2 ⌊Real.sqrt N⌋₊ + 1), dyadicPieceSum α N (dyadicD j) := by
  let M : ℕ := ⌊Real.sqrt N⌋₊
  let J : ℕ := Nat.clog 2 M
  have hN0 : 0 ≤ N := by linarith only [hN]
  rw [sqfreeExpSum_eq_sum_moebius_mul_geom α hN0]
  have hnorm_sum :
      ‖∑ d ∈ Finset.Icc 1 M, (μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
          CircleMethod.stdExp (α * (d : ℝ) ^ 2 * m)‖ ≤
        ∑ d ∈ Finset.Icc 1 M, halfDistCap (N / (d : ℝ) ^ 2) (α * (d : ℝ) ^ 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [Finset.mem_Icc] at hd
    have hmu : ‖(μ d : ℂ)‖ ≤ 1 := by
      simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.1
    have hd_le_sqrt : (d : ℝ) ≤ Real.sqrt N :=
      (Nat.cast_le.mpr hd.2).trans (Nat.floor_le (Real.sqrt_nonneg N))
    have hd2_le_N : (d : ℝ) ^ 2 ≤ N :=
      (pow_le_pow_left₀ hd_pos.le hd_le_sqrt 2).trans_eq (Real.sq_sqrt hN0)
    have hY : 1 ≤ N / (d : ℝ) ^ 2 := (one_le_div (pow_pos hd_pos 2)).mpr hd2_le_N
    have hcard : ((Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊).card : ℝ) ≤ N / (d : ℝ) ^ 2 := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hgeom := norm_sum_nat_Icc_stdExp_le_min_inv_two_distInt hY (α * (d : ℝ) ^ 2)
      1 ⌊N / (d : ℝ) ^ 2⌋₊ hcard
    have hcap_eq : (if Real.distInt (α * (d : ℝ) ^ 2) = 0 then N / (d : ℝ) ^ 2
        else min (N / (d : ℝ) ^ 2) (1 / (2 * Real.distInt (α * (d : ℝ) ^ 2)))) =
        halfDistCap (N / (d : ℝ) ^ 2) (α * (d : ℝ) ^ 2) := by
      rw [halfDistCap_def]; simp only [one_div]
    rw [hcap_eq] at hgeom
    calc ‖(μ d : ℂ) * ∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
            CircleMethod.stdExp (α * (d : ℝ) ^ 2 * m)‖
        = ‖(μ d : ℂ)‖ * ‖∑ m ∈ Finset.Icc 1 ⌊N / (d : ℝ) ^ 2⌋₊,
            CircleMethod.stdExp ((α * (d : ℝ) ^ 2) * (m : ℝ))‖ := norm_mul _ _
      _ ≤ 1 * halfDistCap (N / (d : ℝ) ^ 2) (α * (d : ℝ) ^ 2) :=
          mul_le_mul hmu hgeom (norm_nonneg _) zero_le_one
      _ = halfDistCap (N / (d : ℝ) ^ 2) (α * (d : ℝ) ^ 2) := one_mul _
  let block : ℕ → Finset ℕ := fun j ↦ Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ M)
  have hdisj : Set.PairwiseDisjoint (Finset.range (J + 1) : Set ℕ) block := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [Finset.mem_Ioc] at hd₁ hd₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj₂ : 1 ≤ j₂ := by omega
      have hlo : 2 ^ (j₂ - 1) < d := by rw [floor_dyadicD_of_pos hj₂] at hd₂; exact hd₂.1
      have hhi : d ≤ 2 ^ j₁ := by
        rw [← floor_two_mul_dyadicD j₁]; exact hd₁.2.trans (min_le_left _ _)
      have hpow : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hj₁ : 1 ≤ j₁ := by omega
      have hlo : 2 ^ (j₁ - 1) < d := by rw [floor_dyadicD_of_pos hj₁] at hd₁; exact hd₁.1
      have hhi : d ≤ 2 ^ j₂ := by
        rw [← floor_two_mul_dyadicD j₂]; exact hd₂.2.trans (min_le_left _ _)
      have hpow : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hunion : Finset.Icc 1 M = (Finset.range (J + 1)).biUnion block := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, block, Finset.mem_Ioc]
    constructor
    · rintro ⟨hd1, hdM⟩
      let j : ℕ := Nat.clog 2 d
      have hjJ : j ≤ J := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr
        (hdM.trans (Nat.le_pow_clog (by norm_num) M))
      have hd_hi : d ≤ ⌊2 * dyadicD j⌋₊ := by
        rw [floor_two_mul_dyadicD]; exact Nat.le_pow_clog (by norm_num) d
      have hd_lo : ⌊dyadicD j⌋₊ < d := by
        by_cases hj0 : j = 0
        · rw [hj0, floor_dyadicD_zero]; exact hd1
        · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
          rw [floor_dyadicD_of_pos hj1]
          by_contra! hle
          have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
          omega
      exact ⟨j, Nat.lt_succ_of_le hjJ, hd_lo, le_min hd_hi hdM⟩
    · rintro ⟨j, _, hlo, hhi⟩
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hlo, hhi.trans (min_le_right _ _)⟩
  refine hnorm_sum.trans ?_
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun d hd ↦ ?_
  have hd_gt : dyadicD j < (d : ℝ) := (Nat.floor_lt (dyadicD_pos j).le).mp (Finset.mem_Ioc.mp hd).1
  have hd2_gt : dyadicD j ^ 2 < (d : ℝ) ^ 2 := by
    nlinarith only [dyadicD_pos j, hd_gt]
  exact halfDistCap_mono_left
    (div_le_div_of_nonneg_left hN0 (pow_pos (dyadicD_pos j) 2) hd2_gt.le) _

/-! ### Four-range minor-arc estimates (`prop:minor`) -/

private lemma minor_approx_case1_bound {N Q : ℝ} (α : ℝ) (J : ℕ) (hN : 2 ≤ N) (hQ : 2 ≤ Q) :
    ∑ j ∈ (Finset.range (J + 1)).filter (fun j ↦ Q < dyadicD j),
        dyadicPieceSum α N (dyadicD j) ≤ 2 * (N / Q) := by
  let S₁ : Finset ℕ := (Finset.range (J + 1)).filter (fun j ↦ Q < dyadicD j)
  by_cases hne : S₁.Nonempty
  · let j₀ : ℕ := S₁.min' hne
    have hj₀_mem : j₀ ∈ S₁ := S₁.min'_mem hne
    have hj₀_gt : Q < dyadicD j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hterm : ∀ j ∈ S₁, dyadicPieceSum α N (dyadicD j) ≤ (N / Q) * (1 / 2 : ℝ) ^ (j - j₀) := by
      intro j hj
      have hj_gt : Q < dyadicD j := (Finset.mem_filter.mp hj).2
      have hj_pos : 1 ≤ j := by
        by_contra! hlt
        have hj0 : j = 0 := by omega
        rw [hj0, dyadicD_zero] at hj_gt; linarith only [hQ, hj_gt]
      have hj₀_le : j₀ ≤ j := S₁.min'_le j hj
      have hcard : ((Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊)).card : ℝ) ≤
          dyadicD j := by
        have hsub : Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊) ⊆
            Finset.Ioc ⌊dyadicD j⌋₊ ⌊2 * dyadicD j⌋₊ :=
          Finset.Ioc_subset_Ioc_right (min_le_left _ _)
        have hcard_nat :
            (Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊)).card ≤
              2 ^ (j - 1) := by
          refine (Finset.card_le_card hsub).trans_eq ?_
          rw [Nat.card_Ioc, floor_dyadicD_of_pos hj_pos, floor_two_mul_dyadicD j,
            show 2 ^ j = 2 * 2 ^ (j - 1) by rw [← pow_succ']; congr 1; omega]
          omega
        calc ((Finset.Ioc ⌊dyadicD j⌋₊
                (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊)).card : ℝ)
            ≤ ((2 ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          _ = dyadicD j := (dyadicD_of_pos hj_pos).symm
      have hD_pos := dyadicD_pos j
      have hpiece : dyadicPieceSum α N (dyadicD j) ≤ N / dyadicD j := by
        calc dyadicPieceSum α N (dyadicD j)
            ≤ ∑ _d ∈ Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊),
                (N / dyadicD j ^ 2) :=
              Finset.sum_le_sum fun _ _ ↦ halfDistCap_le_left _ _
          _ = ((Finset.Ioc ⌊dyadicD j⌋₊
                  (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊)).card : ℝ) * (N / dyadicD j ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ dyadicD j * (N / dyadicD j ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = N / dyadicD j := by field_simp [hD_pos.ne']
      have hDj_eq : N / dyadicD j = (N / dyadicD j₀) * (1 / 2 : ℝ) ^ (j - j₀) := by
        have hpow1 : (2 : ℝ) ^ (j - j₀) * (1 / 2 : ℝ) ^ (j - j₀) = 1 := by
          rw [← mul_pow]; norm_num
        rw [dyadicD_sub hj₀_le]
        have hD₀_pos := dyadicD_pos j₀
        field_simp [hD₀_pos.ne']
        exact hpow1.symm
      have hNQ_le : N / dyadicD j₀ ≤ N / Q :=
        div_le_div_of_nonneg_left (by linarith only [hN]) (by linarith only [hQ]) hj₀_gt.le
      calc dyadicPieceSum α N (dyadicD j) ≤ N / dyadicD j := hpiece
        _ = (N / dyadicD j₀) * (1 / 2 : ℝ) ^ (j - j₀) := hDj_eq
        _ ≤ (N / Q) * (1 / 2 : ℝ) ^ (j - j₀) :=
            mul_le_mul_of_nonneg_right hNQ_le (by positivity)
    calc ∑ j ∈ S₁, dyadicPieceSum α N (dyadicD j)
        ≤ ∑ j ∈ S₁, (N / Q) * (1 / 2 : ℝ) ^ (j - j₀) := Finset.sum_le_sum hterm
      _ = (N / Q) * ∑ j ∈ S₁, (1 / 2 : ℝ) ^ (j - j₀) := by rw [← Finset.mul_sum]
      _ ≤ (N / Q) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_sub_le S₁ j₀ fun j hj ↦ S₁.min'_le j hj)
            (by positivity)
      _ = 2 * (N / Q) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change ∑ j ∈ S₁, dyadicPieceSum α N (dyadicD j) ≤ 2 * (N / Q)
    rw [hne, Finset.sum_empty]; positivity

private lemma minor_approx_case2_single_bound {N Q : ℝ} {b : ℤ} {r : ℕ} {α β : ℝ} {j : ℕ}
    (hN : 2 ≤ N) (hQ : 2 ≤ Q) (hQN : Q ≤ Real.sqrt N / 64)
    (hcop : IsCoprime b (r : ℤ)) (hrQ : Q < (r : ℝ)) (hrNQ : (r : ℝ) ≤ N / Q)
    (hα : α = (b : ℝ) / r + β) (hβ : |β| ≤ Q / ((r : ℝ) * N))
    (hD2 : dyadicD j ^ 2 < Q / 64) :
    dyadicPieceSum α N (dyadicD j) ≤ 4 * (N / Q) * logScale N := by
  have hr1 : 1 ≤ r := by
    have h1r : (1 : ℝ) < r := by linarith only [hQ, hrQ]
    exact_mod_cast Nat.succ_le_of_lt
      (show 0 < r by exact_mod_cast (by linarith only [h1r] : (0 : ℝ) < r))
  have hr3 : 3 ≤ r := by
    have : (2 : ℝ) < r := by linarith only [hQ, hrQ]
    exact_mod_cast Nat.succ_le_of_lt (show 2 < r by exact_mod_cast this)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  have hQ2_le_N : Q ^ 2 ≤ N := by
    have h64 : (64 * Q) ^ 2 ≤ N :=
      (pow_le_pow_left₀ (by positivity) (by linarith only [hQN] : 64 * Q ≤ Real.sqrt N) 2).trans_eq
        (Real.sq_sqrt hN_pos.le)
    nlinarith only [h64, hQ_pos]
  let I_d : Finset ℕ := Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊)
  let res : ℕ → ℤ := fun d ↦ b * (d : ℤ) ^ 2 - round (((b : ℝ) * (d : ℝ) ^ 2) / r) * (r : ℤ)
  let S_res : Finset ℤ := (Finset.Icc (-((r / 2 : ℕ) : ℤ)) ((r / 2 : ℕ) : ℤ)).filter (· ≠ 0)
  have hd_bounds : ∀ d ∈ I_d, 1 ≤ d ∧ ((d ^ 2 : ℕ) : ℝ) < Q / 16 ∧ (d ^ 2 : ℕ) < r := fun d hd ↦ by
    rw [Finset.mem_Ioc] at hd
    have hd1 : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le _) hd.1
    have hd_le_2D : (d : ℝ) ≤ 2 * dyadicD j :=
      (Nat.cast_le.mpr (hd.2.trans (min_le_left _ _))).trans
        (Nat.floor_le (by linarith only [dyadicD_pos j]))
    have hd2_lt : ((d ^ 2 : ℕ) : ℝ) < Q / 16 := by
      push_cast
      calc (d : ℝ) ^ 2 ≤ (2 * dyadicD j) ^ 2 := by nlinarith only [hd_le_2D, dyadicD_pos j]
        _ = 4 * dyadicD j ^ 2 := by ring
        _ < 4 * (Q / 64) := by linarith only [hD2]
        _ = Q / 16 := by ring
    have hd2_lt_r : d ^ 2 < r := by
      have : ((d ^ 2 : ℕ) : ℝ) < (r : ℝ) := by linarith only [hd2_lt, hQ, hrQ]
      exact_mod_cast this
    exact ⟨hd1, hd2_lt, hd2_lt_r⟩
  have hres_mem : ∀ d ∈ I_d, res d ∈ S_res := fun d hd ↦ by
    obtain ⟨hd1, _, hd2_lt_r⟩ := hd_bounds d hd
    have hne0 : res d ≠ 0 := fun heq ↦ by
      have hdvdZ : (r : ℤ) ∣ b * (d : ℤ) ^ 2 :=
        ⟨round (((b : ℝ) * (d : ℝ) ^ 2) / r), by dsimp [res] at heq; linarith only [heq]⟩
      have hdvd_d2 : (r : ℤ) ∣ (d : ℤ) ^ 2 := hcop.symm.dvd_of_dvd_mul_left hdvdZ
      have hdvd_nat : r ∣ d ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using hdvd_d2)
      have := Nat.le_of_dvd (pow_pos hd1 2) hdvd_nat
      omega
    have hdist_half : |(res d : ℝ)| / r ≤ 1 / 2 := by
      have hrew : ((b : ℝ) * (d : ℝ) ^ 2) / r - round (((b : ℝ) * (d : ℝ) ^ 2) / r) =
          (res d : ℝ) / r := by
        dsimp [res]; push_cast; field_simp [hr_pos.ne']
      calc |(res d : ℝ)| / r = |(res d : ℝ) / r| := by rw [abs_div, abs_of_pos hr_pos]
        _ = Real.distInt (((b : ℝ) * (d : ℝ) ^ 2) / r) := by rw [← hrew, Real.distInt_def]
        _ ≤ 1 / 2 := Real.distInt_le_half _
    have h2nat : 2 * (res d).natAbs ≤ r := by
      have h1 : 2 * ((res d).natAbs : ℝ) ≤ r := by
        have habs : ((res d).natAbs : ℝ) = |(res d : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hmul : |(res d : ℝ)| * 2 ≤ (r : ℝ) := by
          simpa using (div_le_div_iff₀ hr_pos two_pos).mp hdist_half
        linarith only [habs, hmul]
      exact_mod_cast h1
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hne0⟩
  have hres_inj : Set.InjOn res (I_d : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq ↦ by
    obtain ⟨_, _, hd₁_lt_r⟩ := hd_bounds d₁ (Finset.mem_coe.mp hd₁)
    obtain ⟨_, _, hd₂_lt_r⟩ := hd_bounds d₂ (Finset.mem_coe.mp hd₂)
    dsimp only [res] at heq
    have hdvdZ : (r : ℤ) ∣ b * ((d₁ : ℤ) ^ 2 - (d₂ : ℤ) ^ 2) :=
      ⟨round (((b : ℝ) * (d₁ : ℝ) ^ 2) / r) - round (((b : ℝ) * (d₂ : ℝ) ^ 2) / r), by
        linarith only [heq]⟩
    have hdvd_sq : (r : ℤ) ∣ (d₁ : ℤ) ^ 2 - (d₂ : ℤ) ^ 2 := hcop.symm.dvd_of_dvd_mul_left hdvdZ
    have hsub_eq0 : (d₁ : ℤ) ^ 2 - (d₂ : ℤ) ^ 2 = 0 := by
      obtain ⟨k, hk⟩ := hdvd_sq
      have hlt : -(r : ℤ) < (d₁ : ℤ) ^ 2 - (d₂ : ℤ) ^ 2 ∧
          (d₁ : ℤ) ^ 2 - (d₂ : ℤ) ^ 2 < r := by
        have h1 : (d₁ : ℤ) ^ 2 < r := by exact_mod_cast hd₁_lt_r
        have h2 : (d₂ : ℤ) ^ 2 < r := by exact_mod_cast hd₂_lt_r
        have h10 : (0 : ℤ) ≤ (d₁ : ℤ) ^ 2 := sq_nonneg _
        have h20 : (0 : ℤ) ≤ (d₂ : ℤ) ^ 2 := sq_nonneg _
        omega
      rw [hk] at hlt
      have hk0 : k = 0 := by nlinarith only [hlt]
      rw [hk, hk0, mul_zero]
    have hsq_eq : d₁ ^ 2 = d₂ ^ 2 := by exact_mod_cast sub_eq_zero.mp hsub_eq0
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq
  have hterm_le : ∀ d ∈ I_d,
      halfDistCap (N / dyadicD j ^ 2) (α * (d : ℝ) ^ 2) ≤ (r : ℝ) * (1 / |(res d : ℝ)|) := by
    intro d hd
    obtain ⟨_, hd2_lt, _⟩ := hd_bounds d hd
    have hres_ne0 : res d ≠ 0 := (Finset.mem_filter.mp (hres_mem d hd)).2
    have hres_ge1 : (1 : ℝ) ≤ |(res d : ℝ)| := by exact_mod_cast Int.one_le_abs hres_ne0
    have hβd2 : |β| * (d : ℝ) ^ 2 < 1 / (16 * (r : ℝ)) := by
      have hmul : (Q / ((r : ℝ) * N)) * ((d : ℝ) ^ 2) < (Q / ((r : ℝ) * N)) * (Q / 16) := by
        have : 0 < Q / ((r : ℝ) * N) := by positivity
        exact mul_lt_mul_of_pos_left (by exact_mod_cast hd2_lt) this
      have hle1 : |β| * (d : ℝ) ^ 2 ≤ (Q / ((r : ℝ) * N)) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
      have hle2 : (Q / ((r : ℝ) * N)) * (Q / 16) ≤ 1 / (16 * (r : ℝ)) := by
        rw [show (Q / ((r : ℝ) * N)) * (Q / 16) = Q ^ 2 / (16 * (r : ℝ) * N) by ring,
          show 1 / (16 * (r : ℝ)) = N / (16 * (r : ℝ) * N) by field_simp [hr_pos.ne', hN_pos.ne']]
        exact div_le_div_of_nonneg_right hQ2_le_N (by positivity)
      linarith only [hle1, hmul, hle2]
    have htri : Real.distInt (((b : ℝ) * (d : ℝ) ^ 2) / r) ≤
        Real.distInt (α * (d : ℝ) ^ 2) + Real.distInt (β * (d : ℝ) ^ 2) := by
      rw [show ((b : ℝ) * (d : ℝ) ^ 2) / r = α * (d : ℝ) ^ 2 - β * (d : ℝ) ^ 2 by
        rw [hα]; ring]
      simpa using Real.distInt_sub_le (α * (d : ℝ) ^ 2) 0 (β * (d : ℝ) ^ 2)
    have hdist_rat : Real.distInt (((b : ℝ) * (d : ℝ) ^ 2) / r) = |(res d : ℝ)| / r := by
      have hrew : ((b : ℝ) * (d : ℝ) ^ 2) / r - round (((b : ℝ) * (d : ℝ) ^ 2) / r) =
          (res d : ℝ) / r := by
        dsimp [res]; push_cast; field_simp [hr_pos.ne']
      rw [Real.distInt_def, hrew, abs_div, abs_of_pos hr_pos]
    have hdist_β : Real.distInt (β * (d : ℝ) ^ 2) ≤ |β| * (d : ℝ) ^ 2 := by
      calc Real.distInt (β * (d : ℝ) ^ 2) ≤ |β * (d : ℝ) ^ 2 - ((0 : ℤ) : ℝ)| :=
            Real.distInt_le_abs_sub_int _ 0
        _ = |β| * (d : ℝ) ^ 2 := by
            rw [Int.cast_zero, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg (d : ℝ))]
    have hdist_lb : (15 / 16 : ℝ) * (|(res d : ℝ)| / r) ≤ Real.distInt (α * (d : ℝ) ^ 2) := by
      have h16 : 1 / (16 * (r : ℝ)) ≤ (1 / 16 : ℝ) * (|(res d : ℝ)| / r) := by
        rw [div_mul_div_comm, one_mul, mul_comm 16 (r : ℝ), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith only [hres_ge1, hr_pos]
      linarith only [htri, hdist_rat, hdist_β, hβd2, h16]
    have hdist_pos : 0 < Real.distInt (α * (d : ℝ) ^ 2) :=
      lt_of_lt_of_le (by positivity) hdist_lb
    calc halfDistCap (N / dyadicD j ^ 2) (α * (d : ℝ) ^ 2)
        ≤ (2 * Real.distInt (α * (d : ℝ) ^ 2))⁻¹ :=
          halfDistCap_le_inv_two_mul_distInt hdist_pos
      _ ≤ (2 * ((15 / 16 : ℝ) * (|(res d : ℝ)| / r)))⁻¹ :=
          inv_anti₀ (by positivity) (by linarith only [hdist_lb])
      _ = (8 / 15 : ℝ) * ((r : ℝ) * (1 / |(res d : ℝ)|)) := by
          field_simp [hr_pos.ne', (by linarith only [hres_ge1] : |(res d : ℝ)| ≠ 0)]; ring
      _ ≤ (r : ℝ) * (1 / |(res d : ℝ)|) := by
          have : 0 ≤ (r : ℝ) * (1 / |(res d : ℝ)|) := by positivity
          linarith only [this]
  have hr2_ge1 : 1 ≤ r / 2 := by omega
  have hlog_le : Real.log ((r / 2 : ℕ) : ℝ) ≤ Real.log N := by
    apply Real.log_le_log (Nat.cast_pos.mpr hr2_ge1)
    have hr2_le : ((r / 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.div_le_self r 2
    exact hr2_le.trans (hrNQ.trans (div_le_self hN_pos.le (by linarith only [hQ])))
  have hL1 : 1 ≤ logScale N := one_le_logScale hN
  have hlog_bound : 1 + Real.log ((r / 2 : ℕ) : ℝ) ≤ 2 * logScale N := by
    have hlogN : Real.log N ≤ logScale N := by
      rw [logScale_def]; exact Real.log_le_log hN_pos (by linarith only [hN])
    linarith only [hlog_le, hlogN, hL1]
  calc dyadicPieceSum α N (dyadicD j)
      ≤ ∑ d ∈ I_d, (r : ℝ) * (1 / |(res d : ℝ)|) := Finset.sum_le_sum hterm_le
    _ = (r : ℝ) * ∑ d ∈ I_d, (1 / |(res d : ℝ)|) := by rw [← Finset.mul_sum]
    _ = (r : ℝ) * ∑ s ∈ I_d.image res, (1 / |(s : ℝ)|) := by rw [Finset.sum_image hres_inj]
    _ ≤ (r : ℝ) * ∑ s ∈ S_res, (1 / |(s : ℝ)|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ by positivity) hr_pos.le
        intro s hs; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs; exact hres_mem d hd
    _ ≤ (r : ℝ) * (2 * (1 + Real.log ((r / 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_abs_inv_Icc_filter_ne_zero_le hr2_ge1) hr_pos.le
    _ ≤ (N / Q) * (2 * (2 * logScale N)) :=
        mul_le_mul hrNQ (by linarith only [hlog_bound]) (by positivity) (by positivity)
    _ = 4 * (N / Q) * logScale N := by ring

private lemma minor_approx_case3_single_bound {N Q : ℝ} {b : ℤ} {r : ℕ} {α β : ℝ} {j : ℕ}
    (hN : 2 ≤ N) (hQ : 2 ≤ Q) (hQN : Q ≤ Real.sqrt N / 64)
    (hcop : IsCoprime b (r : ℤ)) (hrQ : Q < (r : ℝ)) (hrNQ : (r : ℝ) ≤ N / Q)
    (hα : α = (b : ℝ) / r + β) (hβ : |β| ≤ Q / ((r : ℝ) * N))
    (hD2_lo : Q / 64 ≤ dyadicD j ^ 2) (hD2_hi : dyadicD j ^ 2 < N / Q) :
    dyadicPieceSum α N (dyadicD j) ≤ 876 * (N / Q) * logScale N := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  have hr1 : 1 ≤ r := by
    have h1r : (1 : ℝ) < r := by linarith only [hQ, hrQ]
    exact_mod_cast Nat.succ_le_of_lt
      (show 0 < r by exact_mod_cast (by linarith only [h1r] : (0 : ℝ) < r))
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hH1 : 1 ≤ 4 * dyadicD j ^ 2 := by
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h4 : 4 * dyadicD j ^ 2 = ((2 : ℝ) ^ j) ^ 2 := by dsimp [dyadicD]; ring
    rw [h4]; exact one_le_pow₀ h2j
  have hK1 : 1 ≤ N / dyadicD j ^ 2 := by
    rw [one_le_div (pow_pos (dyadicD_pos j) 2)]
    exact hD2_hi.le.trans (div_le_self hN_pos.le (by linarith only [hQ]))
  have hβ_le : |β| ≤ 1 / (r : ℝ) ^ 2 := hβ.trans <| by
    rw [div_le_div_iff₀ (mul_pos hr_pos hN_pos) (sq_pos_of_pos hr_pos)]
    have hQN_le : Q * (r : ℝ) ≤ N := by
      have := (le_div_iff₀ hQ_pos).mp hrNQ; linarith only [this]
    nlinarith only [hQN_le, hr_pos]
  have hspac := sum_min_inv_two_distInt_le hH1 hK1 b hr1 hcop hα hβ_le
  let I_d : Finset ℕ := Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊)
  have hinj : Set.InjOn (fun d : ℕ ↦ d ^ 2) (I_d : Set ℕ) :=
    fun d₁ _ d₂ _ hsq ↦ Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have himg_sub : I_d.image (fun d ↦ d ^ 2) ⊆ Finset.Icc 1 ⌊4 * dyadicD j ^ 2⌋₊ := fun k hk ↦ by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ioc] at hd
    have hd1 : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le _) hd.1
    have hd_le_2D : (d : ℝ) ≤ 2 * dyadicD j :=
      (Nat.cast_le.mpr (hd.2.trans (min_le_left _ _))).trans
        (Nat.floor_le (by linarith only [dyadicD_pos j]))
    have hd2_le : ((d ^ 2 : ℕ) : ℝ) ≤ 4 * dyadicD j ^ 2 := by
      push_cast; nlinarith only [hd_le_2D, dyadicD_pos j]
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow 2 d hd1, Nat.le_floor hd2_le⟩
  have hpiece_le_spac : dyadicPieceSum α N (dyadicD j) ≤
      ∑ k ∈ Finset.Icc 1 ⌊4 * dyadicD j ^ 2⌋₊,
        (if Real.distInt (α * k) = 0 then N / dyadicD j ^ 2
          else min (N / dyadicD j ^ 2) (1 / (2 * Real.distInt (α * k)))) := by
    have heq_img : dyadicPieceSum α N (dyadicD j) =
        ∑ k ∈ I_d.image (fun d : ℕ ↦ d ^ 2),
          (if Real.distInt (α * k) = 0 then N / dyadicD j ^ 2
            else min (N / dyadicD j ^ 2) (1 / (2 * Real.distInt (α * k)))) := by
      dsimp only [dyadicPieceSum]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [halfDistCap_def]; simp only [one_div, Nat.cast_pow]
    rw [heq_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun k _ _ ↦ ?_
    split_ifs
    · positivity
    · exact le_min (by positivity)
        (div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.distInt_nonneg _)))
  have hterm1 : (4 * dyadicD j ^ 2) * (N / dyadicD j ^ 2) / r ≤ 4 * (N / Q) := by
    have hD_ne : dyadicD j ≠ 0 := (dyadicD_pos j).ne'
    rw [show (4 * dyadicD j ^ 2) * (N / dyadicD j ^ 2) / r = 4 * (N / r) by
      field_simp [hD_ne, hr_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN_pos.le hQ_pos hrQ.le)
      (by norm_num)
  have hterm2 : 4 * dyadicD j ^ 2 ≤ 4 * (N / Q) := by linarith only [hD2_hi]
  have hterm3 : N / dyadicD j ^ 2 ≤ 64 * (N / Q) := by
    rw [show 64 * (N / Q) = N / (Q / 64) by ring]
    exact div_le_div_of_nonneg_left hN_pos.le (by positivity) hD2_lo
  have hlog2r_nn : 0 ≤ Real.log (2 * r) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * r))).le
  have hlog2r_le : Real.log (2 * r) ≤ logScale N := by
    rw [logScale_def]
    exact Real.log_le_log (by positivity)
      (by linarith only [hrNQ.trans (div_le_self hN_pos.le (by linarith only [hQ]))])
  have _ := hQN
  calc dyadicPieceSum α N (dyadicD j)
      ≤ 12 * ((4 * dyadicD j ^ 2) * (N / dyadicD j ^ 2) / r +
            4 * dyadicD j ^ 2 + N / dyadicD j ^ 2 + r) * Real.log (2 * r) :=
          hpiece_le_spac.trans hspac
    _ ≤ 12 * (73 * (N / Q)) * logScale N :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hterm1, hterm2, hterm3, hrNQ])
          (by norm_num)) hlog2r_le hlog2r_nn (by positivity)
    _ = 876 * (N / Q) * logScale N := by ring

private lemma minor_approx_case4_bound {C₀ C_sieve N Q : ℝ} {r : ℕ} {α : ℝ} (J : ℕ)
    (hC₀ : 1 ≤ C₀) (hC_sieve : 0 < C_sieve) (hN : 2 ≤ N)
    (hC₀_log : C₀ * logScale N ≤ Real.sqrt N) (hJ : ((J + 1 : ℕ) : ℝ) ≤ 4 * logScale N)
    (hQ : 2 ≤ Q) (hQN : Q ≤ Real.sqrt N / 64) (hrQ : Q < (r : ℝ)) (hrNQ : (r : ℝ) ≤ N / Q)
    (hsieve_applied : ∀ {D P : ℝ}, N / Q ≤ D ^ 2 → D ^ 2 ≤ Q ^ 2 →
      C₀ * logScale N ≤ P → P ≤ Real.sqrt N →
      ∑ d ∈ Finset.Ioc ⌊D⌋₊ ⌊2 * D⌋₊, halfDistCap (N / D ^ 2) (α * (d : ℝ) ^ 2) ≤
        C_sieve * logScale N ^ 4 *
          (N / (P * (r : ℝ)) + (r : ℝ) / P + D ^ 2 / P + P * (N / D ^ 2))) :
    ∑ j ∈ (Finset.range (J + 1)).filter (fun j ↦ N / Q ≤ dyadicD j ^ 2 ∧ dyadicD j ^ 2 ≤ Q ^ 2),
        dyadicPieceSum α N (dyadicD j) ≤
      C_sieve * (15 + 2 * C₀) * (N / Q) * logScale N ^ 5 := by
  let S₄ : Finset ℕ := (Finset.range (J + 1)).filter
    (fun j ↦ N / Q ≤ dyadicD j ^ 2 ∧ dyadicD j ^ 2 ≤ Q ^ 2)
  let D₀ : Finset ℕ := S₄.filter (fun j ↦ dyadicD j ^ 2 ≤ C₀ * logScale N * Real.sqrt N)
  let D₁ : Finset ℕ := S₄.filter (fun j ↦ C₀ * logScale N * Real.sqrt N < dyadicD j ^ 2)
  have hL1 : 1 ≤ logScale N := one_le_logScale hN
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hN_pos : 0 < N := by linarith only [hN]
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hr_pos : (0 : ℝ) < r := by linarith only [hQ_pos, hrQ]
  have hsqrt_le_NQ : Real.sqrt N ≤ N / Q := by
    have hQ_le_sq : Q ≤ Real.sqrt N := by linarith only [hQN, hsqrt_pos]
    rw [le_div_iff₀ hQ_pos]
    nlinarith only [hQ_le_sq, hsqrt_pos, Real.sq_sqrt hN_pos.le]
  have hQ_le_NQ : Q ≤ N / Q := by linarith only [hQN, hsqrt_pos, hsqrt_le_NQ]
  have hQ2_le_N : Q ^ 2 ≤ N := by
    have hQ_le_sq : Q ≤ Real.sqrt N := by linarith only [hQN, hsqrt_pos]
    exact (pow_le_pow_left₀ hQ_pos.le hQ_le_sq 2).trans_eq (Real.sq_sqrt hN_pos.le)
  have hpart : ∑ j ∈ S₄, dyadicPieceSum α N (dyadicD j) =
      ∑ j ∈ D₀, dyadicPieceSum α N (dyadicD j) + ∑ j ∈ D₁, dyadicPieceSum α N (dyadicD j) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not S₄
      (fun j ↦ dyadicD j ^ 2 ≤ C₀ * logScale N * Real.sqrt N)
      (f := fun j ↦ dyadicPieceSum α N (dyadicD j))).symm
    refine hsp.trans ?_
    congr 1; congr 1; ext j; simp only [D₁, Finset.mem_filter, not_le]
  have hpiece_sieve : ∀ j ∈ S₄,
      dyadicPieceSum α N (dyadicD j) ≤ C_sieve * logScale N ^ 4 *
        (N / (max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) * (r : ℝ)) +
         (r : ℝ) / max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) +
         dyadicD j ^ 2 / max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) +
         max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) * (N / dyadicD j ^ 2)) := by
    intro j hj
    obtain ⟨hD2_lo, hD2_hi⟩ := (Finset.mem_filter.mp hj).2
    have hDj_le_Q : dyadicD j ≤ Q := by nlinarith only [hD2_hi, dyadicD_pos j, hQ_pos]
    have h2Dj_le_sq : 2 * dyadicD j ≤ Real.sqrt N := by linarith only [hDj_le_Q, hQN, hsqrt_pos]
    have hmin_eq : min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊ = ⌊2 * dyadicD j⌋₊ :=
      min_eq_left (Nat.floor_mono h2Dj_le_sq)
    have hP_ub : max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) ≤ Real.sqrt N := by
      refine max_le hC₀_log ?_
      rw [div_le_iff₀ hsqrt_pos]
      calc dyadicD j ^ 2 ≤ Q ^ 2 := hD2_hi
        _ ≤ N := hQ2_le_N
        _ = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
    change ∑ d ∈ Finset.Ioc ⌊dyadicD j⌋₊ (min ⌊2 * dyadicD j⌋₊ ⌊Real.sqrt N⌋₊),
        halfDistCap (N / dyadicD j ^ 2) (α * (d : ℝ) ^ 2) ≤ _
    rw [hmin_eq]
    exact hsieve_applied hD2_lo hD2_hi (le_max_left _ _) hP_ub
  have hD₀_bd : ∑ j ∈ D₀, dyadicPieceSum α N (dyadicD j) ≤
      C_sieve * (3 + 2 * C₀) * (N / Q) * logScale N ^ 5 := by
    by_cases hne : D₀.Nonempty
    · let j₀ : ℕ := D₀.min' hne
      let j₁ : ℕ := D₀.max' hne
      have hj₀_mem := D₀.min'_mem hne
      have hj₁_mem := D₀.max'_mem hne
      have hj₀_S₄ := (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_lo : N / Q ≤ dyadicD j₀ ^ 2 := (Finset.mem_filter.mp hj₀_S₄).2.1
      have hj₁_ub : dyadicD j₁ ^ 2 ≤ C₀ * logScale N * Real.sqrt N :=
        (Finset.mem_filter.mp hj₁_mem).2
      have hj₀_le_j₁ : j₀ ≤ j₁ := D₀.min'_le j₁ hj₁_mem
      have hcard_le : (D₀.card : ℝ) ≤ C₀ * logScale N / 64 := by
        have hsub : D₀ ⊆ Finset.Icc j₀ j₁ := fun j hj ↦
          Finset.mem_Icc.mpr ⟨D₀.min'_le j hj, D₀.le_max' j hj⟩
        have hcard_nat : D₀.card ≤ (j₁ - j₀) + 1 := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        have hpow_le : (4 : ℝ) ^ (j₁ - j₀) ≤ C₀ * logScale N / 64 := by
          have hDj₀_ne : dyadicD j₀ ≠ 0 := (dyadicD_pos j₀).ne'
          have hsq2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
          have hsqrt_div : Real.sqrt N / N = 1 / Real.sqrt N := by
            field_simp [hsqrt_pos.ne', hN_pos.ne']; exact hsq2
          have hQ_sqrt : Q / Real.sqrt N ≤ 1 / 64 :=
            (div_le_iff₀ hsqrt_pos).mpr (by linarith only [hQN])
          calc (4 : ℝ) ^ (j₁ - j₀) = dyadicD j₁ ^ 2 / dyadicD j₀ ^ 2 := by
                rw [dyadicD_sq_sub hj₀_le_j₁]; field_simp [hDj₀_ne]
            _ ≤ (C₀ * logScale N * Real.sqrt N) / (N / Q) :=
                div_le_div₀ (by positivity) hj₁_ub (by positivity) hj₀_lo
            _ = C₀ * logScale N * Q * (Real.sqrt N / N) := by
                field_simp [hQ_pos.ne', hN_pos.ne']
            _ = C₀ * logScale N * (Q / Real.sqrt N) := by
                rw [hsqrt_div]; ring
            _ ≤ C₀ * logScale N * (1 / 64 : ℝ) :=
                mul_le_mul_of_nonneg_left hQ_sqrt (by positivity)
            _ = C₀ * logScale N / 64 := by ring
        have hle4 := nat_add_one_le_four_pow (j₁ - j₀)
        have hcast : (D₀.card : ℝ) ≤ ((j₁ - j₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
        linarith only [hcast, hle4, hpow_le]
      have hterm_D₀ : ∀ j ∈ D₀,
          dyadicPieceSum α N (dyadicD j) ≤ C_sieve * logScale N ^ 4 *
            (2 * (N / Q) / (C₀ * logScale N) +
             (dyadicD j₁ ^ 2 / (C₀ * logScale N)) * (1 / 4 : ℝ) ^ (j₁ - j) +
             (C₀ * logScale N * Q) * (1 / 4 : ℝ) ^ (j - j₀)) := fun j hj ↦ by
        have hj_S₄ := (Finset.mem_filter.mp hj).1
        have hj_ub := (Finset.mem_filter.mp hj).2
        have hP_eq : max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) = C₀ * logScale N :=
          max_eq_left ((div_le_iff₀ hsqrt_pos).mpr hj_ub)
        have hs := hpiece_sieve j hj_S₄
        rw [hP_eq] at hs
        have hCL_pos : 0 < C₀ * logScale N := by positivity
        have h1 : N / (C₀ * logScale N * (r : ℝ)) ≤ (N / Q) / (C₀ * logScale N) := by
          rw [mul_comm (C₀ * logScale N) (r : ℝ), ← div_div]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left hN_pos.le hQ_pos hrQ.le) hCL_pos.le
        have h2 : (r : ℝ) / (C₀ * logScale N) ≤ (N / Q) / (C₀ * logScale N) :=
          div_le_div_of_nonneg_right hrNQ hCL_pos.le
        have h3 : dyadicD j ^ 2 / (C₀ * logScale N) =
            (dyadicD j₁ ^ 2 / (C₀ * logScale N)) * (1 / 4 : ℝ) ^ (j₁ - j) := by
          have hj_le_j₁ : j ≤ j₁ := D₀.le_max' j hj
          have hpow1 : (4 : ℝ) ^ (j₁ - j) * (1 / 4 : ℝ) ^ (j₁ - j) = 1 := by
            rw [← mul_pow]; norm_num
          rw [dyadicD_sq_sub hj_le_j₁]
          field_simp [hCL_pos.ne']
          rw [mul_assoc (dyadicD j ^ 2), hpow1, mul_one]
        have h4 : (C₀ * logScale N) * (N / dyadicD j ^ 2) ≤
            (C₀ * logScale N * Q) * (1 / 4 : ℝ) ^ (j - j₀) := by
          have hj₀_le_j : j₀ ≤ j := D₀.min'_le j hj
          have hDj₀_pos : 0 < dyadicD j₀ ^ 2 := pow_pos (dyadicD_pos j₀) 2
          have hDj₀_ne : dyadicD j₀ ≠ 0 := (dyadicD_pos j₀).ne'
          have hND₀ : N / dyadicD j₀ ^ 2 ≤ Q :=
            (div_le_iff₀ hDj₀_pos).mpr (((div_le_iff₀ hQ_pos).mp hj₀_lo).trans_eq (mul_comm _ _))
          have hpow1 : (4 : ℝ) ^ (j - j₀) * (1 / 4 : ℝ) ^ (j - j₀) = 1 := by
            rw [← mul_pow]; norm_num
          have hrew : (C₀ * logScale N) * (N / dyadicD j ^ 2) =
              (C₀ * logScale N * (N / dyadicD j₀ ^ 2)) * (1 / 4 : ℝ) ^ (j - j₀) := by
            rw [dyadicD_sq_sub hj₀_le_j]; field_simp [hDj₀_ne]
            exact hpow1.symm
          rw [hrew]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hND₀ hCL_pos.le) (by positivity)
        have h12 : N / (C₀ * logScale N * (r : ℝ)) + (r : ℝ) / (C₀ * logScale N) ≤
            2 * (N / Q) / (C₀ * logScale N) := by
          rw [show 2 * (N / Q) / (C₀ * logScale N) =
            (N / Q) / (C₀ * logScale N) + (N / Q) / (C₀ * logScale N) by ring]
          exact add_le_add h1 h2
        refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith only [h12, h3, h4]
      have hsum_terms :
          ∑ j ∈ D₀, (2 * (N / Q) / (C₀ * logScale N) +
              (dyadicD j₁ ^ 2 / (C₀ * logScale N)) * (1 / 4 : ℝ) ^ (j₁ - j) +
              (C₀ * logScale N * Q) * (1 / 4 : ℝ) ^ (j - j₀)) ≤
            (3 + 2 * C₀) * (N / Q) * logScale N := by
        have hCL_pos : 0 < C₀ * logScale N := by positivity
        have hA : ∑ _j ∈ D₀, (2 * (N / Q) / (C₀ * logScale N)) ≤ (N / Q) * logScale N := by
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (D₀.card : ℝ) * (2 * (N / Q) / (C₀ * logScale N))
              ≤ (C₀ * logScale N / 64) * (2 * (N / Q) / (C₀ * logScale N)) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (1 / 32 : ℝ) * (N / Q) := by field_simp [hCL_pos.ne']; ring
            _ ≤ (N / Q) * logScale N := by
                have : 0 ≤ N / Q := by positivity
                nlinarith only [this, hL1]
        have hB : ∑ j ∈ D₀, (dyadicD j₁ ^ 2 / (C₀ * logScale N)) * (1 / 4 : ℝ) ^ (j₁ - j) ≤
            2 * (N / Q) * logScale N := by
          rw [← Finset.mul_sum]
          have hj₁_div : dyadicD j₁ ^ 2 / (C₀ * logScale N) ≤ Real.sqrt N :=
            (div_le_iff₀ hCL_pos).mpr (by linarith only [hj₁_ub])
          calc (dyadicD j₁ ^ 2 / (C₀ * logScale N)) * ∑ j ∈ D₀, (1 / 4 : ℝ) ^ (j₁ - j)
              ≤ Real.sqrt N * 2 :=
                mul_le_mul hj₁_div (sum_quarter_pow_rsub_le D₀ j₁ fun j hj ↦ D₀.le_max' j hj)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity) hsqrt_pos.le
            _ ≤ 2 * (N / Q) := by linarith only [hsqrt_le_NQ]
            _ ≤ 2 * (N / Q) * logScale N :=
                le_mul_of_one_le_right (by positivity) hL1
        have hC : ∑ j ∈ D₀, (C₀ * logScale N * Q) * (1 / 4 : ℝ) ^ (j - j₀) ≤
            2 * C₀ * (N / Q) * logScale N := by
          rw [← Finset.mul_sum]
          calc (C₀ * logScale N * Q) * ∑ j ∈ D₀, (1 / 4 : ℝ) ^ (j - j₀)
              ≤ (C₀ * logScale N * Q) * 2 :=
                mul_le_mul_of_nonneg_left
                  (sum_quarter_pow_sub_le D₀ j₀ fun j hj ↦ D₀.min'_le j hj) (by positivity)
            _ ≤ 2 * C₀ * (N / Q) * logScale N := by
                calc (C₀ * logScale N * Q) * 2 = 2 * C₀ * Q * logScale N := by ring
                  _ ≤ 2 * C₀ * (N / Q) * logScale N := by gcongr
        simp only [Finset.sum_add_distrib]; linarith only [hA, hB, hC]
      calc ∑ j ∈ D₀, dyadicPieceSum α N (dyadicD j)
          ≤ ∑ j ∈ D₀, C_sieve * logScale N ^ 4 * _ := Finset.sum_le_sum hterm_D₀
        _ = C_sieve * logScale N ^ 4 * ∑ j ∈ D₀, _ := by rw [← Finset.mul_sum]
        _ ≤ C_sieve * logScale N ^ 4 * ((3 + 2 * C₀) * (N / Q) * logScale N) :=
            mul_le_mul_of_nonneg_left hsum_terms (by positivity)
        _ = C_sieve * (3 + 2 * C₀) * (N / Q) * logScale N ^ 5 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]; positivity
  have hD₁_bd : ∑ j ∈ D₁, dyadicPieceSum α N (dyadicD j) ≤
      12 * C_sieve * (N / Q) * logScale N ^ 5 := by
    by_cases hne : D₁.Nonempty
    · let j₀ : ℕ := D₁.min' hne
      have hj₀_mem := D₁.min'_mem hne
      have hj₀_S₄ := (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_lo : N / Q ≤ dyadicD j₀ ^ 2 := (Finset.mem_filter.mp hj₀_S₄).2.1
      have hterm_D₁ : ∀ j ∈ D₁,
          dyadicPieceSum α N (dyadicD j) ≤ C_sieve * logScale N ^ 4 *
            ((N * Real.sqrt N / r / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) +
             (r * Real.sqrt N / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) +
             2 * Real.sqrt N) := fun j hj ↦ by
        have hj_S₄ := (Finset.mem_filter.mp hj).1
        have hj_lb := (Finset.mem_filter.mp hj).2
        have hP_eq : max (C₀ * logScale N) (dyadicD j ^ 2 / Real.sqrt N) =
            dyadicD j ^ 2 / Real.sqrt N :=
          max_eq_right ((lt_div_iff₀ hsqrt_pos).mpr hj_lb).le
        have hs := hpiece_sieve j hj_S₄
        rw [hP_eq] at hs
        have hj₀_le_j : j₀ ≤ j := D₁.min'_le j hj
        have hDj_ne : dyadicD j ≠ 0 := (dyadicD_pos j).ne'
        have hDj₀_ne : dyadicD j₀ ≠ 0 := (dyadicD_pos j₀).ne'
        have hpow1 : (4 : ℝ) ^ (j - j₀) * (1 / 4 : ℝ) ^ (j - j₀) = 1 := by
          rw [← mul_pow]; norm_num
        have h1 : N / ((dyadicD j ^ 2 / Real.sqrt N) * (r : ℝ)) =
            (N * Real.sqrt N / r / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) := by
          rw [dyadicD_sq_sub hj₀_le_j]; field_simp [hDj₀_ne, hsqrt_pos.ne', hr_pos.ne']
          exact hpow1.symm
        have h2 : (r : ℝ) / (dyadicD j ^ 2 / Real.sqrt N) =
            (r * Real.sqrt N / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) := by
          rw [dyadicD_sq_sub hj₀_le_j]; field_simp [hDj₀_ne, hsqrt_pos.ne']
          exact hpow1.symm
        have h3 : dyadicD j ^ 2 / (dyadicD j ^ 2 / Real.sqrt N) = Real.sqrt N := by
          field_simp [hDj_ne, hsqrt_pos.ne']
        have h4 : (dyadicD j ^ 2 / Real.sqrt N) * (N / dyadicD j ^ 2) = Real.sqrt N := by
          field_simp [hDj_ne, hsqrt_pos.ne']; exact (Real.sq_sqrt hN_pos.le).symm
        rw [h1, h2, h3, h4] at hs
        linarith only [hs]
      have hsum_terms :
          ∑ j ∈ D₁, ((N * Real.sqrt N / r / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) +
              (r * Real.sqrt N / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) +
              2 * Real.sqrt N) ≤
            12 * (N / Q) * logScale N := by
        have hDj₀_pos : 0 < dyadicD j₀ ^ 2 := pow_pos (dyadicD_pos j₀) 2
        have hND₀ : N / dyadicD j₀ ^ 2 ≤ Q :=
          (div_le_iff₀ hDj₀_pos).mpr (((div_le_iff₀ hQ_pos).mp hj₀_lo).trans_eq (mul_comm _ _))
        have h1_coef : N * Real.sqrt N / r / dyadicD j₀ ^ 2 ≤ Real.sqrt N := by
          rw [show N * Real.sqrt N / (r : ℝ) / dyadicD j₀ ^ 2 =
              Real.sqrt N * ((N / dyadicD j₀ ^ 2) / r) by ring]
          refine mul_le_of_le_one_right hsqrt_pos.le ?_
          exact (div_le_one hr_pos).mpr (hND₀.trans hrQ.le)
        have h2_coef : (r : ℝ) * Real.sqrt N / dyadicD j₀ ^ 2 ≤ Real.sqrt N := by
          rw [show (r : ℝ) * Real.sqrt N / dyadicD j₀ ^ 2 =
              Real.sqrt N * ((r : ℝ) * (N / dyadicD j₀ ^ 2) / N) by
            field_simp [hN_pos.ne']]
          refine mul_le_of_le_one_right hsqrt_pos.le ?_
          rw [div_le_one hN_pos]
          have hrQ_le : (r : ℝ) * Q ≤ N := by
            have := (le_div_iff₀ hQ_pos).mp hrNQ; linarith only [this]
          calc (r : ℝ) * (N / dyadicD j₀ ^ 2) ≤ (r : ℝ) * Q :=
                mul_le_mul_of_nonneg_left hND₀ hr_pos.le
            _ ≤ N := hrQ_le
        have hsum_14 := sum_quarter_pow_sub_le D₁ j₀ fun j hj ↦ D₁.min'_le j hj
        have hA : ∑ j ∈ D₁, (N * Real.sqrt N / r / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) ≤
            2 * (N / Q) * logScale N := by
          rw [← Finset.mul_sum]
          calc (N * Real.sqrt N / r / dyadicD j₀ ^ 2) * ∑ j ∈ D₁, (1 / 4 : ℝ) ^ (j - j₀)
              ≤ Real.sqrt N * 2 :=
                mul_le_mul h1_coef hsum_14 (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  hsqrt_pos.le
            _ ≤ 2 * (N / Q) := by linarith only [hsqrt_le_NQ]
            _ ≤ 2 * (N / Q) * logScale N := le_mul_of_one_le_right (by positivity) hL1
        have hB : ∑ j ∈ D₁, (r * Real.sqrt N / dyadicD j₀ ^ 2) * (1 / 4 : ℝ) ^ (j - j₀) ≤
            2 * (N / Q) * logScale N := by
          rw [← Finset.mul_sum]
          calc (r * Real.sqrt N / dyadicD j₀ ^ 2) * ∑ j ∈ D₁, (1 / 4 : ℝ) ^ (j - j₀)
              ≤ Real.sqrt N * 2 :=
                mul_le_mul h2_coef hsum_14 (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  hsqrt_pos.le
            _ ≤ 2 * (N / Q) := by linarith only [hsqrt_le_NQ]
            _ ≤ 2 * (N / Q) * logScale N := le_mul_of_one_le_right (by positivity) hL1
        have hC : ∑ _j ∈ D₁, 2 * Real.sqrt N ≤ 8 * (N / Q) * logScale N := by
          have hcard_D₁ : (D₁.card : ℝ) ≤ 4 * logScale N := by
            have hsub : D₁ ⊆ Finset.range (J + 1) :=
              (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            have hle : (D₁.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
            linarith only [hle, hJ]
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (D₁.card : ℝ) * (2 * Real.sqrt N)
              ≤ (4 * logScale N) * (2 * (N / Q)) :=
                mul_le_mul hcard_D₁ (by linarith only [hsqrt_le_NQ]) (by positivity) (by positivity)
            _ = 8 * (N / Q) * logScale N := by ring
        simp only [Finset.sum_add_distrib]; linarith only [hA, hB, hC]
      calc ∑ j ∈ D₁, dyadicPieceSum α N (dyadicD j)
          ≤ ∑ j ∈ D₁, C_sieve * logScale N ^ 4 * _ := Finset.sum_le_sum hterm_D₁
        _ = C_sieve * logScale N ^ 4 * ∑ j ∈ D₁, _ := by rw [← Finset.mul_sum]
        _ ≤ C_sieve * logScale N ^ 4 * (12 * (N / Q) * logScale N) :=
            mul_le_mul_of_nonneg_left hsum_terms (by positivity)
        _ = 12 * C_sieve * (N / Q) * logScale N ^ 5 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]; positivity
  rw [hpart]
  linarith only [hD₀_bd, hD₁_bd]

/-! ### Main minor-arc and rational-approximation theorems -/

/-- Pointwise minor-arc approximation bound: there is an absolute constant $C > 0$ such that
whenever $N \ge 2$, $2 \le Q \le N^{1/2} / 64$, and $\alpha = b / r + \beta$ with $(b, r) = 1$,
$Q < r \le N / Q$, and $|\beta| \le Q / (r N)$, one has
$\|S(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_sqfreeExpSum_minor_approx_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ} {b : ℤ} {r : ℕ} {α β : ℝ},
      2 ≤ N → 2 ≤ Q → Q ≤ Real.sqrt N / 64 →
      IsCoprime b (r : ℤ) → Q < (r : ℝ) → (r : ℝ) ≤ N / Q →
      α = (b : ℝ) / r + β → |β| ≤ Q / ((r : ℝ) * N) →
      ‖sqfreeExpSum α N‖ ≤ C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C₀, hC₀, N₀, hN₀, C_sieve, hC_sieve, hsieve⟩ := exists_squareSieve_bound
  obtain ⟨N₁, hN₀_N₁, hN₁2, hN₁_sqrt⟩ := exists_mul_logScale_le_sqrt C₀ (by linarith only [hC₀]) N₀
  let C : ℝ := max N₁ (3522 + C_sieve * (15 + 2 * C₀))
  refine ⟨C, lt_of_lt_of_le (by linarith only [hN₁2]) (le_max_left _ _), ?_⟩
  intro N Q b r α β hN2 hQ2 hQN hcop hrQ hrNQ hα hβ
  have hL1 : 1 ≤ logScale N := one_le_logScale hN2
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
  have hQ_pos : 0 < Q := by linarith only [hQ2]
  have hNQ_nn : 0 ≤ N / Q := div_nonneg (by linarith only [hN2]) hQ_pos.le
  by_cases hN_small : N < N₁
  · have hsqrt_le_N : Real.sqrt N ≤ N :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hN2], by nlinarith only [hN2]⟩
    have hQ_le_N₁ : Q ≤ N₁ := by linarith only [hQN, hsqrt_le_N, hN_small, Real.sqrt_nonneg N]
    calc ‖sqfreeExpSum α N‖ ≤ N := norm_sqfreeExpSum_le α (by linarith only [hN2])
      _ = Q * (N / Q) := by field_simp [hQ_pos.ne']
      _ ≤ N₁ * (N / Q) := mul_le_mul_of_nonneg_right hQ_le_N₁ hNQ_nn
      _ ≤ N₁ * (N / Q) * logScale N ^ 5 := le_mul_of_one_le_right (by positivity) hL5
      _ ≤ C * (N / Q) * logScale N ^ 5 := by
          gcongr; exact le_max_left _ _
  · have hN₁_le : N₁ ≤ N := not_lt.mp hN_small
    have hN₀_le : N₀ ≤ N := hN₀_N₁.trans hN₁_le
    have hC₀_log : C₀ * logScale N ≤ Real.sqrt N := hN₁_sqrt N hN₁_le
    let J : ℕ := Nat.clog 2 ⌊Real.sqrt N⌋₊
    let R : Finset ℕ := Finset.range (J + 1)
    let R₁ : Finset ℕ := R.filter (fun j ↦ Q < dyadicD j)
    let R₂ : Finset ℕ := R.filter (fun j ↦ dyadicD j ^ 2 < Q / 64)
    let R₃ : Finset ℕ := R.filter (fun j ↦ Q / 64 ≤ dyadicD j ^ 2 ∧ dyadicD j ^ 2 < N / Q)
    let R₄ : Finset ℕ := R.filter (fun j ↦ N / Q ≤ dyadicD j ^ 2 ∧ dyadicD j ^ 2 ≤ Q ^ 2)
    have hcov : ∑ j ∈ R, dyadicPieceSum α N (dyadicD j) ≤
        ∑ j ∈ R₁, dyadicPieceSum α N (dyadicD j) +
        ∑ j ∈ R₂, dyadicPieceSum α N (dyadicD j) +
        ∑ j ∈ R₃, dyadicPieceSum α N (dyadicD j) +
        ∑ j ∈ R₄, dyadicPieceSum α N (dyadicD j) := by
      have hsub : R ⊆ R₁ ∪ R₂ ∪ R₃ ∪ R₄ := fun j hj ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, R₁, R₂, R₃, R₄]
        rcases lt_or_ge Q (dyadicD j) with h1 | hleQ
        · exact Or.inl (Or.inl (Or.inl ⟨hj, h1⟩))
        · have hD2_le : dyadicD j ^ 2 ≤ Q ^ 2 := by nlinarith only [hleQ, dyadicD_pos j, hQ_pos]
          rcases lt_or_ge (dyadicD j ^ 2) (Q / 64) with h2 | hge64
          · exact Or.inl (Or.inl (Or.inr ⟨hj, h2⟩))
          · rcases lt_or_ge (dyadicD j ^ 2) (N / Q) with h3 | hgeNQ
            · exact Or.inl (Or.inr ⟨hj, hge64, h3⟩)
            · exact Or.inr ⟨hj, hgeNQ, hD2_le⟩
      have hsum_union : ∀ A B : Finset ℕ,
          ∑ j ∈ A ∪ B, dyadicPieceSum α N (dyadicD j) ≤
            ∑ j ∈ A, dyadicPieceSum α N (dyadicD j) +
              ∑ j ∈ B, dyadicPieceSum α N (dyadicD j) := fun A B ↦ by
        have hsp := Finset.sum_union_inter (s₁ := A) (s₂ := B)
          (f := fun j ↦ dyadicPieceSum α N (dyadicD j))
        have hinter : 0 ≤ ∑ j ∈ A ∩ B, dyadicPieceSum α N (dyadicD j) :=
          Finset.sum_nonneg fun _ _ ↦ dyadicPieceSum_nonneg (by linarith only [hN2]) α
        linarith only [hsp, hinter]
      calc ∑ j ∈ R, dyadicPieceSum α N (dyadicD j)
          ≤ ∑ j ∈ R₁ ∪ R₂ ∪ R₃ ∪ R₄, dyadicPieceSum α N (dyadicD j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ ↦ dyadicPieceSum_nonneg (by linarith only [hN2]) α
        _ ≤ ∑ j ∈ R₁ ∪ R₂ ∪ R₃, dyadicPieceSum α N (dyadicD j) +
              ∑ j ∈ R₄, dyadicPieceSum α N (dyadicD j) := hsum_union _ _
        _ ≤ (∑ j ∈ R₁ ∪ R₂, dyadicPieceSum α N (dyadicD j) +
              ∑ j ∈ R₃, dyadicPieceSum α N (dyadicD j)) +
              ∑ j ∈ R₄, dyadicPieceSum α N (dyadicD j) := by
            gcongr; exact hsum_union _ _
        _ ≤ _ := by
            gcongr; exact hsum_union _ _
    have hJ : ((J + 1 : ℕ) : ℝ) ≤ 4 * logScale N := clog_sqrt_add_one_le_logScale hN2
    have hL2_le_L5 : logScale N ^ 2 ≤ logScale N ^ 5 := by
      have h1 : 1 ≤ logScale N ^ 3 := one_le_pow₀ hL1
      have h2 : 0 ≤ logScale N ^ 2 := by positivity
      calc logScale N ^ 2 = logScale N ^ 2 * 1 := by ring
        _ ≤ logScale N ^ 2 * logScale N ^ 3 := mul_le_mul_of_nonneg_left h1 h2
        _ = logScale N ^ 5 := by ring
    have h1 : ∑ j ∈ R₁, dyadicPieceSum α N (dyadicD j) ≤ 2 * (N / Q) * logScale N ^ 5 :=
      (minor_approx_case1_bound α J hN2 hQ2).trans
        (le_mul_of_one_le_right (by positivity) hL5)
    have h2 : ∑ j ∈ R₂, dyadicPieceSum α N (dyadicD j) ≤ 16 * (N / Q) * logScale N ^ 5 := by
      have hterm : ∑ j ∈ R₂, dyadicPieceSum α N (dyadicD j) ≤
          ∑ _j ∈ R₂, 4 * (N / Q) * logScale N :=
        Finset.sum_le_sum fun j hj ↦
          minor_approx_case2_single_bound hN2 hQ2 hQN hcop hrQ hrNQ hα hβ
            (Finset.mem_filter.mp hj).2
      have hcard : (R₂.card : ℝ) ≤ 4 * logScale N := by
        have : (R₂.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
            (Finset.card_range _)
        linarith only [this, hJ]
      calc ∑ j ∈ R₂, dyadicPieceSum α N (dyadicD j)
          ≤ (R₂.card : ℝ) * (4 * (N / Q) * logScale N) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hterm
        _ ≤ (4 * logScale N) * (4 * (N / Q) * logScale N) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 16 * (N / Q) * logScale N ^ 2 := by ring
        _ ≤ 16 * (N / Q) * logScale N ^ 5 :=
            mul_le_mul_of_nonneg_left hL2_le_L5 (by positivity)
    have h3 : ∑ j ∈ R₃, dyadicPieceSum α N (dyadicD j) ≤ 3504 * (N / Q) * logScale N ^ 5 := by
      have hterm : ∑ j ∈ R₃, dyadicPieceSum α N (dyadicD j) ≤
          ∑ _j ∈ R₃, 876 * (N / Q) * logScale N :=
        Finset.sum_le_sum fun j hj ↦
          minor_approx_case3_single_bound hN2 hQ2 hQN hcop hrQ hrNQ hα hβ
            (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
      have hcard : (R₃.card : ℝ) ≤ 4 * logScale N := by
        have : (R₃.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
            (Finset.card_range _)
        linarith only [this, hJ]
      calc ∑ j ∈ R₃, dyadicPieceSum α N (dyadicD j)
          ≤ (R₃.card : ℝ) * (876 * (N / Q) * logScale N) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hterm
        _ ≤ (4 * logScale N) * (876 * (N / Q) * logScale N) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3504 * (N / Q) * logScale N ^ 2 := by ring
        _ ≤ 3504 * (N / Q) * logScale N ^ 5 :=
            mul_le_mul_of_nonneg_left hL2_le_L5 (by positivity)
    have h4 : ∑ j ∈ R₄, dyadicPieceSum α N (dyadicD j) ≤
        C_sieve * (15 + 2 * C₀) * (N / Q) * logScale N ^ 5 :=
      minor_approx_case4_bound J hC₀ hC_sieve hN2 hC₀_log hJ hQ2 hQN hrQ hrNQ
        (fun hlo hhi hP1 hP2 ↦ hsieve hN₀_le hQ2 hQN hcop hrQ hrNQ hα hβ hlo hhi hP1 hP2)
    have hsum_all := (norm_sqfreeExpSum_le_sum_dyadicPieceSum α hN2).trans hcov
    calc ‖sqfreeExpSum α N‖
        ≤ (3522 + C_sieve * (15 + 2 * C₀)) * (N / Q) * logScale N ^ 5 := by
          linarith only [hsum_all, h1, h2, h3, h4]
      _ ≤ C * (N / Q) * logScale N ^ 5 := by
          gcongr; exact le_max_right _ _

/-- Pointwise minor-arc bound: there is an absolute constant $C > 0$ such that for all
$N \ge 2$, $1 \le Q \le N^{1/2}$, and $\alpha \in \mathfrak{m}(Q)$,
$\|S(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_sqfreeExpSum_minorArcs_pointwise_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ Real.sqrt N →
      ∀ α ∈ minorArcs Q N, ‖sqfreeExpSum α N‖ ≤ C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C₀, hC₀, hprop⟩ := exists_sqfreeExpSum_minor_approx_bound
  let C : ℝ := max 128 (64 * C₀)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro N Q hN2 hQ1 hQN α hα
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hL1 : 1 ≤ logScale N := one_le_logScale hN2
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
  by_cases hQ128 : Q < 128
  · calc ‖sqfreeExpSum α N‖ ≤ N := norm_sqfreeExpSum_le α (by linarith only [hN2])
      _ = Q * (N / Q) := by field_simp [hQ_pos.ne']
      _ ≤ 128 * (N / Q) := mul_le_mul_of_nonneg_right hQ128.le (by positivity)
      _ ≤ 128 * (N / Q) * logScale N ^ 5 := le_mul_of_one_le_right (by positivity) hL5
      _ ≤ C * (N / Q) * logScale N ^ 5 := by
          gcongr; exact le_max_left _ _
  · have hQ_ge : 128 ≤ Q := not_lt.mp hQ128
    let Q₀ : ℝ := Q / 64
    have hQ₀2 : 2 ≤ Q₀ := by dsimp [Q₀]; linarith only [hQ_ge]
    have hQ₀_sqrt : Q₀ ≤ Real.sqrt N / 64 := by dsimp [Q₀]; linarith only [hQN]
    have hsqrt_le_N : Real.sqrt N ≤ N :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hN2], by nlinarith only [hN2]⟩
    have hH1 : 1 ≤ N / Q₀ := by
      rw [one_le_div (by linarith only [hQ₀2])]
      linarith only [hQ₀_sqrt, hsqrt_le_N, Real.sqrt_nonneg N]
    obtain ⟨b, r, hcop, hr1, hrNQ₀, happrox⟩ := exists_coprime_rat_approx α hH1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hdiv_eq : 1 / (N / Q₀) = Q₀ / N := by field_simp [hQ₀2]
    rw [hdiv_eq] at happrox
    have hrQ₀ : Q₀ < (r : ℝ) := by
      by_contra! hr_le
      rw [mem_minorArcs_iff] at hα
      apply hα.2
      refine mem_majorArcs_iff.mpr ⟨hα.1, r, by exact_mod_cast hr1, ?_, b, hcop, ?_⟩
      · dsimp [Q₀] at hr_le; linarith only [hr_le, hQ_ge]
      · exact happrox.trans (div_le_div_of_nonneg_right (by dsimp [Q₀]; linarith only [hQ_ge])
          (by linarith only [hN2]))
    have hβ : |α - (b : ℝ) / r| ≤ Q₀ / ((r : ℝ) * N) := by
      have hrew : α - (b : ℝ) / r = ((r : ℝ) * α - b) / r := by field_simp [hr_pos.ne']
      rw [hrew, abs_div, abs_of_pos hr_pos, div_le_div_iff₀ hr_pos (by positivity)]
      calc |(r : ℝ) * α - b| * ((r : ℝ) * N) ≤ (Q₀ / N) * ((r : ℝ) * N) :=
            mul_le_mul_of_nonneg_right happrox (by positivity)
        _ = Q₀ * (r : ℝ) := by field_simp [(by linarith only [hN2] : N ≠ 0)]
    have hbd := hprop hN2 hQ₀2 hQ₀_sqrt hcop hrQ₀ hrNQ₀
      (by ring : α = (b : ℝ) / r + (α - (b : ℝ) / r)) hβ
    have hNQ₀ : N / Q₀ = 64 * (N / Q) := by dsimp [Q₀]; ring
    rw [hNQ₀] at hbd
    calc ‖sqfreeExpSum α N‖ ≤ (64 * C₀) * (N / Q) * logScale N ^ 5 := by linarith only [hbd]
      _ ≤ C * (N / Q) * logScale N ^ 5 := by gcongr; exact le_max_right _ _

/-- Supremum minor-arc bound: there is an absolute constant $C > 0$ such that for all $N \ge 2$
and $1 \le Q \le N^{1/2}$,
$\sup_{\alpha \in \mathfrak{m}(Q)} \|S(\alpha; N)\| \le C (N / Q) \log(2N)^5$. -/
theorem exists_sqfreeExpSum_minorArcs_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℝ}, 2 ≤ N → 1 ≤ Q → Q ≤ Real.sqrt N →
      sSup ((fun α ↦ ‖sqfreeExpSum α N‖) '' minorArcs Q N) ≤ C * (N / Q) * logScale N ^ 5 := by
  obtain ⟨C, hC, hpt⟩ := exists_sqfreeExpSum_minorArcs_pointwise_bound
  refine ⟨C, hC, fun {N Q} hN2 hQ1 hQN ↦ ?_⟩
  by_cases hne : ((fun α ↦ ‖sqfreeExpSum α N‖) '' minorArcs Q N).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨α, hα, rfl⟩
    exact hpt hN2 hQ1 hQN α hα
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have hL : 0 ≤ logScale N := (logScale_pos (by linarith only [hN2])).le
    positivity

/-- Main rational-approximation bound: there is an absolute constant $C > 0$ such that for all
$N \ge 2$, $\alpha \in \mathbb{R}$, and coprime integers $a \in \mathbb{Z}$, $q \ge 1$ with
$|\alpha - a/q| \le q^{-2}$, one has
$\|S(\alpha; N)\| \le C (N / q + q) \log(2N)^5$. -/
theorem exists_sqfreeExpSum_rat_approx_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ} {α : ℝ} {a : ℤ} {q : ℕ},
      2 ≤ N → 1 ≤ q → IsCoprime a (q : ℤ) → |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖sqfreeExpSum α N‖ ≤ C * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 := by
  obtain ⟨C₀, hC₀, hprop⟩ := exists_sqfreeExpSum_minor_approx_bound
  let C : ℝ := max 128 (64 * C₀)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro N α a q hN2 hq1 hcop happrox
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hN_pos : 0 < N := by linarith only [hN2]
  have hL1 : 1 ≤ logScale N := one_le_logScale hN2
  have hL5 : 1 ≤ logScale N ^ 5 := one_le_pow₀ hL1
  have htriv : ‖sqfreeExpSum α N‖ ≤ N := norm_sqfreeExpSum_le α hN_pos.le
  by_cases hq_gt : N < (q : ℝ)
  · calc ‖sqfreeExpSum α N‖ ≤ N := htriv
      _ ≤ N / (q : ℝ) + (q : ℝ) := by
          have : 0 ≤ N / (q : ℝ) := by positivity
          linarith only [hq_gt, this]
      _ ≤ 128 * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 := by
          have h1 : N / (q : ℝ) + (q : ℝ) ≤ 128 * (N / (q : ℝ) + (q : ℝ)) := by
            have : 0 ≤ N / (q : ℝ) + (q : ℝ) := by positivity
            linarith only [this]
          exact h1.trans (le_mul_of_one_le_right (by positivity) hL5)
      _ ≤ C * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 := by
          gcongr; exact le_max_left _ _
  · let Q : ℝ := min (q : ℝ) (N / (q : ℝ)) / 64
    by_cases hQ2 : Q < 2
    · have hmin_lt : min (q : ℝ) (N / (q : ℝ)) < 128 := by dsimp [Q] at hQ2; linarith only [hQ2]
      have hN_le : N ≤ 128 * (N / (q : ℝ) + (q : ℝ)) := by
        rcases le_total (q : ℝ) (N / (q : ℝ)) with h | h
        · have hq128 : (q : ℝ) < 128 := by rwa [min_eq_left h] at hmin_lt
          have h1 : N ≤ 128 * (N / (q : ℝ)) := by
            rw [show 128 * (N / (q : ℝ)) = (128 / (q : ℝ)) * N by ring]
            exact le_mul_of_one_le_left hN_pos.le ((one_le_div hq_pos).mpr hq128.le)
          linarith only [h1, hq_pos]
        · have hNq128 : N / (q : ℝ) < 128 := by rwa [min_eq_right h] at hmin_lt
          have h1 : N < 128 * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hNq128
          have : 0 ≤ N / (q : ℝ) := by positivity
          linarith only [h1, this]
      calc ‖sqfreeExpSum α N‖ ≤ N := htriv
        _ ≤ 128 * (N / (q : ℝ) + (q : ℝ)) := hN_le
        _ ≤ 128 * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 :=
            le_mul_of_one_le_right (by positivity) hL5
        _ ≤ C * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 := by
            gcongr; exact le_max_left _ _
    · have hQ_ge2 : 2 ≤ Q := not_lt.mp hQ2
      have hQ_sqrt : Q ≤ Real.sqrt N / 64 := by
        have hmin_sq : min (q : ℝ) (N / (q : ℝ)) ^ 2 ≤ N := by
          calc min (q : ℝ) (N / (q : ℝ)) ^ 2
              = min (q : ℝ) (N / (q : ℝ)) * min (q : ℝ) (N / (q : ℝ)) := sq _
            _ ≤ (q : ℝ) * (N / (q : ℝ)) :=
                mul_le_mul (min_le_left _ _) (min_le_right _ _)
                  (le_min hq_pos.le (by positivity)) hq_pos.le
            _ = N := mul_div_cancel₀ N hq_pos.ne'
        have hmin_sqrt : min (q : ℝ) (N / (q : ℝ)) ≤ Real.sqrt N :=
          Real.le_sqrt_of_sq_le hmin_sq
        dsimp [Q]; linarith only [hmin_sqrt]
      have hsqrt_le_N : Real.sqrt N ≤ N :=
        Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith only [hN2]⟩
      have hH1 : 1 ≤ N / Q := by
        rw [one_le_div (by linarith only [hQ_ge2])]
        linarith only [hQ_sqrt, hsqrt_le_N, Real.sqrt_nonneg N]
      obtain ⟨b, r, hcop_br, hr1, hrNQ, happrox_br⟩ := exists_coprime_rat_approx α hH1
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hdiv_eq : 1 / (N / Q) = Q / N := by field_simp [(by linarith only [hQ_ge2] : Q ≠ 0)]
      rw [hdiv_eq] at happrox_br
      have hrQ : Q < (r : ℝ) := by
        by_contra! hr_le
        have hr_le_q : (r : ℝ) ≤ (q : ℝ) / 64 :=
          hr_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        have hQ_le_Nq : Q ≤ (N / (q : ℝ)) / 64 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hdiff_lt : |((a * (r : ℤ) - b * (q : ℤ) : ℤ) : ℝ)| < 1 := by
          have hid : ((a * (r : ℤ) - b * (q : ℤ) : ℤ) : ℝ) =
              (r : ℝ) * ((a : ℝ) - (q : ℝ) * α) + (q : ℝ) * ((r : ℝ) * α - (b : ℝ)) := by
            push_cast; ring
          have ha_bd : |(a : ℝ) - (q : ℝ) * α| ≤ 1 / (q : ℝ) := by
            have hrew : (a : ℝ) - (q : ℝ) * α = -((q : ℝ) * (α - (a : ℝ) / q)) := by
              field_simp [hq_pos.ne']; ring
            rw [hrew, abs_neg, abs_mul, abs_of_pos hq_pos]
            calc (q : ℝ) * |α - (a : ℝ) / q| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left happrox hq_pos.le
              _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
          have h1 : (r : ℝ) * |(a : ℝ) - (q : ℝ) * α| ≤ 1 / 64 := by
            calc (r : ℝ) * |(a : ℝ) - (q : ℝ) * α| ≤ ((q : ℝ) / 64) * (1 / (q : ℝ)) :=
                  mul_le_mul hr_le_q ha_bd (abs_nonneg _) (by positivity)
              _ = 1 / 64 := by field_simp [hq_pos.ne']
          have h2 : (q : ℝ) * |(r : ℝ) * α - (b : ℝ)| ≤ 1 / 64 := by
            calc (q : ℝ) * |(r : ℝ) * α - (b : ℝ)| ≤ (q : ℝ) * (Q / N) :=
                  mul_le_mul_of_nonneg_left happrox_br hq_pos.le
              _ ≤ (q : ℝ) * (((N / (q : ℝ)) / 64) / N) := by gcongr
              _ = 1 / 64 := by field_simp [hq_pos.ne', hN_pos.ne']
          rw [hid]
          calc |(r : ℝ) * ((a : ℝ) - (q : ℝ) * α) + (q : ℝ) * ((r : ℝ) * α - (b : ℝ))|
              ≤ |(r : ℝ) * ((a : ℝ) - (q : ℝ) * α)| + |(q : ℝ) * ((r : ℝ) * α - (b : ℝ))| :=
                abs_add_le _ _
            _ = (r : ℝ) * |(a : ℝ) - (q : ℝ) * α| + (q : ℝ) * |(r : ℝ) * α - (b : ℝ)| := by
                rw [abs_mul, abs_of_pos hr_pos, abs_mul, abs_of_pos hq_pos]
            _ ≤ 1 / 64 + 1 / 64 := add_le_add h1 h2
            _ < 1 := by norm_num
        have hz0 : a * (r : ℤ) - b * (q : ℤ) = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |((a * (r : ℤ) - b * (q : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hne
          linarith only [h1, hdiff_lt]
        have hdvdZ : (q : ℤ) ∣ a * (r : ℤ) := ⟨b, by linarith only [hz0]⟩
        have hqdvd : q ∣ r := Int.natCast_dvd_natCast.mp (hcop.symm.dvd_of_dvd_mul_left hdvdZ)
        have hqr : q ≤ r := Nat.le_of_dvd hr1 hqdvd
        have hqrR : (q : ℝ) ≤ r := by exact_mod_cast hqr
        linarith only [hqrR, hr_le_q, hq_pos]
      have hβ : |α - (b : ℝ) / r| ≤ Q / ((r : ℝ) * N) := by
        have hrew : α - (b : ℝ) / r = ((r : ℝ) * α - b) / r := by field_simp [hr_pos.ne']
        rw [hrew, abs_div, abs_of_pos hr_pos, div_le_div_iff₀ hr_pos (by positivity)]
        calc |(r : ℝ) * α - b| * ((r : ℝ) * N) ≤ (Q / N) * ((r : ℝ) * N) :=
              mul_le_mul_of_nonneg_right happrox_br (by positivity)
          _ = Q * (r : ℝ) := by field_simp [hN_pos.ne']
      have hbd := hprop hN2 hQ_ge2 hQ_sqrt hcop_br hrQ hrNQ
        (by ring : α = (b : ℝ) / r + (α - (b : ℝ) / r)) hβ
      have hNQ_le : N / Q ≤ 64 * (N / (q : ℝ) + (q : ℝ)) := by
        rcases le_total (q : ℝ) (N / (q : ℝ)) with h | h
        · have hQ_eq : Q = (q : ℝ) / 64 := by dsimp [Q]; rw [min_eq_left h]
          rw [hQ_eq, show N / ((q : ℝ) / 64) = 64 * (N / (q : ℝ)) by ring]
          linarith only [hq_pos]
        · have hQ_eq : Q = (N / (q : ℝ)) / 64 := by dsimp [Q]; rw [min_eq_right h]
          rw [hQ_eq, show N / ((N / (q : ℝ)) / 64) = 64 * (q : ℝ) by field_simp [hN_pos.ne']]
          have : 0 ≤ N / (q : ℝ) := by positivity
          linarith only [this]
      calc ‖sqfreeExpSum α N‖ ≤ C₀ * (N / Q) * logScale N ^ 5 := hbd
        _ ≤ C₀ * (64 * (N / (q : ℝ) + (q : ℝ))) * logScale N ^ 5 := by gcongr
        _ = (64 * C₀) * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 := by ring
        _ ≤ C * (N / (q : ℝ) + (q : ℝ)) * logScale N ^ 5 := by
            gcongr; exact le_max_right _ _

/-! ### Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for `exists_sqfreeExpSum_minor_approx_bound` at
$N = 40000$, $Q = 3$, $b = 1$, $r = 4$, $\alpha = 1 / 4$, $\beta = 0$. -/
theorem minor_approx_hyp_witness :
    2 ≤ (40000 : ℝ) ∧ 2 ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ Real.sqrt 40000 / 64 ∧
      IsCoprime (1 : ℤ) ((4 : ℕ) : ℤ) ∧ (3 : ℝ) < (4 : ℕ) ∧
      ((4 : ℕ) : ℝ) ≤ 40000 / 3 ∧ (1 / 4 : ℝ) = (1 : ℤ) / (4 : ℕ) + 0 ∧
      |(0 : ℝ)| ≤ 3 / (((4 : ℕ) : ℝ) * 40000) := by
  refine ⟨by norm_num, by norm_num, ?_, isCoprime_one_left, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have h192 : (192 : ℝ) ≤ Real.sqrt 40000 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h192]

/-- Joint non-vacuity witness for `exists_sqfreeExpSum_minorArcs_pointwise_bound` and
`exists_sqfreeExpSum_minorArcs_bound` at $N = 40000$, $Q = 3$, $\alpha = 1 / 4 \in \mathfrak{m}(3)$.
-/
theorem minorArcs_hyp_witness :
    2 ≤ (40000 : ℝ) ∧ 1 ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ Real.sqrt 40000 ∧
      (1 / 4 : ℝ) ∈ minorArcs 3 40000 := by
  refine ⟨by norm_num, by norm_num, ?_, mem_minorArcs_iff.mpr ⟨by norm_num, ?_⟩⟩
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · intro hmem
    rcases mem_majorArcs_iff.mp hmem with ⟨-, r, hr1, hrQ, b, -, hdist⟩
    have hr1_nat : 1 ≤ r := by exact_mod_cast hr1
    have hr3_nat : r ≤ 3 := by exact_mod_cast hrQ
    have hnum_ne : (r : ℤ) - 4 * b ≠ 0 := by omega
    have hnum_abs : (1 : ℝ) ≤ |(r : ℝ) - 4 * (b : ℝ)| := by
      exact_mod_cast Int.one_le_abs hnum_ne
    have hrew : (r : ℝ) * (1 / 4 : ℝ) - (b : ℝ) = ((r : ℝ) - 4 * (b : ℝ)) / 4 := by ring
    rw [hrew, abs_div, show |(4 : ℝ)| = 4 by norm_num] at hdist
    linarith only [hnum_abs, hdist]

/-- Joint non-vacuity witness for `exists_sqfreeExpSum_rat_approx_bound` at
$N = 40000$, $\alpha = 41 / 32 \notin [0, 1]$, $a = 5$, $q = 4$. -/
theorem rat_approx_hyp_witness :
    2 ≤ (40000 : ℝ) ∧ 1 ≤ (4 : ℕ) ∧ IsCoprime (5 : ℤ) ((4 : ℕ) : ℤ) ∧
      |(41 / 32 : ℝ) - (5 : ℤ) / (4 : ℕ)| ≤ 1 / ((4 : ℕ) : ℝ) ^ 2 :=
  ⟨by norm_num, by norm_num, ⟨1, -1, by norm_num⟩, by norm_num⟩

end Papers.arxiv_2609_03961
