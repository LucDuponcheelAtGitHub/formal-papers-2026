module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Gu, Minh Quang Nguyên, "An explicit
   power-saving bound for Sárközy's Theorem on shifted primes, assuming GRH",
   arXiv:2609.14471, https://arxiv.org/abs/2609.14471. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14471.Defs
public import Papers.arxiv_2609_14471.ShortIntervalReduction

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Data.Nat.Squarefree
import Papers.arxiv_2609_14471.FejerKernel
import Papers.arxiv_2609_14471.MinorArcs

/-!
# Short-Interval Congruence Decomposition and Major-Arc Error Bound (`arXiv:2609.14471`)

This module formalizes the short-interval congruence decomposition,
uniform polylogarithmic bound on $H(q,a)$, boundary counterexample at $t = 1$, and Fejér-weighted
major-arc error sum estimate from Section 5 of Qijun Gu and Minh Quang Nguyễn's conditional
power-saving bound for Sárközy's theorem on shifted primes (`arXiv:2609.14471v4`,
`conditional_paper_v4.tex`, lines 726–772 and 820–822) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14471.shortIntervalH_boundary_counterexample`:
  Counterexample at $t = 1$ showing that `\label{decomp for H(qat)}` requires $t$ in the interior
  range $L + 2 \le t \le N - L$.
- `Papers.arxiv_2609_14471.norm_shortIntervalMainH_le`:
  Uniform bound $\|H(q,a)\| \ll (1 + \log R)^5 (1 + \log Q)^5$.
- `Papers.arxiv_2609_14471.norm_shortIntervalH_sub_mainH_le_of_interior`:
  Interior short-interval congruence decomposition.
- `Papers.arxiv_2609_14471.norm_sum_shortIntervalE_fejerWeight_le`:
  Weighted major-arc error sum estimate $\ll_\varepsilon (q R Q^3 T^3 + N Q^{-2}) N^\varepsilon$.

## Source correspondence

- `conditional_paper_v4.tex`, Section 5 (`\label{sec5}`,
  lines 726–772 and 820–822): `\label{decomp for H(qat)}`.

## Formalization Notes

- In `\label{decomp for H(qat)}` (lines 726–740), the global truncation of $g(n)$ to
  $1 \le n \le N$ means the pointwise asymptotic $H_{q,a}(t) = H(q,a) + E(t)$ holds on the
  interior $L + 2 \le t \le N - L$ (under the paper's reduced-fraction convention $\gcd(a, q) = 1$,
  lines 1410 and 1422), whereas at the boundary $t = 1$ half of $[1 - L, 1 + L]$ vanishes
  (`shortIntervalH_boundary_counterexample`); the $O(L)$ boundary points contribute
  $O_\varepsilon(N^{1+\varepsilon} Q^{-2})$ after summing against $w(t) e(\beta t)$
  (`norm_sum_shortIntervalE_fejerWeight_le`).
-/

public section

namespace Papers.arxiv_2609_14471

open scoped BigOperators

/-! ### Short-interval congruence decomposition -/

private lemma tripleDivisorRho_one_eq (d : ℕ) :
    tripleDivisorRho 1 d =
      if d = 1 then 1 else if d = 2 then 3 else if d = 4 then 3 else if d = 8 then 1 else 0 := by
  by_cases hd8 : d ≤ 8
  · by_cases hd0 : d = 0
    · subst hd0; simp
    · have hcl : max 1 ⌈(1 : ℝ)⌉₊ = 1 := by rw [Nat.ceil_one, max_self]
      have hfl2 : ⌊2 * (1 : ℝ)⌋₊ = 2 :=
        (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      rw [tripleDivisorRho_def, hcl, hfl2]; interval_cases d <;> decide
  · have hr0 : tripleDivisorRho 1 d = 0 := by
      by_contra hne; obtain ⟨_, hle, _⟩ := tripleDivisorRho_support zero_le_one hne
      have hfl8 : ⌊8 * (1 : ℝ) ^ 3⌋₊ = 8 :=
        (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      omega
    rw [hr0]; split_ifs <;> omega

private lemma sieveLambda_two_one_two : sieveLambda 2 1 = 2 ∧ sieveLambda 2 2 = -2 := by
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hm2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  constructor
  · rw [sieveLambda_eq_mu_mul_sum_sq, hfl2, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
      show (Finset.Icc 1 2).filter (1 ∣ ·) = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), show ArithmeticFunction.moebius 1 = 1 by simp, hm2,
      Nat.totient_one, Nat.totient_two]; norm_num
  · rw [sieveLambda_eq_mu_mul_sum_sq, hfl2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
      show (Finset.Icc 1 2).filter (2 ∣ ·) = ({2} : Finset ℕ) by decide,
      Finset.sum_singleton, hm2, Nat.totient_two]; norm_num

private lemma card_Icc_two_filter_dvd_le (M : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (((Finset.Icc 2 M).filter (d ∣ ·)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
  have hcard : ((Finset.Icc 2 M).filter (d ∣ ·)).card ≤ (Finset.Icc 1 (M / d)).card :=
    Finset.card_le_card_of_injOn (· / d)
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) hd, Nat.div_le_div_right hm.1.2⟩))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂; dsimp only at heq
        rw [← Nat.mul_div_cancel' hm₁.2, heq, Nat.mul_div_cancel' hm₂.2])
  rw [show (Finset.Icc 1 (M / d)).card = M / d by rw [Nat.card_Icc]; cases M / d <;> simp] at hcard
  exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le

/-- Boundary counterexample to an unrestricted statement of `\label{decomp for H(qat)}` at
$t = 1 \in [1, N]$: for $R = Q = 2$, $T = 1$, $q = 1$, $a = 0$ ($\gcd(0, 1) = 1$), and every
$N \ge 80$, one has $Q = R = 2 \le N^{1/5}$ while
$\|H_{1,0}(1) - H(1,0)\| \ge 5$, because $g(n) = 0$ on $1 - L \le n \le 1$ zeroes out more than
half of the short interval $[1 - L, 1 + L]$ around $t = 1$. -/
theorem shortIntervalH_boundary_counterexample {N : ℕ} (hN : 80 ≤ N) :
    (2 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧
      5 ≤ ‖shortIntervalH N 2 2 1 1 0 1 - shortIntervalMainH 2 2 1 1 0‖ := by
  refine ⟨?_, ?_⟩
  · have h32 : (2 : ℝ) ^ (5 : ℝ) ≤ N :=
      (show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num).trans_le (by exact_mod_cast (by omega : 32 ≤ N))
    exact (show (2 : ℝ) = ((2 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) by
      rw [← Real.rpow_mul zero_le_two]; norm_num).trans_le
      (Real.rpow_le_rpow (by positivity) h32 (by norm_num))
  · obtain ⟨hsL1, hsL2⟩ := sieveLambda_two_one_two
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    have hfl8 : ⌊8 * (1 : ℝ) ^ 3⌋₊ = 8 :=
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
    have hmain : shortIntervalMainH 2 2 1 1 0 = ((23 / 2 : ℝ) : ℂ) := by
      rw [shortIntervalMainH_def, Finset.filter_true_of_mem (fun _ _ ↦ one_dvd _)]
      let S₇ : Finset (ℕ × ℕ × ℕ) :=
        {(1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 8), (1, 2, 1), (2, 1, 1), (2, 2, 1)}
      have hcrt : crtTripleSet 2 2 1 = (Finset.Icc 1 2 ×ˢ (Finset.Icc 1 2 ×ˢ Finset.Icc 1 8)).filter
          fun p ↦ p.1.Coprime p.2.2 ∧ p.2.1.Coprime p.2.2 ∧ Nat.gcd p.1 p.2.1 ∣ 2 := by
        ext ⟨d₁, d₂, d₃⟩; simp only [mem_crtTripleSet_iff, hfl2, hfl8, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc]; tauto
      have hfilt7 : (crtTripleSet 2 2 1).filter (fun d ↦ tripleDivisorRho 1 d.2.2 ≠ 0) = S₇ := by
        rw [hcrt]; simp_rw [tripleDivisorRho_one_eq]; decide
      rw [show (∑ d ∈ crtTripleSet 2 2 1,
            ((sieveLambda 2 d.1 * sieveLambda 2 d.2.1 * (tripleDivisorRho 1 d.2.2 : ℝ) /
                (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
              CircleMethod.stdExp (((0 : ℤ) : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) /
                ((1 : ℕ) : ℝ))) =
          ((∑ d ∈ S₇, sieveLambda 2 d.1 * sieveLambda 2 d.2.1 * (tripleDivisorRho 1 d.2.2 : ℝ) /
              (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) from by
        rw [← hfilt7, Complex.ofReal_sum]; symm
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_).trans
          (Finset.sum_congr rfl fun d _ ↦ by simp [CircleMethod.stdExp_zero])
        rw [Finset.mem_filter, not_and, Decidable.not_not] at hnot; simp [hnot hd]]
      congr 1; dsimp only [S₇]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [tripleDivisorRho_one_eq, hsL1, hsL2,
        show Nat.lcm 1 (Nat.lcm 1 1) = 1 by decide, show Nat.lcm 1 (Nat.lcm 1 2) = 2 by decide,
        show Nat.lcm 1 (Nat.lcm 1 4) = 4 by decide, show Nat.lcm 1 (Nat.lcm 1 8) = 8 by decide,
        show Nat.lcm 1 (Nat.lcm 2 1) = 2 by decide, show Nat.lcm 2 (Nat.lcm 1 1) = 2 by decide,
        show Nat.lcm 2 (Nat.lcm 2 1) = 2 by decide]; norm_num
    set L : ℕ := shortIntervalL N 2
    have hL20 : 20 ≤ L := Nat.le_floor <| by
      have hN_r : (80 : ℝ) ≤ N := by exact_mod_cast hN
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; linarith
    have hL_hi : L + 1 ≤ N := by
      have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2)).mp
        (Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ 2))
      have hN_r : (80 : ℝ) ≤ N := by exact_mod_cast hN
      have h4 : (L : ℝ) * 4 ≤ N :=
        (show (L : ℝ) * 4 = (⌊(N : ℝ) / (2 : ℝ) ^ 2⌋₊ : ℝ) * (2 : ℝ) ^ 2 by
          dsimp [L]; rw [shortIntervalL_def]; norm_num).trans_le h
      exact Nat.cast_le.mp (show ((L + 1 : ℕ) : ℝ) ≤ N by push_cast; linarith)
    have hHB2_zero : heathBrownLambda 2 0 = 0 := by
      rw [heathBrownLambda_def, hfl2, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        Finset.sum_pair (by decide), ZMod.intRamanujanSum_zero_right,
        ZMod.intRamanujanSum_zero_right, show ArithmeticFunction.moebius 1 = 1 by simp,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_one, Nat.totient_two]
      norm_num
    have hHB2_nz : ∀ {z : ℤ}, z ≠ 0 → heathBrownLambda 2 z = if 2 ∣ z then 0 else 2 :=
      fun {z} hz ↦ by
      rw [heathBrownLambda_eq_sum_divisors_sieveLambda 2 hz]
      have hna0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
      have hsub : ∑ d ∈ z.natAbs.divisors, sieveLambda 2 d =
          ∑ d ∈ z.natAbs.divisors.filter (· ≤ 2), sieveLambda 2 d :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ by
          by_contra hne; exact hnot (Finset.mem_filter.mpr
            ⟨hd, hfl2 ▸ (sieveLambda_support hne).2.1⟩)).symm
      rw [hsub]; by_cases h2z : 2 ∣ z
      · have hset : z.natAbs.divisors.filter (· ≤ 2) = ({1, 2} : Finset ℕ) := by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨⟨hdvd, _⟩, hle⟩ ↦ by
            have := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hna0); omega,
            by rintro (rfl | rfl) <;> simp [hna0, Int.ofNat_dvd_left.mp h2z]⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2z h), hset, Finset.sum_pair (by decide),
          hsL1, hsL2]
        ring
      · have hset : z.natAbs.divisors.filter (· ≤ 2) = ({1} : Finset ℕ) := by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          exact ⟨fun ⟨⟨hdvd, _⟩, hle⟩ ↦ by
            have := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hna0)
            rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
            · rfl
            · exact absurd hdvd (fun hc ↦ h2z ((Int.ofNat_dvd_left (n := 2) (z := z)).mpr hc)),
            fun hd ↦ by subst hd; simp [hna0]⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2z), hset, Finset.sum_singleton, hsL1]
    have hg_le1 : ∀ n : ℤ, n ≤ 1 → proofG N 2 2 1 n = 0 := fun n hn ↦ by
      rcases lt_or_eq_of_le hn with _ | rfl
      · exact proofG_of_not_mem 2 2 1 (by omega)
      · rw [proofG_of_mem 2 2 1 le_rfl (by exact_mod_cast (by omega : 1 ≤ N)),
          show (1 : ℤ) - 1 = 0 by ring, hHB2_zero, zero_mul, zero_mul]
    have hg_m : ∀ m ∈ Finset.Icc 2 (L + 1), proofG N 2 2 1 (m : ℤ) ≤
        (if 2 ∣ m then (16 : ℝ) else 0) + (if 4 ∣ m then 12 else 0) +
          (if 8 ∣ m then 4 else 0) := fun m hm ↦ by
      have hm_mem := Finset.mem_Icc.mp hm
      rw [proofG_of_mem 2 2 1 (by omega) (by exact_mod_cast (by omega : m ≤ N)), Int.natAbs_natCast,
        hHB2_nz (by omega : (m : ℤ) - 1 ≠ 0), hHB2_nz (by omega : (m : ℤ) + 1 ≠ 0)]
      by_cases h2m : 2 ∣ m
      · have hnd1 : ¬((2 : ℤ) ∣ (m : ℤ) - 1) := by rcases h2m with ⟨k, rfl⟩; omega
        have hnd2 : ¬((2 : ℤ) ∣ (m : ℤ) + 1) := by rcases h2m with ⟨k, rfl⟩; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnd2),
          tauFourT_eq_sum_divisors_tripleDivisorRho 1 m, Nat.cast_sum]
        have htau : ∑ x ∈ m.divisors, (tripleDivisorRho 1 x : ℝ) ≤
            4 + (if 4 ∣ m then 3 else 0) + (if 8 ∣ m then 1 else 0) := by
          have hm0 : m ≠ 0 := by omega
          have hstep : ∑ x ∈ m.divisors, (tripleDivisorRho 1 x : ℝ) ≤
              ((if 1 ∈ m.divisors then (1 : ℝ) else 0) +
                (if 2 ∈ m.divisors then 3 else 0) +
                (if 4 ∈ m.divisors then 3 else 0) +
                (if 8 ∈ m.divisors then 1 else 0)) := by
            refine (Finset.sum_le_sum fun x _ ↦ show (tripleDivisorRho 1 x : ℝ) ≤
                (if x = 1 then 1 else 0) + (if x = 2 then 3 else 0) +
                  (if x = 4 then 3 else 0) + (if x = 8 then 1 else 0) by
              rw [tripleDivisorRho_one_eq]; split_ifs <;> norm_num).trans_eq ?_
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
          have h1d : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩
          have h2d : 2 ∈ m.divisors := Nat.mem_divisors.mpr ⟨h2m, hm0⟩
          have h4e : (if 4 ∈ m.divisors then (3 : ℝ) else 0) = if 4 ∣ m then 3 else 0 := by
            by_cases h4 : 4 ∣ m <;> simp [h4, hm0]
          have h8e : (if 8 ∈ m.divisors then (1 : ℝ) else 0) = if 8 ∣ m then 1 else 0 := by
            by_cases h8 : 8 ∣ m <;> simp [h8, hm0]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1d h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2d h), h4e, h8e] at hstep
          linarith
        have h41 : (if 4 ∣ m then (12 : ℝ) else 0) = 4 * (if 4 ∣ m then 3 else 0) := by
          split_ifs <;> norm_num
        have h81 : (if 8 ∣ m then (4 : ℝ) else 0) = 4 * (if 8 ∣ m then 1 else 0) := by
          split_ifs <;> norm_num
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2m h), h41, h81]; linarith
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (2 : ℤ) ∣ (m : ℤ) - 1) h),
          zero_mul, zero_mul]
        positivity
    let hReal : ℝ := (1 / (2 * (L : ℝ) + 1)) * ∑ m ∈ Finset.Icc 2 (L + 1), proofG N 2 2 1 (m : ℤ)
    have hH_eq : shortIntervalH N 2 2 1 1 0 1 = (hReal : ℂ) := by
      rw [shortIntervalH_def]
      simp_rw [show ∀ n : ℤ, CircleMethod.stdExp (((0 : ℤ) : ℝ) * (n : ℝ) / ((1 : ℕ) : ℝ)) = 1
        from fun _ ↦ by simp [CircleMethod.stdExp_zero], mul_one]
      have hfilt : ∑ n ∈ Finset.Icc (1 - (L : ℤ)) (1 + (L : ℤ)), (proofG N 2 2 1 n : ℂ) =
          ∑ n ∈ Finset.Icc (2 : ℤ) (1 + (L : ℤ)), (proofG N 2 2 1 n : ℂ) :=
        (Finset.sum_subset (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega) fun n hn hnot ↦ by
          rw [Finset.mem_Icc] at hn hnot; rw [hg_le1 n (by omega), Complex.ofReal_zero]).symm
      have hbij : ∑ n ∈ Finset.Icc (2 : ℤ) (1 + (L : ℤ)), (proofG N 2 2 1 n : ℂ) =
          ∑ m ∈ Finset.Icc 2 (L + 1), (proofG N 2 2 1 (m : ℤ) : ℂ) :=
        (Finset.sum_nbij (Nat.cast : ℕ → ℤ) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun z hz ↦ by
            rw [Finset.mem_coe, Finset.mem_Icc] at hz; rw [Set.mem_image]
            exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
              Int.toNat_of_nonneg (by omega)⟩) (fun _ _ ↦ rfl)).symm
      change (1 / (2 * (L : ℝ) + 1) : ℂ) * _ = _
      dsimp only [hReal]; rw [hfilt, hbij, Complex.ofReal_mul, Complex.ofReal_sum]; push_cast; rfl
    have hc_dvd (d : ℕ) (v : ℝ) (hd : 1 ≤ d) (hv : 0 ≤ v) :
        (∑ m ∈ Finset.Icc 2 (L + 1), if d ∣ m then v else 0) ≤ v * (((L : ℝ) + 1) / (d : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((card_Icc_two_filter_dvd_le (L + 1) hd).trans_eq (by push_cast; rfl)) hv
    have hsum_le : ∑ m ∈ Finset.Icc 2 (L + 1), proofG N 2 2 1 (m : ℤ) ≤
        (23 / 2 : ℝ) * ((L : ℝ) + 1) := by
      have h0 := Finset.sum_le_sum hg_m; simp only [Finset.sum_add_distrib] at h0
      linarith [hc_dvd 2 16 (by decide) (by norm_num), hc_dvd 4 12 (by decide) (by norm_num),
        hc_dvd 8 4 (by decide) (by norm_num)]
    have hhReal_le6 : hReal ≤ 6 := by
      have hL_r : (20 : ℝ) ≤ L := by exact_mod_cast hL20
      have h2L1_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
      dsimp only [hReal]; rw [one_div_mul_eq_div, div_le_iff₀ h2L1_pos]; linarith
    rw [hH_eq, hmain, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; linarith

private lemma sum_box3_mul (S₁ S₂ S₃ : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℝ) :
    (∑ d₁ ∈ S₁, f₁ d₁) * (∑ d₂ ∈ S₂, f₂ d₂) * (∑ d₃ ∈ S₃, f₃ d₃) =
      ∑ d ∈ S₁ ×ˢ (S₂ ×ˢ S₃), f₁ d.1 * f₂ d.2.1 * f₃ d.2.2 := by
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_abs_sieveLambda_div_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, |sieveLambda X d| / (d : ℝ) ≤ Real.exp 12 * (1 + Real.log X) ^ 4 := by
  have hM1 : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hMX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hX)
  have hterm : ∀ d ∈ Finset.Icc 1 ⌊X⌋₊, |sieveLambda X d| / (d : ℝ) ≤
      ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hsum_nn : 0 ≤ ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [sieveLambda_eq_mu_mul_sum_sq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hd).1; omega)),
      abs_mul, abs_mul, abs_of_nonneg hd_pos.le, abs_of_nonneg hsum_nn,
      mul_assoc, mul_div_cancel_left₀ _ hd_pos.ne']
    exact mul_le_of_le_one_left hsum_nn (abs_moebius_le_one d)
  have hswap : (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
        (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) =
      ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
        (ℓ.divisors.card : ℝ) * ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) := by
    rw [show (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, ∑ ℓ ∈ (Finset.Icc 1 ⌊X⌋₊).filter (d ∣ ·),
          (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) =
        ∑ ℓ ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∣ ℓ),
          (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ) by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    have hf : (Finset.Icc 1 ⌊X⌋₊).filter (· ∣ ℓ) = ℓ.divisors := by
      ext d; rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩, fun ⟨hd, _⟩ ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hd hℓ_mem.1, (Nat.le_of_dvd hℓ_mem.1 hd).trans hℓ_mem.2⟩, hd⟩⟩
    rw [hf, Finset.sum_const, nsmul_eq_mul]
  have hℓ_le : ∀ ℓ ∈ Finset.Icc 1 ⌊X⌋₊,
      (ℓ.divisors.card : ℝ) * ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2 / (ℓ.totient : ℝ)) ≤
        Real.exp 12 * (1 + Real.log X) ^ 2 * ((ℓ.divisors.card : ℝ) ^ 1 / (ℓ : ℝ)) := fun ℓ hℓ ↦ by
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ_mem.1
    have htot_pos : (0 : ℝ) < ℓ.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hℓ_mem.1)
    have hmu : (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or ℓ with h | h | h <;> simp [h]
    have hdt : (ℓ : ℝ) / (ℓ.totient : ℝ) ≤ Real.exp 12 * (1 + Real.log X) ^ 2 :=
      (div_totient_le_exp_log hℓ_mem.1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg ℓ))
          (by linarith [Real.log_le_log hℓ_pos ((Nat.cast_le.mpr hℓ_mem.2).trans hMX)]) 2)
        (Real.exp_pos 12).le)
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmu htot_pos.le)
      (Nat.cast_nonneg _)).trans ?_
    rw [show (ℓ.divisors.card : ℝ) * (1 / (ℓ.totient : ℝ)) =
      ((ℓ : ℝ) / (ℓ.totient : ℝ)) * ((ℓ.divisors.card : ℝ) ^ 1 / (ℓ : ℝ)) by
      field_simp [hℓ_pos.ne', htot_pos.ne']]
    exact mul_le_mul_of_nonneg_right hdt (by positivity)
  have hlogM : (Real.log (⌊X⌋₊ : ℝ) + 1) ^ (2 ^ 1) ≤ (1 + Real.log X) ^ 2 :=
    pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg ⌊X⌋₊])
      (by linarith [Real.log_le_log (Nat.cast_pos.mpr hM1) hMX]) 2
  have hmain := ((Finset.sum_le_sum hterm).trans_eq hswap).trans (Finset.sum_le_sum hℓ_le)
  rw [← Finset.mul_sum] at hmain
  exact hmain.trans ((mul_le_mul_of_nonneg_left
    ((Nat.sum_Icc_card_divisors_pow_div_le hM1 1).trans hlogM)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).trans_eq (by ring))

private lemma sum_tripleDivisorRho_div_le {T : ℝ} (hT : 1 ≤ T) :
    ∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ) ≤ 8 := by
  have hT3_pos : 0 < T ^ 3 := by positivity
  have hterm : ∀ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
      (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ) ≤ (tripleDivisorRho T d₃ : ℝ) / T ^ 3 := fun d₃ _ ↦ by
    by_cases h0 : tripleDivisorRho T d₃ = 0
    · simp [h0]
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hT3_pos
        ((tripleDivisorRho_support (zero_le_one.trans hT) h0).2.2 hT)
  refine ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_div _ _ _).symm).trans ?_
  exact (div_le_div_of_nonneg_right (sum_tripleDivisorRho_le hT) hT3_pos.le).trans_eq
    (by field_simp [hT3_pos.ne'])

/-- Uniform polylogarithmic upper bound on the $t$-independent main term $H(q,a)$:
there exists $C > 0$ such that $\|H(q,a)\| \le C (1 + \log R)^5 (1 + \log Q)^5$ for all
$R, Q, T \ge 1$, $q \in \mathbb{N}$, and $a \in \mathbb{Z}$. -/
theorem norm_shortIntervalMainH_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (R Q T : ℝ), 1 ≤ R → 1 ≤ Q → 1 ≤ T → ∀ (q : ℕ) (a : ℤ),
      ‖shortIntervalMainH R Q T q a‖ ≤ C * (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 := by
  refine ⟨16 * Real.exp 24, by positivity, fun R Q T hR hQ hT q a ↦ ?_⟩
  rw [shortIntervalMainH_def]
  let B := Finset.Icc 1 ⌊R⌋₊ ×ˢ (Finset.Icc 1 ⌊Q⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)
  have hlcm_inv : ∀ d ∈ crtTripleSet R Q T,
      ((Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ))⁻¹ ≤
        2 / ((d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2 : ℝ)) := by
    rintro ⟨d₁, d₂, d₃⟩ hd; rw [mem_crtTripleSet_iff] at hd
    rcases hd with ⟨hd₁, _, hd₂, _, hd₃, _, h13, h23, h12⟩
    have hmul : d₁ * d₂ * d₃ = Nat.gcd d₁ d₂ * Nat.lcm d₁ (Nat.lcm d₂ d₃) := by
      rw [mul_assoc, ← Nat.gcd_mul_lcm d₁ (d₂ * d₃), h13.symm.gcd_mul_right_cancel_right d₂,
        Nat.Coprime.lcm_eq_mul h23]
    have hprod_pos : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) * (d₃ : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hd₁ hd₂) hd₃
    have hlcm_pos : (0 : ℝ) < Nat.lcm d₁ (Nat.lcm d₂ d₃) := by
      have : 0 < d₁ * d₂ * d₃ := Nat.mul_pos (Nat.mul_pos hd₁ hd₂) hd₃
      rw [hmul] at this; exact_mod_cast Nat.pos_of_mul_pos_left this
    rw [inv_eq_one_div, div_le_div_iff₀ hlcm_pos hprod_pos, one_mul]
    exact_mod_cast (hmul ▸ Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) h12) :
      d₁ * d₂ * d₃ ≤ 2 * Nat.lcm d₁ (Nat.lcm d₂ d₃))
  have hfact : ∑ d ∈ B,
      2 * (|sieveLambda R d.1| / (d.1 : ℝ)) * (|sieveLambda Q d.2.1| / (d.2.1 : ℝ)) *
        ((tripleDivisorRho T d.2.2 : ℝ) / (d.2.2 : ℝ)) =
      2 * ((∑ d₁ ∈ Finset.Icc 1 ⌊R⌋₊, |sieveLambda R d₁| / (d₁ : ℝ)) *
        (∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, |sieveLambda Q d₂| / (d₂ : ℝ)) *
        (∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d₃ : ℝ) / (d₃ : ℝ))) := by
    rw [sum_box3_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 := sum_abs_sieveLambda_div_le hR; have h2 := sum_abs_sieveLambda_div_le hQ
  have h3 := sum_tripleDivisorRho_div_le hT
  have hnn2 : 0 ≤ ∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, |sieveLambda Q d₂| / (d₂ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp : Real.exp 12 * Real.exp 12 = Real.exp 24 := by rw [← Real.exp_add]; norm_num
  have hprod : (1 + Real.log R) ^ 4 * (1 + Real.log Q) ^ 4 ≤
      (1 + Real.log R) ^ 5 * (1 + Real.log Q) ^ 5 :=
    mul_le_mul (pow_le_pow_right₀ (by linarith [Real.log_nonneg hR]) (by decide : 4 ≤ 5))
      (pow_le_pow_right₀ (by linarith [Real.log_nonneg hQ]) (by decide : 4 ≤ 5))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hQ)) 4)
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hR)) 5)
  have hsum_le1 : ‖∑ d ∈ (crtTripleSet R Q T).filter
        (fun d ↦ q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)),
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) /
            (Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ))‖ ≤
      ∑ d ∈ crtTripleSet R Q T, 2 * (|sieveLambda R d.1| / (d.1 : ℝ)) *
        (|sieveLambda Q d.2.1| / (d.2.1 : ℝ)) * ((tripleDivisorRho T d.2.2 : ℝ) / (d.2.2 : ℝ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _).trans
      (Finset.sum_le_sum fun ⟨d₁, d₂, d₃⟩ hd ↦ ?_))
    have htr : |(tripleDivisorRho T d₃ : ℝ)| = (tripleDivisorRho T d₃ : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg (tripleDivisorRho T d₃))
    have hlcm : |(Nat.lcm d₁ (Nat.lcm d₂ d₃) : ℝ)| = (Nat.lcm d₁ (Nat.lcm d₂ d₃) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg (Nat.lcm d₁ (Nat.lcm d₂ d₃)))
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_mul, htr, hlcm, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (hlcm_inv ⟨d₁, d₂, d₃⟩ hd) (by positivity)).trans_eq (by ring)
  refine hsum_le1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B)
    fun _ _ _ ↦ by positivity).trans ?_)
  rw [hfact]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h1 h2 hnn2 (by positivity)) h3
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)) zero_le_two).trans ?_
  rw [show 2 * (Real.exp 12 * (1 + Real.log R) ^ 4 * (Real.exp 12 * (1 + Real.log Q) ^ 4) * 8) =
    16 * (Real.exp 12 * Real.exp 12) * ((1 + Real.log R) ^ 4 * (1 + Real.log Q) ^ 4) by ring, hexp]
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)

private lemma filter_Icc_modEq_eq_image_range {A B : ℤ} (hAB : A ≤ B) {D : ℕ} (hD : 1 ≤ D)
    (n₀ : ℤ) :
    ∃ (r c : ℕ), r < D ∧ |(c : ℝ) - (((B - A).toNat + 1 : ℕ) : ℝ) / (D : ℝ)| ≤ 1 ∧
      (Finset.Icc A B).filter (fun n ↦ n ≡ n₀ [ZMOD D]) =
        (Finset.range c).image (fun j : ℕ ↦ A + (r : ℤ) + (j : ℤ) * (D : ℤ)) := by
  set M : ℕ := (B - A).toNat + 1; have hDZ_pos : (0 : ℤ) < D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD; set rZ : ℤ := (n₀ - A) % (D : ℤ)
  have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg _ hDZ_pos.ne'
  have hrZ_lt : rZ < D := Int.emod_lt_of_pos _ hDZ_pos
  set r : ℕ := rZ.toNat; have hr_eq : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
  set c : ℕ := if r < M then (M - 1 - r) / D + 1 else 0
  refine ⟨r, c, by omega, ?_, ?_⟩
  · by_cases hrM : r < M
    · have hc_eq : c = (M - 1 - r) / D + 1 := by simp only [c, hrM, ↓reduceIte]
      have hu1 : D * ((M - 1 - r) / D) ≤ M - 1 - r := Nat.mul_div_le _ D
      have hu2 : M - 1 - r < D * ((M - 1 - r) / D) + D := by
        simpa [Nat.mul_add, mul_one] using Nat.lt_mul_div_succ (M - 1 - r) hD
      have hcD : D * c = D * ((M - 1 - r) / D) + D := by rw [hc_eq, Nat.mul_add, mul_one]
      have hlo : (M : ℝ) ≤ (D : ℝ) * (c : ℝ) + (D : ℝ) := by
        exact_mod_cast (by omega : M ≤ D * c + D)
      have hhi : (D : ℝ) * (c : ℝ) ≤ (M : ℝ) + (D : ℝ) := by
        exact_mod_cast (by omega : D * c ≤ M + D)
      rw [show (c : ℝ) - (M : ℝ) / (D : ℝ) = ((D : ℝ) * (c : ℝ) - (M : ℝ)) / (D : ℝ) by
        field_simp [hD_pos.ne'], abs_div, abs_of_pos hD_pos, div_le_one hD_pos, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [show c = 0 by simp only [c, hrM, ↓reduceIte], Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      exact (div_le_one hD_pos).mpr (by exact_mod_cast (by omega : M ≤ D))
  · ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hnA, hnB⟩, hmod⟩
      have hdm := Int.mul_ediv_add_emod (n - A) (D : ℤ)
      rw [hmod.sub_right A, show (n₀ - A) % (D : ℤ) = (r : ℤ) from hr_eq.symm] at hdm
      set qZ : ℤ := (n - A) / (D : ℤ); set j : ℕ := qZ.toNat
      have hj_eq : (j : ℤ) = qZ := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hDZ_pos.le)
      have hjD_eq : ((j * D : ℕ) : ℤ) = n - A - (r : ℤ) := by
        rw [Nat.cast_mul, hj_eq]; linarith [mul_comm (D : ℤ) qZ]
      have hn_eq : A + (r : ℤ) + (j : ℤ) * (D : ℤ) = n := by
        rw [hj_eq]; linarith [mul_comm (D : ℤ) qZ]
      have hrM : r < M := by omega
      have hc_eq : c = (M - 1 - r) / D + 1 := by simp only [c, hrM, ↓reduceIte]
      exact ⟨j, by have := (Nat.le_div_iff_mul_le hD).mpr (by omega : j * D ≤ M - 1 - r); omega,
        hn_eq⟩
    · rintro ⟨j, hj, rfl⟩; by_cases hrM : r < M
      · have hc_eq : c = (M - 1 - r) / D + 1 := by simp only [c, hrM, ↓reduceIte]
        have hjD : j * D ≤ M - 1 - r := (Nat.le_div_iff_mul_le hD).mp (by omega)
        refine ⟨⟨by omega, by omega⟩, Int.modEq_iff_dvd.mpr ?_⟩
        have hdm := Int.mul_ediv_add_emod (n₀ - A) (D : ℤ)
        rw [show (n₀ - A) % (D : ℤ) = (r : ℤ) from hr_eq.symm] at hdm
        exact ⟨(n₀ - A) / (D : ℤ) - j, by rw [mul_sub]; linarith [mul_comm (j : ℤ) (D : ℤ)]⟩
      · simp only [c, hrM, ↓reduceIte] at hj; omega

private lemma inv_le_distInt_mul_div_of_not_dvd {q D : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (hndvd : ¬(q ∣ D)) :
    1 / (q : ℝ) ≤ Real.distInt ((a : ℝ) * (D : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((a : ℝ) * (D : ℝ) / (q : ℝ)); rw [hm]
  have hne : a * (D : ℤ) - m * (q : ℤ) ≠ 0 := fun h0 ↦ hndvd (Int.ofNat_dvd.mp
    ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm.dvd_of_dvd_mul_left ⟨m, by linarith⟩))
  have hge1 : (1 : ℝ) ≤ |((a * (D : ℤ) - m * (q : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [show (a : ℝ) * (D : ℝ) / (q : ℝ) - (m : ℝ) = ((a * (D : ℤ) - m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)
    by push_cast; field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right hge1 hq_pos.le

private lemma sum_divisors_eq_sum_Icc_if_modEq {n c : ℤ} (hm : n - c ≠ 0) {M : ℕ}
    {f : ℕ → ℝ} (hf : ∀ {d : ℕ}, f d ≠ 0 → 1 ≤ d ∧ d ≤ M) :
    ∑ d ∈ (n - c).natAbs.divisors, f d =
      ∑ d ∈ Finset.Icc 1 M, if n ≡ c [ZMOD d] then f d else 0 := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
  · rw [Finset.mem_filter, Int.modEq_iff_dvd, ← dvd_neg, neg_sub] at hd
    exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hd.2, Int.natAbs_ne_zero.mpr hm⟩
  · rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot; rw [Nat.mem_divisors] at hd
    by_contra hne; exact hnot (hf hne)
      (by rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]; exact Int.ofNat_dvd_left.mpr hd.1)

private lemma proofG_eq_sum_crtTripleSet_of_mem {N : ℕ} {R Q T : ℝ} (hT : 0 ≤ T) {n : ℤ}
    (hn2 : 2 ≤ n) (hnN : n ≤ (N : ℤ)) :
    proofG N R Q T n = ∑ p ∈ crtTripleSet R Q T,
      if n ≡ (crtLcmSol p.1 p.2.1 p.2.2 : ℤ) [ZMOD Nat.lcm p.1 (Nat.lcm p.2.1 p.2.2)] then
        sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ)
      else 0 := by
  let B := Finset.Icc 1 ⌊R⌋₊ ×ˢ (Finset.Icc 1 ⌊Q⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)
  have hR_sum : heathBrownLambda R (n - 1) =
      ∑ d₁ ∈ Finset.Icc 1 ⌊R⌋₊, if n ≡ 1 [ZMOD d₁] then sieveLambda R d₁ else 0 :=
    (heathBrownLambda_eq_sum_divisors_sieveLambda R (by omega)).trans
      (sum_divisors_eq_sum_Icc_if_modEq (by omega)
        fun h ↦ ⟨(sieveLambda_support h).1, (sieveLambda_support h).2.1⟩)
  have hQ_sum : heathBrownLambda Q (n + 1) =
      ∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, if n ≡ -1 [ZMOD d₂] then sieveLambda Q d₂ else 0 := by
    rw [heathBrownLambda_eq_sum_divisors_sieveLambda Q (by omega), show n + 1 = n - (-1) by ring]
    exact sum_divisors_eq_sum_Icc_if_modEq (by omega)
      fun h ↦ ⟨(sieveLambda_support h).1, (sieveLambda_support h).2.1⟩
  have hT_sum : (tauFourT T n.natAbs : ℝ) = ∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊,
      if n ≡ 0 [ZMOD d₃] then (tripleDivisorRho T d₃ : ℝ) else 0 := by
    rw [tauFourT_eq_sum_divisors_tripleDivisorRho T n.natAbs, Nat.cast_sum]
    conv_lhs => rw [show n = n - 0 from (sub_zero n).symm]
    exact sum_divisors_eq_sum_Icc_if_modEq (by omega) fun {d} h ↦ by
      have hs := tripleDivisorRho_support hT (d := d) (by exact_mod_cast h); exact ⟨hs.1, hs.2.1⟩
  rw [proofG_of_mem R Q T (by omega) hnN, mul_right_comm, hR_sum, hQ_sum, hT_sum, sum_box3_mul]
  have hbox_ite : ∑ p ∈ B, (if n ≡ 1 [ZMOD p.1] then sieveLambda R p.1 else 0) *
          (if n ≡ -1 [ZMOD p.2.1] then sieveLambda Q p.2.1 else 0) *
          (if n ≡ 0 [ZMOD p.2.2] then (tripleDivisorRho T p.2.2 : ℝ) else 0) =
      ∑ p ∈ crtTripleSet R Q T, if n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2]
        then sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ) else 0 := by
    have hpt : ∀ p ∈ B, (if n ≡ 1 [ZMOD p.1] then sieveLambda R p.1 else 0) *
          (if n ≡ -1 [ZMOD p.2.1] then sieveLambda Q p.2.1 else 0) *
          (if n ≡ 0 [ZMOD p.2.2] then (tripleDivisorRho T p.2.2 : ℝ) else 0) =
        if n ≡ 1 [ZMOD p.1] ∧ n ≡ -1 [ZMOD p.2.1] ∧ n ≡ 0 [ZMOD p.2.2] then
          sieveLambda R p.1 * sieveLambda Q p.2.1 * (tripleDivisorRho T p.2.2 : ℝ) else 0 :=
      fun p _ ↦ by by_cases h1 : n ≡ 1 [ZMOD p.1] <;> by_cases h2 : n ≡ -1 [ZMOD p.2.1] <;>
        by_cases h3 : n ≡ 0 [ZMOD p.2.2] <;> simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hpt]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun ⟨d₁, d₂, d₃⟩ hp hnot ↦ ?_).symm
    rw [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩; exfalso; apply hnot
    rw [Finset.mem_product, Finset.mem_product] at hp
    have hB1 := Finset.mem_Icc.mp hp.1; have hB2 := Finset.mem_Icc.mp hp.2.1
    have hB3 := Finset.mem_Icc.mp hp.2.2
    have hd1 : (d₁ : ℤ) ∣ n - 1 := by
      rw [Int.modEq_iff_dvd] at h1; simpa [neg_sub] using dvd_neg.mpr h1
    have hd2 : (d₂ : ℤ) ∣ n + 1 := by
      rw [Int.modEq_iff_dvd, show (-1 : ℤ) - n = -(n + 1) by ring, dvd_neg] at h2; exact h2
    have hd3 : (d₃ : ℤ) ∣ n := by rw [Int.modEq_iff_dvd, zero_sub, dvd_neg] at h3; exact h3
    exact mem_crtTripleSet_iff.mpr ⟨hB1.1, hB1.2, hB2.1, hB2.2, hB3.1, hB3.2,
      Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp <| by
        simpa using dvd_sub ((Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ d₃)).trans hd3)
          ((Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ d₃)).trans hd1)),
      Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp <| by
        simpa using dvd_sub ((Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₂ d₃)).trans hd2)
          ((Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₂ d₃)).trans hd3)),
      Int.ofNat_dvd.mp <| by
        simpa [show (n + 1) - (n - 1) = 2 by ring] using dvd_sub
          ((Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ d₂)).trans hd2)
          ((Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ d₂)).trans hd1)⟩
  change ∑ p ∈ B, _ = _; rw [hbox_ite]; refine Finset.sum_congr rfl fun ⟨d₁, d₂, d₃⟩ hp ↦ ?_
  rw [mem_crtTripleSet_iff] at hp
  obtain ⟨_, hiff⟩ := crtLcmSol_spec hp.1 hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2
  by_cases hc : n ≡ 1 [ZMOD d₁] ∧ n ≡ -1 [ZMOD d₂] ∧ n ≡ 0 [ZMOD d₃]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ((hiff n).mp hc) h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
      ite_eq_right_iff.mpr (fun h ↦ absurd ((hiff n).mpr h) hc)]

private lemma norm_avg_stdExp_filter_sub_le {L : ℕ} {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hcop : Int.gcd a q = 1) (t : ℤ) {d₁ d₂ d₃ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hd₃ : 1 ≤ d₃) :
    ‖(1 / (2 * (L : ℝ) + 1) : ℂ) * ∑ n ∈ (Finset.Icc (t - (L : ℤ)) (t + (L : ℤ))).filter
          (fun n ↦ n ≡ (crtLcmSol d₁ d₂ d₃ : ℤ) [ZMOD Nat.lcm d₁ (Nat.lcm d₂ d₃)]),
          CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) -
      if q ∣ Nat.lcm d₁ (Nat.lcm d₂ d₃) then ((Nat.lcm d₁ (Nat.lcm d₂ d₃) : ℂ))⁻¹ *
        CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d₁ d₂ d₃ : ℝ) / (q : ℝ))
      else 0‖ ≤ (q : ℝ) / (2 * (L : ℝ) + 1) := by
  set D : ℕ := Nat.lcm d₁ (Nat.lcm d₂ d₃); set n₀ : ℕ := crtLcmSol d₁ d₂ d₃
  have h2L1_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans_le hq_ge1
  have hD_pos_nat : 1 ≤ D := Nat.lcm_pos hd₁ (Nat.lcm_pos hd₂ hd₃)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos_nat
  obtain ⟨r, c, _, hc_card, hS_eq⟩ :=
    filter_Icc_modEq_eq_image_range (by omega : t - (L : ℤ) ≤ t + (L : ℤ)) hD_pos_nat (n₀ : ℤ)
  rw [show (((t + (L : ℤ) - (t - (L : ℤ))).toNat + 1 : ℕ) : ℝ) = 2 * (L : ℝ) + 1 by
    rw [show (t + (L : ℤ) - (t - (L : ℤ))).toNat + 1 = 2 * L + 1 by omega]
    push_cast; ring] at hc_card
  have hinj : Function.Injective (fun j : ℕ ↦ t - (L : ℤ) + (r : ℤ) + (j : ℤ) * (D : ℤ)) :=
    fun j₁ j₂ h ↦ by
      dsimp only at h
      rcases mul_eq_zero.mp (by linarith : ((j₁ : ℤ) - j₂) * (D : ℤ) = 0) with _ | _ <;> omega
  by_cases hqd : q ∣ D
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqd h)]
    have hconst : ∀ n ∈ (Finset.Icc (t - (L : ℤ)) (t + (L : ℤ))).filter
        (fun n ↦ n ≡ (n₀ : ℤ) [ZMOD D]),
        CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) =
          CircleMethod.stdExp ((a : ℝ) * (n₀ : ℝ) / (q : ℝ)) := fun n hn ↦ by
      rcases (Int.ofNat_dvd.mpr hqd).trans
        (Int.modEq_iff_dvd.mp (Finset.mem_filter.mp hn).2.symm) with ⟨m, hm⟩
      have hn_eq : (n : ℝ) = (n₀ : ℝ) + (m : ℝ) * (q : ℝ) := by
        exact_mod_cast (by linarith : n = (n₀ : ℤ) + m * (q : ℤ))
      rw [hn_eq, show (a : ℝ) * ((n₀ : ℝ) + (m : ℝ) * (q : ℝ)) / (q : ℝ) =
        (a : ℝ) * (n₀ : ℝ) / (q : ℝ) + ((a * m : ℤ) : ℝ) by push_cast; field_simp [hq_pos.ne'],
        CircleMethod.stdExp_add_intCast]
    have hcard_S : ((Finset.Icc (t - (L : ℤ)) (t + (L : ℤ))).filter
        (fun n ↦ n ≡ (n₀ : ℤ) [ZMOD D])).card = c := by
      rw [hS_eq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_S, nsmul_eq_mul,
      show (1 / (2 * (L : ℝ) + 1) : ℂ) * ((c : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (n₀ : ℝ) / (q : ℝ))) -
        ((D : ℂ))⁻¹ * CircleMethod.stdExp ((a : ℝ) * (n₀ : ℝ) / (q : ℝ)) =
        (((c : ℝ) / (2 * (L : ℝ) + 1) - 1 / (D : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((a : ℝ) * (n₀ : ℝ) / (q : ℝ)) by push_cast; ring,
      norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      show (c : ℝ) / (2 * (L : ℝ) + 1) - 1 / (D : ℝ) =
        ((c : ℝ) - (2 * (L : ℝ) + 1) / (D : ℝ)) / (2 * (L : ℝ) + 1) by
        field_simp [h2L1_pos.ne', hD_pos.ne'], abs_div, abs_of_pos h2L1_pos]
    exact div_le_div_of_nonneg_right (hc_card.trans hq_ge1) h2L1_pos.le
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqd), sub_zero, norm_mul,
      norm_one_div_two_mul_add_one, hS_eq, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hfac : ∑ j ∈ Finset.range c, CircleMethod.stdExp ((a : ℝ) *
          ((t - (L : ℤ) + (r : ℤ) + (j : ℤ) * (D : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        CircleMethod.stdExp ((a : ℝ) * ((t - (L : ℤ) + (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) *
          ∑ z ∈ Finset.Ioc (-1 : ℤ) ((c : ℤ) - 1),
            CircleMethod.stdExp ((z : ℝ) * ((a : ℝ) * (D : ℝ) / (q : ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun z hz ↦ by
          rw [Finset.mem_coe, Finset.mem_Ioc] at hz; rw [Set.mem_image]
          exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            Int.toNat_of_nonneg (by omega)⟩)
        (fun j _ ↦ by rw [← CircleMethod.stdExp_add]; congr 1; push_cast; field_simp [hq_pos.ne'])
    rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]
    have hdist := inv_le_distInt_mul_div_of_not_dvd hq hcop hqd
    have hcap : ‖∑ z ∈ Finset.Ioc (-1 : ℤ) ((c : ℤ) - 1),
        CircleMethod.stdExp ((z : ℝ) * ((a : ℝ) * (D : ℝ) / (q : ℝ)))‖ ≤ (q : ℝ) :=
      (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega) _).trans
        ((Real.expSumCap_le_inv_distInt ((by positivity : 0 < 1 / (q : ℝ)).trans_le hdist)).trans
          (by simpa using inv_anti₀ (by positivity : 0 < 1 / (q : ℝ)) hdist))
    exact (mul_le_mul_of_nonneg_left hcap (by positivity)).trans_eq (one_div_mul_eq_div _ _)

/-- Interior short-interval decomposition:
there exists $C > 0$ such that for all $R, Q, T \ge 1$ with $L = \lfloor N / Q^2 \rfloor_+ \ge 1$,
every reduced rational $a/q$ ($q \ge 1$, $\gcd(a, q) = 1$), and every interior center
$L + 2 \le t \le N - L$,
$\|H_{q,a}(t) - H(q,a)\| \le C q \frac{Q R T^3}{L} (1 + \log R)^4 (1 + \log Q)^4$. -/
theorem norm_shortIntervalH_sub_mainH_le_of_interior :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R Q T : ℝ),
      1 ≤ R → 1 ≤ Q → 1 ≤ T → 1 ≤ shortIntervalL N Q →
      ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ), Int.gcd a q = 1 →
      ∀ (t : ℤ), (shortIntervalL N Q : ℤ) + 2 ≤ t → t ≤ (N : ℤ) - (shortIntervalL N Q : ℤ) →
      ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖ ≤
        C * (q : ℝ) * (Q * R * T ^ 3 / (shortIntervalL N Q : ℝ)) *
          (1 + Real.log R) ^ 4 * (1 + Real.log Q) ^ 4 := by
  refine ⟨4 * Real.exp 48, by positivity, fun N R Q T hR hQ hT hL1 q hq a hcop t ht_lo ht_hi ↦ ?_⟩
  set L : ℕ := shortIntervalL N Q; have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let I : Finset ℤ := Finset.Icc (t - (L : ℤ)) (t + (L : ℤ))
  have hexpH : shortIntervalH N R Q T q a t = ∑ d ∈ crtTripleSet R Q T,
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) : ℝ) : ℂ) *
          ((1 / (2 * (L : ℝ) + 1) : ℂ) * ∑ n ∈ I.filter (fun n ↦
              n ≡ (crtLcmSol d.1 d.2.1 d.2.2 : ℤ) [ZMOD Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)]),
            CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
    rw [shortIntervalH_def]
    have hpt : ∀ n ∈ I, (proofG N R Q T n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) =
        ∑ d ∈ crtTripleSet R Q T,
          if n ≡ (crtLcmSol d.1 d.2.1 d.2.2 : ℤ) [ZMOD Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)] then
            ((sieveLambda R d.1 * sieveLambda Q d.2.1 *
                (tripleDivisorRho T d.2.2 : ℝ) : ℝ) : ℂ) *
              CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) else 0 := fun n hn ↦ by
      have hn' := Finset.mem_Icc.mp hn
      rw [proofG_eq_sum_crtTripleSet_of_mem (zero_le_one.trans hT) (by omega) (by omega),
        Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [← Finset.sum_filter]; simp_rw [Finset.mul_sum]
    change ∑ x ∈ _, ((1 / (2 * (L : ℝ) + 1) : ℂ) * _) = _
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexpM : shortIntervalMainH R Q T q a = ∑ d ∈ crtTripleSet R Q T,
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) : ℝ) : ℂ) *
          if q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) then
            ((Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℂ))⁻¹ *
              CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ)) else 0 := by
    rw [shortIntervalMainH_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> [(push_cast; ring); simp]
  rw [hexpH, hexpM, ← Finset.sum_sub_distrib]
  have hd_bound : ∀ d ∈ crtTripleSet R Q T,
      ‖((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) : ℝ) : ℂ) *
          ((1 / (2 * (L : ℝ) + 1) : ℂ) * ∑ n ∈ I.filter (fun n ↦
              n ≡ (crtLcmSol d.1 d.2.1 d.2.2 : ℤ) [ZMOD Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2)]),
            CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))) -
        ((sieveLambda R d.1 * sieveLambda Q d.2.1 * (tripleDivisorRho T d.2.2 : ℝ) : ℝ) : ℂ) *
          if q ∣ Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) then
            ((Nat.lcm d.1 (Nat.lcm d.2.1 d.2.2) : ℂ))⁻¹ *
              CircleMethod.stdExp ((a : ℝ) * (crtLcmSol d.1 d.2.1 d.2.2 : ℝ) / (q : ℝ))
          else 0‖ ≤ (|sieveLambda R d.1| * |sieveLambda Q d.2.1| * (tripleDivisorRho T d.2.2 : ℝ)) *
          ((q : ℝ) / (2 * (L : ℝ) + 1)) := by
    rintro ⟨d₁, d₂, d₃⟩ hd; rw [mem_crtTripleSet_iff] at hd
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      show |(tripleDivisorRho T d₃ : ℝ)| = (tripleDivisorRho T d₃ : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (norm_avg_stdExp_filter_sub_le hq hcop t hd.1 hd.2.2.1 hd.2.2.2.2.1) (by positivity)
  let B := Finset.Icc 1 ⌊R⌋₊ ×ˢ (Finset.Icc 1 ⌊Q⌋₊ ×ˢ Finset.Icc 1 ⌊8 * T ^ 3⌋₊)
  have hfactB : ∑ d ∈ B, (|sieveLambda R d.1| * |sieveLambda Q d.2.1| *
        (tripleDivisorRho T d.2.2 : ℝ)) * ((q : ℝ) / (2 * (L : ℝ) + 1)) =
      ((q : ℝ) / (2 * (L : ℝ) + 1)) * ((∑ d₁ ∈ Finset.Icc 1 ⌊R⌋₊, |sieveLambda R d₁|) *
        (∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, |sieveLambda Q d₂|) *
        (∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d₃ : ℝ))) := by
    rw [sum_box3_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hqL : (q : ℝ) / (2 * (L : ℝ) + 1) ≤ (q : ℝ) / (2 * (L : ℝ)) :=
    div_le_div_of_nonneg_left hq_pos.le (by positivity) (by linarith)
  have h1 := sum_abs_sieveLambda_le hR; have h2 := sum_abs_sieveLambda_le hQ
  have h3 := sum_tripleDivisorRho_le hT
  have hnn2 : 0 ≤ ∑ d₂ ∈ Finset.Icc 1 ⌊Q⌋₊, |sieveLambda Q d₂| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnn3 : 0 ≤ ∑ d₃ ∈ Finset.Icc 1 ⌊8 * T ^ 3⌋₊, (tripleDivisorRho T d₃ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine (((norm_sum_le _ _).trans (Finset.sum_le_sum hd_bound)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B)
      fun _ _ _ ↦ by positivity)).trans ?_
  rw [hfactB]
  refine (mul_le_mul hqL (mul_le_mul (mul_le_mul h1 h2 hnn2 (by positivity)) h3 hnn3
    (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [show Real.exp 48 = Real.exp 24 * Real.exp 24 by rw [← Real.exp_add]; norm_num]
  field_simp [hL_pos.ne']; ring

/-- Full Fejér-weighted major-arc error sum bound (`\label{sec5}`, line 821):
for every $\varepsilon > 0$ there exists $C > 0$ such that under $N \ge 1$, $1 \le Q$,
$Q^2 \le N$, $1 \le R \le N$, $1 \le T$, $(1 < T \lor R Q^2 \le N)$, $q \ge 1$, and
$\gcd(a, q) = 1$,
$\bigl\|\sum_{1 \le t \le N} (H_{q,a}(t) - H(q,a))\,w(t)\,e(\beta t)\bigr\|
\le C (q R Q^3 T^3 + N Q^{-2}) N^\varepsilon$. -/
theorem norm_sum_shortIntervalE_fejerWeight_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (R Q T : ℝ),
      1 ≤ Q → Q ^ 2 ≤ (N : ℝ) → 1 ≤ R → R ≤ (N : ℝ) → 1 ≤ T →
      (1 < T ∨ R * Q ^ 2 ≤ (N : ℝ)) →
      ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ), Int.gcd a q = 1 → ∀ (β : ℝ),
      ‖∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a) *
            (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))‖ ≤
        C * ((q : ℝ) * R * Q ^ 3 * T ^ 3 + (N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε := by
  obtain ⟨C_int, hC_int, hint_le⟩ := norm_shortIntervalH_sub_mainH_le_of_interior
  obtain ⟨C_main, hC_main, hmain_le⟩ := norm_shortIntervalMainH_le
  obtain ⟨C_g, hC_g, hg_le⟩ := abs_proofG_le_of_two_le hε
  let C_log8 : ℝ := (1 + ((2 * 4 : ℕ) + 1 : ℝ) / ε) ^ (2 * 4)
  let C_log10 : ℝ := (1 + ((2 * 5 : ℕ) + 1 : ℝ) / ε) ^ (2 * 5)
  let C_one : ℝ := 3 * Real.exp 12 * (1 + ((4 : ℕ) + 1 : ℝ) / ε) ^ 4
  let C_A : ℝ := 2 * C_int * C_log8
  let C_B : ℝ := 2 * C_one + 3 * (C_g + C_main * C_log10)
  refine ⟨max C_A C_B, by positivity, fun N hN R Q T hQ hQ2N hR hRN hT hTR q hq a hcop β ↦ ?_⟩
  set L : ℕ := shortIntervalL N Q; have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQN : Q ≤ (N : ℝ) := ((le_mul_of_one_le_right hQ_pos.le hQ).trans_eq (sq Q).symm).trans hQ2N
  have hL1 : 1 ≤ L := by
    dsimp [L]; rw [shortIntervalL_def]
    exact Nat.floor_pos.mpr ((one_le_div (sq_pos_of_pos hQ_pos)).mpr hQ2N)
  have h2L1_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hL_lo : (N : ℝ) / (2 * Q ^ 2) ≤ (L : ℝ) := by
    have hlt : (N : ℝ) < ((L : ℝ) + 1) * Q ^ 2 := by
      rw [← div_lt_iff₀ (sq_pos_of_pos hQ_pos)]
      dsimp [L]; rw [shortIntervalL_def]
      exact Nat.lt_floor_add_one _
    have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hQ_pos]
  have hL_hi : (L : ℝ) ≤ (N : ℝ) * Q ^ (-2 : ℝ) := by
    dsimp [L]; rw [shortIntervalL_def]
    exact (Nat.floor_le (by positivity)).trans_eq (by
      rw [div_eq_mul_inv, Real.rpow_neg hQ_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  let IntSet := (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun t ↦ (L : ℤ) + 2 ≤ t ∧ t ≤ (N : ℤ) - (L : ℤ)
  let BdySet := (Finset.Icc (1 : ℤ) (N : ℤ)).filter
    fun t ↦ ¬((L : ℤ) + 2 ≤ t ∧ t ≤ (N : ℤ) - (L : ℤ))
  have hpart : (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖) =
      (∑ t ∈ IntSet, ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖) +
      (∑ t ∈ BdySet, ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hint_sum : ∑ t ∈ IntSet, ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖ ≤
      C_A * ((q : ℝ) * R * Q ^ 3 * T ^ 3) * (N : ℝ) ^ ε := by
    have hcard_int : (IntSet.card : ℝ) ≤ N := by
      have hsub := Finset.card_filter_le (Finset.Icc (1 : ℤ) (N : ℤ))
        (fun t ↦ (L : ℤ) + 2 ≤ t ∧ t ≤ (N : ℤ) - (L : ℤ))
      dsimp only [IntSet]
      rw [Int.card_Icc, show ((N : ℤ) + 1 - 1).toNat = N by omega] at hsub
      exact_mod_cast hsub
    have hlog8 := prod_one_add_log_pow_le_rpow 4 hε hR hRN hQ hQN
    have hdivL : Q * R * T ^ 3 / (L : ℝ) ≤ 2 * R * Q ^ 3 * T ^ 3 / (N : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hL_lo).trans_eq
        (by field_simp [hN_pos.ne', hQ_pos.ne'])
    have hterm : ∀ t ∈ IntSet, ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖ ≤
        C_int * (q : ℝ) * (2 * R * Q ^ 3 * T ^ 3 / (N : ℝ)) * (C_log8 * (N : ℝ) ^ ε) := by
      intro t ht; have ht' := (Finset.mem_filter.mp ht).2
      refine (hint_le N R Q T hR hQ hT hL1 q hq a hcop t ht'.1 ht'.2).trans ?_
      rw [mul_assoc (C_int * (q : ℝ) * (Q * R * T ^ 3 / (L : ℝ)))]; gcongr
    refine ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard_int (by positivity)).trans_eq ?_)
    dsimp [C_A]; field_simp [hN_pos.ne']
  have hbdy_sum : ∑ t ∈ BdySet, ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖ ≤
      C_B * ((N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε := by
    have hcard_bdy : (BdySet.card : ℝ) ≤ 3 * (L : ℝ) := by
      have hsub : BdySet ⊆ Finset.Icc (1 : ℤ) ((L : ℤ) + 1) ∪
          Finset.Icc ((N : ℤ) - (L : ℤ) + 1) (N : ℤ) := fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at ht
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Int.card_Icc, Int.card_Icc, show ((L : ℤ) + 1 + 1 - 1).toNat = L + 1 by omega,
        show ((N : ℤ) + 1 - ((N : ℤ) - (L : ℤ) + 1)).toNat = L by omega] at hc
      exact_mod_cast (by omega : BdySet.card ≤ 3 * L)
    have hmain_N : ‖shortIntervalMainH R Q T q a‖ ≤ C_main * C_log10 * (N : ℝ) ^ ε :=
      (hmain_le R Q T hR hQ hT q a).trans <| by
        rw [mul_assoc C_main]
        exact (mul_le_mul_of_nonneg_left (prod_one_add_log_pow_le_rpow 5 hε hR hRN hQ hQN)
          hC_main.le).trans_eq (by ring)
    have hH_t : ∀ t : ℤ, ‖shortIntervalH N R Q T q a t‖ ≤
        |proofG N R Q T 1| / (2 * (L : ℝ) + 1) + C_g * (N : ℝ) ^ ε := fun t ↦ by
      rw [shortIntervalH_def, norm_mul, norm_one_div_two_mul_add_one]
      have hpt : ∀ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
          ‖(proofG N R Q T n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤
            (if n = 1 then |proofG N R Q T 1| else 0) + C_g * (N : ℝ) ^ ε := fun n _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
        by_cases hn1 : n = 1
        · subst hn1; simp only [↓reduceIte]
          linarith [mul_nonneg hC_g.le (Real.rpow_nonneg hN_pos.le ε)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), zero_add]
          by_cases hmem : 1 ≤ n ∧ n ≤ (N : ℤ)
          · exact hg_le N R Q T hR hRN hQ hQN n (by omega) hmem.2
          · rw [proofG_of_not_mem R Q T hmem, abs_zero]; positivity
      have h1_le : ∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
          (if n = 1 then |proofG N R Q T 1| else 0) ≤ |proofG N R Q T 1| := by
        rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact abs_nonneg _]
      have hsum_I : ∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
            ‖(proofG N R Q T n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤
          |proofG N R Q T 1| + (2 * (L : ℝ) + 1) * (C_g * (N : ℝ) ^ ε) := by
        have h1 := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          card_Icc_int_two_mul_add_one] at h1
        linarith
      change (1 / (2 * (L : ℝ) + 1)) * ‖∑ n ∈ Finset.Icc (t - (L : ℤ)) (t + (L : ℤ)),
        (proofG N R Q T n : ℂ) * CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤ _
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_I) (by positivity)).trans_eq
        (by field_simp [h2L1_pos.ne'])
    have hone_bound := abs_proofG_one_le_mul_rpow_inv_sq hε hN hR hQ hQN hTR
    have hratio : 3 * (L : ℝ) * (|proofG N R Q T 1| / (2 * (L : ℝ) + 1)) ≤ 2 * |proofG N R Q T 1| :=
      (show 3 * (L : ℝ) * (|proofG N R Q T 1| / (2 * (L : ℝ) + 1)) =
        (3 * (L : ℝ) / (2 * (L : ℝ) + 1)) * |proofG N R Q T 1| by ring).trans_le
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ h2L1_pos).mpr (by linarith)) (abs_nonneg _))
    have hbdy_pt : ∀ t ∈ BdySet,
        ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖ ≤
          |proofG N R Q T 1| / (2 * (L : ℝ) + 1) + (C_g + C_main * C_log10) * (N : ℝ) ^ ε :=
      fun t _ ↦ (norm_sub_le _ _).trans (by linarith [hH_t t, hmain_N])
    refine ((Finset.sum_le_sum hbdy_pt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
    refine (mul_le_mul_of_nonneg_right hcard_bdy (by positivity)).trans ?_; rw [mul_add]
    have hterm1 : 3 * (L : ℝ) * (|proofG N R Q T 1| / (2 * (L : ℝ) + 1)) ≤
        2 * (C_one * ((N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε) :=
      hratio.trans (mul_le_mul_of_nonneg_left hone_bound zero_le_two)
    have hterm2 : 3 * (L : ℝ) * ((C_g + C_main * C_log10) * (N : ℝ) ^ ε) ≤
        3 * ((N : ℝ) * Q ^ (-2 : ℝ)) * ((C_g + C_main * C_log10) * (N : ℝ) ^ ε) := by gcongr
    refine (add_le_add hterm1 hterm2).trans_eq ?_; dsimp [C_B, C_one]; ring
  have hfejer : ‖∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a) *
          (fejerWeight N t : ℂ) * CircleMethod.stdExp (β * (t : ℝ))‖ ≤
      ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖shortIntervalH N R Q T q a t - shortIntervalMainH R Q T q a‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (fejerWeight_nonneg N t)]
    exact mul_le_of_le_one_right (norm_nonneg _) (fejerWeight_le_one N t)
  refine hfejer.trans ((hpart ▸ add_le_add hint_sum hbdy_sum).trans ?_)
  have hleA : C_A * ((q : ℝ) * R * Q ^ 3 * T ^ 3) * (N : ℝ) ^ ε ≤
      max C_A C_B * ((q : ℝ) * R * Q ^ 3 * T ^ 3) * (N : ℝ) ^ ε := by
    have := le_max_left C_A C_B; gcongr
  have hleB : C_B * ((N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε ≤
      max C_A C_B * ((N : ℝ) * Q ^ (-2 : ℝ)) * (N : ℝ) ^ ε := by
    have := le_max_right C_A C_B; gcongr
  linarith

end Papers.arxiv_2609_14471

end
