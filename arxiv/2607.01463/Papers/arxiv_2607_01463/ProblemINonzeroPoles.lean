module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_01463.ProblemIExact

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2607_01463.ProblemINonzeroRoots
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Contour.Residue.PrincipalPart

/-!
# Exponential Decay of Nonzero-Pole Residues for Problem I

Complete formalization of the nonzero-pole localization, kernel decay, double-pole residue
formula, and exponential-decay bounds for Problem I (keep all newly observed coupons) in Doumas and
Spektor (*Two Multi--Draw Coupon Collector models with different retention rules*,
`arXiv:2607.01463`, Section 2, Lemma `\ref{lem:nonzero}`, Eqs. (`\ref{16}`)–(`\ref{31}`), and
Section 5, Theorem `\ref{thm:varI}`):

1. **Rouché localization and derivative lower bound**: application of
   `TauCeti.rouche_exists_eq_zero_iff` together with `card_keepAllNonzeroZeros` to locate all
   $d - 1$ nonzero zeros $\omega_{j,N} = N s_{j,N}$ of $Q_N(s)$ inside $O(N^{-1})$ disks around
   $N a_j$, and proof of the derivative lower bound $\|Q_N'(\omega_{j,N})\| \ge 1 / N$.
2. **Kernel decay and higher-derivative bounds**: Riemann-sum and factorial bounds yielding
   $\|K_N(\omega_{j,N})\| \le C e^{-A_0 N}$ from $\mathcal{I}(a_j) > 0$, plus upper bounds on
   $\|K_N'(\omega_{j,N})\|$ and $\|Q_N''(\omega_{j,N})\|$.
3. **Exponential decay of nonzero-pole residue sums**: proof of
   `sum_residue_keepAllIntegrand_nonzero_isBigO_exp` (`\label{lem:nonzero}`, Eq. (`\ref{16}`)) and
   its double-pole counterpart `sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`
   needed for `thm:varI`.

## Main declarations

- **Double-pole residue identity and nonzero-pole exponential decay**:
  `Papers.«arxiv-2607.01463».residue_mul_keepAllPhi_sq_of_eq_zero`,
  `Papers.«arxiv-2607.01463».sum_residue_keepAllIntegrand_nonzero_isBigO_exp`,
  `Papers.«arxiv-2607.01463».sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 2 (`\label{lem:nonzero}`, `\label{16}`–`\label{31}`, lines 417–671):
    `sum_residue_keepAllIntegrand_nonzero_isBigO_exp`.
  - Section 5 (`\label{thm:varI}`, lines 1811–1815):
    `residue_mul_keepAllPhi_sq_of_eq_zero`,
    `sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Metric Real Set Topology
open scoped Nat Polynomial

namespace Papers.arxiv_2607_01463

/-! ### 4. Kernel Decay, Higher-Derivative Bounds, and Double-Pole Residue -/

private lemma log_factorial_sub_le {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N.factorial : ℝ) - ((N : ℝ) + 1) * Real.log (N : ℝ) ≤ -(N : ℝ) + 1 := by
  have hsum_int : (∑ k ∈ Finset.Ico 1 N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t) =
      ∫ t in (1 : ℝ)..(N : ℝ), Real.log t := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
      have hsub1 : Set.Icc (1 : ℝ) (n : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
        fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
      have hsub2 : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
        fun x hx ↦ (hn_pos.trans_le hx.1).ne'
      exact intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuousOn_log.mono hsub1).intervalIntegrable_of_Icc hn1)
        ((Real.continuousOn_log.mono hsub2).intervalIntegrable_of_Icc hn_le)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfac_eq : Real.log (N.factorial : ℝ) =
      (∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ)) + Real.log (N : ℝ) := by
    have hprod : (N.factorial : ℝ) = (∏ k ∈ Finset.Ico 1 N, (k : ℝ)) * (N : ℝ) := by
      have hnat : N.factorial = (∏ k ∈ Finset.Ico 1 N, k) * N := by
        clear hN_pos hsum_int
        induction N with
        | zero => omega
        | succ n ih =>
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · rw [Nat.factorial_succ, ih hn, Finset.prod_Ico_succ_top hn]; ring
      simpa [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) hnat
    rw [hprod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k hk ↦
      Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)) hN_pos.ne',
      Real.log_prod fun k hk ↦
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)]
  have hsum_le : ∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
    have hstep : ∀ k ∈ Finset.Ico 1 N,
        Real.log (k : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
      have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
        fun x hx ↦ (hk_pos.trans_le hx.1).ne'
      have hint : IntervalIntegrable Real.log MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (Real.continuousOn_log.mono hsub).intervalIntegrable_of_Icc hk_le
      calc Real.log (k : ℝ)
          = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log (k : ℝ) := by simp
        _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t :=
            intervalIntegral.integral_mono_on hk_le intervalIntegrable_const hint fun t ht ↦
              Real.log_le_log hk_pos ht.1
    calc ∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ)
        ≤ ∑ k ∈ Finset.Ico 1 N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t :=
          Finset.sum_le_sum hstep
      _ = ∫ t in (1 : ℝ)..(N : ℝ), Real.log t := hsum_int
      _ = (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
          rw [integral_log_Icc_eq zero_lt_one (Nat.one_le_cast.mpr hN)]
          simp only [Real.log_one, mul_zero, zero_sub]; ring
  linarith [hfac_eq, hsum_le]

private lemma norm_riceKernel_mul_le_exp {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs_norm : ‖s‖ ≤ 3)
    {r : ℝ} (hr_pos : 0 < r) (_hr_le : r ≤ 1)
    (hs_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ ‖s - (t : ℂ)‖) :
    ‖Complex.riceKernel N ((N : ℂ) * s)‖ ≤
      Real.exp (1 + 1 / r + max |Real.log r| (Real.log 4)) *
        Real.exp (-logPotential s * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkn_eq : ‖Complex.riceKernel N ((N : ℂ) * s)‖ =
      (N.factorial : ℝ) /
        ((N : ℝ) ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), ‖s - (k : ℂ) / (N : ℂ)‖) := by
    rw [Complex.riceKernel_def, norm_div, Complex.norm_natCast, norm_prod]
    have hprod : ∏ k ∈ Finset.range (N + 1), ‖(N : ℂ) * s - (k : ℂ)‖ =
        (N : ℝ) ^ (N + 1) * ∏ k ∈ Finset.range (N + 1), ‖s - (k : ℂ) / (N : ℂ)‖ := by
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ‖(N : ℂ) * s - (k : ℂ)‖ = (N : ℝ) * ‖s - (k : ℂ) / (N : ℂ)‖ := by
        intro k _
        have hfac : (N : ℂ) * s - (k : ℂ) = (N : ℂ) * (s - (k : ℂ) / (N : ℂ)) := by
          field_simp [hN_c]
        rw [hfac, norm_mul, Complex.norm_natCast]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [hprod]
  have hpos_grid : ∀ k ∈ Finset.range (N + 1), r ≤ ‖s - (k : ℂ) / (N : ℂ)‖ := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa [Complex.ofReal_div] using
      hs_Icc ((k : ℝ) / (N : ℝ)) ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)⟩
  have hprod_pos : 0 < ∏ k ∈ Finset.range (N + 1), ‖s - (k : ℂ) / (N : ℂ)‖ :=
    Finset.prod_pos fun k hk ↦ hr_pos.trans_le (hpos_grid k hk)
  have hkn_pos : 0 < ‖Complex.riceKernel N ((N : ℂ) * s)‖ := by
    rw [hkn_eq]
    exact div_pos (Nat.cast_pos.mpr N.factorial_pos) (mul_pos (pow_pos hN_pos _) hprod_pos)
  have hlog_kn : Real.log ‖Complex.riceKernel N ((N : ℂ) * s)‖ =
      Real.log (N.factorial : ℝ) - ((N : ℝ) + 1) * Real.log (N : ℝ) -
        ∑ k ∈ Finset.range (N + 1), Real.log ‖s - (k : ℂ) / (N : ℂ)‖ := by
    rw [hkn_eq, Real.log_div (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      (mul_pos (pow_pos hN_pos _) hprod_pos).ne',
      Real.log_mul (pow_ne_zero _ hN0) hprod_pos.ne', Real.log_pow,
      Real.log_prod fun k hk ↦ (hr_pos.trans_le (hpos_grid k hk)).ne']
    push_cast; ring
  have hf_cont : ContinuousOn (fun t : ℝ ↦ Real.log ‖s - (t : ℂ)‖) (Set.Icc 0 1) :=
    ((continuous_const.sub Complex.continuous_ofReal).norm.continuousOn).log
      fun t ht ↦ (hr_pos.trans_le (hs_Icc t ht)).ne'
  have hstep : ∀ k ∈ Finset.range N,
      (N : ℝ) * ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          Real.log ‖s - (t : ℂ)‖ ≤
        Real.log ‖s - (k : ℂ) / (N : ℂ)‖ + 1 / (r * (N : ℝ)) := by
    intro k hk
    have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
    let a : ℝ := (k : ℝ) / (N : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hN_pos.le
    have ha0 : 0 ≤ a := by positivity
    have hb1 : b ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)
    have hba : b - a = (N : ℝ)⁻¹ := by
      dsimp only [a, b]; push_cast; field_simp [hN0]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖s - (t : ℂ)‖)
        MeasureTheory.volume a b :=
      (hf_cont.mono (Set.Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc hab
    have hpt : ∀ t ∈ Set.Icc a b,
        Real.log ‖s - (t : ℂ)‖ ≤ Real.log ‖s - (a : ℂ)‖ + 1 / (r * (N : ℝ)) := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
      have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
      have hlip := abs_log_sub_log_le_div hr_pos (hs_Icc t ht_mem) (hs_Icc a ha_mem)
      have hta : |‖s - (t : ℂ)‖ - ‖s - (a : ℂ)‖| ≤ (N : ℝ)⁻¹ := by
        calc |‖s - (t : ℂ)‖ - ‖s - (a : ℂ)‖|
            ≤ ‖(s - (t : ℂ)) - (s - (a : ℂ))‖ := abs_norm_sub_norm_le _ _
          _ = ‖((a - t : ℝ) : ℂ)‖ := by push_cast; ring_nf
          _ = |a - t| := Complex.norm_real _
          _ = t - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          _ ≤ b - a := sub_le_sub_right ht.2 a
          _ = (N : ℝ)⁻¹ := hba
      have hdiv_le : |‖s - (t : ℂ)‖ - ‖s - (a : ℂ)‖| / r ≤ 1 / (r * (N : ℝ)) := by
        calc |‖s - (t : ℂ)‖ - ‖s - (a : ℂ)‖| / r
            ≤ (N : ℝ)⁻¹ / r := div_le_div_of_nonneg_right hta hr_pos.le
          _ = 1 / (r * (N : ℝ)) := by field_simp [hr_pos.ne', hN0]
      linarith [(abs_le.mp (hlip.trans hdiv_le)).2]
    have hint_le : ∫ t in a..b, Real.log ‖s - (t : ℂ)‖ ≤
        (Real.log ‖s - (a : ℂ)‖ + 1 / (r * (N : ℝ))) * (N : ℝ)⁻¹ := by
      calc ∫ t in a..b, Real.log ‖s - (t : ℂ)‖
          ≤ ∫ _t in a..b, (Real.log ‖s - (a : ℂ)‖ + 1 / (r * (N : ℝ))) :=
            intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hpt
        _ = (Real.log ‖s - (a : ℂ)‖ + 1 / (r * (N : ℝ))) * (b - a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ = (Real.log ‖s - (a : ℂ)‖ + 1 / (r * (N : ℝ))) * (N : ℝ)⁻¹ := by rw [hba]
    have ha_c : (a : ℂ) = (k : ℂ) / (N : ℂ) := by dsimp only [a]; push_cast; rfl
    calc (N : ℝ) * ∫ t in a..b, Real.log ‖s - (t : ℂ)‖
        ≤ (N : ℝ) * ((Real.log ‖s - (a : ℂ)‖ + 1 / (r * (N : ℝ))) * (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hint_le hN_pos.le
      _ = Real.log ‖s - (k : ℂ) / (N : ℂ)‖ + 1 / (r * (N : ℝ)) := by
          rw [ha_c]; field_simp [hN0, hr_pos.ne']
  have hsum_int : (∑ k ∈ Finset.range N,
      ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), Real.log ‖s - (t : ℂ)‖) =
      ∫ t in (0 : ℝ)..1, Real.log ‖s - (t : ℂ)‖ := by
    have hrec : ∀ m ≤ N, (∑ k ∈ Finset.range m,
        ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), Real.log ‖s - (t : ℂ)‖) =
        ∫ t in (0 : ℝ)..((m : ℝ) / (N : ℝ)), Real.log ‖s - (t : ℂ)‖ := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := by positivity
        have hm1 : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hN_pos.le
        have hm2 : ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
          (div_le_one hN_pos).mpr (Nat.cast_le.mpr hm)
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hf_cont.mono (Set.Icc_subset_Icc le_rfl (hm1.trans hm2))).intervalIntegrable_of_Icc hm0)
          ((hf_cont.mono (Set.Icc_subset_Icc hm0 hm2)).intervalIntegrable_of_Icc hm1)
    have hN_eq := hrec N le_rfl
    rwa [div_self hN0] at hN_eq
  have hlast_le : |Real.log ‖s - (N : ℂ) / (N : ℂ)‖| ≤ max |Real.log r| (Real.log 4) := by
    rw [div_self hN_c]
    have hlow : r ≤ ‖s - 1‖ := by simpa using hs_Icc 1 (right_mem_Icc.mpr zero_le_one)
    have hhigh : ‖s - 1‖ ≤ 4 := by
      calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 3 + 1 := by rw [norm_one]; linarith
        _ = 4 := by norm_num
    rw [abs_le]
    exact ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans
        (Real.log_le_log hr_pos hlow),
      (Real.log_le_log (hr_pos.trans_le hlow) hhigh).trans (le_max_right _ _)⟩
  have hriemann : (N : ℝ) * (∫ t in (0 : ℝ)..1, Real.log ‖s - (t : ℂ)‖) -
      1 / r - max |Real.log r| (Real.log 4) ≤
      ∑ k ∈ Finset.range (N + 1), Real.log ‖s - (k : ℂ) / (N : ℂ)‖ := by
    rw [Finset.sum_range_succ, ← hsum_int, Finset.mul_sum]
    have hsum1 : ∑ k ∈ Finset.range N,
        (N : ℝ) * ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          Real.log ‖s - (t : ℂ)‖ ≤
        (∑ k ∈ Finset.range N, Real.log ‖s - (k : ℂ) / (N : ℂ)‖) + 1 / r := by
      calc ∑ k ∈ Finset.range N,
            (N : ℝ) * ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
              Real.log ‖s - (t : ℂ)‖
          ≤ ∑ k ∈ Finset.range N,
              (Real.log ‖s - (k : ℂ) / (N : ℂ)‖ + 1 / (r * (N : ℝ))) :=
            Finset.sum_le_sum hstep
        _ = (∑ k ∈ Finset.range N, Real.log ‖s - (k : ℂ) / (N : ℂ)‖) +
              (N : ℝ) * (1 / (r * (N : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (∑ k ∈ Finset.range N, Real.log ‖s - (k : ℂ) / (N : ℂ)‖) + 1 / r := by
            field_simp [hN0, hr_pos.ne']
    linarith [hsum1, (abs_le.mp hlast_le).1]
  have hlog_bd : Real.log ‖Complex.riceKernel N ((N : ℂ) * s)‖ ≤
      (1 + 1 / r + max |Real.log r| (Real.log 4)) + (-logPotential s * (N : ℝ)) := by
    rw [hlog_kn, logPotential_def]
    linarith [log_factorial_sub_le hN, hriemann]
  rw [← Real.exp_log hkn_pos, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hlog_bd

private lemma norm_deriv_riceKernel_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} {r : ℝ} (hr : 0 < r)
    (hs_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ ‖s - (t : ℂ)‖) :
    ‖deriv (Complex.riceKernel N) ((N : ℂ) * s)‖ ≤
      (2 / r) * ‖Complex.riceKernel N ((N : ℂ) * s)‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := (N : ℂ) * s
  have hfac_ne : ∀ k ∈ Finset.range (N + 1), ω - (k : ℂ) ≠ 0 := by
    intro k hk h0
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hge := hs_Icc _ ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)⟩
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at hge
    have heq0 : s - (k : ℂ) / (N : ℂ) = 0 := by
      have hmul : (N : ℂ) * (s - (k : ℂ) / (N : ℂ)) = 0 := by
        calc (N : ℂ) * (s - (k : ℂ) / (N : ℂ)) = ω - (k : ℂ) := by
              dsimp only [ω]; field_simp [hN_c]
          _ = 0 := h0
      exact (mul_eq_zero.mp hmul).resolve_left hN_c
    rw [heq0, norm_zero] at hge; linarith
  have hprod_ne : ∏ k ∈ Finset.range (N + 1), (ω - (k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfac_ne
  have hprod_deriv : HasDerivAt (fun z : ℂ ↦ ∏ k ∈ Finset.range (N + 1), (z - (k : ℂ)))
      (∑ k ∈ Finset.range (N + 1), ∏ j ∈ (Finset.range (N + 1)).erase k, (ω - (j : ℂ))) ω := by
    simpa using HasDerivAt.fun_finsetProd (u := Finset.range (N + 1))
      (f := fun k (z : ℂ) ↦ z - (k : ℂ)) (fun k _ ↦ (hasDerivAt_id ω).sub_const (k : ℂ))
  have hkn_eq : Complex.riceKernel N =
      fun z ↦ (N.factorial : ℂ) / ∏ k ∈ Finset.range (N + 1), (z - (k : ℂ)) :=
    funext (Complex.riceKernel_def N)
  have hkn_deriv : HasDerivAt (Complex.riceKernel N)
      ((0 * ∏ k ∈ Finset.range (N + 1), (ω - (k : ℂ)) -
        (N.factorial : ℂ) *
          (∑ k ∈ Finset.range (N + 1), ∏ j ∈ (Finset.range (N + 1)).erase k, (ω - (j : ℂ)))) /
        (∏ k ∈ Finset.range (N + 1), (ω - (k : ℂ))) ^ 2) ω := by
    rw [hkn_eq]
    exact (hasDerivAt_const ω (N.factorial : ℂ)).div hprod_deriv hprod_ne
  have hderiv_val : deriv (Complex.riceKernel N) ω =
      -Complex.riceKernel N ω * ∑ k ∈ Finset.range (N + 1), (ω - (k : ℂ))⁻¹ := by
    rw [hkn_deriv.deriv, Complex.riceKernel_def, zero_mul, zero_sub, neg_div, neg_mul]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv,
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr (rfl : Finset.range (N + 1) = Finset.range (N + 1)) fun k hk ↦ ?_
    have herase : (∏ j ∈ (Finset.range (N + 1)).erase k, (ω - (j : ℂ))) * (ω - (k : ℂ)) =
        ∏ j ∈ Finset.range (N + 1), (ω - (j : ℂ)) := Finset.prod_erase_mul _ _ hk
    have hstep_k : (N.factorial : ℂ) * (∏ j ∈ (Finset.range (N + 1)).erase k, (ω - (j : ℂ))) *
        ((∏ j ∈ Finset.range (N + 1), (ω - (j : ℂ)))⁻¹ *
          (∏ j ∈ Finset.range (N + 1), (ω - (j : ℂ)))⁻¹) =
        (N.factorial : ℂ) * (∏ j ∈ Finset.range (N + 1), (ω - (j : ℂ)))⁻¹ *
          (ω - (k : ℂ))⁻¹ := by
      rw [← herase]; field_simp [hprod_ne, hfac_ne k hk]
    simpa [mul_assoc] using hstep_k
  rw [hderiv_val, norm_mul, norm_neg]
  have hsum_bd : ‖∑ k ∈ Finset.range (N + 1), (ω - (k : ℂ))⁻¹‖ ≤ 2 / r := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (N + 1), ‖(ω - (k : ℂ))⁻¹‖ ≤ 1 / ((N : ℝ) * r) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hge := hs_Icc _ ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)⟩
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at hge
      have hfac : ω - (k : ℂ) = (N : ℂ) * (s - (k : ℂ) / (N : ℂ)) := by
        dsimp only [ω]; field_simp [hN_c]
      rw [norm_inv, hfac, norm_mul, Complex.norm_natCast]
      exact (inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left hge hN_pos.le)).trans_eq (one_div _).symm
    calc ∑ k ∈ Finset.range (N + 1), ‖(ω - (k : ℂ))⁻¹‖
        ≤ ∑ _k ∈ Finset.range (N + 1), 1 / ((N : ℝ) * r) := Finset.sum_le_sum hterm
      _ = ((N : ℝ) + 1) / ((N : ℝ) * r) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * (N : ℝ)) / ((N : ℝ) * r) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          linarith
      _ = 2 / r := by field_simp [hN0, hr.ne']
  calc ‖Complex.riceKernel N ω‖ * ‖∑ k ∈ Finset.range (N + 1), (ω - (k : ℂ))⁻¹‖
      ≤ ‖Complex.riceKernel N ω‖ * (2 / r) :=
        mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
    _ = (2 / r) * ‖Complex.riceKernel N ω‖ := mul_comm _ _

private lemma norm_iteratedDeriv_two_keepAllQ_le {N d : ℕ} (hN : 2 * d ≤ N) {s : ℂ}
    (hs : ‖s‖ ≤ 3) :
    ‖iteratedDeriv 2 (keepAllQ N d) ((N : ℂ) * s)‖ ≤
      ((d : ℝ) ^ 2 * 7 ^ d * 4) / (N : ℝ) ^ 2 := by
  let ω : ℂ := (N : ℂ) * s
  let f : ℕ → ℂ → ℂ := fun i z ↦ 1 - z / ((N : ℂ) - (i : ℂ))
  have hQ_eq : keepAllQ N d = fun z ↦ (1 : ℂ) + -∏ i ∈ Finset.range d, f i z :=
    funext fun z ↦ by rw [keepAllQ_def, sub_eq_add_neg]
  have hf_diff : ∀ i : ℕ, Differentiable ℂ (f i) := fun i ↦
    (differentiable_const 1).sub (differentiable_id.div_const _)
  have hprod_deriv : deriv (fun z ↦ ∏ i ∈ Finset.range d, f i z) =
      fun z ↦ ∑ i ∈ Finset.range d,
        (∏ j ∈ (Finset.range d).erase i, f j z) * (-((N : ℂ) - (i : ℂ))⁻¹) := by
    ext z
    have h1 := HasDerivAt.fun_finsetProd (u := Finset.range d) (f := f) (x := z) fun i _ ↦ by
      have hd1 : HasDerivAt (fun w : ℂ ↦ w / ((N : ℂ) - (i : ℂ))) (((N : ℂ) - (i : ℂ))⁻¹) z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (((N : ℂ) - (i : ℂ))⁻¹)
      simpa [f] using hd1.const_sub (1 : ℂ)
    rw [h1.deriv]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]
  have hprod_deriv2 : deriv (deriv (fun z ↦ ∏ i ∈ Finset.range d, f i z)) ω =
      ∑ i ∈ Finset.range d,
        (∑ k ∈ (Finset.range d).erase i,
          (∏ j ∈ ((Finset.range d).erase i).erase k, f j ω) * (-((N : ℂ) - (k : ℂ))⁻¹)) *
          (-((N : ℂ) - (i : ℂ))⁻¹) := by
    rw [hprod_deriv, deriv_fun_sum fun i _ ↦
      ((Differentiable.fun_finsetProd fun j _ ↦ hf_diff j).mul_const _).differentiableAt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := HasDerivAt.fun_finsetProd (u := (Finset.range d).erase i) (f := f) (x := ω)
      fun k _ ↦ by
        have hd1 : HasDerivAt (fun w : ℂ ↦ w / ((N : ℂ) - (k : ℂ))) (((N : ℂ) - (k : ℂ))⁻¹) ω := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id ω).mul_const (((N : ℂ) - (k : ℂ))⁻¹)
        simpa [f] using hd1.const_sub (1 : ℂ)
    rw [(h1.mul_const (-((N : ℂ) - (i : ℂ))⁻¹)).deriv]
    congr 1
  rw [hQ_eq, iteratedDeriv_const_add (by decide : 0 < 2),
    show (fun z ↦ -∏ i ∈ Finset.range d, f i z) = -(fun z ↦ ∏ i ∈ Finset.range d, f i z) from rfl,
    iteratedDeriv_neg, iteratedDeriv_succ, iteratedDeriv_one, hprod_deriv2, norm_neg]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hden_ge : ∀ i ∈ Finset.range d, (N : ℝ) / 2 ≤ (N : ℝ) - (i : ℝ) := by
    intro i hi
    have h1 : ((2 * d : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    push_cast at h1
    have h2 : (i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    linarith
  have hnorm_den : ∀ i ∈ Finset.range d, ‖(N : ℂ) - (i : ℂ)‖ = (N : ℝ) - (i : ℝ) := by
    intro i hi
    have hNi_pos : 0 < (N : ℝ) - (i : ℝ) := by linarith [hden_ge i hi]
    have hcast : (N : ℂ) - (i : ℂ) = (((N : ℝ) - (i : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNi_pos]
  have hf_bd : ∀ i ∈ Finset.range d, ‖f i ω‖ ≤ 7 := by
    intro i hi
    dsimp only [f, ω]
    calc ‖1 - ((N : ℂ) * s) / ((N : ℂ) - (i : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖((N : ℂ) * s) / ((N : ℂ) - (i : ℂ))‖ := norm_sub_le _ _
      _ = 1 + ((N : ℝ) * ‖s‖) / ((N : ℝ) - (i : ℝ)) := by
          rw [norm_one, norm_div, norm_mul, Complex.norm_natCast, hnorm_den i hi]
      _ ≤ 1 + ((N : ℝ) * 3) / ((N : ℝ) / 2) :=
          add_le_add le_rfl (div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hs hN_pos.le) (by positivity) (hden_ge i hi))
      _ = 7 := by field_simp [hN0]; ring
  have hinv_bd : ∀ i ∈ Finset.range d, ‖-((N : ℂ) - (i : ℂ))⁻¹‖ ≤ 2 / (N : ℝ) := by
    intro i hi
    rw [norm_neg, norm_inv, hnorm_den i hi]
    calc ((N : ℝ) - (i : ℝ))⁻¹ ≤ ((N : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) (hden_ge i hi)
      _ = 2 / (N : ℝ) := by field_simp [hN0]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range d,
        ‖(∑ k ∈ (Finset.range d).erase i,
          (∏ j ∈ ((Finset.range d).erase i).erase k, f j ω) * (-((N : ℂ) - (k : ℂ))⁻¹)) *
          (-((N : ℂ) - (i : ℂ))⁻¹)‖
      ≤ ∑ _i ∈ Finset.range d, (d : ℝ) * (7 ^ d * (2 / (N : ℝ))) * (2 / (N : ℝ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_mul]
        refine mul_le_mul ?_ (hinv_bd i hi) (norm_nonneg _) (by positivity)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ (Finset.range d).erase i,
              ‖(∏ j ∈ ((Finset.range d).erase i).erase k, f j ω) * (-((N : ℂ) - (k : ℂ))⁻¹)‖
            ≤ ∑ _k ∈ (Finset.range d).erase i, 7 ^ d * (2 / (N : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [norm_mul, norm_prod]
              have hprod : ∏ j ∈ ((Finset.range d).erase i).erase k, ‖f j ω‖ ≤ 7 ^ d := by
                calc ∏ j ∈ ((Finset.range d).erase i).erase k, ‖f j ω‖
                    ≤ ∏ _j ∈ ((Finset.range d).erase i).erase k, (7 : ℝ) :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
                        hf_bd j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
                  _ = (7 : ℝ) ^ (((Finset.range d).erase i).erase k).card := by simp
                  _ ≤ (7 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num)
                      ((Finset.card_erase_le.trans Finset.card_erase_le).trans_eq
                        (Finset.card_range d))
              exact mul_le_mul hprod (hinv_bd k (Finset.mem_of_mem_erase hk))
                (norm_nonneg _) (by positivity)
          _ ≤ (d : ℝ) * (7 ^ d * (2 / (N : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact Nat.cast_le.mpr (Finset.card_erase_le.trans_eq (Finset.card_range d))
    _ = ((d : ℝ) ^ 2 * 7 ^ d * 4) / (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Double-pole residue formula for `F z * (keepAllPhi N d z) ^ 2` at any zero `s₀` of
`keepAllQ N d` (`1 ≤ d ≤ N`), where `F` is complex-analytic at `s₀`. -/
theorem residue_mul_keepAllPhi_sq_of_eq_zero {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) {s₀ : ℂ}
    (hs₀ : keepAllQ N d s₀ = 0) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F s₀) :
    TauCeti.Contour.residue (fun z ↦ F z * (keepAllPhi N d z) ^ 2) s₀ =
      deriv F s₀ / (deriv (keepAllQ N d) s₀) ^ 2 -
        F s₀ * iteratedDeriv 2 (keepAllQ N d) s₀ / (deriv (keepAllQ N d) s₀) ^ 3 := by
  have hQ_an : AnalyticAt ℂ (keepAllQ N d) s₀ := analyticAt_keepAllQ N d s₀
  have hQ' : deriv (keepAllQ N d) s₀ ≠ 0 := deriv_keepAllQ_ne_zero_of_eq_zero hd hdN hs₀
  let Q₁ := dslope (keepAllQ N d) s₀
  let H : ℂ → ℂ := fun z ↦ F z * ((Q₁ z) ^ 2)⁻¹
  have hQ₁_an : AnalyticAt ℂ Q₁ s₀ := hQ_an.dslope s₀
  have hQ₁_0 : Q₁ s₀ = deriv (keepAllQ N d) s₀ := dslope_same (keepAllQ N d) s₀
  have hD_an : AnalyticAt ℂ (fun z ↦ (Q₁ z) ^ 2) s₀ := hQ₁_an.pow 2
  have hD_ne : (Q₁ s₀) ^ 2 ≠ 0 := pow_ne_zero 2 (hQ₁_0 ▸ hQ')
  have hH_an : AnalyticAt ℂ H s₀ := hF.mul (hD_an.inv hD_ne)
  have hQ_fac : ∀ z, keepAllQ N d z = (z - s₀) * Q₁ z := fun z ↦ by
    have h := sub_smul_dslope (keepAllQ N d) s₀ z
    rw [hs₀, sub_zero, smul_eq_mul] at h; exact h.symm
  have hev : (fun z ↦ F z * (keepAllPhi N d z) ^ 2) =ᶠ[𝓝[≠] s₀]
      fun z ↦ ((z - s₀) ^ 2)⁻¹ * H z := by
    filter_upwards [self_mem_nhdsWithin] with z (_ : z ≠ s₀)
    rw [keepAllPhi_def, hQ_fac z, inv_pow, mul_pow, mul_inv]; dsimp only [H]; ring
  have hmero : MeromorphicAt (fun z ↦ F z * (keepAllPhi N d z) ^ 2) s₀ :=
    hF.meromorphicAt.mul ((meromorphicAt_keepAllPhi N d s₀).pow 2)
  obtain ⟨p, r_p, hp⟩ := hH_an
  have hres_eq :
      TauCeti.Contour.residue (fun z ↦ F z * (keepAllPhi N d z) ^ 2) s₀ = deriv H s₀ := by
    have hp_at : HasFPowerSeriesAt H p s₀ := ⟨r_p, hp⟩
    have hφ : ((TauCeti.meromorphicGerms.mk (fun z ↦ F z * (keepAllPhi N d z) ^ 2) hmero :
        TauCeti.meromorphicGerms ℂ s₀) : Germ (𝓝[≠] s₀) ℂ) =
        (fun z ↦ ((z - s₀) ^ 2)⁻¹ * H z : ℂ → ℂ) :=
      (TauCeti.meromorphicGerms.coe_mk _ hmero).trans (Germ.coe_eq.mpr hev)
    rw [← TauCeti.meromorphicGerms.coeff_principalPart_one_eq_residue
        (hφ := TauCeti.meromorphicGerms.coe_mk _ hmero),
      TauCeti.meromorphicGerms.principalPart_eq_sum_coeff hp_at hφ,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      exact hp_at.deriv.symm
    · intro j _ hj1; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; omega
    · intro h1; exact absurd (Finset.mem_range.mpr (by decide : 1 < 2)) h1
  have hQ₁_deriv : deriv Q₁ s₀ = iteratedDeriv 2 (keepAllQ N d) s₀ / 2 := by
    have hQ_eq : keepAllQ N d = fun z ↦ (z - s₀) * Q₁ z := funext hQ_fac
    have hQ₁_diff : Differentiable ℂ Q₁ := fun z ↦
      ((analyticAt_keepAllQ N d z).dslope s₀).differentiableAt
    have hd1 : deriv (keepAllQ N d) = fun z ↦ Q₁ z + (z - s₀) * deriv Q₁ z := by
      ext z
      have hmul : HasDerivAt (fun w : ℂ ↦ (w - s₀) * Q₁ w)
          (1 * Q₁ z + (z - s₀) * deriv Q₁ z) z :=
        ((hasDerivAt_id z).sub_const s₀).mul (hQ₁_diff z).hasDerivAt
      rw [hQ_eq, hmul.deriv]
      simp [one_mul]
    have hd2 := hQ₁_an.differentiableAt.hasDerivAt.fun_add
      (((hasDerivAt_id s₀).sub_const s₀).mul (hQ₁_an.deriv.differentiableAt.hasDerivAt))
    have hd2_val := hd2.deriv
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq] at hd2_val
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2_val]; ring
  have hinv_an : AnalyticAt ℂ (fun z ↦ ((Q₁ z) ^ 2)⁻¹) s₀ := hD_an.inv hD_ne
  have hinv_nhds : (fun z ↦ ((Q₁ z) ^ 2)⁻¹) * (fun z ↦ (Q₁ z) ^ 2) =ᶠ[𝓝 s₀] fun _ ↦ 1 := by
    filter_upwards [hD_an.continuousAt.eventually_ne hD_ne] with z hz; simp [hz]
  have hinv_deriv : deriv (fun z ↦ ((Q₁ z) ^ 2)⁻¹) s₀ =
      -(2 * deriv (keepAllQ N d) s₀ * deriv Q₁ s₀) / (deriv (keepAllQ N d) s₀) ^ 4 := by
    have hd0 : deriv ((fun z ↦ ((Q₁ z) ^ 2)⁻¹) * (fun z ↦ (Q₁ z) ^ 2)) s₀ = 0 := by
      rw [hinv_nhds.deriv_eq, deriv_const]
    have hD_deriv : deriv (fun z ↦ (Q₁ z) ^ 2) s₀ =
        2 * deriv (keepAllQ N d) s₀ * deriv Q₁ s₀ := by
      rw [(hQ₁_an.differentiableAt.hasDerivAt.fun_pow 2).deriv, hQ₁_0]; ring
    rw [deriv_mul hinv_an.differentiableAt hD_an.differentiableAt, hD_deriv, hQ₁_0] at hd0
    field_simp [hQ'] at hd0 ⊢; linear_combination hd0
  rw [hres_eq]
  have hH_eq : H = F * (fun z ↦ ((Q₁ z) ^ 2)⁻¹) := rfl
  rw [hH_eq, deriv_mul hF.differentiableAt hinv_an.differentiableAt, hQ₁_0, hinv_deriv, hQ₁_deriv]
  field_simp [hQ']; ring

/-! ### 5. Exponential Decay of Nonzero-Pole Residue Sums -/

private lemma exists_nonzeroZeros_decay_bundle {d : ℕ} (hd : 2 ≤ d) :
    ∃ A₀ > 0, ∃ C₀ > 0, ∃ r > 0, ∃ N₀ : ℕ, d ≤ N₀ ∧ ∀ N ≥ N₀,
      ∃ s : ℕ → ℂ,
        keepAllNonzeroZeros N d = (Finset.Ico 1 d).image (fun j ↦ (N : ℂ) * s j) ∧
        (∀ j ∈ Finset.Ico 1 d, ‖s j‖ ≤ 3) ∧
        (∀ j ∈ Finset.Ico 1 d, ∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ ‖s j - (t : ℂ)‖) ∧
        (∀ j ∈ Finset.Ico 1 d, 1 / (N : ℝ) ≤ ‖deriv (keepAllQ N d) ((N : ℂ) * s j)‖) ∧
        (∀ j ∈ Finset.Ico 1 d,
          ‖Complex.riceKernel N ((N : ℂ) * s j)‖ ≤ C₀ * Real.exp (-A₀ * (N : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨r, hr_pos, hr1, hr_δ, hr_Icc, hr_pair⟩ := exists_limitKeepAllRoot_radius hd
  have hne_Ico : (Finset.Ico 1 d).Nonempty := Finset.nonempty_Ico.mpr hd
  let m_d : ℝ := (Finset.Ico 1 d).inf' hne_Ico fun j ↦ logPotential (limitKeepAllRoot d j)
  have hm_pos : 0 < m_d := (Finset.lt_inf'_iff hne_Ico).mpr fun j hj ↦ by
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
    exact logPotential_limitKeepAllRoot_pos hj1 hjd
  let A₀ : ℝ := m_d / 2
  have hA₀_pos : 0 < A₀ := half_pos hm_pos
  let C : ℝ := (d : ℝ) * 5 ^ (d - 1) * (6 * (d : ℝ))
  let B : ℝ := C + 1
  have hB_pos : 0 < B := by dsimp only [B, C]; positivity
  let C₀ : ℝ := Real.exp (1 + 1 / r + max |Real.log r| (Real.log 4))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / r)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (B / (r * A₀))
  let N₀ : ℕ := max (max N₁ N₂) (max (6 * d) (4 * d * (Nat.ceil B + d + 1)))
  have hdN₀ : d ≤ N₀ := by
    have : 6 * d ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _); omega
  refine ⟨A₀, hA₀_pos, C₀, Real.exp_pos _, r, hr_pos, N₀, hdN₀, fun N hN ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_N₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_6d : 6 * d ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_4d : 4 * d * (Nat.ceil B + d + 1) ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hdN : d ≤ N := hdN₀.trans hN
  have hN1_pos : 0 < N := lt_of_lt_of_le (by omega : 0 < d) hdN
  have hN1_le : 1 ≤ N := hN1_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1_pos
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1_pos.ne'
  have hBr : B / (N : ℝ) < r := by
    rw [div_lt_iff₀ hN_pos, mul_comm, ← div_lt_iff₀ hr_pos]
    exact hN₁.trans_le (Nat.cast_le.mpr hN_N₁)
  have hloc : ∀ j : ℕ, j ∈ Finset.Ico 1 d →
      ∃ s₀ ∈ Metric.ball (limitKeepAllRoot d j) (B / (N : ℝ)), scaledKeepAllQ N d s₀ = 0 := by
    intro j hj
    have han_P : AnalyticOnNhd ℂ (limitKeepAllQ d)
        (Metric.closedBall (limitKeepAllRoot d j) (B / (N : ℝ))) := fun z _ ↦ by
      have heq : limitKeepAllQ d = fun w : ℂ ↦ 1 - (1 - w) ^ d := funext (limitKeepAllQ_def d)
      rw [heq]; exact analyticAt_const.sub ((analyticAt_const.sub analyticAt_id).pow d)
    have han_PN : AnalyticOnNhd ℂ (scaledKeepAllQ N d)
        (Metric.closedBall (limitKeepAllRoot d j) (B / (N : ℝ))) := fun z _ ↦ by
      have heq : scaledKeepAllQ N d = fun w : ℂ ↦ keepAllQ N d ((N : ℂ) * w) :=
        funext (scaledKeepAllQ_def N d)
      rw [heq]
      exact (analyticAt_keepAllQ N d ((N : ℂ) * z)).comp (analyticAt_const.mul analyticAt_id)
    have hsphere : ∀ z ∈ Metric.sphere (limitKeepAllRoot d j) (B / (N : ℝ)),
        ‖limitKeepAllQ d z - scaledKeepAllQ N d z‖ < ‖limitKeepAllQ d z‖ := by
      intro z hz
      rw [mem_sphere_iff_norm] at hz
      have hz_norm : ‖z‖ ≤ 3 := by
        have ha_norm : ‖limitKeepAllRoot d j‖ ≤ 2 := norm_limitKeepAllRoot_le_two d j
        have htri := norm_add_le (z - limitKeepAllRoot d j) (limitKeepAllRoot d j)
        rw [sub_add_cancel] at htri; linarith
      have hP_ge : B / (N : ℝ) ≤ ‖limitKeepAllQ d z‖ :=
        hz ▸ hr_δ j hj z (hz.le.trans hBr.le)
      have hdiff_le : ‖limitKeepAllQ d z - scaledKeepAllQ N d z‖ ≤ C / (N : ℝ) := by
        rw [norm_sub_rev]; exact norm_scaledKeepAllQ_sub_limitKeepAllQ_le hd1 hN_6d hz_norm
      have hC_lt_B : C / (N : ℝ) < B / (N : ℝ) :=
        div_lt_div_of_pos_right (by dsimp only [B]; linarith) hN_pos
      linarith
    rw [← TauCeti.rouche_exists_eq_zero_iff han_P han_PN hsphere]
    exact ⟨limitKeepAllRoot d j, Metric.mem_ball_self (div_pos hB_pos hN_pos),
      limitKeepAllRoot_eq_zero hd1⟩
  let s : ℕ → ℂ := fun j ↦ if hj : j ∈ Finset.Ico 1 d then (hloc j hj).choose else 0
  have hs_ball : ∀ j ∈ Finset.Ico 1 d, s j ∈ Metric.ball (limitKeepAllRoot d j) (B / (N : ℝ)) :=
    fun j hj ↦ by
      dsimp only [s]; rw [dite_eq_left hj]; exact (hloc j hj).choose_spec.1
  have hs_zero : ∀ j ∈ Finset.Ico 1 d, scaledKeepAllQ N d (s j) = 0 :=
    fun j hj ↦ by
      dsimp only [s]; rw [dite_eq_left hj]; exact (hloc j hj).choose_spec.2
  have hs_dist_lt : ∀ j ∈ Finset.Ico 1 d, ‖s j - limitKeepAllRoot d j‖ < B / (N : ℝ) :=
    fun j hj ↦ by simpa [dist_eq_norm] using Metric.mem_ball.mp (hs_ball j hj)
  have hs_dist_le : ∀ j ∈ Finset.Ico 1 d, ‖s j - limitKeepAllRoot d j‖ ≤ r :=
    fun j hj ↦ (hs_dist_lt j hj).le.trans hBr.le
  have ha_Icc : ∀ j ∈ Finset.Ico 1 d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      r ≤ ‖limitKeepAllRoot d j - (t : ℂ)‖ := fun j hj t ht ↦ by linarith [hr_Icc j hj t ht]
  have hs_Icc : ∀ j ∈ Finset.Ico 1 d, ∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ ‖s j - (t : ℂ)‖ := by
    intro j hj t ht
    have htri := norm_add_le (limitKeepAllRoot d j - s j) (s j - (t : ℂ))
    rw [sub_add_sub_cancel, norm_sub_rev (limitKeepAllRoot d j) (s j)] at htri
    linarith [hr_Icc j hj t ht, hs_dist_le j hj]
  have hs_norm : ∀ j ∈ Finset.Ico 1 d, ‖s j‖ ≤ 3 := by
    intro j hj
    have ha_norm : ‖limitKeepAllRoot d j‖ ≤ 2 := norm_limitKeepAllRoot_le_two d j
    have htri := norm_add_le (s j - limitKeepAllRoot d j) (limitKeepAllRoot d j)
    rw [sub_add_cancel] at htri; linarith [(hs_dist_le j hj).trans hr1]
  have hs_inj : Set.InjOn (fun j ↦ (N : ℂ) * s j) (Finset.Ico 1 d : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hs_eq : s j₁ = s j₂ := mul_left_cancel₀ hN_c heq
    by_contra hne
    have htri := norm_add_le (limitKeepAllRoot d j₁ - s j₁) (s j₁ - limitKeepAllRoot d j₂)
    rw [sub_add_sub_cancel, hs_eq] at htri
    have h1 : ‖s j₁ - limitKeepAllRoot d j₁‖ ≤ r := hs_dist_le j₁ hj₁
    rw [hs_eq, norm_sub_rev] at h1
    linarith [hr_pair j₁ hj₁ j₂ hj₂ hne, h1, hs_dist_le j₂ hj₂]
  have hsub : (Finset.Ico 1 d).image (fun j ↦ (N : ℂ) * s j) ⊆ keepAllNonzeroZeros N d := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_keepAllNonzeroZeros_iff hd1 hdN]
    refine ⟨hs_zero j hj, mul_ne_zero hN_c fun hs0 ↦ ?_⟩
    have h0 := hs_Icc j hj 0 (left_mem_Icc.mpr zero_le_one)
    rw [hs0, Complex.ofReal_zero, sub_zero, norm_zero] at h0; linarith
  have heq_set : keepAllNonzeroZeros N d = (Finset.Ico 1 d).image (fun j ↦ (N : ℂ) * s j) := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_image_of_injOn hs_inj, Nat.card_Ico, card_keepAllNonzeroZeros hd1 hdN]
  have hderiv_ge : ∀ j ∈ Finset.Ico 1 d, 1 / (N : ℝ) ≤ ‖deriv (keepAllQ N d) ((N : ℂ) * s j)‖ := by
    intro j hj
    rw [deriv_keepAllQ_of_eq_zero hdN (hs_zero j hj)]
    have hscale : (N : ℂ) * ∑ k ∈ Finset.range d, ((N : ℂ) - (k : ℂ) - (N : ℂ) * s j)⁻¹ =
        ∑ k ∈ Finset.range d, (1 - (k : ℂ) / (N : ℂ) - s j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfac : (N : ℂ) - (k : ℂ) - (N : ℂ) * s j = (N : ℂ) * (1 - (k : ℂ) / (N : ℂ) - s j) := by
        field_simp [hN_c]
      rw [hfac, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN_c, one_mul]
    have h1a_norm : ‖1 - limitKeepAllRoot d j‖ = 1 := norm_one_sub_limitKeepAllRoot d j
    have h1a_ne : 1 - limitKeepAllRoot d j ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1a_norm; exact absurd h1a_norm zero_ne_one
    have hBceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hN_big : 4 * (d : ℝ) * (B + (d : ℝ) + 1) ≤ (N : ℝ) := by
      have h1 : ((4 * d * (Nat.ceil B + d + 1) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_4d
      push_cast at h1; nlinarith
    have hd_r1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hterm_diff : ∀ k ∈ Finset.range d,
        ‖(1 - (k : ℂ) / (N : ℂ) - s j)⁻¹ - (1 - limitKeepAllRoot d j)⁻¹‖ ≤
          2 * (B + (d : ℝ)) / (N : ℝ) := by
      intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      have hpert : ‖(1 - (k : ℂ) / (N : ℂ) - s j) - (1 - limitKeepAllRoot d j)‖ ≤
          (B + (d : ℝ)) / (N : ℝ) := by
        have hrew : (1 - (k : ℂ) / (N : ℂ) - s j) - (1 - limitKeepAllRoot d j) =
            -(s j - limitKeepAllRoot d j) - (k : ℂ) / (N : ℂ) := by ring
        rw [hrew]
        calc ‖-(s j - limitKeepAllRoot d j) - (k : ℂ) / (N : ℂ)‖
            ≤ ‖-(s j - limitKeepAllRoot d j)‖ + ‖(k : ℂ) / (N : ℂ)‖ := norm_sub_le _ _
          _ = ‖s j - limitKeepAllRoot d j‖ + (k : ℝ) / (N : ℝ) := by
            rw [norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
          _ ≤ B / (N : ℝ) + (d : ℝ) / (N : ℝ) :=
            add_le_add (hs_dist_lt j hj).le
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkd.le) hN_pos.le)
          _ = (B + (d : ℝ)) / (N : ℝ) := by ring
      have hden_ge : 1 / 2 ≤ ‖1 - (k : ℂ) / (N : ℂ) - s j‖ := by
        have htri := norm_sub_norm_le (1 - limitKeepAllRoot d j) (1 - (k : ℂ) / (N : ℂ) - s j)
        have hbd12 : (B + (d : ℝ)) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num)]; nlinarith
        linarith [norm_sub_rev (1 - (k : ℂ) / (N : ℂ) - s j) (1 - limitKeepAllRoot d j)]
      have hden_ne : 1 - (k : ℂ) / (N : ℂ) - s j ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [inv_sub_inv hden_ne h1a_ne, norm_div, norm_mul, h1a_norm, mul_one]
      calc ‖(1 - limitKeepAllRoot d j) - (1 - (k : ℂ) / (N : ℂ) - s j)‖ /
            ‖1 - (k : ℂ) / (N : ℂ) - s j‖
          ≤ ((B + (d : ℝ)) / (N : ℝ)) / (1 / 2) := by
            rw [norm_sub_rev]; exact div_le_div₀ (by positivity) hpert (by norm_num) hden_ge
        _ = 2 * (B + (d : ℝ)) / (N : ℝ) := by ring
    have hsum_diff : ‖(∑ k ∈ Finset.range d, (1 - (k : ℂ) / (N : ℂ) - s j)⁻¹) -
        (d : ℂ) * (1 - limitKeepAllRoot d j)⁻¹‖ ≤ (d : ℝ) * (2 * (B + (d : ℝ)) / (N : ℝ)) := by
      have hconst : (d : ℂ) * (1 - limitKeepAllRoot d j)⁻¹ =
          ∑ _k ∈ Finset.range d, (1 - limitKeepAllRoot d j)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range d, ‖(1 - (k : ℂ) / (N : ℂ) - s j)⁻¹ - (1 - limitKeepAllRoot d j)⁻¹‖
          ≤ ∑ _k ∈ Finset.range d, (2 * (B + (d : ℝ)) / (N : ℝ)) := Finset.sum_le_sum hterm_diff
        _ = (d : ℝ) * (2 * (B + (d : ℝ)) / (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_ge : 1 ≤ ‖∑ k ∈ Finset.range d, (1 - (k : ℂ) / (N : ℂ) - s j)⁻¹‖ := by
      have htri := norm_sub_norm_le ((d : ℂ) * (1 - limitKeepAllRoot d j)⁻¹)
        (∑ k ∈ Finset.range d, (1 - (k : ℂ) / (N : ℂ) - s j)⁻¹)
      have hmain_norm : ‖(d : ℂ) * (1 - limitKeepAllRoot d j)⁻¹‖ = (d : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, norm_inv, h1a_norm, inv_one, mul_one]
      have herr_le : (d : ℝ) * (2 * (B + (d : ℝ)) / (N : ℝ)) ≤ 1 := by
        have : (d : ℝ) * (2 * (B + (d : ℝ)) / (N : ℝ)) =
            (2 * (d : ℝ) * (B + (d : ℝ))) / (N : ℝ) := by ring
        rw [this, div_le_one hN_pos]; nlinarith
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith [norm_sub_rev (∑ k ∈ Finset.range d, (1 - (k : ℂ) / (N : ℂ) - s j)⁻¹)
        ((d : ℂ) * (1 - limitKeepAllRoot d j)⁻¹)]
    rw [← hscale, norm_mul, Complex.norm_natCast] at hsum_ge
    rwa [div_le_iff₀ hN_pos, mul_comm]
  refine ⟨s, heq_set, hs_norm, hs_Icc, hderiv_ge, fun j hj ↦ ?_⟩
  have hpot_ge : A₀ ≤ logPotential (s j) := by
    have hlip := abs_logPotential_sub_le hr_pos (hs_Icc j hj) (ha_Icc j hj)
    have hdiff : |logPotential (s j) - logPotential (limitKeepAllRoot d j)| ≤ A₀ := by
      calc |logPotential (s j) - logPotential (limitKeepAllRoot d j)|
          ≤ ‖s j - limitKeepAllRoot d j‖ / r := hlip
        _ ≤ (B / (N : ℝ)) / r := div_le_div_of_nonneg_right (hs_dist_lt j hj).le hr_pos.le
        _ ≤ A₀ := by
            rw [div_div, div_le_iff₀ (mul_pos hN_pos hr_pos)]
            have hN_gt : B / (r * A₀) < (N : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hN_N₂)
            rw [div_lt_iff₀ (mul_pos hr_pos hA₀_pos)] at hN_gt; nlinarith
    have hm_le : m_d ≤ logPotential (limitKeepAllRoot d j) := Finset.inf'_le _ hj
    dsimp only [A₀] at hdiff ⊢; linarith [(abs_le.mp hdiff).1]
  have hkern := norm_riceKernel_mul_le_exp hN1_le (hs_norm j hj) hr_pos hr1 (hs_Icc j hj)
  refine hkern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  nlinarith

private lemma real_le_four_div_mul_exp {A x : ℝ} (hA : 0 < A) :
    x ≤ (4 / A) * Real.exp ((A / 4) * x) := by
  have h1 : (A / 4) * x ≤ Real.exp ((A / 4) * x) := by
    linarith [Real.add_one_le_exp ((A / 4) * x)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]; linarith

private lemma real_mul_exp_neg_le {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    x * Real.exp (-A * x) ≤ (4 / A) * Real.exp (-(A / 2) * x) := by
  calc x * Real.exp (-A * x)
      ≤ ((4 / A) * Real.exp ((A / 4) * x)) * Real.exp (-A * x) :=
        mul_le_mul_of_nonneg_right (real_le_four_div_mul_exp hA) (Real.exp_pos _).le
    _ = (4 / A) * Real.exp (-(3 * A / 4) * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (4 / A) * Real.exp (-(A / 2) * x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma real_sq_mul_exp_neg_le {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-A * x) ≤ (16 / A ^ 2) * Real.exp (-(A / 2) * x) := by
  have hx2_le : x ^ 2 ≤ (16 / A ^ 2) * Real.exp ((A / 2) * x) := by
    calc x ^ 2 ≤ ((4 / A) * Real.exp ((A / 4) * x)) ^ 2 :=
          pow_le_pow_left₀ hx (real_le_four_div_mul_exp hA) 2
      _ = (16 / A ^ 2) * Real.exp ((A / 2) * x) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 1
          · ring
          · congr 1; push_cast; ring
  calc x ^ 2 * Real.exp (-A * x)
      ≤ ((16 / A ^ 2) * Real.exp ((A / 2) * x)) * Real.exp (-A * x) :=
        mul_le_mul_of_nonneg_right hx2_le (Real.exp_pos _).le
    _ = (16 / A ^ 2) * Real.exp (-(A / 2) * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Exponential decay of nonzero-pole residues** (`\label{lem:nonzero}`, Eq. (`\ref{16}`)):
for fixed $d \ge 1$, there exists $A > 0$ such that
$$\sum_{j=1}^{d-1} \mathrm{Res}_{s = \omega_{j,N}} G_N(s) = O\bigl(e^{-A N}\bigr),
\qquad N \to \infty.$$ -/
theorem sum_residue_keepAllIntegrand_nonzero_isBigO_exp {d : ℕ} (hd : 1 ≤ d) :
    ∃ A > 0, (fun N : ℕ ↦
      ∑ s ∈ keepAllNonzeroZeros N d, TauCeti.Contour.residue (keepAllIntegrand N d) s)
      =O[atTop] fun N : ℕ ↦ Real.exp (-A * (N : ℝ)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨1, zero_lt_one, ?_⟩
    simp only [keepAllNonzeroZeros_one, Finset.sum_empty]
    exact Asymptotics.isBigO_zero _ _
  obtain ⟨A₀, hA₀_pos, C₀, hC₀_pos, r, hr_pos, N₀, hdN₀, hbundle⟩ :=
    exists_nonzeroZeros_decay_bundle hd2
  refine ⟨A₀ / 2, half_pos hA₀_pos, Asymptotics.isBigO_iff.mpr
    ⟨(d : ℝ) * C₀ * (4 / A₀), ?_⟩⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hdN : d ≤ N := hdN₀.trans hN_N₀
  obtain ⟨s, heq_set, _, _, hderiv_ge, hkern_le⟩ := hbundle N hN_N₀
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, heq_set]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ w ∈ (Finset.Ico 1 d).image (fun j ↦ (N : ℂ) * s j),
        ‖TauCeti.Contour.residue (keepAllIntegrand N d) w‖
      ≤ ∑ j ∈ Finset.Ico 1 d,
          ‖TauCeti.Contour.residue (keepAllIntegrand N d) ((N : ℂ) * s j)‖ :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ _j ∈ Finset.Ico 1 d, C₀ * (4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hmem : (N : ℂ) * s j ∈ keepAllNonzeroZeros N d := by
          rw [heq_set]; exact Finset.mem_image_of_mem _ hj
        rw [residue_keepAllIntegrand_of_mem_keepAllNonzeroZeros hd hdN hmem,
          norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        calc ‖Complex.riceKernel N ((N : ℂ) * s j)‖ / ‖deriv (keepAllQ N d) ((N : ℂ) * s j)‖
            ≤ (C₀ * Real.exp (-A₀ * (N : ℝ))) / (1 / (N : ℝ)) :=
              div_le_div₀ (by positivity) (hkern_le j hj) (by positivity) (hderiv_ge j hj)
          _ = C₀ * ((N : ℝ) * Real.exp (-A₀ * (N : ℝ))) := by field_simp [hN_pos.ne']
          _ ≤ C₀ * ((4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (real_mul_exp_neg_le hA₀_pos hN_pos.le) hC₀_pos.le
          _ = C₀ * (4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ)) := by ring
    _ ≤ (d : ℝ) * C₀ * (4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        calc ((d - 1 : ℕ) : ℝ) * (C₀ * (4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ)))
            ≤ (d : ℝ) * (C₀ * (4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d 1)) (by positivity)
          _ = (d : ℝ) * C₀ * (4 / A₀) * Real.exp (-(A₀ / 2) * (N : ℝ)) := by ring

/-- **Exponential decay of nonzero-pole double-pole residues** needed for Theorem `\ref{thm:varI}`:
for fixed $d \ge 1$, there exists $A > 0$ such that
$$\sum_{j=1}^{d-1} \mathrm{Res}_{s = \omega_{j,N}}
  \bigl((-1)^{N+1} K_N(s) \phi_N(s)^2\bigr) = O\bigl(e^{-A N}\bigr), \qquad N \to \infty.$$ -/
theorem sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp {d : ℕ} (hd : 1 ≤ d) :
    ∃ A > 0, (fun N : ℕ ↦
      ∑ s ∈ keepAllNonzeroZeros N d,
        TauCeti.Contour.residue
          (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z * (keepAllPhi N d z) ^ 2) s)
      =O[atTop] fun N : ℕ ↦ Real.exp (-A * (N : ℝ)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨1, zero_lt_one, ?_⟩
    simp only [keepAllNonzeroZeros_one, Finset.sum_empty]
    exact Asymptotics.isBigO_zero _ _
  obtain ⟨A₀, hA₀_pos, C₀, hC₀_pos, r, hr_pos, N₀, hdN₀, hbundle⟩ :=
    exists_nonzeroZeros_decay_bundle hd2
  let K_const : ℝ := (d : ℝ) * C₀ * ((2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) * (16 / A₀ ^ 2))
  refine ⟨A₀ / 2, half_pos hA₀_pos, Asymptotics.isBigO_iff.mpr ⟨K_const, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (max N₀ (max 1 (2 * d)))] with N hN
  have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_left 1 (2 * d)).trans ((le_max_right _ _).trans hN)
  have hN_2d : 2 * d ≤ N := (le_max_right 1 (2 * d)).trans ((le_max_right _ _).trans hN)
  have hdN : d ≤ N := hdN₀.trans hN_N₀
  obtain ⟨s, heq_set, hs_norm, hs_Icc, hderiv_ge, hkern_le⟩ := hbundle N hN_N₀
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, heq_set]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ w ∈ (Finset.Ico 1 d).image (fun j ↦ (N : ℂ) * s j),
        ‖TauCeti.Contour.residue
          (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z * (keepAllPhi N d z) ^ 2) w‖
      ≤ ∑ j ∈ Finset.Ico 1 d,
          ‖TauCeti.Contour.residue
            (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z * (keepAllPhi N d z) ^ 2)
            ((N : ℂ) * s j)‖ :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑ _j ∈ Finset.Ico 1 d,
          C₀ * ((2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) * (16 / A₀ ^ 2)) *
            Real.exp (-(A₀ / 2) * (N : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
        have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmem : (N : ℂ) * s j ∈ keepAllNonzeroZeros N d := by
          rw [heq_set]; exact Finset.mem_image_of_mem _ hj
        obtain ⟨hQ0, _⟩ := (mem_keepAllNonzeroZeros_iff hd hdN _).mp hmem
        have hkn_an : AnalyticAt ℂ
            (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z) ((N : ℂ) * s j) := by
          have hfac : ∀ k ∈ Finset.range (N + 1), (N : ℂ) * s j - (k : ℂ) ≠ 0 := by
            intro k hk h0
            have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hge := hs_Icc j hj ((k : ℝ) / (N : ℝ))
              ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN)⟩
            rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast] at hge
            have hmul : (N : ℂ) * (s j - (k : ℂ) / (N : ℂ)) = 0 := by
              calc (N : ℂ) * (s j - (k : ℂ) / (N : ℂ)) = (N : ℂ) * s j - (k : ℂ) := by
                    field_simp [hN_c]
                _ = 0 := h0
            have heq0 := (mul_eq_zero.mp hmul).resolve_left hN_c
            rw [heq0, norm_zero] at hge; linarith
          have heq : (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z) =
              fun z ↦ ((-1 : ℂ) ^ (N + 1) * (N.factorial : ℂ)) /
                ∏ k ∈ Finset.range (N + 1), (z - (k : ℂ)) := by
            ext z; rw [Complex.riceKernel_def]; ring
          rw [heq]
          exact analyticAt_const.div
            (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.sub analyticAt_const)
            (Finset.prod_ne_zero_iff.mpr hfac)
        rw [residue_mul_keepAllPhi_sq_of_eq_zero hd hdN hQ0 hkn_an]
        have hF_val : ‖(-1 : ℂ) ^ (N + 1) * Complex.riceKernel N ((N : ℂ) * s j)‖ =
            ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hF_deriv : ‖deriv (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z)
            ((N : ℂ) * s j)‖ ≤ (2 / r) * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
          rw [deriv_const_mul_field, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact norm_deriv_riceKernel_le hN1 hr_pos (hs_Icc j hj)
        have hQ2_bd := norm_iteratedDeriv_two_keepAllQ_le hN_2d (hs_norm j hj)
        have hQ1_bd := hderiv_ge j hj
        have hterm1 : ‖deriv (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z)
              ((N : ℂ) * s j) / (deriv (keepAllQ N d) ((N : ℂ) * s j)) ^ 2‖ ≤
            (2 / r) * (N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
          rw [norm_div, norm_pow]
          calc ‖deriv (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z) ((N : ℂ) * s j)‖ /
                ‖deriv (keepAllQ N d) ((N : ℂ) * s j)‖ ^ 2
              ≤ ((2 / r) * ‖Complex.riceKernel N ((N : ℂ) * s j)‖) / (1 / (N : ℝ)) ^ 2 :=
                div_le_div₀ (by positivity) hF_deriv (by positivity)
                  (pow_le_pow_left₀ (by positivity) hQ1_bd 2)
            _ = (2 / r) * (N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
                field_simp [hN0]
        have hterm2 : ‖((-1 : ℂ) ^ (N + 1) * Complex.riceKernel N ((N : ℂ) * s j)) *
              iteratedDeriv 2 (keepAllQ N d) ((N : ℂ) * s j) /
              (deriv (keepAllQ N d) ((N : ℂ) * s j)) ^ 3‖ ≤
            ((d : ℝ) ^ 2 * 7 ^ d * 4) * (N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
          rw [norm_div, norm_mul, norm_pow, hF_val]
          have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 :=
            le_self_pow₀ (Nat.one_le_cast.mpr hN1) (by decide)
          have h0 : ‖Complex.riceKernel N ((N : ℂ) * s j)‖ *
                ‖iteratedDeriv 2 (keepAllQ N d) ((N : ℂ) * s j)‖ /
                ‖deriv (keepAllQ N d) ((N : ℂ) * s j)‖ ^ 3 ≤
              ((d : ℝ) ^ 2 * 7 ^ d * 4) * (N : ℝ) * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
            calc ‖Complex.riceKernel N ((N : ℂ) * s j)‖ *
                  ‖iteratedDeriv 2 (keepAllQ N d) ((N : ℂ) * s j)‖ /
                  ‖deriv (keepAllQ N d) ((N : ℂ) * s j)‖ ^ 3
                ≤ (‖Complex.riceKernel N ((N : ℂ) * s j)‖ *
                    (((d : ℝ) ^ 2 * 7 ^ d * 4) / (N : ℝ) ^ 2)) / (1 / (N : ℝ)) ^ 3 :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_left hQ2_bd (norm_nonneg _)) (by positivity)
                    (pow_le_pow_left₀ (by positivity) hQ1_bd 3)
              _ = ((d : ℝ) ^ 2 * 7 ^ d * 4) * (N : ℝ) * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
                  field_simp [hN0]
          refine h0.trans ?_
          have hcoeff_nn : 0 ≤ (d : ℝ) ^ 2 * (7 : ℝ) ^ d * 4 := by positivity
          calc ((d : ℝ) ^ 2 * 7 ^ d * 4) * (N : ℝ) * ‖Complex.riceKernel N ((N : ℂ) * s j)‖
              = ((d : ℝ) ^ 2 * 7 ^ d * 4) * ((N : ℝ) * ‖Complex.riceKernel N ((N : ℂ) * s j)‖) := by
                ring
            _ ≤ ((d : ℝ) ^ 2 * 7 ^ d * 4) *
                  ((N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hN_le_sq (norm_nonneg _)) hcoeff_nn
            _ = ((d : ℝ) ^ 2 * 7 ^ d * 4) * (N : ℝ) ^ 2 *
                  ‖Complex.riceKernel N ((N : ℂ) * s j)‖ := by
                ring
        refine (norm_sub_le _ _).trans ?_
        calc ‖deriv (fun z ↦ (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N z) ((N : ℂ) * s j) /
                (deriv (keepAllQ N d) ((N : ℂ) * s j)) ^ 2‖ +
              ‖((-1 : ℂ) ^ (N + 1) * Complex.riceKernel N ((N : ℂ) * s j)) *
                iteratedDeriv 2 (keepAllQ N d) ((N : ℂ) * s j) /
                (deriv (keepAllQ N d) ((N : ℂ) * s j)) ^ 3‖
            ≤ (2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) *
                ((N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖) := by
              linarith [hterm1, hterm2,
                show (2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) *
                    ((N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖) =
                  (2 / r) * (N : ℝ) ^ 2 * ‖Complex.riceKernel N ((N : ℂ) * s j)‖ +
                    ((d : ℝ) ^ 2 * 7 ^ d * 4) * (N : ℝ) ^ 2 *
                      ‖Complex.riceKernel N ((N : ℂ) * s j)‖ by ring]
          _ ≤ (2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) *
                ((N : ℝ) ^ 2 * (C₀ * Real.exp (-A₀ * (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hkern_le j hj) (sq_nonneg _))
                (by positivity)
          _ = C₀ * ((2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) *
                ((N : ℝ) ^ 2 * Real.exp (-A₀ * (N : ℝ)))) := by ring
          _ ≤ C₀ * ((2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) *
                ((16 / A₀ ^ 2) * Real.exp (-(A₀ / 2) * (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (real_sq_mul_exp_neg_le hA₀_pos hN_pos.le)
                  (by positivity)) hC₀_pos.le
          _ = C₀ * ((2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) * (16 / A₀ ^ 2)) *
                Real.exp (-(A₀ / 2) * (N : ℝ)) := by ring
    _ ≤ K_const * Real.exp (-(A₀ / 2) * (N : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        let B_const : ℝ := C₀ * ((2 / r + (d : ℝ) ^ 2 * 7 ^ d * 4) * (16 / A₀ ^ 2)) *
          Real.exp (-(A₀ / 2) * (N : ℝ))
        calc ((d - 1 : ℕ) : ℝ) * B_const
            ≤ (d : ℝ) * B_const :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d 1)) (by positivity)
          _ = K_const * Real.exp (-(A₀ / 2) * (N : ℝ)) := by dsimp only [B_const, K_const]; ring

end Papers.arxiv_2607_01463
