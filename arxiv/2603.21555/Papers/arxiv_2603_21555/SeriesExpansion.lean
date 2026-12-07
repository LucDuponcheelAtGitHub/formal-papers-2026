module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   the secondary zeta function about $s=1$ and its coefficients", arXiv:2603.21555v2,
   https://arxiv.org/abs/2603.21555. Original paper copyright (c) 2026 Artur Kawalec, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2603_21555.LimitFormula

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Dirichlet-Type Series, Right-Half-Plane Continuation, and Power Series about `s = 1`

This module formalizes the complex-analytic derivations in Sections 1 and 2 of Artur Kawalec,
*On the series expansion of the secondary zeta function about $s=1$ and its coefficients*
(`arXiv:2603.21555v2`):

* `secondaryZetaSeries`: absolute convergence on $\Re(s) > 1$ (Eq. 1), holomorphicity, and
  termwise $m$-th derivatives $(-1)^m Z^{(m)}(s) = \sum_\gamma \log^m(\gamma) / \gamma^s$ (Eq. 10).
* `secondaryZetaMellinQ` and `secondaryZetaRightHalf`: Stieltjes integral identity and analytic
  continuation to $\Re(s) > 0$ (Eqs. 16–18).
* `auxCoeffC`, `auxCoeffY`, and `hasSum_secondaryStieltjesCoeff_regularPart`: power series
  expansions on $|s - 1| < 1$ matching the Stieltjes-type constants $C_n$ (Eqs. 19–25).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 4. Absolute Convergence and Termwise Derivatives of `Z(s)` on `Re(s) > 1` -/

/-- Secondary zeta Dirichlet-type series $Z(s) = \sum_{\gamma} \frac{1}{\gamma^s}$ over positive
ordinates $\gamma_k > 0$ (Equation 1,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L42-L45`). -/
noncomputable def secondaryZetaSeries (s : ℂ) : ℂ :=
  ∑' k : ℕ, 1 / (zetaOrd k : ℂ) ^ s

/-- Summability of $\sum_{k=0}^\infty \gamma_k^{-p}$ for every real exponent $p > 1$. -/
theorem summable_zetaOrd_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ 1 / (zetaOrd k) ^ p) := by
  obtain ⟨C₁, hC₁, hlog1⟩ := log_pow_le_const_mul_rpow 1 (ε := (p - 1) / 2) (by linarith)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let α : ℝ := (p + 1) / 2
  have hα1 : 1 < α := by dsimp [α]; linarith
  have hint_α : IntegrableOn (fun t : ℝ ↦ t ^ (-α)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint_domQ : IntegrableOn (fun t : ℝ ↦ (27 * C₁ + 2) * t ^ (-α - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (27 * C₁ + 2)
  let M : ℝ :=
    (C₁ / (2 * Real.pi)) * (∫ t in Set.Ioi (1 : ℝ), t ^ (-α)) +
      (27 * C₁ + 2) + 2 +
      p * (∫ t in Set.Ioi (1 : ℝ), (27 * C₁ + 2) * t ^ (-α - 1))
  refine summable_of_sum_le (c := M) (fun k ↦ by positivity [zetaOrd_pos k]) fun u ↦ ?_
  let T : ℝ := ((insert 0 u).sup' ⟨0, Finset.mem_insert_self 0 u⟩ zetaOrd) + 15
  have hT_ge15 : 15 ≤ T := by
    have hpos : 0 < zetaOrd 0 := zetaOrd_pos 0
    have hle := Finset.le_sup' zetaOrd (Finset.mem_insert_self 0 u)
    dsimp only [T]
    linarith
  have hT1 : 1 ≤ T := by linarith
  have hu_sub : u ⊆ zetaOrdFinsetLt T := by
    intro k hk
    rw [mem_zetaOrdFinsetLt]
    have hmem : k ∈ insert 0 u := Finset.mem_insert_of_mem hk
    have hle := Finset.le_sup' zetaOrd hmem
    dsimp only [T]
    linarith
  have hsum_le : (∑ k ∈ u, 1 / (zetaOrd k) ^ p) ≤
      ∑ k ∈ zetaOrdFinsetLt T, (zetaOrd k) ^ (-p) := by
    calc (∑ k ∈ u, 1 / (zetaOrd k) ^ p)
        ≤ ∑ k ∈ zetaOrdFinsetLt T, 1 / (zetaOrd k) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun k _ _ ↦ by positivity [zetaOrd_pos k]
      _ = ∑ k ∈ zetaOrdFinsetLt T, (zetaOrd k) ^ (-p) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [one_div, Real.rpow_neg (zetaOrd_pos k).le]
  have hφ : ∀ t ∈ Set.Icc 1 T,
      HasDerivAt (fun x : ℝ ↦ x ^ (-p)) (-p * t ^ (-p - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
  have hφ'_cont : ContinuousOn (fun t : ℝ ↦ -p * t ^ (-p - 1)) (Set.Icc 1 T) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).const_mul (-p)).continuousWithinAt
  have habel := sum_zetaOrdFinsetLt_eq_abel hT1 hφ hφ'_cont
  have hterm1 : (1 / (2 * Real.pi)) *
        (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * t ^ (-p)) ≤
      (C₁ / (2 * Real.pi)) * (∫ t in Set.Ioi (1 : ℝ), t ^ (-α)) := by
    rw [intervalIntegral.integral_of_le hT1]
    have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hf1_int : IntegrableOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi)) * t ^ (-p))
        (Set.Ioc 1 T) := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hq_ne : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' h2pi_pos.ne'
      have hl := ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
        (Real.continuousAt_log hq_ne) (continuousAt_id.div_const _)
      exact (hl.mul (continuousAt_id.rpow_const (Or.inl ht_pos.ne'))).continuousWithinAt
    have hpt1 : ∀ t ∈ Set.Ioc (1 : ℝ) T,
        Real.log (t / (2 * Real.pi)) * t ^ (-p) ≤ C₁ * t ^ (-α) := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1.le
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hlog_le : Real.log (t / (2 * Real.pi)) ≤ C₁ * t ^ ((p - 1) / 2) := by
        rw [Real.log_div ht_pos.ne' h2pi_pos.ne']
        have hl := hlog1 ht1
        rw [pow_one] at hl
        linarith
      calc Real.log (t / (2 * Real.pi)) * t ^ (-p)
          ≤ (C₁ * t ^ ((p - 1) / 2)) * t ^ (-p) :=
            mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg ht_pos.le _)
        _ = C₁ * (t ^ ((p - 1) / 2) * t ^ (-p)) := by ring
        _ = C₁ * t ^ (-α) := by
            rw [← Real.rpow_add ht_pos]
            congr 2
            dsimp [α]
            ring
    have hint_le1 : (∫ t in Set.Ioc (1 : ℝ) T, Real.log (t / (2 * Real.pi)) * t ^ (-p)) ≤
        C₁ * ∫ t in Set.Ioi (1 : ℝ), t ^ (-α) := by
      have hint_α_c : IntegrableOn (fun t : ℝ ↦ C₁ * t ^ (-α)) (Set.Ioi 1) :=
        hint_α.const_mul C₁
      have hnn_α : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun t : ℝ ↦ C₁ * t ^ (-α) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hC₁.le (Real.rpow_nonneg (lt_trans zero_lt_one ht).le _)
      calc (∫ t in Set.Ioc (1 : ℝ) T, Real.log (t / (2 * Real.pi)) * t ^ (-p))
          ≤ ∫ t in Set.Ioc (1 : ℝ) T, C₁ * t ^ (-α) :=
            MeasureTheory.setIntegral_mono_on hf1_int
              (hint_α_c.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt1
        _ ≤ ∫ t in Set.Ioi (1 : ℝ), C₁ * t ^ (-α) :=
            MeasureTheory.setIntegral_mono_set hint_α_c hnn_α
              (Set.Ioc_subset_Ioi_self.eventuallySubset)
        _ = C₁ * ∫ t in Set.Ioi (1 : ℝ), t ^ (-α) := MeasureTheory.integral_const_mul _ _
    calc (1 / (2 * Real.pi)) *
          (∫ t in Set.Ioc (1 : ℝ) T, Real.log (t / (2 * Real.pi)) * t ^ (-p))
        ≤ (1 / (2 * Real.pi)) * (C₁ * ∫ t in Set.Ioi (1 : ℝ), t ^ (-α)) :=
          mul_le_mul_of_nonneg_left hint_le1 (by positivity)
      _ = (C₁ / (2 * Real.pi)) * ∫ t in Set.Ioi (1 : ℝ), t ^ (-α) := by ring
  have hterm2 : T ^ (-p) * zeroCountQ T ≤ 27 * C₁ + 2 := by
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hQ := (le_abs_self _).trans (abs_zeroCountQ_le hT1)
    have hl := hlog1 hT1
    rw [pow_one] at hl
    have hpow_le1 : T ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
    have hpow_le2 : T ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
    calc T ^ (-p) * zeroCountQ T
        ≤ T ^ (-p) * (27 * (C₁ * T ^ ((p - 1) / 2)) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hT_pos.le _)
      _ = 27 * C₁ * (T ^ (-p) * T ^ ((p - 1) / 2)) + 2 * T ^ (-p) := by ring
      _ = 27 * C₁ * T ^ (-α) + 2 * T ^ (-p) := by
          rw [← Real.rpow_add hT_pos]
          congr 3
          dsimp [α]
          ring
      _ ≤ 27 * C₁ * 1 + 2 * 1 := by nlinarith [hC₁, hpow_le1, hpow_le2]
      _ = 27 * C₁ + 2 := by ring
  have hterm3 : -((1 : ℝ) ^ (-p) * zeroCountQ 1) ≤ 2 := by
    have hq1 := (abs_le.mp (abs_zeroCountQ_le (le_rfl : (1 : ℝ) ≤ 1))).1
    rw [Real.log_one, mul_zero, zero_add] at hq1
    have h1p : (1 : ℝ) ^ (-p) * zeroCountQ 1 = zeroCountQ 1 := by
      rw [Real.one_rpow, one_mul]
    linarith [hq1, h1p]
  have hterm4 : -(∫ t in (1 : ℝ)..T, (-p * t ^ (-p - 1)) * zeroCountQ t) ≤
      p * ∫ t in Set.Ioi (1 : ℝ), (27 * C₁ + 2) * t ^ (-α - 1) := by
    have heq : -(∫ t in (1 : ℝ)..T, (-p * t ^ (-p - 1)) * zeroCountQ t) =
        p * ∫ t in Set.Ioc (1 : ℝ) T, t ^ (-p - 1) * zeroCountQ t := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hT1,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    rw [heq]
    have hQ_int := (intervalIntegrable_zeroCountQ zero_lt_one
      (lt_of_lt_of_le zero_lt_one hT1)).continuousOn_mul (g := fun t : ℝ ↦ t ^ (-p - 1)) (by
      rw [uIcc_of_le hT1]
      intro t ht
      exact (continuousAt_id.rpow_const
        (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')).continuousWithinAt)
    have hQ_int' : IntegrableOn (fun t : ℝ ↦ t ^ (-p - 1) * zeroCountQ t) (Set.Ioc 1 T) :=
      hQ_int.1
    have hpt4 : ∀ t ∈ Set.Ioc (1 : ℝ) T,
        t ^ (-p - 1) * zeroCountQ t ≤ (27 * C₁ + 2) * t ^ (-α - 1) := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1.le
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hQ := (le_abs_self _).trans (abs_zeroCountQ_le ht1)
      have hl := hlog1 ht1
      rw [pow_one] at hl
      have hpow_le : t ^ (-p - 1) ≤ t ^ (-α - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [α]; linarith)
      calc t ^ (-p - 1) * zeroCountQ t
          ≤ t ^ (-p - 1) * (27 * (C₁ * t ^ ((p - 1) / 2)) + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht_pos.le _)
        _ = 27 * C₁ * (t ^ (-p - 1) * t ^ ((p - 1) / 2)) + 2 * t ^ (-p - 1) := by ring
        _ = 27 * C₁ * t ^ (-α - 1) + 2 * t ^ (-p - 1) := by
            rw [← Real.rpow_add ht_pos]
            congr 3
            dsimp [α]
            ring
        _ ≤ 27 * C₁ * t ^ (-α - 1) + 2 * t ^ (-α - 1) := by linarith
        _ = (27 * C₁ + 2) * t ^ (-α - 1) := by ring
    have hint_le4 : (∫ t in Set.Ioc (1 : ℝ) T, t ^ (-p - 1) * zeroCountQ t) ≤
        ∫ t in Set.Ioi (1 : ℝ), (27 * C₁ + 2) * t ^ (-α - 1) := by
      have hnn4 : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
          fun t : ℝ ↦ (27 * C₁ + 2) * t ^ (-α - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (lt_trans zero_lt_one ht).le _)
      calc (∫ t in Set.Ioc (1 : ℝ) T, t ^ (-p - 1) * zeroCountQ t)
          ≤ ∫ t in Set.Ioc (1 : ℝ) T, (27 * C₁ + 2) * t ^ (-α - 1) :=
            MeasureTheory.setIntegral_mono_on hQ_int'
              (hint_domQ.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt4
        _ ≤ ∫ t in Set.Ioi (1 : ℝ), (27 * C₁ + 2) * t ^ (-α - 1) :=
            MeasureTheory.setIntegral_mono_set hint_domQ hnn4
              (Set.Ioc_subset_Ioi_self.eventuallySubset)
    exact mul_le_mul_of_nonneg_left hint_le4 (by linarith)
  dsimp only [M]
  linarith [hsum_le, habel, hterm1, hterm2, hterm3, hterm4]

/-- Absolute convergence of $\sum_{\gamma_k} \frac{(\log \gamma_k)^m}{\gamma_k^s}$ for every
$m \in \mathbb{N}$ and $\Re(s) > 1$. -/
theorem summable_norm_log_pow_div_zetaOrd_cpow (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ ‖((Real.log (zetaOrd k)) ^ m : ℂ) / (zetaOrd k : ℂ) ^ s‖) := by
  let ε : ℝ := (s.re - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC, hlog⟩ := log_pow_le_const_mul_rpow m hε
  have hsum_dom : Summable (fun k : ℕ ↦ C * (1 / (zetaOrd k) ^ (s.re - ε))) :=
    (summable_zetaOrd_rpow_neg (by dsimp [ε]; linarith)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_dom
  have hk_pos : 0 < zetaOrd k := zetaOrd_pos k
  have hk1 : 1 ≤ zetaOrd k := (one_lt_zetaOrd k).le
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hk1),
    norm_ofReal_cpow hk_pos]
  calc (Real.log (zetaOrd k)) ^ m / (zetaOrd k) ^ s.re
      ≤ (C * (zetaOrd k) ^ ε) / (zetaOrd k) ^ s.re :=
        div_le_div_of_nonneg_right (hlog hk1) (Real.rpow_nonneg hk_pos.le _)
    _ = C * ((zetaOrd k) ^ ε * (zetaOrd k) ^ (-s.re)) := by
        rw [Real.rpow_neg hk_pos.le, div_eq_mul_inv]
        ring
    _ = C * (zetaOrd k) ^ (-(s.re - ε)) := by
        rw [← Real.rpow_add hk_pos]
        congr 2
        ring
    _ = C * (1 / (zetaOrd k) ^ (s.re - ε)) := by
        rw [Real.rpow_neg hk_pos.le, one_div]

/-- Absolute convergence of the secondary zeta series $Z(s) = \sum_\gamma \gamma^{-s}$ for
$\Re(s) > 1$ (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L42-L45`). -/
theorem summable_norm_secondaryZetaSeries {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ ‖1 / (zetaOrd k : ℂ) ^ s‖) := by
  simpa using summable_norm_log_pow_div_zetaOrd_cpow 0 hs

/-- Summability of the secondary zeta series $Z(s) = \sum_\gamma \gamma^{-s}$ for $\Re(s) > 1$. -/
theorem summable_secondaryZetaSeries {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ ↦ 1 / (zetaOrd k : ℂ) ^ s) :=
  (summable_norm_secondaryZetaSeries hs).of_norm

/-- Auxiliary signed logarithmic ordinate series
$\sum_{k=0}^\infty (-1)^m \frac{(\log \gamma_k)^m}{\gamma_k^s}$. -/
noncomputable def secondaryZetaDerivSeries (m : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ m * (((Real.log (zetaOrd k)) ^ m : ℂ) / (zetaOrd k : ℂ) ^ s)

/-- Term-by-term complex derivative of `secondaryZetaDerivSeries m` on $\Re(s) > 1$. -/
theorem hasDerivAt_secondaryZetaDerivSeries (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (secondaryZetaDerivSeries m) (secondaryZetaDerivSeries (m + 1) s) s := by
  let r : ℝ := (s.re - 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let σ₀ : ℝ := (1 + s.re) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  have hball_re : ∀ y ∈ Metric.ball s r, σ₀ ≤ y.re := by
    intro y hy
    rw [Metric.mem_ball, Complex.dist_eq] at hy
    have habs : |y.re - s.re| < r := (Complex.abs_re_le_norm (y - s)).trans_lt hy
    rw [abs_lt] at habs
    dsimp [r, σ₀] at habs ⊢
    linarith
  let g : ℕ → ℂ → ℂ := fun k z ↦
    (-1 : ℂ) ^ m * (((Real.log (zetaOrd k)) ^ m : ℂ) / (zetaOrd k : ℂ) ^ z)
  let g' : ℕ → ℂ → ℂ := fun k z ↦
    (-1 : ℂ) ^ (m + 1) * (((Real.log (zetaOrd k)) ^ (m + 1) : ℂ) / (zetaOrd k : ℂ) ^ z)
  let u : ℕ → ℝ := fun k ↦
    ‖((Real.log (zetaOrd k)) ^ (m + 1) : ℂ) / (zetaOrd k : ℂ) ^ (σ₀ : ℂ)‖
  have hu : Summable u :=
    summable_norm_log_pow_div_zetaOrd_cpow (m + 1) (by simpa using hσ₀)
  have hg_deriv : ∀ k y, HasDerivAt (g k) (g' k y) y := by
    intro k y
    have hd := (hasDerivAt_inv_ofReal_cpow (zetaOrd_pos k) y).const_mul
      ((-1 : ℂ) ^ m * ((Real.log (zetaOrd k)) ^ m : ℂ))
    have hfun : (fun z : ℂ ↦
        (-1 : ℂ) ^ m * ((Real.log (zetaOrd k)) ^ m : ℂ) * (1 / (zetaOrd k : ℂ) ^ z)) = g k := by
      ext z
      dsimp [g]
      ring
    rw [hfun] at hd
    refine hd.congr_deriv ?_
    dsimp only [g']
    rw [pow_succ (-1 : ℂ) m, pow_succ ((Real.log (zetaOrd k) : ℂ)) m]
    ring
  have hg_bd : ∀ k y, y ∈ Metric.ball s r → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hy_re := hball_re y hy
    have hk_pos := zetaOrd_pos k
    have hk1 := (one_lt_zetaOrd k).le
    dsimp only [g', u]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, norm_div,
      norm_ofReal_cpow hk_pos y, norm_ofReal_cpow hk_pos (σ₀ : ℂ), Complex.ofReal_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hk_pos σ₀)
      (Real.rpow_le_rpow_of_exponent_le hk1 hy_re)
  have hg0 : Summable (fun k ↦ g k s) := by
    refine Summable.of_norm ?_
    have hsm := summable_norm_log_pow_div_zetaOrd_cpow m hs
    refine hsm.congr fun k ↦ ?_
    dsimp only [g]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball s r).isPreconnected (fun k y _ ↦ hg_deriv k y) hg_bd
    (Metric.mem_ball_self hr) hg0 (Metric.mem_ball_self hr)

/-- Holomorphicity of `secondaryZetaSeries` on the open half-plane $\{s \in \mathbb{C} \mid
\Re(s) > 1\}$. -/
theorem differentiableOn_secondaryZetaSeries :
    DifferentiableOn ℂ secondaryZetaSeries {s : ℂ | 1 < s.re} := by
  intro s hs
  have heq : secondaryZetaSeries = secondaryZetaDerivSeries 0 := by
    ext z
    simp [secondaryZetaSeries, secondaryZetaDerivSeries]
  rw [heq]
  exact (hasDerivAt_secondaryZetaDerivSeries 0 hs).differentiableAt.differentiableWithinAt

/-- Exact equality `iteratedDeriv m secondaryZetaSeries s = secondaryZetaDerivSeries m s` on
$\Re(s) > 1$. -/
theorem iteratedDeriv_secondaryZetaSeries_eq (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv m secondaryZetaSeries s = secondaryZetaDerivSeries m s := by
  induction m generalizing s with
  | zero =>
    simp [secondaryZetaSeries, secondaryZetaDerivSeries]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv m secondaryZetaSeries =ᶠ[𝓝 s] secondaryZetaDerivSeries m := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact ih hz
    rw [hev.deriv_eq, (hasDerivAt_secondaryZetaDerivSeries m hs).deriv]

/-- Equation (10) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L99-L101`):
for every
$m \in \mathbb{N}$ and $\Re(s) > 1$,
$$(-1)^m Z^{(m)}(s) = \sum_{\gamma} \frac{\log^m(\gamma)}{\gamma^s}.$$ -/
theorem neg_one_pow_mul_iteratedDeriv_secondaryZetaSeries (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (-1 : ℂ) ^ m * iteratedDeriv m secondaryZetaSeries s =
      ∑' k : ℕ, ((Real.log (zetaOrd k)) ^ m : ℂ) / (zetaOrd k : ℂ) ^ s := by
  rw [iteratedDeriv_secondaryZetaSeries_eq m hs, secondaryZetaDerivSeries, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-! ### 5. Stieltjes Integral Continuation to `Re(s) > 0` and Power Series on `|s - 1| < 1` -/

/-- Mellin-type integral $\int_1^\infty Q(t) t^{-s-1}\,dt$ in Equation (18)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L159-L162`). -/
@[expose] noncomputable def secondaryZetaMellinQ (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (1 : ℝ), (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Definitional formula for `secondaryZetaMellinQ`. -/
theorem secondaryZetaMellinQ_def (s : ℂ) :
    secondaryZetaMellinQ s =
      ∫ t in Set.Ici (1 : ℝ), (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1) :=
  rfl

/-- Integrability of $t \mapsto (\log t)^j Q(t) t^{-s-1}$ on $[1, \infty)$ for all
$j \in \mathbb{N}$
and $\Re(s) > 0$ (unconditionally, hence also under `RiemannHypothesis`). -/
theorem integrableOn_log_pow_mul_zeroCountQ_mul_cpow (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ ((Real.log t) ^ j : ℂ) * (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ici 1) := by
  let ε : ℝ := s.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C₁, hC₁, hlog1⟩ := log_pow_le_const_mul_rpow (j + 1) (ε := ε) hε
  obtain ⟨C₀, hC₀, hlog0⟩ := log_pow_le_const_mul_rpow j (ε := ε) hε
  have hdom : IntegrableOn (fun t : ℝ ↦ (27 * C₁ + 2 * C₀) * t ^ (-1 - ε)) (Set.Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (27 * C₁ + 2 * C₀)
  have hmeas_log : AEStronglyMeasurable (fun t : ℝ ↦ ((Real.log t) ^ j : ℂ))
      (volume.restrict (Set.Ici (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log ht_pos.ne')).pow j).continuousWithinAt
  have hmeas_cpow : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ici (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    exact (hasDerivAt_ofReal_cpow ht_pos (-s - 1)).continuousAt.continuousWithinAt
  have hmeas_Q : AEStronglyMeasurable (fun t : ℝ ↦ (zeroCountQ t : ℂ))
      (volume.restrict (Set.Ici (1 : ℝ))) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_zeroCountQ_Ici
  refine hdom.mono' ((hmeas_log.mul hmeas_Q).mul hmeas_cpow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht1 : 1 ≤ t := ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg ht1), Complex.norm_real, Real.norm_eq_abs,
    norm_ofReal_cpow ht_pos (-s - 1)]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  have hQ := abs_zeroCountQ_le ht1
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
  calc (Real.log t) ^ j * |zeroCountQ t| * t ^ (-s.re - 1)
      ≤ (Real.log t) ^ j * (27 * Real.log t + 2) * t ^ (-s.re - 1) := by
        gcongr
    _ = (27 * (Real.log t) ^ (j + 1) + 2 * (Real.log t) ^ j) * t ^ (-s.re - 1) := by
        rw [pow_succ]
        ring
    _ ≤ (27 * (C₁ * t ^ ε) + 2 * (C₀ * t ^ ε)) * t ^ (-s.re - 1) := by
        have hl1 := hlog1 ht1
        have hl0 := hlog0 ht1
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
    _ = (27 * C₁ + 2 * C₀) * (t ^ ε * t ^ (-s.re - 1)) := by ring
    _ = (27 * C₁ + 2 * C₀) * t ^ (-1 - ε) := by
        rw [← Real.rpow_add ht_pos]
        congr 2
        dsimp [ε]
        ring

/-- Convergence of the integral in Equation (18) for $\Re(s) > 0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L159-L162`). -/
theorem integrableOn_zeroCountQ_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ici 1) := by
  simpa using integrableOn_log_pow_mul_zeroCountQ_mul_cpow 0 hs

/-- Holomorphicity of `secondaryZetaMellinQ` on $\{s \in \mathbb{C} \mid \Re(s) > 0\}$. -/
theorem differentiableOn_secondaryZetaMellinQ :
    DifferentiableOn ℂ secondaryZetaMellinQ {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  let r : ℝ := s₀.re / 2
  have hr : 0 < r := by dsimp [r]; linarith [Set.mem_ofPred_eq.mp hs₀]
  have hball_re : ∀ x ∈ Metric.ball s₀ r, r ≤ x.re := by
    intro x hx
    rw [Metric.mem_ball, Complex.dist_eq] at hx
    have habs : |x.re - s₀.re| < r := (Complex.abs_re_le_norm (x - s₀)).trans_lt hx
    rw [abs_lt] at habs
    dsimp [r] at habs ⊢
    linarith
  let F : ℂ → ℝ → ℂ := fun s t ↦ (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -(Real.log t : ℂ) * (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1)
  let bound : ℝ → ℝ := fun t ↦
    ‖((Real.log t) ^ 1 : ℂ) * (zeroCountQ t : ℂ) * (t : ℂ) ^ (-(r : ℂ) - 1)‖
  have hF_meas : ∀ᶠ x in 𝓝 s₀, AEStronglyMeasurable (F x) (volume.restrict (Set.Ici 1)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with x hx
    exact (integrableOn_zeroCountQ_mul_cpow
      (lt_of_lt_of_le hr (hball_re x hx))).aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ici 1)) :=
    integrableOn_zeroCountQ_mul_cpow hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ici 1)) := by
    have hi := (integrableOn_log_pow_mul_zeroCountQ_mul_cpow 1 hs₀).neg
    refine hi.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    dsimp [F']
    ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ici 1)) :=
    (integrableOn_log_pow_mul_zeroCountQ_mul_cpow 1 (s := (r : ℂ)) (by simpa using hr)).norm
  have h_bound : ∀ᵐ t ∂volume.restrict (Set.Ici (1 : ℝ)), ∀ x ∈ Metric.ball s₀ r,
      ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht x hx
    have ht1 : 1 ≤ t := ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hx_re := hball_re x hx
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, pow_one,
      norm_ofReal_cpow ht_pos (-x - 1), norm_ofReal_cpow ht_pos (-(r : ℂ) - 1)]
    have hre1 : (-x - 1).re = -x.re - 1 := by simp
    have hre2 : (-(r : ℂ) - 1).re = -r - 1 := by simp
    rw [hre1, hre2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity)
  have h_diff : ∀ᵐ t ∂volume.restrict (Set.Ici (1 : ℝ)), ∀ x ∈ Metric.ball s₀ r,
      HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht x _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    refine ((hasDerivAt_ofReal_cpow_neg_sub_one ht_pos x).const_mul
      (zeroCountQ t : ℂ)).congr_deriv ?_
    dsimp [F']
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hr) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

/-- Right-half-plane analytic continuation formula from Equation (17)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L154-L156`):
$$\frac{1}{2\pi(s-1)^2} - \frac{\log(2\pi)}{2\pi(s-1)} + B_0 +
s \int_1^\infty Q(t) t^{-s-1}\,dt.$$ -/
@[expose] noncomputable def secondaryZetaRightHalf (s : ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
    (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
    (lowerConstB 0 : ℂ) + s * secondaryZetaMellinQ s

/-- Definitional formula for `secondaryZetaRightHalf`. -/
theorem secondaryZetaRightHalf_def (s : ℂ) :
    secondaryZetaRightHalf s =
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
        (lowerConstB 0 : ℂ) + s * secondaryZetaMellinQ s :=
  rfl

/-- Holomorphicity of `secondaryZetaRightHalf` on $\{s \in \mathbb{C} \mid \Re(s) > 0 \wedge
s \ne 1\}$. -/
theorem differentiableOn_secondaryZetaRightHalf :
    DifferentiableOn ℂ secondaryZetaRightHalf {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  intro s ⟨hs_re, hs_ne⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (2 * (Real.pi : ℂ) * (z - 1) ^ 2)) s :=
    differentiableAt_const _ |>.div
      ((differentiableAt_const _).mul ((differentiableAt_id.sub_const 1).pow 2))
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (pow_ne_zero 2 hsub_ne))
  have hd2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (z - 1))) s :=
    differentiableAt_const _ |>.div
      ((differentiableAt_const _).mul (differentiableAt_id.sub_const 1))
      (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hsub_ne)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdQ : DifferentiableAt ℂ secondaryZetaMellinQ s :=
    (differentiableOn_secondaryZetaMellinQ s hs_re).differentiableAt (hopen.mem_nhds hs_re)
  exact (((hd1.sub hd2).add (differentiableAt_const _)).add
    (differentiableAt_id.mul hdQ)).differentiableWithinAt

/-- Equations (16)–(17) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L140-L156`):
for every
$s \in \mathbb{C}$ with $\Re(s) > 1$,
$$Z(s) = \frac{1}{2\pi(s-1)^2} - \frac{\log(2\pi)}{2\pi(s-1)} + B_0 +
s \int_1^\infty Q(t) t^{-s-1}\,dt.$$ -/
theorem secondaryZetaSeries_eq_rightHalf {s : ℂ} (hs : 1 < s.re) :
    secondaryZetaSeries s = secondaryZetaRightHalf s := by
  have hs0 : 0 < s.re := by linarith
  have hs_ne1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    linarith
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- 1. Partial sums over `zetaOrdFinsetLt T` converge to `secondaryZetaSeries s` as `T → ∞`.
  have hlim_lhs : Tendsto
      (fun T : ℝ ↦ ∑ k ∈ zetaOrdFinsetLt T, (zetaOrd k : ℂ) ^ (-s))
      atTop (𝓝 (secondaryZetaSeries s)) := by
    have hhas : Tendsto (fun F : Finset ℕ ↦ ∑ k ∈ F, 1 / (zetaOrd k : ℂ) ^ s)
        atTop (𝓝 (secondaryZetaSeries s)) :=
      (summable_secondaryZetaSeries hs).hasSum
    have hfin_lim : Tendsto zetaOrdFinsetLt atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro F
      let T₀ : ℝ := ((insert 0 F).sup' ⟨0, Finset.mem_insert_self 0 F⟩ zetaOrd) + 15
      refine ⟨T₀, fun T hT k hk ↦ ?_⟩
      rw [mem_zetaOrdFinsetLt]
      have hmem : k ∈ insert 0 F := Finset.mem_insert_of_mem hk
      have hle := Finset.le_sup' zetaOrd hmem
      dsimp only [T₀] at hT
      linarith
    refine (hhas.comp hfin_lim).congr fun T ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ofReal_cpow_eq_exp (zetaOrd_pos k) (-s), neg_mul, Complex.exp_neg,
      ← ofReal_cpow_eq_exp (zetaOrd_pos k) s, one_div]
  -- 2. Main logarithmic integral on `[1, T]` has explicit antiderivative.
  let G : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (1 - s) / (1 - s) * (Real.log (t / (2 * Real.pi)) : ℂ) -
      (t : ℂ) ^ (1 - s) / (1 - s) ^ 2
  have hG_int : ∀ T : ℝ, 1 ≤ T →
      (1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) : ℂ) * (t : ℂ) ^ (-s)) =
        (1 / (2 * (Real.pi : ℂ))) * (G T - G 1) := by
    intro T hT
    congr 1
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) T,
        HasDerivAt G ((Real.log (t / (2 * Real.pi)) : ℂ) * (t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [uIcc_of_le hT] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hd_pow := (hasDerivAt_ofReal_cpow ht_pos (1 - s)).div_const (1 - s)
      have hd_log : HasDerivAt (fun x : ℝ ↦ (Real.log (x / (2 * Real.pi)) : ℂ))
          (((t⁻¹ : ℝ) : ℂ)) t := by
        have hl : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) (t⁻¹) t := by
          have h1 := (Real.hasDerivAt_log (div_pos ht_pos h2pi_pos).ne').comp t
            ((hasDerivAt_id t).div_const (2 * Real.pi))
          change HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) _ t at h1
          exact h1.congr_deriv (by field_simp [ht_pos.ne', h2pi_pos.ne'])
        exact hl.ofReal_comp
      have hd1 := hd_pow.mul hd_log
      have hd2 := (hasDerivAt_ofReal_cpow ht_pos (1 - s)).div_const ((1 - s) ^ 2)
      refine (hd1.sub hd2).congr_deriv ?_
      have hexp_eq : (1 - s : ℂ) - 1 = -s := by ring
      have hpow_mul : (t : ℂ) ^ (1 - s) * ((t⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (-s) := by
        rw [ofReal_cpow_eq_exp ht_pos (1 - s), ofReal_cpow_eq_exp ht_pos (-s),
          show (1 - s) * (Real.log t : ℂ) = (-s) * (Real.log t : ℂ) + (Real.log t : ℂ) by ring,
          Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht_pos, Complex.ofReal_inv]
        field_simp [ht_ne]
      rw [hexp_eq, show (t : ℂ) ^ (1 - s) / (1 - s) * ((t⁻¹ : ℝ) : ℂ) =
        ((t : ℂ) ^ (1 - s) * ((t⁻¹ : ℝ) : ℂ)) / (1 - s) by ring, hpow_mul]
      field_simp [h1s_ne]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi)) : ℂ) * (t : ℂ) ^ (-s)) (Set.Icc 1 T) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hq_ne : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' h2pi_pos.ne'
      have hl : ContinuousAt (fun x : ℝ ↦ (Real.log (x / (2 * Real.pi)) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
            (Real.continuousAt_log hq_ne) (continuousAt_id.div_const _))
      exact (hl.mul (hasDerivAt_ofReal_cpow ht_pos (-s)).continuousAt).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hT)
  -- 3. Show `G T → 0` and `(T : ℂ) ^ (-s) * zeroCountQ T → 0` as `T → ∞`.
  have hG_tendsto : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let δ : ℝ := (s.re - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨C, hC, hlog⟩ := log_pow_le_const_mul_rpow 1 (ε := δ) hδ
    have hrpow_lim : Tendsto (fun T : ℝ ↦ T ^ (-δ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hδ
    have hub_lim : Tendsto
        (fun T : ℝ ↦ ((C + |Real.log (2 * Real.pi)|) / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2) * T ^ (-δ))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hrpow_lim.const_mul
        ((C + |Real.log (2 * Real.pi)|) / ‖1 - s‖ + 1 / ‖1 - s‖ ^ 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    dsimp only [G]
    have htri := norm_sub_le
      ((T : ℂ) ^ (1 - s) / (1 - s) * (Real.log (T / (2 * Real.pi)) : ℂ))
      ((T : ℂ) ^ (1 - s) / (1 - s) ^ 2)
    rw [norm_mul, norm_div, norm_div, norm_pow, norm_ofReal_cpow hT_pos (1 - s),
      Complex.norm_real, Real.norm_eq_abs] at htri
    have hre1 : (1 - s).re = 1 - s.re := by simp
    rw [hre1] at htri
    have hlog_abs : |Real.log (T / (2 * Real.pi))| ≤ C * T ^ δ + |Real.log (2 * Real.pi)| := by
      rw [Real.log_div hT_pos.ne' h2pi_pos.ne']
      have hl := hlog hT
      rw [pow_one] at hl
      have habs := abs_sub (Real.log T) (Real.log (2 * Real.pi))
      rw [abs_of_nonneg (Real.log_nonneg hT)] at habs
      linarith
    have hpow_le : T ^ (1 - s.re) ≤ T ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le hT (by dsimp [δ]; linarith)
    have hpow_mul : T ^ (1 - s.re) * T ^ δ = T ^ (-δ) := by
      rw [← Real.rpow_add hT_pos]
      congr 1
      dsimp [δ]
      ring
    have hb1 : T ^ (1 - s.re) / ‖1 - s‖ * |Real.log (T / (2 * Real.pi))| ≤
        ((C + |Real.log (2 * Real.pi)|) / ‖1 - s‖) * T ^ (-δ) := by
      calc T ^ (1 - s.re) / ‖1 - s‖ * |Real.log (T / (2 * Real.pi))|
          ≤ T ^ (1 - s.re) / ‖1 - s‖ * (C * T ^ δ + |Real.log (2 * Real.pi)|) :=
            mul_le_mul_of_nonneg_left hlog_abs (by positivity)
        _ = (C / ‖1 - s‖) * (T ^ (1 - s.re) * T ^ δ) +
              (|Real.log (2 * Real.pi)| / ‖1 - s‖) * T ^ (1 - s.re) := by ring
        _ = (C / ‖1 - s‖) * T ^ (-δ) +
              (|Real.log (2 * Real.pi)| / ‖1 - s‖) * T ^ (1 - s.re) := by rw [hpow_mul]
        _ ≤ (C / ‖1 - s‖) * T ^ (-δ) +
              (|Real.log (2 * Real.pi)| / ‖1 - s‖) * T ^ (-δ) := by gcongr
        _ = ((C + |Real.log (2 * Real.pi)|) / ‖1 - s‖) * T ^ (-δ) := by ring
    have hb2 : T ^ (1 - s.re) / ‖1 - s‖ ^ 2 ≤ (1 / ‖1 - s‖ ^ 2) * T ^ (-δ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hpow_le (sq_nonneg _)
    linarith [htri, hb1, hb2]
  have hQT_tendsto : Tendsto (fun T : ℝ ↦ (T : ℂ) ^ (-s) * (zeroCountQ T : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, hC, hlog⟩ := log_pow_le_const_mul_rpow 1 (ε := s.re / 2) (by linarith)
    have hrpow_lim : Tendsto (fun T : ℝ ↦ T ^ (-(s.re / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hub_lim2 : Tendsto (fun T : ℝ ↦ (27 * C + 2) * T ^ (-(s.re / 2))) atTop (𝓝 0) := by
      simpa [mul_zero] using hrpow_lim.const_mul (27 * C + 2)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub_lim2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    rw [norm_mul, norm_ofReal_cpow hT_pos (-s), Complex.norm_real, Real.norm_eq_abs]
    have hre : (-s).re = -s.re := by simp
    rw [hre]
    have hQ := abs_zeroCountQ_le hT
    have hl := hlog hT
    rw [pow_one] at hl
    have hpow_le : T ^ (-s.re) ≤ T ^ (-(s.re / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    calc T ^ (-s.re) * |zeroCountQ T|
        ≤ T ^ (-s.re) * (27 * (C * T ^ (s.re / 2)) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hT_pos.le _)
      _ = 27 * C * (T ^ (-s.re) * T ^ (s.re / 2)) + 2 * T ^ (-s.re) := by ring
      _ = 27 * C * T ^ (-(s.re / 2)) + 2 * T ^ (-s.re) := by
          rw [← Real.rpow_add hT_pos]
          congr 3
          ring
      _ ≤ 27 * C * T ^ (-(s.re / 2)) + 2 * T ^ (-(s.re / 2)) := by linarith
      _ = (27 * C + 2) * T ^ (-(s.re / 2)) := by ring
  -- 4. Interval integral of `s * Q(t) * t^(-s-1)` converges to `s * secondaryZetaMellinQ s`.
  have hint_tendsto : Tendsto
      (fun T : ℝ ↦ s * ∫ t in (1 : ℝ)..T, (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (s * secondaryZetaMellinQ s)) := by
    rw [secondaryZetaMellinQ, MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hi := integrableOn_zeroCountQ_mul_cpow hs0
    rw [integrableOn_Ici_iff_integrableOn_Ioi] at hi
    exact (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id).const_mul s
  -- 5. Combine via `sum_zetaOrdFinsetLt_complex_eq_abel` as `T → ∞`.
  have hG1 : (1 / (2 * (Real.pi : ℂ))) * (0 - G 1) =
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) := by
    dsimp only [G]
    rw [Complex.ofReal_one, Complex.one_cpow, one_div (2 * Real.pi), Real.log_inv,
      Complex.ofReal_neg]
    field_simp [hpi_ne, h1s_ne, hs1_ne]
    ring
  have hrhs_tendsto : Tendsto
      (fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) * (G T - G 1) +
          (T : ℂ) ^ (-s) * (zeroCountQ T : ℂ) - (zeroCountQ 1 : ℂ) +
          s * ∫ t in (1 : ℝ)..T, (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (secondaryZetaRightHalf s)) := by
    have h1 := ((hG_tendsto.sub_const (G 1)).const_mul (1 / (2 * (Real.pi : ℂ)))).add hQT_tendsto
    have h2 := (h1.sub_const (zeroCountQ 1 : ℂ)).add hint_tendsto
    have hlim_eq : (1 / (2 * (Real.pi : ℂ))) * (0 - G 1) + 0 - (zeroCountQ 1 : ℂ) +
        s * secondaryZetaMellinQ s = secondaryZetaRightHalf s := by
      rw [hG1, secondaryZetaRightHalf, lowerConstB_zero, Complex.ofReal_neg]
      ring
    rwa [hlim_eq] at h2
  have hev_eq : (fun T : ℝ ↦ ∑ k ∈ zetaOrdFinsetLt T, (zetaOrd k : ℂ) ^ (-s)) =ᶠ[atTop]
      fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) * (G T - G 1) +
          (T : ℂ) ^ (-s) * (zeroCountQ T : ℂ) - (zeroCountQ 1 : ℂ) +
          s * ∫ t in (1 : ℝ)..T, (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hφ : ∀ t ∈ Set.Icc 1 T,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t :=
      fun t ht ↦ hasDerivAt_ofReal_cpow (lt_of_lt_of_le zero_lt_one ht.1) (-s)
    have hφ'_cont : ContinuousOn (fun t : ℝ ↦ (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc 1 T) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      exact ((hasDerivAt_ofReal_cpow ht_pos (-s - 1)).continuousAt.const_mul
        (-s)).continuousWithinAt
    rw [sum_zetaOrdFinsetLt_complex_eq_abel hT hφ hφ'_cont, hG_int T hT, Complex.ofReal_one,
      Complex.one_cpow, one_mul]
    have hint_s : -(∫ t in (1 : ℝ)..T, ((-s) * (t : ℂ) ^ (-s - 1)) * (zeroCountQ t : ℂ)) =
        s * ∫ t in (1 : ℝ)..T, (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    linear_combination hint_s
  exact tendsto_nhds_unique hlim_lhs (hrhs_tendsto.congr' hev_eq.symm)

/-- Expansion coefficients $c_j = (-1)^j \int_1^\infty \frac{\log^j(t)}{t^2} Q(t)\,dt$ in
Equation (20) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L167-L169`). -/
noncomputable def auxCoeffC (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ∫ t in Set.Ici (1 : ℝ), (Real.log t) ^ j / t ^ 2 * zeroCountQ t

/-- Equation (19) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L163-L165`):
for $|s - 1| < 1$,
$$\int_1^\infty t^{-s-1} Q(t)\,dt = \sum_{j=0}^\infty c_j \frac{(s - 1)^j}{j!}.$$ -/
theorem hasSum_auxCoeffC_div_factorial {s : ℂ} (hs : ‖s - 1‖ < 1) :
    HasSum (fun j : ℕ ↦ (auxCoeffC j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ))
      (secondaryZetaMellinQ s) := by
  let μ := volume.restrict (Set.Ici (1 : ℝ))
  let F : ℕ → ℝ → ℂ := fun j t ↦
    ((-(s - 1) * (Real.log t : ℂ)) ^ j / (j.factorial : ℂ)) *
      (((zeroCountQ t / t ^ 2 : ℝ)) : ℂ)
  let bound : ℕ → ℝ → ℝ := fun j t ↦
    ((‖s - 1‖ * Real.log t) ^ j / (j.factorial : ℝ)) * (|zeroCountQ t| / t ^ 2)
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) μ := by
    intro j
    have hi := integrableOn_log_pow_div_sq_mul_zeroCountQ j le_rfl
    have hci : AEStronglyMeasurable
        (fun t : ℝ ↦ (((Real.log t) ^ j / t ^ 2 * zeroCountQ t : ℝ) : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
    have hc_mul := hci.const_mul ((-(s - 1)) ^ j / (j.factorial : ℂ))
    refine hc_mul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    dsimp only [F]
    rw [mul_pow]
    push_cast
    ring
  have h_bound : ∀ j : ℕ, ∀ᵐ t ∂μ, ‖F j t‖ ≤ bound j t := by
    intro j
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := ht
    dsimp [F, bound]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1),
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
  have hbound_hasSum : ∀ t : ℝ, 1 ≤ t →
      HasSum (fun j : ℕ ↦ bound j t) (t ^ ‖s - 1‖ * (|zeroCountQ t| / t ^ 2)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hexp := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp
      (‖s - 1‖ * Real.log t)).mul_right (|zeroCountQ t| / t ^ 2)
    have hrpow : Real.exp (‖s - 1‖ * Real.log t) = t ^ ‖s - 1‖ := by
      rw [Real.rpow_def_of_pos ht_pos, mul_comm]
    simpa [bound, hrpow] using hexp
  have hbound_sum : ∀ᵐ t ∂μ, Summable (fun j : ℕ ↦ bound j t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact (hbound_hasSum t ht).summable
  have hbound_int : Integrable (fun t : ℝ ↦ ∑' j : ℕ, bound j t) μ := by
    let δ : ℝ := (1 - ‖s - 1‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨C, hC, hlog⟩ := log_pow_le_const_mul_rpow 1 (ε := δ) hδ
    have hdom : IntegrableOn (fun t : ℝ ↦ (27 * C + 2) * t ^ (-1 - δ)) (Set.Ici 1) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (27 * C + 2)
    have hmeas_tsum : AEStronglyMeasurable (fun t : ℝ ↦ ∑' j : ℕ, bound j t) μ := by
      have hmeas_rpow : AEStronglyMeasurable (fun t : ℝ ↦ t ^ ‖s - 1‖ / t ^ 2) μ := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
        exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      have hmeas_rhs := hmeas_rpow.mul aestronglyMeasurable_zeroCountQ_Ici.norm
      refine hmeas_rhs.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      simp only [Pi.mul_apply, Real.norm_eq_abs]
      rw [(hbound_hasSum t ht).tsum_eq]
      ring
    refine hdom.mono' hmeas_tsum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [(hbound_hasSum t ht1).tsum_eq,
      Real.norm_of_nonneg (by positivity [Real.rpow_nonneg ht_pos.le ‖s - 1‖])]
    have hQ := abs_zeroCountQ_le ht1
    have hl := hlog ht1
    rw [pow_one] at hl
    have ht2 : t ^ ‖s - 1‖ * (|zeroCountQ t| / t ^ 2) =
        |zeroCountQ t| * t ^ (‖s - 1‖ - 2) := by
      have hsq : t ^ 2 = t ^ (2 : ℝ) := (Real.rpow_two t).symm
      rw [hsq, mul_div_left_comm, ← Real.rpow_sub ht_pos]
    rw [ht2]
    have hpow_le : t ^ (‖s - 1‖ - 2) ≤ t ^ (-1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [δ]; linarith)
    calc |zeroCountQ t| * t ^ (‖s - 1‖ - 2)
        ≤ (27 * (C * t ^ δ) + 2) * t ^ (‖s - 1‖ - 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
      _ = 27 * C * (t ^ δ * t ^ (‖s - 1‖ - 2)) + 2 * t ^ (‖s - 1‖ - 2) := by ring
      _ = 27 * C * t ^ (-1 - δ) + 2 * t ^ (‖s - 1‖ - 2) := by
          rw [← Real.rpow_add ht_pos]
          congr 3
          dsimp [δ]
          ring
      _ ≤ 27 * C * t ^ (-1 - δ) + 2 * t ^ (-1 - δ) := by linarith
      _ = (27 * C + 2) * t ^ (-1 - δ) := by ring
  have h_lim : ∀ᵐ t ∂μ, HasSum (fun j : ℕ ↦ F j t)
      ((zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hexp := (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp
      (-(s - 1) * (Real.log t : ℂ))).mul_right (((zeroCountQ t / t ^ 2 : ℝ)) : ℂ)
    have htarget : Complex.exp (-(s - 1) * (Real.log t : ℂ)) * (((zeroCountQ t / t ^ 2 : ℝ)) : ℂ) =
        (zeroCountQ t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      rw [ofReal_cpow_eq_exp ht_pos (-s - 1),
        show (-s - 1 : ℂ) * (Real.log t : ℂ) =
          -(s - 1) * (Real.log t : ℂ) - 2 * (Real.log t : ℂ) by ring,
        Complex.exp_sub,
        show (2 : ℂ) * (Real.log t : ℂ) = (((2 : ℕ) * Real.log t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp, Real.exp_nat_mul, Real.exp_log ht_pos]
      push_cast
      field_simp [ht_ne]
    rw [← htarget]
    exact hexp
  have hdct := MeasureTheory.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound hbound_sum hbound_int h_lim
  refine hdct.congr_fun fun j ↦ ?_
  have hint_eq : (∫ t, F j t ∂μ) = (auxCoeffC j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ) := by
    have hi := integrableOn_log_pow_div_sq_mul_zeroCountQ j le_rfl
    have hrewrite : (∫ t, F j t ∂μ) =
        ((-(s - 1)) ^ j / (j.factorial : ℂ)) *
          ∫ t in Set.Ici (1 : ℝ), (((Real.log t) ^ j / t ^ 2 * zeroCountQ t : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      dsimp only [F]
      rw [mul_pow]
      push_cast
      ring
    have hofReal : (∫ t in Set.Ici (1 : ℝ),
          (((Real.log t) ^ j / t ^ 2 * zeroCountQ t : ℝ) : ℂ)) =
        (((∫ t in Set.Ici (1 : ℝ), (Real.log t) ^ j / t ^ 2 * zeroCountQ t) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hi
    have hneg_pow : (-(s - 1)) ^ j = (-1 : ℂ) ^ j * (s - 1) ^ j := by
      rw [show -(s - 1) = (-1 : ℂ) * (s - 1) by ring, mul_pow]
    rw [hrewrite, hofReal, auxCoeffC, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, hneg_pow]
    ring
  exact hint_eq.symm

/-- Combined series coefficients $y_m$ in Equation (23)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L189-L194`). -/
noncomputable def auxCoeffY (m : ℕ) : ℝ :=
  if m = 0 then auxCoeffC 0 else (m : ℝ) * auxCoeffC (m - 1) + auxCoeffC m

/-- Equation (24) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L197-L199`):
$$y_m = (-1)^m \int_1^\infty \frac{\log^m(t) - m \log^{m-1}(t)}{t^2} Q(t)\,dt.$$ -/
theorem auxCoeffY_eq_integral (m : ℕ) :
    auxCoeffY m =
      (-1 : ℝ) ^ m *
        ∫ t in Set.Ici (1 : ℝ),
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp only [auxCoeffY, ↓reduceIte, auxCoeffC, pow_zero, one_mul, Nat.cast_zero, zero_mul,
      sub_zero]
  · simp only [auxCoeffY, hm.ne', ↓reduceIte, auxCoeffC]
    have h1 := integrableOn_log_pow_div_sq_mul_zeroCountQ m le_rfl
    have h2 := (integrableOn_log_pow_div_sq_mul_zeroCountQ (m - 1) le_rfl).const_mul (m : ℝ)
    have hsign : (m : ℝ) * ((-1 : ℝ) ^ (m - 1) *
          ∫ t in Set.Ici (1 : ℝ), (Real.log t) ^ (m - 1) / t ^ 2 * zeroCountQ t) +
        (-1 : ℝ) ^ m * ∫ t in Set.Ici (1 : ℝ), (Real.log t) ^ m / t ^ 2 * zeroCountQ t =
        (-1 : ℝ) ^ m *
          ((∫ t in Set.Ici (1 : ℝ), (Real.log t) ^ m / t ^ 2 * zeroCountQ t) -
            ∫ t in Set.Ici (1 : ℝ), (m : ℝ) * ((Real.log t) ^ (m - 1) / t ^ 2 * zeroCountQ t)) := by
      have hm_eq : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
        ring
      rw [MeasureTheory.integral_const_mul, hm_eq]
      ring
    rw [hsign, ← MeasureTheory.integral_sub h1 h2]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    ring

/-- Equation (25) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L202-L204`):
$$y_0 = \int_1^\infty \frac{Q(t)}{t^2}\,dt.$$ -/
theorem auxCoeffY_zero_eq_integral :
    auxCoeffY 0 = ∫ t in Set.Ici (1 : ℝ), zeroCountQ t / t ^ 2 := by
  rw [auxCoeffY_eq_integral 0, pow_zero, one_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  simp [div_eq_mul_inv, mul_comm]

/-- Identification $C_m = y_m$ for $m \ge 1$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L210`). -/
theorem secondaryStieltjesCoeff_eq_auxCoeffY_of_pos {m : ℕ} (hm : 0 < m) :
    secondaryStieltjesCoeff m = auxCoeffY m := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  rw [secondaryStieltjesCoeff_def, lowerConstB_succ, zero_add, auxCoeffY_eq_integral]

/-- Relation $C_0 = B_0 + y_0 = -Q(1) + y_0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L207-L209`). -/
theorem secondaryStieltjesCoeff_zero_eq_add_auxCoeffY :
    secondaryStieltjesCoeff 0 = lowerConstB 0 + auxCoeffY 0 := by
  rw [secondaryStieltjesCoeff_zero, lowerConstB_zero, auxCoeffY_zero_eq_integral]

/-- Equations (21)–(22) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L172-L186`):
for
$|s - 1| < 1$,
$$s \int_1^\infty t^{-s-1} Q(t)\,dt = \sum_{j=0}^\infty y_j \frac{(s - 1)^j}{j!}.$$ -/
theorem hasSum_auxCoeffY_div_factorial {s : ℂ} (hs : ‖s - 1‖ < 1) :
    HasSum (fun j : ℕ ↦ (auxCoeffY j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ))
      (s * secondaryZetaMellinQ s) := by
  have hc := hasSum_auxCoeffC_div_factorial hs
  have hc_mul := hc.mul_left (s - 1)
  let g : ℕ → ℂ := fun m ↦
    if m = 0 then 0 else ((m : ℝ) : ℂ) * (auxCoeffC (m - 1) : ℂ) * (s - 1) ^ m / (m.factorial : ℂ)
  have hg_shift : ∀ j : ℕ,
      g (j + 1) = (s - 1) * ((auxCoeffC j : ℂ) * (s - 1) ^ j / (j.factorial : ℂ)) := by
    intro j
    simp only [g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
    have hj_ne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hfac_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    push_cast
    rw [pow_succ]
    field_simp [hj_ne, hfac_ne]
  have hg_hasSum : HasSum g ((s - 1) * secondaryZetaMellinQ s) := by
    have hg0 : g 0 = 0 := rfl
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hg0, sub_zero]
    exact hc_mul.congr_fun fun j ↦ hg_shift j
  have hcomb := hg_hasSum.add hc
  have hrhs : (s - 1) * secondaryZetaMellinQ s + secondaryZetaMellinQ s =
      s * secondaryZetaMellinQ s := by ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  rcases eq_zero_or_pos m with rfl | hm
  · simp [g, auxCoeffY]
  · simp only [g, auxCoeffY, hm.ne', ↓reduceIte]
    push_cast
    ring

/-- Power series expansion of the regular part of `secondaryZetaRightHalf` on $|s - 1| < 1$,
connecting the integral constants $C_n$ (Eq. 15 / Theorem 1) directly to the Laurent coefficients
in Equation (2)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L49,L154-L210`). -/
theorem hasSum_secondaryStieltjesCoeff_regularPart {s : ℂ} (hs : ‖s - 1‖ < 1) :
    HasSum (fun n : ℕ ↦ (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ))
      ((lowerConstB 0 : ℂ) + s * secondaryZetaMellinQ s) := by
  have hy := hasSum_auxCoeffY_div_factorial hs
  rw [← hasSum_nat_add_iff' 1] at hy ⊢
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    secondaryStieltjesCoeff_zero_eq_add_auxCoeffY, Complex.ofReal_add] at hy ⊢
  have hy' : HasSum (fun n : ℕ ↦ (auxCoeffY (n + 1) : ℂ) * (s - 1) ^ (n + 1) /
      ((n + 1).factorial : ℂ)) (s * secondaryZetaMellinQ s - (auxCoeffY 0 : ℂ)) := hy
  have htarget : (lowerConstB 0 : ℂ) + s * secondaryZetaMellinQ s -
      ((lowerConstB 0 : ℂ) + (auxCoeffY 0 : ℂ)) =
      s * secondaryZetaMellinQ s - (auxCoeffY 0 : ℂ) := by ring
  rw [htarget]
  exact hy'.congr_fun fun n ↦ by
    rw [secondaryStieltjesCoeff_eq_auxCoeffY_of_pos (Nat.succ_pos n)]

/-- Laurent expansion of `secondaryZetaSeries s` on $\{s \in \mathbb{C} \mid \Re(s) > 1 \wedge
|s - 1| < 1\}$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L47-L49,L154-L210`). -/
theorem secondaryZetaSeries_eq_principalPart_add_tsum {s : ℂ} (hs_re : 1 < s.re)
    (hs_disk : ‖s - 1‖ < 1) :
    secondaryZetaSeries s =
      1 / (2 * (Real.pi : ℂ) * (s - 1) ^ 2) -
        (Real.log (2 * Real.pi) : ℂ) / (2 * (Real.pi : ℂ) * (s - 1)) +
        ∑' n : ℕ, (secondaryStieltjesCoeff n : ℂ) * (s - 1) ^ n / (n.factorial : ℂ) := by
  rw [secondaryZetaSeries_eq_rightHalf hs_re, secondaryZetaRightHalf,
    (hasSum_secondaryStieltjesCoeff_regularPart hs_disk).tsum_eq]
  ring

end Papers.arxiv_2603_21555
