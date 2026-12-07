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

public import Papers.arxiv_2603_21555.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stieltjes Limit Formula (Theorem 1) for the Secondary Zeta Function

This module formalizes the finite-$T$ Abel–Stieltjes summation identity, the convergent integral
representation of $C_n$, **Theorem 1**, and the explicit $n = 0, 1, 2$ limit formulas of Artur
Kawalec, *On the series expansion of the secondary zeta function about $s=1$ and its coefficients*
(`arXiv:2603.21555v2`):

* `sum_zetaOrdFinsetLt_eq_abel` and `truncZeroLogSum_eq_abel`: exact finite-$T$ Abel–Stieltjes
  summation identity (Eq. 11).
* `secondaryStieltjesCoeff`, `truncZeroLogSum_sub_asympMainTermA_sub_isBigO`, and
  `theorem_1_secondaryStieltjesCoeff_limit`: integral representation of $C_n$ (Eqs. 15, 26),
  $O(\log^{m+1}(T) / T)$ convergence rate (Eq. 14 / Eq. 40), **Theorem 1** (Eq. 3), and
  explicit $n = 0, 1, 2$ specializations (Eqs. 28, 33, 36).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 1. Elementary Complex Power and Logarithmic Growth Helpers -/

/-- For positive real $t > 0$ and $w \in \mathbb{C}$, $(t : \mathbb{C})^w = \exp(w \log t)$. -/
theorem ofReal_cpow_eq_exp {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (t : ℂ) ^ w = Complex.exp (w * (Real.log t : ℂ)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero ht0, Complex.ofReal_log ht.le, mul_comm]

/-- For positive real $t > 0$ and $w \in \mathbb{C}$, $\|(t : \mathbb{C})^w\| = t^{\Re(w)}$. -/
theorem norm_ofReal_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    ‖(t : ℂ) ^ w‖ = t ^ w.re := by
  rw [ofReal_cpow_eq_exp ht, Complex.norm_exp]
  have hre : (w * (Real.log t : ℂ)).re = Real.log t * w.re := by
    simp [mul_comm]
  rw [hre, ← Real.rpow_def_of_pos ht]

/-- Real derivative of $t \mapsto (t : \mathbb{C})^w$ for $t > 0$. -/
theorem hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
  have hlog : HasDerivAt (fun x : ℝ ↦ (Real.log x : ℂ)) (((t⁻¹ : ℝ) : ℂ)) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (w * (Real.log x : ℂ)))
      (Complex.exp (w * (Real.log t : ℂ)) * (w * ((t⁻¹ : ℝ) : ℂ))) t :=
    (hlog.const_mul w).cexp
  have hcongr : (fun x : ℝ ↦ Complex.exp (w * (Real.log x : ℂ))) =ᶠ[𝓝 t]
      fun x : ℝ ↦ (x : ℂ) ^ w := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact (ofReal_cpow_eq_exp hx w).symm
  refine (hexp.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [ofReal_cpow_eq_exp ht (w - 1), sub_mul, one_mul, Complex.exp_sub,
    ← Complex.ofReal_exp, Real.exp_log ht]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht0]

/-- Complex derivative of $s \mapsto 1 / (t : \mathbb{C})^s$ for fixed $t > 0$. -/
theorem hasDerivAt_inv_ofReal_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ 1 / (t : ℂ) ^ z) (-(Real.log t : ℂ) / (t : ℂ) ^ s) s := by
  have hfun : (fun z : ℂ ↦ 1 / (t : ℂ) ^ z) =
      fun z : ℂ ↦ Complex.exp (-(Real.log t : ℂ) * z) := by
    ext z
    rw [one_div, ofReal_cpow_eq_exp ht z, ← Complex.exp_neg]
    ring_nf
  rw [hfun]
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(Real.log t : ℂ) * z))
      (Complex.exp (-(Real.log t : ℂ) * s) * (-(Real.log t : ℂ))) s := by
    simpa [mul_one] using ((hasDerivAt_id s).const_mul (-(Real.log t : ℂ))).cexp
  refine hd.congr_deriv ?_
  rw [show -(Real.log t : ℂ) * s = -(s * (Real.log t : ℂ)) by ring,
    Complex.exp_neg, ← ofReal_cpow_eq_exp ht s]
  ring

/-- Complex derivative of $s \mapsto (t : \mathbb{C})^{-s - 1}$ for fixed $t > 0$. -/
theorem hasDerivAt_ofReal_cpow_neg_sub_one {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (-z - 1))
      (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)) s := by
  have hfun : (fun z : ℂ ↦ (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ ↦ Complex.exp ((-z - 1) * (Real.log t : ℂ)) := by
    ext z
    exact ofReal_cpow_eq_exp ht (-z - 1)
  rw [hfun]
  have hlin : HasDerivAt (fun z : ℂ ↦ (-z - 1) * (Real.log t : ℂ)) (-(Real.log t : ℂ)) s := by
    simpa using (((hasDerivAt_id s).neg).sub_const (1 : ℂ)).mul_const (Real.log t : ℂ)
  refine hlin.cexp.congr_deriv ?_
  rw [← ofReal_cpow_eq_exp ht (-s - 1)]
  ring

/-- Uniform algebraic domination $(\log x)^m \le C_{m,\varepsilon} x^\varepsilon$ for $x \ge 1$ and
$\varepsilon > 0$. -/
theorem log_pow_le_const_mul_rpow (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x → (Real.log x) ^ m ≤ C * x ^ ε := by
  rcases eq_zero_or_pos m with rfl | hm
  · refine ⟨1, one_pos, fun {x} hx ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hx hε.le
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let δ : ℝ := ε / m
    have hδ : 0 < δ := div_pos hε hm_pos
    refine ⟨1 / δ ^ m, by positivity, fun {x} hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hstep : δ * Real.log x ≤ x ^ δ := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
      linarith [Real.add_one_le_exp (δ * Real.log x)]
    have hpow : (δ * Real.log x) ^ m ≤ (x ^ δ) ^ m :=
      pow_le_pow_left₀ (by positivity) hstep m
    rw [mul_pow, ← Real.rpow_natCast (x ^ δ), ← Real.rpow_mul hx_pos.le,
      show δ * (m : ℝ) = ε from div_mul_cancel₀ ε hm_pos.ne'] at hpow
    rw [one_div_mul_eq_div, le_div_iff₀' (pow_pos hδ m)]
    exact hpow

/-- Measurability of `zeroCountQ` on $(0, \infty)$. -/
theorem aestronglyMeasurable_zeroCountQ_Ici :
    AEStronglyMeasurable zeroCountQ (volume.restrict (Set.Ici (1 : ℝ))) := by
  have hN : Measurable (fun t : ℝ ↦ (zeroCountN t : ℝ)) :=
    (Monotone.comp Nat.mono_cast zeroCountN_mono).measurable
  have hL : ContinuousOn rvmMainL (Set.Ici 1) :=
    continuousOn_rvmMainL.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)
  exact hN.aestronglyMeasurable.sub (hL.aestronglyMeasurable measurableSet_Ici)

/-! ### 2. Master Abel–Stieltjes–Riemann–von Mangoldt Summation Identity -/

/-- Master Abel–Stieltjes–Riemann–von Mangoldt identity on $[1, T]$: for every $T \ge 1$ and every
$C^1$ test function $\varphi : \mathbb{R} \to \mathbb{R}$ on $[1, T]$,
$$\sum_{\gamma_k < T} \varphi(\gamma_k) = \frac{1}{2\pi} \int_1^T \log\left(\frac{t}{2\pi}\right)
\varphi(t)\,dt + \varphi(T) Q(T) - \varphi(1) Q(1) - \int_1^T \varphi'(t) Q(t)\,dt.$$ -/
theorem sum_zetaOrdFinsetLt_eq_abel {T : ℝ} (hT : 1 ≤ T) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc 1 T, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 1 T)) :
    (∑ k ∈ zetaOrdFinsetLt T, φ (zetaOrd k)) =
      (1 / (2 * Real.pi)) * (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * φ t) +
        φ T * zeroCountQ T - φ 1 * zeroCountQ 1 -
        ∫ t in (1 : ℝ)..T, φ' t * zeroCountQ t := by
  let S := zetaOrdFinsetLt T
  have hφ_cont : ContinuousOn φ (Set.Icc 1 T) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hstep : ∀ k ∈ S,
      IntervalIntegrable (fun t : ℝ ↦ if zetaOrd k < t then -φ' t else 0) volume 1 T ∧
        φ (zetaOrd k) = φ T + ∫ t in (1 : ℝ)..T, if zetaOrd k < t then -φ' t else 0 := by
    intro k hk
    have hkT : zetaOrd k < T := (mem_zetaOrdFinsetLt.mp hk)
    have hk1 : 1 < zetaOrd k := one_lt_zetaOrd k
    have hi_left :
        IntervalIntegrable (fun t : ℝ ↦ if zetaOrd k < t then -φ' t else 0) volume
          1 (zetaOrd k) := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
      rw [uIoc_of_le hk1.le] at ht
      split_ifs with hlt
      · linarith [ht.2]
      · rfl
    have hi_right :
        IntervalIntegrable (fun t : ℝ ↦ if zetaOrd k < t then -φ' t else 0) volume
          (zetaOrd k) T := by
      have hcr : ContinuousOn (fun t : ℝ ↦ -φ' t) (Set.Icc (zetaOrd k) T) :=
        hφ'_cont.neg.mono (Set.Icc_subset_Icc hk1.le le_rfl)
      refine (hcr.intervalIntegrable_of_Icc hkT.le).congr fun t ht ↦ ?_
      rw [uIoc_of_le hkT.le] at ht
      split_ifs with hlt
      · rfl
      · linarith [ht.1]
    refine ⟨hi_left.trans hi_right, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
    have hzero : (∫ t in (1 : ℝ)..(zetaOrd k), if zetaOrd k < t then -φ' t else 0) = 0 := by
      refine (intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun t ht ↦ ?_)).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hk1.le] at ht
      split_ifs with hlt
      · linarith [ht.2]
      · rfl
    have hright : (∫ t in (zetaOrd k)..T, if zetaOrd k < t then -φ' t else 0) =
        ∫ t in (zetaOrd k)..T, -φ' t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hkT.le] at ht
      split_ifs with hlt
      · rfl
      · linarith [ht.1]
    have hftc : (∫ t in (zetaOrd k)..T, -φ' t) = φ (zetaOrd k) - φ T := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hφ t (by rw [uIcc_of_le hkT.le] at ht; exact ⟨hk1.le.trans ht.1, ht.2⟩))
          ((hφ'_cont.mono (Set.Icc_subset_Icc hk1.le le_rfl)).intervalIntegrable_of_Icc hkT.le)]
      ring
    rw [hzero, zero_add, hright, hftc]
    ring
  have hfilter_eq : ∀ t : ℝ, t ≤ T →
      S.filter (fun k ↦ zetaOrd k < t) = zetaOrdFinsetLt t := by
    intro t ht
    ext k
    simp only [S, Finset.mem_filter, mem_zetaOrdFinsetLt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h ht, h⟩⟩
  have hpointwise : ∀ t ∈ Set.Icc (1 : ℝ) T,
      (∑ k ∈ S, if zetaOrd k < t then -φ' t else 0) = -(zeroCountN t : ℝ) * φ' t := by
    intro t ht
    have hsum_ite : (∑ k ∈ S, if zetaOrd k < t then -φ' t else 0) =
        ((S.filter (fun k ↦ zetaOrd k < t)).card : ℝ) * (-φ' t) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ite, hfilter_eq t ht.2, ← zeroCountN_eq_card_zetaOrdFinsetLt]
    ring
  have hint_N : IntervalIntegrable (fun t : ℝ ↦ (zeroCountN t : ℝ) * φ' t) volume 1 T := by
    have hsum_int : IntervalIntegrable
        (fun t : ℝ ↦ ∑ k ∈ S, if zetaOrd k < t then -φ' t else 0) volume 1 T :=
      (IntervalIntegrable.sum S fun k hk ↦ (hstep k hk).1).congr fun t _ ↦
        Finset.sum_apply t S _
    have hneg_int : IntervalIntegrable (fun t : ℝ ↦ -(zeroCountN t : ℝ) * φ' t) volume 1 T := by
      refine hsum_int.congr fun t ht ↦ ?_
      rw [uIoc_of_le hT] at ht
      exact hpointwise t ⟨ht.1.le, ht.2⟩
    refine (hneg_int.neg).congr fun t _ ↦ ?_
    simp only [Pi.neg_apply]
    ring
  have hsum_N : (∑ k ∈ S, φ (zetaOrd k)) =
      (zeroCountN T : ℝ) * φ T - ∫ t in (1 : ℝ)..T, (zeroCountN t : ℝ) * φ' t := by
    have hsplit : (∑ k ∈ S, φ (zetaOrd k)) =
        (∑ _k ∈ S, φ T) + ∑ k ∈ S, ∫ t in (1 : ℝ)..T, if zetaOrd k < t then -φ' t else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ (hstep k hk).2
    rw [hsplit, Finset.sum_const, nsmul_eq_mul,
      show S.card = zeroCountN T from (zeroCountN_eq_card_zetaOrdFinsetLt T).symm,
      ← intervalIntegral.integral_finsetSum (fun k hk ↦ (hstep k hk).1)]
    have hint_eq : (∫ t in (1 : ℝ)..T, ∑ k ∈ S, if zetaOrd k < t then -φ' t else 0) =
        -(∫ t in (1 : ℝ)..T, (zeroCountN t : ℝ) * φ' t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht
      rw [hpointwise t ht]
      ring
    linarith [hint_eq]
  have hL_cont : ContinuousOn rvmMainL (Set.Icc 1 T) :=
    continuousOn_rvmMainL.mono fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1
  have hL'_cont : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi)) / (2 * Real.pi))
      (Set.Icc 1 T) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hq_ne : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' (by positivity)
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) t :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
        (Real.continuousAt_log hq_ne) (continuousAt_id.div_const _)
    exact (hlog.div_const _).continuousWithinAt
  have hint_L : IntervalIntegrable (fun t : ℝ ↦ rvmMainL t * φ' t) volume 1 T :=
    (hL_cont.mul hφ'_cont).intervalIntegrable_of_Icc hT
  have hint_Q : IntervalIntegrable (fun t : ℝ ↦ φ' t * zeroCountQ t) volume 1 T := by
    have hsub := hint_N.sub hint_L
    refine hsub.congr fun t _ ↦ ?_
    simp only [zeroCountQ_def]
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := rvmMainL) (u' := fun t : ℝ ↦ Real.log (t / (2 * Real.pi)) / (2 * Real.pi))
    (v := φ) (v' := φ')
    (by rwa [uIcc_of_le hT])
    (by rwa [uIcc_of_le hT])
    (fun t ht ↦ hasDerivAt_rvmMainL (by
      rw [min_eq_left hT, max_eq_right hT] at ht
      linarith [ht.1]))
    (fun t ht ↦ hφ t (by
      rw [min_eq_left hT, max_eq_right hT] at ht
      exact Set.Ioo_subset_Icc_self ht))
    (hL'_cont.intervalIntegrable_of_Icc hT)
    (hφ'_cont.intervalIntegrable_of_Icc hT)
  have hdecomp_int : (∫ t in (1 : ℝ)..T, (zeroCountN t : ℝ) * φ' t) =
      (∫ t in (1 : ℝ)..T, rvmMainL t * φ' t) + ∫ t in (1 : ℝ)..T, φ' t * zeroCountQ t := by
    rw [← intervalIntegral.integral_add hint_L hint_Q]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [zeroCountN_eq_rvmMainL_add_zeroCountQ]
    ring
  have hmain_int : (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) * φ t) =
      (1 / (2 * Real.pi)) * ∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * φ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hNT : (zeroCountN T : ℝ) = rvmMainL T + zeroCountQ T :=
    zeroCountN_eq_rvmMainL_add_zeroCountQ T
  have hL1 : rvmMainL 1 = -zeroCountQ 1 := neg_zeroCountQ_one_eq_rvmMainL_one.symm
  rw [hsum_N, hNT, hdecomp_int, hibp, hmain_int, hL1]
  ring

/-- Complex-valued Abel–Stieltjes–Riemann–von Mangoldt identity on $[1, T]$. -/
theorem sum_zetaOrdFinsetLt_complex_eq_abel {T : ℝ} (hT : 1 ≤ T) {φ φ' : ℝ → ℂ}
    (hφ : ∀ t ∈ Set.Icc 1 T, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 1 T)) :
    (∑ k ∈ zetaOrdFinsetLt T, φ (zetaOrd k)) =
      (1 / (2 * (Real.pi : ℂ))) *
          (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) : ℂ) * φ t) +
        φ T * (zeroCountQ T : ℂ) - φ 1 * (zeroCountQ 1 : ℂ) -
        ∫ t in (1 : ℝ)..T, φ' t * (zeroCountQ t : ℂ) := by
  have hφ_cont : ContinuousOn φ (Set.Icc 1 T) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hre_deriv : ∀ t ∈ Set.Icc 1 T, HasDerivAt (fun x ↦ (φ x).re) (φ' t).re t :=
    fun t ht ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ t ht))
  have him_deriv : ∀ t ∈ Set.Icc 1 T, HasDerivAt (fun x ↦ (φ x).im) (φ' t).im t :=
    fun t ht ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφ t ht))
  have hre_cont : ContinuousOn (fun x ↦ (φ' x).re) (Set.Icc 1 T) :=
    Complex.continuous_re.comp_continuousOn hφ'_cont
  have him_cont : ContinuousOn (fun x ↦ (φ' x).im) (Set.Icc 1 T) :=
    Complex.continuous_im.comp_continuousOn hφ'_cont
  have hre_eq := sum_zetaOrdFinsetLt_eq_abel hT hre_deriv hre_cont
  have him_eq := sum_zetaOrdFinsetLt_eq_abel hT him_deriv him_cont
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi)) : ℂ) * φ t) volume 1 T := by
    have hlog_c : ContinuousOn (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi)) : ℂ))
        (Set.Icc 1 T) := by
      refine Complex.continuous_ofReal.comp_continuousOn fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hq_ne : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht_pos.ne' (by positivity)
      exact (ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
        (Real.continuousAt_log hq_ne) (continuousAt_id.div_const _)).continuousWithinAt
    exact (hlog_c.mul hφ_cont).intervalIntegrable_of_Icc hT
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ φ' t * (zeroCountQ t : ℂ)) volume 1 T := by
    have hQ := intervalIntegrable_zeroCountQ zero_lt_one (lt_of_lt_of_le zero_lt_one hT)
    have hre_i : IntervalIntegrable (fun t : ℝ ↦ (φ' t).re * zeroCountQ t) volume 1 T :=
      hQ.continuousOn_mul (by rwa [uIcc_of_le hT])
    have him_i : IntervalIntegrable (fun t : ℝ ↦ (φ' t).im * zeroCountQ t) volume 1 T :=
      hQ.continuousOn_mul (by rwa [uIcc_of_le hT])
    have hre_c : IntervalIntegrable (fun t : ℝ ↦ (((φ' t).re * zeroCountQ t : ℝ) : ℂ))
        volume 1 T :=
      ⟨Complex.ofRealCLM.integrable_comp hre_i.1,
        Complex.ofRealCLM.integrable_comp hre_i.2⟩
    have him_c : IntervalIntegrable (fun t : ℝ ↦ (((φ' t).im * zeroCountQ t : ℝ) : ℂ))
        volume 1 T :=
      ⟨Complex.ofRealCLM.integrable_comp him_i.1,
        Complex.ofRealCLM.integrable_comp him_i.2⟩
    refine (hre_c.add (him_c.mul_const I)).congr fun t _ ↦ ?_
    apply Complex.ext
    · simp [mul_comm]
    · simp [mul_comm]
  have h1_re : (∫ t in (1 : ℝ)..T, ((Real.log (t / (2 * Real.pi)) : ℂ) * φ t).re) =
      (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) : ℂ) * φ t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hint1
  have h1_im : (∫ t in (1 : ℝ)..T, ((Real.log (t / (2 * Real.pi)) : ℂ) * φ t).im) =
      (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) : ℂ) * φ t).im :=
    Complex.imCLM.intervalIntegral_comp_comm hint1
  have h2_re : (∫ t in (1 : ℝ)..T, (φ' t * (zeroCountQ t : ℂ)).re) =
      (∫ t in (1 : ℝ)..T, φ' t * (zeroCountQ t : ℂ)).re :=
    Complex.reCLM.intervalIntegral_comp_comm hint2
  have h2_im : (∫ t in (1 : ℝ)..T, (φ' t * (zeroCountQ t : ℂ)).im) =
      (∫ t in (1 : ℝ)..T, φ' t * (zeroCountQ t : ℂ)).im :=
    Complex.imCLM.intervalIntegral_comp_comm hint2
  have h1_re' : (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * (φ t).re) =
      (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) : ℂ) * φ t).re := by
    rw [← h1_re]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  have h1_im' : (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * (φ t).im) =
      (∫ t in (1 : ℝ)..T, (Real.log (t / (2 * Real.pi)) : ℂ) * φ t).im := by
    rw [← h1_im]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  have h2_re' : (∫ t in (1 : ℝ)..T, (φ' t).re * zeroCountQ t) =
      (∫ t in (1 : ℝ)..T, φ' t * (zeroCountQ t : ℂ)).re := by
    rw [← h2_re]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  have h2_im' : (∫ t in (1 : ℝ)..T, (φ' t).im * zeroCountQ t) =
      (∫ t in (1 : ℝ)..T, φ' t * (zeroCountQ t : ℂ)).im := by
    rw [← h2_im]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp
  have hinv_re : (1 / (2 * (Real.pi : ℂ))).re = 1 / (2 * Real.pi) := by
    have h : (1 / (2 * (Real.pi : ℂ)) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
  have hinv_im : (1 / (2 * (Real.pi : ℂ))).im = 0 := by
    have h : (1 / (2 * (Real.pi : ℂ)) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_im]
  have hsum_re : (∑ k ∈ zetaOrdFinsetLt T, φ (zetaOrd k)).re =
      ∑ k ∈ zetaOrdFinsetLt T, (φ (zetaOrd k)).re := Complex.re_sum _ _
  have hsum_im : (∑ k ∈ zetaOrdFinsetLt T, φ (zetaOrd k)).im =
      ∑ k ∈ zetaOrdFinsetLt T, (φ (zetaOrd k)).im := Complex.im_sum _ _
  apply Complex.ext
  · rw [hsum_re, hre_eq, h1_re', h2_re']
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, hinv_re, hinv_im,
      zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
  · rw [hsum_im, him_eq, h1_im', h2_im']
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, hinv_re, hinv_im,
      zero_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    ring

/-! ### 3. Exact Finite-`T` Identity (Eq. 11), Theorem 1, and Asymptotics (Eqs. 14–15) -/

/-- Exact finite-$T$ Abel–Stieltjes identity (Equation 11,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L104-L110`): for every
$m \in \mathbb{N}$ and
$T \ge 1$,
$$\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma} = A_m(T) + \frac{\log^m(T)}{T} Q(T) + B_m +
\int_1^T \frac{\log^m(t) - m \log^{m-1}(t)}{t^2} Q(t)\,dt.$$ -/
theorem truncZeroLogSum_eq_abel (m : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    truncZeroLogSum m T =
      asympMainTermA m T + (Real.log T) ^ m / T * zeroCountQ T + lowerConstB m +
        ∫ t in (1 : ℝ)..T,
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t := by
  let φ : ℝ → ℝ := fun t ↦ (Real.log t) ^ m / t
  let φ' : ℝ → ℝ := fun t ↦ -(((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2)
  have hφ : ∀ t ∈ Set.Icc 1 T, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    rcases eq_zero_or_pos m with rfl | hm
    · dsimp only [φ, φ']
      simpa [one_div, neg_div] using hasDerivAt_inv ht_pos.ne'
    · have hd_num : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ m)
          ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').pow m
      refine (hd_num.div (hasDerivAt_id' t) ht_pos.ne').congr_deriv ?_
      dsimp only [φ']
      field_simp [ht_pos.ne']
      ring
  have hφ'_cont : ContinuousOn φ' (Set.Icc 1 T) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hlog_c := Real.continuousAt_log ht_pos.ne'
    exact ((((hlog_c.pow m).sub (continuousAt_const.mul (hlog_c.pow (m - 1)))).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).neg).continuousWithinAt
  have habel := sum_zetaOrdFinsetLt_eq_abel hT hφ hφ'_cont
  have hmain : (1 / (2 * Real.pi)) * (∫ t in (1 : ℝ)..T, Real.log (t / (2 * Real.pi)) * φ t) =
      asympMainTermA m T := by
    rw [← integral_log_pow_mul_log_div_eq_asympMainTermA m (lt_of_lt_of_le zero_lt_one hT)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [φ]
    ring
  have hlow : -(φ 1 * zeroCountQ 1) = lowerConstB m := by
    rcases m with _ | m
    · simp [φ]
    · simp [φ, zero_pow (Nat.succ_ne_zero m)]
  have hint_neg : -(∫ t in (1 : ℝ)..T, φ' t * zeroCountQ t) =
      ∫ t in (1 : ℝ)..T,
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [φ']
    ring
  change truncZeroLogSum m T = _ at habel
  linarith [habel, hmain, hlow, hint_neg]

/-- Auxiliary polynomial $P_k(u)$ satisfying $\frac{d}{dt}(-P_k(\log t)/t) = \frac{\log^k(t)}{t^2}$
for $t > 0$. -/
@[expose] def logPowPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, u => ((k + 1 : ℕ) : ℝ) * logPowPoly k u + u ^ (k + 1)

/-- Nonnegativity of `logPowPoly k u` for $u \ge 0$. -/
theorem logPowPoly_nonneg (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ logPowPoly k u := by
  induction k with
  | zero => simp [logPowPoly]
  | succ k ih =>
    simp only [logPowPoly]
    positivity

/-- Polynomial growth bound `logPowPoly k u ≤ (k + 1)! * u ^ k` for $u \ge 1$. -/
theorem logPowPoly_le_factorial_mul_pow (k : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    logPowPoly k u ≤ ((k + 1).factorial : ℝ) * u ^ k := by
  induction k with
  | zero => simp [logPowPoly]
  | succ k ih =>
    simp only [logPowPoly]
    have hpow_le : u ^ k ≤ u ^ (k + 1) := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans hu) k)
    have h1 : ((k + 1 : ℕ) : ℝ) * logPowPoly k u ≤
        ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) * u ^ (k + 1) := by
      calc ((k + 1 : ℕ) : ℝ) * logPowPoly k u
          ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ) * u ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) * u ^ k := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) * u ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hfac : ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) + 1 ≤
        ((k + 2).factorial : ℝ) := by
      have hpos : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k + 1)
      have heq : ((k + 2).factorial : ℝ) =
          ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (k + 1)
      rw [heq]
      push_cast
      nlinarith
    have hu_pos : 0 ≤ u ^ (k + 1) := pow_nonneg (zero_le_one.trans hu) (k + 1)
    nlinarith [h1, hfac, hu_pos]

/-- Exact antiderivative $\frac{d}{dt}(-P_k(\log t)/t) = \frac{(\log t)^k}{t^2}$ for $t > 0$. -/
theorem hasDerivAt_neg_logPowPoly_div (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ -logPowPoly k (Real.log x) / x) ((Real.log t) ^ k / t ^ 2) t := by
  induction k with
  | zero =>
    have hfun : (fun x : ℝ ↦ -logPowPoly 0 (Real.log x) / x) = fun x : ℝ ↦ -x⁻¹ := by
      ext x
      simp [logPowPoly, neg_div, one_div]
    rw [hfun]
    exact ((hasDerivAt_inv ht.ne').neg).congr_deriv (by simp [one_div])
  | succ k ih =>
    have hfun : (fun x : ℝ ↦ -logPowPoly (k + 1) (Real.log x) / x) =
        fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (-logPowPoly k (Real.log x) / x) -
          (Real.log x) ^ (k + 1) / x := by
      ext x
      simp only [logPowPoly]
      ring
    rw [hfun]
    have hd1 := ih.const_mul ((k + 1 : ℕ) : ℝ)
    have hd_num : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (Real.log t) ^ k * t⁻¹) t := by
      have hp := (Real.hasDerivAt_log ht.ne').pow (k + 1)
      change HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (k + 1)) _ t at hp
      exact hp.congr_deriv (by rw [Nat.add_sub_cancel])
    have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ (k + 1) / x)
        ((((k + 1 : ℕ) : ℝ) * (Real.log t) ^ k * t⁻¹ * t - (Real.log t) ^ (k + 1) * 1) / t ^ 2)
        t :=
      hd_num.div (hasDerivAt_id' t) ht.ne'
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [ht.ne']
    ring

/-- Closed-form interval integral $\int_a^b \frac{(\log t)^k}{t^2}\,dt =
\frac{P_k(\log a)}{a} - \frac{P_k(\log b)}{b}$ for $0 < a \le b$. -/
theorem intervalIntegral_log_pow_div_sq (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (Real.log t) ^ k / t ^ 2) =
      logPowPoly k (Real.log a) / a - logPowPoly k (Real.log b) / b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ k / t ^ 2) (Set.Icc a b) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    exact (((Real.continuousAt_log ht_pos.ne').pow k).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_neg_logPowPoly_div k (by
      rw [uIcc_of_le hab] at ht
      exact lt_of_lt_of_le ha ht.1))
    (hcont.intervalIntegrable_of_Icc hab)
  rw [hftc]
  ring

/-- Integrability of $\frac{(\log t)^k}{t^2}$ on $[a, \infty)$ for every $a \ge 1$. -/
theorem integrableOn_Ici_log_pow_div_sq (k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ k / t ^ 2) (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (logPowPoly k (Real.log a) / a) a (b := id) (l := atTop) ?_ tendsto_id ?_
  · intro b
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ k / t ^ 2) (Set.Icc a b) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ha) ht.1
        exact (((Real.continuousAt_log ht_pos.ne').pow k).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · rw [Set.Ioc_eq_empty (by dsimp; linarith)]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop a] with b hab
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have hnorm_eq : (∫ t in a..b, ‖(Real.log t) ^ k / t ^ 2‖) =
        ∫ t in a..b, (Real.log t) ^ k / t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      have ht1 : 1 ≤ t := ha.trans ht.1
      have hnn : 0 ≤ (Real.log t) ^ k / t ^ 2 :=
        div_nonneg (pow_nonneg (Real.log_nonneg ht1) k) (sq_nonneg t)
      exact Real.norm_of_nonneg hnn
    rw [id_eq, hnorm_eq, intervalIntegral_log_pow_div_sq k ha_pos hab]
    have hrem_nn : 0 ≤ logPowPoly k (Real.log b) / b :=
      div_nonneg (logPowPoly_nonneg k (Real.log_nonneg (ha.trans hab))) hb_pos.le
    linarith

/-- Limit $\lim_{b \to \infty} \frac{P_k(\log b)}{b} = 0$. -/
theorem tendsto_logPowPoly_div_atTop (k : ℕ) :
    Tendsto (fun b : ℝ ↦ logPowPoly k (Real.log b) / b) atTop (𝓝 0) := by
  have hpow_lim : Tendsto (fun b : ℝ ↦ ((k + 1).factorial : ℝ) * ((Real.log b) ^ k / b))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun b : ℝ ↦ (Real.log b) ^ k / b) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    simpa [mul_zero] using h0.const_mul (((k + 1).factorial : ℝ))
  refine squeeze_zero' (g := fun b : ℝ ↦ ((k + 1).factorial : ℝ) * ((Real.log b) ^ k / b))
    ?_ ?_ hpow_lim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    exact div_nonneg (logPowPoly_nonneg k (Real.log_nonneg hb)) (by linarith)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with b hb
    have hb_pos : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
    have hlog1 : 1 ≤ Real.log b := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hb
    calc logPowPoly k (Real.log b) / b
        ≤ (((k + 1).factorial : ℝ) * (Real.log b) ^ k) / b :=
          div_le_div_of_nonneg_right (logPowPoly_le_factorial_mul_pow k hlog1) hb_pos.le
      _ = ((k + 1).factorial : ℝ) * ((Real.log b) ^ k / b) := mul_div_assoc _ _ _

/-- Exact improper integral $\int_a^\infty \frac{(\log t)^k}{t^2}\,dt = \frac{P_k(\log a)}{a}$
for $a \ge 1$. -/
theorem integral_Ici_log_pow_div_sq (k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∫ t in Set.Ici a, (Real.log t) ^ k / t ^ 2) = logPowPoly k (Real.log a) / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hi := integrableOn_Ici_log_pow_div_sq k ha
  rw [integrableOn_Ici_iff_integrableOn_Ioi] at hi
  have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hi tendsto_id
  have htend2 : Tendsto (fun b : ℝ ↦ logPowPoly k (Real.log a) / a - logPowPoly k (Real.log b) / b)
      atTop (𝓝 (logPowPoly k (Real.log a) / a)) := by
    simpa using tendsto_const_nhds.sub (tendsto_logPowPoly_div_atTop k)
  have hev : (fun b : ℝ ↦ ∫ t in a..b, (Real.log t) ^ k / t ^ 2) =ᶠ[atTop]
      fun b : ℝ ↦ logPowPoly k (Real.log a) / a - logPowPoly k (Real.log b) / b := by
    filter_upwards [eventually_ge_atTop a] with b hab
    exact intervalIntegral_log_pow_div_sq k ha_pos hab
  exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)

/-- Integrability of $\frac{(\log t)^k}{t^2} Q(t)$ on $[a, \infty)$ for all $k \in \mathbb{N}$ and
$a \ge 1$. -/
theorem integrableOn_log_pow_div_sq_mul_zeroCountQ (k : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ k / t ^ 2 * zeroCountQ t) (Set.Ici a) := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ 27 * ((Real.log t) ^ (k + 1) / t ^ 2) + 2 * ((Real.log t) ^ k / t ^ 2))
      (Set.Ici a) :=
    ((integrableOn_Ici_log_pow_div_sq (k + 1) ha).const_mul 27).add
      ((integrableOn_Ici_log_pow_div_sq k ha).const_mul 2)
  have hQ_meas : AEStronglyMeasurable zeroCountQ (volume.restrict (Set.Ici a)) :=
    aestronglyMeasurable_zeroCountQ_Ici.mono_set (Set.Ici_subset_Ici.mpr ha)
  have hlog_meas : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t) ^ k / t ^ 2)
      (volume.restrict (Set.Ici a)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ha.trans ht)
    exact (((Real.continuousAt_log ht_pos.ne').pow k).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).continuousWithinAt
  refine hdom.mono' (hlog_meas.mul hQ_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht1 : 1 ≤ t := ha.trans ht
  have hnn : 0 ≤ (Real.log t) ^ k / t ^ 2 :=
    div_nonneg (pow_nonneg (Real.log_nonneg ht1) k) (sq_nonneg t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  have hQ := abs_zeroCountQ_le ht1
  calc ((Real.log t) ^ k / t ^ 2) * |zeroCountQ t|
      ≤ ((Real.log t) ^ k / t ^ 2) * (27 * Real.log t + 2) :=
        mul_le_mul_of_nonneg_left hQ hnn
    _ = 27 * ((Real.log t) ^ (k + 1) / t ^ 2) + 2 * ((Real.log t) ^ k / t ^ 2) := by
        rw [pow_succ]
        ring

/-- Integrability of the Stieltjes kernel
$\frac{\log^m(t) - m \log^{m-1}(t)}{t^2} Q(t)$ on $[a, \infty)$ for all $m \in \mathbb{N}$ and
$a \ge 1$. -/
theorem integrableOn_stieltjesKernel (m : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn
      (fun t : ℝ ↦
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t)
      (Set.Ici a) := by
  have h1 := integrableOn_log_pow_div_sq_mul_zeroCountQ m ha
  have h2 := (integrableOn_log_pow_div_sq_mul_zeroCountQ (m - 1) ha).const_mul (m : ℝ)
  refine (h1.sub h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ici
  simp only [Pi.sub_apply]
  ring

/-- Regular-part Laurent coefficients $C_m$ of the secondary zeta function about $s = 1$, defined
by the convergent integral representation in Equation (15) / Equation (26)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L135-L137,L207-L210`). -/
@[expose] noncomputable def secondaryStieltjesCoeff (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m *
    (lowerConstB m +
      ∫ t in Set.Ici (1 : ℝ),
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t)

/-- Definitional formula for `secondaryStieltjesCoeff`. -/
theorem secondaryStieltjesCoeff_def (m : ℕ) :
    secondaryStieltjesCoeff m =
      (-1 : ℝ) ^ m *
        (lowerConstB m +
          ∫ t in Set.Ici (1 : ℝ),
            ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t) :=
  rfl

/-- Equation (15) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L135-L137`):
$$(-1)^m C_m = B_m + \int_1^\infty \frac{\log^m(t) - m \log^{m-1}(t)}{t^2} Q(t)\,dt.$$ -/
theorem neg_one_pow_mul_secondaryStieltjesCoeff (m : ℕ) :
    (-1 : ℝ) ^ m * secondaryStieltjesCoeff m =
      lowerConstB m +
        ∫ t in Set.Ici (1 : ℝ),
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t := by
  rw [secondaryStieltjesCoeff, ← mul_assoc, ← mul_pow]
  norm_num

/-- Equation (26) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L207-L209`):
$$C_0 = -Q(1) + \int_1^\infty \frac{Q(t)}{t^2}\,dt.$$ -/
theorem secondaryStieltjesCoeff_zero :
    secondaryStieltjesCoeff 0 =
      -zeroCountQ 1 + ∫ t in Set.Ici (1 : ℝ), zeroCountQ t / t ^ 2 := by
  rw [secondaryStieltjesCoeff, pow_zero, one_mul, lowerConstB_zero]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  simp [div_eq_mul_inv, mul_comm]

/-- Exact finite-$T$ decomposition relating $\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma} -
A_m(T)$ to $(-1)^m C_m$, the boundary term $\frac{\log^m(T)}{T} Q(T)$, and the tail integral over
$[T, \infty)$ for every $T \ge 1$. -/
theorem truncZeroLogSum_sub_asympMainTermA_eq (m : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    truncZeroLogSum m T - asympMainTermA m T =
      (-1 : ℝ) ^ m * secondaryStieltjesCoeff m + (Real.log T) ^ m / T * zeroCountQ T -
        ∫ t in Set.Ici T,
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t := by
  let K : ℝ → ℝ := fun t ↦
    ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t
  have h1 := truncZeroLogSum_eq_abel m hT
  have hint_all : IntegrableOn K (Set.Ici 1) := integrableOn_stieltjesKernel m le_rfl
  have hunion : Set.Ioc (1 : ℝ) T ∪ Set.Ioi T = Set.Ioi (1 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi hT
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hsplit : (∫ t in Set.Ici (1 : ℝ), K t) =
      (∫ t in (1 : ℝ)..T, K t) + ∫ t in Set.Ici T, K t := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      MeasureTheory.integral_Ici_eq_integral_Ioi,
      intervalIntegral.integral_of_le hT, ← hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Ici_self)))
        (hint_all.mono_set (Set.Ioi_subset_Ici hT))]
  rw [neg_one_pow_mul_secondaryStieltjesCoeff]
  change truncZeroLogSum m T =
      asympMainTermA m T + (Real.log T) ^ m / T * zeroCountQ T + lowerConstB m +
        ∫ t in (1 : ℝ)..T, K t at h1
  change truncZeroLogSum m T - asympMainTermA m T =
      (lowerConstB m + ∫ t in Set.Ici (1 : ℝ), K t) + (Real.log T) ^ m / T * zeroCountQ T -
        ∫ t in Set.Ici T, K t
  linarith [h1, hsplit]

/-- Explicit tail integral bound: for $T \ge e$,
$$\left|\int_T^\infty \frac{\log^m(t) - m \log^{m-1}(t)}{t^2} Q(t)\,dt\right| \le
29 (m + 1) (m + 2)! \frac{\log^{m+1}(T)}{T}.$$ -/
theorem abs_tail_integral_stieltjesKernel_le (m : ℕ) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |∫ t in Set.Ici T,
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t| ≤
      29 * ((m + 1 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) * ((Real.log T) ^ (m + 1) / T) := by
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.exp_one_gt_d9]) hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hlogT1 : 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
  let K : ℝ → ℝ := fun t ↦
    ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t
  let B : ℝ → ℝ := fun t ↦ 29 * ((m + 1 : ℕ) : ℝ) * ((Real.log t) ^ (m + 1) / t ^ 2)
  have hK_int : IntegrableOn K (Set.Ici T) := integrableOn_stieltjesKernel m hT1
  have hB_int : IntegrableOn B (Set.Ici T) :=
    (integrableOn_Ici_log_pow_div_sq (m + 1) hT1).const_mul (29 * ((m + 1 : ℕ) : ℝ))
  have hpt : ∀ t ∈ Set.Ici T, ‖K t‖ ≤ B t := by
    intro t ht
    have htT : T ≤ t := ht
    have ht1 : 1 ≤ t := hT1.trans htT
    have hlogt1 : 1 ≤ Real.log t := hlogT1.trans (Real.log_le_log hT_pos htT)
    have hQ : |zeroCountQ t| ≤ 29 * Real.log t := by
      linarith [abs_zeroCountQ_le ht1]
    have hpow_le : (Real.log t) ^ (m - 1) ≤ (Real.log t) ^ m := by
      rcases eq_zero_or_pos m with rfl | hm
      · simp
      · have hsub : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        rw [hsub, pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hlogt1) _) hlogt1
    have hnum_abs : |(Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)| ≤
        ((m + 1 : ℕ) : ℝ) * (Real.log t) ^ m := by
      have hm_mul : (m : ℝ) * (Real.log t) ^ (m - 1) ≤ (m : ℝ) * (Real.log t) ^ m :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg m)
      calc |(Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)|
          ≤ |(Real.log t) ^ m| + |(m : ℝ) * (Real.log t) ^ (m - 1)| := abs_sub _ _
        _ = (Real.log t) ^ m + (m : ℝ) * (Real.log t) ^ (m - 1) := by
            rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hlogt1) m), abs_mul,
              abs_of_nonneg (Nat.cast_nonneg m),
              abs_of_nonneg (pow_nonneg (zero_le_one.trans hlogt1) (m - 1))]
        _ ≤ ((m + 1 : ℕ) : ℝ) * (Real.log t) ^ m := by
            push_cast
            linarith
    rw [Real.norm_eq_abs]
    dsimp only [K, B]
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg t)]
    calc |(Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)| / t ^ 2 * |zeroCountQ t|
        ≤ (((m + 1 : ℕ) : ℝ) * (Real.log t) ^ m / t ^ 2) * (29 * Real.log t) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum_abs (sq_nonneg t)) hQ
            (abs_nonneg _) (by positivity)
      _ = 29 * ((m + 1 : ℕ) : ℝ) * ((Real.log t) ^ (m + 1) / t ^ 2) := by
          rw [pow_succ]
          ring
  have habs_int : |∫ t in Set.Ici T, K t| ≤ ∫ t in Set.Ici T, B t := by
    calc |∫ t in Set.Ici T, K t|
        ≤ ∫ t in Set.Ici T, ‖K t‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm K
      _ ≤ ∫ t in Set.Ici T, B t :=
          MeasureTheory.setIntegral_mono_on hK_int.norm hB_int measurableSet_Ici hpt
  have hB_eval : (∫ t in Set.Ici T, B t) =
      29 * ((m + 1 : ℕ) : ℝ) * (logPowPoly (m + 1) (Real.log T) / T) := by
    dsimp only [B]
    rw [MeasureTheory.integral_const_mul, integral_Ici_log_pow_div_sq (m + 1) hT1]
  have hpoly_bd : logPowPoly (m + 1) (Real.log T) / T ≤
      ((m + 2).factorial : ℝ) * ((Real.log T) ^ (m + 1) / T) := by
    calc logPowPoly (m + 1) (Real.log T) / T
        ≤ (((m + 2).factorial : ℝ) * (Real.log T) ^ (m + 1)) / T :=
          div_le_div_of_nonneg_right (logPowPoly_le_factorial_mul_pow (m + 1) hlogT1) hT_pos.le
      _ = ((m + 2).factorial : ℝ) * ((Real.log T) ^ (m + 1) / T) := mul_div_assoc _ _ _
  have hfac_nn : 0 ≤ 29 * ((m + 1 : ℕ) : ℝ) := by positivity
  calc |∫ t in Set.Ici T, K t|
      ≤ 29 * ((m + 1 : ℕ) : ℝ) * (logPowPoly (m + 1) (Real.log T) / T) := hB_eval ▸ habs_int
    _ ≤ 29 * ((m + 1 : ℕ) : ℝ) * (((m + 2).factorial : ℝ) * ((Real.log T) ^ (m + 1) / T)) :=
        mul_le_mul_of_nonneg_left hpoly_bd hfac_nn
    _ = 29 * ((m + 1 : ℕ) : ℝ) * ((m + 2).factorial : ℝ) * ((Real.log T) ^ (m + 1) / T) := by
        ring

/-- Equation (14) / Equation (40)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L130-L132`,
`L329-L336`): for every $m \in \mathbb{N}$,
$$\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma} - A_m(T) - (-1)^m C_m =
O\left(\frac{\log^{m+1}(T)}{T}\right)$$
as $T \to \infty$ (unconditionally). -/
theorem truncZeroLogSum_sub_asympMainTermA_sub_isBigO (m : ℕ) :
    (fun T : ℝ ↦
        (truncZeroLogSum m T - asympMainTermA m T) - (-1 : ℝ) ^ m * secondaryStieltjesCoeff m)
      =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T := by
  refine IsBigO.of_bound (29 + 29 * ((m + 1 : ℕ) : ℝ) * ((m + 2).factorial : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.exp_one_gt_d9]) hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hlogT1 : 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
  rw [truncZeroLogSum_sub_asympMainTermA_eq m hT1]
  have hsimp : (-1 : ℝ) ^ m * secondaryStieltjesCoeff m + (Real.log T) ^ m / T * zeroCountQ T -
      (∫ t in Set.Ici T,
        ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t) -
      (-1 : ℝ) ^ m * secondaryStieltjesCoeff m =
      (Real.log T) ^ m / T * zeroCountQ T -
        ∫ t in Set.Ici T,
          ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t := by
    ring
  rw [hsimp, Real.norm_eq_abs,
    Real.norm_of_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans hlogT1) (m + 1)) hT_pos.le)]
  have hbd1 : |(Real.log T) ^ m / T * zeroCountQ T| ≤ 29 * ((Real.log T) ^ (m + 1) / T) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans hlogT1) m) hT_pos.le)]
    have hQ : |zeroCountQ T| ≤ 29 * Real.log T := by
      linarith [abs_zeroCountQ_le hT1]
    calc ((Real.log T) ^ m / T) * |zeroCountQ T|
        ≤ ((Real.log T) ^ m / T) * (29 * Real.log T) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = 29 * ((Real.log T) ^ (m + 1) / T) := by
          rw [pow_succ]
          ring
  have hbd2 := abs_tail_integral_stieltjesKernel_le m hT
  have htri := abs_sub ((Real.log T) ^ m / T * zeroCountQ T)
    (∫ t in Set.Ici T,
      ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2 * zeroCountQ t)
  linarith [htri, hbd1, hbd2]

/-- **Theorem 1** (Equation 3,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L52-L58`): for every $n \ge 0$,
$$C_n = \lim_{T \to \infty} (-1)^n \left\{ \sum_{\gamma < T} \frac{\log^n(\gamma)}{\gamma} -
\frac{1}{2\pi(n+1)(n+2)} \log^{n+1}(T) \log\left(\frac{T^{n+1}}{(2\pi)^{n+2}}\right) \right\}.$$
Holds unconditionally without requiring `RiemannHypothesis`. -/
theorem theorem_1_secondaryStieltjesCoeff_limit (n : ℕ) :
    Tendsto
      (fun T : ℝ ↦
        (-1 : ℝ) ^ n *
          (truncZeroLogSum n T -
            (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) *
              (Real.log T) ^ (n + 1) *
              Real.log (T ^ (n + 1) / (2 * Real.pi) ^ (n + 2))))
      atTop (𝓝 (secondaryStieltjesCoeff n)) := by
  have hbigO := truncZeroLogSum_sub_asympMainTermA_sub_isBigO n
  have hzero : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (n + 1) / T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (n + 1) one_ne_zero
  have hdiff_zero := hbigO.trans_tendsto hzero
  have hlim_inner : Tendsto (fun T : ℝ ↦ truncZeroLogSum n T - asympMainTermA n T)
      atTop (𝓝 ((-1 : ℝ) ^ n * secondaryStieltjesCoeff n)) := by
    simpa using hdiff_zero.add_const ((-1 : ℝ) ^ n * secondaryStieltjesCoeff n)
  have hmul := hlim_inner.const_mul ((-1 : ℝ) ^ n)
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * secondaryStieltjesCoeff n) =
      secondaryStieltjesCoeff n := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [hsign] at hmul
  exact hmul

/-- Hassani's $n = 0$ limit formula (Equation 28,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L224-L226`):
$$C_0 = \lim_{T \to \infty} \left\{ \sum_{\gamma < T} \frac{1}{\gamma} -
\frac{1}{4\pi} \log(T) \log\left(\frac{T}{4\pi^2}\right) \right\}.$$ -/
theorem secondaryStieltjesCoeff_zero_limit :
    Tendsto
      (fun T : ℝ ↦
        (∑ k ∈ zetaOrdFinsetLt T, 1 / zetaOrd k) -
          (1 / (4 * Real.pi)) * Real.log T * Real.log (T / (4 * Real.pi ^ 2)))
      atTop (𝓝 (secondaryStieltjesCoeff 0)) := by
  refine (theorem_1_secondaryStieltjesCoeff_limit 0).congr fun T ↦ ?_
  simp only [truncZeroLogSum_def, pow_zero, pow_one, Nat.zero_add, Nat.cast_one, Nat.cast_ofNat,
    one_mul]
  congr 2
  · ring
  · congr 1
    ring

/-- Explicit $n = 1$ limit formula (Equation 33,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L254-L256`):
$$C_1 = \lim_{T \to \infty} -\left\{ \sum_{\gamma < T} \frac{\log(\gamma)}{\gamma} -
\frac{1}{12\pi} \log^2(T) \log\left(\frac{T^2}{8\pi^3}\right) \right\}.$$ -/
theorem secondaryStieltjesCoeff_one_limit :
    Tendsto
      (fun T : ℝ ↦
        -((∑ k ∈ zetaOrdFinsetLt T, Real.log (zetaOrd k) / zetaOrd k) -
          (1 / (12 * Real.pi)) * (Real.log T) ^ 2 * Real.log (T ^ 2 / (8 * Real.pi ^ 3))))
      atTop (𝓝 (secondaryStieltjesCoeff 1)) := by
  refine (theorem_1_secondaryStieltjesCoeff_limit 1).congr fun T ↦ ?_
  simp only [truncZeroLogSum_def, pow_one]
  norm_num
  ring_nf

/-- Explicit $n = 2$ limit formula (Equation 36,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L267-L269`):
$$C_2 = \lim_{T \to \infty} \left\{ \sum_{\gamma < T} \frac{\log^2(\gamma)}{\gamma} -
\frac{1}{24\pi} \log^3(T) \log\left(\frac{T^3}{16\pi^4}\right) \right\}.$$ -/
theorem secondaryStieltjesCoeff_two_limit :
    Tendsto
      (fun T : ℝ ↦
        (∑ k ∈ zetaOrdFinsetLt T, (Real.log (zetaOrd k)) ^ 2 / zetaOrd k) -
          (1 / (24 * Real.pi)) * (Real.log T) ^ 3 * Real.log (T ^ 3 / (16 * Real.pi ^ 4)))
      atTop (𝓝 (secondaryStieltjesCoeff 2)) := by
  refine (theorem_1_secondaryStieltjesCoeff_limit 2).congr fun T ↦ ?_
  simp only [truncZeroLogSum_def]
  norm_num
  ring_nf

end Papers.arxiv_2603_21555
