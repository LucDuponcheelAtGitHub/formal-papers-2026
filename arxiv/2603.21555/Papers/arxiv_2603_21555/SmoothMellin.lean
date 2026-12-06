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

public import Papers.arxiv_2603_21555.SeriesExpansion

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic Expansion of `f(t)` and Meromorphic Mellin Continuation across Negative Odd Integers

This module establishes the arbitrary-order asymptotic expansion of the smooth Stirling remainder
`rvmSmoothF` on $[1, \infty)$ using
`PaperLib.NumberTheory.RiemannZeta.RiemannSiegel.DigammaAsymptotic`,
derives the unconditional sharp constant bound $|f(t)| \le 0.007 / t$ eventually (used in Section 4
for the Brent–Platt–Trudgian parameter $A_2 = 0.007$), and constructs the unconditional meromorphic
continuation `smoothFMellin` of $\int_1^\infty f(t) t^{-s-1}\,dt$ to
$\mathbb{C} \setminus \{-1, -3, -5, \ldots\}$ with explicit simple poles and negative Bernoulli
residues at every negative odd integer
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L45-L50`).
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 1. Arbitrary-Order Asymptotic Expansion of `rvmSmoothF` -/

/-- Coefficient of $t^{-(2j + 1)}$ in the asymptotic expansion of `rvmSmoothF t`:
$$a_j = \frac{-c_{j+1}}{\pi (2j + 1)} > 0,$$
where $c_{j+1} = \text{riemannSiegelThetaDerivCoeff } (j + 1) < 0$. -/
noncomputable def smoothFAsympCoeff (j : ℕ) : ℝ :=
  -PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (j + 1) /
    (Real.pi * ((2 * j + 1 : ℕ) : ℝ))

/-- Strict positivity of every asymptotic coefficient `smoothFAsympCoeff j`. -/
theorem smoothFAsympCoeff_pos (j : ℕ) : 0 < smoothFAsympCoeff j := by
  rw [smoothFAsympCoeff]
  have hneg := PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff_neg (k := j)
  exact div_pos (neg_pos.mpr hneg) (by positivity [Real.pi_pos])

/-- Leading coefficient evaluation `smoothFAsympCoeff 0 = 1 / (48 * π)`. -/
theorem smoothFAsympCoeff_zero : smoothFAsympCoeff 0 = 1 / (48 * Real.pi) := by
  rw [smoothFAsympCoeff, PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff_one]
  ring

/-- Residue relation $-(2j + 1) \cdot a_j = c_{j+1} / \pi < 0$. -/
theorem neg_odd_mul_smoothFAsympCoeff (j : ℕ) :
    -((2 * j + 1 : ℕ) : ℝ) * smoothFAsympCoeff j =
      PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (j + 1) / Real.pi := by
  rw [smoothFAsympCoeff]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hodd : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hpi, hodd]

/-- Order-$r$ asymptotic remainder of `rvmSmoothF`:
$$R_r(t) = f(t) - \sum_{j=0}^{r-1} \frac{a_j}{t^{2j + 1}}.$$ -/
noncomputable def smoothFRem (r : ℕ) (t : ℝ) : ℝ :=
  rvmSmoothF t - ∑ j ∈ Finset.range r, smoothFAsympCoeff j / t ^ (2 * j + 1)

/-- At order $r = 0$, `smoothFRem 0 t = rvmSmoothF t`. -/
@[simp]
theorem smoothFRem_zero (t : ℝ) : smoothFRem 0 t = rvmSmoothF t := by
  simp [smoothFRem]

/-- Step recurrence `smoothFRem (r + 1) t = smoothFRem r t - a_r / t ^ (2r + 1)`. -/
theorem smoothFRem_succ (r : ℕ) (t : ℝ) :
    smoothFRem (r + 1) t = smoothFRem r t - smoothFAsympCoeff r / t ^ (2 * r + 1) := by
  simp only [smoothFRem, Finset.sum_range_succ]
  ring

/-- Continuity of `smoothFRem r` on $(0, \infty)$. -/
theorem continuousOn_smoothFRem (r : ℕ) : ContinuousOn (smoothFRem r) (Set.Ioi 0) := by
  induction r with
  | zero =>
    rw [funext smoothFRem_zero]
    exact continuousOn_rvmSmoothF
  | succ r ih =>
    rw [funext (smoothFRem_succ r)]
    exact ih.sub (continuousOn_const.div (continuousOn_id.pow (2 * r + 1)) fun t ht ↦
      pow_ne_zero _ (Set.mem_Ioi.mp ht).ne')

/-- Derivative of `rvmSmoothF` on $(0, \infty)$:
$f'(t) = \frac{1}{\pi}\left(\theta'(t) - \frac{1}{2}\log\left(\frac{t}{2\pi}\right)\right)$. -/
theorem hasDerivAt_rvmSmoothF {t : ℝ} (ht : 0 < t) :
    HasDerivAt rvmSmoothF
      ((deriv ExplicitPrimeAbundancy.riemannSiegelTheta t -
        (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))) / Real.pi) t := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hq : 0 < t / (2 * Real.pi) := div_pos ht h2pi
  have hd_theta : HasDerivAt ExplicitPrimeAbundancy.riemannSiegelTheta
      (deriv ExplicitPrimeAbundancy.riemannSiegelTheta t) t :=
    (PaperLib.RiemannSiegel.hasDerivAt_riemannSiegelTheta t).congr_deriv
      (PaperLib.RiemannSiegel.hasDerivAt_riemannSiegelTheta t).deriv.symm
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const 2
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) / (t / (2 * Real.pi))) t := by
    have h1 := (Real.hasDerivAt_log hq.ne').comp t ((hasDerivAt_id' t).div_const (2 * Real.pi))
    change HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi))) _ t at h1
    exact h1.congr_deriv (by ring)
  have hd_main : HasDerivAt
      (fun x : ℝ ↦ (x / 2) * Real.log (x / (2 * Real.pi)) - x / 2 - Real.pi / 8)
      ((1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))) t := by
    refine (((hd_lin.mul hd_log).sub hd_lin).sub_const (Real.pi / 8)).congr_deriv ?_
    field_simp [ht.ne', h2pi.ne']
    ring
  have hd_diff : HasDerivAt
      (fun x : ℝ ↦ ExplicitPrimeAbundancy.riemannSiegelTheta x -
        ((x / 2) * Real.log (x / (2 * Real.pi)) - x / 2 - Real.pi / 8))
      (deriv ExplicitPrimeAbundancy.riemannSiegelTheta t -
        (1 / 2 : ℝ) * Real.log (t / (2 * Real.pi))) t :=
    hd_theta.sub hd_main
  exact hd_diff.div_const Real.pi

/-- Derivative of `smoothFRem r` on $(0, \infty)$:
$$R_r'(t) = \frac{\theta'(t) - \text{riemannSiegelThetaDerivAsymp } r \, t}{\pi}.$$ -/
theorem hasDerivAt_smoothFRem (r : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (smoothFRem r)
      ((deriv ExplicitPrimeAbundancy.riemannSiegelTheta t -
        PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp r t) / Real.pi) t := by
  induction r with
  | zero =>
    rw [funext smoothFRem_zero]
    refine (hasDerivAt_rvmSmoothF ht).congr_deriv ?_
    simp [PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def]
  | succ r ih =>
    rw [funext (smoothFRem_succ r)]
    have hterm : HasDerivAt (fun x : ℝ ↦ smoothFAsympCoeff r / x ^ (2 * r + 1))
        (PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (r + 1) /
          (Real.pi * t ^ (2 * (r + 1)))) t := by
      have hp := (hasDerivAt_const t (smoothFAsympCoeff r)).div
        (hasDerivAt_pow (2 * r + 1) t) (pow_ne_zero _ ht.ne')
      refine hp.congr_deriv ?_
      rw [smoothFAsympCoeff]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hodd : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ht0 : t ≠ 0 := ht.ne'
      field_simp [hpi, hodd, ht0]
      rw [Nat.add_sub_cancel, ← pow_mul, show (2 * r + 1) * 2 = 2 * r + 2 * (r + 1) by omega,
        pow_add]
      ring
    have hd : HasDerivAt (fun x : ℝ ↦ smoothFRem r x - smoothFAsympCoeff r / x ^ (2 * r + 1))
        ((deriv ExplicitPrimeAbundancy.riemannSiegelTheta t -
            PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp r t) / Real.pi -
          PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (r + 1) /
            (Real.pi * t ^ (2 * (r + 1)))) t :=
      ih.sub hterm
    refine hd.congr_deriv ?_
    rw [PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def,
      PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def,
      Finset.sum_Icc_succ_top (Nat.succ_pos r)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring

/-- Limit $\lim_{t \to \infty} R_r(t) = 0$ for every $r \in \mathbb{N}$. -/
theorem tendsto_smoothFRem_atTop (r : ℕ) : Tendsto (smoothFRem r) atTop (𝓝 0) := by
  induction r with
  | zero =>
    rw [funext smoothFRem_zero]
    have hinv : Tendsto (fun t : ℝ ↦ (5 / Real.pi) * t⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul (5 / Real.pi)
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    calc |rvmSmoothF t| ≤ 5 / (Real.pi * t) := abs_rvmSmoothF_le ht
      _ = (5 / Real.pi) * t⁻¹ := by ring
  | succ r ih =>
    rw [funext (smoothFRem_succ r)]
    have hp : Tendsto (fun t : ℝ ↦ smoothFAsympCoeff r / t ^ (2 * r + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (t ^ (2 * r + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
      simpa [div_eq_mul_inv, mul_zero] using h0.const_mul (smoothFAsympCoeff r)
    simpa using ih.sub hp

private lemma continuousOn_riemannSiegelThetaDerivAsymp (r : ℕ) :
    ContinuousOn (PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp r) (Set.Ioi 0) := by
  induction r with
  | zero =>
    have hfun : PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp 0 =
        fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log (u / (2 * Real.pi)) := by
      ext u
      simp [PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def]
    rw [hfun]
    intro u hu
    have hu_pos : 0 < u := hu
    have hq : u / (2 * Real.pi) ≠ 0 := div_ne_zero hu_pos.ne' (by positivity)
    exact (continuousAt_const.mul
      (ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ x / (2 * Real.pi))
        (Real.continuousAt_log hq) (continuousAt_id.div_const _))).continuousWithinAt
  | succ r ih =>
    have hfun : PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp (r + 1) =
        fun u : ℝ ↦ PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp r u +
          PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (r + 1) / u ^ (2 * (r + 1)) := by
      ext u
      rw [PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def,
        PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp_def,
        Finset.sum_Icc_succ_top (Nat.succ_pos r)]
      ring
    rw [hfun]
    exact ih.add (continuousOn_const.div (continuousOn_id.pow (2 * (r + 1))) fun u hu ↦
      pow_ne_zero _ (Set.mem_Ioi.mp hu).ne')

/-- Arbitrary-order $O(t^{-(2r + 1)})$ bound for `smoothFRem r` on $[1, \infty)$:
for every $r \in \mathbb{N}$, there exists $K > 0$ such that
$|R_r(t)| \le K / t^{2r + 1}$ for all $t \ge 1$. -/
theorem exists_abs_smoothFRem_le (r : ℕ) :
    ∃ K > 0, ∀ {t : ℝ}, 1 ≤ t → |smoothFRem r t| ≤ K / t ^ (2 * r + 1) := by
  obtain ⟨C, hC_pos, hbd⟩ :=
    PaperLib.RiemannSiegel.exists_abs_deriv_riemannSiegelTheta_sub_asymp_le (r + 1)
  let K₁ : ℝ := C / (Real.pi * ((2 * r + 2 : ℕ) : ℝ))
  have hK₁_pos : 0 < K₁ := by positivity [Real.pi_pos]
  refine ⟨K₁ + smoothFAsympCoeff r, add_pos hK₁_pos (smoothFAsympCoeff_pos r), fun {t} ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hrem_succ_bd : |smoothFRem (r + 1) t| ≤ K₁ / t ^ (2 * r + 2) := by
    have hstep_b : ∀ b : ℝ, t ≤ b →
        |smoothFRem (r + 1) b - smoothFRem (r + 1) t| ≤ K₁ / t ^ (2 * r + 2) := by
      intro b htb
      let g' : ℝ → ℝ := fun u ↦
        (deriv ExplicitPrimeAbundancy.riemannSiegelTheta u -
          PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp (r + 1) u) / Real.pi
      have hg'_cont : ContinuousOn g' (Set.Icc t b) := by
        have hc_asymp : ContinuousOn
            (PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp (r + 1)) (Set.Icc t b) :=
          (continuousOn_riemannSiegelThetaDerivAsymp (r + 1)).mono fun u hu ↦
            lt_of_lt_of_le ht_pos hu.1
        exact ((PaperLib.RiemannSiegel.continuous_deriv_riemannSiegelTheta.continuousOn.sub
          hc_asymp).div_const Real.pi)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hasDerivAt_smoothFRem (r + 1) (by
          rw [uIcc_of_le htb] at hu
          exact lt_of_lt_of_le ht_pos hu.1))
        (hg'_cont.intervalIntegrable_of_Icc htb)
      have hdom_cont : ContinuousOn (fun u : ℝ ↦ (C / Real.pi) / u ^ (2 * r + 3))
          (Set.Icc t b) :=
        continuousOn_const.div (continuousOn_id.pow (2 * r + 3)) fun u (hu : u ∈ Set.Icc t b) ↦
          pow_ne_zero _ (lt_of_lt_of_le ht_pos hu.1).ne'
      have hdom_antideriv :
          (∫ u in t..b, (C / Real.pi) / u ^ (2 * r + 3)) =
            K₁ / t ^ (2 * r + 2) - K₁ / b ^ (2 * r + 2) := by
        have hd : ∀ u ∈ uIcc t b,
            HasDerivAt (fun x : ℝ ↦ -K₁ / x ^ (2 * r + 2))
              ((C / Real.pi) / u ^ (2 * r + 3)) u := by
          intro u hu
          rw [uIcc_of_le htb] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le ht_pos hu.1
          have hp := (hasDerivAt_const u (-K₁)).div
            (hasDerivAt_pow (2 * r + 2) u) (pow_ne_zero _ hu_pos.ne')
          refine hp.congr_deriv ?_
          dsimp only [K₁]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have h2r : ((2 * r + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hu0 : u ≠ 0 := hu_pos.ne'
          field_simp [hpi, h2r, hu0]
          rw [show 2 * r + 2 - 1 = 2 * r + 1 by omega, ← pow_mul,
            show (2 * r + 2) * 2 = (2 * r + 1) + (2 * r + 3) by omega, pow_add]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hdom_cont.intervalIntegrable_of_Icc htb)]
        ring
      have habs_int : |∫ u in t..b, g' u| ≤ ∫ u in t..b, (C / Real.pi) / u ^ (2 * r + 3) := by
        calc |∫ u in t..b, g' u|
            ≤ ∫ u in t..b, |g' u| :=
              intervalIntegral.abs_integral_le_integral_abs htb
          _ ≤ ∫ u in t..b, (C / Real.pi) / u ^ (2 * r + 3) := by
              refine intervalIntegral.integral_mono_on htb
                (hg'_cont.abs.intervalIntegrable_of_Icc htb)
                (hdom_cont.intervalIntegrable_of_Icc htb) fun u hu ↦ ?_
              dsimp only [g']
              rw [abs_div, abs_of_pos Real.pi_pos]
              have hu1 : 1 ≤ u := ht.trans hu.1
              have h1 := div_le_div_of_nonneg_right (hbd hu1) Real.pi_pos.le
              rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega] at h1
              calc |deriv ExplicitPrimeAbundancy.riemannSiegelTheta u -
                    PaperLib.RiemannSiegel.riemannSiegelThetaDerivAsymp (r + 1) u| / Real.pi
                  ≤ (C / u ^ (2 * r + 3)) / Real.pi := h1
                _ = (C / Real.pi) / u ^ (2 * r + 3) := by rw [div_right_comm]
      have hb_pos : 0 < b := lt_of_lt_of_le ht_pos htb
      have hdrop : 0 ≤ K₁ / b ^ (2 * r + 2) := div_nonneg hK₁_pos.le (pow_nonneg hb_pos.le _)
      rw [← hftc]
      linarith [habs_int, hdom_antideriv, hdrop]
    have hlim_abs : Tendsto (fun b : ℝ ↦ |smoothFRem (r + 1) b - smoothFRem (r + 1) t|)
        atTop (𝓝 |0 - smoothFRem (r + 1) t|) :=
      ((tendsto_smoothFRem_atTop (r + 1)).sub_const (smoothFRem (r + 1) t)).abs
    have hev : ∀ᶠ b : ℝ in atTop,
        |smoothFRem (r + 1) b - smoothFRem (r + 1) t| ≤ K₁ / t ^ (2 * r + 2) := by
      filter_upwards [eventually_ge_atTop t] with b htb
      exact hstep_b b htb
    simpa [zero_sub, abs_neg] using le_of_tendsto hlim_abs hev
  have heq : smoothFRem r t = smoothFRem (r + 1) t + smoothFAsympCoeff r / t ^ (2 * r + 1) := by
    linarith [smoothFRem_succ r t]
  have hpow_le : t ^ (2 * r + 1) ≤ t ^ (2 * r + 2) :=
    pow_le_pow_right₀ ht (by omega)
  have hrem_le' : |smoothFRem (r + 1) t| ≤ K₁ / t ^ (2 * r + 1) :=
    hrem_succ_bd.trans (div_le_div_of_nonneg_left hK₁_pos.le (pow_pos ht_pos _) hpow_le)
  rw [heq]
  calc |smoothFRem (r + 1) t + smoothFAsympCoeff r / t ^ (2 * r + 1)|
      ≤ |smoothFRem (r + 1) t| + |smoothFAsympCoeff r / t ^ (2 * r + 1)| := abs_add_le _ _
    _ = |smoothFRem (r + 1) t| + smoothFAsympCoeff r / t ^ (2 * r + 1) := by
        rw [abs_of_pos (div_pos (smoothFAsympCoeff_pos r) (pow_pos ht_pos _))]
    _ ≤ K₁ / t ^ (2 * r + 1) + smoothFAsympCoeff r / t ^ (2 * r + 1) :=
        add_le_add hrem_le' le_rfl
    _ = (K₁ + smoothFAsympCoeff r) / t ^ (2 * r + 1) := by ring

/-- Unconditional eventual BPT bound $|f(t)| \le \frac{0.007}{t}$ as $t \to \infty$, verifying the
admissibility of $A_2 = 0.007$ in Section 4
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L347`)
since $\frac{1}{48\pi} < 0.0067 < 0.007$. -/
theorem eventually_abs_rvmSmoothF_le_bptA2 :
    ∀ᶠ t : ℝ in atTop, |rvmSmoothF t| ≤ (7 / 1000 : ℝ) / t := by
  obtain ⟨K₁, hK₁, hbd⟩ := exists_abs_smoothFRem_le 1
  filter_upwards [eventually_ge_atTop (max 1 (4000 * K₁))] with t ht
  have ht1 : 1 ≤ t := (le_max_left 1 (4000 * K₁)).trans ht
  have htK : 4000 * K₁ ≤ t := (le_max_right 1 (4000 * K₁)).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have h1 : |smoothFRem 1 t| ≤ K₁ / t ^ 3 := hbd ht1
  have hrem1 : smoothFRem 1 t = rvmSmoothF t - 1 / (48 * Real.pi * t) := by
    simp only [smoothFRem, Finset.sum_range_one, smoothFAsympCoeff_zero, div_div]
    norm_num
  rw [hrem1] at h1
  have hlead : 1 / (48 * Real.pi) < 67 / 10000 := by
    have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have htail : K₁ / t ^ 3 ≤ (3 / 10000 : ℝ) / t := by
    have ht3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht1 (by omega)
    calc K₁ / t ^ 3 ≤ K₁ / t ^ 2 :=
          div_le_div_of_nonneg_left hK₁.le (pow_pos ht_pos 2) ht3
      _ = (K₁ / t) / t := by rw [sq, div_div]
      _ ≤ (1 / 4000 : ℝ) / t := by
          refine div_le_div_of_nonneg_right ?_ ht_pos.le
          rw [div_le_iff₀ ht_pos]
          linarith
      _ ≤ (3 / 10000 : ℝ) / t :=
          div_le_div_of_nonneg_right (by norm_num) ht_pos.le
  have hpos_lead : 0 < 1 / (48 * Real.pi * t) :=
    div_pos one_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht_pos)
  have htri : |rvmSmoothF t| ≤ |rvmSmoothF t - 1 / (48 * Real.pi * t)| +
      1 / (48 * Real.pi * t) := by
    have h := abs_add_le (rvmSmoothF t - 1 / (48 * Real.pi * t)) (1 / (48 * Real.pi * t))
    rwa [sub_add_cancel, abs_of_pos hpos_lead] at h
  have hlead_t : 1 / (48 * Real.pi * t) ≤ (67 / 10000 : ℝ) / t := by
    rw [show 1 / (48 * Real.pi * t) = (1 / (48 * Real.pi)) / t by ring]
    exact div_le_div_of_nonneg_right hlead.le ht_pos.le
  have hsum_frac : (3 / 10000 : ℝ) / t + (67 / 10000 : ℝ) / t = (7 / 1000 : ℝ) / t := by ring
  linarith [htri, h1, htail, hlead_t, hsum_frac]

/-! ### 2. Meromorphic Continuation of `∫₁^∞ f(t) t^(-s - 1) dt` -/

/-- Exact complex improper integral $\int_1^\infty t^{-w - 1}\,dt = \frac{1}{w}$ for
$\Re(w) > 0$. -/
theorem integral_Ici_cpow_neg_sub_one {w : ℂ} (hw : 0 < w.re) :
    (∫ t in Set.Ici (1 : ℝ), (t : ℂ) ^ (-w - 1)) = 1 / w := by
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-w - 1)) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-w.re - 1)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-w - 1))
        (volume.restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      exact (hasDerivAt_ofReal_cpow (lt_trans zero_lt_one ht)
        (-w - 1)).continuousAt.continuousWithinAt
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_ofReal_cpow (lt_trans zero_lt_one ht) (-w - 1)]
    simp
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hint_Ioi tendsto_id
  have heval : ∀ b : ℝ, 1 ≤ b →
      (∫ t in (1 : ℝ)..b, (t : ℂ) ^ (-w - 1)) = 1 / w - (b : ℂ) ^ (-w) / w := by
    intro b hb
    have hd : ∀ t ∈ uIcc (1 : ℝ) b,
        HasDerivAt (fun x : ℝ ↦ -(x : ℂ) ^ (-w) / w) ((t : ℂ) ^ (-w - 1)) t := by
      intro t ht
      rw [uIcc_of_le hb] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      refine (((hasDerivAt_ofReal_cpow ht_pos (-w)).neg).div_const w).congr_deriv ?_
      field_simp [hw_ne]
    have hc : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-w - 1)) (Set.Icc 1 b) := by
      intro t ht
      exact (hasDerivAt_ofReal_cpow (lt_of_lt_of_le zero_lt_one ht.1)
        (-w - 1)).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hb),
      Complex.ofReal_one, Complex.one_cpow]
    ring
  have hlim_b : Tendsto (fun b : ℝ ↦ (b : ℂ) ^ (-w) / w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrpow : Tendsto (fun b : ℝ ↦ (1 / ‖w‖) * b ^ (-w.re)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hw).const_mul (1 / ‖w‖)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrpow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
    rw [norm_div, norm_ofReal_cpow hb_pos (-w), Complex.neg_re, div_eq_inv_mul, one_div]
  have htend2 : Tendsto (fun b : ℝ ↦ 1 / w - (b : ℂ) ^ (-w) / w) atTop (𝓝 (1 / w)) := by
    simpa using tendsto_const_nhds.sub hlim_b
  have hev : (fun b : ℝ ↦ ∫ t in (1 : ℝ)..b, (t : ℂ) ^ (-w - 1)) =ᶠ[atTop]
      fun b : ℝ ↦ 1 / w - (b : ℂ) ^ (-w) / w := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    exact heval b hb
  exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)

/-- Integrability of `t ↦ (Real.log t) ^ j * smoothFRem r t * t ^ (-s - 1)` on `[1, ∞)` whenever
`-(2 * r + 1) < s.re`. -/
theorem integrableOn_log_pow_mul_smoothFRem_cpow (r j : ℕ) {s : ℂ}
    (hs : -(2 * (r : ℝ) + 1) < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ ((Real.log t) ^ j : ℂ) * (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ici 1) := by
  obtain ⟨K, hK, hrem⟩ := exists_abs_smoothFRem_le r
  let ε : ℝ := (s.re + (2 * (r : ℝ) + 1)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC, hlog⟩ := log_pow_le_const_mul_rpow j (ε := ε) hε
  have hdom : IntegrableOn (fun t : ℝ ↦ (C * K) * t ^ (-1 - ε)) (Set.Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (C * K)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((Real.log t) ^ j : ℂ) * (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ici 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h1 := ((Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log ht_pos.ne')).pow j).continuousWithinAt (s := Set.Ici 1)
    have h2 := Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_smoothFRem r).mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) t ht
    have h3 := (hasDerivAt_ofReal_cpow ht_pos (-s - 1)).continuousAt.continuousWithinAt
      (s := Set.Ici 1)
    exact (h1.mul h2).mul h3
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht1 : 1 ≤ t := ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg ht1), Complex.norm_real, Real.norm_eq_abs,
    norm_ofReal_cpow ht_pos (-s - 1)]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  calc (Real.log t) ^ j * |smoothFRem r t| * t ^ (-s.re - 1)
      ≤ (C * t ^ ε) * (K / t ^ (2 * r + 1)) * t ^ (-s.re - 1) := by
        have h1 := hlog ht1
        have h2 := hrem ht1
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          (Real.rpow_nonneg ht_pos.le _)
    _ = (C * K) * (t ^ ε * t ^ (-((2 * r + 1 : ℕ) : ℝ)) * t ^ (-s.re - 1)) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_natCast, div_eq_mul_inv]
        ring
    _ = (C * K) * t ^ (-1 - ε) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        congr 2
        push_cast
        dsimp [ε]
        ring

/-- Order-$r$ Mellin representation of $\int_1^\infty f(t) t^{-s-1}\,dt$, analytic on
$\{s \in \mathbb{C} \mid \Re(s) > -(2r + 1) \wedge \forall j < r, s \ne -(2j + 1)\}$. -/
noncomputable def smoothFMellinFixed (r : ℕ) (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range r, (smoothFAsympCoeff j : ℂ) / (s + (2 * (j : ℂ) + 1))) +
    ∫ t in Set.Ici (1 : ℝ), (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Holomorphicity of the remainder integral
`s ↦ ∫ t in Ici 1, (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)` on `-(2 * r + 1) < s.re`. -/
theorem differentiableOn_integral_smoothFRem (r : ℕ) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ici (1 : ℝ), (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1))
      {s : ℂ | -(2 * (r : ℝ) + 1) < s.re} := by
  intro s₀ hs₀
  let δ : ℝ := (s₀.re + (2 * (r : ℝ) + 1)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [Set.mem_ofPred_eq.mp hs₀]
  let σ₀ : ℝ := s₀.re - δ
  have hσ₀ : -(2 * (r : ℝ) + 1) < σ₀ := by dsimp [σ₀, δ]; linarith [Set.mem_ofPred_eq.mp hs₀]
  have hball_re : ∀ x ∈ Metric.ball s₀ δ, σ₀ ≤ x.re := by
    intro x hx
    rw [Metric.mem_ball, Complex.dist_eq] at hx
    have habs : |x.re - s₀.re| < δ := (Complex.abs_re_le_norm (x - s₀)).trans_lt hx
    rw [abs_lt] at habs
    dsimp [σ₀]
    linarith
  let F : ℂ → ℝ → ℂ := fun s t ↦ (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -(Real.log t : ℂ) * (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)
  let bound : ℝ → ℝ := fun t ↦
    ‖((Real.log t) ^ 1 : ℂ) * (smoothFRem r t : ℂ) * (t : ℂ) ^ (-(σ₀ : ℂ) - 1)‖
  have hF_meas : ∀ᶠ x in 𝓝 s₀, AEStronglyMeasurable (F x) (volume.restrict (Set.Ici 1)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with x hx
    have hi := integrableOn_log_pow_mul_smoothFRem_cpow r 0 (lt_of_lt_of_le hσ₀ (hball_re x hx))
    simpa [F] using hi.aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ici 1)) := by
    have hi := integrableOn_log_pow_mul_smoothFRem_cpow r 0 hs₀
    exact hi.congr_fun (fun t _ ↦ by simp [F]) measurableSet_Ici
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ici 1)) := by
    have hi := (integrableOn_log_pow_mul_smoothFRem_cpow r 1 hs₀).neg
    refine hi.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    dsimp only [F']
    simp only [Pi.neg_apply, pow_one]
    ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ici 1)) :=
    (integrableOn_log_pow_mul_smoothFRem_cpow r 1 (s := (σ₀ : ℂ)) (by simpa using hσ₀)).norm
  have h_bound : ∀ᵐ t ∂volume.restrict (Set.Ici (1 : ℝ)), ∀ x ∈ Metric.ball s₀ δ,
      ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht x hx
    have ht1 : 1 ≤ t := ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hx_re := hball_re x hx
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, pow_one,
      norm_ofReal_cpow ht_pos (-x - 1), norm_ofReal_cpow ht_pos (-(σ₀ : ℂ) - 1)]
    have hre1 : (-x - 1).re = -x.re - 1 := by simp
    have hre2 : (-(σ₀ : ℂ) - 1).re = -σ₀ - 1 := by simp
    rw [hre1, hre2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity)
  have h_diff : ∀ᵐ t ∂volume.restrict (Set.Ici (1 : ℝ)), ∀ x ∈ Metric.ball s₀ δ,
      HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht x _
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    refine ((hasDerivAt_ofReal_cpow_neg_sub_one ht_pos x).const_mul
      (smoothFRem r t : ℂ)).congr_deriv ?_
    dsimp only [F']
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact hd.differentiableAt.differentiableWithinAt

/-- Compatibility `smoothFMellinFixed r s = smoothFMellinFixed (r + 1) s` whenever
`-(2 * r + 1) < s.re`. -/
theorem smoothFMellinFixed_eq_succ (r : ℕ) {s : ℂ} (hs : -(2 * (r : ℝ) + 1) < s.re) :
    smoothFMellinFixed r s = smoothFMellinFixed (r + 1) s := by
  have hs_succ : -(2 * (((r + 1 : ℕ) : ℝ)) + 1) < s.re := by
    push_cast
    linarith
  have hw_re : 0 < (s + (2 * (r : ℂ) + 1)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re]
    linarith
  have hi_r : IntegrableOn (fun t : ℝ ↦ (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ici 1) := by
    have hi := integrableOn_log_pow_mul_smoothFRem_cpow r 0 hs
    exact hi.congr_fun (fun t _ ↦ by simp) measurableSet_Ici
  have hi_s : IntegrableOn (fun t : ℝ ↦ (smoothFRem (r + 1) t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ici 1) := by
    have hi := integrableOn_log_pow_mul_smoothFRem_cpow (r + 1) 0 hs_succ
    exact hi.congr_fun (fun t _ ↦ by simp) measurableSet_Ici
  have hpow_eq : ∀ t : ℝ, 1 ≤ t →
      ((smoothFAsympCoeff r / t ^ (2 * r + 1) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
        (smoothFAsympCoeff r : ℂ) * (t : ℂ) ^ (-(s + (2 * (r : ℂ) + 1)) - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_cpow_eq_exp ht_pos (-s - 1),
      ofReal_cpow_eq_exp ht_pos (-(s + (2 * (r : ℂ) + 1)) - 1),
      show (-(s + (2 * (r : ℂ) + 1)) - 1) * (Real.log t : ℂ) =
        (-s - 1) * (Real.log t : ℂ) - (((2 * r + 1 : ℕ) * Real.log t : ℝ) : ℂ) by
          push_cast; ring,
      Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_nat_mul, Real.exp_log ht_pos,
      Complex.ofReal_pow]
    ring
  have hi_term : IntegrableOn
      (fun t : ℝ ↦ (smoothFAsympCoeff r : ℂ) * (t : ℂ) ^ (-(s + (2 * (r : ℂ) + 1)) - 1))
      (Set.Ici 1) := by
    have hsub := hi_r.sub hi_s
    refine hsub.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    simp only [Pi.sub_apply, smoothFRem_succ, Complex.ofReal_sub]
    rw [← hpow_eq t ht]
    ring
  have hint_split :
      (∫ t in Set.Ici (1 : ℝ), (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)) =
        (smoothFAsympCoeff r : ℂ) / (s + (2 * (r : ℂ) + 1)) +
          ∫ t in Set.Ici (1 : ℝ), (smoothFRem (r + 1) t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    have hsum_fn : (∫ t in Set.Ici (1 : ℝ), (smoothFRem r t : ℂ) * (t : ℂ) ^ (-s - 1)) =
        ∫ t in Set.Ici (1 : ℝ),
          ((smoothFAsympCoeff r : ℂ) * (t : ℂ) ^ (-(s + (2 * (r : ℂ) + 1)) - 1) +
            (smoothFRem (r + 1) t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      rw [← hpow_eq t ht, smoothFRem_succ, Complex.ofReal_sub]
      ring
    rw [hsum_fn, MeasureTheory.integral_add hi_term hi_s, MeasureTheory.integral_const_mul,
      integral_Ici_cpow_neg_sub_one hw_re, mul_one_div]
  simp only [smoothFMellinFixed, Finset.sum_range_succ, hint_split]
  ring

/-- Compatibility across all orders $r_1 \le r_2$ whenever `-(2 * r₁ + 1) < s.re`. -/
theorem smoothFMellinFixed_eq_of_le {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {s : ℂ}
    (hs : -(2 * (r₁ : ℝ) + 1) < s.re) :
    smoothFMellinFixed r₁ s = smoothFMellinFixed r₂ s := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hsm : -(2 * (m : ℝ) + 1) < s.re := by
      have hm_le : (r₁ : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    exact ih.trans (smoothFMellinFixed_eq_succ m hsm)

/-- Meromorphic continuation `smoothFMellin : ℂ → ℂ` of $\int_1^\infty f(t) t^{-s-1}\,dt$ to
$\mathbb{C} \setminus \{-1, -3, -5, \ldots\}$, defined concretely by evaluating
`smoothFMellinFixed` at adaptive truncation order $\lfloor \max(0, 1 - \Re(s)) \rfloor + 1$. -/
noncomputable def smoothFMellin (s : ℂ) : ℂ :=
  smoothFMellinFixed (Nat.floor (max (0 : ℝ) (1 - s.re)) + 1) s

/-- On every half-plane `1 - (R : ℝ) < s.re` ($R \ge 1$), `smoothFMellin s` coincides identically
with `smoothFMellinFixed R s`. -/
theorem smoothFMellin_eq_fixed {R : ℕ} (hR : 1 ≤ R) {s : ℂ} (hs : 1 - (R : ℝ) < s.re) :
    smoothFMellin s = smoothFMellinFixed R s := by
  let r₀ := Nat.floor (max (0 : ℝ) (1 - s.re)) + 1
  have hr₀_lt : max (0 : ℝ) (1 - s.re) < R := by
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
    exact max_lt hR_pos (by linarith)
  have hfloor_lt : Nat.floor (max (0 : ℝ) (1 - s.re)) < R :=
    (Nat.floor_lt (le_max_left 0 _)).mpr hr₀_lt
  have hle : r₀ ≤ R := Nat.succ_le_of_lt hfloor_lt
  have hlt_r₀ : 1 - s.re < r₀ := by
    have h1 : 1 - s.re ≤ max (0 : ℝ) (1 - s.re) := le_max_right _ _
    have h2 : max (0 : ℝ) (1 - s.re) < (Nat.floor (max (0 : ℝ) (1 - s.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    dsimp only [r₀]
    push_cast
    linarith
  have hs_r₀ : -(2 * (r₀ : ℝ) + 1) < s.re := by
    have hr₀_nn : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
    linarith
  exact smoothFMellinFixed_eq_of_le hle hs_r₀

/-- For $\Re(s) > 0$, `smoothFMellin s` equals $\int_1^\infty f(t) t^{-s-1}\,dt$. -/
theorem smoothFMellin_eq_integral {s : ℂ} (hs : 0 < s.re) :
    smoothFMellin s = ∫ t in Set.Ici (1 : ℝ), (rvmSmoothF t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have h1 : smoothFMellin s = smoothFMellinFixed 1 s :=
    smoothFMellin_eq_fixed le_rfl (by push_cast; linarith)
  have h0 : smoothFMellinFixed 0 s = smoothFMellinFixed 1 s :=
    smoothFMellinFixed_eq_succ 0 (by norm_num; linarith)
  rw [h1, ← h0]
  simp [smoothFMellinFixed]

/-- Holomorphicity of `smoothFMellin` away from all negative odd integers
`{-(2 * j + 1) | j : ℕ}`. -/
theorem differentiableOn_smoothFMellin :
    DifferentiableOn ℂ smoothFMellin {s : ℂ | ∀ j : ℕ, s ≠ -(2 * (j : ℂ) + 1)} := by
  intro s₀ hs₀
  let R : ℕ := Nat.floor (max (0 : ℝ) (2 - s₀.re)) + 2
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hs₀_R : 1 - (R : ℝ) < s₀.re := by
    have h1 : 2 - s₀.re ≤ max (0 : ℝ) (2 - s₀.re) := le_max_right _ _
    have h2 : max (0 : ℝ) (2 - s₀.re) < (Nat.floor (max (0 : ℝ) (2 - s₀.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    dsimp only [R]
    push_cast
    linarith
  let W : Set ℂ := {s : ℂ | 1 - (R : ℝ) < s.re} ∩
    ⋂ j ∈ Finset.range R, {s : ℂ | s ≠ -(2 * (j : ℂ) + 1)}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_biInter_finset fun _ _ ↦ isOpen_ne)
  have hs₀_W : s₀ ∈ W := ⟨hs₀_R, Set.mem_iInter₂.mpr fun j _ ↦ hs₀ j⟩
  have hev : smoothFMellin =ᶠ[𝓝 s₀] smoothFMellinFixed R := by
    filter_upwards [hW_open.mem_nhds hs₀_W] with s hs
    exact smoothFMellin_eq_fixed hR1 hs.1
  have hd_sum : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∑ j ∈ Finset.range R, (smoothFAsympCoeff j : ℂ) / (s + (2 * (j : ℂ) + 1)))
      s₀ := by
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hne : s₀ + (2 * (j : ℂ) + 1) ≠ 0 := by
      intro h0
      exact hs₀ j (by linear_combination h0)
    exact (differentiableAt_const _).div (differentiableAt_id.add_const _) hne
  have hs₀_rem : -(2 * (R : ℝ) + 1) < s₀.re := by
    have hR_nn : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have hd_int : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ici (1 : ℝ), (smoothFRem R t : ℂ) * (t : ℂ) ^ (-s - 1)) s₀ :=
    (differentiableOn_integral_smoothFRem R s₀ hs₀_rem).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_rem)
  have hd_fixed : DifferentiableAt ℂ (smoothFMellinFixed R) s₀ :=
    hd_sum.add hd_int
  exact (hd_fixed.congr_of_eventuallyEq hev).differentiableWithinAt

/-- At every negative odd integer $s_j = -(2j + 1)$ ($j \in \mathbb{N}$), `s * smoothFMellin s`
has a genuine simple pole with nonzero negative residue
$\frac{c_{j+1}}{\pi} = \frac{\text{riemannSiegelThetaDerivCoeff } (j + 1)}{\pi} < 0$. -/
theorem tendsto_mul_smoothFMellin_pole (j : ℕ) :
    Tendsto
      (fun s : ℂ ↦ (s + (2 * (j : ℂ) + 1)) * (s * smoothFMellin s))
      (𝓝[≠] (-(2 * (j : ℂ) + 1)))
      (𝓝 (((PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (j + 1) / Real.pi : ℝ)) : ℂ)) := by
  let s_j : ℂ := -(2 * (j : ℂ) + 1)
  let R : ℕ := 2 * j + 3
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hj_lt_R : j < R := by dsimp [R]; omega
  have hs_j_re_val : s_j.re = -(2 * (j : ℝ) + 1) := by
    dsimp [s_j]
    simp
  have hs_j_re : 1 - (R : ℝ) < s_j.re := by
    rw [hs_j_re_val]
    dsimp [R]
    push_cast
    linarith
  let Rest : ℂ → ℂ := fun s ↦
    (∑ k ∈ (Finset.range R).erase j, (smoothFAsympCoeff k : ℂ) / (s + (2 * (k : ℂ) + 1))) +
      ∫ t in Set.Ici (1 : ℝ), (smoothFRem R t : ℂ) * (t : ℂ) ^ (-s - 1)
  have hRest_cont : ContinuousAt Rest s_j := by
    have hd_sum : DifferentiableAt ℂ
        (fun s : ℂ ↦ ∑ k ∈ (Finset.range R).erase j,
          (smoothFAsympCoeff k : ℂ) / (s + (2 * (k : ℂ) + 1))) s_j := by
      refine DifferentiableAt.fun_sum fun k hk ↦ ?_
      have hne_kj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hden_ne : s_j + (2 * (k : ℂ) + 1) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        rw [Complex.add_re, hs_j_re_val] at hre
        have hk_re : ((2 * (k : ℂ) + 1)).re = 2 * (k : ℝ) + 1 := by simp
        rw [hk_re, Complex.zero_re] at hre
        have hkeq : (k : ℝ) = (j : ℝ) := by linarith
        exact hne_kj (Nat.cast_injective hkeq)
      exact (differentiableAt_const _).div (differentiableAt_id.add_const _) hden_ne
    have hs_j_rem : -(2 * (R : ℝ) + 1) < s_j.re := by
      have hR_nn : (1 : ℝ) ≤ R := by exact_mod_cast hR1
      linarith
    have hd_int : DifferentiableAt ℂ
        (fun s : ℂ ↦ ∫ t in Set.Ici (1 : ℝ), (smoothFRem R t : ℂ) * (t : ℂ) ^ (-s - 1)) s_j :=
      (differentiableOn_integral_smoothFRem R s_j hs_j_rem).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_j_rem)
    exact (hd_sum.add hd_int).continuousAt
  have hev : (fun s : ℂ ↦ (s + (2 * (j : ℂ) + 1)) * (s * smoothFMellin s)) =ᶠ[𝓝[≠] s_j]
      fun s : ℂ ↦ s * (smoothFAsympCoeff j : ℂ) +
        (s + (2 * (j : ℂ) + 1)) * (s * Rest s) := by
    have hopen_re : {s : ℂ | 1 - (R : ℝ) < s.re} ∈ 𝓝 s_j :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_j_re
    filter_upwards [nhdsWithin_le_nhds hopen_re, self_mem_nhdsWithin] with s hs_re hs_ne
    rw [Set.mem_compl_singleton_iff] at hs_ne
    have hden_ne : s + (2 * (j : ℂ) + 1) ≠ 0 := by
      intro h0
      exact hs_ne (by dsimp [s_j]; linear_combination h0)
    rw [smoothFMellin_eq_fixed hR1 hs_re, smoothFMellinFixed,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj_lt_R)]
    dsimp only [Rest]
    field_simp [hden_ne]
    ring
  have hlim_rhs : Tendsto
      (fun s : ℂ ↦ s * (smoothFAsympCoeff j : ℂ) + (s + (2 * (j : ℂ) + 1)) * (s * Rest s))
      (𝓝 s_j)
      (𝓝 (((PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (j + 1) / Real.pi : ℝ)) : ℂ)) := by
    have hc_all : ContinuousAt
        (fun s : ℂ ↦ s * (smoothFAsympCoeff j : ℂ) + (s + (2 * (j : ℂ) + 1)) * (s * Rest s))
        s_j :=
      (continuousAt_id.mul continuousAt_const).add
        ((continuousAt_id.add continuousAt_const).mul (continuousAt_id.mul hRest_cont))
    have hval : s_j * (smoothFAsympCoeff j : ℂ) +
        (s_j + (2 * (j : ℂ) + 1)) * (s_j * Rest s_j) =
        (((PaperLib.RiemannSiegel.riemannSiegelThetaDerivCoeff (j + 1) / Real.pi : ℝ)) : ℂ) := by
      have hz : s_j + (2 * (j : ℂ) + 1) = 0 := by dsimp [s_j]; ring
      rw [hz, zero_mul, add_zero, ← neg_odd_mul_smoothFAsympCoeff j]
      dsimp [s_j]
      push_cast
      ring
    exact hval ▸ hc_all.tendsto
  exact (hlim_rhs.mono_left nhdsWithin_le_nhds).congr' hev.symm

end Papers.arxiv_2603_21555
