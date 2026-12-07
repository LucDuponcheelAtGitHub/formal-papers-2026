module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Analytical continuation of
   prime zeta function for $\Re(s)>\frac{1}{2}$ assuming (RH)", arXiv:2603.25076v2,
   https://arxiv.org/abs/2603.25076v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25076.AnalyticContinuation

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Branch Cut, Zeta Exponential Identity, and Asymptotic Continuation (`arXiv:2603.25076v2`)

This module completes the Section 1–3 analytic theory (taking `hRH : RiemannHypothesis` explicitly)
for Artur Kawalec, *Analytical continuation of prime zeta function for $\Re(s)>\frac{1}{2}$ assuming
(RH)* (`arXiv:2603.25076v2`):

- **Holomorphicity of $P(s)$ and $T(s)$**: proves `hasDerivAt_primeZeta` and
  `differentiableOn_primeZeta` on $\{s \in \mathbb{C} \mid 1 < \mathrm{Re}(s)\}$, and
  `differentiableOn_primeZetaHigherPowerSum` on $\{s \in \mathbb{C} \mid \frac{1}{2} <
  \mathrm{Re}(s)\}$.
- **Branch-cut jump and pole singularity**: proves upper-half-plane continuity and lower-half-plane
  limiting value on $(\frac{1}{2}, 1)$ with jump $2\pi i$ across the branch cut, imaginary part
  $-\pi$ along $(\frac{1}{2}, 1)$ (motivating the real-part plot in Section 3), and norm blowup to
  $+\infty$ as $s \to 1$ ($s \ne 1$).
- **Zeta exponential identity and conditional asymptotic continuation**: proves
  $\exp(P_{\mathrm{cont}}(s) + T(s)) = \zeta(s)$ for all $\mathrm{Re}(s) > \frac{1}{2}$,
  $s \ne 1$, the real-part relation on the branch cut, and `exists_primeZeta_asymptotic_of_rh`
  (extending `PaperLib.Complex.exists_primeZeta_asymptotic_of_one_lt_re` to $\mathrm{Re}(s) > 1/2$,
  $s \ne 1$ under `RiemannHypothesis`).

## Main declarations

- `Papers.arxiv_2603_25076.hasDerivAt_primeZeta`,
  `Papers.arxiv_2603_25076.differentiableOn_primeZeta`,
  `Papers.arxiv_2603_25076.differentiableOn_primeZetaHigherPowerSum`
- `Papers.arxiv_2603_25076.primeZetaCont_im_eq_neg_pi_of_mem_Ioo`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsGT_zero_of_rh`,
  `Papers.arxiv_2603_25076.tendsto_primeZetaCont_nhdsLT_zero_of_rh`,
  `Papers.arxiv_2603_25076.primeZetaCont_branchCut_jump_of_rh`,
  `Papers.arxiv_2603_25076.not_continuousAt_primeZetaCont_of_mem_Ioo_of_rh`,
  `Papers.arxiv_2603_25076.tendsto_norm_primeZetaCont_nhdsNE_one_of_rh`,
  `Papers.arxiv_2603_25076.not_tendsto_primeZetaCont_nhdsNE_one_of_rh`
- `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh`,
  `Papers.arxiv_2603_25076.exp_primeZetaCont_add_higherPowerSum_of_rh`,
  `Papers.arxiv_2603_25076.re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh`,
  `Papers.arxiv_2603_25076.exists_primeZeta_asymptotic_of_rh`

## Source correspondence

- `prime_zeta_stieljes_analytical_cont_new_paper_26mar26_final2.tex`:
  - Theorem 1 / Eq (3) (L52–60) & branch cut (L138):
    `tendsto_primeZetaCont_nhdsGT_zero_of_rh`, `tendsto_primeZetaCont_nhdsLT_zero_of_rh`,
    `primeZetaCont_branchCut_jump_of_rh`, `not_continuousAt_primeZetaCont_of_mem_Ioo_of_rh`,
    `tendsto_norm_primeZetaCont_nhdsNE_one_of_rh`, `not_tendsto_primeZetaCont_nhdsNE_one_of_rh`.
  - Eq (2) & Euler-product continuation (L47–50, L141):
    `differentiableOn_primeZetaHigherPowerSum`,
    `exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh`,
    `exp_primeZetaCont_add_higherPowerSum_of_rh`, `primeZetaCont_im_eq_neg_pi_of_mem_Ioo`,
    `re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh`,
    `exists_primeZeta_asymptotic_of_rh`.

## Formalization notes

None for these claims; Section 3's remark to plot $\mathrm{Re}[P(s)]$ on the branch cut is
justified by `primeZetaCont_im_eq_neg_pi_of_mem_Ioo` and
`re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh`.
-/

public section

namespace Papers.arxiv_2603_25076

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### Holomorphicity of `primeZeta` and `primeZetaHigherPowerSum` -/

private lemma summable_log_mul_prime_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes ↦ Real.log (p : ℝ) * (p : ℝ) ^ (-σ)) := by
  set ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hσε : 1 < σ - ε := by dsimp only [ε]; linarith
  have hsum : Summable (fun p : Nat.Primes ↦ (1 / ε) * (p : ℝ) ^ (-(σ - ε))) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hσε).mul_left _
  refine hsum.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hlog := Real.log_le_rpow_div hp_pos.le hε
    calc Real.log (p : ℝ) * (p : ℝ) ^ (-σ)
        ≤ ((p : ℝ) ^ ε / ε) * (p : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hp_pos.le _)
      _ = (1 / ε) * ((p : ℝ) ^ ε * (p : ℝ) ^ (-σ)) := by ring
      _ = (1 / ε) * (p : ℝ) ^ (-(σ - ε)) := by
          rw [← Real.rpow_add hp_pos]
          congr 2
          ring

/-- Complex derivative of `PaperLib.Complex.primeZeta` on
$\{s \in \mathbb{C} \mid 1 < \mathrm{Re}(s)\}$:
$$P'(s) = -\sum_{p} (\log p)\, p^{-s}.$$ -/
theorem hasDerivAt_primeZeta {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt PaperLib.Complex.primeZeta
      (-∑' p : Nat.Primes, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) s := by
  set σ : ℝ := (1 + s.re) / 2
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith
  have hσs : σ < s.re := by dsimp only [σ]; linarith
  let U : Set ℂ := {w : ℂ | σ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt σ).isPreconnected
  let g : Nat.Primes → ℂ → ℂ := fun p w ↦ (p : ℂ) ^ (-w)
  let g' : Nat.Primes → ℂ → ℂ := fun p w ↦ -(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-w)
  let u : Nat.Primes → ℝ := fun p ↦ Real.log (p : ℝ) * (p : ℝ) ^ (-σ)
  have hu : Summable u := summable_log_mul_prime_rpow_neg hσ1
  have hg : ∀ p w, w ∈ U → HasDerivAt (g p) (g' p w) w := by
    intro p w _
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    have hd := (hasDerivAt_neg w).const_cpow (Or.inl hp_c)
    refine hd.congr_deriv ?_
    dsimp only [g']
    have hlog_eq : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
    rw [hlog_eq]
    ring
  have hg' : ∀ p w, w ∈ U → ‖g' p w‖ ≤ u p := by
    intro p w (hw : σ < w.re)
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
    dsimp only [g', u]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp1),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (Real.log_nonneg hp1)
  have hs_mem : s ∈ U := hσs
  have hsum_s : Summable (g · s) := PaperLib.Complex.summable_prime_cpow_neg_iff.mpr hs
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu hU_open hU_conn hg hg' hs_mem hsum_s hs_mem
  have hfun : (fun w : ℂ ↦ ∑' p : Nat.Primes, g p w) = PaperLib.Complex.primeZeta := by
    ext w; exact (PaperLib.Complex.primeZeta_def w).symm
  rw [hfun] at hderiv
  refine hderiv.congr_deriv ?_
  rw [← tsum_neg]
  refine tsum_congr fun p ↦ ?_
  dsimp only [g']
  ring

/-- `PaperLib.Complex.primeZeta` is complex differentiable (holomorphic) on
$\{s \in \mathbb{C} \mid 1 < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_primeZeta :
    DifferentiableOn ℂ PaperLib.Complex.primeZeta {s : ℂ | 1 < s.re} :=
  fun _ hs ↦ (hasDerivAt_primeZeta hs).differentiableAt.differentiableWithinAt

/-- `PaperLib.Complex.primeZetaHigherPowerSum` ($T(s) = \sum_{m=2}^{\infty} \frac{P(ms)}{m}$) is
complex differentiable (holomorphic) on the entire half-plane
$\{s \in \mathbb{C} \mid \frac{1}{2} < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_primeZetaHigherPowerSum :
    DifferentiableOn ℂ PaperLib.Complex.primeZetaHigherPowerSum {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s (hs : 1 / 2 < s.re)
  set σ : ℝ := (1 / 2 + s.re) / 2
  have hσ_half : 1 / 2 < σ := by dsimp only [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have h2σ : 1 < 2 * σ := by linarith
  have hσs : σ < s.re := by dsimp only [σ]; linarith
  let U : Set ℂ := {w : ℂ | σ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt σ).isPreconnected
  let f : ℕ → ℂ → ℂ := fun n w ↦
    PaperLib.Complex.primeZeta (((n + 2 : ℕ) : ℂ) * w) / ((n + 2 : ℕ) : ℂ)
  let f' : ℕ → ℂ → ℂ := fun n w ↦
    -(∑' p : Nat.Primes, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * w)))
  set r : ℝ := (2 : ℝ) ^ (-σ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hσ_pos)
  set K : ℝ := ∑' p : Nat.Primes, Real.log (p : ℝ) * (p : ℝ) ^ (-(2 * σ))
  let u : ℕ → ℝ := fun n ↦ K * r ^ n
  have hbase_sum : Summable (fun p : Nat.Primes ↦ Real.log (p : ℝ) * (p : ℝ) ^ (-(2 * σ))) :=
    summable_log_mul_prime_rpow_neg h2σ
  have hu : Summable u := (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left K
  have hf : ∀ n w, w ∈ U → HasDerivAt (f n) (f' n w) w := by
    intro n w (hw : σ < w.re)
    have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
    have hnw_re : 1 < (((n + 2 : ℕ) : ℂ) * w).re := by
      have hre : (((n + 2 : ℕ) : ℂ) * w).re = ((n + 2 : ℕ) : ℝ) * w.re := by simp
      rw [hre]
      nlinarith
    have hd1 := hasDerivAt_primeZeta hnw_re
    have hd2 : HasDerivAt (fun z : ℂ ↦ ((n + 2 : ℕ) : ℂ) * z) ((n + 2 : ℕ) : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul ((n + 2 : ℕ) : ℂ)
    have hn_c : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd := (hd1.comp w hd2).div_const ((n + 2 : ℕ) : ℂ)
    refine hd.congr_deriv ?_
    dsimp only [f']
    rw [mul_div_cancel_right₀ _ hn_c]
  have hf' : ∀ n w, w ∈ U → ‖f' n w‖ ≤ u n := by
    intro n w (hw : σ < w.re)
    have hsum_maj :
        Summable (fun p : Nat.Primes ↦ (Real.log (p : ℝ) * (p : ℝ) ^ (-(2 * σ))) * r ^ n) :=
      hbase_sum.mul_right _
    have hpt : ∀ p : Nat.Primes,
        ‖(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * w))‖ ≤
          (Real.log (p : ℝ) * (p : ℝ) ^ (-(2 * σ))) * r ^ n := by
      intro p
      have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp1),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hexp : (-(((n + 2 : ℕ) : ℂ) * w)).re = -((n + 2 : ℕ) : ℝ) * w.re := by
        simp only [neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
        ring
      have h1 : -((n + 2 : ℕ) : ℝ) * w.re ≤ -(2 * σ) + (n : ℝ) * (-σ) := by
        have hn_cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hn_cast]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow_le : (p : ℝ) ^ (-((n + 2 : ℕ) : ℝ) * w.re) ≤
          (p : ℝ) ^ (-(2 * σ)) * r ^ n := by
        calc (p : ℝ) ^ (-((n + 2 : ℕ) : ℝ) * w.re)
            ≤ (p : ℝ) ^ (-(2 * σ) + (n : ℝ) * (-σ)) :=
              Real.rpow_le_rpow_of_exponent_le hp1 h1
          _ = (p : ℝ) ^ (-(2 * σ)) * ((p : ℝ) ^ (-σ)) ^ n := by
              rw [Real.rpow_add hp_pos, mul_comm (n : ℝ) (-σ), Real.rpow_mul hp_pos.le,
                Real.rpow_natCast]
          _ ≤ (p : ℝ) ^ (-(2 * σ)) * r ^ n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _)
                  (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hσ_pos.le)) n)
                (Real.rpow_nonneg hp_pos.le _)
      rw [hexp]
      calc Real.log (p : ℝ) * (p : ℝ) ^ (-((n + 2 : ℕ) : ℝ) * w.re)
          ≤ Real.log (p : ℝ) * ((p : ℝ) ^ (-(2 * σ)) * r ^ n) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.log_nonneg hp1)
        _ = (Real.log (p : ℝ) * (p : ℝ) ^ (-(2 * σ))) * r ^ n := by ring
    have hsum_term :
        Summable (fun p : Nat.Primes ↦
          (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * w))) :=
      hsum_maj.of_norm_bounded hpt
    dsimp only [f', u]
    rw [norm_neg]
    calc ‖∑' p : Nat.Primes, (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * w))‖
        ≤ ∑' p : Nat.Primes, ‖(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-(((n + 2 : ℕ) : ℂ) * w))‖ :=
          norm_tsum_le_tsum_norm hsum_term.norm
      _ ≤ ∑' p : Nat.Primes, (Real.log (p : ℝ) * (p : ℝ) ^ (-(2 * σ))) * r ^ n :=
          Summable.tsum_le_tsum hpt hsum_term.norm hsum_maj
      _ = K * r ^ n := by rw [tsum_mul_right]
  have hs_mem : s ∈ U := hσs
  have hsum_s : Summable (f · s) := PaperLib.Complex.summable_primeZetaHigherPowerSum hs
  have hd := hasDerivAt_tsum_of_isPreconnected hu hU_open hU_conn hf hf' hs_mem hsum_s hs_mem
  have hfun : (fun w : ℂ ↦ ∑' n : ℕ, f n w) = PaperLib.Complex.primeZetaHigherPowerSum := by
    ext w; exact (PaperLib.Complex.primeZetaHigherPowerSum_def w).symm
  rw [hfun] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-! ### Splitting `primeZetaCont`, Branch-Cut Jump on $(1/2, 1)$, and Pole at $s = 1$ -/

private noncomputable def primeZetaContRegularPart (w : ℂ) : ℂ :=
  (∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℂ) ^ (-w)) -
    ((primeCountingStd 2 - Real.pvLogIntegral 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ (-w) +
    w * ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-w - 1) *
      ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)

private lemma primeZetaCont_eq_regular_add_e1 (w : ℂ) :
    primeZetaCont w =
      primeZetaContRegularPart w + Complex.expIntegralE1 ((w - 1) * (Real.log 2 : ℂ)) := by
  simp only [primeZetaCont_apply, primeZetaContAt_apply, primeZetaContRegularPart]
  ring

private lemma continuousAt_primeZetaContRegularPart_of_rh (hRH : RiemannHypothesis) {s₀ : ℂ}
    (hs₀ : 1 / 2 < s₀.re) :
    ContinuousAt primeZetaContRegularPart s₀ := by
  have hd1 : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℂ) ^ (-w)) s₀ := by
    refine DifferentiableAt.fun_sum fun p hp ↦ ?_
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.pos.ne'
    exact ((hasDerivAt_id s₀).neg.const_cpow (Or.inl hp_c)).differentiableAt
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦
      ((primeCountingStd 2 - Real.pvLogIntegral 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ (-w)) s₀ := by
    refine DifferentiableAt.const_mul ?_ _
    exact ((hasDerivAt_id s₀).neg.const_cpow
      (Or.inl (by norm_num : ((2 : ℝ) : ℂ) ≠ 0))).differentiableAt
  have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ w * ∫ t in Ioi (2 : ℝ),
      (t : ℂ) ^ (-w - 1) * ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)) s₀ :=
    (differentiableOn_remainder_integral_of_rh hRH).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀)
  exact ((hd1.sub hd2).add hd3).continuousAt

/-- Along the open branch-cut segment $(\frac{1}{2}, 1) \subset \mathbb{R}$, the imaginary part of
`primeZetaCont (σ : ℂ)` equals $-\pi$. -/
theorem primeZetaCont_im_eq_neg_pi_of_mem_Ioo {σ : ℝ} (_hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    (primeZetaCont (σ : ℂ)).im = -Real.pi := by
  have hsum_im : (∑ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊, (p : ℂ) ^ (-(σ : ℂ))).im = 0 := by
    have hfun : ∀ p ∈ Nat.primesLE ⌊(2 : ℝ)⌋₊,
        (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      intro p _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hfun, ← Complex.ofReal_sum, Complex.ofReal_im]
  have hbd_im :
      (((primeCountingStd 2 - Real.pvLogIntegral 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ (-(σ : ℂ))).im =
        0 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow zero_le_two, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have hint_im : ((σ : ℂ) * ∫ t in Ioi (2 : ℝ), (t : ℂ) ^ (-(σ : ℂ) - 1) *
      ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ)).im = 0 := by
    have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-(σ : ℂ) - 1) *
        ((primeCountingStd t - Real.pvLogIntegral t : ℝ) : ℂ))
        (fun t : ℝ ↦ ((t ^ (-σ - 1) * (primeCountingStd t - Real.pvLogIntegral t) : ℝ) : ℂ))
        (Ioi (2 : ℝ)) := by
      intro t (ht : 2 < t)
      have ht_nn : 0 ≤ t := by linarith
      dsimp only
      rw [show (-(σ : ℂ) - 1) = (((-σ - 1 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow ht_nn, ← Complex.ofReal_mul]
    have hint_real :
        (∫ t in Ioi (2 : ℝ),
          ((t ^ (-σ - 1) * (primeCountingStd t - Real.pvLogIntegral t) : ℝ) : ℂ)) =
          ((∫ t in Ioi (2 : ℝ),
            t ^ (-σ - 1) * (primeCountingStd t - Real.pvLogIntegral t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint_real, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have he1_im : (Complex.expIntegralE1 (((σ : ℂ) - 1) * (Real.log 2 : ℂ))).im = -Real.pi := by
    have hpos : 0 < (1 - σ) * Real.log 2 := mul_pos (sub_pos.mpr hσ1) (Real.log_pos one_lt_two)
    have harg : (((σ : ℂ) - 1) * (Real.log 2 : ℂ)) = -(((1 - σ) * Real.log 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.expIntegralE1_ofReal_neg hpos]
    simp
  rw [primeZetaCont_apply, primeZetaContAt_apply, add_im, sub_im, add_im, hsum_im, he1_im,
    hbd_im, hint_im]
  ring

/-- **Upper-half-plane continuity onto the branch cut**: under `RiemannHypothesis`, for every
$\sigma \in (\frac{1}{2}, 1)$, approaching $\sigma$ from $\mathrm{Im}(s) > 0$ recovers
`primeZetaCont (σ : ℂ)`. -/
theorem tendsto_primeZetaCont_nhdsGT_zero_of_rh (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (primeZetaCont (σ : ℂ))) := by
  let path : ℝ → ℂ := fun y ↦ (σ : ℂ) + (y : ℂ) * I
  let φ : ℝ → ℂ := fun y ↦ (path y - 1) * (Real.log 2 : ℂ)
  let z₀ : ℂ := ((σ : ℂ) - 1) * (Real.log 2 : ℂ)
  have hz₀_re : z₀.re < 0 := by
    have h : z₀.re = (σ - 1) * Real.log 2 := by
      simp only [z₀, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero, mul_zero]
    rw [h]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hσ1) (Real.log_pos one_lt_two)
  have hz₀_im : z₀.im = 0 := by
    simp only [z₀, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_self, zero_mul, add_zero, mul_zero]
  have hpath_cont : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (σ : ℂ)) := by
    have h0 : ContinuousAt path 0 :=
      continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
    simpa [path] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hreg : Tendsto (fun y : ℝ ↦ primeZetaContRegularPart (path y)) (𝓝[>] 0)
      (𝓝 (primeZetaContRegularPart (σ : ℂ))) :=
    (continuousAt_primeZetaContRegularPart_of_rh hRH (by simpa using hσ0)).tendsto.comp
      hpath_cont
  have hφ_cont : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
    have h0 : ContinuousAt φ 0 :=
      ((continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).sub_const 1).mul_const _
    simpa [φ, path, z₀] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hφ_within : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝[{w : ℂ | 0 ≤ w.im}] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_cont ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have him : (φ y).im = y * Real.log 2 := by
      dsimp only [φ, path]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [him]
    exact mul_nonneg hy.le (Real.log_pos one_lt_two).le
  have hlog_lim : Tendsto (fun y : ℝ ↦ Complex.log (φ y)) (𝓝[>] 0) (𝓝 (Complex.log z₀)) := by
    have hlog := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hz₀_re hz₀_im).comp
      hφ_within
    have hlog_z₀ : Complex.log z₀ = (Real.log ‖z₀‖ : ℂ) + Real.pi * I := by
      rw [Complex.log, Complex.arg_eq_pi_iff.mpr ⟨hz₀_re, hz₀_im⟩]
    rwa [← hlog_z₀] at hlog
  have hser_lim : Tendsto
      (fun y : ℝ ↦ -(Real.eulerMascheroniConstant : ℂ) -
        SiegelShidlovsky.complexExpIntegralSeries (-(φ y)))
      (𝓝[>] 0)
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ) -
        SiegelShidlovsky.complexExpIntegralSeries (-z₀))) :=
    tendsto_const_nhds.sub
      (((SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp
        continuous_neg).continuousAt.tendsto).comp hφ_cont)
  have he1_lim : Tendsto (fun y : ℝ ↦ Complex.expIntegralE1 (φ y)) (𝓝[>] 0)
      (𝓝 (Complex.expIntegralE1 z₀)) := by
    have h1 := hser_lim.sub hlog_lim
    have h_lhs : (fun y : ℝ ↦
        (-(Real.eulerMascheroniConstant : ℂ) -
          SiegelShidlovsky.complexExpIntegralSeries (-(φ y))) - Complex.log (φ y)) =
        fun y : ℝ ↦ Complex.expIntegralE1 (φ y) := by
      ext y; rw [Complex.expIntegralE1_apply]; ring
    have h_rhs :
        (-(Real.eulerMascheroniConstant : ℂ) -
          SiegelShidlovsky.complexExpIntegralSeries (-z₀)) - Complex.log z₀ =
        Complex.expIntegralE1 z₀ := by
      rw [Complex.expIntegralE1_apply]; ring
    rwa [h_lhs, h_rhs] at h1
  have h_tot := hreg.add he1_lim
  simpa only [primeZetaCont_eq_regular_add_e1, path, φ, z₀] using h_tot

/-- **Lower-half-plane limit onto the branch cut**: under `RiemannHypothesis`, for every
$\sigma \in (\frac{1}{2}, 1)$, approaching $\sigma$ from $\mathrm{Im}(s) < 0$ converges to
`primeZetaCont (σ : ℂ) + 2 * Real.pi * I`. -/
theorem tendsto_primeZetaCont_nhdsLT_zero_of_rh (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] 0)
      (𝓝 (primeZetaCont (σ : ℂ) + 2 * Real.pi * I)) := by
  let path : ℝ → ℂ := fun y ↦ (σ : ℂ) + (y : ℂ) * I
  let φ : ℝ → ℂ := fun y ↦ (path y - 1) * (Real.log 2 : ℂ)
  let z₀ : ℂ := ((σ : ℂ) - 1) * (Real.log 2 : ℂ)
  have hz₀_re : z₀.re < 0 := by
    have h : z₀.re = (σ - 1) * Real.log 2 := by
      simp only [z₀, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero, mul_zero]
    rw [h]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hσ1) (Real.log_pos one_lt_two)
  have hz₀_im : z₀.im = 0 := by
    simp only [z₀, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_self, zero_mul, add_zero, mul_zero]
  have hpath_cont : Tendsto path (𝓝[<] (0 : ℝ)) (𝓝 (σ : ℂ)) := by
    have h0 : ContinuousAt path 0 :=
      continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
    simpa [path] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hreg : Tendsto (fun y : ℝ ↦ primeZetaContRegularPart (path y)) (𝓝[<] 0)
      (𝓝 (primeZetaContRegularPart (σ : ℂ))) :=
    (continuousAt_primeZetaContRegularPart_of_rh hRH (by simpa using hσ0)).tendsto.comp
      hpath_cont
  have hφ_cont : Tendsto φ (𝓝[<] (0 : ℝ)) (𝓝 z₀) := by
    have h0 : ContinuousAt φ 0 :=
      ((continuousAt_const.add
        ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).sub_const 1).mul_const _
    simpa [φ, path, z₀] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hφ_within : Tendsto φ (𝓝[<] (0 : ℝ)) (𝓝[{w : ℂ | w.im < 0}] z₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_cont ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    have him : (φ y).im = y * Real.log 2 := by
      dsimp only [φ, path]
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [him]
    exact mul_neg_of_neg_of_pos hy (Real.log_pos one_lt_two)
  have hlog_lim : Tendsto (fun y : ℝ ↦ Complex.log (φ y)) (𝓝[<] 0)
      (𝓝 (Complex.log z₀ - 2 * Real.pi * I)) := by
    have hlog := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hz₀_re hz₀_im).comp
      hφ_within
    have hlog_z₀ : (Real.log ‖z₀‖ : ℂ) - Real.pi * I = Complex.log z₀ - 2 * Real.pi * I := by
      rw [Complex.log, Complex.arg_eq_pi_iff.mpr ⟨hz₀_re, hz₀_im⟩]
      ring
    rwa [← hlog_z₀]
  have hser_lim : Tendsto
      (fun y : ℝ ↦ -(Real.eulerMascheroniConstant : ℂ) -
        SiegelShidlovsky.complexExpIntegralSeries (-(φ y)))
      (𝓝[<] 0)
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ) -
        SiegelShidlovsky.complexExpIntegralSeries (-z₀))) :=
    tendsto_const_nhds.sub
      (((SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp
        continuous_neg).continuousAt.tendsto).comp hφ_cont)
  have he1_lim : Tendsto (fun y : ℝ ↦ Complex.expIntegralE1 (φ y)) (𝓝[<] 0)
      (𝓝 (Complex.expIntegralE1 z₀ + 2 * Real.pi * I)) := by
    have h1 := hser_lim.sub hlog_lim
    have h_lhs : (fun y : ℝ ↦
        (-(Real.eulerMascheroniConstant : ℂ) -
          SiegelShidlovsky.complexExpIntegralSeries (-(φ y))) - Complex.log (φ y)) =
        fun y : ℝ ↦ Complex.expIntegralE1 (φ y) := by
      ext y; rw [Complex.expIntegralE1_apply]; ring
    have h_rhs :
        (-(Real.eulerMascheroniConstant : ℂ) -
          SiegelShidlovsky.complexExpIntegralSeries (-z₀)) - (Complex.log z₀ - 2 * Real.pi * I) =
        Complex.expIntegralE1 z₀ + 2 * Real.pi * I := by
      rw [Complex.expIntegralE1_apply]; ring
    rwa [h_lhs, h_rhs] at h1
  have h_tot := hreg.add he1_lim
  have h_eq : primeZetaContRegularPart (σ : ℂ) + (Complex.expIntegralE1 z₀ + 2 * Real.pi * I) =
      primeZetaCont (σ : ℂ) + 2 * Real.pi * I := by
    rw [primeZetaCont_eq_regular_add_e1]
    simp only [z₀]
    ring
  rw [h_eq] at h_tot
  simpa only [primeZetaCont_eq_regular_add_e1, path, φ] using h_tot

/-- **Branch-cut jump across $(\frac{1}{2}, 1)$**: under `RiemannHypothesis`, for every
$\sigma \in (\frac{1}{2}, 1)$, the vertical upper and lower limits $L_+$ and $L_-$ of
`primeZetaCont` at $\sigma$ exist and satisfy $L_- - L_+ = 2\pi i$. -/
theorem primeZetaCont_branchCut_jump_of_rh (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] 0) (𝓝 L₂) ∧
      L₂ - L₁ = 2 * Real.pi * I := by
  refine ⟨primeZetaCont (σ : ℂ), primeZetaCont (σ : ℂ) + 2 * Real.pi * I,
    tendsto_primeZetaCont_nhdsGT_zero_of_rh hRH hσ0 hσ1,
    tendsto_primeZetaCont_nhdsLT_zero_of_rh hRH hσ0 hσ1, ?_⟩
  ring

/-- Under `RiemannHypothesis`, `primeZetaCont` is discontinuous at every point of the open
branch-cut interval $(\frac{1}{2}, 1)$. -/
theorem not_continuousAt_primeZetaCont_of_mem_Ioo_of_rh (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ¬ ContinuousAt primeZetaCont (σ : ℂ) := by
  intro hc
  have hpath : Tendsto (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) (𝓝[<] (0 : ℝ)) (𝓝 (σ : ℂ)) := by
    have h0 : ContinuousAt (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) 0 :=
      continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hlim1 : Tendsto (fun y : ℝ ↦ primeZetaCont ((σ : ℂ) + (y : ℂ) * I)) (𝓝[<] 0)
      (𝓝 (primeZetaCont (σ : ℂ))) := hc.tendsto.comp hpath
  have hlim2 := tendsto_primeZetaCont_nhdsLT_zero_of_rh hRH hσ0 hσ1
  have heq := tendsto_nhds_unique hlim2 hlim1
  have hzero : 2 * (Real.pi : ℂ) * I = 0 := by
    calc 2 * (Real.pi : ℂ) * I
        = (primeZetaCont (σ : ℂ) + 2 * Real.pi * I) - primeZetaCont (σ : ℂ) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  exact Complex.two_pi_I_ne_zero hzero

/-- **Logarithmic pole singularity at $s = 1$**: under `RiemannHypothesis`,
`‖primeZetaCont s‖ → +∞` as $s \to 1$ ($s \ne 1$). -/
theorem tendsto_norm_primeZetaCont_nhdsNE_one_of_rh (hRH : RiemannHypothesis) :
    Tendsto (fun s : ℂ ↦ ‖primeZetaCont s‖) (𝓝[≠] 1) atTop := by
  let g : ℂ → ℂ := fun s ↦ primeZetaContRegularPart s - (Real.eulerMascheroniConstant : ℂ) -
    SiegelShidlovsky.complexExpIntegralSeries (-((s - 1) * (Real.log 2 : ℂ)))
  have hg_cont : ContinuousAt g 1 := by
    refine ((continuousAt_primeZetaContRegularPart_of_rh hRH (by norm_num)).sub
      continuousAt_const).sub ?_
    exact (SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp
      (((continuous_id.sub continuous_const).mul continuous_const).neg)).continuousAt
  have hg_bd : ∀ᶠ s : ℂ in 𝓝[≠] 1, ‖g s‖ ≤ ‖g 1‖ + 1 := by
    have hg_tend : Tendsto g (𝓝[≠] 1) (𝓝 (g 1)) := hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hball := Metric.tendsto_nhds.mp hg_tend 1 zero_lt_one
    filter_upwards [hball] with s hs
    have hdist : ‖g s - g 1‖ < 1 := by simpa [dist_eq_norm] using hs
    have htri : ‖g s‖ ≤ ‖g 1‖ + ‖g s - g 1‖ := by
      calc ‖g s‖ = ‖g 1 + (g s - g 1)‖ := by ring_nf
        _ ≤ ‖g 1‖ + ‖g s - g 1‖ := norm_add_le _ _
    linarith
  have hnorm_gt : Tendsto (fun s : ℂ ↦ ‖(s - 1) * (Real.log 2 : ℂ)‖) (𝓝[≠] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : ContinuousAt (fun s : ℂ ↦ ‖(s - 1) * (Real.log 2 : ℂ)‖) 1 := by fun_prop
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ)))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [Set.mem_Ioi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2_pos.le]
      exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hs)) hlog2_pos
  have hlog_blow : Tendsto
      (fun s : ℂ ↦ -Real.log ‖(s - 1) * (Real.log 2 : ℂ)‖ - (‖g 1‖ + 1)) (𝓝[≠] 1) atTop := by
    have h1 := Real.tendsto_log_nhdsGT_zero.comp hnorm_gt
    have h2 : Tendsto (fun s : ℂ ↦ -Real.log ‖(s - 1) * (Real.log 2 : ℂ)‖) (𝓝[≠] 1) atTop :=
      tendsto_neg_atBot_atTop.comp h1
    exact (tendsto_atTop_add_const_right _ (-(‖g 1‖ + 1)) h2).congr fun s ↦ by ring
  refine tendsto_atTop_mono' (𝓝[≠] 1) ?_ hlog_blow
  filter_upwards [hg_bd] with s hgs
  have heq : primeZetaCont s = g s - Complex.log ((s - 1) * (Real.log 2 : ℂ)) := by
    rw [primeZetaCont_eq_regular_add_e1, Complex.expIntegralE1_apply]
    dsimp only [g]
    ring
  have hlog_ge : -Real.log ‖(s - 1) * (Real.log 2 : ℂ)‖ ≤
      ‖Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ := by
    calc -Real.log ‖(s - 1) * (Real.log 2 : ℂ)‖
        = -(Complex.log ((s - 1) * (Real.log 2 : ℂ))).re := by rw [Complex.log_re]
      _ ≤ |(Complex.log ((s - 1) * (Real.log 2 : ℂ))).re| := neg_le_abs _
      _ ≤ ‖Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ := Complex.abs_re_le_norm _
  have htri : ‖Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ - ‖g s‖ ≤
      ‖g s - Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ := by
    have h1 : ‖Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ ≤
        ‖g s‖ + ‖g s - Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ := by
      calc ‖Complex.log ((s - 1) * (Real.log 2 : ℂ))‖
          = ‖g s - (g s - Complex.log ((s - 1) * (Real.log 2 : ℂ)))‖ := by ring_nf
        _ ≤ ‖g s‖ + ‖g s - Complex.log ((s - 1) * (Real.log 2 : ℂ))‖ := norm_sub_le _ _
    linarith
  rw [heq]
  linarith

/-- Under `RiemannHypothesis`, `primeZetaCont` has no finite limit as $s \to 1$ ($s \ne 1$). -/
theorem not_tendsto_primeZetaCont_nhdsNE_one_of_rh (hRH : RiemannHypothesis) :
    ¬ ∃ L : ℂ, Tendsto primeZetaCont (𝓝[≠] 1) (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL.norm (tendsto_norm_primeZetaCont_nhdsNE_one_of_rh hRH)

/-! ### Exponential Zeta Identity and Kawalec's Asymptotic Hypothesis -/

/-- Under `RiemannHypothesis`, the exponential Euler-product identity
$\exp(P_{\mathrm{cont}}(s) + T(s)) = \zeta(s)$ holds on the entire slit half-plane
`slitHalfPlane`. -/
theorem exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh (hRH : RiemannHypothesis)
    {s : ℂ} (hs : s ∈ slitHalfPlane) :
    Complex.exp (primeZetaCont s + PaperLib.Complex.primeZetaHigherPowerSum s) = riemannZeta s := by
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (primeZetaCont w + PaperLib.Complex.primeZetaHigherPowerSum w)
  have hF_diff : DifferentiableOn ℂ F slitHalfPlane := by
    intro w hw
    have hp := differentiableOn_primeZetaCont_of_rh hRH w hw
    have ht := differentiableOn_primeZetaHigherPowerSum w (mem_slitHalfPlane_iff.mp hw).1
    exact ((hp.add (ht.mono fun _ h ↦ (mem_slitHalfPlane_iff.mp h).1)).cexp)
  have hζ_diff : DifferentiableOn ℂ riemannZeta slitHalfPlane := fun w hw ↦
    (differentiableAt_riemannZeta (ne_one_of_mem_slitHalfPlane hw)).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F slitHalfPlane := hF_diff.analyticOnNhd isOpen_slitHalfPlane
  have hζ_an : AnalyticOnNhd ℂ riemannZeta slitHalfPlane :=
    hζ_diff.analyticOnNhd isOpen_slitHalfPlane
  have h2_mem : (2 : ℂ) ∈ slitHalfPlane := by simp; norm_num
  have hev : F =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have h_open : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_in : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
    filter_upwards [h_open.mem_nhds h2_in] with w (hw : 1 < w.re)
    dsimp only [F]
    rw [primeZetaCont_eq_primeZeta_of_one_lt_re hw,
      PaperLib.Complex.exp_primeZeta_add_higherPowerSum hw]
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hζ_an isPreconnected_slitHalfPlane h2_mem hev hs

/-- Under `RiemannHypothesis`, the exponential Euler-product identity
$$\exp\bigl(P_{\mathrm{cont}}(s) + T(s)\bigr) = \zeta(s)$$
holds for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \frac{1}{2}$ and $s \ne 1$ (including
points along the branch cut $(\frac{1}{2}, 1)$). -/
theorem exp_primeZetaCont_add_higherPowerSum_of_rh (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Complex.exp (primeZetaCont s + PaperLib.Complex.primeZetaHigherPowerSum s) = riemannZeta s := by
  by_cases hslit : s ∈ slitHalfPlane
  · exact exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh hRH hslit
  · have him : s.im = 0 := by
      by_contra hne
      exact hslit (mem_slitHalfPlane_iff.mpr ⟨hs, Or.inl hne⟩)
    have hle1 : s.re ≤ 1 := by
      by_contra hgt
      exact hslit (mem_slitHalfPlane_iff.mpr ⟨hs, Or.inr (lt_of_not_ge hgt)⟩)
    have hne1_re : s.re ≠ 1 := fun hre ↦ hs1 (Complex.ext hre him)
    have hlt1 : s.re < 1 := lt_of_le_of_ne hle1 hne1_re
    have hs_eq : s = (s.re : ℂ) := Complex.ext rfl him
    let path : ℝ → ℂ := fun y ↦ (s.re : ℂ) + (y : ℂ) * I
    have hpath : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 (s.re : ℂ)) := by
      have h0 : ContinuousAt path 0 :=
        continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)
      simpa [path] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hT_cont : ContinuousAt PaperLib.Complex.primeZetaHigherPowerSum (s.re : ℂ) :=
      differentiableOn_primeZetaHigherPowerSum.continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs))
    have hζ_cont : ContinuousAt riemannZeta (s.re : ℂ) :=
      (differentiableAt_riemannZeta (by rw [← hs_eq]; exact hs1)).continuousAt
    have hlhs : Tendsto
        (fun y : ℝ ↦
          Complex.exp (primeZetaCont (path y) + PaperLib.Complex.primeZetaHigherPowerSum (path y)))
        (𝓝[>] 0)
        (𝓝 (Complex.exp (primeZetaCont (s.re : ℂ) +
          PaperLib.Complex.primeZetaHigherPowerSum (s.re : ℂ)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_primeZetaCont_nhdsGT_zero_of_rh hRH hs hlt1).add (hT_cont.tendsto.comp hpath))
    have hrhs : Tendsto (fun y : ℝ ↦ riemannZeta (path y)) (𝓝[>] 0) (𝓝 (riemannZeta (s.re : ℂ))) :=
      hζ_cont.tendsto.comp hpath
    have hev : (fun y : ℝ ↦ Complex.exp (primeZetaCont (path y) +
          PaperLib.Complex.primeZetaHigherPowerSum (path y))) =ᶠ[𝓝[>] 0]
        fun y : ℝ ↦ riemannZeta (path y) := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hmem : path y ∈ slitHalfPlane :=
        mem_slitHalfPlane_iff.mpr ⟨by simpa [path] using hs, Or.inl (by simpa [path] using hy.ne')⟩
      exact exp_primeZetaCont_add_higherPowerSum_of_mem_slitHalfPlane_of_rh hRH hmem
    have heq := tendsto_nhds_unique (hlhs.congr' hev) hrhs
    rwa [← hs_eq] at heq

/-- Under `RiemannHypothesis`, for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > \frac{1}{2}$
and $s \ne 1$ (and in particular on the branch cut $(\frac{1}{2}, 1)$),
$$\mathrm{Re}\bigl(P_{\mathrm{cont}}(s)\bigr) + \mathrm{Re}\bigl(T(s)\bigr) = \log |\zeta(s)|.$$ -/
theorem re_primeZetaCont_add_higherPowerSum_eq_log_norm_riemannZeta_of_rh (hRH : RiemannHypothesis)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    (primeZetaCont s).re + (PaperLib.Complex.primeZetaHigherPowerSum s).re =
      Real.log ‖riemannZeta s‖ := by
  rw [← Real.log_exp ((primeZetaCont s).re + (PaperLib.Complex.primeZetaHigherPowerSum s).re),
    ← Complex.add_re, ← Complex.norm_exp, exp_primeZetaCont_add_higherPowerSum_of_rh hRH hs hs1]

/-- **Conditional prime-zeta asymptotic continuation** (extending
`PaperLib.Complex.exists_primeZeta_asymptotic_of_one_lt_re` to $\mathrm{Re}(s) > \frac{1}{2}$,
$s \ne 1$ under `RiemannHypothesis`): there exists $L \in \mathbb{C}$ (witnessed by
$L = P_{\mathrm{cont}}(s)$) such that $\exp(L + T(s)) = \zeta(s)$ and
$\sum_{p \le x} p^{-s} + E_1((s - 1)\log x) - L = O(x^{1/2 - \mathrm{Re}(s)} \log x)$. -/
theorem exists_primeZeta_asymptotic_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) :
    ∃ L : ℂ,
      Complex.exp (L + PaperLib.Complex.primeZetaHigherPowerSum s) = riemannZeta s ∧
      (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℂ) ^ (-s)) +
          Complex.expIntegralE1 ((s - 1) * (Real.log x : ℂ)) - L) =O[atTop]
        fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - s.re) * Real.log x :=
  ⟨primeZetaCont s,
    exp_primeZetaCont_add_higherPowerSum_of_rh hRH hs hs1,
    isBigO_primeZetaCont_sub_partial_add_expIntegralE1_of_rh hRH hs hs1⟩

end Papers.arxiv_2603_25076
