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
public import Papers.arxiv_2603_21555.SelbergS1Bound
public import Papers.arxiv_2603_21555.SmoothMellin

import Mathlib.Analysis.Complex.Exponential

/-!
# Brent–Platt–Trudgian (BPT) Convergence Acceleration for Secondary Stieltjes Coefficients

This module formalizes Section 4 of Artur Kawalec, *On the series expansion of the secondary zeta
function about $s=1$ and its coefficients* (`arXiv:2603.21555v2`, lines 326–383):

* `bptErrorE`, `bptErrorE2`, `bptKernel`: the primary truncation error $E_m(T)$ (Eqs. 39–40) and
  the accelerated BPT integral remainder $E_{2,m}(T)$ (Eq. 41).
* `theorem_2_secondaryStieltjesCoeff_bpt_limit`, `bpt_exact_identity`, `bptAcceleratedApprox`,
  `tendsto_bptAcceleratedApprox`: **Theorem 2** (Eq. 44, `L356-L365`) and the accelerated
  $E_2$-free BPT estimator whose truncation error equals $|E_{2,n}(T)|$.
* `abs_bptErrorE2_le_of_bounds`, `bptErrorE2_isBigO_of_rh`: the general BPT integration-by-parts
  inequality (repaired Eq. 42 under $m = 0 \vee m + 1 \le \log T$) and the conditional
  $E_{2,m}(T) = O(\log^{m+1}(T) / T^2)$ bound (Eq. 43) under `RiemannHypothesis`.
* `bptA0`, `bptA1`, `bptA2`, `bptBoundRHS`, `bptTestHeightT0`, and certified numerical enclosures
  at the $2 \times 10^6$-zero test height $T_0 = 1131944.47182486226849153321$ for $m = 0, 1, 2$.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2603_21555

/-! ### 1. Truncation Errors $E(T)$ and $E_2(T)$, Theorem 2, and Accelerated BPT Estimator -/

/-- Truncation error $E_m(T) = \left(\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma} - A_m(T)\right)
- (-1)^m C_m$ in Equation (39)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L329-L331`). -/
@[expose] noncomputable def bptErrorE (m : ℕ) (T : ℝ) : ℝ :=
  (truncZeroLogSum m T - asympMainTermA m T) - (-1 : ℝ) ^ m * secondaryStieltjesCoeff m

/-- Equation (39) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L329-L331`):
$$\sum_{\gamma < T} \frac{\log^m(\gamma)}{\gamma} - A_m(T) = (-1)^m C_m + E_m(T).$$ -/
theorem truncZeroLogSum_sub_asympMainTermA_eq_add_bptErrorE (m : ℕ) (T : ℝ) :
    truncZeroLogSum m T - asympMainTermA m T =
      (-1 : ℝ) ^ m * secondaryStieltjesCoeff m + bptErrorE m T := by
  dsimp [bptErrorE]
  ring

/-- Equation (40) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L334-L336`):
$$E_m(T) = O\left(\frac{\log^{m+1}(T)}{T}\right).$$ -/
theorem bptErrorE_isBigO (m : ℕ) :
    bptErrorE m =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T :=
  truncZeroLogSum_sub_asympMainTermA_sub_isBigO m

/-- Weight kernel $\psi_m(t) = \frac{\log^m(t) - m \log^{m-1}(t)}{t^2} = -\phi_m'(t)$ for
$\phi_m(t) = \frac{\log^m(t)}{t}$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L337`). -/
@[expose] noncomputable def bptKernel (m : ℕ) (t : ℝ) : ℝ :=
  ((Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 2

/-- Improved BPT integral remainder $E_{2,m}(T) = \int_T^\infty \psi_m(t)\,Q(t)\,dt$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L339-L365`). -/
noncomputable def bptErrorE2 (m : ℕ) (T : ℝ) : ℝ :=
  ∫ t in Set.Ici T, bptKernel m t * zeroCountQ t

/-- Exact decomposition of $E_m(T)$ for $T \ge 1$ (comparing Equation 41,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L339-L341`, with Theorem 2, Eq. 44,
`L358-L363`):
$$E_m(T) = \frac{\log^m(T)}{T}\left[N(T) - L(T)\right] - E_{2,m}(T).$$ -/
theorem bptErrorE_eq_boundary_sub_bptErrorE2 (m : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    bptErrorE m T =
      (Real.log T) ^ m / T * ((zeroCountN T : ℝ) - rvmMainL T) - bptErrorE2 m T := by
  dsimp [bptErrorE, bptErrorE2, bptKernel]
  rw [truncZeroLogSum_sub_asympMainTermA_eq m hT, zeroCountQ_def]
  ring

/-- Unconditional asymptotic bound $E_{2,m}(T) = O\left(\frac{\log^{m+1}(T)}{T}\right)$ (prior to
conditional RH acceleration). -/
theorem bptErrorE2_isBigO_unconditional (m : ℕ) :
    bptErrorE2 m =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T := by
  have hE := bptErrorE_isBigO m
  have hbd : (fun T : ℝ ↦ (Real.log T) ^ m / T * ((zeroCountN T : ℝ) - rvmMainL T))
      =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T := by
    refine IsBigO.of_bound 29 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hT1 : 1 ≤ T := le_trans (by linarith [Real.exp_one_gt_d9]) hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    have hlogT1 : 1 ≤ Real.log T := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT
    rw [← zeroCountQ_def, Real.norm_eq_abs,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans hlogT1) (m + 1)) hT_pos.le),
      abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans hlogT1) m) hT_pos.le)]
    have hQ : |zeroCountQ T| ≤ 29 * Real.log T := by linarith [abs_zeroCountQ_le hT1]
    calc ((Real.log T) ^ m / T) * |zeroCountQ T|
        ≤ ((Real.log T) ^ m / T) * (29 * Real.log T) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = 29 * ((Real.log T) ^ (m + 1) / T) := by rw [pow_succ]; ring
  refine (hbd.sub hE).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  rw [bptErrorE_eq_boundary_sub_bptErrorE2 m hT]
  ring

/-- `bptErrorE2 m T` tends to $0$ unconditionally as $T \to \infty$. -/
theorem tendsto_bptErrorE2_zero (m : ℕ) :
    Tendsto (bptErrorE2 m) atTop (𝓝 0) := by
  have hzero : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (m + 1) one_ne_zero
  exact (bptErrorE2_isBigO_unconditional m).trans_tendsto hzero

/-- Exact finite-$T$ BPT identity underlying **Theorem 2** for every $T \ge 1$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L356-L365`):
$$(-1)^n \left\{\sum_{\gamma < T} \frac{\log^n(\gamma)}{\gamma} - A_n(T) -
\frac{\log^n(T)}{T}[N(T) - L(T)] + E_{2,n}(T)\right\} = C_n.$$ -/
theorem bpt_exact_identity (n : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (-1 : ℝ) ^ n *
      (truncZeroLogSum n T -
        (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) *
          (Real.log T) ^ (n + 1) *
          Real.log (T ^ (n + 1) / (2 * Real.pi) ^ (n + 2)) -
        (Real.log T) ^ n / T *
          ((zeroCountN T : ℝ) - 7 / 8 -
            (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) +
            T / (2 * Real.pi)) +
        bptErrorE2 n T) =
      secondaryStieltjesCoeff n := by
  have hE := bptErrorE_eq_boundary_sub_bptErrorE2 n hT
  rw [bptErrorE, asympMainTermA_def, rvmMainL_def] at hE
  have hinner :
      truncZeroLogSum n T -
        (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) *
          (Real.log T) ^ (n + 1) *
          Real.log (T ^ (n + 1) / (2 * Real.pi) ^ (n + 2)) -
        (Real.log T) ^ n / T *
          ((zeroCountN T : ℝ) - 7 / 8 -
            (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) +
            T / (2 * Real.pi)) +
        bptErrorE2 n T =
      (-1 : ℝ) ^ n * secondaryStieltjesCoeff n := by
    linarith
  rw [hinner, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Theorem 2** (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L356-L365`,
Equation 44):
for every $n \ge 0$,
$$C_n = \lim_{T \to \infty} (-1)^n \Bigg\{\sum_{\gamma < T} \frac{\log^n(\gamma)}{\gamma} -
\frac{1}{2\pi(n+1)(n+2)} \log^{n+1}(T)\log\left(\frac{T^{n+1}}{(2\pi)^{n+2}}\right) -
\frac{\log^n(T)}{T}\left[N(T) - \frac{7}{8} - \frac{T}{2\pi}\log\left(\frac{T}{2\pi}\right) +
\frac{T}{2\pi}\right] + E_2(T)\Bigg\}.$$ -/
theorem theorem_2_secondaryStieltjesCoeff_bpt_limit (n : ℕ) :
    Tendsto
      (fun T : ℝ ↦
        (-1 : ℝ) ^ n *
          (truncZeroLogSum n T -
            (1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) *
              (Real.log T) ^ (n + 1) *
              Real.log (T ^ (n + 1) / (2 * Real.pi) ^ (n + 2)) -
            (Real.log T) ^ n / T *
              ((zeroCountN T : ℝ) - 7 / 8 -
                (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) +
                T / (2 * Real.pi)) +
            bptErrorE2 n T))
      atTop (𝓝 (secondaryStieltjesCoeff n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (bpt_exact_identity n hT).symm

/-- Accelerated $E_2$-free BPT finite-$T$ estimator for $C_n$ evaluated in Equations (45)–(47)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L367-L381`). -/
noncomputable def bptAcceleratedApprox (n : ℕ) (T : ℝ) : ℝ :=
  (-1 : ℝ) ^ n *
    (truncZeroLogSum n T - asympMainTermA n T -
      (Real.log T) ^ n / T * ((zeroCountN T : ℝ) - rvmMainL T))

/-- For all $T \ge 1$, the approximation error of `bptAcceleratedApprox n T` has magnitude
identically equal to `|bptErrorE2 n T|`. -/
theorem abs_bptAcceleratedApprox_sub_eq (n : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    |bptAcceleratedApprox n T - secondaryStieltjesCoeff n| = |bptErrorE2 n T| := by
  have hid := bpt_exact_identity n hT
  have hdiff : bptAcceleratedApprox n T - secondaryStieltjesCoeff n =
      -((-1 : ℝ) ^ n * bptErrorE2 n T) := by
    rw [bptAcceleratedApprox, asympMainTermA_def, rvmMainL_def]
    linarith
  rw [hdiff, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- `bptAcceleratedApprox n T` converges unconditionally to `secondaryStieltjesCoeff n`. -/
theorem tendsto_bptAcceleratedApprox (n : ℕ) :
    Tendsto (bptAcceleratedApprox n) atTop (𝓝 (secondaryStieltjesCoeff n)) := by
  have hzero : Tendsto (fun T : ℝ ↦ |bptAcceleratedApprox n T - secondaryStieltjesCoeff n|)
      atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_bptErrorE2_zero n).abs.congr'
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        exact (abs_bptAcceleratedApprox_sub_eq n hT).symm)
  have hsub : Tendsto (fun T : ℝ ↦ bptAcceleratedApprox n T - secondaryStieltjesCoeff n)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hzero)
  simpa using hsub.add_const (secondaryStieltjesCoeff n)

/-! ### 2. BPT Integration-by-Parts Inequality (Repaired Eq. 42) and Conditional Eq. (43) -/

/-- Explicit derivative $\psi_m'(t)$ of `bptKernel m` on $(0, \infty)$. -/
noncomputable def bptKernelDeriv : ℕ → ℝ → ℝ
  | 0, t => -2 / t ^ 3
  | 1, t => (3 - 2 * Real.log t) / t ^ 3
  | k + 2, t =>
      -((Real.log t) ^ k *
        (2 * (Real.log t) ^ 2 - 3 * ((k + 2 : ℕ) : ℝ) * Real.log t +
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) / t ^ 3

private lemma continuousOn_bptKernelDeriv (m : ℕ) :
    ContinuousOn (bptKernelDeriv m) (Set.Ioi (0 : ℝ)) := by
  rcases m with _ | _ | k
  · have hfun : bptKernelDeriv 0 = fun t : ℝ ↦ -2 / t ^ 3 := rfl
    rw [hfun]
    intro t (ht : 0 < t)
    exact (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 ht.ne'))
      |>.continuousWithinAt
  · have hfun : bptKernelDeriv 1 = fun t : ℝ ↦ (3 - 2 * Real.log t) / t ^ 3 := rfl
    rw [hfun]
    intro t (ht : 0 < t)
    exact ((continuousAt_const.sub (continuousAt_const.mul (Real.continuousAt_log ht.ne'))).div
      (continuousAt_id.pow 3) (pow_ne_zero 3 ht.ne')).continuousWithinAt
  · have hfun : bptKernelDeriv (k + 2) = fun t : ℝ ↦
        -((Real.log t) ^ k *
          (2 * (Real.log t) ^ 2 - 3 * ((k + 2 : ℕ) : ℝ) * Real.log t +
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) / t ^ 3 := rfl
    rw [hfun]
    intro t (ht : 0 < t)
    have hlog := Real.continuousAt_log ht.ne'
    have hnum : ContinuousAt (fun x : ℝ ↦
        -((Real.log x) ^ k *
          (2 * (Real.log x) ^ 2 - 3 * ((k + 2 : ℕ) : ℝ) * Real.log x +
            ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)))) t :=
      (((hlog.pow k).mul
        (((continuousAt_const.mul (hlog.pow 2)).sub (continuousAt_const.mul hlog)).add
          continuousAt_const)).neg)
    exact (hnum.div (continuousAt_id.pow 3) (pow_ne_zero 3 ht.ne')).continuousWithinAt

/-- For every $m \in \mathbb{N}$ and $t > 0$, `bptKernel m` has derivative `bptKernelDeriv m t` at
$t$. -/
theorem hasDerivAt_bptKernel (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bptKernel m) (bptKernelDeriv m t) t := by
  rcases m with _ | _ | k
  · have hfun : bptKernel 0 = fun x : ℝ ↦ 1 / x ^ 2 := by
      ext x
      simp [bptKernel]
    rw [hfun]
    refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).pow 2)
      (pow_ne_zero 2 ht.ne')).congr_deriv ?_
    dsimp [bptKernelDeriv]
    field_simp [ht.ne']
    ring
  · have hfun : bptKernel 1 = fun x : ℝ ↦ (Real.log x - 1) / x ^ 2 := by
      ext x
      simp [bptKernel]
    rw [hfun]
    refine (((Real.hasDerivAt_log ht.ne').sub_const 1).div ((hasDerivAt_id t).pow 2)
      (pow_ne_zero 2 ht.ne')).congr_deriv ?_
    dsimp [bptKernelDeriv]
    field_simp [ht.ne']
    ring
  · have hfun : bptKernel (k + 2) = fun x : ℝ ↦
        ((Real.log x) ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * (Real.log x) ^ (k + 1)) / x ^ 2 := by
      ext x
      simp [bptKernel]
    rw [hfun]
    have hd1 := (Real.hasDerivAt_log ht.ne').pow (k + 2)
    have hd2 := ((Real.hasDerivAt_log ht.ne').pow (k + 1)).const_mul ((k + 2 : ℕ) : ℝ)
    refine ((hd1.sub hd2).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht.ne')).congr_deriv ?_
    dsimp [bptKernelDeriv]
    simp only [pow_succ]
    field_simp [ht.ne']
    push_cast
    ring

private lemma bptKernel_nonneg_of_threshold {m : ℕ} {T t : ℝ} (hT1 : 1 ≤ T) (ht : T ≤ t)
    (hthresh : m = 0 ∨ ((m + 1 : ℕ) : ℝ) ≤ Real.log T) :
    0 ≤ bptKernel m t := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
  have hlog_mono : Real.log T ≤ Real.log t :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hT1) ht
  rcases m with _ | _ | k
  · simp only [bptKernel, pow_zero, Nat.cast_zero, zero_mul, sub_zero]
    positivity
  · rcases hthresh with hm0 | hlog
    · cases hm0
    · norm_num at hlog
      have h1 : bptKernel 1 t = (Real.log t - 1) / t ^ 2 := by simp [bptKernel]
      rw [h1]
      exact div_nonneg (by linarith) (sq_nonneg t)
  · rcases hthresh with hm0 | hlog
    · cases hm0
    · have hlog_ge : ((k + 2 : ℕ) : ℝ) ≤ Real.log t := by
        push_cast at hlog ⊢
        linarith
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (hT1.trans ht)
      have hnum : (Real.log t) ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * (Real.log t) ^ (k + 1) =
          (Real.log t) ^ (k + 1) * (Real.log t - ((k + 2 : ℕ) : ℝ)) := by
        rw [pow_succ]
        ring
      rw [bptKernel, Nat.add_sub_cancel, hnum]
      exact div_nonneg (mul_nonneg (pow_nonneg hlog_nn _) (by linarith)) (sq_nonneg t)

private lemma bptKernelDeriv_nonpos_of_threshold {m : ℕ} {T t : ℝ} (hT1 : 1 ≤ T) (ht : T ≤ t)
    (hthresh : m = 0 ∨ ((m + 1 : ℕ) : ℝ) ≤ Real.log T) :
    bptKernelDeriv m t ≤ 0 := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
  have hlog_mono : Real.log T ≤ Real.log t :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hT1) ht
  rcases m with _ | _ | k
  · dsimp [bptKernelDeriv]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · rcases hthresh with hm0 | hlog
    · cases hm0
    · norm_num at hlog
      dsimp [bptKernelDeriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · rcases hthresh with hm0 | hlog
    · cases hm0
    · dsimp [bptKernelDeriv]
      let u : ℝ := Real.log t - ((k + 3 : ℕ) : ℝ)
      have hu_nn : 0 ≤ u := by
        dsimp [u]
        push_cast at hlog ⊢
        linarith
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (hT1.trans ht)
      have hquad : 2 * (Real.log t) ^ 2 - 3 * ((k + 2 : ℕ) : ℝ) * Real.log t +
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          2 + ((k + 6 : ℕ) : ℝ) * u + 2 * u ^ 2 := by
        have hL : Real.log t = ((k + 3 : ℕ) : ℝ) + u := by dsimp [u]; ring
        rw [hL]
        push_cast
        ring
      rw [hquad]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (pow_nonneg hlog_nn k) (by positivity)))
        (by positivity)

private lemma integral_bptKernel_div_le (m : ℕ) {T : ℝ} (hT1 : 1 ≤ T)
    (hthresh : m = 0 ∨ ((m + 1 : ℕ) : ℝ) ≤ Real.log T) :
    IntegrableOn (fun t : ℝ ↦ bptKernel m t / t) (Set.Ici T) ∧
      ∫ t in Set.Ici T, bptKernel m t / t ≤ (Real.log T) ^ m / T ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (Real.log t) ^ m / t ^ 2
  let g' : ℝ → ℝ := fun t ↦
    (2 * (Real.log t) ^ m - (m : ℝ) * (Real.log t) ^ (m - 1)) / t ^ 3
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (-g' t) t := by
    intro t ht
    rcases eq_zero_or_pos m with rfl | hm
    · have hfun : g = fun x : ℝ ↦ 1 / x ^ 2 := by ext x; simp [g]
      rw [hfun]
      refine ((hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).pow 2)
        (pow_ne_zero 2 ht.ne')).congr_deriv ?_
      dsimp [g']
      field_simp [ht.ne']
      ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      refine (((Real.hasDerivAt_log ht.ne').pow (k + 1)).div ((hasDerivAt_id t).pow 2)
        (pow_ne_zero 2 ht.ne')).congr_deriv ?_
      dsimp [g']
      field_simp [ht.ne']
      ring
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    obtain ⟨C_log, hC_log_pos, hC_log⟩ := log_pow_le_const_mul_rpow m (ε := 1) zero_lt_one
    have hmaj : Tendsto (fun t : ℝ ↦ C_log / t) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact div_nonneg (pow_nonneg (Real.log_nonneg ht) m) (sq_nonneg t)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have h1 : (Real.log t) ^ m ≤ C_log * t := by simpa using hC_log ht
      calc (Real.log t) ^ m / t ^ 2 ≤ (C_log * t) / t ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg t)
        _ = C_log / t := by field_simp [ht_pos.ne']
  have hg'_nonneg : ∀ t ≥ T, 0 ≤ g' t := by
    intro t ht
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (hT1.trans ht)
    have hkern_nn := bptKernel_nonneg_of_threshold hT1 ht hthresh
    have hle : bptKernel m t / t ≤ g' t := by
      dsimp [bptKernel, g']
      rw [div_div, ← pow_succ]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlog_nn m]) (by positivity)
    exact (div_nonneg hkern_nn hpos.le).trans hle
  have hg'_int : IntegrableOn g' (Set.Ioi T) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x (hx : T ≤ x) ↦
        ((hg_deriv x (lt_of_lt_of_le zero_lt_one (hT1.trans hx))).neg).congr_deriv (neg_neg _))
      (fun x (hx : T < x) ↦ hg'_nonneg x hx.le)
      (by
        rw [Pi.neg_def]
        simpa only [neg_zero] using hg_zero.neg)
  have hg'_val : ∫ t in Set.Ioi T, g' t = g T := by
    have hlim := intervalIntegral_tendsto_integral_Ioi T hg'_int tendsto_id
    have hftc : (fun U : ℝ ↦ ∫ t in T..U, g' t) =ᶠ[atTop] fun U : ℝ ↦ g T - g U := by
      filter_upwards [eventually_ge_atTop T] with U hU
      have hsub : uIoc T U ⊆ Set.Ioi T := by rw [uIoc_of_le hU]; exact Set.Ioc_subset_Ioi_self
      have hderiv : ∀ x ∈ uIcc T U, HasDerivAt (fun y ↦ -g y) (g' x) x := by
        intro x hx
        rw [uIcc_of_le hU] at hx
        exact ((hg_deriv x (lt_of_lt_of_le zero_lt_one (hT1.trans hx.1))).neg).congr_deriv
          (neg_neg _)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (intervalIntegrable_iff.mpr (hg'_int.mono_set hsub))
      linarith
    have hlim2 : Tendsto (fun U : ℝ ↦ g T - g U) atTop (𝓝 (g T)) := by
      simpa using (tendsto_const_nhds (x := g T)).sub hg_zero
    exact tendsto_nhds_unique hlim (hlim2.congr' hftc.symm)
  have hg'_ici : IntegrableOn g' (Set.Ici T) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hg'_int
  have hkern_meas : AEStronglyMeasurable (fun t : ℝ ↦ bptKernel m t / t)
      (volume.restrict (Set.Ici T)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    intro t (ht : T ≤ t)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
    exact ((hasDerivAt_bptKernel m ht_pos).continuousAt.div continuousAt_id ht_pos.ne')
      |>.continuousWithinAt
  have hkern_int : IntegrableOn (fun t : ℝ ↦ bptKernel m t / t) (Set.Ici T) := by
    refine hg'_ici.mono' hkern_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
    have hnn := div_nonneg (bptKernel_nonneg_of_threshold hT1 ht hthresh) ht_pos.le
    rw [Real.norm_of_nonneg hnn]
    dsimp [bptKernel, g']
    rw [div_div, ← pow_succ]
    exact div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (Real.log_nonneg (hT1.trans ht)) m]) (by positivity)
  refine ⟨hkern_int, ?_⟩
  have hle := MeasureTheory.setIntegral_mono_on hkern_int hg'_ici measurableSet_Ici fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (hT1.trans ht)
    dsimp [bptKernel, g']
    rw [div_div, ← pow_succ]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlog_nn m]) (by positivity)
  have hg'_ici_val : ∫ t in Set.Ici T, g' t = (Real.log T) ^ m / T ^ 2 := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, hg'_val]
  rw [hg'_ici_val] at hle
  exact hle

private lemma integral_eq_sub_of_hasDerivAt_off_finset_aux :
    ∀ n : ℕ, ∀ {f f' : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b) (F : Finset ℝ),
      F.card ≤ n →
      ContinuousOn f (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ F → HasDerivAt f (f' x) x) →
      IntervalIntegrable f' volume a b →
      ∫ x in a..b, f' x = f b - f a
  | 0, f, f', a, b, hab, F, hcard, hcont, hderiv, hint => by
      have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hF
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun x hx ↦ hderiv x hx (Finset.notMem_empty x)) hint
  | n + 1, f, f', a, b, hab, F, hcard, hcont, hderiv, hint => by
      by_cases hex : ∃ c ∈ F, c ∈ Set.Ioo a b
      · obtain ⟨c, hcF, hc_ioo⟩ := hex
        let F' := F.erase c
        have hcard' : F'.card ≤ n := by
          have hlt := Finset.card_erase_lt_of_mem hcF
          dsimp [F']
          omega
        have hac : a ≤ c := hc_ioo.1.le
        have hcb : c ≤ b := hc_ioo.2.le
        have hi_ac : IntervalIntegrable f' volume a c :=
          hint.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hcb)
        have hi_cb : IntervalIntegrable f' volume c b :=
          hint.mono_set (by rw [uIcc_of_le hcb, uIcc_of_le hab]; exact Set.Icc_subset_Icc_left hac)
        have h1 := integral_eq_sub_of_hasDerivAt_off_finset_aux n hac F' hcard'
          (hcont.mono (Set.Icc_subset_Icc_right hcb))
          (fun x hx hxF' ↦ hderiv x ⟨hx.1, hx.2.trans hc_ioo.2⟩ fun hxF ↦
            hxF' (Finset.mem_erase.mpr ⟨hx.2.ne, hxF⟩))
          hi_ac
        have h2 := integral_eq_sub_of_hasDerivAt_off_finset_aux n hcb F' hcard'
          (hcont.mono (Set.Icc_subset_Icc_left hac))
          (fun x hx hxF' ↦ hderiv x ⟨hc_ioo.1.trans hx.1, hx.2⟩ fun hxF ↦
            hxF' (Finset.mem_erase.mpr ⟨hx.1.ne', hxF⟩))
          hi_cb
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_ac hi_cb, h1, h2]
        ring
      · push Not at hex
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
          (fun x hx ↦ hderiv x hx fun hxF ↦ hex x hxF hx) hint

private lemma hasDerivAt_selbergS1_of_avoid {t : ℝ} (ht : 0 < t)
    (havoid : ∀ k : ℕ, t ≠ zetaOrd k) :
    HasDerivAt Complex.selbergS1 (rvmArgS t) t := by
  let F_ord : Finset ℕ := zetaOrdFinsetLt (t + 1)
  let V_lo : Set ℝ := ⋂ k ∈ F_ord.filter (fun k ↦ zetaOrd k < t), Set.Ioi (zetaOrd k)
  let V_hi : Set ℝ := ⋂ k ∈ F_ord.filter (fun k ↦ t < zetaOrd k), Set.Iio (zetaOrd k)
  let W : Set ℝ := Set.Ioo 0 (t + 1) ∩ V_lo ∩ V_hi
  have hW_open : IsOpen W :=
    (isOpen_Ioo.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_Ioi)).inter
      (isOpen_biInter_finset fun _ _ ↦ isOpen_Iio)
  have ht_W : t ∈ W := by
    refine ⟨⟨⟨ht, by linarith⟩, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩,
      Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
    · exact (Finset.mem_filter.mp hk).2
    · exact (Finset.mem_filter.mp hk).2
  obtain ⟨δ, hδ_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open t ht_W
  let g_const : ℝ → ℝ := fun u ↦
    (zeroCountN t : ℝ) - (ExplicitPrimeAbundancy.riemannSiegelTheta u / Real.pi + 1)
  have hg_cont : Continuous g_const :=
    continuous_const.sub
      ((ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi).add
        continuous_const)
  have hback_eq : ∀ u ∈ Metric.ball t δ, Complex.backlundS u = g_const u := by
    intro u hu
    have huW := hball_W hu
    have hu_pos : 0 < u := huW.1.1.1
    have hu_lt : u < t + 1 := huW.1.1.2
    have hu_avoid_ord : ∀ k : ℕ, u ≠ zetaOrd k := by
      intro k hk_eq
      by_cases hkF : k ∈ F_ord
      · rcases lt_trichotomy (zetaOrd k) t with hlt | heq | hgt
        · have hu_gt : zetaOrd k < u :=
            Set.mem_iInter₂.mp huW.1.2 k (Finset.mem_filter.mpr ⟨hkF, hlt⟩)
          linarith
        · exact havoid k heq.symm
        · have hu_lt_k : u < zetaOrd k :=
            Set.mem_iInter₂.mp huW.2 k (Finset.mem_filter.mpr ⟨hkF, hgt⟩)
          linarith
      · rw [mem_zetaOrdFinsetLt] at hkF
        linarith
    have hu_avoid_idx := zetaZeroVal_im_ne_of_ne_zetaOrd hu_pos hu_avoid_ord
    have hfin_eq : zetaOrdFinsetLt u = zetaOrdFinsetLt t := by
      ext k
      simp only [mem_zetaOrdFinsetLt]
      constructor
      · intro hku
        have hkF : k ∈ F_ord := mem_zetaOrdFinsetLt.mpr (hku.trans hu_lt)
        by_contra hnot_lt
        have hgt : t < zetaOrd k := lt_of_le_of_ne (not_lt.mp hnot_lt) (havoid k)
        have hu_lt_k : u < zetaOrd k :=
          Set.mem_iInter₂.mp huW.2 k (Finset.mem_filter.mpr ⟨hkF, hgt⟩)
        linarith
      · intro hkt
        have hkF : k ∈ F_ord := mem_zetaOrdFinsetLt.mpr (by linarith)
        exact Set.mem_iInter₂.mp huW.1.2 k (Finset.mem_filter.mpr ⟨hkF, hkt⟩)
    have hN_eq : ExplicitPrimeAbundancy.zetaZeroCount u = zeroCountN t := by
      rw [← zeroCountN_eq_epa_of_avoid hu_avoid_idx, zeroCountN_eq_card_zetaOrdFinsetLt,
        zeroCountN_eq_card_zetaOrdFinsetLt, hfin_eq]
    rw [Complex.backlundS_eq_zetaZeroCount_sub hu_pos hu_avoid_idx, hN_eq]
  have hev : Complex.selbergS1 =ᶠ[𝓝 t]
      fun u : ℝ ↦ Complex.selbergS1 t + ∫ y in t..u, g_const y := by
    filter_upwards [Metric.ball_mem_nhds t hδ_pos] with u hu
    have hu_pos : 0 < u := (hball_W hu).1.1.1
    have hsub := Complex.selbergS1_sub_selbergS1 ht.le hu_pos.le
    have hint_eq : ∫ y in t..u, Complex.backlundS y = ∫ y in t..u, g_const y := by
      refine intervalIntegral.integral_congr fun y hy ↦ hback_eq y ?_
      rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith)]
        rw [abs_of_nonneg (by linarith)] at hu
        linarith
      · rw [abs_of_nonpos (by linarith)]
        rw [abs_of_nonpos (by linarith)] at hu
        linarith
    linarith
  have hd_rhs : HasDerivAt (fun u : ℝ ↦ Complex.selbergS1 t + ∫ y in t..u, g_const y)
      (g_const t) t := by
    simpa using (hg_cont.integral_hasStrictDerivAt t t).hasDerivAt.const_add (Complex.selbergS1 t)
  have hgt_eq : g_const t = rvmArgS t := by
    rw [rvmArgS_def, ← hback_eq t (Metric.mem_ball_self hδ_pos)]
  exact hgt_eq ▸ hd_rhs.congr_of_eventuallyEq hev

/-- BPT constant $A_0 = 2.067$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L347`). -/
noncomputable def bptA0 : ℝ := 2067 / 1000

/-- BPT constant $A_1 = 0.059$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L347`). -/
noncomputable def bptA1 : ℝ := 59 / 1000

/-- BPT constant $A_2 = 0.007$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L347`). -/
noncomputable def bptA2 : ℝ := 7 / 1000

/-- Explicit BPT upper-bound expression in Equation (42)
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L344-L347`):
$$2(A_0 + A_1 \log T)\left|\frac{m \log^{m-1} T}{T^2} - \frac{\log^m T}{T^2}\right| +
(A_1 + A_2)\frac{\log^m T}{T^2}.$$ -/
@[expose] noncomputable def bptBoundRHS (m : ℕ) (T : ℝ) : ℝ :=
  2 * (bptA0 + bptA1 * Real.log T) *
      |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2| +
    (bptA1 + bptA2) * (Real.log T) ^ m / T ^ 2

/-- Definitional formula for `bptBoundRHS`. -/
theorem bptBoundRHS_def (m : ℕ) (T : ℝ) :
    bptBoundRHS m T =
      2 * (bptA0 + bptA1 * Real.log T) *
          |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2| +
        (bptA1 + bptA2) * (Real.log T) ^ m / T ^ 2 :=
  rfl

/-- General BPT integration-by-parts theorem (repaired Equation 42,
`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L344-L347`): for any $T \ge 1$
satisfying the
monotonicity threshold $m = 0 \vee m + 1 \le \log T$ and any constants $c \in \mathbb{R}$,
$A_1 \ge 0$, $A_2 \ge 0$ such that $|S_1(t) + c| \le A_0 + A_1 \log t$ and $|f(t)| \le A_2 / t$
for all $t \ge T$,
$$|E_{2,m}(T)| \le 2(A_0 + A_1 \log T)\left|\frac{m \log^{m-1} T}{T^2} -
\frac{\log^m T}{T^2}\right| + (A_1 + A_2)\frac{\log^m T}{T^2}.$$ -/
theorem abs_bptErrorE2_le_of_bounds (m : ℕ) {T c A₀ A₁ A₂ : ℝ} (hT1 : 1 ≤ T)
    (hthresh : m = 0 ∨ ((m + 1 : ℕ) : ℝ) ≤ Real.log T)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hS1 : ∀ t ≥ T, |Complex.selbergS1 t + c| ≤ A₀ + A₁ * Real.log t)
    (hf : ∀ t ≥ T, |rvmSmoothF t| ≤ A₂ / t) :
    |bptErrorE2 m T| ≤
      2 * (A₀ + A₁ * Real.log T) *
          |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2| +
        (A₁ + A₂) * (Real.log T) ^ m / T ^ 2 := by
  obtain ⟨hkern_div_int, hkern_div_le⟩ := integral_bptKernel_div_le m hT1 hthresh
  have hQ_int : IntegrableOn (fun t : ℝ ↦ bptKernel m t * zeroCountQ t) (Set.Ici T) :=
    (integrableOn_stieltjesKernel m hT1).congr_fun (fun _ _ ↦ rfl) measurableSet_Ici
  have hf_int : IntegrableOn (fun t : ℝ ↦ bptKernel m t * rvmSmoothF t) (Set.Ici T) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ bptKernel m t * rvmSmoothF t) (Set.Ici T) := by
      intro t (ht : T ≤ t)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht)
      exact ((hasDerivAt_bptKernel m ht_pos).continuousAt.mul
        (continuousOn_rvmSmoothF.continuousAt (Ioi_mem_nhds ht_pos))).continuousWithinAt
    refine (hkern_div_int.const_mul A₂).mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (bptKernel_nonneg_of_threshold hT1 ht hthresh)]
    calc bptKernel m t * |rvmSmoothF t|
        ≤ bptKernel m t * (A₂ / t) :=
          mul_le_mul_of_nonneg_left (hf t ht) (bptKernel_nonneg_of_threshold hT1 ht hthresh)
      _ = A₂ * (bptKernel m t / t) := by ring
  have hae_T : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ici T),
      zeroCountQ t = rvmArgS t + rvmSmoothF t :=
    ae_restrict_of_ae_restrict_of_subset
      ((Set.Ici_subset_Ici.mpr hT1).trans (Set.Ici_subset_Ioi.mpr zero_lt_one))
      zeroCountQ_ae_eq_rvmArgS_add_rvmSmoothF
  have hS_int : IntegrableOn (fun t : ℝ ↦ bptKernel m t * rvmArgS t) (Set.Ici T) := by
    refine (hQ_int.sub hf_int).congr_fun_ae ?_
    filter_upwards [hae_T] with t ht
    simp only [Pi.sub_apply]
    rw [ht]
    ring
  have hsplit : bptErrorE2 m T =
      (∫ t in Set.Ici T, bptKernel m t * rvmArgS t) +
        ∫ t in Set.Ici T, bptKernel m t * rvmSmoothF t := by
    rw [bptErrorE2, ← MeasureTheory.integral_add hS_int hf_int]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ici ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hae_T] with t ht ht_mem
    rw [ht ht_mem]
    ring
  have hf_bound : |∫ t in Set.Ici T, bptKernel m t * rvmSmoothF t| ≤
      A₂ * (Real.log T) ^ m / T ^ 2 := by
    have h1 : |∫ t in Set.Ici T, bptKernel m t * rvmSmoothF t| ≤
        ∫ t in Set.Ici T, A₂ * (bptKernel m t / t) := by
      refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
      refine MeasureTheory.integral_mono_ae hf_int.abs (hkern_div_int.const_mul A₂) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
      rw [abs_mul, abs_of_nonneg (bptKernel_nonneg_of_threshold hT1 ht hthresh)]
      calc bptKernel m t * |rvmSmoothF t|
          ≤ bptKernel m t * (A₂ / t) :=
            mul_le_mul_of_nonneg_left (hf t ht) (bptKernel_nonneg_of_threshold hT1 ht hthresh)
        _ = A₂ * (bptKernel m t / t) := by ring
    rw [MeasureTheory.integral_const_mul] at h1
    calc |∫ t in Set.Ici T, bptKernel m t * rvmSmoothF t|
        ≤ A₂ * ((Real.log T) ^ m / T ^ 2) := h1.trans (mul_le_mul_of_nonneg_left hkern_div_le hA₂)
      _ = A₂ * (Real.log T) ^ m / T ^ 2 := (mul_div_assoc _ _ _).symm
  have hS_bound : |∫ t in Set.Ici T, bptKernel m t * rvmArgS t| ≤
      2 * (A₀ + A₁ * Real.log T) * bptKernel m T + A₁ * (Real.log T) ^ m / T ^ 2 := by
    let H : ℝ → ℝ := fun t ↦ Complex.selbergS1 t + c
    have hU_bd : ∀ U : ℝ, T ≤ U →
        |∫ t in T..U, bptKernel m t * rvmArgS t| ≤
          bptKernel m U * (A₀ + A₁ * Real.log U) +
            2 * (A₀ + A₁ * Real.log T) * bptKernel m T +
            A₁ * ∫ t in Set.Ici T, bptKernel m t / t := by
      intro U hU
      have hsub_ioi : Set.Icc T U ⊆ Set.Ioi (0 : ℝ) :=
        Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ioi.mpr (lt_of_lt_of_le zero_lt_one hT1))
      have hsub_ici : Set.Icc T U ⊆ Set.Ici (0 : ℝ) :=
        Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (zero_le_one.trans hT1))
      have hsub_ne0 : Set.Icc T U ⊆ {(0 : ℝ)}ᶜ := fun t ht ↦
        Set.mem_compl_singleton_iff.mpr (hsub_ioi ht).ne'
      let F_pts : Finset ℝ := (zetaOrdFinsetLt (U + 1)).image zetaOrd
      have hprod_cont : ContinuousOn (fun t : ℝ ↦ bptKernel m t * H t) (Set.Icc T U) := by
        refine ContinuousOn.mul ?_ ?_
        · intro t ht
          have ht_pos : 0 < t := hsub_ioi ht
          exact (hasDerivAt_bptKernel m ht_pos).continuousAt.continuousWithinAt
        · exact (Complex.continuousOn_selbergS1.mono hsub_ici).add continuousOn_const
      have hi_S : IntervalIntegrable (fun t : ℝ ↦ bptKernel m t * rvmArgS t) volume T U :=
        intervalIntegrable_iff.mpr
          (hS_int.mono_set (by rw [uIoc_of_le hU]; exact fun x hx ↦ hx.1.le))
      have hi_dH : IntervalIntegrable (fun t : ℝ ↦ bptKernelDeriv m t * H t) volume T U := by
        refine ContinuousOn.intervalIntegrable_of_Icc hU ?_
        exact ((continuousOn_bptKernelDeriv m).mono hsub_ioi).mul
          ((Complex.continuousOn_selbergS1.mono hsub_ici).add continuousOn_const)
      have hibp := integral_eq_sub_of_hasDerivAt_off_finset_aux F_pts.card hU F_pts le_rfl
        hprod_cont
        (fun t ht htF ↦ by
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht.1.le)
          have havoid : ∀ k : ℕ, t ≠ zetaOrd k := by
            intro k hk_eq
            by_cases hkU : zetaOrd k < U + 1
            · exact htF (Finset.mem_image.mpr ⟨k, mem_zetaOrdFinsetLt.mpr hkU, hk_eq.symm⟩)
            · linarith [ht.2]
          exact (hasDerivAt_bptKernel m ht_pos).mul
            ((hasDerivAt_selbergS1_of_avoid ht_pos havoid).add_const c))
        (hi_dH.add hi_S)
      rw [intervalIntegral.integral_add hi_dH hi_S] at hibp
      have hiso : ∫ t in T..U, bptKernel m t * rvmArgS t =
          bptKernel m U * H U - bptKernel m T * H T -
            ∫ t in T..U, bptKernelDeriv m t * H t := by
        linarith
      have hint_dH : |∫ t in T..U, bptKernelDeriv m t * H t| ≤
          bptKernel m T * (A₀ + A₁ * Real.log T) + A₁ * ∫ t in Set.Ici T, bptKernel m t / t := by
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hU
          (f := fun t ↦ bptKernelDeriv m t * H t)
        have hpt : ∀ t ∈ Set.Icc T U, |bptKernelDeriv m t * H t| ≤
            (-bptKernelDeriv m t) * (A₀ + A₁ * Real.log t) := by
          intro t ht
          rw [abs_mul, abs_of_nonpos (bptKernelDeriv_nonpos_of_threshold hT1 ht.1 hthresh)]
          exact mul_le_mul_of_nonneg_left (hS1 t ht.1)
            (neg_nonneg.mpr (bptKernelDeriv_nonpos_of_threshold hT1 ht.1 hthresh))
        have hi_maj : IntervalIntegrable
            (fun t : ℝ ↦ (-bptKernelDeriv m t) * (A₀ + A₁ * Real.log t)) volume T U := by
          refine ContinuousOn.intervalIntegrable_of_Icc hU ?_
          exact (((continuousOn_bptKernelDeriv m).mono hsub_ioi).neg).mul
            (continuousOn_const.add (continuousOn_const.mul (Real.continuousOn_log.mono hsub_ne0)))
        have hmono := intervalIntegral.integral_mono_on hU hi_dH.abs hi_maj hpt
        have hprod_ftc : ∫ t in T..U,
            ((-bptKernelDeriv m t) * (A₀ + A₁ * Real.log t) - A₁ * (bptKernel m t / t)) =
            bptKernel m T * (A₀ + A₁ * Real.log T) -
              bptKernel m U * (A₀ + A₁ * Real.log U) := by
          have hd : ∀ t ∈ uIcc T U,
              HasDerivAt (fun x : ℝ ↦ -(bptKernel m x * (A₀ + A₁ * Real.log x)))
                ((-bptKernelDeriv m t) * (A₀ + A₁ * Real.log t) - A₁ * (bptKernel m t / t)) t := by
            intro t ht
            rw [uIcc_of_le hU] at ht
            have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT1.trans ht.1)
            have hd_log : HasDerivAt (fun x : ℝ ↦ A₀ + A₁ * Real.log x) (A₁ / t) t := by
              refine ((hasDerivAt_const t A₀).add
                ((Real.hasDerivAt_log ht_pos.ne').const_mul A₁)).congr_deriv ?_
              ring
            refine (((hasDerivAt_bptKernel m ht_pos).mul hd_log).neg).congr_deriv ?_
            ring
          have hi_sub : IntervalIntegrable
              (fun t : ℝ ↦ A₁ * (bptKernel m t / t)) volume T U :=
            (intervalIntegrable_iff.mpr
              (hkern_div_int.mono_set
                (by rw [uIoc_of_le hU]; exact fun x hx ↦ hx.1.le))).const_mul A₁
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi_maj.sub hi_sub)
          linarith
        have hi_sub : IntervalIntegrable
            (fun t : ℝ ↦ A₁ * (bptKernel m t / t)) volume T U :=
          (intervalIntegrable_iff.mpr
            (hkern_div_int.mono_set
              (by rw [uIoc_of_le hU]; exact fun x hx ↦ hx.1.le))).const_mul A₁
        rw [intervalIntegral.integral_sub hi_maj hi_sub, intervalIntegral.integral_const_mul]
          at hprod_ftc
        have htail_le : ∫ t in T..U, bptKernel m t / t ≤ ∫ t in Set.Ici T, bptKernel m t / t := by
          rw [intervalIntegral.integral_of_le hU]
          exact MeasureTheory.setIntegral_mono_set hkern_div_int
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : T ≤ t)
              exact div_nonneg (bptKernel_nonneg_of_threshold hT1 ht hthresh)
                (lt_of_lt_of_le zero_lt_one (hT1.trans ht)).le)
            (Eventually.of_forall fun x (hx : x ∈ Set.Ioc T U) ↦ hx.1.le)
        have hU_nn : 0 ≤ bptKernel m U * (A₀ + A₁ * Real.log U) :=
          mul_nonneg (bptKernel_nonneg_of_threshold hT1 hU hthresh)
            ((abs_nonneg _).trans (hS1 U hU))
        have hA1_mul : A₁ * ∫ t in T..U, bptKernel m t / t ≤
            A₁ * ∫ t in Set.Ici T, bptKernel m t / t :=
          mul_le_mul_of_nonneg_left htail_le hA₁
        linarith
      have hU_term : |bptKernel m U * H U| ≤ bptKernel m U * (A₀ + A₁ * Real.log U) := by
        rw [abs_mul, abs_of_nonneg (bptKernel_nonneg_of_threshold hT1 hU hthresh)]
        exact mul_le_mul_of_nonneg_left (hS1 U hU) (bptKernel_nonneg_of_threshold hT1 hU hthresh)
      have hT_term : |bptKernel m T * H T| ≤ (A₀ + A₁ * Real.log T) * bptKernel m T := by
        rw [abs_mul, abs_of_nonneg (bptKernel_nonneg_of_threshold hT1 le_rfl hthresh), mul_comm]
        exact mul_le_mul_of_nonneg_right (hS1 T le_rfl)
          (bptKernel_nonneg_of_threshold hT1 le_rfl hthresh)
      rw [hiso]
      have htri1 := abs_sub (bptKernel m U * H U - bptKernel m T * H T)
        (∫ t in T..U, bptKernelDeriv m t * H t)
      have htri2 := abs_sub (bptKernel m U * H U) (bptKernel m T * H T)
      linarith
    have hS_ioi : IntegrableOn (fun t : ℝ ↦ bptKernel m t * rvmArgS t) (Set.Ioi T) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mp hS_int
    have hlim_lhs : Tendsto (fun U : ℝ ↦ |∫ t in T..U, bptKernel m t * rvmArgS t|)
        atTop (𝓝 |∫ t in Set.Ici T, bptKernel m t * rvmArgS t|) := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
      exact (intervalIntegral_tendsto_integral_Ioi T hS_ioi tendsto_id).abs
    have hU_zero : Tendsto (fun U : ℝ ↦ bptKernel m U * (A₀ + A₁ * Real.log U))
        atTop (𝓝 0) := by
      obtain ⟨C_log, hC_log_pos, hC_log⟩ :=
        log_pow_le_const_mul_rpow (m + 1) (ε := 1) zero_lt_one
      let K_c : ℝ := (|A₀| + A₁ + 1) * C_log
      have hmaj : Tendsto (fun U : ℝ ↦ K_c / U) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [eventually_ge_atTop T] with U hU
        exact mul_nonneg (bptKernel_nonneg_of_threshold hT1 hU hthresh)
          ((abs_nonneg _).trans (hS1 U hU))
      · filter_upwards [eventually_ge_atTop (max T (Real.exp 1))] with U hU
        have hUT : T ≤ U := (le_max_left _ _).trans hU
        have hUe : Real.exp 1 ≤ U := (le_max_right _ _).trans hU
        have hU1 : 1 ≤ U := le_trans (by linarith [Real.exp_one_gt_d9]) hUe
        have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU1
        have hlogU1 : 1 ≤ Real.log U := by
          simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hUe
        have hkern_le : bptKernel m U ≤ (Real.log U) ^ m / U ^ 2 := by
          dsimp [bptKernel]
          have hsub_nn : 0 ≤ (m : ℝ) * (Real.log U) ^ (m - 1) :=
            mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
              (pow_nonneg (zero_le_one.trans hlogU1) (m - 1))
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg U)
        have hlin_le : A₀ + A₁ * Real.log U ≤ (|A₀| + A₁ + 1) * Real.log U := by
          nlinarith [le_abs_self A₀, abs_nonneg A₀]
        have hpow_le : (Real.log U) ^ (m + 1) ≤ C_log * U := by
          simpa using hC_log hU1
        calc bptKernel m U * (A₀ + A₁ * Real.log U)
            ≤ ((Real.log U) ^ m / U ^ 2) * ((|A₀| + A₁ + 1) * Real.log U) :=
              mul_le_mul hkern_le hlin_le ((abs_nonneg _).trans (hS1 U hUT))
                (div_nonneg (pow_nonneg (zero_le_one.trans hlogU1) m) (sq_nonneg U))
          _ = (|A₀| + A₁ + 1) * (Real.log U) ^ (m + 1) / U ^ 2 := by rw [pow_succ]; ring
          _ ≤ (|A₀| + A₁ + 1) * (C_log * U) / U ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (sq_nonneg U)
          _ = K_c / U := by dsimp [K_c]; field_simp [hU_pos.ne']
    have hlim_rhs : Tendsto
        (fun U : ℝ ↦ bptKernel m U * (A₀ + A₁ * Real.log U) +
          2 * (A₀ + A₁ * Real.log T) * bptKernel m T +
          A₁ * ∫ t in Set.Ici T, bptKernel m t / t)
        atTop
        (𝓝 (2 * (A₀ + A₁ * Real.log T) * bptKernel m T +
          A₁ * ∫ t in Set.Ici T, bptKernel m t / t)) := by
      simpa using (hU_zero.add_const (2 * (A₀ + A₁ * Real.log T) * bptKernel m T)).add_const _
    have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (by filter_upwards [eventually_ge_atTop T] with U hU; exact hU_bd U hU)
    calc |∫ t in Set.Ici T, bptKernel m t * rvmArgS t|
        ≤ 2 * (A₀ + A₁ * Real.log T) * bptKernel m T +
            A₁ * ∫ t in Set.Ici T, bptKernel m t / t := hle_lim
      _ ≤ 2 * (A₀ + A₁ * Real.log T) * bptKernel m T +
            A₁ * ((Real.log T) ^ m / T ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hkern_div_le hA₁)
      _ = 2 * (A₀ + A₁ * Real.log T) * bptKernel m T + A₁ * (Real.log T) ^ m / T ^ 2 := by ring
  have hkT_eq : bptKernel m T =
      |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2| := by
    have hnn := bptKernel_nonneg_of_threshold hT1 le_rfl hthresh
    have hneg_eq : (m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2 =
        -bptKernel m T := by
      dsimp [bptKernel]
      ring
    rw [hneg_eq, abs_neg, abs_of_nonneg hnn]
  rw [hsplit]
  have htri := abs_add_le (∫ t in Set.Ici T, bptKernel m t * rvmArgS t)
    (∫ t in Set.Ici T, bptKernel m t * rvmSmoothF t)
  have hsum_div : A₁ * (Real.log T) ^ m / T ^ 2 + A₂ * (Real.log T) ^ m / T ^ 2 =
      (A₁ + A₂) * (Real.log T) ^ m / T ^ 2 := by
    ring
  rw [← hkT_eq]
  linarith

/-- Equation (43) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L349-L351`): under
`RiemannHypothesis`, for every $m \in \mathbb{N}$,
$$E_{2,m}(T) = O\left(\frac{\log^{m+1}(T)}{T^2}\right)$$
as $T \to \infty$. -/
theorem bptErrorE2_isBigO_of_rh (hRH : RiemannHypothesis) (m : ℕ) :
    bptErrorE2 m =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T ^ 2 := by
  obtain ⟨C_S1, hC_S1_pos, hS1_ev⟩ := (selbergS1_isBigO_log_of_rh hRH).exists_pos
  rw [Asymptotics.isBigOWith_iff] at hS1_ev
  obtain ⟨T_S1, hT_S1⟩ := eventually_atTop.mp hS1_ev
  obtain ⟨T_f, hT_f⟩ := eventually_atTop.mp eventually_abs_rvmSmoothF_le_bptA2
  let T_min : ℝ := max (max T_S1 T_f) (Real.exp ((m + 1 : ℕ) : ℝ))
  refine IsBigO.of_bound (2 * C_S1 * ((m + 1 : ℕ) : ℝ) + C_S1 + 1) ?_
  filter_upwards [eventually_ge_atTop T_min] with T hT
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((m + 1 : ℕ) : ℝ) :=
    Real.one_le_exp (by positivity)
  have hT_exp : Real.exp ((m + 1 : ℕ) : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 ≤ T := hexp_ge1.trans hT_exp
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hlog_ge : ((m + 1 : ℕ) : ℝ) ≤ Real.log T := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos ((m + 1 : ℕ) : ℝ)) hT_exp
  have hlogT1 : 1 ≤ Real.log T := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact h1.trans hlog_ge
  have hS1_bd : ∀ t ≥ T, |Complex.selbergS1 t + 0| ≤ 0 + C_S1 * Real.log t := by
    intro t ht
    have ht_S1 : T_S1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans (hT.trans ht)
    have h := hT_S1 t ht_S1
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (hT1.trans ht)
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog_nn] using h
  have hf_bd : ∀ t ≥ T, |rvmSmoothF t| ≤ (7 / 1000 : ℝ) / t := by
    intro t ht
    exact hT_f t (((le_max_right _ _).trans (le_max_left _ _)).trans (hT.trans ht))
  have hbpt := abs_bptErrorE2_le_of_bounds m hT1 (Or.inr hlog_ge) hC_S1_pos.le (by norm_num)
    hS1_bd hf_bd
  have hk_le : |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2| ≤
      ((m + 1 : ℕ) : ℝ) * (Real.log T) ^ m / T ^ 2 := by
    have hpow_le : (Real.log T) ^ (m - 1) ≤ (Real.log T) ^ m :=
      pow_le_pow_right₀ hlogT1 (Nat.sub_le m 1)
    have htri := abs_sub ((m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2) ((Real.log T) ^ m / T ^ 2)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg m)
      (pow_nonneg (zero_le_one.trans hlogT1) _)) (sq_nonneg T)),
      abs_of_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans hlogT1) m) (sq_nonneg T))] at htri
    have hstep : (m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 + (Real.log T) ^ m / T ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * (Real.log T) ^ m / T ^ 2 := by
      have hm_mul : (m : ℝ) * (Real.log T) ^ (m - 1) ≤ (m : ℝ) * (Real.log T) ^ m :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg m)
      calc (m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 + (Real.log T) ^ m / T ^ 2
          ≤ (m : ℝ) * (Real.log T) ^ m / T ^ 2 + (Real.log T) ^ m / T ^ 2 :=
            add_le_add (div_le_div_of_nonneg_right hm_mul (sq_nonneg T)) le_rfl
        _ = ((m + 1 : ℕ) : ℝ) * (Real.log T) ^ m / T ^ 2 := by push_cast; ring
    exact htri.trans hstep
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans hlogT1) (m + 1)) (sq_nonneg T))]
  have h1 : 2 * (0 + C_S1 * Real.log T) *
      |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2| ≤
      2 * C_S1 * ((m + 1 : ℕ) : ℝ) * ((Real.log T) ^ (m + 1) / T ^ 2) := by
    calc 2 * (0 + C_S1 * Real.log T) *
            |(m : ℝ) * (Real.log T) ^ (m - 1) / T ^ 2 - (Real.log T) ^ m / T ^ 2|
        ≤ 2 * (C_S1 * Real.log T) * (((m + 1 : ℕ) : ℝ) * (Real.log T) ^ m / T ^ 2) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = 2 * C_S1 * ((m + 1 : ℕ) : ℝ) * ((Real.log T) ^ (m + 1) / T ^ 2) := by
          rw [pow_succ]
          ring
  have h2 : (C_S1 + 7 / 1000) * (Real.log T) ^ m / T ^ 2 ≤
      (C_S1 + 1) * ((Real.log T) ^ (m + 1) / T ^ 2) := by
    have hcoeff : C_S1 + 7 / 1000 ≤ C_S1 + 1 := by linarith
    have hpow : (Real.log T) ^ m ≤ (Real.log T) ^ (m + 1) :=
      pow_le_pow_right₀ hlogT1 (Nat.le_succ m)
    calc (C_S1 + 7 / 1000) * (Real.log T) ^ m / T ^ 2
        ≤ (C_S1 + 1) * (Real.log T) ^ (m + 1) / T ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul hcoeff hpow (pow_nonneg (zero_le_one.trans hlogT1) m) (by positivity))
            (sq_nonneg T)
      _ = (C_S1 + 1) * ((Real.log T) ^ (m + 1) / T ^ 2) := mul_div_assoc _ _ _
  linarith

/-- Equation (43) (`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L349-L351`):
for every $m \in \mathbb{N}$, $E_{2,m}(T) = O(\log^{m+1}(T) / T^2)$ as $T \to \infty$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`bptErrorE2_isBigO_of_rh`). -/
theorem bptErrorE2_isBigO (m : ℕ) :
    bptErrorE2 m =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (m + 1) / T ^ 2 :=
  bptErrorE2_isBigO_of_rh PaperLib.RiemannZeta.riemannHypothesis m

/-- Under `RiemannHypothesis`, the accelerated BPT estimator `bptAcceleratedApprox n T` converges
to `secondaryStieltjesCoeff n` at rate $O(\log^{n+1}(T) / T^2)$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L349-L381`). -/
theorem bptAcceleratedApprox_sub_isBigO_of_rh (hRH : RiemannHypothesis) (n : ℕ) :
    (fun T : ℝ ↦ bptAcceleratedApprox n T - secondaryStieltjesCoeff n)
      =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (n + 1) / T ^ 2 := by
  refine ((bptErrorE2_isBigO_of_rh hRH n).norm_left.congr' ?_ EventuallyEq.rfl).of_norm_left
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  simp only [Real.norm_eq_abs, abs_bptAcceleratedApprox_sub_eq n hT]

/-- The accelerated BPT estimator `bptAcceleratedApprox n T` converges to
`secondaryStieltjesCoeff n` at rate $O(\log^{n+1}(T) / T^2)$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L349-L381`; discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.riemannHypothesis`; see
`bptAcceleratedApprox_sub_isBigO_of_rh`). -/
theorem bptAcceleratedApprox_sub_isBigO (n : ℕ) :
    (fun T : ℝ ↦ bptAcceleratedApprox n T - secondaryStieltjesCoeff n)
      =O[atTop] fun T : ℝ ↦ (Real.log T) ^ (n + 1) / T ^ 2 :=
  bptAcceleratedApprox_sub_isBigO_of_rh PaperLib.RiemannZeta.riemannHypothesis n

/-! ### 3. Certified Numerical Enclosures at the $2 \times 10^6$-Zero Test Height $T_0$ -/

/-- Test height $T_0 = 1131944.47182486226849153321$ corresponding to $N(T_0) = 2 \times 10^6$ in
Equation (30) and Section 4
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L240-L242,L367`). -/
noncomputable def bptTestHeightT0 : ℝ :=
  113194447182486226849153321 / 100000000000000000000

/-- Tight certified enclosure $13.9394 < \log T_0 < 13.9395$ for `bptTestHeightT0`. -/
theorem log_bptTestHeightT0_bounds :
    (139394 / 10000 : ℝ) < Real.log bptTestHeightT0 ∧
      Real.log bptTestHeightT0 < (139395 / 10000 : ℝ) := by
  have hT0_pos : 0 < bptTestHeightT0 := by dsimp [bptTestHeightT0]; norm_num
  have he14_lo : (27182818283 / 10000000000 : ℝ) ^ 14 < Real.exp 14 := by
    have h1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have hpow := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 14 ≠ 0)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  have he14_hi : Real.exp 14 < (27182818286 / 10000000000 : ℝ) ^ 14 := by
    have h1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    have hpow := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 14 ≠ 0)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  constructor
  · rw [Real.lt_log_iff_exp_lt hT0_pos]
    let y : ℝ := 606 / 10000
    have hy_sum := Real.sum_le_exp_of_nonneg (x := y) (by dsimp [y]; norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, Nat.cast_one, div_one, pow_one] at hy_sum
    have hexp_eq : Real.exp (139394 / 10000 : ℝ) * Real.exp y = Real.exp 14 := by
      rw [← Real.exp_add]
      congr 1
      dsimp [y]
      norm_num
    have hprod_lt : Real.exp (139394 / 10000 : ℝ) * Real.exp y < bptTestHeightT0 * Real.exp y := by
      rw [hexp_eq]
      have hnum : (27182818286 / 10000000000 : ℝ) ^ 14 <
          bptTestHeightT0 * (1 + y + y ^ 2 / (2 : ℕ) + y ^ 3 / (6 : ℕ)) := by
        dsimp [bptTestHeightT0, y]
        norm_num
      have hle : bptTestHeightT0 * (1 + y + y ^ 2 / (2 : ℕ) + y ^ 3 / (6 : ℕ)) ≤
          bptTestHeightT0 * Real.exp y := by
        refine mul_le_mul_of_nonneg_left ?_ hT0_pos.le
        norm_num at hy_sum ⊢
        linarith
      exact he14_hi.trans (lt_of_lt_of_le hnum hle)
    exact lt_of_mul_lt_mul_right hprod_lt (Real.exp_pos y).le
  · rw [Real.log_lt_iff_lt_exp hT0_pos]
    let x : ℝ := 605 / 10000
    have hx_bd := Real.exp_bound' (x := x) (by dsimp [x]; norm_num) (by dsimp [x]; norm_num)
      (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, Nat.cast_one, div_one, pow_one] at hx_bd
    have hexp_eq : Real.exp (139395 / 10000 : ℝ) * Real.exp x = Real.exp 14 := by
      rw [← Real.exp_add]
      congr 1
      dsimp [x]
      norm_num
    have hprod_lt : bptTestHeightT0 * Real.exp x < Real.exp (139395 / 10000 : ℝ) * Real.exp x := by
      rw [hexp_eq]
      have hle : bptTestHeightT0 * Real.exp x ≤
          bptTestHeightT0 *
            ((1 + x + x ^ 2 / (2 : ℕ) + x ^ 3 / (6 : ℕ)) +
              x ^ 4 * ((4 : ℕ) + 1) / ((24 : ℕ) * (4 : ℕ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hT0_pos.le
        norm_num at hx_bd ⊢
        linarith
      have hnum : bptTestHeightT0 *
          ((1 + x + x ^ 2 / (2 : ℕ) + x ^ 3 / (6 : ℕ)) +
            x ^ 4 * ((4 : ℕ) + 1) / ((24 : ℕ) * (4 : ℕ))) <
          (27182818283 / 10000000000 : ℝ) ^ 14 := by
        dsimp [bptTestHeightT0, x]
        norm_num
      exact (lt_of_le_of_lt hle hnum).trans he14_lo
    exact lt_of_mul_lt_mul_right hprod_lt (Real.exp_pos x).le

/-- Certified $m = 0$ BPT error enclosure at $T_0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L372`):
$4.5616 \times 10^{-12} < \text{bptBoundRHS } 0\, T_0 < 4.5617 \times 10^{-12}$. -/
theorem bptBoundRHS_zero_testHeight_bounds :
    (45616 / 10000000000000000 : ℝ) < bptBoundRHS 0 bptTestHeightT0 ∧
      bptBoundRHS 0 bptTestHeightT0 < (45617 / 10000000000000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_bptTestHeightT0_bounds
  have hT0_pos : 0 < bptTestHeightT0 := by dsimp [bptTestHeightT0]; norm_num
  set L : ℝ := Real.log bptTestHeightT0
  have hsimp : bptBoundRHS 0 bptTestHeightT0 =
      (2 * (bptA0 + bptA1 * L) + (bptA1 + bptA2)) / bptTestHeightT0 ^ 2 := by
    simp only [bptBoundRHS_def, Nat.cast_zero, zero_mul, zero_div, pow_zero, zero_sub, abs_neg,
      abs_of_pos (div_pos one_pos (sq_pos_of_pos hT0_pos)), L]
    ring
  rw [hsimp, lt_div_iff₀ (sq_pos_of_pos hT0_pos), div_lt_iff₀ (sq_pos_of_pos hT0_pos)]
  have hsq : bptTestHeightT0 ^ 2 =
      (113194447182486226849153321 / 100000000000000000000 : ℝ) ^ 2 := rfl
  rw [hsq]
  dsimp only [bptA0, bptA1, bptA2]
  norm_num
  exact ⟨by linarith, by linarith⟩

/-- Certified $m = 1$ BPT error enclosure at $T_0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L376`):
$5.9076 \times 10^{-11} < \text{bptBoundRHS } 1\, T_0 < 5.9078 \times 10^{-11}$. -/
theorem bptBoundRHS_one_testHeight_bounds :
    (59076 / 1000000000000000 : ℝ) < bptBoundRHS 1 bptTestHeightT0 ∧
      bptBoundRHS 1 bptTestHeightT0 < (59078 / 1000000000000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_bptTestHeightT0_bounds
  have hT0_pos : 0 < bptTestHeightT0 := by dsimp [bptTestHeightT0]; norm_num
  set L : ℝ := Real.log bptTestHeightT0
  have habs : |(1 : ℝ) * L ^ 0 / bptTestHeightT0 ^ 2 - L ^ 1 / bptTestHeightT0 ^ 2| =
      (L - 1) / bptTestHeightT0 ^ 2 := by
    simp only [pow_zero, mul_one, pow_one]
    have hneg : 1 / bptTestHeightT0 ^ 2 - L / bptTestHeightT0 ^ 2 =
        -((L - 1) / bptTestHeightT0 ^ 2) := by ring
    rw [hneg, abs_neg, abs_of_pos (div_pos (by linarith) (sq_pos_of_pos hT0_pos))]
  have hsimp : bptBoundRHS 1 bptTestHeightT0 =
      (2 * (bptA0 + bptA1 * L) * (L - 1) + (bptA1 + bptA2) * L) / bptTestHeightT0 ^ 2 := by
    simp only [bptBoundRHS_def, Nat.sub_self, Nat.cast_one]
    change 2 * (bptA0 + bptA1 * L) *
        |(1 : ℝ) * L ^ 0 / bptTestHeightT0 ^ 2 - L ^ 1 / bptTestHeightT0 ^ 2| +
      (bptA1 + bptA2) * L ^ 1 / bptTestHeightT0 ^ 2 = _
    rw [habs, pow_one]
    ring
  rw [hsimp, lt_div_iff₀ (sq_pos_of_pos hT0_pos), div_lt_iff₀ (sq_pos_of_pos hT0_pos)]
  have hsq : bptTestHeightT0 ^ 2 =
      (113194447182486226849153321 / 100000000000000000000 : ℝ) ^ 2 := rfl
  rw [hsq]
  dsimp only [bptA0, bptA1, bptA2]
  norm_num
  exact ⟨by nlinarith, by nlinarith⟩

/-- Certified $m = 2$ BPT error enclosure at $T_0$
(`secondary_zeta_stieljes_paper_22mar26_final_update2.tex:L381`):
$7.6062 \times 10^{-10} < \text{bptBoundRHS } 2\, T_0 < 7.6064 \times 10^{-10}$. -/
theorem bptBoundRHS_two_testHeight_bounds :
    (76062 / 100000000000000 : ℝ) < bptBoundRHS 2 bptTestHeightT0 ∧
      bptBoundRHS 2 bptTestHeightT0 < (76064 / 100000000000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := log_bptTestHeightT0_bounds
  have hT0_pos : 0 < bptTestHeightT0 := by dsimp [bptTestHeightT0]; norm_num
  set L : ℝ := Real.log bptTestHeightT0
  have habs : |(2 : ℝ) * L ^ 1 / bptTestHeightT0 ^ 2 - L ^ 2 / bptTestHeightT0 ^ 2| =
      (L ^ 2 - 2 * L) / bptTestHeightT0 ^ 2 := by
    rw [pow_one]
    have hneg : 2 * L / bptTestHeightT0 ^ 2 - L ^ 2 / bptTestHeightT0 ^ 2 =
        -((L ^ 2 - 2 * L) / bptTestHeightT0 ^ 2) := by ring
    have hpos_num : 0 < L ^ 2 - 2 * L := by nlinarith
    rw [hneg, abs_neg, abs_of_pos (div_pos hpos_num (sq_pos_of_pos hT0_pos))]
  have hsimp : bptBoundRHS 2 bptTestHeightT0 =
      (2 * (bptA0 + bptA1 * L) * (L ^ 2 - 2 * L) + (bptA1 + bptA2) * L ^ 2) /
        bptTestHeightT0 ^ 2 := by
    simp only [bptBoundRHS_def, Nat.cast_ofNat]
    change 2 * (bptA0 + bptA1 * L) * |(2 : ℝ) * L ^ 1 / bptTestHeightT0 ^ 2 -
      L ^ 2 / bptTestHeightT0 ^ 2| + (bptA1 + bptA2) * L ^ 2 / bptTestHeightT0 ^ 2 = _
    rw [habs]
    ring
  have hquad_lo : (139394 / 10000 : ℝ) ^ 2 - 2 * (139394 / 10000 : ℝ) < L ^ 2 - 2 * L := by
    nlinarith
  have hquad_hi : L ^ 2 - 2 * L < (139395 / 10000 : ℝ) ^ 2 - 2 * (139395 / 10000 : ℝ) := by
    nlinarith
  have hsq_lo : (139394 / 10000 : ℝ) ^ 2 < L ^ 2 := by nlinarith
  have hsq_hi : L ^ 2 < (139395 / 10000 : ℝ) ^ 2 := by nlinarith
  have hprod_lo :
      2 * (bptA0 + bptA1 * (139394 / 10000 : ℝ)) *
        ((139394 / 10000 : ℝ) ^ 2 - 2 * (139394 / 10000 : ℝ)) <
      2 * (bptA0 + bptA1 * L) * (L ^ 2 - 2 * L) := by
    dsimp only [bptA0, bptA1]
    nlinarith
  have hprod_hi :
      2 * (bptA0 + bptA1 * L) * (L ^ 2 - 2 * L) <
      2 * (bptA0 + bptA1 * (139395 / 10000 : ℝ)) *
        ((139395 / 10000 : ℝ) ^ 2 - 2 * (139395 / 10000 : ℝ)) := by
    dsimp only [bptA0, bptA1]
    nlinarith
  rw [hsimp, lt_div_iff₀ (sq_pos_of_pos hT0_pos), div_lt_iff₀ (sq_pos_of_pos hT0_pos)]
  have hsq : bptTestHeightT0 ^ 2 =
      (113194447182486226849153321 / 100000000000000000000 : ℝ) ^ 2 := rfl
  rw [hsq]
  dsimp only [bptA0, bptA1, bptA2] at hprod_lo hprod_hi ⊢
  norm_num at hquad_lo hquad_hi hsq_lo hsq_hi hprod_lo hprod_hi ⊢
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2603_21555
