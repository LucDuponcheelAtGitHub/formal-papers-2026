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

/-!
# Rescaled Polynomials, Limit Roots, and Logarithmic Potential for Problem I

Complete formalization of the nonzero-pole localization and exponential-decay estimates for the
Nørlund–Rice contour representation of Problem I (keep all newly observed coupons) in Doumas and
Spektor (*Two Multi--Draw Coupon Collector models with different retention rules*,
`arXiv:2607.01463`, Section 2, Lemma `\ref{lem:nonzero}`, Eqs. (`\ref{16}`)–(`\ref{31}`), and
Section 5, Theorem `\ref{thm:varI}`):

1. **Rescaled polynomial $\mathcal{P}_N(s) = Q_N(Ns)$ and limit polynomial
   $\mathcal{P}(s) = 1 - (1 - s)^d$**: definitions, algebraic identities, root localization
   $a_j = 1 - e^{2\pi i j / d}$ ($j = 1, \dots, d - 1$), separation from $[0, 1]$, and uniform
   $O(N^{-1})$ convergence $\mathcal{P}_N(s) \to \mathcal{P}(s)$ on compact disks.
2. **Rouché localization and derivative lower bound**: application of
   `TauCeti.rouche_exists_eq_zero_iff` together with `card_keepAllNonzeroZeros` to locate all
   $d - 1$ nonzero zeros $\omega_{j,N} = N s_{j,N}$ of $Q_N(s)$ inside $O(N^{-1})$ disks around
   $N a_j$, and proof of the derivative lower bound $\|Q_N'(\omega_{j,N})\| \ge 1 / N$.
3. **Logarithmic potential $\mathcal{I}(s) = 1 + \int_0^1 \log |s - t|\,dt$ and kernel decay**:
   strict positivity $\mathcal{I}(a_j) > 0$ from $|a_j - t| > t$ on $(0, 1)$, Lipschitz continuity
   near $a_j$, Riemann-sum and factorial bounds yielding
   $\|K_N(\omega_{j,N})\| \le C e^{-A_0 N}$, and upper bounds on $\|K_N'(\omega_{j,N})\|$ and
   $\|Q_N''(\omega_{j,N})\|$.
4. **Exponential decay of nonzero-pole residue sums**: proof of
   `sum_residue_keepAllIntegrand_nonzero_isBigO_exp` (`\label{lem:nonzero}`, Eq. (`\ref{16}`)) and
   its double-pole counterpart `sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`
   needed for `thm:varI`.

## Main declarations

- **Scaled polynomials and logarithmic potential**:
  `Papers.«arxiv-2607.01463».scaledKeepAllQ`,
  `Papers.«arxiv-2607.01463».limitKeepAllQ`,
  `Papers.«arxiv-2607.01463».limitKeepAllRoot`,
  `Papers.«arxiv-2607.01463».logPotential`,
  `Papers.«arxiv-2607.01463».logPotential_limitKeepAllRoot_pos`.
- **Double-pole residue identity and nonzero-pole exponential decay**:
  `Papers.«arxiv-2607.01463».residue_mul_keepAllPhi_sq_of_eq_zero`,
  `Papers.«arxiv-2607.01463».sum_residue_keepAllIntegrand_nonzero_isBigO_exp`,
  `Papers.«arxiv-2607.01463».sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 2 (`\label{lem:nonzero}`, `\label{16}`–`\label{31}`, lines 417–671):
    `scaledKeepAllQ`, `limitKeepAllQ`, `limitKeepAllRoot`, `logPotential`,
    `logPotential_limitKeepAllRoot_pos`, `sum_residue_keepAllIntegrand_nonzero_isBigO_exp`.
  - Section 5 (`\label{thm:varI}`, lines 1811–1815):
    `residue_mul_keepAllPhi_sq_of_eq_zero`,
    `sum_residue_riceKernel_mul_keepAllPhi_sq_nonzero_isBigO_exp`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Metric Real Set Topology
open scoped Nat Polynomial

namespace Papers.arxiv_2607_01463

/-! ### 1. Rescaled Polynomial $\mathcal{P}_N(s) = Q_N(Ns)$ and Limit Roots $a_j$ -/

/-- The rescaled Nørlund–Rice polynomial $\mathcal{P}_N(s) := Q_N(N s)$ of `(\ref{17b})`. -/
@[expose] def scaledKeepAllQ (N d : ℕ) (s : ℂ) : ℂ :=
  keepAllQ N d ((N : ℂ) * s)

/-- Definitional unfolding of `scaledKeepAllQ`. -/
theorem scaledKeepAllQ_def (N d : ℕ) (s : ℂ) :
    scaledKeepAllQ N d s = keepAllQ N d ((N : ℂ) * s) :=
  rfl

/-- The limiting polynomial $\mathcal{P}(s) := 1 - (1 - s)^d$ as $N \to \infty$. -/
@[expose] def limitKeepAllQ (d : ℕ) (s : ℂ) : ℂ :=
  1 - (1 - s) ^ d

/-- Definitional unfolding of `limitKeepAllQ`. -/
theorem limitKeepAllQ_def (d : ℕ) (s : ℂ) :
    limitKeepAllQ d s = 1 - (1 - s) ^ d :=
  rfl

/-- The $j$-th nonzero root $a_j := 1 - e^{2\pi i j / d}$ of $\mathcal{P}(s) = 1 - (1 - s)^d$
(`1 ≤ j < d`) of `(\ref{15c})`. -/
@[expose] def limitKeepAllRoot (d j : ℕ) : ℂ :=
  1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (d : ℂ))

/-- Definitional unfolding of `limitKeepAllRoot`. -/
theorem limitKeepAllRoot_def (d j : ℕ) :
    limitKeepAllRoot d j =
      1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (d : ℂ)) :=
  rfl

private def rootOfUnity (d j : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (d : ℂ))

private lemma norm_rootOfUnity (d j : ℕ) : ‖rootOfUnity d j‖ = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (d : ℂ) =
      ((2 * Real.pi * (j : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [rootOfUnity, harg, Complex.norm_exp_ofReal_mul_I]

/-- Every limit root $a_j = 1 - e^{2\pi i j / d}$ satisfies $\|a_j\| \le 2$. -/
theorem norm_limitKeepAllRoot_le_two (d j : ℕ) : ‖limitKeepAllRoot d j‖ ≤ 2 := by
  rw [limitKeepAllRoot_def, ← rootOfUnity]
  calc ‖1 - rootOfUnity d j‖ ≤ ‖(1 : ℂ)‖ + ‖rootOfUnity d j‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, norm_rootOfUnity]; norm_num

/-- Every limit root $a_j = 1 - e^{2\pi i j / d}$ satisfies $\|1 - a_j\| = 1$. -/
theorem norm_one_sub_limitKeepAllRoot (d j : ℕ) : ‖1 - limitKeepAllRoot d j‖ = 1 := by
  rw [limitKeepAllRoot_def, sub_sub_cancel, ← rootOfUnity]
  exact norm_rootOfUnity d j

private lemma rootOfUnity_pow_eq_one {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (rootOfUnity d j) ^ d = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rootOfUnity, ← Complex.exp_nat_mul]
  have hmul : (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (d : ℂ)) =
      (j : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hd0]
  rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma rootOfUnity_ne_one {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) :
    rootOfUnity d j ≠ 1 := by
  intro heq
  rw [rootOfUnity, Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul := congrArg (· * (d : ℂ)) hn
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (d : ℂ)) * (d : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * (j : ℂ) := by
    field_simp [hd0]
  have h2 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (d : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (d : ℂ)) := by ring
  rw [h1, h2] at hmul
  have hcast := congrArg Complex.re (mul_left_cancel₀ hpi hmul)
  simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.natCast_im, mul_zero, sub_zero] at hcast
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hj_lt : (j : ℝ) < (d : ℝ) := by exact_mod_cast hjd
  have hn_pos : (0 : ℤ) < n := by
    have : (0 : ℝ) < (n : ℝ) * (d : ℝ) := by linarith
    exact Int.cast_pos.mp (pos_of_mul_pos_left this hd_pos.le)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  nlinarith

private lemma rootOfUnity_re_lt_one {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) :
    (rootOfUnity d j).re < 1 := by
  have hnorm := norm_rootOfUnity d j
  have hre_le : (rootOfUnity d j).re ≤ 1 := hnorm ▸ Complex.re_le_norm _
  refine lt_of_le_of_ne hre_le fun hre1 ↦ rootOfUnity_ne_one hj1 hjd ?_
  have hsq : Complex.normSq (rootOfUnity d j) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [Complex.normSq_apply, hre1] at hsq
  have him0 : (rootOfUnity d j).im = 0 := by nlinarith
  exact Complex.ext (by simp [hre1]) (by simp [him0])

/-- Each `limitKeepAllRoot d j` is a root of the limiting polynomial `limitKeepAllQ d`. -/
theorem limitKeepAllRoot_eq_zero {d j : ℕ} (hd : 1 ≤ d) :
    limitKeepAllQ d (limitKeepAllRoot d j) = 0 := by
  rw [limitKeepAllQ_def, limitKeepAllRoot_def, sub_sub_cancel, ← rootOfUnity,
    rootOfUnity_pow_eq_one hd, sub_self]

private lemma limitKeepAllRoot_injective {d : ℕ} (hd : 2 ≤ d) :
    Set.InjOn (limitKeepAllRoot d) (Finset.Ico 1 d : Set ℕ) := by
  have haux : ∀ a b : ℕ, a < b → b < d → limitKeepAllRoot d a = limitKeepAllRoot d b → False := by
    intro a b hab hbd heq
    have hzeta : rootOfUnity d a = rootOfUnity d b := by
      have h1 : 1 - rootOfUnity d a = 1 - rootOfUnity d b := heq
      linear_combination -h1
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne0 : rootOfUnity d b ≠ 0 := by
      intro h0; have := norm_rootOfUnity d b; rw [h0, norm_zero] at this
      exact absurd this zero_ne_one
    have hdiv : rootOfUnity d (b - a) = 1 := by
      rw [rootOfUnity, Nat.cast_sub hab.le]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((b : ℂ) - (a : ℂ)) / (d : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / (d : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (d : ℂ) := by
        field_simp [hd0]
      rw [harg, Complex.exp_sub, ← rootOfUnity, ← rootOfUnity, hzeta, div_self hne0]
    exact rootOfUnity_ne_one (by omega) (by omega) hdiv
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux j₁ j₂ hlt hj₂.2 heq
  · exact haux j₂ j₁ hgt hj₁.2 heq.symm

private lemma normSq_limitKeepAllRoot_sub_ofReal (d j : ℕ) (t : ℝ) :
    ‖limitKeepAllRoot d j - (t : ℂ)‖ ^ 2 =
      t ^ 2 + 2 * (1 - t) * (1 - (rootOfUnity d j).re) := by
  have hnorm : (rootOfUnity d j).re ^ 2 + (rootOfUnity d j).im ^ 2 = 1 := by
    have hsq : Complex.normSq (rootOfUnity d j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_rootOfUnity, one_pow]
    rw [Complex.normSq_apply] at hsq; linarith
  have hrew : limitKeepAllRoot d j - (t : ℂ) = 1 - (t : ℂ) - rootOfUnity d j := by
    rw [limitKeepAllRoot_def, rootOfUnity]; ring
  rw [← Complex.normSq_eq_norm_sq, hrew, Complex.normSq_apply]
  have hre : (1 - (t : ℂ) - rootOfUnity d j).re = 1 - t - (rootOfUnity d j).re := by simp
  have him : (1 - (t : ℂ) - rootOfUnity d j).im = -(rootOfUnity d j).im := by simp
  rw [hre, him]; linear_combination hnorm

private lemma norm_limitKeepAllRoot_sub_ofReal_pos {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < ‖limitKeepAllRoot d j - (t : ℂ)‖ := by
  have hsq := normSq_limitKeepAllRoot_sub_ofReal d j t
  have hre : 0 < 1 - (rootOfUnity d j).re := sub_pos.mpr (rootOfUnity_re_lt_one hj1 hjd)
  have hpos : 0 < ‖limitKeepAllRoot d j - (t : ℂ)‖ ^ 2 := by
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · rw [hsq]; norm_num
    · have ht_nn : 0 ≤ t ^ 2 := sq_nonneg t
      have hterm : 0 < 2 * (1 - t) * (1 - (rootOfUnity d j).re) := by nlinarith
      linarith
  exact sq_pos_iff.mp hpos |>.lt_of_le' (norm_nonneg _)

/-! ### 2. Logarithmic Potential $\mathcal{I}(s)$ and Positivity at $a_j$ -/

/-- The logarithmic potential $\mathcal{I}(s) := 1 + \int_0^1 \log |s - t|\,dt$ of `(\ref{29})`. -/
@[expose] def logPotential (s : ℂ) : ℝ :=
  1 + ∫ t in (0 : ℝ)..1, Real.log ‖s - (t : ℂ)‖

/-- Definitional unfolding of `logPotential`. -/
theorem logPotential_def (s : ℂ) :
    logPotential s = 1 + ∫ t in (0 : ℝ)..1, Real.log ‖s - (t : ℂ)‖ :=
  rfl

/-- Lipschitz bound for `Real.log` on `[r, ∞)` (`r > 0`). -/
theorem abs_log_sub_log_le_div {u v r : ℝ} (hr : 0 < r) (hu : r ≤ u) (hv : r ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / r := by
  have hu_pos : 0 < u := hr.trans_le hu
  have hv_pos : 0 < v := hr.trans_le hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu_pos huv)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub, ← Real.log_div hv_pos.ne' hu_pos.ne']
    calc Real.log (v / u)
        ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      _ = (v - u) / u := by field_simp [hu_pos.ne']
      _ ≤ (v - u) / r := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hr hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), ← Real.log_div hu_pos.ne' hv_pos.ne']
    calc Real.log (u / v)
        ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      _ = (u - v) / v := by field_simp [hv_pos.ne']
      _ ≤ (u - v) / r := div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) hr hv

/-- Local Lipschitz bound for `logPotential` away from `[0, 1]`. -/
theorem abs_logPotential_sub_le {s₁ s₂ : ℂ} {r : ℝ} (hr : 0 < r)
    (hs₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ ‖s₁ - (t : ℂ)‖)
    (hs₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, r ≤ ‖s₂ - (t : ℂ)‖) :
    |logPotential s₁ - logPotential s₂| ≤ ‖s₁ - s₂‖ / r := by
  have hint₁ : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖s₁ - (t : ℂ)‖) MeasureTheory.volume 0 1 :=
    (((continuous_const.sub Complex.continuous_ofReal).norm.continuousOn).log
      fun t ht ↦ (hr.trans_le (hs₁ t ht)).ne').intervalIntegrable_of_Icc zero_le_one
  have hint₂ : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖s₂ - (t : ℂ)‖) MeasureTheory.volume 0 1 :=
    (((continuous_const.sub Complex.continuous_ofReal).norm.continuousOn).log
      fun t ht ↦ (hr.trans_le (hs₂ t ht)).ne').intervalIntegrable_of_Icc zero_le_one
  rw [logPotential_def, logPotential_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hint₁ hint₂]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.log ‖s₁ - (t : ℂ)‖ - Real.log ‖s₂ - (t : ℂ)‖| ≤ ‖s₁ - s₂‖ / r := by
    intro t htIcc
    refine (abs_log_sub_log_le_div hr (hs₁ t htIcc) (hs₂ t htIcc)).trans ?_
    refine div_le_div_of_nonneg_right ?_ hr.le
    calc |‖s₁ - (t : ℂ)‖ - ‖s₂ - (t : ℂ)‖|
        ≤ ‖(s₁ - (t : ℂ)) - (s₂ - (t : ℂ))‖ := abs_norm_sub_norm_le _ _
      _ = ‖s₁ - s₂‖ := by ring_nf
  calc ∫ t in (0 : ℝ)..1, |Real.log ‖s₁ - (t : ℂ)‖ - Real.log ‖s₂ - (t : ℂ)‖|
      ≤ ∫ _t in (0 : ℝ)..1, ‖s₁ - s₂‖ / r :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hint₁.sub hint₂).abs) intervalIntegrable_const hpt
    _ = ‖s₁ - s₂‖ / r := by simp

/-- Fundamental-theorem-of-calculus evaluation $\int_a^b \log t\,dt = (b\log b - b) - (a\log a - a)$
for $0 < a \le b$. -/
theorem integral_log_Icc_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.log t = (b * Real.log b - b) - (a * Real.log a - a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := ha.trans_le hx.1
    refine (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')).sub
      (hasDerivAt_id x)).congr_deriv ?_
    simp only [id_eq]; field_simp [hx_pos.ne']; ring
  have hsub : Set.Icc a b ⊆ ({0} : Set ℝ)ᶜ := fun x hx ↦ (ha.trans_le hx.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuousOn_log.mono hsub).intervalIntegrable_of_Icc hab)

/-- Positivity $\mathcal{I}(a_j) = 1 + \int_0^1 \log |a_j - t|\,dt > 0$ for every
$j \in \{1, \dots, d - 1\}$ (`\ref{30}`). -/
theorem logPotential_limitKeepAllRoot_pos {d j : ℕ} (hj1 : 1 ≤ j) (hjd : j < d) :
    0 < logPotential (limitKeepAllRoot d j) := by
  have hre : 0 < 1 - (rootOfUnity d j).re := sub_pos.mpr (rootOfUnity_re_lt_one hj1 hjd)
  set c : ℝ := (1 / 2) * Real.log (1 + (8 / 9) * (1 - (rootOfUnity d j).re))
  have hc_pos : 0 < c :=
    mul_pos (by norm_num)
      (Real.log_pos (by linarith : 1 < 1 + (8 / 9) * (1 - (rootOfUnity d j).re)))
  have hle_all : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      Real.log t ≤ Real.log ‖limitKeepAllRoot d j - (t : ℂ)‖ := fun {t} ht0 ht1 ↦ by
    refine Real.log_le_log ht0 ?_
    have hsq := normSq_limitKeepAllRoot_sub_ofReal d j t
    exact (abs_le_of_sq_le_sq' (by nlinarith : t ^ 2 ≤ ‖limitKeepAllRoot d j - (t : ℂ)‖ ^ 2)
      (norm_nonneg _)).2
  have hge_mid : ∀ {t : ℝ}, 1 / 4 ≤ t → t ≤ 3 / 4 →
      Real.log t + c ≤ Real.log ‖limitKeepAllRoot d j - (t : ℂ)‖ := fun {t} ht1 ht2 ↦ by
    have ht0 : 0 < t := by linarith
    have h1t : 1 / 4 ≤ 1 - t := by linarith
    have hsq := normSq_limitKeepAllRoot_sub_ofReal d j t
    have hpos_fac : 0 < 1 + (8 / 9) * (1 - (rootOfUnity d j).re) := by linarith
    have hsq_ge : (t * Real.sqrt (1 + (8 / 9) * (1 - (rootOfUnity d j).re))) ^ 2 ≤
        ‖limitKeepAllRoot d j - (t : ℂ)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos_fac.le]
      have ht_sq : t ^ 2 ≤ 9 / 16 := by nlinarith
      nlinarith
    have hnorm_ge := (abs_le_of_sq_le_sq' hsq_ge (norm_nonneg _)).2
    calc Real.log t + c
        = Real.log (t * Real.sqrt (1 + (8 / 9) * (1 - (rootOfUnity d j).re))) := by
          rw [Real.log_mul ht0.ne' (Real.sqrt_pos.mpr hpos_fac).ne', Real.log_sqrt hpos_fac.le]
          dsimp only [c]; ring
      _ ≤ Real.log ‖limitKeepAllRoot d j - (t : ℂ)‖ :=
          Real.log_le_log (mul_pos ht0 (Real.sqrt_pos.mpr hpos_fac)) hnorm_ge
  let f : ℝ → ℝ := fun t ↦ Real.log ‖limitKeepAllRoot d j - (t : ℂ)‖
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_const.sub Complex.continuous_ofReal).norm.continuousOn).log
      fun t ht ↦ (norm_limitKeepAllRoot_sub_ofReal_pos hj1 hjd ht.1 ht.2).ne'
  have hint_f : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable f MeasureTheory.volume a b := fun ha hab hb ↦
    (hf_cont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hlower : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      (-1 - ε * Real.log ε + ε) + c / 2 ≤ ∫ t in ε..1, f t := by
    intro ε hε0 hε1
    have hint_l : ∀ {a b : ℝ}, 0 < a → a ≤ b →
        IntervalIntegrable Real.log MeasureTheory.volume a b := by
      intro a b ha hab
      exact (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc a b) ↦
        (ha.trans_le hx.1).ne').intervalIntegrable_of_Icc hab
    have hsplit1 : ∫ t in ε..1, f t = (∫ t in ε..(1 / 4 : ℝ), f t) + ∫ t in (1 / 4 : ℝ)..1, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_f hε0.le hε1 (by norm_num)) (hint_f (by norm_num) (by norm_num) le_rfl)).symm
    have hsplit2 : ∫ t in (1 / 4 : ℝ)..1, f t =
        (∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), f t) + ∫ t in (3 / 4 : ℝ)..1, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_f (by norm_num) (by norm_num) (by norm_num))
        (hint_f (by norm_num) (by norm_num) le_rfl)).symm
    have h1 : ∫ t in ε..(1 / 4 : ℝ), Real.log t ≤ ∫ t in ε..(1 / 4 : ℝ), f t :=
      intervalIntegral.integral_mono_on hε1 (hint_l hε0 hε1)
        (hint_f hε0.le hε1 (by norm_num)) fun t ht ↦
          hle_all (hε0.trans_le ht.1) (ht.2.trans (by norm_num))
    have h2 : ∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), (Real.log t + c) ≤
        ∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), f t :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((hint_l (by norm_num) (by norm_num)).add intervalIntegrable_const)
        (hint_f (by norm_num) (by norm_num) (by norm_num)) fun t ht ↦ hge_mid ht.1 ht.2
    have h3 : ∫ t in (3 / 4 : ℝ)..1, Real.log t ≤ ∫ t in (3 / 4 : ℝ)..1, f t :=
      intervalIntegral.integral_mono_on (by norm_num) (hint_l (by norm_num) (by norm_num))
        (hint_f (by norm_num) (by norm_num) le_rfl) fun t ht ↦ hle_all (by linarith [ht.1]) ht.2
    have h2_val : ∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), (Real.log t + c) =
        (∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log t) + c / 2 := by
      rw [intervalIntegral.integral_add (hint_l (by norm_num) (by norm_num))
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlog_sum : (∫ t in ε..(1 / 4 : ℝ), Real.log t) +
        (∫ t in (1 / 4 : ℝ)..(3 / 4 : ℝ), Real.log t) +
        (∫ t in (3 / 4 : ℝ)..1, Real.log t) = -1 - ε * Real.log ε + ε := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_l hε0 hε1) (hint_l (by norm_num) (by norm_num)),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_l hε0 (hε1.trans (by norm_num))) (hint_l (by norm_num) (by norm_num)),
        integral_log_Icc_eq hε0 (hε1.trans (by norm_num))]
      simp only [Real.log_one, mul_zero, zero_sub]; ring
    linarith [hsplit1, hsplit2, h1, h2, h3, h2_val, hlog_sum]
  have htend_lhs : Tendsto (fun ε : ℝ ↦ (-1 - ε * Real.log ε + ε) + c / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (-1 + c / 2)) := by
    have hmul : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using ((tendsto_const_nhds.sub hmul).add hid).add tendsto_const_nhds
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have htend_rhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..1, f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
      Ioo_mem_nhdsGT (div_pos hδ (by linarith : 0 < M + 1))] with ε hε1 hε2
    rw [Real.dist_eq, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_f le_rfl hε1.1.le hε1.2.le) (hint_f hε1.1.le hε1.2.le le_rfl),
      sub_add_cancel_right, abs_neg]
    have hbd : ‖∫ t in (0 : ℝ)..ε, f t‖ ≤ M * ε := by
      rw [Real.norm_eq_abs]
      refine (intervalIntegral.abs_integral_le_integral_abs hε1.1.le).trans ?_
      calc ∫ t in (0 : ℝ)..ε, |f t|
          ≤ ∫ _t in (0 : ℝ)..ε, M := intervalIntegral.integral_mono_on hε1.1.le
            (hint_f le_rfl hε1.1.le hε1.2.le).abs intervalIntegrable_const fun t ht ↦ by
              rw [← Real.norm_eq_abs]; exact hM t ⟨ht.1, ht.2.trans hε1.2.le⟩
        _ = M * ε := by simp [mul_comm]
    have hε_lt := hε2.2
    rw [lt_div_iff₀ (by linarith : 0 < M + 1)] at hε_lt
    exact hbd.trans_lt (by nlinarith [hε1.1])
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-1 - ε * Real.log ε + ε) + c / 2 ≤ ∫ t in ε..1, f t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    exact hlower hε.1 hε.2.le
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs hev
  rw [logPotential_def]
  change 0 < 1 + ∫ t in (0 : ℝ)..1, f t
  linarith

/-! ### 3. Rouché Localization and Derivative Lower Bound -/

private lemma norm_prod_sub_prod_le {n : ℕ} {x y : ℕ → ℂ} {M ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hy : ∀ k < n, ‖y k‖ ≤ M) (hxy : ∀ k < n, ‖x k - y k‖ ≤ ε) :
    ‖∏ k ∈ Finset.range n, x k - ∏ k ∈ Finset.range n, y k‖ ≤
      (n : ℝ) * (M + 1) ^ (n - 1) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hx_n : ‖x n‖ ≤ M + 1 := by
      have h1 := norm_sub_norm_le (x n) (y n)
      have h2 := hxy n (Nat.lt_succ_self n)
      have h3 := hy n (Nat.lt_succ_self n)
      linarith
    have hprod_y : ‖∏ k ∈ Finset.range n, y k‖ ≤ (M + 1) ^ n := by
      rw [norm_prod]
      calc ∏ k ∈ Finset.range n, ‖y k‖
          ≤ ∏ _k ∈ Finset.range n, (M + 1) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦
              (hy k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))).trans (by linarith)
        _ = (M + 1) ^ n := by simp
    have hsplit : (∏ k ∈ Finset.range n, x k) * x n - (∏ k ∈ Finset.range n, y k) * y n =
        (∏ k ∈ Finset.range n, x k - ∏ k ∈ Finset.range n, y k) * x n +
          (∏ k ∈ Finset.range n, y k) * (x n - y n) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hih :=
      ih (fun k hk ↦ hy k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hxy k (Nat.lt_succ_of_lt hk))
    have h1 : ‖∏ k ∈ Finset.range n, x k - ∏ k ∈ Finset.range n, y k‖ * ‖x n‖ ≤
        (n : ℝ) * (M + 1) ^ n * ε := by
      calc ‖∏ k ∈ Finset.range n, x k - ∏ k ∈ Finset.range n, y k‖ * ‖x n‖
          ≤ ((n : ℝ) * (M + 1) ^ (n - 1) * ε) * (M + 1) :=
            mul_le_mul hih hx_n (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * ((M + 1) ^ (n - 1) * (M + 1)) * ε := by ring
        _ ≤ (n : ℝ) * (M + 1) ^ n * ε := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · rw [← pow_succ, Nat.sub_add_cancel hn]
    have h2 : ‖∏ k ∈ Finset.range n, y k‖ * ‖x n - y n‖ ≤ (M + 1) ^ n * ε :=
      mul_le_mul hprod_y (hxy n (Nat.lt_succ_self n)) (norm_nonneg _) (by positivity)
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    linarith

/-- Uniform $O(N^{-1})$ bound for `scaledKeepAllQ N d s - limitKeepAllQ d s` on `‖s‖ ≤ 3`. -/
theorem norm_scaledKeepAllQ_sub_limitKeepAllQ_le {N d : ℕ} (hd : 1 ≤ d) (hN : 6 * d ≤ N)
    {s : ℂ} (hs : ‖s‖ ≤ 3) :
    ‖scaledKeepAllQ N d s - limitKeepAllQ d s‖ ≤
      ((d : ℝ) * 5 ^ (d - 1) * (6 * (d : ℝ))) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrew : scaledKeepAllQ N d s - limitKeepAllQ d s =
      (∏ k ∈ Finset.range d, (1 - s)) -
        ∏ k ∈ Finset.range d, (1 - ((N : ℂ) * s) / ((N : ℂ) - (k : ℂ))) := by
    rw [scaledKeepAllQ_def, limitKeepAllQ_def, keepAllQ_def, Finset.prod_const, Finset.card_range]
    ring
  rw [hrew, norm_sub_rev]
  refine (norm_prod_sub_prod_le (M := 4) (by norm_num)
    (show 0 ≤ (6 * (d : ℝ)) / (N : ℝ) by positivity) ?_ ?_ ?_).trans_eq (by ring)
  · rw [div_le_one hN_pos]; exact_mod_cast hN
  · intro k _
    calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ 1 + 3 := by rw [norm_one]; linarith
      _ = 4 := by norm_num
  · intro k hkd
    have hNk_ge : (N : ℝ) / 2 ≤ (N : ℝ) - (k : ℝ) := by
      have h1 : 6 * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd.le
      linarith
    have hNk_pos : 0 < (N : ℝ) - (k : ℝ) := by linarith
    have hNk_ne : (N : ℂ) - (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith
    have hdiff : (1 - ((N : ℂ) * s) / ((N : ℂ) - (k : ℂ))) - (1 - s) =
        -((k : ℂ) * s) / ((N : ℂ) - (k : ℂ)) := by
      field_simp [hNk_ne]; ring
    have hnorm_den : ‖(N : ℂ) - (k : ℂ)‖ = (N : ℝ) - (k : ℝ) := by
      have hcast : (N : ℂ) - (k : ℂ) = (((N : ℝ) - (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNk_pos]
    rw [hdiff, norm_div, norm_neg, norm_mul, Complex.norm_natCast, hnorm_den]
    calc (k : ℝ) * ‖s‖ / ((N : ℝ) - (k : ℝ))
        ≤ (d : ℝ) * 3 / ((N : ℝ) / 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hNk_ge
          exact mul_le_mul (by exact_mod_cast hkd.le) hs (norm_nonneg _) (by positivity)
      _ = 6 * (d : ℝ) / (N : ℝ) := by field_simp [hN0]; ring

private lemma norm_limitKeepAllQ_ge_of_norm_sub_le {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    ∃ δ > 0, ∀ s : ℂ, ‖s - limitKeepAllRoot d j‖ ≤ δ →
      ‖s - limitKeepAllRoot d j‖ ≤ ‖limitKeepAllQ d s‖ := by
  let H : ℂ → ℂ := fun s ↦
    ∑ k ∈ Finset.range d, (rootOfUnity d j) ^ k * (1 - s) ^ (d - 1 - k)
  have hH_cont : Continuous H := by
    dsimp only [H]
    induction Finset.range d using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).add ih
  have hH_at : H (limitKeepAllRoot d j) = (d : ℂ) * (rootOfUnity d j) ^ (d - 1) := by
    dsimp only [H]
    have h1a : 1 - limitKeepAllRoot d j = rootOfUnity d j := by
      rw [limitKeepAllRoot_def, rootOfUnity]; ring
    simp_rw [h1a, ← pow_add]
    have hcongr : ∀ k ∈ Finset.range d, (rootOfUnity d j) ^ (k + (d - 1 - k)) =
        (rootOfUnity d j) ^ (d - 1) := fun k hk ↦ by
      have hkd : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      rw [Nat.add_sub_of_le hkd]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hH_norm : ‖H (limitKeepAllRoot d j)‖ = (d : ℝ) := by
    rw [hH_at, norm_mul, Complex.norm_natCast, norm_pow, norm_rootOfUnity, one_pow, mul_one]
  have hd_half_pos : 0 < (d : ℝ) / 2 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hH_cont.continuousAt ((d : ℝ) / 2) hd_half_pos
  refine ⟨δ / 2, half_pos hδ_pos, fun s hs ↦ ?_⟩
  have hs_lt : dist s (limitKeepAllRoot d j) < δ := by rw [dist_eq_norm]; linarith
  have hH_near := hδ hs_lt
  rw [dist_eq_norm] at hH_near
  have htri := norm_sub_norm_le (H (limitKeepAllRoot d j)) (H s)
  have hH_ge : (d : ℝ) / 2 ≤ ‖H s‖ := by linarith [norm_sub_rev (H s) (H (limitKeepAllRoot d j))]
  have hfac : limitKeepAllQ d s = (s - limitKeepAllRoot d j) * H s := by
    have h1a : 1 - limitKeepAllRoot d j = rootOfUnity d j := by
      rw [limitKeepAllRoot_def, rootOfUnity]; ring
    have h0 : limitKeepAllQ d s = (1 - limitKeepAllRoot d j) ^ d - (1 - s) ^ d := by
      rw [limitKeepAllQ_def, h1a, rootOfUnity_pow_eq_one (by omega : 1 ≤ d)]
    have hgeom := geom_sum₂_mul (1 - limitKeepAllRoot d j) (1 - s) d
    have hsub : (1 - limitKeepAllRoot d j) - (1 - s) = s - limitKeepAllRoot d j := by ring
    rw [h0, ← hgeom, hsub]; dsimp only [H]; rw [h1a]; ring
  have hd2 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [hfac, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hd2.trans hH_ge)

/-- Uniform separation and local linear lower bound radius around the $d - 1$ nonzero limit
roots `limitKeepAllRoot d j` ($1 \le j < d$). -/
theorem exists_limitKeepAllRoot_radius {d : ℕ} (hd : 2 ≤ d) :
    ∃ r > 0, r ≤ 1 ∧
      (∀ j ∈ Finset.Ico 1 d, ∀ s : ℂ, ‖s - limitKeepAllRoot d j‖ ≤ r →
        ‖s - limitKeepAllRoot d j‖ ≤ ‖limitKeepAllQ d s‖) ∧
      (∀ j ∈ Finset.Ico 1 d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        2 * r ≤ ‖limitKeepAllRoot d j - (t : ℂ)‖) ∧
      (∀ j₁ ∈ Finset.Ico 1 d, ∀ j₂ ∈ Finset.Ico 1 d, j₁ ≠ j₂ →
        4 * r ≤ ‖limitKeepAllRoot d j₁ - limitKeepAllRoot d j₂‖) := by
  have hd1 : 1 ≤ d := by omega
  have hδ_ex : ∀ j ∈ Finset.Ico 1 d, ∃ δ > 0, ∀ s : ℂ, ‖s - limitKeepAllRoot d j‖ ≤ δ →
      ‖s - limitKeepAllRoot d j‖ ≤ ‖limitKeepAllQ d s‖ := fun j _ ↦
    norm_limitKeepAllQ_ge_of_norm_sub_le hd j
  choose δ hδ_pos hδ_bd using hδ_ex
  have hdist_Icc : ∀ j ∈ Finset.Ico 1 d, ∃ η > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * η ≤ ‖limitKeepAllRoot d j - (t : ℂ)‖ := by
    intro j hj
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖limitKeepAllRoot d j - (t : ℂ)‖) (Set.Icc 0 1) :=
      (continuous_const.sub Complex.continuous_ofReal).norm.continuousOn
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
    have hmin_pos : 0 < ‖limitKeepAllRoot d j - (t₀ : ℂ)‖ :=
      norm_limitKeepAllRoot_sub_ofReal_pos hj1 hjd ht₀_mem.1 ht₀_mem.2
    refine ⟨‖limitKeepAllRoot d j - (t₀ : ℂ)‖ / 4, by linarith, fun t ht ↦ ?_⟩
    have hmin : ‖limitKeepAllRoot d j - (t₀ : ℂ)‖ ≤ ‖limitKeepAllRoot d j - (t : ℂ)‖ := ht₀_min ht
    linarith
  choose η hη_pos hη_bd using hdist_Icc
  let pairs := (Finset.Ico 1 d ×ˢ Finset.Ico 1 d).filter (fun p ↦ p.1 ≠ p.2)
  let r_pair : ℝ := if h : pairs.Nonempty then
    (pairs.inf' h fun p ↦ ‖limitKeepAllRoot d p.1 - limitKeepAllRoot d p.2‖) / 4 else 1
  have hr_pair_pos : 0 < r_pair := by
    dsimp only [r_pair]
    split_ifs with hne
    · refine div_pos ((Finset.lt_inf'_iff hne).mpr fun p hp ↦ ?_) (by norm_num)
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hp1 : p.1 ∈ (Finset.Ico 1 d : Set ℕ) :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 : p.2 ∈ (Finset.Ico 1 d : Set ℕ) :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      exact norm_pos_iff.mpr
        (sub_ne_zero.mpr fun heq ↦ hp_ne (limitKeepAllRoot_injective hd hp1 hp2 heq))
    · exact zero_lt_one
  have hne_Ico : (Finset.Ico 1 d).Nonempty := Finset.nonempty_Ico.mpr hd
  let r₁ : ℝ := (Finset.Ico 1 d).attach.inf' (Finset.attach_nonempty_iff.mpr hne_Ico) fun j ↦
    min (δ j.1 j.2) (η j.1 j.2)
  have hr₁_pos : 0 < r₁ :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ lt_min (hδ_pos j.1 j.2) (hη_pos j.1 j.2)
  let r : ℝ := min 1 (min r₁ r_pair)
  refine ⟨r, lt_min zero_lt_one (lt_min hr₁_pos hr_pair_pos), min_le_left _ _, ?_, ?_, ?_⟩
  · intro j hj s hs
    have hr_δ : r ≤ δ j hj := (min_le_right _ _).trans ((min_le_left _ _).trans
      ((Finset.inf'_le _ (Finset.mem_attach _ ⟨j, hj⟩)).trans (min_le_left _ _)))
    exact hδ_bd j hj s (hs.trans hr_δ)
  · intro j hj t ht
    have hr_η : r ≤ η j hj := (min_le_right _ _).trans ((min_le_left _ _).trans
      ((Finset.inf'_le _ (Finset.mem_attach _ ⟨j, hj⟩)).trans (min_le_right _ _)))
    have := hη_bd j hj t ht
    linarith
  · intro j₁ hj₁ j₂ hj₂ hne
    have hmem_p : (j₁, j₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj₁, hj₂⟩, hne⟩
    have hne_p : pairs.Nonempty := ⟨(j₁, j₂), hmem_p⟩
    have hr_p : r ≤ ‖limitKeepAllRoot d j₁ - limitKeepAllRoot d j₂‖ / 4 := by
      have hle1 : r ≤ r_pair := (min_le_right _ _).trans (min_le_right _ _)
      dsimp only [r_pair] at hle1
      rw [dite_eq_left hne_p] at hle1
      exact hle1.trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hmem_p) (by norm_num))
    linarith


end Papers.arxiv_2607_01463
