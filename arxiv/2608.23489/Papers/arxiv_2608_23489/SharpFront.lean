module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Papers.arxiv_2608_23489.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp Travelling Fronts, Regularity Dichotomy, and Minimal-Speed Uniqueness

Formalization of the exact minimal-speed ($\varepsilon = 0$,
$c = c_{\min} = \frac{1}{\sqrt{1+n}}$) sharp travelling-front solutions, their phase-space
heteroclinic orbits, the $n = 1$ vs. $n \ge 2$ leading-edge regularity dichotomy, and the
non-existence of globally differentiable monotone fronts at $c = c_{\min}$ for the degenerate
Fisher–KPP equation $u_t = (u^n u_x)_x + u(1 - u^n)$ from Zak Sattar, *Geometric desingularisation
of the sharp-to-smooth travelling wave transition* (`arXiv:2608.23489v2`, Sections 1–2).

## Main declarations

- **Exact sharp front profile**: `Papers.arxiv_2608_23489.sharpFrontProfile`,
  `Papers.arxiv_2608_23489.sharpFrontProfile_one`,
  `Papers.arxiv_2608_23489.sharpFrontProfile_pow`,
  `Papers.arxiv_2608_23489.continuous_sharpFrontProfile`,
  `Papers.arxiv_2608_23489.antitone_sharpFrontProfile`,
  `Papers.arxiv_2608_23489.strictAntiOn_sharpFrontProfile`,
  `Papers.arxiv_2608_23489.tendsto_sharpFrontProfile_atBot`,
  `Papers.arxiv_2608_23489.tendsto_sharpFrontProfile_atTop`.
- **Classical ODE away from $\eta = 0$ and zero-flux matching**:
  `Papers.arxiv_2608_23489.contDiffOn_sharpFrontProfile_Iio`,
  `Papers.arxiv_2608_23489.contDiffOn_sharpFrontProfile_Ioi`,
  `Papers.arxiv_2608_23489.hasDerivAt_sharpFrontProfile_of_neg`,
  `Papers.arxiv_2608_23489.sharpFrontProfile_flux_eq`,
  `Papers.arxiv_2608_23489.tendsto_sharpFrontProfile_flux_zero`,
  `Papers.arxiv_2608_23489.sharpFrontProfile_ode_of_ne_zero`,
  `Papers.arxiv_2608_23489.isSingularODESolOn_sharpFrontProfile_Iio`.
- **Exact $\varepsilon = 0$ heteroclinic orbits**:
  `Papers.arxiv_2608_23489.sharpHeteroclinicUW`,
  `Papers.arxiv_2608_23489.isIntegralCurve_sharpHeteroclinicUW`,
  `Papers.arxiv_2608_23489.tendsto_sharpHeteroclinicUW_atBot`,
  `Papers.arxiv_2608_23489.tendsto_sharpHeteroclinicUW_atTop`,
  `Papers.arxiv_2608_23489.sharpHeteroclinicUV`,
  `Papers.arxiv_2608_23489.isIntegralCurve_sharpHeteroclinicUV`.
- **Leading-edge regularity dichotomy**:
  `Papers.arxiv_2608_23489.lipschitzWith_sharpFrontProfile_one_exact`,
  `Papers.arxiv_2608_23489.lipschitzWith_sharpFrontProfile_one`,
  `Papers.arxiv_2608_23489.tendsto_deriv_sharpFrontProfile_one_nhdsLT`,
  `Papers.arxiv_2608_23489.tendsto_deriv_sharpFrontProfile_one_nhdsGT`,
  `Papers.arxiv_2608_23489.not_differentiableAt_sharpFrontProfile_one_zero`,
  `Papers.arxiv_2608_23489.tendsto_deriv_sharpFrontProfile_nhdsLT_atBot`,
  `Papers.arxiv_2608_23489.not_differentiableAt_sharpFrontProfile_zero`,
  `Papers.arxiv_2608_23489.holderWith_sharpFrontProfile`,
  `Papers.arxiv_2608_23489.memHolder_sharpFrontProfile`.
- **Minimal-speed uniqueness and non-existence of smooth fronts at $\varepsilon = 0$**:
  `Papers.arxiv_2608_23489.eq_sharpFrontProfile_sub_of_ode_on_pos`,
  `Papers.arxiv_2608_23489.not_exists_smooth_monotone_front_at_minSpeed`,
  `Papers.arxiv_2608_23489.not_exists_antitone_isTravellingWaveODESol_minWaveSpeed`,
  `Papers.arxiv_2608_23489.not_exists_isSmoothMonotoneFront_minWaveSpeed`,
  `Papers.arxiv_2608_23489.not_exists_isSmoothMonotonePDEFront_minWaveSpeed`.

## Source correspondence

- Section 1 (`\eqref{exact solution}`): `sharpFrontProfile`,
  `sharpFrontProfile_one`, `not_exists_smooth_monotone_front_at_minSpeed`.
- Section 2 (`\eqref{tw ode}`–`\eqref{ode epsilon}`, Remark 3):
  `sharpFrontProfile_ode_of_ne_zero`, `tendsto_sharpFrontProfile_flux_zero`,
  `sharpHeteroclinicUW`, `sharpHeteroclinicUV`, `lipschitzWith_sharpFrontProfile_one_exact`,
  `tendsto_deriv_sharpFrontProfile_nhdsLT_atBot`, `holderWith_sharpFrontProfile`.

## Formalization Notes

Statement note on Theorem 1 (`arXiv:2608.23489v2`, line 133): Theorem 1 writes
$\varepsilon \in [0, \varepsilon_0)$ for the speed range $c = \frac{1}{\sqrt{1+n}} + \varepsilon$
admitting smooth monotone travelling-front solutions, whereas Remark 3 (lines 170–180) explains
that at $\varepsilon = 0$ ($c = c_{\min}$) the front meets $U = 0$ at a finite interface with a
derivative jump for $n = 1$ and an unbounded gradient for $n \ge 2$, and is $C^\infty$ and strictly
positive only for $\varepsilon > 0$. Theorem
`Papers.arxiv_2608_23489.not_exists_smooth_monotone_front_at_minSpeed` and its corollaries verify
that for every $n \ge 1$, no globally differentiable monotone front solution exists at
$c = c_{\min}$, confirming that the smooth-front regime is $\varepsilon \in (0, \varepsilon_0)$.
-/

@[expose] public section

namespace Papers.arxiv_2608_23489

open Filter Set
open scoped ContDiff NNReal ENNReal Topology

/-! ### 1. Exact Sharp Travelling-Front Profile -/

/-- Exact sharp travelling-front profile
$U(\eta) = (1 - e^{n c_{\min} \eta})^{1/n}$ for $\eta < 0$ and $U(\eta) = 0$ for $\eta \ge 0$
at the minimal wave speed $c_{\min} = \frac{1}{\sqrt{1+n}}$. -/
noncomputable def sharpFrontProfile (n : ℕ) (η : ℝ) : ℝ :=
  if η < 0 then (1 - Real.exp ((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ)) else 0

/-- Definitional unfolding of `sharpFrontProfile`. -/
theorem sharpFrontProfile_def (n : ℕ) (η : ℝ) :
    sharpFrontProfile n η =
      if η < 0 then (1 - Real.exp ((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ)) else 0 := rfl

/-- Formula for `sharpFrontProfile n η` in the active support region $\eta < 0$. -/
theorem sharpFrontProfile_of_neg (n : ℕ) {η : ℝ} (hη : η < 0) :
    sharpFrontProfile n η = (1 - Real.exp ((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hη h

/-- Vanishing of `sharpFrontProfile n η` ahead of and at the interface $\eta \ge 0$. -/
theorem sharpFrontProfile_of_nonneg (n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    sharpFrontProfile n η = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hη)

@[simp, grind =] theorem sharpFrontProfile_zero_apply (n : ℕ) : sharpFrontProfile n 0 = 0 :=
  sharpFrontProfile_of_nonneg n le_rfl

/-- Exact Newman–Aronson $n = 1$ sharp-front specialization
$U(\eta) = 1 - e^{\eta / \sqrt{2}}$ for $\eta < 0$ and $U(\eta) = 0$ for $\eta \ge 0$. -/
theorem sharpFrontProfile_one (η : ℝ) :
    sharpFrontProfile 1 η = if η < 0 then 1 - Real.exp (1 / √2 * η) else 0 := by
  rw [sharpFrontProfile_def, minWaveSpeed_def]; norm_num

private lemma mul_minWaveSpeed_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) * minWaveSpeed n :=
  mul_pos (Nat.cast_pos.mpr hn) (minWaveSpeed_pos n)

private lemma one_sub_exp_mul_minWaveSpeed_pos {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η < 0) :
    0 < 1 - Real.exp ((n : ℝ) * minWaveSpeed n * η) := by
  have hneg : (n : ℝ) * minWaveSpeed n * η < 0 :=
    mul_neg_of_pos_of_neg (mul_minWaveSpeed_pos hn) hη
  linarith [Real.exp_lt_one_iff.mpr hneg]

private lemma sharpFrontProfile_eq_rpow_min {n : ℕ} (hn : 1 ≤ n) (η : ℝ) :
    sharpFrontProfile n η =
      (1 - Real.exp ((n : ℝ) * minWaveSpeed n * min 0 η)) ^ (1 / (n : ℝ)) := by
  have h1n_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  by_cases hη : η < 0
  · rw [sharpFrontProfile_of_neg n hη, min_eq_right hη.le]
  · rw [sharpFrontProfile_of_nonneg n (not_lt.mp hη), min_eq_left (not_lt.mp hη),
      mul_zero, Real.exp_zero, sub_self, Real.zero_rpow h1n_ne]

/-- Nonnegativity $0 \le U(\eta)$ of `sharpFrontProfile` on all of $\mathbb{R}$. -/
theorem sharpFrontProfile_nonneg (n : ℕ) (η : ℝ) : 0 ≤ sharpFrontProfile n η := by
  rcases n with _ | n
  · rw [sharpFrontProfile_def]; split_ifs <;> simp
  · rw [sharpFrontProfile_eq_rpow_min (Nat.succ_le_succ (Nat.zero_le n))]
    refine Real.rpow_nonneg ?_ _
    have hle : ((n + 1 : ℕ) : ℝ) * minWaveSpeed (n + 1) * min 0 η ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_minWaveSpeed_pos (by omega)).le (min_le_left 0 η)
    linarith [Real.exp_le_one_iff.mpr hle]

/-- Strict upper bound $U(\eta) < 1$ of `sharpFrontProfile` for $n \ge 1$. -/
theorem sharpFrontProfile_lt_one {n : ℕ} (hn : 1 ≤ n) (η : ℝ) :
    sharpFrontProfile n η < 1 := by
  by_cases hη : η < 0
  · rw [sharpFrontProfile_of_neg n hη]
    exact Real.rpow_lt_one (one_sub_exp_mul_minWaveSpeed_pos hn hη).le
      (by linarith [Real.exp_pos ((n : ℝ) * minWaveSpeed n * η)]) (by positivity)
  · rw [sharpFrontProfile_of_nonneg n (not_lt.mp hη)]; exact zero_lt_one

/-- For $n \ge 1$, `sharpFrontProfile n η` is strictly positive if and only if $\eta < 0$. -/
theorem sharpFrontProfile_pos_iff {n : ℕ} (hn : 1 ≤ n) {η : ℝ} :
    0 < sharpFrontProfile n η ↔ η < 0 := by
  by_cases hη : η < 0
  · simp only [hη, iff_true, sharpFrontProfile_of_neg n hη]
    exact Real.rpow_pos_of_pos (one_sub_exp_mul_minWaveSpeed_pos hn hη) _
  · simp [sharpFrontProfile_of_nonneg n (not_lt.mp hη), hη]

/-- Exact $n$-th power identity $U(\eta)^n = 1 - e^{n c_{\min} \eta}$ for $\eta < 0$ and $0$ for
$\eta \ge 0$ when $n \ge 1$. -/
theorem sharpFrontProfile_pow {n : ℕ} (hn : 1 ≤ n) (η : ℝ) :
    sharpFrontProfile n η ^ n =
      if η < 0 then 1 - Real.exp ((n : ℝ) * minWaveSpeed n * η) else 0 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hη
  · rw [sharpFrontProfile_of_neg n hη, ← Real.rpow_natCast,
      ← Real.rpow_mul (one_sub_exp_mul_minWaveSpeed_pos hn hη).le, one_div_mul_cancel hnr,
      Real.rpow_one]
  · rw [sharpFrontProfile_of_nonneg n (not_lt.mp hη), zero_pow (by omega)]

/-- Global continuity of `sharpFrontProfile n` on $\mathbb{R}$ for $n \ge 1$. -/
theorem continuous_sharpFrontProfile {n : ℕ} (hn : 1 ≤ n) :
    Continuous (sharpFrontProfile n) := by
  rw [funext (sharpFrontProfile_eq_rpow_min hn)]
  refine (continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.min continuous_id)))).rpow_const fun _ ↦
    Or.inr (by positivity)

/-- Strict antitone monotonicity of `sharpFrontProfile n` on $(-\infty, 0]$ for $n \ge 1$. -/
theorem strictAntiOn_sharpFrontProfile {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (sharpFrontProfile n) (Iic 0) := by
  intro a _ b hb hab
  have ha_neg : a < 0 := lt_of_lt_of_le hab hb
  rcases eq_or_lt_of_le hb with rfl | hb_neg
  · rw [sharpFrontProfile_zero_apply]; exact (sharpFrontProfile_pos_iff hn).mpr ha_neg
  · rw [sharpFrontProfile_of_neg n ha_neg, sharpFrontProfile_of_neg n hb_neg]
    refine Real.rpow_lt_rpow (one_sub_exp_mul_minWaveSpeed_pos hn hb_neg).le ?_ (by positivity)
    linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (mul_minWaveSpeed_pos hn))]

/-- Global antitone monotonicity of `sharpFrontProfile n` on $\mathbb{R}$ for $n \ge 1$. -/
theorem antitone_sharpFrontProfile {n : ℕ} (hn : 1 ≤ n) : Antitone (sharpFrontProfile n) := by
  intro a b hab
  by_cases hb : b ≤ 0
  · exact (strictAntiOn_sharpFrontProfile hn).antitoneOn (hab.trans hb) hb hab
  · rw [sharpFrontProfile_of_nonneg n (le_of_not_ge hb)]; exact sharpFrontProfile_nonneg n a

/-- Left asymptotic limit $\lim_{\eta \to -\infty} U(\eta) = 1$ of `sharpFrontProfile n`
($n \ge 1$). -/
theorem tendsto_sharpFrontProfile_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (sharpFrontProfile n) atBot (𝓝 1) := by
  have hexp : Tendsto (fun η : ℝ ↦ Real.exp ((n : ℝ) * minWaveSpeed n * η)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (mul_minWaveSpeed_pos hn) tendsto_id)
  have hsub : Tendsto (fun η : ℝ ↦ 1 - Real.exp ((n : ℝ) * minWaveSpeed n * η)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hrpow : Tendsto
      (fun η : ℝ ↦ (1 - Real.exp ((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ)))
      atBot (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) (1 / (n : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hsub
  refine hrpow.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη using (sharpFrontProfile_of_neg n hη).symm

/-- Right asymptotic limit $\lim_{\eta \to +\infty} U(\eta) = 0$ of `sharpFrontProfile n`. -/
theorem tendsto_sharpFrontProfile_atTop (n : ℕ) :
    Tendsto (sharpFrontProfile n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη
  exact (sharpFrontProfile_of_nonneg n hη).symm

/-! ### 2. Classical ODE Satisfaction Away from the Interface and Continuous Zero-Flux Matching -/

/-- $C^\infty$ smoothness of `sharpFrontProfile n` on $(-\infty, 0)$ for $n \ge 1$. -/
theorem contDiffOn_sharpFrontProfile_Iio {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sharpFrontProfile n) (Iio 0) := by
  have hg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun η : ℝ ↦ (1 - Real.exp ((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ))) (Iio 0) :=
    ContDiffOn.rpow_const_of_ne (by fun_prop) fun η hη ↦
      (one_sub_exp_mul_minWaveSpeed_pos hn hη).ne'
  exact hg.congr fun η hη ↦ sharpFrontProfile_of_neg n hη

/-- $C^\infty$ smoothness of `sharpFrontProfile n` on $(0, +\infty)$. -/
theorem contDiffOn_sharpFrontProfile_Ioi (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sharpFrontProfile n) (Ioi 0) :=
  contDiffOn_const.congr fun _ hη ↦ sharpFrontProfile_of_nonneg n (le_of_lt hη)

/-- Exact derivative $U'(\eta) = -c_{\min} U(\eta)^{1-n} (1 - U(\eta)^n)$ for $\eta < 0$ and
$n \ge 1$. -/
theorem hasDerivAt_sharpFrontProfile_of_neg {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η < 0) :
    HasDerivAt (sharpFrontProfile n)
      (-minWaveSpeed n * sharpFrontProfile n η ^ ((1 : ℤ) - n) *
        (1 - sharpFrontProfile n η ^ n)) η := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let E : ℝ := Real.exp ((n : ℝ) * minWaveSpeed n * η)
  have h1E : 0 < 1 - E := one_sub_exp_mul_minWaveSpeed_pos hn hη
  have hlin : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * minWaveSpeed n * s)
      ((n : ℝ) * minWaveSpeed n) η := by
    simpa using (hasDerivAt_id η).const_mul ((n : ℝ) * minWaveSpeed n)
  have h_inner : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp ((n : ℝ) * minWaveSpeed n * s))
      (-((n : ℝ) * minWaveSpeed n * E)) η := by
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using
      ((Real.hasDerivAt_exp _).scomp η hlin).const_sub 1
  have hrpow := h_inner.rpow_const (p := 1 / (n : ℝ)) (Or.inl h1E.ne')
  have hev : (fun s : ℝ ↦ (1 - Real.exp ((n : ℝ) * minWaveSpeed n * s)) ^ (1 / (n : ℝ))) =ᶠ[𝓝 η]
      sharpFrontProfile n := by
    filter_upwards [Iio_mem_nhds hη] with s hs using (sharpFrontProfile_of_neg n hs).symm
  refine (hrpow.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hzpow : sharpFrontProfile n η ^ ((1 : ℤ) - n) = (1 - E) ^ (1 / (n : ℝ) - 1) := by
    rw [← Real.rpow_intCast (sharpFrontProfile n η), sharpFrontProfile_of_neg n hη,
      ← Real.rpow_mul h1E.le]
    congr 1; push_cast; field_simp [hnr]
  have hpowE : 1 - sharpFrontProfile n η ^ n = E := by
    rw [sharpFrontProfile_pow hn η, ite_eq_left_iff.mpr fun h ↦ absurd hη h]; ring
  dsimp only [E] at hzpow hpowE ⊢
  rw [hzpow, hpowE]; field_simp [hnr]

/-- Pointwise `deriv` formula for `sharpFrontProfile n` on $(-\infty, 0)$ when $n \ge 1$. -/
theorem deriv_sharpFrontProfile_of_neg {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η < 0) :
    deriv (sharpFrontProfile n) η =
      -minWaveSpeed n * sharpFrontProfile n η ^ ((1 : ℤ) - n) *
        (1 - sharpFrontProfile n η ^ n) :=
  (hasDerivAt_sharpFrontProfile_of_neg hn hη).deriv

/-- Pointwise `deriv` formula `deriv (sharpFrontProfile n) η = 0` on $(0, +\infty)$. -/
theorem deriv_sharpFrontProfile_of_pos (n : ℕ) {η : ℝ} (hη : 0 < η) :
    deriv (sharpFrontProfile n) η = 0 := by
  have hev : sharpFrontProfile n =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hη] with s hs using sharpFrontProfile_of_nonneg n (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

/-- Global algebraic identity for the degenerate diffusive flux
$U(\eta)^n U'(\eta) = -c_{\min} U(\eta)(1 - U(\eta)^n)$ valid at every $\eta \in \mathbb{R}$
for $n \ge 1$. -/
theorem sharpFrontProfile_flux_eq {n : ℕ} (hn : 1 ≤ n) (η : ℝ) :
    sharpFrontProfile n η ^ n * deriv (sharpFrontProfile n) η =
      -minWaveSpeed n * sharpFrontProfile n η * (1 - sharpFrontProfile n η ^ n) := by
  rcases lt_trichotomy η 0 with hη | rfl | hη
  · rw [deriv_sharpFrontProfile_of_neg hn hη]
    have hpos : 0 < sharpFrontProfile n η := (sharpFrontProfile_pos_iff hn).mpr hη
    have hz : sharpFrontProfile n η ^ n * sharpFrontProfile n η ^ ((1 : ℤ) - n) =
        sharpFrontProfile n η := by
      rw [← zpow_natCast (sharpFrontProfile n η) n, ← zpow_add₀ hpos.ne']
      have hexp : (n : ℤ) + ((1 : ℤ) - n) = 1 := by omega
      rw [hexp, zpow_one]
    calc
      sharpFrontProfile n η ^ n *
          (-minWaveSpeed n * sharpFrontProfile n η ^ ((1 : ℤ) - n) *
            (1 - sharpFrontProfile n η ^ n))
          = -minWaveSpeed n *
              (sharpFrontProfile n η ^ n * sharpFrontProfile n η ^ ((1 : ℤ) - n)) *
              (1 - sharpFrontProfile n η ^ n) := by ring
      _ = -minWaveSpeed n * sharpFrontProfile n η * (1 - sharpFrontProfile n η ^ n) := by rw [hz]
  · simp [zero_pow (by omega : n ≠ 0)]
  · simp [sharpFrontProfile_of_nonneg n hη.le, zero_pow (by omega : n ≠ 0)]

/-- Continuous zero-matching of the degenerate diffusive flux
$\lim_{\eta \to 0} U(\eta)^n U'(\eta) = 0$ across the sharp interface $\eta = 0$ ($n \ge 1$). -/
theorem tendsto_sharpFrontProfile_flux_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun η ↦ sharpFrontProfile n η ^ n * deriv (sharpFrontProfile n) η) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous
      (fun η ↦ -minWaveSpeed n * sharpFrontProfile n η * (1 - sharpFrontProfile n η ^ n)) :=
    (continuous_const.mul (continuous_sharpFrontProfile hn)).mul
      (continuous_const.sub ((continuous_sharpFrontProfile hn).pow n))
  have hlim := hcont.tendsto 0
  simp only [sharpFrontProfile_zero_apply, mul_zero, zero_mul] at hlim
  simpa only [← sharpFrontProfile_flux_eq hn] using hlim

private lemma zpow_pred_mul_zpow_one_sub {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    u ^ (n - 1) * u ^ ((1 : ℤ) - n) = 1 := by
  rw [← zpow_natCast u (n - 1), ← zpow_add₀ hu]
  have hexp : ((n - 1 : ℕ) : ℤ) + ((1 : ℤ) - n) = 0 := by omega
  rw [hexp, zpow_zero]

/-- For $n \ge 1$, $(U, V)$ with $V(\eta) = -c_{\min}(1 - U(\eta)^n)$ solves the singular
first-order travelling-wave system on $(-\infty, 0)$. -/
theorem isSingularODESolOn_sharpFrontProfile_Iio {n : ℕ} (hn : 1 ≤ n) :
    IsSingularODESolOn n (minWaveSpeed n) (sharpFrontProfile n)
      (fun η ↦ -minWaveSpeed n * (1 - sharpFrontProfile n η ^ n)) (Iio 0) := by
  rw [isSingularODESolOn_def]
  refine ⟨fun η hη ↦ (sharpFrontProfile_pos_iff hn).mpr hη, fun η hη ↦
    (hasDerivAt_sharpFrontProfile_of_neg hn hη).hasDerivWithinAt.congr_deriv (by ring),
    fun η hη ↦ ?_⟩
  have hpos : 0 < sharpFrontProfile n η := (sharpFrontProfile_pos_iff hn).mpr hη
  have hUn : HasDerivAt (fun s ↦ sharpFrontProfile n s ^ n)
      ((n : ℝ) * (-minWaveSpeed n * (1 - sharpFrontProfile n η ^ n))) η := by
    refine ((hasDerivAt_sharpFrontProfile_of_neg hn hη).fun_pow n).congr_deriv ?_
    rw [show (n : ℝ) * sharpFrontProfile n η ^ (n - 1) *
        (-minWaveSpeed n * sharpFrontProfile n η ^ ((1 : ℤ) - n) *
          (1 - sharpFrontProfile n η ^ n)) =
      (n : ℝ) * (sharpFrontProfile n η ^ (n - 1) * sharpFrontProfile n η ^ ((1 : ℤ) - n)) *
        (-minWaveSpeed n * (1 - sharpFrontProfile n η ^ n)) by ring,
      zpow_pred_mul_zpow_one_sub hpos.ne' hn, mul_one]
  refine ⟨_, (hUn.const_sub 1 |>.const_mul (-minWaveSpeed n)).hasDerivWithinAt, ?_⟩
  linear_combination -sharpFrontProfile n η ^ n * (1 - sharpFrontProfile n η ^ n) *
    one_add_mul_minWaveSpeed_sq n

/-- Pointwise satisfaction of the travelling-wave ODE
$-c_{\min} U'(\eta) = (U^n U')'(\eta) + U(\eta)(1 - U(\eta)^n)$ at every non-interface point
$\eta \ne 0$ for $n \ge 1$. -/
theorem sharpFrontProfile_ode_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ≠ 0) :
    -minWaveSpeed n * deriv (sharpFrontProfile n) η =
      deriv (fun s ↦ sharpFrontProfile n s ^ n * deriv (sharpFrontProfile n) s) η +
        sharpFrontProfile n η * (1 - sharpFrontProfile n η ^ n) := by
  rcases lt_or_gt_of_ne hη with hneg | hpos
  · exact ((isSingularODESolOn_iff_of_isOpen hn isOpen_Iio).mp
      (isSingularODESolOn_sharpFrontProfile_Iio hn)).2.2.2 η hneg
  · have hflux0 : (fun s ↦ sharpFrontProfile n s ^ n * deriv (sharpFrontProfile n) s) =ᶠ[𝓝 η]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      simp [sharpFrontProfile_of_nonneg n (le_of_lt hs), zero_pow (by omega : n ≠ 0)]
    rw [deriv_sharpFrontProfile_of_pos n hpos, hflux0.deriv_eq, deriv_const,
      sharpFrontProfile_of_nonneg n hpos.le]; ring

/-! ### 3. Exact $\varepsilon = 0$ Heteroclinic Orbit in $(U, W)$ and $(U, V)$ Phase Space -/

/-- Explicit $\xi$-parameterized sharp-front heteroclinic curve
$\gamma(\xi) = ((1 + e^{n c_{\min} \xi})^{-1/n}, c_{\min} (1 + e^{n c_{\min} \xi})^{-1})$
on the invariant curve $W = c_{\min} U^n$ of `pertPhaseField2D n 0`. -/
noncomputable def sharpHeteroclinicUW (n : ℕ) (ξ : ℝ) : ℝ × ℝ :=
  let u := (1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ))
  (u, minWaveSpeed n * u ^ n)

/-- Definitional unfolding of `sharpHeteroclinicUW`. -/
theorem sharpHeteroclinicUW_def (n : ℕ) (ξ : ℝ) :
    sharpHeteroclinicUW n ξ =
      ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ)),
        minWaveSpeed n *
          ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ))) ^ n) := rfl

@[simp, grind =] theorem sharpHeteroclinicUW_apply (n : ℕ) (ξ : ℝ) :
    sharpHeteroclinicUW n ξ =
      ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ)),
        minWaveSpeed n *
          ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ))) ^ n) := rfl

/-- Graph relation $W(\xi) = c_{\min} U(\xi)^n$ along `sharpHeteroclinicUW n`. -/
theorem sharpHeteroclinicUW_snd_eq (n : ℕ) (ξ : ℝ) :
    (sharpHeteroclinicUW n ξ).2 = minWaveSpeed n * (sharpHeteroclinicUW n ξ).1 ^ n := rfl

private lemma sharpHeteroclinicUW_fst_pow {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    (sharpHeteroclinicUW n ξ).1 ^ n =
      (1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ))⁻¹ := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase : 0 < 1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ) := by positivity
  rw [sharpHeteroclinicUW_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
  have hexp : -1 / (n : ℝ) * (n : ℝ) = -1 := by field_simp [hnr]
  rw [hexp, Real.rpow_neg_one]

/-- Strict $(0, 1)$ bounds $0 < U(\xi) < 1$ along `sharpHeteroclinicUW n` for $n \ge 1$. -/
theorem sharpHeteroclinicUW_fst_bounds {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    0 < (sharpHeteroclinicUW n ξ).1 ∧ (sharpHeteroclinicUW n ξ).1 < 1 := by
  rw [sharpHeteroclinicUW_def]
  have hgt1 : 1 < 1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ) := by
    linarith [Real.exp_pos ((n : ℝ) * minWaveSpeed n * ξ)]
  have hneg : -1 / (n : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hn)
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hgt1 hneg⟩

/-- For $n \ge 1$, `sharpHeteroclinicUW n` is a global integral curve of `pertPhaseField2D n 0`. -/
theorem isIntegralCurve_sharpHeteroclinicUW {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (sharpHeteroclinicUW n) (fun _ ↦ pertPhaseField2D n 0) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro ξ
  let E : ℝ := Real.exp ((n : ℝ) * minWaveSpeed n * ξ)
  have h1E : 0 < 1 + E := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * minWaveSpeed n * s)
      ((n : ℝ) * minWaveSpeed n) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul ((n : ℝ) * minWaveSpeed n)
  have h_inner : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp ((n : ℝ) * minWaveSpeed n * s))
      ((n : ℝ) * minWaveSpeed n * E) ξ := by
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using
      ((Real.hasDerivAt_exp _).scomp ξ hlin).const_add 1
  have hu : HasDerivAt (fun s ↦ (sharpHeteroclinicUW n s).1)
      ((sharpHeteroclinicUW n ξ).1 * ((sharpHeteroclinicUW n ξ).2 - minWaveSpeed n)) ξ := by
    refine (h_inner.rpow_const (p := -1 / (n : ℝ)) (Or.inl h1E.ne')).congr_deriv ?_
    have hrpow : (1 + E) ^ (-1 / (n : ℝ) - 1) = (sharpHeteroclinicUW n ξ).1 * (1 + E)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add h1E, Real.rpow_neg_one, sharpHeteroclinicUW_def]
    rw [hrpow, sharpHeteroclinicUW_snd_eq, sharpHeteroclinicUW_fst_pow hn]
    change (n : ℝ) * minWaveSpeed n * E * (-1 / (n : ℝ)) *
        ((sharpHeteroclinicUW n ξ).1 * (1 + E)⁻¹) =
      (sharpHeteroclinicUW n ξ).1 * (minWaveSpeed n * (1 + E)⁻¹ - minWaveSpeed n)
    field_simp [hnr, h1E.ne']; ring
  have hw : HasDerivAt (fun s ↦ (sharpHeteroclinicUW n s).2)
      ((pertPhaseField2D n 0 (sharpHeteroclinicUW n ξ)).2) ξ := by
    refine ((hu.fun_pow n).const_mul (minWaveSpeed n)).congr_deriv ?_
    have hpow_succ : (sharpHeteroclinicUW n ξ).1 ^ (n - 1) * (sharpHeteroclinicUW n ξ).1 =
        (sharpHeteroclinicUW n ξ).1 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hsq := one_add_mul_minWaveSpeed_sq n
    rw [pertPhaseField2D_def, sharpHeteroclinicUW_snd_eq]
    calc
      minWaveSpeed n * ((n : ℝ) * (sharpHeteroclinicUW n ξ).1 ^ (n - 1) *
          ((sharpHeteroclinicUW n ξ).1 *
            (minWaveSpeed n * (sharpHeteroclinicUW n ξ).1 ^ n - minWaveSpeed n)))
          = (n : ℝ) * minWaveSpeed n ^ 2 *
              ((sharpHeteroclinicUW n ξ).1 ^ (n - 1) * (sharpHeteroclinicUW n ξ).1) *
              ((sharpHeteroclinicUW n ξ).1 ^ n - 1) := by ring
      _ = (n : ℝ) * minWaveSpeed n ^ 2 * (sharpHeteroclinicUW n ξ).1 ^ n *
            ((sharpHeteroclinicUW n ξ).1 ^ n - 1) := by rw [hpow_succ]
      _ = minWaveSpeed n * 0 + (minWaveSpeed n - 0) *
            (minWaveSpeed n * (sharpHeteroclinicUW n ξ).1 ^ n) -
            (minWaveSpeed n * (sharpHeteroclinicUW n ξ).1 ^ n) ^ 2 -
            (sharpHeteroclinicUW n ξ).1 ^ n * (1 - (sharpHeteroclinicUW n ξ).1 ^ n) := by
          linear_combination
            (sharpHeteroclinicUW n ξ).1 ^ n * ((sharpHeteroclinicUW n ξ).1 ^ n - 1) * hsq
  exact (hu.prodMk hw).congr_deriv (by ext <;> simp)

/-- Backward asymptotic limit $\lim_{\xi \to -\infty} \gamma(\xi) = Q^- = (1, c_{\min})$ of
`sharpHeteroclinicUW n` ($n \ge 1$). -/
theorem tendsto_sharpHeteroclinicUW_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (sharpHeteroclinicUW n) atBot (𝓝 (equilQMinus n)) := by
  have hexp : Tendsto (fun ξ : ℝ ↦ 1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot (mul_minWaveSpeed_pos hn) tendsto_id))
  have hu : Tendsto (fun ξ ↦ (sharpHeteroclinicUW n ξ).1) atBot (𝓝 1) := by
    simpa [Function.comp_def, sharpHeteroclinicUW_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) (-1 / (n : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hexp
  have hw : Tendsto (fun ξ ↦ (sharpHeteroclinicUW n ξ).2) atBot (𝓝 (minWaveSpeed n)) := by
    simpa [sharpHeteroclinicUW_snd_eq] using tendsto_const_nhds.mul (hu.pow n)
  rw [equilQMinus_def]; exact hu.prodMk_nhds hw

/-- Forward asymptotic limit $\lim_{\xi \to +\infty} \gamma(\xi) = Q^0(0) = (0, 0)$ of
`sharpHeteroclinicUW n` ($n \ge 1$). -/
theorem tendsto_sharpHeteroclinicUW_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (sharpHeteroclinicUW n) atTop (𝓝 (equilQZero 0)) := by
  have hexp : Tendsto (fun ξ : ℝ ↦ 1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (mul_minWaveSpeed_pos hn) tendsto_id))
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hu : Tendsto (fun ξ ↦ (sharpHeteroclinicUW n ξ).1) atTop (𝓝 0) := by
    simpa [Function.comp_def, sharpHeteroclinicUW_def, neg_div] using
      (tendsto_rpow_neg_atTop hpos).comp hexp
  have hw : Tendsto (fun ξ ↦ (sharpHeteroclinicUW n ξ).2) atTop (𝓝 0) := by
    simpa [sharpHeteroclinicUW_snd_eq, zero_pow (by omega : n ≠ 0)] using
      tendsto_const_nhds.mul (hu.pow n)
  rw [equilQZero_def, neg_zero]; exact hu.prodMk_nhds hw

/-- Unshifted $(U, V)$-space sharp-front heteroclinic curve
$\gamma_{UV}(\xi) = (U(\xi), -c_{\min}(1 - U(\xi)^n))$ of `desingPhaseField n (minWaveSpeed n)`. -/
noncomputable def sharpHeteroclinicUV (n : ℕ) (ξ : ℝ) : ℝ × ℝ :=
  ((sharpHeteroclinicUW n ξ).1, (sharpHeteroclinicUW n ξ).2 - minWaveSpeed n)

/-- Definitional unfolding of `sharpHeteroclinicUV`. -/
theorem sharpHeteroclinicUV_def (n : ℕ) (ξ : ℝ) :
    sharpHeteroclinicUV n ξ =
      ((sharpHeteroclinicUW n ξ).1, (sharpHeteroclinicUW n ξ).2 - minWaveSpeed n) := rfl

@[simp, grind =] theorem sharpHeteroclinicUV_apply (n : ℕ) (ξ : ℝ) :
    sharpHeteroclinicUV n ξ =
      ((sharpHeteroclinicUW n ξ).1, (sharpHeteroclinicUW n ξ).2 - minWaveSpeed n) := rfl

/-- Graph relation $V(\xi) = -c_{\min}(1 - U(\xi)^n)$ along `sharpHeteroclinicUV n`. -/
theorem sharpHeteroclinicUV_snd_eq (n : ℕ) (ξ : ℝ) :
    (sharpHeteroclinicUV n ξ).2 =
      -minWaveSpeed n * (1 - (sharpHeteroclinicUV n ξ).1 ^ n) := by
  rw [sharpHeteroclinicUV_def, sharpHeteroclinicUW_snd_eq]; ring

/-- For $n \ge 1$, `sharpHeteroclinicUV n` is a global integral curve of
`desingPhaseField n (minWaveSpeed n)`. -/
theorem isIntegralCurve_sharpHeteroclinicUV {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (sharpHeteroclinicUV n) (fun _ ↦ desingPhaseField n (minWaveSpeed n)) := by
  intro ξ
  have hUW := isIntegralCurve_sharpHeteroclinicUW hn ξ
  have hu : HasDerivAt (fun s ↦ (sharpHeteroclinicUV n s).1)
      ((pertPhaseField2D n 0 (sharpHeteroclinicUW n ξ)).1) ξ := by
    simpa [sharpHeteroclinicUV_def] using hUW.hasFDerivAt.fst.hasDerivAt
  have hv : HasDerivAt (fun s ↦ (sharpHeteroclinicUV n s).2)
      ((pertPhaseField2D n 0 (sharpHeteroclinicUW n ξ)).2) ξ := by
    simpa [sharpHeteroclinicUV_def] using
      (hUW.hasFDerivAt.snd.hasDerivAt).sub_const (minWaveSpeed n)
  refine (hu.prodMk hv).congr_deriv ?_
  have hpair : sharpHeteroclinicUW n ξ =
      ((sharpHeteroclinicUV n ξ).1, (sharpHeteroclinicUV n ξ).2 + minWaveSpeed n) := by
    ext <;> simp
  change pertPhaseField2D n 0 (sharpHeteroclinicUW n ξ) =
    desingPhaseField n (minWaveSpeed n) (sharpHeteroclinicUV n ξ)
  rw [hpair, pertPhaseField2D_shift, pertWaveSpeed_zero, Prod.mk.eta]

/-- Backward asymptotic limit $\lim_{\xi \to -\infty} \gamma_{UV}(\xi) = (1, 0)$ ($n \ge 1$). -/
theorem tendsto_sharpHeteroclinicUV_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (sharpHeteroclinicUV n) atBot (𝓝 (1, 0)) := by
  have hUW := tendsto_sharpHeteroclinicUW_atBot hn
  have hw : Tendsto (fun ξ ↦ (sharpHeteroclinicUW n ξ).2) atBot (𝓝 (minWaveSpeed n)) := by
    simpa [Function.comp_def, equilQMinus_def] using
      (continuous_snd.tendsto (equilQMinus n)).comp hUW
  exact (by simpa [Function.comp_def, equilQMinus_def] using
    (continuous_fst.tendsto (equilQMinus n)).comp hUW :
    Tendsto (fun ξ ↦ (sharpHeteroclinicUV n ξ).1) atBot (𝓝 1)).prodMk_nhds
    (by simpa [sharpHeteroclinicUV_def] using hw.sub_const (minWaveSpeed n))

/-- Forward asymptotic limit $\lim_{\xi \to +\infty} \gamma_{UV}(\xi) = (0, -c_{\min})$
($n \ge 1$). -/
theorem tendsto_sharpHeteroclinicUV_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (sharpHeteroclinicUV n) atTop (𝓝 (0, -minWaveSpeed n)) := by
  have hUW := tendsto_sharpHeteroclinicUW_atTop hn
  have hw : Tendsto (fun ξ ↦ (sharpHeteroclinicUW n ξ).2) atTop (𝓝 0) := by
    simpa [Function.comp_def, equilQZero_def] using (continuous_snd.tendsto (equilQZero 0)).comp hUW
  exact (by simpa [Function.comp_def, equilQZero_def] using
    (continuous_fst.tendsto (equilQZero 0)).comp hUW :
    Tendsto (fun ξ ↦ (sharpHeteroclinicUV n ξ).1) atTop (𝓝 0)).prodMk_nhds
    (by simpa [sharpHeteroclinicUV_def] using hw.sub_const (minWaveSpeed n))

/-! ### 4. Complete Leading-Edge Regularity Dichotomy ($n = 1$ vs. $n \ge 2$) -/

private lemma dist_one_sub_exp_min_le {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    dist (1 - Real.exp (k * min 0 x)) (1 - Real.exp (k * min 0 y)) ≤ k * dist x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  have hab : min 0 x ≤ min 0 y := min_le_min_left 0 hxy
  have hdiff_le : min 0 y - min 0 x ≤ y - x := by
    rcases le_total 0 x with hx0 | hx0
    · rw [min_eq_left hx0, min_eq_left (hx0.trans hxy), sub_zero]; linarith
    · rw [min_eq_right hx0]; linarith [min_le_right 0 y]
  have hexp_le : Real.exp (k * min 0 x) ≤ Real.exp (k * min 0 y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hk)
  have hexpb_le_one : Real.exp (k * min 0 y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk (min_le_left 0 y))
  have h1_sub_nonneg : 0 ≤ 1 - Real.exp (k * (min 0 x - min 0 y)) := by
    have hle : k * (min 0 x - min 0 y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hab)
    linarith [Real.exp_le_one_iff.mpr hle]
  have h1_sub_le : 1 - Real.exp (k * (min 0 x - min 0 y)) ≤ k * (min 0 y - min 0 x) := by
    linarith [Real.add_one_le_exp (k * (min 0 x - min 0 y))]
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
    show (1 - Real.exp (k * min 0 x)) - (1 - Real.exp (k * min 0 y)) =
      Real.exp (k * min 0 y) - Real.exp (k * min 0 x) by ring,
    abs_of_nonneg (sub_nonneg.mpr hexp_le)]
  calc
    Real.exp (k * min 0 y) - Real.exp (k * min 0 x)
        = Real.exp (k * min 0 y) * (1 - Real.exp (k * (min 0 x - min 0 y))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * (k * (min 0 y - min 0 x)) :=
          mul_le_mul hexpb_le_one h1_sub_le h1_sub_nonneg zero_le_one
    _ ≤ k * (y - x) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hdiff_le hk

/-- Exact global Lipschitz continuity of `sharpFrontProfile 1` on $\mathbb{R}$ with sharp Lipschitz
constant $\frac{1}{\sqrt{2}}$. -/
theorem lipschitzWith_sharpFrontProfile_one_exact :
    LipschitzWith (⟨1 / √2, by positivity⟩ : ℝ≥0) (sharpFrontProfile 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hk : (1 : ℝ) * minWaveSpeed 1 = 1 / √2 := by rw [minWaveSpeed_def]; norm_num
  rw [sharpFrontProfile_eq_rpow_min le_rfl x, sharpFrontProfile_eq_rpow_min le_rfl y,
    Nat.cast_one, div_one, Real.rpow_one, Real.rpow_one, hk]
  exact dist_one_sub_exp_min_le (by positivity) x y

/-- Global $1$-Lipschitz ($C^{0,1}$) regularity of `sharpFrontProfile 1` on $\mathbb{R}$. -/
theorem lipschitzWith_sharpFrontProfile_one : LipschitzWith 1 (sharpFrontProfile 1) := by
  refine lipschitzWith_sharpFrontProfile_one_exact.weaken ?_
  change (1 / √2 : ℝ) ≤ 1
  exact div_le_one_of_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    (by positivity)

/-- Left-hand derivative limit $\lim_{\eta \to 0^-} U'(\eta) = -\frac{1}{\sqrt{2}}$ of the
Newman–Aronson front `sharpFrontProfile 1`. -/
theorem tendsto_deriv_sharpFrontProfile_one_nhdsLT :
    Tendsto (deriv (sharpFrontProfile 1)) (𝓝[<] 0) (𝓝 (-1 / √2)) := by
  have hcont : Continuous (fun η : ℝ ↦ -1 / √2 * Real.exp (1 / √2 * η)) := by fun_prop
  have hlim : Tendsto (fun η : ℝ ↦ -1 / √2 * Real.exp (1 / √2 * η)) (𝓝[<] 0) (𝓝 (-1 / √2)) := by
    have h0 := hcont.tendsto 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
  rw [deriv_sharpFrontProfile_of_neg le_rfl hη, sharpFrontProfile_pow le_rfl η,
    ite_eq_left_iff.mpr fun h ↦ absurd hη h, minWaveSpeed_def]
  norm_num; ring

/-- Right-hand derivative limit $\lim_{\eta \to 0^+} U'(\eta) = 0$ of `sharpFrontProfile 1`. -/
theorem tendsto_deriv_sharpFrontProfile_one_nhdsGT :
    Tendsto (deriv (sharpFrontProfile 1)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (deriv_sharpFrontProfile_of_pos 1 hη).symm

/-- Unbounded negative gradient $\lim_{\eta \to 0^-} U'(\eta) = -\infty$ at the leading edge of
`sharpFrontProfile n` for every $n \ge 2$. -/
theorem tendsto_deriv_sharpFrontProfile_nhdsLT_atBot {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (deriv (sharpFrontProfile n)) (𝓝[<] 0) atBot := by
  have hn1 : 1 ≤ n := by omega
  have hpow_pos : ∀ η : ℝ, η < 0 → 0 < sharpFrontProfile n η ^ (n - 1) := fun η hη ↦
    pow_pos ((sharpFrontProfile_pos_iff hn1).mpr hη) _
  have hpow_zero : Tendsto (fun η ↦ sharpFrontProfile n η ^ (n - 1)) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by
      simpa [sharpFrontProfile_zero_apply, zero_pow (by omega : n - 1 ≠ 0)] using
        ((continuous_sharpFrontProfile hn1).tendsto 0).pow (n - 1) :
      Tendsto (fun η ↦ sharpFrontProfile n η ^ (n - 1)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with η hη using hpow_pos η hη⟩
  have hinv_top : Tendsto (fun η ↦ (sharpFrontProfile n η ^ (n - 1))⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_zero
  have hfactor : Tendsto (fun η ↦ -minWaveSpeed n * (1 - sharpFrontProfile n η ^ n)) (𝓝[<] 0)
      (𝓝 (-minWaveSpeed n)) := by
    have hc : Continuous (fun η ↦ -minWaveSpeed n * (1 - sharpFrontProfile n η ^ n)) :=
      continuous_const.mul (continuous_const.sub ((continuous_sharpFrontProfile hn1).pow n))
    have h0 := hc.tendsto 0
    simp only [sharpFrontProfile_zero_apply, zero_pow (by omega : n ≠ 0), sub_zero, mul_one] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_le : ∀ᶠ η in 𝓝[<] 0, deriv (sharpFrontProfile n) η ≤
      (-minWaveSpeed n / 2) * (sharpFrontProfile n η ^ (n - 1))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, hfactor.eventually
      (gt_mem_nhds (by linarith [minWaveSpeed_pos n] : -minWaveSpeed n < -minWaveSpeed n / 2))]
      with η (hη : η < 0) hfac
    rw [deriv_sharpFrontProfile_of_neg hn1 hη,
      show (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      show -minWaveSpeed n * (sharpFrontProfile n η ^ (n - 1))⁻¹ * (1 - sharpFrontProfile n η ^ n) =
        (-minWaveSpeed n * (1 - sharpFrontProfile n η ^ n)) *
          (sharpFrontProfile n η ^ (n - 1))⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right hfac.le (inv_nonneg.mpr (hpow_pos η hη).le)
  exact tendsto_atBot_mono' _ hev_le
    (Tendsto.const_mul_atTop_of_neg (by linarith [minWaveSpeed_pos n]) hinv_top)

private lemma not_differentiableAt_of_deriv_le_neg {f : ℝ → ℝ} {η₀ m : ℝ}
    (hnonneg : ∀ x, 0 ≤ f x) (hzero : f η₀ = 0) (hm : m < 0)
    (hdiff_left : ∀ᶠ x in 𝓝[<] η₀, DifferentiableAt ℝ f x ∧ deriv f x ≤ m) :
    ¬ DifferentiableAt ℝ f η₀ := by
  intro hd
  have hmin : IsLocalMin f η₀ := Filter.Eventually.of_forall fun x ↦ by rw [hzero]; exact hnonneg x
  have hd0 : HasDerivAt f 0 η₀ := by have h := hd.hasDerivAt; rwa [hmin.deriv_eq_zero] at h
  rcases Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hdiff_left) with ⟨r, hr_pos, hr⟩
  have hslope_lt : ∀ᶠ x in 𝓝[<] η₀, m / 2 < slope f η₀ x :=
    ((hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono η₀ fun _ hx ↦ ne_of_lt hx)).eventually (lt_mem_nhds (by linarith))
  have hmem : ∀ᶠ x in 𝓝[<] η₀, x ∈ Ioo (η₀ - r) η₀ := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨x, hx_Ioo, hx_slope⟩ := (hmem.and hslope_lt).exists
  have hsub : ∀ y ∈ Ioo x η₀, DifferentiableAt ℝ f y ∧ deriv f y ≤ m := fun y hy ↦ by
    refine hr (Metric.mem_ball.mpr ?_) hy.2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]; linarith [hx_Ioo.1, hy.1]
  have hcont_Icc : ContinuousOn f (Icc x η₀) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · exact hd.continuousAt.continuousWithinAt
    · refine (hr (Metric.mem_ball.mpr ?_) hy_lt).1.continuousAt.continuousWithinAt
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]; linarith [hx_Ioo.1, hy.1]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hx_Ioo.2 hcont_Icc
    (fun y hy ↦ (hsub y hy).1.differentiableWithinAt)
  have hle_m : deriv f c ≤ m := (hsub c hc_mem).2
  have hsl_eq : slope f η₀ x = (f η₀ - f x) / (η₀ - x) := by rw [slope_comm, slope_def_field]
  linarith [hc_eq, hx_slope, hsl_eq, hle_m]

/-- Non-differentiability of `sharpFrontProfile n` at the interface $\eta = 0$ for all $n \ge 1$. -/
theorem not_differentiableAt_sharpFrontProfile_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ DifferentiableAt ℝ (sharpFrontProfile n) 0 := by
  have hd_left : ∀ᶠ x in 𝓝[<] (0 : ℝ), DifferentiableAt ℝ (sharpFrontProfile n) x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    exact (hasDerivAt_sharpFrontProfile_of_neg hn hx).differentiableAt
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hm_neg : (-1 : ℝ) / (2 * √2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hlt : -1 / √2 < -1 / (2 * √2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hlim := tendsto_deriv_sharpFrontProfile_one_nhdsLT.eventually (gt_mem_nhds hlt)
    refine not_differentiableAt_of_deriv_le_neg (sharpFrontProfile_nonneg 1)
      (sharpFrontProfile_zero_apply 1) hm_neg ?_
    filter_upwards [hd_left, hlim] with x hx1 hx2 using ⟨hx1, hx2.le⟩
  · have hlim := (tendsto_deriv_sharpFrontProfile_nhdsLT_atBot hn2).eventually
      (eventually_le_atBot (-1 : ℝ))
    refine not_differentiableAt_of_deriv_le_neg (sharpFrontProfile_nonneg n)
      (sharpFrontProfile_zero_apply n) (m := -1) (by norm_num) ?_
    filter_upwards [hd_left, hlim] with x hx1 hx2 using ⟨hx1, hx2⟩

/-- Non-differentiability of the Newman–Aronson front `sharpFrontProfile 1` at $\eta = 0$. -/
theorem not_differentiableAt_sharpFrontProfile_one_zero :
    ¬ DifferentiableAt ℝ (sharpFrontProfile 1) 0 :=
  not_differentiableAt_sharpFrontProfile_zero le_rfl

private lemma add_pow_ge_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n + y ^ n ≤ (x + y) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp
    · calc
        x ^ (k + 2) + y ^ (k + 2)
            ≤ x ^ (k + 2) + y ^ (k + 2) + (x ^ (k + 1) * y + y ^ (k + 1) * x) :=
              le_add_of_nonneg_right (by positivity)
        _ = (x ^ (k + 1) + y ^ (k + 1)) * (x + y) := by ring
        _ ≤ (x + y) ^ (k + 1) * (x + y) :=
              mul_le_mul_of_nonneg_right (ih (by omega)) (add_nonneg hx hy)
        _ = (x + y) ^ (k + 2) := (pow_succ (x + y) (k + 1)).symm

private lemma rpow_inv_nat_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    b ^ (1 / (n : ℝ)) - a ^ (1 / (n : ℝ)) ≤ (b - a) ^ (1 / (n : ℝ)) := by
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hb : 0 ≤ b := ha.trans hab
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow_pow : ∀ t : ℝ, 0 ≤ t → (t ^ (1 / (n : ℝ))) ^ n = t := fun t ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div_mul_cancel hnr, Real.rpow_one]
  have hpow : (b ^ (1 / (n : ℝ))) ^ n ≤
      (a ^ (1 / (n : ℝ)) + (b - a) ^ (1 / (n : ℝ))) ^ n := by
    calc
      (b ^ (1 / (n : ℝ))) ^ n = a + (b - a) := by rw [hrpow_pow b hb]; ring
      _ = (a ^ (1 / (n : ℝ))) ^ n + ((b - a) ^ (1 / (n : ℝ))) ^ n := by
            rw [hrpow_pow a ha, hrpow_pow (b - a) hsub]
      _ ≤ (a ^ (1 / (n : ℝ)) + (b - a) ^ (1 / (n : ℝ))) ^ n :=
            add_pow_ge_add_pow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hsub _) hn
  linarith [le_of_pow_le_pow_left₀ (by omega : n ≠ 0)
    (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hsub _)) hpow]

/-- Global $C^{0, 1/n}$ Hölder continuity of `sharpFrontProfile n` on $\mathbb{R}$ ($n \ge 1$) with
sharp Hölder constant $(n c_{\min})^{1/n}$. -/
theorem holderWith_sharpFrontProfile {n : ℕ} (hn : 1 ≤ n) :
    HolderWith
      (⟨((n : ℝ) * minWaveSpeed n) ^ (1 / (n : ℝ)),
        Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) (minWaveSpeed_pos n).le) _⟩ : ℝ≥0)
      (1 / (n : ℝ≥0)) (sharpFrontProfile n) := by
  intro x y
  let k : ℝ := (n : ℝ) * minWaveSpeed n
  have hk : 0 ≤ k := (mul_minWaveSpeed_pos hn).le
  let g : ℝ → ℝ := fun s ↦ 1 - Real.exp (k * min 0 s)
  have hg_nonneg : ∀ s, 0 ≤ g s := fun s ↦ by
    have hle : k * min 0 s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk (min_le_left 0 s)
    linarith [Real.exp_le_one_iff.mpr hle]
  have hrpow_sub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      dist (a ^ (1 / (n : ℝ))) (b ^ (1 / (n : ℝ))) ≤ dist a b ^ (1 / (n : ℝ)) := by
    intro a b ha hb
    rcases le_total a b with hle | hle
    · rw [dist_comm (a ^ _), dist_comm a, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hle (by positivity))),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact rpow_inv_nat_sub_le ha hle hn
    · rw [Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hle (by positivity))),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact rpow_inv_nat_sub_le hb hle hn
  have hdist_rpow : dist (sharpFrontProfile n x) (sharpFrontProfile n y) ≤
      k ^ (1 / (n : ℝ)) * dist x y ^ (1 / (n : ℝ)) := by
    rw [sharpFrontProfile_eq_rpow_min hn x, sharpFrontProfile_eq_rpow_min hn y]
    exact (hrpow_sub (g x) (g y) (hg_nonneg x) (hg_nonneg y)).trans
      ((Real.rpow_le_rpow dist_nonneg (dist_one_sub_exp_min_le hk x y) (by positivity)).trans_eq
        (Real.mul_rpow hk dist_nonneg))
  let C : ℝ≥0 := ⟨k ^ (1 / (n : ℝ)), Real.rpow_nonneg hk _⟩
  rw [edist_dist, edist_dist, show ((1 / (n : ℝ≥0) : ℝ≥0) : ℝ) = 1 / (n : ℝ) by simp]
  calc
    ENNReal.ofReal (dist (sharpFrontProfile n x) (sharpFrontProfile n y))
        ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (1 / (n : ℝ))) := ENNReal.ofReal_le_ofReal hdist_rpow
    _ = ENNReal.ofReal (C : ℝ) * ENNReal.ofReal (dist x y ^ (1 / (n : ℝ))) := ENNReal.ofReal_mul C.2
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (1 / (n : ℝ)) := by
          rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]

/-- Global $\frac{1}{n}$-Hölder membership `MemHolder` of `sharpFrontProfile n` on $\mathbb{R}$ for
$n \ge 1$. -/
theorem memHolder_sharpFrontProfile {n : ℕ} (hn : 1 ≤ n) :
    MemHolder (1 / (n : ℝ≥0)) (sharpFrontProfile n) :=
  (holderWith_sharpFrontProfile hn).memHolder

/-! ### 5. Minimal-Speed Uniqueness and Non-Existence of Smooth Fronts at $\varepsilon = 0$ -/

private lemma antitone_bounds_of_tendsto {U : ℝ → ℝ} (hanti : Antitone U)
    (hbot : Tendsto U atBot (𝓝 1)) (htop : Tendsto U atTop (𝓝 0)) (η : ℝ) :
    0 ≤ U η ∧ U η ≤ 1 := by
  refine ⟨by by_contra! h; obtain ⟨t, ht1, ht2⟩ := ((htop.eventually (lt_mem_nhds h)).and
    (eventually_ge_atTop η)).exists; linarith [hanti ht2],
    by by_contra! h; obtain ⟨t, ht1, ht2⟩ := ((hbot.eventually (gt_mem_nhds h)).and
    (eventually_le_atBot η)).exists; linarith [hanti ht2]⟩

private lemma hasDerivAt_sharpDefect_on_pos {n : ℕ} (hn : 1 ≤ n) {U : ℝ → ℝ}
    (hcont : Continuous U) (hc2 : ContDiffOn ℝ 2 U {η | 0 < U η})
    (hode : ∀ η : ℝ, 0 < U η → -minWaveSpeed n * deriv U η =
      deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n))
    {η : ℝ} (hη : 0 < U η) :
    let Φ := fun s ↦ U s ^ (n - 1) * deriv U s + minWaveSpeed n * (1 - U s ^ n)
    HasDerivAt Φ
      ((Φ η * (minWaveSpeed n * (1 - (2 + (n : ℝ)) * U η ^ n) - Φ η)) / U η ^ n) η := by
  intro Φ
  let s : Set ℝ := {x | 0 < U x}
  have hs_open : IsOpen s := isOpen_lt continuous_const hcont
  let V : ℝ → ℝ := fun x ↦ U x ^ (n - 1) * deriv U x
  obtain ⟨-, hU_d, hV_d⟩ := isSingularODESolOn_def n (minWaveSpeed n) U V s |>.mp
    ((isSingularODESolOn_iff_of_isOpen hn hs_open).mpr ⟨fun _ h ↦ h, hc2, fun _ _ ↦ rfl, hode⟩)
  have hU_at : HasDerivAt U (U η ^ ((1 : ℤ) - n) * V η) η :=
    (hU_d η hη).hasDerivAt (hs_open.mem_nhds hη)
  obtain ⟨v', hv'_within, hv'_eq⟩ := hV_d η hη
  have hUn_at : HasDerivAt (fun x ↦ U x ^ n) ((n : ℝ) * V η) η :=
    (hU_at.fun_pow n).congr_deriv (by
      rw [show (n : ℝ) * U η ^ (n - 1) * (U η ^ ((1 : ℤ) - n) * V η) =
        (n : ℝ) * (U η ^ (n - 1) * U η ^ ((1 : ℤ) - n)) * V η by ring,
        zpow_pred_mul_zpow_one_sub hη.ne' hn, mul_one])
  have hΦ_at : HasDerivAt Φ (v' - minWaveSpeed n * ((n : ℝ) * V η)) η := by
    convert (hv'_within.hasDerivAt (hs_open.mem_nhds hη)).add
      ((hUn_at.const_sub 1).const_mul (minWaveSpeed n)) using 1; ring
  refine hΦ_at.congr_deriv ?_
  rw [eq_div_iff (pow_ne_zero n hη.ne')]
  have hsq := one_add_mul_minWaveSpeed_sq n
  change (v' - minWaveSpeed n * ((n : ℝ) * V η)) * U η ^ n =
    (V η + minWaveSpeed n * (1 - U η ^ n)) *
      (minWaveSpeed n * (1 - (2 + (n : ℝ)) * U η ^ n) -
        (V η + minWaveSpeed n * (1 - U η ^ n)))
  linear_combination hv'_eq + U η ^ n * (1 - U η ^ n) * hsq

/-- Lyapunov dissipation of $\Phi^2$ near $-\infty$: on any ray $(-\infty, M_0]$ where
$U(\eta)^n > \frac{2}{2 + n}$, the sharp-front defect $\Phi$ vanishes identically. -/
private lemma sharpDefect_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n) {U : ℝ → ℝ}
    (hcont : Continuous U) (hanti : Antitone U)
    (hbot : Tendsto U atBot (𝓝 1)) (htop : Tendsto U atTop (𝓝 0))
    (hc2 : ContDiffOn ℝ 2 U {η | 0 < U η})
    (hode : ∀ η : ℝ, 0 < U η → -minWaveSpeed n * deriv U η =
      deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n))
    {M₀ : ℝ} (hM₀ : ∀ b ≤ M₀, 2 / (2 + (n : ℝ)) < U b ^ n) {x : ℝ} (hxM₀ : x ≤ M₀) :
    U x ^ (n - 1) * deriv U x + minWaveSpeed n * (1 - U x ^ n) = 0 := by
  let c : ℝ := minWaveSpeed n
  have hc_pos : 0 < c := minWaveSpeed_pos n
  let Φ : ℝ → ℝ := fun t ↦ U t ^ (n - 1) * deriv U t + c * (1 - U t ^ n)
  have hbounds : ∀ t, 0 ≤ U t ∧ U t ≤ 1 := antitone_bounds_of_tendsto hanti hbot htop
  have hpos_of_le : ∀ t ≤ M₀, 0 < U t := fun t ht ↦ by
    have hp : 0 < U t ^ n := lt_trans (by positivity) (hM₀ t ht)
    rcases eq_or_lt_of_le (hbounds t).1 with h0 | hpos
    · exfalso; rw [← h0, zero_pow (by omega : n ≠ 0)] at hp; exact lt_irrefl 0 hp
    · exact hpos
  have hΦ_deriv : ∀ t ≤ M₀,
      HasDerivAt Φ ((Φ t * (c * (1 - (2 + (n : ℝ)) * U t ^ n) - Φ t)) / U t ^ n) t :=
    fun t ht ↦ hasDerivAt_sharpDefect_on_pos hn hcont hc2 hode (hpos_of_le t ht)
  by_contra hx_ne
  let δ : ℝ := min (|Φ x| / 2) (c / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos (abs_pos.mpr hx_ne)) (half_pos hc_pos)
  have hδ_lt_Φx : δ ^ 2 < Φ x ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (abs_pos.mpr hx_ne)))
  have hlim_zero : Tendsto (fun u : ℝ ↦ (1 - u) + c * (1 - u ^ n)) (𝓝 1) (𝓝 0) := by
    have hc_fun : Continuous (fun u : ℝ ↦ (1 - u) + c * (1 - u ^ n)) := by fun_prop
    simpa using hc_fun.tendsto 1
  rcases Metric.mem_nhds_iff.mp (hlim_zero.eventually (gt_mem_nhds hδ_pos)) with ⟨r, hr_pos, hr⟩
  let ε : ℝ := min (r / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by norm_num)
  have hbound_ε : ε + c * (1 - (1 - ε) ^ n) < δ := by
    have hmem : 1 - ε ∈ Metric.ball (1 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    simpa using hr hmem
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp
    (hbot.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
  let M : ℝ := min M₁ (x - 1)
  have hdiff_Ioo : DifferentiableOn ℝ U (Ioo (M - 1) M) := fun y hy ↦
    ((hc2.contDiffAt ((isOpen_lt continuous_const hcont).mem_nhds
      (hpos_of_le y (by linarith [hy.2, min_le_right M₁ (x - 1)])))).differentiableAt
      (by decide)).differentiableWithinAt
  obtain ⟨a, ha_mem, ha_slope⟩ := exists_deriv_eq_slope U (by linarith : M - 1 < M)
    hcont.continuousOn hdiff_Ioo
  have ha_lt_x : a < x := lt_of_lt_of_le ha_mem.2 (by linarith [min_le_right M₁ (x - 1)])
  have hUM1 : 1 - ε < U M := hM₁ M (min_le_left _ _)
  have hderiv_a_abs : |deriv U a| ≤ ε := by
    rw [ha_slope, show (U M - U (M - 1)) / (M - (M - 1)) = U M - U (M - 1) by ring,
      abs_of_nonpos (sub_nonpos.mpr (hanti (by linarith)))]
    linarith [(hbounds (M - 1)).2]
  have hΦa_lt : |Φ a| < δ := by
    have hVa_le : |U a ^ (n - 1) * deriv U a| ≤ ε := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hbounds a).1 _)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (hbounds a).1 (hbounds a).2)
        (abs_nonneg _)).trans (by linarith)
    have h1Uan_nonneg : 0 ≤ 1 - U a ^ n := sub_nonneg.mpr (pow_le_one₀ (hbounds a).1 (hbounds a).2)
    have h1Uan_le : 1 - U a ^ n ≤ 1 - (1 - ε) ^ n := by
      linarith [pow_le_pow_left₀ (by linarith [min_le_right (r / 2) (1 / 4 : ℝ)])
        (hUM1.le.trans (hanti ha_mem.2.le)) n]
    calc
      |Φ a| ≤ |U a ^ (n - 1) * deriv U a| + |c * (1 - U a ^ n)| := abs_add_le _ _
      _ = |U a ^ (n - 1) * deriv U a| + c * (1 - U a ^ n) := by
            rw [abs_of_nonneg (mul_nonneg hc_pos.le h1Uan_nonneg)]
      _ ≤ ε + c * (1 - (1 - ε) ^ n) :=
            add_le_add hVa_le (mul_le_mul_of_nonneg_left h1Uan_le hc_pos.le)
      _ < δ := hbound_ε
  let g : ℝ → ℝ := fun t ↦ Φ t ^ 2
  have hg_deriv : ∀ t ≤ M₀, HasDerivAt g
      (2 * Φ t * ((Φ t * (c * (1 - (2 + (n : ℝ)) * U t ^ n) - Φ t)) / U t ^ n)) t :=
    fun t ht ↦ by simpa [g] using (hΦ_deriv t ht).fun_pow 2
  have hg_cont : ContinuousOn g (Icc a x) :=
    fun t ht ↦ (hg_deriv t (ht.2.trans hxM₀)).continuousAt.continuousWithinAt
  let A : Set ℝ := Icc a x ∩ g ⁻¹' Ici (δ ^ 2)
  have hA_closed : IsClosed A := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hA_bdd : BddBelow A := bddBelow_Icc.mono inter_subset_left
  let t₀ : ℝ := sInf A
  have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem ⟨x, ⟨ha_lt_x.le, le_rfl⟩, hδ_lt_Φx.le⟩ hA_bdd
  have hga_lt : g a < δ ^ 2 := sq_lt_sq.mpr (show |Φ a| < |δ| by rwa [abs_of_pos hδ_pos])
  have ha_lt_t₀ : a < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ by
    rw [← h] at ht₀_mem; exact not_le_of_gt hga_lt ht₀_mem.2
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope g ha_lt_t₀
    (hg_cont.mono (Icc_subset_Icc_right ht₀_mem.1.2)) fun t ht ↦
      (hg_deriv t (ht.2.le.trans (ht₀_mem.1.2.trans hxM₀))).differentiableAt.differentiableWithinAt
  have hgξ_lt : g ξ < δ ^ 2 := by
    by_contra hge
    exact notMem_of_lt_csInf hξ_mem.2 hA_bdd
      ⟨⟨hξ_mem.1.le, hξ_mem.2.le.trans ht₀_mem.1.2⟩, not_lt.mp hge⟩
  have hΦξ_abs : |Φ ξ| ≤ c / 2 := by
    have hlt : |Φ ξ| < δ := by have hsq := sq_lt_sq.mp hgξ_lt; rwa [abs_of_pos hδ_pos] at hsq
    exact hlt.le.trans (min_le_right _ _)
  have hξ_le_M0 : ξ ≤ M₀ := hξ_mem.2.le.trans (ht₀_mem.1.2.trans hxM₀)
  have hdrift_neg : c * (1 - (2 + (n : ℝ)) * U ξ ^ n) - Φ ξ < 0 := by
    have hUn_gt : 2 < U ξ ^ n * (2 + (n : ℝ)) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 + (n : ℝ))).mp (hM₀ ξ hξ_le_M0)
    linarith [show c * (1 - (2 + (n : ℝ)) * U ξ ^ n) < -c by nlinarith [hc_pos],
      (abs_le.mp hΦξ_abs).1]
  have hderiv_g_nonpos : deriv g ξ ≤ 0 := by
    rw [(hg_deriv ξ hξ_le_M0).deriv, mul_div_assoc']
    refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg (hpos_of_le ξ hξ_le_M0).le n)
    rw [show 2 * Φ ξ * (Φ ξ * (c * (1 - (2 + (n : ℝ)) * U ξ ^ n) - Φ ξ)) =
      (2 * Φ ξ ^ 2) * (c * (1 - (2 + (n : ℝ)) * U ξ ^ n) - Φ ξ) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdrift_neg.le
  have ht₀_ge : δ ^ 2 ≤ g t₀ := ht₀_mem.2
  linarith [hξ_eq, hderiv_g_nonpos,
    div_pos (by linarith [ht₀_ge, hga_lt] : 0 < g t₀ - g a) (sub_pos.mpr ha_lt_t₀)]

private lemma sharpDefect_eq_zero_on_pos {n : ℕ} (hn : 1 ≤ n) {U : ℝ → ℝ}
    (hcont : Continuous U) (hanti : Antitone U)
    (hbot : Tendsto U atBot (𝓝 1)) (htop : Tendsto U atTop (𝓝 0))
    (hc2 : ContDiffOn ℝ 2 U {η | 0 < U η})
    (hode : ∀ η : ℝ, 0 < U η → -minWaveSpeed n * deriv U η =
      deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n))
    {η : ℝ} (hη : 0 < U η) :
    U η ^ (n - 1) * deriv U η + minWaveSpeed n * (1 - U η ^ n) = 0 := by
  let c : ℝ := minWaveSpeed n
  have hc_pos : 0 < c := minWaveSpeed_pos n
  let Φ : ℝ → ℝ := fun x ↦ U x ^ (n - 1) * deriv U x + c * (1 - U x ^ n)
  have hbounds : ∀ x, 0 ≤ U x ∧ U x ≤ 1 := antitone_bounds_of_tendsto hanti hbot htop
  have hfrac_lt_one : 2 / (2 + (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hUn_bot : Tendsto (fun x ↦ U x ^ n) atBot (𝓝 1) := by simpa using hbot.pow n
  obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp (hUn_bot.eventually (lt_mem_nhds hfrac_lt_one))
  by_cases hle : η ≤ M₀
  · exact sharpDefect_eq_zero_of_le hn hcont hanti hbot htop hc2 hode hM₀ hle
  · push Not at hle
    have hsub_pos : ∀ t ∈ Icc M₀ η, 0 < U t := fun t ht ↦ lt_of_lt_of_le hη (hanti ht.2)
    have hΦ_deriv : ∀ t ∈ Icc M₀ η,
        HasDerivAt Φ ((Φ t * (c * (1 - (2 + (n : ℝ)) * U t ^ n) - Φ t)) / U t ^ n) t :=
      fun t ht ↦ hasDerivAt_sharpDefect_on_pos hn hcont hc2 hode (hsub_pos t ht)
    have hΦ_cont : ContinuousOn Φ (Icc M₀ η) :=
      fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_cont
    let B' : ℝ := max B 0
    let K : ℝ := (c * (3 + (n : ℝ)) + B') / U η ^ n
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) hΦ_cont
      (fun t ht ↦ (hΦ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (sharpDefect_eq_zero_of_le hn hcont hanti hbot htop hc2 hode hM₀ le_rfl) ?_ η ⟨hle.le, le_rfl⟩
    intro t ht
    have hUt_ge : U η ^ n ≤ U t ^ n := pow_le_pow_left₀ hη.le (hanti ht.2.le) n
    have hc_part : |c * (1 - (2 + (n : ℝ)) * U t ^ n)| ≤ c * (3 + (n : ℝ)) := by
      rw [abs_mul, abs_of_pos hc_pos]
      have hU_pow_le : U t ^ n ≤ 1 := pow_le_one₀ (hbounds t).1 (hbounds t).2
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) n],
        by nlinarith [pow_nonneg (hbounds t).1 n, Nat.cast_nonneg (α := ℝ) n]⟩) hc_pos.le
    have hfactor_le : ‖c * (1 - (2 + (n : ℝ)) * U t ^ n) - Φ t‖ ≤ c * (3 + (n : ℝ)) + B' :=
      (norm_sub_le _ _).trans (add_le_add hc_part
        ((hB t ⟨ht.1, ht.2.le⟩).trans (le_max_left B 0)))
    rw [norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg (hbounds t).1 n)]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor_le (norm_nonneg _))
      (pow_nonneg (hbounds t).1 n)).trans (div_le_div_of_nonneg_left
      (mul_nonneg (norm_nonneg _) (by positivity)) (pow_pos hη n) hUt_ge)).trans_eq
      (by dsimp only [K]; ring)

/-- Uniqueness up to spatial translation at the minimal wave speed: every continuous antitone
profile $U : \mathbb{R} \to \mathbb{R}$ connecting $1$ at $-\infty$ to $0$ at $+\infty$ that is
$C^2$ and satisfies $-c_{\min} U' = (U^n U')' + U(1 - U^n)$ on $\{\eta \mid 0 < U(\eta)\}$ equals
`fun η ↦ sharpFrontProfile n (η - η₀)` for some finite interface position $\eta_0 \in \mathbb{R}$
($n \ge 1$). -/
theorem eq_sharpFrontProfile_sub_of_ode_on_pos {n : ℕ} (hn : 1 ≤ n) {U : ℝ → ℝ}
    (hcont : Continuous U) (hanti : Antitone U)
    (hbot : Tendsto U atBot (𝓝 1)) (htop : Tendsto U atTop (𝓝 0))
    (hc2 : ContDiffOn ℝ 2 U {η | 0 < U η})
    (hode : ∀ η : ℝ, 0 < U η → -minWaveSpeed n * deriv U η =
      deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n)) :
    ∃ η₀ : ℝ, ∀ η : ℝ, U η = sharpFrontProfile n (η - η₀) := by
  let c : ℝ := minWaveSpeed n
  have hnc_pos : 0 < (n : ℝ) * c := mul_minWaveSpeed_pos hn
  let s : Set ℝ := {η | 0 < U η}
  have hs_open : IsOpen s := isOpen_lt continuous_const hcont
  have hbounds : ∀ x, 0 ≤ U x ∧ U x ≤ 1 := antitone_bounds_of_tendsto hanti hbot htop
  let H : ℝ → ℝ := fun η ↦ (1 - U η ^ n) * Real.exp (-((n : ℝ) * c) * η)
  have hH_deriv : ∀ η ∈ s, HasDerivAt H 0 η := fun η hη ↦ by
    have hU_diff : DifferentiableAt ℝ U η :=
      (hc2.contDiffAt (hs_open.mem_nhds hη)).differentiableAt (by decide)
    have h1Un : HasDerivAt (fun x ↦ 1 - U x ^ n) ((n : ℝ) * c * (1 - U η ^ n)) η := by
      refine (hU_diff.hasDerivAt.fun_pow n |>.const_sub 1).congr_deriv ?_
      have hΦ0 := sharpDefect_eq_zero_on_pos hn hcont hanti hbot htop hc2 hode hη
      linear_combination -(n : ℝ) * hΦ0
    have hlin : HasDerivAt (fun x : ℝ ↦ -((n : ℝ) * c) * x) (-((n : ℝ) * c)) η := by
      simpa using (hasDerivAt_id η).const_mul (-((n : ℝ) * c))
    have hexp : HasDerivAt (fun x ↦ Real.exp (-((n : ℝ) * c) * x))
        (-((n : ℝ) * c) * Real.exp (-((n : ℝ) * c) * η)) η := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp _).scomp η hlin
    exact (h1Un.mul hexp).congr_deriv (by ring)
  have hH_const : ∀ a ∈ s, ∀ b ∈ s, H a = H b := by
    have hle_eq : ∀ a b, a ≤ b → b ∈ s → H a = H b := fun a b hab hb ↦ by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hsub : Icc a b ⊆ s := fun t ht ↦ lt_of_lt_of_le hb (hanti ht.2)
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope H hlt
          (fun t ht ↦ (hH_deriv t (hsub ht)).continuousAt.continuousWithinAt) fun t ht ↦
            (hH_deriv t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
        rw [(hH_deriv ξ (hsub (Ioo_subset_Icc_self hξ_mem))).deriv] at hξ_eq
        linarith [(div_eq_zero_iff.mp hξ_eq.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
    intro a ha b hb
    rcases le_total a b with hab | hba
    · exact hle_eq a b hab hb
    · exact (hle_eq b a hba ha).symm
  obtain ⟨p₁, hp₁⟩ := eventually_atBot.mp
    (hbot.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  obtain ⟨p₂_raw, hp₂_raw⟩ := eventually_atTop.mp
    (htop.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hp₁_val : (1 / 2 : ℝ) ≤ U p₁ := by linarith [hp₁ p₁ le_rfl]
  have hp₂_val : U (max p₁ p₂_raw) ≤ 1 / 2 := by
    linarith [hp₂_raw (max p₁ p₂_raw) (le_max_right _ _)]
  obtain ⟨a₀, -, ha₀_eq⟩ := intermediate_value_Icc' (le_max_left p₁ p₂_raw) hcont.continuousOn
    ⟨hp₂_val, hp₁_val⟩
  have ha₀_s : a₀ ∈ s := by change 0 < U a₀; linarith
  have hHa₀_pos : 0 < H a₀ := by
    dsimp only [H]; rw [ha₀_eq]
    have hlt1 : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega : n ≠ 0)
    exact mul_pos (by linarith) (Real.exp_pos _)
  let η₀ : ℝ := -Real.log (H a₀) / ((n : ℝ) * c)
  have hHa₀_exp : H a₀ = Real.exp (-((n : ℝ) * c) * η₀) := by
    have hmul : -((n : ℝ) * c) * η₀ = Real.log (H a₀) := by
      dsimp only [η₀]; rw [neg_mul, neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hnc_pos.ne']
    rw [hmul, Real.exp_log hHa₀_pos]
  have hUn_on_s : ∀ η ∈ s, 1 - U η ^ n = Real.exp ((n : ℝ) * c * (η - η₀)) := fun η hη ↦ by
    have heq := (hH_const η hη a₀ ha₀_s).trans hHa₀_exp
    dsimp only [H] at heq
    calc
      1 - U η ^ n = (1 - U η ^ n) * Real.exp (-((n : ℝ) * c) * η) * Real.exp ((n : ℝ) * c * η) := by
            rw [mul_assoc, ← Real.exp_add,
              show -((n : ℝ) * c) * η + (n : ℝ) * c * η = 0 by ring, Real.exp_zero, mul_one]
      _ = Real.exp (-((n : ℝ) * c) * η₀) * Real.exp ((n : ℝ) * c * η) := by rw [heq]
      _ = Real.exp ((n : ℝ) * c * (η - η₀)) := by rw [← Real.exp_add]; congr 1; ring
  have hs_lt_η₀ : ∀ η ∈ s, η < η₀ := fun η hη ↦ by
    have hexp_lt : Real.exp ((n : ℝ) * c * (η - η₀)) < 1 := by
      rw [← hUn_on_s η hη]; linarith [pow_pos (show 0 < U η from hη) n]
    nlinarith [Real.exp_lt_one_iff.mp hexp_lt]
  have hs_bdd : BddAbove s := ⟨η₀, fun η hη ↦ (hs_lt_η₀ η hη).le⟩
  let η₁ : ℝ := sSup s
  have h_Iio_sub : Iio η₁ ⊆ s := fun η (hη : η < sSup s) ↦ by
    obtain ⟨y, hy_s, hη_lt_y⟩ := exists_lt_of_lt_csSup ⟨a₀, ha₀_s⟩ hη
    exact lt_of_lt_of_le hy_s (hanti hη_lt_y.le)
  have hη₁_not_s : η₁ ∉ s := fun hmem ↦ by
    rcases Metric.mem_nhds_iff.mp (hs_open.mem_nhds hmem) with ⟨r, hr_pos, hr⟩
    have hplus : η₁ + r / 2 ∈ s := hr (by
      rw [Metric.mem_ball, Real.dist_eq, show η₁ + r / 2 - η₁ = r / 2 by ring,
        abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos)
    linarith [le_csSup hs_bdd hplus]
  have hU_η₁ : U η₁ = 0 := le_antisymm (not_lt.mp hη₁_not_s) (hbounds η₁).1
  have hη₁_eq_η₀ : η₁ = η₀ := by
    have hlim1 : Tendsto (fun η ↦ 1 - U η ^ n) (𝓝[<] η₁) (𝓝 1) := by
      have hc_1 : Continuous (fun η ↦ 1 - U η ^ n) := continuous_const.sub (hcont.pow n)
      have h0 := hc_1.tendsto η₁
      rw [hU_η₁, zero_pow (by omega : n ≠ 0), sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun η ↦ 1 - U η ^ n) (𝓝[<] η₁)
        (𝓝 (Real.exp ((n : ℝ) * c * (η₁ - η₀)))) := by
      have hc_2 : Continuous (fun η ↦ Real.exp ((n : ℝ) * c * (η - η₀))) := by fun_prop
      refine ((hc_2.tendsto η₁).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη using (hUn_on_s η (h_Iio_sub hη)).symm
    have hexp_eq : Real.exp ((n : ℝ) * c * (η₁ - η₀)) = Real.exp 0 := by
      rw [Real.exp_zero]; exact tendsto_nhds_unique hlim2 hlim1
    rcases mul_eq_zero.mp (Real.exp_injective hexp_eq) with hnc0 | hsub0
    · exact absurd hnc0 hnc_pos.ne'
    · linarith
  refine ⟨η₀, fun η ↦ ?_⟩
  by_cases hη : η < η₀
  · have hUn_eq : U η ^ n = 1 - Real.exp ((n : ℝ) * c * (η - η₀)) := by
      linarith [hUn_on_s η (h_Iio_sub (by rwa [hη₁_eq_η₀]))]
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sharpFrontProfile_of_neg n (sub_neg.mpr hη), ← hUn_eq, ← Real.rpow_natCast (U η) n,
      ← Real.rpow_mul (hbounds η).1, mul_one_div_cancel hnr, Real.rpow_one]
  · have hU0 : U η = 0 := le_antisymm (not_lt.mp fun hs ↦ hη (hs_lt_η₀ η hs)) (hbounds η).1
    rw [hU0, sharpFrontProfile_of_nonneg n (sub_nonneg.mpr (not_lt.mp hη))]

/-- Non-existence of a globally differentiable monotone travelling-front solution at the minimal
wave speed $c_{\min} = \frac{1}{\sqrt{1+n}}$ ($\varepsilon = 0$) for every $n \ge 1$. -/
theorem not_exists_smooth_monotone_front_at_minSpeed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ U : ℝ → ℝ, Differentiable ℝ U ∧ Antitone U ∧
      Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      ContDiffOn ℝ 2 U {η | 0 < U η} ∧
      ∀ η : ℝ, 0 < U η →
        -minWaveSpeed n * deriv U η =
          deriv (fun s ↦ U s ^ n * deriv U s) η + U η * (1 - U η ^ n) := by
  rintro ⟨U, hdiff, hanti, hbot, htop, hc2, hode⟩
  obtain ⟨η₀, hU_eq⟩ := eq_sharpFrontProfile_sub_of_ode_on_pos hn hdiff.continuous hanti hbot htop
    hc2 hode
  have hcomp_diff : DifferentiableAt ℝ (fun y ↦ U (y + η₀)) 0 :=
    (hdiff (0 + η₀)).comp 0 (differentiableAt_id.add_const η₀)
  have heq : (fun y ↦ U (y + η₀)) = sharpFrontProfile n := by
    ext y; rw [hU_eq (y + η₀), add_sub_cancel_right]
  rw [heq] at hcomp_diff
  exact not_differentiableAt_sharpFrontProfile_zero hn hcomp_diff

/-- Non-existence of a classical $C^2$ antitone travelling-wave ODE front at speed
$c_{\min} = \frac{1}{\sqrt{1+n}}$ for $n \ge 1$. -/
theorem not_exists_antitone_isTravellingWaveODESol_minWaveSpeed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ U : ℝ → ℝ, Antitone U ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      IsTravellingWaveODESol n (minWaveSpeed n) U := by
  rintro ⟨U, hanti, hbot, htop, htw⟩
  exact not_exists_smooth_monotone_front_at_minSpeed hn
    ⟨U, htw.contDiff.differentiable (by decide), hanti, hbot, htop, htw.contDiff.contDiffOn,
      fun η _ ↦ htw.ode_eq η⟩

/-- Non-existence of a smooth monotone front `IsSmoothMonotoneFront n (minWaveSpeed n) U` at
$\varepsilon = 0$ for $n \ge 1$. -/
theorem not_exists_isSmoothMonotoneFront_minWaveSpeed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ U : ℝ → ℝ, IsSmoothMonotoneFront n (minWaveSpeed n) U := by
  rintro ⟨U, hU⟩
  exact not_exists_antitone_isTravellingWaveODESol_minWaveSpeed hn
    ⟨U, hU.strictAnti.antitone, hU.tendsto_atBot, hU.tendsto_atTop, hU.isTravellingWaveODESol⟩

/-- Non-existence of a smooth monotone space-time PDE front
`IsSmoothMonotonePDEFront n (minWaveSpeed n) u` at $\varepsilon = 0$ for $n \ge 1$. -/
theorem not_exists_isSmoothMonotonePDEFront_minWaveSpeed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ u : ℝ → ℝ → ℝ, IsSmoothMonotonePDEFront n (minWaveSpeed n) u := by
  rintro ⟨u, hU⟩
  rw [isSmoothMonotonePDEFront_def] at hU
  obtain ⟨U, hfront, -⟩ := hU
  exact not_exists_isSmoothMonotoneFront_minWaveSpeed hn ⟨U, hfront⟩

end Papers.arxiv_2608_23489
