module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumic Sarkar, "Exact Contraction Rates via
   the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction",
   arXiv:2608.07552 (2026-08-01), https://arxiv.org/abs/2608.07552. Original paper copyright (c)
   2026 Soumic Sarkar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_07552.Reduction

/-!
# A Sharp Threshold Theorem

This module formalizes Section 4 of Soumic Sarkar, *Exact Contraction
Rates via the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction*
(`arXiv:2608.07552`).

## Main declarations

- `familyCaratheodory`, `familyGenerator`, `isCaratheodoryOnDisc_familyCaratheodory`,
  `re_conj_mul_familyGenerator_nonpos`, `exists_semigroup_familyGenerator`: the parametrized
  Berkson--Porta family `p_c(z) = a (1 - c z^2)` and cubic generator
  `f_c(z) = -z p_c(z) = -a z + a c z^3` (`\label{def:family}`, Remark 5).
- `bpLambda_familyCaratheodory_eq`, `bpLambda_familyCaratheodory_polar_eq_eq7`,
  `bpLambda_familyCaratheodory_polar_eq`, `familyWorstRate`, `familyWorstRate_le_bpLambda`,
  `bpLambda_familyCaratheodory_real`, `bpLambda_familyCaratheodory_imag`: polar evaluation and
  worst-case radial contraction profile.
- `forall_bpLambda_familyCaratheodory_ge_iff_of_nonneg`,
  `forall_localContractionRate_familyGenerator_ge_iff_of_nonneg`,
  `forall_bpLambda_familyCaratheodory_ge_iff_of_neg`,
  `forall_bpLambda_familyCaratheodory_ge_iff`,
  `forall_localContractionRate_familyGenerator_ge_iff`: the exact threshold `|c| ≤ 2 / 3`.
- `isIntrinsicallyContracting_familyGenerator`, `hyperbolicDist_le_exp_mul_familyGenerator`,
  `printedKobayashiDist_le_exp_mul_familyGenerator`, `exists_semigroup_familyGenerator_contracting`,
  `not_isIntrinsicallyContracting_familyGenerator_of_gt`: exact-rate global contraction on the full
  unit disc and its sharpness.
- `exists_mem_ball_bpLambda_familyCaratheodory_lt`, `familyWorstRate_sub_eq`,
  `isBigO_familyWorstRate_sub`: failure arbitrarily close to the origin when `c > 2 / 3` and the
  leading-order expansion `λ_local^worst(r) - 2 a = 2 a r^2 (2 - 3 c) + O(r^4)`.

## Source correspondence

In `sn-article.tex`:

- `\label{def:family}`: `familyCaratheodory`, `familyGenerator`, `familyGenerator_eq_cubic`,
  `familyCaratheodory_zero`, `deriv_familyGenerator_zero`.
- Remark 5: `re_familyCaratheodory_eq`, `re_familyCaratheodory_ge_of_mem_ball`,
  `isCaratheodoryOnDisc_familyCaratheodory`, `re_conj_mul_familyGenerator_nonpos`,
  `exists_semigroup_familyGenerator`.
- `\label{eq:lambdalocalfamily}`, `\label{eq:lambdalocalfamily2}`:
  `bpLambda_familyCaratheodory_eq`, `bpLambda_familyCaratheodory_polar_eq_eq7`,
  `bpLambda_familyCaratheodory_polar_eq`, `familyWorstRate`, `familyWorstRate_le_bpLambda`,
  `bpLambda_familyCaratheodory_real`, `bpLambda_familyCaratheodory_imag`.
- `\label{thm:threshold}`, `\label{rem:symmetry}`: `familyWorstRate_ge_iff_abs_le_div`,
  `forall_bpLambda_familyCaratheodory_ge_iff_of_nonneg`,
  `forall_localContractionRate_familyGenerator_ge_iff_of_nonneg`,
  `forall_bpLambda_familyCaratheodory_ge_iff_of_neg`,
  `forall_bpLambda_familyCaratheodory_ge_iff`,
  `forall_localContractionRate_familyGenerator_ge_iff`.
- `\label{cor:globalrate}`: `isIntrinsicallyContracting_familyGenerator`,
  `hyperbolicDist_le_exp_mul_familyGenerator`, `printedKobayashiDist_le_exp_mul_familyGenerator`,
  `exists_semigroup_familyGenerator_contracting`,
  `not_isIntrinsicallyContracting_familyGenerator_of_gt`.
- `\label{rem:sharpness}`: `exists_mem_ball_bpLambda_familyCaratheodory_lt`,
  `familyWorstRate_sub_eq`, `isBigO_familyWorstRate_sub`.
-/

public section

namespace Papers.arxiv_2608_07552

open Asymptotics Complex Filter MeasureTheory Metric Set Topology

/-! ### The parametrized family and positivity properties -/

section Family

/-- The one-parameter Carathéodory family `p_c(z) = a (1 - c z^2)`. -/
noncomputable def familyCaratheodory (a c : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * (1 - (c : ℂ) * z ^ 2)

/-- Definitional expansion of `familyCaratheodory`. -/
theorem familyCaratheodory_def (a c : ℝ) :
    familyCaratheodory a c = fun z : ℂ ↦ (a : ℂ) * (1 - (c : ℂ) * z ^ 2) := by
  funext z
  rw [familyCaratheodory]

/-- Pointwise evaluation formula for `familyCaratheodory`. -/
@[simp, grind =]
theorem familyCaratheodory_apply (a c : ℝ) (z : ℂ) :
    familyCaratheodory a c z = (a : ℂ) * (1 - (c : ℂ) * z ^ 2) := by
  rw [familyCaratheodory]

/-- Value of `familyCaratheodory` at the origin: `p_c(0) = a`. -/
theorem familyCaratheodory_zero (a c : ℝ) :
    familyCaratheodory a c 0 = (a : ℂ) := by
  simp [familyCaratheodory_apply]

/-- Derivative of `familyCaratheodory` at any point `z : ℂ`: `p_c'(z) = -2 a c z`. -/
theorem hasDerivAt_familyCaratheodory (a c : ℝ) (z : ℂ) :
    HasDerivAt (familyCaratheodory a c) (-2 * (a : ℂ) * (c : ℂ) * z) z := by
  rw [familyCaratheodory_def]
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id z).fun_pow 2
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - (c : ℂ) * w ^ 2) (-(c : ℂ) * (2 * z)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hsq.const_mul (c : ℂ))
  exact (hsub.const_mul (a : ℂ)).congr_deriv (by ring)

/-- `familyCaratheodory a c` is holomorphic on the open unit disc `Metric.ball 0 1`. -/
theorem differentiableOn_familyCaratheodory (a c : ℝ) :
    DifferentiableOn ℂ (familyCaratheodory a c) (Metric.ball 0 1) :=
  fun z _ ↦ (hasDerivAt_familyCaratheodory a c z).differentiableAt.differentiableWithinAt

/-- Formula for `deriv (familyCaratheodory a c) z`: `p_c'(z) = -2 a c z`. -/
theorem deriv_familyCaratheodory (a c : ℝ) (z : ℂ) :
    deriv (familyCaratheodory a c) z = -2 * (a : ℂ) * (c : ℂ) * z :=
  (hasDerivAt_familyCaratheodory a c z).deriv

/-- The corresponding Berkson--Porta generator `f_c(z) = -z p_c(z)`. -/
noncomputable def familyGenerator (a c : ℝ) (z : ℂ) : ℂ :=
  -z * familyCaratheodory a c z

/-- Definitional expansion of `familyGenerator`. -/
theorem familyGenerator_def (a c : ℝ) :
    familyGenerator a c = fun z : ℂ ↦ -z * familyCaratheodory a c z := by
  funext z
  rw [familyGenerator]

/-- Pointwise factorization `f_c(z) = -z * p_c(z)`. -/
theorem familyGenerator_eq_neg_mul (a c : ℝ) (z : ℂ) :
    familyGenerator a c z = -z * familyCaratheodory a c z := by
  rw [familyGenerator]

/-- Pointwise evaluation formula for `familyGenerator`. -/
@[simp, grind =]
theorem familyGenerator_apply (a c : ℝ) (z : ℂ) :
    familyGenerator a c z = -(z * ((a : ℂ) * (1 - (c : ℂ) * z ^ 2))) := by
  rw [familyGenerator, familyCaratheodory_apply, neg_mul]

/-- Expanded cubic form `f_c(z) = -a z + a c z^3`. -/
theorem familyGenerator_eq_cubic (a c : ℝ) (z : ℂ) :
    familyGenerator a c z = -(a : ℂ) * z + (a : ℂ) * (c : ℂ) * z ^ 3 := by
  rw [familyGenerator_apply]
  ring

/-- The family generator vanishes at the origin: `f_c(0) = 0`. -/
theorem familyGenerator_zero (a c : ℝ) :
    familyGenerator a c 0 = 0 := by
  simp [familyGenerator_apply]

/-- Linearization of `familyGenerator` at the origin: `f_c'(0) = -a`. -/
theorem deriv_familyGenerator_zero (a c : ℝ) :
    deriv (familyGenerator a c) 0 = -(a : ℂ) := by
  rw [deriv_zero_eq_neg_of_berksonPorta (differentiableOn_familyCaratheodory a c)
    (fun z _ ↦ familyGenerator_eq_neg_mul a c z), familyCaratheodory_zero]

/-- Real part formula `Re(p_c(z)) = a (1 - c Re(z^2))`. -/
theorem re_familyCaratheodory_eq (a c : ℝ) (z : ℂ) :
    (familyCaratheodory a c z).re = a * (1 - c * (z ^ 2).re) := by
  simp [familyCaratheodory_apply]

/-- On the closed unit disc, `Re(p_c(z)) ≥ 0` whenever `a ≥ 0` and `|c| ≤ 1`. -/
theorem re_familyCaratheodory_nonneg_of_norm_le_one {a c : ℝ} (ha : 0 ≤ a) (hc : |c| ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ (familyCaratheodory a c z).re := by
  rw [re_familyCaratheodory_eq]
  have hre : |(z ^ 2).re| ≤ 1 := by
    calc |(z ^ 2).re| ≤ ‖z ^ 2‖ := abs_re_le_norm (z ^ 2)
      _ = ‖z‖ ^ 2 := norm_pow z 2
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
      _ = 1 := one_pow 2
  have hmul : c * (z ^ 2).re ≤ 1 := by
    calc c * (z ^ 2).re ≤ |c * (z ^ 2).re| := le_abs_self _
      _ = |c| * |(z ^ 2).re| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hc hre (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_nonneg ha (by linarith)

/-- Uniform positivity on `Metric.ball 0 1`: for `a > 0` and `|c| < 1`,
`a (1 - |c|) ≤ Re(p_c(z))` and `0 < Re(p_c(z))`. -/
theorem re_familyCaratheodory_ge_of_mem_ball {a c : ℝ} (ha : 0 < a) (hc : |c| < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    a * (1 - |c|) ≤ (familyCaratheodory a c z).re ∧ 0 < (familyCaratheodory a c z).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : |(z ^ 2).re| ≤ 1 := by
    calc |(z ^ 2).re| ≤ ‖z ^ 2‖ := abs_re_le_norm (z ^ 2)
      _ = ‖z‖ ^ 2 := norm_pow z 2
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz1.le 2
      _ = 1 := one_pow 2
  have hmul : c * (z ^ 2).re ≤ |c| := by
    calc c * (z ^ 2).re ≤ |c * (z ^ 2).re| := le_abs_self _
      _ = |c| * |(z ^ 2).re| := abs_mul _ _
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hre (abs_nonneg c)
      _ = |c| := mul_one _
  have hge : a * (1 - |c|) ≤ (familyCaratheodory a c z).re := by
    rw [re_familyCaratheodory_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  exact ⟨hge, lt_of_lt_of_le (mul_pos ha (by linarith)) hge⟩

/-- For `a ≥ 0` and `|c| ≤ 1`, `familyCaratheodory a c` belongs to the Carathéodory class on
`Metric.ball 0 1`. -/
theorem isCaratheodoryOnDisc_familyCaratheodory {a c : ℝ} (ha : 0 ≤ a) (hc : |c| ≤ 1) :
    IsCaratheodoryOnDisc (familyCaratheodory a c) :=
  isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_familyCaratheodory a c, fun _ hz ↦
      re_familyCaratheodory_nonneg_of_norm_le_one ha hc (mem_ball_zero_iff.mp hz).le⟩

/-- Inward-pointing boundary condition: for `a ≥ 0`, `|c| ≤ 1`, and `‖z‖ ≤ 1`,
`Re(conj z * f_c(z)) ≤ 0`. -/
theorem re_conj_mul_familyGenerator_nonpos {a c : ℝ} (ha : 0 ≤ a) (hc : |c| ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (starRingEnd ℂ z * familyGenerator a c z).re ≤ 0 := by
  have hmul : starRingEnd ℂ z * familyGenerator a c z =
      -(((‖z‖ ^ 2 : ℝ) : ℂ) * familyCaratheodory a c z) := by
    rw [familyGenerator_eq_neg_mul]
    calc starRingEnd ℂ z * (-z * familyCaratheodory a c z)
        = -(starRingEnd ℂ z * z * familyCaratheodory a c z) := by ring
      _ = -(((‖z‖ ^ 2 : ℝ) : ℂ) * familyCaratheodory a c z) := by
          rw [conj_mul']; push_cast; rfl
  rw [hmul, neg_re, re_ofReal_mul]
  have hre : 0 ≤ (familyCaratheodory a c z).re :=
    re_familyCaratheodory_nonneg_of_norm_le_one ha hc hz
  nlinarith [sq_nonneg ‖z‖]

/-- Berkson--Porta semigroup existence for the parametrized family: for `a ≥ 0` and `|c| ≤ 1`,
`-familyGenerator a c` generates a holomorphic semigroup `φ` on `Metric.ball 0 1` fixing `0`. -/
theorem exists_semigroup_familyGenerator {a c : ℝ} (ha : 0 ≤ a) (hc : |c| ≤ 1) :
    ∃ φ : ℝ → ℂ → ℂ, IsInfinitesimalGeneratorOf (-familyGenerator a c) φ ∧
      ∀ t ≥ 0, φ t 0 = 0 :=
  exists_semigroup_of_berksonPorta (isCaratheodoryOnDisc_familyCaratheodory ha hc)
    fun z _ ↦ familyGenerator_eq_neg_mul a c z

end Family

/-! ### Polar evaluation and
worst-case radial profile -/

section PolarAndWorstRate

/-- Identification of `localContractionRate` and `bpLambda` for the parametrized family on
`Metric.ball 0 1`. -/
theorem localContractionRate_familyGenerator_eq_bpLambda (a c : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    localContractionRate (familyGenerator a c) z = bpLambda (familyCaratheodory a c) z :=
  localContractionRate_eq_bpLambda (differentiableOn_familyCaratheodory a c)
    (fun w _ ↦ familyGenerator_eq_neg_mul a c w) hz

/-- Explicit Cartesian formula for `bpLambda (familyCaratheodory a c) z` on `Metric.ball 0 1`. -/
theorem bpLambda_familyCaratheodory_eq (a c : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bpLambda (familyCaratheodory a c) z =
      2 * a * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) -
        2 * a * c * (3 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) * (z ^ 2).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hzd : (z * deriv (familyCaratheodory a c) z).re = -(2 * a * c * (z ^ 2).re) := by
    rw [deriv_familyCaratheodory]
    have hmul : z * (-2 * (a : ℂ) * (c : ℂ) * z) = -(((2 * a * c : ℝ) : ℂ) * z ^ 2) := by
      push_cast; ring
    rw [hmul, neg_re, re_ofReal_mul]
  rw [bpLambda_apply, re_familyCaratheodory_eq, hzd]
  field_simp [hden]
  ring

private lemma norm_polar_eq {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma re_polar_sq_eq (r θ : ℝ) :
    (((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2).re = r ^ 2 * Real.cos (2 * θ) := by
  have hsq : ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2 =
      ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    congr 1
    ring
  rw [hsq, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Polar evaluation matching `\label{eq:lambdalocalfamily}`:
`Λ[p_c](r e^{iθ}) = 2 a (1 - c r^2 cos(2θ)) (1 + r^2) / (1 - r^2) - 4 a c r^2 cos(2θ)`. -/
theorem bpLambda_familyCaratheodory_polar_eq_eq7 (a c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : ℝ) :
    bpLambda (familyCaratheodory a c) ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      2 * a * (1 - c * r ^ 2 * Real.cos (2 * θ)) * ((1 + r ^ 2) / (1 - r ^ 2)) -
        4 * a * c * r ^ 2 * Real.cos (2 * θ) := by
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_polar_eq hr0 θ]; exact hr1
  rw [bpLambda_familyCaratheodory_eq a c hz, norm_polar_eq hr0 θ, re_polar_sq_eq r θ]
  field_simp [hden]
  ring

/-- Polar evaluation matching `\label{eq:lambdalocalfamily2}`:
`Λ[p_c](r e^{iθ}) = 2 a (1 + r^2) / (1 - r^2) - 2 a c r^2 (3 - r^2) / (1 - r^2) * cos(2θ)`. -/
theorem bpLambda_familyCaratheodory_polar_eq (a c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : ℝ) :
    bpLambda (familyCaratheodory a c) ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      2 * a * (1 + r ^ 2) / (1 - r ^ 2) -
        2 * a * c * r ^ 2 * (3 - r ^ 2) / (1 - r ^ 2) * Real.cos (2 * θ) := by
  have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_polar_eq hr0 θ]; exact hr1
  rw [bpLambda_familyCaratheodory_eq a c hz, norm_polar_eq hr0 θ, re_polar_sq_eq r θ]
  ring

/-- Worst-case radial local contraction rate over `|z| = r`:
`λ_local^worst(r) = 2 a (1 + r^2) / (1 - r^2) - 2 a |c| r^2 (3 - r^2) / (1 - r^2)`. -/
noncomputable def familyWorstRate (a c r : ℝ) : ℝ :=
  2 * a * (1 + r ^ 2) / (1 - r ^ 2) - 2 * a * |c| * r ^ 2 * (3 - r ^ 2) / (1 - r ^ 2)

/-- Definitional expansion of `familyWorstRate`. -/
theorem familyWorstRate_def (a c : ℝ) :
    familyWorstRate a c = fun r : ℝ ↦
      2 * a * (1 + r ^ 2) / (1 - r ^ 2) - 2 * a * |c| * r ^ 2 * (3 - r ^ 2) / (1 - r ^ 2) := by
  funext r
  rw [familyWorstRate]

/-- Pointwise evaluation formula for `familyWorstRate`. -/
@[simp, grind =]
theorem familyWorstRate_apply (a c r : ℝ) :
    familyWorstRate a c r =
      2 * a * (1 + r ^ 2) / (1 - r ^ 2) - 2 * a * |c| * r ^ 2 * (3 - r ^ 2) / (1 - r ^ 2) := by
  rw [familyWorstRate]

/-- Value of `familyWorstRate` at the origin `r = 0`: `λ_local^worst(0) = 2 a`. -/
theorem familyWorstRate_zero (a c : ℝ) :
    familyWorstRate a c 0 = 2 * a := by
  simp [familyWorstRate_apply]

/-- Lower bound by the worst-case radial profile: for `a ≥ 0` and `z ∈ Metric.ball 0 1`,
`familyWorstRate a c ‖z‖ ≤ bpLambda (familyCaratheodory a c) z`. -/
theorem familyWorstRate_le_bpLambda {a : ℝ} (ha : 0 ≤ a) (c : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    familyWorstRate a c ‖z‖ ≤ bpLambda (familyCaratheodory a c) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h3 : 0 ≤ 3 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hcoeff : 0 ≤ 2 * a * (3 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two ha) h3) hden.le
  have hre : |(z ^ 2).re| ≤ ‖z‖ ^ 2 := by
    calc |(z ^ 2).re| ≤ ‖z ^ 2‖ := abs_re_le_norm (z ^ 2)
      _ = ‖z‖ ^ 2 := norm_pow z 2
  have hprod : c * (z ^ 2).re ≤ |c| * ‖z‖ ^ 2 := by
    calc c * (z ^ 2).re ≤ |c * (z ^ 2).re| := le_abs_self _
      _ = |c| * |(z ^ 2).re| := abs_mul _ _
      _ ≤ |c| * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hre (abs_nonneg c)
  have hle := mul_le_mul_of_nonneg_left hprod hcoeff
  rw [familyWorstRate_apply, bpLambda_familyCaratheodory_eq a c hz]
  have h1 : 2 * a * (3 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) * (c * (z ^ 2).re) =
      2 * a * c * (3 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) * (z ^ 2).re := by ring
  have h2 : 2 * a * (3 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) * (|c| * ‖z‖ ^ 2) =
      2 * a * |c| * ‖z‖ ^ 2 * (3 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by ring
  rw [h1, h2] at hle
  linarith

/-- For `c ≥ 0` and `0 ≤ r < 1`, the real point `(r : ℂ)` achieves `familyWorstRate a c r`. -/
theorem bpLambda_familyCaratheodory_real (a : ℝ) {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    bpLambda (familyCaratheodory a c) (r : ℂ) = familyWorstRate a c r := by
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  rw [bpLambda_familyCaratheodory_eq a c hz, familyWorstRate_apply, abs_of_nonneg hc,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hre : (((r : ℂ) ^ 2).re) = r ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre]
  ring

/-- For `c ≤ 0` and `0 ≤ r < 1`, the imaginary point `(r : ℂ) * I` achieves
`familyWorstRate a c r`. -/
theorem bpLambda_familyCaratheodory_imag (a : ℝ) {c r : ℝ} (hc : c ≤ 0) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    bpLambda (familyCaratheodory a c) ((r : ℂ) * I) = familyWorstRate a c r := by
  have hnorm : ‖(r : ℂ) * I‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, norm_I, mul_one]
  have hz : (r : ℂ) * I ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm]
    exact hr1
  have hre : ((((r : ℂ) * I) ^ 2).re) = -(r ^ 2) := by
    rw [mul_pow, I_sq, mul_neg_one, ← Complex.ofReal_pow, neg_re, Complex.ofReal_re]
  rw [bpLambda_familyCaratheodory_eq a c hz, familyWorstRate_apply, abs_of_nonpos hc, hnorm, hre]
  ring

end PolarAndWorstRate

/-! ### The sharp threshold and symmetry -/

section Threshold

/-- Exact factorization of `familyWorstRate a c r - 2 * a` whenever `1 - r^2 ≠ 0`. -/
theorem familyWorstRate_sub_two_mul_eq (a c r : ℝ) (hr : 1 - r ^ 2 ≠ 0) :
    familyWorstRate a c r - 2 * a =
      2 * a * r ^ 2 * (2 - |c| * (3 - r ^ 2)) / (1 - r ^ 2) := by
  rw [familyWorstRate_apply]
  field_simp [hr]
  ring

/-- Radial equivalence: for `a > 0` and `0 < r < 1`,
`2 a ≤ λ_local^worst(r) ↔ |c| ≤ 2 / (3 - r^2)`. -/
theorem familyWorstRate_ge_iff_abs_le_div {a c r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r < 1) :
    2 * a ≤ familyWorstRate a c r ↔ |c| ≤ 2 / (3 - r ^ 2) := by
  have hden : 0 < 1 - r ^ 2 := by nlinarith
  have h3 : 0 < 3 - r ^ 2 := by nlinarith
  have hfac : 0 < 2 * a * r ^ 2 := by positivity
  rw [← sub_nonneg, familyWorstRate_sub_two_mul_eq a c r hden.ne',
    div_nonneg_iff, le_div_iff₀ h3]
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hbad⟩)
    · have h2 : 0 ≤ 2 - |c| * (3 - r ^ 2) := nonneg_of_mul_nonneg_right hnum hfac
      linarith
    · linarith
  · intro hle
    left
    exact ⟨mul_nonneg hfac.le (by linarith), hden.le⟩

/-- When `a > 0` and `|c| > 2 / 3`, `familyWorstRate a c r < 2 * a` occurs for arbitrarily small
positive radii `r < min ε 1`. -/
theorem exists_familyWorstRate_lt_of_gt {a c ε : ℝ} (ha : 0 < a) (hc : 2 / 3 < |c|)
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < min ε 1 ∧ familyWorstRate a c r < 2 * a := by
  have hc_pos : 0 < |c| := by linarith
  have hnum_pos : 0 < (3 * |c| - 2) / |c| := div_pos (by linarith) hc_pos
  have hmin_pos : 0 < min ε 1 := lt_min hε one_pos
  let r : ℝ := min (min ε 1) ((3 * |c| - 2) / |c|) / 2
  have hr_pos : 0 < r := half_pos (lt_min hmin_pos hnum_pos)
  have hr_lt_min : r < min ε 1 := by
    have hle : r ≤ min ε 1 / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have hr_lt_one : r < 1 := lt_of_lt_of_le hr_lt_min (min_le_right ε 1)
  have hr_lt_num : r < (3 * |c| - 2) / |c| := by
    have hle : r ≤ ((3 * |c| - 2) / |c|) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith
  have hr_sq_lt : r ^ 2 < (3 * |c| - 2) / |c| := by
    have hsq : r ^ 2 < r := by nlinarith
    exact hsq.trans hr_lt_num
  have h3_pos : 0 < 3 - r ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hneg : 2 - |c| * (3 - r ^ 2) < 0 := by
    have hmul : |c| * r ^ 2 < 3 * |c| - 2 := by
      have := (lt_div_iff₀ hc_pos).mp hr_sq_lt
      linarith
    nlinarith
  refine ⟨r, hr_pos, hr_lt_min, ?_⟩
  have hsub : familyWorstRate a c r - 2 * a < 0 := by
    rw [familyWorstRate_sub_two_mul_eq a c r hden_pos.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hden_pos
  linarith

/-- Sharpness near the origin for both signs of `c`: if `a > 0`, `|c| > 2 / 3`, and `ε > 0`, then
there exists a nonzero `z ∈ Metric.ball 0 (min ε 1)` with
`bpLambda (familyCaratheodory a c) z < 2 * a`. -/
theorem exists_mem_ball_bpLambda_familyCaratheodory_lt_of_abs_gt {a c ε : ℝ} (ha : 0 < a)
    (hc : 2 / 3 < |c|) (hε : 0 < ε) :
    ∃ z ∈ Metric.ball (0 : ℂ) (min ε 1), z ≠ 0 ∧ bpLambda (familyCaratheodory a c) z < 2 * a := by
  obtain ⟨r, hr_pos, hr_lt_min, hr_lt⟩ := exists_familyWorstRate_lt_of_gt ha hc hε
  have hr_lt_one : r < 1 := lt_of_lt_of_le hr_lt_min (min_le_right ε 1)
  by_cases hc0 : 0 ≤ c
  · refine ⟨(r : ℂ), ?_, Complex.ofReal_ne_zero.mpr hr_pos.ne', ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr_lt_min
    · rw [bpLambda_familyCaratheodory_real a hc0 hr_pos.le hr_lt_one]
      exact hr_lt
  · have hc_le : c ≤ 0 := le_of_not_ge hc0
    refine ⟨(r : ℂ) * I, ?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') I_ne_zero, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        norm_I, mul_one]
      exact hr_lt_min
    · rw [bpLambda_familyCaratheodory_imag a hc_le hr_pos.le hr_lt_one]
      exact hr_lt

/-- **Unified sharp threshold**: for `a > 0` and
any `c : ℝ`, `2 a ≤ Λ[p_c](z)` holds for all `z ∈ Metric.ball 0 1` iff `|c| ≤ 2 / 3`. -/
theorem forall_bpLambda_familyCaratheodory_ge_iff {a c : ℝ} (ha : 0 < a) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ bpLambda (familyCaratheodory a c) z) ↔
      |c| ≤ 2 / 3 := by
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    obtain ⟨z, hz, _, hlt⟩ :=
      exists_mem_ball_bpLambda_familyCaratheodory_lt_of_abs_gt ha hgt one_pos
    rw [min_self] at hz
    linarith [hall z hz]
  · intro hc z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hworst : 2 * a ≤ familyWorstRate a c ‖z‖ := by
      have hsub : 0 ≤ familyWorstRate a c ‖z‖ - 2 * a := by
        rw [familyWorstRate_sub_two_mul_eq a c ‖z‖ hden.ne']
        have h3 : 3 - ‖z‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg z]
        have h2 : 0 ≤ 2 - |c| * (3 - ‖z‖ ^ 2) := by
          have : |c| * (3 - ‖z‖ ^ 2) ≤ (2 / 3) * 3 :=
            mul_le_mul hc h3 (by nlinarith [norm_nonneg z]) (by norm_num)
          linarith
        exact div_nonneg (mul_nonneg (by positivity) h2) hden.le
      linarith
    exact hworst.trans (familyWorstRate_le_bpLambda ha.le c hz)

/-- **Unified sharp threshold in terms of `localContractionRate`**. -/
theorem forall_localContractionRate_familyGenerator_ge_iff {a c : ℝ} (ha : 0 < a) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ localContractionRate (familyGenerator a c) z) ↔
      |c| ≤ 2 / 3 := by
  have heq : (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ localContractionRate (familyGenerator a c) z) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ bpLambda (familyCaratheodory a c) z) := by
    constructor <;> intro h z hz
    · rw [← localContractionRate_familyGenerator_eq_bpLambda a c hz]; exact h z hz
    · rw [localContractionRate_familyGenerator_eq_bpLambda a c hz]; exact h z hz
  exact heq.trans (forall_bpLambda_familyCaratheodory_ge_iff ha)

/-- **Sharp threshold for `c ≥ 0`**: for `a > 0` and `c ≥ 0`,
`2 a ≤ Λ[p_c](z)` on `Metric.ball 0 1` iff `c ≤ 2 / 3`. -/
theorem forall_bpLambda_familyCaratheodory_ge_iff_of_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ bpLambda (familyCaratheodory a c) z) ↔ c ≤ 2 / 3 := by
  rw [forall_bpLambda_familyCaratheodory_ge_iff ha, abs_of_nonneg hc]

/-- **Sharp threshold for `c ≥ 0` in terms of `localContractionRate`**:
for `a > 0` and `c ≥ 0`, `2 a ≤ λ_local(f_c, z)` on `Metric.ball 0 1` iff `c ≤ 2 / 3`. -/
theorem forall_localContractionRate_familyGenerator_ge_iff_of_nonneg {a c : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ localContractionRate (familyGenerator a c) z) ↔
      c ≤ 2 / 3 := by
  rw [forall_localContractionRate_familyGenerator_ge_iff ha, abs_of_nonneg hc]

/-- **Mirrored threshold for `c < 0`**: for `a > 0` and `c < 0`,
`2 a ≤ Λ[p_c](z)` on `Metric.ball 0 1` iff `-(2 / 3) ≤ c`. -/
theorem forall_bpLambda_familyCaratheodory_ge_iff_of_neg {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * a ≤ bpLambda (familyCaratheodory a c) z) ↔
      -(2 / 3) ≤ c := by
  rw [forall_bpLambda_familyCaratheodory_ge_iff ha, abs_of_neg hc]
  constructor <;> intro h <;> linarith

end Threshold

/-! ### Global exact-rate contraction on the full disc -/

section GlobalRate

/-- **Global intrinsic contraction**: for `a > 0` and `|c| ≤ 2 / 3`,
any holomorphic semigroup `φ` generated by `-familyGenerator a c` is intrinsically contracting on
all of `Metric.ball 0 1` with the exact rate `a`. -/
theorem isIntrinsicallyContracting_familyGenerator {a c : ℝ} {φ : ℝ → ℂ → ℂ} (ha : 0 < a)
    (hc : |c| ≤ 2 / 3) (hφ : IsInfinitesimalGeneratorOf (-familyGenerator a c) φ) :
    IsIntrinsicallyContracting φ a :=
  isIntrinsicallyContracting_iff.mpr
    (isIntrinsicallyContractingOn_of_localContractionRate ha Set.Subset.rfl hφ
      (fun _ hz _ ht ↦ hφ.isHolomorphicSemigroup.mem_ball ht hz)
      ((forall_localContractionRate_familyGenerator_ge_iff ha).mpr hc))

/-- **Global finite-distance contraction**: for `a > 0` and
`|c| ≤ 2 / 3`, any holomorphic semigroup `φ` generated by `-familyGenerator a c` satisfies
`hyperbolicDist (φ t x) (φ t y) ≤ exp (-a * t) * hyperbolicDist x y` on all of `Metric.ball 0 1`.
-/
theorem hyperbolicDist_le_exp_mul_familyGenerator {a c : ℝ} {φ : ℝ → ℂ → ℂ} (ha : 0 < a)
    (hc : |c| ≤ 2 / 3) (hφ : IsInfinitesimalGeneratorOf (-familyGenerator a c) φ)
    {x y : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (hy : y ∈ Metric.ball (0 : ℂ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.hyperbolicDist (φ t x) (φ t y) ≤
      Real.exp (-a * t) * TauCeti.hyperbolicDist x y :=
  hyperbolicDist_le_exp_mul_of_bpLambda ha isHyperbolicallyConvex_ball
    (differentiableOn_familyCaratheodory a c) (fun z _ ↦ familyGenerator_eq_neg_mul a c z)
    hφ (fun _ hz _ hs ↦ hφ.isHolomorphicSemigroup.mem_ball hs hz)
    ((forall_bpLambda_familyCaratheodory_ge_iff ha).mpr hc) hx hy ht

/-- **Global finite-distance contraction** for the `2 * artanh`
normalization `printedKobayashiDist`. -/
theorem printedKobayashiDist_le_exp_mul_familyGenerator {a c : ℝ} {φ : ℝ → ℂ → ℂ} (ha : 0 < a)
    (hc : |c| ≤ 2 / 3) (hφ : IsInfinitesimalGeneratorOf (-familyGenerator a c) φ)
    {x y : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) (hy : y ∈ Metric.ball (0 : ℂ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    printedKobayashiDist (φ t x) (φ t y) ≤
      Real.exp (-a * t) * printedKobayashiDist x y :=
  printedKobayashiDist_le_exp_mul_of_bpLambda ha isHyperbolicallyConvex_ball
    (differentiableOn_familyCaratheodory a c) (fun z _ ↦ familyGenerator_eq_neg_mul a c z)
    hφ (fun _ hz _ hs ↦ hφ.isHolomorphicSemigroup.mem_ball hs hz)
    ((forall_bpLambda_familyCaratheodory_ge_iff ha).mpr hc) hx hy ht

/-- **Existence and global contraction combined**: for `a > 0` and
`|c| ≤ 2 / 3`, `-familyGenerator a c` generates a holomorphic semigroup `φ` on `Metric.ball 0 1`
fixing `0`, intrinsically contracting at rate `a`, and contracting both `TauCeti.hyperbolicDist`
and `printedKobayashiDist` by `exp (-a * t)` for all `x, y ∈ Metric.ball 0 1` and `t ≥ 0`. -/
theorem exists_semigroup_familyGenerator_contracting {a c : ℝ} (ha : 0 < a) (hc : |c| ≤ 2 / 3) :
    ∃ φ : ℝ → ℂ → ℂ,
      IsInfinitesimalGeneratorOf (-familyGenerator a c) φ ∧
      (∀ t ≥ 0, φ t 0 = 0) ∧
      IsIntrinsicallyContracting φ a ∧
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, ∀ t ≥ 0,
        TauCeti.hyperbolicDist (φ t x) (φ t y) ≤
          Real.exp (-a * t) * TauCeti.hyperbolicDist x y) ∧
      (∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, ∀ t ≥ 0,
        printedKobayashiDist (φ t x) (φ t y) ≤
          Real.exp (-a * t) * printedKobayashiDist x y) := by
  obtain ⟨φ, hφ, hfix⟩ := exists_semigroup_familyGenerator ha.le (by linarith)
  exact ⟨φ, hφ, hfix, isIntrinsicallyContracting_familyGenerator ha hc hφ,
    fun _ hx _ hy _ ht ↦ hyperbolicDist_le_exp_mul_familyGenerator ha hc hφ hx hy ht,
    fun _ hx _ hy _ ht ↦ printedKobayashiDist_le_exp_mul_familyGenerator ha hc hφ hx hy ht⟩

/-- **Necessity of the threshold for intrinsic contraction**: for `a > 0` and `|c| > 2 / 3`, no
semigroup `φ` generated by
`-familyGenerator a c` is intrinsically contracting on `Metric.ball 0 1` at rate `a`. -/
theorem not_isIntrinsicallyContracting_familyGenerator_of_gt {a c : ℝ} {φ : ℝ → ℂ → ℂ}
    (ha : 0 < a) (hc : 2 / 3 < |c|) (hφ : IsInfinitesimalGeneratorOf (-familyGenerator a c) φ) :
    ¬ IsIntrinsicallyContracting φ a := by
  obtain ⟨z₀, hz₀, _, hlt⟩ :=
    exists_mem_ball_bpLambda_familyCaratheodory_lt_of_abs_gt ha hc one_pos
  rw [min_self] at hz₀
  rw [← localContractionRate_familyGenerator_eq_bpLambda a c hz₀] at hlt
  rw [isIntrinsicallyContracting_iff]
  exact not_isIntrinsicallyContractingOn_of_localContractionRate_lt Set.Subset.rfl hφ hz₀ hlt

end GlobalRate

/-! ### Sharpness near the origin and leading-order expansion -/

section Sharpness

/-- **Failure arbitrarily close to the origin**: for `a > 0`, `c > 2 / 3`,
and any `ε > 0`, there exists a nonzero `z ∈ Metric.ball 0 (min ε 1)` with `Λ[p_c](z) < 2 a`. -/
theorem exists_mem_ball_bpLambda_familyCaratheodory_lt {a c ε : ℝ} (ha : 0 < a) (hc : 2 / 3 < c)
    (hε : 0 < ε) :
    ∃ z ∈ Metric.ball (0 : ℂ) (min ε 1), z ≠ 0 ∧ bpLambda (familyCaratheodory a c) z < 2 * a :=
  exists_mem_ball_bpLambda_familyCaratheodory_lt_of_abs_gt ha (hc.trans_le (le_abs_self c)) hε

/-- Strict positivity of `familyWorstRate a c r - 2 * a` on `(0, 1)` whenever `a > 0` and
`|c| < 2 / 3`. -/
theorem familyWorstRate_gt_of_lt {a c r : ℝ} (ha : 0 < a) (hc : |c| < 2 / 3) (hr0 : 0 < r)
    (hr1 : r < 1) :
    2 * a < familyWorstRate a c r := by
  have hden : 0 < 1 - r ^ 2 := by nlinarith
  have hsub : 0 < familyWorstRate a c r - 2 * a := by
    rw [familyWorstRate_sub_two_mul_eq a c r hden.ne']
    have h3_pos : 0 < 3 - r ^ 2 := by nlinarith
    have h3_le : 3 - r ^ 2 ≤ 3 := by nlinarith
    have hmul : |c| * (3 - r ^ 2) < 2 := by
      calc |c| * (3 - r ^ 2) < (2 / 3) * (3 - r ^ 2) := mul_lt_mul_of_pos_right hc h3_pos
        _ ≤ (2 / 3) * 3 := mul_le_mul_of_nonneg_left h3_le (by norm_num)
        _ = 2 := by norm_num
    exact div_pos (mul_pos (by positivity) (by linarith)) hden
  linarith

/-- Exact remainder decomposition of `familyWorstRate a c r - 2 * a` for `c ≥ 0` and
`1 - r^2 ≠ 0`. -/
theorem familyWorstRate_sub_eq {a c r : ℝ} (hc : 0 ≤ c) (hr : 1 - r ^ 2 ≠ 0) :
    familyWorstRate a c r - 2 * a =
      2 * a * r ^ 2 * (2 - 3 * c) + 4 * a * (1 - c) * r ^ 4 / (1 - r ^ 2) := by
  rw [familyWorstRate_sub_two_mul_eq a c r hr, abs_of_nonneg hc]
  field_simp [hr]
  ring

/-- **Leading-order asymptotic expansion**: for `c ≥ 0`,
`λ_local^worst(r) - 2 a = 2 a r^2 (2 - 3 c) + O(r^4)` as `r → 0`. -/
theorem isBigO_familyWorstRate_sub (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (fun r : ℝ ↦ familyWorstRate a c r - 2 * a - 2 * a * r ^ 2 * (2 - 3 * c)) =O[𝓝 0]
      (fun r : ℝ ↦ r ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * |4 * a * (1 - c)|,
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      fun r hr ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
  have hr2 : r ^ 2 < 1 / 4 := by nlinarith [sq_abs r, abs_nonneg r]
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - r ^ 2 := by linarith
  have hden_pos : 0 < 1 - r ^ 2 := by linarith
  have hrem : familyWorstRate a c r - 2 * a - 2 * a * r ^ 2 * (2 - 3 * c) =
      4 * a * (1 - c) * r ^ 4 / (1 - r ^ 2) := by
    rw [familyWorstRate_sub_eq hc hden_pos.ne']
    ring
  rw [hrem, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos]
  have hinv : (1 - r ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos zero_lt_two]
    linarith
  calc |4 * a * (1 - c)| * |r ^ 4| / (1 - r ^ 2)
      = (1 - r ^ 2)⁻¹ * (|4 * a * (1 - c)| * |r ^ 4|) := by ring
    _ ≤ 2 * (|4 * a * (1 - c)| * |r ^ 4|) :=
        mul_le_mul_of_nonneg_right hinv (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = 2 * |4 * a * (1 - c)| * |r ^ 4| := by ring

end Sharpness

end Papers.arxiv_2608_07552
