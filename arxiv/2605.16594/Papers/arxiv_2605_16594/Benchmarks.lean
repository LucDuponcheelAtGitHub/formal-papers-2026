module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Binghang Lu, Zhaopeng Hao, Christian Moya, and Guang Lin, "fPINN-DeepONet: A Physics-Informed
Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations",
arXiv:2605.16594 (v1), https://arxiv.org/abs/2605.16594. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme
public import PaperLib.NumericalAnalysis.CaputoDifference.L2Scheme
public import PaperLib.NumericalAnalysis.CaputoDifference.NumerovCompact
public import PaperLib.NumericalAnalysis.DeepOperator.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import «Papers».arxiv_2605_16594.CompactScheme

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Benchmarks, Inverse Identifiability, Noise Bounds, and Errata Witnesses

Formalizes the Section 4 benchmark problems, inverse fractional-order identifiability theory,
additive forcing-noise perturbation bounds, statement-discrepancy counterexamples, and the joint
intended-domain non-vacuity witness inside `Papers.arxiv_2605_16594` for:

* Binghang Lu, Zhaopeng Hao, Christian Moya, and Guang Lin, *"fPINN-DeepONet: A Physics-Informed
  Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations"*,
  `arXiv:2605.16594v1` (2026).

## Main declarations

* **Cubic Caputo identities and FODE/1D-FPDE benchmarks**:
  `Papers.arxiv_2605_16594.caputoDeriv_cube`,
  `Papers.arxiv_2605_16594.caputoDerivOrder_two_cube`,
  `Papers.arxiv_2605_16594.mixedCaputoTimeDeriv_cube`,
  `Papers.arxiv_2605_16594.fodeCubicExact`, `Papers.arxiv_2605_16594.sineCubicSol`,
  `Papers.arxiv_2605_16594.fpde1DSineCubicExact`, `Papers.arxiv_2605_16594.timeVarOrder`,
  `Papers.arxiv_2605_16594.timeVarOrder_mem_Icc`,
  `Papers.arxiv_2605_16594.fpde1DTimeVar_loss_eq_zero`,
  `Papers.arxiv_2605_16594.spaceTimeVarOrder`,
  `Papers.arxiv_2605_16594.spaceTimeVarOrder_mem_Icc`,
  `Papers.arxiv_2605_16594.fpde1DSpaceTimeVar_exact`.
* **Two-term TFMDWE benchmark and single-term discrepancy**:
  `Papers.arxiv_2605_16594.twoTermBenchmarkForcing`,
  `Papers.arxiv_2605_16594.twoTermBenchmark_exact`,
  `Papers.arxiv_2605_16594.twoTermBenchmark_not_singleTermEq`.
* **High-dimensional FPDE benchmark and dimension-factor discrepancy**:
  `Papers.arxiv_2605_16594.highDimBenchmarkSol`,
  `Papers.arxiv_2605_16594.highDimBenchmarkSol_laplacian`,
  `Papers.arxiv_2605_16594.highDimBenchmark_exact`,
  `Papers.arxiv_2605_16594.highDimBenchmark_printedForcing_ne_at_dim_two`.
* **Inverse fractional-order identifiability**: `Papers.arxiv_2605_16594.cubicCaputoFactor`,
  `Papers.arxiv_2605_16594.strictMonoOn_cubicCaputoFactor`,
  `Papers.arxiv_2605_16594.cubicCaputoOrder_unique`,
  `Papers.arxiv_2605_16594.fodeCubicOrder_unique`,
  `Papers.arxiv_2605_16594.fpde1DSineCubicOrder_unique`.
* **Additive forcing noise and discontinuous fractional order**:
  `Papers.arxiv_2605_16594.noisyForcing`,
  `Papers.arxiv_2605_16594.noisyForcingResidual_sub_eq`,
  `Papers.arxiv_2605_16594.sqrt_physicsLoss_noisyForcing_le`,
  `Papers.arxiv_2605_16594.physicsLoss_noisyForcing_le`,
  `Papers.arxiv_2605_16594.discontinuousAlphaTrue`,
  `Papers.arxiv_2605_16594.discontinuousAlphaTrue_mem_Ico`,
  `Papers.arxiv_2605_16594.continuousAt_discontinuousAlphaTrue_zero`,
  `Papers.arxiv_2605_16594.not_continuousAt_discontinuousAlphaTrue_half`,
  `Papers.arxiv_2605_16594.not_continuousAt_discontinuousAlphaTrue_one`,
  `Papers.arxiv_2605_16594.discontinuousAlphaTrue_fode_exact_and_unique`.
* **Section 2 remainder-sign counterexample and joint intended-domain witness**:
  `Papers.arxiv_2605_16594.twoTermSemiDiscrete_printedSign_ne`,
  `Papers.arxiv_2605_16594.intendedDomain_twoTermCompact_witness`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2605.16594v1`, Section 4):
  - Section 4.1.1 & Section 4.2.1:
    `fodeCubicExact`.
  - Section 4.1.2, Section 4.3, and Section 4.4:
    `sineCubicSol`, `fpde1DSineCubicExact`, `timeVarOrder`, `fpde1DTimeVar_loss_eq_zero`,
    `spaceTimeVarOrder`, `fpde1DSpaceTimeVar_exact`.
  - Section 4.1.3:
    `twoTermBenchmarkForcing`, `twoTermBenchmark_exact`, `twoTermBenchmark_not_singleTermEq`.
  - Section 4.2.2, Section 4.3.2 & Section 4.4.2 (inverse fractional-order problems):
    `cubicCaputoFactor`, `strictMonoOn_cubicCaputoFactor`, `cubicCaputoOrder_unique`,
    `fodeCubicOrder_unique`, `fpde1DSineCubicOrder_unique`.
  - Section 4.5 (*High-dimensional FPDE*): `highDimBenchmarkSol`,
    `highDimBenchmarkSol_laplacian`, `highDimBenchmark_exact`,
    `highDimBenchmark_printedForcing_ne_at_dim_two`.
  - Section 4.6: `noisyForcing`, `noisyForcingResidual_sub_eq`,
    `sqrt_physicsLoss_noisyForcing_le`, `physicsLoss_noisyForcing_le`.
  - Section 4.6.1:
    `discontinuousAlphaTrue`, `discontinuousAlphaTrue_mem_Ico`,
    `continuousAt_discontinuousAlphaTrue_zero`, `not_continuousAt_discontinuousAlphaTrue_half`,
    `not_continuousAt_discontinuousAlphaTrue_one`, `discontinuousAlphaTrue_fode_exact_and_unique`.

## Formalization Notes

See `README.md#formalization-notes` for compiled-source discrepancies verified here:
1. Section 4.1.3, Eq. (36) omits $+ {}_0^C D_t^{\beta(x,t)} u$
   on the left-hand side (`twoTermBenchmark_not_singleTermEq` and `twoTermBenchmark_exact`).
2. Section 4.5 omits the spatial dimension factor $d$ in the forcing cancelling $-\Delta u$
   (`highDimBenchmark_printedForcing_ne_at_dim_two` and `highDimBenchmark_exact`).
3. Section 4.6.1, Eq. (43) is continuous at $t = 0$
   while having jump discontinuities at $t = 1/2$ and $t = 1$
   (`continuousAt_discontinuousAlphaTrue_zero`, `not_continuousAt_discontinuousAlphaTrue_half`,
   `not_continuousAt_discontinuousAlphaTrue_one`).
4. Section 2, Eqs. (16)–(17) print $+ (K_1 R_1 + K_2 R_2)$ instead of
   $-(K_1 R_1 + K_2 R_2)$ (`twoTermSemiDiscrete_printedSign_ne` and `twoTermSemiDiscrete_eq`).
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped ContDiff Topology

namespace Papers.arxiv_2605_16594

/-! ### Elementary Calculus Helpers and Cubic Caputo Power Identities -/

private lemma gamma_four_eq : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private lemma deriv_mul_sin (c : ℝ) : deriv (fun ξ : ℝ ↦ c * Real.sin ξ) = fun ξ ↦ c * Real.cos ξ :=
  funext fun ξ ↦ ((Real.hasDerivAt_sin ξ).const_mul c).deriv

private lemma deriv_mul_cos (c : ℝ) :
    deriv (fun ξ : ℝ ↦ c * Real.cos ξ) = fun ξ ↦ -(c * Real.sin ξ) :=
  funext fun ξ ↦ by simp [mul_neg]

private lemma iteratedDeriv_two_mul_sin (c x : ℝ) :
    iteratedDeriv 2 (fun ξ : ℝ ↦ c * Real.sin ξ) x = -(c * Real.sin x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_mul_sin, deriv_mul_cos]

private lemma iteratedDeriv_six_mul_sin (c x : ℝ) :
    iteratedDeriv 6 (fun ξ : ℝ ↦ c * Real.sin ξ) x = -(c * Real.sin x) := by
  have hd2_neg : ∀ d : ℝ,
      deriv (deriv (fun ξ : ℝ ↦ -(d * Real.sin ξ))) = fun ξ ↦ d * Real.sin ξ := by
    intro d
    have h1 : deriv (fun ξ : ℝ ↦ -(d * Real.sin ξ)) = fun ξ ↦ -(d * Real.cos ξ) := by
      ext ξ; simp
    have h2 : deriv (fun ξ : ℝ ↦ -(d * Real.cos ξ)) = fun ξ ↦ d * Real.sin ξ := by
      ext ξ; simp [mul_neg]
    rw [h1, h2]
  rw [show (6 : ℕ) = 4 + 2 by rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    show (4 : ℕ) = 2 + 2 by rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_one, deriv_mul_sin, deriv_mul_cos, hd2_neg,
    deriv_mul_sin, deriv_mul_cos]

private lemma iteratedDeriv_two_cube_mul (c t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3 * c) t = 6 * t * c := by
  have h1 : deriv (fun s : ℝ ↦ s ^ 3 * c) = fun s ↦ 3 * s ^ 2 * c := by
    ext s
    exact ((((hasDerivAt_pow 3 s).mul_const c).congr_deriv (by push_cast; ring))).deriv
  have h2 : deriv (fun s : ℝ ↦ 3 * s ^ 2 * c) = fun s ↦ 6 * s * c := by
    ext s
    exact (((((hasDerivAt_pow 2 s).const_mul 3).mul_const c).congr_deriv
      (by push_cast; ring))).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]

private lemma iteratedDeriv_three_cube_mul (c t : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ s ^ 3 * c) t = 6 * c := by
  have h2 : iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3 * c) = fun s ↦ 6 * s * c :=
    funext (iteratedDeriv_two_cube_mul c)
  have h3 : HasDerivAt (fun s : ℝ ↦ 6 * s * c) (6 * 1 * c) t :=
    ((hasDerivAt_id' t).const_mul 6).mul_const c
  rw [iteratedDeriv_succ, h2]
  simp [h3.deriv]

/-- Subdiffusive Caputo fractional derivative of $s \mapsto s^3$ for order $\alpha < 1$ and
$t > 0$: $({}^C D_{0^+}^\alpha (s \mapsto s^3))(t) = \frac{\Gamma(4)}{\Gamma(4 - \alpha)}
t^{3 - \alpha}$. -/
theorem caputoDeriv_cube {α t : ℝ} (hα : α < 1) (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (fun s : ℝ ↦ s ^ 3) t =
      Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α) := by
  have hcongr : EqOn (fun s : ℝ ↦ s ^ 3) (fun s : ℝ ↦ (s - 0) ^ (3 : ℝ)) (Ioo 0 t) := by
    intro s _
    dsimp only
    rw [sub_zero, ← Real.rpow_natCast s 3, Nat.cast_ofNat]
  rw [← MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDerivOrder_congr hcongr,
    MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDeriv_sub_rpow hα (by norm_num) ht,
    sub_zero]
  norm_num

/-- Superdiffusive higher-order Caputo fractional derivative of $s \mapsto s^3$ for ceiling $2$,
order $\beta < 2$, and $t > 0$: $({}^C D_{0^+}^{2, \beta} (s \mapsto s^3))(t) =
\frac{\Gamma(4)}{\Gamma(4 - \beta)} t^{3 - \beta}$. -/
theorem caputoDerivOrder_two_cube {β t : ℝ} (hβ : β < 2) (ht : 0 < t) :
    MeasureTheory.caputoDerivOrder 2 β 0 (fun s : ℝ ↦ s ^ 3) t =
      Real.Gamma 4 / Real.Gamma (4 - β) * t ^ (3 - β) := by
  have hcongr : EqOn (iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3))
      ((6 : ℝ) • fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) (Ioo 0 t) := by
    intro s _
    rw [show (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ s ^ 3 * 1 from by ext r; ring,
      iteratedDeriv_two_cube_mul 1 s, mul_one, Pi.smul_apply, smul_eq_mul, sub_zero, Real.rpow_one]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [MeasureTheory.caputoDerivOrder_def, Nat.cast_ofNat,
    MeasureTheory.riemannLiouvilleIntegral_congr hcongr,
    MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by norm_num) ht,
    show (1 : ℝ) + 1 = 2 by ring, hG2, gamma_four_eq, sub_zero,
    show (2 : ℝ) - β + 1 + 1 = 4 - β by ring, show (2 : ℝ) - β + 1 = 3 - β by ring]
  ring

private lemma caputoDeriv_cube_mul {α t : ℝ} (c : ℝ) (hα : α < 1) (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (fun s : ℝ ↦ s ^ 3 * c) t =
      Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α) * c := by
  rw [show (fun s : ℝ ↦ s ^ 3 * c) = c • (fun s : ℝ ↦ s ^ 3) from by
      ext s; simp [smul_eq_mul, mul_comm],
    ← MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDerivOrder_const_smul,
    MeasureTheory.caputoDerivOrder_one, smul_eq_mul, caputoDeriv_cube hα ht]
  ring

private lemma caputoDerivOrder_two_cube_mul {β t : ℝ} (c : ℝ) (hβ : β < 2) (ht : 0 < t) :
    MeasureTheory.caputoDerivOrder 2 β 0 (fun s : ℝ ↦ s ^ 3 * c) t =
      Real.Gamma 4 / Real.Gamma (4 - β) * t ^ (3 - β) * c := by
  rw [show (fun s : ℝ ↦ s ^ 3 * c) = c • (fun s : ℝ ↦ s ^ 3) from by
      ext s; simp [smul_eq_mul, mul_comm],
    MeasureTheory.caputoDerivOrder_const_smul, smul_eq_mul, caputoDerivOrder_two_cube hβ ht]
  ring

/-- Unified piecewise Caputo fractional derivative of $s \mapsto s^3$ for every order
$\alpha \le 2$ (covering the closed subdiffusive interval $[0, 1]$ and closed superdiffusive
interval $[1, 2]$) and every $t \ge 0$:
$({}^C D_{0^+}^\alpha (s \mapsto s^3))(t) = \frac{\Gamma(4)}{\Gamma(4 - \alpha)} t^{3 - \alpha}$. -/
theorem mixedCaputoTimeDeriv_cube {α t : ℝ} (hα : α ≤ 2) (ht : 0 ≤ t) :
    mixedCaputoTimeDeriv α (fun s : ℝ ↦ s ^ 3) t =
      Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hpow : (0 : ℝ) ^ (3 - α) = 0 := Real.zero_rpow (by linarith)
    rw [hpow, mul_zero, mixedCaputoTimeDeriv_def]
    split_ifs
    · simp [MeasureTheory.caputoDeriv_def]
    · have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) 0 :=
        hasDerivAt_pow 3 0
      simp [hd.deriv]
    · rw [show (fun s : ℝ ↦ s ^ 3) = fun s ↦ s ^ 3 * 1 from by ext s; ring,
        iteratedDeriv_two_cube_mul]; ring
    · simp [MeasureTheory.caputoDerivOrder_same]
  · rcases lt_trichotomy α 1 with hα1 | rfl | hα1
    · rw [mixedCaputoTimeDeriv_of_lt_one hα1, caputoDeriv_cube hα1 ht_pos]
    · have hG3 : Real.Gamma (4 - 1 : ℝ) = 2 := by
        rw [show (4 - 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
      rw [mixedCaputoTimeDeriv_one, hd.deriv, gamma_four_eq, hG3,
        show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    · rcases eq_or_lt_of_le hα with rfl | hα2
      · have hG2 : Real.Gamma (4 - 2 : ℝ) = 1 := by
          rw [show (4 - 2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
          norm_num [Nat.factorial]
        rw [mixedCaputoTimeDeriv_two,
          show (fun s : ℝ ↦ s ^ 3) = fun s ↦ s ^ 3 * 1 from by ext s; ring,
          iteratedDeriv_two_cube_mul 1 t, gamma_four_eq, hG2]
        norm_num
      · rw [mixedCaputoTimeDeriv_of_one_lt_lt_two hα1 hα2, caputoDerivOrder_two_cube hα2 ht_pos]

private lemma mixedCaputoTimeDeriv_cube_mul {α t : ℝ} (c : ℝ) (hα : α ≤ 2) (ht : 0 ≤ t) :
    mixedCaputoTimeDeriv α (fun s : ℝ ↦ s ^ 3 * c) t =
      Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α) * c := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hpow : (0 : ℝ) ^ (3 - α) = 0 := Real.zero_rpow (by linarith)
    rw [hpow, mul_zero, zero_mul, mixedCaputoTimeDeriv_def]
    split_ifs
    · simp [MeasureTheory.caputoDeriv_def]
    · have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 * c) (((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) * c) 0 :=
        (hasDerivAt_pow 3 0).mul_const c
      simp [hd.deriv]
    · rw [iteratedDeriv_two_cube_mul]; ring
    · simp [MeasureTheory.caputoDerivOrder_same]
  · rcases lt_trichotomy α 1 with hα1 | rfl | hα1
    · rw [mixedCaputoTimeDeriv_of_lt_one hα1, caputoDeriv_cube_mul c hα1 ht_pos]
    · have hG3 : Real.Gamma (4 - 1 : ℝ) = 2 := by
        rw [show (4 - 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 * c) (((3 : ℕ) * t ^ (3 - 1)) * c) t :=
        (hasDerivAt_pow 3 t).mul_const c
      rw [mixedCaputoTimeDeriv_one, hd.deriv, gamma_four_eq, hG3,
        show (3 - 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    · rcases eq_or_lt_of_le hα with rfl | hα2
      · have hG2 : Real.Gamma (4 - 2 : ℝ) = 1 := by
          rw [show (4 - 2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
          norm_num [Nat.factorial]
        rw [mixedCaputoTimeDeriv_two, iteratedDeriv_two_cube_mul c t, gamma_four_eq, hG2]
        norm_num
      · rw [mixedCaputoTimeDeriv_of_one_lt_lt_two hα1 hα2,
          caputoDerivOrder_two_cube_mul c hα2 ht_pos]

/-! ### Fixed and Variable-Order FODE and 1D FPDE Exact Benchmarks -/

/-- Exactness of the cubic solution $u(t) = t^3$ for fixed- and variable-order Caputo FODEs
${}_0^C D_t^{\alpha(t)} u(t) = \frac{\Gamma(4)}{\Gamma(4 - \alpha(t))} t^{3 - \alpha(t)}$ with
initial value $u(0) = 0$ for every $t \ge 0$ and $\alpha(t) \le 1$ (in particular $t \in [0, 1]$
and $\alpha(t) \in [0, 1]$). -/
theorem fodeCubicExact (α : ℝ → ℝ) :
    (0 : ℝ) ^ 3 = 0 ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → α t ≤ 1 →
        mixedCaputoTimeDeriv (α t) (fun s : ℝ ↦ s ^ 3) t =
          Real.Gamma 4 / Real.Gamma (4 - α t) * t ^ (3 - α t) :=
  ⟨by norm_num, fun _ ht hα ↦ mixedCaputoTimeDeriv_cube (by linarith) ht⟩

/-- Separable one-dimensional benchmark solution $u(x, t) = t^3 \sin(x)$ on $[0, \pi] \times
[0, 1]$. -/
@[expose] noncomputable def sineCubicSol (x t : ℝ) : ℝ := t ^ 3 * Real.sin x

/-- Definitional expansion of `sineCubicSol`. -/
lemma sineCubicSol_def (x t : ℝ) : sineCubicSol x t = t ^ 3 * Real.sin x := rfl

@[simp, grind =]
lemma sineCubicSol_apply (x t : ℝ) : sineCubicSol x t = t ^ 3 * Real.sin x := rfl

/-- Exactness of $u(x, t) = t^3 \sin(x)$ for the fixed, time-variable, and space-time-variable
one-dimensional Caputo FPDEs with homogeneous Dirichlet boundary conditions on $[0, \pi]$,
homogeneous initial position and velocity at $t = 0$, and forcing
$\frac{\Gamma(4)}{\Gamma(4 - \alpha(x, t))} t^{3 - \alpha(x, t)} \sin(x) + t^3 \sin(x)$
for all $t \ge 0$ and $\alpha(x, t) \le 1$ (including $[0, 1]$). -/
theorem fpde1DSineCubicExact (α : ℝ → ℝ → ℝ) :
    (∀ t : ℝ, sineCubicSol 0 t = 0 ∧ sineCubicSol Real.pi t = 0) ∧
      (∀ x : ℝ, sineCubicSol x 0 = 0 ∧ deriv (fun s : ℝ ↦ sineCubicSol x s) 0 = 0) ∧
      (∀ x t : ℝ, 0 ≤ t → α x t ≤ 1 →
        mixedCaputoTimeDeriv (α x t) (fun s : ℝ ↦ sineCubicSol x s) t =
          iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x +
            (Real.Gamma 4 / Real.Gamma (4 - α x t) * t ^ (3 - α x t) * Real.sin x +
              t ^ 3 * Real.sin x)) := by
  refine ⟨fun t ↦ ?_, fun x ↦ ?_, fun x t ht hα ↦ ?_⟩
  · simp
  · refine ⟨by simp, ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 * Real.sin x)
        (((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) * Real.sin x) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).mul_const (Real.sin x)
    simp [hd.deriv]
  · simp only [sineCubicSol_def]
    rw [mixedCaputoTimeDeriv_cube_mul (Real.sin x) (by linarith) ht,
      iteratedDeriv_two_mul_sin (t ^ 3) x]
    ring

/-- Time-dependent variable fractional order $\alpha(t) = \frac{1}{2} \sin^2(t)$. -/
@[expose] noncomputable def timeVarOrder (t : ℝ) : ℝ := 1 / 2 * Real.sin t ^ 2

/-- Definitional expansion of `timeVarOrder`. -/
lemma timeVarOrder_def (t : ℝ) : timeVarOrder t = 1 / 2 * Real.sin t ^ 2 := rfl

/-- The time-dependent order `timeVarOrder t` satisfies $0 \le \alpha(t) \le \frac{1}{2} < 1$
for every $t \in \mathbb{R}$. -/
theorem timeVarOrder_mem_Icc (t : ℝ) : timeVarOrder t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [timeVarOrder_def]
  exact ⟨mul_nonneg (by norm_num) (sq_nonneg _),
    by nlinarith [Real.sin_sq_le_one t]⟩

/-- The cubic sine profile `sineCubicSol` reduces the continuous $L^1$ FPDE residual integral
over $[0, \pi] \times [0, 1]$ with variable order `timeVarOrder` identically to $0$. -/
theorem fpde1DTimeVar_loss_eq_zero :
    (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..Real.pi,
      |mixedCaputoTimeDeriv (timeVarOrder t) (fun s : ℝ ↦ sineCubicSol x s) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x -
        (Real.Gamma 4 / Real.Gamma (4 - timeVarOrder t) * t ^ (3 - timeVarOrder t) * Real.sin x +
          t ^ 3 * Real.sin x)|) = 0 := by
  have hinner : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..Real.pi,
        |mixedCaputoTimeDeriv (timeVarOrder t) (fun s : ℝ ↦ sineCubicSol x s) t -
          iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x -
          (Real.Gamma 4 / Real.Gamma (4 - timeVarOrder t) * t ^ (3 - timeVarOrder t) *
            Real.sin x + t ^ 3 * Real.sin x)|) = 0 := by
    intro t ht
    have hα : timeVarOrder t ≤ 1 := le_trans (timeVarOrder_mem_Icc t).2 (by norm_num)
    have hzero : ∀ x : ℝ,
        |mixedCaputoTimeDeriv (timeVarOrder t) (fun s : ℝ ↦ sineCubicSol x s) t -
          iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x -
          (Real.Gamma 4 / Real.Gamma (4 - timeVarOrder t) * t ^ (3 - timeVarOrder t) *
            Real.sin x + t ^ 3 * Real.sin x)| = 0 := fun x ↦ by
      have heq := (fpde1DSineCubicExact (fun _ s ↦ timeVarOrder s)).2.2 x t ht.1.le hα
      rw [heq]
      simp
    rw [intervalIntegral.integral_congr fun x _ ↦ hzero x, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_eq_zero_of_forall_eq_zero hinner

/-- Space-time-dependent fractional order $\alpha(x, t) = \frac{1}{2} \sin(x) t^2$. -/
@[expose] noncomputable def spaceTimeVarOrder (x t : ℝ) : ℝ := 1 / 2 * Real.sin x * t ^ 2

/-- Definitional expansion of `spaceTimeVarOrder`. -/
lemma spaceTimeVarOrder_def (x t : ℝ) : spaceTimeVarOrder x t = 1 / 2 * Real.sin x * t ^ 2 := rfl

/-- On $[0, \pi] \times [0, 1]$, `spaceTimeVarOrder x t` takes values in $[0, \frac{1}{2}]$ and
hence strictly below $1$. -/
theorem spaceTimeVarOrder_mem_Icc {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : spaceTimeVarOrder x t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [spaceTimeVarOrder_def]
  have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  have hsin_le : Real.sin x ≤ 1 := Real.sin_le_one x
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) hsin_nn) ht2_nn, by nlinarith⟩

/-- On $[0, \pi] \times [0, 1]$, `sineCubicSol` satisfies the space-time variable-order Caputo
FPDE with fractional order `spaceTimeVarOrder`. -/
theorem fpde1DSpaceTimeVar_exact {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mixedCaputoTimeDeriv (spaceTimeVarOrder x t) (fun s : ℝ ↦ sineCubicSol x s) t =
      iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x +
        (Real.Gamma 4 / Real.Gamma (4 - spaceTimeVarOrder x t) *
            t ^ (3 - spaceTimeVarOrder x t) * Real.sin x +
          t ^ 3 * Real.sin x) := by
  have hα : spaceTimeVarOrder x t ≤ 1 :=
    le_trans (spaceTimeVarOrder_mem_Icc hx ht).2 (by norm_num)
  exact (fpde1DSineCubicExact spaceTimeVarOrder).2.2 x t ht.1 hα

/-! ### Section 4.1.3 Two-Term TFMDWE and Errata Item 1 Counterexample -/

/-- Exact two-term forcing function
$f(x, t) = \frac{\Gamma(4)}{\Gamma(4 - \alpha(x, t))} t^{3 - \alpha(x, t)} \sin(x) +
\frac{\Gamma(4)}{\Gamma(4 - \beta(x, t))} t^{3 - \beta(x, t)} \sin(x) + t^3 \sin(x)$
for the benchmark $u(x, t) = t^3 \sin(x)$. -/
@[expose] noncomputable def twoTermBenchmarkForcing (α β : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.Gamma 4 / Real.Gamma (4 - α x t) * t ^ (3 - α x t) * Real.sin x +
    Real.Gamma 4 / Real.Gamma (4 - β x t) * t ^ (3 - β x t) * Real.sin x +
    t ^ 3 * Real.sin x

/-- Definitional expansion of `twoTermBenchmarkForcing`. -/
lemma twoTermBenchmarkForcing_def (α β : ℝ → ℝ → ℝ) (x t : ℝ) :
    twoTermBenchmarkForcing α β x t =
      Real.Gamma 4 / Real.Gamma (4 - α x t) * t ^ (3 - α x t) * Real.sin x +
        Real.Gamma 4 / Real.Gamma (4 - β x t) * t ^ (3 - β x t) * Real.sin x +
        t ^ 3 * Real.sin x := rfl

@[simp, grind =]
lemma twoTermBenchmarkForcing_apply (α β : ℝ → ℝ → ℝ) (x t : ℝ) :
    twoTermBenchmarkForcing α β x t =
      Real.Gamma 4 / Real.Gamma (4 - α x t) * t ^ (3 - α x t) * Real.sin x +
        Real.Gamma 4 / Real.Gamma (4 - β x t) * t ^ (3 - β x t) * Real.sin x +
        t ^ 3 * Real.sin x := rfl

/-- Repaired two-term TFMDWE exactness theorem: for any fractional orders $\alpha(x, t) \le 1$
and $\beta(x, t) \le 2$ (covering $\alpha \in [0, 1]$ and $\beta \in [1, 2]$) and $t \ge 0$,
$u(x, t) = t^3 \sin(x)$ satisfies
${}_0^C D_t^{\alpha(x, t)} u + {}_0^C D_t^{\beta(x, t)} u = \partial_x^2 u + f(x, t)$
with homogeneous Dirichlet boundary conditions on $[0, \pi]$ and vanishing initial position and
velocity at $t = 0$. -/
theorem twoTermBenchmark_exact (α β : ℝ → ℝ → ℝ) :
    (∀ t : ℝ, sineCubicSol 0 t = 0 ∧ sineCubicSol Real.pi t = 0) ∧
      (∀ x : ℝ, sineCubicSol x 0 = 0 ∧ deriv (fun s : ℝ ↦ sineCubicSol x s) 0 = 0) ∧
      (∀ x t : ℝ, 0 ≤ t → α x t ≤ 1 → β x t ≤ 2 →
        mixedCaputoTimeDeriv (α x t) (fun s : ℝ ↦ sineCubicSol x s) t +
            mixedCaputoTimeDeriv (β x t) (fun s : ℝ ↦ sineCubicSol x s) t =
          iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x +
            twoTermBenchmarkForcing α β x t) := by
  refine ⟨(fpde1DSineCubicExact α).1, (fpde1DSineCubicExact α).2.1, fun x t ht hα hβ ↦ ?_⟩
  simp only [sineCubicSol_def, twoTermBenchmarkForcing_def]
  rw [mixedCaputoTimeDeriv_cube_mul (Real.sin x) (by linarith) ht,
    mixedCaputoTimeDeriv_cube_mul (Real.sin x) hβ ht, iteratedDeriv_two_mul_sin (t ^ 3) x]
  ring

/-- Counterexample to the literal single-term display in Section 4.1.3: at $\alpha \equiv 1/2$,
$\beta \equiv 3/2$, and $(x, t) = (\pi/2, 1/2) \in (0, \pi) \times (0, 1)$, the single-term
left-hand side fails to equal $\partial_x^2 u + f$ for $u(x, t) = t^3 \sin(x)$. -/
theorem twoTermBenchmark_not_singleTermEq :
    MeasureTheory.caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ sineCubicSol (Real.pi / 2) s) (1 / 2) ≠
      iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ (1 / 2)) (Real.pi / 2) +
        twoTermBenchmarkForcing (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 3 / 2) (Real.pi / 2) (1 / 2) := by
  have h1 := (fpde1DSineCubicExact (fun _ _ ↦ (1 / 2 : ℝ))).2.2 (Real.pi / 2) (1 / 2)
    (by norm_num) (by norm_num)
  rw [mixedCaputoTimeDeriv_of_lt_one (by norm_num)] at h1
  intro heq
  rw [h1, twoTermBenchmarkForcing_def, Real.sin_pi_div_two] at heq
  have hG4 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
  have hG52 : 0 < Real.Gamma (4 - 3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hrpow : 0 < (1 / 2 : ℝ) ^ (3 - 3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos : 0 < Real.Gamma 4 / Real.Gamma (4 - 3 / 2) * (1 / 2 : ℝ) ^ (3 - 3 / 2 : ℝ) * 1 := by
    positivity
  linarith

/-! ### Section 4.5 High-Dimensional FPDE and Errata Item 2 Counterexample -/

/-- High-dimensional separable benchmark solution
$u(\mathbf{x}, t) = t^3 \prod_{i = 1}^d \sin(x_i)$ on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
@[expose] noncomputable def highDimBenchmarkSol
    (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  t ^ 3 * ∏ i : Fin d, Real.sin (x i)

/-- Definitional expansion of `highDimBenchmarkSol`. -/
lemma highDimBenchmarkSol_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    highDimBenchmarkSol d x t = t ^ 3 * ∏ i : Fin d, Real.sin (x i) := rfl

@[simp, grind =]
lemma highDimBenchmarkSol_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    highDimBenchmarkSol d x t = t ^ 3 * ∏ i : Fin d, Real.sin (x i) := rfl

private lemma coord_add_smul_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) (ξ : ℝ) :
    (x + ξ • EuclideanSpace.single i (1 : ℝ)) j = x j + if j = i then ξ else 0 := by
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> ring

/-- Exact spatial Laplacian identity for `highDimBenchmarkSol`:
$\sum_{i = 1}^d \partial_{x_i}^2 u(\mathbf{x}, t) = -d \, u(\mathbf{x}, t)$. -/
theorem highDimBenchmarkSol_laplacian (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (∑ i : Fin d,
      iteratedDeriv 2 (fun ξ : ℝ ↦
        highDimBenchmarkSol d (x + ξ • EuclideanSpace.single i 1) t) 0) =
      -(d : ℝ) * highDimBenchmarkSol d x t := by
  have hterm : ∀ i : Fin d,
      iteratedDeriv 2 (fun ξ : ℝ ↦
        highDimBenchmarkSol d (x + ξ • EuclideanSpace.single i 1) t) 0 =
      -highDimBenchmarkSol d x t := by
    intro i
    let c : ℝ := t ^ 3 * ∏ j ∈ Finset.univ.erase i, Real.sin (x j)
    have hfun : (fun ξ : ℝ ↦ highDimBenchmarkSol d (x + ξ • EuclideanSpace.single i 1) t) =
        fun ξ : ℝ ↦ c * Real.sin (x i + ξ) := by
      ext ξ
      rw [highDimBenchmarkSol_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hcoord : ∀ j ∈ Finset.univ.erase i,
          Real.sin ((x + ξ • EuclideanSpace.single i (1 : ℝ)) j) = Real.sin (x j) := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [coord_add_smul_single, ite_eq_right_iff.mpr fun h ↦ absurd h hji, add_zero]
      rw [Finset.prod_congr rfl hcoord, coord_add_smul_single,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      dsimp only [c]
      ring
    have hd1 : deriv (fun ξ : ℝ ↦ c * Real.sin (x i + ξ)) =
        fun ξ : ℝ ↦ c * Real.cos (x i + ξ) := by
      ext ξ
      have hlin : HasDerivAt (fun r : ℝ ↦ x i + r) 1 ξ :=
        (hasDerivAt_id' ξ).const_add (x i)
      exact ((((Real.hasDerivAt_sin (x i + ξ)).comp ξ hlin).const_mul c).congr_deriv
        (by ring)).deriv
    have hd2 : deriv (fun ξ : ℝ ↦ c * Real.cos (x i + ξ)) =
        fun ξ : ℝ ↦ -(c * Real.sin (x i + ξ)) := by
      ext ξ
      have hlin : HasDerivAt (fun r : ℝ ↦ x i + r) 1 ξ :=
        (hasDerivAt_id' ξ).const_add (x i)
      exact ((((Real.hasDerivAt_cos (x i + ξ)).comp ξ hlin).const_mul c).congr_deriv
        (by ring)).deriv
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
    dsimp only
    rw [add_zero, highDimBenchmarkSol_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    dsimp only [c]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Repaired $d$-dimensional variable-order FPDE exactness theorem on $[0, \pi]^d \times [0, 1]$:
`highDimBenchmarkSol` vanishes on the boundary of $[0, \pi]^d$, has zero initial position and
velocity at $t = 0$, and satisfies ${}_0^C D_t^{\alpha(t)} u = \Delta u + f$ for all $t \ge 0$
and $\alpha(t) \le 1$ (including $\alpha(t) \in [0, 1]$) with the dimension-scaled Laplacian
cancellation term $+ d \, t^3 \prod_{i=1}^d \sin(x_i)$. -/
theorem highDimBenchmark_exact (d : ℕ) (α : ℝ → ℝ) :
    (∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        (∃ i : Fin d, x i = 0 ∨ x i = Real.pi) → highDimBenchmarkSol d x t = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        highDimBenchmarkSol d x 0 = 0 ∧
          deriv (fun s : ℝ ↦ highDimBenchmarkSol d x s) 0 = 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 ≤ t → α t ≤ 1 →
        mixedCaputoTimeDeriv (α t) (fun s : ℝ ↦ highDimBenchmarkSol d x s) t =
          (∑ i : Fin d,
            iteratedDeriv 2 (fun ξ : ℝ ↦
              highDimBenchmarkSol d (x + ξ • EuclideanSpace.single i 1) t) 0) +
            (Real.Gamma 4 / Real.Gamma (4 - α t) * t ^ (3 - α t) *
                (∏ i : Fin d, Real.sin (x i)) +
              (d : ℝ) * t ^ 3 * ∏ i : Fin d, Real.sin (x i))) := by
  refine ⟨fun x t ⟨i, hi⟩ ↦ ?_, fun x ↦ ?_, fun x t ht hα ↦ ?_⟩
  · have hsin : Real.sin (x i) = 0 := by rcases hi with h | h <;> simp [h]
    rw [highDimBenchmarkSol_def, Finset.prod_eq_zero (Finset.mem_univ i) hsin, mul_zero]
  · refine ⟨by simp, ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 * ∏ i : Fin d, Real.sin (x i))
        (((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) * ∏ i : Fin d, Real.sin (x i)) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).mul_const _
    simp [hd.deriv]
  · rw [highDimBenchmarkSol_laplacian, highDimBenchmarkSol_def]
    simp only [highDimBenchmarkSol_def]
    rw [mixedCaputoTimeDeriv_cube_mul (∏ i : Fin d, Real.sin (x i)) (by linarith) ht]
    ring

/-- Counterexample to the literal unscaled forcing display in Section 4.5 at $d = 2$: at
$\mathbf{x}_0 = (\pi/2, \pi/2) \in (0, \pi)^2$, $t = 1/2 \in (0, 1)$, and $\alpha = 1/2$, omitting
the factor $d = 2$ on $+ t^3 \prod_i \sin(x_i)$ breaks equality in the PDE. -/
theorem highDimBenchmark_printedForcing_ne_at_dim_two :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2)
    MeasureTheory.caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ highDimBenchmarkSol 2 x₀ s) (1 / 2) ≠
      (∑ i : Fin 2,
        iteratedDeriv 2 (fun ξ : ℝ ↦
          highDimBenchmarkSol 2 (x₀ + ξ • EuclideanSpace.single i 1) (1 / 2)) 0) +
        (Real.Gamma 4 / Real.Gamma (4 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (3 - (1 / 2 : ℝ)) *
            (∏ i : Fin 2, Real.sin (x₀ i)) +
          (1 / 2 : ℝ) ^ 3 * ∏ i : Fin 2, Real.sin (x₀ i)) := by
  intro x₀
  have hprod : ∏ i : Fin 2, Real.sin (x₀ i) = 1 := by
    simp [x₀, Real.sin_pi_div_two]
  have hex := (highDimBenchmark_exact 2 (fun _ ↦ (1 / 2 : ℝ))).2.2 x₀ (1 / 2)
    (by norm_num) (by norm_num)
  rw [mixedCaputoTimeDeriv_of_lt_one (by norm_num)] at hex
  intro heq
  rw [hex, hprod] at heq
  norm_num at heq

/-! ### Inverse Fractional-Order Identifiability -/

/-- Fractional power-law response factor
$\Phi_t(\alpha) = \frac{\Gamma(4)}{\Gamma(4 - \alpha)} t^{3 - \alpha}$ associated with the
cubic Caputo derivative $({}^C D_{0^+}^\alpha (s \mapsto s^3))(t)$. -/
@[expose] noncomputable def cubicCaputoFactor (t α : ℝ) : ℝ :=
  Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α)

/-- Definitional expansion of `cubicCaputoFactor`. -/
lemma cubicCaputoFactor_def (t α : ℝ) :
    cubicCaputoFactor t α = Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α) := rfl

@[simp, grind =]
lemma cubicCaputoFactor_apply (t α : ℝ) :
    cubicCaputoFactor t α = Real.Gamma 4 / Real.Gamma (4 - α) * t ^ (3 - α) := rfl

/-- For every fixed time $t \in (0, 1]$, the map
$\alpha \mapsto \frac{\Gamma(4)}{\Gamma(4 - \alpha)} t^{3 - \alpha}$ is strictly increasing on
$[0, 1]$. -/
theorem strictMonoOn_cubicCaputoFactor {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    StrictMonoOn (cubicCaputoFactor t) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hG4 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
  have hG2_pos : 0 < Real.Gamma (4 - α₂) := Real.Gamma_pos_of_pos (by linarith [hα₂.2])
  have hG_lt : Real.Gamma (4 - α₂) < Real.Gamma (4 - α₁) :=
    Real.Gamma_strictMonoOn_Ici (show (2 : ℝ) ≤ 4 - α₂ by linarith [hα₂.2])
      (show (2 : ℝ) ≤ 4 - α₁ by linarith [hα₁.2]) (by linarith)
  have hdiv_lt : Real.Gamma 4 / Real.Gamma (4 - α₁) < Real.Gamma 4 / Real.Gamma (4 - α₂) :=
    div_lt_div_of_pos_left hG4 hG2_pos hG_lt
  have hrpow_le : t ^ (3 - α₁) ≤ t ^ (3 - α₂) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  have hrpow_pos : 0 < t ^ (3 - α₁) := Real.rpow_pos_of_pos ht.1 _
  have hdiv_pos : 0 < Real.Gamma 4 / Real.Gamma (4 - α₂) := div_pos hG4 hG2_pos
  simp only [cubicCaputoFactor_def]
  calc Real.Gamma 4 / Real.Gamma (4 - α₁) * t ^ (3 - α₁)
      < Real.Gamma 4 / Real.Gamma (4 - α₂) * t ^ (3 - α₁) :=
        mul_lt_mul_of_pos_right hdiv_lt hrpow_pos
    _ ≤ Real.Gamma 4 / Real.Gamma (4 - α₂) * t ^ (3 - α₂) :=
        mul_le_mul_of_nonneg_left hrpow_le hdiv_pos.le

/-- Pointwise inverse identifiability: at any $t \in (0, 1]$, two fractional orders
$\alpha_1, \alpha_2 \in [0, 1]$ producing the same cubic Caputo forcing factor must coincide. -/
theorem cubicCaputoOrder_unique {t α₁ α₂ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : cubicCaputoFactor t α₁ = cubicCaputoFactor t α₂) : α₁ = α₂ :=
  (strictMonoOn_cubicCaputoFactor ht).injOn hα₁ hα₂ heq

/-- Inverse FODE identifiability: for $u(t) = t^3$ and any $t \in (0, 1]$, fractional orders
$\alpha_1, \alpha_2 \in [0, 1]$ generating the same Caputo derivative ${}_0^C D_t^{\alpha_i} u(t)$
are uniquely determined ($\alpha_1 = \alpha_2$). -/
theorem fodeCubicOrder_unique {t α₁ α₂ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : mixedCaputoTimeDeriv α₁ (fun s : ℝ ↦ s ^ 3) t =
      mixedCaputoTimeDeriv α₂ (fun s : ℝ ↦ s ^ 3) t) : α₁ = α₂ := by
  rw [mixedCaputoTimeDeriv_cube (by linarith [hα₁.2]) ht.1.le,
    mixedCaputoTimeDeriv_cube (by linarith [hα₂.2]) ht.1.le] at heq
  exact cubicCaputoOrder_unique ht hα₁ hα₂ heq

/-- Inverse 1D and spatiotemporal FPDE identifiability: at any interior point $(x, t) \in (0, \pi)
\times (0, 1]$, matching the fractional forcing response for $u(x, t) = t^3 \sin(x)$ uniquely
determines $\alpha_1 = \alpha_2 \in [0, 1]$. -/
theorem fpde1DSineCubicOrder_unique {x t α₁ α₂ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : mixedCaputoTimeDeriv α₁ (fun s : ℝ ↦ sineCubicSol x s) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x =
      mixedCaputoTimeDeriv α₂ (fun s : ℝ ↦ sineCubicSol x s) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x) : α₁ = α₂ := by
  have h1 := (fpde1DSineCubicExact (fun _ _ ↦ α₁)).2.2 x t ht.1.le hα₁.2
  have h2 := (fpde1DSineCubicExact (fun _ _ ↦ α₂)).2.2 x t ht.1.le hα₂.2
  have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have hfac : cubicCaputoFactor t α₁ * Real.sin x = cubicCaputoFactor t α₂ * Real.sin x := by
    have hsub1 : mixedCaputoTimeDeriv α₁ (fun s : ℝ ↦ sineCubicSol x s) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x =
        cubicCaputoFactor t α₁ * Real.sin x + t ^ 3 * Real.sin x := by
      rw [h1, cubicCaputoFactor_def]; ring
    have hsub2 : mixedCaputoTimeDeriv α₂ (fun s : ℝ ↦ sineCubicSol x s) t -
        iteratedDeriv 2 (fun ξ : ℝ ↦ sineCubicSol ξ t) x =
        cubicCaputoFactor t α₂ * Real.sin x + t ^ 3 * Real.sin x := by
      rw [h2, cubicCaputoFactor_def]; ring
    linarith
  exact cubicCaputoOrder_unique ht hα₁ hα₂ (mul_right_cancel₀ hsin hfac)

/-! ### Section 4.6 Additive Forcing Noise Perturbation Bounds -/

/-- Additive noisy forcing $f(x, t) = \hat{f}(x, t) + \eta(x, t)$. -/
@[expose] def noisyForcing (fHat noise : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fHat p + noise p

/-- Definitional expansion of `noisyForcing`. -/
lemma noisyForcing_def (fHat noise : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    noisyForcing fHat noise p = fHat p + noise p := rfl

@[simp, grind =]
lemma noisyForcing_apply (fHat noise : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    noisyForcing fHat noise p = fHat p + noise p := rfl

/-- Pointwise physics residual shift under additive forcing noise:
$D u(p) - (\hat{f}(p) + \eta(p)) = (D u(p) - \hat{f}(p)) - \eta(p)$. -/
theorem noisyForcingResidual_sub_eq (D : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ)
    (fHat noise : ℝ × ℝ → ℝ) (u : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) :
    NeuralNetwork.physicsResidual D (noisyForcing fHat noise) u p =
      NeuralNetwork.physicsResidual D fHat u p - noise p := by
  rw [NeuralNetwork.physicsResidual_apply, NeuralNetwork.physicsResidual_apply,
    noisyForcing_apply]
  ring

private lemma sqrt_physicsLoss_eq_rmse {ι : Type*} [Fintype ι]
    (D : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ) (f : ℝ × ℝ → ℝ) (pts : ι → ℝ × ℝ) (u : (ℝ × ℝ) → ℝ) :
    Real.sqrt (NeuralNetwork.physicsLoss D f pts u) =
      rootMeanSquareError (fun i ↦ D u (pts i)) (fun i ↦ f (pts i)) := by
  rw [NeuralNetwork.physicsLoss_def, rootMeanSquareError_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]

/-- Root-mean-square residual perturbation bound under additive forcing noise:
$\sqrt{\mathcal{L}_{\mathrm{res}}(u; \hat{f} + \eta)} \le
\sqrt{\mathcal{L}_{\mathrm{res}}(u; \hat{f})} + \mathrm{RMSE}(\eta \circ \mathrm{pts}, 0)$. -/
theorem sqrt_physicsLoss_noisyForcing_le {ι : Type*} [Fintype ι]
    (D : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ) (fHat noise : ℝ × ℝ → ℝ) (pts : ι → ℝ × ℝ)
    (u : (ℝ × ℝ) → ℝ) :
    Real.sqrt (NeuralNetwork.physicsLoss D (noisyForcing fHat noise) pts u) ≤
      Real.sqrt (NeuralNetwork.physicsLoss D fHat pts u) +
        rootMeanSquareError (noise ∘ pts) 0 := by
  rw [sqrt_physicsLoss_eq_rmse, sqrt_physicsLoss_eq_rmse]
  have htri := rootMeanSquareError_triangle
    (fun i ↦ D u (pts i)) (fun i ↦ fHat (pts i)) (fun i ↦ noisyForcing fHat noise (pts i))
  have hnoise :
      rootMeanSquareError (fun i ↦ fHat (pts i)) (fun i ↦ noisyForcing fHat noise (pts i)) =
        rootMeanSquareError (noise ∘ pts) 0 := by
    rw [rootMeanSquareError_def, rootMeanSquareError_def]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [noisyForcing_apply, Function.comp_apply, Pi.zero_apply]
    ring
  rwa [hnoise] at htri

/-- Mean-squared residual perturbation bound under additive forcing noise:
$\mathcal{L}_{\mathrm{res}}(u; \hat{f} + \eta) \le 2\,\mathcal{L}_{\mathrm{res}}(u; \hat{f}) +
\frac{2}{|\iota|} \sum_i \eta(\mathrm{pts}_i)^2$. -/
theorem physicsLoss_noisyForcing_le {ι : Type*} [Fintype ι]
    (D : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ) (fHat noise : ℝ × ℝ → ℝ) (pts : ι → ℝ × ℝ)
    (u : (ℝ × ℝ) → ℝ) :
    NeuralNetwork.physicsLoss D (noisyForcing fHat noise) pts u ≤
      2 * NeuralNetwork.physicsLoss D fHat pts u +
        2 * ((∑ i : ι, noise (pts i) ^ 2) / (Fintype.card ι : ℝ)) := by
  rw [NeuralNetwork.physicsLoss_def, NeuralNetwork.physicsLoss_def, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [noisyForcingResidual_sub_eq, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (NeuralNetwork.physicsResidual D fHat u (pts i) + noise (pts i))]

/-! ### Section 4.6.1 Discontinuous Fractional Order and Errata Item 3 -/

/-- Piecewise-defined discontinuous fractional order $\alpha_{\mathrm{true}}$:
$\alpha_{\mathrm{true}}(t) = t$ on $[0, 1/2)$, $9/10$ on $[1/2, 1)$, and $0$ otherwise. -/
@[expose] noncomputable def discontinuousAlphaTrue (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < 1 / 2 then t
  else if 1 / 2 ≤ t ∧ t < 1 then 9 / 10
  else 0

/-- Definitional expansion of `discontinuousAlphaTrue`. -/
lemma discontinuousAlphaTrue_def (t : ℝ) :
    discontinuousAlphaTrue t =
      if 0 ≤ t ∧ t < 1 / 2 then t else if 1 / 2 ≤ t ∧ t < 1 then 9 / 10 else 0 := rfl

/-- For every $t \in \mathbb{R}$, `discontinuousAlphaTrue t` lies in $[0, 1)$
(in fact $[0, 9/10]$). -/
theorem discontinuousAlphaTrue_mem_Ico (t : ℝ) :
    discontinuousAlphaTrue t ∈ Set.Ico (0 : ℝ) 1 := by
  rw [discontinuousAlphaTrue_def]
  split_ifs with h1 h2
  · exact ⟨h1.1, h1.2.trans (by norm_num)⟩
  · norm_num
  · norm_num

/-- Continuity at $t = 0$ (Errata Item 3): because $\lim_{t \to 0^-} 0 = 0 = \lim_{t \to 0^+} t =
\alpha_{\mathrm{true}}(0)$, `discontinuousAlphaTrue` is continuous at $0$. -/
theorem continuousAt_discontinuousAlphaTrue_zero :
    ContinuousAt discontinuousAlphaTrue 0 := by
  have hev : discontinuousAlphaTrue =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ max t 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t (ht : t < 1 / 2)
    rw [discontinuousAlphaTrue_def]
    by_cases h0 : 0 ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0, ht⟩ h, max_eq_left h0]
    · have ht_lt : t < 0 := lt_of_not_ge h0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h0,
        ite_eq_right_iff.mpr fun h ↦ by linarith [h.1], max_eq_right ht_lt.le]
  exact ((continuous_id.max continuous_const).continuousAt).congr hev.symm

/-- Jump discontinuity at $t = 1/2$: `discontinuousAlphaTrue` is not continuous at $1/2$. -/
theorem not_continuousAt_discontinuousAlphaTrue_half :
    ¬ ContinuousAt discontinuousAlphaTrue (1 / 2) := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hcont) (1 / 5) (by norm_num)
  let t₀ : ℝ := max (1 / 4) (1 / 2 - δ / 2)
  have ht₀_ge : 0 ≤ t₀ := le_trans (by norm_num) (le_max_left _ _)
  have ht₀_lt : t₀ < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hdist : dist t₀ (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right (1 / 4) (1 / 2 - δ / 2)]
  have hval_t₀ : discontinuousAlphaTrue t₀ = t₀ := by
    simp only [discontinuousAlphaTrue_def, ht₀_ge, ht₀_lt, and_self, ↓reduceIte]
  have hval_half : discontinuousAlphaTrue (1 / 2) = 9 / 10 := by
    norm_num [discontinuousAlphaTrue_def]
  have hclose := hδ hdist
  rw [hval_t₀, hval_half, Real.dist_eq, abs_of_neg (by linarith)] at hclose
  linarith

/-- Jump discontinuity at $t = 1$: `discontinuousAlphaTrue` is not continuous at $1$. -/
theorem not_continuousAt_discontinuousAlphaTrue_one :
    ¬ ContinuousAt discontinuousAlphaTrue 1 := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hcont) (1 / 2) (by norm_num)
  let t₀ : ℝ := max (3 / 4) (1 - δ / 2)
  have ht₀_ge : 1 / 2 ≤ t₀ := le_trans (by norm_num) (le_max_left _ _)
  have ht₀_lt : t₀ < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist t₀ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right (3 / 4) (1 - δ / 2)]
  have hval_t₀ : discontinuousAlphaTrue t₀ = 9 / 10 := by
    rw [discontinuousAlphaTrue_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht₀_ge, ht₀_lt⟩ h]
  have hval_one : discontinuousAlphaTrue 1 = 0 := by
    norm_num [discontinuousAlphaTrue_def]
  have hclose := hδ hdist
  rw [hval_t₀, hval_one, Real.dist_eq, abs_of_pos (by norm_num)] at hclose
  norm_num at hclose

/-- Exactness and inverse uniqueness for the discontinuous fractional-order FODE benchmark:
at every $t \in (0, 1]$, $u(t) = t^3$ solves the FODE with fractional order
`discontinuousAlphaTrue`, and `discontinuousAlphaTrue t` is uniquely determined by the
resulting Caputo derivative among all orders in $[0, 1]$. -/
theorem discontinuousAlphaTrue_fode_exact_and_unique {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    mixedCaputoTimeDeriv (discontinuousAlphaTrue t) (fun s : ℝ ↦ s ^ 3) t =
        Real.Gamma 4 / Real.Gamma (4 - discontinuousAlphaTrue t) *
          t ^ (3 - discontinuousAlphaTrue t) ∧
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        mixedCaputoTimeDeriv α (fun s : ℝ ↦ s ^ 3) t =
          mixedCaputoTimeDeriv (discontinuousAlphaTrue t) (fun s : ℝ ↦ s ^ 3) t →
        α = discontinuousAlphaTrue t := by
  refine ⟨mixedCaputoTimeDeriv_cube (by linarith [(discontinuousAlphaTrue_mem_Ico t).2]) ht.1.le,
    fun α hα heq ↦ ?_⟩
  exact fodeCubicOrder_unique ht hα
    ⟨(discontinuousAlphaTrue_mem_Ico t).1, (discontinuousAlphaTrue_mem_Ico t).2.le⟩ heq

/-! ### Section 2 Semi-Discrete Remainder Sign Counterexample -/

/-- Counterexample to the printed `+ (K₁ R_t^1 + K₂ R_t^2)` remainder sign in Section 2
Eqs. (16)–(17) (`twoTermSemiDiscrete_eq` proves the sharp sign is `-(K₁ R₁ + K₂ R₂)`): for
$u(x, t) = t^2 \sin(x)$ at $x = \pi / 2$, $K_1 = K_2 = 1$, $\alpha = 1 / 2$, $\beta = 3 / 2$,
$\tau = 1$, and $n = 1$, flipping the sign of the temporal residual sum breaks the collocated
semi-discrete identity. -/
theorem twoTermSemiDiscrete_printedSign_ne :
    let u : ℝ → ℝ → ℝ := fun x t ↦ t ^ 2 * Real.sin x
    let f : ℝ → ℝ → ℝ := fun x t ↦
      1 * MeasureTheory.caputoDeriv (1 / 2) 0 (fun s ↦ u x s) t +
        1 * MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun s ↦ u x s) t -
        iteratedDerivWithin 2 (fun ξ ↦ u ξ t) (Set.Icc 0 Real.pi) x
    1 * caputoL1Diff (1 / 2) 1 (fun k ↦ u (Real.pi / 2) ((k : ℝ) * 1)) 1 +
        1 * caputoL2Diff (3 / 2) 1 (fun k ↦ u (Real.pi / 2) ((k : ℝ) * 1)) 1 ≠
      iteratedDerivWithin 2 (fun ξ ↦ u ξ ((1 : ℕ) * (1 : ℝ))) (Set.Icc 0 Real.pi) (Real.pi / 2) +
        f (Real.pi / 2) ((1 : ℕ) * (1 : ℝ)) +
        2 * 1 * caputoL2Weight (3 / 2) (1 - 1) / (1 : ℝ) ^ ((3 / 2 : ℝ) - 1) *
          derivWithin (fun s ↦ u (Real.pi / 2) s) (Set.Ici 0) 0 +
        (1 * caputoL1Residual (1 / 2) 1 (fun s ↦ u (Real.pi / 2) s) 1 +
          1 * caputoL2Residual (3 / 2) 1 (fun s ↦ u (Real.pi / 2) s) 1) := by
  intro u f heq
  have hPDE :
      1 * MeasureTheory.caputoDeriv (1 / 2) 0 (fun s ↦ u (Real.pi / 2) s) ((1 : ℕ) * (1 : ℝ)) +
          1 * MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun s ↦ u (Real.pi / 2) s)
            ((1 : ℕ) * (1 : ℝ)) =
        iteratedDerivWithin 2 (fun ξ ↦ u ξ ((1 : ℕ) * (1 : ℝ)))
          (Set.Icc 0 Real.pi) (Real.pi / 2) + f (Real.pi / 2) ((1 : ℕ) * (1 : ℝ)) := by
    dsimp only [f]; ring
  have htrue := twoTermSemiDiscrete_eq (L := Real.pi) hPDE
  rw [twoTermSemiDiscreteResidual_def] at htrue
  have hslice : (fun s : ℝ ↦ u (Real.pi / 2) s) = fun s : ℝ ↦ s ^ 2 := by
    ext s; simp [u, Real.sin_pi_div_two]
  have hR1 : 0 < caputoL1Residual (1 / 2) 1 (fun s ↦ u (Real.pi / 2) s) 1 := by
    rw [hslice]; exact caputoL1Residual_sq_pos
  have hR2 : caputoL2Residual (3 / 2) 1 (fun s ↦ u (Real.pi / 2) s) 1 = 0 := by
    rw [hslice]
    simpa using caputoL2Residual_quadratic_eq_zero (β := (3 / 2 : ℝ)) (τ := (1 : ℝ))
      (by norm_num) (by norm_num) (n := 1) le_rfl 0 0 1
  linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness for the one-dimensional two-term TFMDWE and its
L1/L2/Numerov compact discretizations: on $[0, \pi] \times [0, 1]$ with $K_1 = K_2 = 1$,
$\alpha = 1/2 \in (0, 1)$, $\beta = 3/2 \in (1, 2)$, $M = N = 4$, $h = \pi/4$, and $\tau = 1/4$,
the smooth non-degenerate profile $u(x, t) = t^3 \sin(x)$ satisfies $u(\pi/2, 1) = 1 \neq 0$,
solves the exact two-term IBVP on $(0, \pi) \times (0, 1]$ with homogeneous initial and boundary
data, and simultaneously satisfies every regularity, derivative-bound, and integrability hypothesis
of the L1, modified L2, and Numerov compact truncation error theorems. -/
theorem intendedDomain_twoTermCompact_witness :
    let u := sineCubicSol
    let f := twoTermBenchmarkForcing (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 3 / 2)
    let h := Real.pi / 4
    let τ := (1 / 4 : ℝ)
    u (Real.pi / 2) 1 = 1 ∧
      u (Real.pi / 2) 1 ≠ 0 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
      (∀ t : ℝ, u 0 t = 0 ∧ u Real.pi t = 0) ∧
      (∀ x : ℝ, u x 0 = 0 ∧ deriv (fun s : ℝ ↦ u x s) 0 = 0) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        1 * MeasureTheory.caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ u x s) t +
            1 * MeasureTheory.caputoDerivOrder 2 (3 / 2) 0 (fun s : ℝ ↦ u x s) t =
          iteratedDeriv 2 (fun ξ : ℝ ↦ u ξ t) x + f x t) ∧
      ContDiff ℝ ⊤ (Function.uncurry u) ∧
      (∀ x : ℝ, ∀ n ∈ Finset.Icc (1 : ℕ) 4,
        (∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ),
          |iteratedDeriv 2 (fun s : ℝ ↦ u x s) t| ≤ 6) ∧
        |caputoL1Residual (1 / 2) τ (fun s : ℝ ↦ u x s) n| ≤
          caputoL1ErrorConst (1 / 2) * 6 * τ ^ (2 - 1 / 2 : ℝ)) ∧
      (∀ x : ℝ, ∀ n ∈ Finset.Icc (1 : ℕ) 4,
        IntegrableOn (fun t ↦ |iteratedDeriv 3 (fun s : ℝ ↦ u x s) t|)
          (Set.Ioo 0 ((n : ℝ) * τ)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ),
          |iteratedDeriv 3 (fun s : ℝ ↦ u x s) t| ≤ 6) ∧
        |caputoL2Residual (3 / 2) τ (fun s : ℝ ↦ u x s) n| ≤
          9 * ((n : ℝ) * τ) ^ (2 - 3 / 2 : ℝ) / Real.Gamma (3 - 3 / 2) * 6 * τ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ Finset.Icc (1 : ℕ) 3,
        (∀ x ∈ Set.Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
          |iteratedDerivWithin 6 (fun ξ : ℝ ↦ u ξ t)
            (Set.Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) x| ≤ 1) ∧
        |numerovSpatialResidual 4 h (fun ξ : ℝ ↦ u ξ t) i| ≤ 1 / 240 * h ^ 4) := by
  intro u f h τ
  have htwo := twoTermBenchmark_exact (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (3 / 2 : ℝ))
  have hsmooth_xy : ContDiff ℝ ⊤ (Function.uncurry u) := by
    change ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 ^ 3 * Real.sin p.1)
    exact (contDiff_snd.pow 3).mul (Real.contDiff_sin.comp contDiff_fst)
  have hsmooth_t : ∀ x : ℝ, ContDiff ℝ ⊤ (fun s : ℝ ↦ u x s) := fun x ↦ by
    change ContDiff ℝ ⊤ (fun s : ℝ ↦ s ^ 3 * Real.sin x)
    exact (contDiff_id.pow 3).mul contDiff_const
  have hsmooth_x : ∀ t : ℝ, ContDiff ℝ ⊤ (fun ξ : ℝ ↦ u ξ t) := fun t ↦ by
    change ContDiff ℝ ⊤ (fun ξ : ℝ ↦ t ^ 3 * Real.sin ξ)
    exact contDiff_const.mul (Real.contDiff_sin.comp contDiff_id)
  refine ⟨by simp [u, Real.sin_pi_div_two],
    by simp [u, Real.sin_pi_div_two],
    by norm_num, by norm_num, by norm_num, by norm_num, htwo.1, htwo.2.1, ?_,
    hsmooth_xy, ?_, ?_, ?_⟩
  · intro x _ t ht
    have heq := htwo.2.2 x t ht.1.le (by norm_num) (by norm_num)
    rw [mixedCaputoTimeDeriv_of_lt_one (by norm_num),
      mixedCaputoTimeDeriv_of_one_lt_lt_two (by norm_num) (by norm_num)] at heq
    simpa [u, f] using heq
  · intro x n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn4 : n ≤ 4 := (Finset.mem_Icc.mp hn).2
    have hM2 : ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ),
        |iteratedDeriv 2 (fun s : ℝ ↦ u x s) t| ≤ 6 := by
      intro t ht
      have hnt : (n : ℝ) * τ ≤ 1 := by
        have hnr : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
        dsimp only [τ]
        linarith
      have ht1 : t ≤ 1 := ht.2.trans hnt
      simp only [u, sineCubicSol_def, iteratedDeriv_two_cube_mul]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg ht.1]
      have hsin : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
      nlinarith [ht.1, abs_nonneg (Real.sin x)]
    refine ⟨hM2, ?_⟩
    exact abs_caputoL1Residual_le_of_iteratedDeriv_bound (by norm_num) (by norm_num)
      (by norm_num [τ]) hn1 ((hsmooth_t x).of_le le_top) hM2
  · intro x n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hd3_eq : (fun t : ℝ ↦ |iteratedDeriv 3 (fun s : ℝ ↦ u x s) t|) =
        fun _ : ℝ ↦ |6 * Real.sin x| := by
      ext t
      simp only [u, sineCubicSol_def, iteratedDeriv_three_cube_mul]
    have hint : IntegrableOn (fun t ↦ |iteratedDeriv 3 (fun s : ℝ ↦ u x s) t|)
        (Set.Ioo 0 ((n : ℝ) * τ)) := by
      rw [hd3_eq]
      exact integrableOn_const measure_Ioo_lt_top.ne
    have hM3 : ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ),
        |iteratedDeriv 3 (fun s : ℝ ↦ u x s) t| ≤ 6 := by
      intro t _
      simp only [u, sineCubicSol_def, iteratedDeriv_three_cube_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      linarith [Real.abs_sin_le_one x]
    refine ⟨hint, hM3, ?_⟩
    have hl2 := abs_caputoL2Residual_le (β := (3 / 2 : ℝ)) (τ := τ) (v := fun s ↦ u x s)
      (by norm_num) (by norm_num [τ]) hn1 ((hsmooth_t x).of_le le_top).contDiffOn
      ((hsmooth_t x).of_le le_top).contDiffOn hint
    have hsup_le : (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 (fun s : ℝ ↦ u x s)
          ((k : ℝ) * τ + θ * τ)|) ≤ 6 := by
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [show (fun θ : ℝ ↦ |iteratedDeriv 3 (fun s : ℝ ↦ u x s) ((k : ℝ) * τ + θ * τ)|) =
          fun _ ↦ |6 * Real.sin x| from by
        ext θ; simp only [u, sineCubicSol_def, iteratedDeriv_three_cube_mul]]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      linarith [Real.abs_sin_le_one x]
    have hpref_nn : 0 ≤ 9 * ((n : ℝ) * τ) ^ (2 - 3 / 2 : ℝ) / Real.Gamma (3 - 3 / 2) := by
      have hG : 0 < Real.Gamma (3 - 3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    calc |caputoL2Residual (3 / 2) τ (fun s : ℝ ↦ u x s) n|
        ≤ 9 * ((n : ℝ) * τ) ^ (2 - 3 / 2 : ℝ) / Real.Gamma (3 - 3 / 2) *
            (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
              (fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 (fun s : ℝ ↦ u x s)
                ((k : ℝ) * τ + θ * τ)|) * τ := hl2
      _ ≤ 9 * ((n : ℝ) * τ) ^ (2 - 3 / 2 : ℝ) / Real.Gamma (3 - 3 / 2) * 6 * τ := by
          gcongr
  · intro t ht i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi3 : i ≤ 3 := (Finset.mem_Icc.mp hi).2
    have hi4 : i + 1 ≤ 4 := by omega
    have hh : 0 < h := by dsimp only [h]; positivity
    have hab : ((i - 1 : ℕ) : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hh
    have hud := uniqueDiffOn_Icc hab
    have hM6 : ∀ x ∈ Set.Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h),
        |iteratedDerivWithin 6 (fun ξ : ℝ ↦ u ξ t)
          (Set.Icc (((i - 1 : ℕ) : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) x| ≤ 1 := by
      intro x hx
      rw [iteratedDerivWithin_eq_iteratedDeriv hud
        (((hsmooth_x t).of_le le_top).contDiffAt) hx]
      simp only [u, sineCubicSol_def, iteratedDeriv_six_mul_sin, abs_neg, abs_mul]
      have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
      have ht3_le : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
      rw [abs_of_nonneg ht3_nn]
      nlinarith [Real.abs_sin_le_one x, abs_nonneg (Real.sin x)]
    refine ⟨hM6, ?_⟩
    exact abs_numerovSpatialResidual_le hi1 hi4 hh ((hsmooth_x t).of_le le_top).contDiffOn hM6

attribute [nolint defsWithUnderscore]
  sineCubicSol timeVarOrder spaceTimeVarOrder twoTermBenchmarkForcing
  highDimBenchmarkSol cubicCaputoFactor noisyForcing discontinuousAlphaTrue

end Papers.arxiv_2605_16594
