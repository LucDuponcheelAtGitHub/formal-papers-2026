module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import PaperLib.Analysis.LaplaceTransform.BesselKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2608_05338.ContinuumLimit
import Papers.arxiv_2608_05338.ContinuumSubtracted

/-!
# Continuum-Limit Statement Discrepancies (Erratum #3)

Formal counterexamples under standard Lean axioms for the four discrepancies in Section 2.3
(`paper.tex:399-451`) of `arXiv:2608.05338v1`, paired with the repaired continuum-limit proofs in
`ContinuumTail.lean`, `ContinuumSubtracted.lean`, and `ContinuumLimit.lean`:

1. **Erratum #3a (`\eqref{I2}` sign and upper-limit mismatch, `paper.tex:399-403`)**:
   `not_I2_literal` exhibits $h = 1, t = 1, \psi(\tau) = \tau$ ($\psi \in C^\infty$, $\psi(0) = 0$)
   where the literal RHS of `\eqref{I2}` differs from `tbcConv 1 ψ 1` by $-\mathrm{i}$.
2. **Erratum #3b (non-integrability of the unsubtracted $v^{-3/2}$ kernel,
   `paper.tex:420, 426, 451`)**: `not_integrableOn_unsubtracted_kernel` shows that for $t = 1$
   and $\psi(\tau) = \tau$ ($C^\infty$ with $\psi(0) = 0$), $v \mapsto \psi(1 - v) / v^{3/2}$ is
   not integrable on $(0, 1)$.
3. **Erratum #3c (missing $\mathrm{i}$ factor in `\eqref{limint1}`, `paper.tex:426`)**:
   `not_limint1_literal_when_integrable` shows at $t = 1, \psi(\tau) = \tau(1 - \tau)$ that the
   unsubtracted integral converges while the literal prefactor in `\eqref{limint1}` disagrees
   with `continuousRightTBC 0 ψ 1` by $-\mathrm{i}$.
4. **Erratum #3d (RL-vs-Caputo boundary mismatch and non-integrability in `paper.tex:446`)**:
   `not_caputo_rl_ibp_literal_L446` evaluates both sides at $t = 1, \psi(\tau) = 1 - \tau$
   ($\psi(1) = 0$, $\psi(0) = 1$): the LHS gives $D_{0^+}^{1/2}\psi(1) = -1 / \sqrt{\pi}$ while
   the RHS subtracts $\psi(0) / (\Gamma(1/2)\sqrt{t})$ to give
   ${}^C D_{0^+}^{1/2}\psi(1) = -2 / \sqrt{\pi}$.

## Main declarations

- `Papers.arxiv_2608_05338.not_I2_literal`
- `Papers.arxiv_2608_05338.not_integrableOn_unsubtracted_kernel`
- `Papers.arxiv_2608_05338.not_limint1_literal_when_integrable`
- `Papers.arxiv_2608_05338.not_caputo_rl_ibp_literal_L446`

## Source correspondence

- Eq. `\eqref{I2}` (`paper.tex:399-403`): `not_I2_literal`
- Eq. `\eqref{limint1}` & unsubtracted $v^{-3/2}$ integrals (`paper.tex:420, 426, 451`):
  `not_integrableOn_unsubtracted_kernel`, `not_limint1_literal_when_integrable`
- Caputo/Riemann–Liouville boundary identity (`paper.tex:446`): `not_caputo_rl_ibp_literal_L446`

## Formalization Notes

Disproofs for Erratum #3 (`README.md#formalization-notes`). Repaired formulations appear in
`ContinuumTail.lean`, `ContinuumSubtracted.lean`, and `ContinuumLimit.lean`.
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Topology

private lemma cexp_neg_I_three_pi_div_four :
    Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  have hexp_half : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
        ring,
      Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  rw [show -Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) =
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) + (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) by
        push_cast; ring,
    Complex.exp_add, hexp_half]

/-! ### Erratum #3 Counterexamples (Section 2.3) -/

/-- **Erratum #3a (`\eqref{I2}` sign and upper-limit mismatch, `paper.tex:399-403`)**:
at $h = 1$, $t = 1$, $\psi(\tau) = \tau$ ($\psi \in C^\infty$, $\psi(0) = 0$), the literal RHS of
`\eqref{I2}` differs from `tbcConv 1 ψ 1` by $-\mathrm{i}$. -/
theorem not_I2_literal :
    let ψ : ℝ → ℂ := fun τ ↦ (τ : ℂ)
    tbcConv 1 ψ 1 ≠
      ψ 1 * (∫ u in Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (u : ℂ)) * (Real.besselJ 1 u / u : ℂ)) +
      ∫ v in Ioo (0 : ℝ) 1,
        Complex.exp (-Complex.I * ((v / (1 : ℝ) ^ 2 : ℝ) : ℂ)) *
          ((Real.besselJ 1 (v / (1 : ℝ) ^ 2) / v : ℝ) : ℂ) * ψ (1 - v) := by
  intro ψ hEq
  have hconv : tbcConv 1 ψ 1 = ∫ v in Ioo (0 : ℝ) 1,
      Complex.exp (-Complex.I * ((v / (1 : ℝ) ^ 2 : ℝ) : ℂ)) *
        ((Real.besselJ 1 (v / (1 : ℝ) ^ 2) / v : ℝ) : ℂ) * ψ (1 - v) := by
    rw [tbcConv_def, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ tbcKernel 1 v * ψ (1 - v)) 1 (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ v : ℝ, v ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with v hv0 _
    rw [tbcKernel_of_ne_zero 1 hv0]
    push_cast
    simp
  rw [hconv, LaplaceTransform.integral_cexp_neg_I_mul_besselJ_one_div] at hEq
  simp only [ψ, Complex.ofReal_one, one_mul] at hEq
  have hzero : (-Complex.I : ℂ) = 0 := by linear_combination -hEq
  exact Complex.I_ne_zero (neg_eq_zero.mp hzero)

/-- **Erratum #3b (non-integrability of the unsubtracted $v^{-3/2}$ kernel, `paper.tex:420, 426,
451`)**: for $t = 1$ and $\psi(\tau) = \tau$ (which is $C^\infty$ and satisfies $\psi(0) = 0$), the
unsubtracted integrand $v \mapsto \psi(1 - v) / v^{3/2}$ is not integrable on $(0, 1)$. -/
theorem not_integrableOn_unsubtracted_kernel :
    let ψ : ℝ → ℂ := fun τ ↦ (τ : ℂ)
    ¬ IntegrableOn (fun v : ℝ ↦ ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (Ioo 0 1) := by
  intro ψ hint
  have hsub : IntegrableOn (fun v : ℝ ↦ ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      (Ioo 0 (1 / 2)) :=
    hint.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ v ^ (-(3 / 2 : ℝ)))
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
    (ContinuousOn.rpow_const continuousOn_id fun v (hv : v ∈ Ioo (0 : ℝ) (1 / 2)) ↦
      Or.inl hv.1.ne').aestronglyMeasurable measurableSet_Ioo
  have hrpow : IntegrableOn (fun v : ℝ ↦ v ^ (-(3 / 2 : ℝ))) (Ioo 0 (1 / 2)) := by
    refine (hsub.norm.const_mul 2).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv0 : 0 < v := hv.1
    have hv1 : 1 / 2 ≤ 1 - v := by linarith [hv.2]
    dsimp only [ψ]
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hv0 _),
      abs_of_nonneg (Real.rpow_nonneg hv0.le _), abs_of_pos (by linarith : 0 < 1 - v),
      Real.rpow_neg hv0.le]
    calc (v ^ (3 / 2 : ℝ))⁻¹ = 1 / v ^ (3 / 2 : ℝ) := (one_div _).symm
      _ ≤ (2 * (1 - v)) / v ^ (3 / 2 : ℝ) := by gcongr; linarith
      _ = 2 * ((1 - v) / v ^ (3 / 2 : ℝ)) := by ring
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hrpow
  norm_num at hlt

/-- **Erratum #3c (missing $\mathrm{i}$ factor in `\eqref{limint1}`, `paper.tex:426`)**:
at $t = 1$ with $\psi(\tau) = \tau(1 - \tau)$ ($\psi(0) = \psi(1) = 0$), the unsubtracted integral
in `\eqref{limint1}` converges, yet literal `\eqref{limint1}` differs from
`continuousRightTBC 0 ψ 1` because of the omitted factor $\mathrm{i}$. -/
theorem not_limint1_literal_when_integrable :
    let ψ : ℝ → ℂ := fun τ ↦ ((τ * (1 - τ) : ℝ) : ℂ)
    IntegrableOn (fun v : ℝ ↦ ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (Ioo 0 1) ∧
      (1 / 2 : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (3 * Real.pi / 4 : ℂ)) *
          (∫ v in Ioo (0 : ℝ) 1, ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) ≠
        continuousRightTBC 0 ψ 1 := by
  intro ψ
  have hsmooth : ContDiffOn ℝ 1 ψ (Icc 0 (1 + 1)) := by
    have hc : ContDiff ℝ 1 ψ := by
      simpa only [ψ, Function.comp_def, Complex.ofRealCLM_apply, id_eq] using
        (Complex.ofRealCLM.contDiff.of_le le_top).comp
          (contDiff_id.mul (contDiff_const.sub contDiff_id))
    exact hc.contDiffOn
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hint : IntegrableOn (fun v : ℝ ↦ ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (Ioo 0 1) := by
    simpa only [hψ1, sub_zero] using integrableOn_sub_div_rpow_three_halves one_pos hsmooth
  refine ⟨hint, ?_⟩
  have heval : ∫ v in Ioo (0 : ℝ) 1, ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (4 / 3 : ℂ) := by
    have hcongr : ∫ v in Ioo (0 : ℝ) 1, ψ (1 - v) / ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
        ((∫ v in Ioo (0 : ℝ) 1, (v ^ (-(1 / 2 : ℝ)) - v ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      dsimp only [ψ]
      rw [show (1 - v) * (1 - (1 - v)) = v - v ^ 2 by ring, ← Complex.ofReal_div]
      congr 1
      have h1 : v / v ^ (3 / 2 : ℝ) = v ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one v]
        rw [← Real.rpow_sub hv0]; congr 1; norm_num
      have h2 : v ^ 2 / v ^ (3 / 2 : ℝ) = v ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_sub hv0]; congr 1; norm_num
      rw [sub_div, h1, h2]
    have hint1 : IntegrableOn (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hint2 : IntegrableOn (fun v : ℝ ↦ v ^ (1 / 2 : ℝ)) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hI1 : ∫ v in Ioo (0 : ℝ) 1, v ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
      norm_num
    have hI2 : ∫ v in Ioo (0 : ℝ) 1, v ^ (1 / 2 : ℝ) = 2 / 3 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
      norm_num
    rw [hcongr, integral_sub hint1 hint2, hI1, hI2]
    norm_num
  have hrl := integral_sub_div_rpow_three_halves_eq_riemannLiouvilleDeriv one_pos hsmooth
  simp only [hψ1, sub_zero, zero_div] at hrl
  rw [heval] at hrl
  have hcont_val : continuousRightTBC 0 ψ 1 =
      (2 / 3 : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.pi / 4)) := by
    have hsqrt : Real.sqrt 2 / Real.sqrt Real.pi = Real.sqrt (2 / Real.pi) :=
      (Real.sqrt_div zero_le_two Real.pi).symm
    have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hrl_eq : MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ 1 =
        -((2 / 3 : ℂ) / ((Real.sqrt Real.pi : ℝ) : ℂ)) := by
      have hmul : MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ 1 *
          ((Real.sqrt Real.pi : ℝ) : ℂ) = -(2 / 3 : ℂ) := by
        linear_combination hrl
      rw [← neg_div]
      exact (eq_div_iff hpi).mpr hmul
    rw [continuousRightTBC_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, hrl_eq]
    rw [show -((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)) *
        -((2 / 3 : ℂ) / ((Real.sqrt Real.pi : ℝ) : ℂ)) =
        (2 / 3 : ℂ) * (((Real.sqrt 2 / Real.sqrt Real.pi : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi / 4)) by push_cast; ring, hsqrt]
  rw [heval, hcont_val]
  intro hEq
  have hc_ne : (2 / 3 : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have h1 : Complex.exp (-Complex.I * (3 * Real.pi / 4 : ℂ)) =
      Complex.exp (-Complex.I * (Real.pi / 4)) := by
    have hleft : (1 / 2 : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (3 * Real.pi / 4 : ℂ)) * (4 / 3 : ℂ) =
        ((2 / 3 : ℂ) * ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (3 * Real.pi / 4 : ℂ)) := by ring
    rw [hleft] at hEq
    exact mul_left_cancel₀ hc_ne hEq
  have h2 : Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    simpa using h1
  rw [cexp_neg_I_three_pi_div_four] at h2
  have h3 : -Complex.I = 1 :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) (by simpa using h2)
  have him := congrArg Complex.im h3
  norm_num at him

/-- **Erratum #3d (RL-vs-Caputo boundary mismatch in L446, `paper.tex:446`)**:
when $\psi(t) = 0$ and $\psi(0) \ne 0$, the literal LHS of `paper.tex:446` equals the
Riemann–Liouville half-derivative $D_{0^+}^{1/2}\psi(t)$, whereas the RHS subtracts
$\psi(0)/(\Gamma(1/2)\sqrt{t})$ to give the Caputo half-derivative ${}^C D_{0^+}^{1/2}\psi(t)$.
At $t = 1$ with $\psi(\tau) = 1 - \tau$ ($\psi(1) = 0$, $\psi(0) = 1$), the LHS evaluates to
$-1 / \sqrt{\pi}$ while the RHS equals $-2 / \sqrt{\pi}$. -/
theorem not_caputo_rl_ibp_literal_L446 :
    let ψ : ℝ → ℂ := fun τ ↦ ((1 - τ : ℝ) : ℂ)
    ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
        ∫ τ in Ioo (0 : ℝ) 1,
          ψ τ * ((deriv (fun u : ℝ ↦ (u - τ) ^ (-(1 / 2 : ℝ))) 1 : ℝ) : ℂ) ≠
      ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
          deriv (fun u : ℝ ↦ ∫ τ in Ioo (0 : ℝ) u, ψ τ / ((Real.sqrt (u - τ) : ℝ) : ℂ)) 1 -
        ψ 0 / (((Real.Gamma (1 / 2) * Real.sqrt 1 : ℝ) : ℂ)) := by
  intro ψ
  have hsmooth : ContDiffOn ℝ 1 ψ (Icc 0 (1 + 1)) := by
    have hc : ContDiff ℝ 1 ψ := by
      simpa only [ψ, Function.comp_def, Complex.ofRealCLM_apply, id_eq] using
        (Complex.ofRealCLM.contDiff.of_le le_top).comp (contDiff_const.sub contDiff_id)
    exact hc.contDiffOn
  have hlhs : ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
      ∫ τ in Ioo (0 : ℝ) 1,
        ψ τ * ((deriv (fun u : ℝ ↦ (u - τ) ^ (-(1 / 2 : ℝ))) 1 : ℝ) : ℂ) =
      -((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ := by
    have hcongr : ∫ τ in Ioo (0 : ℝ) 1,
          ψ τ * ((deriv (fun u : ℝ ↦ (u - τ) ^ (-(1 / 2 : ℝ))) 1 : ℝ) : ℂ) =
        (-(1 / 2 : ℂ)) * ((∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
      have hd : HasDerivAt (fun u : ℝ ↦ (u - τ) ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * (1 - τ) ^ (-(3 / 2 : ℝ))) 1 := by
        have hlin : HasDerivAt (fun u : ℝ ↦ u - τ) 1 1 := (hasDerivAt_id' (1 : ℝ)).sub_const τ
        have hp := (hlin.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1τ.ne'))
        refine hp.congr_deriv ?_
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rw [hd.deriv]
      dsimp only [ψ]
      push_cast
      have hpow : (1 - τ) * (1 - τ) ^ (-(3 / 2 : ℝ)) = (1 - τ) ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (1 - τ)]
        rw [← Real.rpow_add h1τ]; congr 1; norm_num
      rw [show ((1 : ℂ) - (τ : ℂ)) * (-((1 : ℂ) / 2) * (((1 - τ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) =
          (-(1 / 2 : ℂ)) * (((1 - τ) * (1 - τ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) by
            push_cast; ring, hpow]
    have hint_val : ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) 1,
        sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
        Real.one_rpow, Real.zero_rpow (by norm_num)]
      norm_num
    rw [hcongr, hint_val, Real.Gamma_one_half_eq]
    push_cast; ring
  have hrl_eq : ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
      deriv (fun u : ℝ ↦ ∫ τ in Ioo (0 : ℝ) u, ψ τ / ((Real.sqrt (u - τ) : ℝ) : ℂ)) 1 =
      MeasureTheory.riemannLiouvilleDeriv (1 / 2 : ℝ) 0 ψ 1 := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def]
    have hfun : MeasureTheory.riemannLiouvilleIntegral (1 - 1 / 2 : ℝ) 0 ψ =
        fun u : ℝ ↦ ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
          ∫ τ in Ioo (0 : ℝ) u, ψ τ / ((Real.sqrt (u - τ) : ℝ) : ℂ) := by
      ext u
      rw [MeasureTheory.riemannLiouvilleIntegral_def,
        show (1 - 1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hut : 0 < u - τ := sub_pos.mpr hτ.2
      rw [Real.rpow_neg hut.le, ← Real.sqrt_eq_rpow (u - τ), div_eq_mul_inv,
        Complex.real_smul]
      push_cast; ring
    rw [hfun, deriv_const_mul_field]
  have hcap_val : MeasureTheory.caputoDeriv (1 / 2 : ℝ) 0 ψ 1 =
      -(2 * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹) := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      show (1 - 1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    have hderiv : ∀ τ : ℝ, deriv ψ τ = -1 := fun τ ↦ by
      have hd : HasDerivAt ψ (-1 : ℂ) τ := by
        have hr : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) τ := by
          simpa using (hasDerivAt_id' τ).const_sub 1
        simpa [ψ] using hr.ofReal_comp
      exact hd.deriv
    have hcongr : ∫ τ in Ioo (0 : ℝ) 1,
          (((1 - τ) ^ (-(1 / 2 : ℝ)) / Real.sqrt Real.pi : ℝ) : ℝ) • deriv ψ τ =
        -((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
          ((∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [hderiv τ, Complex.real_smul]
      push_cast; ring
    have hint_val : ∫ τ in Ioo (0 : ℝ) 1, (1 - τ) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (-(1 / 2 : ℝ))) 1,
        sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
        Real.one_rpow, Real.zero_rpow (by norm_num)]
      norm_num
    rw [hcongr, hint_val]
    push_cast; ring
  have hrhs : ((Real.Gamma (1 / 2))⁻¹ : ℂ) *
      deriv (fun u : ℝ ↦ ∫ τ in Ioo (0 : ℝ) u, ψ τ / ((Real.sqrt (u - τ) : ℝ) : ℂ)) 1 -
        ψ 0 / (((Real.Gamma (1 / 2) * Real.sqrt 1 : ℝ) : ℂ)) =
      -(2 * ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹) := by
    have hrl := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add (α := (1 / 2 : ℝ))
      (a := 0) (b := 1 + 1) (x := 1) (by norm_num) hsmooth ⟨one_pos, lt_add_one 1⟩
    rw [hrl_eq, hrl, sub_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.rpow_neg zero_le_one, Real.one_rpow, inv_one, Real.Gamma_one_half_eq,
      Real.sqrt_one, mul_one, Complex.real_smul, hcap_val]
    push_cast; ring
  rw [hlhs, hrhs]
  intro hEq
  have hinv_zero : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ = 0 := by linear_combination hEq
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne' (inv_eq_zero.mp hinv_zero)

end Papers.arxiv_2608_05338

end
