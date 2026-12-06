module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2606_13807.VanDerPolSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# van der Pol Oscillator: Two-Scale Multiscale Asymptotics and Limit Cycle

This module formalizes the two-scale asymptotic expansion, quantitative $O(|\varepsilon|)$
residual bounds, sublinear fast-scale averaging, and Bernoulli limit-cycle convergence for the
van der Pol oscillator from Rosemeier and Klein (`arXiv:2606.13807`, Section 3.2.3 and
Appendix C.3), under standard Lean axioms.

## Main declarations

* `twoScaleAnsatz`, `hasDerivAt_twoScaleAnsatz`, `deriv_twoScaleAnsatz`: two-scale first-order
  ansatz `u0(t) + eps * u1(t, t / eps)` and the multiscale chain rule
  `u0_t + u1_τ + eps * u1_t` for `eps ≠ 0`.
* `vdpTwoScalePhaseRhs`, `vdpTwoScaleAmpRhs`, `abs_vdpPsiRhs_twoScale_sub_le`,
  `abs_vdpAmpRhs_twoScale_sub_le`: $O(1)$ two-scale phase and amplitude right-hand sides together
  with quantitative $O(|\varepsilon|)$ Taylor/Lipschitz residual bounds on bounded amplitudes and
  phase corrections.
* `eq_zero_of_sublinear_growth_avg`, `vdpLeadingOrderPhase_deriv_eq_zero`,
  `vdpLeadingOrderAmp_ode`, `exists_sublinear_twoScale_corrections`: sublinear fast-scale
  averaging, secularity solvability conditions `ψ⁰_t = 0` and
  `a⁰_t = (1 / 2) a⁰ - (1 / 4) (a⁰)^3`, and existence of bounded fast-scale corrections.
* `vdpLimitCycleAmp`, `vdpLimitCycleAmp_equilibrium`, `vdpLeadingAmpExact`,
  `vdpLeadingAmpExact_sq`, `hasDerivAt_vdpLeadingAmpExact`, `tendsto_vdpLeadingAmpExact`:
  equilibrium radius `√2`, closed-form Bernoulli solution for `a₀ > 0`, and asymptotic convergence
  to `√2`.

## Source correspondence

* Section 3.2.3 (`Asymptotics of van der Pol system`, eqs. (24)–(27)) and Appendix C.3
  (`Asymptotics for van der Pol oscillator`, eqs. (91)–(127)).

## Formalization Notes

None. Nondegeneracy and positivity hypotheses (`eps ≠ 0`, `0 < a₀`, and `IntervalIntegrable` in
general fast-scale averaging) are stated explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_13807

/-! ### Two-Scale Ansatz, Multiscale Chain Rule, and Residual Bounds -/

/-- Two-scale first-order asymptotic ansatz `t ↦ u0 t + eps * u1 t (t / eps)` combining a
leading-order slow function `u0` with an `O(eps)` fast-slow correction `u1(t, t / eps)`. -/
@[expose]
def twoScaleAnsatz (u0 : ℝ → ℝ) (u1 : ℝ → ℝ → ℝ) (eps t : ℝ) : ℝ :=
  u0 t + eps * u1 t (t / eps)

/-- Definitional equation for `twoScaleAnsatz`. -/
theorem twoScaleAnsatz_def (u0 : ℝ → ℝ) (u1 : ℝ → ℝ → ℝ) (eps t : ℝ) :
    twoScaleAnsatz u0 u1 eps t = u0 t + eps * u1 t (t / eps) := rfl

/-- Pointwise evaluation of `twoScaleAnsatz`. -/
@[simp, grind =]
theorem twoScaleAnsatz_apply (u0 : ℝ → ℝ) (u1 : ℝ → ℝ → ℝ) (eps t : ℝ) :
    twoScaleAnsatz u0 u1 eps t = u0 t + eps * u1 t (t / eps) := rfl

/-- Two-scale chain rule (`eps ≠ 0`): for `u(t) = u0(t) + eps * u1(t, t / eps)`, if `u0` has
derivative `u0'` at `t` and `(s, τ) ↦ u1 s τ` has Fréchet derivative `L` at `(t, t / eps)`,
then `u` has derivative `u0' + L (0, 1) + eps * L (1, 0)` at `t`, cancelling `eps * (1 / eps)`
in the fast-time partial derivative `L (0, 1)`. -/
theorem hasDerivAt_twoScaleAnsatz {eps : ℝ} (heps : eps ≠ 0)
    {u0 : ℝ → ℝ} {u1 : ℝ → ℝ → ℝ} {u0' t : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hu0 : HasDerivAt u0 u0' t)
    (hu1 : HasFDerivAt (Function.uncurry u1) L (t, t / eps)) :
    HasDerivAt (twoScaleAnsatz u0 u1 eps) (u0' + L (0, 1) + eps * L (1, 0)) t := by
  have hpath : HasDerivAt (fun s : ℝ => (s, s / eps)) (1, 1 / eps) t := by
    refine (hasDerivAt_id t).prodMk ?_
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const eps⁻¹
  have hu1_comp : HasDerivAt (fun s : ℝ => u1 s (s / eps)) (L (1, 1 / eps)) t := by
    simpa [Function.comp_def] using hu1.comp_hasDerivAt t hpath
  have htot : HasDerivAt (twoScaleAnsatz u0 u1 eps) (u0' + eps * L (1, 1 / eps)) t :=
    hu0.add (hu1_comp.const_mul eps)
  refine htot.congr_deriv ?_
  have hsplit : ((1 : ℝ), 1 / eps) = (1, 0) + (1 / eps) • ((0 : ℝ), 1) := by
    ext <;> simp
  rw [hsplit, L.map_add, L.map_smul, smul_eq_mul]
  field_simp [heps]
  ring

/-- Partial-derivative form of the two-scale chain rule (`eps ≠ 0`):
`deriv (twoScaleAnsatz u0 u1 eps) t =
  deriv u0 t + deriv (u1 t) (t / eps) + eps * deriv (fun s => u1 s (t / eps)) t`. -/
theorem deriv_twoScaleAnsatz {eps : ℝ} (heps : eps ≠ 0)
    {u0 : ℝ → ℝ} {u1 : ℝ → ℝ → ℝ} {t : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hu0 : DifferentiableAt ℝ u0 t)
    (hu1 : HasFDerivAt (Function.uncurry u1) L (t, t / eps)) :
    deriv (twoScaleAnsatz u0 u1 eps) t =
      deriv u0 t + deriv (u1 t) (t / eps) + eps * deriv (fun s => u1 s (t / eps)) t := by
  have hfast : HasDerivAt (u1 t) (L (0, 1)) (t / eps) := by
    simpa [Function.comp_def] using hu1.comp_hasDerivAt (t / eps)
      ((hasDerivAt_const (t / eps) t).prodMk (hasDerivAt_id (t / eps)))
  have hslow : HasDerivAt (fun s : ℝ => u1 s (t / eps)) (L (1, 0)) t := by
    simpa [Function.comp_def] using hu1.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (t / eps)))
  rw [(hasDerivAt_twoScaleAnsatz heps hu0.hasDerivAt hu1).deriv, hfast.deriv, hslow.deriv]

/-- Right-hand side of the $O(1)$ two-scale van der Pol phase equation
`ψ⁰_t + ψ¹_τ = vdpTwoScalePhaseRhs a0 psi0 t τ`. -/
@[expose]
def vdpTwoScalePhaseRhs (a0 psi0 : ℝ → ℝ) (t tau : ℝ) : ℝ :=
  (1 - a0 t ^ 2) * ((1 / 2) * Real.sin (2 * tau) * Real.cos (2 * psi0 t) +
      (1 / 2) * Real.cos (2 * tau) * Real.sin (2 * psi0 t)) -
    (1 / 4) * a0 t ^ 2 *
      (Real.sin (4 * tau) * Real.cos (4 * psi0 t) + Real.cos (4 * tau) * Real.sin (4 * psi0 t))

/-- Definitional equation for `vdpTwoScalePhaseRhs`. -/
theorem vdpTwoScalePhaseRhs_def (a0 psi0 : ℝ → ℝ) (t tau : ℝ) :
    vdpTwoScalePhaseRhs a0 psi0 t tau =
      (1 - a0 t ^ 2) * ((1 / 2) * Real.sin (2 * tau) * Real.cos (2 * psi0 t) +
          (1 / 2) * Real.cos (2 * tau) * Real.sin (2 * psi0 t)) -
        (1 / 4) * a0 t ^ 2 * (Real.sin (4 * tau) * Real.cos (4 * psi0 t) +
          Real.cos (4 * tau) * Real.sin (4 * psi0 t)) := rfl

/-- Angle-addition form of `vdpTwoScalePhaseRhs`. -/
@[simp, grind =]
theorem vdpTwoScalePhaseRhs_eq_sin_add (a0 psi0 : ℝ → ℝ) (t tau : ℝ) :
    vdpTwoScalePhaseRhs a0 psi0 t tau =
      (1 / 2) * (1 - a0 t ^ 2) * Real.sin (2 * tau + 2 * psi0 t) -
        (1 / 4) * a0 t ^ 2 * Real.sin (4 * tau + 4 * psi0 t) := by
  rw [vdpTwoScalePhaseRhs_def, Real.sin_add (2 * tau) (2 * psi0 t),
    Real.sin_add (4 * tau) (4 * psi0 t)]; ring

/-- Right-hand side of the $O(1)$ two-scale van der Pol amplitude equation
`a⁰_t + a¹_τ = vdpTwoScaleAmpRhs a0 psi0 t τ`. -/
@[expose]
def vdpTwoScaleAmpRhs (a0 psi0 : ℝ → ℝ) (t tau : ℝ) : ℝ :=
  (1 / 2) * a0 t - (1 / 4) * a0 t ^ 3 -
    (1 / 2) * a0 t *
      (Real.cos (2 * tau) * Real.cos (2 * psi0 t) - Real.sin (2 * tau) * Real.sin (2 * psi0 t)) +
    (1 / 4) * a0 t ^ 3 *
      (Real.cos (4 * tau) * Real.cos (4 * psi0 t) - Real.sin (4 * tau) * Real.sin (4 * psi0 t))

/-- Definitional equation for `vdpTwoScaleAmpRhs`. -/
theorem vdpTwoScaleAmpRhs_def (a0 psi0 : ℝ → ℝ) (t tau : ℝ) :
    vdpTwoScaleAmpRhs a0 psi0 t tau = (1 / 2) * a0 t - (1 / 4) * a0 t ^ 3 -
      (1 / 2) * a0 t * (Real.cos (2 * tau) * Real.cos (2 * psi0 t) -
        Real.sin (2 * tau) * Real.sin (2 * psi0 t)) +
      (1 / 4) * a0 t ^ 3 * (Real.cos (4 * tau) * Real.cos (4 * psi0 t) -
        Real.sin (4 * tau) * Real.sin (4 * psi0 t)) := rfl

/-- Angle-addition form of `vdpTwoScaleAmpRhs`. -/
@[simp, grind =]
theorem vdpTwoScaleAmpRhs_eq_cos_add (a0 psi0 : ℝ → ℝ) (t tau : ℝ) :
    vdpTwoScaleAmpRhs a0 psi0 t tau = (1 / 2) * a0 t - (1 / 4) * a0 t ^ 3 -
      (1 / 2) * a0 t * Real.cos (2 * tau + 2 * psi0 t) +
      (1 / 4) * a0 t ^ 3 * Real.cos (4 * tau + 4 * psi0 t) := by
  rw [vdpTwoScaleAmpRhs_def, Real.cos_add (2 * tau) (2 * psi0 t),
    Real.cos_add (4 * tau) (4 * psi0 t)]

private theorem abs_mul_sub_mul_le_unit {u u₀ v v₀ du dv U₀ : ℝ}
    (hdu : |u - u₀| ≤ du) (hv : |v| ≤ 1) (hu₀ : |u₀| ≤ U₀) (hdv : |v - v₀| ≤ dv) :
    |u * v - u₀ * v₀| ≤ du + U₀ * dv := by
  have hU₀ : 0 ≤ U₀ := (abs_nonneg _).trans hu₀
  have h1 : |(u - u₀) * v| ≤ du := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hdu
  have h2 : |u₀ * (v - v₀)| ≤ U₀ * dv := by
    rw [abs_mul]
    exact mul_le_mul hu₀ hdv (abs_nonneg _) hU₀
  rw [show u * v - u₀ * v₀ = (u - u₀) * v + u₀ * (v - v₀) by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem abs_sq_twoScale_sub_le {a₀ a₁ eps R R₁ : ℝ}
    (ha₀ : |a₀| ≤ R) (ha₁ : |a₁| ≤ R₁) (heps : |eps| ≤ 1) :
    |(a₀ + eps * a₁) ^ 2 - a₀ ^ 2| ≤ R₁ * (2 * R + R₁) * |eps| := by
  have hR : 0 ≤ R := (abs_nonneg _).trans ha₀
  have hR₁ : 0 ≤ R₁ := (abs_nonneg _).trans ha₁
  have hlin : |2 * a₀ + eps * a₁| ≤ 2 * R + R₁ := by
    have h1 : |2 * a₀| ≤ 2 * R := by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
    have h2 : |eps * a₁| ≤ R₁ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg a₁) heps).trans ha₁
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [show (a₀ + eps * a₁) ^ 2 - a₀ ^ 2 = a₁ * (2 * a₀ + eps * a₁) * eps by ring, abs_mul,
    abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha₁ hlin (abs_nonneg _) hR₁) (abs_nonneg eps)

private theorem abs_cube_twoScale_sub_le {a₀ a₁ eps R R₁ : ℝ}
    (ha₀ : |a₀| ≤ R) (ha₁ : |a₁| ≤ R₁) (heps : |eps| ≤ 1) :
    |(a₀ + eps * a₁) ^ 3 - a₀ ^ 3| ≤ R₁ * (3 * R ^ 2 + 3 * R * R₁ + R₁ ^ 2) * |eps| := by
  have hR : 0 ≤ R := (abs_nonneg _).trans ha₀
  have hR₁ : 0 ≤ R₁ := (abs_nonneg _).trans ha₁
  have hea₁ : |eps * a₁| ≤ R₁ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg a₁) heps).trans ha₁
  have hsq_a₀ : |a₀| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha₀ 2
  have hsq_ea₁ : |eps * a₁| ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hea₁ 2
  have hprod : |a₀| * |eps * a₁| ≤ R * R₁ := mul_le_mul ha₀ hea₁ (abs_nonneg _) hR
  have hquad : |3 * a₀ ^ 2 + 3 * a₀ * (eps * a₁) + (eps * a₁) ^ 2| ≤
      3 * R ^ 2 + 3 * R * R₁ + R₁ ^ 2 := by
    have ht1 : |3 * a₀ ^ 2| ≤ 3 * R ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]; linarith
    have ht2 : |3 * a₀ * (eps * a₁)| ≤ 3 * R * R₁ := by
      rw [show 3 * a₀ * (eps * a₁) = 3 * (a₀ * (eps * a₁)) by ring, abs_mul,
        abs_of_nonneg (by norm_num), abs_mul]
      linarith
    have ht3 : |(eps * a₁) ^ 2| ≤ R₁ ^ 2 := by rwa [abs_pow]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht1 ht2) ht3)
  rw [show (a₀ + eps * a₁) ^ 3 - a₀ ^ 3 =
      a₁ * (3 * a₀ ^ 2 + 3 * a₀ * (eps * a₁) + (eps * a₁) ^ 2) * eps by ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha₁ hquad (abs_nonneg _) hR₁) (abs_nonneg eps)

/-- Quantitative `O(|eps|)` residual bound between the exact phase-shift right-hand side
`vdpPsiRhs` evaluated on two-scale expansions and the $O(1)$ two-scale phase right-hand side
`vdpTwoScalePhaseRhs a0 psi0 t (t / eps)` for `eps ≠ 0` and `|eps| ≤ 1`. -/
theorem abs_vdpPsiRhs_twoScale_sub_le {eps : ℝ} (heps : eps ≠ 0)
    {a0 psi0 : ℝ → ℝ} {a1 psi1 : ℝ → ℝ → ℝ} {t R R₁ P₁ : ℝ}
    (ha0 : |a0 t| ≤ R) (ha1 : |a1 t (t / eps)| ≤ R₁)
    (hpsi1 : |psi1 t (t / eps)| ≤ P₁) (heps_le : |eps| ≤ 1) :
    |vdpPsiRhs eps (twoScaleAnsatz a0 a1 eps) (twoScaleAnsatz psi0 psi1 eps) t -
        vdpTwoScalePhaseRhs a0 psi0 t (t / eps)| ≤
      ((3 / 4) * R₁ * (2 * R + R₁) + (1 + 2 * R ^ 2) * P₁) * |eps| := by
  let tau : ℝ := t / eps
  let θ₂₀ : ℝ := 2 * tau + 2 * psi0 t
  let θ₂ : ℝ := θ₂₀ + 2 * eps * psi1 t tau
  let θ₄₀ : ℝ := 4 * tau + 4 * psi0 t
  let θ₄ : ℝ := θ₄₀ + 4 * eps * psi1 t tau
  have harg2 : (2 / eps) * (t + eps * twoScaleAnsatz psi0 psi1 eps t) = θ₂ := by
    simp only [twoScaleAnsatz_apply, θ₂, θ₂₀, tau]
    field_simp [heps]; ring
  have harg4 : (4 / eps) * (t + eps * twoScaleAnsatz psi0 psi1 eps t) = θ₄ := by
    simp only [twoScaleAnsatz_apply, θ₄, θ₄₀, tau]
    field_simp [heps]; ring
  have hsq : |(a0 t + eps * a1 t tau) ^ 2 - a0 t ^ 2| ≤ R₁ * (2 * R + R₁) * |eps| :=
    abs_sq_twoScale_sub_le ha0 ha1 heps_le
  have hsq_neg : |(1 - (a0 t + eps * a1 t tau) ^ 2) - (1 - a0 t ^ 2)| ≤
      R₁ * (2 * R + R₁) * |eps| := by
    rw [show (1 - (a0 t + eps * a1 t tau) ^ 2) - (1 - a0 t ^ 2) =
      -((a0 t + eps * a1 t tau) ^ 2 - a0 t ^ 2) by ring, abs_neg]
    exact hsq
  have hsin2 : |Real.sin θ₂ - Real.sin θ₂₀| ≤ 2 * P₁ * |eps| := by
    refine (Real.abs_sin_sub_sin_le θ₂ θ₂₀).trans ?_
    rw [show θ₂ - θ₂₀ = 2 * psi1 t tau * eps by simp [θ₂]; ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg eps)
  have hsin4 : |Real.sin θ₄ - Real.sin θ₄₀| ≤ 4 * P₁ * |eps| := by
    refine (Real.abs_sin_sub_sin_le θ₄ θ₄₀).trans ?_
    rw [show θ₄ - θ₄₀ = 4 * psi1 t tau * eps by simp [θ₄]; ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg eps)
  have ha0_sq : |a0 t ^ 2| ≤ R ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
  have h1_sub_sq : |1 - a0 t ^ 2| ≤ 1 + R ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    exact add_le_add le_rfl ha0_sq
  have hb1 := abs_mul_sub_mul_le_unit hsq_neg (Real.abs_sin_le_one θ₂) h1_sub_sq hsin2
  have hb2 := abs_mul_sub_mul_le_unit hsq (Real.abs_sin_le_one θ₄) ha0_sq hsin4
  rw [vdpPsiRhs_apply, vdpTwoScalePhaseRhs_eq_sin_add, harg2, harg4, twoScaleAnsatz_apply]
  change |(1 / 2) * Real.sin θ₂ - (1 / 2) * (a0 t + eps * a1 t tau) ^ 2 * Real.sin θ₂ -
      (1 / 4) * (a0 t + eps * a1 t tau) ^ 2 * Real.sin θ₄ -
      ((1 / 2) * (1 - a0 t ^ 2) * Real.sin θ₂₀ - (1 / 4) * a0 t ^ 2 * Real.sin θ₄₀)| ≤ _
  have hsplit : (1 / 2) * Real.sin θ₂ - (1 / 2) * (a0 t + eps * a1 t tau) ^ 2 * Real.sin θ₂ -
      (1 / 4) * (a0 t + eps * a1 t tau) ^ 2 * Real.sin θ₄ -
      ((1 / 2) * (1 - a0 t ^ 2) * Real.sin θ₂₀ - (1 / 4) * a0 t ^ 2 * Real.sin θ₄₀) =
      (1 / 2) * ((1 - (a0 t + eps * a1 t tau) ^ 2) * Real.sin θ₂ -
        (1 - a0 t ^ 2) * Real.sin θ₂₀) -
      (1 / 4) * ((a0 t + eps * a1 t tau) ^ 2 * Real.sin θ₄ - a0 t ^ 2 * Real.sin θ₄₀) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith

/-- Quantitative `O(|eps|)` residual bound between the exact amplitude right-hand side `vdpAmpRhs`
evaluated on two-scale expansions `(twoScaleAnsatz a0 a1 eps,
unitWkbPhase (twoScaleAnsatz psi0 psi1 eps) eps)` and the $O(1)$ two-scale amplitude right-hand
side `vdpTwoScaleAmpRhs a0 psi0 t (t / eps)` for `eps ≠ 0` and `|eps| ≤ 1`. -/
theorem abs_vdpAmpRhs_twoScale_sub_le {eps : ℝ} (heps : eps ≠ 0)
    {a0 psi0 : ℝ → ℝ} {a1 psi1 : ℝ → ℝ → ℝ} {t R R₁ P₁ : ℝ}
    (ha0 : |a0 t| ≤ R) (ha1 : |a1 t (t / eps)| ≤ R₁)
    (hpsi1 : |psi1 t (t / eps)| ≤ P₁) (heps_le : |eps| ≤ 1) :
    |vdpAmpRhs eps (twoScaleAnsatz a0 a1 eps)
          (unitWkbPhase (twoScaleAnsatz psi0 psi1 eps) eps) t -
        vdpTwoScaleAmpRhs a0 psi0 t (t / eps)| ≤
      (R₁ + (1 / 2) * R₁ * (3 * R ^ 2 + 3 * R * R₁ + R₁ ^ 2) +
        R * (1 + R ^ 2) * P₁) * |eps| := by
  let tau : ℝ := t / eps
  let θ₂₀ : ℝ := 2 * tau + 2 * psi0 t
  let θ₂ : ℝ := θ₂₀ + 2 * eps * psi1 t tau
  let θ₄₀ : ℝ := 4 * tau + 4 * psi0 t
  let θ₄ : ℝ := θ₄₀ + 4 * eps * psi1 t tau
  have harg2 : 2 * unitWkbPhase (twoScaleAnsatz psi0 psi1 eps) eps t / eps = θ₂ := by
    simp only [unitWkbPhase_apply, twoScaleAnsatz_apply, θ₂, θ₂₀, tau]
    field_simp [heps]; ring
  have harg4 : 4 * unitWkbPhase (twoScaleAnsatz psi0 psi1 eps) eps t / eps = θ₄ := by
    simp only [unitWkbPhase_apply, twoScaleAnsatz_apply, θ₄, θ₄₀, tau]
    field_simp [heps]; ring
  have hlin : |(a0 t + eps * a1 t tau) - a0 t| ≤ R₁ * |eps| := by
    rw [add_sub_cancel_left, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ha1 (abs_nonneg eps)
  have hcube : |(a0 t + eps * a1 t tau) ^ 3 - a0 t ^ 3| ≤
      R₁ * (3 * R ^ 2 + 3 * R * R₁ + R₁ ^ 2) * |eps| :=
    abs_cube_twoScale_sub_le ha0 ha1 heps_le
  have hcos2 : |Real.cos θ₂ - Real.cos θ₂₀| ≤ 2 * P₁ * |eps| := by
    refine (Real.abs_cos_sub_cos_le θ₂ θ₂₀).trans ?_
    rw [show θ₂ - θ₂₀ = 2 * psi1 t tau * eps by simp [θ₂]; ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg eps)
  have hcos4 : |Real.cos θ₄ - Real.cos θ₄₀| ≤ 4 * P₁ * |eps| := by
    refine (Real.abs_cos_sub_cos_le θ₄ θ₄₀).trans ?_
    rw [show θ₄ - θ₄₀ = 4 * psi1 t tau * eps by simp [θ₄]; ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg eps)
  have ha0_cube : |a0 t ^ 3| ≤ R ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha0 3
  have hb2 := abs_mul_sub_mul_le_unit hlin (Real.abs_cos_le_one θ₂) ha0 hcos2
  have hb4 := abs_mul_sub_mul_le_unit hcube (Real.abs_cos_le_one θ₄) ha0_cube hcos4
  rw [vdpAmpRhs_apply, vdpTwoScaleAmpRhs_eq_cos_add, harg2, harg4, twoScaleAnsatz_apply]
  change |(1 / 2) * (a0 t + eps * a1 t tau) - (1 / 4) * (a0 t + eps * a1 t tau) ^ 3 -
      (1 / 2) * (a0 t + eps * a1 t tau) * Real.cos θ₂ +
      (1 / 4) * (a0 t + eps * a1 t tau) ^ 3 * Real.cos θ₄ -
      ((1 / 2) * a0 t - (1 / 4) * a0 t ^ 3 -
        (1 / 2) * a0 t * Real.cos θ₂₀ + (1 / 4) * a0 t ^ 3 * Real.cos θ₄₀)| ≤ _
  have hsplit : (1 / 2) * (a0 t + eps * a1 t tau) - (1 / 4) * (a0 t + eps * a1 t tau) ^ 3 -
      (1 / 2) * (a0 t + eps * a1 t tau) * Real.cos θ₂ +
      (1 / 4) * (a0 t + eps * a1 t tau) ^ 3 * Real.cos θ₄ -
      ((1 / 2) * a0 t - (1 / 4) * a0 t ^ 3 -
        (1 / 2) * a0 t * Real.cos θ₂₀ + (1 / 4) * a0 t ^ 3 * Real.cos θ₄₀) =
      ((1 / 2) * ((a0 t + eps * a1 t tau) - a0 t) -
        (1 / 4) * ((a0 t + eps * a1 t tau) ^ 3 - a0 t ^ 3)) +
      (-(1 / 2) * ((a0 t + eps * a1 t tau) * Real.cos θ₂ - a0 t * Real.cos θ₂₀) +
        (1 / 4) * ((a0 t + eps * a1 t tau) ^ 3 * Real.cos θ₄ - a0 t ^ 3 * Real.cos θ₄₀)) := by
    ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_add_le _ _))).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  linarith

/-! ### Sublinear Fast-Scale Averaging and Leading-Order Equations -/

/-- Sublinear-growth fast-scale averaging theorem: if `u'(τ) = c + R(τ)` for all `τ ≥ 0`,
`R` is locally integrable on `[0, ∞)`, `u(τ) / τ → 0` as `τ → ∞`, and
`(1 / T) ∫₀^T R(τ) dτ → 0` as `T → ∞`, then the secular drift `c` vanishes. -/
theorem eq_zero_of_sublinear_growth_avg {u R : ℝ → ℝ} {c : ℝ}
    (hu : ∀ tau : ℝ, 0 ≤ tau → HasDerivAt u (c + R tau) tau)
    (hR_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable R MeasureTheory.volume 0 T)
    (hu_sub : Filter.Tendsto (fun tau : ℝ => u tau / tau) Filter.atTop (nhds 0))
    (hR_avg : Filter.Tendsto
      (fun T : ℝ => (∫ tau in (0 : ℝ)..T, R tau) / T) Filter.atTop (nhds 0)) : c = 0 := by
  have hev : (fun _ : ℝ => c) =ᶠ[Filter.atTop]
      (fun T : ℝ => u T / T - u 0 / T - (∫ tau in (0 : ℝ)..T, R tau) / T) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ioi (0 : ℝ), Filter.Ioi_mem_atTop 0, fun T hT => ?_⟩
    have hint_c : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume 0 T :=
      intervalIntegrable_const
    have hftc : ∫ tau in (0 : ℝ)..T, (c + R tau) = u T - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
        (fun x hx => (hu x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => hu x hx.1.le) (hint_c.add (hR_int T hT.le))
    have hconst : ∫ _ in (0 : ℝ)..T, c = T * c := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_add hint_c (hR_int T hT.le), hconst] at hftc
    have hTc : c = (u T - u 0 - ∫ tau in (0 : ℝ)..T, R tau) / T := by field_simp [hT.ne']; linarith
    rw [hTc]; ring
  have hlim : Filter.Tendsto
      (fun T : ℝ => u T / T - u 0 / T - (∫ tau in (0 : ℝ)..T, R tau) / T)
      Filter.atTop (nhds (0 - 0 - 0)) :=
    (hu_sub.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)).sub hR_avg
  rw [sub_zero, sub_zero] at hlim
  exact tendsto_const_nhds_iff.mp (hlim.congr' hev.symm)

private theorem tendsto_div_atTop_of_abs_le {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ T : ℝ, 0 < T → |f T| ≤ C / T) : Filter.Tendsto f Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    (Filter.eventually_atTop.mpr ⟨1, fun T _ => abs_nonneg _⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT => hf T (by linarith)⟩)

private theorem tendsto_sin_avg_zero {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto (fun T : ℝ => (∫ tau in (0 : ℝ)..T, Real.sin (ω * tau)) / T)
      Filter.atTop (nhds 0) := by
  have hint : ∀ T : ℝ, ∫ tau in (0 : ℝ)..T, Real.sin (ω * tau) = (1 - Real.cos (ω * T)) / ω :=
    fun T => by
      have hd : ∀ tau : ℝ,
          HasDerivAt (fun s : ℝ => -Real.cos (ω * s) / ω) (Real.sin (ω * tau)) tau := fun tau =>
        (((Real.hasDerivAt_cos (ω * tau)).comp tau
          ((hasDerivAt_id tau).const_mul ω)).neg.div_const ω).congr_deriv (by field_simp [hω])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun tau _ => hd tau)
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
      simp only [mul_zero, Real.cos_zero]; ring
  simp_rw [hint]
  refine tendsto_div_atTop_of_abs_le (2 / |ω|) fun T hT => ?_
  have hcos : |1 - Real.cos (ω * T)| ≤ 2 := by
    linarith [abs_sub (1 : ℝ) (Real.cos (ω * T)), (abs_one : |(1 : ℝ)| = 1),
      Real.abs_cos_le_one (ω * T)]
  rw [abs_div, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcos (abs_nonneg ω)) hT.le

private theorem tendsto_cos_avg_zero {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto (fun T : ℝ => (∫ tau in (0 : ℝ)..T, Real.cos (ω * tau)) / T)
      Filter.atTop (nhds 0) := by
  have hint : ∀ T : ℝ, ∫ tau in (0 : ℝ)..T, Real.cos (ω * tau) = Real.sin (ω * T) / ω := fun T => by
    have hd : ∀ tau : ℝ,
        HasDerivAt (fun s : ℝ => Real.sin (ω * s) / ω) (Real.cos (ω * tau)) tau := fun tau =>
      (((Real.hasDerivAt_sin (ω * tau)).comp tau
        ((hasDerivAt_id tau).const_mul ω)).div_const ω).congr_deriv (by field_simp [hω])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun tau _ => hd tau)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  simp_rw [hint]
  refine tendsto_div_atTop_of_abs_le (1 / |ω|) fun T hT => ?_
  rw [abs_div, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg ω)) hT.le

private theorem tendsto_trig_comb_avg_zero (c1 c2 c3 c4 : ℝ) :
    Filter.Tendsto
      (fun T : ℝ => (∫ tau in (0 : ℝ)..T,
        c1 * Real.sin (2 * tau) + c2 * Real.cos (2 * tau) +
          c3 * Real.sin (4 * tau) + c4 * Real.cos (4 * tau)) / T)
      Filter.atTop (nhds 0) := by
  have hint : ∀ T : ℝ,
      (∫ tau in (0 : ℝ)..T,
        c1 * Real.sin (2 * tau) + c2 * Real.cos (2 * tau) +
          c3 * Real.sin (4 * tau) + c4 * Real.cos (4 * tau)) / T =
      c1 * ((∫ tau in (0 : ℝ)..T, Real.sin (2 * tau)) / T) +
        c2 * ((∫ tau in (0 : ℝ)..T, Real.cos (2 * tau)) / T) +
        c3 * ((∫ tau in (0 : ℝ)..T, Real.sin (4 * tau)) / T) +
        c4 * ((∫ tau in (0 : ℝ)..T, Real.cos (4 * tau)) / T) := fun T => by
    have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 T :=
      fun f hf => hf.intervalIntegrable 0 T
    rw [intervalIntegral.integral_add (((hi _ (by fun_prop)).add (hi _ (by fun_prop))).add
          (hi _ (by fun_prop))) (hi _ (by fun_prop)),
      intervalIntegral.integral_add ((hi _ (by fun_prop)).add (hi _ (by fun_prop)))
        (hi _ (by fun_prop)),
      intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  simp_rw [hint]
  simpa [add_assoc] using
    (((tendsto_sin_avg_zero (by norm_num : (2 : ℝ) ≠ 0)).const_mul c1).add
      ((tendsto_cos_avg_zero (by norm_num : (2 : ℝ) ≠ 0)).const_mul c2)).add
      (((tendsto_sin_avg_zero (by norm_num : (4 : ℝ) ≠ 0)).const_mul c3).add
        ((tendsto_cos_avg_zero (by norm_num : (4 : ℝ) ≠ 0)).const_mul c4))

private theorem trig_twoScale_drift_eq (c1 c2 c3 c4 : ℝ) {u1 : ℝ → ℝ} {d c0 : ℝ}
    (hu1 : ∀ tau : ℝ, 0 ≤ tau → DifferentiableAt ℝ u1 tau)
    (heq : ∀ tau : ℝ, 0 ≤ tau → d + deriv u1 tau =
      c0 + c1 * Real.sin (2 * tau) + c2 * Real.cos (2 * tau) +
        c3 * Real.sin (4 * tau) + c4 * Real.cos (4 * tau))
    (hsub : Filter.Tendsto (fun tau : ℝ => u1 tau / tau) Filter.atTop (nhds 0)) : d = c0 := by
  let R : ℝ → ℝ := fun tau => c1 * Real.sin (2 * tau) + c2 * Real.cos (2 * tau) +
    c3 * Real.sin (4 * tau) + c4 * Real.cos (4 * tau)
  have hu : ∀ tau : ℝ, 0 ≤ tau → HasDerivAt u1 ((c0 - d) + R tau) tau := fun tau htau => by
    have hd := (hu1 tau htau).hasDerivAt
    have hval : deriv u1 tau = (c0 - d) + R tau := by dsimp [R]; linarith [heq tau htau]
    rwa [hval] at hd
  linarith [eq_zero_of_sublinear_growth_avg hu
    (fun T _ => Continuous.intervalIntegrable (by fun_prop) 0 T) hsub
    (tendsto_trig_comb_avg_zero c1 c2 c3 c4)]

/-- Solvability condition for the $O(1)$ two-scale phase equation: sublinear growth of `psi1 t`
forces `deriv psi0 t = 0`. -/
theorem vdpLeadingOrderPhase_deriv_eq_zero
    {a0 psi0 : ℝ → ℝ} {psi1 : ℝ → ℝ → ℝ} {t : ℝ}
    (hpsi1_diff : ∀ tau : ℝ, 0 ≤ tau → DifferentiableAt ℝ (psi1 t) tau)
    (h_eq : ∀ tau : ℝ, 0 ≤ tau →
      deriv psi0 t + deriv (psi1 t) tau = vdpTwoScalePhaseRhs a0 psi0 t tau)
    (h_sub : Filter.Tendsto (fun tau : ℝ => psi1 t tau / tau) Filter.atTop (nhds 0)) :
    deriv psi0 t = 0 := by
  refine trig_twoScale_drift_eq ((1 / 2) * (1 - a0 t ^ 2) * Real.cos (2 * psi0 t))
    ((1 / 2) * (1 - a0 t ^ 2) * Real.sin (2 * psi0 t))
    (-(1 / 4) * a0 t ^ 2 * Real.cos (4 * psi0 t))
    (-(1 / 4) * a0 t ^ 2 * Real.sin (4 * psi0 t)) hpsi1_diff (fun tau htau => ?_) h_sub
  rw [h_eq tau htau, vdpTwoScalePhaseRhs_def]; ring

/-- Solvability condition for the $O(1)$ two-scale amplitude equation: sublinear growth of `a1 t`
forces `deriv a0 t = (1 / 2) * a0 t - (1 / 4) * a0 t ^ 3`. -/
theorem vdpLeadingOrderAmp_ode
    {a0 psi0 : ℝ → ℝ} {a1 : ℝ → ℝ → ℝ} {t : ℝ}
    (ha1_diff : ∀ tau : ℝ, 0 ≤ tau → DifferentiableAt ℝ (a1 t) tau)
    (h_eq : ∀ tau : ℝ, 0 ≤ tau →
      deriv a0 t + deriv (a1 t) tau = vdpTwoScaleAmpRhs a0 psi0 t tau)
    (h_sub : Filter.Tendsto (fun tau : ℝ => a1 t tau / tau) Filter.atTop (nhds 0)) :
    deriv a0 t = (1 / 2) * a0 t - (1 / 4) * a0 t ^ 3 := by
  refine trig_twoScale_drift_eq ((1 / 2) * a0 t * Real.sin (2 * psi0 t))
    (-(1 / 2) * a0 t * Real.cos (2 * psi0 t)) (-(1 / 4) * a0 t ^ 3 * Real.sin (4 * psi0 t))
    ((1 / 4) * a0 t ^ 3 * Real.cos (4 * psi0 t)) ha1_diff (fun tau htau => ?_) h_sub
  rw [h_eq tau htau, vdpTwoScaleAmpRhs_def]; ring

private theorem tendsto_trig_comb_div_atTop (f g : ℝ → ℝ) (A B : ℝ)
    (hf : ∀ tau : ℝ, |f tau| ≤ 1) (hg : ∀ tau : ℝ, |g tau| ≤ 1) :
    Filter.Tendsto (fun tau : ℝ => (A * f tau + B * g tau) / tau) Filter.atTop (nhds 0) :=
  tendsto_div_atTop_of_abs_le (|A| + |B|) fun tau htau => by
    rw [abs_div, abs_of_pos htau]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_)) htau.le
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg A) (hf tau)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg B) (hg tau)

/-- Existence of bounded (and hence sublinear) fast-scale corrections `(a1, psi1)` solving both
$O(1)$ two-scale equations whenever `(a0, psi0)` satisfies the leading-order ODEs. -/
theorem exists_sublinear_twoScale_corrections {a0 psi0 : ℝ → ℝ}
    (ha0 : ∀ t : ℝ, deriv a0 t = (1 / 2) * a0 t - (1 / 4) * a0 t ^ 3)
    (hpsi0 : ∀ t : ℝ, deriv psi0 t = 0) :
    ∃ a1 psi1 : ℝ → ℝ → ℝ,
      (∀ t tau : ℝ, DifferentiableAt ℝ (a1 t) tau ∧ DifferentiableAt ℝ (psi1 t) tau) ∧
      (∀ t tau : ℝ,
        deriv a0 t + deriv (a1 t) tau = vdpTwoScaleAmpRhs a0 psi0 t tau ∧
        deriv psi0 t + deriv (psi1 t) tau = vdpTwoScalePhaseRhs a0 psi0 t tau) ∧
      (∀ t : ℝ,
        Filter.Tendsto (fun tau : ℝ => a1 t tau / tau) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun tau : ℝ => psi1 t tau / tau) Filter.atTop (nhds 0)) := by
  let a1 : ℝ → ℝ → ℝ := fun t tau => -(1 / 4) * a0 t * Real.sin (2 * tau + 2 * psi0 t) +
    (1 / 16) * a0 t ^ 3 * Real.sin (4 * tau + 4 * psi0 t)
  let psi1 : ℝ → ℝ → ℝ := fun t tau => -(1 / 4) * (1 - a0 t ^ 2) *
    Real.cos (2 * tau + 2 * psi0 t) + (1 / 16) * a0 t ^ 2 * Real.cos (4 * tau + 4 * psi0 t)
  have hlin : ∀ t tau c d : ℝ, HasDerivAt (fun s : ℝ => c * s + d) c tau := fun t tau c d => by
    simpa using ((hasDerivAt_id tau).const_mul c).add_const d
  have ha1_deriv : ∀ t tau : ℝ, HasDerivAt (a1 t) (-(1 / 2) * a0 t *
      Real.cos (2 * tau + 2 * psi0 t) + (1 / 4) * a0 t ^ 3 * Real.cos (4 * tau + 4 * psi0 t)) tau :=
    fun t tau => (((Real.hasDerivAt_sin (2 * tau + 2 * psi0 t)).comp tau
      (hlin t tau 2 (2 * psi0 t))).const_mul (-(1 / 4) * a0 t)).add
      (((Real.hasDerivAt_sin (4 * tau + 4 * psi0 t)).comp tau (hlin t tau 4 (4 * psi0 t))).const_mul
        ((1 / 16) * a0 t ^ 3)) |>.congr_deriv (by ring)
  have hpsi1_deriv : ∀ t tau : ℝ, HasDerivAt (psi1 t) (vdpTwoScalePhaseRhs a0 psi0 t tau) tau :=
    fun t tau => (((Real.hasDerivAt_cos (2 * tau + 2 * psi0 t)).comp tau
      (hlin t tau 2 (2 * psi0 t))).const_mul (-(1 / 4) * (1 - a0 t ^ 2))).add
      (((Real.hasDerivAt_cos (4 * tau + 4 * psi0 t)).comp tau (hlin t tau 4 (4 * psi0 t))).const_mul
        ((1 / 16) * a0 t ^ 2)) |>.congr_deriv (by rw [vdpTwoScalePhaseRhs_eq_sin_add]; ring)
  refine ⟨a1, psi1,
    fun t tau => ⟨(ha1_deriv t tau).differentiableAt, (hpsi1_deriv t tau).differentiableAt⟩,
    fun t tau => ⟨by rw [ha0 t, (ha1_deriv t tau).deriv, vdpTwoScaleAmpRhs_eq_cos_add]; ring,
      by rw [hpsi0 t, (hpsi1_deriv t tau).deriv]; ring⟩,
    fun t => ⟨tendsto_trig_comb_div_atTop _ _ _ _
        (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _),
      tendsto_trig_comb_div_atTop _ _ _ _
        (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _)⟩⟩

/-! ### Leading-Order Bernoulli Amplitude Equation and Limit Cycle -/

/-- Limit-cycle radius `√2` of the leading-order van der Pol amplitude equation
`a_t = (1 / 2) a - (1 / 4) a^3`. -/
@[expose]
def vdpLimitCycleAmp : ℝ := Real.sqrt 2

/-- Definitional equation for `vdpLimitCycleAmp`. -/
theorem vdpLimitCycleAmp_def : vdpLimitCycleAmp = Real.sqrt 2 := rfl

/-- Positivity of `vdpLimitCycleAmp`. -/
@[simp]
theorem vdpLimitCycleAmp_pos : 0 < vdpLimitCycleAmp := by rw [vdpLimitCycleAmp_def]; positivity

/-- Squared value `vdpLimitCycleAmp ^ 2 = 2`. -/
@[simp, grind =]
theorem vdpLimitCycleAmp_sq : vdpLimitCycleAmp ^ 2 = 2 := by
  rw [vdpLimitCycleAmp_def, Real.sq_sqrt (by norm_num)]

/-- `vdpLimitCycleAmp = √2` is a stationary point of the leading-order amplitude equation. -/
theorem vdpLimitCycleAmp_equilibrium :
    (1 / 2 : ℝ) * vdpLimitCycleAmp - (1 / 4 : ℝ) * vdpLimitCycleAmp ^ 3 = 0 := by
  have hcube : vdpLimitCycleAmp ^ 3 = 2 * vdpLimitCycleAmp := by
    rw [show vdpLimitCycleAmp ^ 3 = vdpLimitCycleAmp ^ 2 * vdpLimitCycleAmp by ring,
      vdpLimitCycleAmp_sq]
  rw [hcube]; ring

/-- Exact closed-form solution `t ↦ √2 / √(1 + (2 / a₀^2 - 1) exp (-t))` to the leading-order
Bernoulli amplitude ODE `a_t = (1 / 2) a - (1 / 4) a^3` with initial amplitude `a(0) = a₀ > 0`. -/
@[expose]
def vdpLeadingAmpExact (a₀ t : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt (1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t))

/-- Definitional equation for `vdpLeadingAmpExact`. -/
theorem vdpLeadingAmpExact_def (a₀ t : ℝ) :
    vdpLeadingAmpExact a₀ t = Real.sqrt 2 / Real.sqrt (1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t)) :=
  rfl

/-- Initial value `vdpLeadingAmpExact a₀ 0 = a₀` for `a₀ > 0`. -/
@[simp, grind =]
theorem vdpLeadingAmpExact_zero {a₀ : ℝ} (ha₀ : 0 < a₀) : vdpLeadingAmpExact a₀ 0 = a₀ := by
  rw [vdpLeadingAmpExact_def]; simp only [neg_zero, Real.exp_zero, mul_one]
  have h1 : 1 + (2 / a₀ ^ 2 - 1) = (Real.sqrt 2 / a₀) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [h1, Real.sqrt_sq (by positivity)]; field_simp [ha₀.ne']

/-- Constant trajectory at the limit cycle `vdpLimitCycleAmp = √2`. -/
@[simp, grind =]
theorem vdpLeadingAmpExact_eq_limitCycle (t : ℝ) :
    vdpLeadingAmpExact vdpLimitCycleAmp t = vdpLimitCycleAmp := by
  rw [vdpLeadingAmpExact_def, vdpLimitCycleAmp_sq]; norm_num [vdpLimitCycleAmp_def]

private theorem vdpDenom_pos {a₀ : ℝ} (ha₀ : 0 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t) := by
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hterm : 0 < (2 / a₀ ^ 2) * Real.exp (-t) := by positivity
  linarith

/-- Strict positivity of `vdpLeadingAmpExact a₀ t` for `a₀ > 0` and `t ≥ 0`. -/
theorem vdpLeadingAmpExact_pos {a₀ : ℝ} (ha₀ : 0 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < vdpLeadingAmpExact a₀ t :=
  div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (vdpDenom_pos ha₀ ht))

/-- Exact squared Bernoulli amplitude identity `a(t)^2 = 2 / (1 + (2 / a₀^2 - 1) exp (-t))` for
`a₀ > 0` and `t ≥ 0`. -/
theorem vdpLeadingAmpExact_sq {a₀ : ℝ} (ha₀ : 0 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    vdpLeadingAmpExact a₀ t ^ 2 = 2 / (1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t)) := by
  rw [vdpLeadingAmpExact_def, div_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (vdpDenom_pos ha₀ ht).le]

/-- `vdpLeadingAmpExact a₀` satisfies `HasDerivAt (vdpLeadingAmpExact a₀)
((1 / 2) * a(t) - (1 / 4) * a(t)^3) t` for all `a₀ > 0` and `t ≥ 0`. -/
theorem hasDerivAt_vdpLeadingAmpExact {a₀ : ℝ} (ha₀ : 0 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (vdpLeadingAmpExact a₀)
      ((1 / 2) * vdpLeadingAmpExact a₀ t - (1 / 4) * vdpLeadingAmpExact a₀ t ^ 3) t := by
  let c : ℝ := 2 / a₀ ^ 2 - 1
  let D : ℝ → ℝ := fun s => 1 + c * Real.exp (-s)
  have hD_pos : 0 < D t := vdpDenom_pos ha₀ ht
  have hD_ne : D t ≠ 0 := hD_pos.ne'
  have hsqrtD_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hD_deriv : HasDerivAt D (-c * Real.exp (-t)) t :=
    (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul c).const_add 1 |>.congr_deriv
      (by ring)
  have hinv_deriv : HasDerivAt (fun s => Real.sqrt 2 * (Real.sqrt (D s))⁻¹)
      (Real.sqrt 2 * (-((-c * Real.exp (-t)) / (2 * Real.sqrt (D t))) /
        (Real.sqrt (D t)) ^ 2)) t :=
    ((hD_deriv.sqrt hD_ne).inv hsqrtD_ne).const_mul (Real.sqrt 2)
  have hfun : (fun s => Real.sqrt 2 * (Real.sqrt (D s))⁻¹) = vdpLeadingAmpExact a₀ := by
    ext s; rw [vdpLeadingAmpExact_def, div_eq_mul_inv]
  rw [hfun] at hinv_deriv
  refine hinv_deriv.congr_deriv ?_
  rw [vdpLeadingAmpExact_def]
  have hsqD : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hD_pos.le
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show -c * Real.exp (-t) = 1 - D t by simp only [D, c]; ring]
  change Real.sqrt 2 * (-((1 - D t) / (2 * Real.sqrt (D t))) / Real.sqrt (D t) ^ 2) =
    1 / 2 * (Real.sqrt 2 / Real.sqrt (D t)) - 1 / 4 * (Real.sqrt 2 / Real.sqrt (D t)) ^ 3
  generalize hS : Real.sqrt (D t) = S at hsqD hsqrtD_ne ⊢
  have hcubeA : (Real.sqrt 2 / S) ^ 3 = (2 * Real.sqrt 2) / (D t * S) := by
    rw [div_pow, show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq2,
      show S ^ 3 = S ^ 2 * S by ring, hsqD]
  rw [hcubeA, hsqD]; field_simp [hD_ne, hsqrtD_ne]; ring

/-- Asymptotic convergence of the exact leading-order Bernoulli amplitude trajectory
`vdpLeadingAmpExact a₀ t` to the limit-cycle amplitude `vdpLimitCycleAmp = √2` as `t → ∞` for any
positive initial amplitude `0 < a₀`. -/
theorem tendsto_vdpLeadingAmpExact {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Filter.Tendsto (vdpLeadingAmpExact a₀) Filter.atTop (nhds vdpLimitCycleAmp) := by
  have hev : (fun t : ℝ => Real.sqrt (2 / (1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t)))) =ᶠ[Filter.atTop]
      vdpLeadingAmpExact a₀ :=
    Filter.eventually_atTop.mpr ⟨0, fun t ht => by
      dsimp only
      rw [← vdpLeadingAmpExact_sq ha₀ ht, Real.sqrt_sq (vdpLeadingAmpExact_pos ha₀ ht).le]⟩
  have hD : Filter.Tendsto (fun t : ℝ => 1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t))
      Filter.atTop (nhds 1) := by
    have hmul := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 / a₀ ^ 2 - 1)
    rw [mul_zero] at hmul; simpa using hmul.const_add 1
  have hsq : Filter.Tendsto (fun t : ℝ => 2 / (1 + (2 / a₀ ^ 2 - 1) * Real.exp (-t)))
      Filter.atTop (nhds (2 / 1)) := tendsto_const_nhds.div hD one_ne_zero
  rw [div_one] at hsq
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr' hev

attribute [nolint defsWithUnderscore]
  twoScaleAnsatz vdpLeadingAmpExact vdpLimitCycleAmp vdpTwoScaleAmpRhs vdpTwoScalePhaseRhs

end Papers.arxiv_2606_13807
