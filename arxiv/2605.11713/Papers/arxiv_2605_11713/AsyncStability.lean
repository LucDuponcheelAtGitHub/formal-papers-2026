module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Gourab Kumar Sar,
   Timoteo Carletti, "The role of asymmetric time delay and its structure in 1D swarmalators",
   arXiv:2605.11713 (v1), https://arxiv.org/abs/2605.11713. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Stability of the Asynchronous State in 1D Swarmalators with Asymmetric Delay

This module formalizes the continuum linear stability analysis of the spatially and
phase-uniform asynchronous state for the one-dimensional swarmalator model with asymmetric
self-interaction time delay $\tau \ge 0$, proved under standard Lean axioms.

## Main declarations

* Continuum uniform density and linearized integro-differential operators:
  `asyncUniformDensity`, `integral_asyncUniformDensity`, `asyncLinOpU`, `asyncLinOpV`,
  `torusFourierMode`, `asyncLinOpU_torusFourierMode`, `asyncLinOpV_torusFourierMode`, and
  `exists_nonzero_activeMode_eigenvector_iff`.
* Characteristic quasipolynomial and its derivative:
  `asyncCharPoly`, `asyncCharPoly_eq_expanded`, `asyncCharPolyDeriv`,
  `hasDerivAt_asyncCharPoly`, `asyncCharPoly_zero`, `asyncCharPolyDeriv_zero`, and
  `asyncCharPolyDeriv_zero_eq_zero_iff`.
* Non-delayed stability criterion ($\tau = 0$):
  `asyncCharPoly_zero_delay`, `async_tau_zero_stable_iff`, and
  `async_tau_zero_stable_iff_of_add_ne_zero`.
* Hopf bifurcation analysis ($\tau > 0$, $\lambda = \iota\omega$ with $\omega > 0$):
  `asyncCharPoly_I_mul_eq_zero_iff`, `cos_mul_delay_eq_zero_of_async_hopf`, `asyncHopfDisc`,
  `asyncHopfFreqPlus`, `asyncHopfFreqMinus`, `asyncCritDelayPlus`, `asyncCritDelayMinus`,
  `asyncOddHopfFreqPlus`, `asyncOddHopfFreqMinus`, `asyncOddCritDelayOne`,
  `async_hopf_even_branch_iff`, `async_hopf_odd_branch_iff`, `async_hopf_iff`,
  `asyncCritDelayPlus_eq`, `asyncCritDelayMinus_eq`, and `asyncOddCritDelayOne_eq`.
* Real-root instability beyond the zero-eigenvalue multiplicity curve:
  `exists_pos_root_asyncCharPoly_of_pos` and `exists_pos_root_asyncCharPoly_of_pos_couplings`.

## Source correspondence

* `TCarlettiEtAl.tex` (`arXiv:2605.11713v1`), Section III.B.1
  ("Stability of the async state", Eqs. (9)–(39)).

## Formalization notes

* In Eq. (31) (Section III.B.1, lines 419–425), the source writes
  $\tau_c^{\pm} = \frac{\pi}{2JK}[-(J+K) \pm \sqrt{(J+K)^2 - 8JK}]$ for $JK \neq 0$, whereas
  rationalizing $\tau_c^{\pm} = \pi / (2\omega_{\pm})$ from Eq. (30) via
  $\omega_+ \omega_- = JK / 8$ reverses the sign before the radical to $\mp$
  (`asyncCritDelayPlus_eq`, `asyncCritDelayMinus_eq`).
* In Eqs. (18)–(20) ($\tau = 0$, Section III.B.1, lines 352–363),
  $\Delta(\lambda) = \lambda(\lambda - (J+K)/4)$ has a double root at
  $\lambda = 0$ when $J + K = 0$ ($\Delta'(0) = 0$), so the characterization of nonzero
  eigenvalues requires $\Delta'(0) \neq 0$, equivalently $J + K \neq 0$
  (`async_tau_zero_stable_iff`).
-/

public section

namespace Papers.arxiv_2605_11713

/-! ### Continuum uniform density and linearized operators -/

/-- Stationary spatially and phase-uniform density $f_0(x, \theta) = \frac{1}{4\pi^2}$
of the asynchronous state on $\mathbb{S}^1 \times \mathbb{S}^1$. -/
@[expose]
noncomputable def asyncUniformDensity (_ _ : ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2)

@[simp]
theorem asyncUniformDensity_def (x θ : ℝ) :
    asyncUniformDensity x θ = 1 / (4 * Real.pi ^ 2) :=
  rfl

/-- Total mass normalization $\int_0^{2\pi} \int_0^{2\pi} f_0(a, b)\,da\,db = 1$ of the
uniform asynchronous density on $\mathbb{S}^1 \times \mathbb{S}^1$. -/
theorem integral_asyncUniformDensity :
    ∫ a in (0 : ℝ)..(2 * Real.pi), ∫ b in (0 : ℝ)..(2 * Real.pi),
      asyncUniformDensity a b = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [asyncUniformDensity_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hpi]
  norm_num

/-- Linearized integro-differential operator acting on spatial perturbations $u$ around the
uniform asynchronous state under asymmetric self-interaction delay $\tau$. -/
@[expose]
noncomputable def asyncLinOpU (J : ℝ) (u_del v_cur : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((J : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
      (u_del a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        v_cur a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ))

theorem asyncLinOpU_def (J : ℝ) (u_del v_cur : ℝ → ℝ → ℂ) (a b : ℝ) :
    asyncLinOpU J u_del v_cur a b =
      ((J : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
        ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
          (u_del a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
            v_cur a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ)) :=
  rfl

/-- Linearized integro-differential operator acting on phase perturbations $v$ around the
uniform asynchronous state under asymmetric self-interaction delay $\tau$. -/
@[expose]
noncomputable def asyncLinOpV (K : ℝ) (v_del u_cur : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((K : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
      (v_del a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        u_cur a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ))

theorem asyncLinOpV_def (K : ℝ) (v_del u_cur : ℝ → ℝ → ℂ) (a b : ℝ) :
    asyncLinOpV K v_del u_cur a b =
      ((K : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
        ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
          (v_del a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
            u_cur a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ)) :=
  rfl

@[simp]
theorem asyncLinOpU_zero (J a b : ℝ) : asyncLinOpU J 0 0 a b = 0 := by
  simp [asyncLinOpU_def]

@[simp]
theorem asyncLinOpV_zero (K a b : ℝ) : asyncLinOpV K 0 0 a b = 0 := by
  simp [asyncLinOpV_def]

/-- Torus Fourier mode $e^{\iota(ma + nb)}$ on $\mathbb{S}^1 \times \mathbb{S}^1$ for
$(m, n) \in \mathbb{Z}^2$. -/
@[expose]
noncomputable def torusFourierMode (m n : ℤ) (a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b))

theorem torusFourierMode_def (m n : ℤ) (a b : ℝ) :
    torusFourierMode m n a b = Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b)) :=
  rfl

@[simp]
theorem torusFourierMode_zero (m n : ℤ) : torusFourierMode m n 0 0 = 1 := by
  simp [torusFourierMode_def]

private lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * x)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.real_smul]
  · have hne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne]
    have hexp : Complex.exp ((k : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2; push_cast; ring
    rw [hexp]; simp

private lemma integral_exp_pm_one_comb (m : ℤ) (c₁ c₂ : ℂ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (c₁ * Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
        c₂ * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x))) =
      if m = -1 then c₁ * (2 * Real.pi : ℂ) else if m = 1 then c₂ * (2 * Real.pi : ℂ) else 0 := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I (m + 1), integral_exp_int_mul_I (m - 1)]
  by_cases hm1 : m = -1
  · subst hm1; simp
  · by_cases hm2 : m = 1
    · subst hm2; simp
    · simp [hm1, hm2, show m + 1 ≠ 0 by omega, show m - 1 ≠ 0 by omega]

private lemma exp_neg_mul_I_real (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
  have harg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring

private lemma ofReal_cos_eq_exp (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
  rw [Complex.ofReal_cos, Complex.exp_mul_I, exp_neg_mul_I_real]; ring

private lemma ofReal_sin_eq_exp (θ : ℝ) :
    ((Real.sin θ : ℝ) : ℂ) =
      (-Complex.I / 2) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [Complex.ofReal_sin, Complex.exp_mul_I, exp_neg_mul_I_real]; ring_nf; rw [Complex.I_sq]; ring

private lemma exp_mode_mul_exp_sub (m : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (((x - a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Complex.I * a) * Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_mode_mul_exp_neg_sub (m : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (-(((x - a : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * a) * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_exp_mul_cos_sub (m : ℤ) (a : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.cos (x - a) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * (if |m| = 1 then 1 else 0) * Complex.exp (Complex.I * ((m : ℝ) * a)) := by
  have hrew : ∀ x : ℝ,
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.cos (x - a) : ℝ) : ℂ) =
        ((1 / 2 : ℂ) * Complex.exp (-Complex.I * a)) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * a)) *
            Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
    intro x
    rw [ofReal_cos_eq_exp, ← mul_div_assoc, mul_add, add_div,
      exp_mode_mul_exp_sub m a x, exp_mode_mul_exp_neg_sub m a x]; ring
  simp_rw [hrew]
  rw [integral_exp_pm_one_comb]
  by_cases hm1 : m = -1
  · subst hm1
    have hexp : Complex.exp (Complex.I * (((-1 : ℤ) : ℝ) * (a : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
    rw [hexp]; simp [show |(-1 : ℤ)| = 1 by decide]; ring
  · by_cases hm2 : m = 1
    · subst hm2
      have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (a : ℂ))) =
          Complex.exp (Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; simp [hm1, show |(1 : ℤ)| = 1 by decide]; ring
    · have habs : |m| ≠ 1 := by rw [ne_eq, abs_eq zero_le_one]; push Not; exact ⟨hm2, hm1⟩
      simp [hm1, hm2, habs]

private lemma integral_exp_mul_sin_sub (m : ℤ) (a : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.sin (x - a) : ℝ) : ℂ)) =
      (Real.pi : ℂ) * Complex.I * (m : ℂ) * (if |m| = 1 then 1 else 0) *
        Complex.exp (Complex.I * ((m : ℝ) * a)) := by
  have hrew : ∀ x : ℝ,
      Complex.exp (Complex.I * ((m : ℝ) * x)) * ((Real.sin (x - a) : ℝ) : ℂ) =
        ((-Complex.I / 2) * Complex.exp (-Complex.I * a)) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
          (-((-Complex.I / 2) * Complex.exp (Complex.I * a))) *
            Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
    intro x
    rw [ofReal_sin_eq_exp, mul_left_comm, mul_sub, exp_mode_mul_exp_sub m a x]
    rw [mul_assoc _ (Complex.exp _) (Complex.exp _), exp_mode_mul_exp_neg_sub m a x]; ring
  simp_rw [hrew]
  rw [integral_exp_pm_one_comb]
  by_cases hm1 : m = -1
  · subst hm1
    have hexp : Complex.exp (Complex.I * (((-1 : ℤ) : ℝ) * (a : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
    rw [hexp]; simp [show |(-1 : ℤ)| = 1 by decide]; ring
  · by_cases hm2 : m = 1
    · subst hm2
      have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (a : ℂ))) =
          Complex.exp (Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; simp [hm1, show |(1 : ℤ)| = 1 by decide]; ring
    · have habs : |m| ≠ 1 := by rw [ne_eq, abs_eq zero_le_one]; push Not; exact ⟨hm2, hm1⟩
      simp [hm1, hm2, habs]

private lemma integral_torus_prod (f g : ℝ → ℂ) :
    (∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi), f a' * g b') =
      (∫ a' in (0 : ℝ)..(2 * Real.pi), f a') * (∫ b' in (0 : ℝ)..(2 * Real.pi), g b') := by
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Fourier mode decoupling for the spatial linearized operator `asyncLinOpU`: every torus mode
$e^{\iota(ma + nb)}$ is invariant, and modes with $(|m|, |n|) \neq (1, 1)$ lie in the kernel. -/
theorem asyncLinOpU_torusFourierMode (J : ℝ) (m n : ℤ) (U_del V : ℂ) (a b : ℝ) :
    asyncLinOpU J (fun a' b' ↦ U_del * torusFourierMode m n a' b')
      (fun a' b' ↦ V * torusFourierMode m n a' b') a b =
      ((J : ℂ) / 4 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (U_del + ((m * n : ℤ) : ℂ) * V)) * torusFourierMode m n a b := by
  rw [asyncLinOpU_def]
  have hmode : ∀ x y : ℝ, torusFourierMode m n x y =
      Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (Complex.I * ((n : ℝ) * y)) := by
    intro x y; rw [torusFourierMode_def, ← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : ∀ a' b' : ℝ,
      U_del * torusFourierMode m n a' b' *
          ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        V * torusFourierMode m n a' b' *
          ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ) =
        (U_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ)) -
          (V * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ)) := by
    intro a' b'; rw [hmode a' b']; push_cast; ring
  simp_rw [hsplit]
  have hinner : ∀ a' : ℝ,
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        ((U_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ)) -
          (V * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ)))) =
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        (U_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ))) -
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        (V * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ))) := by
    intro a'
    exact intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_torus_prod, integral_torus_prod,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_cos_sub m a, integral_exp_mul_cos_sub n b,
    integral_exp_mul_sin_sub m a, integral_exp_mul_sin_sub n b, hmode a b]
  have hkron : (if |m| = 1 then (1 : ℂ) else 0) * (if |n| = 1 then (1 : ℂ) else 0) =
      if |m| = 1 ∧ |n| = 1 then 1 else 0 := by split_ifs <;> simp_all
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac :
      U_del * ((Real.pi : ℂ) * (if |m| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((m : ℝ) * a))) *
        ((Real.pi : ℂ) * (if |n| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((n : ℝ) * b))) -
      V * ((Real.pi : ℂ) * Complex.I * (m : ℂ) * (if |m| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((m : ℝ) * a))) *
        ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (if |n| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((n : ℝ) * b))) =
      (Real.pi : ℂ) ^ 2 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (U_del + ((m * n : ℤ) : ℂ) * V) *
        (Complex.exp (Complex.I * ((m : ℝ) * a)) * Complex.exp (Complex.I * ((n : ℝ) * b))) := by
    rw [← hkron]; push_cast
    linear_combination -(V * (Real.pi : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) *
      (if |m| = 1 then (1 : ℂ) else 0) * (if |n| = 1 then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * ((m : ℝ) * a)) * Complex.exp (Complex.I * ((n : ℝ) * b))) * hI2
  rw [hfac]; field_simp [hpi]

/-- Fourier mode decoupling for the phase linearized operator `asyncLinOpV`. -/
theorem asyncLinOpV_torusFourierMode (K : ℝ) (m n : ℤ) (V_del U : ℂ) (a b : ℝ) :
    asyncLinOpV K (fun a' b' ↦ V_del * torusFourierMode m n a' b')
      (fun a' b' ↦ U * torusFourierMode m n a' b') a b =
      ((K : ℂ) / 4 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (V_del + ((m * n : ℤ) : ℂ) * U)) * torusFourierMode m n a b :=
  asyncLinOpU_torusFourierMode K m n V_del U a b

/-! ### Characteristic quasipolynomial and active-mode reduction -/

/-- Characteristic quasipolynomial $\Delta(\lambda) = (\lambda - \frac{J}{4}e^{-\lambda\tau})
(\lambda - \frac{K}{4}e^{-\lambda\tau}) - \frac{JK}{16}$ governing the linear stability of the
uniform asynchronous state. -/
@[expose]
noncomputable def asyncCharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  (z - (J : ℂ) / 4 * Complex.exp (-z * τ)) * (z - (K : ℂ) / 4 * Complex.exp (-z * τ)) -
    ((J * K : ℝ) : ℂ) / 16

theorem asyncCharPoly_def (J K τ : ℝ) (z : ℂ) :
    asyncCharPoly J K τ z =
      (z - (J : ℂ) / 4 * Complex.exp (-z * τ)) * (z - (K : ℂ) / 4 * Complex.exp (-z * τ)) -
        ((J * K : ℝ) : ℂ) / 16 :=
  rfl

/-- Expanded form $\Delta(\lambda) = \lambda^2 - \frac{J+K}{4}\lambda e^{-\lambda\tau} +
\frac{JK}{16}e^{-2\lambda\tau} - \frac{JK}{16}$ of the characteristic quasipolynomial. -/
theorem asyncCharPoly_eq_expanded (J K τ : ℝ) (z : ℂ) :
    asyncCharPoly J K τ z =
      z ^ 2 - ((J + K : ℝ) : ℂ) / 4 * z * Complex.exp (-z * τ) +
        ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * z * τ) - ((J * K : ℝ) : ℂ) / 16 := by
  rw [asyncCharPoly_def]
  have hexp : Complex.exp (-2 * z * τ) = Complex.exp (-z * τ) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hexp]; push_cast; ring

/-- Complex derivative $\Delta'(\lambda) = 2\lambda - \frac{J+K}{4}(e^{-\lambda\tau} -
\tau\lambda e^{-\lambda\tau}) - \frac{\tau JK}{8} e^{-2\lambda\tau}$ of `asyncCharPoly`. -/
@[expose]
noncomputable def asyncCharPolyDeriv (J K τ : ℝ) (z : ℂ) : ℂ :=
  2 * z -
    ((J + K : ℝ) : ℂ) / 4 * (Complex.exp (-z * τ) - τ * z * Complex.exp (-z * τ)) -
    ((τ * J * K : ℝ) : ℂ) / 8 * Complex.exp (-2 * z * τ)

theorem asyncCharPolyDeriv_def (J K τ : ℝ) (z : ℂ) :
    asyncCharPolyDeriv J K τ z =
      2 * z -
        ((J + K : ℝ) : ℂ) / 4 * (Complex.exp (-z * τ) - τ * z * Complex.exp (-z * τ)) -
        ((τ * J * K : ℝ) : ℂ) / 8 * Complex.exp (-2 * z * τ) :=
  rfl

/-- Active Fourier mode index product $s = mn$ satisfies $s^2 = 1$ whenever $|m| = 1$ and
$|n| = 1$. -/
theorem activeMode_prod_sq_eq_one {m n : ℤ} (hm : |m| = 1) (hn : |n| = 1) :
    ((m * n : ℤ) : ℝ) ^ 2 = 1 := by
  have hm2 : m ^ 2 = 1 := by rw [← sq_abs, hm]; norm_num
  have hn2 : n ^ 2 = 1 := by rw [← sq_abs, hn]; norm_num
  exact_mod_cast (show (m * n) ^ 2 = 1 by calc (m * n) ^ 2 = m ^ 2 * n ^ 2 := by ring
    _ = 1 := by rw [hm2, hn2]; norm_num)

private lemma exists_nonzero_two_by_two_iff (a b c d : ℂ) :
    (∃ UV : ℂ × ℂ, UV ≠ 0 ∧ a * UV.1 = b * UV.2 ∧ d * UV.2 = c * UV.1) ↔
      a * d - b * c = 0 := by
  constructor
  · rintro ⟨⟨U, V⟩, hUV, h1, h2⟩
    dsimp only at h1 h2
    have hU : (a * d - b * c) * U = 0 := by
      calc (a * d - b * c) * U = d * (a * U) - b * (c * U) := by ring
        _ = 0 := by rw [h1, ← h2]; ring
    have hV : (a * d - b * c) * V = 0 := by
      calc (a * d - b * c) * V = a * (d * V) - c * (b * V) := by ring
        _ = 0 := by rw [h2, ← h1]; ring
    by_cases hU0 : U = 0
    · by_cases hV0 : V = 0
      · exact False.elim (hUV (Prod.ext hU0 hV0))
      · exact (mul_eq_zero.mp hV).resolve_right hV0
    · exact (mul_eq_zero.mp hU).resolve_right hU0
  · intro hdet
    by_cases hba : (b, a) ≠ (0, 0)
    · exact ⟨(b, a), hba, by ring, by linear_combination hdet⟩
    · rw [not_ne_iff, Prod.mk.injEq] at hba
      rcases hba with ⟨rfl, rfl⟩
      by_cases hdc : (d, c) ≠ (0, 0)
      · exact ⟨(d, c), hdc, by ring, by ring⟩
      · rw [not_ne_iff, Prod.mk.injEq] at hdc
        rcases hdc with ⟨rfl, rfl⟩
        exact ⟨(1, 0), by simp, by ring, by ring⟩

/-- Active-mode $2 \times 2$ eigenvalue equivalence: for $s^2 = 1$, the normal-mode system
$\lambda U = \frac{J}{4}e^{-\lambda\tau}U + \frac{Js}{4}V$,
$\lambda V = \frac{K}{4}e^{-\lambda\tau}V + \frac{Ks}{4}U$ admits a nontrivial solution
$(U, V) \neq (0, 0)$ if and only if $\Delta(\lambda) = 0$. -/
theorem exists_nonzero_activeMode_eigenvector_iff (J K τ s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    (∃ UV : ℂ × ℂ, UV ≠ 0 ∧
      z * UV.1 = (J : ℂ) / 4 * Complex.exp (-z * τ) * UV.1 + (J * s : ℂ) / 4 * UV.2 ∧
      z * UV.2 = (K : ℂ) / 4 * Complex.exp (-z * τ) * UV.2 + (K * s : ℂ) / 4 * UV.1) ↔
    asyncCharPoly J K τ z = 0 := by
  have heq : ∀ UV : ℂ × ℂ,
      (z * UV.1 = (J : ℂ) / 4 * Complex.exp (-z * τ) * UV.1 + (J * s : ℂ) / 4 * UV.2 ∧
        z * UV.2 = (K : ℂ) / 4 * Complex.exp (-z * τ) * UV.2 + (K * s : ℂ) / 4 * UV.1) ↔
      ((z - (J : ℂ) / 4 * Complex.exp (-z * τ)) * UV.1 = ((J * s : ℂ) / 4) * UV.2 ∧
        (z - (K : ℂ) / 4 * Complex.exp (-z * τ)) * UV.2 = ((K * s : ℂ) / 4) * UV.1) := fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩
  simp_rw [heq]
  rw [exists_nonzero_two_by_two_iff, asyncCharPoly_def]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hdet :
      (z - (J : ℂ) / 4 * Complex.exp (-z * τ)) * (z - (K : ℂ) / 4 * Complex.exp (-z * τ)) -
          (J * s : ℂ) / 4 * ((K * s : ℂ) / 4) =
        (z - (J : ℂ) / 4 * Complex.exp (-z * τ)) * (z - (K : ℂ) / 4 * Complex.exp (-z * τ)) -
          ((J * K : ℝ) : ℂ) / 16 := by
    push_cast; linear_combination -((J : ℂ) * (K : ℂ) / 16) * hsC
  rw [hdet]

/-! ### Non-delayed limit ($\tau = 0$) -/

/-- At $\tau = 0$, the characteristic quasipolynomial factors as
$\Delta(\lambda) = \lambda(\lambda - \frac{J+K}{4})$. -/
@[simp]
theorem asyncCharPoly_zero_delay (J K : ℝ) (z : ℂ) :
    asyncCharPoly J K 0 z = z * (z - ((J + K : ℝ) : ℂ) / 4) := by
  rw [asyncCharPoly_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast; ring

/-- Non-delayed linear stability criterion (with simple neutral zero mode $\Delta'(0) \neq 0$):
at $\tau = 0$, every nonzero characteristic root has $\mathrm{Re}(\lambda) < 0$ and $\lambda = 0$
is a simple root if and only if $J + K < 0$. -/
theorem async_tau_zero_stable_iff (J K : ℝ) :
    ((∀ z : ℂ, asyncCharPoly J K 0 z = 0 → z ≠ 0 → z.re < 0) ∧
      asyncCharPolyDeriv J K 0 0 ≠ 0) ↔ J + K < 0 := by
  have hderiv : asyncCharPolyDeriv J K 0 0 = -(((J + K) / 4 : ℝ) : ℂ) := by
    rw [asyncCharPolyDeriv_def]; simp
  constructor
  · rintro ⟨hroots, hne⟩
    have hJK : J + K ≠ 0 := fun h0 ↦ hne (by simp [hderiv, h0])
    let z₀ : ℂ := ((J + K : ℝ) : ℂ) / 4
    have hroot : asyncCharPoly J K 0 z₀ = 0 := by rw [asyncCharPoly_zero_delay]; simp [z₀]
    have hz₀ : z₀ ≠ 0 := by
      simp only [ne_eq, z₀, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
      exact_mod_cast hJK
    have hre : z₀.re < 0 := hroots z₀ hroot hz₀
    have hre_eq : z₀.re = (J + K) / 4 := by simp [z₀]
    linarith
  · intro hlt
    have hJK : J + K ≠ 0 := ne_of_lt hlt
    refine ⟨?_, ?_⟩
    · intro z hroot hz
      rw [asyncCharPoly_zero_delay, mul_eq_zero] at hroot
      have hzeq : z = ((J + K : ℝ) : ℂ) / 4 := sub_eq_zero.mp (hroot.resolve_left hz)
      rw [hzeq]; simp only [Complex.div_ofNat, Complex.ofReal_re]; linarith
    · intro h0
      rw [hderiv, neg_eq_zero, Complex.ofReal_eq_zero] at h0
      linarith

/-- Non-delayed linear stability criterion under $J + K \neq 0$: every nonzero characteristic
root at $\tau = 0$ has $\mathrm{Re}(\lambda) < 0$ if and only if $J + K < 0$. -/
theorem async_tau_zero_stable_iff_of_add_ne_zero (J K : ℝ) (hJK : J + K ≠ 0) :
    (∀ z : ℂ, asyncCharPoly J K 0 z = 0 → z ≠ 0 → z.re < 0) ↔ J + K < 0 := by
  refine ⟨fun h ↦ (async_tau_zero_stable_iff J K).mp ⟨h, ?_⟩,
    fun h ↦ ((async_tau_zero_stable_iff J K).mpr h).1⟩
  rw [asyncCharPolyDeriv_def]
  simp only [mul_zero, Complex.ofReal_add, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
    mul_one, sub_zero, zero_sub, zero_mul, zero_div, ne_eq, neg_eq_zero, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false]
  exact_mod_cast hJK

/-! ### Hopf bifurcation analysis for $\tau > 0$ ($\lambda = \iota\omega$) -/

/-- Separation of $\Delta(\iota\omega) = 0$ into real and imaginary parts for
$\omega \in \mathbb{R}$. -/
theorem asyncCharPoly_I_mul_eq_zero_iff (J K τ ω : ℝ) :
    asyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      ω ^ 2 + (J + K) / 4 * ω * Real.sin (ω * τ) +
          J * K / 8 * Real.sin (ω * τ) ^ 2 = 0 ∧
        Real.cos (ω * τ) * ((J + K) / 4 * ω + J * K / 8 * Real.sin (ω * τ)) = 0 := by
  have hexp_eq :
      asyncCharPoly J K τ (Complex.I * (ω : ℂ)) =
        -((ω ^ 2 : ℝ) : ℂ) -
          (((J + K) / 4 : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) *
            ((Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I) +
          (((J * K) / 16 : ℝ) : ℂ) *
            ((Real.cos (2 * (ω * τ)) : ℂ) - (Real.sin (2 * (ω * τ)) : ℂ) * Complex.I) -
          (((J * K) / 16 : ℝ) : ℂ) := by
    rw [asyncCharPoly_eq_expanded]
    have he1 : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
      have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -(((ω * τ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, exp_neg_mul_I_real, Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (-2 * (Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (Real.cos (2 * (ω * τ)) : ℂ) - (Real.sin (2 * (ω * τ)) : ℂ) * Complex.I := by
      have harg : -2 * (Complex.I * (ω : ℂ)) * (τ : ℂ) =
          -(((2 * (ω * τ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, exp_neg_mul_I_real, Complex.ofReal_cos, Complex.ofReal_sin]
    have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
      calc (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
        _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hjk1 : ((J + K : ℝ) : ℂ) / 4 = (((J + K) / 4 : ℝ) : ℂ) := by push_cast; ring
    have hjk2 : ((J * K : ℝ) : ℂ) / 16 = (((J * K) / 16 : ℝ) : ℂ) := by push_cast; ring
    rw [hI2, he1, he2, hjk1, hjk2]
  have hcos2 : Real.cos (2 * (ω * τ)) = 1 - 2 * Real.sin (ω * τ) ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination 2 * Real.cos_sq_add_sin_sq (ω * τ)
  have hre : (asyncCharPoly J K τ (Complex.I * (ω : ℂ))).re =
      -(ω ^ 2 + (J + K) / 4 * ω * Real.sin (ω * τ) +
        J * K / 8 * Real.sin (ω * τ) ^ 2) := by
    rw [hexp_eq]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, zero_sub, zero_add]
    rw [hcos2]; ring
  have him : (asyncCharPoly J K τ (Complex.I * (ω : ℂ))).im =
      -(Real.cos (ω * τ) * ((J + K) / 4 * ω + J * K / 8 * Real.sin (ω * τ))) := by
    rw [hexp_eq]
    simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.add_im,
      Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, zero_sub, zero_add,
      neg_zero]
    rw [Real.sin_two_mul]; ring
  rw [Complex.ext_iff, hre, him]
  simp only [Complex.zero_re, Complex.zero_im, neg_eq_zero]

/-- Any Hopf crossing $\lambda = \iota\omega$ with $\omega > 0$ forces $\cos(\omega\tau) = 0$. -/
theorem cos_mul_delay_eq_zero_of_async_hopf {J K τ ω : ℝ} (hω : 0 < ω)
    (h : asyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    Real.cos (ω * τ) = 0 := by
  obtain ⟨hRe, hIm⟩ := (asyncCharPoly_I_mul_eq_zero_iff J K τ ω).mp h
  rcases mul_eq_zero.mp hIm with hcos | hfac
  · exact hcos
  · have hω2 : ω ^ 2 = 0 := by linear_combination hRe - Real.sin (ω * τ) * hfac
    exact False.elim (ne_of_gt (sq_pos_of_pos hω) hω2)

/-- Any Hopf crossing $\lambda = \iota\omega$ with $\omega > 0$ satisfies
$\sin(\omega\tau) = 1$ (even branches) or $\sin(\omega\tau) = -1$ (odd branches). -/
theorem sin_mul_delay_eq_one_or_neg_one_of_async_hopf {J K τ ω : ℝ} (hω : 0 < ω)
    (h : asyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0) :
    Real.sin (ω * τ) = 1 ∨ Real.sin (ω * τ) = -1 :=
  Real.cos_eq_zero_iff_sin_eq.mp (cos_mul_delay_eq_zero_of_async_hopf hω h)

/-- Discriminant $(J + K)^2 - 8JK$ of the Hopf frequency quadratic. -/
@[expose]
noncomputable def asyncHopfDisc (J K : ℝ) : ℝ :=
  (J + K) ^ 2 - 8 * J * K

theorem asyncHopfDisc_def (J K : ℝ) :
    asyncHopfDisc J K = (J + K) ^ 2 - 8 * J * K :=
  rfl

/-- Upper even-branch Hopf frequency $\omega_+ = \frac{-(J+K) + \sqrt{(J+K)^2 - 8JK}}{8}$. -/
@[expose]
noncomputable def asyncHopfFreqPlus (J K : ℝ) : ℝ :=
  (-(J + K) + Real.sqrt (asyncHopfDisc J K)) / 8

theorem asyncHopfFreqPlus_def (J K : ℝ) :
    asyncHopfFreqPlus J K = (-(J + K) + Real.sqrt (asyncHopfDisc J K)) / 8 :=
  rfl

/-- Lower even-branch Hopf frequency $\omega_- = \frac{-(J+K) - \sqrt{(J+K)^2 - 8JK}}{8}$. -/
@[expose]
noncomputable def asyncHopfFreqMinus (J K : ℝ) : ℝ :=
  (-(J + K) - Real.sqrt (asyncHopfDisc J K)) / 8

theorem asyncHopfFreqMinus_def (J K : ℝ) :
    asyncHopfFreqMinus J K = (-(J + K) - Real.sqrt (asyncHopfDisc J K)) / 8 :=
  rfl

/-- Principal ($k = 0$) critical delay $\tau_c^+ = \frac{\pi}{2\omega_+}$. -/
@[expose]
noncomputable def asyncCritDelayPlus (J K : ℝ) : ℝ :=
  Real.pi / (2 * asyncHopfFreqPlus J K)

theorem asyncCritDelayPlus_def (J K : ℝ) :
    asyncCritDelayPlus J K = Real.pi / (2 * asyncHopfFreqPlus J K) :=
  rfl

/-- Principal ($k = 0$) critical delay $\tau_c^- = \frac{\pi}{2\omega_-}$. -/
@[expose]
noncomputable def asyncCritDelayMinus (J K : ℝ) : ℝ :=
  Real.pi / (2 * asyncHopfFreqMinus J K)

theorem asyncCritDelayMinus_def (J K : ℝ) :
    asyncCritDelayMinus J K = Real.pi / (2 * asyncHopfFreqMinus J K) :=
  rfl

/-- Upper odd-branch Hopf frequency $\omega_{\mathrm{odd},+} =
\frac{(J+K) + \sqrt{(J+K)^2 - 8JK}}{8}$. -/
@[expose]
noncomputable def asyncOddHopfFreqPlus (J K : ℝ) : ℝ :=
  ((J + K) + Real.sqrt (asyncHopfDisc J K)) / 8

theorem asyncOddHopfFreqPlus_def (J K : ℝ) :
    asyncOddHopfFreqPlus J K = ((J + K) + Real.sqrt (asyncHopfDisc J K)) / 8 :=
  rfl

/-- Lower odd-branch Hopf frequency $\omega_{\mathrm{odd},-} =
\frac{(J+K) - \sqrt{(J+K)^2 - 8JK}}{8}$. -/
@[expose]
noncomputable def asyncOddHopfFreqMinus (J K : ℝ) : ℝ :=
  ((J + K) - Real.sqrt (asyncHopfDisc J K)) / 8

theorem asyncOddHopfFreqMinus_def (J K : ℝ) :
    asyncOddHopfFreqMinus J K = ((J + K) - Real.sqrt (asyncHopfDisc J K)) / 8 :=
  rfl

/-- First odd-branch ($k = 1$, $\omega\tau = \frac{3\pi}{2}$) critical delay
$\tau_{\mathrm{odd},1}^+ = \frac{3\pi}{2\omega_{\mathrm{odd},+}}$. -/
@[expose]
noncomputable def asyncOddCritDelayOne (J K : ℝ) : ℝ :=
  3 * Real.pi / (2 * asyncOddHopfFreqPlus J K)

theorem asyncOddCritDelayOne_def (J K : ℝ) :
    asyncOddCritDelayOne J K = 3 * Real.pi / (2 * asyncOddHopfFreqPlus J K) :=
  rfl

private lemma sq_sqrt_asyncHopfDisc {J K : ℝ} (hD : 0 ≤ asyncHopfDisc J K) :
    Real.sqrt (asyncHopfDisc J K) ^ 2 = (J + K) ^ 2 - 8 * J * K := by
  rw [Real.sq_sqrt hD, asyncHopfDisc_def]

/-- Characterization of real roots of the even-branch Hopf frequency quadratic
$\omega^2 + \frac{J+K}{4}\omega + \frac{JK}{8} = 0$. -/
theorem even_hopf_freq_eq_zero_iff (J K ω : ℝ) :
    ω ^ 2 + (J + K) / 4 * ω + J * K / 8 = 0 ↔
      0 ≤ asyncHopfDisc J K ∧ (ω = asyncHopfFreqPlus J K ∨ ω = asyncHopfFreqMinus J K) := by
  constructor
  · intro h
    have hsq : (ω + (J + K) / 8) ^ 2 = asyncHopfDisc J K / 64 := by
      rw [asyncHopfDisc_def]; linarith
    have hD : 0 ≤ asyncHopfDisc J K := by have hpos := sq_nonneg (ω + (J + K) / 8); linarith
    have hsq' : (ω + (J + K) / 8) ^ 2 = (Real.sqrt (asyncHopfDisc J K) / 8) ^ 2 := by
      rw [hsq, div_pow, Real.sq_sqrt hD]; norm_num
    refine ⟨hD, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
    · exact Or.inl (by rw [asyncHopfFreqPlus_def]; linarith)
    · exact Or.inr (by rw [asyncHopfFreqMinus_def]; linarith)
  · rintro ⟨hD, hω | hω⟩
    · rw [hω, asyncHopfFreqPlus_def]; linear_combination sq_sqrt_asyncHopfDisc hD / 64
    · rw [hω, asyncHopfFreqMinus_def]; linear_combination sq_sqrt_asyncHopfDisc hD / 64

/-- Characterization of real roots of the odd-branch Hopf frequency quadratic
$\omega^2 - \frac{J+K}{4}\omega + \frac{JK}{8} = 0$. -/
theorem odd_hopf_freq_eq_zero_iff (J K ω : ℝ) :
    ω ^ 2 - (J + K) / 4 * ω + J * K / 8 = 0 ↔
      0 ≤ asyncHopfDisc J K ∧
        (ω = asyncOddHopfFreqPlus J K ∨ ω = asyncOddHopfFreqMinus J K) := by
  constructor
  · intro h
    have hsq : (ω - (J + K) / 8) ^ 2 = asyncHopfDisc J K / 64 := by
      rw [asyncHopfDisc_def]; linarith
    have hD : 0 ≤ asyncHopfDisc J K := by have hpos := sq_nonneg (ω - (J + K) / 8); linarith
    have hsq' : (ω - (J + K) / 8) ^ 2 = (Real.sqrt (asyncHopfDisc J K) / 8) ^ 2 := by
      rw [hsq, div_pow, Real.sq_sqrt hD]; norm_num
    refine ⟨hD, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
    · exact Or.inl (by rw [asyncOddHopfFreqPlus_def]; linarith)
    · exact Or.inr (by rw [asyncOddHopfFreqMinus_def]; linarith)
  · rintro ⟨hD, hω | hω⟩
    · rw [hω, asyncOddHopfFreqPlus_def]; linear_combination sq_sqrt_asyncHopfDisc hD / 64
    · rw [hω, asyncOddHopfFreqMinus_def]; linear_combination sq_sqrt_asyncHopfDisc hD / 64

private lemma sin_eq_one_iff_nat_of_pos {θ : ℝ} (hθ : 0 < θ) :
    Real.sin θ = 1 ↔ ∃ k : ℕ, θ = Real.pi / 2 + 2 * (k : ℝ) * Real.pi := by
  rw [Real.sin_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm_nonneg : 0 ≤ m := by
      by_contra hlt; push Not at hlt
      have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    refine ⟨m.toNat, ?_⟩
    have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
    rw [hm_cast]; linarith
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by push_cast; linarith⟩

private lemma sin_eq_neg_one_iff_nat_of_pos {θ : ℝ} (hθ : 0 < θ) :
    Real.sin θ = -1 ↔ ∃ k : ℕ, θ = 3 * Real.pi / 2 + 2 * (k : ℝ) * Real.pi := by
  rw [Real.sin_eq_neg_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      by_contra hlt; push Not at hlt
      have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp hlt
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    refine ⟨(m - 1).toNat, ?_⟩
    have hm_cast : ((m - 1).toNat : ℝ) = (m : ℝ) - 1 := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hm_pos)
    rw [hm_cast]; linarith
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ) + 1, by push_cast; linarith⟩

/-- Complete characterization of even-$k$ Hopf crossings ($\sin(\omega\tau) = 1$,
$\omega\tau = \frac{\pi}{2} + 2k\pi$ with $k \in \mathbb{N}$) for $\omega > 0$ and $\tau > 0$. -/
theorem async_hopf_even_branch_iff {J K τ ω : ℝ} (hω : 0 < ω) (hτ : 0 < τ) :
    (asyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ∧ Real.sin (ω * τ) = 1) ↔
      (0 ≤ asyncHopfDisc J K ∧
        (ω = asyncHopfFreqPlus J K ∨ ω = asyncHopfFreqMinus J K) ∧
        ∃ k : ℕ, ω * τ = Real.pi / 2 + 2 * (k : ℝ) * Real.pi) := by
  constructor
  · rintro ⟨hzero, hsin⟩
    obtain ⟨hRe, _⟩ := (asyncCharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
    rw [hsin] at hRe
    obtain ⟨hD, hω_eq⟩ := (even_hopf_freq_eq_zero_iff J K ω).mp (by linarith)
    exact ⟨hD, hω_eq, (sin_eq_one_iff_nat_of_pos (mul_pos hω hτ)).mp hsin⟩
  · rintro ⟨hD, hω_eq, k, hk⟩
    have hsin : Real.sin (ω * τ) = 1 :=
      (sin_eq_one_iff_nat_of_pos (mul_pos hω hτ)).mpr ⟨k, hk⟩
    have hcos : Real.cos (ω * τ) = 0 := Real.cos_eq_zero_iff_sin_eq.mpr (Or.inl hsin)
    have hfreq := (even_hopf_freq_eq_zero_iff J K ω).mpr ⟨hD, hω_eq⟩
    exact ⟨(asyncCharPoly_I_mul_eq_zero_iff J K τ ω).mpr
      ⟨by rw [hsin]; linarith, by rw [hcos]; ring⟩, hsin⟩

/-- Complete characterization of odd-$k$ Hopf crossings ($\sin(\omega\tau) = -1$,
$\omega\tau = \frac{3\pi}{2} + 2k\pi$ with $k \in \mathbb{N}$) for $\omega > 0$ and $\tau > 0$. -/
theorem async_hopf_odd_branch_iff {J K τ ω : ℝ} (hω : 0 < ω) (hτ : 0 < τ) :
    (asyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ∧ Real.sin (ω * τ) = -1) ↔
      (0 ≤ asyncHopfDisc J K ∧
        (ω = asyncOddHopfFreqPlus J K ∨ ω = asyncOddHopfFreqMinus J K) ∧
        ∃ k : ℕ, ω * τ = 3 * Real.pi / 2 + 2 * (k : ℝ) * Real.pi) := by
  constructor
  · rintro ⟨hzero, hsin⟩
    obtain ⟨hRe, _⟩ := (asyncCharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
    rw [hsin] at hRe
    obtain ⟨hD, hω_eq⟩ := (odd_hopf_freq_eq_zero_iff J K ω).mp (by linarith)
    exact ⟨hD, hω_eq, (sin_eq_neg_one_iff_nat_of_pos (mul_pos hω hτ)).mp hsin⟩
  · rintro ⟨hD, hω_eq, k, hk⟩
    have hsin : Real.sin (ω * τ) = -1 :=
      (sin_eq_neg_one_iff_nat_of_pos (mul_pos hω hτ)).mpr ⟨k, hk⟩
    have hcos : Real.cos (ω * τ) = 0 := Real.cos_eq_zero_iff_sin_eq.mpr (Or.inr hsin)
    have hfreq := (odd_hopf_freq_eq_zero_iff J K ω).mpr ⟨hD, hω_eq⟩
    exact ⟨(asyncCharPoly_I_mul_eq_zero_iff J K τ ω).mpr
      ⟨by rw [hsin]; linarith, by rw [hcos]; ring⟩, hsin⟩

/-- Full characterization of purely imaginary characteristic roots $\lambda = \iota\omega$ with
$\omega > 0$ and $\tau > 0$, combining all even and odd delay-phase branches. -/
theorem async_hopf_iff {J K τ ω : ℝ} (hω : 0 < ω) (hτ : 0 < τ) :
    asyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      (0 ≤ asyncHopfDisc J K ∧
        (((ω = asyncHopfFreqPlus J K ∨ ω = asyncHopfFreqMinus J K) ∧
            ∃ k : ℕ, ω * τ = Real.pi / 2 + 2 * (k : ℝ) * Real.pi) ∨
          ((ω = asyncOddHopfFreqPlus J K ∨ ω = asyncOddHopfFreqMinus J K) ∧
            ∃ k : ℕ, ω * τ = 3 * Real.pi / 2 + 2 * (k : ℝ) * Real.pi))) := by
  constructor
  · intro hzero
    rcases sin_mul_delay_eq_one_or_neg_one_of_async_hopf hω hzero with hsin | hsin
    · obtain ⟨hD, hω_eq, hk⟩ := (async_hopf_even_branch_iff hω hτ).mp ⟨hzero, hsin⟩
      exact ⟨hD, Or.inl ⟨hω_eq, hk⟩⟩
    · obtain ⟨hD, hω_eq, hk⟩ := (async_hopf_odd_branch_iff hω hτ).mp ⟨hzero, hsin⟩
      exact ⟨hD, Or.inr ⟨hω_eq, hk⟩⟩
  · rintro ⟨hD, ⟨hω_eq, hk⟩ | ⟨hω_eq, hk⟩⟩
    · exact ((async_hopf_even_branch_iff hω hτ).mpr ⟨hD, hω_eq, hk⟩).1
    · exact ((async_hopf_odd_branch_iff hω hτ).mpr ⟨hD, hω_eq, hk⟩).1

private lemma asyncHopfFreq_prod {J K : ℝ} (hD : 0 ≤ asyncHopfDisc J K) :
    asyncHopfFreqPlus J K * asyncHopfFreqMinus J K = J * K / 8 := by
  rw [asyncHopfFreqPlus_def, asyncHopfFreqMinus_def]
  linear_combination -sq_sqrt_asyncHopfDisc hD / 64

private lemma asyncCritDelay_rationalize {J K ω₁ ω₂ : ℝ} (hJK : J * K ≠ 0)
    (hprod : ω₁ * ω₂ = J * K / 8) :
    Real.pi / (2 * ω₁) = (Real.pi / (2 * J * K)) * (8 * ω₂) := by
  have h1 : ω₁ ≠ 0 := fun h0 ↦ hJK (by rw [h0, zero_mul] at hprod; linarith)
  have h2 : ω₂ ≠ 0 := fun h0 ↦ hJK (by rw [h0, mul_zero] at hprod; linarith)
  calc Real.pi / (2 * ω₁) = (Real.pi * ω₂) / (2 * (ω₁ * ω₂)) := by field_simp [h1, h2]
    _ = (Real.pi * ω₂) / (2 * (J * K / 8)) := by rw [hprod]
    _ = (Real.pi / (2 * J * K)) * (8 * ω₂) := by field_simp [hJK]

/-- Rationalized critical delay identity $\tau_c^+ =
\frac{\pi}{2JK}[-(J+K) - \sqrt{(J+K)^2 - 8JK}]$ for $JK \neq 0$ and $(J+K)^2 - 8JK \ge 0$. -/
theorem asyncCritDelayPlus_eq {J K : ℝ} (hD : 0 ≤ asyncHopfDisc J K) (hJK : J * K ≠ 0) :
    asyncCritDelayPlus J K =
      (Real.pi / (2 * J * K)) * (-(J + K) - Real.sqrt (asyncHopfDisc J K)) := by
  rw [asyncCritDelayPlus_def, asyncCritDelay_rationalize hJK (asyncHopfFreq_prod hD),
    asyncHopfFreqMinus_def]
  ring

/-- Rationalized critical delay identity $\tau_c^- =
\frac{\pi}{2JK}[-(J+K) + \sqrt{(J+K)^2 - 8JK}]$ for $JK \neq 0$ and $(J+K)^2 - 8JK \ge 0$. -/
theorem asyncCritDelayMinus_eq {J K : ℝ} (hD : 0 ≤ asyncHopfDisc J K) (hJK : J * K ≠ 0) :
    asyncCritDelayMinus J K =
      (Real.pi / (2 * J * K)) * (-(J + K) + Real.sqrt (asyncHopfDisc J K)) := by
  have hprod : asyncHopfFreqMinus J K * asyncHopfFreqPlus J K = J * K / 8 := by
    rw [mul_comm]; exact asyncHopfFreq_prod hD
  rw [asyncCritDelayMinus_def, asyncCritDelay_rationalize hJK hprod, asyncHopfFreqPlus_def]
  ring

/-- Rationalized first odd-branch critical delay identity $\tau_{\mathrm{odd},1}^+ =
\frac{3\pi}{2JK}[(J+K) - \sqrt{(J+K)^2 - 8JK}]$ for $JK \neq 0$ and $(J+K)^2 - 8JK \ge 0$. -/
theorem asyncOddCritDelayOne_eq {J K : ℝ} (hD : 0 ≤ asyncHopfDisc J K) (hJK : J * K ≠ 0) :
    asyncOddCritDelayOne J K =
      (3 * Real.pi / (2 * J * K)) * ((J + K) - Real.sqrt (asyncHopfDisc J K)) := by
  have hprod : asyncOddHopfFreqPlus J K * asyncOddHopfFreqMinus J K = J * K / 8 := by
    rw [asyncOddHopfFreqPlus_def, asyncOddHopfFreqMinus_def]
    linear_combination -sq_sqrt_asyncHopfDisc hD / 64
  rw [asyncOddCritDelayOne_def,
    show 3 * Real.pi / (2 * asyncOddHopfFreqPlus J K) =
      3 * (Real.pi / (2 * asyncOddHopfFreqPlus J K)) by ring,
    asyncCritDelay_rationalize hJK hprod, asyncOddHopfFreqMinus_def]
  ring

/-! ### Zero-eigenvalue multiplicity curve and real-root instability -/

/-- $\lambda = 0$ is always a root of the characteristic quasipolynomial $\Delta(\lambda)$. -/
@[simp]
theorem asyncCharPoly_zero (J K τ : ℝ) : asyncCharPoly J K τ 0 = 0 := by
  rw [asyncCharPoly_def]
  simp only [zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_sub]
  push_cast; ring

/-- Complex differentiability $\frac{d}{d\lambda}\Delta(\lambda) = \Delta'(\lambda)$ on
$\mathbb{C}$. -/
theorem hasDerivAt_asyncCharPoly (J K τ : ℝ) (z : ℂ) :
    HasDerivAt (asyncCharPoly J K τ) (asyncCharPolyDeriv J K τ z) z := by
  have hfun : asyncCharPoly J K τ = fun w : ℂ ↦
      w ^ 2 - ((J + K : ℝ) : ℂ) / 4 * (w * Complex.exp (-w * τ)) +
        ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * w * τ) - ((J * K : ℝ) : ℂ) / 16 := by
    funext w; rw [asyncCharPoly_eq_expanded]; ring
  rw [hfun]
  have hd_sq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
    (hasDerivAt_pow 2 z).congr_deriv (by ring)
  have hd_arg1 : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z :=
    ((hasDerivAt_neg z).mul_const (τ : ℂ)).congr_deriv (by ring)
  have hd_exp1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)))
      (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ))) z :=
    (Complex.hasDerivAt_exp (-z * (τ : ℂ))).comp z hd_arg1
  have hd_zexp : HasDerivAt (fun w : ℂ ↦ w * Complex.exp (-w * (τ : ℂ)))
      (1 * Complex.exp (-z * (τ : ℂ)) + z * (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)))) z :=
    (hasDerivAt_id z).mul hd_exp1
  have hd_arg2 : HasDerivAt (fun w : ℂ ↦ -2 * w * (τ : ℂ)) (-2 * (τ : ℂ)) z :=
    (((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (τ : ℂ)).congr_deriv (by ring)
  have hd_exp2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w * (τ : ℂ)))
      (Complex.exp (-2 * z * (τ : ℂ)) * (-2 * (τ : ℂ))) z :=
    (Complex.hasDerivAt_exp (-2 * z * (τ : ℂ))).comp z hd_arg2
  exact (((hd_sq.sub (hd_zexp.const_mul (((J + K : ℝ) : ℂ) / 4))).add
    (hd_exp2.const_mul (((J * K : ℝ) : ℂ) / 16))).sub_const (((J * K : ℝ) : ℂ) / 16)).congr_deriv
      (by rw [asyncCharPolyDeriv_def]; push_cast; ring)

/-- Derivative at the origin: $\Delta'(0) = -\frac{J+K}{4} - \frac{\tau JK}{8}$. -/
@[simp]
theorem asyncCharPolyDeriv_zero (J K τ : ℝ) :
    asyncCharPolyDeriv J K τ 0 = -((J + K : ℝ) : ℂ) / 4 - ((τ * J * K : ℝ) : ℂ) / 8 := by
  rw [asyncCharPolyDeriv_def]
  simp only [mul_zero, neg_zero, Complex.exp_zero, sub_zero, mul_one, zero_mul]
  ring

/-- Zero-eigenvalue multiplicity curve: $\Delta'(0) = 0 \iff 2J + 2K + \tau JK = 0$. -/
theorem asyncCharPolyDeriv_zero_eq_zero_iff (J K τ : ℝ) :
    asyncCharPolyDeriv J K τ 0 = 0 ↔ 2 * J + 2 * K + τ * J * K = 0 := by
  rw [asyncCharPolyDeriv_zero]
  have heq : -((J + K : ℝ) : ℂ) / 4 - ((τ * J * K : ℝ) : ℂ) / 8 =
      -((2 * J + 2 * K + τ * J * K : ℝ) : ℂ) / 8 := by push_cast; ring
  rw [heq, neg_div, neg_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h | h8)
    · exact Complex.ofReal_eq_zero.mp h
    · norm_num at h8
  · intro h
    exact Or.inl (Complex.ofReal_eq_zero.mpr h)

/-- Real-root instability beyond the zero-eigenvalue curve: for $\tau \ge 0$, if
$2J + 2K + \tau JK > 0$, then $\Delta(r) = 0$ admits a strictly positive real root $r > 0$. -/
theorem exists_pos_root_asyncCharPoly_of_pos {J K τ : ℝ} (hτ : 0 ≤ τ)
    (h : 0 < 2 * J + 2 * K + τ * J * K) :
    ∃ r : ℝ, 0 < r ∧ asyncCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦
    (r - J / 4 * Real.exp (-r * τ)) * (r - K / 4 * Real.exp (-r * τ)) - J * K / 16
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = asyncCharPoly J K τ (r : ℂ) := by
    intro r; rw [asyncCharPoly_def]; simp only [f]; push_cast; ring
  have hf_zero : f 0 = 0 := by simp [f]; ring
  have hℝ_raw := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_asyncCharPoly J K τ 0).comp_ofReal
  have hderiv_val : (asyncCharPolyDeriv J K τ 0).re = -(2 * J + 2 * K + τ * J * K) / 8 := by
    rw [asyncCharPolyDeriv_zero]
    simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    ring
  have hf_deriv : HasDerivAt f (-(2 * J + 2 * K + τ * J * K) / 8) 0 := by
    convert hℝ_raw using 1
    · funext r; simp only [Function.comp_apply, Complex.reCLM_apply]
      rw [← hf_eq r, Complex.ofReal_re]
    · exact hderiv_val.symm
  have hd_neg : -(2 * J + 2 * K + τ * J * K) / 8 < 0 := by linarith
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r⁻¹ * (f (0 + r) - f 0) < 0 :=
    hf_deriv.tendsto_slope_zero_right (Iio_mem_nhds hd_neg)
  obtain ⟨r₁, hr₁_pos, hr₁_slope⟩ :=
    (@Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl)
      (Filter.Eventually.and self_mem_nhdsWithin hev))
  have hr₁_neg : f r₁ < 0 := by
    rw [zero_add, hf_zero, sub_zero] at hr₁_slope
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hr₁_pos.le) hge) hr₁_slope
  let r₂ : ℝ := max (r₁ + 1) (|J| / 4 + |K| / 4 + |J * K| / 16 + 2)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_le : Real.exp (-r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hJ_bound : J / 4 * Real.exp (-r₂ * τ) ≤ |J| / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self J) (Real.exp_nonneg (-r₂ * τ))
    have h2 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg J)
    linarith
  have hK_bound : K / 4 * Real.exp (-r₂ * τ) ≤ |K| / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg (-r₂ * τ))
    have h2 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg K)
    linarith
  have hr₂_ge : |J| / 4 + |K| / 4 + |J * K| / 16 + 2 ≤ r₂ := le_max_right _ _
  have hf₁ : 1 + |J * K| / 16 ≤ r₂ - J / 4 * Real.exp (-r₂ * τ) := by
    have h1 := abs_nonneg J; have h2 := abs_nonneg K; linarith
  have hf₂ : 1 ≤ r₂ - K / 4 * Real.exp (-r₂ * τ) := by
    have h1 := abs_nonneg J; have h2 := abs_nonneg (J * K); linarith
  have hprod_ge : 1 + |J * K| / 16 ≤
      (r₂ - J / 4 * Real.exp (-r₂ * τ)) * (r₂ - K / 4 * Real.exp (-r₂ * τ)) := by
    calc 1 + |J * K| / 16 = (1 + |J * K| / 16) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hf₁ hf₂ zero_le_one (by have := abs_nonneg (J * K); linarith)
  have hr₂_pos_val : 0 < f r₂ := by
    have hJK_le := le_abs_self (J * K); simp only [f]; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc r₁ r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

/-- In the first quadrant ($J > 0$, $K > 0$) with $\tau \ge 0$, the uniform asynchronous state
always admits a strictly positive real unstable eigenvalue $r > 0$. -/
theorem exists_pos_root_asyncCharPoly_of_pos_couplings {J K τ : ℝ}
    (hJ : 0 < J) (hK : 0 < K) (hτ : 0 ≤ τ) :
    ∃ r : ℝ, 0 < r ∧ asyncCharPoly J K τ (r : ℂ) = 0 :=
  exists_pos_root_asyncCharPoly_of_pos hτ (by positivity)

end Papers.arxiv_2605_11713
