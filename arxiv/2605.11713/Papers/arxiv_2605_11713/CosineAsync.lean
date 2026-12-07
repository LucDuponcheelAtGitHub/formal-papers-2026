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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asynchronous State Linear Stability under Cosine-Channel Asymmetric Delay

Formalization of Appendix A, Section A.1 (*"Async state"*, Eqs. (A3)–(A13)) of
Tchinda Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time delay
and its structure in 1D swarmalators"* (`arXiv:2605.11713v1`), under standard Lean axioms:

- Continuum linearized operators `cosineAsyncLinOpU`, `cosineAsyncLinOpV` and Fourier mode
  selection (`|m| = |n| = 1`, `cosineAsyncLinOpU_torusFourierMode`,
  `cosineAsyncLinOpV_torusFourierMode`).
- $2 \times 2$ eigenvector-determinant bridge (`exists_nonzero_cosineAsync_eigenvector_iff`,
  `cosineAsync_activeMode_eigenvector_iff`) to `cosineAsyncCharPoly`.
- Non-delayed criterion (`cosineAsync_tau_zero_stable_iff`), absence of purely imaginary Hopf
  roots (`cosineAsync_no_hopf`), zero-eigenvalue multiplicity curve $2J + 2K - \tau JK = 0$
  (`cosineAsyncCharPolyDeriv_zero_eq_zero_iff`), and real-root instability beyond the boundary
  and in the first quadrant $J > 0, K > 0$.

## Source correspondence

- Appendix A, Section A.1: all declarations in this module.

## Formalization Notes

- In Section A.1 ($\tau = 0$), $\Delta(\lambda) = \lambda(\lambda - (J+K)/4)$ has a
  double root at $\lambda = 0$ when $J + K = 0$ ($\Delta'(0) = 0$), so characterizing nonzero
  eigenvalues requires $J + K \neq 0$ (`cosineAsync_tau_zero_stable_iff`).
-/

public section

namespace Papers.arxiv_2605_11713

/-! ### Asynchronous State under Cosine Delay (Section A.1) -/

section CosineAsync

/-- Linearized integro-differential operator acting on spatial perturbations $u$ around the
uniform asynchronous state under cosine-channel delay $\tau$ (Eq. (A3)). -/
@[expose]
noncomputable def cosineAsyncLinOpU (J : ℝ) (u_cur v_del : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((J : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
      (u_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        v_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ))

/-- Definitional unfolding of `cosineAsyncLinOpU`. -/
theorem cosineAsyncLinOpU_def (J : ℝ) (u_cur v_del : ℝ → ℝ → ℂ) (a b : ℝ) :
    cosineAsyncLinOpU J u_cur v_del a b =
      ((J : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
        ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
          (u_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
            v_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ)) := rfl

/-- Linearized integro-differential operator acting on phase perturbations $v$ around the
uniform asynchronous state under cosine-channel delay $\tau$ (Eq. (A4)). -/
@[expose]
noncomputable def cosineAsyncLinOpV (K : ℝ) (v_cur u_del : ℝ → ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((K : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
    ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
      (v_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        u_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ))

/-- Definitional unfolding of `cosineAsyncLinOpV`. -/
theorem cosineAsyncLinOpV_def (K : ℝ) (v_cur u_del : ℝ → ℝ → ℂ) (a b : ℝ) :
    cosineAsyncLinOpV K v_cur u_del a b =
      ((K : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) *
        ∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi),
          (v_cur a' b' * ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
            u_del a' b' * ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ)) := rfl

private lemma integral_exp_int_mul_I' (k : ℤ) :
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

private lemma integral_exp_pm_one_comb' (m : ℤ) (c₁ c₂ : ℂ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (c₁ * Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) +
        c₂ * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x))) =
      if m = -1 then c₁ * (2 * Real.pi : ℂ) else if m = 1 then c₂ * (2 * Real.pi : ℂ) else 0 := by
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I' (m + 1), integral_exp_int_mul_I' (m - 1)]
  by_cases hm1 : m = -1
  · subst hm1; simp
  · by_cases hm2 : m = 1
    · subst hm2; simp
    · simp [hm1, hm2, show m + 1 ≠ 0 by omega, show m - 1 ≠ 0 by omega]

private lemma exp_neg_mul_I' (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
  have harg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring

private lemma ofReal_cos_eq_exp' (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
  rw [Complex.ofReal_cos, Complex.exp_mul_I, exp_neg_mul_I']; ring

private lemma ofReal_sin_eq_exp' (θ : ℝ) :
    ((Real.sin θ : ℝ) : ℂ) =
      (-Complex.I / 2) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [Complex.ofReal_sin, Complex.exp_mul_I, exp_neg_mul_I']; ring_nf; rw [Complex.I_sq]; ring

private lemma exp_mode_mul_exp_sub' (m : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (((x - a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-Complex.I * a) * Complex.exp (((m + 1 : ℤ) : ℂ) * Complex.I * x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_mode_mul_exp_neg_sub' (m : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (-(((x - a : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * a) * Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_exp_mul_cos_sub' (m : ℤ) (a : ℝ) :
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
    rw [ofReal_cos_eq_exp', ← mul_div_assoc, mul_add, add_div,
      exp_mode_mul_exp_sub' m a x, exp_mode_mul_exp_neg_sub' m a x]; ring
  simp_rw [hrew]
  rw [integral_exp_pm_one_comb']
  by_cases hm1 : m = -1
  · subst hm1
    have hexp : Complex.exp (Complex.I * (((-1 : ℤ) : ℝ) * (a : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
    rw [hexp]; simp [show |(-1 : ℤ)| = 1 by decide]; ring
  · by_cases hm2 : m = 1
    · subst hm2
      have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (a : ℂ))) =
          Complex.exp (Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; simp [show |(1 : ℤ)| = 1 by decide]; ring
    · have habs : |m| ≠ 1 := by rw [ne_eq, abs_eq zero_le_one]; push Not; exact ⟨hm2, hm1⟩
      simp [hm1, hm2, habs]

private lemma integral_exp_mul_sin_sub' (m : ℤ) (a : ℝ) :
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
    rw [ofReal_sin_eq_exp', mul_left_comm, mul_sub, exp_mode_mul_exp_sub' m a x,
      mul_assoc _ (Complex.exp _) (Complex.exp _), exp_mode_mul_exp_neg_sub' m a x]; ring
  simp_rw [hrew]
  rw [integral_exp_pm_one_comb']
  by_cases hm1 : m = -1
  · subst hm1
    have hexp : Complex.exp (Complex.I * (((-1 : ℤ) : ℝ) * (a : ℂ))) =
        Complex.exp (-Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
    rw [hexp]; simp [show |(-1 : ℤ)| = 1 by decide]; ring
  · by_cases hm2 : m = 1
    · subst hm2
      have hexp : Complex.exp (Complex.I * (((1 : ℤ) : ℝ) * (a : ℂ))) =
          Complex.exp (Complex.I * (a : ℂ)) := by congr 1; push_cast; ring
      rw [hexp]; simp [show |(1 : ℤ)| = 1 by decide]; ring
    · have habs : |m| ≠ 1 := by rw [ne_eq, abs_eq zero_le_one]; push Not; exact ⟨hm2, hm1⟩
      simp [hm1, hm2, habs]

private lemma integral_torus_prod' (f g : ℝ → ℂ) :
    (∫ a' in (0 : ℝ)..(2 * Real.pi), ∫ b' in (0 : ℝ)..(2 * Real.pi), f a' * g b') =
      (∫ a' in (0 : ℝ)..(2 * Real.pi), f a') * (∫ b' in (0 : ℝ)..(2 * Real.pi), g b') := by
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Fourier mode decoupling for `cosineAsyncLinOpU` (Eq. (A5)): only modes with
$(|m|, |n|) = (1, 1)$ are active. -/
theorem cosineAsyncLinOpU_torusFourierMode (J : ℝ) (m n : ℤ) (U V_del : ℂ) (a b : ℝ) :
    cosineAsyncLinOpU J (fun a' b' ↦ U * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')))
      (fun a' b' ↦ V_del * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b'))) a b =
      ((J : ℂ) / 4 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (U + ((m * n : ℤ) : ℂ) * V_del)) *
        Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b)) := by
  rw [cosineAsyncLinOpU_def]
  have hmode : ∀ x y : ℝ, Complex.exp (Complex.I * ((m : ℝ) * x + (n : ℝ) * y)) =
      Complex.exp (Complex.I * ((m : ℝ) * x)) * Complex.exp (Complex.I * ((n : ℝ) * y)) := by
    intro x y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : ∀ a' b' : ℝ,
      U * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')) *
          ((Real.cos (a' - a) * Real.cos (b' - b) : ℝ) : ℂ) -
        V_del * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')) *
          ((Real.sin (a' - a) * Real.sin (b' - b) : ℝ) : ℂ) =
        (U * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ)) -
          (V_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ)) := by
    intro a' b'; rw [hmode a' b']; push_cast; ring
  simp_rw [hsplit]
  have hinner : ∀ a' : ℝ,
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        ((U * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ)) -
          (V_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ)))) =
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        (U * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.cos (a' - a) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.cos (b' - b) : ℝ) : ℂ))) -
      (∫ b' in (0 : ℝ)..(2 * Real.pi),
        (V_del * (Complex.exp (Complex.I * ((m : ℝ) * a')) * ((Real.sin (a' - a) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((n : ℝ) * b')) * ((Real.sin (b' - b) : ℝ) : ℂ))) := fun a' ↦
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_torus_prod', integral_torus_prod',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_cos_sub' m a, integral_exp_mul_cos_sub' n b,
    integral_exp_mul_sin_sub' m a, integral_exp_mul_sin_sub' n b, hmode a b]
  have hkron : (if |m| = 1 then (1 : ℂ) else 0) * (if |n| = 1 then (1 : ℂ) else 0) =
      if |m| = 1 ∧ |n| = 1 then 1 else 0 := by split_ifs <;> simp_all
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac :
      U * ((Real.pi : ℂ) * (if |m| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((m : ℝ) * a))) *
        ((Real.pi : ℂ) * (if |n| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((n : ℝ) * b))) -
      V_del * ((Real.pi : ℂ) * Complex.I * (m : ℂ) * (if |m| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((m : ℝ) * a))) *
        ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (if |n| = 1 then 1 else 0) *
          Complex.exp (Complex.I * ((n : ℝ) * b))) =
      (Real.pi : ℂ) ^ 2 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (U + ((m * n : ℤ) : ℂ) * V_del) *
        (Complex.exp (Complex.I * ((m : ℝ) * a)) * Complex.exp (Complex.I * ((n : ℝ) * b))) := by
    rw [← hkron]; push_cast
    linear_combination -(V_del * (Real.pi : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) *
      (if |m| = 1 then (1 : ℂ) else 0) * (if |n| = 1 then (1 : ℂ) else 0) *
      Complex.exp (Complex.I * ((m : ℝ) * a)) * Complex.exp (Complex.I * ((n : ℝ) * b))) * hI2
  rw [hfac]; field_simp [hpi]

/-- Fourier mode decoupling for `cosineAsyncLinOpV` (Eq. (A6)). -/
theorem cosineAsyncLinOpV_torusFourierMode (K : ℝ) (m n : ℤ) (V U_del : ℂ) (a b : ℝ) :
    cosineAsyncLinOpV K (fun a' b' ↦ V * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')))
      (fun a' b' ↦ U_del * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b'))) a b =
      ((K : ℂ) / 4 * (if |m| = 1 ∧ |n| = 1 then 1 else 0) *
        (V + ((m * n : ℤ) : ℂ) * U_del)) *
        Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b)) :=
  cosineAsyncLinOpU_torusFourierMode K m n V U_del a b

/-- Characteristic quasipolynomial
$\Delta_{\mathrm{cos}}(\lambda) = (\lambda - \frac{J}{4})(\lambda - \frac{K}{4}) -
\frac{JK}{16} e^{-2\lambda\tau}$ for the asynchronous state under cosine delay (Eq. (A7)). -/
@[expose]
noncomputable def cosineAsyncCharPoly (J K τ : ℝ) (z : ℂ) : ℂ :=
  (z - (J : ℂ) / 4) * (z - (K : ℂ) / 4) - ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * z * τ)

/-- Definitional unfolding of `cosineAsyncCharPoly`. -/
theorem cosineAsyncCharPoly_def (J K τ : ℝ) (z : ℂ) :
    cosineAsyncCharPoly J K τ z =
      (z - (J : ℂ) / 4) * (z - (K : ℂ) / 4) -
        ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * z * τ) := rfl

private lemma exists_nonzero_two_by_two_iff' (a b c d : ℂ) :
    (∃ UV : ℂ × ℂ, UV ≠ 0 ∧ a * UV.1 = b * UV.2 ∧ d * UV.2 = c * UV.1) ↔
      a * d - b * c = 0 := by
  constructor
  · rintro ⟨⟨U, V⟩, hUV, h1, h2⟩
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
    · rw [not_ne_iff, Prod.mk.injEq] at hba; rcases hba with ⟨rfl, rfl⟩
      by_cases hdc : (d, c) ≠ (0, 0)
      · exact ⟨(d, c), hdc, by ring, by ring⟩
      · rw [not_ne_iff, Prod.mk.injEq] at hdc; rcases hdc with ⟨rfl, rfl⟩
        exact ⟨(1, 0), by simp, by ring, by ring⟩

/-- Active-mode $2 \times 2$ eigenvalue equivalence for `cosineAsyncCharPoly` (Eq. (A7)):
for $s^2 = 1$, the normal-mode system $\lambda U = \frac{J}{4}(U + s e^{-\lambda\tau} V)$,
$\lambda V = \frac{K}{4}(V + s e^{-\lambda\tau} U)$ admits a nontrivial solution
$(U, V) \neq (0, 0)$ if and only if `cosineAsyncCharPoly J K τ z = 0`. -/
theorem exists_nonzero_cosineAsync_eigenvector_iff (J K τ s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    (∃ UV : ℂ × ℂ, UV ≠ 0 ∧
      z * UV.1 = (J : ℂ) / 4 * (UV.1 + (s : ℂ) * Complex.exp (-z * τ) * UV.2) ∧
      z * UV.2 = (K : ℂ) / 4 * (UV.2 + (s : ℂ) * Complex.exp (-z * τ) * UV.1)) ↔
    cosineAsyncCharPoly J K τ z = 0 := by
  have heq : ∀ UV : ℂ × ℂ,
      (z * UV.1 = (J : ℂ) / 4 * (UV.1 + (s : ℂ) * Complex.exp (-z * τ) * UV.2) ∧
        z * UV.2 = (K : ℂ) / 4 * (UV.2 + (s : ℂ) * Complex.exp (-z * τ) * UV.1)) ↔
      ((z - (J : ℂ) / 4) * UV.1 = ((J * s : ℂ) / 4 * Complex.exp (-z * τ)) * UV.2 ∧
        (z - (K : ℂ) / 4) * UV.2 = ((K * s : ℂ) / 4 * Complex.exp (-z * τ)) * UV.1) := fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linear_combination h1, by linear_combination h2⟩⟩
  simp_rw [heq, exists_nonzero_two_by_two_iff', cosineAsyncCharPoly_def]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hexp : Complex.exp (-z * τ) * Complex.exp (-z * τ) = Complex.exp (-2 * z * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hdet :
      (z - (J : ℂ) / 4) * (z - (K : ℂ) / 4) -
          (J * s : ℂ) / 4 * Complex.exp (-z * τ) * ((K * s : ℂ) / 4 * Complex.exp (-z * τ)) =
        (z - (J : ℂ) / 4) * (z - (K : ℂ) / 4) -
          ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * z * τ) := by
    have hmul : (J * s : ℂ) / 4 * Complex.exp (-z * τ) *
        ((K * s : ℂ) / 4 * Complex.exp (-z * τ)) =
        (J : ℂ) * (K : ℂ) / 16 * (s : ℂ) ^ 2 *
          (Complex.exp (-z * τ) * Complex.exp (-z * τ)) := by ring
    rw [hmul, hsC, hexp, mul_one]; push_cast; ring
  rw [hdet]

/-- Operator-level active-mode eigenvalue bridge from `cosineAsyncLinOpU`/`cosineAsyncLinOpV` to
`cosineAsyncCharPoly` for $|m| = |n| = 1$ (Eqs. (A5)–(A7)). -/
theorem cosineAsync_activeMode_eigenvector_iff {m n : ℤ} (hm : |m| = 1) (hn : |n| = 1)
    (J K τ : ℝ) (z : ℂ) :
    (∃ UV : ℂ × ℂ, UV ≠ 0 ∧
      (∀ a b : ℝ, z * (UV.1 * Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b))) =
        cosineAsyncLinOpU J
          (fun a' b' ↦ UV.1 * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')))
          (fun a' b' ↦ Complex.exp (-z * τ) * UV.2 *
            Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b'))) a b) ∧
      (∀ a b : ℝ, z * (UV.2 * Complex.exp (Complex.I * ((m : ℝ) * a + (n : ℝ) * b))) =
        cosineAsyncLinOpV K
          (fun a' b' ↦ UV.2 * Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b')))
          (fun a' b' ↦ Complex.exp (-z * τ) * UV.1 *
            Complex.exp (Complex.I * ((m : ℝ) * a' + (n : ℝ) * b'))) a b)) ↔
      cosineAsyncCharPoly J K τ z = 0 := by
  have hs : ((m * n : ℤ) : ℝ) ^ 2 = 1 := by
    have hm2 : m ^ 2 = 1 := by rw [← sq_abs, hm]; norm_num
    have hn2 : n ^ 2 = 1 := by rw [← sq_abs, hn]; norm_num
    exact_mod_cast (show (m * n) ^ 2 = 1 by rw [mul_pow, hm2, hn2, one_mul])
  rw [← exists_nonzero_cosineAsync_eigenvector_iff J K τ ((m * n : ℤ) : ℝ) hs z]
  refine exists_congr fun UV ↦ and_congr_right fun _ ↦ ?_
  simp only [cosineAsyncLinOpU_torusFourierMode, cosineAsyncLinOpV_torusFourierMode, hm, hn,
    and_self, ↓reduceIte, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := h1 0 0; have h2' := h2 0 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one] at h1' h2'
    push_cast at h1' h2' ⊢
    exact ⟨by linear_combination h1', by linear_combination h2'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [← mul_assoc, h1]; push_cast; ring
    · rw [← mul_assoc, h2]; push_cast; ring

/-- Expanded form of `cosineAsyncCharPoly`. -/
theorem cosineAsyncCharPoly_eq_expanded (J K τ : ℝ) (z : ℂ) :
    cosineAsyncCharPoly J K τ z =
      z ^ 2 - ((J + K : ℝ) : ℂ) / 4 * z +
        ((J * K : ℝ) : ℂ) / 16 * (1 - Complex.exp (-2 * z * τ)) := by
  rw [cosineAsyncCharPoly_def]; push_cast; ring

/-- $\lambda = 0$ is always a root of `cosineAsyncCharPoly`. -/
@[simp] theorem cosineAsyncCharPoly_zero (J K τ : ℝ) : cosineAsyncCharPoly J K τ 0 = 0 := by
  rw [cosineAsyncCharPoly_def]; simp; ring

/-- Complex derivative $\Delta_{\mathrm{cos}}'(\lambda) = 2\lambda - \frac{J+K}{4} +
\frac{\tau JK}{8} e^{-2\lambda\tau}$ of `cosineAsyncCharPoly`. -/
@[expose]
noncomputable def cosineAsyncCharPolyDeriv (J K τ : ℝ) (z : ℂ) : ℂ :=
  2 * z - ((J + K : ℝ) : ℂ) / 4 + ((τ * J * K : ℝ) : ℂ) / 8 * Complex.exp (-2 * z * τ)

/-- Definitional unfolding of `cosineAsyncCharPolyDeriv`. -/
theorem cosineAsyncCharPolyDeriv_def (J K τ : ℝ) (z : ℂ) :
    cosineAsyncCharPolyDeriv J K τ z =
      2 * z - ((J + K : ℝ) : ℂ) / 4 +
        ((τ * J * K : ℝ) : ℂ) / 8 * Complex.exp (-2 * z * τ) := rfl

/-- Complex differentiability of `cosineAsyncCharPoly`. -/
theorem hasDerivAt_cosineAsyncCharPoly (J K τ : ℝ) (z : ℂ) :
    HasDerivAt (cosineAsyncCharPoly J K τ) (cosineAsyncCharPolyDeriv J K τ z) z := by
  have hfun : cosineAsyncCharPoly J K τ = fun w : ℂ ↦
      w ^ 2 - ((J + K : ℝ) : ℂ) / 4 * w + ((J * K : ℝ) : ℂ) / 16 -
        ((J * K : ℝ) : ℂ) / 16 * Complex.exp (-2 * w * τ) := by
    funext w; rw [cosineAsyncCharPoly_eq_expanded]; ring
  rw [hfun]
  have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z :=
    (hasDerivAt_pow 2 z).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun w : ℂ ↦ ((J + K : ℝ) : ℂ) / 4 * w) (((J + K : ℝ) : ℂ) / 4) z := by
    simpa using (hasDerivAt_id z).const_mul (((J + K : ℝ) : ℂ) / 4)
  have hd3 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w * (τ : ℂ)))
      (Complex.exp (-2 * z * (τ : ℂ)) * (-2 * (τ : ℂ))) z :=
    (Complex.hasDerivAt_exp (-2 * z * (τ : ℂ))).comp z
      ((((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const (τ : ℂ)).congr_deriv (by ring))
  exact (((hd1.sub hd2).add_const (((J * K : ℝ) : ℂ) / 16)).sub
    (hd3.const_mul (((J * K : ℝ) : ℂ) / 16))).congr_deriv
      (by rw [cosineAsyncCharPolyDeriv_def]; push_cast; ring)

/-- Zero-eigenvalue multiplicity curve $\Delta_{\mathrm{cos}}'(0) = 0 \iff 2J + 2K - \tau JK = 0$
(Eqs. (A12)–(A13)). -/
theorem cosineAsyncCharPolyDeriv_zero_eq_zero_iff (J K τ : ℝ) :
    cosineAsyncCharPolyDeriv J K τ 0 = 0 ↔ 2 * J + 2 * K - τ * J * K = 0 := by
  rw [cosineAsyncCharPolyDeriv_def]
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub]
  have heq : -(((J + K : ℝ) : ℂ) / 4) + ((τ * J * K : ℝ) : ℂ) / 8 =
      ((-(2 * J + 2 * K - τ * J * K) / 8 : ℝ) : ℂ) := by push_cast; ring
  change -(((J + K : ℝ) : ℂ) / 4) + ((τ * J * K : ℝ) : ℂ) / 8 = 0 ↔ _
  rw [heq, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- At $\tau = 0$, `cosineAsyncCharPoly` factors as $\lambda(\lambda - (J+K)/4)$ (Eq. (A8)). -/
@[simp] theorem cosineAsyncCharPoly_zero_delay (J K : ℝ) (z : ℂ) :
    cosineAsyncCharPoly J K 0 z = z * (z - ((J + K : ℝ) : ℂ) / 4) := by
  rw [cosineAsyncCharPoly_eq_expanded]; simp; ring

/-- Non-delayed linear stability criterion with simple neutral zero mode ($J + K \neq 0$)
(Eq. (A9)). -/
theorem cosineAsync_tau_zero_stable_iff (J K : ℝ) :
    ((∀ z : ℂ, cosineAsyncCharPoly J K 0 z = 0 → z ≠ 0 → z.re < 0) ∧
      cosineAsyncCharPolyDeriv J K 0 0 ≠ 0) ↔ J + K < 0 := by
  have hderiv : cosineAsyncCharPolyDeriv J K 0 0 = -(((J + K) / 4 : ℝ) : ℂ) := by
    rw [cosineAsyncCharPolyDeriv_def]; simp
  constructor
  · rintro ⟨hroots, hne⟩
    have hJK : J + K ≠ 0 := fun h0 ↦ hne (by simp [hderiv, h0])
    let z₀ : ℂ := ((J + K : ℝ) : ℂ) / 4
    have hroot : cosineAsyncCharPoly J K 0 z₀ = 0 := by
      rw [cosineAsyncCharPoly_zero_delay]; simp [z₀]
    have hz₀ : z₀ ≠ 0 := by
      simp only [ne_eq, z₀, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]; exact_mod_cast hJK
    have hre : z₀.re < 0 := hroots z₀ hroot hz₀
    have hre_eq : z₀.re = (J + K) / 4 := by simp [z₀]
    linarith
  · intro hlt
    have hJK : J + K ≠ 0 := ne_of_lt hlt
    refine ⟨?_, ?_⟩
    · intro z hroot hz
      rw [cosineAsyncCharPoly_zero_delay, mul_eq_zero] at hroot
      have hzeq : z = ((J + K : ℝ) : ℂ) / 4 := sub_eq_zero.mp (hroot.resolve_left hz)
      rw [hzeq]; simp only [Complex.div_ofNat, Complex.ofReal_re]; linarith
    · intro h0; rw [hderiv, neg_eq_zero, Complex.ofReal_eq_zero] at h0; linarith

/-- Real and imaginary parts of $\Delta_{\mathrm{cos}}(\iota\omega) = 0$ (Eq. (A10)):
$\omega^2 = \frac{JK}{8}\sin^2(\omega\tau)$ and
$\frac{J+K}{4}\omega = \frac{JK}{16}\sin(2\omega\tau)$. -/
theorem cosineAsyncCharPoly_I_mul_eq_zero_iff (J K τ ω : ℝ) :
    cosineAsyncCharPoly J K τ (Complex.I * (ω : ℂ)) = 0 ↔
      ω ^ 2 = J * K / 8 * Real.sin (ω * τ) ^ 2 ∧
        (J + K) / 4 * ω = J * K / 16 * Real.sin (2 * (ω * τ)) := by
  have hexp_eq :
      cosineAsyncCharPoly J K τ (Complex.I * (ω : ℂ)) =
        -((ω ^ 2 : ℝ) : ℂ) - (((J + K) / 4 : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) +
          (((J * K) / 16 : ℝ) : ℂ) -
          (((J * K) / 16 : ℝ) : ℂ) *
            ((Real.cos (2 * (ω * τ)) : ℂ) - (Real.sin (2 * (ω * τ)) : ℂ) * Complex.I) := by
    rw [cosineAsyncCharPoly_eq_expanded]
    have he2 : Complex.exp (-2 * (Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (Real.cos (2 * (ω * τ)) : ℂ) - (Real.sin (2 * (ω * τ)) : ℂ) * Complex.I := by
      have harg : -2 * (Complex.I * (ω : ℂ)) * (τ : ℂ) =
          -(((2 * (ω * τ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, exp_neg_mul_I', Complex.ofReal_cos, Complex.ofReal_sin]
    have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -((ω ^ 2 : ℝ) : ℂ) := by
      calc (Complex.I * (ω : ℂ)) ^ 2 = Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
        _ = -((ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hjk1 : ((J + K : ℝ) : ℂ) / 4 = (((J + K) / 4 : ℝ) : ℂ) := by push_cast; ring
    have hjk2 : ((J * K : ℝ) : ℂ) / 16 = (((J * K) / 16 : ℝ) : ℂ) := by push_cast; ring
    rw [hI2, he2, hjk1, hjk2]; ring
  have hcos2 : Real.cos (2 * (ω * τ)) = 1 - 2 * Real.sin (ω * τ) ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination 2 * Real.cos_sq_add_sin_sq (ω * τ)
  rw [Complex.ext_iff, hexp_eq]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, sub_zero, mul_one, zero_sub, zero_add,
    neg_zero]
  rw [hcos2]
  constructor <;> rintro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Absence of Hopf bifurcation for the cosine-delayed async state (Eq. (A11))**:
no purely imaginary eigenvalue $\lambda = \iota\omega$ with $\omega > 0$ exists for any
$J, K, \tau \in \mathbb{R}$. -/
theorem cosineAsync_no_hopf (J K τ ω : ℝ) (hω : 0 < ω) :
    cosineAsyncCharPoly J K τ (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hzero
  obtain ⟨hRe, hIm⟩ := (cosineAsyncCharPoly_I_mul_eq_zero_iff J K τ ω).mp hzero
  have hcos2 : Real.cos (2 * (ω * τ)) = 1 - 2 * Real.sin (ω * τ) ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination 2 * Real.cos_sq_add_sin_sq (ω * τ)
  have hJKcos : J * K * Real.cos (2 * (ω * τ)) = J * K - 16 * ω ^ 2 := by
    rw [hcos2]; linarith
  have hJKsin : J * K * Real.sin (2 * (ω * τ)) = 4 * (J + K) * ω := by linarith
  have hpyth : (J * K * Real.cos (2 * (ω * τ))) ^ 2 + (J * K * Real.sin (2 * (ω * τ))) ^ 2 =
      (J * K) ^ 2 := by
    calc (J * K * Real.cos (2 * (ω * τ))) ^ 2 + (J * K * Real.sin (2 * (ω * τ))) ^ 2
        = (J * K) ^ 2 * (Real.cos (2 * (ω * τ)) ^ 2 + Real.sin (2 * (ω * τ)) ^ 2) := by ring
      _ = (J * K) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hJKcos, hJKsin] at hpyth
  have hsum : 16 * ω ^ 2 * (16 * ω ^ 2 + J ^ 2 + K ^ 2) = 0 := by linarith
  have hpos : 0 < 16 * ω ^ 2 * (16 * ω ^ 2 + J ^ 2 + K ^ 2) := by positivity
  linarith

/-- Real-root instability beyond $2J + 2K - \tau JK = 0$ for $\tau \ge 0$ (Eq. (A13)). -/
theorem exists_pos_root_cosineAsyncCharPoly_of_pos {J K τ : ℝ} (hτ : 0 ≤ τ)
    (h : 0 < 2 * J + 2 * K - τ * J * K) :
    ∃ r : ℝ, 0 < r ∧ cosineAsyncCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦ (r - J / 4) * (r - K / 4) - J * K / 16 * Real.exp (-2 * r * τ)
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = cosineAsyncCharPoly J K τ (r : ℂ) := by
    intro r; rw [cosineAsyncCharPoly_def]; simp only [f]; push_cast; ring
  have hf_zero : f 0 = 0 := by simp [f]; ring
  have hℝ_raw := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_cosineAsyncCharPoly J K τ 0).comp_ofReal
  have hderiv_val : (cosineAsyncCharPolyDeriv J K τ 0).re = -(2 * J + 2 * K - τ * J * K) / 8 := by
    rw [cosineAsyncCharPolyDeriv_def]
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_sub, Complex.add_re,
      Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    ring
  have hf_deriv : HasDerivAt f (-(2 * J + 2 * K - τ * J * K) / 8) 0 := by
    convert hℝ_raw using 1
    · funext r; simp only [Function.comp_apply, Complex.reCLM_apply]
      rw [← hf_eq r, Complex.ofReal_re]
    · exact hderiv_val.symm
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r⁻¹ * (f (0 + r) - f 0) < 0 :=
    hf_deriv.tendsto_slope_zero_right (Iio_mem_nhds (by linarith))
  obtain ⟨r₁, hr₁_pos, hr₁_slope⟩ :=
    (@Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot le_rfl)
      (Filter.Eventually.and self_mem_nhdsWithin hev))
  have hr₁_neg : f r₁ < 0 := by
    rw [zero_add, hf_zero, sub_zero] at hr₁_slope
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hr₁_pos.le) hge) hr₁_slope
  let r₂ : ℝ := max (r₁ + 1) (|J| / 4 + |K| / 4 + |J * K| / 16 + 2)
  have hr₁₂ : r₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_le : Real.exp (-2 * r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hr₂_ge : |J| / 4 + |K| / 4 + |J * K| / 16 + 2 ≤ r₂ := le_max_right _ _
  have hf₁ : 1 + |J * K| / 16 ≤ r₂ - J / 4 := by
    have := le_abs_self J; have := abs_nonneg K; linarith
  have hf₂ : 1 ≤ r₂ - K / 4 := by
    have := le_abs_self K; have := abs_nonneg J; have := abs_nonneg (J * K); linarith
  have hprod_ge : 1 + |J * K| / 16 ≤ (r₂ - J / 4) * (r₂ - K / 4) := by
    calc 1 + |J * K| / 16 = (1 + |J * K| / 16) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hf₁ hf₂ zero_le_one (by have := abs_nonneg (J * K); linarith)
  have hexp_bound : J * K / 16 * Real.exp (-2 * r₂ * τ) ≤ |J * K| / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (J * K)) (Real.exp_nonneg (-2 * r₂ * τ))
    have h2 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg (J * K))
    linarith
  have hr₂_pos_val : 0 < f r₂ := by simp only [f]; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc r₁ r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

/-- In the first quadrant ($J > 0, K > 0$) with $\tau \ge 0$, a strictly positive real unstable
eigenvalue always exists even where $2J + 2K - \tau JK \le 0$ (Section A.1 concluding remark). -/
theorem exists_pos_root_cosineAsyncCharPoly_of_pos_couplings {J K τ : ℝ}
    (hJ : 0 < J) (hK : 0 < K) (hτ : 0 ≤ τ) :
    ∃ r : ℝ, 0 < r ∧ cosineAsyncCharPoly J K τ (r : ℂ) = 0 := by
  let f : ℝ → ℝ := fun r ↦ (r - J / 4) * (r - K / 4) - J * K / 16 * Real.exp (-2 * r * τ)
  have hf_eq : ∀ r : ℝ, ((f r : ℝ) : ℂ) = cosineAsyncCharPoly J K τ (r : ℂ) := by
    intro r; rw [cosineAsyncCharPoly_def]; simp only [f]; push_cast; ring
  have hr₁_pos : 0 < J / 4 := by positivity
  have hr₁_neg : f (J / 4) < 0 := by
    simp only [f, sub_self, zero_mul, zero_sub]
    have hJK : 0 < J * K := mul_pos hJ hK
    have hexp := Real.exp_pos (-2 * (J / 4) * τ)
    nlinarith
  let r₂ : ℝ := max (J / 4 + 1) (J / 4 + K / 4 + J * K / 16 + 2)
  have hr₁₂ : J / 4 < r₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp_le : Real.exp (-2 * r₂ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [lt_trans hr₁_pos hr₁₂])
  have hr₂_ge : J / 4 + K / 4 + J * K / 16 + 2 ≤ r₂ := le_max_right _ _
  have hf₁ : 1 + J * K / 16 ≤ r₂ - J / 4 := by linarith
  have hf₂ : 1 ≤ r₂ - K / 4 := by
    have := mul_pos hJ hK; linarith
  have hprod_ge : 1 + J * K / 16 ≤ (r₂ - J / 4) * (r₂ - K / 4) := by
    have hJK : 0 < J * K := mul_pos hJ hK
    calc 1 + J * K / 16 = (1 + J * K / 16) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hf₁ hf₂ zero_le_one (by linarith)
  have hexp_bound : J * K / 16 * Real.exp (-2 * r₂ * τ) ≤ J * K / 16 :=
    mul_le_of_le_one_right (by positivity) hexp_le
  have hr₂_pos_val : 0 < f r₂ := by simp only [f]; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc hr₁₂.le
    (by unfold f; fun_prop : ContinuousOn f (Set.Icc (J / 4) r₂)) ⟨hr₁_neg.le, hr₂_pos_val.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_pos hr_mem.1, by rw [← hf_eq r, hr_root, Complex.ofReal_zero]⟩

end CosineAsync

end Papers.arxiv_2605_11713
