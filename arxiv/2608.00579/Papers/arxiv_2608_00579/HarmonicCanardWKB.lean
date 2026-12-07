module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2608_00579.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-!
# Harmonic Oscillator Limit, Canard Balance, DDP Matrix, and All-Orders WKB

This module formalizes the harmonic oscillator approximation (`Callot's quantization`), the
canard balance law and monodromy catalog identities, the Dillinger–Delabaere–Pham (DDP)
matrix model, and the all-orders WKB / Schwarzian recursion from Sections 4–5 and Appendix E
of `main.tex` (`arXiv:2608.00579v3`).

## Main declarations

* `Papers.arxiv_2608_00579.rsjHarmonicPotential`,
  `Papers.arxiv_2608_00579.rsjPotentialZero_sub_harmonic_bound`,
  `Papers.arxiv_2608_00579.rsjHarmonicOscillator_zeroEnergy_iff_callot`,
  `Papers.arxiv_2608_00579.rsjHarmonicAlphaIntegral_eq`: quadratic Taylor expansion of $V_0$
  near $\tau = 0$, Callot's zero-energy harmonic quantization, and harmonic $\alpha$-cycle limit.
* `Papers.arxiv_2608_00579.rsjMonodromy_sq_eq_neg_one_of_trace_eq_zero`: two-period closure
  at $\mathrm{tr}\,\mathcal{M} = 0$ (see `FloquetVariationalPersistence` for the variational
  balance law).
* `Papers.arxiv_2608_00579.ddpConnectionMat`, `Papers.arxiv_2608_00579.ddpPhaseMat`,
  `Papers.arxiv_2608_00579.ddpMonodromy`,
  `Papers.arxiv_2608_00579.ddpMonodromy_half_trace`: exact DDP connection matrix trace
  formula $D_A = \cos(\theta_1 - \theta_2) + 2 s^2 \cos\theta_1 \cos\theta_2$.
* `Papers.arxiv_2608_00579.rsjWKBPhiRec`, `Papers.arxiv_2608_00579.rsjWKBMuRec`,
  `Papers.arxiv_2608_00579.rsjWKBMuRec_two_schwarzian`,
  `Papers.arxiv_2608_00579.rsjWKBMuRec_parity`,
  `Papers.arxiv_2608_00579.rsjWKB_riccati_sum_log_deriv`: all-orders WKB recursion,
  $\mu_2 = \mu_0^{-1} (S(\int \mu_0) - S(\int f_+))$, parity alternation, and odd-order exact
  derivative structure.

## Source correspondence

* `main.tex` (`\label{eq:callot}`,
  Sections 4.4–4.5, 5.1–5.2, and Appendix E lines 1037–1050).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open scoped Real

/-! ### 1. Harmonic oscillator limit and Callot's quantization (`§4.4`) -/

/-- Harmonic approximation to `rsjPotentialZero` near `τ = 0`:
`V₀_harm(τ) = (1 - (A + B)²) / 4 + (A * (A + B) / 4) * τ²`. -/
def rsjHarmonicPotential (A B τ : ℝ) : ℝ :=
  (1 - (A + B) ^ 2) / 4 + (A * (A + B) / 4) * τ ^ 2

/-- Unfolding definition of `rsjHarmonicPotential`. -/
theorem rsjHarmonicPotential_def :
    rsjHarmonicPotential = fun A B τ ↦ (1 - (A + B) ^ 2) / 4 + (A * (A + B) / 4) * τ ^ 2 := by
  unfold rsjHarmonicPotential; rfl

/-- Pointwise evaluation of `rsjHarmonicPotential`. -/
@[simp] theorem rsjHarmonicPotential_apply (A B τ : ℝ) :
    rsjHarmonicPotential A B τ = (1 - (A + B) ^ 2) / 4 + (A * (A + B) / 4) * τ ^ 2 := by
  unfold rsjHarmonicPotential; rfl

/-- Scaled harmonic-oscillator parameter `κ = l⁴ = A(A + B) / (4 ω²)`. -/
def rsjHarmonicScale (A B ω : ℝ) : ℝ := A * (A + B) / (4 * ω ^ 2)

/-- Unfolding definition of `rsjHarmonicScale`. -/
theorem rsjHarmonicScale_def :
    rsjHarmonicScale = fun A B ω ↦ A * (A + B) / (4 * ω ^ 2) := by
  unfold rsjHarmonicScale; rfl

/-- Pointwise evaluation of `rsjHarmonicScale`. -/
@[simp] theorem rsjHarmonicScale_apply (A B ω : ℝ) :
    rsjHarmonicScale A B ω = A * (A + B) / (4 * ω ^ 2) := by
  unfold rsjHarmonicScale; rfl

/-- Exact algebraic remainder between `rsjPotentialZero` and its quadratic expansion at `τ = 0`. -/
theorem rsjPotentialZero_sub_harmonic (A B τ : ℝ) :
    rsjPotentialZero A B τ - rsjHarmonicPotential A B τ =
      -(A * (A + B) / 2) * (Real.cos τ - (1 - τ ^ 2 / 2)) -
        (A ^ 2 / 4) * (1 - Real.cos τ) ^ 2 := by
  simp only [rsjPotentialZero_apply, rsjHarmonicPotential_apply]
  ring

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0) (hc : ContinuousOn f (Set.Ici 0))
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x ∧ 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
      (fun x hx ↦ (hd x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hd x (interior_subset hx)).1.deriv]; exact (hd x (interior_subset hx)).2)
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) ht ht)

private lemma one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h2 : t = 2 * (t / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  linarith

private lemma sin_sub_le_cube_div_six {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
  refine ⟨nonneg_of_deriv_nonneg (f' := fun x ↦ 1 - Real.cos x) (by simp) (by fun_prop)
    (fun x _ ↦ ⟨(hasDerivAt_id x).sub (Real.hasDerivAt_sin x),
      sub_nonneg.mpr (Real.cos_le_one x)⟩) ht, ?_⟩
  have h2 := nonneg_of_deriv_nonneg (f := fun s : ℝ ↦ s ^ 3 / 6 - (s - Real.sin s))
    (f' := fun x ↦ x ^ 2 / 2 - (1 - Real.cos x)) (by simp) (by fun_prop)
    (fun x _ ↦ ⟨(((hasDerivAt_pow 3 x).div_const 6).sub
      ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x))).congr_deriv (by ring),
      sub_nonneg.mpr (one_sub_cos_le_half_sq x)⟩) ht
  linarith

private lemma abs_cos_sub_quadratic_le (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 := by
  suffices h : ∀ s ≥ 0, 0 ≤ Real.cos s - (1 - s ^ 2 / 2) ∧
      Real.cos s - (1 - s ^ 2 / 2) ≤ s ^ 4 / 24 by
    rcases le_or_gt 0 t with ht | ht
    · obtain ⟨h0, h1⟩ := h t ht; rw [abs_of_nonneg h0]; exact h1
    · obtain ⟨h0, h1⟩ := h (-t) (by linarith)
      rw [Real.cos_neg, neg_sq] at h0 h1
      rw [show (-t) ^ 4 = t ^ 4 by ring] at h1
      rw [abs_of_nonneg h0]; exact h1
  intro s hs
  have h1 := nonneg_of_deriv_nonneg (f := fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2))
    (f' := fun x ↦ x - Real.sin x) (by simp) (by fun_prop)
    (fun x hx ↦ ⟨((Real.hasDerivAt_cos x).sub
      ((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring),
      (sin_sub_le_cube_div_six hx).1⟩) hs
  have h2 := nonneg_of_deriv_nonneg
    (f := fun u : ℝ ↦ u ^ 4 / 24 - (Real.cos u - (1 - u ^ 2 / 2)))
    (f' := fun x ↦ x ^ 3 / 6 - (x - Real.sin x)) (by simp) (by fun_prop)
    (fun x hx ↦ ⟨(((hasDerivAt_pow 4 x).div_const 24).sub
      ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x 1).sub
        ((hasDerivAt_pow 2 x).div_const 2)))).congr_deriv (by ring),
      sub_nonneg.mpr (sin_sub_le_cube_div_six hx).2⟩) hs
  exact ⟨h1, sub_nonneg.mp h2⟩

/-- Quantitative `O(τ⁴)` error bound for the quadratic Taylor approximation of `rsjPotentialZero`
near `τ = 0`. -/
theorem rsjPotentialZero_sub_harmonic_bound (A B τ : ℝ) :
    |rsjPotentialZero A B τ - rsjHarmonicPotential A B τ| ≤
      (|A * (A + B)| / 48 + A ^ 2 / 16) * τ ^ 4 := by
  rw [rsjPotentialZero_sub_harmonic]
  have h1 := abs_sub (-(A * (A + B) / 2) * (Real.cos τ - (1 - τ ^ 2 / 2)))
    ((A ^ 2 / 4) * (1 - Real.cos τ) ^ 2)
  have hcos : |Real.cos τ - (1 - τ ^ 2 / 2)| ≤ τ ^ 4 / 24 := abs_cos_sub_quadratic_le τ
  have hsin : |(1 - Real.cos τ) ^ 2| ≤ τ ^ 4 / 4 := by
    have h0 : 0 ≤ 1 - Real.cos τ := sub_nonneg.mpr (Real.cos_le_one τ)
    have hle := one_sub_cos_le_half_sq τ
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsq : (1 - Real.cos τ) ^ 2 ≤ (τ ^ 2 / 2) ^ 2 := by nlinarith
    linarith
  have ht1 : |-(A * (A + B) / 2) * (Real.cos τ - (1 - τ ^ 2 / 2))| ≤
      |A * (A + B)| / 48 * τ ^ 4 := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (A * (A + B))]
  have ht2 : |(A ^ 2 / 4) * (1 - Real.cos τ) ^ 2| ≤ A ^ 2 / 16 * τ ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A ^ 2 / 4)]
    nlinarith [sq_nonneg A]
  linarith

/-- Callot's harmonic quantization condition: for `0 < A(A+B)` and `ω ≠ 0`, the scaled Hermite
eigenfunction `Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) n` solves the zero-energy
harmonic Schrödinger equation `-ω² ψ'' + V₀_harm(τ) ψ = 0` iff
`(A + B)² - 1 = 2 |ω| √(A(A + B)) (2n + 1)`. -/
theorem rsjHarmonicOscillator_zeroEnergy_iff_callot {A B ω : ℝ}
    (hpos : 0 < A * (A + B)) (hω : ω ≠ 0) (n : ℕ) :
    (∀ τ : ℝ,
      -ω ^ 2 * deriv (deriv (Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) n)) τ +
        rsjHarmonicPotential A B τ *
          Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) n τ = 0) ↔
      (A + B) ^ 2 - 1 = 2 * |ω| * Real.sqrt (A * (A + B)) * (2 * (n : ℝ) + 1) := by
  set κ := rsjHarmonicScale A B ω
  set ψ := Real.harmonicOscillatorEigenfun κ n
  have hκ_eq : κ = A * (A + B) / (4 * ω ^ 2) := rsjHarmonicScale_apply A B ω
  have hκ : 0 < κ := by
    rw [hκ_eq]
    exact div_pos hpos (mul_pos (by norm_num) (sq_pos_of_ne_zero hω))
  have hκ_sqrt : κ ^ (1 / 2 : ℝ) = Real.sqrt (A * (A + B)) / (2 * |ω|) := by
    rw [hκ_eq, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hpos.le, show (4 : ℝ) * ω ^ 2 = (2 * |ω|) ^ 2 by rw [mul_pow, sq_abs]; ring,
      Real.sqrt_sq (by positivity)]
  have hode : ∀ τ : ℝ,
      -ω ^ 2 * deriv (deriv ψ) τ + (A * (A + B) / 4) * τ ^ 2 * ψ τ =
        (|ω| * Real.sqrt (A * (A + B)) / 2 * (2 * (n : ℝ) + 1)) * ψ τ := by
    intro τ
    have h0 := congrArg (ω ^ 2 * ·) (Real.harmonicOscillatorEigenfun_ode hκ n τ)
    rw [Real.harmonicOscillatorEigenvalue_def, hκ_sqrt] at h0
    have h1 : ω ^ 2 * (κ * τ ^ 2 * ψ τ) = (A * (A + B) / 4) * τ ^ 2 * ψ τ := by
      rw [hκ_eq]; field_simp [hω]
    have h2 : ω ^ 2 * (Real.sqrt (A * (A + B)) / (2 * |ω|) * (2 * (n : ℝ) + 1) * ψ τ) =
        |ω| * Real.sqrt (A * (A + B)) / 2 * (2 * (n : ℝ) + 1) * ψ τ := by
      have habs : ω ^ 2 = |ω| ^ 2 := (sq_abs ω).symm
      rw [habs]
      have habs_ne : |ω| ≠ 0 := abs_ne_zero.mpr hω
      field_simp [habs_ne]
    linarith [h0, h1, h2]
  have hfull : ∀ τ : ℝ,
      -ω ^ 2 * deriv (deriv ψ) τ + rsjHarmonicPotential A B τ * ψ τ =
        ((1 - (A + B) ^ 2) / 4 + |ω| * Real.sqrt (A * (A + B)) / 2 * (2 * (n : ℝ) + 1)) *
          ψ τ := by
    intro τ
    rw [rsjHarmonicPotential_apply, add_mul]
    linarith [hode τ]
  have hne : ∃ τ : ℝ, ψ τ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsq := Real.integral_harmonicOscillatorEigenfun_sq hκ n
    have hzero : ∫ ζ : ℝ, (ψ ζ) ^ 2 = 0 := by
      simp only [hall, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        MeasureTheory.integral_zero]
    linarith
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := hne
    have h0 := h τ
    rw [hfull τ] at h0
    rcases mul_eq_zero.mp h0 with hcoeff | hpsi
    · linarith
    · exact absurd hpsi hτ
  · intro h τ
    rw [hfull τ]
    have hcoeff : (1 - (A + B) ^ 2) / 4 + |ω| * Real.sqrt (A * (A + B)) / 2 * (2 * (n : ℝ) + 1) =
        0 := by linarith
    rw [hcoeff, zero_mul]

/-- Positive-frequency (`ω > 0`) specialization of Callot's harmonic quantization condition. -/
theorem rsjHarmonicOscillator_zeroEnergy_iff_callot_pos {A B ω : ℝ}
    (hpos : 0 < A * (A + B)) (hω : 0 < ω) (n : ℕ) :
    (∀ τ : ℝ,
      -ω ^ 2 * deriv (deriv (Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) n)) τ +
        rsjHarmonicPotential A B τ *
          Real.harmonicOscillatorEigenfun (rsjHarmonicScale A B ω) n τ = 0) ↔
      (A + B) ^ 2 - 1 = 2 * ω * Real.sqrt (A * (A + B)) * (2 * (n : ℝ) + 1) := by
  rw [rsjHarmonicOscillator_zeroEnergy_iff_callot hpos hω.ne' n, abs_of_pos hω]

/-- Harmonic limit of the `α`-cycle integral (`§4.4`, `main.tex:553`):
`2 ∫_{-τ₀}^{τ₀} √(-V₀_harm(τ)) dτ = 2π |V₀(0)| / √(A(A + B))`. -/
theorem rsjHarmonicAlphaIntegral_eq {A B : ℝ} (hpos : 0 < A * (A + B)) (hAB : 1 < A + B) :
    let τ₀ := Real.sqrt (((A + B) ^ 2 - 1) / (A * (A + B)))
    2 * ∫ τ in (-τ₀)..τ₀, Real.sqrt (-rsjHarmonicPotential A B τ) =
      2 * Real.pi * |rsjPotentialZero A B 0| / Real.sqrt (A * (A + B)) := by
  intro τ₀
  have hnum : 0 < (A + B) ^ 2 - 1 := by nlinarith
  have hτ₀_pos : 0 < τ₀ := Real.sqrt_pos.mpr (div_pos hnum hpos)
  have hτ₀_sq : τ₀ ^ 2 = ((A + B) ^ 2 - 1) / (A * (A + B)) :=
    Real.sq_sqrt (div_pos hnum hpos).le
  have hsqrt_num : Real.sqrt ((A + B) ^ 2 - 1) = τ₀ * Real.sqrt (A * (A + B)) := by
    rw [← Real.sqrt_mul (div_pos hnum hpos).le, div_mul_cancel₀ _ hpos.ne']
  have heq_fn : ∀ τ : ℝ,
      Real.sqrt (-rsjHarmonicPotential A B τ) =
        (Real.sqrt ((A + B) ^ 2 - 1) / 2) * Real.sqrt (1 - (τ / τ₀) ^ 2) := by
    intro τ
    rw [rsjHarmonicPotential_apply]
    have halg : -((1 - (A + B) ^ 2) / 4 + A * (A + B) / 4 * τ ^ 2) =
        (((A + B) ^ 2 - 1) / 4) * (1 - (τ / τ₀) ^ 2) := by
      rw [div_pow, hτ₀_sq]
      field_simp [hpos.ne', hnum.ne']
      ring
    rw [halg, Real.sqrt_mul (by positivity), Real.sqrt_div hnum.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  simp_rw [heq_fn, intervalIntegral.integral_const_mul]
  have hsub : ∫ τ in (-τ₀)..τ₀, Real.sqrt (1 - (τ / τ₀) ^ 2) =
      τ₀ * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have h0 := intervalIntegral.integral_comp_mul_right (fun x ↦ Real.sqrt (1 - x ^ 2))
      (inv_ne_zero hτ₀_pos.ne') (a := -τ₀) (b := τ₀)
    simp only [smul_eq_mul, inv_inv] at h0
    rw [neg_mul, mul_inv_cancel₀ hτ₀_pos.ne'] at h0
    simp_rw [div_eq_mul_inv]
    rw [h0]
  rw [hsub, integral_sqrt_one_sub_sq, hsqrt_num]
  have hV0 : |rsjPotentialZero A B 0| = ((A + B) ^ 2 - 1) / 4 := by
    rw [rsjPotentialZero_apply, Real.cos_zero, mul_one, add_comm B A,
      abs_of_neg (by linarith : (1 - (A + B) ^ 2) / 4 < 0)]
    ring
  rw [hV0]
  calc 2 * (τ₀ * Real.sqrt (A * (A + B)) / 2 * (τ₀ * (Real.pi / 2)))
      = 2 * Real.pi * (τ₀ ^ 2 * Real.sqrt (A * (A + B))) / 4 := by ring
    _ = 2 * Real.pi * (((A + B) ^ 2 - 1) / 4) / Real.sqrt (A * (A + B)) := by
      rw [hτ₀_sq]
      have hsq_rt : Real.sqrt (A * (A + B)) * Real.sqrt (A * (A + B)) = A * (A + B) :=
        Real.mul_self_sqrt hpos.le
      have hr_ne : Real.sqrt (A * (A + B)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc 2 * Real.pi * (((A + B) ^ 2 - 1) / (A * (A + B)) * Real.sqrt (A * (A + B))) / 4
          = 2 * Real.pi *
              (((A + B) ^ 2 - 1) / (Real.sqrt (A * (A + B)) * Real.sqrt (A * (A + B))) *
                Real.sqrt (A * (A + B))) / 4 := by rw [hsq_rt]
        _ = 2 * Real.pi * (((A + B) ^ 2 - 1) / 4) / Real.sqrt (A * (A + B)) := by
            field_simp [hr_ne]

/-- Equating the harmonic `α`-cycle integral to `2π ω (n + 1/2)` reproduces Callot's quantization
condition `(A + B)² - 1 = 2 ω √(A(A + B)) (2n + 1)` identically (`main.tex:555`). -/
theorem rsjHarmonicAlpha_eq_callot {A B ω : ℝ} (hpos : 0 < A * (A + B)) (hAB : 1 < A + B)
    (n : ℕ) :
    2 * Real.pi * |rsjPotentialZero A B 0| / Real.sqrt (A * (A + B)) =
        2 * Real.pi * ω * ((n : ℝ) + 1 / 2) ↔
      (A + B) ^ 2 - 1 = 2 * ω * Real.sqrt (A * (A + B)) * (2 * (n : ℝ) + 1) := by
  have hV0 : |rsjPotentialZero A B 0| = ((A + B) ^ 2 - 1) / 4 := by
    rw [rsjPotentialZero_apply, Real.cos_zero, mul_one, add_comm B A,
      abs_of_neg (by nlinarith : (1 - (A + B) ^ 2) / 4 < 0)]
    ring
  have hr_ne : Real.sqrt (A * (A + B)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hV0]
  constructor <;> intro h
  · have h1 := congrArg (· * (4 * Real.sqrt (A * (A + B))) / (2 * Real.pi)) h
    field_simp [hr_ne, hpi] at h1
    linarith
  · field_simp [hr_ne]
    linarith

/-! ### 2. Two-period monodromy closure (`§5`, `tab:ducks-hybrid`) -/

/-- At the band center `tr M = 0` (`tab:ducks-hybrid`, "duck that never jumps"), any unimodular
`2 × 2` monodromy matrix satisfies `M² = -I`, hence closes only after two periods. -/
theorem rsjMonodromy_sq_eq_neg_one_of_trace_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (htr : M.trace = 0) : M ^ 2 = -1 := by
  ext i j
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, neg_zero]
  · linear_combination M 0 0 * htr - hdet
  · linear_combination htr * M 0 1
  · linear_combination htr * M 1 0
  · linear_combination M 1 1 * htr - hdet

/-! ### 3. DDP connection matrix and exact trace formula (`§5.1`, `app:ddp`) -/

/-- DDP transfer amplitude `c(γ) = e^γ + e^{-γ} / 4`. -/
def ddpC (γ : ℝ) : ℝ := Real.exp γ + Real.exp (-γ) / 4

/-- DDP transfer amplitude `s(γ) = e^γ - e^{-γ} / 4`. -/
def ddpS (γ : ℝ) : ℝ := Real.exp γ - Real.exp (-γ) / 4

/-- Unfolding definition of `ddpC`. -/
theorem ddpC_def : ddpC = fun γ ↦ Real.exp γ + Real.exp (-γ) / 4 := by
  unfold ddpC; rfl

/-- Unfolding definition of `ddpS`. -/
theorem ddpS_def : ddpS = fun γ ↦ Real.exp γ - Real.exp (-γ) / 4 := by
  unfold ddpS; rfl

/-- Pointwise evaluation of `ddpC`. -/
@[simp] theorem ddpC_apply (γ : ℝ) : ddpC γ = Real.exp γ + Real.exp (-γ) / 4 := by
  unfold ddpC; rfl

/-- Pointwise evaluation of `ddpS`. -/
@[simp] theorem ddpS_apply (γ : ℝ) : ddpS γ = Real.exp γ - Real.exp (-γ) / 4 := by
  unfold ddpS; rfl

/-- Fundamental hyperbolic identity `c(γ)² - s(γ)² = 1` (`main.tex:1045`). -/
theorem ddpC_sq_sub_ddpS_sq (γ : ℝ) : ddpC γ ^ 2 - ddpS γ ^ 2 = 1 := by
  simp only [ddpC_apply, ddpS_apply]
  have hexp : Real.exp γ * Real.exp (-γ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- Large-barrier expansion `2 s(γ)² = 2 e^{2γ} - 1 + e^{-2γ} / 8`. -/
theorem ddpS_sq_asymptotic (γ : ℝ) :
    2 * ddpS γ ^ 2 = 2 * Real.exp (2 * γ) - 1 + Real.exp (-2 * γ) / 8 := by
  simp only [ddpS_apply]
  have h1 : Real.exp γ ^ 2 = Real.exp (2 * γ) := by
    rw [sq, ← Real.exp_add, two_mul]
  have h2 : Real.exp (-γ) ^ 2 = Real.exp (-2 * γ) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp γ * Real.exp (-γ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- Airy turning-point barrier connection matrix `H_γ` (`main.tex:1043`). -/
def ddpConnectionMat (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (ddpC γ : ℂ)
    else if i = 0 then -Complex.I * (ddpS γ : ℂ)
    else Complex.I * (ddpS γ : ℂ)

/-- Unfolding definition of `ddpConnectionMat`. -/
theorem ddpConnectionMat_def :
    ddpConnectionMat = fun γ ↦ Matrix.of fun i j ↦
      if i = j then (ddpC γ : ℂ)
      else if i = 0 then -Complex.I * (ddpS γ : ℂ)
      else Complex.I * (ddpS γ : ℂ) := by
  unfold ddpConnectionMat; rfl

/-- Diagonal well phase-propagation matrix `R(θ) = diag(e^{iθ}, e^{-iθ})`. -/
def ddpPhaseMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Complex.exp (Complex.I * (θ : ℂ))
    else if i = 1 ∧ j = 1 then Complex.exp (-Complex.I * (θ : ℂ))
    else 0

/-- Unfolding definition of `ddpPhaseMat`. -/
theorem ddpPhaseMat_def :
    ddpPhaseMat = fun (θ : ℝ) ↦ Matrix.of fun (i j : Fin 2) ↦
      if i = 0 ∧ j = 0 then Complex.exp (Complex.I * (θ : ℂ))
      else if i = 1 ∧ j = 1 then Complex.exp (-Complex.I * (θ : ℂ))
      else 0 := by
  unfold ddpPhaseMat; rfl

/-- Airy WKB monodromy matrix `M_A = H_γ R(θ₁) H_γ R(-θ₂)` (`main.tex:1039`). -/
def ddpMonodromy (γ θ₁ θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ddpConnectionMat γ * ddpPhaseMat θ₁ * ddpConnectionMat γ * ddpPhaseMat (-θ₂)

/-- Unfolding definition of `ddpMonodromy`. -/
theorem ddpMonodromy_def :
    ddpMonodromy = fun γ θ₁ θ₂ ↦
      ddpConnectionMat γ * ddpPhaseMat θ₁ * ddpConnectionMat γ * ddpPhaseMat (-θ₂) := by
  unfold ddpMonodromy; rfl

@[simp] theorem ddpConnectionMat_det (γ : ℝ) : (ddpConnectionMat γ).det = 1 := by
  unfold ddpConnectionMat
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hdet : (ddpC γ : ℂ) * (ddpC γ : ℂ) -
      -Complex.I * (ddpS γ : ℂ) * (Complex.I * (ddpS γ : ℂ)) =
      ((ddpC γ ^ 2 - ddpS γ ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (ddpS γ : ℂ) ^ 2 * Complex.I_mul_I
  rw [hdet, ddpC_sq_sub_ddpS_sq, Complex.ofReal_one]

@[simp] theorem ddpPhaseMat_det (θ : ℝ) : (ddpPhaseMat θ).det = 1 := by
  unfold ddpPhaseMat
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.of_apply, and_self, ↓reduceIte, zero_ne_one, and_false,
    one_ne_zero, ← Complex.exp_add]
  simp

@[simp] theorem ddpMonodromy_det (γ θ₁ θ₂ : ℝ) : (ddpMonodromy γ θ₁ θ₂).det = 1 := by
  unfold ddpMonodromy
  simp only [Matrix.det_mul, ddpConnectionMat_det, ddpPhaseMat_det, mul_one]

/-- Exact DDP Hill discriminant formula (`eq:RSJ-2FP-discriminant`, `main.tex:1048`):
`tr(H_γ R(θ₁) H_γ R(-θ₂)) / 2 = cos(θ₁ - θ₂) + 2 s(γ)² cos θ₁ cos θ₂`. -/
theorem ddpMonodromy_half_trace (γ θ₁ θ₂ : ℝ) :
    (ddpMonodromy γ θ₁ θ₂).trace / 2 =
      ((Real.cos (θ₁ - θ₂) + 2 * ddpS γ ^ 2 * Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) := by
  unfold ddpMonodromy ddpConnectionMat ddpPhaseMat
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, ↓reduceIte,
    zero_ne_one, one_ne_zero, and_self, and_false, and_true, mul_zero, add_zero, zero_add]
  set e1 := Complex.exp (Complex.I * (θ₁ : ℂ))
  set e1' := Complex.exp (-Complex.I * (θ₁ : ℂ))
  set e2 := Complex.exp (Complex.I * (-θ₂ : ℂ))
  set e2' := Complex.exp (-Complex.I * (-θ₂ : ℂ))
  have hc2 : (ddpC γ : ℂ) ^ 2 = (ddpS γ : ℂ) ^ 2 + 1 := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) (ddpC_sq_sub_ddpS_sq γ)
    push_cast at this
    linear_combination this
  have hcos1 : Complex.cos (θ₁ : ℂ) = (e1 + e1') / 2 := by
    rw [Complex.cos]
    simp only [e1, e1']
    congr 1; ring_nf
  have hcos2 : Complex.cos (θ₂ : ℂ) = (e2 + e2') / 2 := by
    rw [← Complex.cos_neg (θ₂ : ℂ), Complex.cos]
    simp only [e2, e2']
    congr 1; ring_nf
  have hcosd : Complex.cos ((θ₁ : ℂ) - (θ₂ : ℂ)) = (e1 * e2 + e1' * e2') / 2 := by
    rw [Complex.cos]
    simp only [e1, e1', e2, e2', ← Complex.exp_add]
    congr 2
    · congr 1; ring
    · congr 1; ring
  have htr : ((ddpC γ : ℂ) * e1 * (ddpC γ : ℂ) +
        -Complex.I * (ddpS γ : ℂ) * e1' * (Complex.I * (ddpS γ : ℂ))) * e2 +
      (Complex.I * (ddpS γ : ℂ) * e1 * (-Complex.I * (ddpS γ : ℂ)) +
        (ddpC γ : ℂ) * e1' * (ddpC γ : ℂ)) * e2' =
      (ddpC γ : ℂ) ^ 2 * (e1 * e2 + e1' * e2') +
        (ddpS γ : ℂ) ^ 2 * (e1' * e2 + e1 * e2') := by
    linear_combination (-(ddpS γ : ℂ) ^ 2 * (e1' * e2 + e1 * e2')) * Complex.I_mul_I
  push_cast
  rw [htr, hcos1, hcos2, hcosd, hc2]
  ring

/-- Dropping the Maslov/gauge `U`-sign flip replaces `R(-θ₂)` with `R(θ₂)`, turning `cos(θ₁ - θ₂)`
into `cos(θ₁ + θ₂)` (`main.tex:1050`). -/
theorem ddpMonodromy_noGauge_half_trace (γ θ₁ θ₂ : ℝ) :
    (ddpConnectionMat γ * ddpPhaseMat θ₁ * ddpConnectionMat γ * ddpPhaseMat θ₂).trace / 2 =
      ((Real.cos (θ₁ + θ₂) + 2 * ddpS γ ^ 2 * Real.cos θ₁ * Real.cos θ₂ : ℝ) : ℂ) := by
  have h := ddpMonodromy_half_trace γ θ₁ (-θ₂)
  unfold ddpMonodromy at h
  simpa [sub_neg_eq_add, Real.cos_neg] using h

/-- Large-barrier asymptotic ratio `2 s(γ)² / (2 e^{2γ}) → 1` as `γ → +∞` (`main.tex:670, 1050`). -/
theorem ddpS_sq_tendsto :
    Filter.Tendsto (fun γ : ℝ ↦ 2 * ddpS γ ^ 2 / (2 * Real.exp (2 * γ)))
      Filter.atTop (nhds 1) := by
  have hrew : (fun γ : ℝ ↦ 2 * ddpS γ ^ 2 / (2 * Real.exp (2 * γ))) =
      fun γ ↦ 1 - Real.exp (-2 * γ) / 2 + Real.exp (-4 * γ) / 16 := by
    ext γ
    rw [ddpS_sq_asymptotic]
    have hpos : Real.exp (2 * γ) ≠ 0 := Real.exp_ne_zero _
    have hexp1 : Real.exp (-2 * γ) / Real.exp (2 * γ) = Real.exp (-4 * γ) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    calc (2 * Real.exp (2 * γ) - 1 + Real.exp (-2 * γ) / 8) / (2 * Real.exp (2 * γ))
        = 1 - (Real.exp (2 * γ))⁻¹ / 2 + (Real.exp (-2 * γ) / Real.exp (2 * γ)) / 16 := by
          field_simp [hpos]
          ring
      _ = 1 - Real.exp (-2 * γ) / 2 + Real.exp (-4 * γ) / 16 := by
          rw [← Real.exp_neg, hexp1, show -(2 * γ) = -2 * γ by ring]
  rw [hrew]
  have ht2 : Filter.Tendsto (fun γ : ℝ ↦ Real.exp (-2 * γ) / 2) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun γ : ℝ ↦ -2 * γ) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const (2 : ℝ)
  have ht4 : Filter.Tendsto (fun γ : ℝ ↦ Real.exp (-4 * γ) / 16) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun γ : ℝ ↦ -4 * γ) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).div_const (16 : ℝ)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht2).add ht4

/-! ### 4. All-orders WKB recursion and Schwarzian invariant (`§5.2`) -/

/-- Recursive formal series coefficients `Φ_n` for `ω Φ' = f₊ Φ² - f₋` (`main.tex:705`). -/
noncomputable def rsjWKBPhiRec (fPlus Φ₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  match n with
  | 0 => Φ₀
  | n + 1 => fun τ ↦
    (deriv (rsjWKBPhiRec fPlus Φ₀ n) τ -
      fPlus τ * ∑ k ∈ (Finset.Icc 1 n).attach,
        rsjWKBPhiRec fPlus Φ₀ k.1 τ * rsjWKBPhiRec fPlus Φ₀ (n + 1 - k.1) τ) /
      (2 * fPlus τ * Φ₀ τ)
termination_by n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2
  · have hk1 := (Finset.mem_Icc.mp k.2).1; omega

/-- Recursive formal series coefficients `μ_n` for instantaneous Floquet exponent
`μ = 2 f₊ Φ` (`main.tex:709`). -/
noncomputable def rsjWKBMuRec (fPlus μ₀ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  match n with
  | 0 => μ₀
  | n + 1 => fun τ ↦
    (fPlus τ / μ₀ τ) * deriv (fun t ↦ rsjWKBMuRec fPlus μ₀ n t / fPlus t) τ -
      (1 / (2 * μ₀ τ)) * ∑ k ∈ (Finset.Icc 1 n).attach,
        rsjWKBMuRec fPlus μ₀ k.1 τ * rsjWKBMuRec fPlus μ₀ (n + 1 - k.1) τ
termination_by n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2
  · have hk1 := (Finset.mem_Icc.mp k.2).1; omega

theorem rsjWKBMuRec_zero (fPlus μ₀ : ℝ → ℝ) : rsjWKBMuRec fPlus μ₀ 0 = μ₀ := by
  simp [rsjWKBMuRec]

theorem rsjWKBPhiRec_zero (fPlus Φ₀ : ℝ → ℝ) : rsjWKBPhiRec fPlus Φ₀ 0 = Φ₀ := by
  simp [rsjWKBPhiRec]

theorem rsjWKBPhiRec_succ (fPlus Φ₀ : ℝ → ℝ) (n : ℕ) (τ : ℝ) :
    rsjWKBPhiRec fPlus Φ₀ (n + 1) τ =
      (deriv (rsjWKBPhiRec fPlus Φ₀ n) τ -
        fPlus τ * ∑ k ∈ Finset.Icc 1 n,
          rsjWKBPhiRec fPlus Φ₀ k τ * rsjWKBPhiRec fPlus Φ₀ (n + 1 - k) τ) /
        (2 * fPlus τ * Φ₀ τ) := by
  conv_lhs => rw [rsjWKBPhiRec]; dsimp only
  congr 3
  exact Finset.sum_attach (Finset.Icc 1 n) fun k ↦
    rsjWKBPhiRec fPlus Φ₀ k τ * rsjWKBPhiRec fPlus Φ₀ (n + 1 - k) τ

theorem rsjWKBMuRec_succ (fPlus μ₀ : ℝ → ℝ) (n : ℕ) (τ : ℝ) :
    rsjWKBMuRec fPlus μ₀ (n + 1) τ =
      (fPlus τ / μ₀ τ) * deriv (fun t ↦ rsjWKBMuRec fPlus μ₀ n t / fPlus t) τ -
        (1 / (2 * μ₀ τ)) * ∑ k ∈ Finset.Icc 1 n,
          rsjWKBMuRec fPlus μ₀ k τ * rsjWKBMuRec fPlus μ₀ (n + 1 - k) τ := by
  conv_lhs => rw [rsjWKBMuRec]; dsimp only
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 n) fun k ↦
    rsjWKBMuRec fPlus μ₀ k τ * rsjWKBMuRec fPlus μ₀ (n + 1 - k) τ

/-- Exact first-order WKB correction `μ₁ = μ₀'/μ₀ - f₊'/f₊`. -/
theorem rsjWKBMuRec_one {fPlus μ₀ : ℝ → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ fPlus τ) (hf0 : fPlus τ ≠ 0)
    (hμ : DifferentiableAt ℝ μ₀ τ) (hμ0 : μ₀ τ ≠ 0) :
    rsjWKBMuRec fPlus μ₀ 1 τ = deriv μ₀ τ / μ₀ τ - deriv fPlus τ / fPlus τ := by
  rw [rsjWKBMuRec_succ]
  simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
    sub_zero, rsjWKBMuRec_zero]
  have hd : HasDerivAt (fun t ↦ μ₀ t / fPlus t)
      ((deriv μ₀ τ * fPlus τ - μ₀ τ * deriv fPlus τ) / fPlus τ ^ 2) τ :=
    hμ.hasDerivAt.div hf.hasDerivAt hf0
  rw [hd.deriv]
  field_simp [hf0, hμ0]

private lemma deriv_div_sq_helper {g : ℝ → ℝ} {τ : ℝ} (hg : ContDiffAt ℝ 2 g τ) (hg0 : g τ ≠ 0) :
    HasDerivAt (fun t ↦ deriv g t / g t)
      (iteratedDeriv 2 g τ / g τ - (deriv g τ / g τ) ^ 2) τ := by
  have hd1 : DifferentiableAt ℝ g τ := hg.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv g) τ :=
    ((hg.fderiv_right le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have h := (hd2.hasDerivAt).div (hd1.hasDerivAt) hg0
  refine h.congr_deriv ?_
  rw [show deriv (deriv g) τ = iteratedDeriv 2 g τ by simp [iteratedDeriv_succ]]
  field_simp [hg0]

private lemma iteratedDeriv_antideriv {F g : ℝ → ℝ} {τ : ℝ}
    (hF : ∀ᶠ t in nhds τ, HasDerivAt F (g t) t) :
    deriv F τ = g τ ∧ iteratedDeriv 2 F τ = deriv g τ ∧
      iteratedDeriv 3 F τ = iteratedDeriv 2 g τ := by
  have heq : deriv F =ᶠ[nhds τ] g := hF.mono fun _ ht ↦ ht.deriv
  refine ⟨heq.self_of_nhds, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact heq.deriv_eq
  · rw [iteratedDeriv_succ']
    exact heq.iteratedDeriv_eq 2

/-- Second-order WKB / Schwarzian identity (`§5.2`, `main.tex:713`):
`μ₂ = μ₀⁻¹ (S(∫ μ₀) - S(∫ f₊))`. -/
theorem rsjWKBMuRec_two_schwarzian {fPlus μ₀ Ff Fμ : ℝ → ℝ} {τ : ℝ}
    (hf : ContDiffAt ℝ 3 fPlus τ) (hf0 : ∀ᶠ t in nhds τ, fPlus t ≠ 0)
    (hμ : ContDiffAt ℝ 3 μ₀ τ) (hμ0 : ∀ᶠ t in nhds τ, μ₀ t ≠ 0)
    (hFf : ∀ᶠ t in nhds τ, HasDerivAt Ff (fPlus t) t)
    (hFμ : ∀ᶠ t in nhds τ, HasDerivAt Fμ (μ₀ t) t) :
    rsjWKBMuRec fPlus μ₀ 2 τ =
      (Dynamics.schwarzian Fμ τ - Dynamics.schwarzian Ff τ) / μ₀ τ := by
  have hfτ : fPlus τ ≠ 0 := hf0.self_of_nhds
  have hμτ : μ₀ τ ≠ 0 := hμ0.self_of_nhds
  have hfev : ∀ᶠ t in nhds τ,
      rsjWKBMuRec fPlus μ₀ 1 t = deriv μ₀ t / μ₀ t - deriv fPlus t / fPlus t := by
    have hfd : ∀ᶠ t in nhds τ, DifferentiableAt ℝ fPlus t :=
      (hf.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
    have hμd : ∀ᶠ t in nhds τ, DifferentiableAt ℝ μ₀ t :=
      (hμ.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
    filter_upwards [hf0, hμ0, hfd, hμd] with t hft hμt hfd_t hμd_t
    exact rsjWKBMuRec_one hfd_t hft hμd_t hμt
  have hmu1_val : rsjWKBMuRec fPlus μ₀ 1 τ = deriv μ₀ τ / μ₀ τ - deriv fPlus τ / fPlus τ :=
    hfev.self_of_nhds
  have hmu1_deriv : HasDerivAt (fun t ↦ rsjWKBMuRec fPlus μ₀ 1 t)
      ((iteratedDeriv 2 μ₀ τ / μ₀ τ - (deriv μ₀ τ / μ₀ τ) ^ 2) -
        (iteratedDeriv 2 fPlus τ / fPlus τ - (deriv fPlus τ / fPlus τ) ^ 2)) τ := by
    have h1 := deriv_div_sq_helper (hμ.of_le (by norm_num)) hμτ
    have h2 := deriv_div_sq_helper (hf.of_le (by norm_num)) hfτ
    exact (h1.sub h2).congr_of_eventuallyEq hfev
  have hf_deriv : HasDerivAt fPlus (deriv fPlus τ) τ :=
    (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdiv_deriv : HasDerivAt (fun t ↦ rsjWKBMuRec fPlus μ₀ 1 t / fPlus t)
      ((((iteratedDeriv 2 μ₀ τ / μ₀ τ - (deriv μ₀ τ / μ₀ τ) ^ 2) -
          (iteratedDeriv 2 fPlus τ / fPlus τ - (deriv fPlus τ / fPlus τ) ^ 2)) * fPlus τ -
        rsjWKBMuRec fPlus μ₀ 1 τ * deriv fPlus τ) / fPlus τ ^ 2) τ :=
    hmu1_deriv.div hf_deriv hfτ
  rw [rsjWKBMuRec_succ]
  have hsum1 : ∑ k ∈ Finset.Icc 1 1,
      rsjWKBMuRec fPlus μ₀ k τ * rsjWKBMuRec fPlus μ₀ (1 + 1 - k) τ =
      rsjWKBMuRec fPlus μ₀ 1 τ ^ 2 := by
    simp [Finset.Icc_self, sq]
  rw [hsum1, hdiv_deriv.deriv, hmu1_val]
  obtain ⟨hFf1, hFf2, hFf3⟩ := iteratedDeriv_antideriv hFf
  obtain ⟨hFμ1, hFμ2, hFμ3⟩ := iteratedDeriv_antideriv hFμ
  rw [Dynamics.schwarzian_def, Dynamics.schwarzian_def,
    hFf1, hFf2, hFf3, hFμ1, hFμ2, hFμ3]
  field_simp [hfτ, hμτ]
  ring

/-- Exact branch-sign parity alternation (`main.tex:715`): flipping `μ₀ ↦ -μ₀` multiplies `μ_n`
by `(-1) ^ (n + 1)`, so odd orders `μ_{2k+1}` are even in `μ₀` and even orders `μ_{2k}` are odd. -/
theorem rsjWKBMuRec_parity (fPlus μ₀ : ℝ → ℝ) :
    ∀ n : ℕ, ∀ τ : ℝ, rsjWKBMuRec fPlus (-μ₀) n τ = (-1) ^ (n + 1) * rsjWKBMuRec fPlus μ₀ n τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro τ
      simp [rsjWKBMuRec_zero]
    | succ m =>
      intro τ
      rw [rsjWKBMuRec_succ, rsjWKBMuRec_succ]
      have hfun : (fun t ↦ rsjWKBMuRec fPlus (-μ₀) m t / fPlus t) =
          fun t ↦ (-1 : ℝ) ^ (m + 1) * (rsjWKBMuRec fPlus μ₀ m t / fPlus t) := by
        ext t
        rw [ih m (Nat.lt_succ_self m) t]
        ring
      rw [hfun, deriv_const_mul_field']
      have hsum : ∑ k ∈ Finset.Icc 1 m,
          rsjWKBMuRec fPlus (-μ₀) k τ * rsjWKBMuRec fPlus (-μ₀) (m + 1 - k) τ =
          (-1 : ℝ) ^ (m + 3) * ∑ k ∈ Finset.Icc 1 m,
            rsjWKBMuRec fPlus μ₀ k τ * rsjWKBMuRec fPlus μ₀ (m + 1 - k) τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        rw [ih k (Nat.lt_succ_of_le hkm) τ, ih (m + 1 - k) (by omega) τ]
        have hpow : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (m + 1 - k + 1) = (-1 : ℝ) ^ (m + 3) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (rsjWKBMuRec fPlus μ₀ k τ * rsjWKBMuRec fPlus μ₀ (m + 1 - k) τ) * hpow
      rw [hsum, Pi.neg_apply, show (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) by
        rw [pow_succ]; ring, show (-1 : ℝ) ^ (m + 3) = (-1 : ℝ) ^ (m + 1) by
        rw [show m + 3 = m + 1 + 2 by omega, pow_add]; ring]
      field_simp
      ring

/-- Compatibility `μ_n = 2 f₊ Φ_n` between the `μ` and `Φ` all-orders WKB recursions. -/
theorem rsjWKBMu_eq_two_mul_fPlus_mul_Phi {fPlus Φ₀ : ℝ → ℝ}
    (hf0 : ∀ τ : ℝ, fPlus τ ≠ 0) (n : ℕ) (τ : ℝ) :
    rsjWKBMuRec fPlus (fun t ↦ 2 * fPlus t * Φ₀ t) n τ =
      2 * fPlus τ * rsjWKBPhiRec fPlus Φ₀ n τ := by
  revert τ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ
    cases n with
    | zero =>
      simp [rsjWKBMuRec_zero, rsjWKBPhiRec_zero]
    | succ m =>
      rw [rsjWKBMuRec_succ, rsjWKBPhiRec_succ]
      have hdiv : (fun t ↦ rsjWKBMuRec fPlus (fun s ↦ 2 * fPlus s * Φ₀ s) m t / fPlus t) =
          fun t ↦ 2 * rsjWKBPhiRec fPlus Φ₀ m t := by
        ext t
        rw [ih m (Nat.lt_succ_self m) t]
        field_simp [hf0 t]
      rw [hdiv, deriv_const_mul_field']
      have hsum : ∑ k ∈ Finset.Icc 1 m,
          rsjWKBMuRec fPlus (fun t ↦ 2 * fPlus t * Φ₀ t) k τ *
            rsjWKBMuRec fPlus (fun t ↦ 2 * fPlus t * Φ₀ t) (m + 1 - k) τ =
          4 * fPlus τ ^ 2 * ∑ k ∈ Finset.Icc 1 m,
            rsjWKBPhiRec fPlus Φ₀ k τ * rsjWKBPhiRec fPlus Φ₀ (m + 1 - k) τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        rw [ih k (Nat.lt_succ_of_le hkm) τ, ih (m + 1 - k) (by omega) τ]
        ring
      rw [hsum]
      field_simp [hf0 τ]
      ring

/-- First-order WKB correction as an exact logarithmic derivative (`μ₁ = (log(μ₀ / f₊))'`), so its
closed-period integral vanishes (`main.tex:715`). -/
theorem rsjWKBMuRec_one_eq_deriv_log {fPlus μ₀ : ℝ → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ fPlus τ) (hf0 : fPlus τ ≠ 0)
    (hμ : DifferentiableAt ℝ μ₀ τ) (hμ0 : μ₀ τ ≠ 0) :
    rsjWKBMuRec fPlus μ₀ 1 τ = deriv (fun t ↦ Real.log (μ₀ t / fPlus t)) τ := by
  rw [rsjWKBMuRec_one hf hf0 hμ hμ0]
  have hd : HasDerivAt (fun t ↦ μ₀ t / fPlus t)
      ((deriv μ₀ τ * fPlus τ - μ₀ τ * deriv fPlus τ) / fPlus τ ^ 2) τ :=
    (hμ.hasDerivAt.div hf.hasDerivAt hf0)
  have hlog : HasDerivAt (fun t ↦ Real.log (μ₀ t / fPlus t))
      (((deriv μ₀ τ * fPlus τ - μ₀ τ * deriv fPlus τ) / fPlus τ ^ 2) / (μ₀ τ / fPlus τ)) τ :=
    (hd.log (div_ne_zero hμ0 hf0))
  rw [hlog.deriv]
  field_simp [hf0, hμ0]

/-- For any two solutions `Φ⁺, Φ⁻` of the RSJ Riccati equation `ω Φ' = f₊ Φ² - f₋`, the mean
Floquet exponent `(μ⁺ + μ⁻) / 2` with `μ^{±} = 2 f₊ Φ^{±}` is an exact logarithmic derivative
`ω (Φ⁺ - Φ⁻)' / (Φ⁺ - Φ⁻)`, explaining why all odd-order WKB terms integrate to zero on closed
cycles (`main.tex:715`). -/
theorem rsjWKB_riccati_sum_log_deriv {A B ω : ℝ} {Φp Φm : ℝ → ℝ} {τ : ℝ}
    (hp : HasDerivAt Φp (rsjRiccatiRHS A B (Φp τ) τ / ω) τ)
    (hm : HasDerivAt Φm (rsjRiccatiRHS A B (Φm τ) τ / ω) τ)
    (hω : ω ≠ 0) (hne : Φp τ ≠ Φm τ) :
    (2 * rsjFPlus A B τ * Φp τ + 2 * rsjFPlus A B τ * Φm τ) / 2 =
      ω * deriv (fun t ↦ Φp t - Φm t) τ / (Φp τ - Φm τ) := by
  have hd : HasDerivAt (fun t ↦ Φp t - Φm t)
      ((rsjRiccatiRHS A B (Φp τ) τ - rsjRiccatiRHS A B (Φm τ) τ) / ω) τ := by
    exact (hp.sub hm).congr_deriv (by ring)
  rw [hd.deriv, rsjRiccatiRHS_def]
  dsimp only
  have hdiff : Φp τ - Φm τ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hω, hdiff]
  ring

end Papers.arxiv_2608_00579

end
