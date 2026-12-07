module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjit Singh, Radhika, "Exact self similar
   solutions for nonlinear coupled heat elastic wave systems with temperature dependent material
   properties", arXiv:2607.02534, https://arxiv.org/abs/2607.02534v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02534.SimilarityReductions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential `X^(1)` Outer Asymptotic Similarity Solutions

This module formalizes the first part of Section 5 of Manjit Singh and Radhika (`arXiv:2607.02534`),
covering the exponential-class `X^(1)` logarithmic ansatz and leading-order outer asymptotic
similarity profiles:

1. **Specialized ODE system Eq. (91)–(92)** (`SpecializedOdeX1`) and its
   parameter mismatch against the Section 4 `RedOdeX1` reduction at `p = q = 1`.
2. **Logarithmic ansatz `F(s) = a ln s`**: algebraic-differential reduction (Eq. (93)–(94)),
   scaling balance `a = 2` (Eq. (95)–(96)), and
   first-order Euler reduction at `α = 1` (Eq. (97)).
3. **Explicit solution Eq. (98)** (`expX1OuterG`), far-field decay iff `σ < 1`,
   exact non-vanishing residual of Eq. (95) at `σ = 1/2`, outer profile reconstruction
   Eq. (99), and the `ν`-independence of the elastic equation (`ν = 1, 2`).

## Main declarations

* `Papers.arxiv_2607_02534.SpecializedOdeX1`, `specializedOdeX1_def`, `specializedOdeX1_iff`.
* `Papers.arxiv_2607_02534.specializedOdeX1_vs_redOdeX1_param_mismatch`,
  `specializedOdeX1_log_ansatz_iff`, `specializedOdeX1_a2_iff`, `specializedOdeX1_a2_alpha1_iff`.
* `Papers.arxiv_2607_02534.expX1OuterG`, `expX1OuterG_solves_ode3`, `expX1OuterG_tendsto_zero`,
  `expX1OuterG_at_one_tendsto`, `expX1OuterG_not_solves_ode1_all`, `expX1_outer_profiles`,
  `expX1OuterG_shifted_ode2_iff`, `expX1_outer_radial_diffusion_const`,
  `expX1_conclusion_u_mismatch`.

## Source correspondence

* `main.tex` (`arXiv:2607.02534`, Section 5):
  - Eq. (91)–(92): `SpecializedOdeX1`.
  - Eq. (93)–(97), Eq. (98), Eq. (99):
    `specializedOdeX1_log_ansatz_iff`, `expX1OuterG`, `expX1OuterG_solves_ode3`,
    `expX1OuterG_tendsto_zero`, `expX1OuterG_not_solves_ode1_all`, `expX1_outer_profiles`,
    `expX1OuterG_shifted_ode2_iff`, `expX1_outer_radial_diffusion_const`.

## Formalization Notes

* At `main.tex:1436-1463`, `p = q = 1` gives `α = 1/2`, `δ = 3/2`, `σ = 3/2`, and `r = -2/3` in
  `RedOdeX1`, whereas Eq. (91)–(92) set `r = 1`, `δ = 0` and treat
  `(α, σ)` as free parameters (`specializedOdeX1_vs_redOdeX1_param_mismatch`).
* In Eq. (98), `σ ≠ -1` is implicitly required alongside `σ ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_02534

open Filter Set Topology

/-! ### 1. Exponential `X^(1)` Logarithmic Ansatz and Outer Similarity Solutions -/
section ExpX1Outer

/-- Specialized reduced ODE system Eq. (91)–(92) studied in Section 5
of `main.tex` with `β = γ = ρ = K₀ = E₀ = C₀ = 1`, `ν = 1`, `r = 1`, `δ = 0`, and parameters
`(α, σ)`. -/
def SpecializedOdeX1 (α σ : ℝ) (F G : ℝ → ℝ) (s : ℝ) : Prop :=
  Real.exp (F s) * (-α * s * deriv F s) =
    s⁻¹ * deriv (fun y ↦ y * Real.exp (F y) * deriv F y) s +
      σ * G s - α * s * deriv G s ∧
  σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
      α ^ 2 * s ^ 2 * deriv (deriv G) s =
    deriv (fun y ↦ Real.exp (F y) * deriv G y) s + deriv F s

theorem specializedOdeX1_def (α σ : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    SpecializedOdeX1 α σ F G s ↔
      (Real.exp (F s) * (-α * s * deriv F s) =
        s⁻¹ * deriv (fun y ↦ y * Real.exp (F y) * deriv F y) s +
          σ * G s - α * s * deriv G s ∧
      σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s =
        deriv (fun y ↦ Real.exp (F y) * deriv G y) s + deriv F s) := Iff.rfl

theorem specializedOdeX1_iff (α σ : ℝ) (F G : ℝ → ℝ) (s : ℝ) :
    SpecializedOdeX1 α σ F G s ↔
      (Real.exp (F s) * (-α * s * deriv F s) =
        s⁻¹ * deriv (fun y ↦ y * Real.exp (F y) * deriv F y) s +
          σ * G s - α * s * deriv G s ∧
      σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s =
        deriv (fun y ↦ Real.exp (F y) * deriv G y) s + deriv F s) := Iff.rfl

/-- At `p = q = 1` (`C₀ = K₀ = E₀ = ν = γ = ρ = β = 1`), the Section 4 `RedOdeX1` formulas give
`(α, δ, σ, r) = (1 / 2, 3 / 2, 3 / 2, -2 / 3)`, differing from `main.tex:1439-1440` (`r = 1`,
`δ = 0`, `α = 1`, `σ = 1 / 2`). -/
theorem specializedOdeX1_vs_redOdeX1_param_mismatch :
    let p : ℝ := 1
    let q : ℝ := 1
    (2 * q - p) / (p + q) = (1 / 2 : ℝ) ∧
    3 / (p + q) = (3 / 2 : ℝ) ∧
    3 * p / (p + q) = (3 / 2 : ℝ) ∧
    (2 * q - 4 * p) / 3 = (-2 / 3 : ℝ) ∧
    ((3 / (p + q) : ℝ) ≠ 0 ∧ ((2 * q - 4 * p) / 3 : ℝ) ≠ 1) := by
  norm_num

private lemma hasDerivAt_mul_log_const {a y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x ↦ a * Real.log x) (a / y) y := by
  have h := (Real.hasDerivAt_log hy.ne').const_mul a
  refine h.congr_deriv ?_; ring

private lemma exp_mul_log_eq_rpow {a y : ℝ} (hy : 0 < y) :
    Real.exp (a * Real.log y) = y ^ a := by
  rw [Real.rpow_def_of_pos hy, mul_comm]

/-- Equivalence between `SpecializedOdeX1 α σ (fun y ↦ a * Real.log y) G s` and the
algebraic-differential system Eq. (93)–(94) for `0 < s`. -/
theorem specializedOdeX1_log_ansatz_iff {a α σ s : ℝ} {G : ℝ → ℝ} (hs : 0 < s)
    (hG2 : DifferentiableAt ℝ (deriv G) s) :
    SpecializedOdeX1 α σ (fun y ↦ a * Real.log y) G s ↔
      (-α * a * s ^ a = a ^ 2 * s ^ (a - 2) + σ * G s - α * s * deriv G s ∧
      σ * (σ - 1) * G s - α * s * (2 * σ - α - 1) * deriv G s +
          α ^ 2 * s ^ 2 * deriv (deriv G) s =
        a * s ^ (a - 1) * deriv G s + s ^ a * deriv (deriv G) s + a / s) := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hF_deriv : deriv (fun y ↦ a * Real.log y) s = a / s :=
    (hasDerivAt_mul_log_const hs).deriv
  have hF_exp : Real.exp (a * Real.log s) = s ^ a := exp_mul_log_eq_rpow hs
  have hflux1 :
      deriv (fun y ↦ y * Real.exp (a * Real.log y) * deriv (fun x ↦ a * Real.log x) y) s =
        a ^ 2 * s ^ (a - 1) := by
    have hev : (fun y ↦ y * Real.exp (a * Real.log y) *
          deriv (fun x ↦ a * Real.log x) y) =ᶠ[nhds s]
        fun y ↦ a * y ^ a := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [exp_mul_log_eq_rpow hy, (hasDerivAt_mul_log_const hy).deriv]
      have hy_ne : y ≠ 0 := hy.ne'
      field_simp [hy_ne]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun y ↦ a * y ^ a) (a * (a * s ^ (a - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs_ne)).const_mul a
    rw [hd.deriv]; ring
  have hflux2 :
      deriv (fun y ↦ Real.exp (a * Real.log y) * deriv G y) s =
        a * s ^ (a - 1) * deriv G s + s ^ a * deriv (deriv G) s := by
    have hev : (fun y ↦ Real.exp (a * Real.log y) * deriv G y) =ᶠ[nhds s]
        fun y ↦ y ^ a * deriv G y := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [exp_mul_log_eq_rpow hy]
    rw [hev.deriv_eq]
    have hd := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hs_ne)).mul hG2.hasDerivAt
    exact hd.deriv
  have hpow2 : s⁻¹ * (a ^ 2 * s ^ (a - 1)) = a ^ 2 * s ^ (a - 2) := by
    have hs1 : s ^ (a - 2) = s ^ (a - 1) * s⁻¹ := by
      rw [show a - 2 = (a - 1) - 1 by ring, Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
    rw [hs1]; ring
  rw [specializedOdeX1_iff, hF_exp, hF_deriv, hflux1, hflux2, hpow2]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · calc -α * a * s ^ a = s ^ a * (-α * s * (a / s)) := by field_simp [hs_ne]
      _ = _ := h1
  · linarith
  · calc s ^ a * (-α * s * (a / s)) = -α * a * s ^ a := by field_simp [hs_ne]
      _ = _ := h1
  · linarith

/-- Specialization of Eq. (93)–(94) at `a = 2`
(Eq. (95)–(96)). -/
theorem specializedOdeX1_a2_iff {α σ s : ℝ} {G : ℝ → ℝ} (hs : 0 < s)
    (hG2 : DifferentiableAt ℝ (deriv G) s) :
    SpecializedOdeX1 α σ (fun y ↦ 2 * Real.log y) G s ↔
      (-2 * α * s ^ 2 = 4 + σ * G s - α * s * deriv G s ∧
      (α ^ 2 - 1) * s ^ 2 * deriv (deriv G) s -
          (α * (2 * σ - α - 1) + 2) * s * deriv G s + σ * (σ - 1) * G s = 2 / s) := by
  rw [specializedOdeX1_log_ansatz_iff hs hG2]
  rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one,
    show (2 : ℝ) - 2 = 0 by ring, Real.rpow_zero]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> linarith

/-- At `a = 2`, `α = 1`, and `σ ≠ 0`, the second ODE Eq. (96) reduces to the
first-order linear Euler equation Eq. (97): `-2 * s * G' + (σ - 1) * G = 2 / (σ * s)`. -/
theorem specializedOdeX1_a2_alpha1_iff {σ s : ℝ} {G : ℝ → ℝ} (hσ : σ ≠ 0) (hs : 0 < s)
    (hG2 : DifferentiableAt ℝ (deriv G) s) :
    SpecializedOdeX1 1 σ (fun y ↦ 2 * Real.log y) G s ↔
      (-2 * s ^ 2 = 4 + σ * G s - s * deriv G s ∧
      -2 * s * deriv G s + (σ - 1) * G s = 2 / (σ * s)) := by
  rw [specializedOdeX1_a2_iff hs hG2]
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨by linarith, ?_⟩
    have hmul : σ * (-2 * s * deriv G s + (σ - 1) * G s) = 2 / s := by linarith
    have hdiv := congrArg (· / σ) hmul
    rw [mul_div_cancel_left₀ _ hσ] at hdiv
    rw [hdiv, div_div, mul_comm s σ]
  · refine ⟨by linarith, ?_⟩
    have hmul := congrArg (σ * ·) h2
    have hσs : σ * (2 / (σ * s)) = 2 / s := by field_simp [hσ, hs.ne']
    rw [hσs] at hmul; linarith

/-- Explicit general solution Eq. (98) of Eq. (97):
`G(s) = 2 / (σ * (σ + 1)) * s⁻¹ + C₁ * s ^ ((σ - 1) / 2)`. -/
@[expose] def expX1OuterG (σ C₁ s : ℝ) : ℝ :=
  2 / (σ * (σ + 1)) * s⁻¹ + C₁ * s ^ ((σ - 1) / 2)

@[simp] theorem expX1OuterG_apply (σ C₁ s : ℝ) :
    expX1OuterG σ C₁ s = 2 / (σ * (σ + 1)) * s⁻¹ + C₁ * s ^ ((σ - 1) / 2) := rfl

theorem hasDerivAt_expX1OuterG {σ C₁ s : ℝ} (hs : 0 < s) :
    HasDerivAt (expX1OuterG σ C₁)
      (-(2 / (σ * (σ + 1))) * s⁻¹ ^ 2 +
        C₁ * (((σ - 1) / 2) * s ^ ((σ - 1) / 2 - 1))) s := by
  have h1 : HasDerivAt (fun y ↦ 2 / (σ * (σ + 1)) * y⁻¹)
      (2 / (σ * (σ + 1)) * (-(s ^ 2)⁻¹)) s :=
    (hasDerivAt_inv hs.ne').const_mul _
  have h2 : HasDerivAt (fun y ↦ C₁ * y ^ ((σ - 1) / 2))
      (C₁ * (((σ - 1) / 2) * s ^ ((σ - 1) / 2 - 1))) s :=
    (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul C₁
  refine (h1.add h2).congr_deriv ?_; simp [inv_pow]

theorem differentiableAt_expX1OuterG {σ C₁ s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (expX1OuterG σ C₁) s :=
  (hasDerivAt_expX1OuterG hs).differentiableAt

/-- For `σ ≠ 0`, `σ + 1 ≠ 0`, and `0 < s`, `expX1OuterG σ C₁` satisfies the first-order
reduced ODE Eq. (97) and the second-order reduced ODE Eq. (92) at `α = 1`,
`F(s) = 2 * Real.log s`. -/
theorem expX1OuterG_solves_ode3 {σ C₁ s : ℝ} (hσ : σ ≠ 0) (hσ1 : σ + 1 ≠ 0) (hs : 0 < s) :
    -2 * s * deriv (expX1OuterG σ C₁) s + (σ - 1) * expX1OuterG σ C₁ s = 2 / (σ * s) ∧
    σ * (σ - 1) * expX1OuterG σ C₁ s - (2 * σ - 2) * s * deriv (expX1OuterG σ C₁) s +
        s ^ 2 * deriv (deriv (expX1OuterG σ C₁)) s =
      deriv (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG σ C₁) y) s + 2 / s := by
  have hd : ∀ {y : ℝ}, 0 < y → deriv (expX1OuterG σ C₁) y =
      -(2 / (σ * (σ + 1))) * y⁻¹ ^ 2 + C₁ * (((σ - 1) / 2) * y ^ ((σ - 1) / 2 - 1)) :=
    fun hy ↦ (hasDerivAt_expX1OuterG hy).deriv
  have hode3 : -2 * s * deriv (expX1OuterG σ C₁) s +
      (σ - 1) * expX1OuterG σ C₁ s = 2 / (σ * s) := by
    rw [hd hs, expX1OuterG_apply]
    have hs_pow : s * s ^ ((σ - 1) / 2 - 1) = s ^ ((σ - 1) / 2) := by
      have h1 : s ^ ((σ - 1) / 2 - 1) = s ^ ((σ - 1) / 2) / s := by
        rw [Real.rpow_sub hs, Real.rpow_one]
      rw [h1]; field_simp [hs.ne']
    have hs_inv : s * s⁻¹ ^ 2 = s⁻¹ := by field_simp [hs.ne']
    calc -2 * s * (-(2 / (σ * (σ + 1))) * s⁻¹ ^ 2 +
            C₁ * (((σ - 1) / 2) * s ^ ((σ - 1) / 2 - 1))) +
          (σ - 1) * (2 / (σ * (σ + 1)) * s⁻¹ + C₁ * s ^ ((σ - 1) / 2))
        = 4 / (σ * (σ + 1)) * (s * s⁻¹ ^ 2) +
            (σ - 1) * 2 / (σ * (σ + 1)) * s⁻¹ -
            C₁ * (σ - 1) * (s * s ^ ((σ - 1) / 2 - 1)) +
            (σ - 1) * C₁ * s ^ ((σ - 1) / 2) := by ring
      _ = _ := by rw [hs_inv, hs_pow]; field_simp [hσ, hσ1, hs.ne']; ring
  have hd2_diff : DifferentiableAt ℝ (deriv (expX1OuterG σ C₁)) s := by
    have hev : deriv (expX1OuterG σ C₁) =ᶠ[nhds s] fun y ↦
        -(2 / (σ * (σ + 1))) * y ^ (-2 : ℝ) +
          C₁ * ((σ - 1) / 2) * y ^ ((σ - 1) / 2 - 1) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [hd hy, inv_pow, ← Real.rpow_two, ← Real.rpow_neg hy.le]; ring
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).differentiableAt).const_mul _).add
      (((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).differentiableAt).const_mul _)
  have hflux : deriv (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG σ C₁) y) s =
      2 * s * deriv (expX1OuterG σ C₁) s + s ^ 2 * deriv (deriv (expX1OuterG σ C₁)) s := by
    have hev : (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG σ C₁) y) =ᶠ[nhds s]
        fun y ↦ y ^ 2 * deriv (expX1OuterG σ C₁) y := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [exp_mul_log_eq_rpow hy, Real.rpow_two]
    rw [hev.deriv_eq]
    have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (hpow2.mul hd2_diff.hasDerivAt).deriv
  refine ⟨hode3, ?_⟩
  rw [hflux]
  have hmul : σ * (-2 * s * deriv (expX1OuterG σ C₁) s + (σ - 1) * expX1OuterG σ C₁ s) = 2 / s :=
    by rw [hode3]; field_simp [hσ, hs.ne']
  linarith

/-- Decay at infinity (`G(s) → 0` as `s → ∞`) holds whenever `σ < 1` (regardless of `C₁`),
and fails when `σ = 1` and `C₁ ≠ 0`. -/
theorem expX1OuterG_tendsto_zero {σ C₁ : ℝ} (hσ : σ < 1) :
    Tendsto (expX1OuterG σ C₁) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ 2 / (σ * (σ + 1)) * s⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 / (σ * (σ + 1)))
  have h2 : Tendsto (fun s : ℝ ↦ C₁ * s ^ ((σ - 1) / 2)) atTop (𝓝 0) := by
    have hp : Tendsto (fun s : ℝ ↦ s ^ (-((σ - 1) / 2))) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hinv : Tendsto (fun s : ℝ ↦ (s ^ (-((σ - 1) / 2)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hp
    have hev : (fun s : ℝ ↦ (s ^ (-((σ - 1) / 2)))⁻¹) =ᶠ[atTop] fun s ↦ s ^ ((σ - 1) / 2) := by
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [← Real.rpow_neg hs.le, neg_neg]
    simpa using (hinv.congr' hev).const_mul C₁
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ rfl

theorem expX1OuterG_at_one_tendsto {C₁ : ℝ} :
    Tendsto (expX1OuterG 1 C₁) atTop (𝓝 C₁) := by
  have hev : expX1OuterG 1 C₁ =ᶠ[atTop] fun s : ℝ ↦ s⁻¹ + C₁ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
    simp [expX1OuterG]; ring
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add tendsto_const_nhds

/-- At `α = 1` and `σ = 1 / 2`, no integration constant `C₁` makes `expX1OuterG (1 / 2) C₁` solve
Eq. (95) identically on `(0, ∞)`, demonstrating that Eq. (99) is a
leading-order outer asymptotic similarity profile rather than an exact solution. -/
theorem expX1OuterG_not_solves_ode1_all (C₁ : ℝ) :
    ¬ ∀ s : ℝ, 0 < s →
      -2 * s ^ 2 = 4 + (1 / 2 : ℝ) * expX1OuterG (1 / 2) C₁ s -
        s * deriv (expX1OuterG (1 / 2) C₁) s := by
  intro hall
  have heval : ∀ {s : ℝ}, 0 < s →
      -2 * s ^ 2 = 4 + 4 * s⁻¹ + (3 * C₁ / 4) * s ^ (-(1 / 4 : ℝ)) := by
    intro s hs
    have hd := (hasDerivAt_expX1OuterG (σ := (1 / 2 : ℝ)) (C₁ := C₁) hs).deriv
    have h := hall s hs
    rw [hd, expX1OuterG_apply] at h
    have hs_pow : s * s ^ ((1 / 2 - 1) / 2 - 1 : ℝ) = s ^ (-(1 / 4 : ℝ)) := by
      have hexp : ((1 / 2 - 1) / 2 - 1 : ℝ) = -(1 / 4 : ℝ) - 1 := by norm_num
      rw [hexp, Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']
    have hs_pow2 : s ^ ((1 / 2 - 1) / 2 : ℝ) = s ^ (-(1 / 4 : ℝ)) := by norm_num
    have hlin : -2 * s ^ 2 = 4 + 1 / 2 * (2 / (1 / 2 * (1 / 2 + 1)) * s⁻¹ +
        C₁ * s ^ ((1 / 2 - 1) / 2 : ℝ)) - s * (-(2 / (1 / 2 * (1 / 2 + 1))) * s⁻¹ ^ 2) -
        C₁ * ((1 / 2 - 1) / 2) * (s * s ^ ((1 / 2 - 1) / 2 - 1 : ℝ)) := by
      linear_combination h
    rw [hs_pow, hs_pow2] at hlin
    calc -2 * s ^ 2 = 4 + 1 / 2 * (2 / (1 / 2 * (1 / 2 + 1)) * s⁻¹ +
            C₁ * s ^ (-(1 / 4 : ℝ))) - s * (-(2 / (1 / 2 * (1 / 2 + 1))) * s⁻¹ ^ 2) -
            C₁ * ((1 / 2 - 1) / 2) * s ^ (-(1 / 4 : ℝ)) := hlin
      _ = 4 + 4 * s⁻¹ + (3 * C₁ / 4) * s ^ (-(1 / 4 : ℝ)) := by
          field_simp [hs.ne']; ring
  have h1 := heval (by norm_num : (0 : ℝ) < 1)
  have h16 := heval (by norm_num : (0 : ℝ) < 16)
  have h16pow : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Real.one_rpow] at h1
  rw [h16pow] at h16
  linarith

/-- For general radial parameter `ν` (covering both cylindrical `ν = 1` and spherical `ν = 2`),
the radial diffusion operator `s ^ (-ν) * (s ^ ν * e ^ (2 ln s) * (2 ln s)')'` reduces to the
subdominant constant `2 * (ν + 1)` (while the elastic equation Eq. (92) is completely
independent of `ν`). -/
theorem expX1_outer_radial_diffusion_const {ν s : ℝ} (hs : 0 < s) :
    s ^ (-ν) * deriv (fun y ↦ y ^ ν * Real.exp (2 * Real.log y) *
      deriv (fun x ↦ 2 * Real.log x) y) s = 2 * (ν + 1) := by
  have hev : (fun y ↦ y ^ ν * Real.exp (2 * Real.log y) *
        deriv (fun x ↦ 2 * Real.log x) y) =ᶠ[nhds s]
      fun y ↦ 2 * y ^ (ν + 1) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [exp_mul_log_eq_rpow hy, (hasDerivAt_mul_log_const hy).deriv, Real.rpow_two,
      Real.rpow_add hy, Real.rpow_one]
    have hy_ne : y ≠ 0 := hy.ne'
    field_simp [hy_ne]
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun y ↦ 2 * y ^ (ν + 1)) (2 * ((ν + 1) * s ^ ν)) s := by
    have hp := (Real.hasDerivAt_rpow_const (p := ν + 1) (Or.inl hs.ne')).const_mul 2
    rwa [add_sub_cancel_right] at hp
  rw [hd.deriv]
  have hpow : s ^ (-ν) * s ^ ν = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  calc s ^ (-ν) * (2 * ((ν + 1) * s ^ ν)) = 2 * (ν + 1) * (s ^ (-ν) * s ^ ν) := by ring
    _ = 2 * (ν + 1) := by rw [hpow, mul_one]

/-- Outer profile formulas Eq. (99) at `α = 1`, `σ = 1 / 2`, `C₁ = 0`:
`F(s) = 2 ln s + F₀` and `G(s) = 8 / (3 s)` reconstruct
`u(z, t) = 2 ln z - 2 ln t + F₀` and `w(z, t) = (8 / 3) * t ^ (3 / 2) / z` for `0 < z, 0 < t`,
and `(2 ln s, expX1OuterG (1 / 2) 0)` solves Eq. (92) identically on `(0, ∞)`. -/
theorem expX1_outer_profiles {F₀ z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    let s := z * t ^ (-1 : ℝ)
    2 * Real.log s + F₀ = 2 * Real.log z - 2 * Real.log t + F₀ ∧
    t ^ (1 / 2 : ℝ) * expX1OuterG (1 / 2) 0 s = (8 / 3 : ℝ) * t ^ (3 / 2 : ℝ) / z ∧
    ((1 / 2 : ℝ) * (1 / 2 - 1) * expX1OuterG (1 / 2) 0 s -
        (2 * (1 / 2) - 2) * s * deriv (expX1OuterG (1 / 2) 0) s +
        s ^ 2 * deriv (deriv (expX1OuterG (1 / 2) 0)) s =
      deriv (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG (1 / 2) 0) y) s +
        2 / s) := by
  intro s
  have hs_pos : 0 < s := mul_pos hz (Real.rpow_pos_of_pos ht (-1))
  have hs_eq : s = z / t := by simp [s, Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨?_, ?_, (expX1OuterG_solves_ode3 (by norm_num) (by norm_num) hs_pos).2⟩
  · rw [hs_eq, Real.log_div hz.ne' ht.ne']; ring
  · rw [expX1OuterG_apply, hs_eq, zero_mul, add_zero]
    have htp : t ^ (1 / 2 : ℝ) * t = t ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add ht, Real.rpow_one]
    have hcoeff : (2 / ((1 / 2 : ℝ) * (1 / 2 + 1))) = 8 / 3 := by norm_num
    rw [hcoeff, inv_div]
    calc t ^ (1 / 2 : ℝ) * (8 / 3 * (t / z))
        = (8 / 3 : ℝ) * (t ^ (1 / 2 : ℝ) * t) / z := by ring
      _ = (8 / 3 : ℝ) * t ^ (3 / 2 : ℝ) / z := by rw [htp]

/-- For `σ = 1 / 2`, `α = 1`, `F(s) = 2 * Real.log s + F₀`, and
`G(s) = expX1OuterG (1 / 2) C₁ s = 8 / (3 s) + C₁ s ^ (-1 / 4)` (`0 < s`), the elastic
reduced ODE Eq. (92) holds iff `F₀ = 0 ∨ C₁ = 0`. Thus retaining a nonzero shift `F₀` with
`C₁ ≠ 0` (`main.tex:1598`) fails Eq. (92), whereas setting `C₁ = 0` (`main.tex:1603`) restores
Eq. (92) for any shift `F₀`. -/
theorem expX1OuterG_shifted_ode2_iff {F₀ C₁ s : ℝ} (hs : 0 < s) :
    ((1 / 2 : ℝ) * (1 / 2 - 1) * expX1OuterG (1 / 2) C₁ s -
        1 * s * (2 * (1 / 2) - 1 - 1) * deriv (expX1OuterG (1 / 2) C₁) s +
        1 ^ 2 * s ^ 2 * deriv (deriv (expX1OuterG (1 / 2) C₁)) s =
      deriv (fun y ↦ Real.exp (2 * Real.log y + F₀) * deriv (expX1OuterG (1 / 2) C₁) y) s +
        deriv (fun y ↦ 2 * Real.log y + F₀) s) ↔
      F₀ = 0 ∨ C₁ = 0 := by
  have hode := (expX1OuterG_solves_ode3 (σ := (1 / 2 : ℝ)) (C₁ := C₁)
    (by norm_num) (by norm_num) hs).2
  have hflux_has : HasDerivAt
      (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG (1 / 2) C₁) y)
      (-(3 * C₁ / 16) * s ^ (-(1 / 4 : ℝ))) s := by
    have hev : (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG (1 / 2) C₁) y) =ᶠ[nhds s]
        fun y ↦ -(8 / 3 : ℝ) - (C₁ / 4) * y ^ (3 / 4 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [exp_mul_log_eq_rpow hy, Real.rpow_two,
        (hasDerivAt_expX1OuterG (σ := (1 / 2 : ℝ)) (C₁ := C₁) hy).deriv]
      have hy_ne : y ≠ 0 := hy.ne'
      have hterm1 : y ^ 2 * (-(2 / ((1 / 2 : ℝ) * (1 / 2 + 1))) * y⁻¹ ^ 2) = -(8 / 3 : ℝ) := by
        field_simp [hy_ne]; norm_num
      have hy_pow : y ^ 2 * y ^ (((1 / 2 : ℝ) - 1) / 2 - 1) = y ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hy]; congr 1; norm_num
      calc y ^ 2 * (-(2 / ((1 / 2 : ℝ) * (1 / 2 + 1))) * y⁻¹ ^ 2 +
              C₁ * (((1 / 2 - 1) / 2) * y ^ (((1 / 2 : ℝ) - 1) / 2 - 1)))
          = y ^ 2 * (-(2 / ((1 / 2 : ℝ) * (1 / 2 + 1))) * y⁻¹ ^ 2) +
              C₁ * ((1 / 2 - 1) / 2) * (y ^ 2 * y ^ (((1 / 2 : ℝ) - 1) / 2 - 1)) := by ring
        _ = -(8 / 3 : ℝ) - (C₁ / 4) * y ^ (3 / 4 : ℝ) := by rw [hterm1, hy_pow]; ring
    have hd : HasDerivAt (fun y : ℝ ↦ -(8 / 3 : ℝ) - (C₁ / 4) * y ^ (3 / 4 : ℝ))
        (0 - (C₁ / 4) * ((3 / 4 : ℝ) * s ^ (3 / 4 - 1 : ℝ))) s :=
      (hasDerivAt_const s _).sub
        ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (C₁ / 4))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [show (3 / 4 - 1 : ℝ) = -(1 / 4 : ℝ) by norm_num]; ring
  have hflux0 : deriv (fun y ↦ Real.exp (2 * Real.log y) * deriv (expX1OuterG (1 / 2) C₁) y) s =
      -(3 * C₁ / 16) * s ^ (-(1 / 4 : ℝ)) := hflux_has.deriv
  have hfluxF0 :
      deriv (fun y ↦ Real.exp (2 * Real.log y + F₀) * deriv (expX1OuterG (1 / 2) C₁) y) s =
        Real.exp F₀ * (-(3 * C₁ / 16) * s ^ (-(1 / 4 : ℝ))) := by
    have hfn : (fun y ↦ Real.exp (2 * Real.log y + F₀) * deriv (expX1OuterG (1 / 2) C₁) y) =
        fun y ↦ Real.exp F₀ * (Real.exp (2 * Real.log y) * deriv (expX1OuterG (1 / 2) C₁) y) := by
      ext y; rw [Real.exp_add]; ring
    rw [hfn]
    exact (hflux_has.const_mul (Real.exp F₀)).deriv
  have hdF : deriv (fun y ↦ 2 * Real.log y + F₀) s = 2 / s :=
    ((hasDerivAt_mul_log_const hs).add_const F₀).deriv
  have hlhs_eq :
      (1 / 2 : ℝ) * (1 / 2 - 1) * expX1OuterG (1 / 2) C₁ s -
          1 * s * (2 * (1 / 2) - 1 - 1) * deriv (expX1OuterG (1 / 2) C₁) s +
          1 ^ 2 * s ^ 2 * deriv (deriv (expX1OuterG (1 / 2) C₁)) s =
        -(3 * C₁ / 16) * s ^ (-(1 / 4 : ℝ)) + 2 / s := by
    have heq :
        (1 / 2 : ℝ) * (1 / 2 - 1) * expX1OuterG (1 / 2) C₁ s -
            1 * s * (2 * (1 / 2) - 1 - 1) * deriv (expX1OuterG (1 / 2) C₁) s +
            1 ^ 2 * s ^ 2 * deriv (deriv (expX1OuterG (1 / 2) C₁)) s =
          (1 / 2 : ℝ) * (1 / 2 - 1) * expX1OuterG (1 / 2) C₁ s -
            (2 * (1 / 2) - 2) * s * deriv (expX1OuterG (1 / 2) C₁) s +
            s ^ 2 * deriv (deriv (expX1OuterG (1 / 2) C₁)) s := by ring
    rw [heq, hode, hflux0]
  rw [hlhs_eq, hfluxF0, hdF]
  have hs_pow_pos : 0 < s ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hs _
  constructor
  · intro h
    have hmul : (Real.exp F₀ - 1) * C₁ * s ^ (-(1 / 4 : ℝ)) = 0 := by
      linear_combination (16 / 3 : ℝ) * h
    have hzero : (Real.exp F₀ - 1) * C₁ = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hs_pow_pos.ne'
    rcases mul_eq_zero.mp hzero with hexp | hC1
    · left; exact Real.exp_injective (by linarith [Real.exp_zero] : Real.exp F₀ = Real.exp 0)
    · right; exact hC1
  · rintro (rfl | rfl)
    · rw [Real.exp_zero, one_mul]
    · ring

/-- In Section 7 (`main.tex:2084`), the exponential outer thermal profile is printed as
`2 ln (z / t) - 2 t² / z²` instead of `2 ln z - 2 ln t + F₀` (Eq. (99)): the two
agree at `(z, t)` with `0 < z, 0 < t` iff `F₀ = -2 * t ^ 2 / z ^ 2` (so they disagree as
constant-shift profiles on `{z > 0, t > 0}`). -/
theorem expX1_conclusion_u_mismatch {F₀ z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    2 * Real.log (z / t) - 2 * t ^ 2 / z ^ 2 = 2 * Real.log z - 2 * Real.log t + F₀ ↔
      F₀ = -2 * t ^ 2 / z ^ 2 := by
  rw [Real.log_div hz.ne' ht.ne']
  have hlhs : 2 * (Real.log z - Real.log t) - 2 * t ^ 2 / z ^ 2 =
      2 * Real.log z - 2 * Real.log t + (-2 * t ^ 2 / z ^ 2) := by ring
  rw [hlhs]
  constructor
  · intro h; exact (add_left_cancel h).symm
  · intro h; rw [h]

end ExpX1Outer

end Papers.arxiv_2607_02534
