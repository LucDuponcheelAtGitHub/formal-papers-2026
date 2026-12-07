module

/- Source paper attribution (adapted work):
   Adapted from Luisa Estrada, Sasha Glendinning, Andrew Nugent
   (https://arxiv.org/abs/2601.07619); copyright (c) 2026 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md. -/

public import Papers.arxiv_2601_07619.NetworkControl

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Macroscopic Leaders–Followers Fokker–Planck Mean-Opinion Dynamics

Formalization of the macroscopic coupled Fokker–Planck PDE weak solution, steady-state
characterization, and asymptotic mean-opinion convergence (`Tendsto ... atTop (𝓝 x_d)`) under
`φ ≡ 1` from Section 2.3 of Luisa Estrada, Sasha Glendinning, and Andrew Nugent,
*Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation*
(`arXiv:2601.07619v1`, `Manuscript.tex`, lines 255–279).

## Main declarations

- `Papers.arxiv_2601_07619.lfDensityMean`, `Papers.arxiv_2601_07619.lfDensityMean_mem_Icc`,
  `Papers.arxiv_2601_07619.lfControlDriftRestoring`,
  `Papers.arxiv_2601_07619.IsWeakLFFokkerPlanckSol`,
  `Papers.arxiv_2601_07619.IsWeakLFFokkerPlanckSolLiteral`,
  `Papers.arxiv_2601_07619.IsWeakLFFokkerPlanckSolLiteralOn`
- `Papers.arxiv_2601_07619.isWeakLFFokkerPlanckSol_const_one_mean_deriv`
- `Papers.arxiv_2601_07619.lf_macroscopic_steadyState_iff`,
  `Papers.arxiv_2601_07619.isWeakLFFokkerPlanckSol_const_one_steadyState_eq`,
  `Papers.arxiv_2601_07619.lf_steadyState_nonunique_of_psi_zero`
- `Papers.arxiv_2601_07619.lf_macroscopic_means_tendsto_target`,
  `Papers.arxiv_2601_07619.isWeakLFFokkerPlanckSol_const_one_tendsto_target`
- `Papers.arxiv_2601_07619.isWeakLFFokkerPlanckSol_witness`
- `Papers.arxiv_2601_07619.isWeakLFFokkerPlanckSolLiteral_const_one_mean_deriv`,
  `Papers.arxiv_2601_07619.isWeakLFFokkerPlanckSolLiteral_const_one_mean_eq_of_gamma_zero`,
  `Papers.arxiv_2601_07619.not_isWeakLFFokkerPlanckSolLiteral_const_one_of_mean_ne`,
  `Papers.arxiv_2601_07619.lf_literal_controlDrift_diverges_counterexample`

## Formalization Notes

1. **Literal drift sign (`Manuscript.tex`, lines 269 & 274)**: Pairing `+\partial_{\tilde{x}}` in
   line 269 with `lfControlDrift` (`\mathcal{H}`, line 274) gives `IsWeakLFFokkerPlanckSolLiteral`
   with induced mean-opinion ODE `m_L' = +(4ρ/(κ c_L))(ψ(m_L - x_d) + γ(m_L - m_F))`
   (`isWeakLFFokkerPlanckSolLiteral_const_one_mean_deriv`). Consequently, no global nonnegative
   density weak solution exists on `[-1, 1] × [0, ∞)` whenever `γ = 0`, `ρ, c_L, κ, ψ > 0`, and
   `m_L(0) ≠ x_d` (`not_isWeakLFFokkerPlanckSolLiteral_const_one_of_mean_ne`), and on finite
   horizons `[0, T]` an explicit nonnegative density solution on `[-1, 1]` with `ψ = γ = 1/2`
   drives `m_L(t)` strictly away from `x_d` (`lf_literal_controlDrift_diverges_counterexample`).
   Using the restoring sign `lfControlDriftRestoring` (`-\mathcal{H}`, matching line 276 and
   Section 4 of Albi–Pareschi–Zanella 2014), any weak solution `IsWeakLFFokkerPlanckSol` under
   `φ ≡ 1` with `ρ, c_{FL}, c_L, κ, ψ > 0` and `γ ≥ 0` has unique steady state `(m_F, m_L) =
   (x_d, x_d)` and satisfies `m_F(t), m_L(t) → x_d` as `t → +∞`.
2. **Positivity of `ρ` and `ψ`**: `Manuscript.tex` (lines 255, 258) states only `ρ, ψ, γ ≥ 0`
   with `ψ + γ = 1`, whereas uniqueness and convergence to `x_d` require `0 < ρ` and `0 < ψ`
   (`lf_steadyState_nonunique_of_psi_zero`).
-/

public section

namespace Papers.arxiv_2601_07619

open Filter MeasureTheory Real Set
open scoped Topology

section MacroscopicLeadersFollowers

/-- Macroscopic mean opinion `mass⁻¹ * ∫_{-1}^1 x * μ(x) dx` on `[-1, 1]`. -/
@[expose] noncomputable def lfDensityMean (mass : ℝ) (μ : ℝ → ℝ) : ℝ :=
  mass⁻¹ * ∫ x in (-1 : ℝ)..1, x * μ x

theorem lfDensityMean_def (mass : ℝ) (μ : ℝ → ℝ) :
    lfDensityMean mass μ = mass⁻¹ * ∫ x in (-1 : ℝ)..1, x * μ x := rfl

private lemma intervalIntegrable_id_mul' {μ : ℝ → ℝ}
    (hμ : IntervalIntegrable μ volume (-1) 1) :
    IntervalIntegrable (fun x ↦ x * μ x) volume (-1) 1 :=
  hμ.continuousOn_mul (by fun_prop)

/-- Any nonnegative integrable density on `[-1, 1]` with positive mass `ρ > 0` has
macroscopic mean opinion in `[-1, 1]`. -/
theorem lfDensityMean_mem_Icc {ρ : ℝ} {μ : ℝ → ℝ} (hρ : 0 < ρ)
    (hnn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μ x)
    (hmass : (∫ x in (-1 : ℝ)..1, μ x) = ρ)
    (hint : IntervalIntegrable μ volume (-1) 1) :
    lfDensityMean ρ μ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hint_neg : IntervalIntegrable (fun x ↦ -μ x) volume (-1) 1 := hint.neg
  have hint_id : IntervalIntegrable (fun x ↦ x * μ x) volume (-1) 1 :=
    intervalIntegrable_id_mul' hint
  have hlo : (∫ x in (-1 : ℝ)..1, -μ x) ≤ ∫ x in (-1 : ℝ)..1, x * μ x := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_neg hint_id fun x hx ↦ ?_
    nlinarith [hx.1, hnn x hx]
  have hhi : (∫ x in (-1 : ℝ)..1, x * μ x) ≤ ∫ x in (-1 : ℝ)..1, μ x := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_id hint fun x hx ↦ ?_
    nlinarith [hx.2, hnn x hx]
  rw [intervalIntegral.integral_neg, hmass] at hlo
  rw [hmass] at hhi
  rw [lfDensityMean_def]
  constructor
  · calc (-1 : ℝ) = ρ⁻¹ * (-ρ) := by field_simp [hρ.ne']
      _ ≤ ρ⁻¹ * ∫ x in (-1 : ℝ)..1, x * μ x := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hρ.le)
  · calc ρ⁻¹ * ∫ x in (-1 : ℝ)..1, x * μ x ≤ ρ⁻¹ * ρ :=
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hρ.le)
      _ = 1 := by field_simp [hρ.ne']

/-- Restoring macroscopic leader control drift:
`(2ψ / κ) (2 x_d - x_L - m_L) + (2γ / κ) (2 m_F - x_L - m_L)`. -/
@[expose] noncomputable def lfControlDriftRestoring (ψ γ κ x_d mF mL xL : ℝ) : ℝ :=
  (2 * ψ / κ) * (2 * x_d - xL - mL) + (2 * γ / κ) * (2 * mF - xL - mL)

theorem lfControlDriftRestoring_def (ψ γ κ x_d mF mL xL : ℝ) :
    lfControlDriftRestoring ψ γ κ x_d mF mL xL =
      (2 * ψ / κ) * (2 * x_d - xL - mL) + (2 * γ / κ) * (2 * mF - xL - mL) := rfl

theorem lfControlDriftRestoring_eq_neg (ψ γ κ x_d mF mL xL : ℝ) :
    lfControlDriftRestoring ψ γ κ x_d mF mL xL = -lfControlDrift ψ γ κ x_d mF mL xL := by
  rw [lfControlDriftRestoring_def, lfControlDrift_def]; ring

theorem lfControlDrift_eq_restoring_neg (ψ γ κ x_d mF mL xL : ℝ) :
    lfControlDrift ψ γ κ x_d mF mL xL = lfControlDriftRestoring (-ψ) (-γ) κ x_d mF mL xL := by
  rw [lfControlDrift_def, lfControlDriftRestoring_def]; ring

/-- Weak zero-flux solution predicate on `[-1, 1] × [0, ∞)` for the coupled macroscopic
leaders–followers Fokker–Planck PDEs (`Manuscript.tex`, lines 267–276, with restoring control
drift `lfControlDriftRestoring`). -/
@[expose] def IsWeakLFFokkerPlanckSol (φ D : ℝ → ℝ) (ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ)
    (μF μL : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0,
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t) ∧
    (∫ x in (-1 : ℝ)..1, μF x t) = 1 ∧
    IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t) ∧
    (∫ x in (-1 : ℝ)..1, μL x t) = ρ ∧
    IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1) ∧
  (∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ →
    ∀ t ≥ 0,
      let mF := lfDensityMean 1 (fun x ↦ μF x t)
      let mL := lfDensityMean ρ (fun x ↦ μL x t)
      HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μF x s)
        ((∫ x in (-1 : ℝ)..1, deriv θ x *
            ((1 / cF) * lfInteractionDrift φ (fun y ↦ μF y t) x +
             (1 / cFL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μF x t) +
          (sigmaSq / 2) * (1 / cT + ρ / cFL) *
            ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μF x t)
        (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μL x s)
        ((∫ x in (-1 : ℝ)..1, deriv θ x *
            ((ρ / cL) * lfControlDriftRestoring ψ γ κ x_d mF mL x +
             (1 / cL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μL x t) +
          (sigmaSq / 2) * (ρ / cL) *
            ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μL x t)
        (Set.Ici 0) t)

theorem isWeakLFFokkerPlanckSol_def (φ D : ℝ → ℝ) (ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ)
    (μF μL : ℝ → ℝ → ℝ) :
    IsWeakLFFokkerPlanckSol φ D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL =
      ((∀ t ≥ 0,
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t) ∧
        (∫ x in (-1 : ℝ)..1, μF x t) = 1 ∧
        IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1 ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t) ∧
        (∫ x in (-1 : ℝ)..1, μL x t) = ρ ∧
        IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ →
        ∀ t ≥ 0,
          let mF := lfDensityMean 1 (fun x ↦ μF x t)
          let mL := lfDensityMean ρ (fun x ↦ μL x t)
          HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μF x s)
            ((∫ x in (-1 : ℝ)..1, deriv θ x *
                ((1 / cF) * lfInteractionDrift φ (fun y ↦ μF y t) x +
                 (1 / cFL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μF x t) +
              (sigmaSq / 2) * (1 / cT + ρ / cFL) *
                ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μF x t)
            (Set.Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μL x s)
            ((∫ x in (-1 : ℝ)..1, deriv θ x *
                ((ρ / cL) * lfControlDriftRestoring ψ γ κ x_d mF mL x +
                 (1 / cL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μL x t) +
              (sigmaSq / 2) * (ρ / cL) *
                ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μL x t)
            (Set.Ici 0) t)) := rfl

private lemma intervalIntegrable_id_mul {μ : ℝ → ℝ}
    (hμ : IntervalIntegrable μ volume (-1) 1) :
    IntervalIntegrable (fun x ↦ x * μ x) volume (-1) 1 :=
  hμ.continuousOn_mul (by fun_prop)

private lemma integral_interactionDrift_self_zero {μ : ℝ → ℝ} {mass : ℝ}
    (h0 : IntervalIntegrable μ volume (-1) 1) (hmass : (∫ x in (-1 : ℝ)..1, μ x) = mass) :
    (∫ x in (-1 : ℝ)..1, lfInteractionDrift (fun _ ↦ 1) μ x * μ x) = 0 := by
  have h1 := intervalIntegrable_id_mul h0
  have hfn : (fun x ↦ lfInteractionDrift (fun _ ↦ 1) μ x * μ x) =
      fun x ↦ (∫ y in (-1 : ℝ)..1, y * μ y) * μ x - mass * (x * μ x) := by
    ext x; rw [lfInteractionDrift_const_one h0 h1 x, hmass]; ring
  rw [hfn, intervalIntegral.integral_sub (h0.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmass]; ring

private lemma integral_interactionDrift_cross {μ₁ μ₂ : ℝ → ℝ} {m₁ m₂ : ℝ}
    (h0₁ : IntervalIntegrable μ₁ volume (-1) 1) (h0₂ : IntervalIntegrable μ₂ volume (-1) 1)
    (hm₁ : (∫ x in (-1 : ℝ)..1, μ₁ x) = m₁) (hm₂ : (∫ x in (-1 : ℝ)..1, μ₂ x) = m₂) :
    (∫ x in (-1 : ℝ)..1, lfInteractionDrift (fun _ ↦ 1) μ₂ x * μ₁ x) =
      m₁ * (∫ y in (-1 : ℝ)..1, y * μ₂ y) - m₂ * (∫ x in (-1 : ℝ)..1, x * μ₁ x) := by
  have h1₁ := intervalIntegrable_id_mul h0₁
  have h1₂ := intervalIntegrable_id_mul h0₂
  have hfn : (fun x ↦ lfInteractionDrift (fun _ ↦ 1) μ₂ x * μ₁ x) =
      fun x ↦ (∫ y in (-1 : ℝ)..1, y * μ₂ y) * μ₁ x - m₂ * (x * μ₁ x) := by
    ext x; rw [lfInteractionDrift_const_one h0₂ h1₂ x, hm₂]; ring
  rw [hfn, intervalIntegral.integral_sub (h0₁.const_mul _) (h1₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm₁]; ring

private lemma weakSol_const_one_mean_deriv_at
    {S : Set ℝ} {D : ℝ → ℝ} {ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    {t : ℝ} (hρ : ρ ≠ 0)
    (hNN_F : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t)
    (hmassF : (∫ x in (-1 : ℝ)..1, μF x t) = 1)
    (hintF : IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1)
    (hNN_L : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t)
    (hmassL : (∫ x in (-1 : ℝ)..1, μL x t) = ρ)
    (hintL : IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1)
    (hdF : HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, id x * μF x s)
      ((∫ x in (-1 : ℝ)..1, deriv (id : ℝ → ℝ) x *
          ((1 / cF) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x +
           (1 / cFL) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μF x t) +
        (sigmaSq / 2) * (1 / cT + ρ / cFL) *
          ∫ x in (-1 : ℝ)..1, deriv (deriv (id : ℝ → ℝ)) x * (D x) ^ 2 * μF x t) S t)
    (hdL : HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, id x * μL x s)
      ((∫ x in (-1 : ℝ)..1, deriv (id : ℝ → ℝ) x *
          ((ρ / cL) * lfControlDriftRestoring ψ γ κ x_d
            (lfDensityMean 1 (fun x ↦ μF x t)) (lfDensityMean ρ (fun x ↦ μL x t)) x +
           (1 / cL) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μL x t) +
        (sigmaSq / 2) * (ρ / cL) *
          ∫ x in (-1 : ℝ)..1, deriv (deriv (id : ℝ → ℝ)) x * (D x) ^ 2 * μL x t) S t) :
    HasDerivWithinAt (fun s ↦ lfDensityMean 1 (fun x ↦ μF x s))
      ((ρ / cFL) *
        (lfDensityMean ρ (fun x ↦ μL x t) - lfDensityMean 1 (fun x ↦ μF x t))) S t ∧
      HasDerivWithinAt (fun s ↦ lfDensityMean ρ (fun x ↦ μL x s))
        ((4 * ρ / (κ * cL)) *
          (ψ * (x_d - lfDensityMean ρ (fun x ↦ μL x t)) +
           γ * (lfDensityMean 1 (fun x ↦ μF x t) -
             lfDensityMean ρ (fun x ↦ μL x t)))) S t := by
  have _ := hNN_F
  have _ := hNN_L
  have hid1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext deriv_id
  have hid2 : deriv (deriv (id : ℝ → ℝ)) = fun _ ↦ 0 := by
    rw [hid1]; exact funext fun x ↦ deriv_const x (1 : ℝ)
  have h1F := intervalIntegrable_id_mul hintF
  have h1L := intervalIntegrable_id_mul hintL
  have hselfF := integral_interactionDrift_self_zero hintF hmassF
  have hselfL := integral_interactionDrift_self_zero hintL hmassL
  have hcrossFL := integral_interactionDrift_cross hintF hintL hmassF hmassL
  have hint_selfF : IntervalIntegrable
      (fun x ↦ (1 / cF) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x * μF x t))
      volume (-1) 1 := by
    have hfn : (fun x ↦ lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x * μF x t) =
        fun x ↦ (∫ y in (-1 : ℝ)..1, y * μF y t) * μF x t - 1 * (x * μF x t) := by
      ext x; rw [lfInteractionDrift_const_one hintF h1F x, hmassF]; ring
    rw [show (fun x ↦ (1 / cF) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x * μF x t)) =
        fun x ↦ (1 / cF) * ((∫ y in (-1 : ℝ)..1, y * μF y t) * μF x t - 1 * (x * μF x t)) from
        by ext x; rw [congrFun hfn x]]
    exact ((hintF.const_mul _).sub (h1F.const_mul _)).const_mul _
  have hint_crossFL : IntervalIntegrable
      (fun x ↦ (1 / cFL) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μF x t))
      volume (-1) 1 := by
    have hfn : (fun x ↦ lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μF x t) =
        fun x ↦ (∫ y in (-1 : ℝ)..1, y * μL y t) * μF x t - ρ * (x * μF x t) := by
      ext x; rw [lfInteractionDrift_const_one hintL h1L x, hmassL]; ring
    rw [show (fun x ↦ (1 / cFL) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μF x t)) =
        fun x ↦ (1 / cFL) * ((∫ y in (-1 : ℝ)..1, y * μL y t) * μF x t - ρ * (x * μF x t)) from
        by ext x; rw [congrFun hfn x]]
    exact ((hintF.const_mul _).sub (h1F.const_mul _)).const_mul _
  have hmF_eq : (fun s ↦ lfDensityMean 1 (fun x ↦ μF x s)) =
      fun s ↦ ∫ x in (-1 : ℝ)..1, id x * μF x s := by
    ext s; simp [lfDensityMean_def]
  have hmL_eq : (fun s ↦ lfDensityMean ρ (fun x ↦ μL x s)) =
      fun s ↦ ρ⁻¹ * ∫ x in (-1 : ℝ)..1, id x * μL x s := rfl
  constructor
  · rw [hmF_eq]
    refine hdF.congr_deriv ?_
    rw [hid2, hid1]; simp only [one_mul, zero_mul, intervalIntegral.integral_zero, mul_zero,
      add_zero]
    have hsplit : (fun x ↦ ((1 / cF) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x +
          (1 / cFL) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μF x t) =
        fun x ↦ (1 / cF) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x * μF x t) +
          (1 / cFL) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μF x t) := by
      ext x; ring
    rw [hsplit, intervalIntegral.integral_add hint_selfF hint_crossFL,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hselfF, hcrossFL,
      mul_zero, zero_add]
    simp only [lfDensityMean_def, one_mul]
    field_simp [hρ]
  · rw [hmL_eq]
    refine (hdL.const_mul ρ⁻¹).congr_deriv ?_
    rw [hid2, hid1]; simp only [one_mul, zero_mul, intervalIntegral.integral_zero, mul_zero,
      add_zero]
    set mF0 := lfDensityMean 1 (fun x ↦ μF x t)
    set mL0 := lfDensityMean ρ (fun x ↦ μL x t)
    have hint_ctrl : IntervalIntegrable
        (fun x ↦ (ρ / cL) * (lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x * μL x t))
        volume (-1) 1 := by
      have hfn : (fun x ↦ lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x * μL x t) =
          fun x ↦ ((2 * ψ / κ) * (2 * x_d - mL0) + (2 * γ / κ) * (2 * mF0 - mL0)) * μL x t -
            (2 * ψ / κ + 2 * γ / κ) * (x * μL x t) := by
        ext x; rw [lfControlDriftRestoring_def]; ring
      rw [show (fun x ↦ (ρ / cL) * (lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x * μL x t)) =
          fun x ↦ (ρ / cL) * (((2 * ψ / κ) * (2 * x_d - mL0) +
            (2 * γ / κ) * (2 * mF0 - mL0)) * μL x t - (2 * ψ / κ + 2 * γ / κ) * (x * μL x t))
          from by ext x; rw [congrFun hfn x]]
      exact ((hintL.const_mul _).sub (h1L.const_mul _)).const_mul _
    have hint_selfL : IntervalIntegrable
        (fun x ↦ (1 / cL) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μL x t))
        volume (-1) 1 := by
      have hfn : (fun x ↦ lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μL x t) =
          fun x ↦ (∫ y in (-1 : ℝ)..1, y * μL y t) * μL x t - ρ * (x * μL x t) := by
        ext x; rw [lfInteractionDrift_const_one hintL h1L x, hmassL]; ring
      rw [show (fun x ↦ (1 / cL) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μL x t)) =
          fun x ↦ (1 / cL) * ((∫ y in (-1 : ℝ)..1, y * μL y t) * μL x t - ρ * (x * μL x t))
          from by ext x; rw [congrFun hfn x]]
      exact ((hintL.const_mul _).sub (h1L.const_mul _)).const_mul _
    have hsplit : (fun x ↦ ((ρ / cL) * lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x +
          (1 / cL) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μL x t) =
        fun x ↦ (ρ / cL) * (lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x * μL x t) +
          (1 / cL) * (lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x * μL x t) := by
      ext x; ring
    have hctrl_int : (∫ x in (-1 : ℝ)..1, lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x * μL x t) =
        (4 * ρ / κ) * (ψ * (x_d - mL0) + γ * (mF0 - mL0)) := by
      have hfn : (fun x ↦ lfControlDriftRestoring ψ γ κ x_d mF0 mL0 x * μL x t) =
          fun x ↦ ((2 * ψ / κ) * (2 * x_d - mL0) + (2 * γ / κ) * (2 * mF0 - mL0)) * μL x t -
            (2 * ψ / κ + 2 * γ / κ) * (x * μL x t) := by
        ext x; rw [lfControlDriftRestoring_def]; ring
      rw [hfn, intervalIntegral.integral_sub (hintL.const_mul _) (h1L.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmassL]
      have hI1 : (∫ x in (-1 : ℝ)..1, x * μL x t) = ρ * mL0 := by
        simp only [mL0, lfDensityMean_def, mul_inv_cancel_left₀ hρ]
      rw [hI1]; ring
    rw [hsplit, intervalIntegral.integral_add hint_ctrl hint_selfL,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hselfL,
      hctrl_int, mul_zero, add_zero]
    simp only [mL0, lfDensityMean_def]
    field_simp [hρ]

/-- Under `φ ≡ 1`, testing any `IsWeakLFFokkerPlanckSol` against `θ = id` produces the exact
coupled macroscopic mean-opinion ODE system on `[0, ∞)`. -/
theorem isWeakLFFokkerPlanckSol_const_one_mean_deriv
    {D : ℝ → ℝ} {ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hsol : IsWeakLFFokkerPlanckSol (fun _ ↦ 1) D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL)
    (hρ : ρ ≠ 0) {t : ℝ} (ht : t ≥ 0) :
    let mF : ℝ → ℝ := fun s ↦ lfDensityMean 1 (fun x ↦ μF x s)
    let mL : ℝ → ℝ := fun s ↦ lfDensityMean ρ (fun x ↦ μL x s)
    HasDerivWithinAt mF ((ρ / cFL) * (mL t - mF t)) (Set.Ici 0) t ∧
      HasDerivWithinAt mL
        ((4 * ρ / (κ * cL)) * (ψ * (x_d - mL t) + γ * (mF t - mL t))) (Set.Ici 0) t := by
  obtain ⟨hreg, hweak⟩ := hsol
  obtain ⟨hnnF, hmassF, hintF, hnnL, hmassL, hintL⟩ := hreg t ht
  obtain ⟨hdF, hdL⟩ := hweak id contDiff_id t ht
  exact weakSol_const_one_mean_deriv_at hρ hnnF hmassF hintF hnnL hmassL hintL hdF hdL

/-- **Steady-state characterization of the macroscopic mean opinions**: when `0 < ρ`, `0 < cFL`,
`0 < cL`, `0 < κ`, `0 < ψ`, and `0 ≤ γ`, the macroscopic mean-opinion drift vanishes iff
`mF = x_d ∧ mL = x_d`. -/
theorem lf_macroscopic_steadyState_iff {ρ cFL cL ψ γ κ x_d mF mL : ℝ}
    (hρ : 0 < ρ) (hcFL : 0 < cFL) (hcL : 0 < cL) (hκ : 0 < κ) (hψ : 0 < ψ) :
    ((ρ / cFL) * (mL - mF) = 0 ∧
      (4 * ρ / (κ * cL)) * (ψ * (x_d - mL) + γ * (mF - mL)) = 0) ↔
      mF = x_d ∧ mL = x_d := by
  have ha : 0 < ρ / cFL := div_pos hρ hcFL
  have hb : 0 < 4 * ρ / (κ * cL) := div_pos (by positivity) (mul_pos hκ hcL)
  constructor
  · rintro ⟨h1, h2⟩
    have hm : mL = mF := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha.ne')
    have hl : ψ * (x_d - mL) + γ * (mF - mL) = 0 := (mul_eq_zero.mp h2).resolve_left hb.ne'
    rw [hm, sub_self, mul_zero, add_zero] at hl
    have hxd : mF = x_d := (sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hψ.ne')).symm
    exact ⟨hxd, hm.trans hxd⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- **Steady-state corollary for `IsWeakLFFokkerPlanckSol`**: any `φ ≡ 1` weak solution whose
follower and leader mean opinions are constant on `[0, ∞)` must have `mF = x_d` and `mL = x_d`. -/
theorem isWeakLFFokkerPlanckSol_const_one_steadyState_eq
    {D : ℝ → ℝ} {ρ cF cT cFL cL ψ γ κ sigmaSq x_d mF₀ mL₀ : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hsol : IsWeakLFFokkerPlanckSol (fun _ ↦ 1) D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL)
    (hρ : 0 < ρ) (hcFL : 0 < cFL) (hcL : 0 < cL) (hκ : 0 < κ) (hψ : 0 < ψ)
    (hstatF : ∀ t ≥ 0, lfDensityMean 1 (fun x ↦ μF x t) = mF₀)
    (hstatL : ∀ t ≥ 0, lfDensityMean ρ (fun x ↦ μL x t) = mL₀) :
    mF₀ = x_d ∧ mL₀ = x_d := by
  obtain ⟨hdF, hdL⟩ := isWeakLFFokkerPlanckSol_const_one_mean_deriv hsol hρ.ne' (le_refl 0)
  have hzF : HasDerivWithinAt (fun _ : ℝ ↦ mF₀) 0 (Set.Ici 0) 0 := hasDerivWithinAt_const 0 _ mF₀
  have hzL : HasDerivWithinAt (fun _ : ℝ ↦ mL₀) 0 (Set.Ici 0) 0 := hasDerivWithinAt_const 0 _ mL₀
  have hdF0 := hdF.congr (fun s hs ↦ (hstatF s hs).symm) (hstatF 0 (le_refl 0)).symm
  have hdL0 := hdL.congr (fun s hs ↦ (hstatL s hs).symm) (hstatL 0 (le_refl 0)).symm
  have huF : (ρ / cFL) * (mL₀ - mF₀) = 0 := by
    dsimp only at hdF0
    rw [hstatF 0 (le_refl 0), hstatL 0 (le_refl 0)] at hdF0
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hdF0 hzF
  have huL : (4 * ρ / (κ * cL)) * (ψ * (x_d - mL₀) + γ * (mF₀ - mL₀)) = 0 := by
    dsimp only at hdL0
    rw [hstatF 0 (le_refl 0), hstatL 0 (le_refl 0)] at hdL0
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hdL0 hzL
  exact (lf_macroscopic_steadyState_iff hρ hcFL hcL hκ hψ).mp ⟨huF, huL⟩

private lemma nonpos_val_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hnp : ∀ t ∈ Set.Ici (0 : ℝ), g' t ≤ 0) :
    ∀ t ≥ 0, g t ≤ g 0 := fun t ht ↦ by
  by_cases ht0 : t = 0
  · subst ht0; exact le_rfl
  · have hlt : (0 : ℝ) < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hcont : ContinuousOn g (Set.Icc 0 t) := fun s hs ↦
      (hd s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hsub : interior (Set.Icc (0 : ℝ) t) ⊆ Set.Ici 0 :=
      interior_subset.trans Set.Icc_subset_Ici_self
    have hmono := antitoneOn_of_hasDerivWithinAt_nonpos (D := Set.Icc 0 t)
      (convex_Icc 0 t) hcont (fun s hs ↦ (hd s (hsub hs)).mono hsub)
      (fun s hs ↦ hnp s (hsub hs))
    exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le

/-- **Global asymptotic convergence of macroscopic leaders–followers means**: any solution
`(mF, mL)` of the `φ ≡ 1` macroscopic mean-opinion ODE on `[0, ∞)` with `ρ, cFL, cL, κ, ψ > 0`
and `γ ≥ 0` satisfies `Tendsto mF atTop (𝓝 x_d) ∧ Tendsto mL atTop (𝓝 x_d)`. -/
theorem lf_macroscopic_means_tendsto_target {mF mL : ℝ → ℝ}
    {ρ cFL cL ψ γ κ x_d : ℝ} (hρ : 0 < ρ) (hcFL : 0 < cFL) (hcL : 0 < cL)
    (hκ : 0 < κ) (hψ : 0 < ψ) (hγ : 0 ≤ γ)
    (hdF : ∀ t ≥ 0, HasDerivWithinAt mF ((ρ / cFL) * (mL t - mF t)) (Set.Ici 0) t)
    (hdL : ∀ t ≥ 0, HasDerivWithinAt mL
      ((4 * ρ / (κ * cL)) * (ψ * (x_d - mL t) + γ * (mF t - mL t))) (Set.Ici 0) t) :
    Tendsto mF atTop (𝓝 x_d) ∧ Tendsto mL atTop (𝓝 x_d) := by
  let α : ℝ := ρ / cFL
  let β : ℝ := 4 * ρ / (κ * cL)
  have hα : 0 < α := div_pos hρ hcFL
  have hβ : 0 < β := div_pos (by positivity) (mul_pos hκ hcL)
  let c : ℝ := β * (ψ + γ) / α
  have hc : 0 < c := div_pos (mul_pos hβ (by linarith)) hα
  let V : ℝ → ℝ := fun t ↦ c * (mF t - x_d) ^ 2 + (mL t - x_d) ^ 2
  have hV_nn : ∀ t, 0 ≤ V t := fun t ↦ add_nonneg (mul_nonneg hc.le (sq_nonneg _)) (sq_nonneg _)
  let δ : ℝ := β * ψ / max c 1
  have hδ : 0 < δ := div_pos (mul_pos hβ hψ) (lt_max_of_lt_right zero_lt_one)
  have hc_le : c ≤ max c 1 := le_max_left _ _
  have h1_le : 1 ≤ max c 1 := le_max_right _ _
  have hV_le_sum : ∀ t, δ * V t ≤ β * ψ * ((mF t - x_d) ^ 2 + (mL t - x_d) ^ 2) := fun t ↦ by
    have hV1 : V t ≤ max c 1 * ((mF t - x_d) ^ 2 + (mL t - x_d) ^ 2) := by
      dsimp only [V]
      have ha1 := mul_le_mul_of_nonneg_right hc_le (sq_nonneg (mF t - x_d))
      have hb1 := mul_le_mul_of_nonneg_right h1_le (sq_nonneg (mL t - x_d))
      linarith
    have hmax : (0 : ℝ) < max c 1 := lt_max_of_lt_right zero_lt_one
    calc δ * V t = (β * ψ / max c 1) * V t := rfl
      _ ≤ (β * ψ / max c 1) * (max c 1 * ((mF t - x_d) ^ 2 + (mL t - x_d) ^ 2)) :=
        mul_le_mul_of_nonneg_left hV1 (div_nonneg (mul_pos hβ hψ).le hmax.le)
      _ = β * ψ * ((mF t - x_d) ^ 2 + (mL t - x_d) ^ 2) := by field_simp [hmax.ne']
  let W : ℝ → ℝ := fun t ↦ Real.exp (δ * t) * V t
  have hW_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt W (Real.exp (δ * t) * (δ * V t +
        (2 * c * α * (mF t - x_d) * (mL t - mF t) +
         2 * (mL t - x_d) * (β * (ψ * (x_d - mL t) + γ * (mF t - mL t))))))
      (Set.Ici 0) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (δ * s)) (Real.exp (δ * t) * δ) (Set.Ici 0) t :=
      ((hasDerivAt_exp (δ * t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt.congr_deriv
        (by ring)
    have hu : HasDerivWithinAt (fun s ↦ (mF s - x_d) ^ 2)
        (2 * (mF t - x_d) * (α * (mL t - mF t))) (Set.Ici 0) t := by
      simpa using (((hdF t ht).fun_sub (hasDerivWithinAt_const t _ x_d)).fun_pow 2).congr_deriv
        (by ring)
    have hv : HasDerivWithinAt (fun s ↦ (mL s - x_d) ^ 2)
        (2 * (mL t - x_d) * (β * (ψ * (x_d - mL t) + γ * (mF t - mL t)))) (Set.Ici 0) t := by
      simpa using (((hdL t ht).fun_sub (hasDerivWithinAt_const t _ x_d)).fun_pow 2).congr_deriv
        (by ring)
    have hV_d : HasDerivWithinAt V
        (2 * c * α * (mF t - x_d) * (mL t - mF t) +
         2 * (mL t - x_d) * (β * (ψ * (x_d - mL t) + γ * (mF t - mL t)))) (Set.Ici 0) t := by
      exact ((hu.const_mul c).fun_add hv).congr_deriv (by ring)
    exact (hexp.fun_mul hV_d).congr_deriv (by ring)
  have hW_np : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.exp (δ * t) * (δ * V t +
        (2 * c * α * (mF t - x_d) * (mL t - mF t) +
         2 * (mL t - x_d) * (β * (ψ * (x_d - mL t) + γ * (mF t - mL t))))) ≤ 0 := fun t _ ↦ by
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    let u := mF t - x_d
    let v := mL t - x_d
    have hca : c * α = β * (ψ + γ) := by simp only [c]; field_simp [hα.ne']
    have halg : 2 * c * α * u * (mL t - mF t) +
        2 * v * (β * (ψ * (x_d - mL t) + γ * (mF t - mL t))) =
        -β * ψ * (u ^ 2 + v ^ 2) - β * (ψ + 2 * γ) * (u - v) ^ 2 := by
      have h1 : mL t - mF t = v - u := by dsimp [u, v]; ring
      have h2 : x_d - mL t = -v := by dsimp [v]; ring
      have h3 : mF t - mL t = u - v := by dsimp [u, v]; ring
      rw [h1, h2, h3, show 2 * c * α * u * (v - u) = 2 * (c * α) * u * (v - u) by ring, hca]
      ring
    have hsq : 0 ≤ β * (ψ + 2 * γ) * (u - v) ^ 2 := by positivity
    have hbd := hV_le_sum t
    change δ * V t ≤ β * ψ * (u ^ 2 + v ^ 2) at hbd
    linarith
  have hV_exp : ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-δ * t) := fun t ht ↦ by
    have hW := nonpos_val_of_hasDerivWithinAt_nonpos hW_deriv hW_np t ht
    simp only [W, mul_zero, Real.exp_zero, one_mul] at hW
    have hmul := mul_le_mul_of_nonneg_right hW (Real.exp_pos (-δ * t)).le
    rw [mul_comm (Real.exp (δ * t)) (V t), mul_assoc, ← Real.exp_add,
      show δ * t + -δ * t = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := -δ)).neg_mul_atTop (by linarith) tendsto_id)
  have hV0 : Tendsto V atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := V 0)).mul hexp0)
      (Eventually.of_forall hV_nn) (eventually_atTop.mpr ⟨0, hV_exp⟩)
  have hF_sq : Tendsto (fun t ↦ (mF t - x_d) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hV0.const_mul c⁻¹) (Eventually.of_forall fun t ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    have hle : c * (mF t - x_d) ^ 2 ≤ V t := le_add_of_nonneg_right (sq_nonneg _)
    calc (mF t - x_d) ^ 2 = c⁻¹ * (c * (mF t - x_d) ^ 2) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * V t := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  have hL_sq : Tendsto (fun t ↦ (mL t - x_d) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV0
      (Eventually.of_forall fun t ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)))
  have hF_abs : Tendsto (fun t ↦ |mF t - x_d|) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hF_sq
    simp only [Real.sqrt_zero] at h0
    refine h0.congr fun t ↦ ?_
    simp [Real.sqrt_sq_eq_abs]
  have hL_abs : Tendsto (fun t ↦ |mL t - x_d|) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hL_sq
    simp only [Real.sqrt_zero] at h0
    refine h0.congr fun t ↦ ?_
    simp [Real.sqrt_sq_eq_abs]
  exact ⟨tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr hF_abs),
    tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr hL_abs)⟩

/-- **Macroscopic mean-opinion convergence for `IsWeakLFFokkerPlanckSol`**: under `φ ≡ 1` and
parameters `ρ, cFL, cL, κ, ψ > 0`, `γ ≥ 0`, both the follower mean opinion and leader mean
opinion of any weak Fokker–Planck solution converge asymptotically to `x_d` as `t → +∞`
(`Tendsto ... atTop (𝓝 x_d)`). -/
theorem isWeakLFFokkerPlanckSol_const_one_tendsto_target
    {D : ℝ → ℝ} {ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hsol : IsWeakLFFokkerPlanckSol (fun _ ↦ 1) D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL)
    (hρ : 0 < ρ) (hcFL : 0 < cFL) (hcL : 0 < cL) (hκ : 0 < κ) (hψ : 0 < ψ) (hγ : 0 ≤ γ) :
    Tendsto (fun t ↦ lfDensityMean 1 (fun x ↦ μF x t)) atTop (𝓝 x_d) ∧
      Tendsto (fun t ↦ lfDensityMean ρ (fun x ↦ μL x t)) atTop (𝓝 x_d) :=
  lf_macroscopic_means_tendsto_target hρ hcFL hcL hκ hψ hγ
    (fun _ ht ↦ (isWeakLFFokkerPlanckSol_const_one_mean_deriv hsol hρ.ne' ht).1)
    (fun _ ht ↦ (isWeakLFFokkerPlanckSol_const_one_mean_deriv hsol hρ.ne' ht).2)

private lemma beta1_integral_one : (∫ x in (-1 : ℝ)..1, (3 / 4 : ℝ) * (1 - x ^ 2)) = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (3 / 4 : ℝ) * (y - y ^ 3 / 3)) ((3 / 4 : ℝ) * (1 - x ^ 2)) x :=
    fun x _ ↦ by
      simpa using ((hasDerivAt_id x).sub (((hasDerivAt_pow 3 x).div_const 3))).const_mul (3 / 4)
        |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)]
  norm_num

private lemma beta1_integral_x : (∫ x in (-1 : ℝ)..1, x * ((3 / 4 : ℝ) * (1 - x ^ 2))) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (3 / 4 : ℝ) * (y ^ 2 / 2 - y ^ 4 / 4))
        (x * ((3 / 4 : ℝ) * (1 - x ^ 2))) x := fun x _ ↦ by
    simpa using
      (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 4)).const_mul
        (3 / 4) |>.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)]
  norm_num

private lemma beta1_ibp_zero {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) :
    (∫ x in (-1 : ℝ)..1, deriv θ x * (-4 * x) * ((3 / 4 : ℝ) * (1 - x ^ 2))) +
      ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (1 - x ^ 2) * ((3 / 4 : ℝ) * (1 - x ^ 2)) = 0 := by
  have hθ' : ContDiff ℝ ((1 : ℕ) + 1) θ := hθ
  obtain ⟨_, _, hθ1⟩ := contDiff_succ_iff_deriv.mp hθ'
  have hθ1_diff : Differentiable ℝ (deriv θ) := hθ1.differentiable (by norm_num)
  have hθ2_cont : Continuous (deriv (deriv θ)) := hθ1.continuous_deriv (by norm_num)
  let v : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * (1 - x ^ 2) ^ 2
  let v' : ℝ → ℝ := fun x ↦ -3 * x * (1 - x ^ 2)
  have hv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
    have h0 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) (2 * (1 - x ^ 2) * (-2 * x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).pow 2 |>.congr_deriv (by ring)
    exact (h0.const_mul (3 / 4)).congr_deriv (by dsimp [v']; ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (fun x _ ↦ hθ1_diff.differentiableAt.hasDerivAt) hv
    (hθ2_cont.intervalIntegrable (-1) 1) ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)
  have hbd : v 1 = 0 ∧ v (-1) = 0 := by simp [v]
  simp only [hbd.1, hbd.2, mul_zero, sub_self, zero_sub] at hibp
  have hL : (∫ x in (-1 : ℝ)..1, deriv θ x * (-4 * x) * ((3 / 4 : ℝ) * (1 - x ^ 2))) =
      ∫ x in (-1 : ℝ)..1, deriv θ x * v' x :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp [v']; ring
  have hR : (∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (1 - x ^ 2) * ((3 / 4 : ℝ) * (1 - x ^ 2))) =
      ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * v x :=
    intervalIntegral.integral_congr fun x _ ↦ by dsimp [v]; ring
  rw [hL, hR, hibp]; ring

/-- **Non-vacuity witness** for `IsWeakLFFokkerPlanckSol`: the stationary Beta density
`μ_F(x, t) = μ_L(x, t) = (3 / 4)(1 - x^2)` on `[-1, 1]` with `φ ≡ 1`, `D(x) = √(max 0 (1 - x^2))`,
`ρ = 1`, `cF = 1`, `cT = 4`, `cFL = 2`, `cL = 1`, `ψ = γ = 1 / 2`, `κ = 2`, `σ̃² = 1`, `x_d = 0`
solves the coupled macroscopic leaders–followers Fokker–Planck PDEs globally on `[0, ∞)`. -/
theorem isWeakLFFokkerPlanckSol_witness :
    IsWeakLFFokkerPlanckSol (fun _ ↦ 1) (fun x ↦ Real.sqrt (max 0 (1 - x ^ 2)))
      1 1 4 2 1 (1 / 2) (1 / 2) 2 1 0
      (fun x _ ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) (fun x _ ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) := by
  let μ₀ : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * (1 - x ^ 2)
  have hnn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μ₀ x := fun x hx ↦
    mul_nonneg (by norm_num) (by nlinarith [hx.1, hx.2])
  have hintμ₀ : IntervalIntegrable μ₀ volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hintxμ₀ : IntervalIntegrable (fun x ↦ x * μ₀ x) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  refine ⟨fun t _ ↦ ⟨hnn, beta1_integral_one, hintμ₀, hnn, beta1_integral_one, hintμ₀⟩,
    fun θ hθ t _ ↦ ?_⟩
  have hmean : lfDensityMean 1 μ₀ = 0 := by
    change lfDensityMean 1 (fun x ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) = 0
    simp [lfDensityMean_def, beta1_integral_x]
  have hdrift : ∀ x : ℝ, lfInteractionDrift (fun _ ↦ 1) μ₀ x = -x := fun x ↦ by
    rw [lfInteractionDrift_const_one hintμ₀ hintxμ₀ x, beta1_integral_x, beta1_integral_one]; ring
  have hctrl : ∀ x : ℝ, lfControlDriftRestoring (1 / 2) (1 / 2) 2 0 0 0 x = -x := fun x ↦ by
    rw [lfControlDriftRestoring_def]; ring
  have hDsq : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, (Real.sqrt (max 0 (1 - x ^ 2))) ^ 2 = 1 - x ^ 2 :=
    fun x hx ↦ by
      have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := by simpa using hx
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      rw [Real.sq_sqrt (le_max_of_le_right h1x), max_eq_right h1x]
  have hibp := beta1_ibp_zero hθ
  have hzF : HasDerivWithinAt (fun _ : ℝ ↦ ∫ x in (-1 : ℝ)..1, θ x * μ₀ x) 0 (Set.Ici 0) t :=
    hasDerivWithinAt_const t _ _
  have hvalF : (∫ x in (-1 : ℝ)..1, deriv θ x *
        ((1 / 1) * lfInteractionDrift (fun _ ↦ 1) μ₀ x +
         (1 / 2) * lfInteractionDrift (fun _ ↦ 1) μ₀ x) * μ₀ x) +
      (1 / 2 : ℝ) * (1 / 4 + 1 / 2) *
        ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (Real.sqrt (max 0 (1 - x ^ 2))) ^ 2 * μ₀ x = 0 := by
    have h1 : (∫ x in (-1 : ℝ)..1, deriv θ x *
        ((1 / 1) * lfInteractionDrift (fun _ ↦ 1) μ₀ x +
         (1 / 2) * lfInteractionDrift (fun _ ↦ 1) μ₀ x) * μ₀ x) =
        (3 / 8 : ℝ) * ∫ x in (-1 : ℝ)..1, deriv θ x * (-4 * x) * μ₀ x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hdrift x]; ring
    have h2 : (∫ x in (-1 : ℝ)..1, deriv (deriv θ) x *
        (Real.sqrt (max 0 (1 - x ^ 2))) ^ 2 * μ₀ x) =
        ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (1 - x ^ 2) * μ₀ x :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hDsq x hx]
    rw [h1, h2]; linear_combination (3 / 8 : ℝ) * hibp
  have hvalL : (∫ x in (-1 : ℝ)..1, deriv θ x *
        ((1 / 1) * lfControlDriftRestoring (1 / 2) (1 / 2) 2 0
          (lfDensityMean 1 μ₀) (lfDensityMean 1 μ₀) x +
         (1 / 1) * lfInteractionDrift (fun _ ↦ 1) μ₀ x) * μ₀ x) +
      (1 / 2 : ℝ) * (1 / 1 : ℝ) *
        ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (Real.sqrt (max 0 (1 - x ^ 2))) ^ 2 * μ₀ x = 0 := by
    have h1 : (∫ x in (-1 : ℝ)..1, deriv θ x *
        ((1 / 1) * lfControlDriftRestoring (1 / 2) (1 / 2) 2 0
          (lfDensityMean 1 μ₀) (lfDensityMean 1 μ₀) x +
         (1 / 1) * lfInteractionDrift (fun _ ↦ 1) μ₀ x) * μ₀ x) =
        (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, deriv θ x * (-4 * x) * μ₀ x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hmean, hctrl x, hdrift x]; ring
    have h2 : (∫ x in (-1 : ℝ)..1, deriv (deriv θ) x *
        (Real.sqrt (max 0 (1 - x ^ 2))) ^ 2 * μ₀ x) =
        ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (1 - x ^ 2) * μ₀ x :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hDsq x hx]
    rw [h1, h2]; linear_combination (1 / 2 : ℝ) * hibp
  exact ⟨hvalF.symm ▸ hzF, hvalL.symm ▸ hzF⟩

/-- **Necessity of `0 < ψ` at the PDE level**: when `ψ = 0` and `γ = 1` (still satisfying
`ψ + γ = 1` from `Manuscript.tex`, line 255), the stationary Beta density witness with
mean `0` solves `IsWeakLFFokkerPlanckSol` even for `x_d = 1 / 2 ≠ 0`. -/
theorem lf_steadyState_nonunique_of_psi_zero :
    IsWeakLFFokkerPlanckSol (fun _ ↦ 1) (fun x ↦ Real.sqrt (max 0 (1 - x ^ 2)))
      1 1 4 2 1 0 1 2 1 (1 / 2)
      (fun x _ ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) (fun x _ ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) ∧
      lfDensityMean 1 (fun x ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) ≠ (1 / 2 : ℝ) := by
  have hw := isWeakLFFokkerPlanckSol_witness
  have hmean : lfDensityMean 1 (fun x ↦ (3 / 4 : ℝ) * (1 - x ^ 2)) = 0 := by
    simp [lfDensityMean_def, beta1_integral_x]
  refine ⟨⟨hw.1, fun θ hθ t ht ↦ ?_⟩, by rw [hmean]; norm_num⟩
  have h0 := hw.2 θ hθ t ht
  refine ⟨h0.1, ?_⟩
  have hctrl_eq : (fun x ↦ lfControlDriftRestoring 0 1 2 (1 / 2)
      (lfDensityMean 1 (fun y ↦ (3 / 4 : ℝ) * (1 - y ^ 2)))
      (lfDensityMean 1 (fun y ↦ (3 / 4 : ℝ) * (1 - y ^ 2))) x) =
      fun x ↦ lfControlDriftRestoring (1 / 2) (1 / 2) 2 0
        (lfDensityMean 1 (fun y ↦ (3 / 4 : ℝ) * (1 - y ^ 2)))
        (lfDensityMean 1 (fun y ↦ (3 / 4 : ℝ) * (1 - y ^ 2))) x := by
    ext x; rw [hmean]; simp only [lfControlDriftRestoring_def]; ring
  simpa only [hctrl_eq] using h0.2

/-- Literal-sign weak zero-flux solution predicate on `[-1, 1] × [0, ∞)` using `lfControlDrift`
directly (`Manuscript.tex`, lines 267–274, with `+∂_{x_L}(... H ...)`). -/
@[expose] def IsWeakLFFokkerPlanckSolLiteral (φ D : ℝ → ℝ)
    (ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ) (μF μL : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0,
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t) ∧
    (∫ x in (-1 : ℝ)..1, μF x t) = 1 ∧
    IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t) ∧
    (∫ x in (-1 : ℝ)..1, μL x t) = ρ ∧
    IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1) ∧
  (∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ →
    ∀ t ≥ 0,
      let mF := lfDensityMean 1 (fun x ↦ μF x t)
      let mL := lfDensityMean ρ (fun x ↦ μL x t)
      HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μF x s)
        ((∫ x in (-1 : ℝ)..1, deriv θ x *
            ((1 / cF) * lfInteractionDrift φ (fun y ↦ μF y t) x +
             (1 / cFL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μF x t) +
          (sigmaSq / 2) * (1 / cT + ρ / cFL) *
            ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μF x t)
        (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μL x s)
        ((∫ x in (-1 : ℝ)..1, deriv θ x *
            ((ρ / cL) * lfControlDrift ψ γ κ x_d mF mL x +
             (1 / cL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μL x t) +
          (sigmaSq / 2) * (ρ / cL) *
            ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μL x t)
        (Set.Ici 0) t)

theorem isWeakLFFokkerPlanckSolLiteral_def (φ D : ℝ → ℝ)
    (ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ) (μF μL : ℝ → ℝ → ℝ) :
    IsWeakLFFokkerPlanckSolLiteral φ D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL =
      IsWeakLFFokkerPlanckSol φ D ρ cF cT cFL cL (-ψ) (-γ) κ sigmaSq x_d μF μL := by
  simp only [IsWeakLFFokkerPlanckSolLiteral, IsWeakLFFokkerPlanckSol,
    lfControlDrift_eq_restoring_neg]

/-- Finite-horizon literal-sign weak zero-flux solution predicate on `[-1, 1] × [0, T]` using
`lfControlDrift` directly (`Manuscript.tex`, lines 267–274). -/
@[expose] def IsWeakLFFokkerPlanckSolLiteralOn (T : ℝ) (φ D : ℝ → ℝ)
    (ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ) (μF μL : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t) ∧
    (∫ x in (-1 : ℝ)..1, μF x t) = 1 ∧
    IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t) ∧
    (∫ x in (-1 : ℝ)..1, μL x t) = ρ ∧
    IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1) ∧
  (∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      let mF := lfDensityMean 1 (fun x ↦ μF x t)
      let mL := lfDensityMean ρ (fun x ↦ μL x t)
      HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μF x s)
        ((∫ x in (-1 : ℝ)..1, deriv θ x *
            ((1 / cF) * lfInteractionDrift φ (fun y ↦ μF y t) x +
             (1 / cFL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μF x t) +
          (sigmaSq / 2) * (1 / cT + ρ / cFL) *
            ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μF x t)
        (Set.Icc 0 T) t ∧
      HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μL x s)
        ((∫ x in (-1 : ℝ)..1, deriv θ x *
            ((ρ / cL) * lfControlDrift ψ γ κ x_d mF mL x +
             (1 / cL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μL x t) +
          (sigmaSq / 2) * (ρ / cL) *
            ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μL x t)
        (Set.Icc 0 T) t)

theorem isWeakLFFokkerPlanckSolLiteralOn_def (T : ℝ) (φ D : ℝ → ℝ)
    (ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ) (μF μL : ℝ → ℝ → ℝ) :
    IsWeakLFFokkerPlanckSolLiteralOn T φ D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL =
      ((∀ t ∈ Set.Icc (0 : ℝ) T,
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t) ∧
        (∫ x in (-1 : ℝ)..1, μF x t) = 1 ∧
        IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1 ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t) ∧
        (∫ x in (-1 : ℝ)..1, μL x t) = ρ ∧
        IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          let mF := lfDensityMean 1 (fun x ↦ μF x t)
          let mL := lfDensityMean ρ (fun x ↦ μL x t)
          HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μF x s)
            ((∫ x in (-1 : ℝ)..1, deriv θ x *
                ((1 / cF) * lfInteractionDrift φ (fun y ↦ μF y t) x +
                 (1 / cFL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μF x t) +
              (sigmaSq / 2) * (1 / cT + ρ / cFL) *
                ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μF x t)
            (Set.Icc 0 T) t ∧
          HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μL x s)
            ((∫ x in (-1 : ℝ)..1, deriv θ x *
                ((ρ / cL) * lfControlDrift ψ γ κ x_d mF mL x +
                 (1 / cL) * lfInteractionDrift φ (fun y ↦ μL y t) x) * μL x t) +
              (sigmaSq / 2) * (ρ / cL) *
                ∫ x in (-1 : ℝ)..1, deriv (deriv θ) x * (D x) ^ 2 * μL x t)
            (Set.Icc 0 T) t)) := rfl

/-- Under `φ ≡ 1`, testing any global literal-sign PDE solution
`IsWeakLFFokkerPlanckSolLiteral` against `θ = id` produces the anti-restoring mean-opinion ODE
`m_L' = +(4ρ / (κ c_L)) (ψ (m_L - x_d) + γ (m_L - m_F))` on `[0, ∞)`. -/
theorem isWeakLFFokkerPlanckSolLiteral_const_one_mean_deriv
    {D : ℝ → ℝ} {ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hsol : IsWeakLFFokkerPlanckSolLiteral (fun _ ↦ 1) D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL)
    (hρ : ρ ≠ 0) {t : ℝ} (ht : t ≥ 0) :
    let mF : ℝ → ℝ := fun s ↦ lfDensityMean 1 (fun x ↦ μF x s)
    let mL : ℝ → ℝ := fun s ↦ lfDensityMean ρ (fun x ↦ μL x s)
    HasDerivWithinAt mF ((ρ / cFL) * (mL t - mF t)) (Set.Ici 0) t ∧
      HasDerivWithinAt mL
        ((4 * ρ / (κ * cL)) * (ψ * (mL t - x_d) + γ * (mL t - mF t))) (Set.Ici 0) t := by
  have hsol' : IsWeakLFFokkerPlanckSol (fun _ ↦ 1) D ρ cF cT cFL cL (-ψ) (-γ) κ sigmaSq x_d
      μF μL :=
    (isWeakLFFokkerPlanckSolLiteral_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol
  obtain ⟨hdF, hdL⟩ := isWeakLFFokkerPlanckSol_const_one_mean_deriv hsol' hρ ht
  refine ⟨hdF, hdL.congr_deriv (by ring)⟩

/-- Under `φ ≡ 1`, testing any finite-time literal-sign PDE solution
`IsWeakLFFokkerPlanckSolLiteralOn T` against `θ = id` produces the anti-restoring mean-opinion ODE
`m_L' = +(4ρ / (κ c_L)) (ψ (m_L - x_d) + γ (m_L - m_F))` on `[0, T]`. -/
theorem isWeakLFFokkerPlanckSolLiteralOn_const_one_mean_deriv
    {T : ℝ} {D : ℝ → ℝ} {ρ cF cT cFL cL ψ γ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hsol : IsWeakLFFokkerPlanckSolLiteralOn T (fun _ ↦ 1)
      D ρ cF cT cFL cL ψ γ κ sigmaSq x_d μF μL)
    (hρ : ρ ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let mF : ℝ → ℝ := fun s ↦ lfDensityMean 1 (fun x ↦ μF x s)
    let mL : ℝ → ℝ := fun s ↦ lfDensityMean ρ (fun x ↦ μL x s)
    HasDerivWithinAt mF ((ρ / cFL) * (mL t - mF t)) (Set.Icc 0 T) t ∧
      HasDerivWithinAt mL
        ((4 * ρ / (κ * cL)) * (ψ * (mL t - x_d) + γ * (mL t - mF t))) (Set.Icc 0 T) t := by
  obtain ⟨hreg, hweak⟩ := hsol
  obtain ⟨hnnF, hmassF, hintF, hnnL, hmassL, hintL⟩ := hreg t ht
  obtain ⟨hdF, hdL⟩ := hweak id contDiff_id t ht
  have hdL' : HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, id x * μL x s)
      ((∫ x in (-1 : ℝ)..1, deriv (id : ℝ → ℝ) x *
          ((ρ / cL) * lfControlDriftRestoring (-ψ) (-γ) κ x_d
            (lfDensityMean 1 (fun x ↦ μF x t)) (lfDensityMean ρ (fun x ↦ μL x t)) x +
           (1 / cL) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μL x t) +
        (sigmaSq / 2) * (ρ / cL) *
          ∫ x in (-1 : ℝ)..1, deriv (deriv (id : ℝ → ℝ)) x * (D x) ^ 2 * μL x t)
      (Set.Icc 0 T) t := by
    simpa only [lfControlDrift_eq_restoring_neg] using hdL
  obtain ⟨hF, hL⟩ := weakSol_const_one_mean_deriv_at hρ hnnF hmassF hintF hnnL hmassL hintL hdF hdL'
  exact ⟨hF, hL.congr_deriv (by ring)⟩

/-- Exact closed-form growth of the leader mean opinion `m_L(t)` for any global literal-sign
weak Fokker–Planck solution `IsWeakLFFokkerPlanckSolLiteral` with `φ ≡ 1` and `γ = 0`. -/
theorem isWeakLFFokkerPlanckSolLiteral_const_one_mean_eq_of_gamma_zero
    {D : ℝ → ℝ} {ρ cF cT cFL cL ψ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hsol : IsWeakLFFokkerPlanckSolLiteral (fun _ ↦ 1)
      D ρ cF cT cFL cL ψ 0 κ sigmaSq x_d μF μL)
    (hρ : ρ ≠ 0) {t : ℝ} (ht : t ≥ 0) :
    lfDensityMean ρ (fun x ↦ μL x t) =
      x_d + (lfDensityMean ρ (fun x ↦ μL x 0) - x_d) *
        Real.exp ((4 * ρ * ψ / (κ * cL)) * t) := by
  let mL : ℝ → ℝ := fun s ↦ lfDensityMean ρ (fun x ↦ μL x s)
  let a : ℝ := 4 * ρ * ψ / (κ * cL)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * (mL s - x_d)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
    have hmL : HasDerivWithinAt mL (a * (mL s - x_d)) (Set.Ici 0) s := by
      refine (isWeakLFFokkerPlanckSolLiteral_const_one_mean_deriv hsol hρ hs).2.congr_deriv ?_
      dsimp only [a, mL]; ring
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-a * u))
        (Real.exp (-a * s) * (-a)) (Set.Ici 0) s :=
      ((hasDerivAt_exp (-a * s)).comp s ((hasDerivAt_id s).const_mul (-a))).hasDerivWithinAt
        |>.congr_deriv (by ring)
    have hmL' : HasDerivWithinAt (fun u ↦ mL u - x_d) (a * (mL s - x_d)) (Set.Ici 0) s := by
      simpa using hmL.fun_sub (hasDerivWithinAt_const s _ x_d)
    exact (hexp.fun_mul hmL').congr_deriv (by ring)
  have hg_le : g t ≤ g 0 :=
    nonpos_val_of_hasDerivWithinAt_nonpos hg_deriv (fun _ _ ↦ le_rfl) t ht
  have hg_ge : -g t ≤ -g 0 :=
    nonpos_val_of_hasDerivWithinAt_nonpos (fun s hs ↦ (hg_deriv s hs).neg.congr_deriv (by ring))
      (fun _ _ ↦ le_rfl) t ht
  have hg_eq : g t = g 0 := le_antisymm hg_le (by linarith)
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_eq
  calc mL t = x_d + Real.exp (a * t) * (Real.exp (-a * t) * (mL t - x_d)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = x_d + (mL 0 - x_d) * Real.exp (a * t) := by rw [hg_eq]; ring

/-- **Domain-level refutation of the literal drift sign on `[-1, 1] × [0, ∞)`**: for any
`ρ, c_L, κ, ψ > 0` with `γ = 0`, no global nonnegative integrable weak solution
`IsWeakLFFokkerPlanckSolLiteral` on `[-1, 1] × [0, ∞)` under `φ ≡ 1` can have initial leader mean
`m_L(0) ≠ x_d`, because the induced mean-opinion trajectory
`m_L(t) = x_d + (m_L(0) - x_d) exp((4ρψ/(κ c_L)) t)` exits the opinion interval `[-1, 1]`. -/
theorem not_isWeakLFFokkerPlanckSolLiteral_const_one_of_mean_ne
    {D : ℝ → ℝ} {ρ cF cT cFL cL ψ κ sigmaSq x_d : ℝ} {μF μL : ℝ → ℝ → ℝ}
    (hρ : 0 < ρ) (hcL : 0 < cL) (hκ : 0 < κ) (hψ : 0 < ψ)
    (hne : lfDensityMean ρ (fun x ↦ μL x 0) ≠ x_d) :
    ¬ IsWeakLFFokkerPlanckSolLiteral (fun _ ↦ 1) D ρ cF cT cFL cL ψ 0 κ sigmaSq x_d μF μL := by
  intro hsol
  let m0 : ℝ := lfDensityMean ρ (fun x ↦ μL x 0)
  let a : ℝ := 4 * ρ * ψ / (κ * cL)
  have ha : 0 < a := by positivity
  have hpos0 : 0 < |m0 - x_d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdiv : Tendsto (fun t : ℝ ↦ |m0 - x_d| * Real.exp (a * t)) atTop atTop :=
    Tendsto.const_mul_atTop hpos0
      (Real.tendsto_exp_atTop.comp ((tendsto_const_nhds (x := a)).pos_mul_atTop ha tendsto_id))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hdiv.eventually_gt_atTop (1 + |x_d|))
  let t : ℝ := max t₀ 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have hbig : 1 + |x_d| < |m0 - x_d| * Real.exp (a * t) := ht₀ t (le_max_left _ _)
  obtain ⟨_, _, _, hnnL, hmassL, hintL⟩ := hsol.1 t ht0
  have hmem := lfDensityMean_mem_Icc hρ hnnL hmassL hintL
  have hmean := isWeakLFFokkerPlanckSolLiteral_const_one_mean_eq_of_gamma_zero hsol hρ.ne' ht0
  have hle1 : |lfDensityMean ρ (fun x ↦ μL x t)| ≤ 1 := abs_le.mpr hmem
  have hle2 : |lfDensityMean ρ (fun x ↦ μL x t) - x_d| ≤ 1 + |x_d| := by
    calc |lfDensityMean ρ (fun x ↦ μL x t) - x_d|
        ≤ |lfDensityMean ρ (fun x ↦ μL x t)| + |x_d| := abs_sub _ _
      _ ≤ 1 + |x_d| := by linarith
  have heq_abs : |lfDensityMean ρ (fun x ↦ μL x t) - x_d| = |m0 - x_d| * Real.exp (a * t) := by
    rw [hmean, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith

private lemma intervalIntegral_indicator_Icc_eq {a b : ℝ} {f : ℝ → ℝ}
    (ha : -1 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in (-1 : ℝ)..1, Set.indicator (Set.Icc a b) f x) = ∫ x in a..b, f x := by
  have hsub : Set.Icc a b ⊆ Set.Ioc (-1 : ℝ) 1 := fun x hx ↦ ⟨lt_of_lt_of_le ha hx.1, hx.2.trans hb⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hsub]
  exact MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma integrable_indicator_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (Set.indicator (Set.Icc a b) f) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hf ⊢
  exact hf.indicator measurableSet_Icc

private lemma hasDerivAt_shifted_box_integral {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ)
    (α β α' β' : ℝ → ℝ)
    (hα : ∀ t, HasDerivAt α (α' t) t) (hβ : ∀ t, HasDerivAt β (β' t) t)
    (hα' : Continuous α') (hβ' : Continuous β') (t₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in (-1 / 4 : ℝ)..(1 / 4), θ (α s + β s * y) * 2)
      (∫ y in (-1 / 4 : ℝ)..(1 / 4),
        deriv θ (α t₀ + β t₀ * y) * (α' t₀ + β' t₀ * y) * 2) t₀ := by
  have hθ1 : ContDiff ℝ ((0 : ℕ) + 1) θ := hθ.of_le (by norm_num)
  have hθ_cont : Continuous θ := hθ1.continuous
  have hθ_diff : Differentiable ℝ θ := hθ1.differentiable (by norm_num)
  have hθd_cont : Continuous (deriv θ) := (contDiff_succ_iff_deriv.mp hθ1).2.2.continuous
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun t ↦ (hα t).continuousAt
  have hβ_cont : Continuous β := continuous_iff_continuousAt.mpr fun t ↦ (hβ t).continuousAt
  let ν : Measure ℝ := volume.restrict (Set.Ioc (-1 / 4 : ℝ) (1 / 4))
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by simp [ν, Real.volume_Ioc]⟩
  let F : ℝ → ℝ → ℝ := fun s y ↦ θ (α s + β s * y) * 2
  let F' : ℝ → ℝ → ℝ := fun s y ↦ deriv θ (α s + β s * y) * (α' s + β' s * y) * 2
  have hF_cont : ∀ s, Continuous (F s) := fun s ↦ by dsimp [F]; fun_prop
  have hF'_joint : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) := by dsimp [F']; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
    (isCompact_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4))
    |>.exists_bound_of_continuousOn hF'_joint.continuousOn
  have hF_int : Integrable (F t₀) ν :=
    (hF_cont t₀).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_diff : ∀ y : ℝ, ∀ s : ℝ, HasDerivAt (fun u ↦ F u y) (F' s y) s := fun y s ↦ by
    have hin : HasDerivAt (fun u ↦ α u + β u * y) (α' s + β' s * y) s :=
      (hα s).add ((hβ s).mul_const y)
    have hcomp := (hθ_diff (α s + β s * y)).hasDerivAt.comp s hin
    exact hcomp.mul_const 2
  have h_res := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := F) (F' := F')
    (Icc_mem_nhds (a := t₀ - 1) (b := t₀ + 1) (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable) hF_int
    ((hF'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    (integrable_const B) (ae_of_all _ fun y s _ ↦ h_diff y s)).2
  · have hEq1 : (fun s ↦ ∫ y in (-1 / 4 : ℝ)..(1 / 4), θ (α s + β s * y) * 2) =
        fun s ↦ ∫ y, F s y ∂ν := by
      ext s; exact intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
    have hEq2 : (∫ y in (-1 / 4 : ℝ)..(1 / 4),
        deriv θ (α t₀ + β t₀ * y) * (α' t₀ + β' t₀ * y) * 2) = ∫ y, F' t₀ y ∂ν :=
      intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
    rw [hEq1, hEq2]
    exact h_res
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s hs
    exact hB (s, y) ⟨hs, Set.Ioc_subset_Icc_self hy⟩

/-- **Domain-faithful literal-sign divergence witness (`Manuscript.tex`, lines 269 & 274)**:
on `[-1, 1] × [0, T]` with `T = (1 / 3) log (3 / 2) > 0` and all strictly positive parameters
`ρ = 1, c_F = 1, c_T = 1, c_{FL} = 1 / 3, c_L = 1 / 2, ψ = 1 / 2, γ = 1 / 2, κ = 2, σ̃² = 1`
(`ψ + γ = 1`, `φ ≡ 1`, `D ≡ 0`, `x_d = 0`), there exists a nonnegative integrable density pair
`(μ_F, μ_L)` solving `IsWeakLFFokkerPlanckSolLiteralOn T` whose mean opinions
`m_F(t) = (1 / 8) exp (3 t)` and `m_L(t) = (1 / 4) exp (3 t)` remain inside `[-1, 1]` on `[0, T]`
while `m_L(t)` moves strictly away from `x_d = 0` (`m_L(0) = 1 / 4 < 3 / 8 = m_L(T)`). -/
theorem lf_literal_controlDrift_diverges_counterexample :
    let T : ℝ := (1 / 3 : ℝ) * Real.log (3 / 2)
    let μ₀ : ℝ → ℝ := fun y ↦ if |y| ≤ 1 / 4 then (2 : ℝ) else 0
    let μF : ℝ → ℝ → ℝ :=
      fun x t ↦ Real.exp (4 * t) * μ₀ (Real.exp (4 * t) * (x - (1 / 8 : ℝ) * Real.exp (3 * t)))
    let μL : ℝ → ℝ → ℝ := fun x t ↦ μ₀ (x - (1 / 4 : ℝ) * Real.exp (3 * t))
    0 < T ∧
      IsWeakLFFokkerPlanckSolLiteralOn T (fun _ ↦ 1) (fun _ ↦ 0)
        1 1 1 (1 / 3) (1 / 2) (1 / 2) (1 / 2) 2 1 0 μF μL ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        lfDensityMean 1 (fun x ↦ μF x t) = (1 / 8 : ℝ) * Real.exp (3 * t) ∧
        lfDensityMean 1 (fun x ↦ μL x t) = (1 / 4 : ℝ) * Real.exp (3 * t) ∧
        lfDensityMean 1 (fun x ↦ μL x t) ∈ Set.Icc (-1 : ℝ) 1) ∧
      lfDensityMean 1 (fun x ↦ μL x 0) = 1 / 4 ∧
      lfDensityMean 1 (fun x ↦ μL x T) = 3 / 8 := by
  let T : ℝ := (1 / 3 : ℝ) * Real.log (3 / 2)
  let μ₀ : ℝ → ℝ := fun y ↦ if |y| ≤ 1 / 4 then (2 : ℝ) else 0
  let mF : ℝ → ℝ := fun t ↦ (1 / 8 : ℝ) * Real.exp (3 * t)
  let mL : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.exp (3 * t)
  let μF : ℝ → ℝ → ℝ :=
    fun x t ↦ Real.exp (4 * t) * μ₀ (Real.exp (4 * t) * (x - mF t))
  let μL : ℝ → ℝ → ℝ := fun x t ↦ μ₀ (x - mL t)
  have hT : 0 < T := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hmF_bds : ∀ t ∈ Set.Icc (0 : ℝ) T, (1 / 8 : ℝ) ≤ mF t ∧ mF t ≤ 3 / 16 := fun t ht ↦ by
    have h1 : (1 : ℝ) ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith [ht.1])
    have h2 : Real.exp (3 * t) ≤ 3 / 2 := by
      have hle : 3 * t ≤ Real.log (3 / 2) := by dsimp [T] at ht; linarith [ht.2]
      calc Real.exp (3 * t) ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr hle
        _ = 3 / 2 := Real.exp_log (by norm_num)
    dsimp [mF]; constructor <;> linarith
  have hmL_bds : ∀ t ∈ Set.Icc (0 : ℝ) T, (1 / 4 : ℝ) ≤ mL t ∧ mL t ≤ 3 / 8 := fun t ht ↦ by
    have h1 : (1 : ℝ) ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith [ht.1])
    have h2 : Real.exp (3 * t) ≤ 3 / 2 := by
      have hle : 3 * t ≤ Real.log (3 / 2) := by dsimp [T] at ht; linarith [ht.2]
      calc Real.exp (3 * t) ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr hle
        _ = 3 / 2 := Real.exp_log (by norm_num)
    dsimp [mL]; constructor <;> linarith
  have hμF_ind : ∀ t x, μF x t =
      Set.indicator (Set.Icc (mF t - (1 / 4 : ℝ) * Real.exp (-4 * t))
        (mF t + (1 / 4 : ℝ) * Real.exp (-4 * t))) (fun _ ↦ 2 * Real.exp (4 * t)) x := by
    intro t x
    have hpos : 0 < Real.exp (4 * t) := Real.exp_pos _
    have hiff : |Real.exp (4 * t) * (x - mF t)| ≤ 1 / 4 ↔
        x ∈ Set.Icc (mF t - (1 / 4 : ℝ) * Real.exp (-4 * t))
          (mF t + (1 / 4 : ℝ) * Real.exp (-4 * t)) := by
      rw [abs_mul, abs_of_pos hpos]
      have hexp_inv : (Real.exp (4 * t))⁻¹ = Real.exp (-4 * t) := by
        rw [← Real.exp_neg]; ring_nf
      constructor
      · intro h
        have h' : |x - mF t| ≤ (1 / 4 : ℝ) * Real.exp (-4 * t) := by
          calc |x - mF t| = (Real.exp (4 * t))⁻¹ * (Real.exp (4 * t) * |x - mF t|) := by
                field_simp [hpos.ne']
            _ ≤ (Real.exp (4 * t))⁻¹ * (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
            _ = (1 / 4 : ℝ) * Real.exp (-4 * t) := by rw [hexp_inv]; ring
        rcases abs_le.mp h' with ⟨hl, hr⟩
        exact ⟨by linarith, by linarith⟩
      · intro hx
        have h' : |x - mF t| ≤ (1 / 4 : ℝ) * Real.exp (-4 * t) :=
          abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        calc Real.exp (4 * t) * |x - mF t|
            ≤ Real.exp (4 * t) * ((1 / 4 : ℝ) * Real.exp (-4 * t)) :=
              mul_le_mul_of_nonneg_left h' hpos.le
          _ = 1 / 4 := by
              rw [show Real.exp (4 * t) * ((1 / 4 : ℝ) * Real.exp (-4 * t)) =
                (1 / 4 : ℝ) * (Real.exp (4 * t) * Real.exp (-4 * t)) by ring,
                ← Real.exp_add]; simp
    dsimp [μF, μ₀]
    by_cases hx : |Real.exp (4 * t) * (x - mF t)| ≤ 1 / 4
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem (hiff.mp hx)]; ring
    · simp only [hx, ↓reduceIte, mul_zero, Set.indicator_of_notMem (mt hiff.mpr hx)]
  have hμL_ind : ∀ t x, μL x t =
      Set.indicator (Set.Icc (mL t - 1 / 4) (mL t + 1 / 4)) (fun _ ↦ (2 : ℝ)) x := by
    intro t x
    have hiff : |x - mL t| ≤ 1 / 4 ↔ x ∈ Set.Icc (mL t - 1 / 4) (mL t + 1 / 4) := by
      rw [abs_le]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    dsimp [μL, μ₀]
    by_cases hx : |x - mL t| ≤ 1 / 4
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem (hiff.mp hx)]
    · simp only [hx, ↓reduceIte, Set.indicator_of_notMem (mt hiff.mpr hx)]
  have hF_int_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ (g : ℝ → ℝ),
      (∫ x in (-1 : ℝ)..1, g x * μF x t) =
        ∫ y in (-1 / 4 : ℝ)..(1 / 4), g (mF t + Real.exp (-4 * t) * y) * 2 := by
    intro t ht g
    have hexp_le : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hexp_pos : 0 < Real.exp (-4 * t) := Real.exp_pos _
    have hFb := hmF_bds t ht
    have ha : -1 < mF t - (1 / 4 : ℝ) * Real.exp (-4 * t) := by linarith
    have hab : mF t - (1 / 4 : ℝ) * Real.exp (-4 * t) ≤ mF t + (1 / 4 : ℝ) * Real.exp (-4 * t) :=
      by linarith
    have hb : mF t + (1 / 4 : ℝ) * Real.exp (-4 * t) ≤ 1 := by linarith
    have hfn : (fun x ↦ g x * μF x t) =
        Set.indicator (Set.Icc (mF t - (1 / 4 : ℝ) * Real.exp (-4 * t))
          (mF t + (1 / 4 : ℝ) * Real.exp (-4 * t))) (fun x ↦ g x * (2 * Real.exp (4 * t))) := by
      ext x; rw [hμF_ind t x]; simp [Set.indicator_apply]
    rw [hfn, intervalIntegral_indicator_Icc_eq ha hab hb]
    have hch := intervalIntegral.integral_comp_add_mul
      (fun x ↦ g x * (2 * Real.exp (4 * t))) hexp_pos.ne' (mF t)
      (a := (-1 / 4 : ℝ)) (b := 1 / 4)
    have hlim1 : mF t + Real.exp (-4 * t) * (-1 / 4 : ℝ) =
        mF t - (1 / 4 : ℝ) * Real.exp (-4 * t) := by ring
    have hlim2 : mF t + Real.exp (-4 * t) * (1 / 4 : ℝ) =
        mF t + (1 / 4 : ℝ) * Real.exp (-4 * t) := by ring
    rw [hlim1, hlim2] at hch
    have hmul := congrArg (fun z ↦ Real.exp (-4 * t) * z) hch
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul] at hmul
    rw [← hmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp1 : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-4 * t) * (g (mF t + Real.exp (-4 * t) * y) * (2 * Real.exp (4 * t)))
        = g (mF t + Real.exp (-4 * t) * y) * 2 * (Real.exp (-4 * t) * Real.exp (4 * t)) := by ring
      _ = g (mF t + Real.exp (-4 * t) * y) * 2 := by rw [hexp1, mul_one]
  have hL_int_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → ∀ (g : ℝ → ℝ),
      (∫ x in (-1 : ℝ)..1, g x * μL x t) =
        ∫ y in (-1 / 4 : ℝ)..(1 / 4), g (mL t + y) * 2 := by
    intro t ht g
    have hLb := hmL_bds t ht
    have ha : -1 < mL t - 1 / 4 := by linarith
    have hab : mL t - 1 / 4 ≤ mL t + 1 / 4 := by linarith
    have hb : mL t + 1 / 4 ≤ 1 := by linarith
    have hfn : (fun x ↦ g x * μL x t) =
        Set.indicator (Set.Icc (mL t - 1 / 4) (mL t + 1 / 4)) (fun x ↦ g x * 2) := by
      ext x; rw [hμL_ind t x]; simp [Set.indicator_apply]
    rw [hfn, intervalIntegral_indicator_Icc_eq ha hab hb]
    have hch := intervalIntegral.integral_comp_add_left (fun x ↦ g x * 2) (mL t)
      (a := (-1 / 4 : ℝ)) (b := 1 / 4)
    have hlim1 : mL t + (-1 / 4 : ℝ) = mL t - 1 / 4 := by ring
    have hlim2 : mL t + (1 / 4 : ℝ) = mL t + 1 / 4 := by ring
    rw [hlim1, hlim2] at hch
    exact hch.symm
  have hmeanF : ∀ t ∈ Set.Icc (0 : ℝ) T, lfDensityMean 1 (fun x ↦ μF x t) = mF t := fun t ht ↦ by
    have hfn : (fun x ↦ x * μF x t) = fun x ↦ id x * μF x t := rfl
    rw [lfDensityMean_def, inv_one, one_mul, hfn, hF_int_eq ht id]
    have hlin : (fun y : ℝ ↦ id (mF t + Real.exp (-4 * t) * y) * 2) =
        fun y ↦ 2 * mF t + (2 * Real.exp (-4 * t)) * y := by ext y; simp; ring
    rw [hlin, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  have hmeanL : ∀ t ∈ Set.Icc (0 : ℝ) T, lfDensityMean 1 (fun x ↦ μL x t) = mL t := fun t ht ↦ by
    have hfn : (fun x ↦ x * μL x t) = fun x ↦ id x * μL x t := rfl
    rw [lfDensityMean_def, inv_one, one_mul, hfn, hL_int_eq ht id]
    have hlin : (fun y : ℝ ↦ id (mL t + y) * 2) = fun y ↦ 2 * mL t + 2 * y := by
      ext y; simp; ring
    rw [hlin, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  have hmassF : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ x in (-1 : ℝ)..1, μF x t) = 1 := fun t ht ↦ by
    have hfn : (fun x ↦ μF x t) = fun x ↦ (1 : ℝ) * μF x t := by ext x; ring
    rw [hfn, hF_int_eq ht (fun _ ↦ 1)]
    simp only [one_mul, intervalIntegral.integral_const]; norm_num
  have hmassL : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ x in (-1 : ℝ)..1, μL x t) = 1 := fun t ht ↦ by
    have hfn : (fun x ↦ μL x t) = fun x ↦ (1 : ℝ) * μL x t := by ext x; ring
    rw [hfn, hL_int_eq ht (fun _ ↦ 1)]
    simp only [one_mul, intervalIntegral.integral_const]; norm_num
  have hintF : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun x ↦ μF x t) volume (-1) 1 := fun t _ ↦ by
    have hfn : (fun x ↦ μF x t) =
        Set.indicator (Set.Icc (mF t - (1 / 4 : ℝ) * Real.exp (-4 * t))
          (mF t + (1 / 4 : ℝ) * Real.exp (-4 * t))) (fun _ ↦ 2 * Real.exp (4 * t)) :=
      funext (hμF_ind t)
    rw [hfn]
    exact integrable_indicator_Icc intervalIntegrable_const
  have hintL : ∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun x ↦ μL x t) volume (-1) 1 := fun t _ ↦ by
    have hfn : (fun x ↦ μL x t) =
        Set.indicator (Set.Icc (mL t - 1 / 4) (mL t + 1 / 4)) (fun _ ↦ (2 : ℝ)) :=
      funext (hμL_ind t)
    rw [hfn]
    exact integrable_indicator_Icc intervalIntegrable_const
  have hnnF : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μF x t := fun t _ x _ ↦ by
    dsimp [μF, μ₀]; split_ifs <;> positivity
  have hnnL : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ μL x t := fun t _ x _ ↦ by
    dsimp [μL, μ₀]; split_ifs <;> positivity
  have hmL_mem : ∀ t ∈ Set.Icc (0 : ℝ) T,
      lfDensityMean 1 (fun x ↦ μL x t) ∈ Set.Icc (-1 : ℝ) 1 := fun t ht ↦ by
    rw [hmeanL t ht]
    have hLb := hmL_bds t ht
    exact ⟨by linarith, by linarith⟩
  have hmL0 : lfDensityMean 1 (fun x ↦ μL x 0) = 1 / 4 := by
    rw [hmeanL 0 ⟨le_rfl, hT.le⟩]; simp [mL]
  have hmLT : lfDensityMean 1 (fun x ↦ μL x T) = 3 / 8 := by
    rw [hmeanL T ⟨hT.le, le_rfl⟩]
    dsimp [mL, T]
    rw [show 3 * ((1 / 3 : ℝ) * Real.log (3 / 2)) = Real.log (3 / 2) by ring,
      Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hT, ⟨fun t ht ↦ ⟨hnnF t ht, hmassF t ht, hintF t ht, hnnL t ht, hmassL t ht, hintL t ht⟩,
    fun θ hθ t ht ↦ ?_⟩,
    fun t ht ↦ ⟨hmeanF t ht, hmeanL t ht, hmL_mem t ht⟩, hmL0, hmLT⟩
  have hmF_d : ∀ s, HasDerivAt mF (3 * mF s) s := fun s ↦ by
    have hd := ((hasDerivAt_exp (3 * s)).comp s ((hasDerivAt_id s).const_mul 3)).const_mul
      (1 / 8 : ℝ)
    exact hd.congr_deriv (by dsimp [mF]; ring)
  have hmL_d : ∀ s, HasDerivAt mL (3 * mL s) s := fun s ↦ by
    have hd := ((hasDerivAt_exp (3 * s)).comp s ((hasDerivAt_id s).const_mul 3)).const_mul
      (1 / 4 : ℝ)
    exact hd.congr_deriv (by dsimp [mL]; ring)
  have hbeta_d : ∀ s, HasDerivAt (fun u ↦ Real.exp (-4 * u)) (-4 * Real.exp (-4 * s)) s :=
    fun s ↦ ((hasDerivAt_exp (-4 * s)).comp s ((hasDerivAt_id s).const_mul (-4))).congr_deriv
      (by ring)
  have h1F := intervalIntegrable_id_mul' (hintF t ht)
  have h1L := intervalIntegrable_id_mul' (hintL t ht)
  have hI1F : (∫ x in (-1 : ℝ)..1, x * μF x t) = mF t := by
    have := hmeanF t ht; rwa [lfDensityMean_def, inv_one, one_mul] at this
  have hI1L : (∫ x in (-1 : ℝ)..1, x * μL x t) = mL t := by
    have := hmeanL t ht; rwa [lfDensityMean_def, inv_one, one_mul] at this
  have hmL_eq_2mF : mL t = 2 * mF t := by dsimp [mL, mF]; ring
  constructor
  · have hd_box := (hasDerivAt_shifted_box_integral hθ mF (fun s ↦ Real.exp (-4 * s))
      (fun s ↦ 3 * mF s) (fun s ↦ -4 * Real.exp (-4 * s)) hmF_d hbeta_d
      (by fun_prop) (by fun_prop) t).hasDerivWithinAt (s := Set.Icc 0 T)
    have hd_congr : HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μF x s)
        (∫ y in (-1 / 4 : ℝ)..(1 / 4),
          deriv θ (mF t + Real.exp (-4 * t) * y) *
            (3 * mF t + -4 * Real.exp (-4 * t) * y) * 2) (Set.Icc 0 T) t :=
      hd_box.congr (fun s hs ↦ hF_int_eq hs θ) (hF_int_eq ht θ)
    refine hd_congr.congr_deriv ?_
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, intervalIntegral.integral_zero,
      add_zero]
    have hdrift_eq : ∀ x : ℝ,
        deriv θ x * ((1 / 1) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x +
          (1 / (1 / 3)) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) =
        deriv θ x * (7 * mF t - 4 * x) := fun x ↦ by
      rw [lfInteractionDrift_const_one (hintF t ht) h1F x,
        lfInteractionDrift_const_one (hintL t ht) h1L x,
        hmassF t ht, hmassL t ht, hI1F, hI1L, hmL_eq_2mF]
      ring
    have hg_int := hF_int_eq ht (fun x ↦ deriv θ x * (7 * mF t - 4 * x))
    rw [show (fun x ↦ deriv θ x *
          ((1 / 1) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μF y t) x +
           (1 / (1 / 3)) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μF x t) =
        fun x ↦ (deriv θ x * (7 * mF t - 4 * x)) * μF x t from by
      ext x; rw [hdrift_eq x]]
    rw [hg_int]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  · have hd_box := (hasDerivAt_shifted_box_integral hθ mL (fun _ ↦ (1 : ℝ))
      (fun s ↦ 3 * mL s) (fun _ ↦ (0 : ℝ)) hmL_d (fun _ ↦ hasDerivAt_const _ _)
      (by fun_prop) continuous_const t).hasDerivWithinAt (s := Set.Icc 0 T)
    have hd_congr : HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, θ x * μL x s)
        (∫ y in (-1 / 4 : ℝ)..(1 / 4),
          deriv θ (mL t + 1 * y) * (3 * mL t + 0 * y) * 2) (Set.Icc 0 T) t :=
      hd_box.congr (fun s hs ↦ by simpa only [one_mul] using hL_int_eq hs θ)
        (by simpa only [one_mul] using hL_int_eq ht θ)
    refine hd_congr.congr_deriv ?_
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, intervalIntegral.integral_zero,
      add_zero]
    have hdrift_eq : ∀ x : ℝ,
        deriv θ x * ((1 / (1 / 2)) * lfControlDrift (1 / 2) (1 / 2) 2 0
          (lfDensityMean 1 (fun y ↦ μF y t)) (lfDensityMean 1 (fun y ↦ μL y t)) x +
          (1 / (1 / 2)) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) =
        deriv θ x * (3 * mL t) := fun x ↦ by
      rw [hmeanF t ht, hmeanL t ht, lfControlDrift_def,
        lfInteractionDrift_const_one (hintL t ht) h1L x, hmassL t ht, hI1L, hmL_eq_2mF]
      ring
    have hg_int := hL_int_eq ht (fun x ↦ deriv θ x * (3 * mL t))
    rw [show (fun x ↦ deriv θ x * ((1 / (1 / 2)) * lfControlDrift (1 / 2) (1 / 2) 2 0
          (lfDensityMean 1 (fun y ↦ μF y t)) (lfDensityMean 1 (fun y ↦ μL y t)) x +
          (1 / (1 / 2)) * lfInteractionDrift (fun _ ↦ 1) (fun y ↦ μL y t) x) * μL x t) =
        fun x ↦ (deriv θ x * (3 * mL t)) * μL x t from by
      ext x; rw [hdrift_eq x]]
    rw [hg_int]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring

end MacroscopicLeadersFollowers

end Papers.arxiv_2601_07619
