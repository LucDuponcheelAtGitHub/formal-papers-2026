module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonILogBounds

/-!
# Residual Decomposition and Term Expectation Bounds for OptMuon-I

Definitions of the residual decomposition terms `optMuonII`, `optMuonIJ`, `optMuonIK`, the scaled
momentum term `optMuonIR`, and the scaled potential `optMuonIP` ($P_t := \|S_t\|_F^2 /
\sqrt{\alpha_t}$), together with their first- and second-moment bounds for OptMuon-I (`q = 2 / 3`)
from Appendix D.5–D.6 of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for
Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonIITerm`, `Papers.arxiv_2606_08783.optMuonII`,
  `Papers.arxiv_2606_08783.optMuonIJTerm`, `Papers.arxiv_2606_08783.optMuonIJ`,
  `Papers.arxiv_2606_08783.optMuonIKTerm`, `Papers.arxiv_2606_08783.optMuonIK`,
  `Papers.arxiv_2606_08783.optMuonIRTerm`, `Papers.arxiv_2606_08783.optMuonIR`,
  `Papers.arxiv_2606_08783.optMuonIP`: residual decomposition and potential terms.
* `Papers.arxiv_2606_08783.optMuonI_B_div_sqrt_alpha_eq`: exact identity
  $B_t / \sqrt{\alpha_t} = I_t + J_t + K_t$.
* `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonIRTerm`,
  `Papers.arxiv_2606_08783.stronglyMeasurable_optMuonIKTerm`: adaptedness of `R_t` and `K_t`.
* `Papers.arxiv_2606_08783.optMuonI_II_expect_props`,
  `Papers.arxiv_2606_08783.optMuonI_IJ_expect_props`: $L^1$ and $L^2$ bounds on cumulative
  `I` and `J` sums.
* `Papers.arxiv_2606_08783.optMuonIKTerm_abs_le_ae`, `Papers.arxiv_2606_08783.optMuonIK_bdd_ae`,
  `Papers.arxiv_2606_08783.optMuonIK_expect_zero`: boundedness and zero expectation of the
  martingale-difference sum `K`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-- First residual summand $I_t := 2 \alpha_t^2 \|\varepsilon_t\|_F^2 / \sqrt{\alpha_t}$ in the
decomposition of $B_t / \sqrt{\alpha_t}$. -/
noncomputable def optMuonIITerm {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 *
    ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)

/-- Unapplied unfolding equation for `optMuonIITerm`. -/
theorem optMuonIITerm_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIITerm gradf sgrad orth θ X₁ ξ = fun t ω ↦
      2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by rfl

/-- Evaluation of `optMuonIITerm`. -/
@[simp, grind =] theorem optMuonIITerm_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIITerm gradf sgrad orth θ X₁ ξ t ω =
      2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by rfl

/-- Cumulative sum $\sum_{i=1}^t I_i$ in the residual decomposition of OptMuon-I. -/
noncomputable def optMuonII {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Icc 1 t, optMuonIITerm gradf sgrad orth θ X₁ ξ i ω

/-- Unapplied unfolding equation for `optMuonII`. -/
theorem optMuonII_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonII gradf sgrad orth θ X₁ ξ = fun t ω ↦
      ∑ i ∈ Icc 1 t, optMuonIITerm gradf sgrad orth θ X₁ ξ i ω := by rfl

/-- Evaluation of `optMuonII`. -/
@[simp, grind =] theorem optMuonII_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonII gradf sgrad orth θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t, optMuonIITerm gradf sgrad orth θ X₁ ξ i ω := by rfl

/-- Second residual summand $J_t := 8 \delta \gamma_{t-1}^2 \|M_{t-1}\|_F^2 / \sqrt{\alpha_t}$
in the decomposition of $B_t / \sqrt{\alpha_t}$. -/
noncomputable def optMuonIJTerm {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
    ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)

/-- Unapplied unfolding equation for `optMuonIJTerm`. -/
theorem optMuonIJTerm_def {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIJTerm sgrad orth L θ X₁ ξ = fun t ω ↦
      8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by rfl

/-- Evaluation of `optMuonIJTerm`. -/
@[simp, grind =] theorem optMuonIJTerm_apply {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIJTerm sgrad orth L θ X₁ ξ t ω =
      8 * ((n : ℝ) * L ^ 2 * θ ^ 2) * optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by rfl

/-- Cumulative sum $\sum_{i=1}^t J_i$ in the residual decomposition of OptMuon-I. -/
noncomputable def optMuonIJ {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Icc 1 t, optMuonIJTerm sgrad orth L θ X₁ ξ i ω

/-- Unapplied unfolding equation for `optMuonIJ`. -/
theorem optMuonIJ_def {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIJ sgrad orth L θ X₁ ξ = fun t ω ↦
      ∑ i ∈ Icc 1 t, optMuonIJTerm sgrad orth L θ X₁ ξ i ω := by rfl

/-- Evaluation of `optMuonIJ`. -/
@[simp, grind =] theorem optMuonIJ_apply {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIJ sgrad orth L θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t, optMuonIJTerm sgrad orth L θ X₁ ξ i ω := by rfl

/-- Third residual summand (martingale difference) $K_t$ in the decomposition of
$B_t / \sqrt{\alpha_t}$. -/
noncomputable def optMuonIKTerm {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
    ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
      optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
        (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
          optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ

/-- Unapplied unfolding equation for `optMuonIKTerm`. -/
theorem optMuonIKTerm_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIKTerm gradf sgrad orth θ X₁ ξ = fun t ω ↦
      2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
        ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
          optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
            (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
              optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ := by rfl

/-- Evaluation of `optMuonIKTerm`. -/
@[simp, grind =] theorem optMuonIKTerm_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω =
      2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
        ⟪optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω,
          optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
            (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
              optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω⟫_ℝ := by rfl

/-- Martingale partial sum $\sum_{i=1}^t K_i$ in the residual decomposition of OptMuon-I. -/
noncomputable def optMuonIK {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Icc 1 t, optMuonIKTerm gradf sgrad orth θ X₁ ξ i ω

/-- Unapplied unfolding equation for `optMuonIK`. -/
theorem optMuonIK_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIK gradf sgrad orth θ X₁ ξ = fun t ω ↦
      ∑ i ∈ Icc 1 t, optMuonIKTerm gradf sgrad orth θ X₁ ξ i ω := by rfl

/-- Evaluation of `optMuonIK`. -/
@[simp, grind =] theorem optMuonIK_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIK gradf sgrad orth θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t, optMuonIKTerm gradf sgrad orth θ X₁ ξ i ω := by rfl

/-- Auxiliary momentum-step summand $R_t := \gamma_{t-1}^2 \|M_{t-1}\|_F^2 / \sqrt{\alpha_{t-1}}$
for OptMuon-I. -/
noncomputable def optMuonIRTerm {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
    ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω)

/-- Unapplied unfolding equation for `optMuonIRTerm`. -/
theorem optMuonIRTerm_def {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIRTerm sgrad orth θ X₁ ξ = fun t ω ↦
      optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω) := by rfl

/-- Evaluation of `optMuonIRTerm`. -/
@[simp, grind =] theorem optMuonIRTerm_apply {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIRTerm sgrad orth θ X₁ ξ t ω =
      optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
        ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ (t - 1) ω) := by rfl

/-- Cumulative sum $\sum_{i=1}^t R_i$ for OptMuon-I. -/
noncomputable def optMuonIR {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Icc 1 t, optMuonIRTerm sgrad orth θ X₁ ξ i ω

/-- Unapplied unfolding equation for `optMuonIR`. -/
theorem optMuonIR_def {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIR sgrad orth θ X₁ ξ = fun t ω ↦
      ∑ i ∈ Icc 1 t, optMuonIRTerm sgrad orth θ X₁ ξ i ω := by rfl

/-- Evaluation of `optMuonIR`. -/
@[simp, grind =] theorem optMuonIR_apply {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIR sgrad orth θ X₁ ξ t ω =
      ∑ i ∈ Icc 1 t, optMuonIRTerm sgrad orth θ X₁ ξ i ω := by rfl

/-- Scaled tracking potential $P_t := \|S_t\|_F^2 / \sqrt{\alpha_t}$ for OptMuon-I. -/
noncomputable def optMuonIP {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
    Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)

/-- Unapplied unfolding equation for `optMuonIP`. -/
theorem optMuonIP_def {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    optMuonIP gradf sgrad orth θ X₁ ξ = fun t ω ↦
      ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by rfl

/-- Evaluation of `optMuonIP`. -/
@[simp, grind =] theorem optMuonIP_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIP gradf sgrad orth θ X₁ ξ t ω =
      ‖optMuonIS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by rfl

/-- Algebraic splitting $B_t / \sqrt{\alpha_t} = I_t + J_t + K_t$. -/
theorem optMuonI_B_div_sqrt_alpha_eq {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIB gradf sgrad orth L θ X₁ ξ t ω / Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) =
      optMuonIITerm gradf sgrad orth θ X₁ ξ t ω + optMuonIJTerm sgrad orth L θ X₁ ξ t ω +
        optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω := by
  rw [optMuonIB_apply, optMuonIITerm_apply, optMuonIJTerm_apply, optMuonIKTerm_apply]; ring

private lemma optMuonI_II_le_six_mul_Y_pathwise {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ hG : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (T : ℕ) (ω : Ω)
    (hG_bdd : ∀ i ∈ Icc 1 T, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ≤ hG) :
    optMuonII gradf sgrad orth θ X₁ ξ T ω ≤
      6 * (1 + hG ^ 2) * optMuonIY gradf sgrad orth θ X₁ ξ T ω := by
  rw [optMuonII_apply, optMuonIY_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rcases Finset.mem_Icc.mp ht with ⟨_, htT⟩
  have hαt := optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω
  have hαn := optMuonIAlpha_pos sgrad orth θ X₁ ξ (t + 1) ω
  have hrat := optMuonIAlpha_prev_div_le_five_thirds sgrad orth θ X₁ ξ (by omega : 1 ≤ t + 1) ω
  simp only [Nat.add_sub_cancel] at hrat
  have hr32 : (optMuonIAlpha sgrad orth θ X₁ ξ t ω /
      optMuonIAlpha sgrad orth θ X₁ ξ (t + 1) ω) ^ (3 / 2 : ℝ) ≤ 3 := by
    have h1 := Real.rpow_le_rpow (div_nonneg hαt.le hαn.le) hrat (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h53 : ((5 / 3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h1.trans (le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h53)
  have hαt_le : optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) ≤
      3 * optMuonIAlpha sgrad orth θ X₁ ξ (t + 1) ω ^ (3 / 2 : ℝ) := by
    have hsq : optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) =
        optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hαt]; norm_num
    have hmul : optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ (3 / 2 : ℝ) =
        (optMuonIAlpha sgrad orth θ X₁ ξ t ω / optMuonIAlpha sgrad orth θ X₁ ξ (t + 1) ω) ^
          (3 / 2 : ℝ) * optMuonIAlpha sgrad orth θ X₁ ξ (t + 1) ω ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow hαt.le hαn.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hαn _).ne']
    rw [hsq, hmul]; exact mul_le_mul_of_nonneg_right hr32 (Real.rpow_nonneg hαn.le _)
  have hαn_ub : optMuonIAlpha sgrad orth θ X₁ ξ (t + 1) ω ^ (3 / 2 : ℝ) ≤
      (1 + hG ^ 2) / (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2) := by
    let g : ℕ → ℝ := fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖
    have hmax : runningMaxSq g t ≤ hG ^ 2 := runningMaxSq_le (sq_nonneg hG) fun i hi1 hit ↦
      pow_le_pow_left₀ (norm_nonneg _) (hG_bdd i (Finset.mem_Icc.mpr ⟨hi1, hit.trans htT⟩)) 2
    have hden_pos : 0 < 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
    rw [optMuonIAlpha_eq_rho, Nat.add_sub_cancel, rho_def,
      ← Real.rpow_mul (div_nonneg (by linarith [runningMaxSq_nonneg g t]) hden_pos.le)]
    norm_num; rw [runningSumSq_def] at hden_pos ⊢
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  rw [optMuonIITerm_apply, optMuonIYTerm_apply]
  have hm := hαt_le.trans (mul_le_mul_of_nonneg_left hαn_ub zero_le_three)
  calc 2 * optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 *
        ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
        Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)
      = 2 * (optMuonIAlpha sgrad orth θ X₁ ξ t ω ^ 2 /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω)) *
          ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 := by ring
    _ ≤ 2 * (3 * ((1 + hG ^ 2) /
          (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2))) *
          ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 := by gcongr
    _ = 6 * (1 + hG ^ 2) * (‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ^ 2 /
          (1 + ∑ i ∈ Icc 1 t, ‖optMuonIG sgrad orth θ X₁ ξ i ω‖ ^ 2)) := by ring

private lemma stronglyMeasurable_optMuonIITerm {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIITerm gradf sgrad orth θ X₁ ξ t) := by
  rw [optMuonIITerm_def]
  have hα := (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth_meas θ X₁ hξ t).mono
    ((sampleFiltration ξ hξ).mono (Nat.sub_le t 1))
  have hε := stronglyMeasurable_optMuonIEps hgrad_meas hsgrad_meas horth_meas θ X₁ hξ t
  exact ((stronglyMeasurable_const.mul (hα.pow 2)).mul
    ((continuous_norm.comp_stronglyMeasurable hε).pow 2)).div
    (Real.continuous_sqrt.comp_stronglyMeasurable hα)

private lemma stronglyMeasurable_optMuonIJTerm {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (L θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ (t - 1)] (optMuonIJTerm sgrad orth L θ X₁ ξ t) := by
  rw [optMuonIJTerm_def]
  exact ((stronglyMeasurable_const.mul
    ((stronglyMeasurable_optMuonIGamma hsgrad_meas horth_meas θ X₁ hξ (t - 1)).pow 2)).mul
    ((continuous_norm.comp_stronglyMeasurable
      (stronglyMeasurable_optMuonIM hsgrad_meas horth_meas θ X₁ hξ (t - 1))).pow 2)).div
    (Real.continuous_sqrt.comp_stronglyMeasurable
      (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth_meas θ X₁ hξ t))

/-- Adaptedness of $R_t$ to $\mathcal{F}_{t-1}$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIRTerm {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ (t - 1)] (optMuonIRTerm sgrad orth θ X₁ ξ t) := by
  rw [optMuonIRTerm_def]
  exact (((stronglyMeasurable_optMuonIGamma hsgrad_meas horth_meas θ X₁ hξ (t - 1)).pow 2).mul
    ((continuous_norm.comp_stronglyMeasurable
      (stronglyMeasurable_optMuonIM hsgrad_meas horth_meas θ X₁ hξ (t - 1))).pow 2)).div
    (Real.continuous_sqrt.comp_stronglyMeasurable
      ((stronglyMeasurable_optMuonIAlpha hsgrad_meas horth_meas θ X₁ hξ (t - 1)).mono
        ((sampleFiltration ξ hξ).mono (Nat.sub_le (t - 1) 1))))

/-- Adaptedness of $K_t$ to $\mathcal{F}_t$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIKTerm {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIKTerm gradf sgrad orth θ X₁ ξ t) := by
  rw [optMuonIKTerm_def]
  have hle := (sampleFiltration ξ hξ).mono (Nat.sub_le t 1)
  have hα := (stronglyMeasurable_optMuonIAlpha hsgrad_meas horth_meas θ X₁ hξ t).mono hle
  have hS :=
    (stronglyMeasurable_optMuonIS hgrad_meas hsgrad_meas horth_meas θ X₁ hξ (t - 1)).mono hle
  have h1mα : StronglyMeasurable[sampleFiltration ξ hξ t] (fun ω ↦
      (1 : ℝ) - optMuonIAlpha sgrad orth θ X₁ ξ t ω) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).sub hα
  have hζ := (stronglyMeasurable_optMuonIEps hgrad_meas hsgrad_meas horth_meas θ X₁ hξ t).sub
    (h1mα.smul (stronglyMeasurable_optMuonIEpsPrev hgrad_meas hsgrad_meas horth_meas θ X₁ hξ t))
  exact (stronglyMeasurable_const.mul (h1mα.div
    (Real.continuous_sqrt.comp_stronglyMeasurable hα))).mul
    (optMuonI_stronglyMeasurable_matrix_inner hS hζ)

/-- $L^1$/$L^2$ integrability and expectation bounds for `optMuonII`. -/
theorem optMuonI_II_expect_props {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    Integrable (optMuonII gradf sgrad orth θ X₁ ξ N) μ ∧
      Integrable (fun ω ↦ optMuonII gradf sgrad orth θ X₁ ξ N ω ^ 2) μ ∧
      (∫ ω, optMuonII gradf sgrad orth θ X₁ ξ N ω ∂μ ≤
        48 * (1 + hG ^ 2) ^ 2 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + N)) ∧
      (∫ ω, optMuonII gradf sgrad orth θ X₁ ξ N ω ^ 2 ∂μ ≤
        optMuonICI hG ^ 2 * Real.log (Real.exp 1 + (N : ℝ)) ^ 2) := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hgrad_meas := measurable_gradf_of_hasLipschitzGrad
    (hsmooth.hasLipschitzGrad hsgrad_meas hVar hBG)
  have hhG := (isBoundedStochGrad_iff.mp hBG).1
  rcases optMuonI_Y_props X₁ (θ := θ) hgrad_meas hsgrad_meas horth.measurable hVar hBG hIID N with
    ⟨-, hY_bdd, hY_int, hY2_int⟩
  have hII_sm : StronglyMeasurable (optMuonII gradf sgrad orth θ X₁ ξ N) := by
    rw [optMuonII_def]
    exact Finset.stronglyMeasurable_fun_sum (Icc 1 N) fun t _ ↦
      (stronglyMeasurable_optMuonIITerm hgrad_meas hsgrad_meas horth.measurable θ X₁
        hIID.measurable t).mono (ℱ.le t)
  have hII_nn : ∀ ω, 0 ≤ optMuonII gradf sgrad orth θ X₁ ξ N ω := fun _ ↦ by
    rw [optMuonII_apply]
    exact Finset.sum_nonneg fun _ _ ↦ by
      rw [optMuonIITerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hae1 : optMuonII gradf sgrad orth θ X₁ ξ N ≤ᵐ[μ]
      fun ω ↦ 6 * (1 + hG ^ 2) * optMuonIY gradf sgrad orth θ X₁ ξ N ω := by
    filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID N] with ω hG_all
    exact optMuonI_II_le_six_mul_Y_pathwise gradf sgrad orth θ hG X₁ ξ N ω
      fun i hi ↦ (hG_all i hi).1
  have hII_bdd : ∀ᵐ ω ∂μ,
      optMuonII gradf sgrad orth θ X₁ ξ N ω ≤ 6 * (1 + hG ^ 2) * ((N : ℝ) * (4 * hG ^ 2)) := by
    filter_upwards [hae1, hY_bdd] with ω h1 hY
    exact h1.trans (mul_le_mul_of_nonneg_left (hY N le_rfl) (by positivity))
  have hII_int : Integrable (optMuonII gradf sgrad orth θ X₁ ξ N) μ :=
    optMuonI_integrable_of_sm_ae_bound hII_sm (by
      filter_upwards [hII_bdd] with ω hω; rw [abs_of_nonneg (hII_nn ω)]; exact hω)
  have hII2_int : Integrable (fun ω ↦ optMuonII gradf sgrad orth θ X₁ ξ N ω ^ 2) μ :=
    optMuonI_integrable_of_sm_ae_bound (hII_sm.pow 2) (by
      filter_upwards [hII_bdd] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hII_nn ω) hω 2)
  have h1 := (integral_mono_ae hII_int (hY_int.const_mul _) hae1).trans_eq
    (integral_const_mul _ _)
  have hYe := optMuonI_Y_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas hIID N
  have hae2 : (fun ω ↦ optMuonII gradf sgrad orth θ X₁ ξ N ω ^ 2) ≤ᵐ[μ]
      fun ω ↦ (36 * (1 + hG ^ 2) ^ 2) * optMuonIY gradf sgrad orth θ X₁ ξ N ω ^ 2 := by
    filter_upwards [hae1] with ω hω
    exact (pow_le_pow_left₀ (hII_nn ω) hω 2).trans_eq (by ring)
  have h2 := (integral_mono_ae hII2_int (hY2_int.const_mul _) hae2).trans_eq
    (integral_const_mul _ _)
  have hY2e := optMuonI_Y_sq_expect_le (θ := θ) (X₁ := X₁) hsmooth hVar hBG horth hsgrad_meas
    hIID N
  refine ⟨hII_int, hII2_int, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hYe (show 0 ≤ 6 * (1 + hG ^ 2) by positivity)]
  · rw [optMuonICI_apply]
    exact (h2.trans (mul_le_mul_of_nonneg_left hY2e (by positivity))).trans_eq (by ring)

/-- Almost-sure, $L^1$, and $L^2$ bounds for `optMuonIJ`. -/
theorem optMuonI_IJ_expect_props {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {L θ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (horth : IsPolarOrth orth)
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    (∀ᵐ ω ∂μ, optMuonIJ sgrad orth L θ X₁ ξ N ω ≤ 32 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
        Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) *
        Real.log (Real.exp 1 + (N : ℝ))) ∧
      Integrable (optMuonIJ sgrad orth L θ X₁ ξ N) μ ∧
      Integrable (fun ω ↦ optMuonIJ sgrad orth L θ X₁ ξ N ω ^ 2) μ ∧
      (∫ ω, optMuonIJ sgrad orth L θ X₁ ξ N ω ∂μ ≤ 32 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
        Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) *
        Real.log (Real.exp 1 + (N : ℝ))) ∧
      (∫ ω, optMuonIJ sgrad orth L θ X₁ ξ N ω ^ 2 ∂μ ≤
        optMuonICJ n L θ hG ^ 2 * Real.log (Real.exp 1 + (N : ℝ)) ^ 2) := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hsm : StronglyMeasurable (optMuonIJ sgrad orth L θ X₁ ξ N) := by
    rw [optMuonIJ_def]
    exact Finset.stronglyMeasurable_fun_sum (Icc 1 N) fun t _ ↦
      (stronglyMeasurable_optMuonIJTerm hsgrad_meas horth.measurable L θ X₁
        hIID.measurable t).mono (ℱ.le (t - 1))
  have hae : ∀ᵐ ω ∂μ, optMuonIJ sgrad orth L θ X₁ ξ N ω ≤ 32 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
      Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) *
      Real.log (Real.exp 1 + (N : ℝ)) := by
    filter_upwards [optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID N] with ω hG_all
    have hpw := optMuonI_sum_gamma_prev_sq_M_prev_sq_div_sqrt_alpha_le_pathwise hsmooth horth
      (T := N) (ω := ω) fun i hi ↦ (hG_all i hi).1
    have heq : optMuonIJ sgrad orth L θ X₁ ξ N ω = 8 * ((n : ℝ) * L ^ 2 * θ ^ 2) *
        ∑ t ∈ Icc 1 N, optMuonIGamma sgrad orth θ X₁ ξ (t - 1) ω ^ 2 *
          ‖optMuonIM sgrad orth θ X₁ ξ (t - 1) ω‖ ^ 2 /
          Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω) := by
      rw [optMuonIJ_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [optMuonIJTerm_apply]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hpw (by positivity)).trans_eq (by ring)
  have hnn : ∀ ω, 0 ≤ optMuonIJ sgrad orth L θ X₁ ξ N ω := fun _ ↦ by
    rw [optMuonIJ_apply]
    exact Finset.sum_nonneg fun _ _ ↦ by
      rw [optMuonIJTerm_apply]; exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hJ_int : Integrable (optMuonIJ sgrad orth L θ X₁ ξ N) μ :=
    optMuonI_integrable_of_sm_ae_bound hsm (by
      filter_upwards [hae] with ω hω; rw [abs_of_nonneg (hnn ω)]; exact hω)
  have hJ2_int : Integrable (fun ω ↦ optMuonIJ sgrad orth L θ X₁ ξ N ω ^ 2) μ :=
    optMuonI_integrable_of_sm_ae_bound (hsm.pow 2) (by
      filter_upwards [hae] with ω hω
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hnn ω) hω 2)
  have hJ_exp := (integral_mono_ae hJ_int (integrable_const _) hae).trans_eq (by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  have hκ := optMuonIKappa_ge_24 n L θ hG
  have hlogκ : 0 ≤ Real.log (Real.exp 1 + optMuonIKappa n L θ hG * (1 + hG ^ 2)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (by positivity)).trans' zero_le_one
  have hlogN : 0 ≤ Real.log (Real.exp 1 + (N : ℝ)) :=
    (optMuonI_one_le_log_exp_add_of_nonneg (Nat.cast_nonneg N)).trans' zero_le_one
  have hδ : 0 ≤ (n : ℝ) * L ^ 2 * θ ^ 2 := by positivity
  have hae2 : (fun ω ↦ optMuonIJ sgrad orth L θ X₁ ξ N ω ^ 2) ≤ᵐ[μ]
      fun _ ↦ optMuonICJ n L θ hG ^ 2 * Real.log (Real.exp 1 + (N : ℝ)) ^ 2 := by
    filter_upwards [hae] with ω hω
    have hle : optMuonIJ sgrad orth L θ X₁ ξ N ω ≤
        optMuonICJ n L θ hG * Real.log (Real.exp 1 + (N : ℝ)) := by
      rw [optMuonICJ_apply]; exact hω.trans (by nlinarith [mul_nonneg hlogκ hlogN])
    exact (pow_le_pow_left₀ (hnn ω) hle 2).trans_eq (by ring)
  exact ⟨hae, hJ_int, hJ2_int, hJ_exp, (integral_mono_ae hJ2_int (integrable_const _)
    hae2).trans_eq (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])⟩

/-- Almost-sure absolute bound on each martingale-difference term `optMuonIKTerm`. -/
theorem optMuonIKTerm_abs_le_ae {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂μ, |optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω| ≤
      2 * (1 + (t : ℝ)) ^ (1 / 3 : ℝ) * ((2 * (t : ℝ) + 1) * hG * (4 * hG)) := by
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  filter_upwards [optMuonI_ae_norm_M_le (T := t) hBG hIID,
    optMuonI_ae_forall_Icc_norm_G orth θ X₁ hBG hIID t] with ω hM hG_all
  have hmem : t ∈ Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  have h1m0 : 0 ≤ 1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω :=
    sub_nonneg.mpr (optMuonIAlpha_le_one sgrad orth θ X₁ ξ t ω)
  have h1m1 : 1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω ≤ 1 := by
    linarith [optMuonIAlpha_pos sgrad orth θ X₁ ξ t ω]
  have hfac : |2 * ((1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) /
      Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))| ≤ 2 * (1 + (t : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul h1m1
      (inv_sqrt_optMuonIAlpha_le sgrad orth θ X₁ ξ t ω)
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) zero_le_one).trans_eq (one_mul _)) zero_le_two
  have hS : ‖optMuonIS gradf sgrad orth θ X₁ ξ (t - 1) ω‖ ≤ (2 * (t : ℝ) + 1) * hG := by
    rw [optMuonIS_apply]
    have h1 := (hM (t - 1) (Nat.sub_le t 1)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le t 1 : ((t - 1 : ℕ) : ℝ) ≤ t)
        zero_le_two) (isBoundedStochGrad_iff.mp hBG).1.le)
    exact ((norm_sub_le _ _).trans (add_le_add h1
      (hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)))).trans_eq (by ring)
  have hζ : ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω -
      (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
        optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤ 4 * hG := by
    have he1 : ‖optMuonIEps gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG := by
      rw [optMuonIEps_apply]; exact (norm_sub_le _ _).trans <| by
        linarith [(hG_all t hmem).1, hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ t ω)]
    have he2 : ‖optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG := by
      rw [optMuonIEpsPrev_apply]; exact (norm_sub_le _ _).trans <| by
        linarith [(hG_all t hmem).2, hgrad_bdd (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)]
    have hsm : ‖(1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
        optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω‖ ≤ 2 * hG := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1m0]
      exact (mul_le_mul h1m1 he2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  rw [optMuonIKTerm_apply, abs_mul]
  exact mul_le_mul hfac ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hS hζ (norm_nonneg _) (by positivity))) (abs_nonneg _) (by positivity)

/-- Uniform almost-sure bound on `|optMuonIK ... t ω|` over `t ≤ T`. -/
theorem optMuonIK_bdd_ae {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∃ CK, 0 ≤ CK ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T, |optMuonIK gradf sgrad orth θ X₁ ξ t ω| ≤ CK := by
  let B := fun i : ℕ ↦ 2 * (1 + (i : ℝ)) ^ (1 / 3 : ℝ) * ((2 * (i : ℝ) + 1) * hG * (4 * hG))
  have hhG := (isBoundedStochGrad_iff.mp hBG).1.le
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ by dsimp only [B]; positivity
  refine ⟨∑ i ∈ Icc 1 T, B i, Finset.sum_nonneg fun i _ ↦ hB0 i, ?_⟩
  filter_upwards [(Icc 1 T).eventually_all.mpr fun i hi ↦
    optMuonIKTerm_abs_le_ae X₁ hsgrad_meas hVar hBG hIID (Finset.mem_Icc.mp hi).1] with ω hω t htT
  rw [optMuonIK_apply]
  calc |∑ i ∈ Icc 1 t, optMuonIKTerm gradf sgrad orth θ X₁ ξ i ω|
      ≤ ∑ i ∈ Icc 1 t, |optMuonIKTerm gradf sgrad orth θ X₁ ξ i ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Icc 1 t, B i := Finset.sum_le_sum fun i hi ↦ hω i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans htT⟩)
    _ ≤ ∑ i ∈ Icc 1 T, B i := Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htT)
        fun i _ _ ↦ hB0 i

/-- Integrability and zero expectation of the martingale sum `optMuonIK`. -/
theorem optMuonIK_expect_zero {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {m n : ℕ} {gradf orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {θ σ hG : ℝ} (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hgrad_meas : Measurable gradf) (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (horth_meas : Measurable orth) (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (hIID : IsIIDSampleSeq μ 𝒟 ξ) (N : ℕ) :
    Integrable (optMuonIK gradf sgrad orth θ X₁ ξ N) μ ∧
      ∫ ω, optMuonIK gradf sgrad orth θ X₁ ξ N ω ∂μ = 0 := by
  let ℱ := sampleFiltration ξ hIID.measurable
  have hterm : ∀ t ∈ Icc 1 N, Integrable (optMuonIKTerm gradf sgrad orth θ X₁ ξ t) μ :=
    fun t ht ↦ optMuonI_integrable_of_sm_ae_bound
      ((stronglyMeasurable_optMuonIKTerm hgrad_meas hsgrad_meas horth_meas θ X₁
        hIID.measurable t).mono (ℱ.le t))
      (optMuonIKTerm_abs_le_ae X₁ hsgrad_meas hVar hBG hIID (Finset.mem_Icc.mp ht).1)
  have heq : optMuonIK gradf sgrad orth θ X₁ ξ N =
      fun ω ↦ ∑ t ∈ Icc 1 N, optMuonIKTerm gradf sgrad orth θ X₁ ξ t ω := by
    ext ω; exact optMuonIK_apply ..
  rw [heq]
  refine ⟨integrable_finsetSum (Icc 1 N) hterm, ?_⟩
  rw [integral_finsetSum (Icc 1 N) hterm]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  simpa only [one_mul, optMuonIKTerm_apply] using integral_mul_optMuonIK_eq_zero hgrad_meas
    hsgrad_meas horth_meas hVar hBG hIID (Finset.mem_Icc.mp ht).1 (W := fun _ ↦ (1 : ℝ)) (BW := 1)
    stronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ by norm_num)

end Papers.arxiv_2606_08783
