module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2605_10288.TrackingBounds

import Mathlib.Tactic.Positivity

/-!
# BROS Single-Loop Convergence Rates, Randomized Stopping, and Projection-Ratio Scaling

Non-asymptotic convergence rate theory for `BrosFilteredProcess` from *BROS: Bias-Corrected
Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization* (`arXiv:2605.10288v2`):

* stepsize thresholds `barBeta`, `barGamma`, `barAlpha`, coupling coefficient `rho0`, aggregated
  constants `B0`, `B1`, `Ah0`, `Ah1`, `Ah2`, and strictly positive `rateC0`, `rateC1` (Lemma 5,
  Theorem 2),
* explicit feasible coupling constants `feasibleC1`, `feasibleC2`, `feasibleC3` establishing
  $\rho_0 \le 1 / 8$ (Remark 1),
* closed tracking sums `sum_range_errBias_le`, `sum_range_errH_closed_le`,
  `sum_range_errX_closed_le`, average Lyapunov and stationarity rates `avg_expLyapunov_le` and
  `avg_expGradSq_le`, plus product-measure and independent random-stopping bounds (Theorem 2),
* explicit constant stepsize `explicitConstStepsize`, $\mathcal{O}(K^{-1/2})$ rates, and
  $\mathcal{O}(\varepsilon^{-2})$ sample complexity (Corollary 1),
* genuinely $\omega_P$-independent constants `brosBaseC1Factor`, `brosBaseC2`, `brosBaseC3`,
  `brosBaseBarAlpha`, `brosBaseC0`, `brosBaseC1`, establishing the $(1 + \omega_P^3)$ stepsize
  ceiling, $(1 + \omega_P^2)/(K \alpha) + (1 + \omega_P^4) \alpha$ rate,
  $\mathcal{O}((1 + \omega_P^4) K^{-1/2})$ convergence, and
  $\mathcal{O}((1 + \omega_P^4)^2 \varepsilon^{-2})$ complexity (Theorem 1).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-! ### 1. Convergence Constants and Stepsize Thresholds -/

section ConvergenceConstants

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace BilevelSmoothModel

variable (M : BilevelSmoothModel X Y)

/-- Lower-level stepsize threshold
$\bar\beta := \min\{2 / (\mu_g + L_{g,1}),\, 1 / (4 \mu_g),\, \mu_g / (8 \Lambda_Y)\}$. -/
def barBeta (ω_P : ℝ) : ℝ :=
  min (min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)))
    (if M.lambdaY ω_P ≤ 0 then 1 / (4 * M.μ_g) else M.μ_g / (8 * M.lambdaY ω_P))
theorem barBeta_def (ω_P : ℝ) : M.barBeta ω_P =
    min (min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)))
      (if M.lambdaY ω_P ≤ 0 then 1 / (4 * M.μ_g) else M.μ_g / (8 * M.lambdaY ω_P)) := rfl

/-- Strict positivity $\bar\beta > 0$ for every $\omega_P \ge 1$. -/
theorem barBeta_pos {ω_P : ℝ} (hω : 1 ≤ ω_P) : 0 < M.barBeta ω_P := by
  rw [barBeta_def]; have hμ := M.μ_g_pos; have hL := M.L_g1_pos
  refine lt_min (lt_min (by positivity) (by positivity)) ?_
  rcases (M.lambdaY_nonneg hω).eq_or_lt with h0 | hpos
  · simp only [← h0, le_refl, ↓reduceIte]; positivity
  · simp only [not_le.2 hpos, ↓reduceIte]; positivity

/-- Any $\beta \le \bar\beta(\omega_P)$ satisfies $\beta \le 2 / (\mu_g + L_{g,1})$. -/
theorem le_two_div_add_of_le_barBeta {ω_P β : ℝ} (hβ : β ≤ M.barBeta ω_P) :
    β ≤ 2 / (M.μ_g + M.L_g1) := hβ.trans ((min_le_left _ _).trans (min_le_left _ _))

/-- Any $\beta \le \bar\beta(\omega_P)$ satisfies $\beta \mu_g \le 1 / 4$. -/
theorem mul_μ_g_le_quarter_of_le_barBeta {ω_P β : ℝ} (hβ : β ≤ M.barBeta ω_P) :
    β * M.μ_g ≤ 1 / 4 := by
  have hle : β ≤ 1 / (4 * M.μ_g) := hβ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ := M.μ_g_pos; linarith [(le_div_iff₀ (by positivity : 0 < 4 * M.μ_g)).1 hle]

/-- Any $0 \le \beta \le \bar\beta(\omega_P)$ satisfies $\beta \Lambda_Y \le \mu_g / 8$. -/
theorem mul_lambdaY_le_of_le_barBeta {ω_P β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ M.barBeta ω_P) :
    β * M.lambdaY ω_P ≤ M.μ_g / 8 := by
  have hle := hβ.trans (min_le_right _ _); have hμ := M.μ_g_pos
  split_ifs at hle with h
  · linarith [mul_nonpos_of_nonneg_of_nonpos hβ₀ h]
  · have : 0 < M.lambdaY ω_P := lt_of_not_ge h
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * M.lambdaY ω_P)).1 hle]

/-- Auxiliary-level stepsize threshold
$\bar\gamma := \min\{1 / (4 \mu_g),\, 1 / L_{g,1},\, \mu_g / (16 \Lambda_Z)\}$. -/
def barGamma (Λ_S : ℝ) : ℝ :=
  min (min (1 / (4 * M.μ_g)) (1 / M.L_g1))
    (if lambdaZ Λ_S ≤ 0 then 1 / (4 * M.μ_g) else M.μ_g / (16 * lambdaZ Λ_S))
theorem barGamma_def (Λ_S : ℝ) : M.barGamma Λ_S =
    min (min (1 / (4 * M.μ_g)) (1 / M.L_g1))
      (if lambdaZ Λ_S ≤ 0 then 1 / (4 * M.μ_g) else M.μ_g / (16 * lambdaZ Λ_S)) := rfl

/-- Strict positivity $\bar\gamma > 0$ for every $\Lambda_S \ge 0$. -/
theorem barGamma_pos {Λ_S : ℝ} (hΛ : 0 ≤ Λ_S) : 0 < M.barGamma Λ_S := by
  rw [barGamma_def]; have hμ := M.μ_g_pos; have hL := M.L_g1_pos
  refine lt_min (lt_min (by positivity) (by positivity)) ?_
  rcases (lambdaZ_nonneg hΛ).eq_or_lt with h0 | hpos
  · simp only [← h0, le_refl, ↓reduceIte]; positivity
  · simp only [not_le.2 hpos, ↓reduceIte]; positivity

/-- Any $\gamma \le \bar\gamma(\Lambda_S)$ satisfies $\gamma \le 1 / L_{g,1}$. -/
theorem le_inv_L_g1_of_le_barGamma {Λ_S γ : ℝ} (hγ : γ ≤ M.barGamma Λ_S) : γ ≤ 1 / M.L_g1 :=
  hγ.trans ((min_le_left _ _).trans (min_le_right _ _))

/-- Any $\gamma \le \bar\gamma(\Lambda_S)$ satisfies $\gamma \mu_g \le 1 / 4$. -/
theorem mul_μ_g_le_quarter_of_le_barGamma {Λ_S γ : ℝ} (hγ : γ ≤ M.barGamma Λ_S) :
    γ * M.μ_g ≤ 1 / 4 := by
  have hle : γ ≤ 1 / (4 * M.μ_g) := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ := M.μ_g_pos; linarith [(le_div_iff₀ (by positivity : 0 < 4 * M.μ_g)).1 hle]

/-- Any $0 \le \gamma \le \bar\gamma(\Lambda_S)$ satisfies $\gamma \Lambda_Z \le \mu_g / 16$. -/
theorem mul_lambdaZ_le_of_le_barGamma {Λ_S γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ ≤ M.barGamma Λ_S) :
    γ * lambdaZ Λ_S ≤ M.μ_g / 16 := by
  have hle := hγ.trans (min_le_right _ _); have hμ := M.μ_g_pos
  split_ifs at hle with h
  · linarith [mul_nonpos_of_nonneg_of_nonpos hγ₀ h]
  · have : 0 < lambdaZ Λ_S := lt_of_not_ge h
    linarith [(le_div_iff₀ (by positivity : 0 < 16 * lambdaZ Λ_S)).1 hle]

/-- Coupling coefficient
$\rho_0 := \frac{2 L_{\nabla \Phi}^2}{c_3^2} + 2 (C_{x Y} C_{Yx} + C_{x Z} C_{Zx})$. -/
def rho0 (c₁ c₂ c₃ σ_S2 : ℝ) : ℝ :=
  2 * M.LNablaPhi ^ 2 / c₃ ^ 2 + 2 * (M.CxY * M.CYx c₁ + M.CxZ * M.CZx c₁ c₂ σ_S2)
theorem rho0_def (c₁ c₂ c₃ σ_S2 : ℝ) : M.rho0 c₁ c₂ c₃ σ_S2 =
    2 * M.LNablaPhi ^ 2 / c₃ ^ 2 + 2 * (M.CxY * M.CYx c₁ + M.CxZ * M.CZx c₁ c₂ σ_S2) := rfl
/-- Strict positivity $\rho_0 > 0$ whenever $c_1, c_2, c_3 > 0$. -/
theorem rho0_pos {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (σ_S2 : ℝ) :
    0 < M.rho0 c₁ c₂ c₃ σ_S2 := by
  rw [rho0_def]; have := M.LNablaPhi_pos; have := M.CxY_pos; have := M.CxZ_pos
  have := M.CYx_pos hc₁; have := M.CZx_pos hc₁ hc₂ σ_S2; positivity

/-- Initialization bias constant $B_0 := C_{x Y} C_{Y,0} + C_{x Z} C_{Z,0}$. -/
def B0 (c₁ c₂ σ_S2 errY0 errZ0 : ℝ) : ℝ :=
  M.CxY * M.CY0 c₁ errY0 + M.CxZ * M.CZ0 c₁ c₂ σ_S2 errY0 errZ0
theorem B0_def (c₁ c₂ σ_S2 errY0 errZ0 : ℝ) : M.B0 c₁ c₂ σ_S2 errY0 errZ0 =
    M.CxY * M.CY0 c₁ errY0 + M.CxZ * M.CZ0 c₁ c₂ σ_S2 errY0 errZ0 := rfl

/-- Variance bias constant $B_1 := C_{x Y} C_{Y,1} + C_{x Z} C_{Z,1}$. -/
def B1 (c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S : ℝ) : ℝ :=
  M.CxY * M.CY1 c₁ ω_P σ_g1 + M.CxZ * M.CZ1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S
theorem B1_def (c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S : ℝ) : M.B1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S =
    M.CxY * M.CY1 c₁ ω_P σ_g1 + M.CxZ * M.CZ1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S := rfl

/-- Hypergradient tracking initialization constant $A_{h,0} := \frac{1}{c_3} E_{h,0} + 2 B_0$. -/
def Ah0 (c₁ c₂ c₃ σ_S2 errY0 errZ0 errH0 : ℝ) : ℝ :=
  (1 / c₃) * errH0 + 2 * M.B0 c₁ c₂ σ_S2 errY0 errZ0
theorem Ah0_def (c₁ c₂ c₃ σ_S2 errY0 errZ0 errH0 : ℝ) : M.Ah0 c₁ c₂ c₃ σ_S2 errY0 errZ0 errH0 =
    (1 / c₃) * errH0 + 2 * M.B0 c₁ c₂ σ_S2 errY0 errZ0 := rfl

/-- Hypergradient tracking variance constant
$A_{h,1} := 2 B_1 + c_3 c_{w Z} C_{Z,1} + c_3 \sigma_w^2$. -/
def Ah1 (c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) : ℝ :=
  2 * M.B1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S +
    c₃ * M.cwZ ω_P σ_g2 * M.CZ1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S +
    c₃ * M.sigmaWSq ω_P σ_f1 σ_g2
theorem Ah1_def (c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) :
    M.Ah1 c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S =
      2 * M.B1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S +
        c₃ * M.cwZ ω_P σ_g2 * M.CZ1 c₁ c₂ ω_P σ_g1 σ_S0 σ_S2 Λ_S +
        c₃ * M.sigmaWSq ω_P σ_f1 σ_g2 := rfl

/-- Hypergradient tracking auxiliary-initialization constant
$A_{h,2} := c_3 c_{w Z} C_{Z,0}$. -/
def Ah2 (c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 : ℝ) : ℝ :=
  c₃ * M.cwZ ω_P σ_g2 * M.CZ0 c₁ c₂ σ_S2 errY0 errZ0
theorem Ah2_def (c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 : ℝ) :
    M.Ah2 c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 =
      c₃ * M.cwZ ω_P σ_g2 * M.CZ0 c₁ c₂ σ_S2 errY0 errZ0 := rfl
/-- Nonnegativity of $A_{h,2}$. -/
theorem Ah2_nonneg {c₁ c₂ c₃ ω_P errY0 errZ0 : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hω : 1 ≤ ω_P) (σ_g2 σ_S2 : ℝ) (hY0 : 0 ≤ errY0) (hZ0 : 0 ≤ errZ0) :
    0 ≤ M.Ah2 c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 := by
  rw [Ah2_def, CZ0_def, CY0_def]; have := M.cwZ_nonneg hω σ_g2; have := M.μ_g_pos; positivity

/-- Strictly positive transient convergence rate constant
$C_0 := \max(10 \Delta_0 + 6 A_{h,0} + 6 A_{h,2}, 1) > 0$. -/
def rateC0 (c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 errH0 Δ₀ : ℝ) : ℝ :=
  max (10 * Δ₀ + 6 * M.Ah0 c₁ c₂ c₃ σ_S2 errY0 errZ0 errH0 +
    6 * M.Ah2 c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0) 1
theorem rateC0_def (c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 errH0 Δ₀ : ℝ) :
    M.rateC0 c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 errH0 Δ₀ =
      max (10 * Δ₀ + 6 * M.Ah0 c₁ c₂ c₃ σ_S2 errY0 errZ0 errH0 +
        6 * M.Ah2 c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0) 1 := rfl
/-- Unconditional strict positivity $C_0 > 0$. -/
theorem rateC0_pos (c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 errH0 Δ₀ : ℝ) :
    0 < M.rateC0 c₁ c₂ c₃ ω_P σ_g2 σ_S2 errY0 errZ0 errH0 Δ₀ :=
  zero_lt_one.trans_le (le_max_right _ _)

/-- Strictly positive variance convergence rate constant
$C_1 := \max(6 A_{h,1}, 1) > 0$. -/
def rateC1 (c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) : ℝ :=
  max (6 * M.Ah1 c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S) 1
theorem rateC1_def (c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) :
    M.rateC1 c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S =
      max (6 * M.Ah1 c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S) 1 := rfl
/-- Unconditional strict positivity $C_1 > 0$. -/
theorem rateC1_pos (c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S : ℝ) :
    0 < M.rateC1 c₁ c₂ c₃ ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S :=
  zero_lt_one.trans_le (le_max_right _ _)

/-- Combined upper-level stepsize ceiling $\bar\alpha$ ensuring primal descent, tracking,
moving-average, and coupling contraction conditions hold whenever $0 < \alpha \le \bar\alpha$. -/
def barAlpha (c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S : ℝ) : ℝ :=
  min (min (min (1 / (2 * M.LNablaPhi)) (M.barBeta ω_P / c₁)) (M.barGamma Λ_S / c₂))
    (min (min 1 (1 / c₃))
      (if M.cwZ ω_P σ_g2 ≤ 0 then 1 else 1 / (8 * c₃ * M.cwZ ω_P σ_g2 * M.CZx c₁ c₂ σ_S2)))
theorem barAlpha_def (c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S : ℝ) : M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S =
    min (min (min (1 / (2 * M.LNablaPhi)) (M.barBeta ω_P / c₁)) (M.barGamma Λ_S / c₂))
      (min (min 1 (1 / c₃))
        (if M.cwZ ω_P σ_g2 ≤ 0 then 1 else 1 / (8 * c₃ * M.cwZ ω_P σ_g2 * M.CZx c₁ c₂ σ_S2))) :=
  rfl

/-- Strict positivity $\bar\alpha > 0$. -/
theorem barAlpha_pos {c₁ c₂ c₃ ω_P Λ_S : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hω : 1 ≤ ω_P) (σ_g2 σ_S2 : ℝ) (hΛ : 0 ≤ Λ_S) :
    0 < M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S := by
  rw [barAlpha_def]; have hL := M.LNablaPhi_pos; have hβ := M.barBeta_pos hω
  have hγ := M.barGamma_pos hΛ; have hCZx := M.CZx_pos hc₁ hc₂ σ_S2
  refine lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
    (lt_min (lt_min zero_lt_one (by positivity)) ?_)
  split_ifs with h
  · exact zero_lt_one
  · have : 0 < M.cwZ ω_P σ_g2 := lt_of_not_ge h; positivity

/-- Any $\alpha \le \bar\alpha$ satisfies $\alpha \le 1 / (2 L_{\nabla \Phi})$. -/
theorem le_inv_two_LNablaPhi_of_le_barAlpha {c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S α : ℝ}
    (hα : α ≤ M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S) : α ≤ 1 / (2 * M.LNablaPhi) :=
  hα.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))

/-- Any $\alpha \le \bar\alpha$ satisfies $c_1 \alpha \le \bar\beta(\omega_P)$. -/
theorem mul_le_barBeta_of_le_barAlpha {c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S α : ℝ} (hc₁ : 0 < c₁)
    (hα : α ≤ M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S) : c₁ * α ≤ M.barBeta ω_P :=
  (le_div_iff₀' hc₁).1
    (hα.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))

/-- Any $\alpha \le \bar\alpha$ satisfies $c_2 \alpha \le \bar\gamma(\Lambda_S)$. -/
theorem mul_le_barGamma_of_le_barAlpha {c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S α : ℝ} (hc₂ : 0 < c₂)
    (hα : α ≤ M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S) : c₂ * α ≤ M.barGamma Λ_S :=
  (le_div_iff₀' hc₂).1 (hα.trans ((min_le_left _ _).trans (min_le_right _ _)))

/-- Any $\alpha \le \bar\alpha$ satisfies $\alpha \le 1$. -/
theorem le_one_of_le_barAlpha {c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S α : ℝ}
    (hα : α ≤ M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S) : α ≤ 1 :=
  hα.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))

/-- Any $\alpha \le \bar\alpha$ satisfies $c_3 \alpha \le 1$. -/
theorem mul_le_one_of_le_barAlpha {c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S α : ℝ} (hc₃ : 0 < c₃)
    (hα : α ≤ M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S) : c₃ * α ≤ 1 :=
  (le_div_iff₀' hc₃).1
    (hα.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))

/-- Any $0 \le \alpha \le \bar\alpha$ satisfies $c_3 c_{w Z} C_{Zx} \alpha \le 1 / 8$. -/
theorem mul_cwZ_CZx_le_one_eighth_of_le_barAlpha {c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hα₀ : 0 ≤ α)
    (hα : α ≤ M.barAlpha c₁ c₂ c₃ ω_P σ_g2 σ_S2 Λ_S) :
    c₃ * M.cwZ ω_P σ_g2 * M.CZx c₁ c₂ σ_S2 * α ≤ 1 / 8 := by
  have hle := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCZx := M.CZx_pos hc₁ hc₂ σ_S2
  split_ifs at hle with h
  · have h1 : c₃ * M.cwZ ω_P σ_g2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₃.le h
    linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hCZx.le) hα₀]
  · have hpos : 0 < M.cwZ ω_P σ_g2 := lt_of_not_ge h
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * c₃ * M.cwZ ω_P σ_g2 * M.CZx c₁ c₂ σ_S2)).1 hle]

/-! ### 2. Feasibility of the Coupling Constants -/

/-- Explicit lower-level coupling constant $c_1 > 0$ witnessing $\rho_0 \le 1 / 8$. -/
def feasibleC1 (σ_S2 : ℝ) : ℝ :=
  Real.sqrt (384 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
    M.LYStar ^ 2 / M.μ_g ^ 2)
theorem feasibleC1_def (σ_S2 : ℝ) : M.feasibleC1 σ_S2 =
    Real.sqrt (384 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
      M.LYStar ^ 2 / M.μ_g ^ 2) := rfl
/-- Strict positivity of `feasibleC1`. -/
theorem feasibleC1_pos (σ_S2 : ℝ) : 0 < M.feasibleC1 σ_S2 := by
  rw [feasibleC1_def]; have := M.CxY_pos; have := M.CxZ_pos; have := M.LYStar_pos
  have := M.μ_g_pos; exact Real.sqrt_pos.2 (by positivity)

/-- Explicit auxiliary-level coupling constant $c_2 > 0$ witnessing $\rho_0 \le 1 / 8$. -/
def feasibleC2 : ℝ := Real.sqrt (768 * M.CxZ * M.LZStar ^ 2 / M.μ_g ^ 2)
theorem feasibleC2_def : M.feasibleC2 =
    Real.sqrt (768 * M.CxZ * M.LZStar ^ 2 / M.μ_g ^ 2) := rfl
/-- Strict positivity of `feasibleC2`. -/
theorem feasibleC2_pos : 0 < M.feasibleC2 := by
  rw [feasibleC2_def]; have := M.CxZ_pos; have := M.LZStar_pos; have := M.μ_g_pos
  exact Real.sqrt_pos.2 (by positivity)

/-- Explicit moving-average coupling constant $c_3 > 0$ witnessing $\rho_0 \le 1 / 8$. -/
def feasibleC3 : ℝ := Real.sqrt 48 * M.LNablaPhi
theorem feasibleC3_def : M.feasibleC3 = Real.sqrt 48 * M.LNablaPhi := rfl
/-- Strict positivity of `feasibleC3`. -/
theorem feasibleC3_pos : 0 < M.feasibleC3 := by
  rw [feasibleC3_def]; have := M.LNablaPhi_pos; positivity

/-- The explicit constants `feasibleC1`, `feasibleC2`, `feasibleC3` satisfy $\rho_0 \le 1 / 8$. -/
theorem rho0_feasible_le_one_eighth (σ_S2 : ℝ) :
    M.rho0 (M.feasibleC1 σ_S2) M.feasibleC2 M.feasibleC3 σ_S2 ≤ 1 / 8 := by
  have hμ := M.μ_g_pos; have hLY := M.LYStar_pos; have hLZ := M.LZStar_pos
  have hLΦ := M.LNablaPhi_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hA : 0 < M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 := by positivity
  have hc1_sq : (M.feasibleC1 σ_S2) ^ 2 =
      384 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
        M.LYStar ^ 2 / M.μ_g ^ 2 := by rw [feasibleC1_def, Real.sq_sqrt (by positivity)]
  have hc2_sq : M.feasibleC2 ^ 2 = 768 * M.CxZ * M.LZStar ^ 2 / M.μ_g ^ 2 := by
    rw [feasibleC2_def, Real.sq_sqrt (by positivity)]
  have hc3_sq : M.feasibleC3 ^ 2 = 48 * M.LNablaPhi ^ 2 := by
    rw [feasibleC3_def, mul_pow, Real.sq_sqrt (by norm_num)]
  have h3 : 2 * M.LNablaPhi ^ 2 / M.feasibleC3 ^ 2 = 1 / 24 := by
    rw [hc3_sq]; field_simp [hLΦ.ne']; norm_num
  have h2 : 2 * M.CxZ * (16 * M.LZStar ^ 2 / (M.feasibleC2 ^ 2 * M.μ_g ^ 2)) = 1 / 24 := by
    rw [hc2_sq]; field_simp [hCxZ.ne', hLZ.ne', hμ.ne']; norm_num
  have h1 : 2 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
      M.CYx (M.feasibleC1 σ_S2) = 1 / 24 := by
    rw [CYx_def, hc1_sq]; field_simp [hA.ne', hLY.ne', hμ.ne']; norm_num
  have hsp : M.rho0 (M.feasibleC1 σ_S2) M.feasibleC2 M.feasibleC3 σ_S2 =
      2 * M.LNablaPhi ^ 2 / M.feasibleC3 ^ 2 +
        2 * M.CxZ * (16 * M.LZStar ^ 2 / (M.feasibleC2 ^ 2 * M.μ_g ^ 2)) +
        2 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
          M.CYx (M.feasibleC1 σ_S2) := by rw [rho0_def, CZx_def]; ring
  rw [hsp, h3, h2, h1]; norm_num

/-- Remark 1: for any $\sigma_{S,2} \in \mathbb{R}$,
there exist $c_1, c_2, c_3 > 0$ such that $\rho_0 \le 1 / 8$. -/
theorem exists_coupling_constants_rho0_le_one_eighth (σ_S2 : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, M.rho0 c₁ c₂ c₃ σ_S2 ≤ 1 / 8 :=
  ⟨M.feasibleC1 σ_S2, M.feasibleC1_pos σ_S2, M.feasibleC2, M.feasibleC2_pos,
    M.feasibleC3, M.feasibleC3_pos, M.rho0_feasible_le_one_eighth σ_S2⟩

end BilevelSmoothModel

end ConvergenceConstants

/-! ### 3. Main Convergence Theorem -/

section MainConvergence

variable {X Y Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace BrosFilteredProcess

variable {M : BilevelSmoothModel X Y} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} (S : BrosFilteredProcess M P ℱ)

/-- Step 2: weighted hypergradient bias tracking sum bound. -/
theorem sum_range_errBias_le [CompleteSpace Y] {c₁ c₂ α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hα₀ : 0 < α) (hα : ∀ k : ℕ, S.α k = α) (hβ : ∀ k : ℕ, S.β k = c₁ * α)
    (hγ : ∀ k : ℕ, S.γ k = c₂ * α) (hβ_le : c₁ * α ≤ M.barBeta S.ω_P)
    (hγ_le : c₂ * α ≤ M.barGamma S.Λ_S) (K : ℕ) :
    ∑ k ∈ Finset.range K, α * S.errBias k ≤
      (M.CxY * M.CYx c₁ + M.CxZ * M.CZx c₁ c₂ S.σ_S2) * (∑ k ∈ Finset.range K, α * S.errX k) +
        M.B0 c₁ c₂ S.σ_S2 (S.errY 0) (S.errZ 0) +
        M.B1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S * (K : ℝ) * α ^ 2 := by
  have hβc : ∀ k : ℕ, S.β k = c₁ * S.α k := fun k ↦ by rw [hβ k, hα k]
  have hγc : ∀ k : ℕ, S.γ k = c₂ * S.α k := fun k ↦ by rw [hγ k, hα k]
  have hα_pos : ∀ k : ℕ, 0 < S.α k := fun k ↦ by rw [hα k]; exact hα₀
  have hβ_pos : 0 ≤ c₁ * α := (mul_pos hc₁ hα₀).le
  have hγ_pos : 0 ≤ c₂ * α := (mul_pos hc₂ hα₀).le
  have hY := S.sum_range_errY_le hc₁ hβc hα_pos
    (fun k ↦ by rw [hβ k]; exact M.le_two_div_add_of_le_barBeta hβ_le)
    (fun k ↦ by rw [hβ k]; exact M.mul_μ_g_le_quarter_of_le_barBeta hβ_le)
    (fun k ↦ by rw [hβ k]; exact M.mul_lambdaY_le_of_le_barBeta hβ_pos hβ_le) K
  have hZ := S.sum_range_errZ_le hc₁ hc₂ hβc hγc hα_pos
    (fun k ↦ by rw [hβ k]; exact M.le_two_div_add_of_le_barBeta hβ_le)
    (fun k ↦ by rw [hβ k]; exact M.mul_μ_g_le_quarter_of_le_barBeta hβ_le)
    (fun k ↦ by rw [hβ k]; exact M.mul_lambdaY_le_of_le_barBeta hβ_pos hβ_le)
    (fun k ↦ by rw [hγ k]; exact M.le_inv_L_g1_of_le_barGamma hγ_le)
    (fun k ↦ by rw [hγ k]; exact M.mul_μ_g_le_quarter_of_le_barGamma hγ_le)
    (fun k ↦ by rw [hγ k]; exact M.mul_lambdaZ_le_of_le_barGamma hγ_pos hγ_le) K
  simp only [hα, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hY hZ
  have hbias : ∑ k ∈ Finset.range K, α * S.errBias k ≤
      M.CxY * (∑ k ∈ Finset.range K, α * S.errY k) +
        M.CxZ * (∑ k ∈ Finset.range K, α * S.errZ k) := by
    have hpt : ∑ k ∈ Finset.range K, α * S.errBias k ≤
        ∑ k ∈ Finset.range K, (M.CxY * (α * S.errY k) + M.CxZ * (α * S.errZ k)) :=
      Finset.sum_le_sum fun k _ ↦ by
        linarith [mul_le_mul_of_nonneg_left (S.errBias_le k) hα₀.le]
    exact hpt.trans_eq (by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum])
  have h1 := mul_le_mul_of_nonneg_left hY M.CxY_pos.le
  have h2 := mul_le_mul_of_nonneg_left hZ M.CxZ_pos.le
  rw [BilevelSmoothModel.B0_def, BilevelSmoothModel.B1_def]; linarith

section Theorem2Bounds

variable [CompleteSpace X] [CompleteSpace Y] {c₁ c₂ c₃ α Φ_star : ℝ}
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
  (hρ₀ : M.rho0 c₁ c₂ c₃ S.σ_S2 ≤ 1 / 8)
  (hα₀ : 0 < α) (hα_bar : α ≤ M.barAlpha c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 S.Λ_S)
  (hα : ∀ k : ℕ, S.α k = α) (hβ : ∀ k : ℕ, S.β k = c₁ * α)
  (hγ : ∀ k : ℕ, S.γ k = c₂ * α) (hθ : ∀ k : ℕ, S.θ k = c₃ * α)

include hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ

/-- Step 4a: closed moving-average hypergradient tracking
sum bound $S_h \le 2 A_{h,0} + 2 \Delta_0 + 2 A_{h,1} K \alpha^2 + 2 A_{h,2} \alpha$. -/
theorem sum_range_errH_closed_le (K : ℕ) :
    ∑ k ∈ Finset.range K, α * S.errH k ≤
      2 * M.Ah0 c₁ c₂ c₃ S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0) +
        2 * ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
        2 * M.Ah1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * (K : ℝ) * α ^ 2 +
        2 * M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) * α := by
  set Sx : ℝ := ∑ k ∈ Finset.range K, α * S.errX k
  set Sh : ℝ := ∑ k ∈ Finset.range K, α * S.errH k
  set Δ₀ : ℝ := (∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star
  have hβ_le := M.mul_le_barBeta_of_le_barAlpha hc₁ hα_bar
  have hγ_le := M.mul_le_barGamma_of_le_barAlpha hc₂ hα_bar
  have hα_one := M.le_one_of_le_barAlpha hα_bar
  have hθ_one := M.mul_le_one_of_le_barAlpha hc₃ hα_bar
  have hα_L := M.le_inv_two_LNablaPhi_of_le_barAlpha hα_bar
  have hβc : ∀ k : ℕ, S.β k = c₁ * S.α k := fun k ↦ by rw [hβ k, hα k]
  have hγc : ∀ k : ℕ, S.γ k = c₂ * S.α k := fun k ↦ by rw [hγ k, hα k]
  have hθc : ∀ k : ℕ, S.θ k = c₃ * S.α k := fun k ↦ by rw [hθ k, hα k]
  have hα_pos : ∀ k : ℕ, 0 < S.α k := fun k ↦ by rw [hα k]; exact hα₀
  have hβ_pos : 0 ≤ c₁ * α := (mul_pos hc₁ hα₀).le
  have hγ_pos : 0 ≤ c₂ * α := (mul_pos hc₂ hα₀).le
  have hH := S.sum_range_errH_le hc₃ hθc hα_pos (fun k ↦ by rw [hθ k]; exact hθ_one) K
  have hZ := S.sum_range_errZ_le hc₁ hc₂ hβc hγc hα_pos
    (fun k ↦ by rw [hβ k]; exact M.le_two_div_add_of_le_barBeta hβ_le)
    (fun k ↦ by rw [hβ k]; exact M.mul_μ_g_le_quarter_of_le_barBeta hβ_le)
    (fun k ↦ by rw [hβ k]; exact M.mul_lambdaY_le_of_le_barBeta hβ_pos hβ_le)
    (fun k ↦ by rw [hγ k]; exact M.le_inv_L_g1_of_le_barGamma hγ_le)
    (fun k ↦ by rw [hγ k]; exact M.mul_μ_g_le_quarter_of_le_barGamma hγ_le)
    (fun k ↦ by rw [hγ k]; exact M.mul_lambdaZ_le_of_le_barGamma hγ_pos hγ_le) K
  have hBias := S.sum_range_errBias_le hc₁ hc₂ hα₀ hα hβ hγ hβ_le hγ_le K
  have hX := S.sum_range_errX_le hΦ (fun k ↦ by rw [hα k]; exact hα₀.le)
    (fun k ↦ by rw [hα k]; exact hα_L) K
  simp only [hα, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hH hZ hX
  have hα2Z_le : ∑ k ∈ Finset.range K, α ^ 2 * S.errZ k ≤
      α * (M.CZx c₁ c₂ S.σ_S2 * Sx + M.CZ0 c₁ c₂ S.σ_S2 (S.errY 0) (S.errZ 0) +
        M.CZ1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S * ((K : ℝ) * α ^ 2)) := by
    rw [show ∑ k ∈ Finset.range K, α ^ 2 * S.errZ k = α * ∑ k ∈ Finset.range K, α * S.errZ k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    exact mul_le_mul_of_nonneg_left hZ hα₀.le
  have hCZ1_nn : 0 ≤ M.CZ1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S := by
    rw [BilevelSmoothModel.CZ1_def, BilevelSmoothModel.CY1_def]; have := M.μ_g_pos
    have := sigmaYSq_nonneg (zero_le_one.trans S.hω_P) S.σ_g1
    have := M.barSigmaS0Sq_nonneg S.σ_S0 S.hΛ_S; positivity
  have hα3 : α * (M.CZ1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S * ((K : ℝ) * α ^ 2)) ≤
      M.CZ1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S * (K : ℝ) * α ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hα_one
      (mul_nonneg hCZ1_nn (mul_nonneg (Nat.cast_nonneg K) (sq_nonneg α)))]
  have hcwZ_nn : 0 ≤ c₃ * M.cwZ S.ω_P S.σ_g2 :=
    mul_nonneg hc₃.le (M.cwZ_nonneg S.hω_P S.σ_g2)
  have hZ_term := mul_le_mul_of_nonneg_left hα2Z_le hcwZ_nn
  have hZ_drop := mul_le_mul_of_nonneg_left hα3 hcwZ_nn
  have hSh_vs_Sx : Sh ≤ M.Ah0 c₁ c₂ c₃ S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0) +
      (M.rho0 c₁ c₂ c₃ S.σ_S2 + c₃ * M.cwZ S.ω_P S.σ_g2 * M.CZx c₁ c₂ S.σ_S2 * α) * Sx +
      M.Ah1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * (K : ℝ) * α ^ 2 +
      M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) * α := by
    rw [BilevelSmoothModel.Ah0_def, BilevelSmoothModel.Ah1_def, BilevelSmoothModel.Ah2_def,
      BilevelSmoothModel.rho0_def]; linarith
  have hcoeff_nn : 0 ≤ M.rho0 c₁ c₂ c₃ S.σ_S2 +
      c₃ * M.cwZ S.ω_P S.σ_g2 * M.CZx c₁ c₂ S.σ_S2 * α := by
    have := M.rho0_pos hc₁ hc₂ hc₃ S.σ_S2; have := M.CZx_pos hc₁ hc₂ S.σ_S2; positivity
  have hcoeff_le : M.rho0 c₁ c₂ c₃ S.σ_S2 +
      c₃ * M.cwZ S.ω_P S.σ_g2 * M.CZx c₁ c₂ S.σ_S2 * α ≤ 1 / 4 := by
    linarith [M.mul_cwZ_CZx_le_one_eighth_of_le_barAlpha hc₁ hc₂ hc₃ hα₀.le hα_bar]
  have hΔ₀_nn : 0 ≤ Δ₀ := by
    have hlow : Φ_star ≤ ∫ ω, M.bilevelObj (S.x 0 ω) ∂P := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const Φ_star) (M.integrable_bilevelObj (S.x_memLp 0))
          fun ω ↦ hΦ (S.x 0 ω)
    dsimp only [Δ₀]; linarith
  have hSh_nn : 0 ≤ Sh := Finset.sum_nonneg fun k _ ↦ mul_nonneg hα₀.le (S.errH_nonneg k)
  have hSx_sub : (M.rho0 c₁ c₂ c₃ S.σ_S2 +
      c₃ * M.cwZ S.ω_P S.σ_g2 * M.CZx c₁ c₂ S.σ_S2 * α) * Sx ≤ (1 / 4 : ℝ) * (4 * Δ₀ + 2 * Sh) :=
    (mul_le_mul_of_nonneg_left hX hcoeff_nn).trans
      (mul_le_mul_of_nonneg_right hcoeff_le (by linarith))
  linarith

/-- Step 4b: closed primal progress sum bound
$S_x \le 8 \Delta_0 + 4 A_{h,0} + 4 A_{h,1} K \alpha^2 + 4 A_{h,2} \alpha$. -/
theorem sum_range_errX_closed_le (K : ℕ) :
    ∑ k ∈ Finset.range K, α * S.errX k ≤
      8 * ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
        4 * M.Ah0 c₁ c₂ c₃ S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0) +
        4 * M.Ah1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * (K : ℝ) * α ^ 2 +
        4 * M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) * α := by
  have hX := S.sum_range_errX_le hΦ (fun k ↦ by rw [hα k]; exact hα₀.le)
    (fun k ↦ by rw [hα k]; exact M.le_inv_two_LNablaPhi_of_le_barAlpha hα_bar) K
  simp only [hα] at hX
  linarith [S.sum_range_errH_closed_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ K]

/-- Step 5: average expected Lyapunov stationarity
rate $\frac{1}{K} \sum_{k=0}^{K-1} \mathbb{E}[V_k] \le \frac{C_0}{K \alpha} + C_1 \alpha$. -/
theorem avg_expLyapunov_le {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expLyapunov k ≤
      M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
          ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
        M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * α := by
  have hH := S.sum_range_errH_closed_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ K
  have hX := S.sum_range_errX_closed_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ K
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKα_pos : 0 < (K : ℝ) * α := mul_pos hK_pos hα₀
  have hAh2_nn := M.Ah2_nonneg hc₁ hc₂ hc₃ S.hω_P S.σ_g2 S.σ_S2 (S.errY_nonneg 0) (S.errZ_nonneg 0)
  have hsum_V : α * ∑ k ∈ Finset.range K, S.expLyapunov k =
      (∑ k ∈ Finset.range K, α * S.errX k) + (∑ k ∈ Finset.range K, α * S.errH k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [S.expLyapunov_eq_errX_add_errH k, mul_add]
  have hAh2_absorb :
      6 * M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) * α ≤
        6 * M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) := by
    linarith [mul_le_mul_of_nonneg_left (M.le_one_of_le_barAlpha hα_bar)
      (by positivity : 0 ≤ 6 * M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0))]
  have hC0_ge : 10 * ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
      6 * M.Ah0 c₁ c₂ c₃ S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0) +
      6 * M.Ah2 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) ≤
      M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
        ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) := le_max_left _ _
  have hC1_ge : 6 * M.Ah1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S ≤
      M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S := le_max_left _ _
  have hC1_mul := mul_le_mul_of_nonneg_right hC1_ge (by positivity : 0 ≤ (K : ℝ) * α ^ 2)
  have hdiv := div_le_div_of_nonneg_right (show α * ∑ k ∈ Finset.range K, S.expLyapunov k ≤
      M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
          ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
        M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * ((K : ℝ) * α ^ 2) by
      linarith) hKα_pos.le
  have hL : (α * ∑ k ∈ Finset.range K, S.expLyapunov k) / ((K : ℝ) * α) =
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expLyapunov k := by field_simp [hK_pos.ne', hα₀.ne']
  have hR : (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
          ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
        M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * ((K : ℝ) * α ^ 2)) /
        ((K : ℝ) * α) =
      M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
          ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
        M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * α := by
    field_simp [hK_pos.ne', hα₀.ne']
  rwa [hL, hR] at hdiv

/-- Theorem 2: average expected squared hypergradient
stationarity rate
$\frac{1}{K} \sum_{k=0}^{K-1} \mathbb{E}[\|\nabla \Phi(x^k)\|^2] \le
2 \left(\frac{C_0}{K \alpha} + C_1 \alpha\right)$. -/
theorem avg_expGradSq_le {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * α) := by
  have hsum : ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * ∑ k ∈ Finset.range K, S.expLyapunov k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ S.expGradSq_le_two_mul_expLyapunov k
  have hdom : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expLyapunov k) := by
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))]
  exact hdom.trans (mul_le_mul_of_nonneg_left
    (S.avg_expLyapunov_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ hK) zero_le_two)

/-- Theorem 2 randomized stopping bound (product-measure form). -/
theorem integral_uniformFinMeasure_expGradSq_le {K : ℕ} (hK : 1 ≤ K) :
    ∫ r : Fin K, S.expGradSq r ∂uniformFinMeasure K hK ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * α) := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_eq_sum_range, ← one_div]
  exact S.avg_expGradSq_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ (by omega)

end Theorem2Bounds

/-- Exact expectation identity for a genuine uniform random stopping index `R : Ω → Fin K`
independent of each $\mathcal{F}_k$. -/
theorem integral_stopping_hypergrad_sq_eq_avg {K : ℕ} (hK : 1 ≤ K) {R : Ω → Fin K}
    (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P =
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hV_int : ∀ k < K, Integrable (fun ω ↦ ‖M.hypergrad (S.x k ω)‖ ^ 2) P := fun k _ ↦
    (M.memLp_hypergrad (S.x_memLp k)).integrable_norm_pow (by norm_num)
  have hR_prob : ∀ k : Fin K, P {ω | R ω = k} = ENNReal.ofReal ((K : ℝ)⁻¹) := fun k ↦ by
    change P (R ⁻¹' {k}) = _
    rw [← Measure.map_apply hR_meas (measurableSet_singleton k), hR_law,
      uniformFinMeasure_apply_singleton, ENNReal.ofReal_inv_of_pos hK_pos, ENNReal.ofReal_natCast]
  have hind : ∀ k : Fin K, IndepFun R (fun ω ↦ ‖M.hypergrad (S.x k ω)‖ ^ 2) P := fun k ↦ by
    rw [IndepFun_iff_Indep]
    have hfk : StronglyMeasurable[ℱ k] (fun ω ↦ ‖M.hypergrad (S.x k ω)‖ ^ 2) :=
      ((M.stronglyMeasurable_hypergrad (S.x_meas k)).norm).pow 2
    exact (indep_of_indep_of_le_left (hR_indep k) hfk.measurable.comap_le).symm
  have hstop := integral_stopping_eq_weighted_avg (P := P) (N := K) (R := R)
    (p := fun _ ↦ (K : ℝ)⁻¹) (V := fun k ω ↦ ‖M.hypergrad (S.x k ω)‖ ^ 2)
    hR_meas (fun _ _ ↦ by positivity) hR_prob hV_int hind
  rw [hstop, ← Finset.mul_sum, one_div]; rfl

/-- Theorem 2 randomized stopping bound (independent random index form). -/
theorem integral_stopping_hypergrad_sq_le [CompleteSpace X] [CompleteSpace Y]
    {c₁ c₂ c₃ α Φ_star : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    (hρ₀ : M.rho0 c₁ c₂ c₃ S.σ_S2 ≤ 1 / 8)
    (hα₀ : 0 < α) (hα_bar : α ≤ M.barAlpha c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 S.Λ_S)
    (hα : ∀ k : ℕ, S.α k = α) (hβ : ∀ k : ℕ, S.β k = c₁ * α)
    (hγ : ∀ k : ℕ, S.γ k = c₂ * α) (hθ : ∀ k : ℕ, S.θ k = c₃ * α)
    {K : ℕ} (hK : 1 ≤ K) {R : Ω → Fin K} (hR_meas : Measurable R)
    (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) / ((K : ℝ) * α) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * α) := by
  rw [S.integral_stopping_hypergrad_sq_eq_avg hK hR_meas hR_law hR_indep]
  exact S.avg_expGradSq_le hc₁ hc₂ hc₃ hΦ hρ₀ hα₀ hα_bar hα hβ hγ hθ (by omega)

end BrosFilteredProcess

end MainConvergence

/-! ### 4. Explicit Constant-Stepsize Rate and Sample Complexity -/

section ConstantStepsizeCorollary

/-- Explicit constant stepsize schedule $\alpha := \min\{\bar\alpha, 1 / \sqrt{K}\}$. -/
def explicitConstStepsize (α_bar : ℝ) (K : ℕ) : ℝ := min α_bar (1 / Real.sqrt (K : ℝ))
theorem explicitConstStepsize_def (α_bar : ℝ) (K : ℕ) :
    explicitConstStepsize α_bar K = min α_bar (1 / Real.sqrt (K : ℝ)) := rfl

/-- Strict positivity of `explicitConstStepsize` when $\bar\alpha > 0$ and $K \ge 1$. -/
theorem explicitConstStepsize_pos {α_bar : ℝ} (hα : 0 < α_bar) {K : ℕ} (hK : 1 ≤ K) :
    0 < explicitConstStepsize α_bar K := by
  rw [explicitConstStepsize_def]; have : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  exact lt_min hα (by positivity)

/-- Upper bound `explicitConstStepsize α_bar K ≤ α_bar`. -/
theorem explicitConstStepsize_le (α_bar : ℝ) (K : ℕ) :
    explicitConstStepsize α_bar K ≤ α_bar := min_le_left _ _

/-- When $K \ge 1 / \bar\alpha^2$ ($\bar\alpha > 0$),
$\min\{\bar\alpha, 1 / \sqrt{K}\} = 1 / \sqrt{K}$. -/
theorem explicitConstStepsize_eq_inv_sqrt {α_bar : ℝ} (hα : 0 < α_bar) {K : ℕ}
    (hK_ge : 1 / α_bar ^ 2 ≤ (K : ℝ)) :
    explicitConstStepsize α_bar K = 1 / Real.sqrt (K : ℝ) := by
  rw [explicitConstStepsize_def, min_eq_right]
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK_ge
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hK_pos
  have hinv_le : 1 / α_bar ≤ Real.sqrt (K : ℝ) := by
    have hsq := Real.sqrt_le_sqrt hK_ge
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hα.le] at hsq
  rw [div_le_iff₀ hsqrt_pos]; linarith [(div_le_iff₀ hα).1 hinv_le]

private lemma two_mul_rate_inv_sqrt_eq {C₀ C₁ : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    2 * (C₀ / ((K : ℝ) * (1 / Real.sqrt (K : ℝ))) + C₁ * (1 / Real.sqrt (K : ℝ))) =
      2 * (C₀ + C₁) / Real.sqrt (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hK_pos
  have hK_mul : (K : ℝ) * (1 / Real.sqrt (K : ℝ)) = Real.sqrt (K : ℝ) := by
    rw [mul_one_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hK_pos.le]
  rw [hK_mul]; ring

private lemma inv_sqrt_rate_le_eps {A ε : ℝ} {K : ℕ} (hA : 0 ≤ A) (hε : 0 < ε)
    (hK : 4 * A ^ 2 / ε ^ 2 ≤ (K : ℝ)) : 2 * A / Real.sqrt (K : ℝ) ≤ ε := by
  have hsqrt_ge : 2 * A / ε ≤ Real.sqrt (K : ℝ) := by
    have hsq := Real.sqrt_le_sqrt hK
    rwa [show 4 * A ^ 2 / ε ^ 2 = (2 * A / ε) ^ 2 by ring, Real.sqrt_sq (by positivity)] at hsq
  rcases hA.eq_or_lt with rfl | hA_pos
  · simp [hε.le]
  · have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := lt_of_lt_of_le (by positivity) hsqrt_ge
    rw [div_le_iff₀ hsqrt_pos]; linarith [(div_le_iff₀ hε).1 hsqrt_ge]

variable {X Y Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace BrosFilteredProcess

variable {M : BilevelSmoothModel X Y} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} (S : BrosFilteredProcess M P ℱ)

section ConstSchedule

variable [CompleteSpace X] [CompleteSpace Y] {c₁ c₂ c₃ α_bar Φ_star : ℝ}
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
  (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
  (hρ₀ : M.rho0 c₁ c₂ c₃ S.σ_S2 ≤ 1 / 8)
  (hα_bar_pos : 0 < α_bar) (hα_bar_le : α_bar ≤ M.barAlpha c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 S.Λ_S)
  {K : ℕ} (hK : 1 ≤ K)
  (hα : ∀ k : ℕ, S.α k = explicitConstStepsize α_bar K)
  (hβ : ∀ k : ℕ, S.β k = c₁ * explicitConstStepsize α_bar K)
  (hγ : ∀ k : ℕ, S.γ k = c₂ * explicitConstStepsize α_bar K)
  (hθ : ∀ k : ℕ, S.θ k = c₃ * explicitConstStepsize α_bar K)

include hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK hα hβ hγ hθ

/-- Corollary 1 general $K \ge 1$ bound. -/
theorem avg_expGradSq_le_explicitConstStepsize :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) /
            ((K : ℝ) * explicitConstStepsize α_bar K) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S *
            explicitConstStepsize α_bar K) :=
  S.avg_expGradSq_le hc₁ hc₂ hc₃ hΦ hρ₀ (explicitConstStepsize_pos hα_bar_pos hK)
    ((explicitConstStepsize_le α_bar K).trans hα_bar_le) hα hβ hγ hθ (by omega)

/-- Corollary 1 $\mathcal{O}(K^{-1/2})$ average stationarity bound when $K \ge 1 / \bar\alpha^2$. -/
theorem avg_expGradSq_le_inv_sqrt (hK_ge : 1 / α_bar ^ 2 ≤ (K : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S) /
        Real.sqrt (K : ℝ) := by
  have h := S.avg_expGradSq_le_explicitConstStepsize hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK
    hα hβ hγ hθ
  rwa [explicitConstStepsize_eq_inv_sqrt hα_bar_pos hK_ge, two_mul_rate_inv_sqrt_eq hK] at h

/-- Corollary 1 $\mathcal{O}(K^{-1/2})$ randomized stopping bound (product-measure form). -/
theorem integral_uniformFinMeasure_expGradSq_le_inv_sqrt (hK_ge : 1 / α_bar ^ 2 ≤ (K : ℝ)) :
    ∫ r : Fin K, S.expGradSq r ∂uniformFinMeasure K hK ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S) /
        Real.sqrt (K : ℝ) := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_eq_sum_range, ← one_div]
  exact S.avg_expGradSq_le_inv_sqrt hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK hα hβ hγ hθ hK_ge

/-- Corollary 1 $\mathcal{O}(K^{-1/2})$ randomized stopping bound (independent index form). -/
theorem integral_stopping_hypergrad_sq_le_inv_sqrt (hK_ge : 1 / α_bar ^ 2 ≤ (K : ℝ))
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S) /
        Real.sqrt (K : ℝ) := by
  rw [S.integral_stopping_hypergrad_sq_eq_avg hK hR_meas hR_law hR_indep]
  exact S.avg_expGradSq_le_inv_sqrt hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK hα hβ hγ hθ hK_ge

/-- Corollary 1 $\mathcal{O}(\varepsilon^{-2})$ sample complexity bound (product-measure form). -/
theorem sample_complexity_eps_sq {ε : ℝ} (hε : 0 < ε)
    (hK_ge : max (1 / α_bar ^ 2)
      (4 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S) ^ 2 / ε ^ 2) ≤
        (K : ℝ)) :
    ∫ r : Fin K, S.expGradSq r ∂uniformFinMeasure K hK ≤ ε :=
  (S.integral_uniformFinMeasure_expGradSq_le_inv_sqrt hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK
    hα hβ hγ hθ ((le_max_left _ _).trans hK_ge)).trans
    (inv_sqrt_rate_le_eps (add_nonneg (M.rateC0_pos _ _ _ _ _ _ _ _ _ _).le
      (M.rateC1_pos _ _ _ _ _ _ _ _ _ _).le) hε ((le_max_right _ _).trans hK_ge))

/-- Corollary 1 $\mathcal{O}(\varepsilon^{-2})$ sample complexity bound (independent index form). -/
theorem stopping_sample_complexity_eps_sq {ε : ℝ} (hε : 0 < ε)
    (hK_ge : max (1 / α_bar ^ 2)
      (4 * (M.rateC0 c₁ c₂ c₃ S.ω_P S.σ_g2 S.σ_S2 (S.errY 0) (S.errZ 0) (S.errH 0)
            ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
          M.rateC1 c₁ c₂ c₃ S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S) ^ 2 / ε ^ 2) ≤
        (K : ℝ))
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P ≤ ε :=
  (S.integral_stopping_hypergrad_sq_le_inv_sqrt hc₁ hc₂ hc₃ hΦ hρ₀ hα_bar_pos hα_bar_le hK
    hα hβ hγ hθ ((le_max_left _ _).trans hK_ge) hR_meas hR_law hR_indep).trans
    (inv_sqrt_rate_le_eps (add_nonneg (M.rateC0_pos _ _ _ _ _ _ _ _ _ _).le
      (M.rateC1_pos _ _ _ _ _ _ _ _ _ _).le) hε ((le_max_right _ _).trans hK_ge))

end ConstSchedule

end BrosFilteredProcess

end ConstantStepsizeCorollary

/-! ### 5. Projection-Ratio $\omega_P$ Scaling Engine -/

section OmegaPScaling

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace BilevelSmoothModel

variable (M : BilevelSmoothModel X Y)

/-- $\omega_P$-independent base factor $c_{1,\mathrm{base}} > 0$ such that
$c_1 = c_{1,\mathrm{base}} \sqrt{\omega_P}$ gives $\rho_0 \le 1 / 8$ for every $\omega_P \ge 1$
whenever $\sigma_{S,2}^2 \le K_{S,2} \omega_P$. -/
def brosBaseC1Factor (K_S2 : ℝ) : ℝ :=
  Real.sqrt (384 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2) *
    M.LYStar ^ 2 / M.μ_g ^ 2)

theorem brosBaseC1Factor_def (K_S2 : ℝ) :
    M.brosBaseC1Factor K_S2 = Real.sqrt (384 * (M.CxY +
      2 * M.CxZ * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2) * M.LYStar ^ 2 / M.μ_g ^ 2) := rfl

/-- Strict positivity $c_{1,\mathrm{base}} > 0$. -/
theorem brosBaseC1Factor_pos (K_S2 : ℝ) : 0 < M.brosBaseC1Factor K_S2 := by
  rw [brosBaseC1Factor_def]; have := M.CxY_pos; have := M.CxZ_pos; have := M.LYStar_pos
  have := M.μ_g_pos; have : 0 ≤ max K_S2 0 := le_max_right _ _
  exact Real.sqrt_pos.2 (by positivity)

/-- $\omega_P$-independent auxiliary coupling constant $c_2 = \mathrm{feasibleC2} > 0$. -/
def brosBaseC2 : ℝ := M.feasibleC2
theorem brosBaseC2_def : M.brosBaseC2 = M.feasibleC2 := rfl
/-- Strict positivity $c_2 > 0$. -/
theorem brosBaseC2_pos : 0 < M.brosBaseC2 := M.feasibleC2_pos

/-- $\omega_P$-independent moving-average coupling constant $c_3 = \mathrm{feasibleC3} > 0$. -/
def brosBaseC3 : ℝ := M.feasibleC3
theorem brosBaseC3_def : M.brosBaseC3 = M.feasibleC3 := rfl
/-- Strict positivity $c_3 > 0$. -/
theorem brosBaseC3_pos : 0 < M.brosBaseC3 := M.feasibleC3_pos

/-- $\omega_P$-independent base upper-level stepsize numerator $\bar\alpha_{\mathrm{base}} > 0$
satisfying $\bar\alpha_{\mathrm{base}} / (1 + \omega_P^3) \le \bar\alpha(\omega_P)$. -/
def brosBaseBarAlpha (σ_g2 K_S2 K_ΛS : ℝ) : ℝ :=
  let c1b := M.brosBaseC1Factor K_S2; let c2 := M.brosBaseC2; let c3 := M.brosBaseC3
  let czxB := 16 * M.LZStar ^ 2 / (c2 ^ 2 * M.μ_g ^ 2) +
    2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * M.CYx c1b
  min (min (min (1 / (2 * M.LNablaPhi)) (min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)) / c1b))
      (min (M.μ_g / (8 * M.L_g1 ^ 2 * c1b)) (min (1 / (4 * M.μ_g)) (1 / M.L_g1) / c2)))
    (min (min (M.μ_g / (32 * (max K_ΛS 0 + 1) * c2)) (min 1 (1 / c3)))
      (1 / (8 * c3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2) + 1) * czxB)))

theorem brosBaseBarAlpha_def (σ_g2 K_S2 K_ΛS : ℝ) :
    M.brosBaseBarAlpha σ_g2 K_S2 K_ΛS = let c1b := M.brosBaseC1Factor K_S2
      let c2 := M.brosBaseC2; let c3 := M.brosBaseC3
      let czxB := 16 * M.LZStar ^ 2 / (c2 ^ 2 * M.μ_g ^ 2) +
        2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * M.CYx c1b
      min (min (min (1 / (2 * M.LNablaPhi)) (min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)) / c1b))
          (min (M.μ_g / (8 * M.L_g1 ^ 2 * c1b)) (min (1 / (4 * M.μ_g)) (1 / M.L_g1) / c2)))
        (min (min (M.μ_g / (32 * (max K_ΛS 0 + 1) * c2)) (min 1 (1 / c3)))
          (1 / (8 * c3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2) + 1) * czxB))) := rfl

/-- Strict positivity $\bar\alpha_{\mathrm{base}} > 0$. -/
theorem brosBaseBarAlpha_pos (σ_g2 K_S2 K_ΛS : ℝ) : 0 < M.brosBaseBarAlpha σ_g2 K_S2 K_ΛS := by
  rw [brosBaseBarAlpha_def]; dsimp only
  have hμ := M.μ_g_pos; have hLg1 := M.L_g1_pos; have hLΦ := M.LNablaPhi_pos
  have hLZ := M.LZStar_pos; have hc1 := M.brosBaseC1Factor_pos K_S2
  have hc2 := M.brosBaseC2_pos; have hc3 := M.brosBaseC3_pos; have hCYx := M.CYx_pos hc1
  have : 0 ≤ max K_ΛS 0 := le_max_right _ _; have : 0 ≤ max K_S2 0 := le_max_right _ _
  have hczx : 0 < 16 * M.LZStar ^ 2 / (M.brosBaseC2 ^ 2 * M.μ_g ^ 2) +
      2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * M.CYx (M.brosBaseC1Factor K_S2) := by
    positivity
  refine lt_min
    (lt_min (lt_min (by positivity) (div_pos (lt_min (by positivity) (by positivity)) hc1))
      (lt_min (by positivity) (div_pos (lt_min (by positivity) (by positivity)) hc2)))
    (lt_min (lt_min (by positivity) (lt_min zero_lt_one (by positivity))) (by positivity))

/-- $\omega_P$-independent transient rate coefficient $C_{0,\mathrm{base}} > 0$ controlling
$C_0(\omega_P) \le C_{0,\mathrm{base}} (1 + \omega_P^2)$. -/
def brosBaseC0 (σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ : ℝ) : ℝ :=
  let cy0B := M.CY0 (M.brosBaseC1Factor K_S2) (max errY0 0)
  let cz0B := 4 / (M.brosBaseC2 * M.μ_g) * max errZ0 0 +
    2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * cy0B
  let ah0B := (1 / M.brosBaseC3) * max errH0 0 + 2 * (M.CxY * cy0B + M.CxZ * cz0B)
  let ah2B := M.brosBaseC3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2)) * cz0B
  10 * max Δ₀ 0 + 6 * ah0B + 6 * ah2B + 1

theorem brosBaseC0_def (σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ : ℝ) :
    M.brosBaseC0 σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ =
      let cy0B := M.CY0 (M.brosBaseC1Factor K_S2) (max errY0 0)
      let cz0B := 4 / (M.brosBaseC2 * M.μ_g) * max errZ0 0 +
        2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * cy0B
      let ah0B := (1 / M.brosBaseC3) * max errH0 0 + 2 * (M.CxY * cy0B + M.CxZ * cz0B)
      let ah2B := M.brosBaseC3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2)) * cz0B
      10 * max Δ₀ 0 + 6 * ah0B + 6 * ah2B + 1 := rfl

/-- Strict positivity $C_{0,\mathrm{base}} > 0$. -/
theorem brosBaseC0_pos (σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ : ℝ) :
    0 < M.brosBaseC0 σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ := by
  rw [brosBaseC0_def]; dsimp only
  have := M.μ_g_pos; have := M.CxY_pos; have := M.CxZ_pos
  have := M.brosBaseC1Factor_pos K_S2; have := M.brosBaseC2_pos; have := M.brosBaseC3_pos
  have : 0 ≤ max K_S2 0 := le_max_right _ _; have : 0 ≤ max errY0 0 := le_max_right _ _
  have : 0 ≤ max errZ0 0 := le_max_right _ _; have : 0 ≤ max errH0 0 := le_max_right _ _
  have : 0 ≤ max Δ₀ 0 := le_max_right _ _; rw [CY0_def]; positivity

/-- $\omega_P$-independent stochastic-error rate coefficient $C_{1,\mathrm{base}} > 0$ controlling
$C_1(\omega_P) \le C_{1,\mathrm{base}} (1 + \omega_P^4)$. -/
def brosBaseC1 (σ_f1 σ_g1 σ_g2 K_S0 K_S2 K_ΛS : ℝ) : ℝ :=
  let cy1B := 8 * M.brosBaseC1Factor K_S2 / M.μ_g * σ_g1 ^ 2
  let barS0B := max K_S0 0 + 4 * max K_ΛS 0 * M.L_f0 ^ 2 / M.μ_g ^ 2
  let cz1B := 8 * M.brosBaseC2 / M.μ_g * barS0B +
    2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * cy1B
  let cwzB := 2 * (σ_g2 ^ 2 + M.L_g1 ^ 2)
  let swB := σ_f1 ^ 2 + cwzB * (M.L_f0 ^ 2 / M.μ_g ^ 2)
  6 * (2 * (M.CxY * cy1B + M.CxZ * cz1B) + M.brosBaseC3 * cwzB * cz1B + M.brosBaseC3 * swB) + 1

theorem brosBaseC1_def (σ_f1 σ_g1 σ_g2 K_S0 K_S2 K_ΛS : ℝ) :
    M.brosBaseC1 σ_f1 σ_g1 σ_g2 K_S0 K_S2 K_ΛS =
      let cy1B := 8 * M.brosBaseC1Factor K_S2 / M.μ_g * σ_g1 ^ 2
      let barS0B := max K_S0 0 + 4 * max K_ΛS 0 * M.L_f0 ^ 2 / M.μ_g ^ 2
      let cz1B := 8 * M.brosBaseC2 / M.μ_g * barS0B +
        2 * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * cy1B
      let cwzB := 2 * (σ_g2 ^ 2 + M.L_g1 ^ 2)
      let swB := σ_f1 ^ 2 + cwzB * (M.L_f0 ^ 2 / M.μ_g ^ 2)
      6 * (2 * (M.CxY * cy1B + M.CxZ * cz1B) + M.brosBaseC3 * cwzB * cz1B +
        M.brosBaseC3 * swB) + 1 := rfl

/-- Strict positivity $C_{1,\mathrm{base}} > 0$. -/
theorem brosBaseC1_pos (σ_f1 σ_g1 σ_g2 K_S0 K_S2 K_ΛS : ℝ) :
    0 < M.brosBaseC1 σ_f1 σ_g1 σ_g2 K_S0 K_S2 K_ΛS := by
  rw [brosBaseC1_def]; dsimp only
  have := M.μ_g_pos; have := M.CxY_pos; have := M.CxZ_pos
  have := M.brosBaseC1Factor_pos K_S2; have := M.brosBaseC2_pos; have := M.brosBaseC3_pos
  have : 0 ≤ max K_S0 0 := le_max_right _ _; have : 0 ≤ max K_S2 0 := le_max_right _ _
  have : 0 ≤ max K_ΛS 0 := le_max_right _ _; positivity

private lemma sqrt_le_self_of_one_le {ω : ℝ} (hω : 1 ≤ ω) : Real.sqrt ω ≤ ω :=
  le_of_pow_le_pow_left₀ two_ne_zero (by linarith)
    (by rw [Real.sq_sqrt (by linarith)]; nlinarith)

/-- With $c_1 = c_{1,\mathrm{base}} \sqrt{\omega_P}$, $c_2 = c_{2,\mathrm{base}}$, and
$c_3 = c_{3,\mathrm{base}}$, $\rho_0 \le 1 / 8$ holds whenever $\omega_P \ge 1$ and
$\sigma_{S,2}^2 \le K_{S,2} \omega_P$. -/
theorem rho0_brosBase_le_one_eighth {ω_P σ_S2 K_S2 : ℝ} (hω : 1 ≤ ω_P)
    (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P) :
    M.rho0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) M.brosBaseC2 M.brosBaseC3 σ_S2 ≤ 1 / 8 := by
  have hμ := M.μ_g_pos; have hLY := M.LYStar_pos; have hLZ := M.LZStar_pos
  have hLΦ := M.LNablaPhi_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hKS2_nn : 0 ≤ max K_S2 0 := le_max_right _ _
  have hσ_le : σ_S2 ^ 2 ≤ max K_S2 0 * ω_P :=
    hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
  have hc1_sq : (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) ^ 2 =
      (384 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2) *
        M.LYStar ^ 2 / M.μ_g ^ 2) * ω_P := by
    unfold brosBaseC1Factor; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hω_pos.le]
  have hc2_sq : M.brosBaseC2 ^ 2 = 768 * M.CxZ * M.LZStar ^ 2 / M.μ_g ^ 2 := by
    unfold brosBaseC2 feasibleC2; exact Real.sq_sqrt (by positivity)
  have hc3_sq : M.brosBaseC3 ^ 2 = 48 * M.LNablaPhi ^ 2 := by
    unfold brosBaseC3 feasibleC3; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hA : 0 < M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 := by positivity
  have hnum : M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 ≤
      (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2) * ω_P := by
    have h1 := le_mul_of_one_le_right hCxY.le hω
    have h2 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + max K_S2 0) * ω_P := by
      nlinarith [sq_nonneg M.BZY]
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 2 * M.CxZ)) (sq_nonneg M.μ_g)
    linarith [show 2 * M.CxZ * ((9 * M.BZY ^ 2 + max K_S2 0) * ω_P) / M.μ_g ^ 2 =
      2 * M.CxZ * (9 * M.BZY ^ 2 + max K_S2 0) / M.μ_g ^ 2 * ω_P by ring]
  have hCYx_pos := M.CYx_pos (mul_pos (M.brosBaseC1Factor_pos K_S2) (Real.sqrt_pos.2 hω_pos))
  have ht1 : 2 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
      M.CYx (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) ≤ 1 / 24 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two) hCYx_pos.le).trans_eq
      (by rw [CYx_def, hc1_sq]; field_simp [hA.ne', hLY.ne', hμ.ne', hω_pos.ne']; norm_num)
  have ht2 : 2 * M.CxZ * (16 * M.LZStar ^ 2 / (M.brosBaseC2 ^ 2 * M.μ_g ^ 2)) = 1 / 24 := by
    rw [hc2_sq]; field_simp [hCxZ.ne', hLZ.ne', hμ.ne']; norm_num
  have ht3 : 2 * M.LNablaPhi ^ 2 / M.brosBaseC3 ^ 2 = 1 / 24 := by
    rw [hc3_sq]; field_simp [hLΦ.ne']; norm_num
  have hsp : M.rho0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) M.brosBaseC2 M.brosBaseC3 σ_S2 =
      2 * M.LNablaPhi ^ 2 / M.brosBaseC3 ^ 2 +
        2 * M.CxZ * (16 * M.LZStar ^ 2 / (M.brosBaseC2 ^ 2 * M.μ_g ^ 2)) +
        2 * (M.CxY + 2 * M.CxZ * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2) *
          M.CYx (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) := by rw [rho0_def, CZx_def]; ring
  linarith

/-- The $\omega_P$-scaled stepsize ceiling satisfies
$\bar\alpha_{\mathrm{base}} / (1 + \omega_P^3) \le \bar\alpha(\omega_P)$. -/
theorem brosBaseBarAlpha_div_le_barAlpha {ω_P σ_g2 σ_S2 Λ_S K_S2 K_ΛS : ℝ}
    (hω : 1 ≤ ω_P) (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P) (hKΛ : Λ_S ≤ K_ΛS * (1 + ω_P ^ 3)) :
    M.brosBaseBarAlpha σ_g2 K_S2 K_ΛS / (1 + ω_P ^ 3) ≤
      M.barAlpha (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) M.brosBaseC2 M.brosBaseC3
        ω_P σ_g2 σ_S2 Λ_S := by
  set c1b := M.brosBaseC1Factor K_S2; set c1 := c1b * Real.sqrt ω_P
  set c2 := M.brosBaseC2; set c3 := M.brosBaseC3
  set KΛ := max K_ΛS 0; set KS2 := max K_S2 0
  set czxB := 16 * M.LZStar ^ 2 / (c2 ^ 2 * M.μ_g ^ 2) +
    2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * M.CYx c1b
  set cwzB := 2 * (σ_g2 ^ 2 + M.L_g1 ^ 2); set αb := M.brosBaseBarAlpha σ_g2 K_S2 K_ΛS
  have hμ := M.μ_g_pos; have hLg1 := M.L_g1_pos; have hLΦ := M.LNablaPhi_pos
  have hLZ := M.LZStar_pos; have hc1b := M.brosBaseC1Factor_pos K_S2
  have hc2 := M.brosBaseC2_pos; have hc3 := M.brosBaseC3_pos
  have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hsqrt_pos : 0 < Real.sqrt ω_P := Real.sqrt_pos.2 hω_pos
  have hsqrt_le := sqrt_le_self_of_one_le hω
  have hc1_pos : 0 < c1 := mul_pos hc1b hsqrt_pos
  have hD_ge1 : 1 ≤ 1 + ω_P ^ 3 := by linarith [pow_nonneg hω_pos.le 3]
  have hD_pos : 0 < 1 + ω_P ^ 3 := by positivity
  have hω2_le_D : ω_P ^ 2 ≤ 1 + ω_P ^ 3 := by nlinarith [sq_nonneg (ω_P - 1)]
  have hω_le_D : ω_P ≤ 1 + ω_P ^ 3 := by nlinarith [sq_nonneg (ω_P - 1)]
  have hαb_pos : 0 < αb := M.brosBaseBarAlpha_pos σ_g2 K_S2 K_ΛS
  have hKΛ_nn : 0 ≤ KΛ := le_max_right _ _; have hKS2_nn : 0 ≤ KS2 := le_max_right _ _
  have hCYx_pos := M.CYx_pos hc1b
  have hczxB_pos : 0 < czxB := by dsimp only [czxB]; positivity
  have hcwzB_pos : 0 < cwzB + 1 := by dsimp only [cwzB]; positivity
  have h1 : αb ≤ 1 / (2 * M.LNablaPhi) :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : αb ≤ min (2 / (M.μ_g + M.L_g1)) (1 / (4 * M.μ_g)) / c1b :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have h3 : αb ≤ M.μ_g / (8 * M.L_g1 ^ 2 * c1b) :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4 : αb ≤ min (1 / (4 * M.μ_g)) (1 / M.L_g1) / c2 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have h5 : αb ≤ M.μ_g / (32 * (KΛ + 1) * c2) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have h6 : αb ≤ 1 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h7 : αb ≤ 1 / c3 :=
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have h8 : αb ≤ 1 / (8 * c3 * (cwzB + 1) * czxB) := (min_le_right _ _).trans (min_le_right _ _)
  rw [barAlpha_def]; refine le_min (le_min (le_min ?_ ?_) ?_) (le_min (le_min ?_ ?_) ?_)
  · exact (div_le_self hαb_pos.le hD_ge1).trans h1
  · rw [le_div_iff₀ hc1_pos, barBeta_def]; have h2' := (le_div_iff₀ hc1b).1 h2
    have hαc1 : αb / (1 + ω_P ^ 3) * c1 ≤ αb * c1b := by
      rw [show αb / (1 + ω_P ^ 3) * c1 = (αb * c1b) * (Real.sqrt ω_P / (1 + ω_P ^ 3)) by
        dsimp only [c1]; ring]
      exact mul_le_of_le_one_right (mul_nonneg hαb_pos.le hc1b.le)
        ((div_le_one hD_pos).2 (hsqrt_le.trans hω_le_D))
    refine le_min (hαc1.trans h2') ?_; split_ifs with hlam
    · exact hαc1.trans (h2'.trans (min_le_right _ _))
    · have : 0 < M.lambdaY ω_P := lt_of_not_ge hlam
      rw [le_div_iff₀ (by positivity : 0 < 8 * M.lambdaY ω_P)]
      have h3' := (le_div_iff₀ (by positivity : 0 < 8 * M.L_g1 ^ 2 * c1b)).1 h3
      have hlam_le : M.lambdaY ω_P ≤ ω_P * M.L_g1 ^ 2 := by
        rw [lambdaY_def]; nlinarith [sq_nonneg M.L_g1]
      have hfac : Real.sqrt ω_P * ω_P ≤ 1 + ω_P ^ 3 :=
        ((mul_le_mul_of_nonneg_right hsqrt_le hω_pos.le).trans_eq (sq ω_P).symm).trans hω2_le_D
      have hstep : αb / (1 + ω_P ^ 3) * c1 * (8 * M.lambdaY ω_P) ≤
          αb * (8 * M.L_g1 ^ 2 * c1b) * (Real.sqrt ω_P * ω_P / (1 + ω_P ^ 3)) := by
        have hmul := mul_le_mul_of_nonneg_left hlam_le
          (by positivity : 0 ≤ αb / (1 + ω_P ^ 3) * c1 * 8)
        linarith [show αb / (1 + ω_P ^ 3) * c1 * (8 * M.lambdaY ω_P) =
            αb / (1 + ω_P ^ 3) * c1 * 8 * M.lambdaY ω_P by ring,
          show αb / (1 + ω_P ^ 3) * c1 * 8 * (ω_P * M.L_g1 ^ 2) =
            αb * (8 * M.L_g1 ^ 2 * c1b) * (Real.sqrt ω_P * ω_P / (1 + ω_P ^ 3)) by
              dsimp only [c1]; ring]
      exact hstep.trans ((mul_le_of_le_one_right (by positivity)
        ((div_le_one hD_pos).2 hfac)).trans h3')
  · rw [le_div_iff₀ hc2, barGamma_def]; have h4' := (le_div_iff₀ hc2).1 h4
    have hαc2 : αb / (1 + ω_P ^ 3) * c2 ≤ αb * c2 := by
      rw [show αb / (1 + ω_P ^ 3) * c2 = (αb * c2) / (1 + ω_P ^ 3) by ring]
      exact div_le_self (mul_nonneg hαb_pos.le hc2.le) hD_ge1
    refine le_min (hαc2.trans h4') ?_; split_ifs with hlamZ
    · exact hαc2.trans (h4'.trans (min_le_left _ _))
    · have : 0 < lambdaZ Λ_S := lt_of_not_ge hlamZ
      rw [le_div_iff₀ (by positivity : 0 < 16 * lambdaZ Λ_S)]
      have h5' := (le_div_iff₀ (by positivity : 0 < 32 * (KΛ + 1) * c2)).1 h5
      have hΛ_le : lambdaZ Λ_S ≤ 2 * (KΛ + 1) * (1 + ω_P ^ 3) := by
        rw [lambdaZ_def]
        have : Λ_S ≤ KΛ * (1 + ω_P ^ 3) :=
          hKΛ.trans (mul_le_mul_of_nonneg_right (le_max_left K_ΛS 0) hD_pos.le)
        nlinarith
      have hstep : αb / (1 + ω_P ^ 3) * c2 * (16 * lambdaZ Λ_S) ≤ αb * (32 * (KΛ + 1) * c2) := by
        have hmul := mul_le_mul_of_nonneg_left hΛ_le
          (by positivity : 0 ≤ αb / (1 + ω_P ^ 3) * c2 * 16)
        linarith [show αb / (1 + ω_P ^ 3) * c2 * (16 * lambdaZ Λ_S) =
            αb / (1 + ω_P ^ 3) * c2 * 16 * lambdaZ Λ_S by ring,
          show αb / (1 + ω_P ^ 3) * c2 * 16 * (2 * (KΛ + 1) * (1 + ω_P ^ 3)) =
            αb * (32 * (KΛ + 1) * c2) by field_simp [hD_pos.ne']; ring]
      exact hstep.trans h5'
  · exact (div_le_self hαb_pos.le hD_ge1).trans h6
  · exact (div_le_self hαb_pos.le hD_ge1).trans h7
  · split_ifs with hcwz
    · exact (div_le_self hαb_pos.le hD_ge1).trans h6
    · have : 0 < M.cwZ ω_P σ_g2 := lt_of_not_ge hcwz
      have hCZx_pos := M.CZx_pos hc1_pos hc2 σ_S2
      rw [le_div_iff₀ (by positivity : 0 < 8 * c3 * M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2)]
      have h8' := (le_div_iff₀ (by positivity : 0 < 8 * c3 * (cwzB + 1) * czxB)).1 h8
      have hcwz_le : M.cwZ ω_P σ_g2 ≤ (cwzB + 1) * ω_P := by
        rw [cwZ_def, lambdaY_def]; dsimp only [cwzB]; nlinarith [sq_nonneg σ_g2, sq_nonneg M.L_g1]
      have hCYx_eq : M.CYx c1 = M.CYx c1b / ω_P := by
        rw [CYx_def, CYx_def]; dsimp only [c1]; rw [mul_pow, Real.sq_sqrt hω_pos.le]
        field_simp [hc1b.ne', hμ.ne', hω_pos.ne']
      have hCZx_le : M.CZx c1 c2 σ_S2 ≤ czxB := by
        rw [CZx_def, hCYx_eq]; dsimp only [czxB]
        have hσ_le : σ_S2 ^ 2 ≤ KS2 * ω_P :=
          hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
        have h9 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + KS2) * ω_P := by
          have : 9 * M.BZY ^ 2 ≤ 9 * M.BZY ^ 2 * ω_P := le_mul_of_one_le_right (by positivity) hω
          linarith only [this, hσ_le]
        have hterm : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * (M.CYx c1b / ω_P) ≤
            2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * M.CYx c1b :=
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h9 zero_le_two) (sq_nonneg _))
            (by positivity : 0 ≤ M.CYx c1b / ω_P)).trans_eq (by field_simp [hω_pos.ne', hμ.ne'])
        exact add_le_add le_rfl hterm
      have hprod : M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2 ≤ (cwzB + 1) * czxB * (1 + ω_P ^ 3) :=
        (mul_le_mul hcwz_le hCZx_le hCZx_pos.le (by positivity)).trans
          (by rw [show (cwzB + 1) * ω_P * czxB = (cwzB + 1) * czxB * ω_P by ring]
              exact mul_le_mul_of_nonneg_left hω_le_D (by positivity))
      have hstep : αb / (1 + ω_P ^ 3) * (8 * c3 * M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2) ≤
          αb * (8 * c3 * (cwzB + 1) * czxB) := by
        have hmul := mul_le_mul_of_nonneg_left hprod
          (by positivity : 0 ≤ αb / (1 + ω_P ^ 3) * (8 * c3))
        have hL' : αb / (1 + ω_P ^ 3) * (8 * c3 * M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2) =
            αb / (1 + ω_P ^ 3) * (8 * c3) * (M.cwZ ω_P σ_g2 * M.CZx c1 c2 σ_S2) := by ring
        have hR' : αb / (1 + ω_P ^ 3) * (8 * c3) * ((cwzB + 1) * czxB * (1 + ω_P ^ 3)) =
            αb * (8 * c3 * (cwzB + 1) * czxB) := by field_simp [hD_pos.ne']
        rw [hL', ← hR']; exact hmul
      exact hstep.trans h8'

private lemma rateC0_le_brosBaseC0_mul (σ_g2 : ℝ) {ω_P σ_S2 K_S2 errY0 errZ0 errH0 Δ₀
    eY eZ eH d0 : ℝ} (hω : 1 ≤ ω_P) (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P)
    (heY₀ : 0 ≤ eY) (heY : eY ≤ errY0) (heZ₀ : 0 ≤ eZ) (heZ : eZ ≤ errZ0)
    (heH : eH ≤ errH0) (hd0 : d0 ≤ Δ₀) :
    M.rateC0 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) M.brosBaseC2 M.brosBaseC3
        ω_P σ_g2 σ_S2 eY eZ eH d0 ≤
      M.brosBaseC0 σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ * (1 + ω_P ^ 2) := by
  set c1b := M.brosBaseC1Factor K_S2; set c1 := c1b * Real.sqrt ω_P
  set c2 := M.brosBaseC2; set c3 := M.brosBaseC3
  set KS2 := max K_S2 0; set eYB := max errY0 0; set eZB := max errZ0 0
  set eHB := max errH0 0; set d0B := max Δ₀ 0
  set cy0B := M.CY0 c1b eYB
  set cz0B := 4 / (c2 * M.μ_g) * eZB + 2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy0B
  set ah0B := (1 / c3) * eHB + 2 * (M.CxY * cy0B + M.CxZ * cz0B)
  set ah2B := c3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2)) * cz0B
  have hμ := M.μ_g_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hc1b := M.brosBaseC1Factor_pos K_S2; have hc2 := M.brosBaseC2_pos
  have hc3 := M.brosBaseC3_pos; have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hsqrt_ge1 : 1 ≤ Real.sqrt ω_P := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hω
  have hsqrt_pos : 0 < Real.sqrt ω_P := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have hKS2_nn : 0 ≤ KS2 := le_max_right _ _; have heYB_nn : 0 ≤ eYB := le_max_right _ _
  have heZB_nn : 0 ≤ eZB := le_max_right _ _; have heHB_nn : 0 ≤ eHB := le_max_right _ _
  have hd0B_nn : 0 ≤ d0B := le_max_right _ _
  have hP2_ge1 : 1 ≤ 1 + ω_P ^ 2 := by nlinarith
  have hω_le_P2 : ω_P ≤ 1 + ω_P ^ 2 := by nlinarith [sq_nonneg (ω_P - 1)]
  have hcy0B_nn : 0 ≤ cy0B := by dsimp only [cy0B]; rw [CY0_def]; positivity
  have hcz0B_nn : 0 ≤ cz0B := by dsimp only [cz0B]; positivity
  have hah0B_nn : 0 ≤ ah0B := by dsimp only [ah0B]; positivity
  have hah2B_nn : 0 ≤ ah2B := by dsimp only [ah2B]; positivity
  have hCY0_le : M.CY0 c1 eY ≤ cy0B := by
    rw [CY0_def]; dsimp only [cy0B]; rw [CY0_def]
    have hinv : 4 / (c1 * M.μ_g) ≤ 4 / (c1b * M.μ_g) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc1b.le hsqrt_ge1) hμ.le)
    exact mul_le_mul hinv (heY.trans (le_max_left _ _)) heY₀ (by positivity)
  have hCZ0_le : M.CZ0 c1 c2 σ_S2 eY eZ ≤ cz0B * ω_P := by
    rw [CZ0_def]; dsimp only [cz0B]
    have hσ_le : σ_S2 ^ 2 ≤ KS2 * ω_P :=
      hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
    have h9 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + KS2) * ω_P := by
      nlinarith [sq_nonneg M.BZY]
    have ht1 : 4 / (c2 * M.μ_g) * eZ ≤ 4 / (c2 * M.μ_g) * eZB * ω_P :=
      (mul_le_mul_of_nonneg_left (heZ.trans (le_max_left _ _)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hω)
    have hCY0_nn : 0 ≤ M.CY0 c1 eY := by
      rw [CY0_def]; have : 0 < c1 := mul_pos hc1b hsqrt_pos; positivity
    have ht2 : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY0 c1 eY ≤
        2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy0B * ω_P :=
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h9 zero_le_two)
        (sq_nonneg M.μ_g)) hCY0_le hCY0_nn (by positivity)).trans_eq (by ring)
    linarith
  have hAh0_le : M.Ah0 c1 c2 c3 σ_S2 eY eZ eH ≤ ah0B * (1 + ω_P ^ 2) := by
    rw [Ah0_def, B0_def]; dsimp only [ah0B]
    have ht1 : (1 / c3) * eH ≤ (1 / c3) * eHB * (1 + ω_P ^ 2) :=
      (mul_le_mul_of_nonneg_left (heH.trans (le_max_left _ _)) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hP2_ge1)
    have ht2 : M.CxY * M.CY0 c1 eY ≤ M.CxY * cy0B * (1 + ω_P ^ 2) :=
      (mul_le_mul_of_nonneg_left hCY0_le hCxY.le).trans
        (le_mul_of_one_le_right (by positivity) hP2_ge1)
    have ht3 : M.CxZ * M.CZ0 c1 c2 σ_S2 eY eZ ≤ M.CxZ * cz0B * (1 + ω_P ^ 2) :=
      (mul_le_mul_of_nonneg_left hCZ0_le hCxZ.le).trans
        (by rw [show M.CxZ * (cz0B * ω_P) = M.CxZ * cz0B * ω_P by ring]
            exact mul_le_mul_of_nonneg_left hω_le_P2 (by positivity))
    linarith
  have hAh2_le : M.Ah2 c1 c2 c3 ω_P σ_g2 σ_S2 eY eZ ≤ ah2B * (1 + ω_P ^ 2) := by
    rw [Ah2_def]; dsimp only [ah2B]
    have hcwz_le : M.cwZ ω_P σ_g2 ≤ 2 * (σ_g2 ^ 2 + M.L_g1 ^ 2) * ω_P := by
      rw [cwZ_def, lambdaY_def]; nlinarith [sq_nonneg σ_g2, sq_nonneg M.L_g1]
    have hCZ0_nn : 0 ≤ M.CZ0 c1 c2 σ_S2 eY eZ := by
      rw [CZ0_def, CY0_def]; have : 0 < c1 := mul_pos hc1b hsqrt_pos; positivity
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hcwz_le hc3.le) hCZ0_le hCZ0_nn
      (by positivity)
    exact hprod.trans
      (by rw [show c3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2) * ω_P) * (cz0B * ω_P) =
              c3 * (2 * (σ_g2 ^ 2 + M.L_g1 ^ 2)) * cz0B * ω_P ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [rateC0_def, brosBaseC0_def]; dsimp only
  refine max_le ?_ ?_
  · have hd_le := (hd0.trans (le_max_left _ _)).trans (le_mul_of_one_le_right hd0B_nn hP2_ge1)
    have h1 := mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 10)
    have h2 := mul_le_mul_of_nonneg_left hAh0_le (by norm_num : (0 : ℝ) ≤ 6)
    have h3 := mul_le_mul_of_nonneg_left hAh2_le (by norm_num : (0 : ℝ) ≤ 6)
    linarith
  · have hsum_nn : 0 ≤ 10 * d0B + 6 * ah0B + 6 * ah2B := by positivity
    nlinarith

private lemma rateC1_le_brosBaseC1_mul (σ_f1 σ_g1 σ_g2 : ℝ)
    {ω_P σ_S0 σ_S2 Λ_S K_S0 K_S2 K_ΛS : ℝ}
    (hω : 1 ≤ ω_P) (hΛ_nn : 0 ≤ Λ_S) (hKS0 : σ_S0 ^ 2 ≤ K_S0 * ω_P)
    (hKS2 : σ_S2 ^ 2 ≤ K_S2 * ω_P) (hKΛ : Λ_S ≤ K_ΛS * (1 + ω_P ^ 3)) :
    M.rateC1 (M.brosBaseC1Factor K_S2 * Real.sqrt ω_P) M.brosBaseC2 M.brosBaseC3
        ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S ≤
      M.brosBaseC1 σ_f1 σ_g1 σ_g2 K_S0 K_S2 K_ΛS * (1 + ω_P ^ 4) := by
  set c1b := M.brosBaseC1Factor K_S2; set c1 := c1b * Real.sqrt ω_P
  set c2 := M.brosBaseC2; set c3 := M.brosBaseC3
  set KS0 := max K_S0 0; set KS2 := max K_S2 0; set KΛ := max K_ΛS 0
  set cy1B := 8 * c1b / M.μ_g * σ_g1 ^ 2
  set barS0B := KS0 + 4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2
  set cz1B := 8 * c2 / M.μ_g * barS0B + 2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy1B
  set cwzB := 2 * (σ_g2 ^ 2 + M.L_g1 ^ 2); set swB := σ_f1 ^ 2 + cwzB * (M.L_f0 ^ 2 / M.μ_g ^ 2)
  have hμ := M.μ_g_pos; have hCxY := M.CxY_pos; have hCxZ := M.CxZ_pos
  have hc1b := M.brosBaseC1Factor_pos K_S2; have hc2 := M.brosBaseC2_pos
  have hc3 := M.brosBaseC3_pos; have hω_pos : 0 < ω_P := lt_of_lt_of_le zero_lt_one hω
  have hsqrt_pos : 0 < Real.sqrt ω_P := Real.sqrt_pos.2 hω_pos
  have hsqrt_le := sqrt_le_self_of_one_le hω
  have hKS0_nn : 0 ≤ KS0 := le_max_right _ _; have hKS2_nn : 0 ≤ KS2 := le_max_right _ _
  have hKΛ_nn : 0 ≤ KΛ := le_max_right _ _
  have hω3_ge1 : 1 ≤ ω_P ^ 3 := one_le_pow₀ hω
  have hω_le_ω3 : ω_P ≤ ω_P ^ 3 := by nlinarith [sq_nonneg (ω_P - 1)]
  have hω2_le_ω3 : ω_P ^ 2 ≤ ω_P ^ 3 := by nlinarith [sq_nonneg (ω_P - 1)]
  have hω3_le_P4 : ω_P ^ 3 ≤ 1 + ω_P ^ 4 := by nlinarith [sq_nonneg (ω_P - 1)]
  have hω2_le_P4 := hω2_le_ω3.trans hω3_le_P4; have hω_le_P4 := hω_le_ω3.trans hω3_le_P4
  have hP4_ge1 : 1 ≤ 1 + ω_P ^ 4 := by linarith [pow_nonneg hω_pos.le 4]
  have hcy1B_nn : 0 ≤ cy1B := by dsimp only [cy1B]; positivity
  have hbarS0B_nn : 0 ≤ barS0B := by dsimp only [barS0B]; positivity
  have hcz1B_nn : 0 ≤ cz1B := by dsimp only [cz1B]; positivity
  have hcwzB_nn : 0 ≤ cwzB := by dsimp only [cwzB]; positivity
  have hswB_nn : 0 ≤ swB := by dsimp only [swB]; positivity
  have hCY1_le : M.CY1 c1 ω_P σ_g1 ≤ cy1B * ω_P ^ 2 := by
    rw [CY1_def, sigmaYSq_def]; dsimp only [cy1B, c1]
    have h1 := (mul_le_mul_of_nonneg_right hsqrt_le hω_pos.le).trans_eq (sq ω_P).symm
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * c1b / M.μ_g * σ_g1 ^ 2)
    linarith [show 8 * (c1b * Real.sqrt ω_P) / M.μ_g * (ω_P * σ_g1 ^ 2) =
      8 * c1b / M.μ_g * σ_g1 ^ 2 * (Real.sqrt ω_P * ω_P) by ring]
  have hbarS0_le : M.barSigmaS0Sq σ_S0 Λ_S ≤ barS0B * ω_P ^ 3 := by
    rw [barSigmaS0Sq_def]; dsimp only [barS0B]
    have h1 := (hKS0.trans (mul_le_mul_of_nonneg_right (le_max_left K_S0 0) hω_pos.le)).trans
      (mul_le_mul_of_nonneg_left hω_le_ω3 hKS0_nn)
    have h2 : Λ_S ≤ 2 * KΛ * ω_P ^ 3 :=
      (hKΛ.trans (mul_le_mul_of_nonneg_right (le_max_left K_ΛS 0) (by positivity))).trans
        ((mul_le_mul_of_nonneg_left (by linarith : 1 + ω_P ^ 3 ≤ 2 * ω_P ^ 3) hKΛ_nn).trans_eq
          (by ring))
    have h3 : 2 * Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2 ≤ 4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2 * ω_P ^ 3 := by
      have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * M.L_f0 ^ 2 / M.μ_g ^ 2)
      linarith [show Λ_S * (2 * M.L_f0 ^ 2 / M.μ_g ^ 2) = 2 * Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2 by ring,
        show 2 * KΛ * ω_P ^ 3 * (2 * M.L_f0 ^ 2 / M.μ_g ^ 2) =
          4 * KΛ * M.L_f0 ^ 2 / M.μ_g ^ 2 * ω_P ^ 3 by ring]
    linarith
  have hCZ1_le : M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S ≤ cz1B * ω_P ^ 3 := by
    rw [CZ1_def]; dsimp only [cz1B]
    have hσ_le : σ_S2 ^ 2 ≤ KS2 * ω_P :=
      hKS2.trans (mul_le_mul_of_nonneg_right (le_max_left K_S2 0) hω_pos.le)
    have h9 : 9 * M.BZY ^ 2 + σ_S2 ^ 2 ≤ (9 * M.BZY ^ 2 + KS2) * ω_P := by
      nlinarith [sq_nonneg M.BZY]
    have hCY1_nn : 0 ≤ M.CY1 c1 ω_P σ_g1 := by
      rw [CY1_def, sigmaYSq_def]; have : 0 < c1 := mul_pos hc1b hsqrt_pos; positivity
    have ht1 : 8 * c2 / M.μ_g * M.barSigmaS0Sq σ_S0 Λ_S ≤ 8 * c2 / M.μ_g * barS0B * ω_P ^ 3 := by
      linarith [mul_le_mul_of_nonneg_left hbarS0_le (by positivity : 0 ≤ 8 * c2 / M.μ_g)]
    have ht2 : 2 * (9 * M.BZY ^ 2 + σ_S2 ^ 2) / M.μ_g ^ 2 * M.CY1 c1 ω_P σ_g1 ≤
        2 * (9 * M.BZY ^ 2 + KS2) / M.μ_g ^ 2 * cy1B * ω_P ^ 3 :=
      (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h9 zero_le_two)
        (sq_nonneg M.μ_g)) hCY1_le hCY1_nn (by positivity)).trans_eq (by ring)
    linarith
  have hcwz_le : M.cwZ ω_P σ_g2 ≤ cwzB * ω_P := by
    rw [cwZ_def, lambdaY_def]; dsimp only [cwzB]; nlinarith [sq_nonneg σ_g2, sq_nonneg M.L_g1]
  have hsw_le : M.sigmaWSq ω_P σ_f1 σ_g2 ≤ swB * ω_P := by
    rw [sigmaWSq_def]; dsimp only [swB]
    linarith [le_mul_of_one_le_right (sq_nonneg σ_f1) hω,
      mul_le_mul_of_nonneg_right hcwz_le (by positivity : 0 ≤ M.L_f0 ^ 2 / M.μ_g ^ 2)]
  have hCZ1_nn : 0 ≤ M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S := by
    rw [CZ1_def, CY1_def]; have : 0 < c1 := mul_pos hc1b hsqrt_pos
    have := sigmaYSq_nonneg (zero_le_one.trans hω) σ_g1
    have := M.barSigmaS0Sq_nonneg σ_S0 hΛ_nn; positivity
  set core := 2 * (M.CxY * cy1B + M.CxZ * cz1B) + c3 * cwzB * cz1B + c3 * swB
  have hAh1_le : M.Ah1 c1 c2 c3 ω_P σ_f1 σ_g1 σ_g2 σ_S0 σ_S2 Λ_S ≤ core * (1 + ω_P ^ 4) := by
    rw [Ah1_def, B1_def]; dsimp only [core]
    have ht1 : M.CxY * M.CY1 c1 ω_P σ_g1 ≤ M.CxY * cy1B * (1 + ω_P ^ 4) :=
      (mul_le_mul_of_nonneg_left hCY1_le hCxY.le).trans
        (by rw [show M.CxY * (cy1B * ω_P ^ 2) = M.CxY * cy1B * ω_P ^ 2 by ring]
            exact mul_le_mul_of_nonneg_left hω2_le_P4 (by positivity))
    have ht2 : M.CxZ * M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S ≤ M.CxZ * cz1B * (1 + ω_P ^ 4) :=
      (mul_le_mul_of_nonneg_left hCZ1_le hCxZ.le).trans
        (by rw [show M.CxZ * (cz1B * ω_P ^ 3) = M.CxZ * cz1B * ω_P ^ 3 by ring]
            exact mul_le_mul_of_nonneg_left hω3_le_P4 (by positivity))
    have ht3 : c3 * M.cwZ ω_P σ_g2 * M.CZ1 c1 c2 ω_P σ_g1 σ_S0 σ_S2 Λ_S ≤
        c3 * cwzB * cz1B * (1 + ω_P ^ 4) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hcwz_le hc3.le) hCZ1_le hCZ1_nn (by positivity)).trans
        (by rw [show c3 * (cwzB * ω_P) * (cz1B * ω_P ^ 3) = c3 * cwzB * cz1B * ω_P ^ 4 by ring]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have ht4 : c3 * M.sigmaWSq ω_P σ_f1 σ_g2 ≤ c3 * swB * (1 + ω_P ^ 4) :=
      (mul_le_mul_of_nonneg_left hsw_le hc3.le).trans
        (by rw [show c3 * (swB * ω_P) = c3 * swB * ω_P by ring]
            exact mul_le_mul_of_nonneg_left hω_le_P4 (by positivity))
    linarith
  rw [rateC1_def, brosBaseC1_def]; dsimp only
  have hcore_nn : 0 ≤ core := by dsimp only [core]; positivity
  refine max_le ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hAh1_le (by norm_num : (0 : ℝ) ≤ 6)).trans (by
      rw [show 6 * (core * (1 + ω_P ^ 4)) = (6 * core) * (1 + ω_P ^ 4) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact hP4_ge1.trans (le_mul_of_one_le_left (by positivity : 0 ≤ 1 + ω_P ^ 4)
      (by linarith : (1 : ℝ) ≤ 6 * core + 1))

end BilevelSmoothModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

namespace BrosFilteredProcess

variable {M : BilevelSmoothModel X Y} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} (S : BrosFilteredProcess M P ℱ)

section ScaledGeneric

variable [CompleteSpace X] [CompleteSpace Y]
  {K_S0 K_S2 K_ΛS errY0 errZ0 errH0 Δ₀ Φ_star α : ℝ}
  (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
  (hKS0 : S.σ_S0 ^ 2 ≤ K_S0 * S.ω_P) (hKS2 : S.σ_S2 ^ 2 ≤ K_S2 * S.ω_P)
  (hKΛ : S.Λ_S ≤ K_ΛS * (1 + S.ω_P ^ 3))
  (hY0 : S.errY 0 ≤ errY0) (hZ0 : S.errZ 0 ≤ errZ0) (hH0 : S.errH 0 ≤ errH0)
  (hΔ₀ : (∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star ≤ Δ₀)
  (hα₀ : 0 < α) (hα_bar : α ≤ M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS / (1 + S.ω_P ^ 3))
  (hα : ∀ k : ℕ, S.α k = α)
  (hβ : ∀ k : ℕ, S.β k = (M.brosBaseC1Factor K_S2 * Real.sqrt S.ω_P) * α)
  (hγ : ∀ k : ℕ, S.γ k = M.brosBaseC2 * α) (hθ : ∀ k : ℕ, S.θ k = M.brosBaseC3 * α)

include hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hα₀ hα_bar hα hβ hγ hθ

/-- Theorem 1 projection-ratio scaled stationarity rate:
with genuinely $\omega_P$-independent constants `brosBaseBarAlpha`, `brosBaseC0`, `brosBaseC1`,
and coupling $c_1 = c_{1,\mathrm{base}} \sqrt{\omega_P}$, $c_2 = c_{2,\mathrm{base}}$,
$c_3 = c_{3,\mathrm{base}}$, every $0 < \alpha \le \bar\alpha_{\mathrm{base}} / (1 + \omega_P^3)$
satisfies
$\frac{1}{K} \sum_{k=0}^{K-1} \mathbb{E}[\|\nabla \Phi(x^k)\|^2] \le
2 \left(\frac{C_{0,\mathrm{base}} (1 + \omega_P^2)}{K \alpha} +
C_{1,\mathrm{base}} (1 + \omega_P^4) \alpha\right)$. -/
theorem avg_expGradSq_le_omegaP_scaled {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ * (1 + S.ω_P ^ 2) / ((K : ℝ) * α) +
        M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS * (1 + S.ω_P ^ 4) * α) := by
  have hω_pos : 0 < S.ω_P := lt_of_lt_of_le zero_lt_one S.hω_P
  have hc1_pos := mul_pos (M.brosBaseC1Factor_pos K_S2) (Real.sqrt_pos.2 hω_pos)
  have hbase := S.avg_expGradSq_le hc1_pos M.brosBaseC2_pos M.brosBaseC3_pos hΦ
    (M.rho0_brosBase_le_one_eighth S.hω_P hKS2) hα₀
    (hα_bar.trans (M.brosBaseBarAlpha_div_le_barAlpha S.hω_P hKS2 hKΛ)) hα hβ hγ hθ hK
  have hC0 := M.rateC0_le_brosBaseC0_mul S.σ_g2 S.hω_P hKS2 (S.errY_nonneg 0) hY0
    (S.errZ_nonneg 0) hZ0 hH0 hΔ₀
  have hC1 := M.rateC1_le_brosBaseC1_mul S.σ_f1 S.σ_g1 S.σ_g2 S.hω_P S.hΛ_S hKS0 hKS2 hKΛ
  have hKα_pos : 0 < (K : ℝ) * α := mul_pos (Nat.cast_pos.2 hK) hα₀
  linarith [div_le_div_of_nonneg_right hC0 hKα_pos.le, mul_le_mul_of_nonneg_right hC1 hα₀.le]

/-- Theorem 1 projection-ratio scaled randomized stopping bound (product-measure form). -/
theorem integral_uniformFinMeasure_expGradSq_le_omegaP_scaled {K : ℕ} (hK : 1 ≤ K) :
    ∫ r : Fin K, S.expGradSq r ∂uniformFinMeasure K hK ≤
      2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ * (1 + S.ω_P ^ 2) / ((K : ℝ) * α) +
        M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS * (1 + S.ω_P ^ 4) * α) := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_eq_sum_range, ← one_div]
  exact S.avg_expGradSq_le_omegaP_scaled hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hα₀ hα_bar
    hα hβ hγ hθ (by omega)

/-- Theorem 1 projection-ratio scaled randomized stopping bound (independent index form). -/
theorem integral_stopping_hypergrad_sq_le_omegaP_scaled {K : ℕ} (hK : 1 ≤ K) {R : Ω → Fin K}
    (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ * (1 + S.ω_P ^ 2) / ((K : ℝ) * α) +
        M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS * (1 + S.ω_P ^ 4) * α) := by
  rw [S.integral_stopping_hypergrad_sq_eq_avg hK hR_meas hR_law hR_indep]
  exact S.avg_expGradSq_le_omegaP_scaled hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hα₀ hα_bar
    hα hβ hγ hθ (by omega)

end ScaledGeneric

section ScaledSchedule

variable [CompleteSpace X] [CompleteSpace Y]
  {K_S0 K_S2 K_ΛS errY0 errZ0 errH0 Δ₀ Φ_star : ℝ}
  (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
  (hKS0 : S.σ_S0 ^ 2 ≤ K_S0 * S.ω_P) (hKS2 : S.σ_S2 ^ 2 ≤ K_S2 * S.ω_P)
  (hKΛ : S.Λ_S ≤ K_ΛS * (1 + S.ω_P ^ 3))
  (hY0 : S.errY 0 ≤ errY0) (hZ0 : S.errZ 0 ≤ errZ0) (hH0 : S.errH 0 ≤ errH0)
  (hΔ₀ : (∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star ≤ Δ₀)
  {K : ℕ} (hK : 1 ≤ K)
  (hα : ∀ k : ℕ, S.α k =
    explicitConstStepsize (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS / (1 + S.ω_P ^ 3)) K)
  (hβ : ∀ k : ℕ, S.β k = (M.brosBaseC1Factor K_S2 * Real.sqrt S.ω_P) *
    explicitConstStepsize (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS / (1 + S.ω_P ^ 3)) K)
  (hγ : ∀ k : ℕ, S.γ k = M.brosBaseC2 *
    explicitConstStepsize (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS / (1 + S.ω_P ^ 3)) K)
  (hθ : ∀ k : ℕ, S.θ k = M.brosBaseC3 *
    explicitConstStepsize (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS / (1 + S.ω_P ^ 3)) K)

include hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hK hα hβ hγ hθ

/-- Theorem 1 $\mathcal{O}((1 + \omega_P^4) K^{-1/2})$ stationarity rate under
$\alpha = \min\{\bar\alpha_{\mathrm{base}} / (1 + \omega_P^3),\, 1 / \sqrt{K}\}$. -/
theorem avg_expGradSq_le_omegaP_inv_sqrt
    (hK_ge : (1 + S.ω_P ^ 3) ^ 2 / (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS) ^ 2 ≤ (K : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, S.expGradSq k ≤
      2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
          M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) * (1 + S.ω_P ^ 4) /
        Real.sqrt (K : ℝ) := by
  set α_bar := M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS / (1 + S.ω_P ^ 3)
  have hD_pos : 0 < 1 + S.ω_P ^ 3 := by have := S.hω_P; positivity
  have hα_bar_pos : 0 < α_bar := div_pos (M.brosBaseBarAlpha_pos _ _ _) hD_pos
  have hinv_eq :
      1 / α_bar ^ 2 = (1 + S.ω_P ^ 3) ^ 2 / (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS) ^ 2 := by
    dsimp only [α_bar]; rw [div_pow, one_div_div]
  have hα_eq := explicitConstStepsize_eq_inv_sqrt hα_bar_pos (by rwa [hinv_eq])
  have hbase := S.avg_expGradSq_le_omegaP_scaled hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀
    (explicitConstStepsize_pos hα_bar_pos hK) (explicitConstStepsize_le α_bar K)
    hα hβ hγ hθ (Nat.succ_le_iff.1 hK)
  rw [hα_eq, two_mul_rate_inv_sqrt_eq hK] at hbase
  have hP2_le_P4 : 1 + S.ω_P ^ 2 ≤ 1 + S.ω_P ^ 4 :=
    add_le_add le_rfl (pow_le_pow_right₀ S.hω_P (by decide : 2 ≤ 4))
  have hC0_pos := M.brosBaseC0_pos S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀
  have hnum : M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ * (1 + S.ω_P ^ 2) +
      M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS * (1 + S.ω_P ^ 4) ≤
      (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
        M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) * (1 + S.ω_P ^ 4) := by
    linarith [mul_le_mul_of_nonneg_left hP2_le_P4 hC0_pos.le]
  exact hbase.trans (by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two)
      (Real.sqrt_nonneg _))

/-- Theorem 1 $\mathcal{O}((1 + \omega_P^4) K^{-1/2})$ randomized stopping rate
(product-measure form). -/
theorem integral_uniformFinMeasure_expGradSq_le_omegaP_inv_sqrt
    (hK_ge : (1 + S.ω_P ^ 3) ^ 2 / (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS) ^ 2 ≤ (K : ℝ)) :
    ∫ r : Fin K, S.expGradSq r ∂uniformFinMeasure K hK ≤
      2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
          M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) * (1 + S.ω_P ^ 4) /
        Real.sqrt (K : ℝ) := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_eq_sum_range, ← one_div]
  exact S.avg_expGradSq_le_omegaP_inv_sqrt hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hK hα hβ hγ hθ hK_ge

/-- Theorem 1 $\mathcal{O}((1 + \omega_P^4) K^{-1/2})$ randomized stopping rate (index form). -/
theorem integral_stopping_hypergrad_sq_le_omegaP_inv_sqrt
    (hK_ge : (1 + S.ω_P ^ 3) ^ 2 / (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS) ^ 2 ≤ (K : ℝ))
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P ≤
      2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
          M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) * (1 + S.ω_P ^ 4) /
        Real.sqrt (K : ℝ) := by
  rw [S.integral_stopping_hypergrad_sq_eq_avg hK hR_meas hR_law hR_indep]
  exact S.avg_expGradSq_le_omegaP_inv_sqrt hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hK hα hβ hγ hθ hK_ge

/-- Theorem 1 $\mathcal{O}((1 + \omega_P^4)^2 \varepsilon^{-2})$ sample complexity bound
(product-measure form). -/
theorem omegaP_sample_complexity_eps_sq {ε : ℝ} (hε : 0 < ε)
    (hK_ge : max ((1 + S.ω_P ^ 3) ^ 2 / (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS) ^ 2)
      (4 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
          M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) ^ 2 *
        (1 + S.ω_P ^ 4) ^ 2 / ε ^ 2) ≤ (K : ℝ)) :
    ∫ r : Fin K, S.expGradSq r ∂uniformFinMeasure K hK ≤ ε := by
  rw [integral_uniformFinMeasure, Fin.sum_univ_eq_sum_range, ← one_div]
  have h1 := S.avg_expGradSq_le_omegaP_inv_sqrt hΦ hKS0 hKS2 hKΛ
    hY0 hZ0 hH0 hΔ₀ hK hα hβ hγ hθ ((le_max_left _ _).trans hK_ge)
  set A := (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
    M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) * (1 + S.ω_P ^ 4)
  have hA_nn : 0 ≤ A := by
    have := M.brosBaseC0_pos S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀
    have := M.brosBaseC1_pos S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS
    have := S.hω_P; positivity
  have hK2 : 4 * A ^ 2 / ε ^ 2 ≤ (K : ℝ) := by
    have h := (le_max_right _ _).trans hK_ge
    rwa [show 4 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
        M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) ^ 2 *
      (1 + S.ω_P ^ 4) ^ 2 / ε ^ 2 = 4 * A ^ 2 / ε ^ 2 by dsimp only [A]; ring] at h
  rw [show 2 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
      M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) * (1 + S.ω_P ^ 4) / Real.sqrt (K : ℝ) =
      2 * A / Real.sqrt (K : ℝ) by dsimp only [A]; ring] at h1
  exact h1.trans (inv_sqrt_rate_le_eps hA_nn hε hK2)

/-- Theorem 1 $\mathcal{O}((1 + \omega_P^4)^2 \varepsilon^{-2})$ sample complexity bound
(independent random index form). -/
theorem omegaP_stopping_sample_complexity_eps_sq {ε : ℝ} (hε : 0 < ε)
    (hK_ge : max ((1 + S.ω_P ^ 3) ^ 2 / (M.brosBaseBarAlpha S.σ_g2 K_S2 K_ΛS) ^ 2)
      (4 * (M.brosBaseC0 S.σ_g2 K_S2 errY0 errZ0 errH0 Δ₀ +
          M.brosBaseC1 S.σ_f1 S.σ_g1 S.σ_g2 K_S0 K_S2 K_ΛS) ^ 2 *
        (1 + S.ω_P ^ 4) ^ 2 / ε ^ 2) ≤ (K : ℝ))
    {R : Ω → Fin K} (hR_meas : Measurable R) (hR_law : P.map R = uniformFinMeasure K hK)
    (hR_indep : ∀ k : Fin K, Indep (ℱ k) (MeasurableSpace.comap R inferInstance) P) :
    ∫ ω, ‖M.hypergrad (S.x (R ω) ω)‖ ^ 2 ∂P ≤ ε := by
  rw [S.integral_stopping_hypergrad_sq_eq_avg hK hR_meas hR_law hR_indep]
  have h1 := S.omegaP_sample_complexity_eps_sq hΦ hKS0 hKS2 hKΛ hY0 hZ0 hH0 hΔ₀ hK
    hα hβ hγ hθ hε hK_ge
  rwa [integral_uniformFinMeasure, Fin.sum_univ_eq_sum_range, ← one_div] at h1

end ScaledSchedule

end BrosFilteredProcess

end OmegaPScaling

end Papers.arxiv_2605_10288

end
