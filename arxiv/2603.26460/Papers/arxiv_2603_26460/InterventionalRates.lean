module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentinian Lungu, Anish Dhir, Mark van der
   Wilk, Ioannis Kontoyiannis, "The relative value of interventional and observational samples
   in Bayesian Causal Linear Gaussian Models", arXiv:2603.26460,
   https://arxiv.org/abs/2603.26460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Interventional Posterior Concentration Rates (`arxiv-2603.26460`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of the exponential
posterior concentration rate functions $D_{12}(\eta)$, $D_{13}(\eta)$, $D_{21}(\eta)$, and
$D_{23}(\eta)$ and their analytic properties from Valentinian Lungu, Anish Dhir, Mark van der
Wilk, and Ioannis Kontoyiannis, *The relative value of interventional and observational samples in
Bayesian Causal Linear Gaussian Models* (`arXiv:2603.26460`).

## Main declarations

- **Variances & exponential rate functions**:
  - `Papers.arxiv_2603_26460.sigma1XSq`, `Papers.arxiv_2603_26460.sigma1YSq`,
    `Papers.arxiv_2603_26460.sigma2YSq` and their positivity/definitional lemmas.
  - `Papers.arxiv_2603_26460.D12`, `Papers.arxiv_2603_26460.D13`,
    `Papers.arxiv_2603_26460.D21`, `Papers.arxiv_2603_26460.D23`, together with `_def`
    lemmas, boundary evaluations at $\eta = 0, 1$, and exact difference identities
    `Papers.arxiv_2603_26460.D12_sub_D13` and `Papers.arxiv_2603_26460.D21_sub_D23`.
- **Rate comparison, positivity & Gaussian KL decompositions**:
  - `Papers.arxiv_2603_26460.D12_lt_D13`, `Papers.arxiv_2603_26460.D21_lt_D23`,
    `Papers.arxiv_2603_26460.D12_pos`, `Papers.arxiv_2603_26460.D13_pos`,
    `Papers.arxiv_2603_26460.D21_pos`, `Papers.arxiv_2603_26460.D23_pos`.
  - `Papers.arxiv_2603_26460.D12_eq_kl_sum`, `Papers.arxiv_2603_26460.D13_eq_kl_sum`,
    `Papers.arxiv_2603_26460.D21_eq_kl_sum`, `Papers.arxiv_2603_26460.D23_eq_kl_sum`.
- **Analytic properties of $D_{12}$ (Lemma 4.1, Eq. (10))**:
  - `Papers.arxiv_2603_26460.D12Deriv`, `Papers.arxiv_2603_26460.D12Deriv2`,
    `Papers.arxiv_2603_26460.hasDerivAt_D12`,
    `Papers.arxiv_2603_26460.hasDerivAt_D12_of_pos`,
    `Papers.arxiv_2603_26460.hasDerivAt_D12Deriv`,
    `Papers.arxiv_2603_26460.deriv_D12`,
    `Papers.arxiv_2603_26460.iter_deriv_two_D12`.
  - `Papers.arxiv_2603_26460.continuousOn_D12`,
    `Papers.arxiv_2603_26460.strictConcaveOn_Icc_D12`,
    `Papers.arxiv_2603_26460.strictConcaveOn_D12`,
    `Papers.arxiv_2603_26460.D12_tendsto_zero`, `Papers.arxiv_2603_26460.D12_tendsto_one`.
  - `Papers.arxiv_2603_26460.D12_existsUnique_maximizer`,
    `Papers.arxiv_2603_26460.D12_existsUnique_isMaxOn`,
    `Papers.arxiv_2603_26460.D12_strictAntiOn`,
    `Papers.arxiv_2603_26460.D12_strictAntiOn_Ioo`.
- **Analytic properties of $D_{21}$ (Lemma 4.2)**:
  - `Papers.arxiv_2603_26460.continuousOn_D21`,
    `Papers.arxiv_2603_26460.strictConcaveOn_Icc_D21`,
    `Papers.arxiv_2603_26460.strictConcaveOn_D21`,
    `Papers.arxiv_2603_26460.D21_tendsto_zero`, `Papers.arxiv_2603_26460.D21_tendsto_one`,
    `Papers.arxiv_2603_26460.D21_existsUnique_maximizer`,
    `Papers.arxiv_2603_26460.D21_existsUnique_isMaxOn`.
- **Parameter regime witnesses**:
  - `Papers.arxiv_2603_26460.D12_interior_regime_example`,
    `Papers.arxiv_2603_26460.D12_decreasing_regime_example`.

## Source correspondence

- Theorem 4.1 (Eq. (8), Eq. (9); `uai2026-template.tex:273–298`) and Appendix D/E proofs
  (`uai2026-template.tex:951–956, 1025–1033`): `D12`, `D13`, `D21`, `D23`, `D12_sub_D13`,
  `D21_sub_D23`, `D12_lt_D13`, `D21_lt_D23`, `D12_pos`, `D21_pos`.
- Lemma 4.1 (Eq. (10); `uai2026-template.tex:302–311`, Appendix A `uai2026-template.tex:708–728`):
  `hasDerivAt_D12`, `hasDerivAt_D12Deriv`, `strictConcaveOn_D12`, `D12_tendsto_zero`,
  `D12_tendsto_one`, `D12_existsUnique_maximizer`, `D12_strictAntiOn`.
- Lemma 4.2 (`uai2026-template.tex:313–316`, Appendix A `uai2026-template.tex:731–744`):
  `strictConcaveOn_D21`, `D21_tendsto_zero`, `D21_tendsto_one`, `D21_existsUnique_maximizer`.

## Formalization Notes

- In Eq. (9) (`uai2026-template.tex:295`) and Theorem E.1 (`uai2026-template.tex:979`), the factor
  $\bigl(\sigma_{2,Y}^2 / \tau_2^{*2}\bigr)^{\eta/2}$ is placed outside the logarithm instead
  of adding $\frac{\eta}{2}\log\bigl(\sigma_{2,Y}^2 / \tau_2^{*2}\bigr)$; `D21` formalizes the
  repaired additive formula proved in Appendix E (`uai2026-template.tex:1026`) and
  `uai2026-template.tex:735`.
- In the Appendix D calculation of $D_{12} - D_{13}$ (`uai2026-template.tex:953`), the
  intermediate line writes $-\frac{1-\eta}{2}\log(w^{*2}\tau_2^{*2} + \tau_1^{*2})$ instead of
  $-\frac{\eta}{2}\log(w^{*2}\tau_2^{*2} + \tau_1^{*2})$ before simplifying to the correct
  final expression $-\frac{\eta}{2}\log\frac{w^{*2}\tau_2^{*2}+\tau_1^{*2}}{\tau_1^{*2}}$.
- In the Appendix A proof of Lemma 4.2 (`uai2026-template.tex:738`), the second derivative of the
  inner fraction is stated to be strictly positive, whereas it vanishes when $y = 0$; strict
  concavity of $D_{21}$ still holds for all $y \in \mathbb{R}$ including $y = 0$.
-/

public section

namespace Papers.arxiv_2603_26460

open Filter
open scoped Topology

/-! ### Variance quantities and rate functions -/

/-- Marginal variance of $X(1)$ under the observational model $S^1$:
$\sigma_{1,X}^2 = w^2 \tau_2^2 + \tau_1^2$. -/
noncomputable def sigma1XSq (w τ₁Sq τ₂Sq : ℝ) : ℝ :=
  w ^ 2 * τ₂Sq + τ₁Sq

/-- Variance parameter $\sigma_{1,Y}^2 = w^2 y^2 + \tau_1^2$ appearing in the interventional
likelihood under $S^1$ with intervention $do(Y(2) = y)$. -/
noncomputable def sigma1YSq (w τ₁Sq y : ℝ) : ℝ :=
  w ^ 2 * y ^ 2 + τ₁Sq

/-- Marginal variance of $X(2)$ under the observational model $S^2$:
$\sigma_{2,Y}^2 = w^2 \tau_1^2 + \tau_2^2$. -/
noncomputable def sigma2YSq (w τ₁Sq τ₂Sq : ℝ) : ℝ :=
  w ^ 2 * τ₁Sq + τ₂Sq

/-- Exponential posterior concentration rate $D_{12}(\eta)$ comparing $S^1$ against $S^2$ when
$S^1$ is the true model under mixed observational/interventional sampling with observational
fraction $\eta$. -/
noncomputable def D12 (w τ₁Sq τ₂Sq y η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) /
    (sigma1XSq w τ₁Sq τ₂Sq ^ η * τ₁Sq ^ (1 - η)))

/-- Exponential posterior concentration rate $D_{13}(\eta)$ comparing $S^1$ against the
independence model $S^3$ when $S^1$ is the true model, equal to the $\eta$-weighted Gaussian
KL divergence between $S^1(\theta^*)$ and $S^3(\theta_\infty^3)$. -/
noncomputable def D13 (w τ₁Sq τ₂Sq y η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) / τ₁Sq)

/-- Exponential posterior concentration rate $D_{21}(\eta)$ comparing $S^2$ against $S^1$ when
$S^2$ is the true model, using the additive logarithmic formula from the Appendix Gaussian KL
calculation (where the second logarithmic term is added rather than written as a multiplicative
power outside the first logarithm). -/
noncomputable def D21 (w τ₁Sq τ₂Sq y η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 - η ^ 2 * w ^ 2 * τ₁Sq /
      (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2)) +
    (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)

/-- Exponential posterior concentration rate $D_{23}(\eta)$ comparing $S^2$ against the
independence model $S^3$ when $S^2$ is the true model. -/
noncomputable def D23 (w τ₁Sq τ₂Sq η : ℝ) : ℝ :=
  (η / 2) * Real.log (1 + w ^ 2 * τ₁Sq / τ₂Sq)

/-- First derivative of $\eta \mapsto D_{12}(\eta)$ on the region where the mixture variance
is positive. -/
noncomputable def D12Deriv (w τ₁Sq τ₂Sq y η : ℝ) : ℝ :=
  (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) /
      (2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y)) -
    (1 / 2 : ℝ) * Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq)

/-- Second derivative of $\eta \mapsto D_{12}(\eta)$ on the region where the mixture variance
is positive. -/
noncomputable def D12Deriv2 (w τ₁Sq τ₂Sq y η : ℝ) : ℝ :=
  -((sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) ^ 2) /
    (2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) ^ 2)

/-- Definitional unfolding of `sigma1XSq`. -/
theorem sigma1XSq_def (w τ₁Sq τ₂Sq : ℝ) :
    sigma1XSq w τ₁Sq τ₂Sq = w ^ 2 * τ₂Sq + τ₁Sq := by rfl

/-- Definitional unfolding of `sigma1YSq`. -/
theorem sigma1YSq_def (w τ₁Sq y : ℝ) :
    sigma1YSq w τ₁Sq y = w ^ 2 * y ^ 2 + τ₁Sq := by rfl

/-- Definitional unfolding of `sigma2YSq`. -/
theorem sigma2YSq_def (w τ₁Sq τ₂Sq : ℝ) :
    sigma2YSq w τ₁Sq τ₂Sq = w ^ 2 * τ₁Sq + τ₂Sq := by rfl

/-- Definitional unfolding of `D12`. -/
theorem D12_def (w τ₁Sq τ₂Sq y η : ℝ) :
    D12 w τ₁Sq τ₂Sq y η = (1 / 2 : ℝ) *
      Real.log ((η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) /
        (sigma1XSq w τ₁Sq τ₂Sq ^ η * τ₁Sq ^ (1 - η))) := by rfl

/-- Definitional unfolding of `D13`. -/
theorem D13_def (w τ₁Sq τ₂Sq y η : ℝ) :
    D13 w τ₁Sq τ₂Sq y η = (1 / 2 : ℝ) *
      Real.log ((η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) / τ₁Sq) := by rfl

/-- Definitional unfolding of `D21`. -/
theorem D21_def (w τ₁Sq τ₂Sq y η : ℝ) :
    D21 w τ₁Sq τ₂Sq y η =
      (1 / 2 : ℝ) * Real.log (1 - η ^ 2 * w ^ 2 * τ₁Sq /
          (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2)) +
        (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq) := by rfl

/-- Definitional unfolding of `D23`. -/
theorem D23_def (w τ₁Sq τ₂Sq η : ℝ) :
    D23 w τ₁Sq τ₂Sq η = (η / 2) * Real.log (1 + w ^ 2 * τ₁Sq / τ₂Sq) := by rfl

/-- Definitional unfolding of `D12Deriv`. -/
theorem D12Deriv_def (w τ₁Sq τ₂Sq y η : ℝ) :
    D12Deriv w τ₁Sq τ₂Sq y η =
      (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) /
          (2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y)) -
        (1 / 2 : ℝ) * Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq) := by rfl

/-- Definitional unfolding of `D12Deriv2`. -/
theorem D12Deriv2_def (w τ₁Sq τ₂Sq y η : ℝ) :
    D12Deriv2 w τ₁Sq τ₂Sq y η =
      -((sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) ^ 2) /
        (2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) ^ 2) := by rfl

/-- Positivity of $\sigma_{1,X}^2 = w^2 \tau_2^2 + \tau_1^2$ when $\tau_1^2 > 0$ and
$\tau_2^2 \ge 0$. -/
theorem sigma1XSq_pos {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    0 < sigma1XSq w τ₁Sq τ₂Sq := by
  rw [sigma1XSq_def]
  have h : 0 ≤ w ^ 2 * τ₂Sq := mul_nonneg (sq_nonneg w) hτ₂
  linarith

/-- Positivity of $\sigma_{1,Y}^2 = w^2 y^2 + \tau_1^2$ when $\tau_1^2 > 0$. -/
theorem sigma1YSq_pos {w τ₁Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) :
    0 < sigma1YSq w τ₁Sq y := by
  rw [sigma1YSq_def]
  have h : 0 ≤ w ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg w) (sq_nonneg y)
  linarith

/-- Positivity of $\sigma_{2,Y}^2 = w^2 \tau_1^2 + \tau_2^2$ when $\tau_1^2 \ge 0$ and
$\tau_2^2 > 0$. -/
theorem sigma2YSq_pos {w τ₁Sq τ₂Sq : ℝ} (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    0 < sigma2YSq w τ₁Sq τ₂Sq := by
  rw [sigma2YSq_def]
  have h : 0 ≤ w ^ 2 * τ₁Sq := mul_nonneg (sq_nonneg w) hτ₁
  linarith

private lemma mix1_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y := by
  have h1 := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
  have h2 := sigma1YSq_pos (w := w) (y := y) hτ₁
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · simpa using h2
  · have hA : 0 < η * sigma1XSq w τ₁Sq τ₂Sq := mul_pos hη_pos h1
    have hB : 0 ≤ (1 - η) * sigma1YSq w τ₁Sq y := mul_nonneg (sub_nonneg.mpr hη₁) h2.le
    linarith

/-- Additive decomposition of $D_{12}(\eta)$ whenever the mixture variance is positive. -/
theorem D12_eq_additive {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (hmix : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) :
    D12 w τ₁Sq τ₂Sq y η =
      (1 / 2 : ℝ) * Real.log (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) -
        (η / 2) * Real.log (sigma1XSq w τ₁Sq τ₂Sq) -
        ((1 - η) / 2) * Real.log τ₁Sq := by
  have hX : 0 < sigma1XSq w τ₁Sq τ₂Sq := sigma1XSq_pos hτ₁ hτ₂.le
  have hXp : 0 < sigma1XSq w τ₁Sq τ₂Sq ^ η := Real.rpow_pos_of_pos hX η
  have hTp : 0 < τ₁Sq ^ (1 - η) := Real.rpow_pos_of_pos hτ₁ (1 - η)
  rw [D12_def, Real.log_div hmix.ne' (mul_pos hXp hTp).ne',
    Real.log_mul hXp.ne' hTp.ne', Real.log_rpow hX, Real.log_rpow hτ₁]
  ring

/-- Difference between $D_{12}(\eta)$ and $D_{13}(\eta)$:
$D_{12}(\eta) - D_{13}(\eta) = -\frac{\eta}{2} \log\bigl(\sigma_{1,X}^2 / \tau_1^2\bigr)$. -/
theorem D12_sub_D13 {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    D12 w τ₁Sq τ₂Sq y η - D13 w τ₁Sq τ₂Sq y η =
      -(η / 2) * Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq) := by
  have hmix := mix1_pos (w := w) (y := y) hτ₁ hτ₂ hη₀ hη₁
  have hX := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
  rw [D12_eq_additive hτ₁ hτ₂ hmix, D13_def, Real.log_div hmix.ne' hτ₁.ne',
    Real.log_div hX.ne' hτ₁.ne']
  ring

/-- Equivalent logarithmic ratio form for $D_{23}(\eta)$ when $\tau_2^2 \neq 0$. -/
theorem D23_eq_half_mul_log {w τ₁Sq τ₂Sq η : ℝ} (hτ₂ : τ₂Sq ≠ 0) :
    D23 w τ₁Sq τ₂Sq η = (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq) := by
  rw [D23_def, sigma2YSq_def]
  congr 2
  field_simp [hτ₂]
  ring

/-- Difference between $D_{21}(\eta)$ and $D_{23}(\eta)$ when $\tau_2^2 \neq 0$. -/
theorem D21_sub_D23 {w τ₁Sq τ₂Sq y η : ℝ} (hτ₂ : τ₂Sq ≠ 0) :
    D21 w τ₁Sq τ₂Sq y η - D23 w τ₁Sq τ₂Sq η =
      (1 / 2 : ℝ) * Real.log (1 - η ^ 2 * w ^ 2 * τ₁Sq /
        (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2)) := by
  rw [D21_def, D23_eq_half_mul_log hτ₂]
  ring

/-- Boundary evaluation of $D_{12}$ at $\eta = 0$. -/
theorem D12_zero {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) :
    D12 w τ₁Sq τ₂Sq y 0 = (1 / 2 : ℝ) * Real.log (1 + w ^ 2 * y ^ 2 / τ₁Sq) := by
  rw [D12_def, zero_mul, zero_add, sub_zero, one_mul, Real.rpow_zero, Real.rpow_one, one_mul,
    sigma1YSq_def]
  congr 2
  field_simp [hτ₁.ne']
  ring

/-- Boundary evaluation of $D_{12}$ at $\eta = 1$. -/
theorem D12_one {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 ≤ τ₂Sq) :
    D12 w τ₁Sq τ₂Sq y 1 = 0 := by
  have hX := sigma1XSq_pos (w := w) hτ₁ hτ₂
  rw [D12_def, one_mul, sub_self, zero_mul, add_zero, Real.rpow_one, Real.rpow_zero, mul_one,
    div_self hX.ne', Real.log_one, mul_zero]

/-- Boundary evaluation of $D_{13}$ at $\eta = 0$. -/
theorem D13_zero {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) :
    D13 w τ₁Sq τ₂Sq y 0 = (1 / 2 : ℝ) * Real.log (1 + w ^ 2 * y ^ 2 / τ₁Sq) := by
  rw [D13_def, zero_mul, zero_add, sub_zero, one_mul, sigma1YSq_def]
  congr 2
  field_simp [hτ₁.ne']
  ring

/-- Boundary evaluation of $D_{13}$ at $\eta = 1$. -/
theorem D13_one {w τ₁Sq τ₂Sq y : ℝ} :
    D13 w τ₁Sq τ₂Sq y 1 = (1 / 2 : ℝ) * Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq) := by
  rw [D13_def, one_mul, sub_self, zero_mul, add_zero]

/-- Boundary evaluation of $D_{21}$ at $\eta = 0$. -/
@[simp]
theorem D21_zero (w τ₁Sq τ₂Sq y : ℝ) : D21 w τ₁Sq τ₂Sq y 0 = 0 := by
  simp [D21_def]

/-- Boundary evaluation of $D_{21}$ at $\eta = 1$. -/
theorem D21_one {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 ≤ τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    D21 w τ₁Sq τ₂Sq y 1 = 0 := by
  have h2Y := sigma2YSq_pos (w := w) hτ₁ hτ₂
  rw [D21_def]
  have hlog :
      1 - 1 ^ 2 * w ^ 2 * τ₁Sq / (1 * sigma2YSq w τ₁Sq τ₂Sq + (1 - 1) * y ^ 2) =
        (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)⁻¹ := by
    rw [sigma2YSq_def]
    field_simp [h2Y.ne', hτ₂.ne']
    ring
  rw [hlog, Real.log_inv]
  ring

/-- Boundary evaluation of $D_{23}$ at $\eta = 0$. -/
@[simp]
theorem D23_zero (w τ₁Sq τ₂Sq : ℝ) : D23 w τ₁Sq τ₂Sq 0 = 0 := by
  simp [D23_def]

/-- Boundary evaluation of $D_{23}$ at $\eta = 1$. -/
theorem D23_one (w τ₁Sq τ₂Sq : ℝ) :
    D23 w τ₁Sq τ₂Sq 1 = (1 / 2 : ℝ) * Real.log (1 + w ^ 2 * τ₁Sq / τ₂Sq) := by
  rw [D23_def]

/-! ### Comparison and positivity of the rate functions -/

/-- When $S^1$ is the true model and $w \neq 0$, the rate against $S^2$ is strictly smaller than
the rate against the independence model $S^3$ for every $\eta \in (0, 1)$. -/
theorem D12_lt_D13 {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    D12 w τ₁Sq τ₂Sq y η < D13 w τ₁Sq τ₂Sq y η := by
  have hsub := D12_sub_D13 (w := w) (y := y) hτ₁ hτ₂ hη₀.le hη₁.le
  have hgt : 1 < sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq := by
    rw [one_lt_div hτ₁, sigma1XSq_def]
    have hpos : 0 < w ^ 2 * τ₂Sq := mul_pos (sq_pos_of_ne_zero hw) hτ₂
    linarith
  have hlog : 0 < Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq) := Real.log_pos hgt
  have hneg : -(η / 2) * Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq) < 0 := by
    nlinarith
  linarith

private lemma inner21_bounds {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) ∧
      η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) < 1 := by
  have hnum : 0 < η ^ 2 * w ^ 2 * τ₁Sq := by positivity
  have hden : 0 < η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2 := by
    have h2Y := sigma2YSq_pos (w := w) hτ₁.le hτ₂
    have hA : 0 < η * sigma2YSq w τ₁Sq τ₂Sq := mul_pos hη₀ h2Y
    have hB : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁.le) (sq_nonneg y)
    linarith
  have hlt : η ^ 2 * w ^ 2 * τ₁Sq < η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2 := by
    rw [sigma2YSq_def]
    have hdiff :
        η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2 - η ^ 2 * w ^ 2 * τ₁Sq =
          η * τ₂Sq + η * (1 - η) * (w ^ 2 * τ₁Sq) + (1 - η) * y ^ 2 := by ring
    have ht1 : 0 < η * τ₂Sq := mul_pos hη₀ hτ₂
    have ht2 : 0 ≤ η * (1 - η) * (w ^ 2 * τ₁Sq) := by
      exact mul_nonneg (mul_nonneg hη₀.le (sub_nonneg.mpr hη₁.le))
        (mul_nonneg (sq_nonneg w) hτ₁.le)
    have ht3 : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁.le) (sq_nonneg y)
    linarith
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩

/-- When $S^2$ is the true model and $w \neq 0$, the rate against $S^1$ is strictly smaller than
the rate against the independence model $S^3$ for every $\eta \in (0, 1)$. -/
theorem D21_lt_D23 {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    D21 w τ₁Sq τ₂Sq y η < D23 w τ₁Sq τ₂Sq η := by
  rw [sub_lt_zero.symm, D21_sub_D23 hτ₂.ne']
  obtain ⟨hpos, hlt1⟩ := inner21_bounds (y := y) hw hτ₁ hτ₂ hη₀ hη₁
  have harg_pos : 0 < 1 - η ^ 2 * w ^ 2 * τ₁Sq /
      (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) := sub_pos.mpr hlt1
  have harg_lt : 1 - η ^ 2 * w ^ 2 * τ₁Sq /
      (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) < 1 := sub_lt_self 1 hpos
  have hlog_neg : Real.log (1 - η ^ 2 * w ^ 2 * τ₁Sq /
      (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2)) < 0 :=
    Real.log_neg harg_pos harg_lt
  linarith

/-- Strict positivity of $D_{12}(\eta)$ for $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$, and
$\eta \in (0, 1)$ (holding for every intervention value $y \in \mathbb{R}$, including $y = 0$). -/
theorem D12_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < D12 w τ₁Sq τ₂Sq y η := by
  have hX := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
  have hX_gt : τ₁Sq < sigma1XSq w τ₁Sq τ₂Sq := by
    rw [sigma1XSq_def]
    have : 0 < w ^ 2 * τ₂Sq := mul_pos (sq_pos_of_ne_zero hw) hτ₂
    linarith
  have hY_ge : τ₁Sq ≤ sigma1YSq w τ₁Sq y := by
    rw [sigma1YSq_def]
    have : 0 ≤ w ^ 2 * y ^ 2 := mul_nonneg (sq_nonneg w) (sq_nonneg y)
    linarith
  have hconc :
      η * Real.log (sigma1XSq w τ₁Sq τ₂Sq) + (1 - η) * Real.log τ₁Sq <
        Real.log (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * τ₁Sq) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2
      (Set.mem_Ioi.mpr hX) (Set.mem_Ioi.mpr hτ₁) hX_gt.ne' hη₀ (sub_pos.mpr hη₁)
      (by ring)
  have hmix_ge :
      η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * τ₁Sq ≤
        η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y := by
    nlinarith [sub_nonneg.mpr hη₁.le]
  have hmix0_pos : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * τ₁Sq := by
    nlinarith [mul_pos hη₀ hX, mul_pos (sub_pos.mpr hη₁) hτ₁]
  have hlog_le :
      Real.log (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * τ₁Sq) ≤
        Real.log (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) :=
    Real.log_le_log hmix0_pos hmix_ge
  have hmix := mix1_pos (w := w) (y := y) hτ₁ hτ₂ hη₀.le hη₁.le
  rw [D12_eq_additive hτ₁ hτ₂ hmix]
  linarith

/-- Strict positivity of $D_{21}(\eta)$ for $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$, and
$\eta \in (0, 1)$. -/
theorem D21_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < D21 w τ₁Sq τ₂Sq y η := by
  have h2Y := sigma2YSq_pos (w := w) hτ₁.le hτ₂
  set r : ℝ := τ₂Sq / sigma2YSq w τ₁Sq τ₂Sq
  have hr_pos : 0 < r := div_pos hτ₂ h2Y
  have hr_lt : r < 1 := by
    rw [div_lt_one h2Y, sigma2YSq_def]
    have : 0 < w ^ 2 * τ₁Sq := mul_pos (sq_pos_of_ne_zero hw) hτ₁
    linarith
  have hfrac_le :
      η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) ≤
        η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
    have hden_ge : η * sigma2YSq w τ₁Sq τ₂Sq ≤ η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2 := by
      have : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁.le) (sq_nonneg y)
      linarith
    have h1 :
        η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) ≤
          η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hη₀ h2Y) hden_ge
    have h2 :
        η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq) =
          η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
      field_simp [hη₀.ne', h2Y.ne']
    exact h1.trans_eq h2
  have hcomb_eq : (1 - η) * 1 + η * r = 1 - η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
    dsimp [r]
    rw [sigma2YSq_def]
    field_simp [h2Y.ne']
    ring
  have harg_ge :
      (1 - η) * 1 + η * r ≤
        1 - η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2) := by
    linarith
  have hcomb_pos : 0 < (1 - η) * 1 + η * r := by
    nlinarith [sub_pos.mpr hη₁, mul_pos hη₀ hr_pos]
  have hconc :
      (1 - η) * Real.log 1 + η * Real.log r < Real.log ((1 - η) * 1 + η * r) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hr_pos) hr_lt.ne'
      (sub_pos.mpr hη₁) hη₀ (by ring)
  have hlog_le :
      Real.log ((1 - η) * 1 + η * r) ≤
        Real.log (1 - η ^ 2 * w ^ 2 * τ₁Sq /
          (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2)) :=
    Real.log_le_log hcomb_pos harg_ge
  have hlog_inv : Real.log r = -Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq) := by
    dsimp [r]
    rw [← inv_div, Real.log_inv]
  rw [D21_def]
  rw [Real.log_one, mul_zero, zero_add, hlog_inv] at hconc
  linarith

/-- Strict positivity of $D_{13}(\eta)$ for $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$, and
$\eta \in (0, 1)$. -/
theorem D13_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < D13 w τ₁Sq τ₂Sq y η :=
  (D12_pos hw hτ₁ hτ₂ hη₀ hη₁).trans (D12_lt_D13 hw hτ₁ hτ₂ hη₀ hη₁)

/-- Strict positivity of $D_{23}(\eta)$ for $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$, and
$\eta \in (0, 1)$. -/
theorem D23_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < D23 w τ₁Sq τ₂Sq η :=
  (D21_pos hw hτ₁ hτ₂ (y := y) hη₀ hη₁).trans (D21_lt_D23 hw hτ₁ hτ₂ hη₀ hη₁)

/-- Verification of $D_{12}(\eta)$ as the $\eta$-weighted Gaussian KL divergence between the
true model $S^1(\theta^*)$ and the asymptotic misspecified model $S^2(\theta_\infty^2)$. -/
theorem D12_eq_kl_sum {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    let m := η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y
    η * ((1 / 2 : ℝ) * (Real.log (m / sigma1XSq w τ₁Sq τ₂Sq) +
        sigma1XSq w τ₁Sq τ₂Sq / m - 1)) +
      (1 - η) * ((1 / 2 : ℝ) * (Real.log (m / τ₁Sq) + sigma1YSq w τ₁Sq y / m - 1)) =
      D12 w τ₁Sq τ₂Sq y η := by
  intro m
  have hm : 0 < m := mix1_pos hτ₁ hτ₂ hη₀ hη₁
  have hX : 0 < sigma1XSq w τ₁Sq τ₂Sq := sigma1XSq_pos hτ₁ hτ₂.le
  rw [D12_eq_additive hτ₁ hτ₂ hm, Real.log_div hm.ne' hX.ne', Real.log_div hm.ne' hτ₁.ne']
  have hm_def : m = η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y := rfl
  field_simp [hm.ne']
  rw [← hm_def]
  ring

/-- Verification of $D_{13}(\eta)$ as the $\eta$-weighted Gaussian KL divergence between the
true model $S^1(\theta^*)$ and the asymptotic independence model $S^3(\theta_\infty^3)$. -/
theorem D13_eq_kl_sum {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    let m := η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y
    η * ((1 / 2 : ℝ) * (Real.log (m / τ₁Sq) + sigma1XSq w τ₁Sq τ₂Sq / m - 1)) +
      (1 - η) * ((1 / 2 : ℝ) * (Real.log (m / τ₁Sq) + sigma1YSq w τ₁Sq y / m - 1)) =
      D13 w τ₁Sq τ₂Sq y η := by
  intro m
  have hm : 0 < m := mix1_pos hτ₁ hτ₂ hη₀ hη₁
  rw [D13_def]
  have hm_def : m = η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y := rfl
  field_simp [hm.ne']
  rw [← hm_def]
  ring

/-- Verification of $D_{21}(\eta)$ as the $\eta$-weighted Gaussian KL divergence between the
true model $S^2(\theta^*)$ and the asymptotic misspecified model $S^1(\theta_\infty^1)$. -/
theorem D21_eq_kl_sum {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 < η) (hη₁ : η < 1) :
    let d := η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2
    let w₁ := η * w * τ₁Sq / d
    let v₁ := τ₁Sq * (1 - η ^ 2 * w ^ 2 * τ₁Sq / d)
    η * ((1 / 2 : ℝ) * (Real.log (v₁ * sigma2YSq w τ₁Sq τ₂Sq / (τ₁Sq * τ₂Sq)) +
        (τ₁Sq - 2 * w₁ * w * τ₁Sq + w₁ ^ 2 * sigma2YSq w τ₁Sq τ₂Sq) / v₁ + 1 - 2)) +
      (1 - η) * ((1 / 2 : ℝ) * (Real.log (v₁ / τ₁Sq) + (τ₁Sq + w₁ ^ 2 * y ^ 2) / v₁ - 1)) =
      D21 w τ₁Sq τ₂Sq y η := by
  intro d w₁ v₁
  have h2Y : 0 < sigma2YSq w τ₁Sq τ₂Sq := sigma2YSq_pos hτ₁.le hτ₂
  have hd : 0 < d := by
    have hA : 0 < η * sigma2YSq w τ₁Sq τ₂Sq := mul_pos hη₀ h2Y
    have hB : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁.le) (sq_nonneg y)
    linarith
  have hv₁ : 0 < v₁ := by
    have hnum_le : η ^ 2 * w ^ 2 * τ₁Sq < d := by
      have hdiff : d - η ^ 2 * w ^ 2 * τ₁Sq =
          η * τ₂Sq + η * (1 - η) * (w ^ 2 * τ₁Sq) + (1 - η) * y ^ 2 := by
        dsimp [d]
        rw [sigma2YSq_def]
        ring
      have ht1 : 0 < η * τ₂Sq := mul_pos hη₀ hτ₂
      have ht2 : 0 ≤ η * (1 - η) * (w ^ 2 * τ₁Sq) := by
        exact mul_nonneg (mul_nonneg hη₀.le (sub_nonneg.mpr hη₁.le))
          (mul_nonneg (sq_nonneg w) hτ₁.le)
      have ht3 : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁.le) (sq_nonneg y)
      linarith
    have hlt1 : η ^ 2 * w ^ 2 * τ₁Sq / d < 1 := (div_lt_one hd).mpr hnum_le
    exact mul_pos hτ₁ (sub_pos.mpr hlt1)
  have hratio_eq : v₁ / τ₁Sq = 1 - η ^ 2 * w ^ 2 * τ₁Sq / d := by
    dsimp [v₁]
    field_simp [hτ₁.ne']
  have hlog1 :
      Real.log (v₁ * sigma2YSq w τ₁Sq τ₂Sq / (τ₁Sq * τ₂Sq)) =
        Real.log (v₁ / τ₁Sq) + Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq) := by
    rw [show v₁ * sigma2YSq w τ₁Sq τ₂Sq / (τ₁Sq * τ₂Sq) =
        (v₁ / τ₁Sq) * (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq) by ring,
      Real.log_mul (div_pos hv₁ hτ₁).ne' (div_pos h2Y hτ₂).ne']
  have htrace :
      η * ((τ₁Sq - 2 * w₁ * w * τ₁Sq + w₁ ^ 2 * sigma2YSq w τ₁Sq τ₂Sq) / v₁ - 1) +
        (1 - η) * ((τ₁Sq + w₁ ^ 2 * y ^ 2) / v₁ - 1) = 0 := by
    have hnum_eq :
        η * (τ₁Sq - 2 * w₁ * w * τ₁Sq + w₁ ^ 2 * sigma2YSq w τ₁Sq τ₂Sq) +
          (1 - η) * (τ₁Sq + w₁ ^ 2 * y ^ 2) = v₁ := by
      dsimp [v₁, w₁, d]
      field_simp [hd.ne']
      ring
    calc
      η * ((τ₁Sq - 2 * w₁ * w * τ₁Sq + w₁ ^ 2 * sigma2YSq w τ₁Sq τ₂Sq) / v₁ - 1) +
          (1 - η) * ((τ₁Sq + w₁ ^ 2 * y ^ 2) / v₁ - 1) =
        (η * (τ₁Sq - 2 * w₁ * w * τ₁Sq + w₁ ^ 2 * sigma2YSq w τ₁Sq τ₂Sq) +
            (1 - η) * (τ₁Sq + w₁ ^ 2 * y ^ 2)) / v₁ - 1 := by ring
      _ = v₁ / v₁ - 1 := by rw [hnum_eq]
      _ = 0 := by rw [div_self hv₁.ne', sub_self]
  rw [D21_def, hlog1, ← hratio_eq]
  change η * ((1 / 2 : ℝ) * ((Real.log (v₁ / τ₁Sq) + Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)) +
        (τ₁Sq - 2 * w₁ * w * τ₁Sq + w₁ ^ 2 * sigma2YSq w τ₁Sq τ₂Sq) / v₁ + 1 - 2)) +
      (1 - η) * ((1 / 2 : ℝ) * (Real.log (v₁ / τ₁Sq) + (τ₁Sq + w₁ ^ 2 * y ^ 2) / v₁ - 1)) =
    (1 / 2 : ℝ) * Real.log (v₁ / τ₁Sq) + (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)
  linarith

/-- Verification of $D_{23}(\eta)$ as the $\eta$-weighted Gaussian KL divergence between the
true model $S^2(\theta^*)$ and the asymptotic independence model $S^3(\theta_\infty^3)$. -/
theorem D23_eq_kl_sum {w τ₁Sq τ₂Sq η : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    η * ((1 / 2 : ℝ) * (Real.log (τ₁Sq * sigma2YSq w τ₁Sq τ₂Sq / (τ₁Sq * τ₂Sq)) +
        τ₁Sq / τ₁Sq + sigma2YSq w τ₁Sq τ₂Sq / sigma2YSq w τ₁Sq τ₂Sq - 2)) +
      (1 - η) * ((1 / 2 : ℝ) * (Real.log (τ₁Sq / τ₁Sq) + τ₁Sq / τ₁Sq - 1)) =
      D23 w τ₁Sq τ₂Sq η := by
  have h2Y : 0 < sigma2YSq w τ₁Sq τ₂Sq := sigma2YSq_pos hτ₁.le hτ₂
  rw [D23_eq_half_mul_log hτ₂.ne', div_self hτ₁.ne', div_self h2Y.ne', Real.log_one]
  have hfrac : τ₁Sq * sigma2YSq w τ₁Sq τ₂Sq / (τ₁Sq * τ₂Sq) = sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq := by
    field_simp [hτ₁.ne', hτ₂.ne']
  rw [hfrac]
  ring

/-! ### Analytic properties of $D_{12}$ (Lemma 4.1) -/

/-- Continuity of $\eta \mapsto D_{12}(\eta)$ on $[0, 1]$ when $\tau_1^2 > 0$ and
$\tau_2^2 > 0$. -/
theorem continuousOn_D12 {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ContinuousOn (D12 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) := by
  have hX := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
  have h_eq : Set.EqOn (D12 w τ₁Sq τ₂Sq y)
      (fun η => (1 / 2 : ℝ) *
        Real.log (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) -
          (η / 2) * Real.log (sigma1XSq w τ₁Sq τ₂Sq) -
          ((1 - η) / 2) * Real.log τ₁Sq)
      (Set.Icc 0 1) :=
    fun η hη => D12_eq_additive hτ₁ hτ₂ (mix1_pos hτ₁ hτ₂ hη.1 hη.2)
  refine ContinuousOn.congr ?_ h_eq
  refine (((ContinuousOn.log ?_ ?_).const_smul (1 / 2 : ℝ)).sub ?_).sub ?_
  · exact ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  · intro η hη
    exact (mix1_pos (w := w) (y := y) hτ₁ hτ₂ hη.1 hη.2).ne'
  · exact ((continuous_id.div_const 2).mul continuous_const).continuousOn
  · exact (((continuous_const.sub continuous_id).div_const 2).mul continuous_const).continuousOn

/-- First derivative of $D_{12}$ at any point $\eta$ where the mixture variance
$\eta \sigma_{1,X}^2 + (1 - \eta)\sigma_{1,Y}^2$ is positive. -/
theorem hasDerivAt_D12_of_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (hmix : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) :
    HasDerivAt (D12 w τ₁Sq τ₂Sq y) (D12Deriv w τ₁Sq τ₂Sq y η) η := by
  have hX := sigma1XSq_pos (w := w) hτ₁ hτ₂.le
  let g : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * Real.log (t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y) -
      (t / 2) * Real.log (sigma1XSq w τ₁Sq τ₂Sq) -
      ((1 - t) / 2) * Real.log τ₁Sq
  have hmix_cont : Continuous fun t : ℝ =>
      t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hev : ∀ᶠ t in 𝓝 η, D12 w τ₁Sq τ₂Sq y t = g t := by
    have hopen : ∀ᶠ t in 𝓝 η,
        0 < t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y :=
      hmix_cont.continuousAt.eventually (lt_mem_nhds hmix)
    exact hopen.mono fun t ht => D12_eq_additive hτ₁ hτ₂ ht
  have hlin : HasDerivAt
      (fun t : ℝ => t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y)
      (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) η := by
    have h1 := (hasDerivAt_id η).mul_const (sigma1XSq w τ₁Sq τ₂Sq)
    have h2 := ((hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_id η)).mul_const
      (sigma1YSq w τ₁Sq y)
    convert h1.add h2 using 1
    · ext t
      simp [id]
    · ring
  have hlog : HasDerivAt
      (fun t : ℝ => Real.log (t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y))
      ((sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) /
        (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y)) η :=
    hlin.log hmix.ne'
  have hg : HasDerivAt g (D12Deriv w τ₁Sq τ₂Sq y η) η := by
    have hA := hlog.const_mul (1 / 2 : ℝ)
    have hB := ((hasDerivAt_id η).div_const 2).mul_const (Real.log (sigma1XSq w τ₁Sq τ₂Sq))
    have hC := (((hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_id η)).div_const 2).mul_const
      (Real.log τ₁Sq)
    convert (hA.sub hB).sub hC using 1
    · ext t
      simp [g]
    · rw [D12Deriv_def, Real.log_div hX.ne' hτ₁.ne']
      field_simp [hmix.ne']
      ring
  exact hg.congr_of_eventuallyEq hev

/-- First derivative of $D_{12}$ at any point $\eta \in [0, 1]$. -/
theorem hasDerivAt_D12 {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    HasDerivAt (D12 w τ₁Sq τ₂Sq y) (D12Deriv w τ₁Sq τ₂Sq y η) η :=
  hasDerivAt_D12_of_pos hτ₁ hτ₂ (mix1_pos hτ₁ hτ₂ hη₀ hη₁)

/-- Second derivative of $D_{12}$ at any point $\eta$ where the mixture variance is positive. -/
theorem hasDerivAt_D12Deriv_of_pos {w τ₁Sq τ₂Sq y η : ℝ}
    (hmix : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) :
    HasDerivAt (D12Deriv w τ₁Sq τ₂Sq y) (D12Deriv2 w τ₁Sq τ₂Sq y η) η := by
  have hlin : HasDerivAt
      (fun t : ℝ => t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y)
      (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) η := by
    have h1 := (hasDerivAt_id η).mul_const (sigma1XSq w τ₁Sq τ₂Sq)
    have h2 := ((hasDerivAt_const η (1 : ℝ)).sub (hasDerivAt_id η)).mul_const
      (sigma1YSq w τ₁Sq y)
    convert h1.add h2 using 1
    · ext t
      simp [id]
    · ring
  have hden : HasDerivAt
      (fun t : ℝ => 2 * (t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y))
      (2 * (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y)) η :=
    hlin.const_mul 2
  have hdiv : HasDerivAt
      (fun t : ℝ => (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) /
        (2 * (t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y)))
      ((0 * (2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y)) -
          (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) *
            (2 * (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y))) /
        (2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y)) ^ 2) η :=
    (hasDerivAt_const η (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y)).div hden
      (mul_ne_zero two_ne_zero hmix.ne')
  have hsub := hdiv.sub_const ((1 / 2 : ℝ) * Real.log (sigma1XSq w τ₁Sq τ₂Sq / τ₁Sq))
  convert hsub using 1
  · ext t
    rw [D12Deriv_def]
  · rw [D12Deriv2_def]
    field_simp [hmix.ne']
    ring

/-- Second derivative of $D_{12}$ at any point $\eta \in [0, 1]$. -/
theorem hasDerivAt_D12Deriv {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    HasDerivAt (D12Deriv w τ₁Sq τ₂Sq y) (D12Deriv2 w τ₁Sq τ₂Sq y η) η :=
  hasDerivAt_D12Deriv_of_pos (mix1_pos hτ₁ hτ₂ hη₀ hη₁)

/-- `deriv` evaluation of `D12` on `[0, 1]`. -/
theorem deriv_D12 {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    deriv (D12 w τ₁Sq τ₂Sq y) η = D12Deriv w τ₁Sq τ₂Sq y η :=
  (hasDerivAt_D12 hτ₁ hτ₂ hη₀ hη₁).deriv

/-- Second iterated derivative `deriv^[2]` of `D12` on `[0, 1]`. -/
theorem iter_deriv_two_D12 {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    deriv^[2] (D12 w τ₁Sq τ₂Sq y) η = D12Deriv2 w τ₁Sq τ₂Sq y η := by
  have hmix : 0 < η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y :=
    mix1_pos hτ₁ hτ₂ hη₀ hη₁
  have hmix_cont : Continuous fun t : ℝ =>
      t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y :=
    (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hev : deriv (D12 w τ₁Sq τ₂Sq y) =ᶠ[𝓝 η] D12Deriv w τ₁Sq τ₂Sq y := by
    have hopen : ∀ᶠ t in 𝓝 η,
        0 < t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y :=
      hmix_cont.continuousAt.eventually (lt_mem_nhds hmix)
    exact hopen.mono fun t ht => (hasDerivAt_D12_of_pos hτ₁ hτ₂ ht).deriv
  change deriv (deriv (D12 w τ₁Sq τ₂Sq y)) η = D12Deriv2 w τ₁Sq τ₂Sq y η
  rw [hev.deriv_eq, (hasDerivAt_D12Deriv hτ₁ hτ₂ hη₀ hη₁).deriv]

/-- Strict concavity of $D_{12}$ on $[0, 1]$ when $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$,
and $\tau_2^2 \neq y^2$. -/
theorem strictConcaveOn_Icc_D12 {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hne : τ₂Sq ≠ y ^ 2) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (D12 w τ₁Sq τ₂Sq y) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) (continuousOn_D12 hτ₁ hτ₂) ?_
  intro η hη
  rw [interior_Icc] at hη
  rw [iter_deriv_two_D12 hτ₁ hτ₂ hη.1.le hη.2.le, D12Deriv2_def]
  have hdiff : sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y ≠ 0 := by
    rw [sigma1XSq_def, sigma1YSq_def]
    have : w ^ 2 * τ₂Sq + τ₁Sq - (w ^ 2 * y ^ 2 + τ₁Sq) = w ^ 2 * (τ₂Sq - y ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 hw) (sub_ne_zero.mpr hne)
  have hnum : 0 < (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) ^ 2 := sq_pos_of_ne_zero hdiff
  have hden : 0 < 2 * (η * sigma1XSq w τ₁Sq τ₂Sq + (1 - η) * sigma1YSq w τ₁Sq y) ^ 2 := by
    have hmix := mix1_pos (w := w) (y := y) hτ₁ hτ₂ hη.1.le hη.2.le
    positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- Strict concavity of $D_{12}$ on $(0, 1)$ when $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$,
and $\tau_2^2 \neq y^2$. -/
theorem strictConcaveOn_D12 {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hne : τ₂Sq ≠ y ^ 2) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (D12 w τ₁Sq τ₂Sq y) :=
  ⟨convex_Ioo 0 1, fun _ hx _ hy hxy _ _ ha hb hab =>
    (strictConcaveOn_Icc_D12 hw hτ₁ hτ₂ hne).2
      (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy ha hb hab⟩

/-- Right-hand boundary limit of $D_{12}(\eta)$ as $\eta \to 0^+$. -/
theorem D12_tendsto_zero {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    Tendsto (D12 w τ₁Sq τ₂Sq y) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * Real.log (1 + w ^ 2 * y ^ 2 / τ₁Sq))) := by
  have hcont : ContinuousWithinAt (D12 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) 0 :=
    continuousOn_D12 hτ₁ hτ₂ 0 (Set.left_mem_Icc.mpr zero_le_one)
  rw [← D12_zero (τ₂Sq := τ₂Sq) hτ₁]
  refine hcont.tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT zero_lt_one))

/-- Left-hand boundary limit of $D_{12}(\eta)$ as $\eta \to 1^-$. -/
theorem D12_tendsto_one {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    Tendsto (D12 w τ₁Sq τ₂Sq y) (𝓝[<] 1) (𝓝 0) := by
  have hcont : ContinuousWithinAt (D12 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) 1 :=
    continuousOn_D12 hτ₁ hτ₂ 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [← D12_one (w := w) (y := y) hτ₁ hτ₂.le]
  refine hcont.tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT zero_lt_one))

private lemma strictConcaveOn_existsUnique_maximizer_of_isMaxOn {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Icc 0 1) f)
    {ηStar : ℝ} (hηStar : ηStar ∈ Set.Ioo 0 1) (hmax : IsMaxOn f (Set.Icc 0 1) ηStar) :
    ∃! η₀ ∈ Set.Ioo 0 1, ∀ η ∈ Set.Icc 0 1, η ≠ η₀ → f η < f η₀ := by
  have hstrict : ∀ η ∈ Set.Icc 0 1, η ≠ ηStar → f η < f ηStar := by
    intro η hη hne
    rcases lt_or_eq_of_le (hmax hη) with hlt | heq
    · exact hlt
    · exfalso
      have hmid_mem : (1 / 2 : ℝ) • η + (1 / 2 : ℝ) • ηStar ∈ Set.Icc (0 : ℝ) 1 :=
        (convex_Icc (0 : ℝ) 1) hη (Set.Ioo_subset_Icc_self hηStar)
          (by norm_num) (by norm_num) (by norm_num)
      have hmid_lt : (1 / 2 : ℝ) * f η + (1 / 2 : ℝ) * f ηStar <
          f ((1 / 2 : ℝ) • η + (1 / 2 : ℝ) • ηStar) := by
        simpa [smul_eq_mul] using hconc.2 hη (Set.Ioo_subset_Icc_self hηStar) hne
          (by norm_num) (by norm_num) (by norm_num)
      have hle : f ((1 / 2 : ℝ) • η + (1 / 2 : ℝ) • ηStar) ≤ f ηStar := hmax hmid_mem
      linarith
  refine ⟨ηStar, ⟨hηStar, hstrict⟩, ?_⟩
  rintro η' ⟨hη', hstrict'⟩
  by_contra hne
  have h1 : f η' < f ηStar := hstrict η' (Set.Ioo_subset_Icc_self hη') hne
  have h2 : f ηStar < f η' := hstrict' ηStar (Set.Ioo_subset_Icc_self hηStar) (Ne.symm hne)
  linarith

/-- When the interior-maximum derivative condition at $\eta = 0$ holds, $D_{12}$ attains a
unique strict maximum on $[0, 1]$ at an interior point $\eta^* \in (0, 1)$. -/
theorem D12_existsUnique_maximizer {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (hcond : w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq) >
      Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq)) :
    ∃! ηStar ∈ Set.Ioo 0 1,
      ∀ η ∈ Set.Icc 0 1, η ≠ ηStar → D12 w τ₁Sq τ₂Sq y η < D12 w τ₁Sq τ₂Sq y ηStar := by
  have hlog_pos : 0 < Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq) := by
    apply Real.log_pos
    have : 0 < w ^ 2 * τ₂Sq / τ₁Sq := div_pos (mul_pos (sq_pos_of_ne_zero hw) hτ₂) hτ₁
    linarith
  have hden_pos : 0 < w ^ 2 * y ^ 2 + τ₁Sq := sigma1YSq_pos hτ₁
  have hnum_pos : 0 < w ^ 2 * (τ₂Sq - y ^ 2) := by
    have hlhs_pos : 0 < w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq) := hlog_pos.trans hcond
    exact (div_pos_iff_of_pos_right hden_pos).mp hlhs_pos
  have hne : τ₂Sq ≠ y ^ 2 := by
    intro heq
    rw [heq, sub_self, mul_zero] at hnum_pos
    exact lt_irrefl 0 hnum_pos
  have hderiv0_pos : 0 < D12Deriv w τ₁Sq τ₂Sq y 0 := by
    rw [D12Deriv_def, zero_mul, zero_add, sub_zero, one_mul, sigma1XSq_def, sigma1YSq_def]
    have hratio : (w ^ 2 * τ₂Sq + τ₁Sq) / τ₁Sq = 1 + w ^ 2 * τ₂Sq / τ₁Sq := by
      field_simp [hτ₁.ne']
      ring
    rw [hratio]
    have hsimp :
        (w ^ 2 * τ₂Sq + τ₁Sq - (w ^ 2 * y ^ 2 + τ₁Sq)) / (2 * (w ^ 2 * y ^ 2 + τ₁Sq)) =
          (1 / 2 : ℝ) * (w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq)) := by
      field_simp [hden_pos.ne']
      ring
    rw [hsimp]
    linarith
  have hder0 := hasDerivAt_D12 (w := w) (y := y) hτ₁ hτ₂ le_rfl zero_le_one
  have hev_gt : ∀ᶠ t in 𝓝[>] 0,
      0 < (D12 w τ₁Sq τ₂Sq y t - D12 w τ₁Sq τ₂Sq y 0) / (t - 0) := by
    have ht := hder0.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi 0) => ne_of_gt hx)
    have hlim : Tendsto (fun t => (D12 w τ₁Sq τ₂Sq y t - D12 w τ₁Sq τ₂Sq y 0) / (t - 0))
        (𝓝[>] 0) (𝓝 (D12Deriv w τ₁Sq τ₂Sq y 0)) := by
      refine ht.congr' (Eventually.of_forall fun t => ?_)
      simp [sub_zero, smul_eq_mul, inv_mul_eq_div]
    exact hlim (lt_mem_nhds hderiv0_pos)
  have hmem : ∀ᶠ t in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht_Ioo, hslope_pos⟩ := (hmem.and hev_gt).exists
  have ht_gt0 : D12 w τ₁Sq τ₂Sq y 0 < D12 w τ₁Sq τ₂Sq y t := by
    rw [sub_zero] at hslope_pos
    have : 0 < D12 w τ₁Sq τ₂Sq y t - D12 w τ₁Sq τ₂Sq y 0 :=
      (div_pos_iff_of_pos_right ht_Ioo.1).mp hslope_pos
    linarith
  have h0_nonneg : 0 ≤ D12 w τ₁Sq τ₂Sq y 0 := by
    rw [D12_zero (τ₂Sq := τ₂Sq) hτ₁]
    have h1 : 1 ≤ 1 + w ^ 2 * y ^ 2 / τ₁Sq := by
      have : 0 ≤ w ^ 2 * y ^ 2 / τ₁Sq := div_nonneg (mul_nonneg (sq_nonneg w) (sq_nonneg y)) hτ₁.le
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  obtain ⟨ηStar, hηStar_Icc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) (continuousOn_D12 hτ₁ hτ₂)
  have hηStar_gt0 : D12 w τ₁Sq τ₂Sq y 0 < D12 w τ₁Sq τ₂Sq y ηStar :=
    lt_of_lt_of_le ht_gt0 (hmax (Set.Ioo_subset_Icc_self ht_Ioo))
  have hηStar_ne0 : ηStar ≠ 0 := by
    intro h
    rw [h] at hηStar_gt0
    exact lt_irrefl _ hηStar_gt0
  have hηStar_ne1 : ηStar ≠ 1 := by
    intro h
    have h1 : D12 w τ₁Sq τ₂Sq y ηStar = 0 := h ▸ D12_one hτ₁ hτ₂.le
    linarith
  have hηStar_Ioo : ηStar ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hηStar_Icc.1 hηStar_ne0.symm, lt_of_le_of_ne hηStar_Icc.2 hηStar_ne1⟩
  exact strictConcaveOn_existsUnique_maximizer_of_isMaxOn
    (strictConcaveOn_Icc_D12 hw hτ₁ hτ₂ hne) hηStar_Ioo hmax

/-- Unique `IsMaxOn` formulation of the interior maximizer of $D_{12}$ on $[0, 1]$. -/
theorem D12_existsUnique_isMaxOn {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (hcond : w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq) >
      Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq)) :
    ∃! ηStar ∈ Set.Ioo 0 1, IsMaxOn (D12 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) ηStar := by
  obtain ⟨ηStar, ⟨hηStar, hstrict⟩, huniq⟩ := D12_existsUnique_maximizer hw hτ₁ hτ₂ hcond
  refine ⟨ηStar, ⟨hηStar, fun η hη => ?_⟩, fun η' ⟨hη', hmax'⟩ => ?_⟩
  · by_cases h : η = ηStar
    · simp [h]
    · exact (hstrict η hη h).le
  · by_contra hne
    have hlt := hstrict η' (Set.Ioo_subset_Icc_self hη') hne
    have hle : D12 w τ₁Sq τ₂Sq y ηStar ≤ D12 w τ₁Sq τ₂Sq y η' :=
      hmax' (Set.Ioo_subset_Icc_self hηStar)
    linarith

/-- When the interior-maximum derivative condition at $\eta = 0$ fails, $D_{12}$ is strictly
decreasing on $[0, 1]$. -/
theorem D12_strictAntiOn {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (hnot : ¬ (w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq) >
      Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq))) :
    StrictAntiOn (D12 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1) (continuousOn_D12 hτ₁ hτ₂)
    (fun η hη => (hasDerivAt_D12 hτ₁ hτ₂ (interior_subset hη).1
      (interior_subset hη).2).hasDerivWithinAt) ?_
  intro η hη
  rw [interior_Icc] at hη
  have hden_pos : 0 < w ^ 2 * y ^ 2 + τ₁Sq := sigma1YSq_pos hτ₁
  have hderiv0_le : D12Deriv w τ₁Sq τ₂Sq y 0 ≤ 0 := by
    rw [D12Deriv_def, zero_mul, zero_add, sub_zero, one_mul, sigma1XSq_def, sigma1YSq_def]
    have hratio : (w ^ 2 * τ₂Sq + τ₁Sq) / τ₁Sq = 1 + w ^ 2 * τ₂Sq / τ₁Sq := by
      field_simp [hτ₁.ne']
      ring
    rw [hratio]
    have hsimp :
        (w ^ 2 * τ₂Sq + τ₁Sq - (w ^ 2 * y ^ 2 + τ₁Sq)) / (2 * (w ^ 2 * y ^ 2 + τ₁Sq)) =
          (1 / 2 : ℝ) * (w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq)) := by
      field_simp [hden_pos.ne']
      ring
    rw [hsimp]
    have hle := not_lt.mp hnot
    linarith
  by_cases hne : τ₂Sq = y ^ 2
  · rw [D12Deriv_def, sigma1XSq_def, sigma1YSq_def, hne, sub_self, zero_div, zero_sub]
    have hgt : 1 < (w ^ 2 * y ^ 2 + τ₁Sq) / τ₁Sq := by
      rw [one_lt_div hτ₁]
      have hpos : 0 < w ^ 2 * y ^ 2 := by
        rw [← hne]
        exact mul_pos (sq_pos_of_ne_zero hw) hτ₂
      linarith
    have hlog := Real.log_pos hgt
    linarith
  · have hstrict_anti_deriv : StrictAntiOn (D12Deriv w τ₁Sq τ₂Sq y) (Set.Icc 0 1) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := D12Deriv2 w τ₁Sq τ₂Sq y)
        (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht =>
          (hasDerivAt_D12Deriv hτ₁ hτ₂ ht.1 ht.2).continuousAt.continuousWithinAt
      · exact fun t ht =>
          (hasDerivAt_D12Deriv hτ₁ hτ₂ (interior_subset ht).1
            (interior_subset ht).2).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [D12Deriv2_def]
        have hdiff : sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y ≠ 0 := by
          rw [sigma1XSq_def, sigma1YSq_def]
          have : w ^ 2 * τ₂Sq + τ₁Sq - (w ^ 2 * y ^ 2 + τ₁Sq) = w ^ 2 * (τ₂Sq - y ^ 2) := by
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero 2 hw) (sub_ne_zero.mpr hne)
        have hnum : 0 < (sigma1XSq w τ₁Sq τ₂Sq - sigma1YSq w τ₁Sq y) ^ 2 :=
          sq_pos_of_ne_zero hdiff
        have hden : 0 < 2 * (t * sigma1XSq w τ₁Sq τ₂Sq + (1 - t) * sigma1YSq w τ₁Sq y) ^ 2 := by
          have hmix := mix1_pos (w := w) (y := y) hτ₁ hτ₂ ht.1.le ht.2.le
          positivity
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden
    have hlt := hstrict_anti_deriv (Set.left_mem_Icc.mpr zero_le_one)
      (Set.Ioo_subset_Icc_self hη) hη.1
    exact hlt.trans_le hderiv0_le

/-- Restriction of `D12_strictAntiOn` to the open interval $(0, 1)$. -/
theorem D12_strictAntiOn_Ioo {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq)
    (hnot : ¬ (w ^ 2 * (τ₂Sq - y ^ 2) / (w ^ 2 * y ^ 2 + τ₁Sq) >
      Real.log (1 + w ^ 2 * τ₂Sq / τ₁Sq))) :
    StrictAntiOn (D12 w τ₁Sq τ₂Sq y) (Set.Ioo 0 1) :=
  (D12_strictAntiOn hw hτ₁ hτ₂ hnot).mono Set.Ioo_subset_Icc_self

/-! ### Analytic properties of $D_{21}$ (Lemma 4.2) -/

private noncomputable def inner21 (w τ₁Sq τ₂Sq y η : ℝ) : ℝ :=
  η ^ 2 * w ^ 2 * τ₁Sq / (η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2)

private lemma den21_pos_of_ne {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hy : y ≠ 0) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    0 < η * sigma2YSq w τ₁Sq τ₂Sq + (1 - η) * y ^ 2 := by
  have h2Y := sigma2YSq_pos (w := w) hτ₁.le hτ₂
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · simpa using hy2
  · have hA : 0 < η * sigma2YSq w τ₁Sq τ₂Sq := mul_pos hη_pos h2Y
    have hB : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁) hy2.le
    linarith

private lemma inner21_lt_one_of_ne {w τ₁Sq τ₂Sq y η : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hy : y ≠ 0) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    inner21 w τ₁Sq τ₂Sq y η < 1 := by
  have hden := den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hη₀ hη₁
  rw [inner21, div_lt_one hden, sigma2YSq_def]
  have hdiff :
      η * (w ^ 2 * τ₁Sq + τ₂Sq) + (1 - η) * y ^ 2 - η ^ 2 * w ^ 2 * τ₁Sq =
        η * τ₂Sq + η * (1 - η) * (w ^ 2 * τ₁Sq) + (1 - η) * y ^ 2 := by ring
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · simp [hy2]
  · have ht1 : 0 < η * τ₂Sq := mul_pos hη_pos hτ₂
    have ht2 : 0 ≤ η * (1 - η) * (w ^ 2 * τ₁Sq) := by
      exact mul_nonneg (mul_nonneg hη_pos.le (sub_nonneg.mpr hη₁))
        (mul_nonneg (sq_nonneg w) hτ₁.le)
    have ht3 : 0 ≤ (1 - η) * y ^ 2 := mul_nonneg (sub_nonneg.mpr hη₁) hy2.le
    linarith

private lemma D21_eq_zero_y {w τ₁Sq τ₂Sq η : ℝ} (hη₀ : 0 ≤ η) :
    D21 w τ₁Sq τ₂Sq 0 η =
      (1 / 2 : ℝ) * Real.log (1 - η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) +
        (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq) := by
  rw [D21_def]
  rcases eq_or_lt_of_le hη₀ with rfl | hη_pos
  · simp
  · congr 3
    have h1 : (1 - η) * (0 : ℝ) ^ 2 = 0 := by ring
    rw [h1, add_zero]
    by_cases hsig : sigma2YSq w τ₁Sq τ₂Sq = 0
    · simp [hsig]
    · field_simp [hη_pos.ne', hsig]

/-- Continuity of $\eta \mapsto D_{21}(\eta)$ on $[0, 1]$ when $\tau_1^2 > 0$ and
$\tau_2^2 > 0$ (including when $y = 0$). -/
theorem continuousOn_D21 {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ContinuousOn (D21 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) := by
  have h2Y := sigma2YSq_pos (w := w) hτ₁.le hτ₂
  by_cases hy : y = 0
  · subst hy
    have heq : Set.EqOn (D21 w τ₁Sq τ₂Sq 0)
        (fun η => (1 / 2 : ℝ) * Real.log (1 - η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) +
          (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq))
        (Set.Icc 0 1) :=
      fun η hη => D21_eq_zero_y hη.1
    refine ContinuousOn.congr ?_ heq
    refine ((ContinuousOn.log ?_ ?_).const_smul (1 / 2 : ℝ)).add ?_
    · exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
    · intro η hη
      have hle : η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) ≤
          1 * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) :=
        mul_le_mul_of_nonneg_right hη.2 (div_nonneg (mul_nonneg (sq_nonneg w) hτ₁.le) h2Y.le)
      have hlt : w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq < 1 := by
        rw [div_lt_one h2Y, sigma2YSq_def]
        linarith
      linarith
    · exact ((continuous_id.div_const 2).mul continuous_const).continuousOn
  · refine ((ContinuousOn.log ?_ ?_).const_smul (1 / 2 : ℝ)).add ?_
    · refine continuousOn_const.sub ?_
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · exact ((continuous_id.mul continuous_const).add
          ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
      · intro η hη
        exact (den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hη.1 hη.2).ne'
    · intro η hη
      have hlt := inner21_lt_one_of_ne (w := w) hτ₁ hτ₂ hy hη.1 hη.2
      change 1 - inner21 w τ₁Sq τ₂Sq y η ≠ 0
      linarith
    · exact ((continuous_id.div_const 2).mul continuous_const).continuousOn

private lemma strictMonoOn_inner21 {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hy : y ≠ 0) :
    StrictMonoOn (inner21 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) := by
  intro x hx z hz hxz
  have hdx := den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hx.1 hx.2
  have hdz := den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hz.1 hz.2
  have h2Y := sigma2YSq_pos (w := w) hτ₁.le hτ₂
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hc : 0 < w ^ 2 * τ₁Sq := mul_pos (sq_pos_of_ne_zero hw) hτ₁
  rw [inner21, inner21, div_lt_div_iff₀ hdx hdz]
  have hid :
      z ^ 2 * w ^ 2 * τ₁Sq * (x * sigma2YSq w τ₁Sq τ₂Sq + (1 - x) * y ^ 2) -
        x ^ 2 * w ^ 2 * τ₁Sq * (z * sigma2YSq w τ₁Sq τ₂Sq + (1 - z) * y ^ 2) =
          w ^ 2 * τ₁Sq * (z - x) *
            (x * z * sigma2YSq w τ₁Sq τ₂Sq + (x * (1 - z) + z) * y ^ 2) := by
    ring
  have hpos1 : 0 < x * z * sigma2YSq w τ₁Sq τ₂Sq + (x * (1 - z) + z) * y ^ 2 := by
    have hA : 0 ≤ x * z * sigma2YSq w τ₁Sq τ₂Sq := mul_nonneg (mul_nonneg hx.1 hz.1) h2Y.le
    have hB : 0 < x * (1 - z) + z := by
      have hz_pos : 0 < z := lt_of_le_of_lt hx.1 hxz
      have hx1z : 0 ≤ x * (1 - z) := mul_nonneg hx.1 (sub_nonneg.mpr hz.2)
      linarith
    linarith [mul_pos hB hy2]
  have hprod_pos : 0 < w ^ 2 * τ₁Sq * (z - x) *
      (x * z * sigma2YSq w τ₁Sq τ₂Sq + (x * (1 - z) + z) * y ^ 2) :=
    mul_pos (mul_pos hc (sub_pos.mpr hxz)) hpos1
  linarith

private lemma convexOn_inner21 {w τ₁Sq τ₂Sq y : ℝ}
    (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) (hy : y ≠ 0) :
    ConvexOn ℝ (Set.Icc 0 1) (inner21 w τ₁Sq τ₂Sq y) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx z hz a b ha hb hab
  have hdx := den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hx.1 hx.2
  have hdz := den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hz.1 hz.2
  have hm_mem : a • x + b • z ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hz ha hb hab
  have hdm := den21_pos_of_ne (w := w) hτ₁ hτ₂ hy hm_mem.1 hm_mem.2
  set Dx := x * sigma2YSq w τ₁Sq τ₂Sq + (1 - x) * y ^ 2
  set Dz := z * sigma2YSq w τ₁Sq τ₂Sq + (1 - z) * y ^ 2
  have hDm_eq : (a * x + b * z) * sigma2YSq w τ₁Sq τ₂Sq + (1 - (a * x + b * z)) * y ^ 2 =
      a * Dx + b * Dz := by
    dsimp [Dx, Dz]
    have h1 : 1 - (a * x + b * z) = a * (1 - x) + b * (1 - z) := by linarith
    rw [h1]
    ring
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    inner21, inner21, inner21, hDm_eq]
  have hDm_pos : 0 < a * Dx + b * Dz := hDm_eq ▸ hdm
  have hb_eq : b = 1 - a := by linarith
  have hsub_eq :
      a * (x ^ 2 * w ^ 2 * τ₁Sq / Dx) + b * (z ^ 2 * w ^ 2 * τ₁Sq / Dz) -
        (a * x + b * z) ^ 2 * w ^ 2 * τ₁Sq / (a * Dx + b * Dz) =
        w ^ 2 * τ₁Sq * (a * b * (x * Dz - z * Dx) ^ 2) / (Dx * Dz * (a * Dx + b * Dz)) := by
    field_simp [hdx.ne', hdz.ne', hDm_pos.ne']
    rw [hb_eq]
    ring
  rw [← sub_nonneg, hsub_eq]
  refine div_nonneg ?_ (mul_pos (mul_pos hdx hdz) hDm_pos).le
  exact mul_nonneg (mul_nonneg (sq_nonneg w) hτ₁.le) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

/-- Strict concavity of $D_{21}$ on $[0, 1]$ for all $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$,
and all $y \in \mathbb{R}$ (including $y = 0$). -/
theorem strictConcaveOn_Icc_D21 {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (D21 w τ₁Sq τ₂Sq y) := by
  have h2Y := sigma2YSq_pos (w := w) hτ₁.le hτ₂
  by_cases hy : y = 0
  · subst hy
    have heq : Set.EqOn (D21 w τ₁Sq τ₂Sq 0)
        (fun η => (1 / 2 : ℝ) * Real.log (1 - η * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) +
          (η / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq))
        (Set.Icc 0 1) :=
      fun η hη => D21_eq_zero_y hη.1
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx z hz hxz a b ha hb hab
    have hc_pos : 0 < w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq :=
      div_pos (mul_pos (sq_pos_of_ne_zero hw) hτ₁) h2Y
    have hc_lt1 : w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq < 1 := by
      rw [div_lt_one h2Y, sigma2YSq_def]
      linarith
    have hux : 0 < 1 - x * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
      nlinarith [hx.2]
    have huz : 0 < 1 - z * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
      nlinarith [hz.2]
    have hne : 1 - x * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) ≠
        1 - z * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
      intro h
      have hmul : x * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) =
          z * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by linarith
      exact hxz (mul_right_cancel₀ hc_pos.ne' hmul)
    have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hux) (Set.mem_Ioi.mpr huz)
      hne ha hb hab
    have hcomb : a * (1 - x * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) +
        b * (1 - z * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) =
        1 - (a * x + b * z) * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by
      calc
        a * (1 - x * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) +
            b * (1 - z * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq)) =
          (a + b) - (a * x + b * z) * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by ring
        _ = 1 - (a * x + b * z) * (w ^ 2 * τ₁Sq / sigma2YSq w τ₁Sq τ₂Sq) := by rw [hab]
    have hm_mem : a • x + b • z ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) hx hz ha.le hb.le hab
    rw [heq hx, heq hz, heq hm_mem]
    simp only [smul_eq_mul] at hconc ⊢
    rw [hcomb] at hconc
    linarith
  · refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx z hz hxz a b ha hb hab
    have hm_mem : a • x + b • z ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) hx hz ha.le hb.le hab
    have hgx_pos : 0 < 1 - inner21 w τ₁Sq τ₂Sq y x :=
      sub_pos.mpr (inner21_lt_one_of_ne hτ₁ hτ₂ hy hx.1 hx.2)
    have hgz_pos : 0 < 1 - inner21 w τ₁Sq τ₂Sq y z :=
      sub_pos.mpr (inner21_lt_one_of_ne hτ₁ hτ₂ hy hz.1 hz.2)
    have hg_conv : inner21 w τ₁Sq τ₂Sq y (a • x + b • z) ≤
        a • inner21 w τ₁Sq τ₂Sq y x + b • inner21 w τ₁Sq τ₂Sq y z :=
      (convexOn_inner21 hτ₁ hτ₂ hy).2 hx hz ha.le hb.le hab
    have hg_ne : inner21 w τ₁Sq τ₂Sq y x ≠ inner21 w τ₁Sq τ₂Sq y z :=
      (strictMonoOn_inner21 hw hτ₁ hτ₂ hy).injOn.ne hx hz hxz
    have hux_ne : 1 - inner21 w τ₁Sq τ₂Sq y x ≠ 1 - inner21 w τ₁Sq τ₂Sq y z :=
      fun h => hg_ne (by linarith)
    have hcomb_pos : 0 < a * (1 - inner21 w τ₁Sq τ₂Sq y x) +
        b * (1 - inner21 w τ₁Sq τ₂Sq y z) := by
      nlinarith
    have hcomb_le : a * (1 - inner21 w τ₁Sq τ₂Sq y x) + b * (1 - inner21 w τ₁Sq τ₂Sq y z) ≤
        1 - inner21 w τ₁Sq τ₂Sq y (a • x + b • z) := by
      simp only [smul_eq_mul] at hg_conv ⊢
      calc
        a * (1 - inner21 w τ₁Sq τ₂Sq y x) + b * (1 - inner21 w τ₁Sq τ₂Sq y z) =
          (a + b) - (a * inner21 w τ₁Sq τ₂Sq y x + b * inner21 w τ₁Sq τ₂Sq y z) := by ring
        _ = 1 - (a * inner21 w τ₁Sq τ₂Sq y x + b * inner21 w τ₁Sq τ₂Sq y z) := by rw [hab]
        _ ≤ 1 - inner21 w τ₁Sq τ₂Sq y (a * x + b * z) := by linarith
    have hlog_mono :
        Real.log (a * (1 - inner21 w τ₁Sq τ₂Sq y x) + b * (1 - inner21 w τ₁Sq τ₂Sq y z)) ≤
          Real.log (1 - inner21 w τ₁Sq τ₂Sq y (a • x + b • z)) :=
      Real.log_le_log hcomb_pos hcomb_le
    have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hgx_pos)
      (Set.mem_Ioi.mpr hgz_pos) hux_ne ha hb hab
    simp only [smul_eq_mul] at hconc hlog_mono ⊢
    have h1 : a * Real.log (1 - inner21 w τ₁Sq τ₂Sq y x) +
        b * Real.log (1 - inner21 w τ₁Sq τ₂Sq y z) <
          Real.log (1 - inner21 w τ₁Sq τ₂Sq y (a * x + b * z)) :=
      lt_of_lt_of_le hconc hlog_mono
    rw [D21_def, D21_def, D21_def]
    change a * ((1 / 2 : ℝ) * Real.log (1 - inner21 w τ₁Sq τ₂Sq y x) +
        (x / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)) +
      b * ((1 / 2 : ℝ) * Real.log (1 - inner21 w τ₁Sq τ₂Sq y z) +
        (z / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)) <
      (1 / 2 : ℝ) * Real.log (1 - inner21 w τ₁Sq τ₂Sq y (a * x + b * z)) +
        ((a * x + b * z) / 2) * Real.log (sigma2YSq w τ₁Sq τ₂Sq / τ₂Sq)
    linarith

/-- Strict concavity of $D_{21}$ on $(0, 1)$ for all $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$,
and all $y \in \mathbb{R}$. -/
theorem strictConcaveOn_D21 {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (D21 w τ₁Sq τ₂Sq y) :=
  ⟨convex_Ioo 0 1, fun _ hx _ hy hxy _ _ ha hb hab =>
    (strictConcaveOn_Icc_D21 hw hτ₁ hτ₂).2
      (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy ha hb hab⟩

/-- Right-hand boundary limit of $D_{21}(\eta)$ as $\eta \to 0^+$. -/
theorem D21_tendsto_zero {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    Tendsto (D21 w τ₁Sq τ₂Sq y) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousWithinAt (D21 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) 0 :=
    continuousOn_D21 hτ₁ hτ₂ 0 (Set.left_mem_Icc.mpr zero_le_one)
  have ht : Tendsto (D21 w τ₁Sq τ₂Sq y) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    simpa [D21_zero] using hcont.tendsto
  exact ht.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT zero_lt_one)))

/-- Left-hand boundary limit of $D_{21}(\eta)$ as $\eta \to 1^-$. -/
theorem D21_tendsto_one {w τ₁Sq τ₂Sq y : ℝ} (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    Tendsto (D21 w τ₁Sq τ₂Sq y) (𝓝[<] 1) (𝓝 0) := by
  have hcont : ContinuousWithinAt (D21 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) 1 :=
    continuousOn_D21 hτ₁ hτ₂ 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [← D21_one (w := w) (y := y) hτ₁.le hτ₂]
  refine hcont.tendsto.mono_left ?_
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT zero_lt_one))

/-- Existence and uniqueness of an interior strict maximizer $\eta^* \in (0, 1)$ of $D_{21}$
on $[0, 1]$ for all $w \neq 0$, $\tau_1^2 > 0$, $\tau_2^2 > 0$, and $y \in \mathbb{R}$. -/
theorem D21_existsUnique_maximizer {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∃! ηStar ∈ Set.Ioo 0 1,
      ∀ η ∈ Set.Icc 0 1, η ≠ ηStar → D21 w τ₁Sq τ₂Sq y η < D21 w τ₁Sq τ₂Sq y ηStar := by
  obtain ⟨ηStar, hηStar_Icc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) (continuousOn_D21 hτ₁ hτ₂)
  have hhalf_pos : 0 < D21 w τ₁Sq τ₂Sq y (1 / 2) :=
    D21_pos hw hτ₁ hτ₂ (by norm_num) (by norm_num)
  have hηStar_pos : 0 < D21 w τ₁Sq τ₂Sq y ηStar :=
    lt_of_lt_of_le hhalf_pos (hmax ⟨by norm_num, by norm_num⟩)
  have hηStar_ne0 : ηStar ≠ 0 := by
    intro h
    rw [h, D21_zero] at hηStar_pos
    exact lt_irrefl 0 hηStar_pos
  have hηStar_ne1 : ηStar ≠ 1 := by
    intro h
    rw [h, D21_one hτ₁.le hτ₂] at hηStar_pos
    exact lt_irrefl 0 hηStar_pos
  have hηStar_Ioo : ηStar ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hηStar_Icc.1 hηStar_ne0.symm, lt_of_le_of_ne hηStar_Icc.2 hηStar_ne1⟩
  exact strictConcaveOn_existsUnique_maximizer_of_isMaxOn
    (strictConcaveOn_Icc_D21 hw hτ₁ hτ₂) hηStar_Ioo hmax

/-- Unique `IsMaxOn` formulation of the interior maximizer of $D_{21}$ on $[0, 1]$. -/
theorem D21_existsUnique_isMaxOn {w τ₁Sq τ₂Sq y : ℝ}
    (hw : w ≠ 0) (hτ₁ : 0 < τ₁Sq) (hτ₂ : 0 < τ₂Sq) :
    ∃! ηStar ∈ Set.Ioo 0 1, IsMaxOn (D21 w τ₁Sq τ₂Sq y) (Set.Icc 0 1) ηStar := by
  obtain ⟨ηStar, ⟨hηStar, hstrict⟩, huniq⟩ := D21_existsUnique_maximizer hw hτ₁ hτ₂ (y := y)
  refine ⟨ηStar, ⟨hηStar, fun η hη => ?_⟩, fun η' ⟨hη', hmax'⟩ => ?_⟩
  · by_cases h : η = ηStar
    · simp [h]
    · exact (hstrict η hη h).le
  · by_contra hne
    have hlt := hstrict η' (Set.Ioo_subset_Icc_self hη') hne
    have hle : D21 w τ₁Sq τ₂Sq y ηStar ≤ D21 w τ₁Sq τ₂Sq y η' :=
      hmax' (Set.Ioo_subset_Icc_self hηStar)
    linarith

/-! ### Non-vacuity parameter regime witnesses -/

/-- Witness of a parameter tuple `(w, τ₁Sq, τ₂Sq, y) = (2, 1, 4, 0)` satisfying the interior
maximizer condition for $D_{12}$. -/
theorem D12_interior_regime_example :
    ∃! ηStar ∈ Set.Ioo 0 1,
      ∀ η ∈ Set.Icc 0 1, η ≠ ηStar → D12 2 1 4 0 η < D12 2 1 4 0 ηStar := by
  refine D12_existsUnique_maximizer (w := 2) (τ₁Sq := 1) (τ₂Sq := 4) (y := 0)
    two_ne_zero one_pos (by norm_num) ?_
  have hlog : Real.log (1 + (2 : ℝ) ^ 2 * 4 / 1) < (2 : ℝ) ^ 2 * (4 - 0 ^ 2) /
      ((2 : ℝ) ^ 2 * 0 ^ 2 + 1) := by
    have h17 : (17 : ℝ) < Real.exp 16 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      have hpow : (2 : ℝ) ^ 16 < (Real.exp 1) ^ 16 := by gcongr
      have hexp : (Real.exp 1) ^ 16 = Real.exp 16 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hnum : (17 : ℝ) < 2 ^ 16 := by norm_num
      linarith
    have hlt : Real.log 17 < 16 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h17
    norm_num
    exact hlt
  exact hlog

/-- Witness of a parameter tuple `(w, τ₁Sq, τ₂Sq, y) = (1, 1, 1, 2)` where $D_{12}$ is strictly
decreasing on $[0, 1]$. -/
theorem D12_decreasing_regime_example :
    StrictAntiOn (D12 1 1 1 2) (Set.Icc 0 1) := by
  refine D12_strictAntiOn (w := 1) (τ₁Sq := 1) (τ₂Sq := 1) (y := 2)
    one_ne_zero one_pos one_pos ?_
  have h1 : (1 : ℝ) ^ 2 * (1 - 2 ^ 2) / ((1 : ℝ) ^ 2 * 2 ^ 2 + 1) < 0 := by norm_num
  have h2 : 0 < Real.log (1 + (1 : ℝ) ^ 2 * 1 / 1) := Real.log_pos (by norm_num)
  linarith

end Papers.arxiv_2603_26460
