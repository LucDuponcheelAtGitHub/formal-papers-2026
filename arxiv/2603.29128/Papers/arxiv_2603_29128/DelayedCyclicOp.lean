module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.Defs

/-!
# Hyperparameters, Delayed Cyclic Operator, and ADUCA Iterates

Formalization of the admissible hyperparameter regime, extrapolation and attenuation weights,
local Mahalanobis Lipschitz ratios, one-cycle delayed cyclic operator, and iterate recurrences of
the Adaptive Delayed-Update Cyclic Algorithm (`ADUCA`) (`arXiv:2603.29128v1`, Section 3.1 and
Section 3.2).

## Main declarations

- `Papers.arxiv_2603_29128.ValidHyperparams`, `Papers.arxiv_2603_29128.aducaEta`,
  `Papers.arxiv_2603_29128.aducaRhoZero`, `Papers.arxiv_2603_29128.aducaTau`,
  `Papers.arxiv_2603_29128.aducaConstC`, `Papers.arxiv_2603_29128.aducaConstChat`,
  `Papers.arxiv_2603_29128.validHyperparams_default`: hyperparameter constraints and derived
  step-size constants $\eta, \rho_0, \tau, C, \widehat{C}$ with witness $(4/5, 1/5, 6/5)$.
- `Papers.arxiv_2603_29128.stepAt`, `Papers.arxiv_2603_29128.aducaOmega`,
  `Papers.arxiv_2603_29128.aducaTheta`, `Papers.arxiv_2603_29128.aducaPhi`,
  `Papers.arxiv_2603_29128.aducaCoeffC`: indexed step sizes $a_i$, attenuation factors
  $\omega_k$, accumulated weights $\theta_k$, ratios $\phi_k$, and Lyapunov coefficients $c_i$.
- `Papers.arxiv_2603_29128.delayedCyclicOp`, `Papers.arxiv_2603_29128.localLipL`,
  `Papers.arxiv_2603_29128.localLipHatL`, `Papers.arxiv_2603_29128.aducaU`,
  `Papers.arxiv_2603_29128.aducaV`, `Papers.arxiv_2603_29128.aducaFtilde`,
  `Papers.arxiv_2603_29128.aducaFbar`: delayed cyclic operator $\widetilde{\mathbf{F}}$, local
  Lipschitz ratios $L_k, \widehat{L}_k$, and `ADUCA` iterates.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `Eq. (2.3)` (`main.tex:749-751`): `aducaTheta`, `inv_aducaTheta_eq_prod`.
- Algorithm 1, `Eq. (3.1)`–`(3.3)` (`main.tex:772-806`):
  `delayedCyclicOp`, `aducaU`, `aducaV`, `aducaFtilde`, `aducaFbar`.
- `Eq. (3.4)` (`main.tex:814-817, 866, 1155-1158, 1215`): `ValidHyperparams`,
  `aducaEta`, `aducaRhoZero`, `aducaTau`, `aducaConstC`, `aducaConstChat`,
  `aducaConstC_le_one_div_sqrt_two`, `validHyperparams_default`.
- `Eq. (3.5)` (`main.tex:820-832`): `localLipL`, `localLipHatL`,
  `weightedNorm_delayedCyclicOp_sq_le_sum_truncateFirstBlocks`.
- `Eq. (3.6)` (`main.tex:836-838, 1007`): `aducaOmega`, `aducaPhi`, `aducaCoeffC`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Hyperparameters and Derived Step-Size Constants -/

/-- Admissible hyperparameter regime (`Eq. (3.4)`, `main.tex:815`):
$\beta \in (\frac{\sqrt{5} - 1}{2}, 1)$, $\gamma \in (0, 1 - \frac{1}{\beta(1 + \beta)})$, and
$\rho \in (1, \frac{1}{\beta})$. -/
def ValidHyperparams (β γ ρ : ℝ) : Prop :=
  (Real.sqrt 5 - 1) / 2 < β ∧ β < 1 ∧ 0 < γ ∧ γ < 1 - 1 / (β * (1 + β)) ∧ 1 < ρ ∧ ρ < 1 / β

theorem validHyperparams_def (β γ ρ : ℝ) :
    ValidHyperparams β γ ρ =
      ((Real.sqrt 5 - 1) / 2 < β ∧ β < 1 ∧
        0 < γ ∧ γ < 1 - 1 / (β * (1 + β)) ∧ 1 < ρ ∧ ρ < 1 / β) := by rfl

@[simp, grind =]
theorem validHyperparams_iff {β γ ρ : ℝ} :
    ValidHyperparams β γ ρ ↔
      (Real.sqrt 5 - 1) / 2 < β ∧ β < 1 ∧
        0 < γ ∧ γ < 1 - 1 / (β * (1 + β)) ∧ 1 < ρ ∧ ρ < 1 / β := by rfl

/-- Auxiliary step-size constant $\eta := \sqrt{\frac{\gamma(1 + \beta)}{1 + \beta^2}}$
(`main.tex:817`). -/
def aducaEta (β γ : ℝ) : ℝ := Real.sqrt (γ * (1 + β) / (1 + β ^ 2))

theorem aducaEta_def (β γ : ℝ) : aducaEta β γ = Real.sqrt (γ * (1 + β) / (1 + β ^ 2)) := by rfl

/-- Simplified geometric step-size growth factor
$\rho_0 := \min\{\rho, \beta(1 + \beta)(1 - \gamma)\}$ (`main.tex:858, 1156`). -/
def aducaRhoZero (β γ ρ : ℝ) : ℝ := min ρ (β * (1 + β) * (1 - γ))

theorem aducaRhoZero_def (β γ ρ : ℝ) :
    aducaRhoZero β γ ρ = min ρ (β * (1 + β) * (1 - γ)) := by rfl

/-- Balancing parameter
$\tau := \frac{3\rho_0^2(1 + \rho\beta)}{2(\rho\beta)^2 + 3\rho_0^2(1 + \rho\beta)}$
(Lemma 3.1, `main.tex:858`). -/
def aducaTau (β γ ρ : ℝ) : ℝ :=
  3 * aducaRhoZero β γ ρ ^ 2 * (1 + ρ * β) /
    (2 * (ρ * β) ^ 2 + 3 * aducaRhoZero β γ ρ ^ 2 * (1 + ρ * β))

theorem aducaTau_def (β γ ρ : ℝ) :
    aducaTau β γ ρ =
      3 * aducaRhoZero β γ ρ ^ 2 * (1 + ρ * β) /
        (2 * (ρ * β) ^ 2 + 3 * aducaRhoZero β γ ρ ^ 2 * (1 + ρ * β)) := by rfl

/-- Global step-size constant $C := \frac{\eta \rho}{2}\sqrt{\frac{\tau \beta}{3(1 + \rho\beta)}}$
(`Eq. (5.2)`, `main.tex:1157`). -/
def aducaConstC (β γ ρ : ℝ) : ℝ :=
  (aducaEta β γ * ρ / 2) * Real.sqrt (aducaTau β γ ρ * β / (3 * (1 + ρ * β)))

theorem aducaConstC_def (β γ ρ : ℝ) :
    aducaConstC β γ ρ =
      (aducaEta β γ * ρ / 2) * Real.sqrt (aducaTau β γ ρ * β / (3 * (1 + ρ * β))) := by rfl

/-- Global cyclic step-size constant $\widehat{C} := \frac{\eta}{2}\sqrt{\frac{(1 - \tau)\rho}{2}}$
(`Eq. (5.2)`, `main.tex:1157`). -/
def aducaConstChat (β γ ρ : ℝ) : ℝ :=
  (aducaEta β γ / 2) * Real.sqrt ((1 - aducaTau β γ ρ) * ρ / 2)

theorem aducaConstChat_def (β γ ρ : ℝ) :
    aducaConstChat β γ ρ = (aducaEta β γ / 2) * Real.sqrt ((1 - aducaTau β γ ρ) * ρ / 2) := by rfl

section HyperparamBounds

variable {β γ ρ : ℝ}

/-- Under `ValidHyperparams β γ ρ`, $\frac{1}{2} < \beta$. -/
theorem ValidHyperparams.one_half_lt_beta (hp : ValidHyperparams β γ ρ) : 1 / 2 < β := by
  have h5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [hp.1]

/-- Under `ValidHyperparams β γ ρ`, $0 < \beta$. -/
theorem ValidHyperparams.beta_pos (hp : ValidHyperparams β γ ρ) : 0 < β :=
  lt_trans (by norm_num) hp.one_half_lt_beta

/-- Under `ValidHyperparams β γ ρ`, $\beta < 1$. -/
theorem ValidHyperparams.beta_lt_one (hp : ValidHyperparams β γ ρ) : β < 1 := hp.2.1

/-- Under `ValidHyperparams β γ ρ`, $0 < 1 - \beta$. -/
theorem ValidHyperparams.one_sub_beta_pos (hp : ValidHyperparams β γ ρ) : 0 < 1 - β :=
  sub_pos.mpr hp.beta_lt_one

/-- Under `ValidHyperparams β γ ρ`, $0 < \gamma$. -/
theorem ValidHyperparams.gamma_pos (hp : ValidHyperparams β γ ρ) : 0 < γ := hp.2.2.1

/-- Under `ValidHyperparams β γ ρ`, $1 < \beta(1 + \beta)$. -/
theorem ValidHyperparams.one_lt_beta_mul_one_add_beta (hp : ValidHyperparams β γ ρ) :
    1 < β * (1 + β) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hfac : β * (1 + β) - 1 = (β - (Real.sqrt 5 - 1) / 2) * (β + (Real.sqrt 5 + 1) / 2) := by
    nlinarith [hs]
  linarith [mul_pos (sub_pos.mpr hp.1) (by linarith [hp.beta_pos] : 0 < β + (Real.sqrt 5 + 1) / 2)]

/-- Under `ValidHyperparams β γ ρ`, $0 < 1 - \gamma$. -/
theorem ValidHyperparams.one_sub_gamma_pos (hp : ValidHyperparams β γ ρ) : 0 < 1 - γ := by
  have hb : 0 < 1 / (β * (1 + β)) :=
    div_pos zero_lt_one (lt_trans zero_lt_one hp.one_lt_beta_mul_one_add_beta)
  linarith [hp.2.2.2.1]

/-- Under `ValidHyperparams β γ ρ`, $1 < \beta(1 + \beta)(1 - \gamma)$. -/
theorem ValidHyperparams.one_lt_beta_factor (hp : ValidHyperparams β γ ρ) :
    1 < β * (1 + β) * (1 - γ) := by
  have hb : 0 < β * (1 + β) := lt_trans zero_lt_one hp.one_lt_beta_mul_one_add_beta
  have hmul := mul_lt_mul_of_pos_left (by linarith [hp.2.2.2.1] : 1 / (β * (1 + β)) < 1 - γ) hb
  rwa [mul_one_div_cancel hb.ne'] at hmul

/-- Under `ValidHyperparams β γ ρ`, $1 < \rho$. -/
theorem ValidHyperparams.one_lt_rho (hp : ValidHyperparams β γ ρ) : 1 < ρ := hp.2.2.2.2.1

/-- Under `ValidHyperparams β γ ρ`, $0 < \rho$. -/
theorem ValidHyperparams.rho_pos (hp : ValidHyperparams β γ ρ) : 0 < ρ :=
  lt_trans zero_lt_one hp.one_lt_rho

/-- Under `ValidHyperparams β γ ρ`, $\rho < 1 / \beta$. -/
theorem ValidHyperparams.rho_lt_one_div_beta (hp : ValidHyperparams β γ ρ) : ρ < 1 / β :=
  hp.2.2.2.2.2

/-- Under `ValidHyperparams β γ ρ`, $0 < \rho \beta$. -/
theorem ValidHyperparams.rho_mul_beta_pos (hp : ValidHyperparams β γ ρ) : 0 < ρ * β :=
  mul_pos hp.rho_pos hp.beta_pos

/-- Under `ValidHyperparams β γ ρ`, $\rho \beta < 1$. -/
theorem ValidHyperparams.rho_mul_beta_lt_one (hp : ValidHyperparams β γ ρ) : ρ * β < 1 := by
  have h := mul_lt_mul_of_pos_right hp.rho_lt_one_div_beta hp.beta_pos
  rwa [one_div_mul_cancel hp.beta_pos.ne'] at h

/-- Strict growth $1 < \rho_0$ under `ValidHyperparams β γ ρ`. -/
theorem one_lt_aducaRhoZero (hp : ValidHyperparams β γ ρ) : 1 < aducaRhoZero β γ ρ :=
  lt_min hp.one_lt_rho hp.one_lt_beta_factor

/-- Positivity $0 < \rho_0$ under `ValidHyperparams β γ ρ`. -/
theorem aducaRhoZero_pos (hp : ValidHyperparams β γ ρ) : 0 < aducaRhoZero β γ ρ :=
  lt_trans zero_lt_one (one_lt_aducaRhoZero hp)

/-- Upper bound $\rho_0 < 2$ under `ValidHyperparams β γ ρ`. -/
theorem aducaRhoZero_lt_two (hp : ValidHyperparams β γ ρ) : aducaRhoZero β γ ρ < 2 :=
  lt_of_le_of_lt (min_le_left _ _)
    (by nlinarith [hp.one_half_lt_beta, hp.rho_mul_beta_lt_one, hp.rho_pos])

/-- Positivity $0 < \eta$ under `ValidHyperparams β γ ρ`. -/
theorem aducaEta_pos (hp : ValidHyperparams β γ ρ) : 0 < aducaEta β γ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hp.gamma_pos (by linarith [hp.beta_pos])) (by positivity))

/-- Squared identity $\eta^2 = \frac{\gamma(1 + \beta)}{1 + \beta^2}$ under `ValidHyperparams`. -/
theorem aducaEta_sq (hp : ValidHyperparams β γ ρ) :
    aducaEta β γ ^ 2 = γ * (1 + β) / (1 + β ^ 2) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hp.gamma_pos.le (by linarith [hp.beta_pos])) (by positivity))

/-- Strict upper bound $\eta < 1$ under `ValidHyperparams β γ ρ`. -/
theorem aducaEta_lt_one (hp : ValidHyperparams β γ ρ) : aducaEta β γ < 1 := by
  rw [aducaEta_def, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
  have hβ := hp.beta_pos; have hβ1 := hp.beta_lt_one
  have h1 : γ * (1 + β) < (1 - 1 / (β * (1 + β))) * (1 + β) :=
    mul_lt_mul_of_pos_right hp.2.2.2.1 (by linarith)
  have h2 : (1 - 1 / (β * (1 + β))) * (1 + β) = 1 + β - 1 / β := by
    field_simp [hβ.ne', (by linarith : 1 + β ≠ 0)]
  have h3 : (1 + β ^ 2) - (1 + β - 1 / β) = ((1 - β ^ 2) + β ^ 3) / β := by
    field_simp [hβ.ne']; ring
  linarith [div_pos (add_pos (by nlinarith : 0 < 1 - β ^ 2) (by positivity : 0 < β ^ 3)) hβ]

/-- Positivity $0 < \tau$ (Lemma 3.1, `main.tex:858`). -/
theorem aducaTau_pos (hp : ValidHyperparams β γ ρ) : 0 < aducaTau β γ ρ := by
  rw [aducaTau_def]; have := aducaRhoZero_pos hp; have := hp.rho_mul_beta_pos; positivity

/-- Upper bound $\tau < 1$ (Lemma 3.1, `main.tex:858`). -/
theorem aducaTau_lt_one (hp : ValidHyperparams β γ ρ) : aducaTau β γ ρ < 1 := by
  rw [aducaTau_def]
  have hρ0 := aducaRhoZero_pos hp; have hρβ := hp.rho_mul_beta_pos
  rw [div_lt_one (by positivity)]; linarith [sq_pos_of_pos hρβ]

/-- Positivity $0 < C$ under `ValidHyperparams β γ ρ`. -/
theorem aducaConstC_pos (hp : ValidHyperparams β γ ρ) : 0 < aducaConstC β γ ρ := by
  rw [aducaConstC_def]
  have := aducaEta_pos hp; have := hp.rho_pos; have := aducaTau_pos hp
  have := hp.beta_pos; have := hp.rho_mul_beta_pos
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- Explicit numerical bound $C \le 1 / \sqrt{2}$ (`main.tex:1215`). -/
theorem aducaConstC_le_one_div_sqrt_two (hp : ValidHyperparams β γ ρ) :
    aducaConstC β γ ρ ≤ 1 / Real.sqrt 2 := by
  rw [aducaConstC_def]
  have hρ2 : ρ ≤ 2 := by nlinarith [hp.one_half_lt_beta, hp.rho_mul_beta_lt_one, hp.rho_pos]
  have hfac1 : aducaEta β γ * ρ / 2 ≤ 1 := by
    nlinarith [(aducaEta_pos hp).le, (aducaEta_lt_one hp).le, hp.rho_pos.le]
  have hrad : aducaTau β γ ρ * β / (3 * (1 + ρ * β)) ≤ 1 / 2 := by
    have := (aducaTau_pos hp).le; have := (aducaTau_lt_one hp).le
    have := hp.beta_pos.le; have := hp.beta_lt_one.le; have := hp.rho_mul_beta_pos.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsqrt : Real.sqrt (aducaTau β γ ρ * β / (3 * (1 + ρ * β))) ≤ 1 / Real.sqrt 2 := by
    simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using Real.sqrt_le_sqrt hrad
  simpa only [one_mul] using mul_le_mul hfac1 hsqrt (Real.sqrt_nonneg _) zero_le_one

/-- Positivity $0 < \widehat{C}$ under `ValidHyperparams β γ ρ`. -/
theorem aducaConstChat_pos (hp : ValidHyperparams β γ ρ) : 0 < aducaConstChat β γ ρ := by
  rw [aducaConstChat_def]
  have := aducaEta_pos hp; have := hp.rho_pos
  have : 0 < 1 - aducaTau β γ ρ := sub_pos.mpr (aducaTau_lt_one hp)
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))

end HyperparamBounds

/-- Default hyperparameter witness $(\beta, \gamma, \rho) = (4/5, 1/5, 6/5)$ (`main.tex:866`). -/
theorem validHyperparams_default : ValidHyperparams (4 / 5) (1 / 5) (6 / 5) := by
  rw [validHyperparams_iff]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h5 : Real.sqrt 5 < 13 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ### Extrapolation Weights, Accumulated Products, and Lyapunov Coefficients -/

/-- Integer-indexed step-size lookup returning $a_k$ for $k \ge 0$ and $a_{-1} = a_{\mathrm{prev}}$
for negative indices (`main.tex:779, 837`). -/
def stepAt (aPrev : ℝ) (a : ℕ → ℝ) : ℤ → ℝ
  | Int.ofNat k => a k
  | Int.negSucc _ => aPrev

@[simp]
theorem stepAt_natCast (aPrev : ℝ) (a : ℕ → ℝ) (k : ℕ) : stepAt aPrev a (k : ℤ) = a k := by rfl

@[simp]
theorem stepAt_neg_of_lt_zero (aPrev : ℝ) (a : ℕ → ℝ) {i : ℤ} (hi : i < 0) :
    stepAt aPrev a i = aPrev := by
  cases i with
  | ofNat k => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

/-- Positivity of `stepAt aPrev a i` for all $i \in \mathbb{Z}$. -/
theorem stepAt_pos {aPrev : ℝ} {a : ℕ → ℝ} (haPrev : 0 < aPrev) (ha : ∀ k, 0 < a k) (i : ℤ) :
    0 < stepAt aPrev a i := by cases i with | ofNat k => exact ha k | negSucc _ => exact haPrev

/-- Strong-convexity attenuation factor $\omega_k := \frac{1 + \rho\beta\mu a_k}{1 + \mu a_k}$
(`Eq. (3.6)`, `main.tex:837`). -/
def aducaOmega (ρ β μ aVal : ℝ) : ℝ := (1 + ρ * β * μ * aVal) / (1 + μ * aVal)

theorem aducaOmega_def (ρ β μ aVal : ℝ) :
    aducaOmega ρ β μ aVal = (1 + ρ * β * μ * aVal) / (1 + μ * aVal) := by rfl

@[simp]
theorem aducaOmega_zero_mu (ρ β aVal : ℝ) : aducaOmega ρ β 0 aVal = 1 := by simp [aducaOmega_def]

/-- Algebraic decomposition $\omega_k = 1 - \frac{(1 - \rho\beta)\mu a_k}{1 + \mu a_k}$. -/
theorem aducaOmega_eq_one_sub {ρ β μ aVal : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ aVal) :
    aducaOmega ρ β μ aVal = 1 - (1 - ρ * β) * μ * aVal / (1 + μ * aVal) := by
  rw [aducaOmega_def, sub_div' (by positivity : 1 + μ * aVal ≠ 0)]; congr 1; ring

/-- Positivity $0 < \omega_k$ for $\mu \ge 0$ and $a_k > 0$. -/
theorem aducaOmega_pos {β γ ρ μ aVal : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha : 0 < aVal) : 0 < aducaOmega ρ β μ aVal := by
  rw [aducaOmega_def]; have := hp.rho_mul_beta_pos; positivity

/-- Strict lower bound $\rho\beta < \omega_k$ (`main.tex:873`). -/
theorem rho_mul_beta_lt_aducaOmega {β γ ρ μ aVal : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha : 0 < aVal) : ρ * β < aducaOmega ρ β μ aVal := by
  rw [aducaOmega_def, lt_div_iff₀ (by positivity)]; nlinarith [hp.rho_mul_beta_lt_one]

/-- Lower bound $\rho\beta \le \omega_k$. -/
theorem rho_mul_beta_le_aducaOmega {β γ ρ μ aVal : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha : 0 < aVal) : ρ * β ≤ aducaOmega ρ β μ aVal :=
  (rho_mul_beta_lt_aducaOmega hp hμ ha).le

/-- Upper bound $\omega_k \le 1$ (`main.tex:747, 873`). -/
theorem aducaOmega_le_one {β γ ρ μ aVal : ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha : 0 < aVal) : aducaOmega ρ β μ aVal ≤ 1 := by
  rw [aducaOmega_eq_one_sub hμ ha.le]
  have : 0 ≤ 1 - ρ * β := sub_nonneg.mpr hp.rho_mul_beta_lt_one.le
  linarith [show 0 ≤ (1 - ρ * β) * μ * aVal / (1 + μ * aVal) by positivity]

/-- Accumulated weight sequence $\theta_0 = 1$, $\theta_{k+1} = \theta_k / \omega_k$
(`Eq. (2.3)`, `main.tex:749-750`). -/
def aducaTheta (ρ β μ : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => aducaTheta ρ β μ a k / aducaOmega ρ β μ (a k)

@[simp]
theorem aducaTheta_zero (ρ β μ : ℝ) (a : ℕ → ℝ) : aducaTheta ρ β μ a 0 = 1 := by rfl

@[simp]
theorem aducaTheta_succ (ρ β μ : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    aducaTheta ρ β μ a (k + 1) = aducaTheta ρ β μ a k / aducaOmega ρ β μ (a k) := by rfl

/-- Positivity $0 < \theta_k$ for all $k \ge 0$. -/
theorem aducaTheta_pos {β γ ρ μ : ℝ} {a : ℕ → ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha : ∀ k, 0 < a k) (k : ℕ) : 0 < aducaTheta ρ β μ a k := by
  induction k with | zero => simp | succ k ih => exact div_pos ih (aducaOmega_pos hp hμ (ha k))

/-- Lower bound $1 \le \theta_k$ for all $k \ge 0$. -/
theorem one_le_aducaTheta {β γ ρ μ : ℝ} {a : ℕ → ℝ} (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ)
    (ha : ∀ k, 0 < a k) (k : ℕ) : 1 ≤ aducaTheta ρ β μ a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [aducaTheta_succ, le_div_iff₀ (aducaOmega_pos hp hμ (ha k))]
    linarith [aducaOmega_le_one hp hμ (ha k)]

/-- Telescoping relation $\theta_{k+1}\omega_k = \theta_k$ (`main.tex:916`). -/
theorem aducaTheta_succ_mul_omega {β γ ρ μ : ℝ} {a : ℕ → ℝ} (hp : ValidHyperparams β γ ρ)
    (hμ : 0 ≤ μ) (ha : ∀ k, 0 < a k) (k : ℕ) :
    aducaTheta ρ β μ a (k + 1) * aducaOmega ρ β μ (a k) = aducaTheta ρ β μ a k :=
  div_mul_cancel₀ _ (aducaOmega_pos hp hμ (ha k)).ne'

/-- Product formula $\theta_K^{-1} = \prod_{k=0}^{K-1} \omega_k$ (`Eq. (2.3)`,
`main.tex:749`). -/
theorem inv_aducaTheta_eq_prod (ρ β μ : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    (aducaTheta ρ β μ a K)⁻¹ = ∏ k ∈ Finset.range K, aducaOmega ρ β μ (a k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [aducaTheta_succ, inv_div, Finset.prod_range_succ, ← ih, div_eq_mul_inv, mul_comm]

/-- Step-size ratio factor $\phi_k := \sqrt{\frac{a_k(\beta\mu a_{k-1} + 1)}{\beta a_{k-1}}}$
(`Eq. (3.6)`, `main.tex:837`). -/
def aducaPhi (β μ aPrev : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (a k * (β * μ * stepAt aPrev a ((k : ℤ) - 1) + 1) / (β * stepAt aPrev a ((k : ℤ) - 1)))

theorem aducaPhi_def (β μ aPrev : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    aducaPhi β μ aPrev a k =
      Real.sqrt (a k * (β * μ * stepAt aPrev a ((k : ℤ) - 1) + 1) /
        (β * stepAt aPrev a ((k : ℤ) - 1))) := by rfl

/-- Positivity $0 < \phi_k$ for $\beta > 0$, $\mu \ge 0$, $a_{-1} > 0$, and $a_k > 0$. -/
theorem aducaPhi_pos {β μ aPrev : ℝ} {a : ℕ → ℝ} (hβ : 0 < β) (hμ : 0 ≤ μ) (haPrev : 0 < aPrev)
    (ha : ∀ k, 0 < a k) (k : ℕ) : 0 < aducaPhi β μ aPrev a k := by
  rw [aducaPhi_def]; have := stepAt_pos haPrev ha ((k : ℤ) - 1); have := ha k
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squared identity $\phi_k^2 = \frac{a_k(\beta\mu a_{k-1} + 1)}{\beta a_{k-1}}$. -/
theorem aducaPhi_sq {β μ aPrev : ℝ} {a : ℕ → ℝ} (hβ : 0 < β) (hμ : 0 ≤ μ) (haPrev : 0 < aPrev)
    (ha : ∀ k, 0 < a k) (k : ℕ) :
    aducaPhi β μ aPrev a k ^ 2 =
      a k * (β * μ * stepAt aPrev a ((k : ℤ) - 1) + 1) / (β * stepAt aPrev a ((k : ℤ) - 1)) := by
  rw [aducaPhi_def]
  have := (stepAt_pos haPrev ha ((k : ℤ) - 1)).le; have := (ha k).le; have := hβ.le
  exact Real.sq_sqrt (by positivity)

/-- Lyapunov distance coefficient $c_k := \frac{\theta_k a_k(\beta\mu a_{k-1} + 1)}{\beta a_{k-1}}$
for $k \ge 0$ and $c_i = 0$ for $i < 0$ (`main.tex:1007`). -/
def aducaCoeffC (ρ β μ aPrev : ℝ) (a : ℕ → ℝ) : ℤ → ℝ
  | Int.ofNat k =>
      aducaTheta ρ β μ a k * a k * (β * μ * stepAt aPrev a ((k : ℤ) - 1) + 1) /
        (β * stepAt aPrev a ((k : ℤ) - 1))
  | Int.negSucc _ => 0

@[simp]
theorem aducaCoeffC_natCast (ρ β μ aPrev : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    aducaCoeffC ρ β μ aPrev a (k : ℤ) =
      aducaTheta ρ β μ a k * a k * (β * μ * stepAt aPrev a ((k : ℤ) - 1) + 1) /
        (β * stepAt aPrev a ((k : ℤ) - 1)) := by rfl

@[simp]
theorem aducaCoeffC_of_lt_zero (ρ β μ aPrev : ℝ) (a : ℕ → ℝ) {i : ℤ} (hi : i < 0) :
    aducaCoeffC ρ β μ aPrev a i = 0 := by
  cases i with
  | ofNat k => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

/-- Factorization $c_k = \theta_k \phi_k^2$ for all $k \ge 0$. -/
theorem aducaCoeffC_natCast_eq_theta_mul_phi_sq {β γ ρ μ aPrev : ℝ} {a : ℕ → ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (haPrev : 0 < aPrev) (ha : ∀ k, 0 < a k) (k : ℕ) :
    aducaCoeffC ρ β μ aPrev a (k : ℤ) =
      aducaTheta ρ β μ a k * aducaPhi β μ aPrev a k ^ 2 := by
  rw [aducaPhi_sq hp.beta_pos hμ haPrev ha k]
  change aducaTheta ρ β μ a k * a k * (β * μ * stepAt aPrev a ((k : ℤ) - 1) + 1) /
      (β * stepAt aPrev a ((k : ℤ) - 1)) = _
  ring

/-- Positivity $0 < c_k$ for all $k \ge 0$. -/
theorem aducaCoeffC_pos {β γ ρ μ aPrev : ℝ} {a : ℕ → ℝ} (hp : ValidHyperparams β γ ρ)
    (hμ : 0 ≤ μ) (haPrev : 0 < aPrev) (ha : ∀ k, 0 < a k) (k : ℕ) :
    0 < aducaCoeffC ρ β μ aPrev a (k : ℤ) := by
  rw [aducaCoeffC_natCast_eq_theta_mul_phi_sq hp hμ haPrev ha k]
  exact mul_pos (aducaTheta_pos hp hμ ha k)
    (sq_pos_of_pos (aducaPhi_pos hp.beta_pos hμ haPrev ha k))

/-! ### Delayed Cyclic Operator, Local Lipschitz Ratios, and ADUCA Iterates -/

section AlgorithmIterates

variable {m : ℕ} {d : Fin m → ℕ}

/-- One-cycle delayed block-reassembled operator $\widetilde{\mathbf{F}}(\mathbf{u}_k,
\mathbf{u}_{k-1})$ (`main.tex:801`). -/
def delayedCyclicOp (F : TotalVec d → TotalVec d) (uCurr uPrev : TotalVec d) : TotalVec d :=
  blockReassemble fun i ↦ blockOp F i (cyclicHybrid uCurr uPrev i)

theorem delayedCyclicOp_def (F : TotalVec d → TotalVec d) (uCurr uPrev : TotalVec d) :
    delayedCyclicOp F uCurr uPrev =
      blockReassemble fun i ↦ blockOp F i (cyclicHybrid uCurr uPrev i) := by rfl

@[simp]
theorem blockExtract_delayedCyclicOp (F : TotalVec d → TotalVec d) (uCurr uPrev : TotalVec d)
    (i : Fin m) :
    blockExtract (delayedCyclicOp F uCurr uPrev) i =
      blockOp F i (cyclicHybrid uCurr uPrev i) := by simp [delayedCyclicOp_def]

@[simp]
theorem delayedCyclicOp_self (F : TotalVec d → TotalVec d) (u : TotalVec d) :
    delayedCyclicOp F u u = F u := by simp [delayedCyclicOp_def]

/-- Local full-operator Lipschitz ratio $L_k$ (`Eq. (3.5)`,
`main.tex:822`). -/
def localLipL (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (uCurr uPrev : TotalVec d) : ℝ :=
  Matrix.weightedNorm (concatDiagInv lam) (F uCurr - F uPrev) /
    Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev)

theorem localLipL_def (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (uCurr uPrev : TotalVec d) :
    localLipL lam F uCurr uPrev =
      Matrix.weightedNorm (concatDiagInv lam) (F uCurr - F uPrev) /
        Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev) := by rfl

/-- Local delayed-cyclic Lipschitz ratio $\widehat{L}_k$ (`Eq. (3.5)`,
`main.tex:821`). -/
def localLipHatL (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (uCurr uPrev : TotalVec d) : ℝ :=
  Matrix.weightedNorm (concatDiagInv lam) (F uCurr - delayedCyclicOp F uCurr uPrev) /
    Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev)

theorem localLipHatL_def (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (uCurr uPrev : TotalVec d) :
    localLipHatL lam F uCurr uPrev =
      Matrix.weightedNorm (concatDiagInv lam) (F uCurr - delayedCyclicOp F uCurr uPrev) /
        Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev) := by rfl

/-- Nonnegativity $0 \le L_k$ of the local full-operator Lipschitz ratio. -/
theorem localLipL_nonneg (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (uCurr uPrev : TotalVec d) : 0 ≤ localLipL lam F uCurr uPrev :=
  div_nonneg (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)

/-- Nonnegativity $0 \le \widehat{L}_k$ of the local delayed-cyclic Lipschitz ratio. -/
theorem localLipHatL_nonneg (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
    (uCurr uPrev : TotalVec d) : 0 ≤ localLipHatL lam F uCurr uPrev :=
  div_nonneg (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)

/-- Exact identity $\|\mathbf{F}(\mathbf{u}) - \mathbf{F}(\mathbf{v})\|_{\boldsymbol{\Lambda}^{-1}}
= L(\mathbf{u}, \mathbf{v}) \|\mathbf{u} - \mathbf{v}\|_{\boldsymbol{\Lambda}}$ for all
$\mathbf{u}, \mathbf{v}$. -/
theorem weightedNorm_op_sub_eq_localLipL {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (F : TotalVec d → TotalVec d) (uCurr uPrev : TotalVec d) :
    Matrix.weightedNorm (concatDiagInv lam) (F uCurr - F uPrev) =
      localLipL lam F uCurr uPrev * Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev) := by
  rw [localLipL_def]
  by_cases h0 : Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev) = 0
  · obtain rfl : uCurr = uPrev := sub_eq_zero.mp
      ((Matrix.weightedNorm_eq_zero_iff_of_posDef (posDef_concatDiag hlam)).mp h0)
    simp
  · exact (div_mul_cancel₀ _ h0).symm

/-- Exact delayed-operator norm identity
$\|\mathbf{F}(\mathbf{u}) - \widetilde{\mathbf{F}}(\mathbf{u}, \mathbf{v})\| =
\widehat{L}(\mathbf{u}, \mathbf{v}) \|\mathbf{u} - \mathbf{v}\|_{\boldsymbol{\Lambda}}$ in
$\|\cdot\|_{\boldsymbol{\Lambda}^{-1}}$ for all $\mathbf{u}, \mathbf{v}$. -/
theorem weightedNorm_op_sub_delayed_eq_localLipHatL {lam : ∀ i : Fin m, Fin (d i) → ℝ}
    (hlam : IsPosBlockDiag lam) (F : TotalVec d → TotalVec d) (uCurr uPrev : TotalVec d) :
    Matrix.weightedNorm (concatDiagInv lam) (F uCurr - delayedCyclicOp F uCurr uPrev) =
      localLipHatL lam F uCurr uPrev * Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev) := by
  rw [localLipHatL_def]
  by_cases h0 : Matrix.weightedNorm (concatDiag lam) (uCurr - uPrev) = 0
  · obtain rfl : uCurr = uPrev := sub_eq_zero.mp
      ((Matrix.weightedNorm_eq_zero_iff_of_posDef (posDef_concatDiag hlam)).mp h0)
    simp
  · exact (div_mul_cancel₀ _ h0).symm

/-- Cyclic Mahalanobis upper bound (`main.tex:828-830`) bounding the squared
$\|\cdot\|_{\boldsymbol{\Lambda}^{-1}}$ norm of $\mathbf{F}(\mathbf{u}) -
\widetilde{\mathbf{F}}(\mathbf{u}, \mathbf{v})$ by $\sum_{i=1}^m \|\mathbf{u} -
\mathbf{v}\|_{\widehat{\mathbf{Q}}^i}^2$. -/
theorem weightedNorm_delayedCyclicOp_sq_le_sum_truncateFirstBlocks
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} (hlam : IsPosBlockDiag lam) {F : TotalVec d → TotalVec d}
    {Q : Fin m → Matrix (BlockIdx d) (BlockIdx d) ℝ} (hQ : ∀ i, (Q i).PosSemidef)
    {uCurr uPrev : TotalVec d}
    (hLip : ∀ i : Fin m,
      Matrix.weightedNorm (blockDiagInv lam i)
        (blockOp F i uCurr - blockOp F i (cyclicHybrid uCurr uPrev i)) ≤
        Matrix.weightedNorm (Q i) (uCurr - cyclicHybrid uCurr uPrev i)) :
    Matrix.weightedNorm (concatDiagInv lam) (F uCurr - delayedCyclicOp F uCurr uPrev) ^ 2 ≤
      ∑ i : Fin m, Matrix.weightedNorm (truncateFirstBlocks (Q i) i) (uCurr - uPrev) ^ 2 := by
  rw [weightedNorm_concatDiagInv_sq hlam]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [blockExtract_sub, blockExtract_delayedCyclicOp, ← blockOp_def,
    ← weightedNorm_sq_cyclicHybrid_eq_truncateFirstBlocks (hQ i)]
  exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hLip i) 2

variable (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d)
  (gBlock : ∀ i : Fin m, BlockVec d i → EReal) (β ρ μ : ℝ) (u₀ : TotalVec d) (a : ℕ → ℝ)

private def aducaCore :
    ℕ → TotalVec d × TotalVec d × TotalVec d × TotalVec d × TotalVec d
  | 0 => (u₀, u₀, F u₀, u₀, F u₀)
  | 1 =>
      let u₁ := proxLinearStep (concatDiag lam) (a 0) (F u₀) (blockSumEReal gBlock) u₀
      (u₁, (1 - β) • u₁ + β • u₀, delayedCyclicOp F u₁ u₀, u₀, F u₀)
  | n + 2 =>
      let s := aducaCore (n + 1)
      let fbk := s.2.2.1 + ((a n * aducaOmega ρ β μ (a n)) / a (n + 1)) • (F s.2.2.2.1 - s.2.2.2.2)
      let uNext := blockReassemble fun i ↦
        proxLinearStep (blockDiag lam i) (a (n + 1)) (blockExtract fbk i) (gBlock i)
          (blockExtract s.2.1 i)
      (uNext, (1 - β) • uNext + β • s.2.1, delayedCyclicOp F uNext s.1, s.1, s.2.2.1)

private lemma aducaCore_prev (n : ℕ) :
    (aducaCore lam F gBlock β ρ μ u₀ a (n + 1)).2.2.2.1 =
      (aducaCore lam F gBlock β ρ μ u₀ a n).1 ∧
    (aducaCore lam F gBlock β ρ μ u₀ a (n + 1)).2.2.2.2 =
      (aducaCore lam F gBlock β ρ μ u₀ a n).2.2.1 := by cases n <;> exact ⟨rfl, rfl⟩

/-- Primary iterate sequence $\mathbf{u}_k$ of `ADUCA` (Algorithm 1, `main.tex:772-806`). -/
def aducaU (k : ℕ) : TotalVec d := (aducaCore lam F gBlock β ρ μ u₀ a k).1

/-- Extrapolated prox-center sequence $\mathbf{v}_k$ (`Eq. (3.2)`, `main.tex:804`). -/
def aducaV (k : ℕ) : TotalVec d := (aducaCore lam F gBlock β ρ μ u₀ a k).2.1

/-- Delayed cyclic operator sequence $\widetilde{\mathbf{F}}_k$ (`main.tex:779, 801`). -/
def aducaFtilde (k : ℕ) : TotalVec d := (aducaCore lam F gBlock β ρ μ u₀ a k).2.2.1

/-- Momentum-extrapolated delayed operator sequence $\overline{\mathbf{F}}_k$ (`Eq. (3.1)`,
`main.tex:803`). -/
def aducaFbar : ℕ → TotalVec d
  | 0 => F u₀
  | k + 1 =>
      aducaFtilde lam F gBlock β ρ μ u₀ a (k + 1) +
        ((a k * aducaOmega ρ β μ (a k)) / a (k + 1)) •
          (F (aducaU lam F gBlock β ρ μ u₀ a k) - aducaFtilde lam F gBlock β ρ μ u₀ a k)

@[simp]
theorem aducaU_zero : aducaU lam F gBlock β ρ μ u₀ a 0 = u₀ := by rfl

@[simp]
theorem aducaU_one :
    aducaU lam F gBlock β ρ μ u₀ a 1 =
      proxLinearStep (concatDiag lam) (a 0) (F u₀) (blockSumEReal gBlock) u₀ := by rfl

@[simp]
theorem aducaU_add_two (n : ℕ) :
    aducaU lam F gBlock β ρ μ u₀ a (n + 2) =
      blockReassemble fun i ↦
        proxLinearStep (blockDiag lam i) (a (n + 1))
          (blockExtract (aducaFbar lam F gBlock β ρ μ u₀ a (n + 1)) i) (gBlock i)
          (blockExtract (aducaV lam F gBlock β ρ μ u₀ a (n + 1)) i) := by
  obtain ⟨h1, h2⟩ := aducaCore_prev lam F gBlock β ρ μ u₀ a n
  simp only [aducaU, aducaV, aducaFbar, aducaFtilde, aducaCore, h1, h2]

/-- Block-wise proximal update equation for $\mathbf{u}_{k+1}$ for all $k \ge 1$ (`Eq. (3.3)`,
`main.tex:805`). -/
theorem aducaU_succ_of_pos {k : ℕ} (hk : 0 < k) :
    aducaU lam F gBlock β ρ μ u₀ a (k + 1) =
      blockReassemble fun i ↦
        proxLinearStep (blockDiag lam i) (a k)
          (blockExtract (aducaFbar lam F gBlock β ρ μ u₀ a k) i) (gBlock i)
          (blockExtract (aducaV lam F gBlock β ρ μ u₀ a k) i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact aducaU_add_two lam F gBlock β ρ μ u₀ a n

@[simp]
theorem aducaV_zero : aducaV lam F gBlock β ρ μ u₀ a 0 = u₀ := by rfl

@[simp]
theorem aducaV_succ (k : ℕ) :
    aducaV lam F gBlock β ρ μ u₀ a (k + 1) =
      (1 - β) • aducaU lam F gBlock β ρ μ u₀ a (k + 1) +
        β • aducaV lam F gBlock β ρ μ u₀ a k := by cases k <;> rfl

@[simp]
theorem aducaFtilde_zero : aducaFtilde lam F gBlock β ρ μ u₀ a 0 = F u₀ := by rfl

@[simp]
theorem aducaFtilde_succ (k : ℕ) :
    aducaFtilde lam F gBlock β ρ μ u₀ a (k + 1) =
      delayedCyclicOp F (aducaU lam F gBlock β ρ μ u₀ a (k + 1))
        (aducaU lam F gBlock β ρ μ u₀ a k) := by cases k <;> rfl

/-- Delayed cyclic operator formula $\widetilde{\mathbf{F}}_k = \widetilde{\mathbf{F}}(\mathbf{u}_k,
\mathbf{u}_{k-1})$ for $k \ge 1$. -/
theorem aducaFtilde_of_pos {k : ℕ} (hk : 0 < k) :
    aducaFtilde lam F gBlock β ρ μ u₀ a k =
      delayedCyclicOp F (aducaU lam F gBlock β ρ μ u₀ a k)
        (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact aducaFtilde_succ lam F gBlock β ρ μ u₀ a n

@[simp]
theorem aducaFbar_zero : aducaFbar lam F gBlock β ρ μ u₀ a 0 = F u₀ := by rfl

@[simp]
theorem aducaFbar_succ (k : ℕ) :
    aducaFbar lam F gBlock β ρ μ u₀ a (k + 1) =
      aducaFtilde lam F gBlock β ρ μ u₀ a (k + 1) +
        ((a k * aducaOmega ρ β μ (a k)) / a (k + 1)) •
          (F (aducaU lam F gBlock β ρ μ u₀ a k) - aducaFtilde lam F gBlock β ρ μ u₀ a k) := by rfl

/-- Extrapolated operator formula $\overline{\mathbf{F}}_k$ for $k \ge 1$ (`Eq. (3.1)`,
`main.tex:803`). -/
theorem aducaFbar_of_pos {k : ℕ} (hk : 0 < k) :
    aducaFbar lam F gBlock β ρ μ u₀ a k =
      aducaFtilde lam F gBlock β ρ μ u₀ a k +
        ((a (k - 1) * aducaOmega ρ β μ (a (k - 1))) / a k) •
          (F (aducaU lam F gBlock β ρ μ u₀ a (k - 1)) -
            aducaFtilde lam F gBlock β ρ μ u₀ a (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

end AlgorithmIterates

end Papers.arxiv_2603_29128

end
