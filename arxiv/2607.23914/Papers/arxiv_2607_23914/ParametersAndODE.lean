module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameter Monotonicity, Discrete Grönwall Inequality, and the Logistic ODE

Deterministic analysis of the phase-transition threshold $\gamma_*(\theta, \delta)$, the
limiting overlap $\rho_*(\theta, \delta)$, the discrete Grönwall lemma, the cubic logistic ODE
$\rho'(t) = \rho(t)(\alpha - \beta \rho(t)^2)$, its Taylor and Lipschitz bounds, and the
critical-window deterministic profile and Section 4 transformation inversion for Apratim Dey,
*The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `gammaStar_optimal_value`, `gammaStar_unique_min`, `gammaStar_strictAnti_theta`,
  `gammaStar_optimal_strictAnti`: minimization and monotonicity of $\gamma_*(\theta, \delta)$
  and its identification with $\gamma_{\mathrm{BBP}}(\theta) = 1 / \theta^4$ at
  $\delta_* = \theta^2$.
* `rhoStarExt`, `rhoStarExt_eq_rhoStar`, `rhoStarExt_zero`, `rhoStarExt_two_mul_sq`,
  `rhoStarExt_strictAnti_delta`, `rhoStar_strictAnti_delta`, `rhoStar_strictMono_theta`,
  `rhoStar_optimal_eq`, `rhoStar_optimal_strictAnti`: boundary values and monotonicity of
  $\rho_*(\theta, \delta)$ and its extension to $\delta = 0$.
* `discrete_gronwall_le`, `discrete_gronwall_le_of_le`: global and finite-horizon discrete
  Grönwall inequalities.
* `logisticDrift`, `logisticOdeSol`, `hasDerivAt_logisticOdeSol`,
  `hasDerivAt_logisticOdeSol_of_sq_lt`, `lemma_ODE_solution`, `logisticOdeSol_unique_nonneg`:
  explicit formula, differentiability, and uniqueness for the cubic logistic ODE.
* `abs_logisticOdeSol_le_one`, `logisticDrift_lipschitz`, `hasDerivAt_logisticOdeSol_deriv`,
  `abs_logisticOdeSol_second_deriv_le`, `abs_logisticOdeSol_taylor_sub_le`,
  `abs_logisticOdeSol_sub_le`: boundedness, Lipschitz stability, second-derivative bound, and
  second-order Taylor remainder bound for ODE tracking.
* `abs_logisticOdeSol_sub_criticalApprox_le`, `criticalApprox_eq_criticalLimit`,
  `abs_criticalLimit_zero_lt_rhoStar`, `criticalTransform_criticalLimit_zero`: deterministic
  approximation for the critical limit and exact inversion of the Section 4 transformation $T$.

## Source correspondence

* `sections/main_results.tex` (`lemma:gamma_star_behavior`, `lemma:rho_star_behavior`,
  `eqn:gamma_BBP_def`, `eqn:gamma_star_def_optimal`).
* `sections/proofs.tex` (`lemma:gronwall`, `lemma:ODE_solution`, ODE regularity and critical
  profile algebra in `lemma:ode_tracking` and `thm:critical`).
* `sections/empirics.tex` (exact inversion of $T(\hat\rho, \rho_*)$ on the critical profile).

## Formalization Notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2607_23914

/-! ### Behavior of $\gamma_*(\theta, \delta)$ and the BBP Threshold -/

/-- At $\delta_* = \theta^2$, the phase-transition threshold equals $\gamma_{\mathrm{BBP}}(\theta)
= 1 / \theta^4$. -/
theorem gammaStar_optimal_value (θ : ℝ) :
    gammaStar θ (θ ^ 2) = gammaBBP θ := by
  rw [gammaStar_eq_inv, gammaBBP_def]
  congr 1
  ring

/-- Explicit inverse-fourth-power formula $\gamma_*(\theta, \theta^2) = 1 / \theta^4$. -/
theorem gammaStar_optimal_eq_inv_pow (θ : ℝ) :
    gammaStar θ (θ ^ 2) = 1 / θ ^ 4 := by
  rw [gammaStar_optimal_value θ, gammaBBP_def]

/-- For fixed $\theta > 0$, $\delta \mapsto \gamma_*(\theta, \delta)$ on $(0, 2\theta^2)$ attains
its unique minimum at $\delta_* = \theta^2$. -/
theorem gammaStar_unique_min {θ : ℝ} (hθ : 0 < θ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) :
    gammaStar θ (θ ^ 2) ≤ gammaStar θ δ ∧
      (gammaStar θ δ = gammaStar θ (θ ^ 2) ↔ δ = θ ^ 2) := by
  have hpos_d : 0 < δ * (2 * θ ^ 2 - δ) := mul_pos hδ (by linarith)
  have hpos_opt : 0 < θ ^ 2 * (2 * θ ^ 2 - θ ^ 2) := by
    have : θ ^ 2 * (2 * θ ^ 2 - θ ^ 2) = θ ^ 4 := by ring
    rw [this]
    positivity
  have hdiff : θ ^ 2 * (2 * θ ^ 2 - θ ^ 2) - δ * (2 * θ ^ 2 - δ) = (δ - θ ^ 2) ^ 2 := by ring
  have hle_den : δ * (2 * θ ^ 2 - δ) ≤ θ ^ 2 * (2 * θ ^ 2 - θ ^ 2) := by
    linarith [sq_nonneg (δ - θ ^ 2)]
  refine ⟨?_, ?_⟩
  · rw [gammaStar_eq_inv, gammaStar_eq_inv]
    exact one_div_le_one_div_of_le hpos_d hle_den
  · constructor
    · intro heq
      rw [gammaStar_eq_inv, gammaStar_eq_inv, one_div, one_div] at heq
      have hden : δ * (2 * θ ^ 2 - δ) = θ ^ 2 * (2 * θ ^ 2 - θ ^ 2) := inv_injective heq
      have hsq : (δ - θ ^ 2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro h
      rw [h]

/-- For fixed $\delta > 0$, $\theta \mapsto \gamma_*(\theta, \delta)$ is strictly decreasing on
$\{\theta > 0 : \delta < 2\theta^2\}$. -/
theorem gammaStar_strictAnti_theta {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (fun θ ↦ gammaStar θ δ) {θ | 0 < θ ∧ δ < 2 * θ ^ 2} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [gammaStar_eq_inv, gammaStar_eq_inv]
  refine one_div_lt_one_div_of_lt (mul_pos hδ (by linarith [hθ₁.2])) ?_
  have hsq : θ₁ ^ 2 < θ₂ ^ 2 := by nlinarith [hθ₁.1, hθ₂.1]
  nlinarith

/-- The optimal threshold $\theta \mapsto \gamma_*(\theta, \theta^2)$ is strictly decreasing on
$(0, \infty)$. -/
theorem gammaStar_optimal_strictAnti :
    StrictAntiOn (fun θ ↦ gammaStar θ (θ ^ 2)) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [gammaStar_optimal_eq_inv_pow θ₁, gammaStar_optimal_eq_inv_pow θ₂]
  have h1 : (0 : ℝ) < θ₁ := hθ₁
  have h2 : (0 : ℝ) < θ₂ := hθ₂
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have hsq : θ₁ ^ 2 < θ₂ ^ 2 := by nlinarith
  nlinarith [sq_nonneg θ₁, sq_nonneg θ₂]

/-! ### Behavior of $\rho_*(\theta, \delta)$ and Its Continuous Extension to $\delta = 0$ -/

/-- The cancelled limiting-overlap formula
$\sqrt{(\theta^2 - \delta / 2) / (\theta^2 (1 + \delta / 2))}$, which agrees with `rhoStar θ δ`
for $\delta \ne 0$ and continuously extends it to $\delta = 0$ with value $1$. -/
noncomputable def rhoStarExt (θ δ : ℝ) : ℝ :=
  Real.sqrt ((θ ^ 2 - δ / 2) / (θ ^ 2 * (1 + δ / 2)))

theorem rhoStarExt_def (θ δ : ℝ) :
    rhoStarExt θ δ = Real.sqrt ((θ ^ 2 - δ / 2) / (θ ^ 2 * (1 + δ / 2))) := by rfl

/-- `rhoStarExt` agrees with `rhoStar` whenever $\delta \ne 0$. -/
theorem rhoStarExt_eq_rhoStar {θ δ : ℝ} (hδ : δ ≠ 0) :
    rhoStarExt θ δ = rhoStar θ δ :=
  (rhoStar_eq_sqrt hδ).symm

/-- Boundary value $\rho_*^{\mathrm{ext}}(\theta, 0) = 1$ for $\theta > 0$. -/
theorem rhoStarExt_zero {θ : ℝ} (hθ : 0 < θ) : rhoStarExt θ 0 = 1 := by
  have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ.ne'
  rw [rhoStarExt_def]
  have hdiv : (θ ^ 2 - 0 / 2) / (θ ^ 2 * (1 + 0 / 2)) = 1 := by
    field_simp [hθ2]
    ring
  rw [hdiv, Real.sqrt_one]

/-- Boundary value $\rho_*^{\mathrm{ext}}(\theta, 2\theta^2) = 0$. -/
theorem rhoStarExt_two_mul_sq (θ : ℝ) : rhoStarExt θ (2 * θ ^ 2) = 0 := by
  rw [rhoStarExt_def]
  have hnum : θ ^ 2 - (2 * θ ^ 2) / 2 = 0 := by ring
  rw [hnum, zero_div, Real.sqrt_zero]

/-- Boundary value $\rho_*(\theta, 2\theta^2) = 0$ for $\theta > 0$. -/
theorem rhoStar_two_mul_sq {θ : ℝ} (hθ : 0 < θ) : rhoStar θ (2 * θ ^ 2) = 0 := by
  have hne : 2 * θ ^ 2 ≠ 0 := by positivity
  rw [← rhoStarExt_eq_rhoStar hne, rhoStarExt_two_mul_sq θ]

/-- For fixed $\theta > 0$, $\delta \mapsto \rho_*^{\mathrm{ext}}(\theta, \delta)$ is strictly
decreasing on $[0, 2\theta^2]$. -/
theorem rhoStarExt_strictAnti_delta {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (fun δ ↦ rhoStarExt θ δ) (Set.Icc 0 (2 * θ ^ 2)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  dsimp only
  rw [rhoStarExt_def, rhoStarExt_def]
  have hd1 : 0 < θ ^ 2 * (1 + δ₁ / 2) := by
    have : 0 < 1 + δ₁ / 2 := by linarith [hδ₁.1]
    positivity
  have hd2 : 0 < θ ^ 2 * (1 + δ₂ / 2) := by
    have : 0 < 1 + δ₂ / 2 := by linarith [hδ₂.1]
    positivity
  have hnn : 0 ≤ (θ ^ 2 - δ₂ / 2) / (θ ^ 2 * (1 + δ₂ / 2)) :=
    div_nonneg (by linarith [hδ₂.2]) hd2.le
  have hfrac : (θ ^ 2 - δ₂ / 2) / (θ ^ 2 * (1 + δ₂ / 2)) <
      (θ ^ 2 - δ₁ / 2) / (θ ^ 2 * (1 + δ₁ / 2)) := by
    rw [div_lt_div_iff₀ hd2 hd1]
    have hdiff : (θ ^ 2 - δ₁ / 2) * (θ ^ 2 * (1 + δ₂ / 2)) -
        (θ ^ 2 - δ₂ / 2) * (θ ^ 2 * (1 + δ₁ / 2)) =
        θ ^ 2 * (θ ^ 2 + 1) * (δ₂ - δ₁) / 2 := by ring
    have hpos : 0 < θ ^ 2 * (θ ^ 2 + 1) * (δ₂ - δ₁) / 2 := by
      have : 0 < δ₂ - δ₁ := by linarith
      positivity
    linarith
  exact (Real.sqrt_lt_sqrt_iff_of_pos (lt_of_le_of_lt hnn hfrac)).mpr hfrac

/-- For fixed $\theta > 0$, $\delta \mapsto \rho_*(\theta, \delta)$ is strictly decreasing on
$(0, 2\theta^2]$. -/
theorem rhoStar_strictAnti_delta {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (fun δ ↦ rhoStar θ δ) (Set.Ioc 0 (2 * θ ^ 2)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  dsimp only
  rw [← rhoStarExt_eq_rhoStar hδ₁.1.ne', ← rhoStarExt_eq_rhoStar hδ₂.1.ne']
  exact rhoStarExt_strictAnti_delta hθ ⟨hδ₁.1.le, hδ₁.2⟩ ⟨hδ₂.1.le, hδ₂.2⟩ hlt

/-- For fixed $\delta > 0$, $\theta \mapsto \rho_*(\theta, \delta)$ is strictly increasing on
$\{\theta > 0 : \delta \le 2\theta^2\}$. -/
theorem rhoStar_strictMono_theta {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (fun θ ↦ rhoStar θ δ) {θ | 0 < θ ∧ δ ≤ 2 * θ ^ 2} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [rhoStar_eq_sqrt hδ.ne', rhoStar_eq_sqrt hδ.ne']
  have hd1 : 0 < θ₁ ^ 2 * (1 + δ / 2) := by
    have : 0 < θ₁ := hθ₁.1
    have : 0 < 1 + δ / 2 := by linarith
    positivity
  have hd2 : 0 < θ₂ ^ 2 * (1 + δ / 2) := by
    have : 0 < θ₂ := hθ₂.1
    have : 0 < 1 + δ / 2 := by linarith
    positivity
  have hnn : 0 ≤ (θ₁ ^ 2 - δ / 2) / (θ₁ ^ 2 * (1 + δ / 2)) :=
    div_nonneg (by linarith [hθ₁.2]) hd1.le
  have hfrac : (θ₁ ^ 2 - δ / 2) / (θ₁ ^ 2 * (1 + δ / 2)) <
      (θ₂ ^ 2 - δ / 2) / (θ₂ ^ 2 * (1 + δ / 2)) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : (θ₂ ^ 2 - δ / 2) * (θ₁ ^ 2 * (1 + δ / 2)) -
        (θ₁ ^ 2 - δ / 2) * (θ₂ ^ 2 * (1 + δ / 2)) =
        (δ / 2) * (1 + δ / 2) * (θ₂ ^ 2 - θ₁ ^ 2) := by ring
    have hsq : 0 < θ₂ ^ 2 - θ₁ ^ 2 := by nlinarith [hθ₁.1, hθ₂.1]
    have hpos : 0 < (δ / 2) * (1 + δ / 2) * (θ₂ ^ 2 - θ₁ ^ 2) := by
      have : 0 < 1 + δ / 2 := by linarith
      positivity
    linarith
  exact (Real.sqrt_lt_sqrt_iff_of_pos (lt_of_le_of_lt hnn hfrac)).mpr hfrac

/-- Limiting overlap at the optimal step size $\delta_* = \theta^2$:
$\rho_*(\theta, \theta^2) = \sqrt{1 / (2 + \theta^2)}$. -/
theorem rhoStar_optimal_eq {θ : ℝ} (hθ : 0 < θ) :
    rhoStar θ (θ ^ 2) = Real.sqrt (1 / (2 + θ ^ 2)) := by
  have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ.ne'
  have hden : 2 + θ ^ 2 ≠ 0 := by positivity
  rw [rhoStar_eq_sqrt hθ2]
  congr 1
  field_simp [hθ2, hden]
  ring

/-- The overlap $\theta \mapsto \rho_*(\theta, \theta^2)$ at the optimal step size is strictly
decreasing on $(0, \infty)$. -/
theorem rhoStar_optimal_strictAnti :
    StrictAntiOn (fun θ ↦ rhoStar θ (θ ^ 2)) (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  dsimp only
  rw [rhoStar_optimal_eq hθ₁, rhoStar_optimal_eq hθ₂]
  have h1 : (0 : ℝ) < θ₁ := hθ₁
  have h2 : (0 : ℝ) < θ₂ := hθ₂
  have hfrac : 1 / (2 + θ₂ ^ 2) < 1 / (2 + θ₁ ^ 2) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    nlinarith
  exact (Real.sqrt_lt_sqrt_iff_of_pos (by positivity)).mpr hfrac

/-! ### Discrete Grönwall Inequality (`lemma:gronwall`) -/

/-- Finite-horizon discrete Grönwall lemma: if $a, b \ge 0$ and
$m_k \le a + b \sum_{l=0}^{k-1} m_l$ for all $k \le K$, then $m_k \le a e^{b k}$ for all
$k \le K$. -/
theorem discrete_gronwall_le_of_le {m : ℕ → ℝ} {a b : ℝ} {K : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrec : ∀ k ≤ K, m k ≤ a + b * ∑ l ∈ Finset.range k, m l)
    {k : ℕ} (hk : k ≤ K) : m k ≤ a * Real.exp (b * k) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have hstep : m n ≤ a + b * ∑ l ∈ Finset.range n, a * Real.exp (b * l) := by
      calc m n ≤ a + b * ∑ l ∈ Finset.range n, m l := hrec n hk
        _ ≤ a + b * ∑ l ∈ Finset.range n, a * Real.exp (b * l) := by
          gcongr with l hl
          have hln : l < n := Finset.mem_range.mp hl
          exact ih l hln (hln.le.trans hk)
    rcases hb.eq_or_lt with rfl | hb_pos
    · simpa using hstep
    · have hexp_gt : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb_pos
      have hgeom_ne : Real.exp b - 1 ≠ 0 := by linarith
      have hsum_eq : ∑ l ∈ Finset.range n, Real.exp (b * l) =
          (Real.exp (b * n) - 1) / (Real.exp b - 1) := by
        have hpow : ∀ l : ℕ, Real.exp (b * l) = Real.exp b ^ l := fun l ↦ by
          rw [← Real.exp_nat_mul, mul_comm]
        simp_rw [hpow]
        rw [geom_sum_eq hexp_gt.ne', ← Real.exp_nat_mul, mul_comm (n : ℝ) b]
      have hsum_factor : ∑ l ∈ Finset.range n, a * Real.exp (b * l) =
          a * ((Real.exp (b * n) - 1) / (Real.exp b - 1)) := by
        rw [← Finset.mul_sum, hsum_eq]
      have hb_le : b ≤ Real.exp b - 1 := by linarith [Real.add_one_le_exp b]
      have hdiv_le : b / (Real.exp b - 1) ≤ 1 := (div_le_one (by linarith)).mpr hb_le
      have hexp_ge : 0 ≤ Real.exp (b * n) - 1 := by
        have : 1 ≤ Real.exp (b * n) := Real.one_le_exp (by positivity)
        linarith
      calc m n ≤ a + b * (a * ((Real.exp (b * n) - 1) / (Real.exp b - 1))) := by
            rwa [hsum_factor] at hstep
        _ = a * (1 + (b / (Real.exp b - 1)) * (Real.exp (b * n) - 1)) := by ring
        _ ≤ a * (1 + 1 * (Real.exp (b * n) - 1)) := by
            gcongr
        _ = a * Real.exp (b * n) := by ring

/-- Global discrete Grönwall lemma (`lemma:gronwall`): if $a, b \ge 0$ and
$m_k \le a + b \sum_{l=0}^{k-1} m_l$ for all $k \in \mathbb{N}$, then $m_k \le a e^{b k}$ for
all $k \in \mathbb{N}$. -/
theorem discrete_gronwall_le {m : ℕ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrec : ∀ k, m k ≤ a + b * ∑ l ∈ Finset.range k, m l) (k : ℕ) :
    m k ≤ a * Real.exp (b * k) :=
  discrete_gronwall_le_of_le ha hb (fun n _ ↦ hrec n) le_rfl

/-! ### Logistic ODE, Explicit Solution, and Uniqueness (`lemma:ODE_solution`) -/

/-- The cubic logistic vector field $g(x) = x(\alpha - \beta x^2)$. -/
noncomputable def logisticDrift (α β x : ℝ) : ℝ := x * (α - β * x ^ 2)

theorem logisticDrift_def (α β x : ℝ) : logisticDrift α β x = x * (α - β * x ^ 2) := by rfl

/-- Explicit solution
$\rho(t) = \sqrt{\alpha} \rho_0 e^{\alpha t} / \sqrt{\alpha + \beta \rho_0^2 (e^{2\alpha t} - 1)}$
of the cubic logistic ODE $\rho'(t) = \rho(t)(\alpha - \beta \rho(t)^2)$ with $\rho(0) = \rho_0$.
-/
noncomputable def logisticOdeSol (α β ρ₀ t : ℝ) : ℝ :=
  Real.sqrt α * ρ₀ * Real.exp (α * t) /
    Real.sqrt (α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1))

theorem logisticOdeSol_def (α β ρ₀ t : ℝ) :
    logisticOdeSol α β ρ₀ t =
      Real.sqrt α * ρ₀ * Real.exp (α * t) /
        Real.sqrt (α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1)) := by rfl

/-- For $\alpha > 0$, $\beta > 0$, and $t \ge 0$, the denominator radicand in `logisticOdeSol` is
strictly positive for every initial value $\rho_0 \in \mathbb{R}$. -/
theorem logisticOdeSol_denom_pos {α β ρ₀ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) :
    0 < α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) := by
  have hexp : 0 ≤ Real.exp (2 * α * t) - 1 := by
    have : 1 ≤ Real.exp (2 * α * t) := Real.one_le_exp (by positivity)
    linarith
  have hterm : 0 ≤ β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) := by positivity
  linarith

/-- When $\rho_0^2 < \alpha / \beta$ with $\beta > 0$, the denominator radicand in
`logisticOdeSol` is strictly positive for all $t \in \mathbb{R}$. -/
theorem logisticOdeSol_denom_pos_of_sq_lt {α β ρ₀ : ℝ} (hβ : 0 < β)
    (hρ : ρ₀ ^ 2 < α / β) (t : ℝ) :
    0 < α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) := by
  have h1 : β * ρ₀ ^ 2 < α := by
    have := (lt_div_iff₀ hβ).mp hρ
    linarith
  have h2 : 0 ≤ β * ρ₀ ^ 2 * Real.exp (2 * α * t) := by positivity
  linarith

/-- Initial value $\rho(0) = \rho_0$ for $\alpha > 0$. -/
theorem logisticOdeSol_zero {α β ρ₀ : ℝ} (hα : 0 < α) :
    logisticOdeSol α β ρ₀ 0 = ρ₀ := by
  rw [logisticOdeSol_def, mul_zero, mul_zero, Real.exp_zero, sub_self, mul_zero, add_zero, mul_one]
  have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hs]

/-- Private derivative helper for `logisticOdeSol` at any point where the radicand is positive. -/
private lemma hasDerivAt_logisticOdeSol_of_denom_pos {α β ρ₀ t : ℝ} (hα : 0 < α)
    (hD : 0 < α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1)) :
    HasDerivAt (logisticOdeSol α β ρ₀)
      (logisticDrift α β (logisticOdeSol α β ρ₀ t)) t := by
  set D : ℝ → ℝ := fun s ↦ α + β * ρ₀ ^ 2 * (Real.exp (2 * α * s) - 1)
  have hnum : HasDerivAt (fun s ↦ Real.sqrt α * ρ₀ * Real.exp (α * s))
      (Real.sqrt α * ρ₀ * (Real.exp (α * t) * α)) t := by
    have he : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
    simpa [mul_assoc] using he.const_mul (Real.sqrt α * ρ₀)
  have hD_deriv : HasDerivAt D (β * ρ₀ ^ 2 * (Real.exp (2 * α * t) * (2 * α))) t := by
    have he2 : HasDerivAt (fun s ↦ Real.exp (2 * α * s))
        (Real.exp (2 * α * t) * (2 * α)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * α)).exp
    have hsub : HasDerivAt (fun s ↦ Real.exp (2 * α * s) - 1)
        (Real.exp (2 * α * t) * (2 * α)) t := by
      simpa using he2.sub_const (1 : ℝ)
    simpa [D] using (hsub.const_mul (β * ρ₀ ^ 2)).const_add α
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (D s))
      ((β * ρ₀ ^ 2 * (Real.exp (2 * α * t) * (2 * α))) / (2 * Real.sqrt (D t))) t := by
    have hcomp := (Real.hasDerivAt_sqrt hD.ne').comp t hD_deriv
    have heq : (1 / (2 * Real.sqrt (D t))) *
        (β * ρ₀ ^ 2 * (Real.exp (2 * α * t) * (2 * α))) =
        (β * ρ₀ ^ 2 * (Real.exp (2 * α * t) * (2 * α))) / (2 * Real.sqrt (D t)) := by
      ring
    rwa [heq] at hcomp
  have hdiv := hnum.div hsqrt (Real.sqrt_pos.mpr hD).ne'
  have hfun_eq : ((fun s ↦ Real.sqrt α * ρ₀ * Real.exp (α * s)) / fun s ↦ Real.sqrt (D s)) =
      logisticOdeSol α β ρ₀ := by
    funext s
    rfl
  rw [hfun_eq] at hdiv
  convert hdiv using 1
  rw [logisticDrift_def, logisticOdeSol_def]
  have hDpos : 0 < D t := hD
  have hsD : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hsqD : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDpos.le
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hexp2 : Real.exp (α * t) ^ 2 = Real.exp (2 * α * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsq_rhs : (Real.sqrt α * ρ₀ * Real.exp (α * t) / Real.sqrt (D t)) ^ 2 =
      α * ρ₀ ^ 2 * Real.exp (2 * α * t) / D t := by
    rw [div_pow, mul_pow, mul_pow, hsqα, hexp2, hsqD]
  rw [hsq_rhs]
  have hD_ne : D t ≠ 0 := hDpos.ne'
  rw [hsqD]
  have h1 : (Real.sqrt α * ρ₀ * (Real.exp (α * t) * α) * Real.sqrt (D t) -
      Real.sqrt α * ρ₀ * Real.exp (α * t) *
        (β * ρ₀ ^ 2 * (Real.exp (2 * α * t) * (2 * α)) / (2 * Real.sqrt (D t)))) / D t =
      Real.sqrt α * ρ₀ * Real.exp (α * t) *
        (α * Real.sqrt (D t) ^ 2 - β * ρ₀ ^ 2 * Real.exp (2 * α * t) * α) /
        (Real.sqrt (D t) * D t) := by
    field_simp [hsD, hD_ne]
  have h2 : Real.sqrt α * ρ₀ * Real.exp (α * t) / Real.sqrt (D t) *
      (α - β * (α * ρ₀ ^ 2 * Real.exp (2 * α * t) / D t)) =
      Real.sqrt α * ρ₀ * Real.exp (α * t) *
        (α * D t - β * ρ₀ ^ 2 * Real.exp (2 * α * t) * α) /
        (Real.sqrt (D t) * D t) := by
    field_simp [hsD, hD_ne]
  change Real.sqrt α * ρ₀ * Real.exp (α * t) / Real.sqrt (D t) *
      (α - β * (α * ρ₀ ^ 2 * Real.exp (2 * α * t) / D t)) = _
  rw [h1, h2, hsqD]

/-- `logisticOdeSol` satisfies the logistic ODE at every $t \ge 0$ for any $\rho_0 \in \mathbb{R}$
when $\alpha > 0$ and $\beta > 0$. -/
theorem hasDerivAt_logisticOdeSol {α β ρ₀ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) :
    HasDerivAt (logisticOdeSol α β ρ₀)
      (logisticDrift α β (logisticOdeSol α β ρ₀ t)) t :=
  hasDerivAt_logisticOdeSol_of_denom_pos hα (logisticOdeSol_denom_pos hα hβ ht)

/-- When $\rho_0^2 < \alpha / \beta$, `logisticOdeSol` satisfies the logistic ODE for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_logisticOdeSol_of_sq_lt {α β ρ₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hρ : ρ₀ ^ 2 < α / β) (t : ℝ) :
    HasDerivAt (logisticOdeSol α β ρ₀)
      (logisticDrift α β (logisticOdeSol α β ρ₀ t)) t :=
  hasDerivAt_logisticOdeSol_of_denom_pos hα (logisticOdeSol_denom_pos_of_sq_lt hβ hρ t)

/-- Lipschitz estimate for `logisticDrift α β` on any ball $[-M, M]$ with $M \ge 0$. -/
theorem logisticDrift_lipschitz_of_abs_le {α β M : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |logisticDrift α β x - logisticDrift α β y| ≤ (α + 3 * β * M ^ 2) * |x - y| := by
  have hfac : logisticDrift α β x - logisticDrift α β y =
      (α - β * (x ^ 2 + x * y + y ^ 2)) * (x - y) := by
    rw [logisticDrift_def, logisticDrift_def]
    ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hx2 : x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 : y ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hxy : |x * y| ≤ M ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) hM
  have hsum : |x ^ 2 + x * y + y ^ 2| ≤ 3 * M ^ 2 := by
    calc |x ^ 2 + x * y + y ^ 2|
        ≤ |x ^ 2 + x * y| + |y ^ 2| := abs_add_le _ _
      _ ≤ |x ^ 2| + |x * y| + |y ^ 2| := by linarith [abs_add_le (x ^ 2) (x * y)]
      _ = x ^ 2 + |x * y| + y ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg y)]
      _ ≤ 3 * M ^ 2 := by linarith
  calc |α - β * (x ^ 2 + x * y + y ^ 2)|
      ≤ |α| + |β * (x ^ 2 + x * y + y ^ 2)| := abs_sub _ _
    _ = α + β * |x ^ 2 + x * y + y ^ 2| := by
        rw [abs_of_nonneg hα, abs_mul, abs_of_nonneg hβ]
    _ ≤ α + β * (3 * M ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsum hβ
        linarith
    _ = α + 3 * β * M ^ 2 := by ring

/-- Lipschitz bound for `logisticDrift α β` on $[-1, 1]$. -/
theorem logisticDrift_lipschitz {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |logisticDrift α β x - logisticDrift α β y| ≤ (α + 3 * β) * |x - y| := by
  simpa using logisticDrift_lipschitz_of_abs_le hα.le hβ.le zero_le_one hx hy

/-- Private helper: `logisticDrift α β` is `LipschitzOnWith` on `Set.Icc (-M) M`. -/
private lemma lipschitzOnWith_logisticDrift {α β M : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal (α + 3 * β * M ^ 2))
      (logisticDrift α β) (Set.Icc (-M) M) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact logisticDrift_lipschitz_of_abs_le hα hβ hM (abs_le.mpr hx) (abs_le.mpr hy)

/-- Global uniqueness of the logistic ODE solution (`lemma:ODE_solution`): any differentiable
solution $\rho : \mathbb{R} \to \mathbb{R}$ of $\rho'(t) = \rho(t)(\alpha - \beta \rho(t)^2)$
with $0 < \rho(0)^2 < \alpha / \beta$ coincides identically with `logisticOdeSol α β (ρ 0)`. -/
theorem lemma_ODE_solution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {ρ : ℝ → ℝ}
    (hρ0 : 0 < ρ 0 ^ 2 ∧ ρ 0 ^ 2 < α / β)
    (hode : ∀ t, HasDerivAt ρ (logisticDrift α β (ρ t)) t) :
    ∀ t, ρ t = logisticOdeSol α β (ρ 0) t := by
  intro t
  set A : ℝ := -(|t| + 1)
  set B : ℝ := |t| + 1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo A B := ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
  have ht_mem : t ∈ Set.Icc A B := by
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    exact ⟨by linarith, by linarith⟩
  have hρ_cont : Continuous ρ := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  have hsol_deriv : ∀ s, HasDerivAt (logisticOdeSol α β (ρ 0))
      (logisticDrift α β (logisticOdeSol α β (ρ 0) s)) s :=
    hasDerivAt_logisticOdeSol_of_sq_lt hα hβ hρ0.2
  have hsol_cont : Continuous (logisticOdeSol α β (ρ 0)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hsol_deriv s).continuousAt
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    hρ_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn
    hsol_cont.continuousOn
  set M : ℝ := max (max M₁ M₂) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hρ_mem : ∀ s ∈ Set.Ioo A B, ρ s ∈ Set.Icc (-M) M := by
    intro s hs
    have habs : |ρ s| ≤ M := by
      have h1 : |ρ s| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ s (Set.Ioo_subset_Icc_self hs)
      exact h1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
    exact abs_le.mp habs
  have hsol_mem : ∀ s ∈ Set.Ioo A B, logisticOdeSol α β (ρ 0) s ∈ Set.Icc (-M) M := by
    intro s hs
    have habs : |logisticOdeSol α β (ρ 0) s| ≤ M := by
      have h1 : |logisticOdeSol α β (ρ 0) s| ≤ M₂ := by
        simpa [Real.norm_eq_abs] using hM₂ s (Set.Ioo_subset_Icc_self hs)
      exact h1.trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
    exact abs_le.mp habs
  have heqOn := ODE_solution_unique_of_mem_Icc
    (v := fun _ ↦ logisticDrift α β)
    (s := fun _ ↦ Set.Icc (-M) M)
    (fun _ _ ↦ lipschitzOnWith_logisticDrift hα.le hβ.le hM)
    h0_mem
    hρ_cont.continuousOn (fun s _ ↦ hode s) hρ_mem
    hsol_cont.continuousOn (fun s _ ↦ hsol_deriv s) hsol_mem
    (logisticOdeSol_zero hα).symm
  exact heqOn ht_mem

/-- Forward uniqueness on $[0, \infty)$ for any initial value $\rho(0) \in \mathbb{R}$ when
$\alpha > 0$ and $\beta > 0$. -/
theorem logisticOdeSol_unique_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {ρ : ℝ → ℝ}
    (hode : ∀ t ≥ 0, HasDerivAt ρ (logisticDrift α β (ρ t)) t) :
    ∀ t ≥ 0, ρ t = logisticOdeSol α β (ρ 0) t := by
  intro t ht
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 t) :=
    fun s hs ↦ (hode s hs.1).continuousAt.continuousWithinAt
  have hsol_deriv : ∀ s ≥ 0, HasDerivAt (logisticOdeSol α β (ρ 0))
      (logisticDrift α β (logisticOdeSol α β (ρ 0) s)) s :=
    fun s hs ↦ hasDerivAt_logisticOdeSol hα hβ hs
  have hsol_cont : ContinuousOn (logisticOdeSol α β (ρ 0)) (Set.Icc 0 t) :=
    fun s hs ↦ (hsol_deriv s hs.1).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol_cont
  set M : ℝ := max (max M₁ M₂) 0
  have hM : 0 ≤ M := le_max_right _ _
  have heqOn := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ ↦ logisticDrift α β)
    (s := fun _ ↦ Set.Icc (-M) M)
    (fun _ _ ↦ lipschitzOnWith_logisticDrift hα.le hβ.le hM)
    hρ_cont
    (fun s hs ↦ (hode s hs.1).hasDerivWithinAt)
    (fun s hs ↦ abs_le.mp <|
      (by simpa [Real.norm_eq_abs] using hM₁ s (Set.Ico_subset_Icc_self hs) : |ρ s| ≤ M₁).trans
        ((le_max_left M₁ M₂).trans (le_max_left _ 0)))
    hsol_cont
    (fun s hs ↦ (hsol_deriv s hs.1).hasDerivWithinAt)
    (fun s hs ↦ abs_le.mp <|
      (by simpa [Real.norm_eq_abs] using hM₂ s (Set.Ico_subset_Icc_self hs) :
        |logisticOdeSol α β (ρ 0) s| ≤ M₂).trans
        ((le_max_right M₁ M₂).trans (le_max_left _ 0)))
    (logisticOdeSol_zero hα).symm
  exact heqOn ⟨ht, le_rfl⟩

/-! ### Bounds, Second Derivative, Lipschitz Stability, and Taylor Remainder -/

/-- Forward invariance of $[-1, 1]$: when $0 < \alpha \le \beta$, $|\rho_0| \le 1$, and $t \ge 0$,
we have $|\rho(t)| \le 1$. -/
theorem abs_logisticOdeSol_le_one {α β ρ₀ t : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hρ : |ρ₀| ≤ 1) (ht : 0 ≤ t) :
    |logisticOdeSol α β ρ₀ t| ≤ 1 := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hD : 0 < α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) :=
    logisticOdeSol_denom_pos hα hβ ht
  have hρsq : ρ₀ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ₀]
  have hexp_ge : 1 ≤ Real.exp (2 * α * t) := Real.one_le_exp (by positivity)
  have hsq : logisticOdeSol α β ρ₀ t ^ 2 ≤ 1 := by
    rw [logisticOdeSol_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hD.le,
      div_le_one hD]
    have hexp2 : Real.exp (α * t) ^ 2 = Real.exp (2 * α * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp2]
    have hrewrite : α + β * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) -
        α * ρ₀ ^ 2 * Real.exp (2 * α * t) =
        α * (1 - ρ₀ ^ 2) + (β - α) * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) := by ring
    have h1 : 0 ≤ α * (1 - ρ₀ ^ 2) := mul_nonneg hα.le (by linarith)
    have h2 : 0 ≤ (β - α) * ρ₀ ^ 2 * (Real.exp (2 * α * t) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg ρ₀)) (by linarith)
    linarith
  have habs_sq : |logisticOdeSol α β ρ₀ t| ^ 2 ≤ 1 ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (logisticOdeSol α β ρ₀ t)]

/-- Second derivative of the logistic ODE solution:
$\rho''(t) = \rho(t)(\alpha - 3\beta \rho(t)^2)(\alpha - \beta \rho(t)^2)$ for all $t \ge 0$. -/
theorem hasDerivAt_logisticOdeSol_deriv {α β ρ₀ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ logisticDrift α β (logisticOdeSol α β ρ₀ s))
      (logisticOdeSol α β ρ₀ t * (α - 3 * β * logisticOdeSol α β ρ₀ t ^ 2) *
        (α - β * logisticOdeSol α β ρ₀ t ^ 2)) t := by
  have hρ : HasDerivAt (logisticOdeSol α β ρ₀)
      (logisticDrift α β (logisticOdeSol α β ρ₀ t)) t :=
    hasDerivAt_logisticOdeSol hα hβ ht
  have hg : HasDerivAt (logisticDrift α β) (α - 3 * β * logisticOdeSol α β ρ₀ t ^ 2)
      (logisticOdeSol α β ρ₀ t) := by
    set y : ℝ := logisticOdeSol α β ρ₀ t
    have hx : HasDerivAt (fun x : ℝ ↦ x) 1 y := hasDerivAt_id y
    have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
      have hmul := hx.mul hx
      have hfun : ((fun x : ℝ ↦ x) * fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 2 := by
        funext x; simp [sq]
      rw [hfun] at hmul
      convert hmul using 1
      ring
    have hlin : HasDerivAt (fun x : ℝ ↦ α - β * x ^ 2) (-(β * (2 * y))) y := by
      have hsub := (hasDerivAt_const y α).sub (hx2.const_mul β)
      have hfun : ((fun _ : ℝ ↦ α) - fun x : ℝ ↦ β * x ^ 2) = fun x : ℝ ↦ α - β * x ^ 2 := rfl
      rw [hfun] at hsub
      convert hsub using 1
      ring
    have hmul := hx.mul hlin
    have hfun : ((fun x : ℝ ↦ x) * fun x : ℝ ↦ α - β * x ^ 2) = logisticDrift α β := rfl
    rw [hfun] at hmul
    convert hmul using 1
    ring
  have hcomp := hg.comp t hρ
  have hfun : logisticDrift α β ∘ logisticOdeSol α β ρ₀ =
      fun s ↦ logisticDrift α β (logisticOdeSol α β ρ₀ s) := rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  rw [logisticDrift_def]
  ring

/-- Uniform bound $|\rho''(t)| \le (\alpha + 3\beta)(\alpha + \beta)$ for $0 < \alpha \le \beta$,
$|\rho_0| \le 1$, and $t \ge 0$. -/
theorem abs_logisticOdeSol_second_deriv_le {α β ρ₀ t : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hρ : |ρ₀| ≤ 1) (ht : 0 ≤ t) :
    |logisticOdeSol α β ρ₀ t * (α - 3 * β * logisticOdeSol α β ρ₀ t ^ 2) *
      (α - β * logisticOdeSol α β ρ₀ t ^ 2)| ≤ (α + 3 * β) * (α + β) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set y : ℝ := logisticOdeSol α β ρ₀ t
  have hy : |y| ≤ 1 := abs_logisticOdeSol_le_one hα hαβ hρ ht
  have hy2 : y ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  have h1 : |α - 3 * β * y ^ 2| ≤ α + 3 * β := by
    calc |α - 3 * β * y ^ 2|
        ≤ |α| + |3 * β * y ^ 2| := abs_sub _ _
      _ = α + 3 * β * y ^ 2 := by
          rw [abs_of_pos hα, abs_of_nonneg (by positivity)]
      _ ≤ α + 3 * β := by nlinarith
  have h2 : |α - β * y ^ 2| ≤ α + β := by
    calc |α - β * y ^ 2|
        ≤ |α| + |β * y ^ 2| := abs_sub _ _
      _ = α + β * y ^ 2 := by
          rw [abs_of_pos hα, abs_of_nonneg (by positivity)]
      _ ≤ α + β := by nlinarith
  rw [abs_mul, abs_mul]
  calc |y| * |α - 3 * β * y ^ 2| * |α - β * y ^ 2|
      ≤ 1 * (α + 3 * β) * (α + β) := by
        refine mul_le_mul (mul_le_mul hy h1 (abs_nonneg _) zero_le_one) h2
          (abs_nonneg _) (by positivity)
    _ = (α + 3 * β) * (α + β) := by ring

/-- Second-order Taylor bound for `logisticOdeSol`: for $0 < \alpha \le \beta$, $|\rho_0| \le 1$,
$t \ge 0$, and $h \ge 0$,
$|\rho(t + h) - \rho(t) - h g(\rho(t))| \le \frac{(\alpha + 3\beta)(\alpha + \beta)}{2} h^2$. -/
theorem abs_logisticOdeSol_taylor_sub_le {α β ρ₀ t h : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hρ : |ρ₀| ≤ 1) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    |logisticOdeSol α β ρ₀ (t + h) - logisticOdeSol α β ρ₀ t -
      h * logisticDrift α β (logisticOdeSol α β ρ₀ t)| ≤
      ((α + 3 * β) * (α + β) / 2) * h ^ 2 := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set f : ℝ → ℝ := logisticOdeSol α β ρ₀
  set f' : ℝ → ℝ := fun s ↦ logisticDrift α β (f s)
  set M : ℝ := (α + 3 * β) * (α + β)
  have hM : 0 ≤ M := by positivity
  set R : ℝ → ℝ := fun s ↦ f s - f t - (s - t) * f' t
  have hR_deriv : ∀ s ≥ 0, HasDerivAt R (f' s - f' t) s := by
    intro s hs
    have h1 : HasDerivAt f (f' s) s := hasDerivAt_logisticOdeSol hα hβ hs
    have h2 : HasDerivAt (fun u ↦ (u - t) * f' t) (f' t) s := by
      simpa using ((hasDerivAt_id s).sub_const t).mul_const (f' t)
    exact (h1.sub_const (f t)).sub h2
  have hf'_bound : ∀ s ∈ Set.Icc t (t + h), |f' s - f' t| ≤ M * (s - t) := by
    intro s hs
    have hcont : ContinuousOn f' (Set.Icc t s) := fun u hu ↦
      (hasDerivAt_logisticOdeSol_deriv hα hβ (ht.trans hu.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ico t s,
        HasDerivWithinAt f'
          (f u * (α - 3 * β * f u ^ 2) * (α - β * f u ^ 2)) (Set.Ici u) u :=
      fun u hu ↦ (hasDerivAt_logisticOdeSol_deriv hα hβ (ht.trans hu.1)).hasDerivWithinAt
    have hbd : ∀ u ∈ Set.Ico t s,
        ‖f u * (α - 3 * β * f u ^ 2) * (α - β * f u ^ 2)‖ ≤ M := fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact abs_logisticOdeSol_second_deriv_le hα hαβ hρ (ht.trans hu.1)
    simpa [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbd s ⟨hs.1, le_rfl⟩
  set B : ℝ → ℝ := fun s ↦ (M / 2) * (s - t) ^ 2
  have hB : ∀ s, HasDerivAt B (M * (s - t)) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ u - t) 1 s := (hasDerivAt_id s).sub_const t
    have hsq : HasDerivAt (fun u : ℝ ↦ (u - t) ^ 2) (2 * (s - t)) s := by
      have hmul := hlin.mul hlin
      have hfun : ((fun u : ℝ ↦ u - t) * fun u : ℝ ↦ u - t) = fun u : ℝ ↦ (u - t) ^ 2 := by
        funext u; simp [sq]
      rw [hfun] at hmul
      convert hmul using 1
      ring
    convert hsq.const_mul (M / 2) using 1
    ring
  have hR_cont : ContinuousOn R (Set.Icc t (t + h)) := fun s hs ↦
    (hR_deriv s (ht.trans hs.1)).continuousAt.continuousWithinAt
  have hR_right : ∀ s ∈ Set.Ico t (t + h), HasDerivWithinAt R (f' s - f' t) (Set.Ici s) s :=
    fun s hs ↦ (hR_deriv s (ht.trans hs.1)).hasDerivWithinAt
  have hR0 : ‖R t‖ ≤ B t := by
    simp [R, B]
  have hR_le : ∀ s ∈ Set.Icc t (t + h), ‖R s‖ ≤ B s :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hR_cont hR_right hR0 hB
      fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hf'_bound s (Set.Ico_subset_Icc_self hs)
  simpa [R, B, Real.norm_eq_abs, add_sub_cancel_left] using
    hR_le (t + h) ⟨by linarith, le_rfl⟩

/-- Time-Lipschitz bound for `logisticOdeSol`: for $0 < \alpha \le \beta$, $|\rho_0| \le 1$, and
$t_1, t_2 \ge 0$, $|\rho(t_1) - \rho(t_2)| \le (\alpha + \beta) |t_1 - t_2|$. -/
theorem abs_logisticOdeSol_sub_le {α β ρ₀ t₁ t₂ : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hρ : |ρ₀| ≤ 1) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |logisticOdeSol α β ρ₀ t₁ - logisticOdeSol α β ρ₀ t₂| ≤ (α + β) * |t₁ - t₂| := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |logisticOdeSol α β ρ₀ b - logisticOdeSol α β ρ₀ a| ≤ (α + β) * (b - a) := by
    intro a b ha hab
    have hcont : ContinuousOn (logisticOdeSol α β ρ₀) (Set.Icc a b) := fun s hs ↦
      (hasDerivAt_logisticOdeSol hα hβ (ha.trans hs.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ico a b,
        HasDerivWithinAt (logisticOdeSol α β ρ₀)
          (logisticDrift α β (logisticOdeSol α β ρ₀ s)) (Set.Ici s) s :=
      fun s hs ↦ (hasDerivAt_logisticOdeSol hα hβ (ha.trans hs.1)).hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Ico a b,
        ‖logisticDrift α β (logisticOdeSol α β ρ₀ s)‖ ≤ α + β := by
      intro s hs
      set y : ℝ := logisticOdeSol α β ρ₀ s
      have hy : |y| ≤ 1 := abs_logisticOdeSol_le_one hα hαβ hρ (ha.trans hs.1)
      have hy2 : y ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y]
      rw [Real.norm_eq_abs, logisticDrift_def, abs_mul]
      have hfac : |α - β * y ^ 2| ≤ α + β := by
        calc |α - β * y ^ 2|
            ≤ |α| + |β * y ^ 2| := abs_sub _ _
          _ = α + β * y ^ 2 := by rw [abs_of_pos hα, abs_of_nonneg (by positivity)]
          _ ≤ α + β := by nlinarith
      calc |y| * |α - β * y ^ 2|
          ≤ 1 * (α + β) := mul_le_mul hy hfac (abs_nonneg _) zero_le_one
        _ = α + β := one_mul _
    simpa [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbd b ⟨hab, le_rfl⟩
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_sub_comm (logisticOdeSol α β ρ₀ t₁), abs_sub_comm t₁,
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hstep ht₁ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hstep ht₂ hle

/-! ### Critical-Window Deterministic Approximation and Section 4 Transformation Inversion -/

/-- Deterministic approximation used in `thm:critical`: replacing $e^{2\alpha(t+\eta)} - 1$ by
$e^{2\alpha(t+\eta)}$ in the denominator of `logisticOdeSol` incurs an error at most
$\frac{1}{2}\sqrt{\beta / \alpha}\,\rho_0^2$. -/
theorem abs_logisticOdeSol_sub_criticalApprox_le {α β ρ₀ t η : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : 0 ≤ t + η) :
    |logisticOdeSol α β ρ₀ (t + η) -
      (Real.sqrt α * (Real.exp (α * t) * ρ₀) * Real.exp (α * η) /
        Real.sqrt (α + β * (Real.exp (α * t) * ρ₀) ^ 2 * Real.exp (2 * α * η)))| ≤
      Real.sqrt (β / α) / 2 * ρ₀ ^ 2 := by
  set E : ℝ := Real.exp (α * (t + η))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_split : Real.exp (α * t) * ρ₀ * Real.exp (α * η) = ρ₀ * E := by
    have hexp : Real.exp (α * t) * Real.exp (α * η) = E := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (α * t) * ρ₀ * Real.exp (α * η)
        = ρ₀ * (Real.exp (α * t) * Real.exp (α * η)) := by ring
      _ = ρ₀ * E := by rw [hexp]
  have hE2_split : β * (Real.exp (α * t) * ρ₀) ^ 2 * Real.exp (2 * α * η) =
      β * ρ₀ ^ 2 * Real.exp (2 * α * (t + η)) := by
    have hexp : Real.exp (α * t) ^ 2 * Real.exp (2 * α * η) =
        Real.exp (2 * α * (t + η)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    calc β * (Real.exp (α * t) * ρ₀) ^ 2 * Real.exp (2 * α * η)
        = β * ρ₀ ^ 2 * (Real.exp (α * t) ^ 2 * Real.exp (2 * α * η)) := by ring
      _ = β * ρ₀ ^ 2 * Real.exp (2 * α * (t + η)) := by rw [hexp]
  set D₁ : ℝ := α + β * ρ₀ ^ 2 * (Real.exp (2 * α * (t + η)) - 1)
  set D₂ : ℝ := α + β * ρ₀ ^ 2 * Real.exp (2 * α * (t + η))
  have hD₁ : 0 < D₁ := logisticOdeSol_denom_pos hα hβ hsum
  have hD₂ : 0 < D₂ := by
    have : 0 ≤ β * ρ₀ ^ 2 * Real.exp (2 * α * (t + η)) := by positivity
    linarith
  have hD₁_ge_α : α ≤ D₁ := by
    have h1 : 1 ≤ Real.exp (2 * α * (t + η)) := Real.one_le_exp (by positivity)
    have : 0 ≤ β * ρ₀ ^ 2 * (Real.exp (2 * α * (t + η)) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hD₂_ge_D₁ : D₁ ≤ D₂ := by
    have : D₂ - D₁ = β * ρ₀ ^ 2 := by simp only [D₁, D₂]; ring
    linarith [show 0 ≤ β * ρ₀ ^ 2 by positivity]
  have hD₂_diff : D₂ - D₁ = β * ρ₀ ^ 2 := by simp only [D₁, D₂]; ring
  have hnum_eq : Real.sqrt α * (Real.exp (α * t) * ρ₀) * Real.exp (α * η) =
      Real.sqrt α * ρ₀ * E := by
    calc Real.sqrt α * (Real.exp (α * t) * ρ₀) * Real.exp (α * η)
        = Real.sqrt α * (Real.exp (α * t) * ρ₀ * Real.exp (α * η)) := by ring
      _ = Real.sqrt α * (ρ₀ * E) := by rw [hE_split]
      _ = Real.sqrt α * ρ₀ * E := by ring
  rw [logisticOdeSol_def, hnum_eq, hE2_split]
  change |Real.sqrt α * ρ₀ * E / Real.sqrt D₁ - Real.sqrt α * ρ₀ * E / Real.sqrt D₂| ≤ _
  have hs1 : 0 < Real.sqrt D₁ := Real.sqrt_pos.mpr hD₁
  have hs2 : 0 < Real.sqrt D₂ := Real.sqrt_pos.mpr hD₂
  have hsum_pos : 0 < Real.sqrt D₁ + Real.sqrt D₂ := by positivity
  have hdiff_id : Real.sqrt α * ρ₀ * E / Real.sqrt D₁ - Real.sqrt α * ρ₀ * E / Real.sqrt D₂ =
      Real.sqrt α * ρ₀ * E * (β * ρ₀ ^ 2) /
        (Real.sqrt D₁ * Real.sqrt D₂ * (Real.sqrt D₁ + Real.sqrt D₂)) := by
    have hsqdiff : Real.sqrt D₂ ^ 2 - Real.sqrt D₁ ^ 2 = β * ρ₀ ^ 2 := by
      rw [Real.sq_sqrt hD₂.le, Real.sq_sqrt hD₁.le, hD₂_diff]
    have hmul : (Real.sqrt D₂ - Real.sqrt D₁) * (Real.sqrt D₁ + Real.sqrt D₂) = β * ρ₀ ^ 2 := by
      linarith [show (Real.sqrt D₂ - Real.sqrt D₁) * (Real.sqrt D₁ + Real.sqrt D₂) =
        Real.sqrt D₂ ^ 2 - Real.sqrt D₁ ^ 2 by ring]
    field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
    rw [mul_assoc, hmul]
    ring
  have hden_pos : 0 < Real.sqrt D₁ * Real.sqrt D₂ * (Real.sqrt D₁ + Real.sqrt D₂) := by positivity
  have hnum_abs : |Real.sqrt α * ρ₀ * E * (β * ρ₀ ^ 2)| =
      Real.sqrt α * |ρ₀| * E * (β * ρ₀ ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hα), abs_of_pos hE_pos,
      abs_of_nonneg (show 0 ≤ β * ρ₀ ^ 2 by positivity)]
  rw [hdiff_id, abs_div, abs_of_pos hden_pos, hnum_abs]
  have hE_sq : E ^ 2 = Real.exp (2 * α * (t + η)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hρE_le : |ρ₀| * E ≤ Real.sqrt (D₂ / β) := by
    have hsq_le : (|ρ₀| * E) ^ 2 ≤ D₂ / β := by
      rw [mul_pow, sq_abs, hE_sq, le_div_iff₀ hβ]
      simp only [D₂]
      linarith
    calc |ρ₀| * E = Real.sqrt ((|ρ₀| * E) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (D₂ / β) := Real.sqrt_le_sqrt hsq_le
  have hden_ge : 2 * Real.sqrt α * Real.sqrt D₂ * Real.sqrt D₁ ≤
      Real.sqrt D₁ * Real.sqrt D₂ * (Real.sqrt D₁ + Real.sqrt D₂) := by
    have h1 : Real.sqrt α ≤ Real.sqrt D₁ := Real.sqrt_le_sqrt hD₁_ge_α
    have h2 : Real.sqrt α ≤ Real.sqrt D₂ := Real.sqrt_le_sqrt (hD₁_ge_α.trans hD₂_ge_D₁)
    have hsum : 2 * Real.sqrt α ≤ Real.sqrt D₁ + Real.sqrt D₂ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_pos hs1 hs2).le
    linarith
  have hden_ge2 : 2 * α * Real.sqrt D₂ ≤
      Real.sqrt D₁ * Real.sqrt D₂ * (Real.sqrt D₁ + Real.sqrt D₂) := by
    have h1 : Real.sqrt α ≤ Real.sqrt D₁ := Real.sqrt_le_sqrt hD₁_ge_α
    have h2 : 2 * α * Real.sqrt D₂ ≤ 2 * Real.sqrt α * Real.sqrt D₂ * Real.sqrt D₁ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.sqrt α * Real.sqrt D₂ by
        positivity)
      have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
      calc 2 * α * Real.sqrt D₂ = 2 * (Real.sqrt α * Real.sqrt α) * Real.sqrt D₂ := by rw [hsq]
        _ = 2 * Real.sqrt α * Real.sqrt D₂ * Real.sqrt α := by ring
        _ ≤ 2 * Real.sqrt α * Real.sqrt D₂ * Real.sqrt D₁ := hmul
    exact h2.trans hden_ge
  have hnum_le : Real.sqrt α * |ρ₀| * E * (β * ρ₀ ^ 2) ≤
      Real.sqrt α * Real.sqrt (D₂ / β) * (β * ρ₀ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hρE_le (Real.sqrt_pos.mpr hα).le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ β * ρ₀ ^ 2 by positivity)
    linarith [show Real.sqrt α * |ρ₀| * E * (β * ρ₀ ^ 2) =
      Real.sqrt α * (|ρ₀| * E) * (β * ρ₀ ^ 2) by ring]
  have hnum_eq2 : Real.sqrt α * Real.sqrt (D₂ / β) * (β * ρ₀ ^ 2) =
      Real.sqrt α * Real.sqrt β * Real.sqrt D₂ * ρ₀ ^ 2 := by
    rw [Real.sqrt_div hD₂.le]
    have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    field_simp [hsβ]
    rw [hsqβ]
  calc Real.sqrt α * |ρ₀| * E * (β * ρ₀ ^ 2) /
        (Real.sqrt D₁ * Real.sqrt D₂ * (Real.sqrt D₁ + Real.sqrt D₂))
      ≤ Real.sqrt α * Real.sqrt β * Real.sqrt D₂ * ρ₀ ^ 2 / (2 * α * Real.sqrt D₂) := by
        rw [← hnum_eq2]
        exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge2
    _ = Real.sqrt (β / α) / 2 * ρ₀ ^ 2 := by
        rw [Real.sqrt_div hβ.le]
        have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
        field_simp [hsα, hs2.ne']
        rw [hsqα]
        ring

/-- Algebraic identity connecting the critical-window ODE limit to `criticalLimit θ δ η g` via
$v = 1 / \rho_*$ (`thm:critical`). -/
theorem criticalApprox_eq_criticalLimit {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (η g : ℝ) :
    Real.sqrt (alpha θ δ) * (g / rhoStar θ δ) * Real.exp (alpha θ δ * η) /
      Real.sqrt (alpha θ δ + beta θ δ * (g / rhoStar θ δ) ^ 2 *
        Real.exp (2 * alpha θ δ * η)) =
      criticalLimit θ δ η g := by
  have hα : 0 < alpha θ δ := alpha_pos hδ hδ2
  have hβ : 0 < beta θ δ := beta_pos hθ hδ
  have hρ : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  have hρsq : rhoStar θ δ ^ 2 = alpha θ δ / beta θ δ := rhoStar_sq hθ hδ hδ2.le
  have hα_eq : alpha θ δ = beta θ δ * rhoStar θ δ ^ 2 := by
    rw [hρsq]
    field_simp [hβ.ne']
  have hden_pos : 0 < rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * g ^ 2 := by
    have : 0 ≤ Real.exp (2 * alpha θ δ * η) * g ^ 2 := by positivity
    have : 0 < rhoStar θ δ ^ 4 := by positivity
    linarith
  have hrad_eq : alpha θ δ + beta θ δ * (g / rhoStar θ δ) ^ 2 * Real.exp (2 * alpha θ δ * η) =
      (beta θ δ / rhoStar θ δ ^ 2) *
        (rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * g ^ 2) := by
    rw [hα_eq]
    field_simp [hρ.ne']
  rw [criticalLimit_def, hrad_eq, Real.sqrt_mul (by positivity),
    Real.sqrt_div hβ.le, Real.sqrt_sq hρ.le, hα_eq,
    Real.sqrt_mul hβ.le, Real.sqrt_sq hρ.le]
  have hsβ : Real.sqrt (beta θ δ) ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsden : Real.sqrt (rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * g ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hden_pos).ne'
  field_simp [hρ.ne', hsβ, hsden]

/-- Strict bound $|\mathrm{criticalLimit}(\theta, \delta, 0, g)| < \rho_*(\theta, \delta)$ for
all $g \in \mathbb{R}$. -/
theorem abs_criticalLimit_zero_lt_rhoStar {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (g : ℝ) :
    |criticalLimit θ δ 0 g| < rhoStar θ δ := by
  have hρ : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  have hden_pos : 0 < rhoStar θ δ ^ 4 + g ^ 2 := by
    have : 0 < rhoStar θ δ ^ 4 := by positivity
    nlinarith [sq_nonneg g]
  rw [criticalLimit_def, mul_zero, mul_zero, Real.exp_zero, mul_one, one_mul,
    abs_div, abs_mul, abs_of_pos hρ, abs_of_pos (Real.sqrt_pos.mpr hden_pos),
    div_lt_iff₀ (Real.sqrt_pos.mpr hden_pos)]
  have hlt : |g| < Real.sqrt (rhoStar θ δ ^ 4 + g ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg g) (by linarith [show 0 < rhoStar θ δ ^ 4 by positivity])
  nlinarith

/-- Exact inversion of the Section 4 QQ-plot transformation $T(\hat\rho, \rho_*)$ on the critical
limiting profile at $\eta = 0$: `criticalTransform (criticalLimit θ δ 0 g) (rhoStar θ δ) = g`. -/
theorem criticalTransform_criticalLimit_zero {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) (g : ℝ) :
    criticalTransform (criticalLimit θ δ 0 g) (rhoStar θ δ) = g := by
  have hρ : 0 < rhoStar θ δ := rhoStar_pos hθ hδ hδ2
  set r : ℝ := rhoStar θ δ
  set D : ℝ := r ^ 4 + g ^ 2
  have hD : 0 < D := by
    have : 0 < r ^ 4 := by positivity
    nlinarith [sq_nonneg g]
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hcrit : criticalLimit θ δ 0 g = r * g / Real.sqrt D := by
    rw [criticalLimit_def, mul_zero, mul_zero, Real.exp_zero, mul_one, one_mul]
  have hsub : r ^ 2 - (r * g / Real.sqrt D) ^ 2 = r ^ 6 / D := by
    rw [div_pow, mul_pow, Real.sq_sqrt hD.le]
    field_simp [hD.ne']
    simp only [D]
    ring
  have hsqrt_sub : Real.sqrt (r ^ 2 - (r * g / Real.sqrt D) ^ 2) = r ^ 3 / Real.sqrt D := by
    rw [hsub, Real.sqrt_div (by positivity), show r ^ 6 = (r ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [criticalTransform_def, hcrit, hsqrt_sub]
  field_simp [hρ.ne', hsD.ne']

end Papers.arxiv_2607_23914
