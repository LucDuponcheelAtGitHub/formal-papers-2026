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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance

/-!
# Definitions and Exact Algebraic Recursions for Online PCA

Core mathematical objects for Apratim Dey, *The Phase Transition in Online PCA Depends on
$n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `spikedCov`: Johnstone rank-one spiked covariance matrix $\Sigma = \theta^2 v_0 v_0^\top + I_d$
  using `Matrix.spikedCovariance`.
* `alpha`, `beta`, `gammaStar`, `rhoStar`, `gammaBBP`, `criticalLimit`, `criticalTransform`:
  drift parameters, critical threshold $\gamma_*$, limiting overlap $\rho_*$, BBP threshold,
  critical limiting profile, and Section 4 QQ-plot transformation.
* `ojaStep`, `ojaIterate`, `ojaUnnormIterate`, `ojaOverlap`: ordinary Oja's algorithm and its
  signed overlap $\rho_k = \langle \hat v_k, v_0 \rangle$, with exact one-step overlap recursion.
* `sphericalGradLoss`, `sphericalOjaStep`, `sphericalOjaIterate`, `sphericalOjaOverlap`:
  spherical-gradient Oja variant and its exact overlap recursion.

## Source correspondence

* `sections/intro.tex` (`eqn:oja_main_recursion`), `sections/main_results.tex`
  (`eq:recursion_rho`, `eqn:recursion_ABC`, `eqn:rho_gamma_crit_defns`, `eqn:gamma_BBP_def`),
  `sections/empirics.tex` (transformation $T$), `sections/BAGJ.tex` (`eqn:spherical_oja`),
  `sections/proofs.tex` (spherical overlap recursion).

## Formalization Notes

None in the definitions of this module.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_23914

/-! ### Spiked Covariance and Model Parameters -/

/-- The Johnstone rank-one spiked covariance matrix $\Sigma = \theta^2 v_0 v_0^\top + I_d$. -/
noncomputable def spikedCov {d : ℕ} (θ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.spikedCovariance 1 (θ ^ 2) v₀.ofLp

theorem spikedCov_def {d : ℕ} (θ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    spikedCov θ v₀ = Matrix.spikedCovariance 1 (θ ^ 2) v₀.ofLp := by rfl

/-- The linear drift coefficient $\alpha = \delta(\theta^2 - \delta / 2)$. -/
noncomputable def alpha (θ δ : ℝ) : ℝ := δ * (θ ^ 2 - δ / 2)

theorem alpha_def (θ δ : ℝ) : alpha θ δ = δ * (θ ^ 2 - δ / 2) := by rfl

/-- The cubic drift coefficient $\beta = \delta \theta^2 (1 + \delta / 2)$. -/
noncomputable def beta (θ δ : ℝ) : ℝ := δ * θ ^ 2 * (1 + δ / 2)

theorem beta_def (θ δ : ℝ) : beta θ δ = δ * θ ^ 2 * (1 + δ / 2) := by rfl

/-- The critical phase-transition threshold $\gamma_*(\theta, \delta) = 1 / (2\alpha)$. -/
noncomputable def gammaStar (θ δ : ℝ) : ℝ := 1 / (2 * alpha θ δ)

theorem gammaStar_def (θ δ : ℝ) : gammaStar θ δ = 1 / (2 * alpha θ δ) := by rfl

/-- The limiting stable overlap $\rho_*(\theta, \delta) = \sqrt{\alpha / \beta}$. -/
noncomputable def rhoStar (θ δ : ℝ) : ℝ := Real.sqrt (alpha θ δ / beta θ δ)

theorem rhoStar_def (θ δ : ℝ) : rhoStar θ δ = Real.sqrt (alpha θ δ / beta θ δ) := by rfl

/-- The BBP inverse aspect-ratio threshold $\gamma_{\mathrm{BBP}}(\theta) = 1 / \theta^4$. -/
noncomputable def gammaBBP (θ : ℝ) : ℝ := 1 / θ ^ 4

theorem gammaBBP_def (θ : ℝ) : gammaBBP θ = 1 / θ ^ 4 := by rfl

/-- The signed critical limiting overlap profile
$g \mapsto \rho_* e^{\alpha\eta} g / \sqrt{\rho_*^4 + e^{2\alpha\eta} g^2}$. -/
noncomputable def criticalLimit (θ δ η g : ℝ) : ℝ :=
  rhoStar θ δ * Real.exp (alpha θ δ * η) * g /
    Real.sqrt (rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * g ^ 2)

theorem criticalLimit_def (θ δ η g : ℝ) :
    criticalLimit θ δ η g =
      rhoStar θ δ * Real.exp (alpha θ δ * η) * g /
        Real.sqrt (rhoStar θ δ ^ 4 + Real.exp (2 * alpha θ δ * η) * g ^ 2) := by rfl

/-- The Section 4 overlap transformation
$T(\hat\rho, \rho) = \hat\rho \rho^2 / \sqrt{\rho^2 - \hat\rho^2}$. -/
noncomputable def criticalTransform (ρhat ρ : ℝ) : ℝ :=
  ρhat * ρ ^ 2 / Real.sqrt (ρ ^ 2 - ρhat ^ 2)

theorem criticalTransform_def (ρhat ρ : ℝ) :
    criticalTransform ρhat ρ = ρhat * ρ ^ 2 / Real.sqrt (ρ ^ 2 - ρhat ^ 2) := by rfl

/-- Positivity of `spikedCov θ v₀`. -/
theorem posSemidef_spikedCov {d : ℕ} (θ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    (spikedCov θ v₀).PosSemidef := by
  rw [spikedCov_def]
  refine Matrix.posSemidef_spikedCovariance (by norm_num) ?_
  positivity

/-- Positivity of `alpha θ δ` when $\delta \in (0, 2\theta^2)$. -/
theorem alpha_pos {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) : 0 < alpha θ δ := by
  rw [alpha_def]
  exact mul_pos hδ (by linarith)

/-- Negativity of `alpha θ δ` when $\delta > 2\theta^2$ and $\delta > 0$. -/
theorem alpha_neg {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : 2 * θ ^ 2 < δ) : alpha θ δ < 0 := by
  rw [alpha_def]
  exact mul_neg_of_pos_of_neg hδ (by linarith)

/-- Positivity of `beta θ δ` when $\theta > 0$ and $\delta > 0$. -/
theorem beta_pos {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) : 0 < beta θ δ := by
  rw [beta_def]
  positivity

/-- Equivalent formula $\gamma_*(\theta, \delta) = (\delta(2\theta^2 - \delta))^{-1}$. -/
theorem gammaStar_eq_inv (θ δ : ℝ) : gammaStar θ δ = 1 / (δ * (2 * θ ^ 2 - δ)) := by
  rw [gammaStar_def, alpha_def]
  ring_nf

/-- Positivity of `gammaStar θ δ` when $\delta \in (0, 2\theta^2)$. -/
theorem gammaStar_pos {θ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) : 0 < gammaStar θ δ := by
  rw [gammaStar_def]
  exact one_div_pos.mpr (mul_pos two_pos (alpha_pos hδ hδ2))

/-- Identity $2 \alpha \gamma_* = 1$ whenever $\alpha \neq 0$. -/
theorem two_mul_alpha_mul_gammaStar {θ δ : ℝ} (hα : alpha θ δ ≠ 0) :
    2 * alpha θ δ * gammaStar θ δ = 1 := by
  rw [gammaStar_def, mul_one_div_cancel (mul_ne_zero two_ne_zero hα)]

/-- Equivalent formula for $\rho_*(\theta, \delta)$ with $\delta$ cancelled when $\delta \neq 0$. -/
theorem rhoStar_eq_sqrt {θ δ : ℝ} (hδ : δ ≠ 0) :
    rhoStar θ δ = Real.sqrt ((θ ^ 2 - δ / 2) / (θ ^ 2 * (1 + δ / 2))) := by
  rw [rhoStar_def, alpha_def, beta_def]
  congr 1
  field_simp [hδ]

/-- Squared limiting overlap $\rho_*^2 = \alpha / \beta$. -/
theorem rhoStar_sq {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ ≤ 2 * θ ^ 2) :
    rhoStar θ δ ^ 2 = alpha θ δ / beta θ δ := by
  rw [rhoStar_def]
  refine Real.sq_sqrt (div_nonneg ?_ (beta_pos hθ hδ).le)
  rw [alpha_def]
  exact mul_nonneg hδ.le (by linarith)

/-- Positivity of `rhoStar θ δ` when $\theta > 0$ and $0 < \delta < 2\theta^2$. -/
theorem rhoStar_pos {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) :
    0 < rhoStar θ δ := by
  rw [rhoStar_def]
  exact Real.sqrt_pos.mpr (div_pos (alpha_pos hδ hδ2) (beta_pos hθ hδ))

/-- Strict upper bound $\rho_*(\theta, \delta) < 1$ whenever $\theta > 0$ and $\delta > 0$. -/
theorem rhoStar_lt_one {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) : rhoStar θ δ < 1 := by
  rw [rhoStar_def, Real.sqrt_lt' one_pos, one_pow, div_lt_one (beta_pos hθ hδ)]
  rw [alpha_def, beta_def]
  have h1 : 0 < δ * θ ^ 2 * (δ / 2) := by positivity
  have h2 : 0 < δ * (δ / 2) := by positivity
  linarith

/-- Key algebraic cancellation $(1 + \gamma_* \delta^2 (\theta^2 + 1)) \rho_*^2 = 1$
used in the critical phase proof. -/
theorem variance_mul_rhoStar_sq {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) :
    (1 + gammaStar θ δ * δ ^ 2 * (θ ^ 2 + 1)) * rhoStar θ δ ^ 2 = 1 := by
  rw [rhoStar_sq hθ hδ hδ2.le, gammaStar_def, alpha_def, beta_def]
  have h1 : θ ^ 2 - δ / 2 ≠ 0 := by linarith
  have h2 : 1 + δ / 2 ≠ 0 := by linarith
  have h3 : θ ≠ 0 := hθ.ne'
  have h4 : δ ≠ 0 := hδ.ne'
  field_simp [h1, h2, h3, h4]
  ring

/-- Absolute-value form of `criticalLimit` expressed via $\gamma_*$. -/
theorem abs_criticalLimit_eq_gammaStar {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    (η g : ℝ) :
    |criticalLimit θ δ η g| =
      rhoStar θ δ * |g| * Real.exp (η / (2 * gammaStar θ δ)) /
        Real.sqrt (rhoStar θ δ ^ 4 + g ^ 2 * Real.exp (η / gammaStar θ δ)) := by
  have hα : alpha θ δ ≠ 0 := (alpha_pos hδ hδ2).ne'
  have h1 : η / (2 * gammaStar θ δ) = alpha θ δ * η := by
    rw [gammaStar_def]
    field_simp [hα]
  have h2 : η / gammaStar θ δ = 2 * alpha θ δ * η := by
    rw [gammaStar_def]
    field_simp [hα]
  rw [criticalLimit_def, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_mul,
    abs_of_pos (rhoStar_pos hθ hδ hδ2), abs_of_pos (Real.exp_pos _), h1, h2]
  ring_nf

/-! ### Normalization Helper and Oja Algorithms -/

/-- Normalize a nonzero vector to the unit sphere, keeping `fallback` if the vector is zero. -/
noncomputable def normalizeOrKeep {d : ℕ}
    (fallback : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (w : EuclideanSpace ℝ (Fin d)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  if hw : w = 0 then fallback
  else ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

theorem normalizeOrKeep_of_ne_zero {d : ℕ}
    (fallback : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    (normalizeOrKeep fallback w : EuclideanSpace ℝ (Fin d)) = ‖w‖⁻¹ • w := by
  simp [normalizeOrKeep, hw]

/-- Measurability of `normalizeOrKeep` in both arguments. -/
theorem measurable_normalizeOrKeep {d : ℕ} :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ normalizeOrKeep p.1 p.2 := by
  refine Measurable.subtype_mk ?_
  have hset : MeasurableSet {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) | p.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have h1 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ (p.1 : EuclideanSpace ℝ (Fin d)) :=
    continuous_subtype_val.measurable.comp measurable_fst
  have h2 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖⁻¹ • p.2 :=
    (measurable_norm.comp measurable_snd).inv.smul measurable_snd
  have hfun : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦
      if p.2 = 0 then (p.1 : EuclideanSpace ℝ (Fin d)) else ‖p.2‖⁻¹ • p.2 :=
    Measurable.ite hset h1 h2
  have heq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦
      if p.2 = 0 then (p.1 : EuclideanSpace ℝ (Fin d)) else ‖p.2‖⁻¹ • p.2) =
      fun p ↦ (normalizeOrKeep p.1 p.2 : EuclideanSpace ℝ (Fin d)) := by
    funext p
    by_cases hp : p.2 = 0 <;> simp [normalizeOrKeep, hp]
  exact heq ▸ hfun

/-- One unnormalized step of ordinary Oja's algorithm:
$\tilde v_k = v + (\delta / d) \langle X, v \rangle X$. -/
noncomputable def ojaUnnormStep {d : ℕ} (δ : ℝ) (v X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v + (δ / (d : ℝ)) • (⟪X, v⟫ • X)

theorem ojaUnnormStep_def {d : ℕ} (δ : ℝ) (v X : EuclideanSpace ℝ (Fin d)) :
    ojaUnnormStep δ v X = v + (δ / (d : ℝ)) • (⟪X, v⟫ • X) := by rfl

/-- Exact squared norm of an unnormalized ordinary Oja step from a unit vector $v$. -/
theorem norm_sq_ojaUnnormStep {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    ‖ojaUnnormStep δ v X‖ ^ 2 =
      1 + 2 * (δ / (d : ℝ)) * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
        (δ / (d : ℝ)) ^ 2 * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * ‖X‖ ^ 2 := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [ojaUnnormStep_def, norm_add_sq_real, hv, one_pow, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_right, inner_smul_right]
  have hsq : (|δ / (d : ℝ)| * (|⟪X, (v : EuclideanSpace ℝ (Fin d))⟫| * ‖X‖)) ^ 2 =
      (δ / (d : ℝ)) ^ 2 * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * ‖X‖ ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [hsq, real_inner_comm (v : EuclideanSpace ℝ (Fin d)) X]
  ring

/-- For $\delta \ge 0$ and $v \in \mathbb{S}^{d-1}$, the unnormalized Oja step has norm $\ge 1$. -/
theorem one_le_norm_ojaUnnormStep {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    1 ≤ ‖ojaUnnormStep δ v X‖ := by
  have hsq : 1 ≤ ‖ojaUnnormStep δ v X‖ ^ 2 := by
    rw [norm_sq_ojaUnnormStep]
    have h1 : 0 ≤ 2 * (δ / (d : ℝ)) * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 := by positivity
    have h2 : 0 ≤ (δ / (d : ℝ)) ^ 2 * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * ‖X‖ ^ 2 := by
      positivity
    linarith
  nlinarith [norm_nonneg (ojaUnnormStep δ v X)]

theorem ojaUnnormStep_ne_zero {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    ojaUnnormStep δ v X ≠ 0 := by
  intro h0
  have h1 := one_le_norm_ojaUnnormStep hδ v X
  rw [h0, norm_zero] at h1
  linarith

/-- One normalized step of ordinary Oja's algorithm on the unit sphere $\mathbb{S}^{d-1}$. -/
noncomputable def ojaStep {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : EuclideanSpace ℝ (Fin d)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  normalizeOrKeep v (ojaUnnormStep δ v X)

theorem ojaStep_coe {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    (ojaStep δ v X : EuclideanSpace ℝ (Fin d)) =
      ‖ojaUnnormStep δ v X‖⁻¹ • ojaUnnormStep δ v X :=
  normalizeOrKeep_of_ne_zero v (ojaUnnormStep_ne_zero hδ v X)

theorem measurable_ojaStep {d : ℕ} (δ : ℝ) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaStep δ p.1 p.2 := by
  have h1 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ (p.1 : EuclideanSpace ℝ (Fin d)) :=
    continuous_subtype_val.measurable.comp measurable_fst
  have h2 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ p.2 := measurable_snd
  have hinner : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, (p.1 : EuclideanSpace ℝ (Fin d))⟫ :=
    continuous_inner.measurable.comp (h2.prodMk h1)
  have hunnorm : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaUnnormStep δ p.1 p.2 :=
    h1.add ((hinner.smul h2).const_smul (δ / (d : ℝ)))
  exact measurable_normalizeOrKeep.comp (measurable_fst.prodMk hunnorm)

/-- The $k$-th normalized iterate $\hat v_k \in \mathbb{S}^{d-1}$ of ordinary Oja's algorithm
starting from $\hat v_0$ on streaming samples $X_0, X_1, \dots$. -/
noncomputable def ojaIterate {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  | 0 => v₀
  | k + 1 => ojaStep δ (ojaIterate δ v₀ X k) (X k)

@[simp]
theorem ojaIterate_zero {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    ojaIterate δ v₀ X 0 = v₀ := by rfl

@[simp]
theorem ojaIterate_succ {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ojaIterate δ v₀ X (k + 1) = ojaStep δ (ojaIterate δ v₀ X k) (X k) := by rfl

/-- The unnormalized Oja recursion
$\tilde v_{k+1} = \tilde v_k + (\delta/d) \langle X_k, \tilde v_k \rangle X_k$
starting from $\tilde v_0 = \hat v_0$. -/
noncomputable def ojaUnnormIterate {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | k + 1 => ojaUnnormStep δ (ojaUnnormIterate δ v₀ X k) (X k)

/-- The normalized iterates of the unnormalized recursion $\tilde v_k$ coincide identically
with `ojaIterate` for all $\delta \ge 0$ and all $k \in \mathbb{N}$. -/
theorem ojaUnnormIterate_normalize_eq {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ojaUnnormIterate δ v₀ X k ≠ 0 ∧
      ‖ojaUnnormIterate δ v₀ X k‖⁻¹ • ojaUnnormIterate δ v₀ X k =
        (ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)) := by
  induction k with
  | zero =>
    have hv : ‖(v₀ : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    refine ⟨?_, ?_⟩
    · intro h0
      change (v₀ : EuclideanSpace ℝ (Fin d)) = 0 at h0
      rw [h0, norm_zero] at hv
      norm_num at hv
    · change ‖(v₀ : EuclideanSpace ℝ (Fin d))‖⁻¹ • (v₀ : EuclideanSpace ℝ (Fin d)) = _
      simp [hv]
  | succ k ih =>
    rcases ih with ⟨hne, hdir⟩
    set r : ℝ := ‖ojaUnnormIterate δ v₀ X k‖
    have hr : 0 < r := norm_pos_iff.mpr hne
    have hvec : ojaUnnormIterate δ v₀ X k =
        r • (ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)) := by
      rw [← hdir, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hstep : ojaUnnormIterate δ v₀ X (k + 1) =
        r • ojaUnnormStep δ (ojaIterate δ v₀ X k) (X k) := by
      change ojaUnnormStep δ (ojaUnnormIterate δ v₀ X k) (X k) = _
      rw [hvec, ojaUnnormStep_def, ojaUnnormStep_def, inner_smul_right, smul_add,
        smul_smul, smul_smul, smul_smul]
      congr 1
      congr 1
      ring
    have hstep_ne : ojaUnnormStep δ (ojaIterate δ v₀ X k) (X k) ≠ 0 :=
      ojaUnnormStep_ne_zero hδ (ojaIterate δ v₀ X k) (X k)
    refine ⟨by rw [hstep]; exact smul_ne_zero hr.ne' hstep_ne, ?_⟩
    rw [hstep, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul,
      show r⁻¹ * ‖ojaUnnormStep δ (ojaIterate δ v₀ X k) (X k)‖⁻¹ * r =
        ‖ojaUnnormStep δ (ojaIterate δ v₀ X k) (X k)‖⁻¹ by field_simp [hr.ne'],
      ojaIterate_succ, ojaStep_coe hδ]

/-- The signed overlap $\rho_k = \langle \hat v_k, v_0 \rangle$ for ordinary Oja's algorithm. -/
noncomputable def ojaOverlap {d : ℕ} (δ : ℝ) (vStar : EuclideanSpace ℝ (Fin d))
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ⟪(ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)), vStar⟫

theorem ojaOverlap_def {d : ℕ} (δ : ℝ) (vStar : EuclideanSpace ℝ (Fin d))
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ojaOverlap δ vStar v₀ X k =
      ⟪(ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)), vStar⟫ := by rfl

/-- Uniform bound $|\rho_k| \le 1$ when $\|v_0\| = 1$. -/
theorem abs_ojaOverlap_le_one {d : ℕ} (δ : ℝ) {vStar : EuclideanSpace ℝ (Fin d)}
    (hvStar : ‖vStar‖ = 1) (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    |ojaOverlap δ vStar v₀ X k| ≤ 1 := by
  rw [ojaOverlap_def]
  have hu : ‖(ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simpa [hu, hvStar] using
    abs_real_inner_le_norm (ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)) vStar

/-- Exact one-step overlap recursion (`eqn:recursion_ABC`) for ordinary Oja's algorithm. -/
theorem ojaOverlap_succ {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (vStar : EuclideanSpace ℝ (Fin d))
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ojaOverlap δ vStar v₀ X (k + 1) =
      (ojaOverlap δ vStar v₀ X k +
        (δ / (d : ℝ)) * ⟪X k, vStar⟫ *
          ⟪X k, (ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫) /
      Real.sqrt (1 + 2 * (δ / (d : ℝ)) *
          ⟪X k, (ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
        (δ / (d : ℝ)) ^ 2 *
          ⟪X k, (ojaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * ‖X k‖ ^ 2) := by
  rw [ojaOverlap_def, ojaIterate_succ, ojaStep_coe hδ, inner_smul_left, RCLike.conj_to_real,
    ← div_eq_inv_mul,
    ← Real.sqrt_sq (norm_nonneg (ojaUnnormStep δ (ojaIterate δ v₀ X k) (X k))),
    norm_sq_ojaUnnormStep, ojaUnnormStep_def, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, ← ojaOverlap_def]
  congr 1
  ring

/-! ### Spherical Oja Algorithm (Section 5) -/

/-- The spherical gradient
$\nabla^{\mathrm{sph}} L(v; X) = -\langle v, X \rangle X + \langle v, X \rangle^2 v$
of $L(v; X) = -\langle v, X \rangle^2 / 2$ on the unit sphere. -/
noncomputable def sphericalGradLoss {d : ℕ} (v X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(⟪v, X⟫ • X) + (⟪v, X⟫ ^ 2) • v

theorem sphericalGradLoss_def {d : ℕ} (v X : EuclideanSpace ℝ (Fin d)) :
    sphericalGradLoss v X = -(⟪v, X⟫ • X) + (⟪v, X⟫ ^ 2) • v := by rfl

/-- The spherical gradient is orthogonal to any unit vector $v \in \mathbb{S}^{d-1}$. -/
theorem inner_sphericalGradLoss_self {d : ℕ}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    ⟪sphericalGradLoss v X, (v : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [sphericalGradLoss_def, inner_add_left, inner_neg_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv, one_pow,
    real_inner_comm X (v : EuclideanSpace ℝ (Fin d))]
  ring

/-- One unnormalized step of spherical Oja's algorithm:
$\tilde v_k^{\mathrm{sph}} = v - (\delta/d) \nabla^{\mathrm{sph}} L(v; X)$. -/
noncomputable def sphericalOjaUnnormStep {d : ℕ} (δ : ℝ) (v X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  v - (δ / (d : ℝ)) • sphericalGradLoss v X

theorem sphericalOjaUnnormStep_def {d : ℕ} (δ : ℝ) (v X : EuclideanSpace ℝ (Fin d)) :
    sphericalOjaUnnormStep δ v X = v - (δ / (d : ℝ)) • sphericalGradLoss v X := by rfl

/-- Exact squared norm of an unnormalized spherical Oja step from $v \in \mathbb{S}^{d-1}$. -/
theorem norm_sq_sphericalOjaUnnormStep {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    ‖sphericalOjaUnnormStep δ v X‖ ^ 2 =
      1 + (δ / (d : ℝ)) ^ 2 * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
        (‖X‖ ^ 2 - ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have horth : ⟪(v : EuclideanSpace ℝ (Fin d)), sphericalGradLoss v X⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_sphericalGradLoss_self v X
  rw [sphericalOjaUnnormStep_def, norm_sub_sq_real, hv, one_pow, inner_smul_right, horth,
    mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hgrad : ‖sphericalGradLoss v X‖ ^ 2 =
      ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
        (‖X‖ ^ 2 - ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) := by
    rw [sphericalGradLoss_def, norm_add_sq_real, norm_neg, norm_smul, norm_smul, hv, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, inner_neg_left,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm (v : EuclideanSpace ℝ (Fin d)) X]
    ring
  rw [hgrad]
  ring

/-- For any $\delta \in \mathbb{R}$ and $v \in \mathbb{S}^{d-1}$, the unnormalized spherical Oja
step has norm at least $1$. -/
theorem one_le_norm_sphericalOjaUnnormStep {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    1 ≤ ‖sphericalOjaUnnormStep δ v X‖ := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hcs : ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 ≤ ‖X‖ ^ 2 := by
    have h := abs_real_inner_le_norm X (v : EuclideanSpace ℝ (Fin d))
    rw [hv, mul_one] at h
    nlinarith [sq_abs ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫,
      abs_nonneg ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫, norm_nonneg X]
  have hsq : 1 ≤ ‖sphericalOjaUnnormStep δ v X‖ ^ 2 := by
    rw [norm_sq_sphericalOjaUnnormStep]
    have : 0 ≤ (δ / (d : ℝ)) ^ 2 * ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
        (‖X‖ ^ 2 - ⟪X, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    linarith
  nlinarith [norm_nonneg (sphericalOjaUnnormStep δ v X)]

theorem sphericalOjaUnnormStep_ne_zero {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    sphericalOjaUnnormStep δ v X ≠ 0 := by
  intro h0
  have h1 := one_le_norm_sphericalOjaUnnormStep δ v X
  rw [h0, norm_zero] at h1
  linarith

/-- One normalized step of spherical Oja's algorithm on $\mathbb{S}^{d-1}$. -/
noncomputable def sphericalOjaStep {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : EuclideanSpace ℝ (Fin d)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  normalizeOrKeep v (sphericalOjaUnnormStep δ v X)

theorem sphericalOjaStep_coe {d : ℕ} (δ : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : EuclideanSpace ℝ (Fin d)) :
    (sphericalOjaStep δ v X : EuclideanSpace ℝ (Fin d)) =
      ‖sphericalOjaUnnormStep δ v X‖⁻¹ • sphericalOjaUnnormStep δ v X :=
  normalizeOrKeep_of_ne_zero v (sphericalOjaUnnormStep_ne_zero δ v X)

theorem measurable_sphericalOjaStep {d : ℕ} (δ : ℝ) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ sphericalOjaStep δ p.1 p.2 := by
  have h1 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ (p.1 : EuclideanSpace ℝ (Fin d)) :=
    continuous_subtype_val.measurable.comp measurable_fst
  have h2 : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ p.2 := measurable_snd
  have hinner : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin d)), p.2⟫ :=
    continuous_inner.measurable.comp (h1.prodMk h2)
  have hgrad : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ sphericalGradLoss (p.1 : EuclideanSpace ℝ (Fin d)) p.2 :=
    ((hinner.smul h2).neg).add ((hinner.pow_const 2).smul h1)
  have hunnorm : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ sphericalOjaUnnormStep δ p.1 p.2 :=
    h1.sub (hgrad.const_smul (δ / (d : ℝ)))
  exact measurable_normalizeOrKeep.comp (measurable_fst.prodMk hunnorm)

/-- The $k$-th normalized iterate $\hat v_k^{\mathrm{sph}} \in \mathbb{S}^{d-1}$ of spherical
Oja's algorithm. -/
noncomputable def sphericalOjaIterate {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  | 0 => v₀
  | k + 1 => sphericalOjaStep δ (sphericalOjaIterate δ v₀ X k) (X k)

@[simp]
theorem sphericalOjaIterate_zero {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    sphericalOjaIterate δ v₀ X 0 = v₀ := by rfl

@[simp]
theorem sphericalOjaIterate_succ {d : ℕ} (δ : ℝ)
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sphericalOjaIterate δ v₀ X (k + 1) =
      sphericalOjaStep δ (sphericalOjaIterate δ v₀ X k) (X k) := by rfl

/-- The signed overlap $\rho_k^{\mathrm{sph}} = \langle \hat v_k^{\mathrm{sph}}, v_0 \rangle$
for spherical Oja's algorithm. -/
noncomputable def sphericalOjaOverlap {d : ℕ} (δ : ℝ) (vStar : EuclideanSpace ℝ (Fin d))
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ⟪(sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)), vStar⟫

theorem sphericalOjaOverlap_def {d : ℕ} (δ : ℝ) (vStar : EuclideanSpace ℝ (Fin d))
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sphericalOjaOverlap δ vStar v₀ X k =
      ⟪(sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)), vStar⟫ := by rfl

/-- Uniform bound $|\rho_k^{\mathrm{sph}}| \le 1$ when $\|v_0\| = 1$. -/
theorem abs_sphericalOjaOverlap_le_one {d : ℕ} (δ : ℝ) {vStar : EuclideanSpace ℝ (Fin d)}
    (hvStar : ‖vStar‖ = 1) (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    |sphericalOjaOverlap δ vStar v₀ X k| ≤ 1 := by
  rw [sphericalOjaOverlap_def]
  have hu : ‖(sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simpa [hu, hvStar] using
    abs_real_inner_le_norm (sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)) vStar

/-- Exact one-step overlap recursion for spherical Oja's algorithm. -/
theorem sphericalOjaOverlap_succ {d : ℕ} (δ : ℝ) (vStar : EuclideanSpace ℝ (Fin d))
    (v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sphericalOjaOverlap δ vStar v₀ X (k + 1) =
      (sphericalOjaOverlap δ vStar v₀ X k +
        (δ / (d : ℝ)) *
          ⟪X k, (sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫ *
          (⟪X k, vStar⟫ -
            ⟪X k, (sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫ *
              sphericalOjaOverlap δ vStar v₀ X k)) /
      Real.sqrt (1 + (δ / (d : ℝ)) ^ 2 *
          ⟪X k, (sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
          (‖X k‖ ^ 2 -
            ⟪X k, (sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) := by
  rw [sphericalOjaOverlap_def, sphericalOjaIterate_succ, sphericalOjaStep_coe, inner_smul_left,
    RCLike.conj_to_real, ← div_eq_inv_mul,
    ← Real.sqrt_sq (norm_nonneg (sphericalOjaUnnormStep δ (sphericalOjaIterate δ v₀ X k) (X k))),
    norm_sq_sphericalOjaUnnormStep, sphericalOjaUnnormStep_def, sphericalGradLoss_def,
    inner_sub_left, inner_smul_left, inner_add_left, inner_neg_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_comm (sphericalOjaIterate δ v₀ X k : EuclideanSpace ℝ (Fin d)) (X k),
    ← sphericalOjaOverlap_def]
  congr 1
  ring

end Papers.arxiv_2607_23914
