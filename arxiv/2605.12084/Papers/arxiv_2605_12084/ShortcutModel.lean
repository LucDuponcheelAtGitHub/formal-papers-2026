module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2605_12084.Defs
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Shortcut Flow-Matching Surrogate Dynamics and Change-of-Variables Log-Density

This module formalizes the shortcut flow-matching surrogate dynamics model, training objectives,
one-step transport sampling, measure-theoretic pushforward change-of-variables density and
log-density formulas, surrogate trajectory score factorization, and exploration termination
criterion from Youwei Yu, Jionghao Wang, Zhengming Yu, Wenping Wang, and Lantao Liu, *Learning
What Matters: Adaptive Information-Theoretic Objectives for Robot Exploration*,
`arXiv:2605.12084v1` (DOI: `10.15607/RSS.2026.XXII.137`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_12084.CondTuple`, `Papers.arxiv_2605_12084.stateIncrement`,
  `Papers.arxiv_2605_12084.stdNormalDensity`, `Papers.arxiv_2605_12084.shortcutLinearPath`
* `Papers.arxiv_2605_12084.ShortcutVelocity`, `Papers.arxiv_2605_12084.unitIntervalMeasure`,
  `Papers.arxiv_2605_12084.flowMatchingLoss`, `Papers.arxiv_2605_12084.selfConsistencyTarget`,
  `Papers.arxiv_2605_12084.selfConsistencyLoss`, `Papers.arxiv_2605_12084.shortcutTotalLoss`
* `Papers.arxiv_2605_12084.shortcutTransport`, `Papers.arxiv_2605_12084.shortcutNextState`,
  `Papers.arxiv_2605_12084.shortcutTransportDensity`,
  `Papers.arxiv_2605_12084.shortcutStepDensity`,
  `Papers.arxiv_2605_12084.map_stdGaussian_eq_withDensity_shortcutTransportDensity`,
  `Papers.arxiv_2605_12084.map_stdGaussian_add_eq_withDensity_shortcutTransportDensity`,
  `Papers.arxiv_2605_12084.log_shortcutStepDensity`
* `Papers.arxiv_2605_12084.HiddenParamMDP.withSurrogateDynamics`,
  `Papers.arxiv_2605_12084.rolloutDeviation`, `Papers.arxiv_2605_12084.ExplorationTerminated`,
  `Papers.arxiv_2605_12084.affineShortcutVelocity`,
  `Papers.arxiv_2605_12084.affineShortcutEquiv`

## Source correspondence

* `main.tex` (`arXiv:2605.12084v1`):
  Section 4.3, Eq. (16)–(18), Appendix A (shortcut flow-matching objective and conditional
  log-density), and Appendix B (surrogate trajectory likelihood and per-step score).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_12084

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix RealInnerProductSpace

/-! ### Conditioning Tuples, State Increments, Base Noise, and Linear Interpolation -/

/-- Conditioning tuple $\mathbf{c} = (\mathbf{s}_t, \bm{a}_t, \bm{\phi})$. -/
abbrev CondTuple (d_s d_a m : ℕ) : Type := StateSpace d_s × ActionSpace d_a × ParamSpace m

/-- One-step state increment $\mathbf{x} = \mathbf{s}' - \mathbf{s}$ in $\mathbb{R}^{d_s}$. -/
def stateIncrement {d_s : ℕ} (s s' : StateSpace d_s) : StateSpace d_s := s' - s
theorem stateIncrement_def {d_s : ℕ} (s s' : StateSpace d_s) :
    stateIncrement s s' = s' - s := by rfl

@[simp] theorem add_stateIncrement {d_s : ℕ} (s s' : StateSpace d_s) :
    s + stateIncrement s s' = s' := add_sub_cancel s s'

@[simp] theorem stateIncrement_self {d_s : ℕ} (s : StateSpace d_s) :
    stateIncrement s s = 0 := sub_self s

/-- Standard isotropic Gaussian density $p_0(\bm{\delta}) = \mathcal{N}(\bm{\delta}; \bm{0}, I)$
on $\mathbb{R}^{d_s}$ with respect to Lebesgue measure. -/
def stdNormalDensity (d_s : ℕ) (δ : StateSpace d_s) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 1 δ
theorem stdNormalDensity_def (d_s : ℕ) (δ : StateSpace d_s) :
    stdNormalDensity d_s δ = TauCeti.Probability.multivariateGaussianPDFReal 0 1 δ := by rfl

theorem stdNormalDensity_eq_exp_norm_sq (d_s : ℕ) (δ : StateSpace d_s) :
    stdNormalDensity d_s δ = (2 * Real.pi) ^ (-(d_s : ℝ) / 2) * Real.exp (-‖δ‖ ^ 2 / 2) := by
  rw [stdNormalDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]; simp

theorem stdNormalDensity_pos (d_s : ℕ) (δ : StateSpace d_s) : 0 < stdNormalDensity d_s δ := by
  rw [stdNormalDensity_def]
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 δ

theorem stdNormalDensity_nonneg (d_s : ℕ) (δ : StateSpace d_s) : 0 ≤ stdNormalDensity d_s δ :=
  (stdNormalDensity_pos d_s δ).le

/-- The standard Gaussian measure on $\mathbb{R}^{d_s}$ has Lebesgue density `stdNormalDensity`. -/
theorem stdGaussian_eq_withDensity_stdNormalDensity (d_s : ℕ) :
    ProbabilityTheory.stdGaussian (StateSpace d_s) =
      volume.withDensity fun δ ↦ ENNReal.ofReal (stdNormalDensity d_s δ) := by
  rw [← ProbabilityTheory.multivariateGaussian_zero_one,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
    TauCeti.Probability.multivariateGaussianPDF_def]; rfl

/-- Linear interpolation path $\mathbf{z}_u = (1 - u)\mathbf{x} + u\bm{\delta}$. -/
def shortcutLinearPath {d_s : ℕ} (x δ : StateSpace d_s) (u : ℝ) : StateSpace d_s :=
  (1 - u) • x + u • δ
theorem shortcutLinearPath_def {d_s : ℕ} (x δ : StateSpace d_s) (u : ℝ) :
    shortcutLinearPath x δ u = (1 - u) • x + u • δ := by rfl

@[simp] theorem shortcutLinearPath_zero {d_s : ℕ} (x δ : StateSpace d_s) :
    shortcutLinearPath x δ 0 = x := by simp [shortcutLinearPath_def]

@[simp] theorem shortcutLinearPath_one {d_s : ℕ} (x δ : StateSpace d_s) :
    shortcutLinearPath x δ 1 = δ := by simp [shortcutLinearPath_def]

/-- Exact time derivative $\frac{\mathrm{d}}{\mathrm{d}u}\mathbf{z}_u = \bm{\delta} - \mathbf{x}$
along the linear interpolation path. -/
theorem hasDerivAt_shortcutLinearPath {d_s : ℕ} (x δ : StateSpace d_s) (u : ℝ) :
    HasDerivAt (shortcutLinearPath x δ) (δ - x) u := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ (1 - t) • x) ((-1 : ℝ) • x) u :=
    ((hasDerivAt_id u).const_sub (1 : ℝ)).smul_const x
  have h₂ : HasDerivAt (fun t : ℝ ↦ t • δ) ((1 : ℝ) • δ) u := (hasDerivAt_id u).smul_const δ
  have hsum : (-1 : ℝ) • x + (1 : ℝ) • δ = δ - x := by
    rw [neg_one_smul, one_smul, sub_eq_add_neg, add_comm]
  exact hsum ▸ h₁.fun_add h₂

@[simp] theorem deriv_shortcutLinearPath {d_s : ℕ} (x δ : StateSpace d_s) (u : ℝ) :
    deriv (shortcutLinearPath x δ) u = δ - x := (hasDerivAt_shortcutLinearPath x δ u).deriv

/-! ### Shortcut Flow-Matching and Self-Consistency Objectives -/

/-- Conditional shortcut velocity field
$\mathbf{v}_{\bm{\theta}}(\mathbf{z}_u, u, \mathbf{c}, d)$. -/
abbrev ShortcutVelocity (d_s d_a m : ℕ) : Type :=
  StateSpace d_s → ℝ → CondTuple d_s d_a m → ℝ → StateSpace d_s

/-- Uniform probability measure $\mathcal{U}[0, 1]$ on the unit interval $[0, 1]$. -/
def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)
theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Set.Icc 0 1) := by rfl

instance isProbabilityMeasure_unitIntervalMeasure : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by simp [unitIntervalMeasure_def, Real.volume_Icc]

/-- Shortcut flow-matching loss $\mathcal{L}_{\mathrm{FM}}(\bm{\theta})$. -/
def flowMatchingLoss {d_s d_a m : ℕ} (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m))
    (v_θ : ShortcutVelocity d_s d_a m) : ℝ :=
  ∫ xc, (∫ δ, (∫ u, ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 0 - (δ - xc.1)‖ ^ 2
    ∂unitIntervalMeasure) ∂ProbabilityTheory.stdGaussian (StateSpace d_s)) ∂dataDist
theorem flowMatchingLoss_def {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    flowMatchingLoss dataDist v_θ =
      ∫ xc, (∫ δ, (∫ u, ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 0 - (δ - xc.1)‖ ^ 2
        ∂unitIntervalMeasure) ∂ProbabilityTheory.stdGaussian (StateSpace d_s)) ∂dataDist := by rfl

/-- Two-step shortcut self-consistency target velocity $\mathbf{v}_{\mathrm{tgt}}$. -/
def selfConsistencyTarget {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (z : StateSpace d_s) (u : ℝ) (c : CondTuple d_s d_a m) (d : ℝ) : StateSpace d_s :=
  (2⁻¹ : ℝ) • (v_θ z u c d + v_θ (z - d • v_θ z u c d) (u - d) c d)
theorem selfConsistencyTarget_def {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (z : StateSpace d_s) (u : ℝ) (c : CondTuple d_s d_a m) (d : ℝ) :
    selfConsistencyTarget v_θ z u c d =
      (2⁻¹ : ℝ) • (v_θ z u c d + v_θ (z - d • v_θ z u c d) (u - d) c d) := by rfl

/-- Domain-validity bounds for $u \in [0, 1]$ and $d \in [0, u / 2]$. -/
theorem shortcutStepSize_mem_unitInterval {u d : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) (u / 2)) :
    u - d ∈ Set.Icc (0 : ℝ) 1 ∧ 2 * d ∈ Set.Icc (0 : ℝ) 1 ∧ u - 2 * d ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hu with ⟨hu0, hu1⟩; rcases hd with ⟨hd0, hdu⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem half_mul_mem_Icc_of_mem_unitInterval {u w : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (u / 2) * w ∈ Set.Icc (0 : ℝ) (u / 2) :=
  ⟨mul_nonneg (by linarith [hu.1]) hw.1, by nlinarith [hu.1, hw.2]⟩

/-- Parameterizing $d = (u / 2) w$ with $w \sim \mathcal{U}[0, 1]$ equals the uniform expectation
$(u / 2)^{-1} \int_{[0, u/2]} g(d)\,\mathrm{d}d$ for every $u > 0$ without division by zero at
$u = 0$. -/
theorem integral_unitIntervalMeasure_half_mul {u : ℝ} (hu : 0 < u) (g : ℝ → ℝ) :
    ∫ w, g ((u / 2) * w) ∂unitIntervalMeasure = (u / 2)⁻¹ * ∫ d in Set.Icc 0 (u / 2), g d := by
  set c : ℝ := u / 2; have hc : 0 < c := half_pos hu
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hL_fn : (L : ℝ → ℝ) = fun w ↦ c * w := funext fun w ↦ by simp [L]
  have hf' : ∀ w ∈ Set.Icc (0 : ℝ) 1, HasFDerivWithinAt (fun w ↦ c * w) L (Set.Icc 0 1) w :=
    fun w _ ↦ hL_fn ▸ L.hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (fun w ↦ c * w) (Set.Icc 0 1) := (mul_right_injective₀ hc.ne').injOn
  have himg : (fun w ↦ c * w) '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
    simp [Set.image_mul_left_Icc hc.le zero_le_one]
  have hdet : |L.det| = c := by
    rw [show L.det = c by simp [L, ContinuousLinearMap.det], abs_of_pos hc]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_Icc hf' hinj g
  rw [himg] at hcov; simp only [hdet, smul_eq_mul] at hcov
  rw [hcov, integral_const_mul, unitIntervalMeasure_def, inv_mul_cancel_left₀ hc.ne']

/-- Shortcut self-consistency loss $\mathcal{L}_{\mathrm{SC}}(\bm{\theta})$ with uniform step-size
sampling $d = (u / 2) w$, $w \sim \mathcal{U}[0, 1]$, on $[0, u / 2]$. -/
def selfConsistencyLoss {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    ℝ :=
  ∫ xc, (∫ δ, (∫ u, (∫ w,
    ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 (2 * ((u / 2) * w)) -
      selfConsistencyTarget v_θ (shortcutLinearPath xc.1 δ u) u xc.2 ((u / 2) * w)‖ ^ 2
    ∂unitIntervalMeasure) ∂unitIntervalMeasure)
    ∂ProbabilityTheory.stdGaussian (StateSpace d_s)) ∂dataDist
theorem selfConsistencyLoss_def {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    selfConsistencyLoss dataDist v_θ =
      ∫ xc, (∫ δ, (∫ u, (∫ w,
        ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 (2 * ((u / 2) * w)) -
          selfConsistencyTarget v_θ (shortcutLinearPath xc.1 δ u) u xc.2 ((u / 2) * w)‖ ^ 2
        ∂unitIntervalMeasure) ∂unitIntervalMeasure)
        ∂ProbabilityTheory.stdGaussian (StateSpace d_s)) ∂dataDist := by rfl

/-- Total shortcut-model loss $\mathcal{L}(\bm{\theta}) = \mathcal{L}_{\mathrm{FM}}(\bm{\theta}) +
\mathcal{L}_{\mathrm{SC}}(\bm{\theta})$. -/
def shortcutTotalLoss {d_s d_a m : ℕ} (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m))
    (v_θ : ShortcutVelocity d_s d_a m) : ℝ :=
  flowMatchingLoss dataDist v_θ + selfConsistencyLoss dataDist v_θ
theorem shortcutTotalLoss_def {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    shortcutTotalLoss dataDist v_θ =
      flowMatchingLoss dataDist v_θ + selfConsistencyLoss dataDist v_θ := by rfl

theorem flowMatchingLoss_nonneg {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    0 ≤ flowMatchingLoss dataDist v_θ := by
  rw [flowMatchingLoss_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity

theorem selfConsistencyLoss_nonneg {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    0 ≤ selfConsistencyLoss dataDist v_θ := by
  rw [selfConsistencyLoss_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity

theorem shortcutTotalLoss_nonneg {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m) :
    0 ≤ shortcutTotalLoss dataDist v_θ :=
  add_nonneg (flowMatchingLoss_nonneg dataDist v_θ) (selfConsistencyLoss_nonneg dataDist v_θ)

/-- Vanishing of `selfConsistencyLoss` whenever `v_θ` satisfies two-step shortcut consistency on
valid times $u \in [0, 1]$ and step sizes $d \in [0, u / 2]$. -/
theorem selfConsistencyLoss_eq_zero_of_consistent {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m)) (v_θ : ShortcutVelocity d_s d_a m)
    (hcons : ∀ z u c d, u ∈ Set.Icc (0 : ℝ) 1 → d ∈ Set.Icc (0 : ℝ) (u / 2) →
      v_θ z u c (2 * d) = selfConsistencyTarget v_θ z u c d) :
    selfConsistencyLoss dataDist v_θ = 0 := by
  rw [selfConsistencyLoss_def]
  have hmem : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
  have hinner : ∀ (xc : StateSpace d_s × CondTuple d_s d_a m) (δ : StateSpace d_s),
      (∫ u, (∫ w, ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 (2 * ((u / 2) * w)) -
        selfConsistencyTarget v_θ (shortcutLinearPath xc.1 δ u) u xc.2 ((u / 2) * w)‖ ^ 2
        ∂unitIntervalMeasure) ∂unitIntervalMeasure) = 0 := fun xc δ ↦ by
    have hu0 : ∀ᵐ u ∂unitIntervalMeasure,
        (∫ w, ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 (2 * ((u / 2) * w)) -
          selfConsistencyTarget v_θ (shortcutLinearPath xc.1 δ u) u xc.2 ((u / 2) * w)‖ ^ 2
          ∂unitIntervalMeasure) = 0 := by
      filter_upwards [hmem] with u hu
      have hw0 : ∀ᵐ w ∂unitIntervalMeasure,
          ‖v_θ (shortcutLinearPath xc.1 δ u) u xc.2 (2 * ((u / 2) * w)) -
            selfConsistencyTarget v_θ (shortcutLinearPath xc.1 δ u) u xc.2 ((u / 2) * w)‖ ^ 2 =
            (0 : ℝ) := by
        filter_upwards [hmem] with w hw
        rw [hcons _ u xc.2 _ hu (half_mul_mem_Icc_of_mem_unitInterval hu hw)]; simp
      rw [integral_congr_ae hw0, integral_zero]
    rw [integral_congr_ae hu0, integral_zero]
  simp [hinner]

/-- Conditioning-only velocity fields satisfy exact two-step shortcut self-consistency. -/
theorem selfConsistencyLoss_const_eq_zero {d_s d_a m : ℕ}
    (dataDist : Measure (StateSpace d_s × CondTuple d_s d_a m))
    (b : CondTuple d_s d_a m → StateSpace d_s) :
    selfConsistencyLoss dataDist (fun _ _ c _ ↦ b c) = 0 := by
  refine selfConsistencyLoss_eq_zero_of_consistent dataDist _ fun _ _ c _ _ _ ↦ ?_
  rw [selfConsistencyTarget_def, ← two_smul ℝ (b c), smul_smul]; norm_num

/-! ### One-Step Shortcut Transport and Measure-Theoretic Change of Variables -/

/-- One-step shortcut transport map
$T_{\bm{\theta}}(\bm{\delta}, \mathbf{c}) = \bm{\delta} -
\mathbf{v}_{\bm{\theta}}(\bm{\delta}, 1, \mathbf{c}, 1)$. -/
def shortcutTransport {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (δ : StateSpace d_s) (c : CondTuple d_s d_a m) : StateSpace d_s := δ - v_θ δ 1 c 1
theorem shortcutTransport_def {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (δ : StateSpace d_s) (c : CondTuple d_s d_a m) :
    shortcutTransport v_θ δ c = δ - v_θ δ 1 c 1 := by rfl

/-- One-step generative next-state transition
$\mathbf{s}_{t+1} = \mathbf{s}_t + T_{\bm{\theta}}(\bm{\delta}, \mathbf{s}_t, \bm{a}_t,
\bm{\phi})$. -/
def shortcutNextState {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (δ s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) : StateSpace d_s :=
  s + shortcutTransport v_θ δ (s, a, φ)
theorem shortcutNextState_def {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (δ s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) :
    shortcutNextState v_θ δ s a φ = s + shortcutTransport v_θ δ (s, a, φ) := by rfl

@[simp] theorem stateIncrement_shortcutNextState {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (δ s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) :
    stateIncrement s (shortcutNextState v_θ δ s a φ) = shortcutTransport v_θ δ (s, a, φ) := by
  rw [stateIncrement_def, shortcutNextState_def, add_sub_cancel_left]

/-- Fréchet derivative $\nabla_{\bm{\delta}} T_{\bm{\theta}}(\bm{\delta}, \mathbf{c}) =
I - \nabla_{\bm{\delta}} \mathbf{v}_{\bm{\theta}}(\bm{\delta}, 1, \mathbf{c}, 1)$. -/
theorem hasFDerivAt_shortcutTransport {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (c : CondTuple d_s d_a m) (δ : StateSpace d_s)
    (hv : DifferentiableAt ℝ (fun z ↦ v_θ z 1 c 1) δ) :
    HasFDerivAt (fun z ↦ shortcutTransport v_θ z c)
      (ContinuousLinearMap.id ℝ (StateSpace d_s) - fderiv ℝ (fun z ↦ v_θ z 1 c 1) δ) δ :=
  (hasFDerivAt_id δ).fun_sub hv.hasFDerivAt

theorem fderiv_shortcutTransport {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (c : CondTuple d_s d_a m) (δ : StateSpace d_s)
    (hv : DifferentiableAt ℝ (fun z ↦ v_θ z 1 c 1) δ) :
    fderiv ℝ (fun z ↦ shortcutTransport v_θ z c) δ =
      ContinuousLinearMap.id ℝ (StateSpace d_s) - fderiv ℝ (fun z ↦ v_θ z 1 c 1) δ :=
  (hasFDerivAt_shortcutTransport v_θ c δ hv).fderiv

/-- Change-of-variables increment density
$q(\mathbf{x}) = p_0(T^{-1}(\mathbf{x})) / |\det \nabla T(T^{-1}(\mathbf{x}))|$. -/
def shortcutTransportDensity {d_s : ℕ} (T_map : StateSpace d_s ≃ StateSpace d_s)
    (x : StateSpace d_s) : ℝ :=
  stdNormalDensity d_s (T_map.symm x) / |(fderiv ℝ T_map (T_map.symm x)).det|
theorem shortcutTransportDensity_def {d_s : ℕ} (T_map : StateSpace d_s ≃ StateSpace d_s)
    (x : StateSpace d_s) :
    shortcutTransportDensity T_map x =
      stdNormalDensity d_s (T_map.symm x) / |(fderiv ℝ T_map (T_map.symm x)).det| := by rfl

/-- Conditional transition density
$q_{\bm{\theta}}(\mathbf{s}' \mid \mathbf{s}, \bm{a}, \bm{\phi})$ induced by conditioned transport
equivalences. -/
def shortcutStepDensity {d_s d_a m : ℕ}
    (T_cond : CondTuple d_s d_a m → (StateSpace d_s ≃ StateSpace d_s))
    (s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) (s' : StateSpace d_s) : ℝ :=
  shortcutTransportDensity (T_cond (s, a, φ)) (s' - s)
theorem shortcutStepDensity_def {d_s d_a m : ℕ}
    (T_cond : CondTuple d_s d_a m → (StateSpace d_s ≃ StateSpace d_s))
    (s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) (s' : StateSpace d_s) :
    shortcutStepDensity T_cond s a φ s' =
      shortcutTransportDensity (T_cond (s, a, φ)) (s' - s) := by rfl

/-- Every $C^1$ diffeomorphism $T : \mathbb{R}^{d_s} \simeq \mathbb{R}^{d_s}$ has nonvanishing
Jacobian determinant everywhere. -/
theorem det_fderiv_ne_zero_of_contDiff_equiv {d_s : ℕ} (T_map : StateSpace d_s ≃ StateSpace d_s)
    (hT : ContDiff ℝ 1 T_map) (hTsym : ContDiff ℝ 1 T_map.symm) (δ : StateSpace d_s) :
    (fderiv ℝ T_map δ).det ≠ 0 := by
  have hcomp : HasFDerivAt (T_map.symm ∘ T_map)
      ((fderiv ℝ T_map.symm (T_map δ)).comp (fderiv ℝ T_map δ)) δ :=
    ((hTsym.differentiable one_ne_zero (T_map δ)).hasFDerivAt).comp δ
      ((hT.differentiable one_ne_zero δ).hasFDerivAt)
  rw [show T_map.symm ∘ T_map = id from funext T_map.symm_apply_apply] at hcomp
  have hdet_mul : (fderiv ℝ T_map.symm (T_map δ)).det * (fderiv ℝ T_map δ).det = 1 := by
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using
      congrArg ContinuousLinearMap.det (hcomp.unique (hasFDerivAt_id δ))
  intro hzero; rw [hzero, mul_zero] at hdet_mul; exact zero_ne_one hdet_mul

theorem shortcutTransportDensity_pos {d_s : ℕ} (T_map : StateSpace d_s ≃ StateSpace d_s)
    (hT : ContDiff ℝ 1 T_map) (hTsym : ContDiff ℝ 1 T_map.symm) (x : StateSpace d_s) :
    0 < shortcutTransportDensity T_map x := by
  rw [shortcutTransportDensity_def]
  exact div_pos (stdNormalDensity_pos d_s _)
    (abs_pos.mpr (det_fderiv_ne_zero_of_contDiff_equiv T_map hT hTsym (T_map.symm x)))

/-- Genuine measure-theoretic pushforward change-of-variables law for the increment
$\mathbf{x} = T(\bm{\delta})$ under $\bm{\delta} \sim \mathcal{N}(\bm{0}, I)$. -/
theorem map_stdGaussian_eq_withDensity_shortcutTransportDensity {d_s : ℕ}
    (T_map : StateSpace d_s ≃ StateSpace d_s)
    (hT : ContDiff ℝ 1 T_map) (hTsym : ContDiff ℝ 1 T_map.symm) :
    (ProbabilityTheory.stdGaussian (StateSpace d_s)).map T_map =
      volume.withDensity fun x ↦ ENNReal.ofReal (shortcutTransportDensity T_map x) := by
  have hmeasT : Measurable T_map := hT.continuous.measurable
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hmeasT hA, stdGaussian_eq_withDensity_stdNormalDensity,
    withDensity_apply _ (hmeasT hA), withDensity_apply _ hA]
  have hs : MeasurableSet (T_map ⁻¹' A) := hmeasT hA
  have hf' : ∀ δ ∈ T_map ⁻¹' A,
      HasFDerivWithinAt T_map (fderiv ℝ T_map δ) (T_map ⁻¹' A) δ := fun δ _ ↦
    (hT.differentiable one_ne_zero δ).hasFDerivAt.hasFDerivWithinAt
  conv_rhs =>
    rw [(Set.image_preimage_eq A T_map.surjective).symm,
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf'
        T_map.injective.injOn]
  refine setLIntegral_congr_fun hs fun δ _ ↦ ?_
  have hne : |(fderiv ℝ T_map δ).det| ≠ 0 :=
    abs_ne_zero.mpr (det_fderiv_ne_zero_of_contDiff_equiv T_map hT hTsym δ)
  rw [shortcutTransportDensity_def, T_map.symm_apply_apply,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hne]

/-- Genuine measure-theoretic pushforward law for the next-state transition
$\mathbf{s}_{t+1} = \mathbf{s}_t + T(\bm{\delta})$ under $\bm{\delta} \sim \mathcal{N}(\bm{0}, I)$.
-/
theorem map_stdGaussian_add_eq_withDensity_shortcutTransportDensity {d_s : ℕ}
    (T_map : StateSpace d_s ≃ StateSpace d_s)
    (hT : ContDiff ℝ 1 T_map) (hTsym : ContDiff ℝ 1 T_map.symm) (s : StateSpace d_s) :
    (ProbabilityTheory.stdGaussian (StateSpace d_s)).map (fun δ ↦ s + T_map δ) =
      volume.withDensity fun s' ↦ ENNReal.ofReal (shortcutTransportDensity T_map (s' - s)) := by
  let S_map : StateSpace d_s ≃ StateSpace d_s := T_map.trans (Equiv.addLeft s)
  have hS_fn : (S_map : StateSpace d_s → StateSpace d_s) = fun δ ↦ s + T_map δ := rfl
  have hS : ContDiff ℝ 1 S_map := contDiff_const.add hT
  have hSsym_eq : (S_map.symm : StateSpace d_s → StateSpace d_s) =
      fun s' ↦ T_map.symm (s' - s) := by funext s'; simp [S_map, sub_eq_add_neg, add_comm]
  have hSsym : ContDiff ℝ 1 S_map.symm := hSsym_eq ▸ hTsym.comp (contDiff_id.sub contDiff_const)
  rw [← hS_fn, map_stdGaussian_eq_withDensity_shortcutTransportDensity S_map hS hSsym]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  have hfderiv : ∀ δ, fderiv ℝ S_map δ = fderiv ℝ T_map δ := fun δ ↦ by
    rw [hS_fn]; exact ((hT.differentiable one_ne_zero δ).hasFDerivAt.const_add s).fderiv
  simp [shortcutTransportDensity_def, hSsym_eq, hfderiv]

/-- Exact change-of-variables log-density identity for `shortcutTransportDensity`. -/
theorem log_shortcutTransportDensity {d_s : ℕ} (T_map : StateSpace d_s ≃ StateSpace d_s)
    (hT : ContDiff ℝ 1 T_map) (hTsym : ContDiff ℝ 1 T_map.symm) (x : StateSpace d_s) :
    Real.log (shortcutTransportDensity T_map x) =
      Real.log (stdNormalDensity d_s (T_map.symm x)) -
        Real.log |(fderiv ℝ T_map (T_map.symm x)).det| := by
  rw [shortcutTransportDensity_def, Real.log_div (stdNormalDensity_pos d_s _).ne'
    (abs_ne_zero.mpr (det_fderiv_ne_zero_of_contDiff_equiv T_map hT hTsym (T_map.symm x)))]

/-- Conditional log-density of a shortcut increment expressed via
$I - \nabla_{\bm{\delta}} \mathbf{v}_{\bm{\theta}}(\bm{\delta}, 1, \mathbf{c}, 1)$. -/
theorem log_shortcutTransportDensity_eq_sub_log_det_id_sub {d_s d_a m : ℕ}
    (v_θ : ShortcutVelocity d_s d_a m) (c : CondTuple d_s d_a m)
    (T_map : StateSpace d_s ≃ StateSpace d_s) (hT_eq : ∀ δ, T_map δ = shortcutTransport v_θ δ c)
    (hT : ContDiff ℝ 1 T_map) (hTsym : ContDiff ℝ 1 T_map.symm) (x : StateSpace d_s) :
    Real.log (shortcutTransportDensity T_map x) =
      Real.log (stdNormalDensity d_s (T_map.symm x)) -
        Real.log |(ContinuousLinearMap.id ℝ (StateSpace d_s) -
          fderiv ℝ (fun z ↦ v_θ z 1 c 1) (T_map.symm x)).det| := by
  rw [log_shortcutTransportDensity T_map hT hTsym x]
  have hv_eq : (fun z ↦ v_θ z 1 c 1) = fun z ↦ z - T_map z :=
    funext fun z ↦ by rw [hT_eq z, shortcutTransport_def, sub_sub_cancel]
  have hv_diff : DifferentiableAt ℝ (fun z ↦ v_θ z 1 c 1) (T_map.symm x) :=
    hv_eq ▸ differentiableAt_id.sub (hT.differentiable one_ne_zero (T_map.symm x))
  rw [show (T_map : StateSpace d_s → StateSpace d_s) = fun z ↦ shortcutTransport v_θ z c from
    funext hT_eq, fderiv_shortcutTransport v_θ c (T_map.symm x) hv_diff]

/-- Conditional per-step transition log-density identity for `shortcutStepDensity`. -/
theorem log_shortcutStepDensity {d_s d_a m : ℕ} (v_θ : ShortcutVelocity d_s d_a m)
    (T_cond : CondTuple d_s d_a m → (StateSpace d_s ≃ StateSpace d_s))
    (s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) (s' : StateSpace d_s)
    (hT_eq : ∀ δ, T_cond (s, a, φ) δ = shortcutTransport v_θ δ (s, a, φ))
    (hT : ContDiff ℝ 1 (T_cond (s, a, φ))) (hTsym : ContDiff ℝ 1 (T_cond (s, a, φ)).symm) :
    Real.log (shortcutStepDensity T_cond s a φ s') =
      Real.log (stdNormalDensity d_s ((T_cond (s, a, φ)).symm (s' - s))) -
        Real.log |(ContinuousLinearMap.id ℝ (StateSpace d_s) -
          fderiv ℝ (fun z ↦ v_θ z 1 (s, a, φ) 1)
            ((T_cond (s, a, φ)).symm (s' - s))).det| := by
  rw [shortcutStepDensity_def]
  exact log_shortcutTransportDensity_eq_sub_log_det_id_sub v_θ (s, a, φ) (T_cond (s, a, φ))
    hT_eq hT hTsym (s' - s)

/-! ### Surrogate MDP Dynamics, Trajectory Score Factorization, and Exploration Termination -/

namespace HiddenParamMDP

/-- Surrogate hidden-parameter MDP obtained by replacing `transDensity` with $q_{\bm{\theta}}$. -/
def withSurrogateDynamics {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ) :
    HiddenParamMDP d_s d_a m := { M with transDensity := q_θ }
theorem withSurrogateDynamics_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ) :
    M.withSurrogateDynamics q_θ = { M with transDensity := q_θ } := by
  exact Eq.refl (M.withSurrogateDynamics q_θ)

@[simp] theorem withSurrogateDynamics_transDensity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ) :
    (M.withSurrogateDynamics q_θ).transDensity = q_θ := by rfl
@[simp] theorem withSurrogateDynamics_initDensity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ) :
    (M.withSurrogateDynamics q_θ).initDensity = M.initDensity := by rfl
@[simp] theorem withSurrogateDynamics_horizon {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ) :
    (M.withSurrogateDynamics q_θ).horizon = M.horizon := by rfl

/-- Surrogate trajectory density factorization under policy $\bm{\pi}$ and learned dynamics
$q_{\bm{\theta}}$. -/
theorem withSurrogateDynamics_trajDensity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ)
    (t : ℕ) (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) (τ : TrajPrefix d_s d_a t) :
    (M.withSurrogateDynamics q_θ).trajDensity t π φ τ =
      M.initDensity (initState τ) *
        ∏ k : Fin t, π (stateAt τ k.castSucc) (actionAt τ k) *
          q_θ (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k) := by
  rw [(M.withSurrogateDynamics q_θ).trajDensity_def]; rfl

/-- Additive decomposition of the surrogate trajectory log-likelihood when all factors are
positive. -/
theorem withSurrogateDynamics_trajLogLikelihood {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ)
    (t : ℕ) (π : StochasticPolicy d_s d_a) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m)
    (hinit : 0 < M.initDensity (initState τ))
    (hπ : ∀ k : Fin t, 0 < π (stateAt τ k.castSucc) (actionAt τ k))
    (hq : ∀ k : Fin t, 0 < q_θ (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k)) :
    (M.withSurrogateDynamics q_θ).trajLogLikelihood t π τ φ =
      Real.log (M.initDensity (initState τ)) +
        (∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k))) +
        ∑ k : Fin t, (M.withSurrogateDynamics q_θ).stepLogLikelihood
          (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ := by
  rw [trajLogLikelihood_def, withSurrogateDynamics_trajDensity,
    Real.log_mul hinit.ne' (Finset.prod_pos fun k _ ↦ mul_pos (hπ k) (hq k)).ne',
    Real.log_prod fun k _ ↦ (mul_pos (hπ k) (hq k)).ne']
  have hsum : (∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k) *
      q_θ (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k))) =
      (∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k))) +
        ∑ k : Fin t, (M.withSurrogateDynamics q_θ).stepLogLikelihood
          (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.log_mul (hπ k).ne' (hq k).ne', stepLogLikelihood_def,
      withSurrogateDynamics_transDensity]
  rw [hsum, add_assoc]

/-- Trajectory score decomposition eliminating $\bm{\phi}$-independent initial-state and policy
terms. -/
theorem withSurrogateDynamics_trajScore {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (q_θ : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ)
    (t : ℕ) (π : StochasticPolicy d_s d_a) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m)
    (hinit : 0 < M.initDensity (initState τ))
    (hπ : ∀ k : Fin t, 0 < π (stateAt τ k.castSucc) (actionAt τ k))
    (hq_pos : ∀ᶠ φ' in nhds φ, ∀ k : Fin t,
      0 < q_θ (stateAt τ k.castSucc) (actionAt τ k) φ' (nextStateAt τ k))
    (hq_diff : ∀ k : Fin t, DifferentiableAt ℝ
      ((M.withSurrogateDynamics q_θ).stepLogLikelihood
        (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k)) φ) :
    (M.withSurrogateDynamics q_θ).trajScore t π τ φ =
      ∑ k : Fin t, (M.withSurrogateDynamics q_θ).stepScore
        (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k) φ := by
  let c₀ : ℝ := Real.log (M.initDensity (initState τ)) +
    ∑ k : Fin t, Real.log (π (stateAt τ k.castSucc) (actionAt τ k))
  let g : Fin t → ParamSpace m → ℝ := fun k ↦
    (M.withSurrogateDynamics q_θ).stepLogLikelihood
      (stateAt τ k.castSucc) (actionAt τ k) (nextStateAt τ k)
  have hev : (M.withSurrogateDynamics q_θ).trajLogLikelihood t π τ =ᶠ[nhds φ]
      fun φ' ↦ c₀ + ∑ k : Fin t, g k φ' := by
    filter_upwards [hq_pos] with φ' hφ'
    exact M.withSurrogateDynamics_trajLogLikelihood q_θ t π τ φ' hinit hπ hφ'
  rw [trajScore_def, gradient, hev.fderiv_eq, fderiv_const_add c₀,
    fderiv_fun_sum fun k _ ↦ hq_diff k, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [stepScore_def, gradient]

end HiddenParamMDP

/-- Horizon-$H$ state-rollout carrier equipped with the joint $\ell_2$ Euclidean norm. -/
abbrev StateRollout (d_s H : ℕ) : Type :=
  WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin H ↦ StateSpace d_s))

/-- Horizon-$H$ $\ell_2$ state-rollout prediction deviation between real and model rollouts. -/
def rolloutDeviation {d_s H : ℕ} (s_real s_model : StateRollout d_s H) : ℝ := ‖s_real - s_model‖
theorem rolloutDeviation_def {d_s H : ℕ} (s_real s_model : StateRollout d_s H) :
    rolloutDeviation s_real s_model = ‖s_real - s_model‖ := by rfl

theorem rolloutDeviation_nonneg {d_s H : ℕ} (s_real s_model : StateRollout d_s H) :
    0 ≤ rolloutDeviation s_real s_model := norm_nonneg _

@[simp] theorem rolloutDeviation_self {d_s H : ℕ} (s : StateRollout d_s H) :
    rolloutDeviation s s = 0 := by simp [rolloutDeviation_def]

/-- Online exploration termination criterion on parameter posterior covariance trace and
horizon-$H$ rollout prediction deviation. -/
def ExplorationTerminated {d_s m H : ℕ} (S_cov : Matrix (Fin m) (Fin m) ℝ)
    (s_real s_model : StateRollout d_s H) (δ_var δ_dyn : ℝ) : Prop :=
  S_cov.trace < δ_var ∧ rolloutDeviation s_real s_model < δ_dyn
@[simp] theorem explorationTerminated_iff {d_s m H : ℕ} (S_cov : Matrix (Fin m) (Fin m) ℝ)
    (s_real s_model : StateRollout d_s H) (δ_var δ_dyn : ℝ) :
    ExplorationTerminated S_cov s_real s_model δ_var δ_dyn ↔
      S_cov.trace < δ_var ∧ rolloutDeviation s_real s_model < δ_dyn := by rfl

/-! ### Concrete $C^1$ Affine-Contraction Shortcut Velocity Witness -/

/-- Affine shortcut velocity family $\mathbf{v}_{\alpha, \mathbf{b}}(\mathbf{z}, u, \mathbf{c}, d)
= \alpha \mathbf{z} - \mathbf{b}(\mathbf{c})$. -/
def affineShortcutVelocity {d_s d_a m : ℕ} (α : ℝ)
    (b : CondTuple d_s d_a m → StateSpace d_s) : ShortcutVelocity d_s d_a m :=
  fun z _ c _ ↦ α • z - b c
theorem affineShortcutVelocity_def {d_s d_a m : ℕ} (α : ℝ)
    (b : CondTuple d_s d_a m → StateSpace d_s) (z : StateSpace d_s) (u : ℝ)
    (c : CondTuple d_s d_a m) (d : ℝ) : affineShortcutVelocity α b z u c d = α • z - b c := by rfl

/-- Conditioned $C^1$ diffeomorphism $\bm{\delta} \mapsto (1 - \alpha)\bm{\delta} +
\mathbf{b}(\mathbf{c})$ realizing `shortcutTransport (affineShortcutVelocity α b)` when
$1 - \alpha \ne 0$. -/
def affineShortcutEquiv {d_s d_a m : ℕ} (α : ℝ) (hα : 1 - α ≠ 0)
    (b : CondTuple d_s d_a m → StateSpace d_s) (c : CondTuple d_s d_a m) :
    StateSpace d_s ≃ StateSpace d_s where
  toFun δ := (1 - α) • δ + b c
  invFun x := (1 - α)⁻¹ • (x - b c)
  left_inv δ := by dsimp only; rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα, one_smul]
  right_inv x := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hα, one_smul, sub_add_cancel]

@[simp] theorem affineShortcutEquiv_apply {d_s d_a m : ℕ} (α : ℝ) (hα : 1 - α ≠ 0)
    (b : CondTuple d_s d_a m → StateSpace d_s) (c : CondTuple d_s d_a m) (δ : StateSpace d_s) :
    affineShortcutEquiv α hα b c δ = shortcutTransport (affineShortcutVelocity α b) δ c := by
  change (1 - α) • δ + b c = δ - (α • δ - b c); rw [sub_smul, one_smul]; abel

@[simp] theorem affineShortcutEquiv_symm_apply {d_s d_a m : ℕ} (α : ℝ) (hα : 1 - α ≠ 0)
    (b : CondTuple d_s d_a m → StateSpace d_s) (c : CondTuple d_s d_a m) (x : StateSpace d_s) :
    (affineShortcutEquiv α hα b c).symm x = (1 - α)⁻¹ • (x - b c) := by rfl

theorem contDiff_affineShortcutEquiv {d_s d_a m : ℕ} (α : ℝ) (hα : 1 - α ≠ 0)
    (b : CondTuple d_s d_a m → StateSpace d_s) (c : CondTuple d_s d_a m) :
    ContDiff ℝ 1 (affineShortcutEquiv α hα b c) ∧
      ContDiff ℝ 1 (affineShortcutEquiv α hα b c).symm := by
  have hfwd : (affineShortcutEquiv α hα b c : StateSpace d_s → StateSpace d_s) =
      fun δ ↦ (1 - α) • δ + b c := rfl
  have hinv : ((affineShortcutEquiv α hα b c).symm : StateSpace d_s → StateSpace d_s) =
      fun x ↦ (1 - α)⁻¹ • (x - b c) := rfl
  rw [hfwd, hinv]
  exact ⟨(contDiff_id.const_smul (1 - α)).add contDiff_const,
    (contDiff_id.sub contDiff_const).const_smul (1 - α)⁻¹⟩

/-- Joint verification of the pushforward measure law and exact change-of-variables conditional
log-density on `affineShortcutVelocity` for every contraction $|\alpha| < 1$. -/
theorem affineShortcut_step_logDensity_and_pushforward {d_s d_a m : ℕ} {α : ℝ}
    (hα : |α| < 1) (b : CondTuple d_s d_a m → StateSpace d_s)
    (s : StateSpace d_s) (a : ActionSpace d_a) (φ : ParamSpace m) (s' : StateSpace d_s) :
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hα).2)
    (ProbabilityTheory.stdGaussian (StateSpace d_s)).map
        (fun δ ↦ shortcutNextState (affineShortcutVelocity α b) δ s a φ) =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (shortcutStepDensity (affineShortcutEquiv α h1α b) s a φ y)) ∧
    Real.log (shortcutStepDensity (affineShortcutEquiv α h1α b) s a φ s') =
      Real.log (stdNormalDensity d_s ((1 - α)⁻¹ • (s' - s - b (s, a, φ)))) -
        Real.log |(ContinuousLinearMap.id ℝ (StateSpace d_s) -
          fderiv ℝ (fun z ↦ affineShortcutVelocity α b z 1 (s, a, φ) 1)
            ((1 - α)⁻¹ • (s' - s - b (s, a, φ)))).det| := by
  intro h1α
  obtain ⟨hT, hTsym⟩ := contDiff_affineShortcutEquiv α h1α b (s, a, φ)
  have hnext : (fun δ ↦ shortcutNextState (affineShortcutVelocity α b) δ s a φ) =
      fun δ ↦ s + affineShortcutEquiv α h1α b (s, a, φ) δ :=
    funext fun δ ↦ by rw [shortcutNextState_def, affineShortcutEquiv_apply]
  refine ⟨?_, ?_⟩
  · rw [hnext, map_stdGaussian_add_eq_withDensity_shortcutTransportDensity _ hT hTsym s]; rfl
  · simpa [affineShortcutEquiv_symm_apply] using
      log_shortcutStepDensity (affineShortcutVelocity α b) (affineShortcutEquiv α h1α b)
        s a φ s' (affineShortcutEquiv_apply α h1α b (s, a, φ)) hT hTsym

end Papers.arxiv_2605_12084
end
