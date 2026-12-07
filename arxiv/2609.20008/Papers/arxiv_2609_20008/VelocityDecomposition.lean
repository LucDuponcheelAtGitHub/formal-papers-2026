module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_20008.ParticleFlowMatching
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Interaction Velocity Regression, Self-Driven Losses, and Conditional Mean-Independence

This module formalizes interaction velocity regression (`\label{eq:bf loss}`, Theorem 5.6
`\label{thm:bf loss}`, Appendix A.10) and velocity decomposition gauges (Appendix E, Eqs.
(119)–(124), `\label{velocity decomposition gauges}`) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and
Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under
standard Lean axioms.

## Main declarations

* `interactionCFMLoss`, `interactionMarginalLoss`, `interactionVarianceConst`,
  `interactionMarginalVelocity`,
  `interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp`,
  `interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condDistrib`,
  `isMinOn_interactionCFMLoss_of_condExp`, `isMinOn_interactionCFMLoss_of_condDistrib`:
  interaction velocity regression loss, conditional expectation and `condDistrib` variance
  decompositions, and optimality of the marginal interaction field.
* `selfDrivenCFMLoss`, `selfDrivenMarginalLoss`, `selfDrivenVarianceConst`,
  `selfDrivenMarginalVelocity`, `selfDrivenPairMarginalVelocity`,
  `selfDrivenMarginalLoss_eq_pair_integral`,
  `selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condExp`,
  `selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condDistrib`,
  `isMinOn_selfDrivenCFMLoss_of_condExp`, `isMinOn_selfDrivenCFMLoss_of_condDistrib`:
  self-driven conditional/marginal losses, canonical conditional-distribution velocities, variance
  decomposition, and optimality of `selfDrivenMarginalVelocity`.
* `selfDrivenMarginalVelocity_ae_eq_condExp_pairMarginalVelocity`,
  `selfDrivenMarginalVelocity_ae_eq_condExp_spacetimeMap`,
  `ae_particleMarginalVelocity_selfDrivenPair_eq`,
  `pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction`,
  `pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction_slicewise`,
  `pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff`,
  `pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff_spacetimeMap`,
  `pairMarginalVelocity₁_eq_stateOnly_add_interaction`:
  tower law for `selfDrivenMarginalVelocity`, genuine `(q, x, y)` marginal velocity
  decomposition, necessary and sufficient conditional mean-independence criterion, and state-only
  gauge satisfaction.

## Source correspondence

* Section 5.2 & Appendix A.10 (`\label{eq:bf loss}`, Theorem 5.6 `\label{thm:bf loss}`) ↔
  `interactionCFMLoss`, `interactionMarginalLoss`, `interactionMarginalVelocity`,
  `interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp`,
  `interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condDistrib`,
  `isMinOn_interactionCFMLoss_of_condExp`, `isMinOn_interactionCFMLoss_of_condDistrib`.
* Appendix E (`\label{velocity decomposition gauges}`, Eqs. (119)–(124)) ↔ `selfDrivenCFMLoss`,
  `selfDrivenMarginalLoss`, `selfDrivenVarianceConst`, `selfDrivenMarginalVelocity`,
  `selfDrivenPairMarginalVelocity`,
  `selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condExp`,
  `selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condDistrib`,
  `selfDrivenMarginalLoss_eq_pair_integral`,
  `selfDrivenMarginalVelocity_ae_eq_condExp_pairMarginalVelocity`,
  `ae_particleMarginalVelocity_selfDrivenPair_eq`,
  `pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction_slicewise`,
  `pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff`,
  `pairMarginalVelocity₁_eq_stateOnly_add_interaction`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_20008

/-! ### Section 5.2, Appendix A.10, and Appendix E: Velocity Decomposition Regression and Gauges -/

section VelocityDecomposition

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Interaction conditional flow matching loss $\mathcal{L}_f(\bm{\phi})$. -/
def interactionCFMLoss (q : Measure ((E × E) × (E × E))) (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_ϕ : ℝ → E × E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖f_ϕ t (x ω t, y ω t) - f_cond t (x ω t, y ω t) ω‖ ^ 2 ∂q

@[grind =]
theorem interactionCFMLoss_def (q : Measure ((E × E) × (E × E))) (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_ϕ : ℝ → E × E → E) :
    interactionCFMLoss q x y f_cond f_ϕ = ∫ t in Ioo (0 : ℝ) 1,
      ∫ ω, ‖f_ϕ t (x ω t, y ω t) - f_cond t (x ω t, y ω t) ω‖ ^ 2 ∂q := rfl

/-- Interaction marginal flow matching loss. -/
def interactionMarginalLoss (π : ℝ → Measure (E × E)) (f_marg f_ϕ : ℝ → E × E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ p, ‖f_ϕ t p - f_marg t p‖ ^ 2 ∂(π t)

@[grind =]
theorem interactionMarginalLoss_def (π : ℝ → Measure (E × E)) (f_marg f_ϕ : ℝ → E × E → E) :
    interactionMarginalLoss π f_marg f_ϕ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ p, ‖f_ϕ t p - f_marg t p‖ ^ 2 ∂(π t) := rfl

/-- `interactionMarginalLoss` is always non-negative. -/
theorem interactionMarginalLoss_nonneg (π : ℝ → Measure (E × E)) (f_marg f_ϕ : ℝ → E × E → E) :
    0 ≤ interactionMarginalLoss π f_marg f_ϕ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `interactionMarginalLoss` vanishes at `f_ϕ = f_marg`. -/
@[simp]
theorem interactionMarginalLoss_self (π : ℝ → Measure (E × E)) (f_marg : ℝ → E × E → E) :
    interactionMarginalLoss π f_marg f_marg = 0 := by simp [interactionMarginalLoss_def]

/-- The $\bm{\phi}$-independent conditional interaction variance constant. -/
def interactionVarianceConst (q : Measure ((E × E) × (E × E))) (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_marg : ℝ → E × E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ((∫ ω, ‖f_cond t (x ω t, y ω t) ω‖ ^ 2 ∂q) -
    ∫ p, ‖f_marg t p‖ ^ 2 ∂(pairMarginalFlow q x y t))

@[grind =]
theorem interactionVarianceConst_def (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_marg : ℝ → E × E → E) :
    interactionVarianceConst q x y f_cond f_marg = ∫ t in Ioo (0 : ℝ) 1,
      ((∫ ω, ‖f_cond t (x ω t, y ω t) ω‖ ^ 2 ∂q) -
        ∫ p, ‖f_marg t p‖ ^ 2 ∂(pairMarginalFlow q x y t)) := rfl

/-- Canonical conditional-distribution marginal interaction velocity field
$\bm{f}_t(\bm{x}, \bm{y}) = \mathbb{E}[\bm{f}_t(\bm{x}, \bm{y} \mid \omega) \mid
(\bm{X}_t, \bm{Y}_t) = (\bm{x}, \bm{y})]$. -/
def interactionMarginalVelocity [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (t : ℝ) (p : E × E) : E :=
  ∫ v, v ∂(ProbabilityTheory.condDistrib
    (fun r : ℝ × ((E × E) × (E × E)) ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
    (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)))
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, p))

@[grind =]
theorem interactionMarginalVelocity_def [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (t : ℝ) (p : E × E) :
    interactionMarginalVelocity q x y f_cond t p =
      ∫ v, v ∂(ProbabilityTheory.condDistrib
        (fun r : ℝ × ((E × E) × (E × E)) ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
        (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, p)) := rfl

private lemma stronglyMeasurable_interactionMarginalVelocity [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q] (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) :
    StronglyMeasurable (Function.uncurry (interactionMarginalVelocity q x y f_cond)) :=
  (measurable_snd (α := ℝ × (E × E))).stronglyMeasurable.integral_condDistrib

private lemma interactionMarginalVelocity_ae_eq_condExp [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E)
    (hf_cond_asm : AEStronglyMeasurable
      (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_cond_sq : Integrable (fun r ↦ ‖f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (fun r ↦ interactionMarginalVelocity q x y f_cond r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))) inferInstance] :=
  (ProbabilityTheory.condExp_ae_eq_integral_condDistrib'
    (measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap))
    (integrable_of_norm_sq_integrable hf_cond_asm hf_cond_sq)).symm

/-- **Interaction Velocity Loss Decomposition via Conditional Expectation**: whenever `f_marg` is
jointly measurable and agrees a.e. with the conditional expectation of `f_cond` given
`(t, (x ω t, y ω t))`,
$\mathcal{L}_f(\bm{\phi}) = \mathcal{L}_{f\text{-}\mathrm{marg}}(\bm{\phi}) + C_f$
without any assumed projection hypothesis. -/
theorem interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    {f_cond : ℝ → E × E → (E × E) × (E × E) → E} {f_marg f_ϕ : ℝ → E × E → E}
    (hf_marg_meas : Measurable (Function.uncurry f_marg))
    (hf_ϕ_meas : Measurable (Function.uncurry f_ϕ))
    (hf_cond_asm : AEStronglyMeasurable
      (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_cond_sq : Integrable (fun r ↦ ‖f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_ϕ_sq : Integrable (fun r ↦ ‖f_ϕ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_condExp : (fun r ↦ f_marg r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))) inferInstance]) :
    interactionCFMLoss q x y f_cond f_ϕ =
      interactionMarginalLoss (pairMarginalFlow q x y) f_marg f_ϕ +
        interactionVarianceConst q x y f_cond f_marg := by
  rw [interactionCFMLoss_def, interactionMarginalLoss_def, interactionVarianceConst_def]
  simp_rw [pairMarginalFlow_def]
  exact integral_cfm_eq_marginal_add_const_of_condExp q (fun ω t ↦ (x ω t, y ω t))
    (hxy.1.prodMk hxy.2.1) hf_ϕ_meas hf_marg_meas.stronglyMeasurable
    (u_target := fun t ω ↦ f_cond t (x ω t, y ω t) ω)
    hf_cond_asm hf_cond_sq hf_ϕ_sq hf_condExp

/-- **Interaction Velocity Loss Decomposition for `interactionMarginalVelocity` (`condDistrib`)**:
instantiates `interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp` on the canonical
`condDistrib` conditional interaction field `interactionMarginalVelocity q x y f_cond`. -/
theorem interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condDistrib
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) {f_ϕ : ℝ → E × E → E}
    (hf_ϕ_meas : Measurable (Function.uncurry f_ϕ))
    (hf_cond_asm : AEStronglyMeasurable
      (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_cond_sq : Integrable (fun r ↦ ‖f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_ϕ_sq : Integrable (fun r ↦ ‖f_ϕ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    interactionCFMLoss q x y f_cond f_ϕ =
      interactionMarginalLoss (pairMarginalFlow q x y)
          (interactionMarginalVelocity q x y f_cond) f_ϕ +
        interactionVarianceConst q x y f_cond (interactionMarginalVelocity q x y f_cond) :=
  interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp q hxy
    (stronglyMeasurable_interactionMarginalVelocity q x y f_cond).measurable hf_ϕ_meas
    hf_cond_asm hf_cond_sq hf_ϕ_sq
    (interactionMarginalVelocity_ae_eq_condExp q hxy f_cond hf_cond_asm hf_cond_sq)

private theorem isMinOn_interactionCFMLoss (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_marg f_ϕ : ℝ → E × E → E)
    (heq_ϕ : interactionCFMLoss q x y f_cond f_ϕ =
      interactionMarginalLoss (pairMarginalFlow q x y) f_marg f_ϕ +
        interactionVarianceConst q x y f_cond f_marg)
    (heq_marg : interactionCFMLoss q x y f_cond f_marg =
      interactionMarginalLoss (pairMarginalFlow q x y) f_marg f_marg +
        interactionVarianceConst q x y f_cond f_marg) :
    interactionCFMLoss q x y f_cond f_marg ≤ interactionCFMLoss q x y f_cond f_ϕ ∧
      interactionCFMLoss q x y f_cond f_marg = interactionVarianceConst q x y f_cond f_marg := by
  have hself : interactionCFMLoss q x y f_cond f_marg =
      interactionVarianceConst q x y f_cond f_marg := by
    rw [heq_marg, interactionMarginalLoss_self, zero_add]
  refine ⟨?_, hself⟩
  rw [hself, heq_ϕ]; linarith [interactionMarginalLoss_nonneg (pairMarginalFlow q x y) f_marg f_ϕ]

/-- **Optimality of Conditional-Expectation Interaction Velocity for `interactionCFMLoss`**:
any measurable conditional expectation `f_marg` of `f_cond` given `(t, (x ω t, y ω t))` minimizes
`interactionCFMLoss` over all measurable square-integrable interaction fields `f_ϕ`. -/
theorem isMinOn_interactionCFMLoss_of_condExp
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_marg f_ϕ : ℝ → E × E → E)
    (hf_marg_meas : Measurable (Function.uncurry f_marg))
    (hf_ϕ_meas : Measurable (Function.uncurry f_ϕ))
    (hf_cond_asm : AEStronglyMeasurable
      (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_cond_sq : Integrable (fun r ↦ ‖f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_ϕ_sq : Integrable (fun r ↦ ‖f_ϕ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_condExp : (fun r ↦ f_marg r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))) inferInstance]) :
    interactionCFMLoss q x y f_cond f_marg ≤ interactionCFMLoss q x y f_cond f_ϕ ∧
      interactionCFMLoss q x y f_cond f_marg = interactionVarianceConst q x y f_cond f_marg := by
  have hG : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)) :=
    measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hf_marg_sq := integrable_norm_sq_of_ae_eq_condExp hf_condExp
    (hf_marg_meas.stronglyMeasurable.comp_measurable hG).aestronglyMeasurable hf_cond_sq
  exact isMinOn_interactionCFMLoss q x y f_cond f_marg f_ϕ
    (interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp q hxy
      hf_marg_meas hf_ϕ_meas hf_cond_asm hf_cond_sq hf_ϕ_sq hf_condExp)
    (interactionCFMLoss_eq_interactionMarginalLoss_add_const_of_condExp q hxy
      hf_marg_meas hf_marg_meas hf_cond_asm hf_cond_sq hf_marg_sq hf_condExp)

/-- **Minimality of `interactionMarginalVelocity` (`condDistrib`) for `interactionCFMLoss`**:
`interactionMarginalVelocity q x y f_cond` minimizes `interactionCFMLoss` over all measurable
square-integrable interaction fields `f_ϕ`. -/
theorem isMinOn_interactionCFMLoss_of_condDistrib
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E) (f_ϕ : ℝ → E × E → E)
    (hf_ϕ_meas : Measurable (Function.uncurry f_ϕ))
    (hf_cond_asm : AEStronglyMeasurable
      (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_cond_sq : Integrable (fun r ↦ ‖f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_ϕ_sq : Integrable (fun r ↦ ‖f_ϕ r.1 (x r.2 r.1, y r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    interactionCFMLoss q x y f_cond (interactionMarginalVelocity q x y f_cond) ≤
        interactionCFMLoss q x y f_cond f_ϕ ∧
      interactionCFMLoss q x y f_cond (interactionMarginalVelocity q x y f_cond) =
        interactionVarianceConst q x y f_cond (interactionMarginalVelocity q x y f_cond) :=
  isMinOn_interactionCFMLoss_of_condExp q hxy f_cond (interactionMarginalVelocity q x y f_cond) f_ϕ
    (stronglyMeasurable_interactionMarginalVelocity q x y f_cond).measurable hf_ϕ_meas
    hf_cond_asm hf_cond_sq hf_ϕ_sq
    (interactionMarginalVelocity_ae_eq_condExp q hxy f_cond hf_cond_asm hf_cond_sq)

/-- Self-driven conditional flow matching loss $\mathcal{L}_b(\bm{\theta})$. -/
def selfDrivenCFMLoss (q : Measure ((E × E) × (E × E))) (x : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_θ : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖b_θ t (x ω t) - b_cond t (x ω t) ω‖ ^ 2 ∂q

@[grind =]
theorem selfDrivenCFMLoss_def (q : Measure ((E × E) × (E × E))) (x : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_θ : ℝ → E → E) :
    selfDrivenCFMLoss q x b_cond b_θ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ ω, ‖b_θ t (x ω t) - b_cond t (x ω t) ω‖ ^ 2 ∂q := rfl

/-- Self-driven single-particle marginal loss. -/
def selfDrivenMarginalLoss (ρ : ℝ → Measure E) (b_marg b_θ : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ∫ a, ‖b_θ t a - b_marg t a‖ ^ 2 ∂(ρ t)

@[grind =]
theorem selfDrivenMarginalLoss_def (ρ : ℝ → Measure E) (b_marg b_θ : ℝ → E → E) :
    selfDrivenMarginalLoss ρ b_marg b_θ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ a, ‖b_θ t a - b_marg t a‖ ^ 2 ∂(ρ t) := rfl

/-- `selfDrivenMarginalLoss` is always non-negative. -/
theorem selfDrivenMarginalLoss_nonneg (ρ : ℝ → Measure E) (b_marg b_θ : ℝ → E → E) :
    0 ≤ selfDrivenMarginalLoss ρ b_marg b_θ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `selfDrivenMarginalLoss` vanishes at `b_θ = b_marg`. -/
@[simp]
theorem selfDrivenMarginalLoss_self (ρ : ℝ → Measure E) (b_marg : ℝ → E → E) :
    selfDrivenMarginalLoss ρ b_marg b_marg = 0 := by simp [selfDrivenMarginalLoss_def]

/-- Integrating $\|\bm{b}_{\bm{\theta}}(t, \bm{x}) - \bm{b}_t(\bm{x})\|^2$ against $\pi_t$ is
identical to integrating against $\rho_t = (\pi_t)_{\# \mathrm{fst}}$. -/
theorem selfDrivenMarginalLoss_eq_pair_integral (π : ℝ → Measure (E × E)) (b_marg b_θ : ℝ → E → E)
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun a ↦ ‖b_θ t a - b_marg t a‖ ^ 2) (particleMarginalFlow π t)) :
    selfDrivenMarginalLoss (particleMarginalFlow π) b_marg b_θ =
      ∫ t in Ioo (0 : ℝ) 1, ∫ p, ‖b_θ t p.1 - b_marg t p.1‖ ^ 2 ∂(π t) := by
  rw [selfDrivenMarginalLoss_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [particleMarginalFlow_def, Measure.fst, integral_map measurable_fst.aemeasurable (hm t ht)]

/-- The $\bm{\theta}$-independent conditional self-driven velocity variance constant. -/
def selfDrivenVarianceConst (q : Measure ((E × E) × (E × E)))
    (x : (E × E) × (E × E) → ℝ → E) (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (b_marg : ℝ → E → E) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, ((∫ ω, ‖b_cond t (x ω t) ω‖ ^ 2 ∂q) -
    ∫ a, ‖b_marg t a‖ ^ 2 ∂(q.map (fun ω ↦ x ω t)))

@[grind =]
theorem selfDrivenVarianceConst_def (q : Measure ((E × E) × (E × E)))
    (x : (E × E) × (E × E) → ℝ → E) (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (b_marg : ℝ → E → E) :
    selfDrivenVarianceConst q x b_cond b_marg = ∫ t in Ioo (0 : ℝ) 1,
      ((∫ ω, ‖b_cond t (x ω t) ω‖ ^ 2 ∂q) -
        ∫ a, ‖b_marg t a‖ ^ 2 ∂(q.map (fun ω ↦ x ω t))) := rfl

omit [NormedAddCommGroup E] in
private lemma particleMarginalFlow_pairMarginalFlow_of_measurable
    (q : Measure ((E × E) × (E × E))) {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y)) (t : ℝ) :
    particleMarginalFlow (pairMarginalFlow q x y) t = q.map (fun ω ↦ x ω t) := by
  have hxt : Measurable fun ω : (E × E) × (E × E) ↦ x ω t := hx.comp measurable_prodMk_right
  have hyt : Measurable fun ω : (E × E) × (E × E) ↦ y ω t := hy.comp measurable_prodMk_right
  rw [particleMarginalFlow_def, pairMarginalFlow_def, Measure.fst_map_prodMk hxt hyt]

/-- Rewrites the marginal integral in `selfDrivenVarianceConst` in terms of
`particleMarginalFlow (pairMarginalFlow q x y)`. -/
theorem selfDrivenVarianceConst_eq_particleMarginalFlow (q : Measure ((E × E) × (E × E)))
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_marg : ℝ → E → E) :
    selfDrivenVarianceConst q x b_cond b_marg = ∫ t in Ioo (0 : ℝ) 1,
      ((∫ ω, ‖b_cond t (x ω t) ω‖ ^ 2 ∂q) -
        ∫ a, ‖b_marg t a‖ ^ 2 ∂(particleMarginalFlow (pairMarginalFlow q x y) t)) := by
  rw [selfDrivenVarianceConst_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [← particleMarginalFlow_pairMarginalFlow_of_measurable q hx hy t]

/-- Canonical conditional-distribution marginal self-driven velocity field
$\bm{b}_t(\bm{x}) = \mathbb{E}[\bm{b}_t(\bm{X}_t \mid \omega) \mid \bm{X}_t = \bm{x}]$. -/
def selfDrivenMarginalVelocity [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (t : ℝ) (a : E) : E :=
  ∫ v, v ∂(ProbabilityTheory.condDistrib
    (fun r : ℝ × ((E × E) × (E × E)) ↦ b_cond r.1 (x r.2 r.1) r.2)
    (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, x r.2 r.1))
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, a))

@[grind =]
theorem selfDrivenMarginalVelocity_def [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (t : ℝ) (a : E) :
    selfDrivenMarginalVelocity q x b_cond t a =
      ∫ v, v ∂(ProbabilityTheory.condDistrib
        (fun r : ℝ × ((E × E) × (E × E)) ↦ b_cond r.1 (x r.2 r.1) r.2)
        (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, x r.2 r.1))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, a)) := rfl

/-- Canonical pair-conditioned self-driven marginal velocity field
$\mathbb{E}[\bm{b}_t(\bm{X}_t \mid \omega) \mid \bm{X}_t = \bm{x}, \bm{Y}_t = \bm{y}]$. -/
def selfDrivenPairMarginalVelocity [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (t : ℝ) (p : E × E) : E :=
  ∫ v, v ∂(ProbabilityTheory.condDistrib
    (fun r : ℝ × ((E × E) × (E × E)) ↦ b_cond r.1 (x r.2 r.1) r.2)
    (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)))
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, p))

@[grind =]
theorem selfDrivenPairMarginalVelocity_def [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (t : ℝ) (p : E × E) :
    selfDrivenPairMarginalVelocity q x y b_cond t p =
      ∫ v, v ∂(ProbabilityTheory.condDistrib
        (fun r : ℝ × ((E × E) × (E × E)) ↦ b_cond r.1 (x r.2 r.1) r.2)
        (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod q) (t, p)) := rfl

private lemma stronglyMeasurable_selfDrivenMarginalVelocity [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q] (x : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) :
    StronglyMeasurable (Function.uncurry (selfDrivenMarginalVelocity q x b_cond)) :=
  (measurable_snd (α := ℝ × E)).stronglyMeasurable.integral_condDistrib

private lemma stronglyMeasurable_selfDrivenPairMarginalVelocity [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E) (b_cond : ℝ → E → (E × E) × (E × E) → E) :
    StronglyMeasurable (Function.uncurry (selfDrivenPairMarginalVelocity q x y b_cond)) :=
  (measurable_snd (α := ℝ × (E × E))).stronglyMeasurable.integral_condDistrib

private lemma selfDrivenMarginalVelocity_ae_eq_condExp [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x : (E × E) × (E × E) → ℝ → E} (hx : Measurable (Function.uncurry x))
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (fun r ↦ selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, x r.2 r.1)) inferInstance] :=
  (ProbabilityTheory.condExp_ae_eq_integral_condDistrib'
    (measurable_fst.prodMk (hx.comp measurable_swap)) hb_int).symm

private lemma selfDrivenPairMarginalVelocity_ae_eq_condExp [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))) inferInstance] :=
  (ProbabilityTheory.condExp_ae_eq_integral_condDistrib'
    (measurable_fst.prodMk ((hx.prodMk hy).comp measurable_swap)) hb_int).symm

private theorem selfDrivenCFMLoss_eq_map_add_const_of_condExp
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x : (E × E) × (E × E) → ℝ → E} (hx : Measurable (Function.uncurry x))
    {b_cond : ℝ → E → (E × E) × (E × E) → E} {b_marg b_θ : ℝ → E → E}
    (hb_marg_meas : Measurable (Function.uncurry b_marg))
    (hb_θ_meas : Measurable (Function.uncurry b_θ))
    (hb_cond_asm : AEStronglyMeasurable
      (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_cond_sq : Integrable (fun r ↦ ‖b_cond r.1 (x r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_θ_sq : Integrable (fun r ↦ ‖b_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_condExp : (fun r ↦ b_marg r.1 (x r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, x r.2 r.1)) inferInstance]) :
    selfDrivenCFMLoss q x b_cond b_θ =
      selfDrivenMarginalLoss (fun t ↦ q.map (fun ω ↦ x ω t)) b_marg b_θ +
        selfDrivenVarianceConst q x b_cond b_marg := by
  rw [selfDrivenCFMLoss_def, selfDrivenMarginalLoss_def, selfDrivenVarianceConst_def]
  exact integral_cfm_eq_marginal_add_const_of_condExp q x hx hb_θ_meas
    hb_marg_meas.stronglyMeasurable (u_target := fun t ω ↦ b_cond t (x ω t) ω)
    hb_cond_asm hb_cond_sq hb_θ_sq hb_condExp

/-- **Self-Driven Velocity Loss Decomposition via Conditional Expectation**: whenever `b_marg` is
jointly measurable and agrees a.e. with the conditional expectation of `b_cond` given `(t, x ω t)`,
$\mathcal{L}_b(\bm{\theta}) = \mathcal{L}_{b\text{-}\mathrm{marg}}(\bm{\theta}) + C_b$
with single-particle marginal flow `particleMarginalFlow (pairMarginalFlow q x y)`. -/
theorem selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condExp
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    {b_cond : ℝ → E → (E × E) × (E × E) → E} {b_marg b_θ : ℝ → E → E}
    (hb_marg_meas : Measurable (Function.uncurry b_marg))
    (hb_θ_meas : Measurable (Function.uncurry b_θ))
    (hb_cond_asm : AEStronglyMeasurable
      (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_cond_sq : Integrable (fun r ↦ ‖b_cond r.1 (x r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_θ_sq : Integrable (fun r ↦ ‖b_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_condExp : (fun r ↦ b_marg r.1 (x r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, x r.2 r.1)) inferInstance]) :
    selfDrivenCFMLoss q x b_cond b_θ =
      selfDrivenMarginalLoss (particleMarginalFlow (pairMarginalFlow q x y)) b_marg b_θ +
        selfDrivenVarianceConst q x b_cond b_marg := by
  have h := selfDrivenCFMLoss_eq_map_add_const_of_condExp q hx hb_marg_meas hb_θ_meas
    hb_cond_asm hb_cond_sq hb_θ_sq hb_condExp
  have hrho : particleMarginalFlow (pairMarginalFlow q x y) = fun t ↦ q.map (fun ω ↦ x ω t) :=
    funext fun t ↦ particleMarginalFlow_pairMarginalFlow_of_measurable q hx hy t
  rwa [hrho]

/-- **Self-Driven Velocity Loss Decomposition for `selfDrivenMarginalVelocity` (`condDistrib`)**:
instantiates `selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condExp` on the canonical
`condDistrib` conditional self-driven field `selfDrivenMarginalVelocity q x b_cond`. -/
theorem selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condDistrib
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E) {b_θ : ℝ → E → E}
    (hb_θ_meas : Measurable (Function.uncurry b_θ))
    (hb_cond_asm : AEStronglyMeasurable
      (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_cond_sq : Integrable (fun r ↦ ‖b_cond r.1 (x r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_θ_sq : Integrable (fun r ↦ ‖b_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    selfDrivenCFMLoss q x b_cond b_θ =
      selfDrivenMarginalLoss (particleMarginalFlow (pairMarginalFlow q x y))
          (selfDrivenMarginalVelocity q x b_cond) b_θ +
        selfDrivenVarianceConst q x b_cond (selfDrivenMarginalVelocity q x b_cond) :=
  selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condExp q hx hy
    (stronglyMeasurable_selfDrivenMarginalVelocity q x b_cond).measurable hb_θ_meas
    hb_cond_asm hb_cond_sq hb_θ_sq
    (selfDrivenMarginalVelocity_ae_eq_condExp q hx b_cond
      (integrable_of_norm_sq_integrable hb_cond_asm hb_cond_sq))

/-- **Self-Driven Velocity Loss Decomposition on Pair Marginal Flow**: expresses
`selfDrivenCFMLoss q x b_cond b_θ` as the time-integrated pair-marginal expectation of
$\|\bm{b}_{\bm{\theta}}(t, \bm{x}) - \bm{b}_t(\bm{x})\|^2$ under `pairMarginalFlow q x y` plus
`selfDrivenVarianceConst`. -/
theorem selfDrivenCFMLoss_eq_pair_integral_add_const_of_condDistrib
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E) {b_θ : ℝ → E → E}
    (hb_θ_meas : Measurable (Function.uncurry b_θ))
    (hb_cond_asm : AEStronglyMeasurable
      (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_cond_sq : Integrable (fun r ↦ ‖b_cond r.1 (x r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_θ_sq : Integrable (fun r ↦ ‖b_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    selfDrivenCFMLoss q x b_cond b_θ =
      (∫ t in Ioo (0 : ℝ) 1,
          ∫ p, ‖b_θ t p.1 - selfDrivenMarginalVelocity q x b_cond t p.1‖ ^ 2
            ∂(pairMarginalFlow q x y t)) +
        selfDrivenVarianceConst q x b_cond (selfDrivenMarginalVelocity q x b_cond) := by
  have hbm := stronglyMeasurable_selfDrivenMarginalVelocity q x b_cond
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
      (fun a ↦ ‖b_θ t a - selfDrivenMarginalVelocity q x b_cond t a‖ ^ 2)
      (particleMarginalFlow (pairMarginalFlow q x y) t) := fun t _ ↦
    (((hb_θ_meas.comp measurable_prodMk_left).sub
      (hbm.measurable.comp measurable_prodMk_left)).norm.pow_const 2).aestronglyMeasurable
  rw [selfDrivenCFMLoss_eq_selfDrivenMarginalLoss_add_const_of_condDistrib q hx hy b_cond
    hb_θ_meas hb_cond_asm hb_cond_sq hb_θ_sq,
    selfDrivenMarginalLoss_eq_pair_integral (pairMarginalFlow q x y)
      (selfDrivenMarginalVelocity q x b_cond) b_θ hm]

private theorem isMinOn_selfDrivenCFMLoss (q : Measure ((E × E) × (E × E)))
    (x : (E × E) × (E × E) → ℝ → E)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_marg b_θ : ℝ → E → E)
    (heq_θ : selfDrivenCFMLoss q x b_cond b_θ =
      selfDrivenMarginalLoss (fun t ↦ q.map (fun ω ↦ x ω t)) b_marg b_θ +
        selfDrivenVarianceConst q x b_cond b_marg)
    (heq_marg : selfDrivenCFMLoss q x b_cond b_marg =
      selfDrivenMarginalLoss (fun t ↦ q.map (fun ω ↦ x ω t)) b_marg b_marg +
        selfDrivenVarianceConst q x b_cond b_marg) :
    selfDrivenCFMLoss q x b_cond b_marg ≤ selfDrivenCFMLoss q x b_cond b_θ ∧
      selfDrivenCFMLoss q x b_cond b_marg = selfDrivenVarianceConst q x b_cond b_marg := by
  have hself : selfDrivenCFMLoss q x b_cond b_marg =
      selfDrivenVarianceConst q x b_cond b_marg := by
    rw [heq_marg, selfDrivenMarginalLoss_self, zero_add]
  refine ⟨?_, hself⟩
  rw [hself, heq_θ]
  linarith [selfDrivenMarginalLoss_nonneg (fun t ↦ q.map (fun ω ↦ x ω t)) b_marg b_θ]

/-- **Optimality of Conditional-Expectation Self-Driven Velocity for `selfDrivenCFMLoss`**:
any measurable conditional expectation `b_marg` of `b_cond` given `(t, x ω t)` minimizes
`selfDrivenCFMLoss` over all measurable square-integrable self-driven fields `b_θ`. -/
theorem isMinOn_selfDrivenCFMLoss_of_condExp
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x : (E × E) × (E × E) → ℝ → E} (hx : Measurable (Function.uncurry x))
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_marg b_θ : ℝ → E → E)
    (hb_marg_meas : Measurable (Function.uncurry b_marg))
    (hb_θ_meas : Measurable (Function.uncurry b_θ))
    (hb_cond_asm : AEStronglyMeasurable
      (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_cond_sq : Integrable (fun r ↦ ‖b_cond r.1 (x r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_θ_sq : Integrable (fun r ↦ ‖b_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_condExp : (fun r ↦ b_marg r.1 (x r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
        MeasurableSpace.comap (fun r ↦ (r.1, x r.2 r.1)) inferInstance]) :
    selfDrivenCFMLoss q x b_cond b_marg ≤ selfDrivenCFMLoss q x b_cond b_θ ∧
      selfDrivenCFMLoss q x b_cond b_marg = selfDrivenVarianceConst q x b_cond b_marg := by
  have hG : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, x r.2 r.1) :=
    measurable_fst.prodMk (hx.comp measurable_swap)
  have hb_marg_sq := integrable_norm_sq_of_ae_eq_condExp hb_condExp
    (hb_marg_meas.stronglyMeasurable.comp_measurable hG).aestronglyMeasurable hb_cond_sq
  exact isMinOn_selfDrivenCFMLoss q x b_cond b_marg b_θ
    (selfDrivenCFMLoss_eq_map_add_const_of_condExp q hx
      hb_marg_meas hb_θ_meas hb_cond_asm hb_cond_sq hb_θ_sq hb_condExp)
    (selfDrivenCFMLoss_eq_map_add_const_of_condExp q hx
      hb_marg_meas hb_marg_meas hb_cond_asm hb_cond_sq hb_marg_sq hb_condExp)

/-- **Minimality of `selfDrivenMarginalVelocity` (`condDistrib`) for `selfDrivenCFMLoss`**:
`selfDrivenMarginalVelocity q x b_cond` achieves the minimum `selfDrivenVarianceConst` of
`selfDrivenCFMLoss q x b_cond` over all measurable square-integrable self-driven fields `b_θ`. -/
theorem isMinOn_selfDrivenCFMLoss_of_condDistrib
    [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x : (E × E) × (E × E) → ℝ → E} (hx : Measurable (Function.uncurry x))
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_θ : ℝ → E → E)
    (hb_θ_meas : Measurable (Function.uncurry b_θ))
    (hb_cond_asm : AEStronglyMeasurable
      (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_cond_sq : Integrable (fun r ↦ ‖b_cond r.1 (x r.2 r.1) r.2‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_θ_sq : Integrable (fun r ↦ ‖b_θ r.1 (x r.2 r.1)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    selfDrivenCFMLoss q x b_cond (selfDrivenMarginalVelocity q x b_cond) ≤
        selfDrivenCFMLoss q x b_cond b_θ ∧
      selfDrivenCFMLoss q x b_cond (selfDrivenMarginalVelocity q x b_cond) =
        selfDrivenVarianceConst q x b_cond (selfDrivenMarginalVelocity q x b_cond) :=
  isMinOn_selfDrivenCFMLoss_of_condExp q hx b_cond (selfDrivenMarginalVelocity q x b_cond) b_θ
    (stronglyMeasurable_selfDrivenMarginalVelocity q x b_cond).measurable hb_θ_meas
    hb_cond_asm hb_cond_sq hb_θ_sq
    (selfDrivenMarginalVelocity_ae_eq_condExp q hx b_cond
      (integrable_of_norm_sq_integrable hb_cond_asm hb_cond_sq))

/-! #### Tower Identity and Genuine Conditional Mean-Independence Criterion -/

private lemma ae_prod_iff_ae_pairMarginalFlow [BorelSpace E]
    [SecondCountableTopology E] (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    {F G : ℝ → E × E → E}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) :
    (fun r : ℝ × ((E × E) × (E × E)) ↦ F r.1 (x r.2 r.1, y r.2 r.1))
        =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
        (fun r ↦ G r.1 (x r.2 r.1, y r.2 r.1)) ↔
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        F t =ᵐ[pairMarginalFlow q x y t] G t := by
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hΓ : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)) :=
    measurable_fst.prodMk ((hx.prodMk hy).comp measurable_swap)
  have heq_t (t : ℝ) :
      ((fun ω ↦ F t (x ω t, y ω t)) =ᵐ[q] fun ω ↦ G t (x ω t, y ω t)) ↔
        F t =ᵐ[pairMarginalFlow q x y t] G t := by
    have hFt : Measurable (F t) := hF.comp measurable_prodMk_left
    have hGt : Measurable (G t) := hG.comp measurable_prodMk_left
    have hΓt : Measurable fun ω ↦ (x ω t, y ω t) :=
      (hx.comp measurable_prodMk_right).prodMk (hy.comp measurable_prodMk_right)
    rw [pairMarginalFlow_def]
    exact (ae_map_iff hΓt.aemeasurable (measurableSet_eq_fun hFt hGt)).symm
  constructor
  · intro h
    filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
    exact (heq_t t).1 ht
  · intro h
    let S : Set (ℝ × ((E × E) × (E × E))) :=
      {r | F r.1 (x r.2 r.1, y r.2 r.1) ≠ G r.1 (x r.2 r.1, y r.2 r.1)}
    have hS : MeasurableSet S :=
      (measurableSet_eq_fun (hF.comp hΓ) (hG.comp hΓ)).compl
    refine ae_iff.2 ?_
    change (μT.prod q) S = 0
    rw [Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with t ht
    exact ae_iff.1 ((heq_t t).2 ht)

/-- **Tower Identity on Product Space**: `selfDrivenMarginalVelocity` is a.e. the conditional
expectation of `selfDrivenPairMarginalVelocity` given `(t, x ω t)` on `(Ioo 0 1).prod q`. -/
theorem selfDrivenMarginalVelocity_ae_eq_condExp_pairMarginalVelocity [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (fun r ↦ selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)[
        fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1) |
        MeasurableSpace.comap (fun r ↦ (r.1, x r.2 r.1)) inferInstance] := by
  let M := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  let G₁ : ℝ × ((E × E) × (E × E)) → ℝ × E := fun r ↦ (r.1, x r.2 r.1)
  let G₂ : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hx.prodMk hy).comp measurable_swap)
  have hm₁₂ : MeasurableSpace.comap G₁ inferInstance ≤ MeasurableSpace.comap G₂ inferInstance := by
    change MeasurableSpace.comap ((fun z : ℝ × (E × E) ↦ (z.1, z.2.1)) ∘ G₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst.prodMk measurable_snd.fst).comap_le
  have hm₂ : MeasurableSpace.comap G₂ inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ((E × E) × (E × E)))) := hG₂.comap_le
  have hb₁ := selfDrivenMarginalVelocity_ae_eq_condExp q hx b_cond hb_int
  have hb₂ := selfDrivenPairMarginalVelocity_ae_eq_condExp q hx hy b_cond hb_int
  have htower : M[M[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 | MeasurableSpace.comap G₂ inferInstance] |
      MeasurableSpace.comap G₁ inferInstance] =ᵐ[M]
      M[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 | MeasurableSpace.comap G₁ inferInstance] :=
    condExp_condExp_of_le hm₁₂ hm₂
  exact hb₁.trans (htower.symm.trans (condExp_congr_ae hb₂.symm))

/-- **Tower Identity on Spacetime Pushforward Law**: on `ν = ((Ioo 0 1).prod q).map G₂`,
`selfDrivenMarginalVelocity` composed with `(t, p.1)` is a.e. the conditional expectation of
`selfDrivenPairMarginalVelocity` given `(t, p.1)`. -/
theorem selfDrivenMarginalVelocity_ae_eq_condExp_spacetimeMap [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    let M := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
    let G₂ : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
    let ν := M.map G₂
    (fun z : ℝ × (E × E) ↦ selfDrivenMarginalVelocity q x b_cond z.1 z.2.1)
      =ᵐ[ν]
      ν[Function.uncurry (selfDrivenPairMarginalVelocity q x y b_cond) |
        MeasurableSpace.comap (fun z : ℝ × (E × E) ↦ (z.1, z.2.1)) inferInstance] := by
  intro M G₂ ν
  let π₁₂ : ℝ × (E × E) → ℝ × E := fun z ↦ (z.1, z.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk measurable_snd.fst
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hx.prodMk hy).comp measurable_swap)
  have hb₁_sm := stronglyMeasurable_selfDrivenMarginalVelocity q x b_cond
  have hb₂_sm := stronglyMeasurable_selfDrivenPairMarginalVelocity q x y b_cond
  have hb₁_ce := selfDrivenMarginalVelocity_ae_eq_condExp q hx b_cond hb_int
  have hb₂_ce := selfDrivenPairMarginalVelocity_ae_eq_condExp q hx hy b_cond hb_int
  have hb₁_M_int : Integrable (fun r ↦ selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1)) M :=
    integrable_condExp.congr hb₁_ce.symm
  have hb₂_M_int :
      Integrable (fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1))
        M :=
    integrable_condExp.congr hb₂_ce.symm
  have hb₁_ν_int :
      Integrable (fun z : ℝ × (E × E) ↦ selfDrivenMarginalVelocity q x b_cond z.1 z.2.1) ν :=
    (integrable_map_measure (hb₁_sm.comp_measurable hπ₁₂).aestronglyMeasurable
      hG₂.aemeasurable).2 hb₁_M_int
  have hb₂_ν_int : Integrable (Function.uncurry (selfDrivenPairMarginalVelocity q x y b_cond)) ν :=
    (integrable_map_measure hb₂_sm.aestronglyMeasurable hG₂.aemeasurable).2 hb₂_M_int
  refine ae_eq_condExp_of_forall_setIntegral_eq hπ₁₂.comap_le hb₂_ν_int
    (fun _ _ _ ↦ hb₁_ν_int.integrableOn) (fun s hs _ ↦ ?_)
    (hb₁_sm.comp_measurable (comap_measurable π₁₂)).aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hs
  let G₁ : ℝ × ((E × E) × (E × E)) → ℝ × E := fun r ↦ (r.1, x r.2 r.1)
  have hG₁ : Measurable G₁ := measurable_fst.prodMk (hx.comp measurable_swap)
  have hpre : G₂ ⁻¹' (π₁₂ ⁻¹' A) = G₁ ⁻¹' A := by ext r; simp [G₂, π₁₂, G₁]
  have hG₁A_m₁ : MeasurableSet[MeasurableSpace.comap G₁ inferInstance] (G₁ ⁻¹' A) := ⟨A, hA, rfl⟩
  have hG₂A_m₂ : MeasurableSet[MeasurableSpace.comap G₂ inferInstance] (G₁ ⁻¹' A) :=
    ⟨π₁₂ ⁻¹' A, hπ₁₂ hA, hpre⟩
  have hLHS : (∫ z in π₁₂ ⁻¹' A, selfDrivenMarginalVelocity q x b_cond z.1 z.2.1 ∂ν) =
      ∫ r in G₁ ⁻¹' A, selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1) ∂M := by
    rw [← hpre]; exact setIntegral_map (hπ₁₂ hA)
      (hb₁_sm.comp_measurable hπ₁₂).aestronglyMeasurable hG₂.aemeasurable
  have hRHS : (∫ z in π₁₂ ⁻¹' A,
      Function.uncurry (selfDrivenPairMarginalVelocity q x y b_cond) z ∂ν) =
      ∫ r in G₁ ⁻¹' A,
        selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1) ∂M := by
    rw [← hpre]; exact setIntegral_map (hπ₁₂ hA) hb₂_sm.aestronglyMeasurable hG₂.aemeasurable
  rw [hLHS, hRHS]
  calc
    ∫ r in G₁ ⁻¹' A, selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1) ∂M
        = ∫ r in G₁ ⁻¹' A, M[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
            MeasurableSpace.comap G₁ inferInstance] r ∂M :=
          setIntegral_congr_ae (hG₁ hA) (hb₁_ce.mono fun r hr _ ↦ hr)
    _ = ∫ r in G₁ ⁻¹' A, b_cond r.1 (x r.2 r.1) r.2 ∂M :=
          setIntegral_condExp hG₁.comap_le hb_int hG₁A_m₁
    _ = ∫ r in G₁ ⁻¹' A, M[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 |
            MeasurableSpace.comap G₂ inferInstance] r ∂M :=
          (setIntegral_condExp hG₂.comap_le hb_int hG₂A_m₂).symm
    _ = ∫ r in G₁ ⁻¹' A,
            selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1) ∂M :=
          setIntegral_congr_ae (hG₁ hA) (hb₂_ce.symm.mono fun r hr _ ↦ hr)

/-- **Slicewise Tower Identity**: for almost every `t ∈ (0, 1)`, `selfDrivenMarginalVelocity`
agrees `particleMarginalFlow (pairMarginalFlow q x y) t`-a.e. with
`particleMarginalVelocity (pairMarginalFlow q x y) (selfDrivenPairMarginalVelocity q x y b_cond) t`,
and `(selfDrivenMarginalVelocity q x b_cond t) ∘ Prod.fst` is the `pairMarginalFlow q x y t`
conditional expectation of `selfDrivenPairMarginalVelocity q x y b_cond t` given `Prod.fst`. -/
theorem ae_particleMarginalVelocity_selfDrivenPair_eq [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q)) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        particleMarginalVelocity (pairMarginalFlow q x y)
            (selfDrivenPairMarginalVelocity q x y b_cond) t
          =ᵐ[particleMarginalFlow (pairMarginalFlow q x y) t]
            selfDrivenMarginalVelocity q x b_cond t) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        (fun p : E × E ↦ selfDrivenMarginalVelocity q x b_cond t p.1)
          =ᵐ[pairMarginalFlow q x y t]
            (pairMarginalFlow q x y t)[selfDrivenPairMarginalVelocity q x y b_cond t |
              MeasurableSpace.comap Prod.fst inferInstance] := by
  let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν := μT.prod q
  let G₁ : ℝ × ((E × E) × (E × E)) → ℝ × E := fun r ↦ (r.1, x r.2 r.1)
  let G₂ : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  have hG₁ : Measurable G₁ := measurable_fst.prodMk (hx.comp measurable_swap)
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hx.prodMk hy).comp measurable_swap)
  have hm₁₂ : MeasurableSpace.comap G₁ inferInstance ≤ MeasurableSpace.comap G₂ inferInstance := by
    change MeasurableSpace.comap ((fun z : ℝ × (E × E) ↦ (z.1, z.2.1)) ∘ G₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst.prodMk measurable_snd.fst).comap_le
  have hm₂ : MeasurableSpace.comap G₂ inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ((E × E) × (E × E)))) := hG₂.comap_le
  have hm₁ := hm₁₂.trans hm₂
  have hb₂_cond := selfDrivenPairMarginalVelocity_ae_eq_condExp q hx hy b_cond hb_int
  have hb₁_cond := selfDrivenMarginalVelocity_ae_eq_condExp q hx b_cond hb_int
  have hb₂_sm := stronglyMeasurable_selfDrivenPairMarginalVelocity q x y b_cond
  have hb₁_sm := stronglyMeasurable_selfDrivenMarginalVelocity q x b_cond
  have hb₂_int :
      Integrable (fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1))
        ν :=
    integrable_condExp.congr hb₂_cond.symm
  have hb₁_int : Integrable (fun r ↦ selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1)) ν :=
    integrable_condExp.congr hb₁_cond.symm
  have hb₂_slice : ∀ᵐ t ∂μT,
      Integrable (selfDrivenPairMarginalVelocity q x y b_cond t) (pairMarginalFlow q x y t) := by
    filter_upwards [hb₂_int.prod_right_ae] with t ht; rw [pairMarginalFlow_def]
    exact (integrable_map_measure
      (hb₂_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      ((hx.prodMk hy).comp measurable_prodMk_right).aemeasurable).2 ht
  have hb₁_slice : ∀ᵐ t ∂μT, Integrable (selfDrivenMarginalVelocity q x b_cond t)
      (particleMarginalFlow (pairMarginalFlow q x y) t) := by
    filter_upwards [hb₁_int.prod_right_ae] with t ht
    rw [particleMarginalFlow_pairMarginalFlow_of_measurable q hx hy t]
    exact (integrable_map_measure
      (hb₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (hx.comp measurable_prodMk_right).aemeasurable).2 ht
  let ρ := particleMarginalFlow (pairMarginalFlow q x y)
  let vm := particleMarginalVelocity (pairMarginalFlow q x y)
    (selfDrivenPairMarginalVelocity q x y b_cond)
  let b₁ := selfDrivenMarginalVelocity q x b_cond
  have hvm_slice : ∀ᵐ t ∂μT, Integrable (vm t) (ρ t) := by
    filter_upwards [hb₂_slice] with t ht
    exact ⟨((measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.2 ((lintegral_enorm_particleMarginalVelocity_le _ t ht).trans_lt
        ht.2)⟩
  have h_set_eq : ∀ A : Set E, MeasurableSet A → ∀ᵐ t ∂μT,
      (∫ a in A, vm t a ∂(ρ t)) = ∫ a in A, b₁ t a ∂(ρ t) := by
    intro A hA
    let S_A : Set (ℝ × ((E × E) × (E × E))) := G₁ ⁻¹' (univ ×ˢ A)
    have hSA : MeasurableSet S_A := hG₁ (MeasurableSet.univ.prod hA)
    let f_u : ℝ × ((E × E) × (E × E)) → E :=
      S_A.indicator fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1)
    let f_j : ℝ × ((E × E) × (E × E)) → E := S_A.indicator fun r ↦ b₁ r.1 (x r.2 r.1)
    have h_ae_Fu_Fj : (fun t ↦ ∫ ω, f_u (t, ω) ∂q) =ᵐ[μT] fun t ↦ ∫ ω, f_j (t, ω) ∂q := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (hb₂_int.indicator hSA).integral_prod_left (hb₁_int.indicator hSA).integral_prod_left
        fun B hB _ ↦ ?_
      have hB_u : ∫ t in B, (∫ ω, f_u (t, ω) ∂q) ∂μT = ∫ r in B ×ˢ univ, f_u r ∂ν := by
        simpa using (setIntegral_prod f_u ((hb₂_int.indicator hSA).integrableOn
          (s := B ×ˢ univ))).symm
      have hB_j : ∫ t in B, (∫ ω, f_j (t, ω) ∂q) ∂μT = ∫ r in B ×ˢ univ, f_j r ∂ν := by
        simpa using (setIntegral_prod f_j ((hb₁_int.indicator hSA).integrableOn
          (s := B ×ˢ univ))).symm
      have h_inter : (B ×ˢ univ) ∩ S_A = G₁ ⁻¹' (B ×ˢ A) := by ext r; simp [S_A, G₁]
      have hBA_m1 : MeasurableSet[MeasurableSpace.comap G₁ inferInstance] (G₁ ⁻¹' (B ×ˢ A)) :=
        ⟨B ×ˢ A, hB.prod hA, rfl⟩
      rw [hB_u, hB_j, setIntegral_indicator hSA, setIntegral_indicator hSA, h_inter,
        setIntegral_congr_ae (hm₁ _ hBA_m1) (hb₂_cond.mono fun r hr _ ↦ hr),
        setIntegral_condExp hm₂ hb_int (hm₁₂ _ hBA_m1),
        setIntegral_congr_ae (hm₁ _ hBA_m1) (hb₁_cond.mono fun r hr _ ↦ hr),
        setIntegral_condExp hm₁ hb_int hBA_m1]
    filter_upwards [hb₂_slice, h_ae_Fu_Fj] with t hb₂t hFuFj
    have hxt : Measurable fun ω : (E × E) × (E × E) ↦ x ω t :=
      hx.comp measurable_prodMk_right
    have hΓt : Measurable fun ω : (E × E) × (E × E) ↦ (x ω t, y ω t) :=
      (hx.prodMk hy).comp measurable_prodMk_right
    have hvm : StronglyMeasurable (vm t) :=
      (measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib
    have hFu_eq : ∫ ω, f_u (t, ω) ∂q = ∫ a in A, vm t a ∂(ρ t) := by
      have h_ind : (fun ω ↦ f_u (t, ω)) = ((fun ω ↦ x ω t) ⁻¹' A).indicator
          (fun ω ↦ selfDrivenPairMarginalVelocity q x y b_cond t (x ω t, y ω t)) := by
        ext ω; by_cases h : x ω t ∈ A <;> simp [f_u, S_A, G₁, h]
      rw [h_ind, integral_indicator (hxt hA)]
      calc
        ∫ ω in (fun ω ↦ x ω t) ⁻¹' A,
            selfDrivenPairMarginalVelocity q x y b_cond t (x ω t, y ω t) ∂q
            = ∫ p in Prod.fst ⁻¹' A, selfDrivenPairMarginalVelocity q x y b_cond t p
                ∂(pairMarginalFlow q x y t) := by
              rw [pairMarginalFlow_def]
              exact (setIntegral_map (measurable_fst hA)
                (hb₂_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
                hΓt.aemeasurable).symm
        _ = ∫ p in Prod.fst ⁻¹' A, vm t p.1 ∂(pairMarginalFlow q x y t) := by
              rw [← setIntegral_condExp measurable_fst.comap_le hb₂t ⟨A, hA, rfl⟩]
              exact setIntegral_congr_ae (measurable_fst hA)
                ((particleMarginalVelocity_comp_fst_ae_eq_condExp _ t hb₂t).symm.mono
                  fun _ h _ ↦ h)
        _ = ∫ a in A, vm t a ∂(ρ t) := by
              dsimp only [ρ]; rw [particleMarginalFlow_def, Measure.fst]
              exact (setIntegral_map hA hvm.aestronglyMeasurable measurable_fst.aemeasurable).symm
    have hFj_eq : ∫ ω, f_j (t, ω) ∂q = ∫ a in A, b₁ t a ∂(ρ t) := by
      have h_ind : (fun ω ↦ f_j (t, ω)) =
          ((fun ω ↦ x ω t) ⁻¹' A).indicator (fun ω ↦ b₁ t (x ω t)) := by
        ext ω; by_cases h : x ω t ∈ A <;> simp [f_j, S_A, G₁, h]
      dsimp only [ρ]; rw [h_ind, integral_indicator (hxt hA),
        particleMarginalFlow_pairMarginalFlow_of_measurable q hx hy t]
      exact (setIntegral_map hA
        (hb₁_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable hxt.aemeasurable).symm
    rw [← hFu_eq, ← hFj_eq, hFuFj]
  let ℬ := TopologicalSpace.countableBasis E
  let 𝒜 : Set (Set E) := sInter '' {F : Set (Set E) | F.Finite ∧ F ⊆ ℬ}
  have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := by
    rintro _ ⟨F, ⟨hFf, hFB⟩, rfl⟩
    exact (hFf.isOpen_sInter fun U hU ↦
      TopologicalSpace.isOpen_of_mem_countableBasis (hFB hU)).measurableSet
  have h𝒜_pi : IsPiSystem 𝒜 := by
    rintro _ ⟨F₁, ⟨hF₁f, hF₁B⟩, rfl⟩ _ ⟨F₂, ⟨hF₂f, hF₂B⟩, rfl⟩ _
    exact ⟨F₁ ∪ F₂, ⟨hF₁f.union hF₂f, union_subset hF₁B hF₂B⟩, sInter_union F₁ F₂⟩
  have h𝒜_gen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom 𝒜 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le h𝒜_meas)
    rw [BorelSpace.measurable_eq (α := E),
      borel_eq_generateFrom_of_subbasis (TopologicalSpace.eq_generateFrom_countableBasis E)]
    exact MeasurableSpace.generateFrom_mono fun U hU ↦
      ⟨{U}, ⟨finite_singleton U, singleton_subset_iff.2 hU⟩, sInter_singleton U⟩
  have h_ae_𝒜 : ∀ᵐ t ∂μT, ∀ A ∈ 𝒜, (∫ a in A, vm t a ∂(ρ t)) = ∫ a in A, b₁ t a ∂(ρ t) :=
    (ae_ball_iff ((countable_ofPred_finite_subset
      (TopologicalSpace.countable_countableBasis E)).image _)).2 fun A hA ↦
      h_set_eq A (h𝒜_meas A hA)
  have hpart1 : ∀ᵐ t ∂μT, vm t =ᵐ[ρ t] b₁ t := by
    filter_upwards [hvm_slice, hb₁_slice, h_ae_𝒜] with t hvm_t hb₁_t h_eq_𝒜
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hvm_t hb₁_t fun s hs _ ↦ ?_
    induction s, hs using MeasurableSpace.induction_on_inter h𝒜_gen h𝒜_pi with
    | empty => simp
    | basic A hA => exact h_eq_𝒜 A hA
    | compl s hs ih =>
      have huniv : (∫ a, vm t a ∂(ρ t)) = ∫ a, b₁ t a ∂(ρ t) := by
        simpa using h_eq_𝒜 univ ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩
      rw [setIntegral_compl hs hvm_t, setIntegral_compl hs hb₁_t, huniv, ih (measure_lt_top _ _)]
    | iUnion f hdisj hf ih =>
      rw [integral_iUnion hf hdisj hvm_t.integrableOn, integral_iUnion hf hdisj hb₁_t.integrableOn]
      exact tsum_congr fun i ↦ ih i (measure_lt_top _ _)
  refine ⟨hpart1, ?_⟩
  filter_upwards [hpart1, hb₂_slice] with t ht_vm hb₂_t
  have hvm_comp : (fun p : E × E ↦ vm t p.1) =ᵐ[pairMarginalFlow q x y t]
      fun p : E × E ↦ b₁ t p.1 := by
    have hvm_m : Measurable (vm t) :=
      ((measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib).measurable
    have hb₁_m : Measurable (b₁ t) := hb₁_sm.measurable.comp measurable_prodMk_left
    exact ae_of_ae_map measurable_fst.aemeasurable ht_vm
  exact hvm_comp.symm.trans (particleMarginalVelocity_comp_fst_ae_eq_condExp _ t hb₂_t)

/-- **Pair-Conditioned Marginal Velocity Decomposition on `(q, x, y)`**: under the trajectory
velocity decomposition $\dot{\bm{x}}_t(\omega) = \bm{b}_t(\bm{x}_t(\omega) \mid \omega) +
\bm{f}_t(\bm{x}_t(\omega), \bm{y}_t(\omega) \mid \omega)$,
`pairMarginalVelocity₁` equals `selfDrivenPairMarginalVelocity + interactionMarginalVelocity`
almost everywhere on `(Ioo 0 1).prod q`. -/
theorem pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_int : Integrable (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hdecomp : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (x ω) t = b_cond t (x ω t) ω + f_cond t (x ω t, y ω t) ω) :
    (fun r ↦ pairMarginalVelocity₁ q x y r.1 (x r.2 r.1, y r.2 r.1))
      =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).prod q]
      fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1) +
        interactionMarginalVelocity q x y f_cond r.1 (x r.2 r.1, y r.2 r.1) := by
  let M := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  have hdx_m : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1 :=
    (measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1).comp measurable_swap
  have h_ae_Ioo : ∀ᵐ r ∂M, r.1 ∈ Ioo (0 : ℝ) 1 := by
    refine ae_iff.2 ?_
    change M {r : ℝ × ((E × E) × (E × E)) | r.1 ∉ Ioo (0 : ℝ) 1} = 0
    have hS : MeasurableSet {r : ℝ × ((E × E) × (E × E)) | r.1 ∉ Ioo (0 : ℝ) 1} :=
      (measurable_fst measurableSet_Ioo).compl
    rw [Measure.prod_apply hS]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 : Prod.mk t ⁻¹' {r : ℝ × ((E × E) × (E × E)) | r.1 ∉ Ioo (0 : ℝ) 1} = ∅ := by
      ext ω; simp [ht.1, ht.2]
    rw [h0, measure_empty]; rfl
  have hdx_ae : (fun r ↦ deriv (x r.2) r.1) =ᵐ[M]
      fun r ↦ b_cond r.1 (x r.2 r.1) r.2 + f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 :=
    h_ae_Ioo.mono fun r hr ↦ hdecomp r.2 r.1 hr
  have hx_int : Integrable (fun r ↦ deriv (x r.2) r.1) M :=
    (hb_int.add hf_int).congr hdx_ae.symm
  let G₂ : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hu₁ := (ae_eq_condExp_pairMarginalVelocity q hxy hx_int hy_int).1
  have hce_add := condExp_add hb_int hf_int (MeasurableSpace.comap G₂ inferInstance)
  have hb₂ := selfDrivenPairMarginalVelocity_ae_eq_condExp q hxy.1 hxy.2.1 b_cond hb_int
  have hf : (fun r ↦ interactionMarginalVelocity q x y f_cond r.1 (x r.2 r.1, y r.2 r.1)) =ᵐ[M]
      M[fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 |
        MeasurableSpace.comap G₂ inferInstance] :=
    (ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hG₂ hf_int).symm
  have hce_sum : M[fun r ↦ deriv (x r.2) r.1 | MeasurableSpace.comap G₂ inferInstance] =ᵐ[M]
      M[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 | MeasurableSpace.comap G₂ inferInstance] +
        M[fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 |
          MeasurableSpace.comap G₂ inferInstance] :=
    (condExp_congr_ae hdx_ae).trans hce_add
  filter_upwards [hu₁, hce_sum, hb₂, hf] with r hr1 hr2 hr3 hr4
  rw [hr1]
  have hr2' :
      M[fun r ↦ deriv (x r.2) r.1 | MeasurableSpace.comap G₂ inferInstance] r =
        M[fun r ↦ b_cond r.1 (x r.2 r.1) r.2 | MeasurableSpace.comap G₂ inferInstance] r +
          M[fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2 |
            MeasurableSpace.comap G₂ inferInstance] r := hr2
  rw [hr2', hr3, hr4]

/-- **Slicewise Pair-Conditioned Marginal Velocity Decomposition**: for almost every `t ∈ (0, 1)`,
`pairMarginalVelocity₁ q x y t` agrees `pairMarginalFlow q x y t`-a.e. with
`selfDrivenPairMarginalVelocity q x y b_cond t + interactionMarginalVelocity q x y f_cond t`. -/
theorem pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction_slicewise [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_int : Integrable (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hdecomp : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (x ω) t = b_cond t (x ω t) ω + f_cond t (x ω t, y ω t) ω) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      pairMarginalVelocity₁ q x y t =ᵐ[pairMarginalFlow q x y t]
        fun p ↦ selfDrivenPairMarginalVelocity q x y b_cond t p +
          interactionMarginalVelocity q x y f_cond t p := by
  have hu₁_m := (stronglyMeasurable_pairMarginalVelocity₁ q x y).measurable
  have hsum_m : Measurable (Function.uncurry fun t p ↦
      selfDrivenPairMarginalVelocity q x y b_cond t p +
        interactionMarginalVelocity q x y f_cond t p) :=
    (stronglyMeasurable_selfDrivenPairMarginalVelocity q x y b_cond).measurable.add
      (stronglyMeasurable_interactionMarginalVelocity q x y f_cond).measurable
  exact (ae_prod_iff_ae_pairMarginalFlow q hxy.1 hxy.2.1 hu₁_m hsum_m).1
    (pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction q hxy b_cond f_cond
      hb_int hf_int hy_int hdecomp)

/-- **Necessary and Sufficient Conditional Mean-Independence Criterion (Slicewise)**: under the
trajectory velocity decomposition, the marginal velocity decomposition
$\bm{u}^1_t(\bm{x}, \bm{y}) = \bm{b}_t(\bm{x}) + \bm{f}_t(\bm{x}, \bm{y})$ holds a.e. for a.e.
`t ∈ (0, 1)` under `pairMarginalFlow q x y t` if and only if the conditional mean-independence
identity
$\mathbb{E}[\bm{b}_t(\bm{X}_t \mid \omega) \mid \bm{X}_t = \bm{x}, \bm{Y}_t = \bm{y}] =
\mathbb{E}[\bm{b}_t(\bm{X}_t \mid \omega) \mid \bm{X}_t = \bm{x}]$
holds a.e. for a.e. `t ∈ (0, 1)`. -/
theorem pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_int : Integrable (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hdecomp : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (x ω) t = b_cond t (x ω t) ω + f_cond t (x ω t, y ω t) ω) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        pairMarginalVelocity₁ q x y t =ᵐ[pairMarginalFlow q x y t]
          fun p ↦ selfDrivenMarginalVelocity q x b_cond t p.1 +
            interactionMarginalVelocity q x y f_cond t p) ↔
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        selfDrivenPairMarginalVelocity q x y b_cond t =ᵐ[pairMarginalFlow q x y t]
          fun p ↦ selfDrivenMarginalVelocity q x b_cond t p.1) := by
  have hslice := pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction_slicewise q hxy
    b_cond f_cond hb_int hf_int hy_int hdecomp
  refine eventually_congr (hslice.mono fun t ht ↦ ?_)
  constructor
  · intro h
    filter_upwards [ht, h] with p hp1 hp2
    exact add_right_cancel (hp1.symm.trans hp2)
  · intro h
    filter_upwards [ht, h] with p hp1 hp2
    rw [hp1, hp2]

/-- **Necessary and Sufficient Conditional Mean-Independence Criterion (Spacetime Pushforward)**:
on the spacetime pushforward law
`ν = ((Ioo 0 1).prod q).map (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1)))`,
$\bm{u}^1_t(\bm{x}, \bm{y}) = \bm{b}_t(\bm{x}) + \bm{f}_t(\bm{x}, \bm{y})$ holds `ν`-a.e. if and
only if $\mathbb{E}[\bm{b}_t(\bm{X}_t \mid \omega) \mid \bm{X}_t = \bm{x}, \bm{Y}_t = \bm{y}] =
\mathbb{E}[\bm{b}_t(\bm{X}_t \mid \omega) \mid \bm{X}_t = \bm{x}]$ holds `ν`-a.e. -/
theorem pairMarginalVelocity₁_eq_selfDriven_add_interaction_iff_spacetimeMap [NormedSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (b_cond : ℝ → E → (E × E) × (E × E) → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E)
    (hb_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hf_int : Integrable (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hdecomp : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (x ω) t = b_cond t (x ω t) ω + f_cond t (x ω t, y ω t) ω) :
    let ν := ((volume.restrict (Ioo (0 : ℝ) 1)).prod q).map
      (fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1)))
    ((fun z : ℝ × (E × E) ↦ pairMarginalVelocity₁ q x y z.1 z.2) =ᵐ[ν]
        fun z ↦ selfDrivenMarginalVelocity q x b_cond z.1 z.2.1 +
          interactionMarginalVelocity q x y f_cond z.1 z.2) ↔
      ((fun z : ℝ × (E × E) ↦ selfDrivenPairMarginalVelocity q x y b_cond z.1 z.2) =ᵐ[ν]
        fun z ↦ selfDrivenMarginalVelocity q x b_cond z.1 z.2.1) := by
  intro ν
  have hG₂ : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)) :=
    measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hu₁_m := (stronglyMeasurable_pairMarginalVelocity₁ q x y).measurable
  have hsum_m : Measurable fun z : ℝ × (E × E) ↦
      selfDrivenPairMarginalVelocity q x y b_cond z.1 z.2 +
        interactionMarginalVelocity q x y f_cond z.1 z.2 :=
    (stronglyMeasurable_selfDrivenPairMarginalVelocity q x y b_cond).measurable.add
      (stronglyMeasurable_interactionMarginalVelocity q x y f_cond).measurable
  have hae_ν : (fun z : ℝ × (E × E) ↦ pairMarginalVelocity₁ q x y z.1 z.2) =ᵐ[ν]
      fun z ↦ selfDrivenPairMarginalVelocity q x y b_cond z.1 z.2 +
        interactionMarginalVelocity q x y f_cond z.1 z.2 :=
    (ae_map_iff hG₂.aemeasurable (measurableSet_eq_fun hu₁_m hsum_m)).2
      (pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction q hxy b_cond f_cond
        hb_int hf_int hy_int hdecomp)
  constructor
  · intro h
    filter_upwards [hae_ν, h] with z hz1 hz2
    exact add_right_cancel (hz1.symm.trans hz2)
  · intro h
    filter_upwards [hae_ν, h] with z hz1 hz2
    rw [hz1, hz2]

/-- **State-Only Gauge Satisfaction**: when $\bm{b}_t(\bm{x} \mid \omega) = \bm{b}_t(\bm{x})$
depends only on `(t, x)` (with measurable integrable `b_state`), both
`selfDrivenMarginalVelocity q x b_cond` and `selfDrivenPairMarginalVelocity q x y b_cond` agree
a.e. with `b_state`, and `pairMarginalVelocity₁ q x y` decomposes a.e. as
`b_state t p.1 + interactionMarginalVelocity q x y f_cond t p`. -/
theorem pairMarginalVelocity₁_eq_stateOnly_add_interaction [NormedSpace ℝ E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (b_cond : ℝ → E → (E × E) × (E × E) → E) (b_state : ℝ → E → E)
    (f_cond : ℝ → E × E → (E × E) × (E × E) → E)
    (hb_meas : Measurable (Function.uncurry b_state))
    (hb_int : Integrable (fun r ↦ b_state r.1 (x r.2 r.1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hb_eq : ∀ t a ω, b_cond t a ω = b_state t a)
    (hf_int : Integrable (fun r ↦ f_cond r.1 (x r.2 r.1, y r.2 r.1) r.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hy_int : Integrable (fun r ↦ deriv (y r.2) r.1) ((volume.restrict (Ioo (0 : ℝ) 1)).prod q))
    (hdecomp : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (x ω) t = b_cond t (x ω t) ω + f_cond t (x ω t, y ω t) ω) :
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        selfDrivenMarginalVelocity q x b_cond t =ᵐ[particleMarginalFlow (pairMarginalFlow q x y) t]
          b_state t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        selfDrivenPairMarginalVelocity q x y b_cond t =ᵐ[pairMarginalFlow q x y t]
          fun p ↦ b_state t p.1) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        pairMarginalVelocity₁ q x y t =ᵐ[pairMarginalFlow q x y t]
          fun p ↦ b_state t p.1 + interactionMarginalVelocity q x y f_cond t p) := by
  let M := (volume.restrict (Ioo (0 : ℝ) 1)).prod q
  let G₁ : ℝ × ((E × E) × (E × E)) → ℝ × E := fun r ↦ (r.1, x r.2 r.1)
  let G₂ : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  have hG₁ : Measurable G₁ := measurable_fst.prodMk (hxy.1.comp measurable_swap)
  have hG₂ : Measurable G₂ := measurable_fst.prodMk ((hxy.1.prodMk hxy.2.1).comp measurable_swap)
  have hbc_eq : (fun r : ℝ × ((E × E) × (E × E)) ↦ b_cond r.1 (x r.2 r.1) r.2) =
      fun r ↦ b_state r.1 (x r.2 r.1) := funext fun r ↦ hb_eq r.1 (x r.2 r.1) r.2
  have hb_cond_int : Integrable (fun r ↦ b_cond r.1 (x r.2 r.1) r.2) M := by
    rwa [hbc_eq]
  have hb₁_ce := selfDrivenMarginalVelocity_ae_eq_condExp q hxy.1 b_cond hb_cond_int
  have hb₂_ce := selfDrivenPairMarginalVelocity_ae_eq_condExp q hxy.1 hxy.2.1 b_cond hb_cond_int
  have hsm₁ : StronglyMeasurable[MeasurableSpace.comap G₁ inferInstance]
      (fun r ↦ b_state r.1 (x r.2 r.1)) :=
    hb_meas.stronglyMeasurable.comp_measurable (comap_measurable G₁)
  have hsm₂ : StronglyMeasurable[MeasurableSpace.comap G₂ inferInstance]
      (fun r ↦ b_state r.1 (x r.2 r.1)) :=
    hb_meas.stronglyMeasurable.comp_measurable
      ((measurable_fst.prodMk measurable_snd.fst).comp (comap_measurable G₂))
  have hb₁_M : (fun r ↦ selfDrivenMarginalVelocity q x b_cond r.1 (x r.2 r.1)) =ᵐ[M]
      fun r ↦ b_state r.1 (x r.2 r.1) := by
    refine hb₁_ce.trans ?_
    rw [hbc_eq]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable hG₁.comap_le hsm₁ hb_int)
  have hb₂_M :
      (fun r ↦ selfDrivenPairMarginalVelocity q x y b_cond r.1 (x r.2 r.1, y r.2 r.1)) =ᵐ[M]
        fun r ↦ b_state r.1 (x r.2 r.1) := by
    refine hb₂_ce.trans ?_
    rw [hbc_eq]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable hG₂.comap_le hsm₂ hb_int)
  have hb₁_m := (stronglyMeasurable_selfDrivenMarginalVelocity q x b_cond).measurable
  have hb₂_m := (stronglyMeasurable_selfDrivenPairMarginalVelocity q x y b_cond).measurable
  let F₁ : ℝ → E × E → E := fun t p ↦ selfDrivenMarginalVelocity q x b_cond t p.1
  let F₂ : ℝ → E × E → E := fun t p ↦ b_state t p.1
  have hF₁ : Measurable (Function.uncurry F₁) :=
    hb₁_m.comp (measurable_fst.prodMk measurable_snd.fst)
  have hF₂ : Measurable (Function.uncurry F₂) :=
    hb_meas.comp (measurable_fst.prodMk measurable_snd.fst)
  have hpart1 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      selfDrivenMarginalVelocity q x b_cond t =ᵐ[particleMarginalFlow (pairMarginalFlow q x y) t]
        b_state t := by
    have hpair := (ae_prod_iff_ae_pairMarginalFlow q hxy.1 hxy.2.1 hF₁ hF₂).1 hb₁_M
    filter_upwards [hpair] with t ht
    rw [particleMarginalFlow_def, Measure.fst]
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (hb₁_m.comp measurable_prodMk_left)
        (hb_meas.comp measurable_prodMk_left))).2 ht
  have hpart2 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      selfDrivenPairMarginalVelocity q x y b_cond t =ᵐ[pairMarginalFlow q x y t]
        fun p ↦ b_state t p.1 :=
    (ae_prod_iff_ae_pairMarginalFlow q hxy.1 hxy.2.1 hb₂_m hF₂).1 hb₂_M
  have hdecomp_marg := pairMarginalVelocity₁_ae_eq_selfDrivenPair_add_interaction_slicewise q hxy
    b_cond f_cond hb_cond_int hf_int hy_int hdecomp
  refine ⟨hpart1, hpart2, ?_⟩
  filter_upwards [hdecomp_marg, hpart2] with t ht1 ht2
  filter_upwards [ht1, ht2] with p hp1 hp2
  rw [hp1, hp2]

end VelocityDecomposition

end Papers.arxiv_2609_20008
