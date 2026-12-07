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

public import «Papers».arxiv_2609_20008.DynamicQOT
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.TestFunction

/-!
# Travelling Pair Flow Matching: Pair and Single-Particle Marginalization Theory

This module formalizes Section 5.1 (pair and single-particle marginalization theory) and Appendices
A.5–A.6 of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang, *Dynamic Generalized
Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.20008».pairMarginalFlow`,
  `Papers.«arxiv-2609.20008».pairMarginalVelocity₁`,
  `Papers.«arxiv-2609.20008».pairMarginalVelocity₂`,
  `Papers.«arxiv-2609.20008».densityMarginalVelocity`,
  `Papers.«arxiv-2609.20008».smul_densityMarginalVelocity_eq_integral`,
  `Papers.«arxiv-2609.20008».isContinuityEquation_pairMarginalFlow`,
  `Papers.«arxiv-2609.20008».pairMarginalFlow_zero_of_prod_coupling`,
  `Papers.«arxiv-2609.20008».pairMarginalFlow_one_of_prod_coupling`,
  `Papers.«arxiv-2609.20008».isAdmissibleBBFlow_pairMarginalFlow`:
  two-particle marginal probability flow, conditional-mean and density-ratio marginal velocity
  pairs, two-particle continuity equation, endpoint transport from $\mu_0 \otimes \mu_0$ to
  $\mu_1 \otimes \mu_1$, and Benamou–Brenier admissibility.
* `Papers.«arxiv-2609.20008».particleMarginalFlow`,
  `Papers.«arxiv-2609.20008».particleCondVelocityKernel`,
  `Papers.«arxiv-2609.20008».particleMarginalVelocity`,
  `Papers.«arxiv-2609.20008».spacetimePairMeasure`,
  `Papers.«arxiv-2609.20008».spacetimeParticleMarginalVelocity`,
  `Papers.«arxiv-2609.20008».ae_spacetimeParticleMarginalVelocity_eq_condExp`,
  `Papers.«arxiv-2609.20008».ae_spacetimeParticleMarginalVelocity_eq_particleMarginalVelocity`,
  `Papers.«arxiv-2609.20008».densityParticleVelocity`,
  `Papers.«arxiv-2609.20008».smul_densityParticleVelocity_eq_integral`,
  `Papers.«arxiv-2609.20008».isContinuityEquation_particleMarginalFlow`,
  `Papers.«arxiv-2609.20008».isContinuityEquation_particleMarginalFlow_of_travellingPairFamily`,
  `Papers.«arxiv-2609.20008».particleMarginalFlow_zero_of_fst_isCoupling`,
  `Papers.«arxiv-2609.20008».particleMarginalFlow_one_of_fst_isCoupling`:
  single-particle marginal measure flow $\rho_t = (\pi_t)_{\# \mathrm{fst}}$, jointly measurable
  spacetime conditional velocity projection and slicewise conditional velocity projection
  $\bm{v}_t(\bm{x}) = \mathbb{E}_{\pi_t}[\bm{u}^1_t(\bm{X}_t, \bm{Y}_t) \mid \bm{X}_t = \bm{x}]$,
  unconditional distributional continuity equation, and endpoint transport under
  $q_{\# \mathrm{fst}} \in \Pi(\mu_0, \mu_1)$.

## Source correspondence

* Section 5.1 & Appendix A.5 (Eq. (15), Theorem 5.1 `\label{thm:pair marginalization}`,
  Eqs. (49)–(51)) ↔ `pairMarginalFlow`, `pairMarginalVelocity₁`, `pairMarginalVelocity₂`,
  `densityMarginalVelocity`, `isContinuityEquation_pairMarginalFlow`,
  `pairMarginalFlow_zero_of_prod_coupling`, `pairMarginalFlow_one_of_prod_coupling`,
  `isAdmissibleBBFlow_pairMarginalFlow`.
* Section 5.1 & Appendix A.6 (Eqs. (16)–(17), Theorem 5.2 `\label{thm:particle marginalization}`,
  Remark, Eqs. (52)–(54)) ↔ `particleMarginalFlow`, `particleCondVelocityKernel`,
  `particleMarginalVelocity`, `spacetimePairMeasure`, `spacetimeParticleMarginalVelocity`,
  `ae_spacetimeParticleMarginalVelocity_eq_condExp`,
  `ae_spacetimeParticleMarginalVelocity_eq_particleMarginalVelocity`,
  `isContinuityEquation_particleMarginalFlow`, `particleMarginalFlow_zero_of_fst_isCoupling`,
  `particleMarginalFlow_one_of_fst_isCoupling`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_20008

/-! ### Section 5.1 & Appendix A.5: Pair Marginalization -/

section PairMarginalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Two-particle marginal measure flow
$\pi_t = ((\bm{x}_{\cdot}(t), \bm{y}_{\cdot}(t)))_{\#} q$. -/
def pairMarginalFlow (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) : Measure (E × E) :=
  q.map (fun ω ↦ (x ω t, y ω t))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[grind =]
theorem pairMarginalFlow_def (q : Measure ((E × E) × (E × E)))
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) :
    pairMarginalFlow q x y t = q.map (fun ω ↦ (x ω t, y ω t)) := rfl

instance instIsFiniteMeasurePairMarginalFlow (q : Measure ((E × E) × (E × E)))
    [IsFiniteMeasure q] (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) :
    IsFiniteMeasure (pairMarginalFlow q x y t) := by rw [pairMarginalFlow_def]; infer_instance

/-- First component $\bm{u}^1_t(\bm{x}, \bm{y})$ of the two-particle marginal velocity field. -/
def pairMarginalVelocity₁ [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) (p : E × E) : E :=
  (∫ v : E × E, v ∂(conditionalVelocityKernel q x y (t, p))).1

@[grind =]
theorem pairMarginalVelocity₁_def [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) (p : E × E) :
    pairMarginalVelocity₁ q x y t p =
      (∫ v : E × E, v ∂(conditionalVelocityKernel q x y (t, p))).1 := rfl

/-- Second component $\bm{u}^2_t(\bm{x}, \bm{y})$ of the two-particle marginal velocity field. -/
def pairMarginalVelocity₂ [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) (p : E × E) : E :=
  (∫ v : E × E, v ∂(conditionalVelocityKernel q x y (t, p))).2

@[grind =]
theorem pairMarginalVelocity₂_def [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) (p : E × E) :
    pairMarginalVelocity₂ q x y t p =
      (∫ v : E × E, v ∂(conditionalVelocityKernel q x y (t, p))).2 := rfl

/-- Pairing `pairMarginalVelocity₁` and `pairMarginalVelocity₂` gives the conditional mean
velocity vector in `E × E`. -/
@[simp]
theorem pairMarginalVelocity_prodMk [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    (x y : (E × E) × (E × E) → ℝ → E) (t : ℝ) (p : E × E) :
    (pairMarginalVelocity₁ q x y t p, pairMarginalVelocity₂ q x y t p) =
      ∫ v : E × E, v ∂(conditionalVelocityKernel q x y (t, p)) := Prod.mk.eta

omit [MeasurableSpace E] in
/-- Density-ratio marginal velocity $\bm{u}^i_t(\bm{x}, \bm{y}) = \int \bm{u}^i_t(\bm{x}, \bm{y}
\mid \omega) \frac{\pi_t(\bm{x}, \bm{y} \mid \omega)}{\pi_t(\bm{x}, \bm{y})} \, \mathrm{d}\nu$. -/
def densityMarginalVelocity {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πCond : ℝ → E × E → Ω → ℝ) (uCond : ℝ → E × E → Ω → E)
    (πMarg : ℝ → E × E → ℝ) (t : ℝ) (p : E × E) : E :=
  ∫ ω, (πCond t p ω / πMarg t p) • uCond t p ω ∂ν

omit [MeasurableSpace E] in
@[grind =]
theorem densityMarginalVelocity_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πCond : ℝ → E × E → Ω → ℝ) (uCond : ℝ → E × E → Ω → E)
    (πMarg : ℝ → E × E → ℝ) (t : ℝ) (p : E × E) :
    densityMarginalVelocity ν πCond uCond πMarg t p =
      ∫ ω, (πCond t p ω / πMarg t p) • uCond t p ω ∂ν := rfl

omit [MeasurableSpace E] in
/-- Multiplying `densityMarginalVelocity` by $\pi_t(\bm{x}, \bm{y}) \ne 0$ recovers the integrated
momentum density $\int \pi_t(\bm{x}, \bm{y} \mid \omega) \bm{u}_t(\bm{x}, \bm{y} \mid \omega) \,
\mathrm{d}\nu(\omega)$. -/
theorem smul_densityMarginalVelocity_eq_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πCond : ℝ → E × E → Ω → ℝ) (uCond : ℝ → E × E → Ω → E)
    (πMarg : ℝ → E × E → ℝ) (t : ℝ) (p : E × E) (hπ : πMarg t p ≠ 0) :
    πMarg t p • densityMarginalVelocity ν πCond uCond πMarg t p =
      ∫ ω, πCond t p ω • uCond t p ω ∂ν := by
  rw [densityMarginalVelocity_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; rw [smul_smul, mul_div_cancel₀ _ hπ]

/-- **Pair Marginalization Continuity Equation**: `pairMarginalFlow q x y` solves the two-particle
continuity equation $\partial_t \pi_t + \nabla_{\bm{x}} \cdot (\pi_t \bm{u}^1_t) +
\nabla_{\bm{y}} \cdot (\pi_t \bm{u}^2_t) = 0$ on `(0, 1)`. -/
theorem isContinuityEquation_pairMarginalFlow [FiniteDimensional ℝ E] [BorelSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hint : ∫⁻ ω, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ‖(deriv (x ω) t, deriv (y ω) t)‖ₑ) ∂q < ∞) :
    TauCeti.IsContinuityEquation (pairMarginalFlow q x y)
      (fun t p ↦ (pairMarginalVelocity₁ q x y t p, pairMarginalVelocity₂ q x y t p)) 0 1 :=
  isContinuityEquation_of_isTravellingPairFamily q hxy hint

/-- **Pair Marginalization Initial Marginal**: when $q = \gamma \otimes \gamma$ for $\gamma \in
\Pi(\mu_0, \mu_1)$, $\pi_0 = \mu_0 \otimes \mu_0$. -/
theorem pairMarginalFlow_zero_of_prod_coupling {μ₀ μ₁ : Measure E} [IsFiniteMeasure μ₀]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y) :
    pairMarginalFlow (γ.prod γ) x y 0 = μ₀.prod μ₀ := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  rw [pairMarginalFlow_def]
  have heq : (fun ω : (E × E) × (E × E) ↦ (x ω 0, y ω 0)) = Prod.map Prod.fst Prod.fst := by
    ext ω <;> [exact (hxy.2.2 ω).2.2.1; exact (hxy.2.2 ω).2.2.2.2.1]
  rw [heq, ← Measure.map_prod_map γ γ measurable_fst measurable_fst]
  exact congrArg₂ Measure.prod hγ.fst_eq hγ.fst_eq

/-- **Pair Marginalization Terminal Marginal**: when $q = \gamma \otimes \gamma$ for $\gamma \in
\Pi(\mu_0, \mu_1)$, $\pi_1 = \mu_1 \otimes \mu_1$. -/
theorem pairMarginalFlow_one_of_prod_coupling {μ₀ μ₁ : Measure E} [IsFiniteMeasure μ₀]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y) :
    pairMarginalFlow (γ.prod γ) x y 1 = μ₁.prod μ₁ := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  rw [pairMarginalFlow_def]
  have heq : (fun ω : (E × E) × (E × E) ↦ (x ω 1, y ω 1)) = Prod.map Prod.snd Prod.snd := by
    ext ω <;> [exact (hxy.2.2 ω).2.2.2.1; exact (hxy.2.2 ω).2.2.2.2.2]
  rw [heq, ← Measure.map_prod_map γ γ measurable_snd measurable_snd]
  exact congrArg₂ Measure.prod hγ.snd_eq hγ.snd_eq

/-- When $q = \gamma \otimes \gamma$ for $\gamma \in \Pi(\mu_0, \mu_1)$ with finite expected
velocity length, `pairMarginalFlow` and `(pairMarginalVelocity₁, pairMarginalVelocity₂)` form an
admissible Benamou–Brenier flow. -/
theorem isAdmissibleBBFlow_pairMarginalFlow [FiniteDimensional ℝ E] [BorelSpace E]
    {μ₀ μ₁ : Measure E} [IsFiniteMeasure μ₀]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hint : ∫⁻ ω, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ‖(deriv (x ω) t, deriv (y ω) t)‖ₑ) ∂(γ.prod γ) < ∞) :
    have : IsFiniteMeasure γ := hγ.isFiniteMeasure
    IsAdmissibleBBFlow μ₀ μ₁ (pairMarginalFlow (γ.prod γ) x y)
      (pairMarginalVelocity₁ (γ.prod γ) x y) (pairMarginalVelocity₂ (γ.prod γ) x y) :=
  exists_isAdmissibleBBFlow_of_isTravellingPairFamily hγ hxy hint

end PairMarginalization

/-! ### Section 5.1 & Appendix A.6: Particle Marginalization -/

section ParticleMarginalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Single-particle marginal measure flow $\rho_t = (\pi_t)_{\# \mathrm{fst}}$. -/
def particleMarginalFlow (π : ℝ → Measure (E × E)) (t : ℝ) : Measure E := (π t).fst

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[grind =]
theorem particleMarginalFlow_def (π : ℝ → Measure (E × E)) (t : ℝ) :
    particleMarginalFlow π t = (π t).fst := rfl

instance instIsFiniteMeasureParticleMarginalFlow (π : ℝ → Measure (E × E)) (t : ℝ)
    [IsFiniteMeasure (π t)] :
    IsFiniteMeasure (particleMarginalFlow π t) := by rw [particleMarginalFlow_def]; infer_instance

/-- The single-particle marginal of `pairMarginalFlow q x y` at time `t` is
`q.map (fun ω ↦ x ω t)`. -/
theorem particleMarginalFlow_pairMarginalFlow (q : Measure ((E × E) × (E × E)))
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y) (t : ℝ) :
    particleMarginalFlow (pairMarginalFlow q x y) t = q.map (fun ω ↦ x ω t) := by
  have hxt : Measurable fun ω : (E × E) × (E × E) ↦ x ω t := hxy.1.comp measurable_prodMk_right
  have hyt : Measurable fun ω : (E × E) × (E × E) ↦ y ω t := hxy.2.1.comp measurable_prodMk_right
  rw [particleMarginalFlow_def, pairMarginalFlow_def, Measure.fst_map_prodMk hxt hyt]

/-- Regular conditional distribution kernel of `u₁ t` given `Prod.fst` under `π t`. -/
def particleCondVelocityKernel [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    (u₁ : ℝ → E × E → E) (t : ℝ) : Kernel E E :=
  ProbabilityTheory.condDistrib (u₁ t) Prod.fst (π t)

omit [NormedSpace ℝ E] in
@[grind =]
theorem particleCondVelocityKernel_def [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    (u₁ : ℝ → E × E → E) (t : ℝ) :
    particleCondVelocityKernel π u₁ t = ProbabilityTheory.condDistrib (u₁ t) Prod.fst (π t) := rfl

instance instIsMarkovKernelParticleCondVelocityKernel [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (π : ℝ → Measure (E × E))
    [∀ t, IsFiniteMeasure (π t)] (u₁ : ℝ → E × E → E) (t : ℝ) :
    IsMarkovKernel (particleCondVelocityKernel π u₁ t) := by
  rw [particleCondVelocityKernel_def]; infer_instance

/-- Slicewise single-particle marginal velocity field
$\bm{v}_t(\bm{x}) = \mathbb{E}_{\pi_t}[\bm{u}^1_t(\bm{X}_t, \bm{Y}_t) \mid \bm{X}_t = \bm{x}]$. -/
def particleMarginalVelocity [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    (u₁ : ℝ → E × E → E) (t : ℝ) (x : E) : E :=
  ∫ v, v ∂(particleCondVelocityKernel π u₁ t x)

@[grind =]
theorem particleMarginalVelocity_def [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    (u₁ : ℝ → E × E → E) (t : ℝ) (x : E) :
    particleMarginalVelocity π u₁ t x = ∫ v, v ∂(particleCondVelocityKernel π u₁ t x) := rfl

/-- Density-ratio form of the single-particle marginal velocity
$\bm{v}_t(\bm{x}) = \int_{\mathcal{X}} \frac{\pi_t(\bm{x}, \bm{y})}{\rho_t(\bm{x})}
\bm{u}^1_t(\bm{x}, \bm{y}) \, \mathrm{d}\nu_Y(\bm{y})$. -/
def densityParticleVelocity (νY : Measure E)
    (π : ℝ → E → E → ℝ) (u₁ : ℝ → E → E → E) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) : E :=
  ∫ y, (π t x y / ρ t x) • u₁ t x y ∂νY

@[grind =]
theorem densityParticleVelocity_def (νY : Measure E)
    (π : ℝ → E → E → ℝ) (u₁ : ℝ → E → E → E) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E) :
    densityParticleVelocity νY π u₁ ρ t x = ∫ y, (π t x y / ρ t x) • u₁ t x y ∂νY := rfl

/-- Multiplying `densityParticleVelocity` by $\rho_t(\bm{x}) \ne 0$ recovers the integrated
momentum flux $\int_{\mathcal{X}} \pi_t(\bm{x}, \bm{y}) \bm{u}^1_t(\bm{x}, \bm{y}) \,
\mathrm{d}\nu_Y$. -/
theorem smul_densityParticleVelocity_eq_integral (νY : Measure E)
    (π : ℝ → E → E → ℝ) (u₁ : ℝ → E → E → E) (ρ : ℝ → E → ℝ) (t : ℝ) (x : E)
    (hρ : ρ t x ≠ 0) :
    ρ t x • densityParticleVelocity νY π u₁ ρ t x = ∫ y, π t x y • u₁ t x y ∂νY := by
  rw [densityParticleVelocity_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_smul, mul_div_cancel₀ _ hρ]

/-- At each time `t`, `particleMarginalVelocity π u₁ t ∘ Prod.fst` is `(π t)`-a.e. equal to the
conditional expectation `(π t)[u₁ t | comap Prod.fst]`. -/
theorem particleMarginalVelocity_comp_fst_ae_eq_condExp [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    {u₁ : ℝ → E × E → E} (t : ℝ) (hu₁ : Integrable (u₁ t) (π t)) :
    (fun p : E × E ↦ particleMarginalVelocity π u₁ t p.1) =ᵐ[π t]
      (π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] :=
  (ProbabilityTheory.condExp_ae_eq_integral_condDistrib' measurable_fst hu₁).symm

/-- Jensen's `L¹` norm contraction for `particleMarginalVelocity`. -/
theorem lintegral_enorm_particleMarginalVelocity_le [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    {u₁ : ℝ → E × E → E} (t : ℝ) (hu₁ : Integrable (u₁ t) (π t)) :
    ∫⁻ x, ‖particleMarginalVelocity π u₁ t x‖ₑ ∂(particleMarginalFlow π t) ≤
      ∫⁻ p, ‖u₁ t p‖ₑ ∂(π t) := by
  have hvm : Measurable (particleMarginalVelocity π u₁ t) :=
    ((measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib).measurable
  rw [particleMarginalFlow_def, Measure.fst, lintegral_map hvm.eNorm measurable_fst]
  have hae := particleMarginalVelocity_comp_fst_ae_eq_condExp π t hu₁
  have hcongr : (fun p : E × E ↦ ‖particleMarginalVelocity π u₁ t p.1‖ₑ) =ᵐ[π t]
      fun p ↦ ‖(π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p‖ₑ :=
    hae.mono fun p hp ↦ congrArg (‖·‖ₑ) hp
  rw [lintegral_congr_ae hcongr]
  simpa using TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := π t)
    (m := MeasurableSpace.comap Prod.fst inferInstance) (u₁ t) le_rfl

/-- Conditional expectation projection identity for `particleMarginalVelocity` against any bounded
continuous linear-form field `L : E → E →L[ℝ] ℝ`. -/
theorem integral_clm_particleMarginalVelocity_eq [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) [∀ t, IsFiniteMeasure (π t)]
    {u₁ : ℝ → E × E → E} (t : ℝ) (hu₁ : Integrable (u₁ t) (π t))
    {L : E → E →L[ℝ] ℝ} (hL : Continuous L) {C : ℝ} (hLC : ∀ x, ‖L x‖ ≤ C) :
    ∫ x, L x (particleMarginalVelocity π u₁ t x) ∂(particleMarginalFlow π t) =
      ∫ p, L p.1 (u₁ t p) ∂(π t) := by
  have hm : MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance ≤
      (inferInstance : MeasurableSpace (E × E)) := measurable_fst.comap_le
  have hvm : StronglyMeasurable (particleMarginalVelocity π u₁ t) :=
    (measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib
  have hLv_meas : Measurable fun x : E ↦ L x (particleMarginalVelocity π u₁ t x) :=
    isBoundedBilinearMap_apply.continuous.measurable.comp (hL.measurable.prodMk hvm.measurable)
  rw [particleMarginalFlow_def, Measure.fst,
    integral_map measurable_fst.aemeasurable hLv_meas.aestronglyMeasurable]
  have hae := particleMarginalVelocity_comp_fst_ae_eq_condExp π t hu₁
  have hL_comap : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance]
      (fun p : E × E ↦ L p.1) := hL.stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
  have hpull := condExp_stronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hm hL_comap hu₁ C (.of_forall fun p ↦ hLC p.1)
  simp only [ContinuousLinearMap.id_apply] at hpull
  have hae2 : (fun p : E × E ↦ L p.1 (particleMarginalVelocity π u₁ t p.1)) =ᵐ[π t]
      (π t)[fun p : E × E ↦ L p.1 (u₁ t p) | MeasurableSpace.comap Prod.fst inferInstance] := by
    filter_upwards [hae, hpull] with p hp₁ hp₂; rw [hp₁, ← hp₂]
  rw [integral_congr_ae hae2, integral_condExp hm]

/-- **First-Coordinate Projection of the Two-Particle Continuity Equation**: if `π` solves the
two-particle continuity equation on `(a, b)` with velocity pair `(u₁, u₂)`, then for every smooth
compactly supported single-particle test function `φ : ℝ × E → ℝ` supported in `(a, b) × E`,
`∫ t in Ioo a b, ∫ p, fderiv ℝ φ (t, p.1) (1, u₁ t p) ∂(π t) = 0`. -/
theorem integral_integral_fderiv_fst_eq_zero_of_isContinuityEquation
    [FiniteDimensional ℝ E] [BorelSpace E]
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E} {a b : ℝ}
    (hce : TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) a b)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Set.Ioo a b ×ˢ Set.univ) :
    ∫ t in Set.Ioo a b, ∫ p, fderiv ℝ φ (t, p.1) (1, u₁ t p) ∂(π t) = 0 := by
  let P₁ : ℝ × (E × E) →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.fst ℝ E E)
  let Φ : ℝ × (E × E) → ℝ := φ ∘ P₁
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨C, hC⟩ :=
    (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hΦ_fderiv (q : ℝ × (E × E)) : fderiv ℝ Φ q = (fderiv ℝ φ (P₁ q)).comp P₁ :=
    (((hφ1.differentiable one_ne_zero (P₁ q)).hasFDerivAt).comp q P₁.hasFDerivAt).fderiv
  have hΦ_bound (q : ℝ × (E × E)) : ‖fderiv ℝ Φ q‖ ≤ C * ‖P₁‖ := by
    rw [hΦ_fderiv q]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hC (P₁ q)) (norm_nonneg P₁))
  have hΦ_supp : tsupport Φ ⊆ Set.Ioo a b ×ˢ Set.univ :=
    (tsupport_comp_subset_preimage φ P₁.continuous).trans fun ⟨t, p⟩ htp ↦ ⟨(hφs htp).1, trivial⟩
  rw [← hce.integral_integral_fderiv_eq_zero_of_norm_fderiv_le (hφ1.comp P₁.contDiff) hΦ_bound
    hΦ_supp]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
    integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; rw [hΦ_fderiv (t, p), ContinuousLinearMap.comp_apply]; rfl

/-! #### Joint Spacetime Conditional Velocity for General Continuity-Equation Flows -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Unit-mass shell `{t | n ≤ π t univ < n + 1}` used to decompose a measurable slice family into
finite kernels. -/
def unitMassShell (π : ℝ → Measure (E × E)) (n : ℕ) : Set ℝ :=
  {t : ℝ | (n : ℝ≥0∞) ≤ π t univ ∧ π t univ < (n + 1 : ℝ≥0∞)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Each `unitMassShell π n` is measurable whenever `π` is measurable. -/
lemma measurableSet_unitMassShell {π : ℝ → Measure (E × E)} (hπ : Measurable π) (n : ℕ) :
    MeasurableSet (unitMassShell π n) :=
  (measurableSet_le (measurable_const : Measurable fun _ : ℝ ↦ (n : ℝ≥0∞))
      ((Measure.measurable_coe .univ).comp hπ)).inter
    (measurableSet_lt ((Measure.measurable_coe .univ).comp hπ)
      (measurable_const : Measurable fun _ : ℝ ↦ (n + 1 : ℝ≥0∞)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- `s`-finite slice kernel on `ℝ` equal to `π t` whenever `π t univ < ∞`, constructed by
summing unit-mass shells `{t | (n : ℝ≥0∞) ≤ π t univ ∧ π t univ < (n + 1 : ℝ≥0∞)}`. -/
def sfiniteSliceKernel (π : ℝ → Measure (E × E)) : Kernel ℝ (E × E) := by
  classical
  exact if hπ : Measurable π then
    Kernel.sum fun n : ℕ ↦ Kernel.piecewise (measurableSet_unitMassShell hπ n) ⟨π, hπ⟩ 0
  else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma isSFiniteKernel_sfiniteSliceKernel (π : ℝ → Measure (E × E)) :
    IsSFiniteKernel (sfiniteSliceKernel π) := by
  classical
  unfold sfiniteSliceKernel
  by_cases hπ : Measurable π
  · rw [dite_eq_left_of_eq_true (eq_true hπ)]
    have hfin : ∀ n : ℕ, IsSFiniteKernel
        (Kernel.piecewise (measurableSet_unitMassShell hπ n) ⟨π, hπ⟩ 0) := fun n ↦ by
      have : IsFiniteKernel
          (Kernel.piecewise (measurableSet_unitMassShell hπ n) ⟨π, hπ⟩ 0) :=
        ⟨⟨(n + 1 : ℝ≥0∞), ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩,
          fun t ↦ by
            rw [Kernel.piecewise_apply']
            split_ifs with ht
            · exact ht.2.le
            · simp⟩⟩
      infer_instance
    exact @Kernel.isSFiniteKernel_sum _ _ _ _ _ _ _ hfin
  · rw [dite_eq_right_of_eq_false (eq_false hπ)]
    infer_instance

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma sfiniteSliceKernel_apply_of_lt_top {π : ℝ → Measure (E × E)} (hπ : Measurable π)
    {t : ℝ} (ht : π t univ < ∞) :
    sfiniteSliceKernel π t = π t := by
  classical
  unfold sfiniteSliceKernel
  rw [dite_eq_left_of_eq_true (eq_true hπ)]
  let r : ℝ≥0 := (π t univ).toNNReal
  have hr : (r : ℝ≥0∞) = π t univ := ENNReal.coe_toNNReal ht.ne
  let m : ℕ := ⌊(r : ℝ)⌋₊
  have hm_le : (m : ℝ≥0∞) ≤ π t univ := by
    rw [← hr]
    exact_mod_cast Nat.floor_le r.coe_nonneg
  have hm_lt : π t univ < (m + 1 : ℝ≥0∞) := by
    rw [← hr]
    exact_mod_cast Nat.lt_floor_add_one (r : ℝ)
  ext s hs
  rw [Kernel.sum_apply' _ t hs]
  have hterm (n : ℕ) :
      (Kernel.piecewise (measurableSet_unitMassShell hπ n) ⟨π, hπ⟩ 0) t s =
        if n = m then π t s else 0 := by
    rw [Kernel.piecewise_apply']
    by_cases hnm : n = m
    · subst hnm
      have hmem : t ∈ unitMassShell π m := ⟨hm_le, hm_lt⟩
      simp [hmem]
    · have hnotmem : t ∉ unitMassShell π n := by
        rintro ⟨hn1, hn2⟩
        apply hnm
        have h1 : (n : ℝ≥0∞) < (m + 1 : ℝ≥0∞) := hn1.trans_lt hm_lt
        have h2 : (m : ℝ≥0∞) < (n + 1 : ℝ≥0∞) := hm_le.trans_lt hn2
        have hn_lt : n < m + 1 := by exact_mod_cast h1
        have hm_lt' : m < n + 1 := by exact_mod_cast h2
        omega
      simp [hnotmem, hnm]
  simp_rw [hterm, tsum_ite_eq]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Spacetime two-particle measure on `ℝ × (E × E)` over `(a, b)`, constructed by composing
`volume.restrict (Ioo a b)` with `sfiniteSliceKernel π` when total spacetime mass is finite (and
`0` otherwise, so it is unconditionally an `IsFiniteMeasure`). -/
def spacetimePairMeasure (π : ℝ → Measure (E × E)) (a b : ℝ) : Measure (ℝ × (E × E)) := by
  classical
  let M := (volume.restrict (Ioo a b)) ⊗ₘ sfiniteSliceKernel π
  exact if M univ < ∞ then M else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
instance instIsFiniteMeasureSpacetimePairMeasure (π : ℝ → Measure (E × E)) (a b : ℝ) :
    IsFiniteMeasure (spacetimePairMeasure π a b) := by
  classical
  unfold spacetimePairMeasure
  dsimp only
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma spacetimePairMeasure_eq_compProd {π : ℝ → Measure (E × E)} {a b : ℝ}
    (hπ : Measurable π) (hmass : ∫⁻ t in Ioo a b, π t univ < ∞) :
    spacetimePairMeasure π a b = (volume.restrict (Ioo a b)) ⊗ₘ sfiniteSliceKernel π := by
  have : IsSFiniteKernel (sfiniteSliceKernel π) := isSFiniteKernel_sfiniteSliceKernel π
  have hlt : ((volume.restrict (Ioo a b)) ⊗ₘ sfiniteSliceKernel π) univ < ∞ := by
    rw [show (univ : Set (ℝ × (E × E))) = univ ×ˢ univ by ext; simp,
      Measure.compProd_apply_prod .univ .univ, Measure.restrict_univ]
    refine (lintegral_mono fun t ↦ ?_).trans_lt hmass
    by_cases ht : π t univ < ∞
    · rw [sfiniteSliceKernel_apply_of_lt_top hπ ht]
    · rw [eq_top_iff.2 (not_lt.1 ht)]
      exact le_top
  unfold spacetimePairMeasure
  dsimp only
  simp [hlt]

/-- Jointly measurable spacetime single-particle marginal velocity field on `(a, b) × E`, defined
via regular conditional distribution of `(t, p) ↦ u₁ t p` given `(t, p.1)` under
`spacetimePairMeasure π a b`. -/
def spacetimeParticleMarginalVelocity [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (a b : ℝ) (t : ℝ) (x : E) : E :=
  ∫ v, v ∂(ProbabilityTheory.condDistrib
    (fun r : ℝ × (E × E) ↦ u₁ r.1 r.2)
    (fun r : ℝ × (E × E) ↦ (r.1, r.2.1))
    (spacetimePairMeasure π a b) (t, x))

@[grind =]
theorem spacetimeParticleMarginalVelocity_def [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (a b t : ℝ) (x : E) :
    spacetimeParticleMarginalVelocity π u₁ a b t x =
      ∫ v, v ∂(ProbabilityTheory.condDistrib
        (fun r : ℝ × (E × E) ↦ u₁ r.1 r.2)
        (fun r : ℝ × (E × E) ↦ (r.1, r.2.1))
        (spacetimePairMeasure π a b) (t, x)) := rfl

/-- Joint `(t, x)`-measurability of `spacetimeParticleMarginalVelocity π u₁ a b`. -/
theorem measurable_uncurry_spacetimeParticleMarginalVelocity [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (a b : ℝ) :
    Measurable (Function.uncurry (spacetimeParticleMarginalVelocity π u₁ a b)) :=
  ((measurable_snd (α := ℝ × E)).stronglyMeasurable.integral_condDistrib).measurable

/-- Spacetime conditional-expectation characterization of `spacetimeParticleMarginalVelocity` under
a two-particle continuity equation. -/
theorem ae_spacetimeParticleMarginalVelocity_eq_condExp [FiniteDimensional ℝ E] [BorelSpace E]
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E} {a b : ℝ}
    (hce : TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) a b) :
    (fun r : ℝ × (E × E) ↦ spacetimeParticleMarginalVelocity π u₁ a b r.1 r.2.1)
      =ᵐ[spacetimePairMeasure π a b]
      (spacetimePairMeasure π a b)[fun r : ℝ × (E × E) ↦ u₁ r.1 r.2 |
        MeasurableSpace.comap (fun r : ℝ × (E × E) ↦ (r.1, r.2.1)) inferInstance] := by
  have : IsSFiniteKernel (sfiniteSliceKernel π) := isSFiniteKernel_sfiniteSliceKernel π
  have hM := spacetimePairMeasure_eq_compProd hce.measurable hce.lintegral_measure_univ_lt_top
  have hu₁_meas : Measurable fun r : ℝ × (E × E) ↦ u₁ r.1 r.2 :=
    measurable_fst.comp hce.measurable_velocity
  have hu₁_int : Integrable (fun r : ℝ × (E × E) ↦ u₁ r.1 r.2) (spacetimePairMeasure π a b) := by
    refine ⟨hu₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hM, Measure.lintegral_compProd hu₁_meas.eNorm]
    have hae_fin := hce.ae_isFiniteMeasure_and_integrable
    refine (lintegral_mono_ae ?_).trans_lt hce.lintegral_lintegral_enorm_lt_top
    filter_upwards [hae_fin] with t ⟨hfin, _⟩
    rw [sfiniteSliceKernel_apply_of_lt_top hce.measurable (measure_lt_top (π t) univ)]
    refine lintegral_mono fun p ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left ‖u₁ t p‖ ‖u₂ t p‖)
  exact (ProbabilityTheory.condExp_ae_eq_integral_condDistrib'
    (measurable_fst.prodMk measurable_snd.fst) hu₁_int).symm

/-- For almost every `t ∈ (a, b)`, `spacetimeParticleMarginalVelocity π u₁ a b t ∘ Prod.fst` agrees
`(π t)`-almost everywhere with the slicewise conditional expectation
`(π t)[u₁ t | comap Prod.fst]`. -/
theorem ae_spacetimeParticleMarginalVelocity_comp_fst_eq_slice_condExp
    [FiniteDimensional ℝ E] [BorelSpace E]
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E} {a b : ℝ}
    (hce : TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun p : E × E ↦ spacetimeParticleMarginalVelocity π u₁ a b t p.1) =ᵐ[π t]
        (π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] := by
  let μT : Measure ℝ := volume.restrict (Ioo a b)
  let κ := sfiniteSliceKernel π
  have : IsSFiniteKernel κ := isSFiniteKernel_sfiniteSliceKernel π
  let M := spacetimePairMeasure π a b
  have hM : M = μT ⊗ₘ κ :=
    spacetimePairMeasure_eq_compProd hce.measurable hce.lintegral_measure_univ_lt_top
  let G : ℝ × (E × E) → ℝ × E := fun r ↦ (r.1, r.2.1)
  have hG : Measurable G := measurable_fst.prodMk measurable_snd.fst
  have hmG : MeasurableSpace.comap G inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × (E × E))) := hG.comap_le
  let vs := spacetimeParticleMarginalVelocity π u₁ a b
  have hvs_meas : Measurable (Function.uncurry vs) :=
    measurable_uncurry_spacetimeParticleMarginalVelocity π u₁ a b
  have hu₁_meas : Measurable fun r : ℝ × (E × E) ↦ u₁ r.1 r.2 :=
    measurable_fst.comp hce.measurable_velocity
  have hu₁_int : Integrable (fun r : ℝ × (E × E) ↦ u₁ r.1 r.2) M := by
    refine ⟨hu₁_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hM, Measure.lintegral_compProd hu₁_meas.eNorm]
    refine (lintegral_mono_ae ?_).trans_lt hce.lintegral_lintegral_enorm_lt_top
    filter_upwards [hce.ae_isFiniteMeasure_and_integrable] with t ⟨hfin, _⟩
    rw [sfiniteSliceKernel_apply_of_lt_top hce.measurable (measure_lt_top (π t) univ)]
    refine lintegral_mono fun p ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left ‖u₁ t p‖ ‖u₂ t p‖)
  have hvs_ce := ae_spacetimeParticleMarginalVelocity_eq_condExp hce
  have hvs_int : Integrable (fun r : ℝ × (E × E) ↦ vs r.1 r.2.1) M :=
    integrable_condExp.congr hvs_ce.symm
  have hvs_int_κ : Integrable (fun r : ℝ × (E × E) ↦ vs r.1 r.2.1) (μT ⊗ₘ κ) := by rwa [← hM]
  have hu₁_int_κ : Integrable (fun r : ℝ × (E × E) ↦ u₁ r.1 r.2) (μT ⊗ₘ κ) := by rwa [← hM]
  have hvs_slice_κ : ∀ᵐ t ∂μT, Integrable (fun p : E × E ↦ vs t p.1) (κ t) :=
    ((Measure.integrable_compProd_iff hvs_int_κ.1).1 hvs_int_κ).1
  have h_set_eq : ∀ A : Set E, MeasurableSet A → ∀ᵐ t ∂μT,
      (∫ p in Prod.fst ⁻¹' A, vs t p.1 ∂(π t)) =
        ∫ p in Prod.fst ⁻¹' A, (π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p
          ∂(π t) := by
    intro A hA
    let S_A : Set (ℝ × (E × E)) := G ⁻¹' (univ ×ˢ A)
    have hSA : MeasurableSet S_A := hG (MeasurableSet.univ.prod hA)
    let f_v : ℝ × (E × E) → E := S_A.indicator fun r ↦ vs r.1 r.2.1
    let f_u : ℝ × (E × E) → E := S_A.indicator fun r ↦ u₁ r.1 r.2
    have hfv_int : Integrable f_v (μT ⊗ₘ κ) := hvs_int_κ.indicator hSA
    have hfu_int : Integrable f_u (μT ⊗ₘ κ) := hu₁_int_κ.indicator hSA
    have hfv_t_int : Integrable (fun t ↦ ∫ p, f_v (t, p) ∂(κ t)) μT := by
      have hnorm := ((Measure.integrable_compProd_iff hfv_int.1).1 hfv_int).2
      have hsm : StronglyMeasurable f_v :=
        (hvs_meas.comp hG).stronglyMeasurable.indicator hSA
      refine hnorm.mono' ?_ (.of_forall fun t ↦ norm_integral_le_integral_norm _)
      exact AEStronglyMeasurable.integral_kernel_compProd
        (κ := Kernel.const Unit μT) (η := Kernel.prodMkLeft Unit κ) (a := ())
        hfv_int.1
    have hfu_t_int : Integrable (fun t ↦ ∫ p, f_u (t, p) ∂(κ t)) μT := by
      have hnorm := ((Measure.integrable_compProd_iff hfu_int.1).1 hfu_int).2
      refine hnorm.mono' ?_ (.of_forall fun t ↦ norm_integral_le_integral_norm _)
      exact AEStronglyMeasurable.integral_kernel_compProd
        (κ := Kernel.const Unit μT) (η := Kernel.prodMkLeft Unit κ) (a := ())
        hfu_int.1
    have h_ae_Fv_Fu : (fun t ↦ ∫ p, f_v (t, p) ∂(κ t)) =ᵐ[μT] fun t ↦ ∫ p, f_u (t, p) ∂(κ t) := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hfv_t_int hfu_t_int fun B hB _ ↦ ?_
      have hBv : ∫ t in B, (∫ p, f_v (t, p) ∂(κ t)) ∂μT =
          ∫ r in B ×ˢ univ, f_v r ∂(μT ⊗ₘ κ) := by
        simpa [Measure.restrict_univ] using
          (Measure.setIntegral_compProd hB .univ hfv_int.integrableOn).symm
      have hBu : ∫ t in B, (∫ p, f_u (t, p) ∂(κ t)) ∂μT =
          ∫ r in B ×ˢ univ, f_u r ∂(μT ⊗ₘ κ) := by
        simpa [Measure.restrict_univ] using
          (Measure.setIntegral_compProd hB .univ hfu_int.integrableOn).symm
      have h_inter : (B ×ˢ univ) ∩ S_A = G ⁻¹' (B ×ˢ A) := by ext r; simp [S_A, G]
      have hBA_m : MeasurableSet[MeasurableSpace.comap G inferInstance] (G ⁻¹' (B ×ˢ A)) :=
        ⟨B ×ˢ A, hB.prod hA, rfl⟩
      rw [hBv, hBu, ← hM, setIntegral_indicator hSA, setIntegral_indicator hSA, h_inter,
        setIntegral_congr_ae (hmG _ hBA_m) (hvs_ce.mono fun r hr _ ↦ hr),
        setIntegral_condExp hmG hu₁_int hBA_m]
    filter_upwards [hce.ae_isFiniteMeasure_and_integrable, h_ae_Fv_Fu] with t ⟨hfin, huit⟩ hFvFu
    have hκt : κ t = π t :=
      sfiniteSliceKernel_apply_of_lt_top hce.measurable (measure_lt_top (π t) univ)
    have hu1t : Integrable (u₁ t) (π t) := huit.fst
    have hfv_eq : ∫ p, f_v (t, p) ∂(κ t) = ∫ p in Prod.fst ⁻¹' A, vs t p.1 ∂(π t) := by
      rw [hκt, ← integral_indicator (measurable_fst hA)]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      by_cases hp : p.1 ∈ A <;> simp [f_v, S_A, G, hp]
    have hfu_eq : ∫ p, f_u (t, p) ∂(κ t) =
        ∫ p in Prod.fst ⁻¹' A, (π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p
          ∂(π t) := by
      rw [hκt]
      calc ∫ p, f_u (t, p) ∂(π t)
          = ∫ p, ((Prod.fst : E × E → E) ⁻¹' A).indicator (u₁ t) p ∂(π t) := by
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            by_cases hp : p.1 ∈ A <;> simp [f_u, S_A, G, hp]
        _ = ∫ p in Prod.fst ⁻¹' A, u₁ t p ∂(π t) := integral_indicator (measurable_fst hA)
        _ = ∫ p in Prod.fst ⁻¹' A, (π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p
              ∂(π t) :=
            (setIntegral_condExp measurable_fst.comap_le hu1t ⟨A, hA, rfl⟩).symm
    rw [← hfv_eq, ← hfu_eq, hFvFu]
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
  let 𝒜' : Set (Set (E × E)) := (fun A ↦ Prod.fst ⁻¹' A) '' 𝒜
  have h𝒜'_pi : IsPiSystem 𝒜' := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ hne
    have hA_ne : (A₁ ∩ A₂).Nonempty := by
      obtain ⟨p, hp₁, hp₂⟩ := hne
      exact ⟨p.1, hp₁, hp₂⟩
    exact ⟨A₁ ∩ A₂, h𝒜_pi A₁ hA₁ A₂ hA₂ hA_ne, rfl⟩
  have h𝒜'_gen : MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance =
      MeasurableSpace.generateFrom 𝒜' := by
    rw [h𝒜_gen, MeasurableSpace.comap_generateFrom]
  have h_ae_𝒜 : ∀ᵐ t ∂μT, ∀ A ∈ 𝒜,
      (∫ p in Prod.fst ⁻¹' A, vs t p.1 ∂(π t)) =
        ∫ p in Prod.fst ⁻¹' A, (π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p
          ∂(π t) :=
    (ae_ball_iff ((countable_ofPred_finite_subset
      (TopologicalSpace.countable_countableBasis E)).image _)).2 fun A hA ↦
      h_set_eq A (h𝒜_meas A hA)
  filter_upwards [hce.ae_isFiniteMeasure_and_integrable, hvs_slice_κ, h_ae_𝒜] with t
    ⟨hfin, huit⟩ hvs_t h_eq_𝒜
  have hκt : κ t = π t :=
    sfiniteSliceKernel_apply_of_lt_top hce.measurable (measure_lt_top (π t) univ)
  rw [hκt] at hvs_t
  have hm₁ : MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance ≤
      Prod.instMeasurableSpace := measurable_fst.comap_le
  have hvs_sm_m₁ :
      StronglyMeasurable[MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance]
        (fun p : E × E ↦ vs t p.1) :=
    (hvs_meas.comp measurable_prodMk_left).stronglyMeasurable.comp_measurable
      (comap_measurable (Prod.fst : E × E → E))
  have hce_sm_m₁ :
      StronglyMeasurable[MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance]
        ((π t)[u₁ t | MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance]) :=
    stronglyMeasurable_condExp
  have hce_int_t :
      Integrable ((π t)[u₁ t | MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance])
        (π t) := integrable_condExp
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm₁
    (fun s _ _ ↦ hvs_t.integrableOn) (fun s _ _ ↦ hce_int_t.integrableOn) ?_
    hvs_sm_m₁.aestronglyMeasurable hce_sm_m₁.aestronglyMeasurable
  intro s hs _
  induction s, hs using MeasurableSpace.induction_on_inter h𝒜'_gen h𝒜'_pi with
  | empty => simp
  | basic S hS =>
    obtain ⟨A, hA, rfl⟩ := hS
    exact h_eq_𝒜 A hA
  | compl s hs ih =>
    have huniv : (∫ p, vs t p.1 ∂(π t)) =
        ∫ p, (π t)[u₁ t | MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance] p ∂(π t) := by
      have hU := h_eq_𝒜 univ ⟨∅, ⟨finite_empty, empty_subset _⟩, sInter_empty⟩
      simpa using hU
    rw [setIntegral_compl (hm₁ s hs) hvs_t, setIntegral_compl (hm₁ s hs) hce_int_t,
      huniv, ih (measure_lt_top _ _)]
  | iUnion f hdisj hf ih =>
    have hf' : ∀ i, MeasurableSet (f i) := fun i ↦ hm₁ (f i) (hf i)
    rw [integral_iUnion hf' hdisj hvs_t.integrableOn,
      integral_iUnion hf' hdisj hce_int_t.integrableOn]
    exact tsum_congr fun i ↦ ih i (measure_lt_top _ _)

/-- When every slice `π t` is finite, `spacetimeParticleMarginalVelocity π u₁ a b t` agrees
`particleMarginalFlow π t`-a.e. with slicewise `particleMarginalVelocity π u₁ t` for almost every
`t ∈ (a, b)`. -/
theorem ae_spacetimeParticleMarginalVelocity_eq_particleMarginalVelocity
    [FiniteDimensional ℝ E] [BorelSpace E]
    {π : ℝ → Measure (E × E)} [∀ t, IsFiniteMeasure (π t)]
    {u₁ u₂ : ℝ → E × E → E} {a b : ℝ}
    (hce : TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      spacetimeParticleMarginalVelocity π u₁ a b t =ᵐ[particleMarginalFlow π t]
        particleMarginalVelocity π u₁ t := by
  have hvs_meas := measurable_uncurry_spacetimeParticleMarginalVelocity π u₁ a b
  filter_upwards [ae_spacetimeParticleMarginalVelocity_comp_fst_eq_slice_condExp hce,
    hce.ae_isFiniteMeasure_and_integrable] with t hcond ⟨_, huit⟩
  have hslice := particleMarginalVelocity_comp_fst_ae_eq_condExp π t huit.fst
  have hcomp : (fun p : E × E ↦ spacetimeParticleMarginalVelocity π u₁ a b t p.1) =ᵐ[π t]
      fun p : E × E ↦ particleMarginalVelocity π u₁ t p.1 :=
    hcond.trans hslice.symm
  have hm1 : Measurable (spacetimeParticleMarginalVelocity π u₁ a b t) :=
    hvs_meas.comp measurable_prodMk_left
  have hm2 : Measurable (particleMarginalVelocity π u₁ t) :=
    ((measurable_snd (α := E)).stronglyMeasurable.integral_condDistrib).measurable
  rw [particleMarginalFlow_def, Measure.fst]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hm1 hm2)).2 hcomp

/-- **Particle Marginalization Continuity Equation**: for any two-particle continuity-equation
solution `(π, (u₁, u₂))` on `(a, b)`, the single-particle marginal flow `particleMarginalFlow π` and
the jointly measurable conditional velocity `spacetimeParticleMarginalVelocity π u₁ a b` solve the
single-particle continuity equation
$\partial_t \rho_t + \nabla_{\bm{x}} \cdot (\rho_t \bm{v}_t) = 0$ on `(a, b)`. -/
theorem isContinuityEquation_particleMarginalFlow [FiniteDimensional ℝ E] [BorelSpace E]
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E} {a b : ℝ}
    (hce : TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) a b) :
    TauCeti.IsContinuityEquation (particleMarginalFlow π)
      (spacetimeParticleMarginalVelocity π u₁ a b) a b where
  measurable := by
    refine (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_).comp hce.measurable
    simp_rw [Measure.fst_apply hs]; exact Measure.measurable_coe (measurable_fst hs)
  measurable_velocity := measurable_uncurry_spacetimeParticleMarginalVelocity π u₁ a b
  lintegral_measure_univ_lt_top := by
    simp only [particleMarginalFlow_def, Measure.fst_univ]
    exact hce.lintegral_measure_univ_lt_top
  lintegral_lintegral_enorm_lt_top := by
    have hvs_meas := measurable_uncurry_spacetimeParticleMarginalVelocity π u₁ a b
    refine (lintegral_mono_ae ?_).trans_lt hce.lintegral_lintegral_enorm_lt_top
    filter_upwards [ae_spacetimeParticleMarginalVelocity_comp_fst_eq_slice_condExp hce,
      hce.ae_isFiniteMeasure_and_integrable] with t hcond ⟨hfin, huit⟩
    have hvt_m : Measurable (spacetimeParticleMarginalVelocity π u₁ a b t) :=
      hvs_meas.comp measurable_prodMk_left
    rw [particleMarginalFlow_def, Measure.fst, lintegral_map hvt_m.eNorm measurable_fst]
    have hcongr : (fun p : E × E ↦ ‖spacetimeParticleMarginalVelocity π u₁ a b t p.1‖ₑ) =ᵐ[π t]
        fun p ↦ ‖(π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p‖ₑ :=
      hcond.mono fun p hp ↦ congrArg (‖·‖ₑ) hp
    rw [lintegral_congr_ae hcongr]
    have hle : ∫⁻ p, ‖(π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p‖ₑ ∂(π t) ≤
        ∫⁻ p, ‖u₁ t p‖ₑ ∂(π t) := by
      simpa using TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := π t)
        (m := MeasurableSpace.comap Prod.fst inferInstance) (u₁ t) le_rfl
    refine hle.trans (lintegral_mono fun p ↦ ?_)
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_max_left ‖u₁ t p‖ ‖u₂ t p‖)
  integral_integral_fderiv_eq_zero φ hφ hφc hφs := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    obtain ⟨C, hC⟩ :=
      (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hvs_meas := measurable_uncurry_spacetimeParticleMarginalVelocity π u₁ a b
    rw [← integral_integral_fderiv_fst_eq_zero_of_isContinuityEquation hce hφ hφc hφs]
    refine integral_congr_ae ?_
    filter_upwards [ae_spacetimeParticleMarginalVelocity_comp_fst_eq_slice_condExp hce,
      hce.ae_isFiniteMeasure_and_integrable] with t hcond ⟨hfin, huit⟩
    have hu1 : Integrable (u₁ t) (π t) := huit.fst
    let L : E → E →L[ℝ] ℝ := fun x ↦ (fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hDφ : Continuous fun x : E ↦ fderiv ℝ φ (t, x) :=
      (hφ1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
    have hLc : Continuous L := hDφ.clm_comp continuous_const
    have hLC (x : E) : ‖L x‖ ≤ C :=
      ContinuousLinearMap.opNorm_le_bound _ hC0 fun w ↦
        (fderiv ℝ φ (t, x)).le_of_opNorm_le_of_le (hC (t, x)) (by simp [Prod.norm_def])
    have hvm : Measurable (spacetimeParticleMarginalVelocity π u₁ a b t) :=
      hvs_meas.comp measurable_prodMk_left
    have hvi : Integrable (spacetimeParticleMarginalVelocity π u₁ a b t)
        (particleMarginalFlow π t) := by
      refine ⟨hvm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
      rw [particleMarginalFlow_def, Measure.fst, lintegral_map hvm.eNorm measurable_fst]
      have hcongr : (fun p : E × E ↦ ‖spacetimeParticleMarginalVelocity π u₁ a b t p.1‖ₑ) =ᵐ[π t]
          fun p ↦ ‖(π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p‖ₑ :=
        hcond.mono fun p hp ↦ congrArg (‖·‖ₑ) hp
      rw [lintegral_congr_ae hcongr]
      have hle : ∫⁻ p, ‖(π t)[u₁ t | MeasurableSpace.comap Prod.fst inferInstance] p‖ₑ ∂(π t) ≤
          ∫⁻ p, ‖u₁ t p‖ₑ ∂(π t) := by
        simpa using TauCeti.MeasureTheory.lintegral_enorm_condExp_rpow_le (μ := π t)
          (m := MeasurableSpace.comap Prod.fst inferInstance) (u₁ t) le_rfl
      exact hle.trans_lt hu1.2
    have hA_marg :
        Integrable (fun x : E ↦ fderiv ℝ φ (t, x) (1, 0)) (particleMarginalFlow π t) :=
      (integrable_const C).mono' ((hDφ.clm_apply continuous_const).aestronglyMeasurable)
        (.of_forall fun x ↦ by
          simpa using (fderiv ℝ φ (t, x)).le_of_opNorm_le_of_le (hC (t, x))
            (by simp [Prod.norm_def] : ‖((1 : ℝ), (0 : E))‖ ≤ 1))
    have hLv_meas : Measurable fun x : E ↦
        L x (spacetimeParticleMarginalVelocity π u₁ a b t x) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp (hLc.measurable.prodMk hvm)
    have hB_marg : Integrable
        (fun x : E ↦ L x (spacetimeParticleMarginalVelocity π u₁ a b t x))
        (particleMarginalFlow π t) :=
      (hvi.norm.const_mul C).mono' hLv_meas.aestronglyMeasurable
        (.of_forall fun x ↦ (L x).le_of_opNorm_le (hLC x) _)
    have hA_pair : Integrable (fun p : E × E ↦ fderiv ℝ φ (t, p.1) (1, 0)) (π t) :=
      hA_marg.comp_measurable measurable_fst
    have hB_pair : Integrable (fun p : E × E ↦ L p.1 (u₁ t p)) (π t) :=
      (hu1.norm.const_mul C).mono'
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          ((hLc.comp continuous_fst).aestronglyMeasurable.prodMk hu1.1))
        (.of_forall fun p ↦ (L p.1).le_of_opNorm_le (hLC p.1) _)
    have hsplit_marg : ∫ x, fderiv ℝ φ (t, x) (1, spacetimeParticleMarginalVelocity π u₁ a b t x)
          ∂(particleMarginalFlow π t) =
        (∫ x, fderiv ℝ φ (t, x) (1, 0) ∂(particleMarginalFlow π t)) +
          ∫ x, L x (spacetimeParticleMarginalVelocity π u₁ a b t x)
            ∂(particleMarginalFlow π t) := by
      rw [← integral_add hA_marg hB_marg]; congr 1 with x
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    have hsplit_pair : ∫ p, fderiv ℝ φ (t, p.1) (1, u₁ t p) ∂(π t) =
        (∫ p, fderiv ℝ φ (t, p.1) (1, 0) ∂(π t)) + ∫ p, L p.1 (u₁ t p) ∂(π t) := by
      rw [← integral_add hA_pair hB_pair]; congr 1 with p
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit_marg, hsplit_pair]
    congr 1
    · rw [particleMarginalFlow_def, Measure.fst,
        integral_map measurable_fst.aemeasurable hA_marg.1]
    · rw [particleMarginalFlow_def, Measure.fst,
        integral_map measurable_fst.aemeasurable hLv_meas.aestronglyMeasurable]
      have hm : MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance ≤
          (inferInstance : MeasurableSpace (E × E)) := measurable_fst.comap_le
      have hL_comap : StronglyMeasurable[MeasurableSpace.comap (Prod.fst : E × E → E) inferInstance]
          (fun p : E × E ↦ L p.1) :=
        hLc.stronglyMeasurable.comp_measurable (comap_measurable Prod.fst)
      have hpull := condExp_stronglyMeasurable_bilin_of_bound
        (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hm hL_comap hu1 C (.of_forall fun p ↦ hLC p.1)
      simp only [ContinuousLinearMap.id_apply] at hpull
      have hae2 :
          (fun p : E × E ↦ L p.1 (spacetimeParticleMarginalVelocity π u₁ a b t p.1)) =ᵐ[π t]
            (π t)[fun p : E × E ↦ L p.1 (u₁ t p) |
              MeasurableSpace.comap Prod.fst inferInstance] := by
        filter_upwards [hcond, hpull] with p hp₁ hp₂; rw [hp₁, ← hp₂]
      rw [integral_congr_ae hae2, integral_condExp hm]

/-- For a jointly measurable family of `C¹` curves `x : Ω → ℝ → E`, `(ω, t) ↦ deriv (x ω) t` is
jointly measurable. -/
private lemma measurable_uncurry_deriv {Ω : Type*} [MeasurableSpace Ω] [BorelSpace E]
    [SecondCountableTopology E] {x : Ω → ℝ → E} (hx : Measurable (Function.uncurry x))
    (hxc : ∀ ω, ContDiff ℝ 1 (x ω)) :
    Measurable (Function.uncurry fun ω : Ω ↦ deriv (x ω)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let F : ℕ → Ω × ℝ → E := fun n p ↦ (δ n)⁻¹ • (x p.1 (p.2 + δ n) - x p.1 p.2)
  have hFm (n : ℕ) : Measurable (F n) :=
    ((hx.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hx).const_smul
      (δ n)⁻¹
  have hFlim (p : Ω × ℝ) : Tendsto (fun n ↦ F n p) atTop (𝓝 (deriv (x p.1) p.2)) := by
    have hd : HasDerivAt (x p.1) (deriv (x p.1) p.2) p.2 :=
      ((hxc p.1).differentiable one_ne_zero p.2).hasDerivAt
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ • (x p.1 (p.2 + h) - x p.1 p.2))
        (𝓝[≠] 0) (𝓝 (deriv (x p.1) p.2)) := by
      simpa [slope_def_module] using hd.tendsto_slope_zero
    exact hsl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (.of_forall fun n ↦ one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)))
  exact measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hFlim)

/-- **Lagrangian Single-Particle Marginalization for Travelling Pair Families**:
`particleMarginalFlow (pairMarginalFlow q x y)` solves `TauCeti.IsContinuityEquation` on `(0, 1)`
with its barycentric single-particle velocity field. -/
theorem isContinuityEquation_particleMarginalFlow_of_travellingPairFamily
    [FiniteDimensional ℝ E] [BorelSpace E]
    (q : Measure ((E × E) × (E × E))) [IsFiniteMeasure q]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hint : ∫⁻ ω, (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖deriv (x ω) t‖ₑ) ∂q < ∞) :
    ∃ v : ℝ → E → E,
      TauCeti.IsContinuityEquation (particleMarginalFlow (pairMarginalFlow q x y)) v 0 1 ∧
      (fun r : ℝ × ((E × E) × (E × E)) ↦ v r.1 (x r.2 r.1)) =
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod q)[fun r ↦ deriv (x r.2) r.1 |
          MeasurableSpace.comap (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, x r.2 r.1))
            inferInstance] := by
  have hdx : Measurable (Function.uncurry fun ω : (E × E) × (E × E) ↦ deriv (x ω)) :=
    measurable_uncurry_deriv hxy.1 fun ω ↦ (hxy.2.2 ω).1
  obtain ⟨v, hce, hv, -⟩ := TauCeti.exists_isContinuityEquation_map q
    (γ := x) (V := fun ω t ↦ deriv (x ω) t) (a := 0) (b := 1) hxy.1 hdx
    (.of_forall fun ω ↦ (hxy.2.2 ω).1.contDiffOn.absolutelyContinuousOnInterval)
    (.of_forall fun ω ↦ .of_forall fun t _ ↦
      ((hxy.2.2 ω).1.differentiable one_ne_zero t).hasDerivAt) hint
  have hflow : particleMarginalFlow (pairMarginalFlow q x y) = fun t ↦ q.map (fun ω ↦ x ω t) := by
    ext1 t; exact particleMarginalFlow_pairMarginalFlow q hxy t
  rw [hflow]; exact ⟨v, hce, hv⟩

/-- **Initial Single-Particle Marginal under First-Marginal Coupling**: if `q.fst ∈ Π(μ₀, μ₁)`,
then $\rho_0 = \mu_0$. -/
theorem particleMarginalFlow_zero_of_fst_isCoupling {μ₀ μ₁ : Measure E}
    {q : Measure ((E × E) × (E × E))} (hq : TauCeti.IsCoupling q.fst μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y) :
    particleMarginalFlow (pairMarginalFlow q x y) 0 = μ₀ := by
  rw [particleMarginalFlow_pairMarginalFlow q hxy 0]
  have heq : (fun ω : (E × E) × (E × E) ↦ x ω 0) = Prod.fst ∘ Prod.fst := by
    ext ω; exact (hxy.2.2 ω).2.2.1
  rw [heq, ← Measure.map_map measurable_fst measurable_fst]; exact hq.fst_eq

/-- **Terminal Single-Particle Marginal under First-Marginal Coupling**: if `q.fst ∈ Π(μ₀, μ₁)`,
then $\rho_1 = \mu_1$. -/
theorem particleMarginalFlow_one_of_fst_isCoupling {μ₀ μ₁ : Measure E}
    {q : Measure ((E × E) × (E × E))} (hq : TauCeti.IsCoupling q.fst μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y) :
    particleMarginalFlow (pairMarginalFlow q x y) 1 = μ₁ := by
  rw [particleMarginalFlow_pairMarginalFlow q hxy 1]
  have heq : (fun ω : (E × E) × (E × E) ↦ x ω 1) = Prod.snd ∘ Prod.fst := by
    ext ω; exact (hxy.2.2 ω).2.2.2.1
  rw [heq, ← Measure.map_map measurable_snd measurable_fst]; exact hq.snd_eq

end ParticleMarginalization

end Papers.arxiv_2609_20008
