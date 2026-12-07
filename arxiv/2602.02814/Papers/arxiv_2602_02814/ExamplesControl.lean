module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Sub-optimality bounds for certainty equivalent policies in partially
   observed systems", arXiv:2602.02814, https://arxiv.org/abs/2602.02814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02814.ExamplesBasic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Illustrative Examples II: Event-Triggered Control, Multi-Particle Systems, and Non-Vacuity

This module formalizes Sections 3.5, 3.6, and Appendix A of Bozkurt, Mahajan, Nayyar, and Ouyang
(`arXiv:2602.02814`), together with a concrete non-vacuity witness for the main theorem:

- **Section 3.5 (`eventTriggeredEst`, `example_5_event_triggered_control`)**: recursive
  controller state estimator `x̂_{t|t}` (eqs. `eq:X-t-t`, `eq:X-t-t-1`), event-triggered sensor
  transmission guarantee `d_X(X_t, x̂_{t|t}) ≤ r`, and sub-optimality bound via Theorem 2.
- **Section 3.6 & Appendix A (`lemma_4_mean_field`, `example_6_mean_field_bound`)**:
  `n`-particle system with weighted mean abstraction `φ(x) = ∑_i α_i x_i`, unconditional proof
  of Lemma 1 (`lem:mean_field`) via identical-noise coupling in `W_1`, and explicit sub-optimality
  bound (eq. `eq:lemma1_bound`).
- **Joint Non-Vacuity Witness (`joint_nonvacuity_witness`)**: explicit 2-stage continuous-state
  POMDP satisfying all hypotheses of `theorem_1_main` and `example_1_bounded_obs_noise` jointly.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_02814

universe u₁ u₂ u₃

/-! ### 1. Section 3.5: Control with event-triggered communication -/

/-- Recursive remote-controller state prediction `x̂_{t|t-1}` and filtered estimate `x̂_{t|t}`
for event-triggered communication (`Y_t = Option X`, `none = 𝔈`, `some x = x`; eqs. `eq:X-t-t`
and `eq:X-t-t-1`). -/
def eventTriggeredEstPair {X : Type u₁} {A : Type u₂} (x0 : X) (g : X → A → X) :
    {t : ℕ} → History (Option X) A t → X × X
  | 0, History.init y => (x0, y.getD x0)
  | _ + 1, History.step h a y' =>
      let prev := (eventTriggeredEstPair x0 g h).2
      let pred := g prev a
      (pred, y'.getD pred)

/-- Controller state estimate `ℰ_t(h_t) = x̂_{t|t}` (eq. `eq:X-t-t`). -/
def eventTriggeredEst {X : Type u₁} {A : Type u₂} (x0 : X) (g : X → A → X)
    (t : ℕ) (h : History (Option X) A t) : X :=
  (eventTriggeredEstPair x0 g h).2

theorem measurable_eventTriggeredEstPair {X : Type u₁} {A : Type u₂}
    [MeasurableSpace X] {mOpt : MeasurableSpace (Option X)} [MeasurableSpace A]
    (x0 : X) {g : X → A → X}
    (hg : Measurable (fun p : X × A ↦ g p.1 p.2))
    (hGetD : Measurable (fun p : Option X × X ↦ p.1.getD p.2)) :
    ∀ t : ℕ, Measurable (eventTriggeredEstPair x0 g (t := t))
  | 0 => by
      have h0 : Measurable (fun y : Option X ↦ (x0, y.getD x0)) :=
        measurable_const.prodMk (hGetD.comp (measurable_id.prodMk measurable_const))
      have heq : eventTriggeredEstPair x0 g (t := 0) =
          (fun y : Option X ↦ (x0, y.getD x0)) ∘ historyObs := by
        funext h; cases h; simp [eventTriggeredEstPair]
      rw [heq]
      exact h0.comp measurable_historyObs
  | t + 1 => by
      let prevMeas : Measurable (fun h : History (Option X) A t ↦
          (eventTriggeredEstPair x0 g h).2) :=
        measurable_snd.comp (measurable_eventTriggeredEstPair x0 hg hGetD t)
      have hpred : Measurable (fun q : (History (Option X) A t × A) × Option X ↦
          g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2) :=
        hg.comp ((prevMeas.comp measurable_fst.fst).prodMk measurable_fst.snd)
      have hest : Measurable (fun q : (History (Option X) A t × A) × Option X ↦
          q.2.getD (g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2)) :=
        hGetD.comp (measurable_snd.prodMk hpred)
      have heq : eventTriggeredEstPair x0 g (t := t + 1) =
          (fun q : (History (Option X) A t × A) × Option X ↦
            (g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2,
              q.2.getD (g (eventTriggeredEstPair x0 g q.1.1).2 q.1.2))) ∘
            historySuccProj (Option X) A t := by
        funext h; cases h
        simp [eventTriggeredEstPair]
      rw [heq]
      exact (hpred.prodMk hest).comp (measurable_historySuccProj (Option X) A t)

theorem measurable_eventTriggeredEst {X : Type u₁} {A : Type u₂}
    [MeasurableSpace X] {mOpt : MeasurableSpace (Option X)} [MeasurableSpace A]
    (x0 : X) {g : X → A → X}
    (hg : Measurable (fun p : X × A ↦ g p.1 p.2))
    (hGetD : Measurable (fun p : Option X × X ↦ p.1.getD p.2)) (t : ℕ) :
    Measurable (eventTriggeredEst x0 g t) :=
  measurable_snd.comp (measurable_eventTriggeredEstPair x0 hg hGetD t)

/-- State abstraction `φ(x, x̂) = x` onto the plant state space `X` with Dirac lifting kernels
`λ^P_t(· | x) = λ^c_t(· | x) = δ_{(x, x)}` (Section 3.5, line 594). -/
def plantProjectionAbstraction (X : Type u₁) [MeasurableSpace X] [MeasurableSingletonClass X] :
    StateAbstraction (X × X) X where
  phi := Prod.fst
  phiMeasurable := measurable_fst
  liftKernelP := fun _ ↦ Kernel.deterministic (fun x : X ↦ (x, x))
    (measurable_id.prodMk measurable_id)
  isMarkovLiftKernelP := fun _ ↦ inferInstance
  liftKernelP_fiber := fun _ x ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton x))]
    simp
  liftKernelC := fun _ ↦ Kernel.deterministic (fun x : X ↦ (x, x))
    (measurable_id.prodMk measurable_id)
  isMarkovLiftKernelC := fun _ ↦ inferInstance
  liftKernelC_fiber := fun _ x ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (measurable_fst (measurableSet_singleton x))]
    simp

/-- Event-triggered sensor guarantee (`d_X(X_t, x̂_{t|t}) ≤ r` almost surely given `h_t`,
line 590). -/
def EventTriggeredSensor {X : Type u₁} {A : Type u₂}
    [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {mOpt : MeasurableSpace (Option X)} [StandardBorelSpace (Option X)]
    [MeasurableSpace A] (P : POMDPModel (X × X) (Option X) A) (x0 : X) (g : X → A → X)
    (r : ℝ) : Prop :=
  ∀ t < P.horizon, ∀ h : History (Option X) A t,
    ∀ᵐ s ∂beliefState P t h, dist s.1 (eventTriggeredEst x0 g t h) ≤ r

/-- **Section 3.5 (Control with event-triggered communication, eqs. 616–624)**:
With event-triggered threshold `r ≥ 0` (`d_X(X_t, x̂_{t|t}) ≤ r`) and smooth plant dynamics and
cost (`F^P_t, F^c_t`), the abstract estimation error satisfies `η_τ ≤ r`, `ε_τ ≤ F^c_τ(r)`, and
`δ_τ ≤ F^P_τ(r) + r`, yielding the sub-optimality bound of Theorem 2. -/
theorem example_5_event_triggered_control {X : Type u₁} {A : Type u₂}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [StandardBorelSpace X] [Nonempty X]
    {mOpt : MeasurableSpace (Option X)} [StandardBorelSpace (Option X)]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel (X × X) (Option X) A) (x0 : X) {g : X → A → X}
    (hg : Measurable (fun p : X × A ↦ g p.1 p.2))
    (hGetD : Measurable (fun p : Option X × X ↦ p.1.getD p.2))
    {r : ℝ} (hr : 0 ≤ r) (hTrig : EventTriggeredSensor P x0 g r)
    {FP Fc : ℕ → ℝ → ℝ}
    (hSmooth : AbstractSmoothnessAssumption P (plantProjectionAbstraction X) FP Fc)
    (hSel : SatisfiesMeasurableSelection (abstractMDP P (plantProjectionAbstraction X)))
    {t : ℕ} (ht : t < P.horizon) (h : History (Option X) A t) :
    abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) t ≤ r ∧
      Fc t (abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) t) ≤
        Fc t r ∧
      (∀ (_ht1 : t + 1 < P.horizon),
        FP t (abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) t) +
          abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) (t + 1) ≤
          FP t r + r) ∧
      ENNReal.ofReal (pomdpPolicyValue P
            (abstractCEPolicy P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) hSel) t h -
          pomdpOptimalValue P t h) ≤
        2 * aisEBound P.horizon
          (fun τ ↦ Fc τ (abstractEstError P (plantProjectionAbstraction X)
            (eventTriggeredEst x0 g) τ))
          (fun τ ↦ FP τ (abstractEstError P (plantProjectionAbstraction X)
            (eventTriggeredEst x0 g) τ) +
            abstractEstError P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) (τ + 1))
          (mdpOptimalValue (abstractMDP P (plantProjectionAbstraction X)) hSel) t ∧
      ENNReal.ofReal (pomdpPolicyValue P
            (abstractCEPolicy P (plantProjectionAbstraction X) (eventTriggeredEst x0 g) hSel) t h -
          pomdpOptimalValue P t h) ≤
        2 * aisEBound P.horizon (fun τ ↦ Fc τ r) (fun τ ↦ FP τ r + r)
          (mdpOptimalValue (abstractMDP P (plantProjectionAbstraction X)) hSel) t := by
  let φ := plantProjectionAbstraction X
  let E := eventTriggeredEst x0 g
  have hbound_h : ∀ τ < P.horizon, ∀ h' : History (Option X) A τ,
      Integrable (fun s : X × X ↦ dist (φ.phi s) (E τ h')) (beliefState P τ h') ∧
        condExpState P τ (fun s : X × X ↦ dist (φ.phi s) (E τ h')) h' ≤ r := by
    intro τ hτ h'
    have hmeas : Measurable (fun s : X × X ↦ dist s.1 (E τ h')) :=
      Continuous.measurable (continuous_fst.dist continuous_const)
    have hint : Integrable (fun s : X × X ↦ dist s.1 (E τ h')) (beliefState P τ h') := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable r ?_
      filter_upwards [hTrig τ hτ h'] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hs
    refine ⟨hint, ?_⟩
    calc condExpState P τ (fun s : X × X ↦ dist s.1 (E τ h')) h'
        ≤ ∫ _ : X × X, r ∂beliefState P τ h' := by
          refine integral_mono_ae hint (integrable_const r) ?_
          filter_upwards [hTrig τ hτ h'] with s hs
          exact hs
      _ = r := by simp
  have hFin : FiniteAbstractEstimationError P φ E :=
    ⟨fun τ hτ h' ↦ (hbound_h τ hτ h').1, fun τ hτ ↦ ⟨r, by
      rintro _ ⟨h', rfl⟩; exact (hbound_h τ hτ h').2⟩⟩
  have heta : ∀ τ < P.horizon, abstractEstError P φ E τ ≤ r :=
    fun τ hτ ↦ abstractEstError_le P φ hr fun h' ↦ (hbound_h τ hτ h').2
  have hFc_le : ∀ τ < P.horizon, Fc τ (abstractEstError P φ E τ) ≤ Fc τ r := fun τ hτ ↦
    hSmooth.mono_Fc τ hτ (abstractEstError_nonneg P φ hFin hτ) hr (heta τ hτ)
  have hFP_le : ∀ τ, τ + 1 < P.horizon →
      FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1) ≤ FP τ r + r := by
    intro τ hτ
    have hτ0 : τ < P.horizon := by omega
    have h1 := hSmooth.mono_FP τ hτ (abstractEstError_nonneg P φ hFin hτ0) hr (heta τ hτ0)
    have h2 := heta (τ + 1) hτ
    linarith
  have hthm := theorem_2_main_abstract P φ (measurable_eventTriggeredEst x0 hg hGetD)
    hSel hSmooth hFin ht h
  have hmono := aisEBound_mono (mdpOptimalValue (abstractMDP P φ) hSel) ht hFc_le hFP_le
  exact ⟨heta t ht, hFc_le t ht, fun ht1 ↦ hFP_le t ht1, hthm,
    le_trans hthm (mul_le_mul_of_nonneg_left hmono zero_le)⟩

/-! ### 2. Section 3.6 & Appendix A: Control of non-homogeneous multi-particle systems -/

/-- Weighted mean abstraction `φ(x) = ∑_{i=1}^n α_i x_i : (Fin n → ℝ) → ℝ`
(Section 3.6, line 672). -/
def meanFieldPhi {n : ℕ} (α : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, α i * x i

theorem measurable_meanFieldPhi {n : ℕ} (α : Fin n → ℝ) :
    Measurable (meanFieldPhi α) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_pi_apply i)

/-- State abstraction `(ℝ, φ, δ_{m 1_n}, δ_{m 1_n})` onto the weighted mean `m ∈ ℝ`
(Section 3.6, eqs. 671–681). -/
def meanFieldAbstraction {n : ℕ} (α : Fin n → ℝ) (hSum : ∑ i : Fin n, α i = 1) :
    StateAbstraction (Fin n → ℝ) ℝ where
  phi := meanFieldPhi α
  phiMeasurable := measurable_meanFieldPhi α
  liftKernelP := fun _ ↦ Kernel.deterministic (fun m : ℝ ↦ fun _ : Fin n ↦ m)
    (Measurable.of_eval fun _ ↦ measurable_id)
  isMarkovLiftKernelP := fun _ ↦ inferInstance
  liftKernelP_fiber := fun _ m ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ ((measurable_meanFieldPhi α) (measurableSet_singleton m))]
    have hmem : (fun _ : Fin n ↦ m) ∈ meanFieldPhi α ⁻¹' {m} := by
      simp [meanFieldPhi, ← Finset.sum_mul, hSum]
    simp [hmem]
  liftKernelC := fun _ ↦ Kernel.deterministic (fun m : ℝ ↦ fun _ : Fin n ↦ m)
    (Measurable.of_eval fun _ ↦ measurable_id)
  isMarkovLiftKernelC := fun _ ↦ inferInstance
  liftKernelC_fiber := fun _ m ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ ((measurable_meanFieldPhi α) (measurableSet_singleton m))]
    have hmem : (fun _ : Fin n ↦ m) ∈ meanFieldPhi α ⁻¹' {m} := by
      simp [meanFieldPhi, ← Finset.sum_mul, hSum]
    simp [hmem]

/-- Non-homogeneous `n`-particle system dynamics and cost parameters (Assumptions 7 & 8,
eqs. `eq:mean-field-dynamics` and `eq:mean-field-cost`). -/
structure MeanFieldSystem (n : ℕ) (A : Type u₁) (W : Type u₂)
    [MeasurableSpace A] [MeasurableSpace W] where
  /-- Convex particle weights `α_i ≥ 0`, `∑_i α_i = 1`. -/
  weights : Fin n → ℝ
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum : ∑ i : Fin n, weights i = 1
  /-- I.i.d. disturbance distribution `P_W ∈ Δ(W)`. -/
  noiseDist : Measure W
  isProbNoise : IsProbabilityMeasure noiseDist
  /-- Shared mean-field drift `f̄(m, a, w)`. -/
  meanDrift : ℝ → A → W → ℝ
  meanDriftMeasurable : ∀ a : A, Measurable (fun q : ℝ × W ↦ meanDrift q.1 a q.2)
  /-- Lipschitz constant `L^{f̄} ≥ 0` of `f̄` in `m`. -/
  lipMeanDrift : ℝ≥0
  meanDrift_lip : ∀ m m' a w, |meanDrift m a w - meanDrift m' a w| ≤ (lipMeanDrift : ℝ) * |m - m'|
  /-- Heterogeneous particle-specific dynamics `f^i(x, a, w)`. -/
  pertDrift : Fin n → (Fin n → ℝ) → A → W → ℝ
  pertDriftMeasurable : ∀ i a, Measurable (fun q : (Fin n → ℝ) × W ↦ pertDrift i q.1 a q.2)
  /-- Uniform bounds `γ^i ≥ 0` on `|f^i(x, a, w)|`. -/
  pertDriftBound : Fin n → ℝ
  pertDriftBound_nonneg : ∀ i, 0 ≤ pertDriftBound i
  pertDrift_abs_le : ∀ i x a w, |pertDrift i x a w| ≤ pertDriftBound i
  /-- Shared mean-field cost `ℓ̄(m, a)`. -/
  meanCost : ℝ → A → ℝ
  /-- Lipschitz constant `L^{ℓ̄} ≥ 0` of `ℓ̄` in `m`. -/
  lipMeanCost : ℝ≥0
  meanCost_lip : ∀ m m' a, |meanCost m a - meanCost m' a| ≤ (lipMeanCost : ℝ) * |m - m'|
  /-- Heterogeneous state-dependent cost `ℓ(x, a)`. -/
  pertCost : (Fin n → ℝ) → A → ℝ
  /-- Uniform bound `β ≥ 0` on `|ℓ(x, a)|`. -/
  pertCostBound : ℝ
  pertCostBound_nonneg : 0 ≤ pertCostBound
  pertCost_abs_le : ∀ x a, |pertCost x a| ≤ pertCostBound

/-- One-step particle transition map `X_{t+1}^i = f̄(M_t, a, w) + f^i(X_t, a, w)` (eq. 637). -/
def MeanFieldSystem.stepMap {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [MeasurableSpace W] (sys : MeanFieldSystem n A W)
    (x : Fin n → ℝ) (a : A) (w : W) (i : Fin n) : ℝ :=
  sys.meanDrift (meanFieldPhi sys.weights x) a w + sys.pertDrift i x a w

/-- Total per-step particle cost `c(x, a) = ℓ̄(M, a) + ℓ(x, a)` (eq. 654). -/
def MeanFieldSystem.totalCost {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [MeasurableSpace W] (sys : MeanFieldSystem n A W)
    (x : Fin n → ℝ) (a : A) : ℝ :=
  sys.meanCost (meanFieldPhi sys.weights x) a + sys.pertCost x a

/-- **Lemma 1 (`lem:mean_field`, Appendix A)**:
Under Assumptions 7 and 8 (`MeanFieldSystem`), any POMDP `P` whose state kernel and cost match
`sys.stepMap` and `sys.totalCost` satisfies `AbstractSmoothnessAssumption` with respect to
`meanFieldAbstraction` with
`F^c_t(r) = L^{ℓ̄} r + 2 β` and `F^P_t(r) = L^{f̄} r + 2 ∑_{i=1}^n α_i γ^i`. -/
theorem lemma_4_mean_field {n : ℕ} {Y : Type u₁} {A : Type u₂} {W : Type u₃}
    [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace W]
    (P : POMDPModel (Fin n → ℝ) Y A) (sys : MeanFieldSystem n A W)
    (hStateKer : ∀ t, t + 1 < P.horizon → ∀ (x : Fin n → ℝ) (a : A),
      stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w))
    (hCostEq : ∀ t < P.horizon, ∀ (x : Fin n → ℝ) (a : A),
      P.cost t x a = sys.totalCost x a) :
    AbstractSmoothnessAssumption P (meanFieldAbstraction sys.weights sys.weights_sum)
      (fun _ r ↦ (sys.lipMeanDrift : ℝ) * r +
        2 * (∑ i : Fin n, sys.weights i * sys.pertDriftBound i))
      (fun _ r ↦ (sys.lipMeanCost : ℝ) * r + 2 * sys.pertCostBound) := by
  let φ := meanFieldAbstraction sys.weights sys.weights_sum
  let γBar : ℝ := ∑ i : Fin n, sys.weights i * sys.pertDriftBound i
  let Fc : ℕ → ℝ → ℝ := fun _ r ↦ (sys.lipMeanCost : ℝ) * r + 2 * sys.pertCostBound
  let FP : ℕ → ℝ → ℝ := fun _ r ↦ (sys.lipMeanDrift : ℝ) * r + 2 * γBar
  have _ : IsProbabilityMeasure sys.noiseDist := sys.isProbNoise
  have hγ_nonneg : 0 ≤ γBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (sys.pertDriftBound_nonneg i)
  refine
    { concave_FP := fun _ _ ↦
        ((LinearMap.mulLeft ℝ (sys.lipMeanDrift : ℝ)).concaveOn (convex_Ici 0)).add
          (concaveOn_const (2 * γBar) (convex_Ici 0))
      mono_FP := fun _ _ _ _ _ _ hxy ↦ by
        dsimp only [FP]
        nlinarith [(sys.lipMeanDrift).coe_nonneg]
      nonneg_FP := fun _ _ r hr ↦ by
        nlinarith [(sys.lipMeanDrift).coe_nonneg]
      concave_Fc := fun _ _ ↦
        ((LinearMap.mulLeft ℝ (sys.lipMeanCost : ℝ)).concaveOn (convex_Ici 0)).add
          (concaveOn_const (2 * sys.pertCostBound) (convex_Ici 0))
      mono_Fc := fun _ _ _ _ _ _ hxy ↦ by
        dsimp only [Fc]
        nlinarith [(sys.lipMeanCost).coe_nonneg]
      nonneg_Fc := fun _ _ r hr ↦ by
        nlinarith [(sys.lipMeanCost).coe_nonneg, sys.pertCostBound_nonneg]
      lip_P := fun t ht x x' a ↦ ?_
      lip_c := fun t ht x x' a ↦ ?_ }
  · -- Proof of eq. (335) via identical-noise coupling `W = W'` (Appendix A, eqs. 990–1008)
    let M : W → ℝ := fun w ↦ meanFieldPhi sys.weights (sys.stepMap x a w)
    let M' : W → ℝ := fun w ↦ meanFieldPhi sys.weights (sys.stepMap x' a w)
    have hstep_meas : Measurable (fun w : W ↦ sys.stepMap x a w) :=
      Measurable.of_eval fun i ↦
        ((sys.meanDriftMeasurable a).comp (measurable_const.prodMk measurable_id)).add
          ((sys.pertDriftMeasurable i a).comp (measurable_const.prodMk measurable_id))
    have hstep'_meas : Measurable (fun w : W ↦ sys.stepMap x' a w) :=
      Measurable.of_eval fun i ↦
        ((sys.meanDriftMeasurable a).comp (measurable_const.prodMk measurable_id)).add
          ((sys.pertDriftMeasurable i a).comp (measurable_const.prodMk measurable_id))
    have hM_meas : Measurable M := (measurable_meanFieldPhi sys.weights).comp hstep_meas
    have hM'_meas : Measurable M' := (measurable_meanFieldPhi sys.weights).comp hstep'_meas
    have habs_step : ∀ w : W,
        |M w - M' w| ≤ (sys.lipMeanDrift : ℝ) * |meanFieldPhi sys.weights x -
          meanFieldPhi sys.weights x'| + 2 * γBar := by
      intro w
      have hMw : M w = sys.meanDrift (meanFieldPhi sys.weights x) a w +
          ∑ i : Fin n, sys.weights i * sys.pertDrift i x a w := by
        simp [M, meanFieldPhi, MeanFieldSystem.stepMap, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, sys.weights_sum]
      have hM'w : M' w = sys.meanDrift (meanFieldPhi sys.weights x') a w +
          ∑ i : Fin n, sys.weights i * sys.pertDrift i x' a w := by
        simp [M', meanFieldPhi, MeanFieldSystem.stepMap, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, sys.weights_sum]
      have hpert_sum : |∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w -
          sys.pertDrift i x' a w)| ≤ 2 * γBar := by
        calc |∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w)|
            ≤ ∑ i : Fin n, |sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, sys.weights i * (2 * sys.pertDriftBound i) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (sys.weights_nonneg i)]
              refine mul_le_mul_of_nonneg_left ?_ (sys.weights_nonneg i)
              have h1 := sys.pertDrift_abs_le i x a w
              have h2 := sys.pertDrift_abs_le i x' a w
              have htri := abs_sub_le (sys.pertDrift i x a w) 0 (sys.pertDrift i x' a w)
              simp only [sub_zero, zero_sub, abs_neg] at htri
              linarith
          _ = 2 * γBar := by
              dsimp only [γBar]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hdiff : M w - M' w =
          (sys.meanDrift (meanFieldPhi sys.weights x) a w -
            sys.meanDrift (meanFieldPhi sys.weights x') a w) +
          ∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w) := by
        rw [hMw, hM'w]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      calc |M w - M' w|
          ≤ |sys.meanDrift (meanFieldPhi sys.weights x) a w -
              sys.meanDrift (meanFieldPhi sys.weights x') a w| +
            |∑ i : Fin n, sys.weights i * (sys.pertDrift i x a w - sys.pertDrift i x' a w)| := by
              rw [hdiff]; exact abs_add_le _ _
        _ ≤ (sys.lipMeanDrift : ℝ) * |meanFieldPhi sys.weights x -
              meanFieldPhi sys.weights x'| + 2 * γBar :=
              add_le_add (sys.meanDrift_lip _ _ a w) hpert_sum
    have hlaw1 : abstractedStateKernel P φ t (x, a) = sys.noiseDist.map M := by
      rw [abstractedStateKernel_apply, hStateKer t ht x a,
        Measure.map_map φ.phiMeasurable hstep_meas]
      rfl
    have hlaw2 : abstractedStateKernel P φ t (x', a) = sys.noiseDist.map M' := by
      rw [abstractedStateKernel_apply, hStateKer t ht x' a,
        Measure.map_map φ.phiMeasurable hstep'_meas]
      rfl
    let π : Measure (ℝ × ℝ) := sys.noiseDist.map (fun w ↦ (M w, M' w))
    have hπ : TauCeti.IsCoupling π (sys.noiseDist.map M) (sys.noiseDist.map M') :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hM_meas.prodMk hM'_meas)]; rfl,
       by rw [Measure.snd, Measure.map_map measurable_snd (hM_meas.prodMk hM'_meas)]; rfl⟩
    rw [hlaw1, hlaw2]
    have hB_nonneg : 0 ≤ (sys.lipMeanDrift : ℝ) *
        |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| + 2 * γBar :=
      add_nonneg (mul_nonneg (sys.lipMeanDrift).coe_nonneg (abs_nonneg _))
        (mul_nonneg (by norm_num) hγ_nonneg)
    calc TauCeti.wassersteinEDist 1 (sys.noiseDist.map M) (sys.noiseDist.map M')
        ≤ eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 1 π := TauCeti.wassersteinEDist_le hπ 1
      _ = ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π := by
          rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
          simp only [eNorm_eq_self]
      _ = ∫⁻ w : W, edist (M w) (M' w) ∂sys.noiseDist :=
          lintegral_map measurable_edist (hM_meas.prodMk hM'_meas)
      _ ≤ ∫⁻ _ : W, ENNReal.ofReal ((sys.lipMeanDrift : ℝ) *
            |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| + 2 * γBar)
            ∂sys.noiseDist := by
          refine lintegral_mono fun w ↦ ?_
          rw [edist_dist, Real.dist_eq]
          exact ENNReal.ofReal_le_ofReal (habs_step w)
      _ = ENNReal.ofReal ((sys.lipMeanDrift : ℝ) *
            |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| + 2 * γBar) := by
          simp
      _ = ENNReal.ofReal (FP t (dist (φ.phi x) (φ.phi x'))) := by
          simp [FP, φ, meanFieldAbstraction, Real.dist_eq]
  · -- Proof of eq. (339) via triangle inequality (Appendix A, eqs. 983–987)
    rw [hCostEq t ht x a, hCostEq t ht x' a]
    dsimp only [MeanFieldSystem.totalCost, Fc, φ, meanFieldAbstraction]
    rw [Real.dist_eq]
    have hdiff : (sys.meanCost (meanFieldPhi sys.weights x) a + sys.pertCost x a) -
        (sys.meanCost (meanFieldPhi sys.weights x') a + sys.pertCost x' a) =
        (sys.meanCost (meanFieldPhi sys.weights x) a -
          sys.meanCost (meanFieldPhi sys.weights x') a) +
        (sys.pertCost x a - sys.pertCost x' a) := by ring
    have hpert_c : |sys.pertCost x a - sys.pertCost x' a| ≤ 2 * sys.pertCostBound := by
      have h1 := sys.pertCost_abs_le x a
      have h2 := sys.pertCost_abs_le x' a
      have htri := abs_sub_le (sys.pertCost x a) 0 (sys.pertCost x' a)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    calc |(sys.meanCost (meanFieldPhi sys.weights x) a + sys.pertCost x a) -
            (sys.meanCost (meanFieldPhi sys.weights x') a + sys.pertCost x' a)|
        ≤ |sys.meanCost (meanFieldPhi sys.weights x) a -
            sys.meanCost (meanFieldPhi sys.weights x') a| +
          |sys.pertCost x a - sys.pertCost x' a| := by
            rw [hdiff]; exact abs_add_le _ _
      _ ≤ (sys.lipMeanCost : ℝ) * |meanFieldPhi sys.weights x - meanFieldPhi sys.weights x'| +
            2 * sys.pertCostBound :=
            add_le_add (sys.meanCost_lip _ _ a) hpert_c

/-- Weighted-mean abstract state estimator `ℰ_t(h_t) = ∑_{i=1}^n α_i y_t^i` (Section 3.6). -/
@[expose] def meanFieldEst {n : ℕ} {A : Type u₁} (α : Fin n → ℝ)
    (_τ : ℕ) (h : History (Fin n → ℝ) A _τ) : ℝ :=
  meanFieldPhi α (lastObs h)

/-- **Section 3.6 (eq. `eq:lemma1_bound`)**:
Under coordinatewise bounded observation noise `|X^i_t - Y^i_t| ≤ r^i` a.s. and weighted-mean
estimator `ℰ_t(h_t) = ∑_i α_i y^i_t`, we have `η_t ≤ r̄ := ∑_i α_i r^i`,
`ε_t ≤ L^{ℓ̄} r̄ + 2 β`, `δ_t ≤ (L^{f̄} + 1) r̄ + 2 γ̄`, and
`W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t)` is bounded in `ℝ≥0∞` by
`2 [(T - t) (L^{ℓ̄} r̄ + 2 β) + ((L^{f̄} + 1) r̄ + 2 γ̄) ∑_{τ=t}^{T-2} Lip(V^{M̃}_{τ+1})]`. -/
theorem example_6_mean_field_bound {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [Nonempty A] [MeasurableSpace W]
    (P : POMDPModel (Fin n → ℝ) (Fin n → ℝ) A) (sys : MeanFieldSystem n A W)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hNoise : ∀ t < P.horizon, ∀ h : History (Fin n → ℝ) A t,
      ∀ᵐ x ∂beliefState P t h, ∀ i : Fin n, |x i - lastObs h i| ≤ r i)
    (hStateKer : ∀ t, t + 1 < P.horizon → ∀ (x : Fin n → ℝ) (a : A),
      stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w))
    (hCostEq : ∀ t < P.horizon, ∀ (x : Fin n → ℝ) (a : A),
      P.cost t x a = sys.totalCost x a)
    (hSel : SatisfiesMeasurableSelection
      (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum)))
    {t : ℕ} (ht : t < P.horizon) (h : History (Fin n → ℝ) A t) :
    ENNReal.ofReal (pomdpPolicyValue P
          (abstractCEPolicy P (meanFieldAbstraction sys.weights sys.weights_sum)
            (meanFieldEst sys.weights) hSel) t h -
        pomdpOptimalValue P t h) ≤
      2 * (ENNReal.ofReal (((P.horizon - t : ℕ) : ℝ) *
            ((sys.lipMeanCost : ℝ) * (∑ i : Fin n, sys.weights i * r i) +
              2 * sys.pertCostBound)) +
        ENNReal.ofReal (((sys.lipMeanDrift : ℝ) + 1) * (∑ i : Fin n, sys.weights i * r i) +
            2 * (∑ i : Fin n, sys.weights i * sys.pertDriftBound i)) *
          ∑ τ ∈ Finset.Ico t (P.horizon - 1),
            MeasureTheory.lipENorm
              (mdpOptimalValue (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum))
                hSel (τ + 1))) := by
  let φ := meanFieldAbstraction sys.weights sys.weights_sum
  let E : (τ : ℕ) → History (Fin n → ℝ) A τ → ℝ := meanFieldEst sys.weights
  let rBar : ℝ := ∑ i : Fin n, sys.weights i * r i
  let γBar : ℝ := ∑ i : Fin n, sys.weights i * sys.pertDriftBound i
  have hrBar_nonneg : 0 ≤ rBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hr i)
  have hγBar_nonneg : 0 ≤ γBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (sys.pertDriftBound_nonneg i)
  have hpt : ∀ τ < P.horizon, ∀ h' : History (Fin n → ℝ) A τ,
      ∀ᵐ x ∂beliefState P τ h', dist (φ.phi x) (E τ h') ≤ rBar := by
    intro τ hτ h'
    filter_upwards [hNoise τ hτ h'] with x hx
    change |meanFieldPhi sys.weights x - meanFieldPhi sys.weights (lastObs h')| ≤ rBar
    have hdiff : meanFieldPhi sys.weights x - meanFieldPhi sys.weights (lastObs h') =
        ∑ i : Fin n, sys.weights i * (x i - lastObs h' i) := by
      simp [meanFieldPhi, ← Finset.sum_sub_distrib, mul_sub]
    calc |meanFieldPhi sys.weights x - meanFieldPhi sys.weights (lastObs h')|
        ≤ ∑ i : Fin n, |sys.weights i * (x i - lastObs h' i)| := by
            rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, sys.weights i * r i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (sys.weights_nonneg i)]
            exact mul_le_mul_of_nonneg_left (hx i) (sys.weights_nonneg i)
  have hbound_h : ∀ τ < P.horizon, ∀ h' : History (Fin n → ℝ) A τ,
      Integrable (fun x ↦ dist (φ.phi x) (E τ h')) (beliefState P τ h') ∧
        condExpState P τ (fun x ↦ dist (φ.phi x) (E τ h')) h' ≤ rBar := by
    intro τ hτ h'
    have hmeas : Measurable (fun x : Fin n → ℝ ↦ dist (φ.phi x) (E τ h')) :=
      φ.phiMeasurable.dist measurable_const
    have hint : Integrable (fun x ↦ dist (φ.phi x) (E τ h')) (beliefState P τ h') := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable rBar ?_
      filter_upwards [hpt τ hτ h'] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hx
    refine ⟨hint, ?_⟩
    calc condExpState P τ (fun x ↦ dist (φ.phi x) (E τ h')) h'
        ≤ ∫ _ : Fin n → ℝ, rBar ∂beliefState P τ h' := by
          refine integral_mono_ae hint (integrable_const rBar) ?_
          filter_upwards [hpt τ hτ h'] with x hx
          exact hx
      _ = rBar := by simp
  have hFin : FiniteAbstractEstimationError P φ E :=
    ⟨fun τ hτ h' ↦ (hbound_h τ hτ h').1, fun τ hτ ↦ ⟨rBar, by
      rintro _ ⟨h', rfl⟩; exact (hbound_h τ hτ h').2⟩⟩
  have heta : ∀ τ < P.horizon, abstractEstError P φ E τ ≤ rBar :=
    fun τ _ ↦ abstractEstError_le P φ hrBar_nonneg fun h' ↦ (hbound_h τ (by assumption) h').2
  have hSmooth := lemma_4_mean_field P sys hStateKer hCostEq
  have hEMeas : ∀ τ : ℕ, Measurable (E τ) := fun τ ↦
    (measurable_meanFieldPhi sys.weights).comp (measurable_lastObs τ)
  have hthm := theorem_2_main_abstract P φ hEMeas hSel hSmooth hFin ht h
  let C1 : ℝ := (sys.lipMeanCost : ℝ) * rBar + 2 * sys.pertCostBound
  let C2 : ℝ := ((sys.lipMeanDrift : ℝ) + 1) * rBar + 2 * γBar
  have hC1_nonneg : 0 ≤ C1 := add_nonneg
    (mul_nonneg (sys.lipMeanCost).coe_nonneg hrBar_nonneg)
    (mul_nonneg (by norm_num) sys.pertCostBound_nonneg)
  have hC2_nonneg : 0 ≤ C2 := add_nonneg
    (mul_nonneg (by linarith [(sys.lipMeanDrift).coe_nonneg]) hrBar_nonneg)
    (mul_nonneg (by norm_num) hγBar_nonneg)
  have hε_le : ∀ τ < P.horizon,
      (sys.lipMeanCost : ℝ) * abstractEstError P φ E τ + 2 * sys.pertCostBound ≤ C1 := by
    intro τ hτ
    dsimp only [C1]
    gcongr
    exact heta τ hτ
  have hδ_le : ∀ τ, τ + 1 < P.horizon →
      ((sys.lipMeanDrift : ℝ) * abstractEstError P φ E τ + 2 * γBar) +
        abstractEstError P φ E (τ + 1) ≤ C2 := by
    intro τ hτ1
    dsimp only [C2]
    have h_a := mul_le_mul_of_nonneg_left (heta τ (by omega)) (sys.lipMeanDrift).coe_nonneg
    have h_b := heta (τ + 1) hτ1
    linarith
  have hmono := aisEBound_mono (mdpOptimalValue (abstractMDP P φ) hSel) ht hε_le hδ_le
  have heq_const :
      aisEBound P.horizon (fun _ ↦ C1) (fun _ ↦ C2)
          (mdpOptimalValue (abstractMDP P φ) hSel) t =
        ENNReal.ofReal (((P.horizon - t : ℕ) : ℝ) * C1) +
          ENNReal.ofReal C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
            MeasureTheory.lipENorm (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)) := by
    rw [aisEBound_of_lt _ _ _ ht]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcount : ((P.horizon - t : ℕ) : ℝ) = 1 + ((P.horizon - 1 - t : ℕ) : ℝ) := by
      have hnat : P.horizon - t = 1 + (P.horizon - 1 - t) := by omega
      exact_mod_cast hnat
    have hmul : ENNReal.ofReal (((P.horizon - t : ℕ) : ℝ) * C1) =
        ENNReal.ofReal C1 + ((P.horizon - 1 - t : ℕ) : ℝ≥0∞) * ENNReal.ofReal C1 := by
      rw [hcount, add_mul, one_mul,
        ENNReal.ofReal_add hC1_nonneg (mul_nonneg (Nat.cast_nonneg _) hC1_nonneg),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hmul]
    abel
  refine le_trans hthm (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [← heq_const]
  exact hmono

/-- Real-valued specialization of `example_6_mean_field_bound` when `Lip(V^{M̃}_{τ+1}) < ∞`
(or `δ̄ = 0`) for `t ≤ τ < T - 1`, preserving the exact stagewise sum
`∑_{τ=t}^{T-2} Lip(V^{M̃}_{τ+1})`. -/
theorem example_6_mean_field_bound_real {n : ℕ} {A : Type u₁} {W : Type u₂}
    [MeasurableSpace A] [Nonempty A] [MeasurableSpace W]
    (P : POMDPModel (Fin n → ℝ) (Fin n → ℝ) A) (sys : MeanFieldSystem n A W)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hNoise : ∀ t < P.horizon, ∀ h : History (Fin n → ℝ) A t,
      ∀ᵐ x ∂beliefState P t h, ∀ i : Fin n, |x i - lastObs h i| ≤ r i)
    (hStateKer : ∀ t, t + 1 < P.horizon → ∀ (x : Fin n → ℝ) (a : A),
      stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w))
    (hCostEq : ∀ t < P.horizon, ∀ (x : Fin n → ℝ) (a : A),
      P.cost t x a = sys.totalCost x a)
    (hSel : SatisfiesMeasurableSelection
      (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum)))
    {t : ℕ} (ht : t < P.horizon)
    (hLip : ∀ τ, t ≤ τ → τ + 1 < P.horizon →
      ((sys.lipMeanDrift : ℝ) + 1) * (∑ i : Fin n, sys.weights i * r i) +
          2 * (∑ i : Fin n, sys.weights i * sys.pertDriftBound i) = 0 ∨
        MeasureTheory.lipENorm
            (mdpOptimalValue (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum))
              hSel (τ + 1)) ≠ ⊤)
    (h : History (Fin n → ℝ) A t) :
    pomdpPolicyValue P
          (abstractCEPolicy P (meanFieldAbstraction sys.weights sys.weights_sum)
            (meanFieldEst sys.weights) hSel) t h -
        pomdpOptimalValue P t h ≤
      2 * (((P.horizon - t : ℕ) : ℝ) *
            ((sys.lipMeanCost : ℝ) * (∑ i : Fin n, sys.weights i * r i) +
              2 * sys.pertCostBound) +
        (((sys.lipMeanDrift : ℝ) + 1) * (∑ i : Fin n, sys.weights i * r i) +
            2 * (∑ i : Fin n, sys.weights i * sys.pertDriftBound i)) *
          ∑ τ ∈ Finset.Ico t (P.horizon - 1),
            lipConst
              (mdpOptimalValue (abstractMDP P (meanFieldAbstraction sys.weights sys.weights_sum))
                hSel (τ + 1))) := by
  let φ := meanFieldAbstraction sys.weights sys.weights_sum
  let E : (τ : ℕ) → History (Fin n → ℝ) A τ → ℝ := meanFieldEst sys.weights
  let rBar : ℝ := ∑ i : Fin n, sys.weights i * r i
  let γBar : ℝ := ∑ i : Fin n, sys.weights i * sys.pertDriftBound i
  have he := example_6_mean_field_bound P sys r hr hNoise hStateKer hCostEq hSel ht h
  have hrBar_nonneg : 0 ≤ rBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (hr i)
  have hγBar_nonneg : 0 ≤ γBar :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sys.weights_nonneg i) (sys.pertDriftBound_nonneg i)
  let C1 : ℝ := (sys.lipMeanCost : ℝ) * rBar + 2 * sys.pertCostBound
  let C2 : ℝ := ((sys.lipMeanDrift : ℝ) + 1) * rBar + 2 * γBar
  have hC1_nonneg : 0 ≤ C1 := add_nonneg
    (mul_nonneg (sys.lipMeanCost).coe_nonneg hrBar_nonneg)
    (mul_nonneg (by norm_num) sys.pertCostBound_nonneg)
  have hC2_nonneg : 0 ≤ C2 := add_nonneg
    (mul_nonneg (by linarith [(sys.lipMeanDrift).coe_nonneg]) hrBar_nonneg)
    (mul_nonneg (by norm_num) hγBar_nonneg)
  let RHS : ℝ := 2 * (((P.horizon - t : ℕ) : ℝ) * C1 +
    C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
      lipConst (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)))
  have hRHS_nonneg : 0 ≤ RHS := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC1_nonneg)
      (mul_nonneg hC2_nonneg (Finset.sum_nonneg fun _ _ ↦ lipConst_nonneg _)))
  have hsum_eq :
      ENNReal.ofReal C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
          MeasureTheory.lipENorm (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)) =
        ENNReal.ofReal (C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
          lipConst (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1))) := by
    rw [Finset.mul_sum, ENNReal.ofReal_mul hC2_nonneg,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ lipConst_nonneg _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Finset.mem_Ico] at hτ
    rcases hLip τ hτ.1 (by omega) with h0 | hnt
    · have hC2_0 : C2 = 0 := h0
      simp [hC2_0]
    · rw [lipConst_apply, ENNReal.ofReal_toReal hnt]
  have hrhs_eq :
      2 * (ENNReal.ofReal (((P.horizon - t : ℕ) : ℝ) * C1) +
          ENNReal.ofReal C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
            MeasureTheory.lipENorm (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1))) =
        ENNReal.ofReal RHS := by
    dsimp only [RHS, C1, C2]
    rw [hsum_eq, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hC1_nonneg)
      (mul_nonneg hC2_nonneg (Finset.sum_nonneg fun _ _ ↦ lipConst_nonneg _)),
      ← (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num :
        ENNReal.ofReal (2 * (((P.horizon - t : ℕ) : ℝ) * C1 +
          C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
            lipConst (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)))) =
        2 * ENNReal.ofReal (((P.horizon - t : ℕ) : ℝ) * C1 +
          C2 * ∑ τ ∈ Finset.Ico t (P.horizon - 1),
            lipConst (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1))))]
  dsimp only [C1, C2, RHS] at hrhs_eq
  rw [hrhs_eq] at he
  exact (ENNReal.ofReal_le_ofReal_iff hRHS_nonneg).1 he

private def trivialMeanFieldSys : MeanFieldSystem 1 Unit Unit where
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  weights_sum := by simp
  noiseDist := Measure.dirac ()
  isProbNoise := inferInstance
  meanDrift := fun _ _ _ ↦ 0
  meanDriftMeasurable := fun _ ↦ measurable_const
  lipMeanDrift := 0
  meanDrift_lip := fun _ _ _ _ ↦ by simp
  pertDrift := fun _ _ _ _ ↦ 0
  pertDriftMeasurable := fun _ _ ↦ measurable_const
  pertDriftBound := fun _ ↦ 0
  pertDriftBound_nonneg := fun _ ↦ le_rfl
  pertDrift_abs_le := fun _ _ _ _ ↦ by simp
  meanCost := fun _ _ ↦ 0
  lipMeanCost := 0
  meanCost_lip := fun _ _ _ ↦ by simp
  pertCost := fun _ _ ↦ 0
  pertCostBound := 0
  pertCostBound_nonneg := le_rfl
  pertCost_abs_le := fun _ _ ↦ by simp

private def trivialMeanFieldPOMDP : POMDPModel (Fin 1 → ℝ) (Fin 1 → ℝ) Unit where
  horizon := 2
  initDist := Measure.dirac ((fun _ ↦ (0 : ℝ)), (fun _ ↦ (0 : ℝ)))
  isProbInit := inferInstance
  kernel := fun _ ↦
    Kernel.deterministic (fun _ : (Fin 1 → ℝ) × Unit ↦ ((fun _ ↦ (0 : ℝ)), (fun _ ↦ (1 : ℝ))))
      measurable_const
  isMarkovKernel := fun _ ↦ inferInstance
  cost := fun _ _ _ ↦ 0
  costMeasurable := fun _ ↦ measurable_const
  costBound := 0
  costBound_nonneg := le_rfl
  cost_abs_le := fun _ _ _ _ ↦ by simp

private lemma trivialMeanField_stateKer :
    ∀ t, t + 1 < trivialMeanFieldPOMDP.horizon → ∀ (x : Fin 1 → ℝ) (a : Unit),
      stateKernel trivialMeanFieldPOMDP t (x, a) =
        trivialMeanFieldSys.noiseDist.map (fun w ↦ trivialMeanFieldSys.stepMap x a w) := by
  intro t _ x a
  rw [stateKernel_apply]
  dsimp [trivialMeanFieldPOMDP, trivialMeanFieldSys]
  rw [Kernel.deterministic_apply, Measure.fst, Measure.map_dirac, Measure.map_dirac]
  congr 1
  funext i
  dsimp [MeanFieldSystem.stepMap, trivialMeanFieldSys]
  simp

private lemma trivialMeanField_costEq :
    ∀ t < trivialMeanFieldPOMDP.horizon, ∀ (x : Fin 1 → ℝ) (a : Unit),
      trivialMeanFieldPOMDP.cost t x a = trivialMeanFieldSys.totalCost x a := by
  intro t _ x a
  simp [trivialMeanFieldPOMDP, trivialMeanFieldSys, MeanFieldSystem.totalCost]

private instance instMeasurableSingletonClassHistory {Y A : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace A] [MeasurableSingletonClass A] :
    ∀ t : ℕ, MeasurableSingletonClass (History Y A t)
  | 0 => ⟨fun h ↦ by
      have hpre : ({h} : Set (History Y A 0)) =
          historyZeroMeasurableEquiv Y A ⁻¹' {historyZeroMeasurableEquiv Y A h} := by
        ext h'; simp [(historyZeroMeasurableEquiv Y A).injective.eq_iff]
      rw [hpre]
      exact (measurableSet_singleton (historyZeroMeasurableEquiv Y A h)).preimage
        (historyZeroMeasurableEquiv Y A).measurable⟩
  | t + 1 =>
    have : MeasurableSingletonClass (History Y A t) := instMeasurableSingletonClassHistory t
    ⟨fun h ↦ by
      have hpre : ({h} : Set (History Y A (t + 1))) =
          historySuccMeasurableEquiv Y A t ⁻¹' {historySuccMeasurableEquiv Y A t h} := by
        ext h'; simp [(historySuccMeasurableEquiv Y A t).injective.eq_iff]
      rw [hpre]
      exact (measurableSet_singleton (historySuccMeasurableEquiv Y A t h)).preimage
        (historySuccMeasurableEquiv Y A t).measurable⟩

private lemma ae_dirac_of_holds {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {Q : α → Prop} (hQ : Q a) : ∀ᵐ x ∂Measure.dirac a, Q x :=
  ae_iff.2 (measure_mono_null
    (show {x | ¬ Q x} ⊆ {a}ᶜ from fun _ hx heq ↦ hx (Set.mem_singleton_iff.1 heq ▸ hQ))
    (by rw [Measure.dirac_apply' _ (measurableSet_singleton a).compl]; simp))

/-- **Section 3.6 Counterexample (`README.md#formalization-notes`)**:
In Section 3.6 (eq. 722), the paper writes `δ_t ≤ L^{f̄} r̄ + 2 γ̄`, omitting the `+ η_{t+1} ≤ r̄`
term from Theorem 2's `δ_t = F^P_t(η_t) + η_{t+1}`. On a 1-particle (`n = 1`), 2-stage (`T = 2`)
mean-field system with observation space `Y = Fin 1 → ℝ`, observation noise bound
`r = fun _ ↦ 1` (`r̄ = 1`) holding almost surely under `P.initDist`, `P.kernel`, and every
policy-induced `trajMeasure`, and Section 3.6's weighted-mean estimator
`ℰ_t(h_t) = ∑_i α_i y_t^i` (`meanFieldPhi sys.weights (lastObs h_t)`), all standing assumptions
of Section 3.6 hold on the probability-1 realized histories `h_0` (`η_0(h_0) = 0 ≤ r̄`) and `h_1`
(`η_1(h_1) = 1 ≤ r̄`), while `L^{f̄} r̄ + 2 γ̄ = 0 < 1 = (L^{f̄} η_0(h_0) + 2 γ̄) + η_1(h_1)`. -/
theorem example_6_delta_typo_counterexample :
    ∃ (P : POMDPModel (Fin 1 → ℝ) (Fin 1 → ℝ) Unit) (sys : MeanFieldSystem 1 Unit Unit)
      (r : Fin 1 → ℝ) (h0 : History (Fin 1 → ℝ) Unit 0) (h1 : History (Fin 1 → ℝ) Unit 1),
      P.horizon = 2 ∧
      (∀ i, 0 ≤ r i) ∧
      (∀ t, t + 1 < P.horizon → ∀ (x : Fin 1 → ℝ) (a : Unit),
        stateKernel P t (x, a) = sys.noiseDist.map (fun w ↦ sys.stepMap x a w)) ∧
      (∀ t < P.horizon, ∀ (x : Fin 1 → ℝ) (a : Unit),
        P.cost t x a = sys.totalCost x a) ∧
      (∀ᵐ p ∂P.initDist, ∀ i : Fin 1, |p.1 i - p.2 i| ≤ r i) ∧
      (∀ t, t + 1 < P.horizon → ∀ (x : Fin 1 → ℝ) (a : Unit),
        ∀ᵐ p ∂P.kernel t (x, a), ∀ i : Fin 1, |p.1 i - p.2 i| ≤ r i) ∧
      (∀ (μ : HistoryPolicy (Fin 1 → ℝ) Unit) (hμ : MeasurableHistoryPolicy μ)
        (t : ℕ), t < P.horizon →
          ∀ᵐ (p : (Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit t) ∂trajMeasure P μ hμ t,
            ∀ i : Fin 1, |p.1 i - lastObs p.2 i| ≤ r i) ∧
      (∀ (μ : HistoryPolicy (Fin 1 → ℝ) Unit) (hμ : MeasurableHistoryPolicy μ),
        ((trajMeasure P μ hμ 0).map Prod.swap).fst {h0} = 1 ∧
        ((trajMeasure P μ hμ 1).map Prod.swap).fst {h1} = 1) ∧
      condExpState P 0
          (fun x ↦ dist (meanFieldPhi sys.weights x) (meanFieldPhi sys.weights (lastObs h0)))
          h0 ≤ ∑ i : Fin 1, sys.weights i * r i ∧
      condExpState P 1
          (fun x ↦ dist (meanFieldPhi sys.weights x) (meanFieldPhi sys.weights (lastObs h1)))
          h1 ≤ ∑ i : Fin 1, sys.weights i * r i ∧
      (sys.lipMeanDrift : ℝ) * (∑ i : Fin 1, sys.weights i * r i) +
          2 * (∑ i : Fin 1, sys.weights i * sys.pertDriftBound i) <
        ((sys.lipMeanDrift : ℝ) *
            condExpState P 0
              (fun x ↦ dist (meanFieldPhi sys.weights x) (meanFieldPhi sys.weights (lastObs h0)))
              h0 +
          2 * (∑ i : Fin 1, sys.weights i * sys.pertDriftBound i)) +
          condExpState P 1
            (fun x ↦ dist (meanFieldPhi sys.weights x) (meanFieldPhi sys.weights (lastObs h1)))
            h1 := by
  let xZero : Fin 1 → ℝ := fun _ ↦ 0
  let xOne : Fin 1 → ℝ := fun _ ↦ 1
  let sys := trivialMeanFieldSys
  let P := trivialMeanFieldPOMDP
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let h0 : History (Fin 1 → ℝ) Unit 0 := History.init xZero
  let h1 : History (Fin 1 → ℝ) Unit 1 := History.step h0 () xOne
  have htraj0 : ∀ (μ : HistoryPolicy (Fin 1 → ℝ) Unit) (hμ : MeasurableHistoryPolicy μ),
      trajMeasure P μ hμ 0 = Measure.dirac (xZero, h0) := by
    intro μ hμ
    rw [trajMeasure_zero]
    dsimp only [P, trivialMeanFieldPOMDP]
    have hf0 : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (p.1, History.init (A := Unit) p.2)) :=
      measurable_fst.prodMk (measurable_historyInit.comp measurable_snd)
    rw [Measure.map_dirac' hf0]
  have htraj1 : ∀ (μ : HistoryPolicy (Fin 1 → ℝ) Unit) (hμ : MeasurableHistoryPolicy μ),
      trajMeasure P μ hμ 1 = Measure.dirac (xZero, h1) := by
    intro μ hμ
    rw [trajMeasure_succ, htraj0 μ hμ]
    have hstep_meas : Measurable (fun q : ((Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit 0) ×
        ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ↦ (q.2.1, History.step q.1.2 (μ 0 q.1.2) q.2.2)) :=
      measurable_snd.fst.prodMk
        ((measurable_historyStep 0).comp
          (measurable_fst.snd.prodMk (((hμ 0).comp measurable_fst.snd).prodMk measurable_snd.snd)))
    have hact_meas : Measurable (fun q : ((Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit 0) ×
        ((Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit 0) ↦ (q.1.1, μ 0 q.1.2)) :=
      measurable_fst.fst.prodMk ((hμ 0).comp measurable_fst.snd)
    have hdir : trajStepKernel P μ 0 (hμ 0) (xZero, h0) = Measure.dirac (xZero, h1) := by
      rw [trajStepKernel_eq, Kernel.map_apply _ hstep_meas]
      have hid_dir :
          (Kernel.id (α := (Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit 0) ⊗ₖ
            Kernel.comap (P.kernel 0) (fun q ↦ (q.1.1, μ 0 q.1.2)) hact_meas) (xZero, h0) =
          Measure.dirac ((xZero, h0), (xZero, xOne)) := by
        ext M hM
        rw [Kernel.compProd_apply hM, Kernel.id_apply]
        simp_rw [Kernel.comap_apply]
        dsimp only [P, trivialMeanFieldPOMDP]
        simp_rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurable_prodMk_left hM)]
        have hind : (fun b : (Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit 0 ↦
            (Prod.mk b ⁻¹' M).indicator (1 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ≥0∞)
              (xZero, xOne)) = fun b ↦ M.indicator (fun _ ↦ 1) (b, (xZero, xOne)) := by
          ext b; by_cases hb : (b, (xZero, xOne)) ∈ M <;> simp [hb]
        have hf_meas : Measurable (fun b : (Fin 1 → ℝ) × History (Fin 1 → ℝ) Unit 0 ↦
            M.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, (xZero, xOne))) :=
          (measurable_const.indicator hM).comp (measurable_id.prodMk measurable_const)
        rw [hind, lintegral_dirac' _ hf_meas, Measure.dirac_apply' _ hM]
        rfl
      rw [hid_dir, Measure.map_dirac' hstep_meas]
    rw [Measure.dirac_bind (Kernel.measurable _), hdir]
  let μ₀ : HistoryPolicy (Fin 1 → ℝ) Unit := fun _ _ ↦ ()
  have hμ₀ : MeasurableHistoryPolicy μ₀ := fun _ ↦ measurable_const
  have hbel0 : beliefState P 0 h0 = Measure.dirac xZero := by
    have hdis := beliefState_disintegrates_trajMeasure P μ₀ hμ₀ 0
    have hswap : (trajMeasure P μ₀ hμ₀ 0).map Prod.swap = Measure.dirac (h0, xZero) := by
      rw [htraj0 μ₀ hμ₀, Measure.map_dirac' measurable_swap]; rfl
    rw [hswap, show (Measure.dirac (h0, xZero)).fst = Measure.dirac h0 by
      rw [Measure.fst, Measure.map_dirac' measurable_fst]] at hdis
    ext M hM
    have heq := congr_arg (fun ν : Measure _ ↦ ν (Set.univ ×ˢ M)) hdis
    rw [Measure.compProd_apply (MeasurableSet.univ.prod hM)] at heq
    have hfn : (fun a : History (Fin 1 → ℝ) Unit 0 ↦
        beliefState P 0 a (Prod.mk a ⁻¹' (Set.univ ×ˢ M))) =
        fun a ↦ beliefState P 0 a M := by ext a; simp
    rw [hfn, lintegral_dirac' _ (Kernel.measurable_coe _ hM),
      Measure.dirac_apply' _ (MeasurableSet.univ.prod hM)] at heq
    rw [heq, Measure.dirac_apply' _ hM]
    by_cases hx : xZero ∈ M <;> simp [hx]
  have hbel1 : beliefState P 1 h1 = Measure.dirac xZero := by
    have hdis := beliefState_disintegrates_trajMeasure P μ₀ hμ₀ 1
    have hswap : (trajMeasure P μ₀ hμ₀ 1).map Prod.swap = Measure.dirac (h1, xZero) := by
      rw [htraj1 μ₀ hμ₀, Measure.map_dirac' measurable_swap]; rfl
    rw [hswap, show (Measure.dirac (h1, xZero)).fst = Measure.dirac h1 by
      rw [Measure.fst, Measure.map_dirac' measurable_fst]] at hdis
    ext M hM
    have heq := congr_arg (fun ν : Measure _ ↦ ν (Set.univ ×ˢ M)) hdis
    rw [Measure.compProd_apply (MeasurableSet.univ.prod hM)] at heq
    have hfn : (fun a : History (Fin 1 → ℝ) Unit 1 ↦
        beliefState P 1 a (Prod.mk a ⁻¹' (Set.univ ×ˢ M))) =
        fun a ↦ beliefState P 1 a M := by ext a; simp
    rw [hfn, lintegral_dirac' _ (Kernel.measurable_coe _ hM),
      Measure.dirac_apply' _ (MeasurableSet.univ.prod hM)] at heq
    rw [heq, Measure.dirac_apply' _ hM]
    by_cases hx : xZero ∈ M <;> simp [hx]
  have hce0 :
      condExpState P 0
          (fun x ↦ dist (meanFieldPhi sys.weights x) (meanFieldPhi sys.weights (lastObs h0)))
          h0 = 0 := by
    rw [condExpState_apply, hbel0, integral_dirac]
    simp [h0, meanFieldPhi, xZero]
  have hce1 :
      condExpState P 1
          (fun x ↦ dist (meanFieldPhi sys.weights x) (meanFieldPhi sys.weights (lastObs h1)))
          h1 = 1 := by
    rw [condExpState_apply, hbel1, integral_dirac]
    simp [h1, meanFieldPhi, sys, trivialMeanFieldSys, xZero, xOne, Real.dist_eq]
  refine ⟨P, sys, r, h0, h1, rfl, fun _ ↦ zero_le_one, trivialMeanField_stateKer,
    trivialMeanField_costEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [P, trivialMeanFieldPOMDP]
    exact ae_dirac_of_holds fun i ↦ by simp [r]
  · intro t _ x a
    dsimp only [P, trivialMeanFieldPOMDP]
    rw [Kernel.deterministic_apply]
    exact ae_dirac_of_holds fun i ↦ by norm_num [r]
  · intro μ hμ t ht
    have hcase : t = 0 ∨ t = 1 := by dsimp only [P, trivialMeanFieldPOMDP] at ht; omega
    rcases hcase with rfl | rfl
    · rw [htraj0 μ hμ]
      exact ae_dirac_of_holds fun i ↦ by simp [h0, xZero, r]
    · rw [htraj1 μ hμ]
      exact ae_dirac_of_holds fun i ↦ by norm_num [h1, xZero, xOne, r]
  · intro μ hμ
    constructor
    · rw [htraj0 μ hμ, Measure.map_dirac' measurable_swap, Measure.fst,
        Measure.map_dirac' measurable_fst, Measure.dirac_apply' _ (measurableSet_singleton h0)]
      simp
    · rw [htraj1 μ hμ, Measure.map_dirac' measurable_swap, Measure.fst,
        Measure.map_dirac' measurable_fst, Measure.dirac_apply' _ (measurableSet_singleton h1)]
      simp
  · rw [hce0]; simp [sys, trivialMeanFieldSys, r]
  · rw [hce1]; simp [sys, trivialMeanFieldSys, r]
  · rw [hce0, hce1]; simp [sys, trivialMeanFieldSys, r]

/-! ### 3. Joint non-vacuity witnesses (`A = Bool`) -/

private lemma bool_measurableSelection {S : Type*} [MeasurableSpace S] (M : MDPModel S Bool) :
    SatisfiesMeasurableSelection M := by
  intro t _ V hV _
  let q : Bool → S → ℝ := fun b s ↦ M.cost t s b + ∫ s', V s' ∂M.kernel t (s, b)
  have hq : ∀ b : Bool, Measurable (q b) := fun b ↦ by
    have hcm : Measurable (fun s : S ↦ M.cost t s b) :=
      (M.costMeasurable t).comp (measurable_id.prodMk measurable_const)
    have hf : StronglyMeasurable (Function.uncurry fun (_ : S × Bool) (s' : S) ↦ V s') :=
      (hV.comp measurable_snd).stronglyMeasurable
    have hkm : Measurable (fun s : S ↦ ∫ s', V s' ∂M.kernel t (s, b)) :=
      hf.integral_kernel_prod_right.measurable.comp (measurable_id.prodMk measurable_const)
    exact hcm.add hkm
  let π : S → Bool := fun s ↦ if q true s ≤ q false s then true else false
  have hset : MeasurableSet {s : S | q true s ≤ q false s} :=
    measurableSet_le (hq true) (hq false)
  refine ⟨π, Measurable.ite hset measurable_const measurable_const, ?_, fun s ↦ ?_⟩
  · have hEq : (fun s ↦ M.cost t s (π s) + ∫ s', V s' ∂M.kernel t (s, π s)) =
        fun s ↦ if q true s ≤ q false s then q true s else q false s := by
      ext s; dsimp [π, q]; split_ifs <;> rfl
    rw [hEq]
    exact Measurable.ite hset (hq true) (hq false)
  · have hrange : (Set.range fun a : Bool ↦ M.cost t s a + ∫ s', V s' ∂M.kernel t (s, a)) =
        {q true s, q false s} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩; cases a <;> simp [q]
      · rintro (rfl | rfl)
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [hrange]
    dsimp [π]
    split_ifs with h
    · refine ⟨?_, fun _ hb ↦ hb (Set.mem_insert _ _)⟩
      rintro _ (rfl | rfl)
      · exact le_rfl
      · exact h
    · have hlt : q false s ≤ q true s := le_of_not_ge h
      refine ⟨?_, fun _ hb ↦ hb (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      rintro _ (rfl | rfl)
      · exact hlt
      · exact le_rfl

/-- **Non-vacuity witness**: a non-degenerate 2-stage continuous-state POMDP on the compact
interval `S = Y = [0, 1/2]` (`A = Bool`, `T = 2`) with genuinely partial initial observation
`(S_0, Y_0) = (0, 1/2)`, bounded observation noise `|Y_t - S_t| ≤ 1/2`, action-dependent
Lipschitz dynamics (`L^P = 1/2`), and action-dependent Lipschitz cost (`L^c = 1`), where every
hypothesis of `theorem_1_main` and `example_1_bounded_obs_noise` holds jointly. -/
theorem joint_nonvacuity_witness :
    ∃ (_ : Nonempty (Set.Icc (0 : ℝ) (1 / 2)))
      (P : POMDPModel (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (0 : ℝ) (1 / 2)) Bool)
      (hSel : SatisfiesMeasurableSelection P.toMDP)
      (LP Lc : ℕ → ℝ≥0),
      P.horizon = 2 ∧
      BoundedObsNoise P (1 / 2) ∧
      (∀ t, t + 1 < P.horizon → ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Bool),
        TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
          ENNReal.ofReal ((LP t : ℝ) * dist s s')) ∧
      (∀ t < P.horizon, ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Bool),
        |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s') ∧
      (∀ (h : History (Set.Icc (0 : ℝ) (1 / 2)) Bool 0),
        pomdpPolicyValue P (cePolicy P (fun _ h' ↦ lastObs h') hSel) 0 h -
          pomdpOptimalValue P 0 h ≤ 2 * (1 / 2 : ℝ) * mdpLipConst P.toMDP hSel LP Lc 0) := by
  have hNe : Nonempty (Set.Icc (0 : ℝ) (1 / 2)) := ⟨⟨0, by norm_num⟩⟩
  let sZero : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, by norm_num⟩
  let sHalf : Set.Icc (0 : ℝ) (1 / 2) := ⟨1 / 2, by norm_num⟩
  let stepFn : Set.Icc (0 : ℝ) (1 / 2) × Bool → Set.Icc (0 : ℝ) (1 / 2) := fun p ↦
    if p.2 then ⟨p.1.1 / 2, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩
    else ⟨p.1.1 / 4, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩
  have hStep_meas : Measurable stepFn :=
    Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
      ((measurable_subtype_coe.comp measurable_fst |>.div_const 2).subtype_mk)
      ((measurable_subtype_coe.comp measurable_fst |>.div_const 4).subtype_mk)
  let P : POMDPModel (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (0 : ℝ) (1 / 2)) Bool :=
    { horizon := 2
      initDist := Measure.dirac (sZero, sHalf)
      isProbInit := inferInstance
      kernel := fun _ ↦ Kernel.deterministic (fun p ↦ (stepFn p, stepFn p))
        (hStep_meas.prodMk hStep_meas)
      isMarkovKernel := fun _ ↦ inferInstance
      cost := fun _ s a ↦ if a then s.1 else s.1 / 2
      costMeasurable := fun _ ↦
        Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
          (measurable_subtype_coe.comp measurable_fst)
          ((measurable_subtype_coe.comp measurable_fst).div_const 2)
      costBound := 1 / 2
      costBound_nonneg := by norm_num
      cost_abs_le := fun _ _ s a ↦ by
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [abs_of_nonneg s.2.1]; linarith [s.2.2]
        · simp only [↓reduceIte, abs_of_nonneg s.2.1]; exact s.2.2 }
  have hSel := bool_measurableSelection P.toMDP
  let LP : ℕ → ℝ≥0 := fun _ ↦ 1 / 2
  let Lc : ℕ → ℝ≥0 := fun _ ↦ 1
  have hNoise : BoundedObsNoise P (1 / 2) :=
    boundedObsNoise_mk P fun _ _ h ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [s.2.1, (lastObs h).2.2], by linarith [s.2.2, (lastObs h).2.1]⟩
  have hLipP : ∀ t, t + 1 < P.horizon →
      ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Bool),
        TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
          ENNReal.ofReal ((LP t : ℝ) * dist s s') := by
    intro t _ s s' a
    rw [stateKernel_apply, stateKernel_apply]
    dsimp only [P, LP]
    simp only [Kernel.deterministic_apply, Measure.fst, Measure.map_dirac, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    cases a <;> dsimp only [stepFn]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have habs : |s.1 / 4 - s'.1 / 4| = (1 / 4 : ℝ) * |s.1 - s'.1| := by
        have : s.1 / 4 - s'.1 / 4 = (1 / 4 : ℝ) * (s.1 - s'.1) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      rw [habs]
      nlinarith [abs_nonneg (s.1 - s'.1)]
    · simp only [↓reduceIte]
      have habs : |s.1 / 2 - s'.1 / 2| = (1 / 2 : ℝ) * |s.1 - s'.1| := by
        have : s.1 / 2 - s'.1 / 2 = (1 / 2 : ℝ) * (s.1 - s'.1) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [habs]
  have hLipC : ∀ t < P.horizon, ∀ (s s' : Set.Icc (0 : ℝ) (1 / 2)) (a : Bool),
      |P.cost t s a - P.cost t s' a| ≤ (Lc t : ℝ) * dist s s' := by
    intro t _ s s' a
    cases a <;> simp only [P, Lc, Bool.false_eq_true, ↓reduceIte, NNReal.coe_one, one_mul,
      Subtype.dist_eq, Real.dist_eq]
    · rw [show s.1 / 2 - s'.1 / 2 = (1 / 2 : ℝ) * (s.1 - s'.1) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_nonneg (s.1 - s'.1)]
    · exact le_rfl
  refine ⟨hNe, P, hSel, LP, Lc, rfl, hNoise, hLipP, hLipC, fun h ↦ ?_⟩
  exact example_1_bounded_obs_noise P (by norm_num) hNoise LP Lc hLipP hLipC hSel
    (by dsimp [P]; omega) h

/-- Non-degenerate witness for `corollary_1_eta_zero` on `S = ℝ × ℝ`, `S' = ℝ`, `A = Bool`,
using the non-injective projection abstraction `plantProjectionAbstraction ℝ`. -/
theorem corollary_1_eta_zero_witness :
    ∃ (M : MDPModel (ℝ × ℝ) Bool) (φ : StateAbstraction (ℝ × ℝ) ℝ) (FP Fc : ℕ → ℝ → ℝ)
      (hSelAbs : SatisfiesMeasurableSelection (mdpAbstractMDP M φ)),
      M.horizon = 2 ∧
      ENNReal.ofReal
          (mdpPolicyValue M
              (fun τ s' ↦ mdpOptimalPolicy (mdpAbstractMDP M φ) hSelAbs τ (φ.phi s')) 0 (0, 0) -
            mdpInfOptimalValue M 0 (0, 0)) ≤
        2 * aisEBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ FP τ 0)
          (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) 0 := by
  let M : MDPModel (ℝ × ℝ) Bool :=
    { horizon := 2
      kernel := fun _ ↦ Kernel.deterministic
        (fun p : (ℝ × ℝ) × Bool ↦ (if p.2 then p.1.1 / 2 else 0, 0))
        ((Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
          ((measurable_fst.comp measurable_fst).div_const 2) measurable_const).prodMk
          measurable_const)
      isMarkovKernel := fun _ ↦ inferInstance
      cost := fun _ s a ↦ if a then max (-1) (min 1 s.1) else 0
      costMeasurable := fun _ ↦
        Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
          ((measurable_const (a := (-1 : ℝ))).max
            ((measurable_const (a := (1 : ℝ))).min (measurable_fst.comp measurable_fst)))
          measurable_const
      costBound := 1
      costBound_nonneg := zero_le_one
      cost_abs_le := fun _ _ s a ↦ by
        cases a
        · simp
        · simp only [↓reduceIte, abs_le]
          exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ }
  let φ := plantProjectionAbstraction ℝ
  let FP : ℕ → ℝ → ℝ := fun _ r ↦ r
  let Fc : ℕ → ℝ → ℝ := fun _ r ↦ r
  have hSelAbs := bool_measurableSelection (mdpAbstractMDP M φ)
  refine ⟨M, φ, FP, Fc, hSelAbs, rfl,
    corollary_1_eta_zero M φ ?_ ?_ hSelAbs (by dsimp [M]; omega) (0, 0)⟩
  · intro _ _ s s' a
    cases a
    · simp [M, Fc]
    · simp only [M, Fc, ↓reduceIte]
      have h1 : LipschitzWith 1 (fun z : ℝ ↦ max (-1) (min 1 z)) := by
        convert (LipschitzWith.const (-1 : ℝ)).max
          ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id) using 1
        · norm_num
        · ext z; simp
      have hd := h1.dist_le_mul s.1 s'.1
      simpa [Real.dist_eq, φ, plantProjectionAbstraction] using hd
  · intro _ _ s s' a
    dsimp [M, FP, φ, plantProjectionAbstraction]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac, Measure.map_dirac,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    cases a
    · simp
    · simp only [↓reduceIte, Real.dist_eq]
      rw [show s.1 / 2 - s'.1 / 2 = (1 / 2 : ℝ) * (s.1 - s'.1) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_nonneg (s.1 - s'.1)]

/-- Non-degenerate 2-particle (`n = 2`), binary-action (`A = Bool`), stochastic-noise (`W = Bool`)
witness for `lemma_4_mean_field` (Lemma 1). -/
theorem lemma_4_mean_field_witness :
    ∃ (P : POMDPModel (Fin 2 → ℝ) (Fin 2 → ℝ) Bool) (sys : MeanFieldSystem 2 Bool Bool),
      AbstractSmoothnessAssumption P (meanFieldAbstraction sys.weights sys.weights_sum)
        (fun _ r ↦ (sys.lipMeanDrift : ℝ) * r +
          2 * ∑ i : Fin 2, sys.weights i * sys.pertDriftBound i)
        (fun _ r ↦ (sys.lipMeanCost : ℝ) * r + 2 * sys.pertCostBound) := by
  let sys : MeanFieldSystem 2 Bool Bool :=
    { weights := ![1 / 3, 2 / 3]
      weights_nonneg := fun i ↦ by fin_cases i <;> norm_num
      weights_sum := by norm_num [Fin.sum_univ_two]
      noiseDist := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
      isProbNoise := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
      meanDrift := fun m a w ↦ m / 2 + (if a then 0 else 1) + (if w then 1 / 4 else -1 / 4)
      meanDriftMeasurable := fun _ ↦
        ((measurable_fst.div_const 2).add measurable_const).add
          (Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
            measurable_const measurable_const)
      lipMeanDrift := 1 / 2
      meanDrift_lip := fun m m' a w ↦ by
        have heq : (m / 2 + (if a then (0 : ℝ) else 1) + (if w then 1 / 4 else -1 / 4)) -
            (m' / 2 + (if a then (0 : ℝ) else 1) + (if w then 1 / 4 else -1 / 4)) =
            (m - m') / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num [div_eq_mul_inv, mul_comm]
      pertDrift := fun i x _ _ ↦
        if i = 0 then max (-1) (min 1 (x 0)) / 2 else max (-1) (min 1 (x 1)) / 4
      pertDriftMeasurable := fun i _ ↦ by
        split_ifs
        · exact (measurable_const.max
            (measurable_const.min ((measurable_pi_apply 0).comp measurable_fst))).div_const 2
        · exact (measurable_const.max
            (measurable_const.min ((measurable_pi_apply 1).comp measurable_fst))).div_const 4
      pertDriftBound := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
      pertDriftBound_nonneg := fun i ↦ by fin_cases i <;> norm_num
      pertDrift_abs_le := fun i x _ _ ↦ by
        fin_cases i
        · change |max (-1) (min 1 (x 0)) / 2| ≤ 1 / 2
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h : |max (-1) (min 1 (x 0))| ≤ 1 :=
            abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          linarith
        · change |max (-1) (min 1 (x 1)) / 4| ≤ 1 / 4
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h : |max (-1) (min 1 (x 1))| ≤ 1 :=
            abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          linarith
      meanCost := fun m a ↦ max (-2) (min 2 (m + if a then 0 else 1))
      lipMeanCost := 1
      meanCost_lip := fun m m' a ↦ by
        have h1 : LipschitzWith 1 (fun z : ℝ ↦ max (-2) (min 2 z)) := by
          convert (LipschitzWith.const (-2 : ℝ)).max
            ((LipschitzWith.const (2 : ℝ)).min LipschitzWith.id) using 1
          · norm_num
          · ext z; simp
        have hd := h1.dist_le_mul (m + if a then 0 else 1) (m' + if a then 0 else 1)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hd
        simpa [add_sub_add_right_eq_sub] using hd
      pertCost := fun x _ ↦ max (-1) (min 1 (x 0 - x 1)) / 2
      pertCostBound := 1 / 2
      pertCostBound_nonneg := by norm_num
      pertCost_abs_le := fun x _ ↦ by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h : |max (-1) (min 1 (x 0 - x 1))| ≤ 1 :=
          abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        linarith }
  have hstep_meas : Measurable (fun pw : ((Fin 2 → ℝ) × Bool) × Bool ↦
      (sys.stepMap pw.1.1 pw.1.2 pw.2, sys.stepMap pw.1.1 pw.1.2 pw.2)) := by
    have hm :
        Measurable (fun pw : ((Fin 2 → ℝ) × Bool) × Bool ↦ sys.stepMap pw.1.1 pw.1.2 pw.2) := by
      refine Measurable.of_eval fun i ↦ ?_
      have hphi :
          Measurable (fun pw : ((Fin 2 → ℝ) × Bool) × Bool ↦ meanFieldPhi sys.weights pw.1.1) :=
        (measurable_meanFieldPhi sys.weights).comp (measurable_fst.comp measurable_fst)
      have hmd : Measurable (fun pw : ((Fin 2 → ℝ) × Bool) × Bool ↦
          sys.meanDrift (meanFieldPhi sys.weights pw.1.1) pw.1.2 pw.2) :=
        ((hphi.div_const 2).add (Measurable.ite
          (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_const (a := true)))
          measurable_const measurable_const)).add
          (Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
            measurable_const measurable_const)
      have hpd : Measurable
          (fun pw : ((Fin 2 → ℝ) × Bool) × Bool ↦ sys.pertDrift i pw.1.1 pw.1.2 pw.2) := by
        dsimp [sys]
        split_ifs
        · exact (measurable_const.max (measurable_const.min
            ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)))).div_const 2
        · exact (measurable_const.max (measurable_const.min
            ((measurable_pi_apply 1).comp (measurable_fst.comp measurable_fst)))).div_const 4
      exact hmd.add hpd
    exact hm.prodMk hm
  let Kbase : Kernel ((Fin 2 → ℝ) × Bool) (((Fin 2 → ℝ) × Bool) × Bool) :=
    Kernel.id ×ₖ Kernel.const ((Fin 2 → ℝ) × Bool) sys.noiseDist
  have : IsProbabilityMeasure sys.noiseDist := sys.isProbNoise
  have : IsMarkovKernel Kbase := inferInstance
  let P : POMDPModel (Fin 2 → ℝ) (Fin 2 → ℝ) Bool :=
    { horizon := 2
      initDist := Measure.dirac (fun _ ↦ 0, fun _ ↦ 0)
      isProbInit := inferInstance
      kernel := fun _ ↦
        Kbase.map (fun pw ↦ (sys.stepMap pw.1.1 pw.1.2 pw.2, sys.stepMap pw.1.1 pw.1.2 pw.2))
      isMarkovKernel := fun _ ↦ Kernel.IsMarkovKernel.map Kbase hstep_meas
      cost := fun _ x a ↦ sys.totalCost x a
      costMeasurable := fun _ ↦ by
        have hphi : Measurable (fun p : (Fin 2 → ℝ) × Bool ↦ meanFieldPhi sys.weights p.1) :=
          (measurable_meanFieldPhi sys.weights).comp measurable_fst
        have hmc : Measurable (fun p : (Fin 2 → ℝ) × Bool ↦
            sys.meanCost (meanFieldPhi sys.weights p.1) p.2) :=
          measurable_const.max (measurable_const.min (hphi.add
            (Measurable.ite (measurableSet_eq_fun measurable_snd (measurable_const (a := true)))
              measurable_const measurable_const)))
        have hpc : Measurable (fun p : (Fin 2 → ℝ) × Bool ↦ sys.pertCost p.1 p.2) :=
          (measurable_const.max (measurable_const.min
            (((measurable_pi_apply 0).comp measurable_fst).sub
              ((measurable_pi_apply 1).comp measurable_fst)))).div_const 2
        exact hmc.add hpc
      costBound := 5 / 2
      costBound_nonneg := by norm_num
      cost_abs_le := fun _ _ x a ↦ by
        dsimp [MeanFieldSystem.totalCost, sys]
        have h1 :
            |max (-2) (min 2 (meanFieldPhi sys.weights x + if a then (0 : ℝ) else 1))| ≤ 2 :=
          abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        have h2 : |max (-1) (min 1 (x 0 - x 1)) / 2| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h3 : |max (-1) (min 1 (x 0 - x 1))| ≤ 1 :=
            abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          linarith
        calc |max (-2) (min 2 (meanFieldPhi sys.weights x + if a then (0 : ℝ) else 1)) +
              max (-1) (min 1 (x 0 - x 1)) / 2|
            ≤ |max (-2) (min 2 (meanFieldPhi sys.weights x + if a then (0 : ℝ) else 1))| +
              |max (-1) (min 1 (x 0 - x 1)) / 2| := abs_add_le _ _
          _ ≤ 2 + 1 / 2 := add_le_add h1 h2
          _ = 5 / 2 := by norm_num }
  refine ⟨P, sys, lemma_4_mean_field P sys (fun t _ x a ↦ ?_) (fun _ _ _ _ ↦ rfl)⟩
  rw [stateKernel_apply]
  dsimp [P, Kbase]
  rw [Kernel.map_apply _ hstep_meas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  rw [Measure.fst, Measure.map_map measurable_fst hstep_meas, Measure.dirac_prod]
  rw [Measure.map_map (measurable_fst.comp hstep_meas) measurable_prodMk_left]
  rfl

end Papers.arxiv_2602_02814

