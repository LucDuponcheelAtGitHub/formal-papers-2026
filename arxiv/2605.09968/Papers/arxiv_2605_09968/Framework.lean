module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Core Framework and Contraction Theory

This module formalizes Sections 2, 4.1, 4.4, 4.5, and 4.6 of Debashis Guha's preprint
*"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **The OpMech Framework (Section 2)**:
   - `opMechStep` and `opMechTrajectory`: single-step composition $\theta \mapsto Q(P_e(\theta))$
     and discrete-time trajectories $\theta_{t+1} = Q(P_{e_t}(\theta_t))$.
   - `opMechKernel` and `instIsMarkovKernelOpMechKernel`: pushforward transition Markov kernel
     $\theta \mapsto \mathrm{map}\,(e \mapsto Q(P_e(\theta)))\,(\kappa\,\theta)$ with
     `IsMarkovKernel` instance and `opMechKernel_apply`.
   - `orderGap` ($\Omega(\theta; e) = d(Q(P_e(\theta)), P_e(Q(\theta)))$) and
     `decisionOrderGap` ($\Omega^\pi(\theta; e) = d_\mathcal{Z}(\pi(Q(P_e(\theta))),
     \pi(P_e(Q(\theta))))$).
2. **Theory Setup (Section 4.1)**:
   - `contractingWith_of_norm_le`, `consolidationFixedPoint`, `consolidationFixedPoint_eq`, and
     `existsUnique_consolidationFixedPoint`: unique fixed point $\theta^\star$ of a contractive
     consolidation operator $Q$ via the Banach fixed-point theorem.
   - `radius_compat_iff`: equivalence $\mu_0 / (2R) > \rho M / (1 - \gamma) \iff
     \mu_0 > 2 R \rho M / (1 - \gamma)$.
3. **Contraction of the Order-Gap & Trajectory Containment (Section 4.4)**:
   - `norm_opMechStep_sub_le` and `orderGap_le_two_mul_gamma_mul_norm_add`: pathwise contraction
     and order-gap triangle bounds.
   - `contraction_expectation_trajectory`, `contraction_expectation_orderGap`,
     `contraction_expectation_trajectory_iid`, `contraction_expectation_orderGap_iid`, and
     `contraction_as_noiseless`: expectation contraction, order-gap expectation bound, i.i.d.
     specializations, and almost-sure geometric decay in the noiseless regime.
   - `containmentTime` and `trajectory_containment`: deterministic finite transient time $T_0(r)$
     after which trajectories under bounded noise remain within distance $r$ of $\theta^\star$.
4. **Operational Lower Bound (Section 4.5)**:
   - `suboptimality_lower_bound_dist` and `suboptimality_lower_bound_qg`: distance-to-equilibrium
     and quadratic-growth excess-loss lower bounds in terms of expected order-gap.
5. **The Noise Floor (Section 4.6)**:
   - `noiseFloor`, `boundedNoiseFloor`, and `limsup_expected_orderGap_le_noiseFloor`: asymptotic
     upper bound $\limsup_{t \to \infty} \mathbb{E}[\Omega(\theta_t; e_t)] \leq \varepsilon_\star$.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 2 (`sec:framework`), Definitions `def:expansion`--`def:ordergap` and
    Equations `\eqref{eq:dynamics}`--`\eqref{eq:ordergap_decision}`:
    `opMechStep`, `opMechTrajectory`, `opMechKernel`, `opMechKernel_apply`, `orderGap`,
    `decisionOrderGap`.
  - Section 4.1 (`sec:theory_setup`), Assumption `ass:contract` and Remark `rem:radius_compat`
    (Equation `\eqref{eq:compat}`):
    `contractingWith_of_norm_le`, `consolidationFixedPoint`, `consolidationFixedPoint_eq`,
    `existsUnique_consolidationFixedPoint`, `radius_compat_iff`.
  - Section 4.4 (`sec:theory_contraction`), Theorem `thm:contraction`
    (Equations `\eqref{eq:traj_bound}`--`\eqref{eq:pathwise_contract}`) and Lemma
    `lem:containment`:
    `norm_opMechStep_sub_le`, `orderGap_le_two_mul_gamma_mul_norm_add`,
    `contraction_expectation_trajectory`, `contraction_expectation_orderGap`,
    `contraction_expectation_trajectory_iid`, `contraction_expectation_orderGap_iid`,
    `contraction_as_noiseless`, `containmentTime`, `trajectory_containment`.
  - Section 4.5 (`sec:theory_lowerbound`), Proposition `prop:lowerbound`
    (Equations `\eqref{eq:dist_bound}`--`\eqref{eq:qg_bound}`):
    `suboptimality_lower_bound_dist`, `suboptimality_lower_bound_qg`.
  - Section 4.6 (`sec:theory_noisefloor`), Equation `\eqref{eq:hp_floor}`:
    `noiseFloor`, `boundedNoiseFloor`, `limsup_expected_orderGap_le_noiseFloor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

/-! ### Section 2: The OpMech Framework -/

section Framework

/-- Single-step Consolidation-Expansion update `Q (P e θ)` applying expansion `P e` followed by
consolidation `Q`. -/
def opMechStep {X E : Type*} (Q : X → X) (P : E → X → X) (e : E) (θ : X) : X :=
  Q (P e θ)

/-- Definitional unfolding of `opMechStep`. -/
theorem opMechStep_def {X E : Type*} (Q : X → X) (P : E → X → X) (e : E) (θ : X) :
    opMechStep Q P e θ = Q (P e θ) :=
  rfl

/-- Pointwise evaluation of `opMechStep`. -/
@[simp, grind =]
theorem opMechStep_apply {X E : Type*} (Q : X → X) (P : E → X → X) (e : E) (θ : X) :
    opMechStep Q P e θ = Q (P e θ) :=
  rfl

/-- Discrete-time OpMech trajectory starting from `θ₀` driven by an event stream `e : ℕ → E`,
defined by `θ 0 = θ₀` and `θ (t + 1) = Q (P (e t) (θ t))`. -/
def opMechTrajectory {X E : Type*} (Q : X → X) (P : E → X → X) (e : ℕ → E) (θ₀ : X) : ℕ → X
  | 0 => θ₀
  | t + 1 => Q (P (e t) (opMechTrajectory Q P e θ₀ t))

/-- Initial iterate `opMechTrajectory Q P e θ₀ 0 = θ₀`. -/
@[simp, grind =]
theorem opMechTrajectory_zero {X E : Type*} (Q : X → X) (P : E → X → X)
    (e : ℕ → E) (θ₀ : X) :
    opMechTrajectory Q P e θ₀ 0 = θ₀ :=
  rfl

/-- Recursive transition step for `opMechTrajectory`. -/
@[simp, grind =]
theorem opMechTrajectory_succ {X E : Type*} (Q : X → X) (P : E → X → X)
    (e : ℕ → E) (θ₀ : X) (t : ℕ) :
    opMechTrajectory Q P e θ₀ (t + 1) = Q (P (e t) (opMechTrajectory Q P e θ₀ t)) :=
  rfl

/-- Transition kernel on the state space `X` induced by sampling an event `e ~ κ θ` and applying
`Q (P e θ)`. -/
noncomputable def opMechKernel {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (hQP : Measurable (fun p : E × X ↦ Q (P p.1 p.2)))
    (κ : Kernel X E) [IsSFiniteKernel κ] : Kernel X X where
  toFun θ := Measure.map (fun e ↦ Q (P e θ)) (κ θ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hmap : ∀ θ : X, Measure.map (fun e ↦ Q (P e θ)) (κ θ) A =
        κ θ ((fun e ↦ (e, θ)) ⁻¹' ((fun p : E × X ↦ Q (P p.1 p.2)) ⁻¹' A)) := by
      intro θ
      have hθ : Measurable (fun e ↦ Q (P e θ)) :=
        hQP.comp (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hθ hA]
      rfl
    simp_rw [hmap]
    exact Kernel.measurable_kernel_prodMk_right (hQP hA)

/-- Definitional unfolding of `opMechKernel`. -/
theorem opMechKernel_def {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (hQP : Measurable (fun p : E × X ↦ Q (P p.1 p.2)))
    (κ : Kernel X E) [IsSFiniteKernel κ] (θ : X) :
    opMechKernel Q P hQP κ θ = Measure.map (fun e ↦ Q (P e θ)) (κ θ) :=
  rfl

/-- When the event kernel `κ` is a Markov kernel, `opMechKernel` is also a Markov kernel. -/
instance instIsMarkovKernelOpMechKernel {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (hQP : Measurable (fun p : E × X ↦ Q (P p.1 p.2)))
    (κ : Kernel X E) [IsMarkovKernel κ] :
    IsMarkovKernel (opMechKernel Q P hQP κ) where
  isProbabilityMeasure θ := by
    rw [opMechKernel_def]
    infer_instance

/-- Integral formula for the transition probabilities of `opMechKernel` on measurable sets. -/
theorem opMechKernel_apply {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (Q : X → X) (P : E → X → X) (hQP : Measurable (fun p : E × X ↦ Q (P p.1 p.2)))
    (κ : Kernel X E) [IsSFiniteKernel κ] (θ : X) {A : Set X} (hA : MeasurableSet A) :
    (opMechKernel Q P hQP κ θ) A =
      ∫⁻ e, Set.indicator A (fun _ ↦ (1 : ℝ≥0∞)) (Q (P e θ)) ∂(κ θ) := by
  have hθ : Measurable (fun e ↦ Q (P e θ)) :=
    hQP.comp (measurable_id.prodMk measurable_const)
  rw [opMechKernel_def, Measure.map_apply hθ hA, ← one_mul (κ θ ((fun e ↦ Q (P e θ)) ⁻¹' A)),
    ← lintegral_indicator_const (hθ hA) (1 : ℝ≥0∞)]
  rfl

/-- The order-gap `dist (Q (P e θ)) (P e (Q θ))` measuring non-commutativity of consolidation `Q`
and expansion `P e` at state `θ`. -/
def orderGap {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : X) (e : E) : ℝ :=
  dist (Q (P e θ)) (P e (Q θ))

/-- Definitional unfolding of `orderGap`. -/
theorem orderGap_def {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : X) (e : E) :
    orderGap Q P θ e = dist (Q (P e θ)) (P e (Q θ)) :=
  rfl

/-- Nonnegativity of `orderGap`. -/
theorem orderGap_nonneg {X E : Type*} [PseudoMetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : X) (e : E) :
    0 ≤ orderGap Q P θ e :=
  dist_nonneg

/-- On a metric space, the order-gap vanishes if and only if `Q` and `P e` commute at `θ`. -/
theorem orderGap_eq_zero_iff {X E : Type*} [MetricSpace X]
    (Q : X → X) (P : E → X → X) (θ : X) (e : E) :
    orderGap Q P θ e = 0 ↔ Q (P e θ) = P e (Q θ) := by
  rw [orderGap_def, dist_eq_zero]

/-- On a normed group, `orderGap` equals `‖Q (P e θ) - P e (Q θ)‖`. -/
theorem orderGap_eq_norm {X E : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) (θ : X) (e : E) :
    orderGap Q P θ e = ‖Q (P e θ) - P e (Q θ)‖ :=
  dist_eq_norm _ _

/-- The decision-facing order-gap `dist (π (Q (P e θ))) (π (P e (Q θ)))` composed with a
decision map `π : X → Z`. -/
def decisionOrderGap {X Z E : Type*} [PseudoMetricSpace Z]
    (Q : X → X) (P : E → X → X) (π : X → Z) (θ : X) (e : E) : ℝ :=
  dist (π (Q (P e θ))) (π (P e (Q θ)))

/-- Definitional unfolding of `decisionOrderGap`. -/
theorem decisionOrderGap_def {X Z E : Type*} [PseudoMetricSpace Z]
    (Q : X → X) (P : E → X → X) (π : X → Z) (θ : X) (e : E) :
    decisionOrderGap Q P π θ e = dist (π (Q (P e θ))) (π (P e (Q θ))) :=
  rfl

/-- Nonnegativity of `decisionOrderGap`. -/
theorem decisionOrderGap_nonneg {X Z E : Type*} [PseudoMetricSpace Z]
    (Q : X → X) (P : E → X → X) (π : X → Z) (θ : X) (e : E) :
    0 ≤ decisionOrderGap Q P π θ e :=
  dist_nonneg

/-- On a normed decision space, `decisionOrderGap` equals `‖π (Q (P e θ)) - π (P e (Q θ))‖`. -/
theorem decisionOrderGap_eq_norm {X Z E : Type*} [NormedAddCommGroup Z]
    (Q : X → X) (P : E → X → X) (π : X → Z) (θ : X) (e : E) :
    decisionOrderGap Q P π θ e = ‖π (Q (P e θ)) - π (P e (Q θ))‖ :=
  dist_eq_norm _ _

/-- A `K`-Lipschitz decision map `π` bounds `decisionOrderGap` by `K * orderGap`. -/
theorem decisionOrderGap_le_of_lipschitz {X Z E : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] (Q : X → X) (P : E → X → X) {π : X → Z} {K : ℝ≥0}
    (hπ : LipschitzWith K π) (θ : X) (e : E) :
    decisionOrderGap Q P π θ e ≤ K * orderGap Q P θ e := by
  rw [decisionOrderGap_def, orderGap_def]
  exact hπ.dist_le_mul _ _

end Framework

/-! ### Section 4.1: Setting and Assumptions -/

section TheorySetup

/-- A map `Q` on a normed group satisfying `‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖` with `0 ≤ ρ < 1` is
`ContractingWith ⟨ρ, hρ0⟩ Q`. -/
theorem contractingWith_of_norm_le {X : Type*} [NormedAddCommGroup X]
    (Q : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) :
    ContractingWith ⟨ρ, hρ0⟩ Q := by
  refine ⟨Subtype.mk_lt_mk.mpr hρ1, LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hQ θ₁ θ₂

/-- The unique consolidation fixed point `θStar` of a `ρ`-contractive operator `Q` (`0 ≤ ρ < 1`) on
a complete normed group, obtained via the Banach fixed-point theorem. -/
noncomputable def consolidationFixedPoint {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (Q : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) : X :=
  (contractingWith_of_norm_le Q hρ0 hρ1 hQ).fixedPoint Q

/-- Definitional unfolding of `consolidationFixedPoint`. -/
theorem consolidationFixedPoint_def {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (Q : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) :
    consolidationFixedPoint Q hρ0 hρ1 hQ =
      (contractingWith_of_norm_le Q hρ0 hρ1 hQ).fixedPoint Q :=
  rfl

/-- Fixed-point equation for `consolidationFixedPoint`. -/
theorem consolidationFixedPoint_eq {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (Q : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) :
    Q (consolidationFixedPoint Q hρ0 hρ1 hQ) = consolidationFixedPoint Q hρ0 hρ1 hQ :=
  (contractingWith_of_norm_le Q hρ0 hρ1 hQ).fixedPoint_isFixedPt

/-- Any fixed point of `Q` coincides with `consolidationFixedPoint`. -/
theorem consolidationFixedPoint_unique {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (Q : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) {θ : X} (hθ : Q θ = θ) :
    θ = consolidationFixedPoint Q hρ0 hρ1 hQ :=
  (contractingWith_of_norm_le Q hρ0 hρ1 hQ).fixedPoint_unique hθ

/-- Existence and uniqueness of the consolidation fixed point for a `ρ`-contractive map `Q`
(`0 ≤ ρ < 1`) on a complete normed group. -/
theorem existsUnique_consolidationFixedPoint {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (Q : X → X) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) :
    ∃! θStar : X, Q θStar = θStar :=
  ⟨consolidationFixedPoint Q hρ0 hρ1 hQ, consolidationFixedPoint_eq Q hρ0 hρ1 hQ,
    fun _ hθ ↦ consolidationFixedPoint_unique Q hρ0 hρ1 hQ hθ⟩

/-- Compatibility equivalence between the local sensitivity radius `μ₀ / (2 * R)` and the
asymptotic noise-ball radius `ρ * M / (1 - γ)` for `0 < R` and `γ < 1`. -/
theorem radius_compat_iff (μ₀ R ρ M γ : ℝ) (hR : 0 < R) (hγ : γ < 1) :
    μ₀ / (2 * R) > ρ * M / (1 - γ) ↔ μ₀ > 2 * R * ρ * M / (1 - γ) := by
  have h2R : 0 < 2 * R := by positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  rw [gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ h1γ h2R, div_lt_iff₀ h1γ]
  ring_nf

end TheorySetup

/-! ### Section 4.4: Contraction of the Order-Gap -/

section TheoryContraction

/-- Pathwise single-step contraction inequality:
`‖Q (P e θ) - θStar‖ ≤ (ρ * L) * ‖θ - θStar‖ + ρ * ‖P e θStar - θStar‖`. -/
theorem norm_opMechStep_sub_le {X E : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    {e : E} (hP : ∀ θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖) (θ : X) :
    ‖Q (P e θ) - θStar‖ ≤ (ρ * L) * ‖θ - θStar‖ + ρ * ‖P e θStar - θStar‖ := by
  calc
    ‖Q (P e θ) - θStar‖
      = ‖Q (P e θ) - Q θStar‖ := by rw [hQ_fix]
    _ ≤ ρ * ‖P e θ - θStar‖ := hQ (P e θ) θStar
    _ = ρ * ‖(P e θ - P e θStar) + (P e θStar - θStar)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ρ * (‖P e θ - P e θStar‖ + ‖P e θStar - θStar‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hρ0
    _ ≤ ρ * (L * ‖θ - θStar‖ + ‖P e θStar - θStar‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hP θ θStar) _) hρ0
    _ = (ρ * L) * ‖θ - θStar‖ + ρ * ‖P e θStar - θStar‖ := by ring

/-- Pointwise order-gap triangle bound:
`orderGap Q P θ e ≤ 2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * ‖P e θStar - θStar‖`. -/
theorem orderGap_le_two_mul_gamma_mul_norm_add {X E : Type*} [NormedAddCommGroup X]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    {e : E} (hP : ∀ θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L * ‖θ₁ - θ₂‖) (θ : X) :
    orderGap Q P θ e ≤ 2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * ‖P e θStar - θStar‖ := by
  rw [orderGap_eq_norm]
  have hdecomp : Q (P e θ) - P e (Q θ) =
      ((Q (P e θ) - Q (P e θStar)) + (Q (P e θStar) - θStar)) +
        ((θStar - P e θStar) + (P e (Q θStar) - P e (Q θ))) := by
    rw [hQ_fix]
    abel
  have h1 : ‖Q (P e θ) - Q (P e θStar)‖ ≤ (ρ * L) * ‖θ - θStar‖ := by
    calc
      ‖Q (P e θ) - Q (P e θStar)‖
        ≤ ρ * ‖P e θ - P e θStar‖ := hQ (P e θ) (P e θStar)
      _ ≤ ρ * (L * ‖θ - θStar‖) := mul_le_mul_of_nonneg_left (hP θ θStar) hρ0
      _ = (ρ * L) * ‖θ - θStar‖ := by ring
  have h2 : ‖Q (P e θStar) - θStar‖ ≤ ρ * ‖P e θStar - θStar‖ := by
    simpa only [hQ_fix] using hQ (P e θStar) θStar
  have h3 : ‖θStar - P e θStar‖ = ‖P e θStar - θStar‖ :=
    norm_sub_rev _ _
  have h4 : ‖P e (Q θStar) - P e (Q θ)‖ ≤ (ρ * L) * ‖θ - θStar‖ := by
    calc
      ‖P e (Q θStar) - P e (Q θ)‖
        ≤ L * ‖Q θStar - Q θ‖ := hP (Q θStar) (Q θ)
      _ ≤ L * (ρ * ‖θStar - θ‖) := mul_le_mul_of_nonneg_left (hQ θStar θ) hL0
      _ = (ρ * L) * ‖θ - θStar‖ := by rw [norm_sub_rev]; ring
  calc
    ‖Q (P e θ) - P e (Q θ)‖
      = ‖((Q (P e θ) - Q (P e θStar)) + (Q (P e θStar) - θStar)) +
          ((θStar - P e θStar) + (P e (Q θStar) - P e (Q θ)))‖ := by rw [hdecomp]
    _ ≤ ‖(Q (P e θ) - Q (P e θStar)) + (Q (P e θStar) - θStar)‖ +
          ‖(θStar - P e θStar) + (P e (Q θStar) - P e (Q θ))‖ := norm_add_le _ _
    _ ≤ (‖Q (P e θ) - Q (P e θStar)‖ + ‖Q (P e θStar) - θStar‖) +
          (‖θStar - P e θStar‖ + ‖P e (Q θStar) - P e (Q θ)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ ((ρ * L) * ‖θ - θStar‖ + ρ * ‖P e θStar - θStar‖) +
          (‖P e θStar - θStar‖ + (ρ * L) * ‖θ - θStar‖) := by
        rw [h3]
        exact add_le_add (add_le_add h1 h2) (add_le_add le_rfl h4)
    _ = 2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * ‖P e θStar - θStar‖ := by ring

private lemma integrable_norm_sub_of_step {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) ℙ)
    (hW_int : ∀ t, Integrable (fun ω ↦ ‖P (e t ω) θStar - θStar‖) ℙ)
    (hθ_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ θ t ω) ℙ) (t : ℕ) :
    Integrable (fun ω ↦ ‖θ t ω - θStar‖) ℙ := by
  induction t with
  | zero => exact hθ0
  | succ t ih =>
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖θ (t + 1) ω - θStar‖) ℙ :=
      ((hθ_meas (t + 1)).sub aestronglyMeasurable_const).norm
    have hdom : Integrable
        (fun ω ↦ (ρ * L) * ‖θ t ω - θStar‖ + ρ * ‖P (e t ω) θStar - θStar‖) ℙ :=
      (ih.const_mul (ρ * L)).add ((hW_int t).const_mul ρ)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hstep t ω]
    exact norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e t ω)) (θ t ω)

/-- Trajectory expectation contraction bound:
`∫ ω, ‖θ t ω - θStar‖ ∂ℙ ≤ γ ^ t * (∫ ω, ‖θ 0 ω - θStar‖ ∂ℙ) + ρ * σ * ((1 - γ ^ t) / (1 - γ))`
where `γ = ρ * L < 1`. -/
theorem contraction_expectation_trajectory {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) ℙ)
    (hW_int : ∀ t, Integrable (fun ω ↦ ‖P (e t ω) θStar - θStar‖) ℙ)
    (hW_exp : ∀ t, ∫ ω, ‖P (e t ω) θStar - θStar‖ ∂ℙ ≤ σ)
    (hθ_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ θ t ω) ℙ) (t : ℕ) :
    ∫ ω, ‖θ t ω - θStar‖ ∂ℙ ≤
      (ρ * L) ^ t * (∫ ω, ‖θ 0 ω - θStar‖ ∂ℙ) +
        ρ * σ * ((1 - (ρ * L) ^ t) / (1 - ρ * L)) := by
  have hint : ∀ s, Integrable (fun ω ↦ ‖θ s ω - θStar‖) ℙ :=
    integrable_norm_sub_of_step ℙ Q P hQ_fix hρ0 hQ hP θ e hstep hθ0 hW_int hθ_meas
  have hγ0 : 0 ≤ ρ * L := mul_nonneg hρ0 hL0
  have h1γ_ne : 1 - ρ * L ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep_int : ∫ ω, ‖θ (t + 1) ω - θStar‖ ∂ℙ ≤
        (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + ρ * σ := by
      have hdom : Integrable
          (fun ω ↦ (ρ * L) * ‖θ t ω - θStar‖ + ρ * ‖P (e t ω) θStar - θStar‖) ℙ :=
        ((hint t).const_mul (ρ * L)).add ((hW_int t).const_mul ρ)
      calc
        ∫ ω, ‖θ (t + 1) ω - θStar‖ ∂ℙ
          ≤ ∫ ω, ((ρ * L) * ‖θ t ω - θStar‖ + ρ * ‖P (e t ω) θStar - θStar‖) ∂ℙ := by
            refine integral_mono (hint (t + 1)) hdom fun ω ↦ ?_
            rw [hstep t ω]
            exact norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e t ω)) (θ t ω)
        _ = (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) +
              ρ * (∫ ω, ‖P (e t ω) θStar - θStar‖ ∂ℙ) := by
            rw [integral_add ((hint t).const_mul (ρ * L)) ((hW_int t).const_mul ρ),
              integral_const_mul, integral_const_mul]
        _ ≤ (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + ρ * σ := by
            gcongr
            exact hW_exp t
    calc
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ∂ℙ
        ≤ (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + ρ * σ := hstep_int
      _ ≤ (ρ * L) * ((ρ * L) ^ t * (∫ ω, ‖θ 0 ω - θStar‖ ∂ℙ) +
            ρ * σ * ((1 - (ρ * L) ^ t) / (1 - ρ * L))) + ρ * σ := by
          gcongr
      _ = (ρ * L) ^ (t + 1) * (∫ ω, ‖θ 0 ω - θStar‖ ∂ℙ) +
            ρ * σ * ((1 - (ρ * L) ^ (t + 1)) / (1 - ρ * L)) := by
          field_simp
          ring

/-- Expected order-gap upper bound at step `t`:
`∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ ≤ 2 * (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + (1 + ρ) * σ`.
-/
theorem contraction_expectation_orderGap {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) ℙ)
    (hW_int : ∀ s, Integrable (fun ω ↦ ‖P (e s ω) θStar - θStar‖) ℙ)
    (hW_exp : ∀ s, ∫ ω, ‖P (e s ω) θStar - θStar‖ ∂ℙ ≤ σ)
    (hθ_meas : ∀ s, AEStronglyMeasurable (fun ω ↦ θ s ω) ℙ) (t : ℕ)
    (hogap_meas : AEStronglyMeasurable (fun ω ↦ orderGap Q P (θ t ω) (e t ω)) ℙ) :
    ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ ≤
      2 * (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + (1 + ρ) * σ := by
  have hint_t : Integrable (fun ω ↦ ‖θ t ω - θStar‖) ℙ :=
    integrable_norm_sub_of_step ℙ Q P hQ_fix hρ0 hQ hP θ e hstep hθ0 hW_int hθ_meas t
  have hdom : Integrable
      (fun ω ↦ 2 * (ρ * L) * ‖θ t ω - θStar‖ + (1 + ρ) * ‖P (e t ω) θStar - θStar‖) ℙ :=
    (hint_t.const_mul (2 * (ρ * L))).add ((hW_int t).const_mul (1 + ρ))
  have hogap_int : Integrable (fun ω ↦ orderGap Q P (θ t ω) (e t ω)) ℙ := by
    refine hdom.mono' hogap_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (orderGap_nonneg _ _ _ _)]
    exact orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP (e t ω)) (θ t ω)
  have h1ρ : 0 ≤ 1 + ρ := add_nonneg zero_le_one hρ0
  calc
    ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ
      ≤ ∫ ω, (2 * (ρ * L) * ‖θ t ω - θStar‖ + (1 + ρ) * ‖P (e t ω) θStar - θStar‖) ∂ℙ :=
        integral_mono hogap_int hdom fun ω ↦
          orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP (e t ω)) (θ t ω)
    _ = 2 * (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) +
          (1 + ρ) * (∫ ω, ‖P (e t ω) θStar - θStar‖ ∂ℙ) := by
        rw [integral_add (hint_t.const_mul (2 * (ρ * L))) ((hW_int t).const_mul (1 + ρ)),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + (1 + ρ) * σ := by
        gcongr
        exact hW_exp t

private lemma integrable_and_integral_comp_of_map {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {ℙ : Measure Ω} {μE : Measure E}
    {f : E → ℝ} (hf_int : Integrable f μE) {g : Ω → E}
    (hg_meas : AEMeasurable g ℙ) (hg_law : Measure.map g ℙ = μE) :
    Integrable (fun ω ↦ f (g ω)) ℙ ∧ ∫ ω, f (g ω) ∂ℙ = ∫ e', f e' ∂μE := by
  have hf_map : Integrable f (Measure.map g ℙ) := hg_law ▸ hf_int
  refine ⟨(integrable_map_measure hf_map.aestronglyMeasurable hg_meas).mp hf_map, ?_⟩
  rw [← integral_map hg_meas hf_map.aestronglyMeasurable, hg_law]

/-- I.i.d. specialization of `contraction_expectation_trajectory` when all events `e t` share
marginal law `μE`. -/
theorem contraction_expectation_trajectory_iid {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (ℙ : Measure Ω)
    (μE : Measure E) (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (he_meas : ∀ t, AEMeasurable (e t) ℙ)
    (he_law : ∀ t, Measure.map (e t) ℙ = μE)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) ℙ)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ σ)
    (hθ_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ θ t ω) ℙ) (t : ℕ) :
    ∫ ω, ‖θ t ω - θStar‖ ∂ℙ ≤
      (ρ * L) ^ t * (∫ ω, ‖θ 0 ω - θStar‖ ∂ℙ) +
        ρ * σ * ((1 - (ρ * L) ^ t) / (1 - ρ * L)) := by
  have hW_t : ∀ s, Integrable (fun ω ↦ ‖P (e s ω) θStar - θStar‖) ℙ ∧
      ∫ ω, ‖P (e s ω) θStar - θStar‖ ∂ℙ = ∫ e', ‖P e' θStar - θStar‖ ∂μE :=
    fun s ↦ integrable_and_integral_comp_of_map hW_int (he_meas s) (he_law s)
  exact contraction_expectation_trajectory ℙ Q P hQ_fix hρ0 hL0 hγ1 hQ hP θ e hstep hθ0
    (fun s ↦ (hW_t s).1) (fun s ↦ (hW_t s).2 ▸ hW_exp) hθ_meas t

/-- I.i.d. specialization of `contraction_expectation_orderGap` when all events `e t` share
marginal law `μE`. -/
theorem contraction_expectation_orderGap_iid {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] [MeasurableSpace Ω] (ℙ : Measure Ω)
    (μE : Measure E) (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (he_meas : ∀ t, AEMeasurable (e t) ℙ)
    (he_law : ∀ t, Measure.map (e t) ℙ = μE)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) ℙ)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ σ)
    (hθ_meas : ∀ s, AEStronglyMeasurable (fun ω ↦ θ s ω) ℙ) (t : ℕ)
    (hogap_meas : AEStronglyMeasurable (fun ω ↦ orderGap Q P (θ t ω) (e t ω)) ℙ) :
    ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ ≤
      2 * (ρ * L) * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + (1 + ρ) * σ := by
  have hW_t : ∀ s, Integrable (fun ω ↦ ‖P (e s ω) θStar - θStar‖) ℙ ∧
      ∫ ω, ‖P (e s ω) θStar - θStar‖ ∂ℙ = ∫ e', ‖P e' θStar - θStar‖ ∂μE :=
    fun s ↦ integrable_and_integral_comp_of_map hW_int (he_meas s) (he_law s)
  exact contraction_expectation_orderGap ℙ Q P hQ_fix hρ0 hL0 hQ hP θ e hstep hθ0
    (fun s ↦ (hW_t s).1) (fun s ↦ (hW_t s).2 ▸ hW_exp) hθ_meas t hogap_meas

/-- Almost-sure geometric decay of trajectory distance and order-gap in the noiseless regime
(`σ = 0`). -/
theorem contraction_as_noiseless {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hW_int : ∀ t, Integrable (fun ω ↦ ‖P (e t ω) θStar - θStar‖) ℙ)
    (hW_exp : ∀ t, ∫ ω, ‖P (e t ω) θStar - θStar‖ ∂ℙ ≤ 0) :
    ∀ᵐ ω ∂ℙ, ∀ t,
      ‖θ t ω - θStar‖ ≤ (ρ * L) ^ t * ‖θ 0 ω - θStar‖ ∧
        orderGap Q P (θ t ω) (e t ω) ≤ 2 * (ρ * L) ^ (t + 1) * ‖θ 0 ω - θStar‖ := by
  have hW_ae : ∀ t, ∀ᵐ ω ∂ℙ, ‖P (e t ω) θStar - θStar‖ = 0 := by
    intro t
    have hzero : ∫ ω, ‖P (e t ω) θStar - θStar‖ ∂ℙ = 0 :=
      le_antisymm (hW_exp t) (integral_nonneg fun _ ↦ norm_nonneg _)
    exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) (hW_int t)).mp hzero
  filter_upwards [ae_all_iff.mpr hW_ae] with ω hω
  have hγ0 : 0 ≤ ρ * L := mul_nonneg hρ0 hL0
  have hdist : ∀ t, ‖θ t ω - θStar‖ ≤ (ρ * L) ^ t * ‖θ 0 ω - θStar‖ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        ‖θ (t + 1) ω - θStar‖
          = ‖Q (P (e t ω) (θ t ω)) - θStar‖ := by rw [hstep t ω]
        _ ≤ (ρ * L) * ‖θ t ω - θStar‖ + ρ * ‖P (e t ω) θStar - θStar‖ :=
            norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e t ω)) (θ t ω)
        _ = (ρ * L) * ‖θ t ω - θStar‖ := by rw [hω t, mul_zero, add_zero]
        _ ≤ (ρ * L) * ((ρ * L) ^ t * ‖θ 0 ω - θStar‖) :=
            mul_le_mul_of_nonneg_left ih hγ0
        _ = (ρ * L) ^ (t + 1) * ‖θ 0 ω - θStar‖ := by ring
  intro t
  refine ⟨hdist t, ?_⟩
  calc
    orderGap Q P (θ t ω) (e t ω)
      ≤ 2 * (ρ * L) * ‖θ t ω - θStar‖ + (1 + ρ) * ‖P (e t ω) θStar - θStar‖ :=
        orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP (e t ω)) (θ t ω)
    _ = 2 * (ρ * L) * ‖θ t ω - θStar‖ := by rw [hω t, mul_zero, add_zero]
    _ ≤ 2 * (ρ * L) * ((ρ * L) ^ t * ‖θ 0 ω - θStar‖) :=
        mul_le_mul_of_nonneg_left (hdist t) (by positivity)
    _ = 2 * (ρ * L) ^ (t + 1) * ‖θ 0 ω - θStar‖ := by ring

/-- Deterministic transient time `T₀(r)` after which any trajectory with initial distance `R₀`
and a.s. equilibrium residual `≤ M` remains within `r > ρ * M / (1 - γ)` of `θStar`. -/
noncomputable def containmentTime (R₀ r ρ M γ : ℝ) : ℕ :=
  if R₀ ≤ r - ρ * M / (1 - γ) then 0
  else if γ = 0 then 1
  else Nat.ceil (Real.log (R₀ / (r - ρ * M / (1 - γ))) / Real.log (1 / γ))

/-- Definitional unfolding of `containmentTime`. -/
theorem containmentTime_def (R₀ r ρ M γ : ℝ) :
    containmentTime R₀ r ρ M γ =
      if R₀ ≤ r - ρ * M / (1 - γ) then 0
      else if γ = 0 then 1
      else Nat.ceil (Real.log (R₀ / (r - ρ * M / (1 - γ))) / Real.log (1 / γ)) :=
  rfl

/-- `containmentTime` vanishes when `R₀ ≤ r - ρ * M / (1 - γ)`. -/
theorem containmentTime_of_le {R₀ r ρ M γ : ℝ} (h : R₀ ≤ r - ρ * M / (1 - γ)) :
    containmentTime R₀ r ρ M γ = 0 := by
  rw [containmentTime_def]
  split_ifs
  rfl

/-- Explicit logarithmic ceiling formula for `containmentTime` when `0 < γ` and
`r - ρ * M / (1 - γ) < R₀`. -/
theorem containmentTime_eq_ceil {R₀ r ρ M γ : ℝ} (hγ0 : 0 < γ)
    (hR : r - ρ * M / (1 - γ) < R₀) :
    containmentTime R₀ r ρ M γ =
      Nat.ceil (Real.log (R₀ / (r - ρ * M / (1 - γ))) / Real.log (1 / γ)) := by
  rw [containmentTime_def]
  split_ifs <;> [linarith; linarith; rfl]

/-- Trajectory containment under bounded noise: if `θ 0 ω = θ₀` and
`‖P (e t ω) θStar - θStar‖ ≤ M` a.s. for all `t`, then for any `r > ρ * M / (1 - ρ * L)`,
almost surely `‖θ t ω - θStar‖ ≤ r` for all `t ≥ containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L)`. -/
theorem trajectory_containment {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L M r : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E) (θ₀ : X)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ0 : ∀ ω, θ 0 ω = θ₀)
    (hW_bound : ∀ t, ∀ᵐ ω ∂ℙ, ‖P (e t ω) θStar - θStar‖ ≤ M)
    (hr : ρ * M / (1 - ρ * L) < r) :
    ∀ᵐ ω ∂ℙ, ∀ t ≥ containmentTime ‖θ₀ - θStar‖ r ρ M (ρ * L),
      ‖θ t ω - θStar‖ ≤ r := by
  have hM0 : 0 ≤ M := by
    obtain ⟨ω, hω⟩ := (hW_bound 0).exists
    exact (norm_nonneg _).trans hω
  set γ : ℝ := ρ * L
  set R₀ : ℝ := ‖θ₀ - θStar‖
  set δ : ℝ := r - ρ * M / (1 - γ)
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hδ0 : 0 < δ := sub_pos.mpr hr
  have hgeom_decay : ∀ t ≥ containmentTime R₀ r ρ M γ, γ ^ t * R₀ ≤ δ := by
    intro t ht
    by_cases hR0_le : R₀ ≤ δ
    · rw [containmentTime_of_le hR0_le] at ht
      have hpow_le : γ ^ t ≤ 1 := pow_le_one₀ hγ0 hγ1.le
      calc
        γ ^ t * R₀ ≤ 1 * R₀ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = R₀ := one_mul R₀
        _ ≤ δ := hR0_le
    · have hR0_gt : δ < R₀ := lt_of_not_ge hR0_le
      by_cases hγ_eq : γ = 0
      · have ht1 : 1 ≤ t := by
          have hR0_gt0 : r - ρ * M < R₀ := by simpa [δ, hγ_eq] using hR0_gt
          rw [containmentTime_def, hγ_eq] at ht
          simp only [sub_zero, div_one] at ht
          split_ifs at ht
          · linarith
          · exact ht
        have hpow0 : γ ^ t = 0 := by rw [hγ_eq, zero_pow (by omega)]
        rw [hpow0, zero_mul]
        exact hδ0.le
      · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγ_eq)
        rw [containmentTime_eq_ceil hγ_pos hR0_gt] at ht
        have hR0_pos : 0 < R₀ := hδ0.trans hR0_gt
        have hlog_γ_pos : 0 < Real.log (1 / γ) := Real.log_pos (one_lt_one_div hγ_pos hγ1)
        have hlog_le : Real.log (R₀ / δ) ≤ (t : ℝ) * Real.log (1 / γ) :=
          (div_le_iff₀ hlog_γ_pos).mp (Nat.ceil_le.mp ht)
        have hlog_pow : Real.log (γ ^ t * R₀) ≤ Real.log δ := by
          rw [Real.log_mul (pow_pos hγ_pos t).ne' hR0_pos.ne', Real.log_pow]
          rw [Real.log_div hR0_pos.ne' hδ0.ne', one_div, Real.log_inv] at hlog_le
          linarith
        exact (Real.log_le_log_iff (mul_pos (pow_pos hγ_pos t) hR0_pos) hδ0).mp hlog_pow
  filter_upwards [ae_all_iff.mpr hW_bound] with ω hω
  have hpath : ∀ t, ‖θ t ω - θStar‖ ≤ γ ^ t * R₀ + ρ * M * ((1 - γ ^ t) / (1 - γ)) := by
    intro t
    induction t with
    | zero => simp [R₀, hθ0 ω]
    | succ t ih =>
      have h1γ_ne : 1 - γ ≠ 0 := h1γ.ne'
      calc
        ‖θ (t + 1) ω - θStar‖
          = ‖Q (P (e t ω) (θ t ω)) - θStar‖ := by rw [hstep t ω]
        _ ≤ γ * ‖θ t ω - θStar‖ + ρ * ‖P (e t ω) θStar - θStar‖ :=
            norm_opMechStep_sub_le Q P hQ_fix hρ0 hQ (hP (e t ω)) (θ t ω)
        _ ≤ γ * (γ ^ t * R₀ + ρ * M * ((1 - γ ^ t) / (1 - γ))) + ρ * M :=
            add_le_add (mul_le_mul_of_nonneg_left ih hγ0)
              (mul_le_mul_of_nonneg_left (hω t) hρ0)
        _ = γ ^ (t + 1) * R₀ + ρ * M * ((1 - γ ^ (t + 1)) / (1 - γ)) := by
            field_simp
            ring
  intro t ht
  have hfrac : (1 - γ ^ t) / (1 - γ) ≤ 1 / (1 - γ) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hγ0 t)) h1γ.le
  calc
    ‖θ t ω - θStar‖
      ≤ γ ^ t * R₀ + ρ * M * ((1 - γ ^ t) / (1 - γ)) := hpath t
    _ ≤ γ ^ t * R₀ + ρ * M * (1 / (1 - γ)) := by gcongr
    _ = γ ^ t * R₀ + ρ * M / (1 - γ) := by rw [mul_one_div]
    _ ≤ δ + ρ * M / (1 - γ) := by gcongr; exact hgeom_decay t ht
    _ = r := sub_add_cancel r (ρ * M / (1 - γ))

end TheoryContraction

/-! ### Section 4.5: Operational Lower Bound -/

section TheoryLowerBound

/-- Operational distance lower bound: any excess expected order-gap above `(1 + ρ) * σ` forces
`‖θ - θStar‖ ≥ max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ) / (2 * ρ * L)`. -/
theorem suboptimality_lower_bound_dist {X E : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ σ)
    (θ : X) (hogap_meas : AEStronglyMeasurable (fun e' ↦ orderGap Q P θ e') μE) :
    max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ) / (2 * ρ * L) ≤ ‖θ - θStar‖ := by
  have hdom : Integrable
      (fun e' ↦ 2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * ‖P e' θStar - θStar‖) μE :=
    (integrable_const _).add (hW_int.const_mul (1 + ρ))
  have hogap_int : Integrable (fun e' ↦ orderGap Q P θ e') μE := by
    refine hdom.mono' hogap_meas (Filter.Eventually.of_forall fun e' ↦ ?_)
    rw [Real.norm_of_nonneg (orderGap_nonneg _ _ _ _)]
    exact orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP e') θ
  have h1ρ : 0 ≤ 1 + ρ := add_nonneg zero_le_one hρ0
  have hexp : ∫ e', orderGap Q P θ e' ∂μE ≤
      2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * σ := by
    calc
      ∫ e', orderGap Q P θ e' ∂μE
        ≤ ∫ e', (2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * ‖P e' θStar - θStar‖) ∂μE :=
          integral_mono hogap_int hdom fun e' ↦
            orderGap_le_two_mul_gamma_mul_norm_add Q P hQ_fix hρ0 hL0 hQ (hP e') θ
      _ = (∫ _ : E, 2 * (ρ * L) * ‖θ - θStar‖ ∂μE) +
            (1 + ρ) * (∫ e', ‖P e' θStar - θStar‖ ∂μE) := by
          rw [integral_add (integrable_const _) (hW_int.const_mul (1 + ρ)),
            integral_const_mul, integral_const_mul]
      _ = 2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * (∫ e', ‖P e' θStar - θStar‖ ∂μE) := by
          simp
      _ ≤ 2 * (ρ * L) * ‖θ - θStar‖ + (1 + ρ) * σ := by
          gcongr
  have h2γ_pos : 0 < 2 * ρ * L := by
    rw [mul_assoc]
    exact mul_pos two_pos hγ_pos
  rw [div_le_iff₀ h2γ_pos]
  refine max_le (by positivity) ?_
  linarith

/-- Operational excess-loss lower bound under a quadratic growth condition
`ℓ (π θ) - ℓ (π θStar) ≥ (mQG / 2) * ‖θ - θStar‖ ^ 2`. -/
theorem suboptimality_lower_bound_qg {X Z E : Type*} [NormedAddCommGroup X]
    [MeasurableSpace E] (μE : Measure E) [IsProbabilityMeasure μE]
    (Q : X → X) (P : E → X → X) (π : X → Z) (ℓ : Z → ℝ) {θStar : X}
    (hQ_fix : Q θStar = θStar) {ρ L σ mQG : ℝ}
    (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ_pos : 0 < ρ * L) (hmQG : 0 ≤ mQG)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hW_int : Integrable (fun e' ↦ ‖P e' θStar - θStar‖) μE)
    (hW_exp : ∫ e', ‖P e' θStar - θStar‖ ∂μE ≤ σ)
    (θ : X) (hogap_meas : AEStronglyMeasurable (fun e' ↦ orderGap Q P θ e') μE)
    (hqg : ℓ (π θ) - ℓ (π θStar) ≥ (mQG / 2) * ‖θ - θStar‖ ^ 2) :
    ℓ (π θ) - ℓ (π θStar) ≥
      mQG / (8 * ρ ^ 2 * L ^ 2) *
        (max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ)) ^ 2 := by
  have hdist := suboptimality_lower_bound_dist μE Q P hQ_fix hρ0 hL0 hγ_pos hQ hP
    hW_int hW_exp θ hogap_meas
  have hnonneg : 0 ≤ max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ) / (2 * ρ * L) :=
    div_nonneg (le_max_left _ _) (by positivity)
  have hsq : (max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ) / (2 * ρ * L)) ^ 2 ≤
      ‖θ - θStar‖ ^ 2 :=
    pow_le_pow_left₀ hnonneg hdist 2
  have hmQG2 : 0 ≤ mQG / 2 := by positivity
  calc
    mQG / (8 * ρ ^ 2 * L ^ 2) * (max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ)) ^ 2
      = (mQG / 2) * (max 0 ((∫ e', orderGap Q P θ e' ∂μE) - (1 + ρ) * σ) / (2 * ρ * L)) ^ 2 := by
        ring
    _ ≤ (mQG / 2) * ‖θ - θStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hmQG2
    _ ≤ ℓ (π θ) - ℓ (π θStar) := hqg

end TheoryLowerBound

/-! ### Section 4.6: The Noise Floor -/

section TheoryNoiseFloor

/-- Asymptotic expected order-gap noise floor
`ε⋆ = (1 + ρ) * σ + 2 * (ρ * L) * ρ * σ / (1 - ρ * L)`. -/
noncomputable def noiseFloor (ρ L σ : ℝ) : ℝ :=
  (1 + ρ) * σ + 2 * (ρ * L) * ρ * σ / (1 - ρ * L)

/-- Definitional unfolding of `noiseFloor`. -/
theorem noiseFloor_def (ρ L σ : ℝ) :
    noiseFloor ρ L σ = (1 + ρ) * σ + 2 * (ρ * L) * ρ * σ / (1 - ρ * L) :=
  rfl

/-- Bounded-noise version of the order-gap noise floor
`ε⋆^(M) = (1 + ρ) * M + 2 * (ρ * L) * ρ * M / (1 - ρ * L)`. -/
noncomputable def boundedNoiseFloor (ρ L M : ℝ) : ℝ :=
  (1 + ρ) * M + 2 * (ρ * L) * ρ * M / (1 - ρ * L)

/-- Definitional unfolding of `boundedNoiseFloor`. -/
theorem boundedNoiseFloor_def (ρ L M : ℝ) :
    boundedNoiseFloor ρ L M = (1 + ρ) * M + 2 * (ρ * L) * ρ * M / (1 - ρ * L) :=
  rfl

/-- `boundedNoiseFloor ρ L M` coincides with `noiseFloor ρ L M`. -/
theorem boundedNoiseFloor_eq_noiseFloor (ρ L M : ℝ) :
    boundedNoiseFloor ρ L M = noiseFloor ρ L M :=
  rfl

/-- Asymptotic expected order-gap bound: under `0 ≤ ρ * L < 1`,
`Filter.limsup (fun t ↦ ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ) Filter.atTop ≤ noiseFloor ρ L σ`.
-/
theorem limsup_expected_orderGap_le_noiseFloor {X E Ω : Type*} [NormedAddCommGroup X]
    [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Q : X → X) (P : E → X → X) {θStar : X} (hQ_fix : Q θStar = θStar)
    {ρ L σ : ℝ} (hρ0 : 0 ≤ ρ) (hL0 : 0 ≤ L) (hγ1 : ρ * L < 1)
    (hQ : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖)
    (hP : ∀ e' θ₁ θ₂, ‖P e' θ₁ - P e' θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℕ → Ω → X) (e : ℕ → Ω → E)
    (hstep : ∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω)))
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω - θStar‖) ℙ)
    (hW_int : ∀ t, Integrable (fun ω ↦ ‖P (e t ω) θStar - θStar‖) ℙ)
    (hW_exp : ∀ t, ∫ ω, ‖P (e t ω) θStar - θStar‖ ∂ℙ ≤ σ)
    (hθ_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ θ t ω) ℙ)
    (hogap_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ orderGap Q P (θ t ω) (e t ω)) ℙ) :
    Filter.limsup (fun t ↦ ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ) Filter.atTop ≤
      noiseFloor ρ L σ := by
  set γ : ℝ := ρ * L
  set u₀ : ℝ := ∫ ω, ‖θ 0 ω - θStar‖ ∂ℙ
  set C : ℝ := 2 * γ * (u₀ - ρ * σ / (1 - γ))
  have hγ0 : 0 ≤ γ := mul_nonneg hρ0 hL0
  have h2γ : 0 ≤ 2 * γ := by positivity
  have h1γ_ne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have hbound : ∀ t, ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ ≤
      noiseFloor ρ L σ + C * γ ^ t := by
    intro t
    have hogap := contraction_expectation_orderGap ℙ Q P hQ_fix hρ0 hL0 hQ hP θ e hstep
      hθ0 hW_int hW_exp hθ_meas t (hogap_meas t)
    have htraj := contraction_expectation_trajectory ℙ Q P hQ_fix hρ0 hL0 hγ1 hQ hP θ e hstep
      hθ0 hW_int hW_exp hθ_meas t
    calc
      ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ
        ≤ 2 * γ * (∫ ω, ‖θ t ω - θStar‖ ∂ℙ) + (1 + ρ) * σ := hogap
      _ ≤ 2 * γ * (γ ^ t * u₀ + ρ * σ * ((1 - γ ^ t) / (1 - γ))) + (1 + ρ) * σ := by
          gcongr
      _ = noiseFloor ρ L σ + C * γ ^ t := by
          rw [noiseFloor_def]
          dsimp only [γ, C]
          field_simp
          ring
  have htend : Tendsto (fun t : ℕ ↦ noiseFloor ρ L σ + C * γ ^ t) atTop
      (𝓝 (noiseFloor ρ L σ)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := noiseFloor ρ L σ)).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul C)
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t ↦ ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ) :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall fun _ ↦ integral_nonneg fun _ ↦ orderGap_nonneg _ _ _ _)
  calc
    Filter.limsup (fun t ↦ ∫ ω, orderGap Q P (θ t ω) (e t ω) ∂ℙ) atTop
      ≤ Filter.limsup (fun t : ℕ ↦ noiseFloor ρ L σ + C * γ ^ t) atTop :=
        limsup_le_limsup (Eventually.of_forall hbound) hcobdd htend.isBoundedUnder_le
    _ = noiseFloor ρ L σ := htend.limsup_eq

end TheoryNoiseFloor

end Papers.arxiv_2605_09968
