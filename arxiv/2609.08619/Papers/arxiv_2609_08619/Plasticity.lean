module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08619.SpectralDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# White Matter Plasticity, State-Dependent Delays, and Connectome Synchrony

Formalizes Section V of Jolly, Nicks, Ruschel, Iskenderoglu, and Coombes,
"Phase oscillator networks with multiple and state-dependent delays: A framework for exploring
white matter plasticity in neurodynamics" (`arXiv:2609.08619v1`):

1. **State-dependent plasticity DDEs and FTC reduction**: the state-dependent phase network DDE
   with delays $\tau_{ij}(t) = d_{ij} / v_{ij}(t)$, the general integral plasticity rule, the
   firing-rate plasticity rule for
   $\mathcal{F}(\theta, \dot{\theta}) = \dot{\theta}$, and their FTC equivalence.
2. **Stationary speeds, plastic phase-locked states, and ring plasticity**: the coupled stationary
   speed and emergent-frequency system (`IsPlasticPhaseLockedState`), equivalence with
   constant-speed phase-locked trajectories ($\alpha \neq 0$), unique positive stationary speed
   $\overline{v}(v_0, \kappa, \Omega, d)$, ring circulant/symmetric inheritance, delay-suppression
   bound, and zero-baseline limit.
3. **State-dependent delay linearization and Schur-complement spectrum**: first-order delay and
   composite phase-shift derivatives, $\varepsilon$-derivatives of both nonlinear RHSs, complex
   exponential-mode equivalence with Eqs. (32)–(33), effective matrix $\mathcal{B}(z)$ (Eq. (34))
   and characteristic determinant $\mathcal{E}(z)$, recovery of fixed-delay `delayLaplacian` /
   `charDet` at $\kappa = 0$, phase-shift zero mode, Schur elimination equivalence (including
   zero-distance pairs $d_{ij} = 0$ such as diagonal entries of metric distance matrices), and
   non-vanishing plasticity denominator on $\{\mathrm{Re}(z) > -\alpha\}$.
4. **Connectome functional connectivity and shifted bi-harmonic coupling**: pairwise phase-locking
   value with symmetry, half-angle formula, $[0, 1]$ bounds, exact
   synchrony/anti-synchrony characterizations, shifted bi-harmonic coupling, and a 68-node
   connectome witness.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2609_08619`:
- `IsStateDepPhaseDDESolution`, `IsGeneralPlasticitySolution`, `IsFiringRatePlasticitySolution`,
  `isGeneralPlasticitySolution_iff_firingRate`
- `IsPlasticPhaseLockedState`, `plasticPhaseLocked_iff_coupledDDE`, `stationarySpeed`,
  `stationarySpeed_pos`, `le_stationarySpeed`, `stationarySpeed_eq`, `stationarySpeed_unique_iff`
- `stationarySpeed_circulant_of_uniform`, `stationarySpeed_symm_of_uniform`,
  `isPlasticPhaseLockedState_circulant_speed`, `inv_stationarySpeed_lt`,
  `strictAntiOn_inv_stationarySpeed_kappa`, `tendsto_stationarySpeed_zero_v0`,
  `tendsto_stationarySpeed_atTop_inv_v0`
- `hasDerivAt_delay_perturbation`, `hasDerivAt_stateDep_delayed_phase`,
  `hasDerivAt_perturbation_firingRatePlasticityRHS`, `hasDerivAt_perturbation_stateDepPhaseRHS`
- `plasticityDenom`, `plasticityClearedDenom`, `plasticityMatrix`,
  `plasticityMatrix_apply_eq_div_d`, `plasticityCharDet`, `plasticityMatrix_zero_kappa`,
  `plasticityCharDet_zero_kappa`, `plasticityMatrix_zero`, `plasticityMatrix_zero_mulVec_ones`,
  `plasticityCharDet_zero`, `plasticityCharDet_zero_of_isPlasticPhaseLockedState`,
  `expMode_plasticity_coupled_iff`, `coupledMode_div_d_iff_cleared`,
  `coupledMode_iff_mulVec_plasticityMatrix`,
  `exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero`,
  `plasticityDenom_ne_zero_of_re_gt_neg_alpha`, `plasticityDenom_ne_zero_of_re_nonneg`,
  `plasticityClearedDenom_ne_zero_of_re_gt_neg_alpha`,
  `plasticityClearedDenom_ne_zero_of_re_nonneg`
- `functionalConnectivity`, `functionalConnectivity_eq_one_iff`,
  `functionalConnectivity_eq_zero_iff`, `shiftedBiharmonic`, `shiftedBiharmonic_specialize`,
  `exists_plasticPhaseLockedState_witness`

## Source correspondence

Corresponds to `ChaosPaperPhaseDelays.tex`, Section V (declarations in `Papers.arxiv_2609_08619`):
- Eqs. (28)–(29) (`ChaosPaperPhaseDelays.tex:567–575`): `IsGeneralPlasticitySolution`,
  `IsFiringRatePlasticitySolution`, `isGeneralPlasticitySolution_iff_firingRate`.
- Section V.A (Eqs. (30)–(31)): `IsPlasticPhaseLockedState`, `plasticPhaseLocked_iff_coupledDDE`,
  `stationarySpeed`, `stationarySpeed_unique_iff`, `inv_stationarySpeed_lt`,
  `tendsto_stationarySpeed_zero_v0`.
- Eqs. (32)–(34) (`ChaosPaperPhaseDelays.tex:593–605`): `hasDerivAt_delay_perturbation`,
  `hasDerivAt_stateDep_delayed_phase`, `plasticityDenom`, `plasticityClearedDenom`,
  `plasticityMatrix`, `plasticityMatrix_apply_eq_div_d`, `plasticityCharDet`,
  `coupledMode_iff_mulVec_plasticityMatrix`, `plasticityMatrix_zero`,
  `plasticityMatrix_zero_mulVec_ones`, `plasticityCharDet_zero`,
  `plasticityCharDet_zero_of_isPlasticPhaseLockedState`,
  `plasticityDenom_ne_zero_of_re_gt_neg_alpha`, `plasticityClearedDenom_ne_zero_of_re_gt_neg_alpha`.
- Section V.B (Eq. (35)): `functionalConnectivity`, `functionalConnectivity_eq_one_iff`,
  `functionalConnectivity_eq_zero_iff`, `shiftedBiharmonic`,
  `exists_plasticPhaseLockedState_witness`.

## Formalization Notes

- Section V.A writes $\overline{v}_{ij}(t)$ and $\overline{\tau}_{ij}(t)$ when introducing
  perturbations around a stationary state, whereas $\overline{v}_{ij}$ and $\overline{\tau}_{ij} =
  d_{ij}/\overline{v}_{ij}$ are time-independent stationary values.
- The quotients $\overline{v}_{ij}^2 / d_{ij}$ in Eq. (32) and the denominator of
  $\mathcal{B}_{ij}(\lambda)$ in Eq. (34) literally divide by $d_{ij}$; multiplying numerator and
  denominator through by $\alpha d_{ij}$ yields the cleared-denominator form used directly in
  `plasticityMatrix` (`plasticityClearedDenom`), which agrees identically with Eq. (34) whenever
  $\alpha, d_{ij}, \overline{v}_{ij} \neq 0$ and the denominator is nonzero
  (`plasticityMatrix_apply_eq_div_d`), while remaining free of division by $d_{ij}$ at zero-distance
  pairs $d_{ij} = 0$ (such as diagonal entries $d_{ii} = 0$ on metric distance matrices, where
  $\overline{\tau}_{ij} = 0$, $r_{ij} = 0$, and the plasticity feedback entry vanishes).
- The text introduces $v_{ij} > v_{ij}^0$ for positive myelination and relaxes this to
  $\overline{v}_{ij} - v_{ij}^0 \ge 0$ to include the unplastic or zero-frequency limit
  $\kappa \Omega d_{ij} = 0$.
-/

public section

namespace Papers.arxiv_2609_08619

open MeasureTheory Filter
open scoped Topology

/-! ### State-dependent plasticity DDEs and FTC reduction -/

section StateDepPlasticity

/-- Solution predicate for the state-dependent phase oscillator network DDE
$\dot{\theta}_i(t) = \omega + \sigma \sum_j W_{ij}
  H(\theta_j(t - d_{ij}/v_{ij}(t)) - \theta_i(t))$. -/
def IsStateDepPhaseDDESolution (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W d : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i : ι), HasDerivAt (fun r ↦ θ r i)
    (phaseNetworkRHS ω σ W H (θ t) (fun i' j' ↦ θ (t - d i' j' / v t i' j') j') i) t

theorem isStateDepPhaseDDESolution_def (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W d : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsStateDepPhaseDDESolution ω σ W d H θ v = (∀ (t : ℝ) (i : ι), HasDerivAt (fun r ↦ θ r i)
      (phaseNetworkRHS ω σ W H (θ t) (fun i' j' ↦ θ (t - d i' j' / v t i' j') j') i) t) := by rfl

@[simp]
theorem isStateDepPhaseDDESolution_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W d : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsStateDepPhaseDDESolution ω σ W d H θ v ↔ ∀ (t : ℝ) (i : ι), HasDerivAt (fun r ↦ θ r i)
      (phaseNetworkRHS ω σ W H (θ t) (fun i' j' ↦ θ (t - d i' j' / v t i' j') j') i) t := Iff.rfl

/-- For a time-independent speed matrix $\overline{v}$, the state-dependent phase DDE reduces to
`Papers.arxiv_2609_08619.IsPhaseNetworkDDESolution` with delays
$\tau_{ij} = d_{ij}/\overline{v}_{ij}$. -/
theorem isStateDepPhaseDDESolution_const_speed_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W d : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (vBar : ι → ι → ℝ) :
    IsStateDepPhaseDDESolution ω σ W d H θ (fun _ ↦ vBar) ↔
      IsPhaseNetworkDDESolution ω σ W (fun i j ↦ d i j / vBar i j) H θ := by
  rw [isStateDepPhaseDDESolution_iff, isPhaseNetworkDDESolution_iff]

/-- Uniform phase translations preserve solutions of the state-dependent phase DDE. -/
theorem isStateDepPhaseDDESolution_add_const_iff (ω σ : ℝ) {ι : Type*} [Fintype ι]
    (W d : ι → ι → ℝ) (H : ℝ → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) (c : ℝ) :
    IsStateDepPhaseDDESolution ω σ W d H (fun t i ↦ θ t i + c) v ↔
      IsStateDepPhaseDDESolution ω σ W d H θ v := by
  simp only [isStateDepPhaseDDESolution_iff, phaseNetworkRHS_add_const]
  exact ⟨fun h t i ↦ by simpa only [add_sub_cancel_right] using (h t i).sub_const c,
    fun h t i ↦ (h t i).add_const c⟩

/-- Solution predicate for the general integral white-matter plasticity rule
$\dot{v}_{ij}(t) = \alpha \bigl(v_{ij}^0 - v_{ij}(t) +
  \kappa \int_{t - d_{ij}/v_{ij}(t)}^t \mathcal{F}(\theta_j(s), \dot{\theta}_j(s))\,
  \mathrm{d}s\bigr)$. -/
def IsGeneralPlasticitySolution (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (F : ℝ → ℝ → ℝ) (θ θDot : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i j : ι), HasDerivAt (fun r ↦ v r i j)
    (α * (v₀ i j - v t i j + κ * ∫ s in (t - d i j / v t i j)..t, F (θ s j) (θDot s j))) t

theorem isGeneralPlasticitySolution_def (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (F : ℝ → ℝ → ℝ) (θ θDot : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsGeneralPlasticitySolution α κ v₀ d F θ θDot v = (∀ (t : ℝ) (i j : ι),
      HasDerivAt (fun r ↦ v r i j) (α * (v₀ i j - v t i j +
        κ * ∫ s in (t - d i j / v t i j)..t, F (θ s j) (θDot s j))) t) := by rfl

@[simp]
theorem isGeneralPlasticitySolution_iff (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (F : ℝ → ℝ → ℝ) (θ θDot : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsGeneralPlasticitySolution α κ v₀ d F θ θDot v ↔ ∀ (t : ℝ) (i j : ι),
      HasDerivAt (fun r ↦ v r i j) (α * (v₀ i j - v t i j +
        κ * ∫ s in (t - d i j / v t i j)..t, F (θ s j) (θDot s j))) t := Iff.rfl

private lemma hasDerivAt_mul_iff_div_alpha {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℝ) (r t : ℝ) :
    HasDerivAt f (α * r) t ↔ HasDerivAt (fun s ↦ (1 / α) * f s) r t := by
  constructor <;> intro h
  · exact (h.const_mul (1 / α)).congr_deriv (by field_simp [hα])
  · have heq : (fun s ↦ α * ((1 / α) * f s)) = f := funext fun s ↦ by field_simp [hα]
    rw [← heq]; exact h.const_mul α

/-- Equivalent $\alpha^{-1}\dot{v}_{ij}$ formulation of
`Papers.arxiv_2609_08619.IsGeneralPlasticitySolution` when $\alpha \neq 0$. -/
theorem isGeneralPlasticitySolution_iff_div_alpha {α : ℝ} (hα : α ≠ 0) (κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (F : ℝ → ℝ → ℝ) (θ θDot : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsGeneralPlasticitySolution α κ v₀ d F θ θDot v ↔
      ∀ (t : ℝ) (i j : ι), HasDerivAt (fun r ↦ (1 / α) * v r i j)
        (v₀ i j - v t i j + κ * ∫ s in (t - d i j / v t i j)..t, F (θ s j) (θDot s j)) t := by
  simp only [isGeneralPlasticitySolution_iff, hasDerivAt_mul_iff_div_alpha hα]

/-- Solution predicate for the firing-rate white-matter plasticity rule
$\dot{v}_{ij}(t) = \alpha \bigl(v_{ij}^0 - v_{ij}(t) +
  \kappa [\theta_j(t) - \theta_j(t - d_{ij}/v_{ij}(t))]\bigr)$. -/
def IsFiringRatePlasticitySolution (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i j : ι), HasDerivAt (fun r ↦ v r i j)
    (α * (v₀ i j - v t i j + κ * (θ t j - θ (t - d i j / v t i j) j))) t

theorem isFiringRatePlasticitySolution_def (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsFiringRatePlasticitySolution α κ v₀ d θ v = (∀ (t : ℝ) (i j : ι),
      HasDerivAt (fun r ↦ v r i j)
        (α * (v₀ i j - v t i j + κ * (θ t j - θ (t - d i j / v t i j) j))) t) := by rfl

@[simp]
theorem isFiringRatePlasticitySolution_iff (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsFiringRatePlasticitySolution α κ v₀ d θ v ↔ ∀ (t : ℝ) (i j : ι),
      HasDerivAt (fun r ↦ v r i j)
        (α * (v₀ i j - v t i j + κ * (θ t j - θ (t - d i j / v t i j) j))) t := Iff.rfl

/-- Equivalent $\alpha^{-1}\dot{v}_{ij}$ formulation of
`Papers.arxiv_2609_08619.IsFiringRatePlasticitySolution` when $\alpha \neq 0$. -/
theorem isFiringRatePlasticitySolution_iff_div_alpha {α : ℝ} (hα : α ≠ 0) (κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) :
    IsFiringRatePlasticitySolution α κ v₀ d θ v ↔
      ∀ (t : ℝ) (i j : ι), HasDerivAt (fun r ↦ (1 / α) * v r i j)
        (v₀ i j - v t i j + κ * (θ t j - θ (t - d i j / v t i j) j)) t := by
  simp only [isFiringRatePlasticitySolution_iff, hasDerivAt_mul_iff_div_alpha hα]

/-- Uniform phase translations preserve solutions of the firing-rate plasticity rule. -/
theorem isFiringRatePlasticitySolution_add_const_iff (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (θ : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ) (c : ℝ) :
    IsFiringRatePlasticitySolution α κ v₀ d (fun t i ↦ θ t i + c) v ↔
      IsFiringRatePlasticitySolution α κ v₀ d θ v := by
  simp only [isFiringRatePlasticitySolution_iff, add_sub_add_right_eq_sub]

/-- Exact Fundamental Theorem of Calculus reduction: when $\mathcal{F}(\theta, \dot{\theta}) =
\dot{\theta}$ and each $\theta_j$ is continuously differentiable with derivative $\dot{\theta}_j$,
`Papers.arxiv_2609_08619.IsGeneralPlasticitySolution` is equivalent to
`Papers.arxiv_2609_08619.IsFiringRatePlasticitySolution`. -/
theorem isGeneralPlasticitySolution_iff_firingRate (α κ : ℝ) {ι : Type*}
    (v₀ d : ι → ι → ℝ) (θ θDot : ℝ → ι → ℝ) (v : ℝ → ι → ι → ℝ)
    (hθ : ∀ (t : ℝ) (j : ι), HasDerivAt (fun s ↦ θ s j) (θDot t j) t)
    (hcont : ∀ j : ι, Continuous (fun s ↦ θDot s j)) :
    IsGeneralPlasticitySolution α κ v₀ d (fun _ y ↦ y) θ θDot v ↔
      IsFiringRatePlasticitySolution α κ v₀ d θ v := by
  have hint : ∀ (t : ℝ) (i j : ι),
      ∫ s in (t - d i j / v t i j)..t, θDot s j = θ t j - θ (t - d i j / v t i j) j :=
    fun t i j ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hθ s j) ((hcont j).intervalIntegrable _ _)
  simp only [isGeneralPlasticitySolution_iff, isFiringRatePlasticitySolution_iff, hint]

end StateDepPlasticity

/-! ### Stationary speeds, plastic phase-locked states, and ring plasticity -/

section StationarySpeeds

/-- Plastic phase-locked state $(\Omega, \phi, \overline{v})$ with positive stationary conduction
speeds $\overline{v}_{ij} > 0$ satisfying both the stationary conduction-speed equation
$\overline{v}_{ij} = v_{ij}^0 + \kappa \Omega d_{ij} / \overline{v}_{ij}$
and the emergent-frequency equation
$\Omega = \omega + \sigma \sum_j W_{ij} H(\phi_j - \phi_i - \Omega d_{ij} / \overline{v}_{ij})$.
-/
@[expose]
def IsPlasticPhaseLockedState (ω σ κ : ℝ) {ι : Type*} [Fintype ι]
    (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (vBar : ι → ι → ℝ) : Prop :=
  (∀ i j : ι, 0 < vBar i j) ∧
    (∀ i j : ι, vBar i j = v₀ i j + κ * Ω * d i j / vBar i j) ∧
    (∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * d i j / vBar i j))

theorem isPlasticPhaseLockedState_def (ω σ κ : ℝ) {ι : Type*} [Fintype ι]
    (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (vBar : ι → ι → ℝ) :
    IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar =
      ((∀ i j : ι, 0 < vBar i j) ∧
        (∀ i j : ι, vBar i j = v₀ i j + κ * Ω * d i j / vBar i j) ∧
        (∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * d i j / vBar i j))) := by rfl

@[simp]
theorem isPlasticPhaseLockedState_iff (ω σ κ : ℝ) {ι : Type*} [Fintype ι]
    (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (vBar : ι → ι → ℝ) :
    IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar ↔
      (∀ i j : ι, 0 < vBar i j) ∧
        (∀ i j : ι, vBar i j = v₀ i j + κ * Ω * d i j / vBar i j) ∧
        (∀ i : ι, Ω = ω + σ * ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * d i j / vBar i j)) := Iff.rfl

/-- `Papers.arxiv_2609_08619.IsPlasticPhaseLockedState` decomposes into positivity and the
stationary speed equation paired with `Papers.arxiv_2609_08619.IsPhaseLockedState` at delays
$d_{ij} / \overline{v}_{ij}$. -/
theorem isPlasticPhaseLockedState_iff_speed_and_isPhaseLockedState
    (ω σ κ : ℝ) {ι : Type*} [Fintype ι]
    (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (vBar : ι → ι → ℝ) :
    IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar ↔
      (∀ i j : ι, 0 < vBar i j) ∧
        (∀ i j : ι, vBar i j = v₀ i j + κ * Ω * d i j / vBar i j) ∧
        IsPhaseLockedState ω σ W (fun i j ↦ d i j / vBar i j) H Ω ϕ := by
  rw [isPlasticPhaseLockedState_iff, isPhaseLockedState_iff]; simp only [mul_div_assoc]

/-- Uniform phase translations preserve `Papers.arxiv_2609_08619.IsPlasticPhaseLockedState`. -/
theorem isPlasticPhaseLockedState_add_const_iff (ω σ κ : ℝ) {ι : Type*} [Fintype ι]
    (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (vBar : ι → ι → ℝ) (c : ℝ) :
    IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω (fun i ↦ ϕ i + c) vBar ↔
      IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar := by
  simp only [isPlasticPhaseLockedState_iff, add_sub_add_right_eq_sub]

/-- Subtracting a uniform constant preserves
`Papers.arxiv_2609_08619.IsPlasticPhaseLockedState`. -/
theorem isPlasticPhaseLockedState_sub_const_iff (ω σ κ : ℝ) {ι : Type*} [Fintype ι]
    (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (vBar : ι → ι → ℝ) (c : ℝ) :
    IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω (fun i ↦ ϕ i - c) vBar ↔
      IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar := by
  simp only [sub_eq_add_neg]
  exact isPlasticPhaseLockedState_add_const_iff ω σ κ W v₀ d H Ω ϕ vBar (-c)

/-- Reference-phase gauge normalization (fixing $\phi_{i_0} = 0$): given any plastic phase-locked
state $(\Omega, \phi, \overline{v})$ and any reference node $i_0$, there is a unique
constant-shift representative $\phi' = \phi + c$ satisfying $\phi'_{i_0} = 0$ and
`Papers.arxiv_2609_08619.IsPlasticPhaseLockedState`. -/
theorem existsUnique_refGauge_of_isPlasticPhaseLockedState
    {ω σ κ Ω : ℝ} {ι : Type*} [Fintype ι] {W v₀ d : ι → ι → ℝ} {H : ℝ → ℝ}
    {ϕ : ι → ℝ} {vBar : ι → ι → ℝ} (i₀ : ι)
    (hlock : IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar) :
    ∃! ϕ' : ι → ℝ,
      (∃ c : ℝ, ϕ' = fun i ↦ ϕ i + c) ∧ ϕ' i₀ = 0 ∧
        IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ' vBar := by
  refine ⟨fun i ↦ ϕ i - ϕ i₀, ⟨⟨-ϕ i₀, by funext i; rw [sub_eq_add_neg]⟩, sub_self _, ?_⟩, ?_⟩
  · exact (isPlasticPhaseLockedState_sub_const_iff ω σ κ W v₀ d H Ω ϕ vBar (ϕ i₀)).mpr hlock
  · rintro ψ ⟨⟨c, rfl⟩, h0, _⟩
    have hc : c = -ϕ i₀ := eq_neg_of_add_eq_zero_right h0
    funext i; rw [hc, sub_eq_add_neg]

/-- Exact coupled DDE equivalence: for $\alpha \neq 0$ and positive stationary speeds
$\overline{v}_{ij} > 0$, the constant-speed / phase-locked trajectory pair
$(\Omega t + \phi_i, \overline{v}_{ij})$ solves both the state-dependent phase DDE and the
firing-rate plasticity DDE if and only if $(\Omega, \phi, \overline{v})$ satisfies
`Papers.arxiv_2609_08619.IsPlasticPhaseLockedState`. -/
theorem plasticPhaseLocked_iff_coupledDDE (ω σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ : ℝ)
    {ι : Type*} [Fintype ι] (W v₀ d : ι → ι → ℝ) (H : ℝ → ℝ)
    (Ω : ℝ) (ϕ : ι → ℝ) {vBar : ι → ι → ℝ} (hvBar : ∀ i j : ι, 0 < vBar i j) :
    (IsStateDepPhaseDDESolution ω σ W d H (phaseLockedTrajectory Ω ϕ) (fun _ ↦ vBar) ∧
      IsFiringRatePlasticitySolution α κ v₀ d (phaseLockedTrajectory Ω ϕ) (fun _ ↦ vBar)) ↔
      IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar := by
  rw [isStateDepPhaseDDESolution_const_speed_iff,
    isPhaseNetworkDDESolution_phaseLockedTrajectory_iff,
    isPlasticPhaseLockedState_iff_speed_and_isPhaseLockedState]
  have hspeed : IsFiringRatePlasticitySolution α κ v₀ d (phaseLockedTrajectory Ω ϕ) (fun _ ↦ vBar) ↔
      ∀ i j : ι, vBar i j = v₀ i j + κ * Ω * d i j / vBar i j := by
    rw [isFiringRatePlasticitySolution_iff]
    have hdiff : ∀ (t : ℝ) (i j : ι),
        phaseLockedTrajectory Ω ϕ t j - phaseLockedTrajectory Ω ϕ (t - d i j / vBar i j) j =
          Ω * (d i j / vBar i j) := fun t i j ↦ by simp only [phaseLockedTrajectory_apply]; ring
    constructor
    · intro h i j
      have h0 := (hasDerivAt_const (0 : ℝ) (vBar i j)).unique (h 0 i j)
      rw [hdiff 0 i j] at h0
      have hz : v₀ i j - vBar i j + κ * (Ω * (d i j / vBar i j)) = 0 :=
        (mul_eq_zero.mp h0.symm).resolve_left hα
      linarith [show κ * (Ω * (d i j / vBar i j)) = κ * Ω * d i j / vBar i j by ring]
    · intro h t i j
      rw [hdiff t i j]
      have hsub : v₀ i j - vBar i j + κ * (Ω * (d i j / vBar i j)) = 0 := by
        linarith [h i j, show κ * (Ω * (d i j / vBar i j)) = κ * Ω * d i j / vBar i j by ring]
      rw [hsub, mul_zero]; exact hasDerivAt_const t (vBar i j)
  rw [hspeed]; exact ⟨fun ⟨hp, hs⟩ ↦ ⟨hvBar, hs, hp⟩, fun ⟨_, hs, hp⟩ ↦ ⟨hp, hs⟩⟩

/-- Closed-form positive stationary conduction speed
$\overline{v}(v_0, \kappa, \Omega, d) = \frac{1}{2}\bigl(v_0 + \sqrt{v_0^2 + 4\kappa\Omega d}\bigr)$
solving $\overline{v} = v_0 + \kappa \Omega d / \overline{v}$. -/
noncomputable def stationarySpeed (v₀ κ Ω d : ℝ) : ℝ :=
  (v₀ + Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d)) / 2

theorem stationarySpeed_def (v₀ κ Ω d : ℝ) :
    stationarySpeed v₀ κ Ω d = (v₀ + Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d)) / 2 := by rfl

private lemma sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- For $v_0 > 0$, `Papers.arxiv_2609_08619.stationarySpeed` is strictly positive. -/
theorem stationarySpeed_pos {v₀ : ℝ} (hv₀ : 0 < v₀) (κ Ω d : ℝ) :
    0 < stationarySpeed v₀ κ Ω d := by
  rw [stationarySpeed_def]
  linarith [Real.sqrt_nonneg (v₀ ^ 2 + 4 * κ * Ω * d)]

/-- Under $v_0 \ge 0$ and $\kappa \Omega d \ge 0$, $v_0 \le \overline{v}$. -/
theorem le_stationarySpeed {v₀ κ Ω d : ℝ} (hv₀ : 0 ≤ v₀) (hprod : 0 ≤ κ * Ω * d) :
    v₀ ≤ stationarySpeed v₀ κ Ω d := by
  rw [stationarySpeed_def]
  have hsqrt : v₀ ≤ Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d) :=
    (Real.sqrt_sq hv₀).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  linarith

/-- Under $v_0 \ge 0$ and $\kappa \Omega d > 0$, $v_0 < \overline{v}$. -/
theorem lt_stationarySpeed {v₀ κ Ω d : ℝ} (hv₀ : 0 ≤ v₀) (hprod : 0 < κ * Ω * d) :
    v₀ < stationarySpeed v₀ κ Ω d := by
  rw [stationarySpeed_def]
  have hsqrt : v₀ < Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d) :=
    (Real.sqrt_sq hv₀).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg v₀) (by linarith))
  linarith

/-- When $\kappa \Omega d = 0$ and $v_0 \ge 0$, `Papers.arxiv_2609_08619.stationarySpeed`
equals $v_0$. -/
theorem stationarySpeed_of_mul_eq_zero {v₀ κ Ω d : ℝ} (hv₀ : 0 ≤ v₀) (h0 : κ * Ω * d = 0) :
    stationarySpeed v₀ κ Ω d = v₀ := by
  rw [stationarySpeed_def, show 4 * κ * Ω * d = 0 by linarith, add_zero, Real.sqrt_sq hv₀]; ring

/-- For $v_0 > 0$ and $\kappa \Omega d \ge 0$,
`Papers.arxiv_2609_08619.stationarySpeed v₀ κ Ω d` solves
$v = v_0 + \kappa \Omega d / v$. -/
theorem stationarySpeed_eq {v₀ κ Ω d : ℝ} (hv₀ : 0 < v₀) (hprod : 0 ≤ κ * Ω * d) :
    stationarySpeed v₀ κ Ω d = v₀ + κ * Ω * d / stationarySpeed v₀ κ Ω d := by
  have hvne : stationarySpeed v₀ κ Ω d ≠ 0 := (stationarySpeed_pos hv₀ κ Ω d).ne'
  have hsub : stationarySpeed v₀ κ Ω d - v₀ = κ * Ω * d / stationarySpeed v₀ κ Ω d := by
    rw [eq_div_iff hvne, stationarySpeed_def]
    have hsq := Real.sq_sqrt (show 0 ≤ v₀ ^ 2 + 4 * κ * Ω * d by nlinarith)
    linarith [show ((v₀ + Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d)) / 2 - v₀) *
        ((v₀ + Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d)) / 2) =
      ((Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d)) ^ 2 - v₀ ^ 2) / 4 by ring]
  linarith

/-- Uniqueness of the positive stationary speed: for $v_0 > 0$ and $\kappa \Omega d \ge 0$,
$v > 0 \land v = v_0 + \kappa \Omega d / v$ iff $v = \overline{v}(v_0, \kappa, \Omega, d)$. -/
theorem stationarySpeed_unique_iff {v₀ κ Ω d v : ℝ} (hv₀ : 0 < v₀) (hprod : 0 ≤ κ * Ω * d) :
    (0 < v ∧ v = v₀ + κ * Ω * d / v) ↔ v = stationarySpeed v₀ κ Ω d := by
  refine ⟨?_, by rintro rfl; exact ⟨stationarySpeed_pos hv₀ κ Ω d, stationarySpeed_eq hv₀ hprod⟩⟩
  rintro ⟨hvpos, hveq⟩
  have hquad : v ^ 2 - v₀ * v - κ * Ω * d = 0 := by
    have hmul := congrArg (fun x ↦ x * v) hveq
    rw [add_mul, div_mul_cancel₀ _ hvpos.ne'] at hmul; linarith
  set S := Real.sqrt (v₀ ^ 2 + 4 * κ * Ω * d)
  have hSsq : S ^ 2 = v₀ ^ 2 + 4 * κ * Ω * d := Real.sq_sqrt (by nlinarith)
  have hSge : v₀ ≤ S := (Real.sqrt_sq hv₀.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hfact : (v - (v₀ + S) / 2) * (v - (v₀ - S) / 2) = 0 := by
    rw [show (v - (v₀ + S) / 2) * (v - (v₀ - S) / 2) = v ^ 2 - v₀ * v + (v₀ ^ 2 - S ^ 2) / 4 by
      ring, hSsq]; linarith
  rcases mul_eq_zero.mp hfact with h1 | h2
  · rw [sub_eq_zero.mp h1, stationarySpeed_def]
  · exact False.elim ((by linarith : 0 < v - (v₀ - S) / 2).ne' h2)

/-- Circulant inheritance for ring networks with uniform baseline speed $v_0$: if
$d_{ij} = d_0(j - i)$, then $\overline{v}_{ij} = \overline{v}(v_0, \kappa, \Omega, d_0(j - i))$.
-/
theorem stationarySpeed_circulant_of_uniform {ι : Type*} [Sub ι] (v₀ κ Ω : ℝ)
    {d : ι → ι → ℝ} {d₀ : ι → ℝ} (hd : ∀ i j : ι, d i j = d₀ (j - i)) (i j : ι) :
    stationarySpeed v₀ κ Ω (d i j) = stationarySpeed v₀ κ Ω (d₀ (j - i)) := by rw [hd i j]

/-- Cyclic index-shift invariance for circulant ring networks with uniform baseline speed $v_0$.
-/
theorem stationarySpeed_shift_invariant {ι : Type*} [AddCommGroup ι] (v₀ κ Ω : ℝ)
    {d : ι → ι → ℝ} {d₀ : ι → ℝ} (hd : ∀ i j : ι, d i j = d₀ (j - i)) (i j k : ι) :
    stationarySpeed v₀ κ Ω (d (i + k) (j + k)) = stationarySpeed v₀ κ Ω (d i j) := by
  rw [hd (i + k) (j + k), hd i j, add_sub_add_right_eq_sub]

/-- Symmetry inheritance: for uniform baseline speed $v_0$ and symmetric distance matrix
$d_{ij} = d_{ji}$, the stationary speed matrix is symmetric. -/
theorem stationarySpeed_symm_of_uniform {ι : Type*} (v₀ κ Ω : ℝ) {d : ι → ι → ℝ}
    (hd : ∀ i j : ι, d i j = d j i) (i j : ι) :
    stationarySpeed v₀ κ Ω (d i j) = stationarySpeed v₀ κ Ω (d j i) := by rw [hd i j]

/-- Any plastic phase-locked state on a circulant uniform-baseline ring network equals the
circulant stationary-speed formula. -/
theorem isPlasticPhaseLockedState_circulant_speed {ω σ κ v₀ Ω : ℝ} {ι : Type*} [Fintype ι] [Sub ι]
    {W d : ι → ι → ℝ} {d₀ : ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ} {vBar : ι → ι → ℝ}
    (hlock : IsPlasticPhaseLockedState ω σ κ W (fun _ _ ↦ v₀) d H Ω ϕ vBar)
    (hv₀ : 0 < v₀) (hκΩ : 0 ≤ κ * Ω) (hdnonneg : ∀ i j : ι, 0 ≤ d i j)
    (hd : ∀ i j : ι, d i j = d₀ (j - i)) :
    ∀ i j : ι, vBar i j = stationarySpeed v₀ κ Ω (d₀ (j - i)) := fun i j ↦ by
  have hv := (stationarySpeed_unique_iff hv₀ (mul_nonneg hκΩ (hdnonneg i j))).mp
    ⟨hlock.1 i j, hlock.2.1 i j⟩
  rwa [hd i j] at hv

/-- Any plastic phase-locked state on a symmetric-distance uniform-baseline network has symmetric
stationary speeds. -/
theorem isPlasticPhaseLockedState_symm_speed {ω σ κ v₀ Ω : ℝ} {ι : Type*} [Fintype ι]
    {W d : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ} {vBar : ι → ι → ℝ}
    (hlock : IsPlasticPhaseLockedState ω σ κ W (fun _ _ ↦ v₀) d H Ω ϕ vBar)
    (hv₀ : 0 < v₀) (hκΩ : 0 ≤ κ * Ω) (hdnonneg : ∀ i j : ι, 0 ≤ d i j)
    (hdsym : ∀ i j : ι, d i j = d j i) :
    ∀ i j : ι, vBar i j = vBar j i := fun i j ↦ by
  have h1 := (stationarySpeed_unique_iff hv₀ (mul_nonneg hκΩ (hdnonneg i j))).mp
    ⟨hlock.1 i j, hlock.2.1 i j⟩
  have h2 := (stationarySpeed_unique_iff hv₀ (mul_nonneg hκΩ (hdnonneg j i))).mp
    ⟨hlock.1 j i, hlock.2.1 j i⟩
  rw [h1, h2, hdsym i j]

/-- Strict lower bound $\sqrt{\kappa \Omega d} < \overline{v}(v_0, \kappa, \Omega, d)$ for
$v_0 > 0$. -/
theorem sqrt_lt_stationarySpeed {v₀ : ℝ} (hv₀ : 0 < v₀) (κ Ω d : ℝ) :
    Real.sqrt (κ * Ω * d) < stationarySpeed v₀ κ Ω d := by
  rw [stationarySpeed_def]
  have h4 := sqrt_four_mul (κ * Ω * d)
  have hlt := Real.sqrt_le_sqrt (show 4 * (κ * Ω * d) ≤ v₀ ^ 2 + 4 * κ * Ω * d by nlinarith)
  linarith

/-- Uniform delay-suppression bound: for $v_0 > 0$, $\kappa > 0$, $\Omega > 0$, and $d > 0$,
$\overline{v}^{-1} < (\kappa \Omega d)^{-1/2}$. -/
theorem inv_stationarySpeed_lt {v₀ κ Ω d : ℝ}
    (hv₀ : 0 < v₀) (hκ : 0 < κ) (hΩ : 0 < Ω) (hd : 0 < d) :
    (stationarySpeed v₀ κ Ω d)⁻¹ < (Real.sqrt (κ * Ω * d))⁻¹ :=
  inv_strictAnti₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos hκ hΩ) hd))
    (sqrt_lt_stationarySpeed hv₀ κ Ω d)

/-- Monotonicity of delay suppression: for $v_0 > 0$, $\Omega > 0$, and $d > 0$,
$\kappa \mapsto \overline{v}^{-1}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_inv_stationarySpeed_kappa {v₀ Ω d : ℝ}
    (hv₀ : 0 < v₀) (hΩ : 0 < Ω) (hd : 0 < d) :
    StrictAntiOn (fun κ ↦ (stationarySpeed v₀ κ Ω d)⁻¹) (Set.Ioi 0) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hlt
  have hΩd : 0 < Ω * d := mul_pos hΩ hd
  have hspeed : stationarySpeed v₀ κ₁ Ω d < stationarySpeed v₀ κ₂ Ω d := by
    rw [stationarySpeed_def, stationarySpeed_def]
    linarith [Real.sqrt_lt_sqrt (show 0 ≤ v₀ ^ 2 + 4 * κ₁ * Ω * d by nlinarith [le_of_lt hκ₁])
      (show v₀ ^ 2 + 4 * κ₁ * Ω * d < v₀ ^ 2 + 4 * κ₂ * Ω * d by nlinarith)]
  exact inv_strictAnti₀ (stationarySpeed_pos hv₀ κ₁ Ω d) hspeed

/-- Zero-baseline speed limit: as $v_0 \to 0^+$, $\overline{v}(v_0, \kappa, \Omega, d) \to
\sqrt{\kappa \Omega d}$. -/
theorem tendsto_stationarySpeed_zero_v0 (κ Ω d : ℝ) :
    Tendsto (fun v₀ ↦ stationarySpeed v₀ κ Ω d) (𝓝[>] 0) (𝓝 (Real.sqrt (κ * Ω * d))) := by
  have hcont : Continuous (fun v₀ : ℝ ↦ stationarySpeed v₀ κ Ω d) :=
    (continuous_id.add
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))).div_const 2
  have hat0 : stationarySpeed 0 κ Ω d = Real.sqrt (κ * Ω * d) := by
    rw [stationarySpeed_def, zero_add, sq, mul_zero, zero_add,
      show 4 * κ * Ω * d = 4 * (κ * Ω * d) by ring, sqrt_four_mul]; ring
  exact ((hat0 ▸ hcont.tendsto 0)).mono_left nhdsWithin_le_nhds

/-- Zero-baseline reciprocal limit: for $\kappa > 0$, $\Omega > 0$, and $d > 0$, as $v_0 \to 0^+$,
$\overline{v}(v_0, \kappa, \Omega, d)^{-1} \to (\kappa \Omega d)^{-1/2}$. -/
theorem tendsto_inv_stationarySpeed_zero_v0 {κ Ω d : ℝ} (hκ : 0 < κ) (hΩ : 0 < Ω) (hd : 0 < d) :
    Tendsto (fun v₀ ↦ (stationarySpeed v₀ κ Ω d)⁻¹)
      (𝓝[>] 0) (𝓝 (Real.sqrt (κ * Ω * d))⁻¹) :=
  (tendsto_stationarySpeed_zero_v0 κ Ω d).inv₀
    (Real.sqrt_pos.mpr (mul_pos (mul_pos hκ hΩ) hd)).ne'

/-- Large-$1/v_0$ endpoint limit: as $u = 1/v_0 \to +\infty$,
$\overline{v}(u^{-1}, \kappa, \Omega, d) \to \sqrt{\kappa \Omega d}$. -/
theorem tendsto_stationarySpeed_atTop_inv_v0 (κ Ω d : ℝ) :
    Tendsto (fun invV0 : ℝ ↦ stationarySpeed invV0⁻¹ κ Ω d)
      atTop (𝓝 (Real.sqrt (κ * Ω * d))) :=
  (tendsto_stationarySpeed_zero_v0 κ Ω d).comp tendsto_inv_atTop_nhdsGT_zero

/-- Large-$1/v_0$ reciprocal endpoint limit: for $\kappa > 0$, $\Omega > 0$, and $d > 0$, as
$1/v_0 \to +\infty$, $\overline{v}^{-1} \to (\kappa \Omega d)^{-1/2}$. -/
theorem tendsto_inv_stationarySpeed_atTop_inv_v0
    {κ Ω d : ℝ} (hκ : 0 < κ) (hΩ : 0 < Ω) (hd : 0 < d) :
    Tendsto (fun invV0 : ℝ ↦ (stationarySpeed invV0⁻¹ κ Ω d)⁻¹)
      atTop (𝓝 (Real.sqrt (κ * Ω * d))⁻¹) :=
  (tendsto_inv_stationarySpeed_zero_v0 hκ hΩ hd).comp tendsto_inv_atTop_nhdsGT_zero

end StationarySpeeds

/-! ### State-dependent delay linearization and Schur-complement characteristic equation -/

section DelayLinearization

/-- First-order delay perturbation derivative: for $\overline{v} \neq 0$,
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0}
  \frac{d}{\overline{v} + \varepsilon\,\delta v} = -\frac{d}{\overline{v}^2}\,\delta v$. -/
theorem hasDerivAt_delay_perturbation {d vBar δv : ℝ} (hvBar : vBar ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ d / (vBar + ε * δv)) (-(d / vBar ^ 2) * δv) 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ vBar + ε * δv) δv 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const δv).const_add vBar
  have hne : vBar + 0 * δv ≠ 0 := by simpa only [zero_mul, add_zero] using hvBar
  exact ((hasDerivAt_const 0 d).fun_div hlin hne).congr_deriv
    (by simp only [zero_mul, add_zero]; ring)

/-- First-order composite state-dependent delayed-phase derivative for a differentiable delay
perturbation $\tau(\varepsilon)$ with $\tau'(0) = \delta\tau$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0}
  \bigl[\Omega(t - \tau(\varepsilon)) + \phi_j +
    \varepsilon\,\delta\theta(t - \tau(\varepsilon))\bigr]
  = \delta\theta(t - \tau(0)) - \Omega\,\delta\tau$. -/
theorem hasDerivAt_stateDep_delayed_phase_of_hasDerivAt {Ω ϕj t δτ : ℝ}
    {τ : ℝ → ℝ} {δθ : ℝ → ℝ} (hτ : HasDerivAt τ δτ 0)
    (hδθ : DifferentiableAt ℝ δθ (t - τ 0)) :
    HasDerivAt (fun ε : ℝ ↦ (Ω * (t - τ ε) + ϕj) + ε * δθ (t - τ ε))
      (δθ (t - τ 0) - Ω * δτ) 0 := by
  have htime : HasDerivAt (fun ε : ℝ ↦ t - τ ε) (-δτ) 0 :=
    ((hasDerivAt_const 0 t).fun_sub hτ).congr_deriv (by ring)
  have hbase : HasDerivAt (fun ε : ℝ ↦ Ω * (t - τ ε) + ϕj) (-Ω * δτ) 0 :=
    ((htime.const_mul Ω).add_const ϕj).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun ε : ℝ ↦ δθ (t - τ ε)) (deriv δθ (t - τ 0) * -δτ) 0 :=
    hδθ.hasDerivAt.comp 0 htime
  have hpert : HasDerivAt (fun ε : ℝ ↦ ε * δθ (t - τ ε)) (δθ (t - τ 0)) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).mul hcomp).congr_deriv ?_
    simp only [one_mul, zero_mul, add_zero]
  exact (hbase.fun_add hpert).congr_deriv (by ring)

/-- First-order state-dependent delayed-phase derivative along $\tau(\varepsilon) =
\overline{\tau} + \varepsilon\,\delta\tau$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0}
  \bigl[\Omega(t - (\overline{\tau} + \varepsilon\,\delta\tau)) + \phi_j +
    \varepsilon\,\delta\theta(t - (\overline{\tau} + \varepsilon\,\delta\tau))\bigr]
  = \delta\theta(t - \overline{\tau}) - \Omega\,\delta\tau$. -/
theorem hasDerivAt_stateDep_delayed_phase {Ω ϕj t τBar δτ : ℝ} {δθ : ℝ → ℝ}
    (hδθ : DifferentiableAt ℝ δθ (t - τBar)) :
    HasDerivAt (fun ε : ℝ ↦ (Ω * (t - (τBar + ε * δτ)) + ϕj) + ε * δθ (t - (τBar + ε * δτ)))
      (δθ (t - τBar) - Ω * δτ) 0 := by
  have hτ : HasDerivAt (fun ε : ℝ ↦ τBar + ε * δτ) δτ 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const δτ).const_add τBar
  simpa only [zero_mul, add_zero] using
    hasDerivAt_stateDep_delayed_phase_of_hasDerivAt (Ω := Ω) (ϕj := ϕj) (t := t) hτ
      (by simpa only [zero_mul, add_zero] using hδθ)

/-- First-order $\varepsilon$-derivative at $\varepsilon = 0$ of the firing-rate plasticity
right-hand side around a stationary plastic phase-locked state $(\Omega, \phi, \overline{v})$. -/
theorem hasDerivAt_perturbation_firingRatePlasticityRHS
    {α κ Ω : ℝ} {ι : Type*} {v₀ d vBar δv : ι → ι → ℝ} {ϕ : ι → ℝ} (δθ : ℝ → ι → ℝ)
    (t : ℝ) (i j : ι) (hstat : vBar i j = v₀ i j + κ * Ω * d i j / vBar i j)
    (hvBar : vBar i j ≠ 0) (hδθ : DifferentiableAt ℝ (fun s ↦ δθ s j) (t - d i j / vBar i j)) :
    α * (v₀ i j - (vBar i j + 0 * δv i j) +
        κ * ((phaseLockedTrajectory Ω ϕ t j + 0 * δθ t j) -
          (phaseLockedTrajectory Ω ϕ (t - d i j / (vBar i j + 0 * δv i j)) j +
            0 * δθ (t - d i j / (vBar i j + 0 * δv i j)) j))) = 0 ∧
      HasDerivAt (fun ε : ℝ ↦ α * (v₀ i j - (vBar i j + ε * δv i j) +
          κ * ((phaseLockedTrajectory Ω ϕ t j + ε * δθ t j) -
            (phaseLockedTrajectory Ω ϕ (t - d i j / (vBar i j + ε * δv i j)) j +
              ε * δθ (t - d i j / (vBar i j + ε * δv i j)) j))))
        (α * (-δv i j + κ * (δθ t j - δθ (t - d i j / vBar i j) j +
          Ω * (-(d i j / vBar i j ^ 2) * δv i j)))) 0 := by
  refine ⟨?_, ?_⟩
  · simp only [zero_mul, add_zero, phaseLockedTrajectory_apply]
    have hsub : v₀ i j - vBar i j + κ * (Ω * d i j / vBar i j) = 0 := by
      linarith [hstat, show κ * (Ω * d i j / vBar i j) = κ * Ω * d i j / vBar i j by ring]
    rw [show Ω * t + ϕ j - (Ω * (t - d i j / vBar i j) + ϕ j) = Ω * d i j / vBar i j by ring,
      hsub, mul_zero]
  · have hv : HasDerivAt (fun ε : ℝ ↦ v₀ i j - (vBar i j + ε * δv i j)) (-δv i j) 0 := by
      have hlin := ((hasDerivAt_id' (0 : ℝ)).mul_const (δv i j)).const_add (vBar i j)
      exact ((hasDerivAt_const 0 (v₀ i j)).fun_sub (by simpa only [one_mul] using hlin)).congr_deriv
        (by ring)
    have hnow : HasDerivAt (fun ε : ℝ ↦ phaseLockedTrajectory Ω ϕ t j + ε * δθ t j)
        (δθ t j) 0 := by
      simpa only [one_mul, phaseLockedTrajectory_apply] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (δθ t j)).const_add (Ω * t + ϕ j)
    have hdel : HasDerivAt (fun ε : ℝ ↦ phaseLockedTrajectory Ω ϕ
          (t - d i j / (vBar i j + ε * δv i j)) j +
          ε * δθ (t - d i j / (vBar i j + ε * δv i j)) j)
        (δθ (t - d i j / vBar i j) j - Ω * (-(d i j / vBar i j ^ 2) * δv i j)) 0 := by
      simpa only [phaseLockedTrajectory_apply, zero_mul, add_zero] using
        hasDerivAt_stateDep_delayed_phase_of_hasDerivAt (Ω := Ω) (ϕj := ϕ j) (t := t)
          (hasDerivAt_delay_perturbation hvBar) (by simpa only [zero_mul, add_zero] using hδθ)
    exact ((hv.fun_add ((hnow.fun_sub hdel).const_mul κ)).const_mul α).congr_deriv (by ring)

/-- First-order $\varepsilon$-derivative at $\varepsilon = 0$ of the state-dependent phase
network right-hand side around a phase-locked state $(\Omega, \phi)$ with stationary speeds
$\overline{v}$. -/
theorem hasDerivAt_perturbation_stateDepPhaseRHS
    {ω σ Ω : ℝ} {ι : Type*} [Fintype ι] {W d vBar δv : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ}
    (hlock : IsPhaseLockedState ω σ W (fun i j ↦ d i j / vBar i j) H Ω ϕ)
    (δθ : ℝ → ι → ℝ) (t : ℝ) (i : ι) (hvBar : ∀ j : ι, vBar i j ≠ 0)
    (hH : ∀ j : ι,
      DifferentiableAt ℝ H (phaseLagMatrix (fun i' j' ↦ d i' j' / vBar i' j') Ω ϕ i j))
    (hδθ : ∀ j : ι, DifferentiableAt ℝ (fun s ↦ δθ s j) (t - d i j / vBar i j)) :
    phaseNetworkRHS ω σ W H (fun k ↦ phaseLockedTrajectory Ω ϕ t k + 0 * δθ t k)
        (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - d i' j' / (vBar i' j' + 0 * δv i' j')) j' +
          0 * δθ (t - d i' j' / (vBar i' j' + 0 * δv i' j')) j') i = Ω ∧
      HasDerivAt (fun ε : ℝ ↦ phaseNetworkRHS ω σ W H
            (fun k ↦ phaseLockedTrajectory Ω ϕ t k + ε * δθ t k)
            (fun i' j' ↦ phaseLockedTrajectory Ω ϕ
                (t - d i' j' / (vBar i' j' + ε * δv i' j')) j' +
              ε * δθ (t - d i' j' / (vBar i' j' + ε * δv i' j')) j') i)
        (σ * ∑ j : ι, W i j *
          deriv H (phaseLagMatrix (fun i' j' ↦ d i' j' / vBar i' j') Ω ϕ i j) *
            (δθ (t - d i j / vBar i j) j - δθ t i -
              Ω * (-(d i j / vBar i j ^ 2) * δv i j))) 0 := by
  let τBar : ι → ι → ℝ := fun i' j' ↦ d i' j' / vBar i' j'
  refine ⟨by simpa only [zero_mul, add_zero] using phaseNetworkRHS_phaseLockedTrajectory hlock t i,
    ?_⟩
  have hrew : (fun ε : ℝ ↦ phaseNetworkRHS ω σ W H
      (fun k ↦ phaseLockedTrajectory Ω ϕ t k + ε * δθ t k)
      (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - d i' j' / (vBar i' j' + ε * δv i' j')) j' +
        ε * δθ (t - d i' j' / (vBar i' j' + ε * δv i' j')) j') i) =
      fun ε : ℝ ↦ ω + σ * ∑ j : ι, W i j * H ((Ω * (t - d i j / (vBar i j + ε * δv i j)) +
        ϕ j + ε * δθ (t - d i j / (vBar i j + ε * δv i j)) j) -
        (Ω * t + ϕ i + ε * δθ t i)) := by
    funext ε; rw [phaseNetworkRHS_def]; simp only [phaseLockedTrajectory_apply]
  rw [hrew]
  have hterm : ∀ j ∈ (Finset.univ : Finset ι), HasDerivAt (fun ε : ℝ ↦ W i j *
        H ((Ω * (t - d i j / (vBar i j + ε * δv i j)) + ϕ j +
            ε * δθ (t - d i j / (vBar i j + ε * δv i j)) j) -
          (Ω * t + ϕ i + ε * δθ t i)))
      (W i j * deriv H (phaseLagMatrix τBar Ω ϕ i j) *
        (δθ (t - τBar i j) j - δθ t i - Ω * (-(d i j / vBar i j ^ 2) * δv i j))) 0 := by
    intro j _
    have hdel := hasDerivAt_stateDep_delayed_phase_of_hasDerivAt (Ω := Ω) (ϕj := ϕ j) (t := t)
      (hasDerivAt_delay_perturbation (d := d i j) (δv := δv i j) (hvBar j))
      (by simpa only [zero_mul, add_zero] using hδθ j)
    have hnow : HasDerivAt (fun ε : ℝ ↦ Ω * t + ϕ i + ε * δθ t i) (δθ t i) 0 := by
      simpa only [one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (δθ t i)).const_add (Ω * t + ϕ i)
    have harg : HasDerivAt (fun ε : ℝ ↦ (Ω * (t - d i j / (vBar i j + ε * δv i j)) + ϕ j +
            ε * δθ (t - d i j / (vBar i j + ε * δv i j)) j) - (Ω * t + ϕ i + ε * δθ t i))
        (δθ (t - τBar i j) j - Ω * (-(d i j / vBar i j ^ 2) * δv i j) - δθ t i) 0 := by
      simpa only [zero_mul, add_zero, τBar] using hdel.fun_sub hnow
    have hval0 : (Ω * (t - d i j / (vBar i j + 0 * δv i j)) + ϕ j +
            0 * δθ (t - d i j / (vBar i j + 0 * δv i j)) j) - (Ω * t + ϕ i + 0 * δθ t i) =
          phaseLagMatrix τBar Ω ϕ i j := by
      simp only [zero_mul, add_zero, phaseLagMatrix_apply, τBar]; ring
    have hH' : HasDerivAt H (deriv H (phaseLagMatrix τBar Ω ϕ i j))
        ((Ω * (t - d i j / (vBar i j + 0 * δv i j)) + ϕ j +
            0 * δθ (t - d i j / (vBar i j + 0 * δv i j)) j) -
          (Ω * t + ϕ i + 0 * δθ t i)) := hval0 ▸ (hH j).hasDerivAt
    exact ((hH'.comp (0 : ℝ) harg).const_mul (W i j)).congr_deriv (by ring)
  exact (((HasDerivAt.fun_sum hterm).const_mul σ).const_add ω).congr_deriv (by ring)

/-- Plasticity denominator
$\frac{\overline{v}^2}{d}\left(\frac{z}{\alpha} + 1\right) + \Omega \kappa$
from eliminating $r_{ij}$ in the Schur-complement reduction of the linearized DDEs. -/
noncomputable def plasticityDenom (α κ Ω vBar d : ℝ) (z : ℂ) : ℂ :=
  ((vBar ^ 2 / d : ℝ) : ℂ) * (z / (α : ℂ) + 1) + ((Ω * κ : ℝ) : ℂ)

theorem plasticityDenom_def (α κ Ω vBar d : ℝ) (z : ℂ) :
    plasticityDenom α κ Ω vBar d z =
      ((vBar ^ 2 / d : ℝ) : ℂ) * (z / (α : ℂ) + 1) + ((Ω * κ : ℝ) : ℂ) := by rfl

@[simp]
theorem plasticityDenom_zero_kappa (α Ω vBar d : ℝ) (z : ℂ) :
    plasticityDenom α 0 Ω vBar d z = ((vBar ^ 2 / d : ℝ) : ℂ) * (z / (α : ℂ) + 1) := by
  simp only [plasticityDenom_def, mul_zero, Complex.ofReal_zero, add_zero]

/-- Cleared-denominator plasticity factor $\overline{v}^2 (z + \alpha) + \alpha d \Omega \kappa$,
agreeing with $\alpha d \cdot \mathrm{plasticityDenom}$ when $\alpha, d \neq 0$ and remaining
well-defined at $d = 0$. -/
noncomputable def plasticityClearedDenom (α κ Ω vBar d : ℝ) (z : ℂ) : ℂ :=
  ((vBar ^ 2 : ℝ) : ℂ) * (z + (α : ℂ)) + ((α * d * Ω * κ : ℝ) : ℂ)

theorem plasticityClearedDenom_def (α κ Ω vBar d : ℝ) (z : ℂ) :
    plasticityClearedDenom α κ Ω vBar d z =
      ((vBar ^ 2 : ℝ) : ℂ) * (z + (α : ℂ)) + ((α * d * Ω * κ : ℝ) : ℂ) := by rfl

theorem plasticityClearedDenom_eq_mul_plasticityDenom {α : ℝ} (hα : α ≠ 0) (κ Ω vBar : ℝ)
    {d : ℝ} (hd : d ≠ 0) (z : ℂ) :
    plasticityClearedDenom α κ Ω vBar d z =
      (α : ℂ) * (d : ℂ) * plasticityDenom α κ Ω vBar d z := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  rw [plasticityClearedDenom_def, plasticityDenom_def]
  push_cast
  field_simp [hαc, hdc]

theorem plasticityFeedback_eq_cleared {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ) {vBar d : ℝ}
    (hvBar : vBar ≠ 0) (hd : d ≠ 0) (c z : ℂ)
    (hdenom : plasticityClearedDenom α κ Ω vBar d z ≠ 0) :
    ((Ω * κ : ℝ) : ℂ) * c * (1 - Complex.exp (-z * ((d / vBar : ℝ) : ℂ))) /
        plasticityDenom α κ Ω vBar d z =
      ((α * d * Ω * κ : ℝ) : ℂ) * c * (1 - Complex.exp (-z * ((d / vBar : ℝ) : ℂ))) /
        plasticityClearedDenom α κ Ω vBar d z := by
  let _ := hvBar
  have hden1 : plasticityDenom α κ Ω vBar d z ≠ 0 := fun h0 ↦ hdenom (by
    rw [plasticityClearedDenom_eq_mul_plasticityDenom hα κ Ω vBar hd z, h0, mul_zero])
  rw [div_eq_div_iff hden1 hdenom,
    plasticityClearedDenom_eq_mul_plasticityDenom hα κ Ω vBar hd z]
  push_cast
  ring

/-- Effective plasticity coupling matrix $\mathcal{B}(z)$ (Eq. (34)) in cleared-denominator form:
$\mathcal{B}_{ij}(z) = \mathcal{J}_{ij}(z) - \delta_{ij} k_i +
  \frac{\alpha d_{ij} \Omega \kappa \mathcal{J}_{ij}(0)(1 - \mathrm{e}^{-z\overline{\tau}_{ij}})}
       {\overline{v}_{ij}^2 (z + \alpha) + \alpha d_{ij} \Omega\kappa}$,
where $\overline{\tau}_{ij} = d_{ij} / \overline{v}_{ij}$ and $k_i = \sum_m \mathcal{J}_{im}(0)$.
Whenever $\alpha, d_{ij}, \overline{v}_{ij} \neq 0$ and the denominator is nonzero, this agrees
identically with the divided Eq. (34) form (`plasticityMatrix_apply_eq_div_d`); when
$d_{ij} = 0$, $\overline{\tau}_{ij} = 0$ and the feedback term vanishes without dividing by
$d_{ij}$. -/
noncomputable def plasticityMatrix (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  let τBar : ι → ι → ℝ := fun i j ↦ d i j / vBar i j
  Matrix.of fun i j ↦
    delayJacobian σ W τBar H Ω ϕ z i j -
      (if i = j then (rowSumZero σ W τBar H Ω ϕ i : ℂ) else 0) +
      ((α * d i j * Ω * κ : ℝ) : ℂ) * delayJacobian σ W τBar H Ω ϕ 0 i j *
        (1 - Complex.exp (-z * (τBar i j : ℂ))) /
        plasticityClearedDenom α κ Ω (vBar i j) (d i j) z

theorem plasticityMatrix_def (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    plasticityMatrix σ α κ Ω W vBar d H ϕ z =
      let τBar : ι → ι → ℝ := fun i j ↦ d i j / vBar i j
      Matrix.of fun i j ↦
        delayJacobian σ W τBar H Ω ϕ z i j -
          (if i = j then (rowSumZero σ W τBar H Ω ϕ i : ℂ) else 0) +
          ((α * d i j * Ω * κ : ℝ) : ℂ) * delayJacobian σ W τBar H Ω ϕ 0 i j *
            (1 - Complex.exp (-z * (τBar i j : ℂ))) /
            plasticityClearedDenom α κ Ω (vBar i j) (d i j) z := by rfl

@[simp]
theorem plasticityMatrix_apply (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ) (i j : ι) :
    plasticityMatrix σ α κ Ω W vBar d H ϕ z i j =
      delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j -
        (if i = j then
          (rowSumZero σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ i : ℂ) else 0) +
        ((α * d i j * Ω * κ : ℝ) : ℂ) *
          delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
          (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
          plasticityClearedDenom α κ Ω (vBar i j) (d i j) z := by rfl

/-- Literal Eq. (34) divided-by-$d_{ij}$ parity: whenever $\alpha \neq 0$,
$\overline{v}_{ij} \neq 0$, $d_{ij} \neq 0$, and the cleared denominator is nonzero, the $(i, j)$
entry of `Papers.arxiv_2609_08619.plasticityMatrix` agrees identically with the divided form using
`Papers.arxiv_2609_08619.plasticityDenom`. -/
theorem plasticityMatrix_apply_eq_div_d (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ) (i j : ι)
    (hvBar : vBar i j ≠ 0) (hd : d i j ≠ 0)
    (hdenom : plasticityClearedDenom α κ Ω (vBar i j) (d i j) z ≠ 0) :
    plasticityMatrix σ α κ Ω W vBar d H ϕ z i j =
      delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j -
        (if i = j then
          (rowSumZero σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ i : ℂ) else 0) +
        ((Ω * κ : ℝ) : ℂ) *
          delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
          (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
          plasticityDenom α κ Ω (vBar i j) (d i j) z := by
  rw [plasticityMatrix_apply, plasticityFeedback_eq_cleared hα κ Ω hvBar hd _ z hdenom]

@[simp]
theorem plasticityMatrix_add_const (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (c : ℝ) (z : ℂ) :
    plasticityMatrix σ α κ Ω W vBar d H (fun k ↦ ϕ k + c) z =
      plasticityMatrix σ α κ Ω W vBar d H ϕ z := by
  ext i j; simp only [plasticityMatrix_apply, delayJacobian_add_const, rowSumZero_add_const]

/-- Characteristic determinant $\mathcal{E}(z) = \det[z I_N - \mathcal{B}(z)]$. -/
noncomputable def plasticityCharDet (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ) : ℂ :=
  (z • (1 : Matrix ι ι ℂ) - plasticityMatrix σ α κ Ω W vBar d H ϕ z).det

theorem plasticityCharDet_def (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    plasticityCharDet σ α κ Ω W vBar d H ϕ z =
      (z • (1 : Matrix ι ι ℂ) - plasticityMatrix σ α κ Ω W vBar d H ϕ z).det := by rfl

@[simp]
theorem plasticityCharDet_add_const (σ α κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ) (c : ℝ) (z : ℂ) :
    plasticityCharDet σ α κ Ω W vBar d H (fun k ↦ ϕ k + c) z =
      plasticityCharDet σ α κ Ω W vBar d H ϕ z := by
  simp only [plasticityCharDet_def, plasticityMatrix_add_const]

/-- At $\kappa = 0$, whenever $\alpha \neq 0$, $\overline{v}_{ij} \neq 0$, and $z \neq -\alpha$,
`Papers.arxiv_2609_08619.plasticityMatrix` has nonzero cleared denominators and reduces to
$-\mathcal{L}(z)$ from `Papers.arxiv_2609_08619.delayLaplacian` at delays
$\overline{\tau}_{ij} = d_{ij}/\overline{v}_{ij}$ (including $d_{ij} = 0$). -/
theorem plasticityMatrix_zero_kappa (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) {z : ℂ} (hz : z ≠ -(α : ℂ)) :
    plasticityMatrix σ α 0 Ω W vBar d H ϕ z =
      -delayLaplacian σ W (fun i j ↦ d i j / vBar i j) H Ω ϕ z := by
  let _ := hα
  ext i j
  have hden : plasticityClearedDenom α 0 Ω (vBar i j) (d i j) z ≠ 0 := by
    rw [plasticityClearedDenom_def, mul_zero, Complex.ofReal_zero, add_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hvBar i j)))
      (fun hsum ↦ hz (eq_neg_of_add_eq_zero_left hsum))
  have hfb : ((α * d i j * Ω * 0 : ℝ) : ℂ) *
      delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
      (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
      plasticityClearedDenom α 0 Ω (vBar i j) (d i j) z = 0 := by
    rw [div_eq_iff hden]; simp
  rw [plasticityMatrix_apply, Matrix.neg_apply, delayLaplacian_apply, hfb, add_zero]; ring

/-- At $\kappa = 0$, whenever $\alpha \neq 0$, $\overline{v}_{ij} \neq 0$, and $z \neq -\alpha$,
`Papers.arxiv_2609_08619.plasticityCharDet` reduces to `Papers.arxiv_2609_08619.charDet`. -/
theorem plasticityCharDet_zero_kappa (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) {z : ℂ} (hz : z ≠ -(α : ℂ)) :
    plasticityCharDet σ α 0 Ω W vBar d H ϕ z =
      charDet σ W (fun i j ↦ d i j / vBar i j) H Ω ϕ z := by
  rw [plasticityCharDet_def, plasticityMatrix_zero_kappa σ hα Ω W hvBar H ϕ hz, sub_neg_eq_add,
    charDet_def, charMatrix_def]

/-- At $z = 0$, whenever $\alpha \neq 0$, $\overline{v}_{ij} \neq 0$, and
$\overline{v}_{ij}^2 + \Omega \kappa d_{ij} \neq 0$, the plasticity feedback term vanishes
cleanly (including when $d_{ij} = 0$) and `Papers.arxiv_2609_08619.plasticityMatrix` equals
$-\mathcal{L}(0)$. -/
theorem plasticityMatrix_zero (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (hdenom : ∀ i j : ι, vBar i j ^ 2 + Ω * κ * d i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) :
    plasticityMatrix σ α κ Ω W vBar d H ϕ 0 =
      -delayLaplacian σ W (fun i j ↦ d i j / vBar i j) H Ω ϕ 0 := by
  let _ := hvBar
  ext i j
  have hden : plasticityClearedDenom α κ Ω (vBar i j) (d i j) 0 ≠ 0 := by
    rw [plasticityClearedDenom_def, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by
      rw [show vBar i j ^ 2 * α + α * d i j * Ω * κ = α * (vBar i j ^ 2 + Ω * κ * d i j) by ring]
      exact mul_ne_zero hα (hdenom i j))
  have hfb : ((α * d i j * Ω * κ : ℝ) : ℂ) *
      delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
      (1 - Complex.exp (-(0 : ℂ) * ((d i j / vBar i j : ℝ) : ℂ))) /
      plasticityClearedDenom α κ Ω (vBar i j) (d i j) 0 = 0 := by
    rw [div_eq_iff hden, neg_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero, zero_mul]
  rw [plasticityMatrix_apply, Matrix.neg_apply, delayLaplacian_apply, hfb, add_zero]; ring

/-- Phase-shift zero-mode eigenvector: $(1, \ldots, 1) \in \ker \mathcal{B}(0)$ under non-vanishing
cleared-denominator hypotheses (allowing $d_{ij} = 0$). -/
theorem plasticityMatrix_zero_mulVec_ones (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (hdenom : ∀ i j : ι, vBar i j ^ 2 + Ω * κ * d i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) :
    (plasticityMatrix σ α κ Ω W vBar d H ϕ 0).mulVec (fun _ ↦ (1 : ℂ)) = 0 := by
  rw [plasticityMatrix_zero σ hα κ Ω W hvBar hdenom H ϕ, Matrix.neg_mulVec,
    delayLaplacian_zero_mulVec_ones, neg_zero]

/-- On any nonempty network with non-vanishing cleared denominators at $z = 0$ (allowing
$d_{ij} = 0$), $\lambda = 0$ is always a root of `Papers.arxiv_2609_08619.plasticityCharDet`. -/
theorem plasticityCharDet_zero (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (hdenom : ∀ i j : ι, vBar i j ^ 2 + Ω * κ * d i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) :
    plasticityCharDet σ α κ Ω W vBar d H ϕ 0 = 0 := by
  rw [plasticityCharDet_def, plasticityMatrix_zero σ hα κ Ω W hvBar hdenom H ϕ, sub_neg_eq_add,
    ← charMatrix_def, ← charDet_def]
  exact charDet_zero σ W (fun i j ↦ d i j / vBar i j) H Ω ϕ

/-- Along any plastic phase-locked state with $\alpha > 0$, $d_{ij} \ge 0$ (allowing $d_{ii} = 0$
on metric distance matrices), and $0 < v_{ij}^0 \le \overline{v}_{ij}$ on a nonempty network,
$\lambda = 0$ is a root of `Papers.arxiv_2609_08619.plasticityCharDet`. -/
theorem plasticityCharDet_zero_of_isPlasticPhaseLockedState
    {ω σ α κ Ω : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W v₀ d : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ} {vBar : ι → ι → ℝ}
    (hlock : IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar)
    (hα : 0 < α) (_hd : ∀ i j : ι, 0 ≤ d i j) (hv₀ : ∀ i j : ι, 0 < v₀ i j)
    (hvle : ∀ i j : ι, v₀ i j ≤ vBar i j) :
    plasticityCharDet σ α κ Ω W vBar d H ϕ 0 = 0 := by
  refine plasticityCharDet_zero σ hα.ne' κ Ω W
    (fun i j ↦ (lt_of_lt_of_le (hv₀ i j) (hvle i j)).ne') (fun i j ↦ ?_) H ϕ
  have hvBar : 0 < vBar i j := hlock.1 i j
  have hhm := congrArg (fun x ↦ x * vBar i j) (hlock.2.1 i j)
  rw [add_mul, div_mul_cancel₀ _ hvBar.ne'] at hhm
  have hnonneg : 0 ≤ Ω * κ * d i j := by
    nlinarith [sub_nonneg.mpr (hvle i j), hvBar.le]
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hvBar) hnonneg).ne'

private lemma exp_sub_real_eq (z : ℂ) (t τ : ℝ) :
    Complex.exp (z * ((t - τ : ℝ) : ℂ)) =
      Complex.exp (-z * (τ : ℂ)) * Complex.exp (z * (t : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma complex_stateDep_linearized_rhs_expMode (σ Ω : ℝ) {ι : Type*} [Fintype ι]
    (W vBar d : ι → ι → ℝ) (H : ℝ → ℝ) (ϕ : ι → ℝ)
    (u : ι → ℂ) (r : ι → ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) :
    (∑ j : ι, ((σ * W i j *
          deriv H (phaseLagMatrix (fun i' j' ↦ d i' j' / vBar i' j') Ω ϕ i j) : ℝ) : ℂ) *
        (expMode u z (t - d i j / vBar i j) j - expMode u z t i -
          (Ω : ℂ) * (r i j * Complex.exp (z * (t : ℂ))))) =
      (∑ j : ι, (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
          delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
            (u i + (Ω : ℂ) * r i j))) * Complex.exp (z * (t : ℂ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [delayJacobian_zero_apply, delayJacobian_apply]
  simp only [expMode_apply, exp_sub_real_eq]
  ring

/-- Complex exponential-mode bridge: for $\alpha \neq 0$, $\overline{v}_{ij} \neq 0$, and
$d_{ij} \neq 0$, a separable ansatz $\delta\theta_i(t) = u_i \mathrm{e}^{z t}$ and
$\delta v_{ij}(t) = w_{ij} \mathrm{e}^{z t}$ with delay amplitude
$r_{ij} = -(d_{ij} / \overline{v}_{ij}^2) w_{ij}$ solves the complexified linearized firing-rate
plasticity and state-dependent phase equations iff $(u, r)$ satisfies the coupled spectral system
(Eqs. (32) and (33)). -/
theorem expMode_plasticity_coupled_iff (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ)
    {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) {vBar d : ι → ι → ℝ}
    (hvBar : ∀ i j : ι, vBar i j ≠ 0) (hd : ∀ i j : ι, d i j ≠ 0)
    (H : ℝ → ℝ) (ϕ : ι → ℝ)
    (u : ι → ℂ) (wAmp r : ι → ι → ℂ) (z : ℂ) :
    ((∀ i j : ι, r i j = -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j) ∧
      (∀ (t : ℝ) (i j : ι), HasDerivAt (fun s : ℝ ↦ wAmp i j * Complex.exp (z * (s : ℂ)))
          ((α : ℂ) * (-(wAmp i j * Complex.exp (z * (t : ℂ))) +
            (κ : ℂ) * ((Ω : ℂ) * (-((d i j / vBar i j ^ 2 : ℝ) : ℂ) *
                (wAmp i j * Complex.exp (z * (t : ℂ)))) +
              expMode u z t j - expMode u z (t - d i j / vBar i j) j))) t) ∧
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s : ℝ ↦ expMode u z s i) (∑ j : ι,
            ((σ * W i j *
                deriv H (phaseLagMatrix (fun i' j' ↦ d i' j' / vBar i' j') Ω ϕ i j) : ℝ) : ℂ) *
              (expMode u z (t - d i j / vBar i j) j - expMode u z t i -
                (Ω : ℂ) * (r i j * Complex.exp (z * (t : ℂ))))) t)) ↔
      ((∀ i j : ι, wAmp i j = -((vBar i j ^ 2 / d i j : ℝ) : ℂ) * r i j) ∧
        (∀ i j : ι, -(((vBar i j ^ 2 / d i j : ℝ) : ℂ) * (z / (α : ℂ) + 1)) * r i j =
            (κ : ℂ) * ((Ω : ℂ) * r i j +
              u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) ∧
        (∀ i : ι, z * u i = ∑ j : ι,
          (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
            delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
              (u i + (Ω : ℂ) * r i j)))) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hrel_iff (i j : ι) :
      r i j = -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j ↔
        wAmp i j = -((vBar i j ^ 2 / d i j : ℝ) : ℂ) * r i j := by
    have hprod : ((vBar i j ^ 2 / d i j : ℝ) : ℂ) * ((d i j / vBar i j ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, div_mul_div_cancel₀ (hd i j),
        div_self (pow_ne_zero 2 (hvBar i j)), Complex.ofReal_one]
    constructor
    · intro hr; rw [hr]; linear_combination -(wAmp i j) * hprod
    · intro hw; rw [hw]; linear_combination -(r i j) * hprod
  have hderiv_w (t : ℝ) (i j : ι) :
      HasDerivAt (fun s : ℝ ↦ wAmp i j * Complex.exp (z * (s : ℂ)))
        (z * (wAmp i j * Complex.exp (z * (t : ℂ)))) t := by
    simpa only [expMode_apply] using hasDerivAt_expMode (fun _ : Unit ↦ wAmp i j) z t ()
  constructor
  · rintro ⟨hrw, hw, hu⟩
    have hwr : ∀ i j : ι, wAmp i j = -((vBar i j ^ 2 / d i j : ℝ) : ℂ) * r i j :=
      fun i j ↦ (hrel_iff i j).mp (hrw i j)
    refine ⟨hwr, fun i j ↦ ?_, fun i ↦ ?_⟩
    · have h0 := (hderiv_w 0 i j).unique (hw 0 i j)
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, expMode_apply,
        zero_sub] at h0
      have hr_eq : -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j = r i j := (hrw i j).symm
      rw [hr_eq, hwr i j] at h0
      have hdiv := congrArg (fun x : ℂ ↦ x / (α : ℂ)) h0
      rw [mul_div_cancel_left₀ _ hαc, show Complex.exp (z * ((-(d i j / vBar i j) : ℝ) : ℂ)) =
        Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ)) by congr 1; push_cast; ring] at hdiv
      linear_combination hdiv
    · have h0 := (hasDerivAt_expMode u z 0 i).unique (hu 0 i)
      rw [complex_stateDep_linearized_rhs_expMode] at h0
      simpa only [expMode_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using h0
  · rintro ⟨hwr, hr, hu⟩
    have hrw : ∀ i j : ι, r i j = -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * wAmp i j :=
      fun i j ↦ (hrel_iff i j).mpr (hwr i j)
    refine ⟨hrw, fun t i j ↦ ?_, fun t i ↦ ?_⟩
    · refine (hderiv_w t i j).congr_deriv ?_
      have hmul := congrArg (fun x : ℂ ↦ (α : ℂ) * (x * Complex.exp (z * (t : ℂ)))) (hr i j)
      simp only [expMode_apply, exp_sub_real_eq]
      have hr_eq : -((d i j / vBar i j ^ 2 : ℝ) : ℂ) * (wAmp i j * Complex.exp (z * (t : ℂ))) =
          r i j * Complex.exp (z * (t : ℂ)) := by rw [← mul_assoc, ← hrw i j]
      rw [hr_eq, hwr i j]
      have hlhs :
          (α : ℂ) * (-(((vBar i j ^ 2 / d i j : ℝ) : ℂ) * (z / (α : ℂ) + 1)) * r i j *
              Complex.exp (z * (t : ℂ))) =
            z * (-((vBar i j ^ 2 / d i j : ℝ) : ℂ) * r i j * Complex.exp (z * (t : ℂ))) -
              (α : ℂ) * (-(-((vBar i j ^ 2 / d i j : ℝ) : ℂ) * r i j *
                Complex.exp (z * (t : ℂ)))) := by
        have hzα : (α : ℂ) * (z / (α : ℂ) + 1) = z + (α : ℂ) := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hαc]
        linear_combination
          -((vBar i j ^ 2 / d i j : ℝ) : ℂ) * r i j * Complex.exp (z * (t : ℂ)) * hzα
      rw [hlhs] at hmul; linear_combination hmul
    · refine (hasDerivAt_expMode u z t i).congr_deriv ?_
      rw [complex_stateDep_linearized_rhs_expMode, ← hu i, expMode_apply]; ring

/-- For $d \neq 0$, Eq. (32) dividing by $d$ is equivalent to the cleared-denominator equation
$-\overline{v}^2 (z / \alpha + 1) r = d \kappa (\Omega r + u (1 - \mathrm{e}^{-z\overline{\tau}}))$.
-/
theorem coupledMode_div_d_iff_cleared {α κ Ω vBar d : ℝ} (hd : d ≠ 0) (τBar : ℝ) (u r z : ℂ) :
    (-(((vBar ^ 2 / d : ℝ) : ℂ) * (z / (α : ℂ) + 1)) * r =
        (κ : ℂ) * ((Ω : ℂ) * r + u * (1 - Complex.exp (-z * (τBar : ℂ))))) ↔
      (-((vBar ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r =
        (d : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r + u * (1 - Complex.exp (-z * (τBar : ℂ))))) := by
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hdiv : (d : ℂ) * ((vBar ^ 2 / d : ℝ) : ℂ) = ((vBar ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hdc]
  constructor <;> intro h
  · have hmul := congrArg (fun x : ℂ ↦ (d : ℂ) * x) h
    linear_combination hmul + (z / (α : ℂ) + 1) * r * hdiv
  · exact mul_left_cancel₀ hdc (by linear_combination h - (z / (α : ℂ) + 1) * r * hdiv)

/-- Schur-complement elimination equivalence (including zero-distance pairs $d_{ij} = 0$):
whenever $\alpha \neq 0$, $\overline{v}_{ij} \neq 0$, and the cleared denominator
`plasticityClearedDenom` $\overline{v}_{ij}^2 (z + \alpha) + \alpha d_{ij} \Omega \kappa \neq 0$
for all $(i, j)$, $(u, r)$ solves the cleared-denominator Eq. (32) and Eq. (33) at stationary
delays $\overline{\tau}_{ij}$ ($\overline{v}_{ij} \overline{\tau}_{ij} = d_{ij}$) iff $r_{ij}$
satisfies the cleared elimination formula and $\mathcal{B}(z) u = z u$. -/
theorem coupledMode_iff_mulVec_plasticityMatrix (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d τBar : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (hτ : ∀ i j : ι, vBar i j * τBar i j = d i j)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) (u : ι → ℂ) (r : ι → ι → ℂ) (z : ℂ)
    (hdenom : ∀ i j : ι, plasticityClearedDenom α κ Ω (vBar i j) (d i j) z ≠ 0) :
    ((∀ i j : ι, -((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j =
          (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
            u j * (1 - Complex.exp (-z * (τBar i j : ℂ))))) ∧
      (∀ i : ι, z * u i = ∑ j : ι,
        (delayJacobian σ W τBar H Ω ϕ z i j * u j -
          delayJacobian σ W τBar H Ω ϕ 0 i j * (u i + (Ω : ℂ) * r i j)))) ↔
      ((∀ i j : ι, r i j = -((α * d i j * κ : ℝ) : ℂ) * u j *
          (1 - Complex.exp (-z * (τBar i j : ℂ))) /
          plasticityClearedDenom α κ Ω (vBar i j) (d i j) z) ∧
        (plasticityMatrix σ α κ Ω W vBar d H ϕ z).mulVec u = z • u) := by
  have hτ_eq : τBar = fun i j ↦ d i j / vBar i j := by
    funext i j; exact (eq_div_iff (hvBar i j)).mpr (by rw [mul_comm, hτ i j])
  subst hτ_eq
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hr_iff : ∀ i j : ι,
      (-((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j =
          (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
            u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) ↔
        r i j = -((α * d i j * κ : ℝ) : ℂ) * u j *
            (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
            plasticityClearedDenom α κ Ω (vBar i j) (d i j) z := fun i j ↦ by
    rw [eq_div_iff (hdenom i j), plasticityClearedDenom_def]
    have hzα : (α : ℂ) * (z / (α : ℂ) + 1) = z + (α : ℂ) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hαc]
    simp only [Complex.ofReal_mul]
    constructor <;> intro h
    · have hmul := congrArg (fun x : ℂ ↦ (α : ℂ) * x) h
      rw [show (α : ℂ) * (-((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j) =
        -((vBar i j ^ 2 : ℝ) : ℂ) * r i j * ((α : ℂ) * (z / (α : ℂ) + 1)) by ring, hzα] at hmul
      linear_combination -hmul
    · have h1 : (α : ℂ) * (-((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j -
          (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
            u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) = 0 := by
        rw [show (α : ℂ) * (-((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j -
          (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
            u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) =
          -((vBar i j ^ 2 : ℝ) : ℂ) * r i j * ((α : ℂ) * (z / (α : ℂ) + 1)) -
          (α : ℂ) * ((d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
            u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) by ring, hzα]
        linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hαc)
  have hrow : ∀ i : ι,
      (∀ j : ι, r i j = -((α * d i j * κ : ℝ) : ℂ) * u j *
          (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
          plasticityClearedDenom α κ Ω (vBar i j) (d i j) z) →
      (z * u i = ∑ j : ι,
          (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
            delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
              (u i + (Ω : ℂ) * r i j)) ↔
        (plasticityMatrix σ α κ Ω W vBar d H ϕ z).mulVec u i = (z • u) i) := fun i hri ↦ by
    have hmul : (plasticityMatrix σ α κ Ω W vBar d H ϕ z).mulVec u i = ∑ j : ι,
        (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
          delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
            (u i + (Ω : ℂ) * r i j)) := by
      rw [Matrix.mulVec, dotProduct]
      have hB : (∑ j : ι, plasticityMatrix σ α κ Ω W vBar d H ϕ z i j * u j) =
          (∑ j : ι, delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j) -
            (rowSumZero σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ i : ℂ) * u i +
            ∑ j : ι, ((α * d i j * Ω * κ : ℝ) : ℂ) *
              delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
              (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
              plasticityClearedDenom α κ Ω (vBar i j) (d i j) z * u j := by
        simp only [plasticityMatrix_apply, sub_mul, add_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have hJ0 : (rowSumZero σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ i : ℂ) * u i =
          ∑ j : ι, delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j * u i := by
        rw [coe_rowSumZero_eq_sum_delayJacobian_zero, Finset.sum_mul]
      rw [hB, hJ0, sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hri j]; push_cast; ring
    rw [hmul, Pi.smul_apply, smul_eq_mul, eq_comm]
  constructor
  · rintro ⟨hr, hu⟩
    have hr' := fun i j ↦ (hr_iff i j).mp (hr i j)
    exact ⟨hr', funext fun i ↦ (hrow i (hr' i)).mp (hu i)⟩
  · rintro ⟨hr', hu⟩
    exact ⟨fun i j ↦ (hr_iff i j).mpr (hr' i j), fun i ↦ (hrow i (hr' i)).mpr (congrFun hu i)⟩

/-- Under the cleared elimination formula for $r$, $(u, r) \neq 0$ if and only if $u \neq 0$. -/
theorem coupledMode_ne_zero_iff {α κ Ω : ℝ} {ι : Type*}
    {vBar d : ι → ι → ℝ} {u : ι → ℂ} {r : ι → ι → ℂ} {z : ℂ}
    (hr : ∀ i j : ι, r i j = -((α * d i j * κ : ℝ) : ℂ) * u j *
        (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
        plasticityClearedDenom α κ Ω (vBar i j) (d i j) z) :
    (u, r) ≠ 0 ↔ u ≠ 0 := by
  refine ⟨fun hur hu0 ↦ hur ?_, fun hu0 hur ↦ hu0 (congrArg Prod.fst hur)⟩
  ext i
  · simp only [hu0, Pi.zero_apply, Prod.fst_zero]
  · rename_i j
    simp only [hr i j, hu0, Pi.zero_apply, mul_zero, zero_mul, zero_div, Prod.snd_zero]

/-- Determinant characterization of nontrivial coupled spectral modes (allowing $d_{ij} = 0$):
whenever $\alpha \neq 0$, $\overline{v}_{ij} \neq 0$, and `plasticityClearedDenom` is nonzero
for every $(i, j)$, there exists a nontrivial solution $(u, r) \neq 0$ to the cleared Eq. (32)
and Eq. (33) at stationary delays $\overline{\tau}_{ij}$ ($\overline{v}_{ij} \overline{\tau}_{ij}
= d_{ij}$) iff `Papers.arxiv_2609_08619.plasticityCharDet σ α κ Ω W vBar d H ϕ z = 0`. -/
theorem exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero
    (σ : ℝ) {α : ℝ} (hα : α ≠ 0) (κ Ω : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ι → ℝ) {vBar d τBar : ι → ι → ℝ} (hvBar : ∀ i j : ι, vBar i j ≠ 0)
    (hτ : ∀ i j : ι, vBar i j * τBar i j = d i j)
    (H : ℝ → ℝ) (ϕ : ι → ℝ) (z : ℂ)
    (hdenom : ∀ i j : ι, plasticityClearedDenom α κ Ω (vBar i j) (d i j) z ≠ 0) :
    (∃ (u : ι → ℂ) (r : ι → ι → ℂ), (u, r) ≠ 0 ∧
        (∀ i j : ι, -((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j =
            (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
              u j * (1 - Complex.exp (-z * (τBar i j : ℂ))))) ∧
        (∀ i : ι, z * u i = ∑ j : ι,
          (delayJacobian σ W τBar H Ω ϕ z i j * u j -
            delayJacobian σ W τBar H Ω ϕ 0 i j * (u i + (Ω : ℂ) * r i j)))) ↔
      plasticityCharDet σ α κ Ω W vBar d H ϕ z = 0 := by
  have hτ_eq : τBar = fun i j ↦ d i j / vBar i j := by
    funext i j; exact (eq_div_iff (hvBar i j)).mpr (by rw [mul_comm, hτ i j])
  subst hτ_eq
  have hdet :
      (∃ u : ι → ℂ, u ≠ 0 ∧ (plasticityMatrix σ α κ Ω W vBar d H ϕ z).mulVec u = z • u) ↔
        plasticityCharDet σ α κ Ω W vBar d H ϕ z = 0 := by
    rw [plasticityCharDet_def, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  rw [← hdet]
  constructor
  · rintro ⟨u, r, hur, hmode⟩
    obtain ⟨hr, hu⟩ := (coupledMode_iff_mulVec_plasticityMatrix σ hα κ Ω W hvBar
      (fun i j ↦ mul_div_cancel₀ (d i j) (hvBar i j)) H ϕ u r z hdenom).mp hmode
    exact ⟨u, (coupledMode_ne_zero_iff hr).mp hur, hu⟩
  · rintro ⟨u, hu0, hu⟩
    let r : ι → ι → ℂ := fun i j ↦ -((α * d i j * κ : ℝ) : ℂ) * u j *
      (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))) /
      plasticityClearedDenom α κ Ω (vBar i j) (d i j) z
    exact ⟨u, r, (coupledMode_ne_zero_iff fun _ _ ↦ rfl).mpr hu0,
      (coupledMode_iff_mulVec_plasticityMatrix σ hα κ Ω W hvBar
        (fun i j ↦ mul_div_cancel₀ (d i j) (hvBar i j)) H ϕ u r z hdenom).mpr
        ⟨fun _ _ ↦ rfl, hu⟩⟩

/-- Strict positivity of $\mathrm{Re}(\mathrm{plasticityClearedDenom})$ on
$\{\mathrm{Re}(z) > -\alpha\}$ under $\alpha > 0$, $d \ge 0$, $0 < v_0 \le \overline{v}$, and
$\overline{v} = v_0 + \kappa \Omega d / \overline{v}$ (including $d = 0$). -/
theorem re_plasticityClearedDenom_pos_of_re_gt_neg_alpha {α κ Ω v₀ vBar d : ℝ} {z : ℂ}
    (hα : 0 < α) (_hd : 0 ≤ d) (hv₀ : 0 < v₀) (hvle : v₀ ≤ vBar)
    (hstat : vBar = v₀ + κ * Ω * d / vBar) (hz : -α < z.re) :
    0 < (plasticityClearedDenom α κ Ω vBar d z).re := by
  have hvBar : 0 < vBar := lt_of_lt_of_le hv₀ hvle
  have hm := congrArg (fun x ↦ x * vBar) hstat
  rw [add_mul, div_mul_cancel₀ _ hvBar.ne'] at hm
  have hκΩd : 0 ≤ α * (κ * Ω * d) := mul_nonneg hα.le (by nlinarith [sub_nonneg.mpr hvle, hvBar.le])
  rw [plasticityClearedDenom_def, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.add_re, Complex.ofReal_re]
  have h1 : 0 < vBar ^ 2 * (z.re + α) := mul_pos (sq_pos_of_pos hvBar) (by linarith)
  linarith [show α * d * Ω * κ = α * (κ * Ω * d) by ring]

/-- Non-vanishing of `Papers.arxiv_2609_08619.plasticityClearedDenom` for every $z \in \mathbb{C}$
with $\mathrm{Re}(z) > -\alpha$ under physical stationary-speed hypotheses (allowing $d = 0$). -/
theorem plasticityClearedDenom_ne_zero_of_re_gt_neg_alpha {α κ Ω v₀ vBar d : ℝ} {z : ℂ}
    (hα : 0 < α) (hd : 0 ≤ d) (hv₀ : 0 < v₀) (hvle : v₀ ≤ vBar)
    (hstat : vBar = v₀ + κ * Ω * d / vBar) (hz : -α < z.re) :
    plasticityClearedDenom α κ Ω vBar d z ≠ 0 := fun h0 ↦ by
  have hpos := re_plasticityClearedDenom_pos_of_re_gt_neg_alpha hα hd hv₀ hvle hstat hz
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Non-vanishing of `Papers.arxiv_2609_08619.plasticityClearedDenom` on $\{\mathrm{Re}(z) \ge 0\}$
under physical stationary-speed hypotheses (allowing $d = 0$). -/
theorem plasticityClearedDenom_ne_zero_of_re_nonneg {α κ Ω v₀ vBar d : ℝ} {z : ℂ}
    (hα : 0 < α) (hd : 0 ≤ d) (hv₀ : 0 < v₀) (hvle : v₀ ≤ vBar)
    (hstat : vBar = v₀ + κ * Ω * d / vBar) (hz : 0 ≤ z.re) :
    plasticityClearedDenom α κ Ω vBar d z ≠ 0 :=
  plasticityClearedDenom_ne_zero_of_re_gt_neg_alpha hα hd hv₀ hvle hstat (by linarith)

/-- Strict positivity of $\mathrm{Re}(\mathrm{plasticityDenom})$ on $\{\mathrm{Re}(z) > -\alpha\}$
under $\alpha > 0$, $d > 0$, $0 < v_0 \le \overline{v}$, and
$\overline{v} = v_0 + \kappa \Omega d / \overline{v}$. -/
theorem re_plasticityDenom_pos_of_re_gt_neg_alpha {α κ Ω v₀ vBar d : ℝ} {z : ℂ}
    (hα : 0 < α) (hd : 0 < d) (hv₀ : 0 < v₀) (hvle : v₀ ≤ vBar)
    (hstat : vBar = v₀ + κ * Ω * d / vBar) (hz : -α < z.re) :
    0 < (plasticityDenom α κ Ω vBar d z).re := by
  have hpos := re_plasticityClearedDenom_pos_of_re_gt_neg_alpha hα hd.le hv₀ hvle hstat hz
  rw [plasticityClearedDenom_eq_mul_plasticityDenom hα.ne' κ Ω vBar hd.ne' z, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul] at hpos
  exact pos_of_mul_pos_right hpos (mul_pos hα hd).le

/-- Non-vanishing of `Papers.arxiv_2609_08619.plasticityDenom` for every $z \in \mathbb{C}$ with
$\mathrm{Re}(z) > -\alpha$ under physical stationary-speed hypotheses. -/
theorem plasticityDenom_ne_zero_of_re_gt_neg_alpha {α κ Ω v₀ vBar d : ℝ} {z : ℂ}
    (hα : 0 < α) (hd : 0 < d) (hv₀ : 0 < v₀) (hvle : v₀ ≤ vBar)
    (hstat : vBar = v₀ + κ * Ω * d / vBar) (hz : -α < z.re) :
    plasticityDenom α κ Ω vBar d z ≠ 0 := fun h0 ↦ by
  have hpos := re_plasticityDenom_pos_of_re_gt_neg_alpha hα hd hv₀ hvle hstat hz
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Non-vanishing of `Papers.arxiv_2609_08619.plasticityDenom` on $\{\mathrm{Re}(z) \ge 0\}$
under physical stationary-speed hypotheses. -/
theorem plasticityDenom_ne_zero_of_re_nonneg {α κ Ω v₀ vBar d : ℝ} {z : ℂ}
    (hα : 0 < α) (hd : 0 < d) (hv₀ : 0 < v₀) (hvle : v₀ ≤ vBar)
    (hstat : vBar = v₀ + κ * Ω * d / vBar) (hz : 0 ≤ z.re) :
    plasticityDenom α κ Ω vBar d z ≠ 0 :=
  plasticityDenom_ne_zero_of_re_gt_neg_alpha hα hd hv₀ hvle hstat (by linarith)

/-- Along any plastic phase-locked state with $\alpha > 0$, $d_{ij} \ge 0$ (allowing $d_{ii} = 0$
on metric distance matrices), and $0 < v_{ij}^0 \le \overline{v}_{ij}$, every coupled spectral mode
with $\mathrm{Re}(z) > -\alpha$ is captured by `Papers.arxiv_2609_08619.plasticityCharDet`. -/
theorem exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero_of_isPlasticPhaseLockedState
    {ω σ α κ Ω : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W v₀ d : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ} {vBar : ι → ι → ℝ} {z : ℂ}
    (hlock : IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar)
    (hα : 0 < α) (hd : ∀ i j : ι, 0 ≤ d i j) (hv₀ : ∀ i j : ι, 0 < v₀ i j)
    (hvle : ∀ i j : ι, v₀ i j ≤ vBar i j) (hz : -α < z.re) :
    (∃ (u : ι → ℂ) (r : ι → ι → ℂ), (u, r) ≠ 0 ∧
        (∀ i j : ι, -((vBar i j ^ 2 : ℝ) : ℂ) * (z / (α : ℂ) + 1) * r i j =
            (d i j : ℂ) * (κ : ℂ) * ((Ω : ℂ) * r i j +
              u j * (1 - Complex.exp (-z * ((d i j / vBar i j : ℝ) : ℂ))))) ∧
        (∀ i : ι, z * u i = ∑ j : ι,
          (delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ z i j * u j -
            delayJacobian σ W (fun i' j' ↦ d i' j' / vBar i' j') H Ω ϕ 0 i j *
              (u i + (Ω : ℂ) * r i j)))) ↔
      plasticityCharDet σ α κ Ω W vBar d H ϕ z = 0 :=
  exists_ne_zero_coupledMode_iff_plasticityCharDet_eq_zero σ hα.ne' κ Ω W
    (fun i j ↦ (hlock.1 i j).ne')
    (fun i j ↦ mul_div_cancel₀ (d i j) (hlock.1 i j).ne') H ϕ z fun i j ↦
      plasticityClearedDenom_ne_zero_of_re_gt_neg_alpha
        hα (hd i j) (hv₀ i j) (hvle i j) (hlock.2.1 i j) hz

end DelayLinearization

/-! ### Connectome functional connectivity, shifted bi-harmonic interaction, and 68-node witness -/

section FunctionalConnectivity

/-- Instantaneous pairwise phase-locking value (functional connectivity)
$F_{ij} = \frac{1}{2}\bigl(1 + \cos(\theta_j - \theta_i)\bigr)$. -/
noncomputable def functionalConnectivity {ι : Type*} (θ : ι → ℝ) (i j : ι) : ℝ :=
  (1 + Real.cos (θ j - θ i)) / 2

theorem functionalConnectivity_def {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    functionalConnectivity θ i j = (1 + Real.cos (θ j - θ i)) / 2 := by rfl

/-- Pairwise functional connectivity is symmetric: $F_{ij} = F_{ji}$. -/
theorem functionalConnectivity_comm {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    functionalConnectivity θ i j = functionalConnectivity θ j i := by
  rw [functionalConnectivity_def, functionalConnectivity_def,
    show θ j - θ i = -(θ i - θ j) by ring, Real.cos_neg]

@[simp]
theorem functionalConnectivity_self {ι : Type*} (θ : ι → ℝ) (i : ι) :
    functionalConnectivity θ i i = 1 := by
  simp only [functionalConnectivity_def, sub_self, Real.cos_zero]; norm_num

/-- Half-angle representation: $F_{ij} = \cos^2\bigl((\theta_j - \theta_i) / 2\bigr)$. -/
theorem functionalConnectivity_eq_cos_sq {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    functionalConnectivity θ i j = Real.cos ((θ j - θ i) / 2) ^ 2 := by
  conv_lhs =>
    rw [functionalConnectivity_def, show θ j - θ i = 2 * ((θ j - θ i) / 2) by ring,
      Real.cos_two_mul]
  ring

/-- Non-negativity bound $0 \le F_{ij}$. -/
theorem functionalConnectivity_nonneg {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    0 ≤ functionalConnectivity θ i j := by
  rw [functionalConnectivity_eq_cos_sq]; exact sq_nonneg _

/-- Upper bound $F_{ij} \le 1$. -/
theorem functionalConnectivity_le_one {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    functionalConnectivity θ i j ≤ 1 := by
  rw [functionalConnectivity_def]; linarith [Real.cos_le_one (θ j - θ i)]

@[simp]
theorem functionalConnectivity_add_const {ι : Type*} (θ : ι → ℝ) (c : ℝ) (i j : ι) :
    functionalConnectivity (fun k ↦ θ k + c) i j = functionalConnectivity θ i j := by
  simp only [functionalConnectivity_def, add_sub_add_right_eq_sub]

@[simp]
theorem functionalConnectivity_phaseLockedTrajectory (Ω : ℝ) {ι : Type*} (ϕ : ι → ℝ)
    (t : ℝ) (i j : ι) :
    functionalConnectivity (phaseLockedTrajectory Ω ϕ t) i j = functionalConnectivity ϕ i j := by
  simp only [functionalConnectivity_def, phaseLockedTrajectory_apply, add_sub_add_left_eq_sub]

/-- Exact synchrony characterization: $F_{ij} = 1$ iff $\theta_j - \theta_i \in 2\pi \mathbb{Z}$.
-/
theorem functionalConnectivity_eq_one_iff {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    functionalConnectivity θ i j = 1 ↔ ∃ k : ℤ, θ j - θ i = 2 * Real.pi * (k : ℝ) := by
  rw [functionalConnectivity_def]
  have h1 : (1 + Real.cos (θ j - θ i)) / 2 = 1 ↔ Real.cos (θ j - θ i) = 1 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, Real.cos_eq_one_iff]
  exact exists_congr fun k ↦ by rw [eq_comm, mul_comm]

/-- Exact anti-synchrony characterization: $F_{ij} = 0$ iff $\theta_j - \theta_i \in
(2\mathbb{Z} + 1)\pi$. -/
theorem functionalConnectivity_eq_zero_iff {ι : Type*} (θ : ι → ℝ) (i j : ι) :
    functionalConnectivity θ i j = 0 ↔ ∃ k : ℤ, θ j - θ i = (2 * (k : ℝ) + 1) * Real.pi := by
  rw [functionalConnectivity_eq_cos_sq, sq_eq_zero_iff, Real.cos_eq_zero_iff]
  exact exists_congr fun k ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Generalized shifted bi-harmonic phase interaction function
$H(\theta) = K_1\bigl(a_0 - \sin(\theta - a_1) + r\sin(2(\theta - a_2))\bigr)$. -/
noncomputable def shiftedBiharmonic (K₁ a₀ a₁ a₂ r θ : ℝ) : ℝ :=
  K₁ * (a₀ - Real.sin (θ - a₁) + r * Real.sin (2 * (θ - a₂)))

theorem shiftedBiharmonic_def (K₁ a₀ a₁ a₂ r θ : ℝ) :
    shiftedBiharmonic K₁ a₀ a₁ a₂ r θ =
      K₁ * (a₀ - Real.sin (θ - a₁) + r * Real.sin (2 * (θ - a₂))) := by rfl

/-- Specialization recovering `Papers.arxiv_2609_08619.biharmonic`:
`shiftedBiharmonic 1 0 a 0 r θ = biharmonic a r θ`. -/
@[simp]
theorem shiftedBiharmonic_specialize (a r θ : ℝ) :
    shiftedBiharmonic 1 0 a 0 r θ = biharmonic a r θ := by
  simp only [shiftedBiharmonic_def, biharmonic_def, one_mul, zero_sub, sub_zero]

/-- The generalized shifted bi-harmonic interaction function is $2\pi$-periodic. -/
theorem periodic_shiftedBiharmonic (K₁ a₀ a₁ a₂ r : ℝ) :
    Function.Periodic (shiftedBiharmonic K₁ a₀ a₁ a₂ r) (2 * Real.pi) := by
  intro θ
  rw [shiftedBiharmonic_def, shiftedBiharmonic_def,
    show θ + 2 * Real.pi - a₁ = (θ - a₁) + 2 * Real.pi by ring,
    show 2 * (θ + 2 * Real.pi - a₂) = (2 * (θ - a₂) + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- The generalized shifted bi-harmonic interaction function is $C^n$-smooth. -/
@[fun_prop]
theorem contDiff_shiftedBiharmonic (K₁ a₀ a₁ a₂ r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (shiftedBiharmonic K₁ a₀ a₁ a₂ r) := by
  have hfun : shiftedBiharmonic K₁ a₀ a₁ a₂ r =
      fun θ ↦ K₁ * (a₀ - Real.sin (θ - a₁) + r * Real.sin (2 * (θ - a₂))) := by rfl
  rw [hfun]
  exact contDiff_const.mul
    ((contDiff_const.sub (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))).add
      (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

/-- The generalized shifted bi-harmonic interaction function is everywhere differentiable. -/
@[fun_prop]
theorem differentiable_shiftedBiharmonic (K₁ a₀ a₁ a₂ r : ℝ) :
    Differentiable ℝ (shiftedBiharmonic K₁ a₀ a₁ a₂ r) :=
  (contDiff_shiftedBiharmonic K₁ a₀ a₁ a₂ r (n := 1)).differentiable one_ne_zero

/-- Explicit derivative of `Papers.arxiv_2609_08619.shiftedBiharmonic`:
$H'(\theta) = K_1\bigl(-\cos(\theta - a_1) + 2r\cos(2(\theta - a_2))\bigr)$. -/
theorem hasDerivAt_shiftedBiharmonic (K₁ a₀ a₁ a₂ r θ : ℝ) :
    HasDerivAt (shiftedBiharmonic K₁ a₀ a₁ a₂ r)
      (K₁ * (-Real.cos (θ - a₁) + 2 * r * Real.cos (2 * (θ - a₂)))) θ := by
  have hs1 : HasDerivAt (fun x ↦ Real.sin (x - a₁)) (Real.cos (θ - a₁)) θ := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sin (θ - a₁)).comp θ ((hasDerivAt_id' θ).sub_const a₁)
  have h1 : HasDerivAt (fun x ↦ a₀ - Real.sin (x - a₁)) (-Real.cos (θ - a₁)) θ :=
    ((hasDerivAt_const θ a₀).fun_sub hs1).congr_deriv (by ring)
  have harg : HasDerivAt (fun x : ℝ ↦ 2 * (x - a₂)) 2 θ := by
    simpa only [mul_one] using ((hasDerivAt_id' θ).sub_const a₂).const_mul 2
  have hs2 : HasDerivAt (fun x ↦ Real.sin (2 * (x - a₂))) (Real.cos (2 * (θ - a₂)) * 2) θ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (2 * (θ - a₂))).comp θ harg
  have h2 : HasDerivAt (fun x ↦ r * Real.sin (2 * (x - a₂)))
      (2 * r * Real.cos (2 * (θ - a₂))) θ :=
    (hs2.const_mul r).congr_deriv (by ring)
  exact (h1.fun_add h2).const_mul K₁

@[simp]
theorem deriv_shiftedBiharmonic (K₁ a₀ a₁ a₂ r θ : ℝ) :
    deriv (shiftedBiharmonic K₁ a₀ a₁ a₂ r) θ =
      K₁ * (-Real.cos (θ - a₁) + 2 * r * Real.cos (2 * (θ - a₂))) :=
  (hasDerivAt_shiftedBiharmonic K₁ a₀ a₁ a₂ r θ).deriv

/-- Non-degenerate 68-node Desikan--Killiany connectome witness: there exist positive parameters
$\omega, \sigma, \alpha, \kappa$, symmetric positive off-diagonal structural weights $W$ on
`Fin 68`, uniform positive baseline speeds $v^0 > 0$, positive distances $d > 0$, and a
synchronous plastic phase-locked state $(\Omega, \phi, \overline{v})$ satisfying $v_{ij}^0 \le
\overline{v}_{ij}$, $F_{ij} = 1$ at all times along
`Papers.arxiv_2609_08619.phaseLockedTrajectory`, and
non-vanishing `Papers.arxiv_2609_08619.plasticityDenom` on $\{\mathrm{Re}(z) \ge 0\}$. -/
theorem exists_plasticPhaseLockedState_witness :
    ∃ (ω σ α κ : ℝ) (W v₀ d : Fin 68 → Fin 68 → ℝ) (H : ℝ → ℝ)
      (Ω : ℝ) (ϕ : Fin 68 → ℝ) (vBar : Fin 68 → Fin 68 → ℝ),
      0 < ω ∧ 0 < σ ∧ 0 < α ∧ 0 < κ ∧
      (∀ i j : Fin 68, W i j = W j i) ∧ (∀ i j : Fin 68, i ≠ j → 0 < W i j) ∧
      (∀ i j : Fin 68, 0 < v₀ i j) ∧ (∀ i j : Fin 68, 0 < d i j) ∧
      (∀ i j : Fin 68, v₀ i j ≤ vBar i j) ∧
      IsPlasticPhaseLockedState ω σ κ W v₀ d H Ω ϕ vBar ∧
      (∀ (t : ℝ) (i j : Fin 68),
        functionalConnectivity (phaseLockedTrajectory Ω ϕ t) i j = 1) ∧
      (∀ (z : ℂ), 0 ≤ z.re → ∀ i j : Fin 68,
        plasticityDenom α κ Ω (vBar i j) (d i j) z ≠ 0) := by
  let W : Fin 68 → Fin 68 → ℝ := fun i j ↦ if i = j then 0 else (1 / 67 : ℝ)
  let v₀ : Fin 68 → Fin 68 → ℝ := fun _ _ ↦ 1
  let d : Fin 68 → Fin 68 → ℝ := fun _ _ ↦ Real.pi
  let vBar : Fin 68 → Fin 68 → ℝ := fun _ _ ↦ 2
  let ϕ : Fin 68 → ℝ := fun _ ↦ 0
  have hκpos : 0 < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  refine ⟨1 / 2, 1 / 2, 1 / 10, 2 / Real.pi, W, v₀, d, biharmonic 0 0, 1, ϕ, vBar,
    by norm_num, by norm_num, by norm_num, hκpos, ?_, ?_, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ Real.pi_pos, fun _ _ ↦ one_le_two, ?_, ?_, ?_⟩
  · intro i j; simp only [W, eq_comm]
  · intro i j hij; simp only [W, hij, ↓reduceIte]; norm_num
  · refine ⟨fun _ _ ↦ zero_lt_two, fun _ _ ↦ ?_, fun i ↦ ?_⟩
    · simp only [v₀, d, vBar]; field_simp [Real.pi_ne_zero]; norm_num
    · have hH : biharmonic 0 0 (0 - 0 - 1 * Real.pi / 2) = 1 := by
        rw [biharmonic_def, show (0 : ℝ) - 0 - 1 * Real.pi / 2 = -(Real.pi / 2) by ring,
          show 2 * -(Real.pi / 2) = -Real.pi by ring, sub_zero, Real.sin_neg,
          Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi]; ring
      have hsum : (∑ j : Fin 68, W i j) = 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i),
          show W i i = 0 by simp only [W, ↓reduceIte], zero_add]
        have hconst : ∑ j ∈ Finset.univ.erase i, W i j =
            ∑ _ ∈ Finset.univ.erase i, (1 / 67 : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
          simp only [W, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul]; norm_num
      have hfac : (∑ j : Fin 68, W i j * biharmonic 0 0 (ϕ j - ϕ i - 1 * d i j / vBar i j)) =
          ∑ j : Fin 68, W i j := Finset.sum_congr rfl fun j _ ↦ by
        simp only [ϕ, d, vBar, hH, mul_one]
      rw [hfac, hsum]; norm_num
  · intro t i j
    rw [functionalConnectivity_phaseLockedTrajectory]
    simp only [ϕ, functionalConnectivity_def, sub_self, Real.cos_zero]; norm_num
  · intro z hz i j
    refine plasticityDenom_ne_zero_of_re_nonneg (by norm_num) Real.pi_pos zero_lt_one one_le_two
      ?_ hz
    simp only [d, vBar]; field_simp [Real.pi_ne_zero]; norm_num

end FunctionalConnectivity

end Papers.arxiv_2609_08619
