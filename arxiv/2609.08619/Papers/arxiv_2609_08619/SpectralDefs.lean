module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619, https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08619.ModelAndReduction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linearized Phase Dynamics, Delay-Jacobian, and Characteristic Determinant

Formalizes the foundational linear-stability definitions and spectral identities from
Section III.A of Jolly, Nicks, Ruschel, Iskenderoglu, and Coombes,
"Phase oscillator networks with multiple and state-dependent delays: A framework for exploring
white matter plasticity in neurodynamics" (`arXiv:2609.08619v1`):

1. **Phase-lag matrix and linearized phase DDE**: the phase-lag matrix
   $A_{ij} = \phi_j - \phi_i - \Omega \tau_{ij}$ around a phase-locked state $(\Omega, \phi)$,
   the linearized phase-network delay differential equation for perturbations $\delta\theta$,
   uniform phase-translation invariance under $\phi \mapsto \phi + c$, and the exact first-order
   perturbation derivative bridge at $\varepsilon = 0$ around a phase-locked trajectory.
2. **Complex delay-Jacobian, graph Laplacian, and characteristic determinant**: the complex
   delay-Jacobian $\mathcal{J}_{ij}(z) = \sigma W_{ij} H'(A_{ij}) \mathrm{e}^{-z \tau_{ij}}$,
   zero-eigenvalue row sums $k_i = \sum_j \mathcal{J}_{ij}(0)$, the delay graph-Laplacian
   $\mathcal{L}_{ij}(z) = \delta_{ij} k_i - \mathcal{J}_{ij}(z)$, the characteristic matrix
   $z I_N + \mathcal{L}(z)$, and the characteristic determinant
   $\mathcal{E}(z) = \det[z I_N + \mathcal{L}(z)]$.
3. **Separable exponential modes and phase-shift zero mode**: exact equivalence between
   separable exponential solutions $\delta\theta_i(t) = u_i \mathrm{e}^{z t}$ of the
   complexified linearized DDE, the spectral amplitude system
   $z u_i = \sum_j [\mathcal{J}_{ij}(z) u_j - \mathcal{J}_{ij}(0) u_i]$, and the matrix
   kernel condition $(z I_N + \mathcal{L}(z)) u = 0$, together with real-part projection to real
   linearized DDE solutions, the determinant characterization $\mathcal{E}(z) = 0$, and the
   universal phase-shift zero eigenvalue $\mathcal{L}(0) \mathbf{1} = 0$ and $\mathcal{E}(0) = 0$.

## Main declarations

- `Papers.arxiv_2609_08619.phaseLagMatrix`, `Papers.arxiv_2609_08619.linearizedPhaseRHS`,
  `Papers.arxiv_2609_08619.IsLinearizedPhaseDDESolution`,
  `Papers.arxiv_2609_08619.phaseNetworkRHS_phaseLockedTrajectory`,
  `Papers.arxiv_2609_08619.hasDerivAt_perturbation_phaseNetworkRHS`: phase-lag matrix,
  linearized DDE,
  and first-order perturbation bridge.
- `Papers.arxiv_2609_08619.delayJacobian`, `Papers.arxiv_2609_08619.rowSumZero`,
  `Papers.arxiv_2609_08619.coe_rowSumZero_eq_sum_delayJacobian_zero`,
  `Papers.arxiv_2609_08619.delayLaplacian`, `Papers.arxiv_2609_08619.charMatrix`,
  `Papers.arxiv_2609_08619.charDet`: complex delay-Jacobian, row sums, delay graph-Laplacian,
  and
  characteristic determinant.
- `Papers.arxiv_2609_08619.expMode`, `Papers.arxiv_2609_08619.hasDerivAt_expMode`,
  `Papers.arxiv_2609_08619.expMode_linearized_iff_delayJacobian`,
  `Papers.arxiv_2609_08619.delayJacobian_eq_iff_mulVec_charMatrix`,
  `Papers.arxiv_2609_08619.expMode_linearized_iff_mulVec_charMatrix`,
  `Papers.arxiv_2609_08619.isLinearizedPhaseDDESolution_re_expMode_of_mulVec_charMatrix`,
  `Papers.arxiv_2609_08619.exists_ne_zero_mulVec_charMatrix_iff_charDet_eq_zero`,
  `Papers.arxiv_2609_08619.delayLaplacian_zero_mulVec_ones`,
  `Papers.arxiv_2609_08619.charDet_zero`: separable exponential-mode equivalence and
  phase-shift zero
  eigenvalue.

## Source correspondence

Corresponds to `ChaosPaperPhaseDelays.tex`, Section III.A:
- Linearized phase DDE and phase-lag matrix: `Papers.arxiv_2609_08619.phaseLagMatrix`,
  `Papers.arxiv_2609_08619.linearizedPhaseRHS`,
  `Papers.arxiv_2609_08619.IsLinearizedPhaseDDESolution`,
  `Papers.arxiv_2609_08619.hasDerivAt_perturbation_phaseNetworkRHS`.
- : `Papers.arxiv_2609_08619.expMode`,
  `Papers.arxiv_2609_08619.hasDerivAt_expMode`,
  `Papers.arxiv_2609_08619.expMode_linearized_iff_delayJacobian`,
  `Papers.arxiv_2609_08619.delayJacobian_eq_iff_mulVec_charMatrix`,
  `Papers.arxiv_2609_08619.expMode_linearized_iff_mulVec_charMatrix`.
- : `Papers.arxiv_2609_08619.delayJacobian`, `Papers.arxiv_2609_08619.rowSumZero`,
  `Papers.arxiv_2609_08619.coe_rowSumZero_eq_sum_delayJacobian_zero`.
- Characteristic determinant and zero-mode invariance: `Papers.arxiv_2609_08619.delayLaplacian`,
  `Papers.arxiv_2609_08619.charMatrix`, `Papers.arxiv_2609_08619.charDet`,
  `Papers.arxiv_2609_08619.exists_ne_zero_mulVec_charMatrix_iff_charDet_eq_zero`,
  `Papers.arxiv_2609_08619.delayLaplacian_zero_mulVec_ones`,
  `Papers.arxiv_2609_08619.charDet_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08619

/-! ### Phase-lag matrix and linearized phase DDE -/

section LinearizedDDE

/-- Phase-lag matrix $A_{ij} = \phi_j - \phi_i - \Omega \tau_{ij}$ associated with a phase-locked
state $(\Omega, \phi)$ and delay matrix $\tau$. -/
def phaseLagMatrix {ι : Type*} (τ : ι → ι → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i j : ι) : ℝ :=
  ϕ j - ϕ i - Ω * τ i j

theorem phaseLagMatrix_def {ι : Type*} (τ : ι → ι → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i j : ι) :
    phaseLagMatrix τ Ω ϕ i j = ϕ j - ϕ i - Ω * τ i j :=
  by rfl

@[simp]
theorem phaseLagMatrix_apply {ι : Type*} (τ : ι → ι → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i j : ι) :
    phaseLagMatrix τ Ω ϕ i j = ϕ j - ϕ i - Ω * τ i j :=
  by rfl

/-- Uniform phase translations $\phi \mapsto \phi + c$ leave
`Papers.arxiv_2609_08619.phaseLagMatrix`
invariant. -/
@[simp]
theorem phaseLagMatrix_add_const {ι : Type*} (τ : ι → ι → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) :
    phaseLagMatrix τ Ω (fun k ↦ ϕ k + c) = phaseLagMatrix τ Ω ϕ := by
  funext i j
  simp only [phaseLagMatrix_def, add_sub_add_right_eq_sub]

/-- Right-hand side $\sigma \sum_j W_{ij} H'(A_{ij}) (\delta\theta_{\mathrm{del}, ij} -
\delta\theta_i)$ of the linearized phase-network delay differential equation at node $i$. -/
noncomputable def linearizedPhaseRHS (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ)
    (δθNow : ι → ℝ) (δθDel : ι → ι → ℝ) (i : ι) : ℝ :=
  σ * ∑ j : ι, W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) * (δθDel i j - δθNow i)

theorem linearizedPhaseRHS_def (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ)
    (δθNow : ι → ℝ) (δθDel : ι → ι → ℝ) (i : ι) :
    linearizedPhaseRHS σ W τ H Ω ϕ δθNow δθDel i =
      σ * ∑ j : ι, W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) * (δθDel i j - δθNow i) :=
  by rfl

@[simp]
theorem linearizedPhaseRHS_zero (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i : ι) :
    linearizedPhaseRHS σ W τ H Ω ϕ 0 0 i = 0 := by
  simp only [linearizedPhaseRHS_def, Pi.zero_apply, sub_self, mul_zero,
    Finset.sum_const_zero]

@[simp]
theorem linearizedPhaseRHS_zero_coupling {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ)
    (δθNow : ι → ℝ) (δθDel : ι → ι → ℝ) (i : ι) :
    linearizedPhaseRHS 0 W τ H Ω ϕ δθNow δθDel i = 0 := by
  simp only [linearizedPhaseRHS_def, zero_mul]

/-- Uniform phase translations $\phi \mapsto \phi + c$ leave
`Papers.arxiv_2609_08619.linearizedPhaseRHS` invariant. -/
@[simp]
theorem linearizedPhaseRHS_add_const (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ)
    (δθNow : ι → ℝ) (δθDel : ι → ι → ℝ) (i : ι) :
    linearizedPhaseRHS σ W τ H Ω (fun k ↦ ϕ k + c) δθNow δθDel i =
      linearizedPhaseRHS σ W τ H Ω ϕ δθNow δθDel i := by
  simp only [linearizedPhaseRHS_def, phaseLagMatrix_add_const]

/-- Spatially uniform perturbations evaluate to zero under
`Papers.arxiv_2609_08619.linearizedPhaseRHS`. -/
theorem linearizedPhaseRHS_const (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) (i : ι) :
    linearizedPhaseRHS σ W τ H Ω ϕ (fun _ ↦ c) (fun _ _ ↦ c) i = 0 := by
  simp only [linearizedPhaseRHS_def, sub_self, mul_zero, Finset.sum_const_zero]

/-- Solution predicate for the linearized phase-network delay differential equation
$\frac{\mathrm{d}}{\mathrm{d}t}\delta\theta_i(t) = \sigma \sum_j W_{ij} H'(A_{ij})
[\delta\theta_j(t - \tau_{ij}) - \delta\theta_i(t)]$. -/
def IsLinearizedPhaseDDESolution (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (δθ : ℝ → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i : ι),
    HasDerivAt (fun r ↦ δθ r i)
      (linearizedPhaseRHS σ W τ H Ω ϕ (δθ t) (fun i' j' ↦ δθ (t - τ i' j') j') i) t

theorem isLinearizedPhaseDDESolution_def (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (δθ : ℝ → ι → ℝ) :
    IsLinearizedPhaseDDESolution σ W τ H Ω ϕ δθ =
      (∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ δθ r i)
          (linearizedPhaseRHS σ W τ H Ω ϕ (δθ t) (fun i' j' ↦ δθ (t - τ i' j') j') i) t) :=
  by rfl

@[simp]
theorem isLinearizedPhaseDDESolution_iff (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (δθ : ℝ → ι → ℝ) :
    IsLinearizedPhaseDDESolution σ W τ H Ω ϕ δθ ↔
      ∀ (t : ℝ) (i : ι),
        HasDerivAt (fun r ↦ δθ r i)
          (linearizedPhaseRHS σ W τ H Ω ϕ (δθ t) (fun i' j' ↦ δθ (t - τ i' j') j') i) t :=
  Iff.rfl

/-- Constant uniform phase shifts solve the linearized phase-network DDE. -/
theorem isLinearizedPhaseDDESolution_const (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) :
    IsLinearizedPhaseDDESolution σ W τ H Ω ϕ (fun _ _ ↦ c) := by
  intro t i
  rw [linearizedPhaseRHS_const]
  exact hasDerivAt_const t c

/-- Uniform translations $\phi \mapsto \phi + c$ of the reference phases preserve
`Papers.arxiv_2609_08619.IsLinearizedPhaseDDESolution`. -/
theorem isLinearizedPhaseDDESolution_add_const_iff (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) (δθ : ℝ → ι → ℝ) :
    IsLinearizedPhaseDDESolution σ W τ H Ω (fun k ↦ ϕ k + c) δθ ↔
      IsLinearizedPhaseDDESolution σ W τ H Ω ϕ δθ := by
  simp only [isLinearizedPhaseDDESolution_iff, linearizedPhaseRHS_add_const]

/-- On a phase-locked state $(\Omega, \phi)$, evaluating
`Papers.arxiv_2609_08619.phaseNetworkRHS`
along `Papers.arxiv_2609_08619.phaseLockedTrajectory Ω ϕ` yields $\Omega$ at every node and
time. -/
theorem phaseNetworkRHS_phaseLockedTrajectory
    {ω σ Ω : ℝ} {ι : Type*} [Fintype ι] {W τ : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ}
    (hlock : IsPhaseLockedState ω σ W τ H Ω ϕ) (t : ℝ) (i : ι) :
    phaseNetworkRHS ω σ W H (phaseLockedTrajectory Ω ϕ t)
        (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - τ i' j') j') i = Ω := by
  rw [phaseNetworkRHS_def]
  have hsum :
      (∑ j : ι, W i j * H (phaseLockedTrajectory Ω ϕ (t - τ i j) j -
          phaseLockedTrajectory Ω ϕ t i)) =
        ∑ j : ι, W i j * H (ϕ j - ϕ i - Ω * τ i j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [phaseLockedTrajectory_apply]
    congr 2
    ring
  rw [hsum]
  exact ((isPhaseLockedState_iff ω σ W τ H Ω ϕ).mp hlock i).symm

/-- First-order perturbation bridge: along a phase-locked state $(\Omega, \phi)$, if $H$ is
differentiable at each $A_{ij} = \phi_j - \phi_i - \Omega \tau_{ij}$, then the perturbed
right-hand side of `Papers.arxiv_2609_08619.phaseNetworkRHS` along
$\theta_k + \varepsilon\,\delta\theta_k$ takes the value $\Omega$ at $\varepsilon = 0$ and has
derivative equal to `Papers.arxiv_2609_08619.linearizedPhaseRHS` at $\varepsilon = 0$. -/
theorem hasDerivAt_perturbation_phaseNetworkRHS
    {ω σ Ω : ℝ} {ι : Type*} [Fintype ι] {W τ : ι → ι → ℝ} {H : ℝ → ℝ} {ϕ : ι → ℝ}
    (hlock : IsPhaseLockedState ω σ W τ H Ω ϕ)
    (δθ : ℝ → ι → ℝ) (t : ℝ) (i : ι)
    (hH : ∀ j : ι, DifferentiableAt ℝ H (phaseLagMatrix τ Ω ϕ i j)) :
    phaseNetworkRHS ω σ W H
        (fun k ↦ phaseLockedTrajectory Ω ϕ t k + (0 : ℝ) * δθ t k)
        (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - τ i' j') j' +
          (0 : ℝ) * δθ (t - τ i' j') j') i = Ω ∧
      HasDerivAt
        (fun ε : ℝ ↦
          phaseNetworkRHS ω σ W H
            (fun k ↦ phaseLockedTrajectory Ω ϕ t k + ε * δθ t k)
            (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - τ i' j') j' +
              ε * δθ (t - τ i' j') j') i)
        (linearizedPhaseRHS σ W τ H Ω ϕ (δθ t) (fun i' j' ↦ δθ (t - τ i' j') j') i) 0 := by
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul, add_zero] using phaseNetworkRHS_phaseLockedTrajectory hlock t i
  · have hrhs :
        (fun ε : ℝ ↦
          phaseNetworkRHS ω σ W H
            (fun k ↦ phaseLockedTrajectory Ω ϕ t k + ε * δθ t k)
            (fun i' j' ↦ phaseLockedTrajectory Ω ϕ (t - τ i' j') j' +
              ε * δθ (t - τ i' j') j') i) =
          fun ε : ℝ ↦ ω + σ * ∑ j : ι, W i j *
            H (phaseLagMatrix τ Ω ϕ i j + ε * (δθ (t - τ i j) j - δθ t i)) := by
      funext ε
      rw [phaseNetworkRHS_def]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [phaseLockedTrajectory_apply, phaseLagMatrix_apply]
      congr 2
      ring
    rw [hrhs]
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        HasDerivAt
          (fun ε : ℝ ↦ W i j * H (phaseLagMatrix τ Ω ϕ i j + ε * (δθ (t - τ i j) j - δθ t i)))
          (W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) * (δθ (t - τ i j) j - δθ t i)) 0 := by
      intro j _
      have harg :
          HasDerivAt
            (fun ε : ℝ ↦ phaseLagMatrix τ Ω ϕ i j + ε * (δθ (t - τ i j) j - δθ t i))
            (δθ (t - τ i j) j - δθ t i) 0 := by
        simpa only [one_mul] using
          ((hasDerivAt_id' (0 : ℝ)).mul_const (δθ (t - τ i j) j - δθ t i)).const_add
            (phaseLagMatrix τ Ω ϕ i j)
      have hH' :
          HasDerivAt H (deriv H (phaseLagMatrix τ Ω ϕ i j))
            (phaseLagMatrix τ Ω ϕ i j + 0 * (δθ (t - τ i j) j - δθ t i)) := by
        simpa only [zero_mul, add_zero] using (hH j).hasDerivAt
      have hcomp := (hH'.comp (0 : ℝ) harg).const_mul (W i j)
      refine hcomp.congr_deriv ?_
      ring
    have hsum := HasDerivAt.fun_sum hterm
    have hfull := (hsum.const_mul σ).const_add ω
    refine hfull.congr_deriv ?_
    rw [linearizedPhaseRHS_def]

end LinearizedDDE

/-! ### Delay-Jacobian, graph Laplacian, and characteristic determinant -/

section SpectralOperators

/-- Complex delay-Jacobian matrix
$\mathcal{J}_{ij}(z) = \sigma W_{ij} H'(A_{ij}) \mathrm{e}^{-z \tau_{ij}}$. -/
noncomputable def delayJacobian (σ : ℝ) {ι : Type*} (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦
    ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
      Complex.exp (-z * (τ i j : ℂ))

theorem delayJacobian_def (σ : ℝ) {ι : Type*} (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    delayJacobian σ W τ H Ω ϕ z =
      Matrix.of fun i j ↦
        ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
          Complex.exp (-z * (τ i j : ℂ)) :=
  by rfl

@[simp]
theorem delayJacobian_apply (σ : ℝ) {ι : Type*} (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) (i j : ι) :
    delayJacobian σ W τ H Ω ϕ z i j =
      ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
        Complex.exp (-z * (τ i j : ℂ)) :=
  by rfl

@[simp 1100]
theorem delayJacobian_zero_apply (σ : ℝ) {ι : Type*} (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i j : ι) :
    delayJacobian σ W τ H Ω ϕ 0 i j =
      ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) := by
  simp only [delayJacobian_apply, neg_zero, zero_mul, Complex.exp_zero, mul_one]

/-- Uniform phase translations $\phi \mapsto \phi + c$ leave
`Papers.arxiv_2609_08619.delayJacobian`
invariant. -/
@[simp]
theorem delayJacobian_add_const (σ : ℝ) {ι : Type*} (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) (z : ℂ) :
    delayJacobian σ W τ H Ω (fun k ↦ ϕ k + c) z = delayJacobian σ W τ H Ω ϕ z := by
  ext i j
  simp only [delayJacobian_apply, phaseLagMatrix_add_const]

/-- Row sum $k_i = \sum_j \sigma W_{ij} H'(A_{ij})$ of the zero-eigenvalue delay-Jacobian at
node $i$. -/
noncomputable def rowSumZero (σ : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j)

theorem rowSumZero_def (σ : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i : ι) :
    rowSumZero σ W τ H Ω ϕ i = ∑ j : ι, σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) :=
  by rfl

/-- Coercing `Papers.arxiv_2609_08619.rowSumZero` to $\mathbb{C}$ matches the $i$-th row sum
$\sum_j \mathcal{J}_{ij}(0)$ of `Papers.arxiv_2609_08619.delayJacobian` at $z = 0$. -/
theorem coe_rowSumZero_eq_sum_delayJacobian_zero (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (i : ι) :
    (rowSumZero σ W τ H Ω ϕ i : ℂ) = ∑ j : ι, delayJacobian σ W τ H Ω ϕ 0 i j := by
  rw [rowSumZero_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [delayJacobian_zero_apply]

/-- Uniform phase translations $\phi \mapsto \phi + c$ leave
`Papers.arxiv_2609_08619.rowSumZero`
invariant. -/
@[simp]
theorem rowSumZero_add_const (σ : ℝ) {ι : Type*} [Fintype ι] (W τ : ι → ι → ℝ)
    (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) :
    rowSumZero σ W τ H Ω (fun k ↦ ϕ k + c) = rowSumZero σ W τ H Ω ϕ := by
  funext i
  simp only [rowSumZero_def, phaseLagMatrix_add_const]

/-- Complex delay graph-Laplacian matrix
$\mathcal{L}_{ij}(z) = \delta_{ij} \sum_k \mathcal{J}_{ik}(0) - \mathcal{J}_{ij}(z)$. -/
noncomputable def delayLaplacian (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i ↦ (rowSumZero σ W τ H Ω ϕ i : ℂ)) - delayJacobian σ W τ H Ω ϕ z

theorem delayLaplacian_def (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    delayLaplacian σ W τ H Ω ϕ z =
      Matrix.diagonal (fun i ↦ (rowSumZero σ W τ H Ω ϕ i : ℂ)) - delayJacobian σ W τ H Ω ϕ z :=
  by rfl

theorem delayLaplacian_apply (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) (i j : ι) :
    delayLaplacian σ W τ H Ω ϕ z i j =
      (if i = j then (rowSumZero σ W τ H Ω ϕ i : ℂ) else 0) -
        delayJacobian σ W τ H Ω ϕ z i j := by
  simp only [delayLaplacian_def, Matrix.sub_apply, Matrix.diagonal_apply]

@[simp]
theorem delayLaplacian_add_const (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) (z : ℂ) :
    delayLaplacian σ W τ H Ω (fun k ↦ ϕ k + c) z = delayLaplacian σ W τ H Ω ϕ z := by
  simp only [delayLaplacian_def, rowSumZero_add_const, delayJacobian_add_const]

/-- Entrywise action of `Papers.arxiv_2609_08619.delayLaplacian` on a vector
$u : \iota \to \mathbb{C}$. -/
theorem delayLaplacian_mulVec_apply (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) (u : ι → ℂ) (i : ι) :
    Matrix.mulVec (delayLaplacian σ W τ H Ω ϕ z) u i =
      (rowSumZero σ W τ H Ω ϕ i : ℂ) * u i -
        ∑ j : ι, delayJacobian σ W τ H Ω ϕ z i j * u j := by
  rw [delayLaplacian_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  rfl

/-- Characteristic matrix $z I_N + \mathcal{L}(z)$ governing the linear stability spectrum. -/
noncomputable def charMatrix (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  z • (1 : Matrix ι ι ℂ) + delayLaplacian σ W τ H Ω ϕ z

theorem charMatrix_def (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    charMatrix σ W τ H Ω ϕ z = z • (1 : Matrix ι ι ℂ) + delayLaplacian σ W τ H Ω ϕ z :=
  by rfl

theorem charMatrix_apply (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) (i j : ι) :
    charMatrix σ W τ H Ω ϕ z i j =
      (if i = j then z + (rowSumZero σ W τ H Ω ϕ i : ℂ) else 0) -
        delayJacobian σ W τ H Ω ϕ z i j := by
  rw [charMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    delayLaplacian_apply]
  split_ifs with hij <;> simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
  ring

@[simp]
theorem charMatrix_add_const (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) (z : ℂ) :
    charMatrix σ W τ H Ω (fun k ↦ ϕ k + c) z = charMatrix σ W τ H Ω ϕ z := by
  simp only [charMatrix_def, delayLaplacian_add_const]

theorem charMatrix_zero (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) :
    charMatrix σ W τ H Ω ϕ 0 = delayLaplacian σ W τ H Ω ϕ 0 := by
  simp only [charMatrix_def, zero_smul, zero_add]

/-- Entrywise action of `Papers.arxiv_2609_08619.charMatrix` on a vector
$u : \iota \to \mathbb{C}$. -/
theorem charMatrix_mulVec_apply (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) (u : ι → ℂ) (i : ι) :
    Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u i =
      z * u i + (rowSumZero σ W τ H Ω ϕ i : ℂ) * u i -
        ∑ j : ι, delayJacobian σ W τ H Ω ϕ z i j * u j := by
  rw [charMatrix_def, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, delayLaplacian_mulVec_apply]
  ring

/-- Characteristic determinant $\mathcal{E}(z) = \det[z I_N + \mathcal{L}(z)]$. -/
noncomputable def charDet (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) : ℂ :=
  (charMatrix σ W τ H Ω ϕ z).det

theorem charDet_def (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    charDet σ W τ H Ω ϕ z = (charMatrix σ W τ H Ω ϕ z).det :=
  by rfl

/-- Uniform phase translations $\phi \mapsto \phi + c$ leave `Papers.arxiv_2609_08619.charDet`
invariant. -/
@[simp]
theorem charDet_add_const (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (c : ℝ) (z : ℂ) :
    charDet σ W τ H Ω (fun k ↦ ϕ k + c) z = charDet σ W τ H Ω ϕ z := by
  simp only [charDet_def, charMatrix_add_const]

end SpectralOperators

/-! ### Separable exponential modes and phase-shift zero eigenvalue -/

section ExponentialModes

/-- Separable exponential perturbation mode $\delta\theta_i(t) = u_i \mathrm{e}^{z t}$. -/
noncomputable def expMode {ι : Type*} (u : ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) : ℂ :=
  u i * Complex.exp (z * (t : ℂ))

theorem expMode_def {ι : Type*} (u : ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) :
    expMode u z t i = u i * Complex.exp (z * (t : ℂ)) :=
  by rfl

@[simp]
theorem expMode_apply {ι : Type*} (u : ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) :
    expMode u z t i = u i * Complex.exp (z * (t : ℂ)) :=
  by rfl

/-- Time derivative of a separable exponential mode:
$\frac{\mathrm{d}}{\mathrm{d}t}(u_i \mathrm{e}^{z t}) = z u_i \mathrm{e}^{z t}$. -/
theorem hasDerivAt_expMode {ι : Type*} (u : ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) :
    HasDerivAt (fun r : ℝ ↦ expMode u z r i) (z * expMode u z t i) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ z * (r : ℂ)) z t := by
    simpa only [Complex.ofReal_one, mul_one] using ((hasDerivAt_id' t).ofReal_comp).const_mul z
  have hexp : HasDerivAt (fun r : ℝ ↦ u i * Complex.exp (z * (r : ℂ)))
      (u i * (Complex.exp (z * (t : ℂ)) * z)) t :=
    (hlin.cexp).const_mul (u i)
  refine hexp.congr_deriv ?_
  rw [expMode_apply]
  ring

private lemma complex_linearized_rhs_expMode (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ)
    (u : ι → ℂ) (z : ℂ) (t : ℝ) (i : ι) :
    (∑ j : ι, ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
        (expMode u z (t - τ i j) j - expMode u z t i)) =
      (∑ j : ι, (delayJacobian σ W τ H Ω ϕ z i j * u j -
        delayJacobian σ W τ H Ω ϕ 0 i j * u i)) * Complex.exp (z * (t : ℂ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Complex.exp (z * ((t - τ i j : ℝ) : ℂ)) =
      Complex.exp (-z * (τ i j : ℂ)) * Complex.exp (z * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [delayJacobian_zero_apply, delayJacobian_apply]
  simp only [expMode_apply, hexp]
  ring

/-- Separable exponential modes solve the complexified linearized phase DDE if and only if the
amplitude vector $u$ satisfies the spectral eigenvalue equation
$z u_i = \sum_j [\mathcal{J}_{ij}(z) u_j - \mathcal{J}_{ij}(0) u_i]$. -/
theorem expMode_linearized_iff_delayJacobian (σ : ℝ) {ι : Type*} [Fintype ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (u : ι → ℂ) (z : ℂ) :
    (∀ (t : ℝ) (i : ι),
      HasDerivAt (fun r : ℝ ↦ expMode u z r i)
        (∑ j : ι, ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
          (expMode u z (t - τ i j) j - expMode u z t i)) t) ↔
      (∀ i : ι, z * u i = ∑ j : ι,
        (delayJacobian σ W τ H Ω ϕ z i j * u j -
          delayJacobian σ W τ H Ω ϕ 0 i j * u i)) := by
  constructor
  · intro h i
    have h0 := (hasDerivAt_expMode u z 0 i).unique (h 0 i)
    rw [complex_linearized_rhs_expMode] at h0
    simpa only [expMode_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using h0
  · intro h t i
    refine (hasDerivAt_expMode u z t i).congr_deriv ?_
    rw [complex_linearized_rhs_expMode, ← h i, expMode_apply]
    ring

/-- The spectral amplitude equation
$z u_i = \sum_j [\mathcal{J}_{ij}(z) u_j - \mathcal{J}_{ij}(0) u_i]$ holds for all $i$ if and
only if $u$ lies in the kernel of `Papers.arxiv_2609_08619.charMatrix σ W τ H Ω ϕ z`. -/
theorem delayJacobian_eq_iff_mulVec_charMatrix (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (u : ι → ℂ) (z : ℂ) :
    (∀ i : ι, z * u i = ∑ j : ι,
      (delayJacobian σ W τ H Ω ϕ z i j * u j -
        delayJacobian σ W τ H Ω ϕ 0 i j * u i)) ↔
      Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u = 0 := by
  have hrow (i : ι) :
      Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u i =
        z * u i - ∑ j : ι,
          (delayJacobian σ W τ H Ω ϕ z i j * u j - delayJacobian σ W τ H Ω ϕ 0 i j * u i) := by
    rw [charMatrix_mulVec_apply, coe_rowSumZero_eq_sum_delayJacobian_zero,
      Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  constructor
  · intro h
    ext i
    rw [hrow i, ← h i, sub_self, Pi.zero_apply]
  · intro h i
    have hi : Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u i = 0 := congrFun h i
    rw [hrow i, sub_eq_zero] at hi
    exact hi

/-- Separable exponential-mode equivalence: $\delta\theta_i(t) = u_i \mathrm{e}^{z t}$ solves the
complexified linearized phase DDE if and only if $(z I_N + \mathcal{L}(z)) u = 0$. -/
theorem expMode_linearized_iff_mulVec_charMatrix (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (u : ι → ℂ) (z : ℂ) :
    (∀ (t : ℝ) (i : ι),
      HasDerivAt (fun r : ℝ ↦ expMode u z r i)
        (∑ j : ι, ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
          (expMode u z (t - τ i j) j - expMode u z t i)) t) ↔
      Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u = 0 :=
  (expMode_linearized_iff_delayJacobian σ W τ H Ω ϕ u z).trans
    (delayJacobian_eq_iff_mulVec_charMatrix σ W τ H Ω ϕ u z)

/-- Taking the real part of a separable exponential kernel mode
$u \in \ker(z I_N + \mathcal{L}(z))$
produces a genuine real solution of `Papers.arxiv_2609_08619.IsLinearizedPhaseDDESolution`. -/
theorem isLinearizedPhaseDDESolution_re_expMode_of_mulVec_charMatrix
    {σ : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W τ : ι → ι → ℝ} {H : ℝ → ℝ} {Ω : ℝ} {ϕ : ι → ℝ} {u : ι → ℂ} {z : ℂ}
    (hu : Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u = 0) :
    IsLinearizedPhaseDDESolution σ W τ H Ω ϕ (fun t i ↦ (expMode u z t i).re) := by
  have hcm := (expMode_linearized_iff_mulVec_charMatrix σ W τ H Ω ϕ u z).mpr hu
  rw [isLinearizedPhaseDDESolution_iff]
  intro t i
  have hre : HasDerivAt (fun r : ℝ ↦ Complex.reCLM (expMode u z r i))
      (Complex.reCLM (∑ j : ι, ((σ * W i j * deriv H (phaseLagMatrix τ Ω ϕ i j) : ℝ) : ℂ) *
        (expMode u z (t - τ i j) j - expMode u z t i))) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcm t i)
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, map_sum, Complex.re_ofReal_mul, Complex.sub_re,
    linearizedPhaseRHS_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A nontrivial separable exponential mode $(u, z)$ with $u \neq 0$ exists if and only if the
characteristic determinant $\mathcal{E}(z)$ vanishes. -/
theorem exists_ne_zero_mulVec_charMatrix_iff_charDet_eq_zero
    (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) (z : ℂ) :
    (∃ u : ι → ℂ, u ≠ 0 ∧ Matrix.mulVec (charMatrix σ W τ H Ω ϕ z) u = 0) ↔
      charDet σ W τ H Ω ϕ z = 0 := by
  rw [charDet_def, Matrix.exists_mulVec_eq_zero_iff]

/-- Phase-shift zero-mode eigenvector: the all-ones vector $(1, \ldots, 1)$ lies in
$\ker \mathcal{L}(0)$. -/
theorem delayLaplacian_zero_mulVec_ones
    (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) :
    Matrix.mulVec (delayLaplacian σ W τ H Ω ϕ 0) (fun _ ↦ (1 : ℂ)) = 0 := by
  ext i
  rw [delayLaplacian_mulVec_apply, coe_rowSumZero_eq_sum_delayJacobian_zero, Pi.zero_apply]
  simp only [mul_one, sub_self]

/-- On any nonempty network, $\lambda = 0$ is always a zero of the characteristic determinant
$\mathcal{E}(\lambda) = \det[\lambda I_N + \mathcal{L}(\lambda)]$. -/
theorem charDet_zero
    (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W τ : ι → ι → ℝ) (H : ℝ → ℝ) (Ω : ℝ) (ϕ : ι → ℝ) :
    charDet σ W τ H Ω ϕ 0 = 0 := by
  refine (exists_ne_zero_mulVec_charMatrix_iff_charDet_eq_zero σ W τ H Ω ϕ 0).mp ?_
  refine ⟨fun _ ↦ (1 : ℂ), ?_, ?_⟩
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : (1 : ℂ) = 0 := congrFun h i₀
    exact one_ne_zero h1
  · rw [charMatrix_zero]
    exact delayLaplacian_zero_mulVec_ones σ W τ H Ω ϕ

end ExponentialModes

end Papers.arxiv_2609_08619
