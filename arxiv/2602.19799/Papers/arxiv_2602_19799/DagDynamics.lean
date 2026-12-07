module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19799.PathLifting
public import Papers.arxiv_2602_19799.ToyExamples

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# General-DAG Local Loss Factorization and Lifted Gradient-Flow Dynamics

This module formalizes the general-DAG local loss factorization `eq:loss_factorization` (Section 3,
`new_file.tex:437-441`) on constant-activation open regions and the concrete DAG instantiations of
the lifted gradient-flow, preconditioned lifted-flow, and natural-gradient lifted-flow ODEs
(`eq:path_dyn`, Section 4, `new_file.tex:460-472`, and Appendix B, `new_file.tex:949-969`) for
Arthur Lebeurrier, Titouan Vayer, and Rémi Gribonval, *Path-conditioned training: a principled way
to rescale ReLU neural networks* (`arXiv:2602.19799v2`), proved under standard Lean axioms.

## Main declarations

- **General-DAG empirical loss & local factorization (`eq:loss_factorization`)**:
  `dagEmpiricalLoss`, `dagEmpiricalLoss_def`, `dagNetOut_eq_activationCoeffMatrix_mulVec`,
  `exists_open_nhds_dagNetOut_eq_mulVec_pathLift`, `exists_open_nhds_dagLoss_factorization`,
  `exists_open_nhds_dagEmpiricalLoss_factorization`.
- **Concrete DAG lifted gradient-flow ODEs (`eq:path_dyn`, Appendix B)**:
  `dagPathKernel_eq_pathKernel`, `dag_lifted_gradient_flow_ode`,
  `dag_preconditioned_lifted_flow_ode`, `dag_natural_gradient_lifted_flow_ode`,
  `dag_hasFDerivAt_of_local_factorization`, `dag_lifted_gradient_flow_ode_of_local_factorization`.

## Source correspondence

- `new_file.tex`:
  - Section 3 (`eq:output_factorization`, `eq:loss_factorization`, lines 424–441):
    `dagNetOut_eq_activationCoeffMatrix_mulVec`, `exists_open_nhds_dagNetOut_eq_mulVec_pathLift`,
    `exists_open_nhds_dagLoss_factorization`, `exists_open_nhds_dagEmpiricalLoss_factorization`.
  - Section 4 (`eq:path_dyn`, lines 459–472) & Appendix B (`sec:GDPhiSpace`, lines 949–969):
    `dag_lifted_gradient_flow_ode`, `dag_preconditioned_lifted_flow_ode`,
    `dag_natural_gradient_lifted_flow_ode`, `dag_hasFDerivAt_of_local_factorization`,
    `dag_lifted_gradient_flow_ode_of_local_factorization`.
-/

namespace Papers.arxiv_2602_19799

open scoped Matrix

public section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-! ### 1. General-DAG Local Output and Loss Factorization (`eq:loss_factorization`) -/

/-- Empirical risk of a ReLU DAG network on a finite dataset `(xs, ys)` with per-sample loss
`sampleLoss`. -/
noncomputable def dagEmpiricalLoss (hG : G.IsAcyclic) {ι : Type*} [Fintype ι]
    (sampleLoss : (OutNeuron G → ℝ) → (OutNeuron G → ℝ) → ℝ)
    (xs : ι → V → ℝ) (ys : ι → OutNeuron G → ℝ) (θ : DagParam G → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, sampleLoss (dagNetOut G hG θ (xs s)) (ys s)

/-- Definitional unfolding of `dagEmpiricalLoss`. -/
theorem dagEmpiricalLoss_def (hG : G.IsAcyclic) {ι : Type*} [Fintype ι]
    (sampleLoss : (OutNeuron G → ℝ) → (OutNeuron G → ℝ) → ℝ)
    (xs : ι → V → ℝ) (ys : ι → OutNeuron G → ℝ) (θ : DagParam G → ℝ) :
    dagEmpiricalLoss G hG sampleLoss xs ys θ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, sampleLoss (dagNetOut G hG θ (xs s)) (ys s) := by
  rfl

/-- Matrix-vector form of the DAG output factorization (`eq:output_factorization`):
`f_θ(x) = Z(x, θ) *ᵥ Φ(θ)`. -/
theorem dagNetOut_eq_activationCoeffMatrix_mulVec (hG : G.IsAcyclic)
    (θ : DagParam G → ℝ) (x : V → ℝ) :
    let _ := fintypeOutputPath G hG
    dagNetOut G hG θ x = activationCoeffMatrix G hG θ x *ᵥ pathLift G θ := by
  intro _
  ext v
  simp only [dagNetOut_def, activationCoeffMatrix_def, Matrix.mulVec, dotProduct]
  rw [evalDagNet_out_eq_sum_pathLift G hG θ x v.2]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- **Locally constant activation pattern on a finite dataset**: if all hidden pre-activations of
`θ₀` are nonzero on every sample `xs s` (`s : ι`), then there is an open neighborhood `Ω` of `θ₀`
on which `dagNetOut G hG θ (xs s)` depends on `θ` purely linearly through `pathLift G θ`, with
fixed activation coefficient matrix `activationCoeffMatrix G hG θ₀ (xs s)`. -/
theorem exists_open_nhds_dagNetOut_eq_mulVec_pathLift (hG : G.IsAcyclic)
    {ι : Type*} [Finite ι] (xs : ι → V → ℝ) {θ₀ : DagParam G → ℝ}
    (hθ₀ : ∀ s : ι, NonZeroPreAct G hG θ₀ (xs s)) :
    let _ := fintypeOutputPath G hG
    ∃ Ω : Set (DagParam G → ℝ), IsOpen Ω ∧ θ₀ ∈ Ω ∧
      ∀ θ ∈ Ω, ∀ s : ι,
        dagNetOut G hG θ (xs s) = activationCoeffMatrix G hG θ₀ (xs s) *ᵥ pathLift G θ := by
  intro _
  have hev_all : ∀ᶠ θ in nhds θ₀, ∀ (s : ι) (v : OutNeuron G) (p : OutputPath G),
      pathInputCoeff G hG θ (xs s) v.1 p = pathInputCoeff G hG θ₀ (xs s) v.1 p := by
    rw [Filter.eventually_all]
    intro s
    rw [Filter.eventually_all]
    intro v
    rw [Filter.eventually_all]
    intro p
    exact eventuallyEq_pathInputCoeff_of_nonZeroPreAct G hG (hθ₀ s) v.1 p
  obtain ⟨Ω, hΩ_sub, hΩ_open, hθ₀_mem⟩ := mem_nhds_iff.mp hev_all
  refine ⟨Ω, hΩ_open, hθ₀_mem, fun θ hθ s ↦ ?_⟩
  rw [dagNetOut_eq_activationCoeffMatrix_mulVec G hG θ (xs s)]
  ext v
  simp only [Matrix.mulVec, dotProduct, activationCoeffMatrix_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hΩ_sub hθ s v p]

/-- **General-DAG local loss factorization (`eq:loss_factorization`, `new_file.tex:437-441`)**:
for any acyclic ReLU DAG `G`, finite dataset `xs : ι → V → ℝ`, arbitrary dataset loss functional
`loss : (ι → OutNeuron G → ℝ) → ℝ`, and parameter `θ₀` with nonzero hidden pre-activations across
the dataset, there exist an open neighborhood `Ω` of `θ₀` and an explicit lifted loss
`ℓ : (OutputPath G → ℝ) → ℝ` (constructed from the locally constant activation matrices
`activationCoeffMatrix G hG θ₀ (xs s)`) such that
`loss (fun s ↦ dagNetOut G hG θ (xs s)) = ℓ (pathLift G θ)` for all `θ ∈ Ω`. -/
theorem exists_open_nhds_dagLoss_factorization (hG : G.IsAcyclic)
    {ι : Type*} [Finite ι] (xs : ι → V → ℝ)
    (loss : (ι → OutNeuron G → ℝ) → ℝ) {θ₀ : DagParam G → ℝ}
    (hθ₀ : ∀ s : ι, NonZeroPreAct G hG θ₀ (xs s)) :
    let _ := fintypeOutputPath G hG
    ∃ (Ω : Set (DagParam G → ℝ)) (ℓ : (OutputPath G → ℝ) → ℝ),
      IsOpen Ω ∧ θ₀ ∈ Ω ∧
      (∀ z : OutputPath G → ℝ,
        ℓ z = loss (fun s ↦ activationCoeffMatrix G hG θ₀ (xs s) *ᵥ z)) ∧
      ∀ θ ∈ Ω, loss (fun s ↦ dagNetOut G hG θ (xs s)) = ℓ (pathLift G θ) := by
  intro _
  obtain ⟨Ω, hΩ_open, hθ₀_mem, hΩ_out⟩ :=
    exists_open_nhds_dagNetOut_eq_mulVec_pathLift G hG xs hθ₀
  refine ⟨Ω, fun z ↦ loss (fun s ↦ activationCoeffMatrix G hG θ₀ (xs s) *ᵥ z),
    hΩ_open, hθ₀_mem, fun _ ↦ rfl, fun θ hθ ↦ ?_⟩
  congr 1
  ext s
  exact congrFun (hΩ_out θ hθ s) _

/-- **Empirical-risk specialization of `eq:loss_factorization`**: on an open neighborhood `Ω` of
`θ₀`, `dagEmpiricalLoss G hG sampleLoss xs ys θ` factors as `ℓ (pathLift G θ)`. -/
theorem exists_open_nhds_dagEmpiricalLoss_factorization (hG : G.IsAcyclic)
    {ι : Type*} [Fintype ι]
    (sampleLoss : (OutNeuron G → ℝ) → (OutNeuron G → ℝ) → ℝ)
    (xs : ι → V → ℝ) (ys : ι → OutNeuron G → ℝ) {θ₀ : DagParam G → ℝ}
    (hθ₀ : ∀ s : ι, NonZeroPreAct G hG θ₀ (xs s)) :
    let _ := fintypeOutputPath G hG
    ∃ (Ω : Set (DagParam G → ℝ)) (ℓ : (OutputPath G → ℝ) → ℝ),
      IsOpen Ω ∧ θ₀ ∈ Ω ∧
      (∀ z : OutputPath G → ℝ,
        ℓ z = (Fintype.card ι : ℝ)⁻¹ *
          ∑ s : ι, sampleLoss (activationCoeffMatrix G hG θ₀ (xs s) *ᵥ z) (ys s)) ∧
      ∀ θ ∈ Ω, dagEmpiricalLoss G hG sampleLoss xs ys θ = ℓ (pathLift G θ) := by
  intro _
  exact exists_open_nhds_dagLoss_factorization G hG xs
    (fun preds ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ s : ι, sampleLoss (preds s) (ys s)) hθ₀

/-! ### 2. Concrete DAG Lifted Gradient-Flow ODEs (`eq:path_dyn`, Appendix B) -/

/-- `dagPathKernel G θ` coincides with `pathKernel (pathLiftJacobian G θ)`. -/
theorem dagPathKernel_eq_pathKernel (hG : G.IsAcyclic) (θ : DagParam G → ℝ) :
    let _ := fintypeOutputPath G hG
    dagPathKernel G θ = pathKernel (pathLiftJacobian G θ) := by
  intro _
  rw [dagPathKernel_def, pathKernel_def]

/-- **Concrete DAG lifted gradient-flow ODE (`eq:path_dyn`, `new_file.tex:460-472`)**:
for any acyclic ReLU DAG `G`, if a parameter trajectory `θ(t)` follows `-∇L(θ(t))` where
`∇L(θ) = ∂Φ(θ)ᵀ *ᵥ ∇ℓ(Φ(θ))`, then the lifted path trajectory `z(t) = Φ(θ(t))` satisfies
`z'(t) = -P_{θ(t)} *ᵥ ∇ℓ(z(t))`, with `P_θ = dagPathKernel G θ = ∂Φ(θ) ∂Φ(θ)ᵀ`. -/
theorem dag_lifted_gradient_flow_ode (hG : G.IsAcyclic)
    {θ : ℝ → DagParam G → ℝ}
    {gradL : (DagParam G → ℝ) → DagParam G → ℝ}
    {gradEll : (OutputPath G → ℝ) → OutputPath G → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-(gradL (θ t))) t)
    (hgradL : let _ := fintypeOutputPath G hG
      ∀ x, gradL x = (pathLiftJacobian G x)ᵀ *ᵥ gradEll (pathLift G x)) :
    let _ := fintypeOutputPath G hG
    HasDerivAt (fun s ↦ pathLift G (θ s))
      (-(dagPathKernel G (θ t) *ᵥ gradEll (pathLift G (θ t)))) t := by
  intro _
  rw [dagPathKernel_eq_pathKernel G hG (θ t)]
  exact lifted_gradient_flow_ode (Φ := pathLift G) (J := pathLiftJacobian G) hθ
    (pathLift_hasFDerivAt G hG (θ t)) hgradL

/-- **Concrete DAG preconditioned lifted gradient-flow ODE (`eq:phi_noneuclidean_gradient_flow`,
Appendix B)**: if `θ'(t) = -M(θ(t)) *ᵥ ∇L(θ(t))` with `∇L(θ) = ∂Φ(θ)ᵀ *ᵥ ∇ℓ(Φ(θ))`, then
`z'(t) = -(∂Φ(θ(t)) M(θ(t)) ∂Φ(θ(t))ᵀ) *ᵥ ∇ℓ(z(t))`. -/
theorem dag_preconditioned_lifted_flow_ode (hG : G.IsAcyclic)
    {θ : ℝ → DagParam G → ℝ}
    {M : (DagParam G → ℝ) → Matrix (DagParam G) (DagParam G) ℝ}
    {gradL : (DagParam G → ℝ) → DagParam G → ℝ}
    {gradEll : (OutputPath G → ℝ) → OutputPath G → ℝ} {t : ℝ}
    (hθ : HasDerivAt θ (-(M (θ t) *ᵥ gradL (θ t))) t)
    (hgradL : let _ := fintypeOutputPath G hG
      ∀ x, gradL x = (pathLiftJacobian G x)ᵀ *ᵥ gradEll (pathLift G x)) :
    let _ := fintypeOutputPath G hG
    HasDerivAt (fun s ↦ pathLift G (θ s))
      (-((pathLiftJacobian G (θ t) * M (θ t) * (pathLiftJacobian G (θ t))ᵀ) *ᵥ
        gradEll (pathLift G (θ t)))) t := by
  intro _
  exact preconditioned_lifted_flow_ode (Φ := pathLift G) (J := pathLiftJacobian G) hθ
    (pathLift_hasFDerivAt G hG (θ t)) hgradL

/-- **Concrete DAG natural-gradient lifted flow ODE (`eq:natural_gradient_flow`, Appendix B)**:
preconditioning by the Moore–Penrose pseudoinverse `G_θ⁺ = (∂Φ(θ)ᵀ ∂Φ(θ))⁺` projects the lifted
gradient orthogonally onto `im(∂Φ(θ))` via `naturalGradProj (pathLiftJacobian G (θ t))`. -/
theorem dag_natural_gradient_lifted_flow_ode (hG : G.IsAcyclic)
    {θ : ℝ → DagParam G → ℝ}
    {gradL : (DagParam G → ℝ) → DagParam G → ℝ}
    {gradEll : (OutputPath G → ℝ) → OutputPath G → ℝ} {t : ℝ}
    (hθ : let _ := fintypeOutputPath G hG
      HasDerivAt θ
        (-(((pathLiftJacobian G (θ t))ᵀ * pathLiftJacobian G (θ t)).pinv *ᵥ gradL (θ t))) t)
    (hgradL : let _ := fintypeOutputPath G hG
      ∀ x, gradL x = (pathLiftJacobian G x)ᵀ *ᵥ gradEll (pathLift G x)) :
    let _ := fintypeOutputPath G hG
    HasDerivAt (fun s ↦ pathLift G (θ s))
      (-(naturalGradProj (pathLiftJacobian G (θ t)) *ᵥ gradEll (pathLift G (θ t)))) t := by
  intro _
  exact natural_gradient_lifted_flow_ode (Φ := pathLift G) (J := pathLiftJacobian G) hθ
    (pathLift_hasFDerivAt G hG (θ t)) hgradL

/-- **Chain-rule parameter gradient from local loss factorization (`eq:loss_factorization`)**:
if `L = ℓ ∘ pathLift G` on an open neighborhood `Ω` of `θ` and `ℓ` has Fréchet gradient `gradEll`
at `pathLift G θ`, then `L` has Fréchet gradient `(pathLiftJacobian G θ)ᵀ *ᵥ gradEll` at `θ`. -/
theorem dag_hasFDerivAt_of_local_factorization (hG : G.IsAcyclic)
    {Ω : Set (DagParam G → ℝ)} (hΩ : IsOpen Ω)
    {L : (DagParam G → ℝ) → ℝ} {ℓ : (OutputPath G → ℝ) → ℝ}
    (hfac : ∀ θ' ∈ Ω, L θ' = ℓ (pathLift G θ'))
    {θ : DagParam G → ℝ} (hθ : θ ∈ Ω) {gradEll : OutputPath G → ℝ}
    (hℓ : let _ := fintypeOutputPath G hG
      HasFDerivAt ℓ
        (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ gradEll)) (pathLift G θ)) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt L
      (LinearMap.toContinuousLinearMap
        (dotProductBilin ℝ ℝ ((pathLiftJacobian G θ)ᵀ *ᵥ gradEll))) θ := by
  intro _
  have hcomp : HasFDerivAt (fun θ' ↦ ℓ (pathLift G θ'))
      ((LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ gradEll)).comp
        (LinearMap.toContinuousLinearMap (pathLiftJacobian G θ).mulVecLin)) θ :=
    hℓ.comp θ (pathLift_hasFDerivAt G hG θ)
  have heq : ((LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ gradEll)).comp
      (LinearMap.toContinuousLinearMap (pathLiftJacobian G θ).mulVecLin)) =
      LinearMap.toContinuousLinearMap
        (dotProductBilin ℝ ℝ ((pathLiftJacobian G θ)ᵀ *ᵥ gradEll)) := by
    ext v
    change gradEll ⬝ᵥ (pathLiftJacobian G θ *ᵥ v) = ((pathLiftJacobian G θ)ᵀ *ᵥ gradEll) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [heq] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ.mem_nhds hθ) hfac)

/-- **Combined local loss factorization and DAG lifted gradient flow (`eq:loss_factorization` +
`eq:path_dyn`)**: on an open constant-activation region `Ω` where `L = ℓ ∘ pathLift G`, any
trajectory `θ` with `θ t ∈ Ω` following the exact negative parameter gradient of `L` induces
the path-kernel ODE `z'(t) = -P_{θ(t)} *ᵥ ∇ℓ(z(t))` on `z(s) = pathLift G (θ s)`. -/
theorem dag_lifted_gradient_flow_ode_of_local_factorization (hG : G.IsAcyclic)
    {Ω : Set (DagParam G → ℝ)} (hΩ : IsOpen Ω)
    {L : (DagParam G → ℝ) → ℝ} {ℓ : (OutputPath G → ℝ) → ℝ}
    (hfac : ∀ θ' ∈ Ω, L θ' = ℓ (pathLift G θ'))
    {θ : ℝ → DagParam G → ℝ} {t : ℝ} (hθ_mem : θ t ∈ Ω)
    {gradEll : OutputPath G → ℝ}
    (hℓ : let _ := fintypeOutputPath G hG
      HasFDerivAt ℓ
        (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ gradEll)) (pathLift G (θ t)))
    (hθ : let _ := fintypeOutputPath G hG
      HasDerivAt θ (-((pathLiftJacobian G (θ t))ᵀ *ᵥ gradEll)) t) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt L
      (LinearMap.toContinuousLinearMap
        (dotProductBilin ℝ ℝ ((pathLiftJacobian G (θ t))ᵀ *ᵥ gradEll))) (θ t) ∧
    HasDerivAt (fun s ↦ pathLift G (θ s))
      (-(dagPathKernel G (θ t) *ᵥ gradEll)) t := by
  intro _
  refine ⟨dag_hasFDerivAt_of_local_factorization G hG hΩ hfac hθ_mem hℓ, ?_⟩
  exact dag_lifted_gradient_flow_ode G hG (gradL := fun x ↦ (pathLiftJacobian G x)ᵀ *ᵥ gradEll)
    (gradEll := fun _ ↦ gradEll) hθ (fun _ ↦ rfl)

end

end Papers.arxiv_2602_19799
