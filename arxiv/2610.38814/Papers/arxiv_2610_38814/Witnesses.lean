module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Roohi and Christopher J. McDevitt,
   "Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
   lid-driven cavity", arXiv:2610.38814 (v1), https://arxiv.org/abs/2610.38814. Original paper
   copyright (c) 2026 Ehsan Roohi, Christopher J. McDevitt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2610_38814.CavityProblem
public import Papers.arxiv_2610_38814.CollocationAndOptimization
public import Papers.arxiv_2610_38814.SpectralAndMetrics
public import Papers.arxiv_2610_38814.StreamfunctionAnsatz
public import Papers.arxiv_2610_38814.VorticityDepthAndTables

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Vacuity and Domain-Object Witnesses for the Deep-Cavity PINN Formalization

This module instantiates the main definitions, architectural predicates, PDE governing equations,
hard boundary constraints, regional collocation maps, weak Helmholtz variational solvers, and
stagnation-point criteria on concrete, non-degenerate objects from the `D / W = 5`, `Re = 1000`
deep lid-driven cavity formulation of Roohi and McDevitt (`arXiv:2610.38814v1`):

1. **Six-layer width-64 `tanh` MLP witness (`deepCavityWitnessNet`)**:
   explicit 7-layer feedforward `NeuralNetwork.ANN` with non-zero weights and biases across all
   layers, `dims = [2, 64, 64, 64, 64, 64, 64, 2]`, `paramCount = 21122`, `C^∞` transformed
   fields on `standardPINNConfig 1000`, exact lid and stationary-wall velocity boundary conditions,
   and exact pointwise incompressibility.
2. **Analytical steady incompressible Navier--Stokes solutions**:
   - `poiseuilleCavityU`, `poiseuilleCavityV`, `poiseuilleCavityP`: parabolic viscous shear flow on
     `standardCavityDomain 1000` with non-zero viscous diffusion `Re⁻¹ Δu`, non-zero pressure
     gradient, non-zero linear vorticity `ω = 2y - 1`, and `TauCeti.PDE.IsClassicalNavierStokesOn`
     bridge verification.
   - `vortexCavityU`, `vortexCavityV`, `vortexCavityP`: two-dimensional rotational vortex flow on
     `standardCavityDomain 1000` with non-zero 2D advection, non-zero vorticity `ω = -2`, non-zero
     pressure Laplacian `∇²p = 2`, and an interior elliptic stagnation point at `(1/2, -3/2)`
     (`det(J) = 1 > 0`).
   - `saddleFlowU`, `saddleFlowV`, `saddleFlowP`: hyperbolic saddle stagnation flow on
     `standardCavityDomain 1000` with `det(J) = -1 < 0` and opposite-sign real eigenvalues `±1`.
3. **Regional collocation, weak Helmholtz, and self-scaled Broyden witnesses**:
   interior logarithmic lower-corner samples excluding the `0.02 W` upper-corner disks and
   yielding strictly positive upper-corner mask values, weak Helmholtz coercivity, existence, and
   uniqueness on `EuclideanSpace ℝ (Fin 2)`, and positive-definite `2 × 2` self-scaled Broyden
   descent.

## Main declarations

* `deepCavityWitnessNet`, `isDeepCavityMLP_deepCavityWitnessNet`,
  `Papers.arxiv_2610_38814.deepCavityWitnessNet_paramCount`,
  `Papers.arxiv_2610_38814.deepCavityWitnessNet_hard_constraints`.
* `Papers.arxiv_2610_38814.poiseuilleCavityU`, `Papers.arxiv_2610_38814.poiseuilleCavityV`,
  `poiseuilleCavityP`, `poiseuilleCavity_isSteadyNavierStokes`,
  `Papers.arxiv_2610_38814.poiseuilleCavity_classicalNavierStokes`.
* `Papers.arxiv_2610_38814.vortexCavityU`, `Papers.arxiv_2610_38814.vortexCavityV`,
  `vortexCavityP`, `vortexCavity_isSteadyNavierStokes`,
  `Papers.arxiv_2610_38814.vortexCavity_stagnation_elliptic`.
* `Papers.arxiv_2610_38814.saddleFlowU`, `Papers.arxiv_2610_38814.saddleFlowV`,
  `Papers.arxiv_2610_38814.saddleFlowP`, `Papers.arxiv_2610_38814.saddleFlow_isSteadyNavierStokes`,
  `Papers.arxiv_2610_38814.saddleFlow_stagnation_saddle`.
* `Papers.arxiv_2610_38814.lowerCornerSample_mem_interior_and_masked`,
  `helmholtzWitness_existsUnique`, `ssbWitness_descent`.
* `Papers.arxiv_2610_38814.depthAmplitudeU_O_h_sq_witness`,
  `Papers.arxiv_2610_38814.depthAmplitudeOmega_O_h_sq_witness`,
  `Papers.arxiv_2610_38814.depthAmplitudeP_O_h_sq_witness`,
  `Papers.arxiv_2610_38814.depthAmplitude_and_energyFraction_nonzero_witness`,
  `Papers.arxiv_2610_38814.generalAspectMasks_witness`,
  `Papers.arxiv_2610_38814.metrics_and_config_nonzero_witness`.

## Source correspondence

* `main.tex`, Sections 2--5 (`arXiv:2610.38814v1`).
-/

public section

namespace Papers.arxiv_2610_38814

/-! ### Non-Degenerate 6 × 64 Tanh Neural Network Witness -/

/-- Helper affine layer constructor with diagonal weight `0.05`, off-diagonal weight `0.01`,
and non-zero biases for constructing `deepCavityWitnessNet`. -/
@[expose] noncomputable def witnessAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (0.05 : ℝ) else 0.01
  bias := fun i ↦ if (i : ℕ) = 0 then (0.1 : ℝ) else -0.02

/-- Concrete 6-hidden-layer, width-64 `Real.tanh` neural network with non-zero weights and
biases across all 7 affine layers (`dims = [2, 64, 64, 64, 64, 64, 64, 2]`). -/
@[expose] noncomputable def deepCavityWitnessNet : NeuralNetwork.ANN :=
  ⟨2, 2,
    .cons (witnessAffineLayer 2 64) <|
    .cons (witnessAffineLayer 64 64) <|
    .cons (witnessAffineLayer 64 64) <|
    .cons (witnessAffineLayer 64 64) <|
    .cons (witnessAffineLayer 64 64) <|
    .cons (witnessAffineLayer 64 64) <|
    .single (witnessAffineLayer 64 2)⟩

/-- Input dimension `2` of `deepCavityWitnessNet`. -/
lemma deepCavityWitnessNet_inDim : deepCavityWitnessNet.inDim = 2 := rfl

/-- Output dimension `2` of `deepCavityWitnessNet`. -/
lemma deepCavityWitnessNet_outDim : deepCavityWitnessNet.outDim = 2 := rfl

/-- `deepCavityWitnessNet` satisfies the deep-cavity 6 × 64 MLP architecture predicate. -/
theorem isDeepCavityMLP_deepCavityWitnessNet :
    IsDeepCavityMLP deepCavityWitnessNet := rfl

/-- `deepCavityWitnessNet` has exact trainable parameter count `21122`. -/
theorem deepCavityWitnessNet_paramCount :
    deepCavityWitnessNet.paramCount = 21122 :=
  paramCount_of_isDeepCavityMLP isDeepCavityMLP_deepCavityWitnessNet

/-- Non-degeneracy of `deepCavityWitnessNet`: the first-layer weight entry `(0, 0)` is
strictly nonzero (`0.05 ≠ 0`). -/
theorem deepCavityWitnessNet_weight_nontrivial :
    (deepCavityWitnessNet.layerAt 0).weight ⟨0, by decide⟩ ⟨0, by decide⟩ = 0.05 := by
  simp [deepCavityWitnessNet, witnessAffineLayer]

/-- Full hard-constraint instantiation of `deepCavityWitnessNet` on `standardPINNConfig 1000`
(`W = 1`, `D = 5`, `Re = 1000`): `C^∞` smoothness of the transformed streamfunction and pressure,
exact incompressibility everywhere on `ℝ²`, exact Gaussian-regularized lid velocity, and exact
no-slip velocity on all three stationary walls. -/
theorem deepCavityWitnessNet_hard_constraints :
    let cfg := standardPINNConfig 1000
    let Npsi := netStreamOutput deepCavityWitnessNet
      deepCavityWitnessNet_inDim deepCavityWitnessNet_outDim
    let Np := netPressureOutput deepCavityWitnessNet
      deepCavityWitnessNet_inDim deepCavityWitnessNet_outDim
    ContDiff ℝ ⊤ (Function.uncurry (transformedStreamfunction cfg Npsi)) ∧
    ContDiff ℝ ⊤ (Function.uncurry (transformedPressure cfg Np)) ∧
    (∀ x y : ℝ, curriedDiv2D (ansatzVelU cfg Npsi) (ansatzVelV cfg Npsi) x y = 0) ∧
    (∀ x : ℝ, ansatzVelU cfg Npsi x 1 = lidSpeed 1 (Real.sqrt 0.001) x ∧
      ansatzVelV cfg Npsi x 1 = 0) ∧
    (∀ x y : ℝ, x = 0 ∨ x = 1 ∨ y = -4 →
      ansatzVelU cfg Npsi x y = 0 ∧ ansatzVelV cfg Npsi x y = 0) := by
  intro cfg Npsi Np
  have hphys : IsPhysicalCavity cfg.domain :=
    isPhysicalCavity_standardCavityDomain (by norm_num)
  obtain ⟨hψ, hdiv, htop, hstat⟩ := @ansatz_net_hard_constraints cfg hphys deepCavityWitnessNet
    deepCavityWitnessNet_inDim deepCavityWitnessNet_outDim
  have hp : ContDiff ℝ ⊤ (Function.uncurry (transformedPressure cfg Np)) :=
    contDiff_transformedPressure cfg (contDiff_netPressureOutput deepCavityWitnessNet
      deepCavityWitnessNet_inDim deepCavityWitnessNet_outDim)
  have hW : cfg.domain.W = 1 := rfl
  have hD : cfg.domain.D = 5 := rfl
  have hdx : cfg.domain.dx = Real.sqrt 0.001 := rfl
  refine ⟨hψ, hp, hdiv, ?_, ?_⟩
  · simpa [hW, hdx] using htop
  · intro x y hwall
    have hwall' : x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D := by
      rcases hwall with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hW.symm)
      · exact Or.inr (Or.inr (by norm_num [hD]))
    exact hstat x y hwall'

/-! ### Analytical Steady Incompressible Navier--Stokes Witnesses -/

/-- Horizontal velocity of a steady parabolic viscous shear flow `u(x, y) = y (1 - y)`. -/
noncomputable def poiseuilleCavityU (_x y : ℝ) : ℝ := y * (1 - y)

/-- Vertical velocity `v(x, y) = 0` of the steady parabolic viscous shear flow. -/
def poiseuilleCavityV (_x _y : ℝ) : ℝ := 0

/-- Linear pressure `p(x, y) = -(2 / Re) x` balancing viscous diffusion in the steady
parabolic shear flow. -/
noncomputable def poiseuilleCavityP (Re x _y : ℝ) : ℝ := -(2 / Re) * x

/-- Exact steady incompressible Navier--Stokes verification for `(poiseuilleCavityU,
poiseuilleCavityV, poiseuilleCavityP Re)` on any `CavityDomain` with `Re ≠ 0` (including
`standardCavityDomain 1000`), exercising the viscous Laplacian `Re⁻¹ Δu = -2 / Re ≠ 0` and
pressure gradient `∂_x p = -2 / Re ≠ 0`. -/
theorem poiseuilleCavity_isSteadyNavierStokes (G : CavityDomain) (hRe : G.Re ≠ 0) :
    IsSteadyNavierStokesSolution G poiseuilleCavityU poiseuilleCavityV
      (poiseuilleCavityP G.Re) := by
  have hux : ∀ x y, curriedPartialX poiseuilleCavityU x y = 0 := by
    intro x y
    rw [curriedPartialX_apply]
    exact deriv_const x (y * (1 - y))
  have huy : ∀ x y, curriedPartialY poiseuilleCavityU x y = 1 - 2 * y := by
    intro x y
    rw [curriedPartialY_apply]
    have hd := (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
    have hd' : HasDerivAt (fun y' ↦ poiseuilleCavityU x y') (1 - 2 * y) y :=
      (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ by
        dsimp [poiseuilleCavityU, Pi.mul_apply, Pi.sub_apply, id])).congr_deriv (by
        dsimp [Pi.sub_apply, id]; ring)
    exact hd'.deriv
  have huyy : ∀ x y, curriedPartialYY poiseuilleCavityU x y = -2 := by
    intro x y
    rw [curriedPartialYY_apply]
    have hfn : (fun y' ↦ curriedPartialY poiseuilleCavityU x y') = fun y' ↦ 1 - 2 * y' :=
      funext (huy x)
    rw [hfn]
    have hd := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).const_mul 2)
    have hd' : HasDerivAt (fun y' : ℝ ↦ 1 - 2 * y') (-2) y :=
      (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ by
        dsimp [Pi.sub_apply, id])).congr_deriv (by ring)
    exact hd'.deriv
  have hvx : ∀ x y, curriedPartialX poiseuilleCavityV x y = 0 := fun x y ↦
    curriedPartialX_const 0 x y
  have hvy : ∀ x y, curriedPartialY poiseuilleCavityV x y = 0 := fun x y ↦
    curriedPartialY_const 0 x y
  have hvxx : ∀ x y, curriedPartialXX poiseuilleCavityV x y = 0 := fun x y ↦
    curriedPartialXX_const 0 x y
  have hvyy : ∀ x y, curriedPartialYY poiseuilleCavityV x y = 0 := fun x y ↦
    curriedPartialYY_const 0 x y
  have hpx : ∀ x y, curriedPartialX (poiseuilleCavityP G.Re) x y = -(2 / G.Re) := by
    intro x y
    rw [curriedPartialX_apply]
    have hd : HasDerivAt (fun x' : ℝ ↦ -(2 / G.Re) * x') (-(2 / G.Re)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 / G.Re))
    exact hd.deriv
  have hpy : ∀ x y, curriedPartialY (poiseuilleCavityP G.Re) x y = 0 := fun x y ↦
    curriedPartialY_const (-(2 / G.Re) * x) x y
  refine ⟨?_, ?_, ?_, fun x y _ ↦ ⟨?_, ?_, ?_⟩⟩
  · change ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.2 * (1 - q.2)) (cavityInterior G)
    fun_prop
  · change ContDiffOn ℝ 2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cavityInterior G)
    fun_prop
  · change ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ -(2 / G.Re) * q.1) (cavityInterior G)
    fun_prop
  · rw [curriedDiv2D_apply, hux x y, hvy x y, add_zero]
  · rw [steadyMomentumResidualX_apply, curriedPartialXX_apply]
    have hux_fn : (fun x' ↦ curriedPartialX poiseuilleCavityU x' y) = fun _ ↦ 0 :=
      funext fun x' ↦ hux x' y
    rw [hux_fn, deriv_const, hux x y, huyy x y, hpx x y]
    simp only [poiseuilleCavityV, mul_zero, zero_add]
    field_simp
    ring
  · rw [steadyMomentumResidualY_apply, hvx x y, hvy x y, hvxx x y, hvyy x y, hpy x y]
    ring

/-- Bridge verification: `(poiseuilleCavityU, poiseuilleCavityV, poiseuilleCavityP 1000)`
satisfies `TauCeti.PDE.IsClassicalNavierStokesOn` on the lifted `standardCavityDomain 1000`
interior. -/
theorem poiseuilleCavity_classicalNavierStokes :
    let G := standardCavityDomain 1000
    TauCeti.PDE.IsClassicalNavierStokesOn G.Re⁻¹ 0 Set.univ
      {q : EuclideanSpace ℝ (Fin 2) | (q 0, q 1) ∈ cavityInterior G}
      (fun tx ↦ toTauCetiVelocity poiseuilleCavityU poiseuilleCavityV tx.2)
      (fun tx ↦ toTauCetiPressure (poiseuilleCavityP G.Re) tx.2) := by
  intro G
  exact isClassicalNavierStokesOn_of_isSteadyNavierStokesSolution G
    (poiseuilleCavity_isSteadyNavierStokes G (by norm_num [G]))

/-- Horizontal velocity `u(x, y) = y + 3 / 2` of an exact steady rotational vortex flow centered
at `(1 / 2, -3 / 2) ∈ (0, 1) × (-4, 1)`. -/
noncomputable def vortexCavityU (_x y : ℝ) : ℝ := y + 3 / 2

/-- Vertical velocity `v(x, y) = -(x - 1 / 2)` of the steady rotational vortex flow. -/
noncomputable def vortexCavityV (x _y : ℝ) : ℝ := -(x - 1 / 2)

/-- Radial quadratic pressure `p(x, y) = (1 / 2) ((x - 1 / 2)² + (y + 3 / 2)²)` balancing
centrifugal acceleration in the steady rotational vortex flow (`∇²p = 2`). -/
noncomputable def vortexCavityP (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 + (y + 3 / 2) ^ 2)

/-- Exact steady incompressible Navier--Stokes verification for `(vortexCavityU,
vortexCavityV, vortexCavityP)` on any `CavityDomain` (including `standardCavityDomain 1000`). -/
theorem vortexCavity_isSteadyNavierStokes (G : CavityDomain) :
    IsSteadyNavierStokesSolution G vortexCavityU vortexCavityV vortexCavityP := by
  have hux : ∀ x y, curriedPartialX vortexCavityU x y = 0 := fun x y ↦
    curriedPartialX_const (y + 3 / 2) x y
  have huy : ∀ x y, curriedPartialY vortexCavityU x y = 1 := by
    intro x y
    rw [curriedPartialY_apply]
    exact ((hasDerivAt_id y).add_const (3 / 2 : ℝ)).deriv
  have hvx : ∀ x y, curriedPartialX vortexCavityV x y = -1 := by
    intro x y
    rw [curriedPartialX_apply]
    exact ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).neg.deriv
  have hvy : ∀ x y, curriedPartialY vortexCavityV x y = 0 := fun x y ↦
    curriedPartialY_const (-(x - 1 / 2)) x y
  have hpx : ∀ x y, curriedPartialX vortexCavityP x y = x - 1 / 2 := by
    intro x y
    rw [curriedPartialX_apply]
    have hd := (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2 |>.add_const
      ((y + 3 / 2) ^ 2)).const_mul (1 / 2 : ℝ)
    have hd1 : HasDerivAt (fun x' ↦ vortexCavityP x' y)
        ((1 / 2 : ℝ) * (↑2 * (id x - 1 / 2) ^ (2 - 1) * 1)) x :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ by
        dsimp [vortexCavityP, Pi.pow_apply, id])
    exact (hd1.congr_deriv (by dsimp [id]; ring)).deriv
  have hpy : ∀ x y, curriedPartialY vortexCavityP x y = y + 3 / 2 := by
    intro x y
    rw [curriedPartialY_apply]
    have hd := (((hasDerivAt_id y).add_const (3 / 2 : ℝ)).pow 2 |>.const_add
      ((x - 1 / 2) ^ 2)).const_mul (1 / 2 : ℝ)
    have hd1 : HasDerivAt (fun y' ↦ vortexCavityP x y')
        ((1 / 2 : ℝ) * (↑2 * (id y + 3 / 2) ^ (2 - 1) * 1)) y :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ by
        dsimp [vortexCavityP, Pi.pow_apply, id])
    exact (hd1.congr_deriv (by dsimp [id]; ring)).deriv
  refine ⟨?_, ?_, ?_, fun x y _ ↦ ⟨?_, ?_, ?_⟩⟩
  · change ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.2 + 3 / 2) (cavityInterior G)
    fun_prop
  · change ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ -(q.1 - 1 / 2)) (cavityInterior G)
    fun_prop
  · change ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * ((q.1 - 1 / 2) ^ 2 + (q.2 + 3 / 2) ^ 2)) (cavityInterior G)
    fun_prop
  · rw [curriedDiv2D_apply, hux x y, hvy x y, add_zero]
  · rw [steadyMomentumResidualX_apply, curriedPartialXX_apply, curriedPartialYY_apply]
    have h1 : (fun x' ↦ curriedPartialX vortexCavityU x' y) = fun _ ↦ 0 :=
      funext fun x' ↦ hux x' y
    have h2 : (fun y' ↦ curriedPartialY vortexCavityU x y') = fun _ ↦ 1 :=
      funext fun y' ↦ huy x y'
    rw [h1, h2, deriv_const, deriv_const, hux x y, huy x y, hpx x y]
    simp only [vortexCavityV]
    ring
  · rw [steadyMomentumResidualY_apply, curriedPartialXX_apply, curriedPartialYY_apply]
    have h1 : (fun x' ↦ curriedPartialX vortexCavityV x' y) = fun _ ↦ -1 :=
      funext fun x' ↦ hvx x' y
    have h2 : (fun y' ↦ curriedPartialY vortexCavityV x y') = fun _ ↦ 0 :=
      funext fun y' ↦ hvy x y'
    rw [h1, h2, deriv_const, deriv_const, hvx x y, hvy x y, hpy x y]
    simp only [vortexCavityU]
    ring

/-- Exact steady incompressible Navier--Stokes verification, non-zero vorticity `ω = -2`,
non-zero pressure Laplacian `∇²p = 2`, and interior elliptic stagnation classification
(`det(J) = 1 > 0`) for the rotational vortex flow at `(1 / 2, -3 / 2)` on
`standardCavityDomain 1000`. -/
theorem vortexCavity_stagnation_elliptic :
    let G := standardCavityDomain 1000
    IsSteadyNavierStokesSolution G vortexCavityU vortexCavityV vortexCavityP ∧
    (1 / 2, -3 / 2) ∈ cavityInterior G ∧
    vortexCavityU (1 / 2) (-3 / 2) = 0 ∧
    vortexCavityV (1 / 2) (-3 / 2) = 0 ∧
    scalarVorticity vortexCavityU vortexCavityV (1 / 2) (-3 / 2) = -2 ∧
    curriedLaplacian2D vortexCavityP (1 / 2) (-3 / 2) = 2 ∧
    ∀ lam : ℝ, 0 < Matrix.det
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        velJacobian vortexCavityU vortexCavityV (1 / 2) (-3 / 2)) := by
  intro G
  have hux : ∀ x y, curriedPartialX vortexCavityU x y = 0 := fun x y ↦
    curriedPartialX_const (y + 3 / 2) x y
  have huy : ∀ x y, curriedPartialY vortexCavityU x y = 1 := by
    intro x y
    rw [curriedPartialY_apply]
    exact ((hasDerivAt_id y).add_const (3 / 2 : ℝ)).deriv
  have hvx : ∀ x y, curriedPartialX vortexCavityV x y = -1 := by
    intro x y
    rw [curriedPartialX_apply]
    exact ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).neg.deriv
  have hvy : ∀ x y, curriedPartialY vortexCavityV x y = 0 := fun x y ↦
    curriedPartialY_const (-(x - 1 / 2)) x y
  have hpx : ∀ x y, curriedPartialX vortexCavityP x y = x - 1 / 2 := by
    intro x y
    rw [curriedPartialX_apply]
    have hd := (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2 |>.add_const
      ((y + 3 / 2) ^ 2)).const_mul (1 / 2 : ℝ)
    have hd1 : HasDerivAt (fun x' ↦ vortexCavityP x' y)
        ((1 / 2 : ℝ) * (↑2 * (id x - 1 / 2) ^ (2 - 1) * 1)) x :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ by
        dsimp [vortexCavityP, Pi.pow_apply, id])
    exact (hd1.congr_deriv (by dsimp [id]; ring)).deriv
  have hpy : ∀ x y, curriedPartialY vortexCavityP x y = y + 3 / 2 := by
    intro x y
    rw [curriedPartialY_apply]
    have hd := (((hasDerivAt_id y).add_const (3 / 2 : ℝ)).pow 2 |>.const_add
      ((x - 1 / 2) ^ 2)).const_mul (1 / 2 : ℝ)
    have hd1 : HasDerivAt (fun y' ↦ vortexCavityP x y')
        ((1 / 2 : ℝ) * (↑2 * (id y + 3 / 2) ^ (2 - 1) * 1)) y :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ by
        dsimp [vortexCavityP, Pi.pow_apply, id])
    exact (hd1.congr_deriv (by dsimp [id]; ring)).deriv
  have hdiv : curriedDiv2D vortexCavityU vortexCavityV (1 / 2) (-3 / 2) = 0 := by
    rw [curriedDiv2D_apply, hux, hvy, add_zero]
  have hmem : (1 / 2, -3 / 2) ∈ cavityInterior G := by
    rw [mem_cavityInterior_iff]
    norm_num [G]
  have hu0 : vortexCavityU (1 / 2) (-3 / 2) = 0 := by norm_num [vortexCavityU]
  have hv0 : vortexCavityV (1 / 2) (-3 / 2) = 0 := by norm_num [vortexCavityV]
  have hω : scalarVorticity vortexCavityU vortexCavityV (1 / 2) (-3 / 2) = -2 := by
    rw [scalarVorticity_apply, hvx, huy]
    norm_num
  have hlapP : curriedLaplacian2D vortexCavityP (1 / 2) (-3 / 2) = 2 := by
    rw [curriedLaplacian2D_apply, curriedPartialXX_apply, curriedPartialYY_apply]
    have h1 : (fun x' ↦ curriedPartialX vortexCavityP x' (-3 / 2)) =
        fun x' ↦ id x' - 1 / 2 :=
      funext fun x' ↦ hpx x' (-3 / 2)
    have h2 : (fun y' ↦ curriedPartialY vortexCavityP (1 / 2) y') =
        fun y' ↦ id y' + 3 / 2 :=
      funext fun y' ↦ hpy (1 / 2) y'
    rw [h1, h2, ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).deriv,
      ((hasDerivAt_id (-3 / 2 : ℝ)).add_const (3 / 2 : ℝ)).deriv]
    norm_num
  have hdet : 0 < Matrix.det (velJacobian vortexCavityU vortexCavityV (1 / 2) (-3 / 2)) := by
    rw [Matrix.det_fin_two]
    simp only [velJacobian_apply, Matrix.of_apply, hux, huy, hvx, hvy]
    norm_num
  exact ⟨vortexCavity_isSteadyNavierStokes G, hmem, hu0, hv0, hω, hlapP,
    stagnation_elliptic_of_det_pos hdiv hdet⟩

/-- Horizontal velocity `u(x, y) = x - 1 / 2` of an exact steady hyperbolic saddle stagnation
flow centered at `(1 / 2, -3 / 2) ∈ (0, 1) × (-4, 1)`. -/
noncomputable def saddleFlowU (x _y : ℝ) : ℝ := x - 1 / 2

/-- Vertical velocity `v(x, y) = -(y + 3 / 2)` of the steady hyperbolic saddle stagnation flow. -/
noncomputable def saddleFlowV (_x y : ℝ) : ℝ := -(y + 3 / 2)

/-- Harmonic quadratic pressure `p(x, y) = -(1 / 2) ((x - 1 / 2)² + (y + 3 / 2)²)` balancing
irrotational strain acceleration in the steady hyperbolic saddle flow (`∇²p = -2`). -/
noncomputable def saddleFlowP (x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((x - 1 / 2) ^ 2 + (y + 3 / 2) ^ 2)

/-- Exact steady incompressible Navier--Stokes verification for `(saddleFlowU, saddleFlowV,
saddleFlowP)` on any `CavityDomain` (including `standardCavityDomain 1000`). -/
theorem saddleFlow_isSteadyNavierStokes (G : CavityDomain) :
    IsSteadyNavierStokesSolution G saddleFlowU saddleFlowV saddleFlowP := by
  have hux : ∀ x y, curriedPartialX saddleFlowU x y = 1 := by
    intro x y
    rw [curriedPartialX_apply]
    exact ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).deriv
  have huy : ∀ x y, curriedPartialY saddleFlowU x y = 0 := fun x y ↦
    curriedPartialY_const (x - 1 / 2) x y
  have hvx : ∀ x y, curriedPartialX saddleFlowV x y = 0 := fun x y ↦
    curriedPartialX_const (-(y + 3 / 2)) x y
  have hvy : ∀ x y, curriedPartialY saddleFlowV x y = -1 := by
    intro x y
    rw [curriedPartialY_apply]
    exact ((hasDerivAt_id y).add_const (3 / 2 : ℝ)).neg.deriv
  have hpx : ∀ x y, curriedPartialX saddleFlowP x y = -(x - 1 / 2) := by
    intro x y
    rw [curriedPartialX_apply]
    have hd := (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2 |>.add_const
      ((y + 3 / 2) ^ 2)).const_mul (-(1 / 2 : ℝ))
    have hd1 : HasDerivAt (fun x' ↦ saddleFlowP x' y)
        (-(1 / 2 : ℝ) * (↑2 * (id x - 1 / 2) ^ (2 - 1) * 1)) x :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ by
        dsimp [saddleFlowP, Pi.pow_apply, id])
    exact (hd1.congr_deriv (by dsimp [id]; ring)).deriv
  have hpy : ∀ x y, curriedPartialY saddleFlowP x y = -(y + 3 / 2) := by
    intro x y
    rw [curriedPartialY_apply]
    have hd := (((hasDerivAt_id y).add_const (3 / 2 : ℝ)).pow 2 |>.const_add
      ((x - 1 / 2) ^ 2)).const_mul (-(1 / 2 : ℝ))
    have hd1 : HasDerivAt (fun y' ↦ saddleFlowP x y')
        (-(1 / 2 : ℝ) * (↑2 * (id y + 3 / 2) ^ (2 - 1) * 1)) y :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ by
        dsimp [saddleFlowP, Pi.pow_apply, id])
    exact (hd1.congr_deriv (by dsimp [id]; ring)).deriv
  refine ⟨?_, ?_, ?_, fun x y _ ↦ ⟨?_, ?_, ?_⟩⟩
  · change ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.1 - 1 / 2) (cavityInterior G)
    fun_prop
  · change ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ -(q.2 + 3 / 2)) (cavityInterior G)
    fun_prop
  · change ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) * ((q.1 - 1 / 2) ^ 2 + (q.2 + 3 / 2) ^ 2)) (cavityInterior G)
    fun_prop
  · rw [curriedDiv2D_apply, hux x y, hvy x y, add_neg_cancel]
  · rw [steadyMomentumResidualX_apply, curriedPartialXX_apply, curriedPartialYY_apply]
    have h1 : (fun x' ↦ curriedPartialX saddleFlowU x' y) = fun _ ↦ 1 :=
      funext fun x' ↦ hux x' y
    have h2 : (fun y' ↦ curriedPartialY saddleFlowU x y') = fun _ ↦ 0 :=
      funext fun y' ↦ huy x y'
    rw [h1, h2, deriv_const, deriv_const, hux x y, huy x y, hpx x y]
    simp only [saddleFlowU]
    ring
  · rw [steadyMomentumResidualY_apply, curriedPartialXX_apply, curriedPartialYY_apply]
    have h1 : (fun x' ↦ curriedPartialX saddleFlowV x' y) = fun _ ↦ 0 :=
      funext fun x' ↦ hvx x' y
    have h2 : (fun y' ↦ curriedPartialY saddleFlowV x y') = fun _ ↦ -1 :=
      funext fun y' ↦ hvy x y'
    rw [h1, h2, deriv_const, deriv_const, hvx x y, hvy x y, hpy x y]
    simp only [saddleFlowV]
    ring

/-- Hyperbolic saddle stagnation flow `(saddleFlowU, saddleFlowV, saddleFlowP)` solving the
steady Navier--Stokes equations on `standardCavityDomain 1000` with interior saddle stagnation
point `(1 / 2, -3 / 2)`, `det(J) = -1 < 0`, and opposite-sign real eigenvalues
`λ₊ = 1 > 0 > -1 = λ₋`. -/
theorem saddleFlow_stagnation_saddle :
    let G := standardCavityDomain 1000
    IsSteadyNavierStokesSolution G saddleFlowU saddleFlowV saddleFlowP ∧
    (1 / 2, -3 / 2) ∈ cavityInterior G ∧
    saddleFlowU (1 / 2) (-3 / 2) = 0 ∧
    saddleFlowV (1 / 2) (-3 / 2) = 0 ∧
    curriedDiv2D saddleFlowU saddleFlowV (1 / 2) (-3 / 2) = 0 ∧
    Matrix.det (velJacobian saddleFlowU saddleFlowV (1 / 2) (-3 / 2)) = -1 ∧
    ∃ lamPlus lamMinus : ℝ,
      lamMinus < 0 ∧ 0 < lamPlus ∧
      Matrix.det (lamPlus • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        velJacobian saddleFlowU saddleFlowV (1 / 2) (-3 / 2)) = 0 ∧
      Matrix.det (lamMinus • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        velJacobian saddleFlowU saddleFlowV (1 / 2) (-3 / 2)) = 0 := by
  intro G
  have hux : curriedPartialX saddleFlowU (1 / 2) (-3 / 2) = 1 := by
    rw [curriedPartialX_apply]
    exact ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).deriv
  have huy : curriedPartialY saddleFlowU (1 / 2) (-3 / 2) = 0 :=
    curriedPartialY_const ((1 / 2 : ℝ) - 1 / 2) (1 / 2) (-3 / 2)
  have hvx : curriedPartialX saddleFlowV (1 / 2) (-3 / 2) = 0 :=
    curriedPartialX_const (-((-3 / 2 : ℝ) + 3 / 2)) (1 / 2) (-3 / 2)
  have hvy : curriedPartialY saddleFlowV (1 / 2) (-3 / 2) = -1 := by
    rw [curriedPartialY_apply]
    exact ((hasDerivAt_id (-3 / 2 : ℝ)).add_const (3 / 2 : ℝ)).neg.deriv
  have hmem : (1 / 2, -3 / 2) ∈ cavityInterior G := by
    rw [mem_cavityInterior_iff]
    norm_num [G]
  have hu0 : saddleFlowU (1 / 2) (-3 / 2) = 0 := by norm_num [saddleFlowU]
  have hv0 : saddleFlowV (1 / 2) (-3 / 2) = 0 := by norm_num [saddleFlowV]
  have hdiv : curriedDiv2D saddleFlowU saddleFlowV (1 / 2) (-3 / 2) = 0 := by
    rw [curriedDiv2D_apply, hux, hvy, add_neg_cancel]
  have hdet_eq : Matrix.det (velJacobian saddleFlowU saddleFlowV (1 / 2) (-3 / 2)) = -1 := by
    rw [Matrix.det_fin_two]
    simp only [velJacobian_apply, Matrix.of_apply, hux, huy, hvx, hvy]
    norm_num
  exact ⟨saddleFlow_isSteadyNavierStokes G, hmem, hu0, hv0, hdiv, hdet_eq,
    stagnation_saddle_of_det_neg hdiv (by linarith)⟩

/-! ### Regional Collocation, Weak Helmholtz, and Self-Scaled Broyden Witnesses -/

/-- Logarithmic lower-corner collocation sample witness at `r = 0.01 W` and `θ = π / 4` on
`standardCavityDomain 1000`: both lower-left and lower-right points lie strictly inside the open
cavity `(0, 1) × (-4, 1)`, outside the `0.02 W` upper-corner exclusion disks, and have strictly
positive upper-corner mask values. -/
theorem lowerCornerSample_mem_interior_and_masked :
    let qL := lowerLeftCornerMap 5 0.01 (Real.pi / 4)
    let qR := lowerRightCornerMap 1 5 0.01 (Real.pi / 4)
    (qL ∈ cavityInterior (standardCavityDomain 1000) ∧
      upperCornerExcluded 1 0.02 qL.1 qL.2 ∧
      0 < upperCornerMask 1 0.01 qL.1 qL.2) ∧
    (qR ∈ cavityInterior (standardCavityDomain 1000) ∧
      upperCornerExcluded 1 0.02 qR.1 qR.2 ∧
      0 < upperCornerMask 1 0.01 qR.1 qR.2) := by
  intro qL qR
  have htheta_lo : (0.01 : ℝ) ≤ Real.pi / 4 := by linarith [Real.two_le_pi]
  have htheta_hi : Real.pi / 4 ≤ Real.pi / 2 - 0.01 := by linarith [Real.two_le_pi]
  have hL_int := lowerLeftCornerMap_mem_interior (W := 1) (D := 5) (r := 0.01) (θ := Real.pi / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) htheta_lo htheta_hi
  have hR_int := lowerRightCornerMap_mem_interior (W := 1) (D := 5) (r := 0.01) (θ := Real.pi / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) htheta_lo htheta_hi
  have hL_excl := lowerLeftCornerMap_upperCornerExcluded (W := 1) (D := 5) (r := 0.01)
    (θ := Real.pi / 4) one_pos (by norm_num) (by norm_num) (by norm_num) htheta_lo htheta_hi
  have hR_excl := lowerRightCornerMap_upperCornerExcluded (W := 1) (D := 5) (r := 0.01)
    (θ := Real.pi / 4) one_pos (by norm_num) (by norm_num) (by norm_num) htheta_lo htheta_hi
  dsimp only at hL_int hR_int hL_excl hR_excl
  have hL_lt1 : qL.2 < 1 := by simpa [qL] using hL_int.2.2.2
  have hR_lt1 : qR.2 < 1 := by simpa [qR] using hR_int.2.2.2
  have hL_ne0 : (qL.1, qL.2) ≠ (0, 1) := by
    intro h
    have hy : qL.2 = 1 := congrArg Prod.snd h
    linarith
  have hL_ne1 : (qL.1, qL.2) ≠ (1, 1) := by
    intro h
    have hy : qL.2 = 1 := congrArg Prod.snd h
    linarith
  have hR_ne0 : (qR.1, qR.2) ≠ (0, 1) := by
    intro h
    have hy : qR.2 = 1 := congrArg Prod.snd h
    linarith
  have hR_ne1 : (qR.1, qR.2) ≠ (1, 1) := by
    intro h
    have hy : qR.2 = 1 := congrArg Prod.snd h
    linarith
  refine ⟨⟨?_, ?_, upperCornerMask_pos_of_ne (by norm_num) hL_ne0 hL_ne1⟩,
    ⟨?_, ?_, upperCornerMask_pos_of_ne (by norm_num) hR_ne0 hR_ne1⟩⟩
  · rw [mem_cavityInterior_iff]
    simpa [qL] using hL_int
  · simpa [qL] using hL_excl
  · rw [mem_cavityInterior_iff]
    simpa [qR] using hR_int
  · simpa [qR] using hR_excl

/-- Weak Helmholtz coercivity, existence, and uniqueness witness on the 2D inner product space
`EuclideanSpace ℝ (Fin 2)` at `Δt = 2 × 10⁻⁴`, `Re = 1000` with anisotropic gradient operator
`∇(w₀, w₁) = (2 w₀, 3 w₁)` and non-zero forcing `(1, -2)`. -/
theorem helmholtzWitness_existsUnique :
    let gradOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
          | 0 => (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | 1 => (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    let P : WeakHelmholtzProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      { dt := 2e-4
        Re := 1000
        gradOp := gradOp
        forcing := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -2] }
    ∃! u : EuclideanSpace ℝ (Fin 2), P.IsSolution u := by
  intro gradOp P
  let uStar : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![250 / 1875001, -2000 / 7500009]
  have huStar_sol : P.IsSolution uStar := by
    intro w
    have hPgrad : P.gradOp = gradOp := rfl
    have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 2), gradOp x 0 = 2 * x 0 := fun _ ↦ rfl
    have hgrad1 : ∀ x : EuclideanSpace ℝ (Fin 2), gradOp x 1 = 3 * x 1 := fun _ ↦ rfl
    rw [WeakHelmholtzProblem.bilin_def, hPgrad]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fin.sum_univ_two, hgrad0, hgrad1]
    have hu0 : uStar 0 = 250 / 1875001 := rfl
    have hu1 : uStar 1 = -2000 / 7500009 := rfl
    have hf0 : P.forcing 0 = 1 := rfl
    have hf1 : P.forcing 1 = -2 := rfl
    have hdt : P.dt = 2e-4 := rfl
    have hRe : P.Re = 1000 := rfl
    rw [hu0, hu1, hf0, hf1, hdt, hRe]
    ring
  exact ⟨uStar, huStar_sol, fun u hu ↦
    weakHelmholtz_unique P (by norm_num [P]) (by norm_num [P]) hu huStar_sol⟩

/-- Self-scaled Broyden descent and strong Wolfe curvature witness for `c₂ = 0.9` and a
symmetric positive-definite `2 × 2` inverse-Hessian approximation `H = [[2, 1], [1, 2]]`. -/
theorem ssbWitness_descent :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let g : Fin 2 → ℝ := ![1, -1]
    let gNext : Fin 2 → ℝ := ![0.2, -0.2]
    dotProduct g (ssbSearchDirection H g) < 0 ∧
    0 < dotProduct ((0.5 : ℝ) • ssbSearchDirection H g) (gNext - g) := by
  intro H g gNext
  have hH : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [H]
    · simp only [star_trivial]
      have hsum : dotProduct x (H.mulVec x) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, H]
        ring
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i
        fin_cases i <;> simp [h.1, h.2]
      rcases hne with h0 | h1
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hg : g ≠ 0 := by
    intro h
    have h0 : g 0 = 0 := congrFun h 0
    norm_num [g] at h0
  have hdesc : dotProduct g (ssbSearchDirection H g) < 0 := ssbDescentDirection_neg hH hg
  have hwolfe : |dotProduct gNext (ssbSearchDirection H g)| ≤
      (0.9 : ℝ) * |dotProduct g (ssbSearchDirection H g)| := by
    simp only [ssbSearchDirection_apply, dotProduct, Fin.sum_univ_two, H, g, gNext]
    norm_num
  exact ⟨hdesc, wolfeCurvature_inner_pos (by norm_num) (by norm_num) hdesc hwolfe⟩

/-! ### Depth-Amplitude O(h²), Nonzero Evaluation, General-Mask, and Metric Witnesses -/

/-- Non-degenerate `O(h²)` convergence witness instantiating `discreteDepthAmplitudeU_error_O_h_sq`
on `u(x, h) = x`, `v(x, h) = 1` over `[0, 1]` (`W = 1`, `A_u(0) = √(4 / 3) > 0`). -/
theorem depthAmplitudeU_O_h_sq_witness :
    let u : ℝ → ℝ → ℝ := fun x _ ↦ x
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    0 < depthAmplitudeU 1 u v 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      |discreteDepthAmplitudeU 1 n u v 0 - depthAmplitudeU 1 u v 0| ≤
        C * (intervalIntegral.trapezoidalStep 0 1 n) ^ 2 := by
  intro u v
  have hpos : 0 < depthAmplitudeU 1 u v 0 :=
    depthAmplitudeU_pos (by norm_num) continuousOn_id continuousOn_const
      ⟨1, ⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩
  refine ⟨hpos, discreteDepthAmplitudeU_error_O_h_sq (by norm_num)
    (fun x _ ↦ hasDerivAt_id x) (fun _ _ ↦ hasDerivAt_const _ 1) continuousOn_const
    (fun _ _ ↦ hasDerivAt_const _ 1) (fun _ _ ↦ hasDerivAt_const _ 0) continuousOn_const hpos⟩

/-- Non-degenerate `O(h²)` convergence witness instantiating
`discreteDepthAmplitudeOmega_error_O_h_sq` on `ω(x, h) = x` over `[0, 1]`
(`W = 1`, `A_ω(0) = √(1 / 3) > 0`). -/
theorem depthAmplitudeOmega_O_h_sq_witness :
    let omega : ℝ → ℝ → ℝ := fun x _ ↦ x
    0 < depthAmplitudeOmega 1 omega 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      |discreteDepthAmplitudeOmega 1 n omega 0 - depthAmplitudeOmega 1 omega 0| ≤
        C * (intervalIntegral.trapezoidalStep 0 1 n) ^ 2 := by
  intro omega
  have hpos : 0 < depthAmplitudeOmega 1 omega 0 :=
    depthAmplitudeOmega_pos (by norm_num) continuousOn_id
      ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  refine ⟨hpos, discreteDepthAmplitudeOmega_error_O_h_sq (by norm_num)
    (fun x _ ↦ hasDerivAt_id x) (fun _ _ ↦ hasDerivAt_const _ 1) continuousOn_const hpos⟩

/-- Non-degenerate `O(h²)` convergence witness instantiating
`discreteDepthAmplitudeP_error_O_h_sq` on `p(x, h) = x + 1` over `[0, 1]`
(`W = 1`, `A_p(0) = √(1 / 12) > 0`). -/
theorem depthAmplitudeP_O_h_sq_witness :
    let p : ℝ → ℝ → ℝ := fun x _ ↦ x + 1
    0 < depthAmplitudeP 1 p 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      |discreteDepthAmplitudeP 1 n p 0 - depthAmplitudeP 1 p 0| ≤
        C * (intervalIntegral.trapezoidalStep 0 1 n) ^ 2 := by
  intro p
  have hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x' ↦ p x' 0) 1 x := fun x _ ↦ by
    simpa [p] using (hasDerivAt_id x).add_const (1 : ℝ)
  have hpos : 0 < depthAmplitudeP 1 p 0 :=
    depthAmplitudeP_pos (by norm_num) (continuousOn_id.add continuousOn_const)
      ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num [p]⟩
  refine ⟨hpos, discreteDepthAmplitudeP_error_O_h_sq (by norm_num)
    hp (fun _ _ ↦ hasDerivAt_const _ 1) continuousOn_const hpos⟩

/-- Exact nonzero evaluation witnesses across the strict `module` boundary for
`depthAmplitude{U,P,Omega}`, `discreteHorizontalMeanP`, `discreteDepthAmplitude{U,P,Omega}`,
and `upperEnergyFraction`. -/
theorem depthAmplitude_and_energyFraction_nonzero_witness :
    let u : ℝ → ℝ → ℝ := fun x _ ↦ x
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let p : ℝ → ℝ → ℝ := fun x _ ↦ x + 1
    let omega : ℝ → ℝ → ℝ := fun x _ ↦ x
    depthAmplitudeU 1 u v 0 = Real.sqrt (4 / 3) ∧
    depthAmplitudeOmega 1 omega 0 = Real.sqrt (1 / 3) ∧
    depthAmplitudeP 1 p 0 = Real.sqrt (1 / 12) ∧
    discreteHorizontalMeanP 1 2 p 0 = 3 / 2 ∧
    discreteDepthAmplitudeU 1 2 u v 0 = Real.sqrt (11 / 8) ∧
    discreteDepthAmplitudeP 1 2 p 0 = Real.sqrt (1 / 8) ∧
    discreteDepthAmplitudeOmega 1 2 omega 0 = Real.sqrt (3 / 8) ∧
    upperEnergyFraction (fun h ↦ h + 1) 1 2 = 5 / 8 := by
  intro u v p omega
  have hIntX2 : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
    rw [integral_pow 2]
    norm_num
  have hIntX : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    rw [integral_id]
    norm_num
  have hIntU : ∫ x in (0 : ℝ)..1, (x ^ 2 + (1 : ℝ) ^ 2) = 4 / 3 := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      intervalIntegrable_const]
    simp only [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hIntX2]
    norm_num
  have hMeanP : horizontalMeanPressure 1 p 0 = 3 / 2 := by
    rw [horizontalMeanPressure_def]
    dsimp only [p]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      intervalIntegrable_const]
    simp only [hIntX, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    norm_num
  have hIntP : ∫ x in (0 : ℝ)..1, (x + 1 - (3 / 2 : ℝ)) ^ 2 = 1 / 12 := by
    have hEq : (fun x : ℝ ↦ (x + 1 - (3 / 2 : ℝ)) ^ 2) = fun x ↦ x ^ 2 - x + 1 / 4 := by
      ext x; ring
    rw [hEq, intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 1).sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1)) intervalIntegrable_const,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [hIntX2, hIntX, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hDiscMean : discreteHorizontalMeanP 1 2 p 0 = 3 / 2 := by
    rw [discreteHorizontalMeanP_def]
    simp only [intervalIntegral.compositeTrapezoidal_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, intervalIntegral.trapezoidalRule_def,
      intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, p]
    norm_num
  have hIntE12 : ∫ h in (1 : ℝ)..2, (h + 1) = 5 / 2 := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 1 2)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    norm_num
  have hIntE02 : ∫ h in (0 : ℝ)..2, (h + 1) = 4 := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 2)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    norm_num
  refine ⟨?_, ?_, ?_, hDiscMean, ?_, ?_, ?_, ?_⟩
  · rw [depthAmplitudeU_def]
    simp only [u, v]
    rw [hIntU]
    norm_num
  · rw [depthAmplitudeOmega_def]
    simp only [omega]
    rw [hIntX2]
    norm_num
  · rw [depthAmplitudeP_def, hMeanP]
    simp only [p]
    rw [hIntP]
    norm_num
  · rw [discreteDepthAmplitudeU_def]
    simp only [intervalIntegral.compositeTrapezoidal_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, intervalIntegral.trapezoidalRule_def,
      intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, u, v]
    norm_num
  · rw [discreteDepthAmplitudeP_def, hDiscMean]
    simp only [intervalIntegral.compositeTrapezoidal_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, intervalIntegral.trapezoidalRule_def,
      intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, p]
    norm_num
  · rw [discreteDepthAmplitudeOmega_def]
    simp only [intervalIntegral.compositeTrapezoidal_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, intervalIntegral.trapezoidalRule_def,
      intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, omega]
    norm_num
  · rw [upperEnergyFraction_def, hIntE12, hIntE02]
    norm_num

/-- Generalized `(W, D) ≠ (1, 5)` witness for all four regional evaluation masks at
`(W, D) = (2, 2)`, exercising strict-module unfolding via `inInteriorMask_iff`,
`inUpperLeftMask_iff`, `inCommonFloorMask_iff`, and `inDetailedFloorMask_iff`. -/
theorem generalAspectMasks_witness :
    inInteriorMask 2 2 0.2 1.8 ∧
    inUpperLeftMask 2 2 0.2 1.8 ∧
    inInteriorMask 2 2 1 0.5 ∧
    inCommonFloorMask 2 2 1 0.5 ∧
    inDetailedFloorMask 2 2 1 0.5 ∧
    inCommonFloorMask 2 2 1 1.0 ∧
    ¬ inDetailedFloorMask 2 2 1 1.0 := by
  rw [inUpperLeftMask_iff, inCommonFloorMask_iff, inDetailedFloorMask_iff,
    inCommonFloorMask_iff, inDetailedFloorMask_iff, inInteriorMask_iff, inInteriorMask_iff,
    inInteriorMask_iff]
  norm_num

/-- Strict-module nonzero evaluation witnesses for `vorticityRMS`, `velocityRMS`, `pressureRMS`,
`velocityNRMSE`, `vorticityNRMSE`, `pressureNRMSE`, `spectralTensorEval`, collocation weights,
optimizer schedule, half-envelope config, and nondimensionalization helpers. -/
theorem metrics_and_config_nonzero_witness :
    let R1 : Finset (Fin 2) := {0}
    let R2 : Finset (Fin 2) := {0, 1}
    vorticityRMS 1 2 R2 ![1, 2] ![0, 0] = (1 / 2 : ℝ) * Real.sqrt (5 / 2) ∧
    velocityRMS 2 R1 ![3, 0] ![4, 0] ![0, 0] ![0, 0] = 10 ∧
    pressureRMS 2 3 R1 ![2, 0] ![0, 0] = 36 ∧
    velocityNRMSE R1 ![4, 0] ![0, 0] ![1, 0] ![0, 0] = 3 ∧
    vorticityNRMSE R1 ![4, 0] ![1, 0] = 3 ∧
    pressureNRMSE R1 ![4, 0] ![1, 0] = 3 ∧
    spectralTensorEval 1 (fun _ _ ↦ 1) (fun _ x ↦ x + 1) 1 2 = 24 ∧
    balancedMixtureWeights.wDomain = 0.50 ∧
    refinedPrecursorWeights.wCorner = 0.20 ∧
    detailedWorkflowSchedule.soapSteps = 10000 ∧
    (halfEnvelopePINNConfig 1000).kappa = 2.106 ∧
    nondimCoord 2 3 = 3 / 2 ∧
    nondimVel 4 6 = 3 / 2 ∧
    nondimPressure 2 3 1 19 = 1 ∧
    heightEquiv (standardCavityDomain 1000) 1 = 5 := by
  intro R1 R2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vorticityRMS_def]
    have hcard : R2.card = 2 := by decide
    simp [R2, hcard]
    norm_num
  · rw [velocityRMS_def]
    simp only [R1, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, Matrix.cons_val_zero,
      sub_zero, div_one]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [pressureRMS_def]
    simp [R1]
    norm_num
  · rw [velocityNRMSE_def, velocityRMS_def, velocityRMS_def]
    simp [R1]
    norm_num
  · rw [vorticityNRMSE_def, vorticityRMS_def, vorticityRMS_def]
    simp [R1]
    norm_num
  · rw [pressureNRMSE_def, pressureRMS_def, pressureRMS_def]
    simp [R1]
    norm_num
  · rw [spectralTensorEval_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  · exact balancedMixtureWeights_wDomain
  · exact refinedPrecursorWeights_wCorner
  · exact detailedWorkflowSchedule_soapSteps
  · exact halfEnvelopePINNConfig_kappa_eq 1000
  · rw [nondimCoord_def]
  · rw [nondimVel_def]
    norm_num
  · rw [nondimPressure_def]
    norm_num
  · rw [heightEquiv_apply, heightFromFloor_lid, standardCavityDomain_D]

attribute [nolint defsWithUnderscore]
  witnessAffineLayer deepCavityWitnessNet
  poiseuilleCavityU poiseuilleCavityV poiseuilleCavityP
  vortexCavityU vortexCavityV vortexCavityP
  saddleFlowU saddleFlowV saddleFlowP

end Papers.arxiv_2610_38814
