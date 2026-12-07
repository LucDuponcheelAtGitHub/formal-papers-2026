module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Weiwei Yang, Margaret Capetz,
   Baosen Zhang, "GridSFM: A Foundation Model for Solving AC Optimal Power Flow",
   arXiv:2609.30173 (v1), https://arxiv.org/abs/2609.30173. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30173.FinetunePipeline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Bus PQ Witness and End-to-End Fine-Tuning Pipeline Verification

Non-degenerate 3-bus, 2-generator, 2-branch radial AC-OPF grid (`threeBusGrid : ACOPFGrid 2 2 2`)
hosting a genuine non-controlled PQ load bus (`2 ∉ threeBusGrid.controlledBuses`), jointly
exercising the full GridSFM architecture and physics-informed fine-tuning pipeline:

1. **Non-trivial PQ bus and exact power-flow solution**: `pfResidual` carries both non-slack active
   rows (`Fin 2`) and non-controlled PQ reactive row (`{i // i ∉ controlledBuses}` = `{2}`),
   vanishes at unit flat voltage (`vFree = 1`, `θ = 0`), restores every lifted equality constraint
   (`tildeG_restoreFromPowerFlow_eq_zero`), and satisfies `finetuneLossAtControls_of_feasible_pf`.
2. **Local Implicit Function Theorem (`pfResidual_implicit_state_fderiv_eq`,
   `pfResidual_implicit_adjoint_gradient_eq`)**: proves differentiability of `pfResidualMap`
   around the flat operating point, constructs an explicit invertible Jacobian `threeBusPFJacobian`,
   and extracts a real local branch `ySol` via `ContDiffAt.implicitFunction` on
   `∀ᶠ u in 𝓝 u₀` where `pfResidualMap (ySol u) u = 0` holds locally and fails globally.
3. **Discrete step-halving Newton iteration (`eq:newton`)**: applies
   `exists_newtonStepHalving_of_hasFDerivAt` and `newtonPowerFlowSolve` to a perturbed non-zero
   residual state on `threeBusGrid`.
4. **End-to-end 8-layer `GridSFM` (`H = 4` heads) and Algorithm 1 (`alg:finetune-step`)**:
   instantiates `GridSFMParams` with `nLayers = 8, H = 4`, verifies `forward_mem_bounds`,
   executes `runScenarioPF`, exercises both branches of `dispatchScenarioControlGrad`, and
   verifies `finetuneAdamStep_step` and `finetuneBatchStep`.

## Main declarations

- `Papers.arxiv_2609_30173.threeBusGrid`, `threeBusPFJacobian`, `threeBusGridSFMModel`,
  `threeBusScenario`, `threeBus_ift_and_loss_witness`, `threeBus_pq_pipeline_joint_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.30173v2`): Section III
(`sec:graph-encoding`, `sec:nn-design`, `sec:output`, Appendix B), Section IV (`alg:finetune-step`,
`eq:pf-residual`, `eq:newton`, `eq:finetune-loss`, `eq:grad-routes`).

## Formalization Notes

None in this module; see `Papers/arxiv_2609_30173/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_30173

open Optimization NumericalAnalysis.NonlinearEquations NeuralNetwork Filter
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

section ThreeBusNetwork

/-- Generator placement for the 3-bus network: generator `0` at slack bus `0`, generator `1` at
PV bus `1`, leaving bus `2` as a non-controlled PQ load bus. -/
def threeBusGenBus : Fin 2 ↪ Fin 3 where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective 2

@[simp]
theorem threeBusGenBus_apply (g : Fin 2) : threeBusGenBus g = g.castSucc := by rfl

/-- From-bus endpoints of the two branches `(0, 1)` and `(1, 2)` in `threeBusGrid`. -/
def threeBusSrc : Fin 2 → Fin 3
  | 0 => 0
  | 1 => 1

/-- To-bus endpoints of the two branches `(0, 1)` and `(1, 2)` in `threeBusGrid`. -/
def threeBusDst : Fin 2 → Fin 3
  | 0 => 1
  | 1 => 2

@[simp] theorem threeBusSrc_zero : threeBusSrc 0 = 0 := by rfl
@[simp] theorem threeBusSrc_one : threeBusSrc 1 = 1 := by rfl
@[simp] theorem threeBusDst_zero : threeBusDst 0 = 1 := by rfl
@[simp] theorem threeBusDst_one : threeBusDst 1 = 2 := by rfl

private theorem threeBusBranch_ne (ℓ : Fin 2) : threeBusSrc ℓ ≠ threeBusDst ℓ := by
  fin_cases ℓ <;> decide

private theorem threeBusBranch_inj (ℓ₁ ℓ₂ : Fin 2)
    (h : ({threeBusSrc ℓ₁, threeBusDst ℓ₁} : Finset (Fin 3)) =
      {threeBusSrc ℓ₂, threeBusDst ℓ₂}) : ℓ₁ = ℓ₂ := by
  fin_cases ℓ₁ <;> fin_cases ℓ₂
  · rfl
  · have hmem : (0 : Fin 3) ∈ ({threeBusSrc 0, threeBusDst 0} : Finset (Fin 3)) := by
      simp [threeBusSrc]
    change ({threeBusSrc 0, threeBusDst 0} : Finset (Fin 3)) =
      {threeBusSrc 1, threeBusDst 1} at h
    rw [h] at hmem
    simp [threeBusSrc, threeBusDst] at hmem
  · have hmem : (0 : Fin 3) ∈ ({threeBusSrc 0, threeBusDst 0} : Finset (Fin 3)) := by
      simp [threeBusSrc]
    change ({threeBusSrc 1, threeBusDst 1} : Finset (Fin 3)) =
      {threeBusSrc 0, threeBusDst 0} at h
    rw [← h] at hmem
    simp [threeBusSrc, threeBusDst] at hmem
  · rfl

/-- Susceptance matrix `B` of `threeBusGrid`: passive lossless lines `(0, 1)` and `(1, 2)` with
unit susceptance `B₀₁ = B₁₂ = 1` and zero-shunt diagonal entries `B₀₀ = -1, B₁₁ = -2, B₂₂ = -1`. -/
def threeBusB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    if (i = 0 ∧ k = 0) ∨ (i = 2 ∧ k = 2) then -1
    else if i = 1 ∧ k = 1 then -2
    else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) ∨ (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then 1
    else 0

@[simp]
theorem threeBusB_apply (i k : Fin 3) :
    threeBusB i k =
      if (i = 0 ∧ k = 0) ∨ (i = 2 ∧ k = 2) then -1
      else if i = 1 ∧ k = 1 then -2
      else if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) ∨ (i = 1 ∧ k = 2) ∨ (i = 2 ∧ k = 1) then 1
      else 0 := by rfl

private theorem threeBus_offDiag_zero (i k : Fin 3) (hik : i ≠ k)
    (hno : ∀ ℓ : Fin 2,
      ¬((threeBusSrc ℓ = i ∧ threeBusDst ℓ = k) ∨
        (threeBusSrc ℓ = k ∧ threeBusDst ℓ = i))) :
    (0 : Matrix (Fin 3) (Fin 3) ℝ) i k = 0 ∧ threeBusB i k = 0 := by
  refine ⟨rfl, ?_⟩
  have h0 := hno 0
  have h1 := hno 1
  fin_cases i <;> fin_cases k <;> simp_all [threeBusB]

/-- Non-degenerate 3-bus, 2-generator, 2-branch lossless radial AC-OPF grid (`0` slack, `1` PV,
`2` PQ load bus with `2 ∉ controlledBuses`), with quadratic cost `c_g(p) = p^2 + p`. -/
noncomputable def threeBusGrid : ACOPFGrid 2 2 2 where
  genBus := threeBusGenBus
  branchSrc := threeBusSrc
  branchDst := threeBusDst
  branch_ne := threeBusBranch_ne
  branch_undirected_inj := threeBusBranch_inj
  G := 0
  B := threeBusB
  offDiag_zero_of_no_branch := threeBus_offDiag_zero
  admittanceMag_sq_symm := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [threeBusB]
  pDemand := fun _ ↦ 0
  qDemand := fun _ ↦ 0
  pGenMin := fun _ ↦ -5
  pGenMax := fun _ ↦ 5
  pGenMin_le := fun _ ↦ by norm_num
  qGenMin := fun _ ↦ -5
  qGenMax := fun _ ↦ 5
  qGenMin_le := fun _ ↦ by norm_num
  vMin := fun _ ↦ 1 / 2
  vMax := fun _ ↦ 3 / 2
  vMin_nonneg := fun _ ↦ by norm_num
  vMin_le := fun _ ↦ by norm_num
  sMax := fun _ ↦ 5
  sMax_nonneg := fun _ ↦ by norm_num
  genCost := fun _ p ↦ p ^ 2 + p

@[simp] theorem threeBusGrid_genBus : threeBusGrid.genBus = threeBusGenBus := by rfl
@[simp] theorem threeBusGrid_G : threeBusGrid.G = 0 := by rfl
@[simp] theorem threeBusGrid_B : threeBusGrid.B = threeBusB := by rfl
@[simp] theorem threeBusGrid_pDemand (i : Fin 3) : threeBusGrid.pDemand i = 0 := by rfl
@[simp] theorem threeBusGrid_qDemand (i : Fin 3) : threeBusGrid.qDemand i = 0 := by rfl

theorem two_not_mem_threeBus_controlledBuses :
    (2 : Fin 3) ∉ threeBusGrid.controlledBuses := by
  rw [ACOPFGrid.controlledBuses_def, Finset.mem_insert, Finset.mem_image]
  rintro (h0 | ⟨g, _, hg⟩)
  · exact absurd h0 (by decide)
  · fin_cases g <;> simp only [threeBusGrid_genBus] at hg <;> exact absurd hg (by decide)

theorem mem_threeBus_controlledBuses_iff {i : Fin 3} :
    i ∈ threeBusGrid.controlledBuses ↔ i = 0 ∨ i = 1 := by
  rw [ACOPFGrid.controlledBuses_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨g, _, rfl⟩)
    · exact Or.inl rfl
    · fin_cases g
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, Finset.mem_univ 1, rfl⟩

/-- Unique non-controlled PQ bus index `⟨2, two_not_mem_threeBus_controlledBuses⟩`. -/
def threeBusPQBus : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses} :=
  ⟨2, two_not_mem_threeBus_controlledBuses⟩

theorem threeBus_not_controlled_eq (j : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses}) :
    j = threeBusPQBus := by
  rcases j with ⟨i, hi⟩
  fin_cases i
  · exact absurd (mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl)) hi
  · exact absurd (mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)) hi
  · rfl

end ThreeBusNetwork

section ThreeBusPFAndIFT

private theorem threeBusAngleVec_0 (θ : Fin 2 → ℝ) :
    restoredAngle θ 0 = 0 := by
  rw [restoredAngle_zero]

private theorem threeBusAngleVec_1 (θ : Fin 2 → ℝ) :
    restoredAngle θ 1 = θ 0 := by
  rw [← Fin.succ_zero_eq_one, restoredAngle_succ]

private theorem threeBusAngleVec_2 (θ : Fin 2 → ℝ) :
    restoredAngle θ 2 = θ 1 := by
  rw [show (2 : Fin 3) = Fin.succ 1 by rfl, restoredAngle_succ]

/-- Explicit closed form for `threeBusGrid.pfResidual` in terms of controls `(p̂, v̂₀, v̂₁)` and
unknowns `(θ₁, θ₂, v₂)`. -/
theorem threeBus_pfResidual_apply
    (y : EuclideanSpace ℝ threeBusGrid.PFResidualIdx)
    (u : EuclideanSpace ℝ threeBusGrid.ControlIdx) :
    let v0 := u (.inr ⟨0, mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl)⟩)
    let v1 := u (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩)
    let p1 := u (.inl 1)
    let t1 := y (.inl 0)
    let t2 := y (.inl 1)
    let v2 := y (.inr threeBusPQBus)
    threeBusGrid.pfResidualMap y u (.inl 0) =
      p1 - (v1 * v0 * Real.sin t1 + v1 * v2 * Real.sin (t1 - t2)) ∧
    threeBusGrid.pfResidualMap y u (.inl 1) =
      -(v2 * v1 * Real.sin (t2 - t1)) ∧
    threeBusGrid.pfResidualMap y u (.inr threeBusPQBus) =
      -(v2 ^ 2 - v2 * v1 * Real.cos (t2 - t1)) := by
  dsimp only
  let vFull := threeBusGrid.restoredVoltage (fun i ↦ u (.inr i)) (fun j ↦ y (.inr j))
  have hv0 : vFull 0 =
      u (.inr ⟨0, mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl)⟩) :=
    threeBusGrid.restoredVoltage_of_mem _ _ (mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl))
  have hv1 : vFull 1 =
      u (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩) :=
    threeBusGrid.restoredVoltage_of_mem _ _ (mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl))
  have hv2 : vFull 2 = y (.inr threeBusPQBus) :=
    threeBusGrid.restoredVoltage_of_not_mem _ _ two_not_mem_threeBus_controlledBuses
  have hbus1 : threeBusGrid.busGenSum (fun g ↦ u (.inl g)) 1 = u (.inl 1) := by
    rw [ACOPFGrid.busGenSum_def, Fin.sum_univ_two, threeBusGrid_genBus]
    simp [threeBusGenBus_apply]
  have hbus2 : threeBusGrid.busGenSum (fun g ↦ u (.inl g)) 2 = 0 := by
    rw [ACOPFGrid.busGenSum_def, Fin.sum_univ_two, threeBusGrid_genBus]
    simp [threeBusGenBus_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [ACOPFGrid.pfResidualMap_def, ACOPFGrid.pfResidual_inl]
    change threeBusGrid.busGenSum (fun g ↦ u (.inl g)) 1 - threeBusGrid.pDemand 1 -
        threeBusGrid.nodalActiveInjection vFull _ 1 = _
    rw [hbus1, threeBusGrid_pDemand, sub_zero, ACOPFGrid.nodalActiveInjection_def,
      Fin.sum_univ_three]
    simp only [ACOPFGrid.pairActiveFlow_def, threeBusGrid_G, threeBusGrid_B, Matrix.zero_apply,
      zero_mul, zero_add, threeBusB_apply, Fin.isValue]
    rw [hv0, hv1, hv2, threeBusAngleVec_0, threeBusAngleVec_1, threeBusAngleVec_2]
    norm_num [sub_zero]
  · rw [ACOPFGrid.pfResidualMap_def, ACOPFGrid.pfResidual_inl]
    change threeBusGrid.busGenSum (fun g ↦ u (.inl g)) 2 - threeBusGrid.pDemand 2 -
        threeBusGrid.nodalActiveInjection vFull _ 2 = _
    rw [hbus2, threeBusGrid_pDemand, sub_zero, zero_sub, ACOPFGrid.nodalActiveInjection_def,
      Fin.sum_univ_three]
    simp only [ACOPFGrid.pairActiveFlow_def, threeBusGrid_G, threeBusGrid_B, Matrix.zero_apply,
      zero_mul, zero_add, threeBusB_apply, Fin.isValue]
    rw [hv1, hv2, threeBusAngleVec_1, threeBusAngleVec_2]
    norm_num
  · rw [ACOPFGrid.pfResidualMap_def, ACOPFGrid.pfResidual_inr]
    change -threeBusGrid.qDemand 2 - threeBusGrid.nodalReactiveInjection vFull _ 2 = _
    rw [threeBusGrid_qDemand, neg_zero, zero_sub, ACOPFGrid.nodalReactiveInjection_def,
      Fin.sum_univ_three]
    simp only [ACOPFGrid.pairReactiveFlow_def, threeBusGrid_G, threeBusGrid_B, Matrix.zero_apply,
      zero_mul, zero_sub, threeBusB_apply, Fin.isValue]
    rw [hv1, hv2, threeBusAngleVec_1, threeBusAngleVec_2]
    norm_num
    ring

/-- Reference nominal controls `u₀` for `threeBusGrid`: zero active dispatch `p̂ = 0` and unit
controlled voltages `v̂₀ = v̂₁ = 1`. -/
def threeBusNominalU : EuclideanSpace ℝ threeBusGrid.ControlIdx :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))

/-- Flat unit-voltage solution `y₀ = (0, 0, 1)` for `threeBusNominalU`. -/
def threeBusFlatY : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))

@[simp] theorem threeBusNominalU_inl (g : Fin 2) : threeBusNominalU (.inl g) = 0 := by rfl
@[simp] theorem threeBusNominalU_inr
    (i : {j : Fin 3 // j ∈ threeBusGrid.controlledBuses}) : threeBusNominalU (.inr i) = 1 := by rfl
@[simp] theorem threeBusFlatY_inl (i : Fin 2) : threeBusFlatY (.inl i) = 0 := by rfl
@[simp] theorem threeBusFlatY_inr
    (j : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses}) : threeBusFlatY (.inr j) = 1 := by rfl

/-- Exact power-flow root at flat voltage `(threeBusFlatY, threeBusNominalU)`. -/
theorem threeBus_pfResidualMap_flat :
    threeBusGrid.pfResidualMap threeBusFlatY threeBusNominalU = 0 := by
  ext idx
  obtain ⟨h0, h1, h2⟩ := threeBus_pfResidual_apply threeBusFlatY threeBusNominalU
  rcases idx with i | j
  · fin_cases i
    · simpa [threeBusFlatY, threeBusNominalU] using h0
    · simpa [threeBusFlatY, threeBusNominalU] using h1
  · rw [threeBus_not_controlled_eq j]
    simpa [threeBusFlatY, threeBusNominalU] using h2

/-- Product space of power-flow unknowns and predicted controls for `threeBusGrid`. -/
abbrev ThreeBusProd : Type :=
  EuclideanSpace ℝ threeBusGrid.PFResidualIdx × EuclideanSpace ℝ threeBusGrid.ControlIdx

/-- Smoothness (`ContDiff ℝ ⊤`) of `threeBusGrid.pfResidualMap` on the entire product domain
`EuclideanSpace ℝ PFResidualIdx × EuclideanSpace ℝ ControlIdx`. -/
theorem threeBus_pfResidualMap_contDiff :
    ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ threeBusGrid.pfResidualMap p.1 p.2) := by
  have hpi : ContDiff ℝ ⊤
      (fun p : ThreeBusProd ↦
        (EuclideanSpace.equiv threeBusGrid.PFResidualIdx ℝ)
          (threeBusGrid.pfResidualMap p.1 p.2)) := by
    rw [contDiff_pi]
    intro idx
    have hv0 : ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦
        p.2 (.inr ⟨0, mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl)⟩)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) _ :
        EuclideanSpace ℝ threeBusGrid.ControlIdx →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hv1 : ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦
        p.2 (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) _ :
        EuclideanSpace ℝ threeBusGrid.ControlIdx →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hp1 : ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ p.2 (.inl 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) _ :
        EuclideanSpace ℝ threeBusGrid.ControlIdx →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have ht1 : ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ p.1 (.inl 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) _ :
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have ht2 : ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ p.1 (.inl 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) _ :
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ).contDiff.comp contDiff_fst
    have hv2 : ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ p.1 (.inr threeBusPQBus)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) _ :
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ).contDiff.comp contDiff_fst
    rcases idx with i | j
    · fin_cases i
      · have hfun : (fun p : ThreeBusProd ↦ threeBusGrid.pfResidualMap p.1 p.2 (.inl 0)) =
            fun p : ThreeBusProd ↦
              p.2 (.inl 1) -
                (p.2 (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩) *
                    p.2 (.inr ⟨0, mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl)⟩) *
                    Real.sin (p.1 (.inl 0)) +
                  p.2 (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩) *
                    p.1 (.inr threeBusPQBus) * Real.sin (p.1 (.inl 0) - p.1 (.inl 1))) := by
          ext p
          exact (threeBus_pfResidual_apply p.1 p.2).1
        change ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ threeBusGrid.pfResidualMap p.1 p.2 (.inl 0))
        rw [hfun]
        exact hp1.sub
          (((hv1.mul hv0).mul ht1.sin).add ((hv1.mul hv2).mul (ht1.sub ht2).sin))
      · have hfun : (fun p : ThreeBusProd ↦ threeBusGrid.pfResidualMap p.1 p.2 (.inl 1)) =
            fun p : ThreeBusProd ↦
              -(p.1 (.inr threeBusPQBus) *
                  p.2 (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩) *
                  Real.sin (p.1 (.inl 1) - p.1 (.inl 0))) := by
          ext p
          exact (threeBus_pfResidual_apply p.1 p.2).2.1
        change ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦ threeBusGrid.pfResidualMap p.1 p.2 (.inl 1))
        rw [hfun]
        exact ((hv2.mul hv1).mul (ht2.sub ht1).sin).neg
    · have hj : j = threeBusPQBus := threeBus_not_controlled_eq j
      subst hj
      have hfun : (fun p : ThreeBusProd ↦
            threeBusGrid.pfResidualMap p.1 p.2 (.inr threeBusPQBus)) =
          fun p : ThreeBusProd ↦
            -(p.1 (.inr threeBusPQBus) ^ 2 -
                p.1 (.inr threeBusPQBus) *
                  p.2 (.inr ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩) *
                  Real.cos (p.1 (.inl 1) - p.1 (.inl 0))) := by
        ext p
        exact (threeBus_pfResidual_apply p.1 p.2).2.2
      change ContDiff ℝ ⊤ (fun p : ThreeBusProd ↦
        threeBusGrid.pfResidualMap p.1 p.2 (.inr threeBusPQBus))
      rw [hfun]
      exact ((hv2.pow 2).sub ((hv2.mul hv1).mul (ht2.sub ht1).cos)).neg
  exact (EuclideanSpace.equiv threeBusGrid.PFResidualIdx ℝ).symm.toContinuousLinearMap.contDiff.comp
    hpi

private noncomputable def threeBusPFJacAt (v2 : ℝ) (hv2 : v2 ≠ 0) (hd2 : 2 * v2 - 1 ≠ 0) :
    EuclideanSpace ℝ threeBusGrid.PFResidualIdx ≃L[ℝ]
      EuclideanSpace ℝ threeBusGrid.PFResidualIdx where
  toFun d := WithLp.toLp 2 (Sum.elim
    (fun
      | 0 => -(1 + v2) * d (.inl 0) + v2 * d (.inl 1)
      | 1 => v2 * d (.inl 0) - v2 * d (.inl 1))
    (fun _ ↦ -(2 * v2 - 1) * d (.inr threeBusPQBus)))
  invFun r := WithLp.toLp 2 (Sum.elim
    (fun
      | 0 => -(r (.inl 0) + r (.inl 1))
      | 1 => -(r (.inl 0) + ((1 + v2) / v2) * r (.inl 1)))
    (fun _ ↦ -((2 * v2 - 1)⁻¹) * r (.inr threeBusPQBus)))
  map_add' x y := by
    ext idx
    rcases idx with i | j
    · fin_cases i <;> (simp only [PiLp.add_apply, Sum.elim_inl]; ring)
    · rw [threeBus_not_controlled_eq j]
      simp only [PiLp.add_apply, Sum.elim_inr]
      ring
  map_smul' c x := by
    ext idx
    rcases idx with i | j
    · fin_cases i <;>
        (simp only [PiLp.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply]; ring)
    · rw [threeBus_not_controlled_eq j]
      simp only [PiLp.smul_apply, Sum.elim_inr, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv d := by
    ext idx
    rcases idx with i | j
    · fin_cases i
      · change -(-(1 + v2) * d (.inl 0) + v2 * d (.inl 1) +
            (v2 * d (.inl 0) - v2 * d (.inl 1))) = d (.inl 0)
        ring
      · change -(-(1 + v2) * d (.inl 0) + v2 * d (.inl 1) +
            ((1 + v2) / v2) * (v2 * d (.inl 0) - v2 * d (.inl 1))) = d (.inl 1)
        field_simp [hv2]
        ring
    · rw [threeBus_not_controlled_eq j]
      change -((2 * v2 - 1)⁻¹) * (-(2 * v2 - 1) * d (.inr threeBusPQBus)) =
        d (.inr threeBusPQBus)
      field_simp [hd2]
  right_inv r := by
    ext idx
    rcases idx with i | j
    · fin_cases i
      · change -(1 + v2) * -(r (.inl 0) + r (.inl 1)) +
            v2 * -(r (.inl 0) + ((1 + v2) / v2) * r (.inl 1)) = r (.inl 0)
        field_simp [hv2]
        ring
      · change v2 * -(r (.inl 0) + r (.inl 1)) -
            v2 * -(r (.inl 0) + ((1 + v2) / v2) * r (.inl 1)) = r (.inl 1)
        field_simp [hv2]
        ring
    · rw [threeBus_not_controlled_eq j]
      change -(2 * v2 - 1) * (-((2 * v2 - 1)⁻¹) * r (.inr threeBusPQBus)) =
        r (.inr threeBusPQBus)
      field_simp [hd2]
  continuous_toFun := by
    have hlin : Continuous (fun d : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦ Sum.elim
        (fun
          | (0 : Fin 2) => -(1 + v2) * d (.inl 0) + v2 * d (.inl 1)
          | (1 : Fin 2) => v2 * d (.inl 0) - v2 * d (.inl 1))
        (fun _ : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses} ↦
          -(2 * v2 - 1) * d (.inr threeBusPQBus))) := by
      refine continuous_pi fun idx ↦ ?_
      rcases idx with i | j
      · fin_cases i
        · exact ((continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inl 0))).add
            (continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inl 1))))
        · exact ((continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inl 0))).sub
            (continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inl 1))))
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inr threeBusPQBus))
    exact (EuclideanSpace.equiv threeBusGrid.PFResidualIdx ℝ).symm.continuous.comp hlin
  continuous_invFun := by
    have hlin : Continuous (fun r : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦ Sum.elim
        (fun
          | (0 : Fin 2) => -(r (.inl 0) + r (.inl 1))
          | (1 : Fin 2) => -(r (.inl 0) + ((1 + v2) / v2) * r (.inl 1)))
        (fun _ : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses} ↦
          -((2 * v2 - 1)⁻¹) * r (.inr threeBusPQBus))) := by
      refine continuous_pi fun idx ↦ ?_
      rcases idx with i | j
      · fin_cases i
        · exact ((PiLp.continuous_apply 2 _ (Sum.inl 0)).add
            (PiLp.continuous_apply 2 _ (Sum.inl 1))).neg
        · exact ((PiLp.continuous_apply 2 _ (Sum.inl 0)).add
            (continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inl 1)))).neg
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ (Sum.inr threeBusPQBus))
    exact (EuclideanSpace.equiv threeBusGrid.PFResidualIdx ℝ).symm.continuous.comp hlin

private theorem threeBus_pfResidualMap_hasFDerivAt_at (v2 : ℝ) (hv2 : v2 ≠ 0)
    (hd2 : 2 * v2 - 1 ≠ 0) :
    let y0 : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ v2))
    HasFDerivAt (fun y ↦ threeBusGrid.pfResidualMap y threeBusNominalU)
      (threeBusPFJacAt v2 hv2 hd2).toContinuousLinearMap y0 := by
  let y0 : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ v2))
  let e : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ≃L[ℝ]
      (threeBusGrid.PFResidualIdx → ℝ) := EuclideanSpace.equiv _ ℝ
  have hpi : HasFDerivAt (fun y ↦ e (threeBusGrid.pfResidualMap y threeBusNominalU))
      (e.toContinuousLinearMap.comp (threeBusPFJacAt v2 hv2 hd2).toContinuousLinearMap) y0 := by
    rw [hasFDerivAt_pi']
    intro idx
    let pt1 : EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (.inl 0)
    let pt2 : EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (.inl 1)
    let pv2 : EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (.inr threeBusPQBus)
    have ht1 : HasFDerivAt (fun y ↦ y (.inl 0)) pt1 y0 := pt1.hasFDerivAt
    have ht2 : HasFDerivAt (fun y ↦ y (.inl 1)) pt2 y0 := pt2.hasFDerivAt
    have hv2d : HasFDerivAt (fun y ↦ y (.inr threeBusPQBus)) pv2 y0 := pv2.hasFDerivAt
    have hy0_t1 : y0 (.inl 0) = 0 := rfl
    have hy0_t2 : y0 (.inl 1) = 0 := rfl
    have hy0_v2 : y0 (.inr threeBusPQBus) = v2 := rfl
    rcases idx with i | j
    · fin_cases i
      · have hfun : (fun y ↦ e (threeBusGrid.pfResidualMap y threeBusNominalU) (.inl 0)) =
            fun y ↦ -(Real.sin (y (.inl 0)) +
              y (.inr threeBusPQBus) * Real.sin (y (.inl 0) - y (.inl 1))) := by
          ext y
          have h := (threeBus_pfResidual_apply y threeBusNominalU).1
          simp only [threeBusNominalU_inl, threeBusNominalU_inr, one_mul, zero_sub] at h
          exact h
        change HasFDerivAt (fun y ↦ e (threeBusGrid.pfResidualMap y threeBusNominalU) (.inl 0))
          _ y0
        rw [hfun]
        have hsin1 : HasFDerivAt (fun y ↦ Real.sin (y (.inl 0)))
            (Real.cos (y0 (.inl 0)) • pt1) y0 :=
          (Real.hasDerivAt_sin _).comp_hasFDerivAt y0 ht1
        have hsin2 : HasFDerivAt (fun y ↦ Real.sin (y (.inl 0) - y (.inl 1)))
            (Real.cos (y0 (.inl 0) - y0 (.inl 1)) • (pt1 - pt2)) y0 :=
          (Real.hasDerivAt_sin _).comp_hasFDerivAt y0 (ht1.sub ht2)
        have htot := (hsin1.add (hv2d.mul hsin2)).neg
        refine htot.congr_fderiv ?_
        ext dy
        simp [e, threeBusPFJacAt, hy0_t1, hy0_t2, hy0_v2, pt1, pt2, pv2]
        ring
      · have hfun : (fun y ↦ e (threeBusGrid.pfResidualMap y threeBusNominalU) (.inl 1)) =
            fun y ↦ -(y (.inr threeBusPQBus) * Real.sin (y (.inl 1) - y (.inl 0))) := by
          ext y
          have h := (threeBus_pfResidual_apply y threeBusNominalU).2.1
          simp only [threeBusNominalU_inr, mul_one] at h
          exact h
        change HasFDerivAt (fun y ↦ e (threeBusGrid.pfResidualMap y threeBusNominalU) (.inl 1))
          _ y0
        rw [hfun]
        have hsin : HasFDerivAt (fun y ↦ Real.sin (y (.inl 1) - y (.inl 0)))
            (Real.cos (y0 (.inl 1) - y0 (.inl 0)) • (pt2 - pt1)) y0 :=
          (Real.hasDerivAt_sin _).comp_hasFDerivAt y0 (ht2.sub ht1)
        have htot := (hv2d.mul hsin).neg
        refine htot.congr_fderiv ?_
        ext dy
        simp [e, threeBusPFJacAt, hy0_t1, hy0_t2, hy0_v2, pt1, pt2, pv2]
        ring
    · have hj : j = threeBusPQBus := threeBus_not_controlled_eq j
      subst hj
      have hfun :
          (fun y ↦ e (threeBusGrid.pfResidualMap y threeBusNominalU) (.inr threeBusPQBus)) =
          fun y ↦ -(y (.inr threeBusPQBus) ^ 2 -
            y (.inr threeBusPQBus) * Real.cos (y (.inl 1) - y (.inl 0))) := by
        ext y
        have h := (threeBus_pfResidual_apply y threeBusNominalU).2.2
        simp only [threeBusNominalU_inr, mul_one] at h
        exact h
      rw [hfun]
      have hcos : HasFDerivAt (fun y ↦ Real.cos (y (.inl 1) - y (.inl 0)))
          ((-Real.sin (y0 (.inl 1) - y0 (.inl 0))) • (pt2 - pt1)) y0 :=
        (Real.hasDerivAt_cos _).comp_hasFDerivAt y0 (ht2.sub ht1)
      have htot := ((hv2d.pow 2).sub (hv2d.mul hcos)).neg
      refine htot.congr_fderiv ?_
      ext dy
      simp [e, threeBusPFJacAt, hy0_t1, hy0_t2, hy0_v2, pt1, pt2, pv2]
      ring
  have hcomp := (e.symm.toContinuousLinearMap.hasFDerivAt).comp y0 hpi
  refine hcomp.congr_fderiv ?_
  ext dy idx
  simp [e]

/-- Explicit invertible state Jacobian `J(y₀, u₀)` at flat voltage `(threeBusFlatY,
threeBusNominalU)`: `d(θ₁, θ₂, v₂) ↦ (-2 dθ₁ + dθ₂, dθ₁ - dθ₂, -dv₂)`, with explicit inverse
`(r₀, r₁, r₂) ↦ (-(r₀ + r₁), -(r₀ + 2 r₁), -r₂)`. -/
noncomputable def threeBusPFJacobian :
    EuclideanSpace ℝ threeBusGrid.PFResidualIdx ≃L[ℝ]
      EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
  threeBusPFJacAt 1 one_ne_zero (by norm_num)

@[simp]
theorem threeBusPFJacobian_apply_inl_0 (d : EuclideanSpace ℝ threeBusGrid.PFResidualIdx) :
    threeBusPFJacobian d (.inl 0) = -2 * d (.inl 0) + d (.inl 1) := by
  change -(1 + (1 : ℝ)) * d (.inl 0) + 1 * d (.inl 1) = -2 * d (.inl 0) + d (.inl 1)
  ring

@[simp]
theorem threeBusPFJacobian_apply_inl_1 (d : EuclideanSpace ℝ threeBusGrid.PFResidualIdx) :
    threeBusPFJacobian d (.inl 1) = d (.inl 0) - d (.inl 1) := by
  change (1 : ℝ) * d (.inl 0) - 1 * d (.inl 1) = d (.inl 0) - d (.inl 1)
  ring

@[simp]
theorem threeBusPFJacobian_apply_inr (d : EuclideanSpace ℝ threeBusGrid.PFResidualIdx)
    (j : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses}) :
    threeBusPFJacobian d (.inr j) = -d (.inr threeBusPQBus) := by
  change -(2 * (1 : ℝ) - 1) * d (.inr threeBusPQBus) = -d (.inr threeBusPQBus)
  ring

/-- Exact `HasFDerivAt` verification that
`fderiv ℝ (fun y ↦ pfResidualMap y u₀) y₀ = threeBusPFJacobian` at flat nominal point
`(threeBusFlatY, threeBusNominalU)`. -/
theorem threeBus_pfResidualMap_hasFDerivAt_y :
    HasFDerivAt (fun y ↦ threeBusGrid.pfResidualMap y threeBusNominalU)
      threeBusPFJacobian.toContinuousLinearMap threeBusFlatY :=
  threeBus_pfResidualMap_hasFDerivAt_at 1 one_ne_zero (by norm_num)

theorem threeBus_pfResidualMap_fderiv_y :
    fderiv ℝ (fun y ↦ threeBusGrid.pfResidualMap y threeBusNominalU) threeBusFlatY =
      threeBusPFJacobian.toContinuousLinearMap :=
  threeBus_pfResidualMap_hasFDerivAt_y.fderiv

private theorem threeBus_flat_feasible :
    threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ 1) ∈ threeBusGrid.feasibleSet := by
  have hflat0 : threeBusGrid.pfResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) = 0 := by
    simpa [ACOPFGrid.pfResidualMap_def, threeBusNominalU, threeBusFlatY] using
      threeBus_pfResidualMap_flat
  rw [threeBusGrid.restoreFromPowerFlow_mem_feasibleSet_iff 0 rfl _ _ _ _ hflat0]
  have hvFull_eq : ∀ m : Fin 3,
      threeBusGrid.restoredVoltage (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) m = 1 := by
    intro m
    by_cases hm : m ∈ threeBusGrid.controlledBuses
    · rw [threeBusGrid.restoredVoltage_of_mem _ _ hm]
    · rw [threeBusGrid.restoredVoltage_of_not_mem _ _ hm]
  intro k
  cases k with
  | pGenLower g =>
      rw [ACOPFGrid.tildeH_pGenLower]
      fin_cases g
      · change threeBusGrid.pGenMin 0 -
            threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
              (fun _ ↦ 1) (.pGen 0) ≤ 0
        rw [ACOPFGrid.restoreFromPowerFlow_pGen_slack]
        have hni0 : threeBusGrid.nodalActiveInjection
            (threeBusGrid.restoredVoltage (fun _ ↦ 1) (fun _ ↦ 1))
            (restoredAngle (fun _ ↦ 0)) 0 = 0 := by
          simp [ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
            Fin.sum_univ_three, threeBusAngleVec_1]
        rw [threeBusGrid_pDemand, hni0]; norm_num [threeBusGrid]
      · change threeBusGrid.pGenMin 1 -
            threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
              (fun _ ↦ 1) (.pGen 1) ≤ 0
        rw [ACOPFGrid.restoreFromPowerFlow_pGen_ne (hg := by decide)]
        norm_num [threeBusGrid]
  | pGenUpper g =>
      rw [ACOPFGrid.tildeH_pGenUpper]
      fin_cases g
      · change threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
              (fun _ ↦ 1) (.pGen 0) - threeBusGrid.pGenMax 0 ≤ 0
        rw [ACOPFGrid.restoreFromPowerFlow_pGen_slack]
        have hni0 : threeBusGrid.nodalActiveInjection
            (threeBusGrid.restoredVoltage (fun _ ↦ 1) (fun _ ↦ 1))
            (restoredAngle (fun _ ↦ 0)) 0 = 0 := by
          simp [ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
            Fin.sum_univ_three, threeBusAngleVec_1]
        rw [threeBusGrid_pDemand, hni0]; norm_num [threeBusGrid]
      · change threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
              (fun _ ↦ 1) (.pGen 1) - threeBusGrid.pGenMax 1 ≤ 0
        rw [ACOPFGrid.restoreFromPowerFlow_pGen_ne (hg := by decide)]
        norm_num [threeBusGrid]
  | qGenLower g =>
      rw [ACOPFGrid.tildeH_qGenLower, ACOPFGrid.restoreFromPowerFlow_qGen]
      have hqr : threeBusGrid.nodalReactiveInjection
          (threeBusGrid.restoredVoltage (fun _ ↦ 1) (fun _ ↦ 1))
          (restoredAngle (fun _ ↦ 0)) (threeBusGrid.genBus g) = 0 := by
        fin_cases g
        · simp [ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
            Fin.sum_univ_three, threeBusGrid_genBus, hvFull_eq, threeBusAngleVec_1]
        · simp [ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
            Fin.sum_univ_three, threeBusGrid_genBus, hvFull_eq, threeBusAngleVec_1,
            threeBusAngleVec_2]
          norm_num
      rw [threeBusGrid_qDemand, hqr]; norm_num [threeBusGrid]
  | qGenUpper g =>
      rw [ACOPFGrid.tildeH_qGenUpper, ACOPFGrid.restoreFromPowerFlow_qGen]
      have hqr : threeBusGrid.nodalReactiveInjection
          (threeBusGrid.restoredVoltage (fun _ ↦ 1) (fun _ ↦ 1))
          (restoredAngle (fun _ ↦ 0)) (threeBusGrid.genBus g) = 0 := by
        fin_cases g
        · simp [ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
            Fin.sum_univ_three, threeBusGrid_genBus, hvFull_eq, threeBusAngleVec_1]
        · simp [ACOPFGrid.nodalReactiveInjection_def, ACOPFGrid.pairReactiveFlow_def,
            Fin.sum_univ_three, threeBusGrid_genBus, hvFull_eq, threeBusAngleVec_1,
            threeBusAngleVec_2]
          norm_num
      rw [threeBusGrid_qDemand, hqr]; norm_num [threeBusGrid]
  | vLower i =>
      rw [ACOPFGrid.tildeH_vLower, ACOPFGrid.restoreFromPowerFlow_v, hvFull_eq i]
      norm_num [threeBusGrid]
  | vUpper i =>
      rw [ACOPFGrid.tildeH_vUpper, ACOPFGrid.restoreFromPowerFlow_v, hvFull_eq i]
      norm_num [threeBusGrid]
  | branchApparent ℓ =>
      rw [ACOPFGrid.tildeH_branchApparent, ACOPFGrid.restoreFromPowerFlow_pFlow,
        ACOPFGrid.restoreFromPowerFlow_qFlow]
      fin_cases ℓ <;>
        simp [ACOPFGrid.branchActiveFlow_def, ACOPFGrid.branchReactiveFlow_def,
          ACOPFGrid.pairActiveFlow_def, ACOPFGrid.pairReactiveFlow_def, hvFull_eq] <;>
        norm_num [threeBusGrid]

/-- Joint non-vacuous IFT and power-flow residual test on `threeBusGrid`:
1. `threeBus_pfResidualMap_flat` vanishes at `(threeBusFlatY, threeBusNominalU)` and restores
   every lifted equality constraint `tildeG = 0`, collapsing `finetuneLossAtControls`;
2. Around `threeBusNominalU`, `ContDiffAt.implicitFunction` constructs a local differentiable branch
   `ySol` satisfying `∀ᶠ u in 𝓝 threeBusNominalU, pfResidualMap (ySol u) u = 0` together with both
   `pfResidual_implicit_state_fderiv_eq` and `pfResidual_implicit_adjoint_gradient_eq`;
3. `exists_newtonStepHalving_of_hasFDerivAt` yields an explicit decreasing step-halving factor on
   a perturbed non-zero state near `threeBusFlatY`. -/
theorem threeBus_ift_and_loss_witness :
    ∃ (ySol : EuclideanSpace ℝ threeBusGrid.ControlIdx →
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx),
      (∀ j : EqConIdx 2 2,
        threeBusGrid.tildeG j (threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ 0) (fun _ ↦ 1)) = 0) ∧
      (∀ W : ACOPFGrid.FinetuneWeights,
        threeBusGrid.finetuneLossAtControls W 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) =
          W.w_c * threeBusGrid.liftedCost
            (threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1)
              (fun _ ↦ 0) (fun _ ↦ 1))) ∧
      (ySol threeBusNominalU = threeBusFlatY) ∧
      (∀ᶠ u in 𝓝 threeBusNominalU, threeBusGrid.pfResidualMap (ySol u) u = 0) ∧
      (fderiv ℝ ySol threeBusNominalU =
        -threeBusPFJacobian.symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun u ↦ threeBusGrid.pfResidualMap threeBusFlatY u) threeBusNominalU)) ∧
      (let μ : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
          WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ (-1 : ℝ)))
        let Φ : EuclideanSpace ℝ threeBusGrid.ControlIdx →
            EuclideanSpace ℝ threeBusGrid.PFResidualIdx → ℝ :=
          fun u y ↦ ‖u - threeBusNominalU‖ ^ 2 + ‖y - threeBusFlatY‖ ^ 2 + y (.inr threeBusPQBus)
        μ ≠ 0 ∧
        ∇ (fun u ↦ Φ u (ySol u)) threeBusNominalU =
          ∇ (fun u ↦ Φ u threeBusFlatY) threeBusNominalU -
            (fderiv ℝ (fun u ↦ threeBusGrid.pfResidualMap threeBusFlatY u)
              threeBusNominalU).adjoint μ) := by
  let fProd :
      EuclideanSpace ℝ threeBusGrid.ControlIdx × EuclideanSpace ℝ threeBusGrid.PFResidualIdx →
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
    fun p ↦ threeBusGrid.pfResidualMap p.2 p.1
  have hfProd_cd : ContDiffAt ℝ 1 fProd (threeBusNominalU, threeBusFlatY) := by
    have hcd : ContDiff ℝ ⊤ fProd :=
      threeBus_pfResidualMap_contDiff.comp (contDiff_snd.prodMk contDiff_fst)
    exact (hcd.of_le (by simp)).contDiffAt
  have hf2 :
      (fderiv ℝ fProd (threeBusNominalU, threeBusFlatY) ∘L
        .inr ℝ (EuclideanSpace ℝ threeBusGrid.ControlIdx)
          (EuclideanSpace ℝ threeBusGrid.PFResidualIdx)).IsInvertible := by
    have hcomp :
        HasFDerivAt (fun y ↦ fProd (threeBusNominalU, y))
          ((fderiv ℝ fProd (threeBusNominalU, threeBusFlatY)).comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ threeBusGrid.ControlIdx)
              (EuclideanSpace ℝ threeBusGrid.PFResidualIdx)))
          threeBusFlatY :=
      (hfProd_cd.differentiableAt one_ne_zero).hasFDerivAt.comp threeBusFlatY
        ((hasFDerivAt_const threeBusNominalU threeBusFlatY).prodMk (hasFDerivAt_id threeBusFlatY))
    have heq :
        fderiv ℝ fProd (threeBusNominalU, threeBusFlatY) ∘L
          .inr ℝ (EuclideanSpace ℝ threeBusGrid.ControlIdx)
            (EuclideanSpace ℝ threeBusGrid.PFResidualIdx) =
          threeBusPFJacobian.toContinuousLinearMap :=
      hcomp.unique threeBus_pfResidualMap_hasFDerivAt_y
    rw [heq]
    exact ⟨threeBusPFJacobian, rfl⟩
  let ySol := hfProd_cd.implicitFunction one_ne_zero hf2
  have hy0 : ySol threeBusNominalU = threeBusFlatY :=
    hfProd_cd.implicitFunction_apply_self one_ne_zero hf2
  have hy_ev : ∀ᶠ u in 𝓝 threeBusNominalU, threeBusGrid.pfResidualMap (ySol u) u = 0 := by
    filter_upwards [hfProd_cd.eventually_apply_implicitFunction one_ne_zero hf2] with u hu
    simpa [fProd, threeBus_pfResidualMap_flat] using hu
  have hy_diff : DifferentiableAt ℝ ySol threeBusNominalU :=
    (hfProd_cd.contDiffAt_implicitFunction one_ne_zero hf2).differentiableAt one_ne_zero
  have hr_diff : DifferentiableAt ℝ
      (fun p : ThreeBusProd ↦ threeBusGrid.pfResidualMap p.1 p.2)
      (ySol threeBusNominalU, threeBusNominalU) :=
    threeBus_pfResidualMap_contDiff.differentiable (by simp) _
  have hJ : threeBusPFJacobian.toContinuousLinearMap =
      fderiv ℝ (fun y ↦ threeBusGrid.pfResidualMap y threeBusNominalU)
        (ySol threeBusNominalU) := by
    rw [hy0, threeBus_pfResidualMap_fderiv_y]
  have hFderiv := threeBusGrid.pfResidual_implicit_state_fderiv_eq ySol threeBusNominalU
    threeBusPFJacobian hy_ev hr_diff hy_diff hJ
  let μ : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ (-1 : ℝ)))
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
      v (.inr threeBusPQBus)) h0
    simp [μ] at hcoord
  let Φ : EuclideanSpace ℝ threeBusGrid.ControlIdx →
      EuclideanSpace ℝ threeBusGrid.PFResidualIdx → ℝ :=
    fun u y ↦ ‖u - threeBusNominalU‖ ^ 2 + ‖y - threeBusFlatY‖ ^ 2 + y (.inr threeBusPQBus)
  have hΦ_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ threeBusGrid.ControlIdx ×
          EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
        Φ p.1 p.2) (threeBusNominalU, ySol threeBusNominalU) := by
    have h1 : Differentiable ℝ
        (fun p : EuclideanSpace ℝ threeBusGrid.ControlIdx ×
            EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
          ‖p.1 - threeBusNominalU‖ ^ 2) :=
      ((differentiable_fst.sub_const threeBusNominalU).norm_sq ℝ)
    have h2 : Differentiable ℝ
        (fun p : EuclideanSpace ℝ threeBusGrid.ControlIdx ×
            EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
          ‖p.2 - threeBusFlatY‖ ^ 2) :=
      ((differentiable_snd.sub_const threeBusFlatY).norm_sq ℝ)
    have h3 : Differentiable ℝ
        (fun p : EuclideanSpace ℝ threeBusGrid.ControlIdx ×
            EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
          p.2 (.inr threeBusPQBus)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (.inr threeBusPQBus) :
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ).differentiable.comp differentiable_snd
    exact ((h1.add h2).add h3).differentiableAt
  let gY : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ (1 : ℝ)))
  have hsum_pq : ∀ f : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses} → ℝ,
      (∑ j, f j) = f threeBusPQBus :=
    fun f ↦ Fintype.sum_eq_single threeBusPQBus fun j hj ↦ absurd (threeBus_not_controlled_eq j) hj
  have hμ : threeBusPFJacobian.toContinuousLinearMap.adjoint μ =
      ∇ (fun y ↦ Φ threeBusNominalU y) (ySol threeBusNominalU) := by
    have hadj : threeBusPFJacobian.toContinuousLinearMap.adjoint μ = gY := by
      refine ext_inner_right ℝ fun dy ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
        PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Fin.sum_univ_two, hsum_pq]
      simp [threeBusPFJacobian, threeBusPFJacAt, μ, gY]; ring
    rw [hadj, hy0]
    symm
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
        ‖y - threeBusFlatY‖ ^ 2) (0 : EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ)
        threeBusFlatY := by
      simpa [sub_self, zero_smul] using ((hasFDerivAt_id threeBusFlatY).sub_const
        threeBusFlatY).norm_sq
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
        y (.inr threeBusPQBus))
        (EuclideanSpace.proj (𝕜 := ℝ) (.inr threeBusPQBus) :
          EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ) threeBusFlatY :=
      (EuclideanSpace.proj (𝕜 := ℝ) (.inr threeBusPQBus) :
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx →L[ℝ] ℝ).hasFDerivAt
    have htot := ((hasFDerivAt_const (‖threeBusNominalU - threeBusNominalU‖ ^ 2)
      threeBusFlatY).add hsq).add hlin
    refine htot.congr_fderiv ?_
    ext dy
    change (0 : ℝ) + 0 + dy (.inr threeBusPQBus) = ⟪gY, dy⟫_ℝ
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Fin.sum_univ_two, hsum_pq]
    simp [gY]
  have hAdj := threeBusGrid.pfResidual_implicit_adjoint_gradient_eq Φ ySol threeBusNominalU
    threeBusPFJacobian μ hy_ev hr_diff hΦ_diff hy_diff hJ hμ
  have hflat0 : threeBusGrid.pfResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) = 0 := by
    simpa [ACOPFGrid.pfResidualMap_def, threeBusNominalU, threeBusFlatY] using
      threeBus_pfResidualMap_flat
  have hfeas := threeBus_flat_feasible
  refine ⟨ySol, threeBusGrid.tildeG_restoreFromPowerFlow_eq_zero 0 rfl _ _ _ _
    hflat0, fun W ↦ ?_, hy0, hy_ev, ?_, ?_⟩
  · have hloss := threeBusGrid.finetuneLossAtControls_of_feasible_pf W 0 rfl
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) hflat0 hfeas
    have hpt : pretrainLoss (Finset.univ : Finset (Fin 2))
        (Finset.univ : Finset {i : Fin 3 // i ∈ threeBusGrid.controlledBuses})
        W.k_p W.k_v W.w_p W.w_v W.w_mu W.w_tau W.w_inf W.eps_p W.eps_v
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
      have hneV :
          (Finset.univ : Finset {i : Fin 3 // i ∈ threeBusGrid.controlledBuses}).Nonempty :=
        ⟨⟨0, mem_threeBus_controlledBuses_iff.mpr (Or.inl rfl)⟩, Finset.mem_univ _⟩
      have hmeanG : meanVal (Finset.univ : Finset (Fin 2)) (fun _ ↦ (0 : ℝ)) = 0 :=
        (meanVal_eq_zero_iff Finset.univ_nonempty (fun _ _ ↦ le_rfl)).mpr (fun _ _ ↦ rfl)
      have hmeanV :
          meanVal (Finset.univ : Finset {i : Fin 3 // i ∈ threeBusGrid.controlledBuses})
            (fun _ ↦ (0 : ℝ)) = 0 :=
        (meanVal_eq_zero_iff hneV (fun _ _ ↦ le_rfl)).mpr (fun _ _ ↦ rfl)
      have hmaxG : maxVal (Finset.univ : Finset (Fin 2)) (fun _ ↦ (0 : ℝ)) = 0 :=
        (maxVal_eq_zero_iff Finset.univ_nonempty (fun _ _ ↦ le_rfl)).mpr (fun _ _ ↦ rfl)
      have hmaxV :
          maxVal (Finset.univ : Finset {i : Fin 3 // i ∈ threeBusGrid.controlledBuses})
            (fun _ ↦ (0 : ℝ)) = 0 :=
        (maxVal_eq_zero_iff hneV (fun _ _ ↦ le_rfl)).mpr (fun _ _ ↦ rfl)
      have htopG : topKMeanVal (Finset.univ : Finset (Fin 2)) W.k_p (fun _ ↦ (0 : ℝ)) = 0 := by
        cases hkp : W.k_p with
        | zero => simp
        | succ k =>
            exact (topKMeanVal_eq_zero_iff Finset.univ_nonempty (Nat.succ_pos k)
              (fun _ _ ↦ le_rfl)).mpr (fun _ _ ↦ rfl)
      have htopV : topKMeanVal
          (Finset.univ : Finset {i : Fin 3 // i ∈ threeBusGrid.controlledBuses})
          W.k_v (fun _ ↦ (0 : ℝ)) = 0 := by
        cases hkv : W.k_v with
        | zero => simp
        | succ k =>
            exact (topKMeanVal_eq_zero_iff hneV (Nat.succ_pos k)
              (fun _ _ ↦ le_rfl)).mpr (fun _ _ ↦ rfl)
      simp only [pretrainLoss_def, pretrainAggregator_def, sub_self, zero_div, abs_zero]
      rw [hmeanG, hmeanV, hmaxG, hmaxV, htopG, htopV]
      ring
    rw [hpt, mul_zero, add_zero] at hloss
    exact hloss
  · simpa [hy0] using hFderiv
  · exact ⟨hμ_ne, by simpa [Φ, hy0] using hAdj⟩

end ThreeBusPFAndIFT

section EndToEndGridSFMAndAlg1

private def zeroAffineLayer (dIn dOut : ℕ) : AffineLayer dIn dOut where
  weight := 0
  bias := 0

private def zeroLayerNormAffine (d : ℕ) : LayerNormAffine d where
  gain := fun _ ↦ 1
  bias := 0

private def zeroEncodedInit (dFeat dPos T dMlpHid dModel : ℕ) :
    EncodedTypeInitWeights dFeat dPos T dMlpHid dModel where
  peInit := zeroAffineLayer dFeat dPos
  alpha := 0
  readoutMlp := ⟨zeroAffineLayer ((T + 1) * dPos) dMlpHid, zeroAffineLayer dMlpHid dPos⟩
  readoutNorm := zeroLayerNormAffine dPos
  liftNorm := zeroLayerNormAffine (dFeat + dPos)
  liftProj := zeroAffineLayer (dFeat + dPos) dModel

private def zeroUnencodedInit (dFeat dModel : ℕ) : UnencodedTypeInitWeights dFeat dModel where
  liftNorm := zeroLayerNormAffine dFeat
  liftProj := zeroAffineLayer dFeat dModel

private def zeroGridBlock (H dHeadK dHeadV dModel dFF : ℕ) :
    GridBlock H dHeadK dHeadV dModel dFF where
  normAttn := fun _ ↦ zeroLayerNormAffine dModel
  normMp := fun _ ↦ zeroLayerNormAffine dModel
  normFfn := fun _ ↦ zeroLayerNormAffine dModel
  attn := fun _ ↦ ⟨0, 0, 0, 0⟩
  mpW := 0
  mpSelfW := 0
  mpBias := 0
  ffn := fun _ ↦ ⟨zeroAffineLayer dModel dFF, zeroAffineLayer dFF dModel⟩

/-- Instantiation of the full 8-layer `GridSFMParams` architecture with `H = 4` attention heads
(`T = 2`, `dPos = 2`, `dModel = 4`). -/
def threeBusGridSFMModel : GridSFMParams 2 2 4 8 4 0 1 4 8 4 4 where
  normEps := 1e-5
  encoder :=
    { dBusFeat := 2
      dGenFeat := 2
      dLoadFeat := 2
      dShuntFeat := 2
      dAcFeat := 2
      dTrFeat := 2
      dCycFeat := 2
      busInit := zeroEncodedInit 2 2 2 4 4
      acInit := zeroEncodedInit 2 2 2 4 4
      trInit := zeroEncodedInit 2 2 2 4 4
      cycInit := zeroEncodedInit 2 2 2 4 4
      genInit := zeroUnencodedInit 2 4
      loadInit := zeroUnencodedInit 2 4
      shuntInit := zeroUnencodedInit 2 4 }
  blocks := fun _ ↦ zeroGridBlock 4 0 1 4 8
  fusion :=
    { W_bus := 0
      W_bus_self := 0
      normBus := zeroLayerNormAffine 4
      W_gen := 0
      W_gen_self := 0
      normGen := zeroLayerNormAffine 4
      W_glob := 0
      normGlob := zeroLayerNormAffine 4 }
  genHead := ⟨zeroAffineLayer (4 + 4 + 7) 4, 0, 0⟩
  voltHead := ⟨zeroAffineLayer (4 + 4 + 7 + 1) 4, 0, 1⟩

/-- Raw heterogeneous graph features for `threeBusGrid` compatible with `threeBusGridSFMModel`. -/
@[expose] def threeBusRawFeatures :
    RawNodeFeatures (threeBusGrid.toHeteroPowerGraph 0 0) threeBusGridSFMModel.encoder where
  featBus := fun _ _ ↦ 1
  featGen := fun _ _ ↦ 0
  featLoad := fun _ _ ↦ 0
  featShunt := fun _ _ ↦ 0
  featAc := fun _ _ ↦ 1
  featTr := fun _ _ ↦ 0
  featCyc := Fin.elim0

/-- Concrete fine-tuning scenario wrapping `threeBusGrid` and `threeBusGridSFMModel`. -/
@[expose] noncomputable def threeBusScenario : FinetuneScenario threeBusGridSFMModel where
  n_b := 2
  n_g := 2
  n_ℓ := 2
  grid := threeBusGrid
  slackGen := 0
  nCyc := 0
  acCycleSign := 0
  raw := threeBusRawFeatures
  genSetpoints := fun _ ↦ 1
  pTarget := fun _ ↦ 0
  vTarget := fun _ ↦ 1
  dcAngles := fun _ ↦ 0
  initFreeVoltages := fun _ ↦ 1

/-- Reference weights for the three-bus fine-tuning pipeline witness (`Alg. 1`). -/
def threeBusFinetuneWeights : ACOPFGrid.FinetuneWeights where
  w_c := 1
  w_g := 1
  w_h := 1
  w_r := 1
  w_u := 1
  w_p := 1
  w_v := 1
  w_mu := 1
  w_tau := 0
  w_inf := 0
  eps_p := 1e-2
  eps_v := 1e-3
  k_p := 1
  k_v := 1

/-- Controlled PV bus `1` index for `threeBusGrid`. -/
def threeBusCtrlBus1 : {i : Fin 3 // i ∈ threeBusGrid.controlledBuses} :=
  ⟨1, mem_threeBus_controlledBuses_iff.mpr (Or.inr rfl)⟩

/-- Explicit control Jacobian `∂r/∂u` of `threeBusGrid.pfResidualMap` at `(threeBusFlatY,
threeBusNominalU)`: `d(p̂₀, p̂₁, v̂₀, v̂₁) ↦ (dp̂₁, 0, dv̂₁)`. -/
noncomputable def threeBusPFControlJac :
    EuclideanSpace ℝ threeBusGrid.ControlIdx →L[ℝ]
      EuclideanSpace ℝ threeBusGrid.PFResidualIdx where
  toFun du := WithLp.toLp 2 (Sum.elim
    (fun
      | 0 => du (.inl 1)
      | 1 => 0)
    (fun _ ↦ du (.inr threeBusCtrlBus1)))
  map_add' x y := by
    ext idx
    rcases idx with i | _
    · fin_cases i <;> simp
    · simp
  map_smul' c x := by
    ext idx
    rcases idx with i | _
    · fin_cases i <;> simp
    · simp
  cont := by
    have hlin : Continuous (fun du : EuclideanSpace ℝ threeBusGrid.ControlIdx ↦ Sum.elim
        (fun
          | (0 : Fin 2) => du (.inl 1)
          | (1 : Fin 2) => 0)
        (fun _ : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses} ↦
          du (.inr threeBusCtrlBus1))) := by
      refine continuous_pi fun idx ↦ ?_
      rcases idx with i | _
      · fin_cases i
        · exact PiLp.continuous_apply 2 _ (Sum.inl 1)
        · exact continuous_const
      · exact PiLp.continuous_apply 2 _ (Sum.inr threeBusCtrlBus1)
    exact (EuclideanSpace.equiv threeBusGrid.PFResidualIdx ℝ).symm.continuous.comp hlin

@[simp]
theorem threeBusPFControlJac_inl_zero (du : EuclideanSpace ℝ threeBusGrid.ControlIdx) :
    threeBusPFControlJac du (.inl 0) = du (.inl 1) := by rfl

@[simp]
theorem threeBusPFControlJac_inl_one (du : EuclideanSpace ℝ threeBusGrid.ControlIdx) :
    threeBusPFControlJac du (.inl 1) = 0 := by rfl

@[simp]
theorem threeBusPFControlJac_inr (du : EuclideanSpace ℝ threeBusGrid.ControlIdx)
    (j : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses}) :
    threeBusPFControlJac du (.inr j) = du (.inr threeBusCtrlBus1) := by rfl

/-- Fréchet derivative `HasFDerivAt` confirming `threeBusPFControlJac` equals `∂r/∂u` at
`(threeBusFlatY, threeBusNominalU)`. -/
theorem threeBus_pfResidualMap_hasFDerivAt_u :
    HasFDerivAt (fun u ↦ threeBusGrid.pfResidualMap threeBusFlatY u)
      threeBusPFControlJac threeBusNominalU := by
  let e : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ≃L[ℝ]
      (threeBusGrid.PFResidualIdx → ℝ) := EuclideanSpace.equiv _ ℝ
  have hpi : HasFDerivAt (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u))
      (e.toContinuousLinearMap.comp threeBusPFControlJac) threeBusNominalU := by
    rw [hasFDerivAt_pi']
    intro idx
    rcases idx with i | j
    · fin_cases i
      · have hfun : (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u) (.inl 0)) =
            fun u ↦ u (.inl 1) := by
          ext u
          have h := (threeBus_pfResidual_apply threeBusFlatY u).1
          simp only [threeBusFlatY_inl, threeBusFlatY_inr, sub_self, Real.sin_zero,
            mul_zero, add_zero, sub_zero] at h
          exact h
        change HasFDerivAt (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u) (.inl 0))
          _ threeBusNominalU
        rw [hfun]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (.inl (1 : Fin 2)) :
          EuclideanSpace ℝ threeBusGrid.ControlIdx →L[ℝ] ℝ).hasFDerivAt
      · have hfun : (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u) (.inl 1)) =
            fun _ ↦ 0 := by
          ext u
          have h := (threeBus_pfResidual_apply threeBusFlatY u).2.1
          simp only [threeBusFlatY_inl, threeBusFlatY_inr, sub_self, Real.sin_zero,
            mul_zero, neg_zero] at h
          exact h
        change HasFDerivAt (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u) (.inl 1))
          _ threeBusNominalU
        rw [hfun]
        exact hasFDerivAt_const 0 threeBusNominalU
    · have hj : j = threeBusPQBus := threeBus_not_controlled_eq j
      subst hj
      have hfun : (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u) (.inr threeBusPQBus)) =
          fun u ↦ u (.inr threeBusCtrlBus1) - 1 := by
        ext u
        have h := (threeBus_pfResidual_apply threeBusFlatY u).2.2
        simp only [threeBusFlatY_inl, threeBusFlatY_inr, sub_self, Real.cos_zero, mul_one,
          one_pow] at h
        change threeBusGrid.pfResidualMap threeBusFlatY u (.inr threeBusPQBus) = _
        rw [h]
        dsimp only [threeBusCtrlBus1]
        ring
      change HasFDerivAt
        (fun u ↦ e (threeBusGrid.pfResidualMap threeBusFlatY u) (.inr threeBusPQBus))
        _ threeBusNominalU
      rw [hfun]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (.inr threeBusCtrlBus1) :
        EuclideanSpace ℝ threeBusGrid.ControlIdx →L[ℝ] ℝ).hasFDerivAt.sub_const 1
  have hcomp := (e.symm.toContinuousLinearMap.hasFDerivAt).comp threeBusNominalU hpi
  refine hcomp.congr_fderiv ?_
  ext du idx
  simp [e]

/-- Exact forward evaluation of the 8-layer `threeBusGridSFMModel` on `threeBusScenario`:
output head clamping produces nominal controls `pHatGen = 0` and `vHatCtrl = 1`. -/
theorem threeBusGridSFMModel_forward_eq :
    let out := threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
      threeBusScenario.genSetpoints
    out.pHatGen = (fun _ ↦ 0) ∧ out.vHatCtrl = (fun _ ↦ 1) := by
  refine ⟨funext fun g ↦ ?_, funext fun i ↦ ?_⟩
  · change (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
        (fun _ : Fin 2 ↦ (1 : ℝ))).pHatGen g = 0
    rw [GridSFMParams.forward_pHatGen, GeluControlHead.eval_def]
    simp only [threeBusGridSFMModel, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      ACOPFGrid.activeGenHead_zero]
    norm_num [threeBusGrid]
  · change (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
        (fun _ : Fin 2 ↦ (1 : ℝ))).vHatCtrl i = 1
    rw [GridSFMParams.forward_vHatCtrl, GeluControlHead.eval_def]
    simp only [threeBusGridSFMModel, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      ACOPFGrid.voltageHead_def]
    exact (intervalClamp_eq_self_iff (threeBusGrid.vMin_le i.1) 1).mpr
      ⟨by norm_num [threeBusGrid], by norm_num [threeBusGrid]⟩

/-- **Joint PQ-Bus, IFT, Newton Step-Halving, 8-Layer `GridSFM`, and Algorithm 1 Witness**:
non-vacuously exercises every component missing from the 2-bus witness on `threeBusGrid` (`2 ∉
controlledBuses`):
1. `exists_newtonStepHalving_of_hasFDerivAt`: discrete step-halving `linfNorm` decrease at a
   non-zero perturbed residual near `threeBusFlatY`;
2. `GridSFMParams.forward_mem_bounds` and `threeBusGridSFMModel_forward_eq` on the 8-layer,
   4-head `threeBusGridSFMModel`;
3. `runScenarioPF`: unconditional convergence `ro.converged = true`, `ro.yFinal = threeBusFlatY`,
   `ro.rFinal = 0`, `ro.restoredState ∈ threeBusGrid.feasibleSet`, and `ro.loss = 0`;
4. `dispatchScenarioControlGrad`: non-zero `(dPhiDu, gamma, threeBusPFControlJac)` exercising both
   converged (`cgConv ≠ cgStall`) and stalled (`cgStall = dPhiDu`) branches;
5. `finetuneBatchStep`: nontrivial parameter update `(finetuneBatchStep ...).params ≠ 0` and
   exact Adam coordinate step alongside `.step = 1`. -/
theorem threeBus_pq_pipeline_joint_witness :
    ((2 : Fin 3) ∉ threeBusGrid.controlledBuses) ∧
      (let y₁ : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
          WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 2))
        ∃ J₁ : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ≃L[ℝ]
            EuclideanSpace ℝ threeBusGrid.PFResidualIdx,
          HasFDerivAt (fun y ↦ threeBusGrid.pfResidualMap y threeBusNominalU)
            J₁.toContinuousLinearMap y₁ ∧
          threeBusGrid.pfResidualMap y₁ threeBusNominalU ≠ 0 ∧
          ∃ m : ℕ,
            linfNorm (threeBusGrid.pfResidualMap
              (y₁ + ((1 / 2 : ℝ) ^ m) •
                (-J₁.symm (threeBusGrid.pfResidualMap y₁ threeBusNominalU)))
              threeBusNominalU) <
            linfNorm (threeBusGrid.pfResidualMap y₁ threeBusNominalU)) ∧
      (let out := threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
          threeBusScenario.genSetpoints;
        (∀ g : Fin 2, threeBusGrid.pGenMin g ≤ out.pHatGen g ∧
          out.pHatGen g ≤ threeBusGrid.pGenMax g) ∧
        (∀ i : {j : Fin 3 // j ∈ threeBusGrid.controlledBuses},
          threeBusGrid.vMin i.1 ≤ out.vHatCtrl i ∧ out.vHatCtrl i ≤ threeBusGrid.vMax i.1) ∧
        out.pHatGen = (fun _ ↦ 0) ∧ out.vHatCtrl = (fun _ ↦ 1)) ∧
      (let Jopt := fun (_ : EuclideanSpace ℝ threeBusGrid.PFResidualIdx)
          (_ : EuclideanSpace ℝ threeBusGrid.ControlIdx) ↦ some threeBusPFJacobian
        let ro := runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario Jopt
        ro.converged = true ∧ ro.yFinal = threeBusFlatY ∧ ro.rFinal = 0 ∧
          ro.restoredState ∈ threeBusGrid.feasibleSet ∧ ro.loss = 0) ∧
      (let dPhiDu : EuclideanSpace ℝ threeBusGrid.ControlIdx :=
          WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0))
        let gamma : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
          WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1))
        let cgConv := dispatchScenarioControlGrad threeBusGrid true (some threeBusPFJacobian)
          dPhiDu gamma threeBusPFControlJac
        let cgStall := dispatchScenarioControlGrad threeBusGrid false (some threeBusPFJacobian)
          dPhiDu gamma threeBusPFControlJac
        dPhiDu ≠ 0 ∧ gamma ≠ 0 ∧
          HasFDerivAt (fun u ↦ threeBusGrid.pfResidualMap threeBusFlatY u)
            threeBusPFControlJac threeBusNominalU ∧
          cgStall = dPhiDu ∧ cgConv (.inl 0) = 1 ∧ cgConv (.inr threeBusCtrlBus1) = 1 ∧
          cgConv ≠ cgStall) ∧
      (let dPhiDu : EuclideanSpace ℝ threeBusGrid.ControlIdx :=
          WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0))
        let gamma : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
          WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1))
        let backpropParam : Fin 1 → EuclideanSpace ℝ threeBusGrid.ControlIdx → (Fin 1 → ℝ) :=
          fun _ cg _ ↦ cg (.inl 0) + cg (.inr threeBusCtrlBus1)
        let st' := finetuneBatchStep (ιParam := Fin 1) (batchPred := 0) threeBusGridSFMModel
          threeBusFinetuneWeights adamDefaultParams (AdamState.init 0) (fun _ ↦ threeBusScenario)
          (fun _ _ _ ↦ some threeBusPFJacobian)
          (fun _ ↦ dPhiDu) (fun _ ↦ gamma) (fun _ ↦ threeBusPFControlJac) backpropParam
        st'.step = 1 ∧
          st'.params 0 = -adamDefaultParams.lr * (2 / (2 + adamDefaultParams.eps)) ∧
          st'.params ≠ 0) := by
  have hflat0 : threeBusGrid.pfResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) = 0 := by
    simpa [ACOPFGrid.pfResidualMap_def, threeBusNominalU, threeBusFlatY] using
      threeBus_pfResidualMap_flat
  have hfeas := threeBus_flat_feasible
  have hinit_pf : initialPFState threeBusScenario = threeBusFlatY := by
    rw [initialPFState_def]
    ext idx
    rcases idx with i | j <;> rfl
  have hout_eq := threeBusGridSFMModel_forward_eq
  have hpack_eq : packControls (threeBusGridSFMModel.forward threeBusGrid 0 0
      threeBusRawFeatures threeBusScenario.genSetpoints) = threeBusNominalU := by
    rw [packControls_def, hout_eq.1, hout_eq.2]
    ext idx
    rcases idx with g | i <;> rfl
  have hinit_lt : linfNorm (threeBusGrid.pfResidualMap (initialPFState threeBusScenario)
      (packControls (threeBusGridSFMModel.forward threeBusGrid 0 0
        threeBusRawFeatures threeBusScenario.genSetpoints))) < (1e-5 : ℝ) := by
    rw [hinit_pf, hpack_eq, threeBus_pfResidualMap_flat, linfNorm_zero]
    norm_num
  let Jopt : EuclideanSpace ℝ threeBusGrid.PFResidualIdx →
      EuclideanSpace ℝ threeBusGrid.ControlIdx →
      Option (EuclideanSpace ℝ threeBusGrid.PFResidualIdx ≃L[ℝ]
        EuclideanSpace ℝ threeBusGrid.PFResidualIdx) :=
    fun _ _ ↦ some threeBusPFJacobian
  have hro := runScenarioPF_of_init_converged threeBusGridSFMModel threeBusFinetuneWeights
    threeBusScenario Jopt (hinit := hinit_lt)
  change (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario Jopt).uHat =
      threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
        threeBusScenario.genSetpoints ∧
    (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario Jopt).yFinal =
        initialPFState threeBusScenario ∧
      (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario Jopt).rFinal =
          threeBusGrid.pfResidualMap (initialPFState threeBusScenario)
            (packControls (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
              threeBusScenario.genSetpoints)) ∧
        (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
            Jopt).converged = true ∧
          (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
              Jopt).restoredState =
              threeBusGrid.restoreFromPowerFlow 0
                (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
                  threeBusScenario.genSetpoints).pHatGen
                (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
                  threeBusScenario.genSetpoints).vHatCtrl
                (fun _ ↦ 0) (fun _ ↦ 1) ∧
            (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
                Jopt).loss =
              threeBusGrid.finetuneLossAtControls threeBusFinetuneWeights 0
                (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
                  threeBusScenario.genSetpoints).pHatGen
                (fun _ ↦ 0)
                (threeBusGridSFMModel.forward threeBusGrid 0 0 threeBusRawFeatures
                  threeBusScenario.genSetpoints).vHatCtrl
                (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) at hro
  let dPhiDu : EuclideanSpace ℝ threeBusGrid.ControlIdx :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0))
  let gamma : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1))
  have hspec := dispatchScenarioControlGrad_converged_spec threeBusGrid threeBusPFJacobian
    dPhiDu gamma threeBusPFControlJac
  have hsum_pq : ∀ f : {i : Fin 3 // i ∉ threeBusGrid.controlledBuses} → ℝ,
      (∑ j, f j) = f threeBusPQBus :=
    fun f ↦ Fintype.sum_eq_single threeBusPQBus fun j hj ↦ absurd (threeBus_not_controlled_eq j) hj
  have hmu_eq :
      (threeBusPFJacobian.symm.toContinuousLinearMap.adjoint) gamma =
        WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ (-1 : ℝ))) := by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
      PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Fin.sum_univ_two, hsum_pq]
    have hsymm_inr : (threeBusPFJacobian.symm dy) (.inr threeBusPQBus) =
        -dy (.inr threeBusPQBus) := by
      have happ := congrArg (fun v : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
        v (.inr threeBusPQBus)) (threeBusPFJacobian.apply_symm_apply dy)
      rw [threeBusPFJacobian_apply_inr] at happ
      linarith
    simp [gamma, hsymm_inr]
  have hadj_ctrl_eq :
      threeBusPFControlJac.adjoint
          ((threeBusPFJacobian.symm.toContinuousLinearMap.adjoint) gamma) =
        WithLp.toLp 2 (Sum.elim (fun _ ↦ (0 : ℝ))
          (fun i ↦ if i = threeBusCtrlBus1 then (-1 : ℝ) else 0)) := by
    rw [hmu_eq]
    refine ext_inner_right ℝ fun du ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Fin.sum_univ_two, hsum_pq,
      threeBusPFControlJac_inl_zero, threeBusPFControlJac_inl_one, threeBusPFControlJac_inr]
    simp [Finset.sum_ite_eq']
  have hcg_inl0 :
      (dispatchScenarioControlGrad threeBusGrid true (some threeBusPFJacobian)
        dPhiDu gamma threeBusPFControlJac) (.inl 0) = 1 := by
    rw [hspec.2, hadj_ctrl_eq]
    simp [dPhiDu]
  have hcg_inr1 :
      (dispatchScenarioControlGrad threeBusGrid true (some threeBusPFJacobian)
        dPhiDu gamma threeBusPFControlJac) (.inr threeBusCtrlBus1) = 1 := by
    rw [hspec.2, hadj_ctrl_eq]
    simp [dPhiDu]
  refine ⟨two_not_mem_threeBus_controlledBuses, ?_, ?_, ?_, ?_, ?_⟩
  · let y₁ : EuclideanSpace ℝ threeBusGrid.PFResidualIdx :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 2))
    let J₁ := threeBusPFJacAt 2 (by norm_num) (by norm_num)
    have hderiv : HasFDerivAt (fun y ↦ threeBusGrid.pfResidualMap y threeBusNominalU)
        J₁.toContinuousLinearMap y₁ :=
      threeBus_pfResidualMap_hasFDerivAt_at 2 (by norm_num) (by norm_num)
    have hne : threeBusGrid.pfResidualMap y₁ threeBusNominalU ≠ 0 := by
      intro h0
      have hcomp := congrArg (fun r : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
        r (.inr threeBusPQBus)) h0
      have h2 := (threeBus_pfResidual_apply y₁ threeBusNominalU).2.2
      simp only [PiLp.zero_apply, threeBusNominalU_inr, mul_one] at hcomp h2
      have hv2 : y₁ (.inr threeBusPQBus) = 2 := by rfl
      have ht1 : y₁ (.inl 0) = 0 := by rfl
      have ht2 : y₁ (.inl 1) = 0 := by rfl
      rw [hv2, ht1, ht2] at h2
      norm_num [hcomp] at h2
    exact ⟨J₁, hderiv, hne,
      exists_newtonStepHalving_of_hasFDerivAt threeBusGrid.pfResidualMap y₁ threeBusNominalU J₁
        hne hderiv⟩
  · have hb := threeBusGridSFMModel.forward_mem_bounds threeBusGrid 0 0 threeBusRawFeatures
      threeBusScenario.genSetpoints
    exact ⟨hb.1, hb.2, hout_eq.1, hout_eq.2⟩
  · refine ⟨hro.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [hro.2.1, hinit_pf]
    · rw [hro.2.2.1, hinit_pf, hpack_eq, threeBus_pfResidualMap_flat]; rfl
    · rw [hro.2.2.2.2.1, hout_eq.1, hout_eq.2]
      exact hfeas
    · rw [hro.2.2.2.2.2, hout_eq.1, hout_eq.2]
      have hl := (threeBus_ift_and_loss_witness).choose_spec.2.1 threeBusFinetuneWeights
      have hcost0 : threeBusGrid.liftedCost
          (threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1)
            (fun _ ↦ 0) (fun _ ↦ 1)) = 0 := by
        rw [ACOPFGrid.liftedCost_def, Fin.sum_univ_two]
        have hp0 : threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
            (fun _ ↦ 1) (.pGen 0) = 0 := by
          rw [ACOPFGrid.restoreFromPowerFlow_pGen_slack]
          have hvFull_eq : ∀ m : Fin 3,
              threeBusGrid.restoredVoltage (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) m = 1 := by
            intro m
            by_cases hm : m ∈ threeBusGrid.controlledBuses
            · rw [threeBusGrid.restoredVoltage_of_mem _ _ hm]
            · rw [threeBusGrid.restoredVoltage_of_not_mem _ _ hm]
          have hni0 : threeBusGrid.nodalActiveInjection
              (threeBusGrid.restoredVoltage (fun _ ↦ 1) (fun _ ↦ 1))
              (restoredAngle (fun _ ↦ 0)) 0 = 0 := by
            simp [ACOPFGrid.nodalActiveInjection_def, ACOPFGrid.pairActiveFlow_def,
              Fin.sum_univ_three, hvFull_eq, threeBusAngleVec_1]
          rw [threeBusGrid_pDemand, hni0]; ring
        have hp1 : threeBusGrid.restoreFromPowerFlow 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
            (fun _ ↦ 1) (.pGen 1) = 0 := by
          rw [ACOPFGrid.restoreFromPowerFlow_pGen_ne (hg := by decide)]
        rw [hp0, hp1]
        simp [threeBusGrid]
      change threeBusGrid.finetuneLossAtControls threeBusFinetuneWeights 0 (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) = 0
      rw [hl, hcost0, mul_zero]
  · have hdPhi : dPhiDu ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun v : EuclideanSpace ℝ threeBusGrid.ControlIdx ↦ v (.inl 0)) h0
      simp [dPhiDu] at hcoord
    have hgamma : gamma ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun v : EuclideanSpace ℝ threeBusGrid.PFResidualIdx ↦
        v (.inr threeBusPQBus)) h0
      simp [gamma] at hcoord
    have hne_cg :
        dispatchScenarioControlGrad threeBusGrid true (some threeBusPFJacobian)
            dPhiDu gamma threeBusPFControlJac ≠
          dispatchScenarioControlGrad threeBusGrid false (some threeBusPFJacobian)
            dPhiDu gamma threeBusPFControlJac := by
      intro heq
      have hcoord := congrArg (fun v : EuclideanSpace ℝ threeBusGrid.ControlIdx ↦
        v (.inr threeBusCtrlBus1)) heq
      rw [hcg_inr1, dispatchScenarioControlGrad_stalled] at hcoord
      simp [dPhiDu] at hcoord
    exact ⟨hdPhi, hgamma, threeBus_pfResidualMap_hasFDerivAt_u,
      dispatchScenarioControlGrad_stalled _ _ _ _ _, hcg_inl0, hcg_inr1, hne_cg⟩
  · let backpropParam : Fin 1 → EuclideanSpace ℝ threeBusGrid.ControlIdx → (Fin 1 → ℝ) :=
      fun _ cg _ ↦ cg (.inl 0) + cg (.inr threeBusCtrlBus1)
    have hstep := finetuneBatchStep_step (ιParam := Fin 1) (batchPred := 0) threeBusGridSFMModel
      threeBusFinetuneWeights adamDefaultParams (AdamState.init 0) (fun _ ↦ threeBusScenario)
      (fun _ _ _ ↦ some threeBusPFJacobian)
      (fun _ ↦ dPhiDu) (fun _ ↦ gamma) (fun _ ↦ threeBusPFControlJac) backpropParam
    rw [AdamState.init_step] at hstep
    have hparams :
        (finetuneBatchStep (ιParam := Fin 1) (batchPred := 0) threeBusGridSFMModel
          threeBusFinetuneWeights adamDefaultParams (AdamState.init 0) (fun _ ↦ threeBusScenario)
          (fun _ _ _ ↦ some threeBusPFJacobian)
          (fun _ ↦ dPhiDu) (fun _ ↦ gamma) (fun _ ↦ threeBusPFControlJac)
          backpropParam).params 0 =
          -adamDefaultParams.lr * (2 / (2 + adamDefaultParams.eps)) := by
      rw [finetuneBatchStep_def (ιParam := Fin 1) (batchPred := 0) threeBusGridSFMModel
        threeBusFinetuneWeights adamDefaultParams (AdamState.init 0) (fun _ ↦ threeBusScenario)
        (fun _ _ _ ↦ some threeBusPFJacobian)
        (fun _ ↦ dPhiDu) (fun _ ↦ gamma) (fun _ ↦ threeBusPFControlJac) backpropParam
        1e-5 1e-4 20 40,
        finetuneAdamStep_def,
        adamStep_init_params (hβ1 := by rw [adamDefaultParams_beta1]; norm_num)
          (hβ2 := by rw [adamDefaultParams_beta2]; norm_num)]
      have hro0 :
          (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
            (fun _ _ ↦ some threeBusPFJacobian)).converged = true := hro.2.2.2.1
      simp only [Nat.zero_add, Nat.cast_one, div_one, Pi.zero_apply, zero_sub]
      have hcg_sum :
          (∑ x : Fin (0 + 1),
            backpropParam x (dispatchScenarioControlGrad threeBusScenario.grid
              (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
                (fun _ _ ↦ some threeBusPFJacobian)).converged
              (some threeBusPFJacobian) dPhiDu gamma threeBusPFControlJac) 0) = 2 := by
        have h1 :
            (∑ x : Fin (0 + 1),
              backpropParam x (dispatchScenarioControlGrad threeBusScenario.grid
                (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
                  (fun _ _ ↦ some threeBusPFJacobian)).converged
                (some threeBusPFJacobian) dPhiDu gamma threeBusPFControlJac) 0) =
              backpropParam 0 (dispatchScenarioControlGrad threeBusGrid
                (runScenarioPF threeBusGridSFMModel threeBusFinetuneWeights threeBusScenario
                  (fun _ _ ↦ some threeBusPFJacobian)).converged
                (some threeBusPFJacobian) dPhiDu gamma threeBusPFControlJac) 0 :=
          Fin.sum_univ_one _
        rw [h1]
        dsimp only [backpropParam]
        rw [hro0, hcg_inl0, hcg_inr1]
        norm_num
      rw [hcg_sum, show |(2 : ℝ)| = 2 by norm_num]
      ring
    have hparams_ne :
        (finetuneBatchStep (ιParam := Fin 1) (batchPred := 0) threeBusGridSFMModel
          threeBusFinetuneWeights adamDefaultParams (AdamState.init 0) (fun _ ↦ threeBusScenario)
          (fun _ _ _ ↦ some threeBusPFJacobian)
          (fun _ ↦ dPhiDu) (fun _ ↦ gamma) (fun _ ↦ threeBusPFControlJac)
          backpropParam).params ≠ 0 := by
      intro h0
      have h0_at := congrArg (fun f : Fin 1 → ℝ ↦ f 0) h0
      rw [hparams, Pi.zero_apply, adamDefaultParams_lr, adamDefaultParams_eps] at h0_at
      norm_num at h0_at
    exact ⟨hstep, hparams, hparams_ne⟩

end EndToEndGridSFMAndAlg1

end Papers.arxiv_2609_30173
