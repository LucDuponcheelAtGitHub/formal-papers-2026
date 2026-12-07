module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346v2, https://arxiv.org/abs/2607.01346. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_01346.Continuous
public import Papers.arxiv_2607_01346.Discretization

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Micro-Macro Transport (HMMT) Algorithm

Formalizes Section 4 (Hybrid MMT Algorithm) of Shaw and Anistratov (*Hybrid Two-Level Transport
Method with Solution Decomposition in Macro and Micro Components*, `arXiv:2607.01346v2`):

1. **Micro boundary sources and angular moments** (`microBoundarySourcePos`,
   `microBoundarySourceNeg`, `microCellMoment`, `microEdgeMoment`).
2. **Discrete Eddington, boundary closures, and flux reconstruction** (`discreteCellEddington`,
   `discreteEdgeEddington`, `exactDiscreteCellEddington`, `exactDiscreteEdgeEddington`,
   `discreteLeftBoundaryFactor`, `discreteRightBoundaryFactor`, `totalCellScalarFlux`,
   `totalEdgeScalarFlux`, `discreteEdgeEddington_vs_exact_counterexample`).
3. **HMMT fixed-point iteration and balance consistency** (`initEddington`, `initCL`, `initCR`,
   `hmmtConverged`, `HMMTStepResult`, `hmmtStep`, `IsHMMTFixedPoint`,
   `IsDiscreteMicroSolution`, `IsDiscreteMicroBalance`, `hmmt_fixedPoint_transport_balance`,
   `hmmt_fixedPoint_transport_balance_of_balance`). See `Iteration.lean` for the multi-step
   Algorithm 1 closure iteration and correlated MC particle-history interface.

## Source correspondence

* `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv-v2.tex`:
  Section 4 (Algorithm 1, Eqs. (19)--(23), lines 258--321).

## Formalization Notes

* **Discrete Eddington closure macro coefficients (Section 4, Eq. (22), lines 311--312)**: the
  source writes $\bar E_i = \frac{\frac{2}{3}\bar\Phi_i + \delta\bar\varphi_{2,i}}{2\bar\Phi_i +
  \delta\bar\varphi_{0,i}}$ and $E_i = \frac{\frac{2}{3}\Phi_i + \delta\varphi_{2,i}}{2\Phi_i +
  \delta\varphi_{0,i}}$, doubling the $P_1$ macro moments without doubling the micro moments
  (`discreteEdgeEddington_eq_exact_iff`, `discreteEdgeEddington_vs_exact_counterexample`).
-/

public section

namespace Papers.arxiv_2607_01346

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Discrete Micro Boundary Sources and Angular Moments -/

section MicroMomentsAndBCs

/-- Left-boundary micro source $Q_b^+(\mu) = \psi_{in}^+(\mu) - \Psi_0(\mu)$ ($\mu > 0$). -/
@[expose] noncomputable def microBoundarySourcePos (ψInPos : ℝ → ℝ) {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (μ : ℝ) : ℝ := ψInPos μ - macroEdgeP1 Φ J 0 μ

/-- Definitional unfolding of `microBoundarySourcePos`. -/
theorem microBoundarySourcePos_def (ψInPos : ℝ → ℝ) {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (μ : ℝ) :
    microBoundarySourcePos ψInPos Φ J μ = ψInPos μ - macroEdgeP1 Φ J 0 μ := rfl

/-- Vacuum-inflow left-boundary micro source $Q_b^+(\mu) = -\Psi_0(\mu)$ ($\mu > 0$). -/
@[expose] noncomputable def microBoundarySourcePosPure {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (μ : ℝ) : ℝ :=
  -macroEdgeP1 Φ J 0 μ

/-- Definitional unfolding of `microBoundarySourcePosPure`. -/
theorem microBoundarySourcePosPure_def {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (μ : ℝ) :
    microBoundarySourcePosPure Φ J μ = -macroEdgeP1 Φ J 0 μ := rfl

/-- Right-boundary micro source $Q_b^-(\mu) = \psi_{in}^-(\mu) - \Psi_I(\mu)$ ($\mu < 0$). -/
@[expose] noncomputable def microBoundarySourceNeg (ψInNeg : ℝ → ℝ) {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (μ : ℝ) : ℝ := ψInNeg μ - macroEdgeP1 Φ J (Fin.last I) μ
/-- Definitional unfolding of `microBoundarySourceNeg`. -/
theorem microBoundarySourceNeg_def (ψInNeg : ℝ → ℝ) {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (μ : ℝ) :
    microBoundarySourceNeg ψInNeg Φ J μ = ψInNeg μ - macroEdgeP1 Φ J (Fin.last I) μ := rfl

/-- Vacuum-inflow right-boundary micro source $Q_b^-(\mu) = -\Psi_I(\mu)$ ($\mu < 0$). -/
@[expose] noncomputable def microBoundarySourceNegPure {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (μ : ℝ) : ℝ :=
  -macroEdgeP1 Φ J (Fin.last I) μ
/-- Definitional unfolding of `microBoundarySourceNegPure`. -/
theorem microBoundarySourceNegPure_def {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (μ : ℝ) :
    microBoundarySourceNegPure Φ J μ = -macroEdgeP1 Φ J (Fin.last I) μ := rfl

/-- Under zero incoming left boundary flux, `microBoundarySourcePos` reduces to
`microBoundarySourcePosPure`. -/
theorem microBoundarySourcePos_zero_inflow {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (μ : ℝ) :
    microBoundarySourcePos 0 Φ J μ = microBoundarySourcePosPure Φ J μ := by
  rw [microBoundarySourcePos_def, microBoundarySourcePosPure_def, Pi.zero_apply, zero_sub]
/-- Under zero incoming right boundary flux, `microBoundarySourceNeg` reduces to
`microBoundarySourceNegPure`. -/
theorem microBoundarySourceNeg_zero_inflow {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (μ : ℝ) :
    microBoundarySourceNeg 0 Φ J μ = microBoundarySourceNegPure Φ J μ := by
  rw [microBoundarySourceNeg_def, microBoundarySourceNegPure_def, Pi.zero_apply, zero_sub]

private lemma continuous_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    Continuous (macroEdgeP1 Φ J j) := by
  rw [show macroEdgeP1 Φ J j = fun μ ↦ (1 / 2 : ℝ) * (Φ j + 3 * μ * J j) from by
    ext μ; rw [macroEdgeP1_def]]; fun_prop

private lemma integral_neg_one_zero_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    (∫ μ in (-1 : ℝ)..0, macroEdgeP1 Φ J j μ) = (1 / 2 : ℝ) * Φ j - (3 / 4 : ℝ) * J j := by
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 2 : ℝ) * J j * μ) volume (-1) 0 :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  rw [show (fun μ ↦ macroEdgeP1 Φ J j μ) = fun μ ↦ (1 / 2 : ℝ) * Φ j * 1 + (3 / 2 : ℝ) * J j * μ
      from by ext μ; rw [macroEdgeP1_def]; ring,
    intervalIntegral.integral_add intervalIntegrable_const h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_neg_one_zero, integral_id_neg_one_zero]; ring

private lemma integral_mul_neg_one_zero_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (j : Fin (I + 1)) :
    (∫ μ in (-1 : ℝ)..0, μ * macroEdgeP1 Φ J j μ) = -(1 / 4 : ℝ) * Φ j + (1 / 2 : ℝ) * J j := by
  have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 2 : ℝ) * Φ j * μ) volume (-1) 0 :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 2 : ℝ) * J j * μ ^ 2) volume (-1) 0 :=
    (continuousOn_const.mul (continuousOn_pow 2)).intervalIntegrable_of_Icc (by norm_num)
  rw [show (fun μ ↦ μ * macroEdgeP1 Φ J j μ) =
      fun μ ↦ (1 / 2 : ℝ) * Φ j * μ + (3 / 2 : ℝ) * J j * μ ^ 2 from by
    ext μ; rw [macroEdgeP1_def]; ring, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_neg_one_zero, integral_pow]; norm_num; ring

private lemma integral_zero_one_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    (∫ μ in (0 : ℝ)..1, macroEdgeP1 Φ J j μ) = (1 / 2 : ℝ) * Φ j + (3 / 4 : ℝ) * J j := by
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 2 : ℝ) * J j * μ) volume 0 1 :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  rw [show (fun μ ↦ macroEdgeP1 Φ J j μ) = fun μ ↦ (1 / 2 : ℝ) * Φ j * 1 + (3 / 2 : ℝ) * J j * μ
      from by ext μ; rw [macroEdgeP1_def]; ring,
    intervalIntegral.integral_add intervalIntegrable_const h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_one_zero_one, integral_id_zero_one]; ring

private lemma integral_mul_zero_one_macroEdgeP1 {I : ℕ} (Φ J : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    (∫ μ in (0 : ℝ)..1, μ * macroEdgeP1 Φ J j μ) = (1 / 4 : ℝ) * Φ j + (1 / 2 : ℝ) * J j := by
  have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 2 : ℝ) * Φ j * μ) volume 0 1 :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 2 : ℝ) * J j * μ ^ 2) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_pow 2)).intervalIntegrable_of_Icc (by norm_num)
  rw [show (fun μ ↦ μ * macroEdgeP1 Φ J j μ) =
      fun μ ↦ (1 / 2 : ℝ) * Φ j * μ + (3 / 2 : ℝ) * J j * μ ^ 2 from by
    ext μ; rw [macroEdgeP1_def]; ring, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_zero_one, integral_pow]; norm_num; ring

/-- Incoming half-range integral of the vacuum left-boundary micro source on `[0, 1]`. -/
theorem integral_microBoundarySourcePosPure {I : ℕ} (Φ J : Fin (I + 1) → ℝ) :
    (∫ μ in (0 : ℝ)..1, microBoundarySourcePosPure Φ J μ) =
      -((1 / 2 : ℝ) * Φ 0 + (3 / 4 : ℝ) * J 0) := by
  rw [show (fun μ ↦ microBoundarySourcePosPure Φ J μ) = fun μ ↦ -macroEdgeP1 Φ J 0 μ from rfl,
    intervalIntegral.integral_neg, integral_zero_one_macroEdgeP1]

/-- Incoming half-range integral of the left-boundary micro source on `[0, 1]`. -/
theorem integral_microBoundarySourcePos {ψInPos : ℝ → ℝ} {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (hψ : IntervalIntegrable ψInPos volume 0 1) :
    (∫ μ in (0 : ℝ)..1, microBoundarySourcePos ψInPos Φ J μ) =
      inflowFluxPos ψInPos - ((1 / 2 : ℝ) * Φ 0 + (3 / 4 : ℝ) * J 0) := by
  rw [show (fun μ ↦ microBoundarySourcePos ψInPos Φ J μ) =
      fun μ ↦ ψInPos μ - macroEdgeP1 Φ J 0 μ from rfl,
    intervalIntegral.integral_sub hψ ((continuous_macroEdgeP1 Φ J 0).intervalIntegrable 0 1),
    inflowFluxPos_def, integral_zero_one_macroEdgeP1]

/-- Incoming half-range integral of the vacuum right-boundary micro source on `[-1, 0]`. -/
theorem integral_microBoundarySourceNegPure {I : ℕ} (Φ J : Fin (I + 1) → ℝ) :
    (∫ μ in (-1 : ℝ)..0, microBoundarySourceNegPure Φ J μ) =
      -((1 / 2 : ℝ) * Φ (Fin.last I) - (3 / 4 : ℝ) * J (Fin.last I)) := by
  rw [show (fun μ ↦ microBoundarySourceNegPure Φ J μ) =
      fun μ ↦ -macroEdgeP1 Φ J (Fin.last I) μ from rfl,
    intervalIntegral.integral_neg, integral_neg_one_zero_macroEdgeP1]

/-- Incoming half-range integral of the right-boundary micro source on `[-1, 0]`. -/
theorem integral_microBoundarySourceNeg {ψInNeg : ℝ → ℝ} {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (hψ : IntervalIntegrable ψInNeg volume (-1) 0) :
    (∫ μ in (-1 : ℝ)..0, microBoundarySourceNeg ψInNeg Φ J μ) =
      inflowFluxNeg ψInNeg - ((1 / 2 : ℝ) * Φ (Fin.last I) - (3 / 4 : ℝ) * J (Fin.last I)) := by
  rw [show (fun μ ↦ microBoundarySourceNeg ψInNeg Φ J μ) =
      fun μ ↦ ψInNeg μ - macroEdgeP1 Φ J (Fin.last I) μ from rfl,
    intervalIntegral.integral_sub hψ
      ((continuous_macroEdgeP1 Φ J (Fin.last I)).intervalIntegrable (-1) 0),
    inflowFluxNeg_def, integral_neg_one_zero_macroEdgeP1]

/-- Cell-average $n$-th angular moment $\delta\bar\varphi_{n,i} = (\Delta x_i)^{-1}
\int_{x_i}^{x_{i+1}} \int_{-1}^1 \mu^n \delta\psi(t, \mu)\,\mathrm{d}\mu\,\mathrm{d}t$. -/
@[expose] noncomputable def microCellMoment {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ)
    (n : ℕ) (i : Fin I) : ℝ :=
  (cellWidth x i)⁻¹ * ∫ t in x i.castSucc..x i.succ, ∫ μ in (-1 : ℝ)..1, μ ^ n * δψ t μ
/-- Definitional unfolding of `microCellMoment`. -/
theorem microCellMoment_def {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin I) :
    microCellMoment x δψ n i = (cellWidth x i)⁻¹ *
      ∫ t in x i.castSucc..x i.succ, ∫ μ in (-1 : ℝ)..1, μ ^ n * δψ t μ := rfl

/-- Cell-edge $n$-th angular moment
$\delta\varphi_{n,j} = \int_{-1}^1 \mu^n \delta\psi(x_j, \mu)\,\mathrm{d}\mu$. -/
@[expose] noncomputable def microEdgeMoment {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ)
    (n : ℕ) (j : Fin (I + 1)) : ℝ := ∫ μ in (-1 : ℝ)..1, μ ^ n * δψ (x j) μ

/-- Definitional unfolding of `microEdgeMoment`. -/
theorem microEdgeMoment_def {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (n : ℕ)
    (j : Fin (I + 1)) : microEdgeMoment x δψ n j = ∫ μ in (-1 : ℝ)..1, μ ^ n * δψ (x j) μ := rfl
/-- Zeroth edge micro moment equals `scalarFlux δψ (x j)`. -/
theorem microEdgeMoment_zero {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (j : Fin (I + 1)) :
    microEdgeMoment x δψ 0 j = scalarFlux δψ (x j) := by simp [microEdgeMoment_def, scalarFlux_def]
/-- First edge micro moment equals `particleCurrent δψ (x j)`. -/
theorem microEdgeMoment_one {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (j : Fin (I + 1)) :
    microEdgeMoment x δψ 1 j = particleCurrent δψ (x j) := by
  simp [microEdgeMoment_def, particleCurrent_def]
/-- Second edge micro moment equals `secondMoment δψ (x j)`. -/
theorem microEdgeMoment_two {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (j : Fin (I + 1)) :
    microEdgeMoment x δψ 2 j = secondMoment δψ (x j) := by
  simp [microEdgeMoment_def, secondMoment_def]
/-- Zeroth cell micro moment equals `cellAverage (scalarFlux δψ) x i`. -/
theorem microCellMoment_zero {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (i : Fin I) :
    microCellMoment x δψ 0 i = cellAverage (scalarFlux δψ) x i := by
  simp [microCellMoment_def, cellAverage_def, scalarFlux_def]
/-- First cell micro moment equals `cellAverage (particleCurrent δψ) x i`. -/
theorem microCellMoment_one {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (i : Fin I) :
    microCellMoment x δψ 1 i = cellAverage (particleCurrent δψ) x i := by
  simp [microCellMoment_def, cellAverage_def, particleCurrent_def]
/-- Second cell micro moment equals `cellAverage (secondMoment δψ) x i`. -/
theorem microCellMoment_two {I : ℕ} (x : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (i : Fin I) :
    microCellMoment x δψ 2 i = cellAverage (secondMoment δψ) x i := by
  simp [microCellMoment_def, cellAverage_def, secondMoment_def]

end MicroMomentsAndBCs

/-! ### 2. Discrete Eddington, Boundary Closures, and Flux Reconstruction -/

section DiscreteClosuresAndReconstruction

/-- Literal cell-average Eddington factor formula written in the source paper. -/
@[expose] noncomputable def discreteCellEddington {I : ℕ} (ΦBar δφ0Bar δφ2Bar : Fin I → ℝ)
    (i : Fin I) : ℝ := ((2 / 3 : ℝ) * ΦBar i + δφ2Bar i) / (2 * ΦBar i + δφ0Bar i)
/-- Definitional unfolding of `discreteCellEddington`. -/
theorem discreteCellEddington_def {I : ℕ} (ΦBar δφ0Bar δφ2Bar : Fin I → ℝ) (i : Fin I) :
    discreteCellEddington ΦBar δφ0Bar δφ2Bar i =
      ((2 / 3 : ℝ) * ΦBar i + δφ2Bar i) / (2 * ΦBar i + δφ0Bar i) := rfl
/-- Literal cell-edge Eddington factor formula written in the source paper. -/
@[expose] noncomputable def discreteEdgeEddington {I : ℕ} (Φ δφ0 δφ2 : Fin (I + 1) → ℝ)
    (j : Fin (I + 1)) : ℝ := ((2 / 3 : ℝ) * Φ j + δφ2 j) / (2 * Φ j + δφ0 j)
/-- Definitional unfolding of `discreteEdgeEddington`. -/
theorem discreteEdgeEddington_def {I : ℕ} (Φ δφ0 δφ2 : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    discreteEdgeEddington Φ δφ0 δφ2 j = ((2 / 3 : ℝ) * Φ j + δφ2 j) / (2 * Φ j + δφ0 j) := rfl

/-- Exact $P_1$-consistent cell-average Eddington factor. -/
@[expose] noncomputable def exactDiscreteCellEddington {I : ℕ} (ΦBar δφ0Bar δφ2Bar : Fin I → ℝ)
    (i : Fin I) : ℝ := ((1 / 3 : ℝ) * ΦBar i + δφ2Bar i) / (ΦBar i + δφ0Bar i)
/-- Definitional unfolding of `exactDiscreteCellEddington`. -/
theorem exactDiscreteCellEddington_def {I : ℕ} (ΦBar δφ0Bar δφ2Bar : Fin I → ℝ) (i : Fin I) :
    exactDiscreteCellEddington ΦBar δφ0Bar δφ2Bar i =
      ((1 / 3 : ℝ) * ΦBar i + δφ2Bar i) / (ΦBar i + δφ0Bar i) := rfl
/-- Exact $P_1$-consistent cell-edge Eddington factor. -/
@[expose] noncomputable def exactDiscreteEdgeEddington {I : ℕ} (Φ δφ0 δφ2 : Fin (I + 1) → ℝ)
    (j : Fin (I + 1)) : ℝ := ((1 / 3 : ℝ) * Φ j + δφ2 j) / (Φ j + δφ0 j)
/-- Definitional unfolding of `exactDiscreteEdgeEddington`. -/
theorem exactDiscreteEdgeEddington_def {I : ℕ} (Φ δφ0 δφ2 : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    exactDiscreteEdgeEddington Φ δφ0 δφ2 j = ((1 / 3 : ℝ) * Φ j + δφ2 j) / (Φ j + δφ0 j) := rfl

/-- `exactDiscreteEdgeEddington` equals `eddingtonFactor` on $\Psi_j + \delta\psi(x_j, \cdot)$. -/
theorem exactDiscreteEdgeEddington_eq_eddingtonFactor {I : ℕ} (x : Fin (I + 1) → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (j : Fin (I + 1))
    (h0 : IntervalIntegrable (δψ (x j)) volume (-1) 1)
    (h2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * δψ (x j) μ) volume (-1) 1) :
    exactDiscreteEdgeEddington Φ (fun k ↦ microEdgeMoment x δψ 0 k)
        (fun k ↦ microEdgeMoment x δψ 2 k) j =
      eddingtonFactor (fun t μ ↦ macroEdgeP1 Φ J j μ + δψ t μ) (x j) := by
  have hm := continuous_macroEdgeP1 Φ J j
  have hm2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * macroEdgeP1 Φ J j μ) volume (-1) 1 :=
    ((continuous_pow 2).mul hm).intervalIntegrable (-1) 1
  have hsf : scalarFlux (fun t μ ↦ macroEdgeP1 Φ J j μ + δψ t μ) (x j) =
      Φ j + scalarFlux δψ (x j) := by
    rw [scalarFlux_def, intervalIntegral.integral_add (hm.intervalIntegrable (-1) 1) h0,
      integral_macroEdgeP1, scalarFlux_def]
  have hsm : secondMoment (fun t μ ↦ macroEdgeP1 Φ J j μ + δψ t μ) (x j) =
      (1 / 3 : ℝ) * Φ j + secondMoment δψ (x j) := by
    rw [secondMoment_def, show (fun μ ↦ μ ^ 2 * (macroEdgeP1 Φ J j μ + δψ (x j) μ)) =
        fun μ ↦ μ ^ 2 * macroEdgeP1 Φ J j μ + μ ^ 2 * δψ (x j) μ from by ext μ; ring,
      intervalIntegral.integral_add hm2 h2, integral_sq_mul_macroEdgeP1, secondMoment_def]
  rw [exactDiscreteEdgeEddington_def, eddingtonFactor_def, microEdgeMoment_zero,
    microEdgeMoment_two, hsf, hsm]

/-- Cellwise ratio identity for `exactDiscreteCellEddington`. -/
theorem exactDiscreteCellEddington_eq_ratio {I : ℕ} (x : Fin (I + 1) → ℝ)
    (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (i : Fin I)
    (hdx : cellWidth x i ≠ 0)
    (h0 : IntervalIntegrable (fun t ↦ ∫ μ in (-1 : ℝ)..1, δψ t μ) volume
      (x i.castSucc) (x i.succ))
    (h2 : IntervalIntegrable (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * δψ t μ) volume
      (x i.castSucc) (x i.succ))
    (hpt0 : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), IntervalIntegrable (δψ t) volume (-1) 1)
    (hpt2 : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 2 * δψ t μ) volume (-1) 1)
    (hle : x i.castSucc ≤ x i.succ) :
    exactDiscreteCellEddington ΦBar (fun k ↦ microCellMoment x δψ 0 k)
        (fun k ↦ microCellMoment x δψ 2 k) i =
      cellAverage (secondMoment (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ)) x i /
        cellAverage (scalarFlux (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ)) x i := by
  have hm_cont : Continuous (macroCellAvgP1 ΦBar J i) := by
    rw [show macroCellAvgP1 ΦBar J i =
        fun μ ↦ (1 / 2 : ℝ) * (ΦBar i + (3 / 2 : ℝ) * μ * (J i.succ + J i.castSucc)) from by
      ext μ; rw [macroCellAvgP1_def]]; fun_prop
  have hm0 : IntervalIntegrable (macroCellAvgP1 ΦBar J i) volume (-1) 1 :=
    hm_cont.intervalIntegrable (-1) 1
  have hm2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * macroCellAvgP1 ΦBar J i μ) volume (-1) 1 :=
    ((continuous_pow 2).mul hm_cont).intervalIntegrable (-1) 1
  have hcongr0 : (∫ t in x i.castSucc..x i.succ,
        scalarFlux (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ) t) =
      ∫ t in x i.castSucc..x i.succ, (ΦBar i + scalarFlux δψ t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hle] at ht; rw [scalarFlux_def,
        intervalIntegral.integral_add hm0 (hpt0 t ht), integral_macroCellAvgP1, scalarFlux_def]
  have hcongr2 : (∫ t in x i.castSucc..x i.succ,
        secondMoment (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ) t) =
      ∫ t in x i.castSucc..x i.succ, ((1 / 3 : ℝ) * ΦBar i + secondMoment δψ t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hle] at ht
      rw [secondMoment_def, show (fun μ ↦ μ ^ 2 * (macroCellAvgP1 ΦBar J i μ + δψ t μ)) =
          fun μ ↦ μ ^ 2 * macroCellAvgP1 ΦBar J i μ + μ ^ 2 * δψ t μ from by ext μ; ring,
        intervalIntegral.integral_add hm2 (hpt2 t ht), integral_sq_mul_macroCellAvgP1,
        secondMoment_def]
  have hsf : IntervalIntegrable (scalarFlux δψ) volume (x i.castSucc) (x i.succ) := by
    rw [show scalarFlux δψ = fun t ↦ ∫ μ in (-1 : ℝ)..1, δψ t μ from
      funext fun t ↦ scalarFlux_def δψ t]; exact h0
  have hsm : IntervalIntegrable (secondMoment δψ) volume (x i.castSucc) (x i.succ) := by
    rw [show secondMoment δψ = fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 2 * δψ t μ from
      funext fun t ↦ secondMoment_def δψ t]; exact h2
  have havg0 : cellAverage (scalarFlux (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ)) x i =
      ΦBar i + microCellMoment x δψ 0 i := by
    rw [cellAverage_def, hcongr0,
      intervalIntegral.integral_add (μ := volume) intervalIntegrable_const hsf, mul_add,
      ← cellAverage_def, cellAverage_const (ΦBar i) hdx, ← cellAverage_def, microCellMoment_zero]
  have havg2 : cellAverage (secondMoment (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ)) x i =
      (1 / 3 : ℝ) * ΦBar i + microCellMoment x δψ 2 i := by
    rw [cellAverage_def, hcongr2,
      intervalIntegral.integral_add (μ := volume) intervalIntegrable_const hsm, mul_add,
      ← cellAverage_def, cellAverage_const ((1 / 3 : ℝ) * ΦBar i) hdx, ← cellAverage_def,
      microCellMoment_two]
  rw [exactDiscreteCellEddington_def, havg0, havg2]

/-- When cell-edge micro moments vanish, both Eddington formulas equal `1 / 3`. -/
theorem discreteEdgeEddington_eq_exact_of_zero {I : ℕ} (Φ δφ0 δφ2 : Fin (I + 1) → ℝ)
    (j : Fin (I + 1)) (h0 : δφ0 j = 0) (h2 : δφ2 j = 0) (hΦ : Φ j ≠ 0) :
    discreteEdgeEddington Φ δφ0 δφ2 j = (1 / 3 : ℝ) ∧
      exactDiscreteEdgeEddington Φ δφ0 δφ2 j = (1 / 3 : ℝ) := by
  rw [discreteEdgeEddington_def, exactDiscreteEdgeEddington_def, h0, h2, add_zero, add_zero]
  exact ⟨by field_simp [hΦ], by field_simp [hΦ]; ring⟩
/-- When cell-average micro moments vanish, both Eddington formulas equal `1 / 3`. -/
theorem discreteCellEddington_eq_exact_of_zero {I : ℕ} (ΦBar δφ0Bar δφ2Bar : Fin I → ℝ)
    (i : Fin I) (h0 : δφ0Bar i = 0) (h2 : δφ2Bar i = 0) (hΦ : ΦBar i ≠ 0) :
    discreteCellEddington ΦBar δφ0Bar δφ2Bar i = (1 / 3 : ℝ) ∧
      exactDiscreteCellEddington ΦBar δφ0Bar δφ2Bar i = (1 / 3 : ℝ) := by
  rw [discreteCellEddington_def, exactDiscreteCellEddington_def, h0, h2, add_zero, add_zero]
  exact ⟨by field_simp [hΦ], by field_simp [hΦ]; ring⟩

/-- Agreement characterization: `discreteEdgeEddington` matches `exactDiscreteEdgeEddington`
if and only if $\Phi_j (\delta\varphi_{0,j} - 3\delta\varphi_{2,j}) = 0$. -/
theorem discreteEdgeEddington_eq_exact_iff {I : ℕ} (Φ δφ0 δφ2 : Fin (I + 1) → ℝ)
    (j : Fin (I + 1)) (h1 : Φ j + δφ0 j ≠ 0) (h2 : 2 * Φ j + δφ0 j ≠ 0) :
    discreteEdgeEddington Φ δφ0 δφ2 j = exactDiscreteEdgeEddington Φ δφ0 δφ2 j ↔
      Φ j * (δφ0 j - 3 * δφ2 j) = 0 := by
  rw [discreteEdgeEddington_def, exactDiscreteEdgeEddington_def, div_eq_div_iff h2 h1]
  constructor <;> intro h <;> linarith

/-- Counterexample for the literal discrete Eddington-formula discrepancy: for $\Phi_j = 2$,
$J_j = 0$, and $\delta\psi(x_j, \mu) = \frac{3}{2}\mu^2 - \frac{1}{2}$, we have
$\psi \ge \frac{1}{2} > 0$, $\delta\varphi_{0,j} = 0$, $\delta\varphi_{2,j} = \frac{4}{15}$,
exact Eddington factor $\frac{7}{15}$, and `discreteEdgeEddington = 2 / 5 ≠ 7 / 15`. -/
theorem discreteEdgeEddington_vs_exact_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    let Φ : Fin 2 → ℝ := fun _ ↦ 2
    let J : Fin 2 → ℝ := fun _ ↦ 0
    let δψ : ℝ → ℝ → ℝ := fun _ μ ↦ (3 / 2 : ℝ) * μ ^ 2 - (1 / 2 : ℝ)
    let ψ : ℝ → ℝ → ℝ := fun t μ ↦ macroEdgeP1 Φ J 0 μ + δψ t μ
    (∀ t μ : ℝ, (1 / 2 : ℝ) ≤ ψ t μ) ∧
      microEdgeMoment x δψ 0 0 = 0 ∧ microEdgeMoment x δψ 2 0 = (4 / 15 : ℝ) ∧
      eddingtonFactor ψ (x 0) = (7 / 15 : ℝ) ∧
      exactDiscreteEdgeEddington Φ (fun k ↦ microEdgeMoment x δψ 0 k)
        (fun k ↦ microEdgeMoment x δψ 2 k) 0 = (7 / 15 : ℝ) ∧
      discreteEdgeEddington Φ (fun k ↦ microEdgeMoment x δψ 0 k)
        (fun k ↦ microEdgeMoment x δψ 2 k) 0 = (2 / 5 : ℝ) ∧
      discreteEdgeEddington Φ (fun k ↦ microEdgeMoment x δψ 0 k)
        (fun k ↦ microEdgeMoment x δψ 2 k) 0 ≠ eddingtonFactor ψ (x 0) := by
  intro x Φ J δψ ψ
  have hpos : ∀ t μ : ℝ, (1 / 2 : ℝ) ≤ ψ t μ := fun t μ ↦ by
    change (1 / 2 : ℝ) ≤ macroEdgeP1 Φ J 0 μ + δψ t μ
    rw [macroEdgeP1_def]; simp only [Φ, J, δψ]; nlinarith [sq_nonneg μ]
  have hm0 : microEdgeMoment x δψ 0 0 = 0 := by
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 2 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuousOn_const.mul (continuousOn_pow 2)).intervalIntegrable_of_Icc (by norm_num)
    rw [microEdgeMoment_def, show (fun μ ↦ μ ^ 0 * δψ (x 0) μ) =
        fun μ ↦ (3 / 2 : ℝ) * μ ^ 2 - (1 / 2 : ℝ) from by ext μ; simp [δψ],
      intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one,
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hm2 : microEdgeMoment x δψ 2 0 = (4 / 15 : ℝ) := by
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 2 : ℝ) * μ ^ 4) volume (-1) 1 :=
      (continuousOn_const.mul (continuousOn_pow 4)).intervalIntegrable_of_Icc (by norm_num)
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 2 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuousOn_const.mul (continuousOn_pow 2)).intervalIntegrable_of_Icc (by norm_num)
    rw [microEdgeMoment_def, show (fun μ ↦ μ ^ 2 * δψ (x 0) μ) =
        fun μ ↦ (3 / 2 : ℝ) * μ ^ 4 - (1 / 2 : ℝ) * μ ^ 2 from by ext μ; simp only [δψ]; ring,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_pow]; norm_num
  have hcont_δ : IntervalIntegrable (δψ (x 0)) volume (-1) 1 :=
    ((continuous_const.mul (continuous_pow 2)).sub continuous_const).intervalIntegrable (-1) 1
  have hcont_δ2 : IntervalIntegrable (fun μ ↦ μ ^ 2 * δψ (x 0) μ) volume (-1) 1 :=
    ((continuous_pow 2).mul
      ((continuous_const.mul (continuous_pow 2)).sub continuous_const)).intervalIntegrable (-1) 1
  have hexact : exactDiscreteEdgeEddington Φ (fun k ↦ microEdgeMoment x δψ 0 k)
      (fun k ↦ microEdgeMoment x δψ 2 k) 0 = (7 / 15 : ℝ) := by
    rw [exactDiscreteEdgeEddington_def, hm0, hm2]; norm_num [Φ]
  have hedd : eddingtonFactor ψ (x 0) = (7 / 15 : ℝ) := by
    rw [← exactDiscreteEdgeEddington_eq_eddingtonFactor x Φ J δψ 0 hcont_δ hcont_δ2]; exact hexact
  have hlit : discreteEdgeEddington Φ (fun k ↦ microEdgeMoment x δψ 0 k)
      (fun k ↦ microEdgeMoment x δψ 2 k) 0 = (2 / 5 : ℝ) := by
    rw [discreteEdgeEddington_def, hm0, hm2]; norm_num [Φ]
  exact ⟨hpos, hm0, hm2, hedd, hexact, hlit, by rw [hlit, hedd]; norm_num⟩

/-- Exact discrete left half-range boundary closure factor $C_L$. -/
@[expose] noncomputable def discreteLeftBoundaryFactor (Φ0 J0 δφ0L δφ1L : ℝ) : ℝ :=
  (-(1 / 4 : ℝ) * Φ0 + (1 / 2 : ℝ) * J0 + δφ1L) / ((1 / 2 : ℝ) * Φ0 - (3 / 4 : ℝ) * J0 + δφ0L)
/-- Definitional unfolding of `discreteLeftBoundaryFactor`. -/
theorem discreteLeftBoundaryFactor_def (Φ0 J0 δφ0L δφ1L : ℝ) :
    discreteLeftBoundaryFactor Φ0 J0 δφ0L δφ1L =
      (-(1 / 4 : ℝ) * Φ0 + (1 / 2 : ℝ) * J0 + δφ1L) /
        ((1 / 2 : ℝ) * Φ0 - (3 / 4 : ℝ) * J0 + δφ0L) := rfl
/-- Exact discrete right half-range boundary closure factor $C_R$. -/
@[expose] noncomputable def discreteRightBoundaryFactor (ΦI JI δφ0R δφ1R : ℝ) : ℝ :=
  ((1 / 4 : ℝ) * ΦI + (1 / 2 : ℝ) * JI + δφ1R) / ((1 / 2 : ℝ) * ΦI + (3 / 4 : ℝ) * JI + δφ0R)
/-- Definitional unfolding of `discreteRightBoundaryFactor`. -/
theorem discreteRightBoundaryFactor_def (ΦI JI δφ0R δφ1R : ℝ) :
    discreteRightBoundaryFactor ΦI JI δφ0R δφ1R =
      ((1 / 4 : ℝ) * ΦI + (1 / 2 : ℝ) * JI + δφ1R) /
        ((1 / 2 : ℝ) * ΦI + (3 / 4 : ℝ) * JI + δφ0R) := rfl

/-- `discreteLeftBoundaryFactor` equals `leftBoundaryFactor` of $\Psi_0 + \delta\psi(0, \cdot)$. -/
theorem discreteLeftBoundaryFactor_eq_leftBoundaryFactor {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (δψ : ℝ → ℝ → ℝ) (h0 : IntervalIntegrable (δψ 0) volume (-1) 0)
    (h1 : IntervalIntegrable (fun μ ↦ μ * δψ 0 μ) volume (-1) 0) :
    discreteLeftBoundaryFactor (Φ 0) (J 0)
        (∫ μ in (-1 : ℝ)..0, δψ 0 μ) (∫ μ in (-1 : ℝ)..0, μ * δψ 0 μ) =
      leftBoundaryFactor (fun _ μ ↦ macroEdgeP1 Φ J 0 μ + δψ 0 μ) := by
  have hm_cont := continuous_macroEdgeP1 Φ J 0
  have hμm : IntervalIntegrable (fun μ ↦ μ * macroEdgeP1 Φ J 0 μ) volume (-1) 0 :=
    (continuousOn_id.mul hm_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  rw [discreteLeftBoundaryFactor_def, leftBoundaryFactor_def,
    show (fun μ ↦ μ * (macroEdgeP1 Φ J 0 μ + δψ 0 μ)) =
      fun μ ↦ μ * macroEdgeP1 Φ J 0 μ + μ * δψ 0 μ from by ext μ; ring,
    intervalIntegral.integral_add hμm h1,
    intervalIntegral.integral_add (hm_cont.intervalIntegrable (-1) 0) h0,
    integral_mul_neg_one_zero_macroEdgeP1, integral_neg_one_zero_macroEdgeP1]

/-- `discreteRightBoundaryFactor` equals `rightBoundaryFactor` of
$\Psi_I + \delta\psi(X, \cdot)$. -/
theorem discreteRightBoundaryFactor_eq_rightBoundaryFactor {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (X : ℝ) (δψ : ℝ → ℝ → ℝ) (h0 : IntervalIntegrable (δψ X) volume 0 1)
    (h1 : IntervalIntegrable (fun μ ↦ μ * δψ X μ) volume 0 1) :
    discreteRightBoundaryFactor (Φ (Fin.last I)) (J (Fin.last I))
        (∫ μ in (0 : ℝ)..1, δψ X μ) (∫ μ in (0 : ℝ)..1, μ * δψ X μ) =
      rightBoundaryFactor (fun _ μ ↦ macroEdgeP1 Φ J (Fin.last I) μ + δψ X μ) X := by
  have hm_cont := continuous_macroEdgeP1 Φ J (Fin.last I)
  have hμm : IntervalIntegrable (fun μ ↦ μ * macroEdgeP1 Φ J (Fin.last I) μ) volume 0 1 :=
    (continuousOn_id.mul hm_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  rw [discreteRightBoundaryFactor_def, rightBoundaryFactor_def,
    show (fun μ ↦ μ * (macroEdgeP1 Φ J (Fin.last I) μ + δψ X μ)) =
      fun μ ↦ μ * macroEdgeP1 Φ J (Fin.last I) μ + μ * δψ X μ from by ext μ; ring,
    intervalIntegral.integral_add hμm h1,
    intervalIntegral.integral_add (hm_cont.intervalIntegrable 0 1) h0,
    integral_mul_zero_one_macroEdgeP1, integral_zero_one_macroEdgeP1]

/-- Isotropic limit `-1 / 2` of `discreteLeftBoundaryFactor` when `Φ0 ≠ 0`. -/
theorem discreteLeftBoundaryFactor_isotropic {Φ0 : ℝ} (hΦ : Φ0 ≠ 0) :
    discreteLeftBoundaryFactor Φ0 0 0 0 = (-1 / 2 : ℝ) := by
  rw [discreteLeftBoundaryFactor_def]; field_simp [hΦ]; ring
/-- Isotropic limit `1 / 2` of `discreteRightBoundaryFactor` when `ΦI ≠ 0`. -/
theorem discreteRightBoundaryFactor_isotropic {ΦI : ℝ} (hΦ : ΦI ≠ 0) :
    discreteRightBoundaryFactor ΦI 0 0 0 = (1 / 2 : ℝ) := by
  rw [discreteRightBoundaryFactor_def]; field_simp [hΦ]; ring

/-- Reconstructed cell-average total scalar flux $\bar\varphi_i = \bar\Phi_i +
\delta\bar\varphi_{0,i}$. -/
@[expose] def totalCellScalarFlux {I : ℕ} (ΦBar δφ0Bar : Fin I → ℝ) (i : Fin I) : ℝ :=
  ΦBar i + δφ0Bar i
/-- Definitional unfolding of `totalCellScalarFlux`. -/
theorem totalCellScalarFlux_def {I : ℕ} (ΦBar δφ0Bar : Fin I → ℝ) (i : Fin I) :
    totalCellScalarFlux ΦBar δφ0Bar i = ΦBar i + δφ0Bar i := rfl
/-- Reconstructed cell-edge total scalar flux $\varphi_j = \Phi_j + \delta\varphi_{0,j}$. -/
@[expose] def totalEdgeScalarFlux {I : ℕ} (Φ δφ0 : Fin (I + 1) → ℝ) (j : Fin (I + 1)) : ℝ :=
  Φ j + δφ0 j
/-- Definitional unfolding of `totalEdgeScalarFlux`. -/
theorem totalEdgeScalarFlux_def {I : ℕ} (Φ δφ0 : Fin (I + 1) → ℝ) (j : Fin (I + 1)) :
    totalEdgeScalarFlux Φ δφ0 j = Φ j + δφ0 j := rfl

/-- `totalEdgeScalarFlux` agrees with `scalarFlux` of $\Psi_j + \delta\psi(x_j, \cdot)$. -/
theorem totalEdgeScalarFlux_eq_scalarFlux {I : ℕ} (x : Fin (I + 1) → ℝ) (Φ J : Fin (I + 1) → ℝ)
    (δψ : ℝ → ℝ → ℝ) (j : Fin (I + 1)) (h0 : IntervalIntegrable (δψ (x j)) volume (-1) 1) :
    totalEdgeScalarFlux Φ (fun k ↦ microEdgeMoment x δψ 0 k) j =
      scalarFlux (fun t μ ↦ macroEdgeP1 Φ J j μ + δψ t μ) (x j) := by
  rw [totalEdgeScalarFlux_def, microEdgeMoment_zero]
  conv_rhs =>
    rw [scalarFlux_def,
      intervalIntegral.integral_add ((continuous_macroEdgeP1 Φ J j).intervalIntegrable (-1) 1) h0,
      integral_macroEdgeP1, ← scalarFlux_def]

/-- `totalCellScalarFlux` agrees with `cellAverage` of `scalarFlux` of
$\bar\Psi_i + \delta\psi(t, \cdot)$. -/
theorem totalCellScalarFlux_eq_cellAverage_scalarFlux {I : ℕ} (x : Fin (I + 1) → ℝ)
    (ΦBar : Fin I → ℝ) (J : Fin (I + 1) → ℝ) (δψ : ℝ → ℝ → ℝ) (i : Fin I)
    (hdx : cellWidth x i ≠ 0) (hle : x i.castSucc ≤ x i.succ)
    (h0 : IntervalIntegrable (fun t ↦ ∫ μ in (-1 : ℝ)..1, δψ t μ) volume
      (x i.castSucc) (x i.succ))
    (hpt0 : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), IntervalIntegrable (δψ t) volume (-1) 1) :
    totalCellScalarFlux ΦBar (fun k ↦ microCellMoment x δψ 0 k) i =
      cellAverage (scalarFlux (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ)) x i := by
  have hm_cont : Continuous (macroCellAvgP1 ΦBar J i) := by
    rw [show macroCellAvgP1 ΦBar J i =
        fun μ ↦ (1 / 2 : ℝ) * (ΦBar i + (3 / 2 : ℝ) * μ * (J i.succ + J i.castSucc)) from by
      ext μ; rw [macroCellAvgP1_def]]; fun_prop
  have hcongr : (∫ t in x i.castSucc..x i.succ,
        scalarFlux (fun t μ ↦ macroCellAvgP1 ΦBar J i μ + δψ t μ) t) =
      ∫ t in x i.castSucc..x i.succ, (ΦBar i + scalarFlux δψ t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hle] at ht
      rw [scalarFlux_def,
        intervalIntegral.integral_add (hm_cont.intervalIntegrable (-1) 1) (hpt0 t ht),
        integral_macroCellAvgP1, scalarFlux_def]
  have hsf : IntervalIntegrable (scalarFlux δψ) volume (x i.castSucc) (x i.succ) := by
    rw [show scalarFlux δψ = fun t ↦ ∫ μ in (-1 : ℝ)..1, δψ t μ from
      funext fun t ↦ scalarFlux_def δψ t]; exact h0
  rw [totalCellScalarFlux_def, microCellMoment_zero]
  conv_rhs =>
    rw [cellAverage_def, hcongr,
      intervalIntegral.integral_add (μ := volume) intervalIntegrable_const hsf,
      mul_add, ← cellAverage_def, cellAverage_const (ΦBar i) hdx, ← cellAverage_def]

end DiscreteClosuresAndReconstruction

/-! ### 3. HMMT Fixed-Point Iteration and Consistency -/

section HMMTAlgorithm

/-- Initial isotropic Eddington factor $E^{(0)} = 1/3$ for HMMT iteration. -/
@[expose] noncomputable def initEddington : ℝ := (1 / 3 : ℝ)
/-- Definitional unfolding of `initEddington`. -/
theorem initEddington_def : initEddington = (1 / 3 : ℝ) := rfl
/-- Initial isotropic left half-range boundary closure factor $C_L^{(0)} = -1/2$. -/
@[expose] noncomputable def initCL : ℝ := (-1 / 2 : ℝ)
/-- Definitional unfolding of `initCL`. -/
theorem initCL_def : initCL = (-1 / 2 : ℝ) := rfl
/-- Initial isotropic right half-range boundary closure factor $C_R^{(0)} = 1/2$. -/
@[expose] noncomputable def initCR : ℝ := (1 / 2 : ℝ)
/-- Definitional unfolding of `initCR`. -/
theorem initCR_def : initCR = (1 / 2 : ℝ) := rfl
/-- Strict positivity `0 < initEddington`. -/
theorem initEddington_pos : 0 < initEddington := by rw [initEddington_def]; norm_num
/-- Strict negativity `initCL < 0`. -/
theorem initCL_neg : initCL < 0 := by rw [initCL_def]; norm_num
/-- Strict positivity `0 < initCR`. -/
theorem initCR_pos : 0 < initCR := by rw [initCR_def]; norm_num

/-- Discrete Euclidean 2-norm $\|v\|_2 = \sqrt{\sum_{j=0}^{n-1} v_j^2}$ on `Fin n → ℝ`. -/
@[expose] noncomputable def discreteL2Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin n, (v j) ^ 2)
/-- Definitional unfolding of `discreteL2Norm`. -/
theorem discreteL2Norm_def {n : ℕ} (v : Fin n → ℝ) :
    discreteL2Norm v = Real.sqrt (∑ j : Fin n, (v j) ^ 2) := rfl
/-- Nonnegativity of `discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ discreteL2Norm v := Real.sqrt_nonneg _

/-- Squared $L_2$ stopping criterion $\|\Phi_{\mathrm{curr}} - \Phi_{\mathrm{prev}}\|_2^2 \le
\varepsilon^2 \|\Phi_{\mathrm{prev}}\|_2^2$. -/
@[expose] def hmmtConverged {I : ℕ} (ε : ℝ) (ΦPrev ΦCurr : Fin (I + 1) → ℝ) : Prop :=
  (∑ j : Fin (I + 1), (ΦCurr j - ΦPrev j) ^ 2) ≤ ε ^ 2 * ∑ j : Fin (I + 1), (ΦPrev j) ^ 2
/-- Definitional unfolding of `hmmtConverged`. -/
theorem hmmtConverged_def {I : ℕ} (ε : ℝ) (ΦPrev ΦCurr : Fin (I + 1) → ℝ) :
    hmmtConverged ε ΦPrev ΦCurr = ((∑ j : Fin (I + 1), (ΦCurr j - ΦPrev j) ^ 2) ≤
      ε ^ 2 * ∑ j : Fin (I + 1), (ΦPrev j) ^ 2) := rfl
@[simp, grind =] theorem hmmtConverged_iff {I : ℕ} (ε : ℝ) (ΦPrev ΦCurr : Fin (I + 1) → ℝ) :
    hmmtConverged ε ΦPrev ΦCurr ↔ (∑ j : Fin (I + 1), (ΦCurr j - ΦPrev j) ^ 2) ≤
      ε ^ 2 * ∑ j : Fin (I + 1), (ΦPrev j) ^ 2 := Iff.rfl

/-- Equivalence between `hmmtConverged` and the Euclidean norm bound
`discreteL2Norm (ΦCurr - ΦPrev) ≤ ε * discreteL2Norm ΦPrev` for `0 ≤ ε`. -/
theorem hmmtConverged_iff_l2Norm {I : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (ΦPrev ΦCurr : Fin (I + 1) → ℝ) : hmmtConverged ε ΦPrev ΦCurr ↔
      discreteL2Norm (fun j ↦ ΦCurr j - ΦPrev j) ≤ ε * discreteL2Norm ΦPrev := by
  have hS2 : 0 ≤ ∑ j : Fin (I + 1), (ΦPrev j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hmmtConverged_iff, discreteL2Norm_def, discreteL2Norm_def, ← Real.sqrt_sq hε,
    ← Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε,
    Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg ε) hS2)]

/-- Reflexivity of `hmmtConverged` at identical flux iterates. -/
theorem hmmtConverged_refl {I : ℕ} (ε : ℝ) (Φ : Fin (I + 1) → ℝ) : hmmtConverged ε Φ Φ := by
  rw [hmmtConverged_iff]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero]
  exact mul_nonneg (sq_nonneg ε) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unique deterministic solver for the finite-volume discrete LOQD system, returning
`(Φ, ΦBar, J)`. -/
@[expose] noncomputable def solveDiscreteLOQD {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q EBar : Fin I → ℝ)
    (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R) :
    (Fin (I + 1) → ℝ) × (Fin I → ℝ) × (Fin (I + 1) → ℝ) :=
  Classical.choose (existsUnique_discreteLOQD x σt σs q EBar E C_L C_R
    φInPos jInPos φInNeg jInNeg hdx hσt hσs hE hEBar hCL hCR).exists

/-- Specification lemma: `solveDiscreteLOQD` satisfies `IsDiscreteLOQDSolution`. -/
theorem solveDiscreteLOQD_spec {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q EBar : Fin I → ℝ)
    (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R) :
    let sol := solveDiscreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
      hdx hσt hσs hE hEBar hCL hCR
    IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
      sol.1 sol.2.2 sol.2.1 :=
  Classical.choose_spec (existsUnique_discreteLOQD x σt σs q EBar E C_L C_R
    φInPos jInPos φInNeg jInNeg hdx hσt hσs hE hEBar hCL hCR).exists

/-- Uniqueness evaluation: `solveDiscreteLOQD` equals any known `IsDiscreteLOQDSolution`. -/
theorem solveDiscreteLOQD_eq_of_isDiscreteLOQDSolution {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q EBar : Fin I → ℝ) (E : Fin (I + 1) → ℝ) (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (hsol : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
      Φ J ΦBar) :
    solveDiscreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
        hdx hσt hσs hE hEBar hCL hCR = (Φ, ΦBar, J) :=
  (existsUnique_discreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
    hdx hσt hσs hE hEBar hCL hCR).unique (solveDiscreteLOQD_spec x σt σs q EBar E C_L C_R
      φInPos jInPos φInNeg jInNeg hdx hσt hσs hE hEBar hCL hCR) hsol

/-- Pure output data record for a single deterministic HMMT iteration step. -/
@[ext] structure HMMTStepResult (I : ℕ) where
  /-- Cell-edge macro scalar fluxes $\Phi_j$ from the LOQD step. -/
  edgeFluxMacro : Fin (I + 1) → ℝ
  /-- Cell-average macro scalar fluxes $\bar\Phi_i$ from the LOQD step. -/
  cellFluxMacro : Fin I → ℝ
  /-- Cell-edge particle currents $J_j$ from the LOQD step. -/
  edgeCurrent : Fin (I + 1) → ℝ
  /-- Updated cell-edge Eddington factors $E_j$. -/
  edgeEddington : Fin (I + 1) → ℝ
  /-- Updated cell-average Eddington factors $\bar E_i$. -/
  cellEddington : Fin I → ℝ
  /-- Updated left half-range boundary closure factor $C_L$. -/
  leftBC : ℝ
  /-- Updated right half-range boundary closure factor $C_R$. -/
  rightBC : ℝ
  /-- Reconstructed cell-edge total scalar fluxes $\varphi_j = \Phi_j + \delta\varphi_{0,j}$. -/
  edgeFluxTotal : Fin (I + 1) → ℝ
  /-- Reconstructed cell-average total scalar fluxes
  $\bar\varphi_i = \bar\Phi_i + \delta\bar\varphi_{0,i}$. -/
  cellFluxTotal : Fin I → ℝ

/-- One deterministic step of the HMMT fixed-point iteration. -/
@[expose] noncomputable def hmmtStep {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ) (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    HMMTStepResult I :=
  let sol := solveDiscreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
    hdx hσt hσs hE hEBar hCL hCR
  let δψ := microSolve sol.2.1 sol.1 sol.2.2
  { edgeFluxMacro := sol.1, cellFluxMacro := sol.2.1, edgeCurrent := sol.2.2
    edgeEddington := exactDiscreteEdgeEddington sol.1
      (fun j ↦ microEdgeMoment x δψ 0 j) (fun j ↦ microEdgeMoment x δψ 2 j)
    cellEddington := exactDiscreteCellEddington sol.2.1
      (fun i ↦ microCellMoment x δψ 0 i) (fun i ↦ microCellMoment x δψ 2 i)
    leftBC := discreteLeftBoundaryFactor (sol.1 0) (sol.2.2 0)
      (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) (∫ μ in (-1 : ℝ)..0, μ * δψ (x 0) μ)
    rightBC := discreteRightBoundaryFactor (sol.1 (Fin.last I)) (sol.2.2 (Fin.last I))
      (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ) (∫ μ in (0 : ℝ)..1, μ * δψ (x (Fin.last I)) μ)
    edgeFluxTotal := totalEdgeScalarFlux sol.1 (fun j ↦ microEdgeMoment x δψ 0 j)
    cellFluxTotal := totalCellScalarFlux sol.2.1 (fun i ↦ microCellMoment x δψ 0 i) }

/-- Definitional unfolding of `hmmtStep`. -/
theorem hmmtStep_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ) (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve =
      let sol := solveDiscreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
        hdx hσt hσs hE hEBar hCL hCR
      let δψ := microSolve sol.2.1 sol.1 sol.2.2
      { edgeFluxMacro := sol.1, cellFluxMacro := sol.2.1, edgeCurrent := sol.2.2
        edgeEddington := exactDiscreteEdgeEddington sol.1
          (fun j ↦ microEdgeMoment x δψ 0 j) (fun j ↦ microEdgeMoment x δψ 2 j)
        cellEddington := exactDiscreteCellEddington sol.2.1
          (fun i ↦ microCellMoment x δψ 0 i) (fun i ↦ microCellMoment x δψ 2 i)
        leftBC := discreteLeftBoundaryFactor (sol.1 0) (sol.2.2 0)
          (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) (∫ μ in (-1 : ℝ)..0, μ * δψ (x 0) μ)
        rightBC := discreteRightBoundaryFactor (sol.1 (Fin.last I)) (sol.2.2 (Fin.last I))
          (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ) (∫ μ in (0 : ℝ)..1, μ * δψ (x (Fin.last I)) μ)
        edgeFluxTotal := totalEdgeScalarFlux sol.1 (fun j ↦ microEdgeMoment x δψ 0 j)
        cellFluxTotal := totalCellScalarFlux sol.2.1 (fun i ↦ microCellMoment x δψ 0 i) } :=
  rfl

/-- Explicit evaluation of `hmmtStep` when the discrete LOQD solution `(Φ, ΦBar, J)` is known. -/
theorem hmmtStep_eq_of_isDiscreteLOQDSolution {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    {Φ J : Fin (I + 1) → ℝ} {ΦBar : Fin I → ℝ}
    (hsol : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
      Φ J ΦBar) :
    hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve =
      let δψ := microSolve ΦBar Φ J
      { edgeFluxMacro := Φ, cellFluxMacro := ΦBar, edgeCurrent := J
        edgeEddington := exactDiscreteEdgeEddington Φ
          (fun j ↦ microEdgeMoment x δψ 0 j) (fun j ↦ microEdgeMoment x δψ 2 j)
        cellEddington := exactDiscreteCellEddington ΦBar
          (fun i ↦ microCellMoment x δψ 0 i) (fun i ↦ microCellMoment x δψ 2 i)
        leftBC := discreteLeftBoundaryFactor (Φ 0) (J 0)
          (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) (∫ μ in (-1 : ℝ)..0, μ * δψ (x 0) μ)
        rightBC := discreteRightBoundaryFactor (Φ (Fin.last I)) (J (Fin.last I))
          (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ) (∫ μ in (0 : ℝ)..1, μ * δψ (x (Fin.last I)) μ)
        edgeFluxTotal := totalEdgeScalarFlux Φ (fun j ↦ microEdgeMoment x δψ 0 j)
        cellFluxTotal := totalCellScalarFlux ΦBar (fun i ↦ microCellMoment x δψ 0 i) } := by
  have hloqd := solveDiscreteLOQD_eq_of_isDiscreteLOQDSolution x σt σs q EBar E C_L C_R
    φInPos jInPos φInNeg jInNeg hdx hσt hσs hE hEBar hCL hCR hsol
  simp [hmmtStep, hloqd]

/-- The macro fields produced by `hmmtStep` solve the discrete LOQD equations. -/
theorem hmmtStep_isDiscreteLOQDSolution {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ) (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    let res := hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve
    IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
      res.edgeFluxMacro res.edgeCurrent res.cellFluxMacro := by
  simpa [hmmtStep] using solveDiscreteLOQD_spec x σt σs q EBar E C_L C_R
    φInPos jInPos φInNeg jInNeg hdx hσt hσs hE hEBar hCL hCR

/-- Fixed-point predicate for the deterministic HMMT map and its characterization. -/
@[expose] def IsHMMTFixedPoint {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ) (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    Prop :=
  let res := hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
    hdx hσt hσs hE hEBar hCL hCR microSolve
  res.edgeEddington = E ∧ res.cellEddington = EBar ∧ res.leftBC = C_L ∧ res.rightBC = C_R
@[simp, grind =] theorem isHMMTFixedPoint_iff {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ) (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    IsHMMTFixedPoint x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve ↔
      (let res := hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      res.edgeEddington = E ∧ res.cellEddington = EBar ∧ res.leftBC = C_L ∧ res.rightBC = C_R) :=
  Iff.rfl

/-- Classical cellwise solution predicate for the micro transport problem driven by
`discreteMicroSource` and incoming boundary micro sources. -/
@[expose] def IsDiscreteMicroSolution {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q ΦBar : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (ψInPos ψInNeg : ℝ → ℝ) (δψ : ℝ → ℝ → ℝ)
    (δψx : Fin I → ℝ → ℝ → ℝ) : Prop :=
  (∀ i : Fin I, ContinuousOn (Function.uncurry δψ)
    (Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (-1) 1)) ∧
  (∀ i : Fin I, ContinuousOn (Function.uncurry (δψx i))
    (Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (-1) 1)) ∧
  (∀ i : Fin I, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    HasDerivWithinAt (fun s ↦ δψ s μ) (δψx i t μ) (Set.Icc (x i.castSucc) (x i.succ)) t) ∧
  (∀ i : Fin I, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * δψx i t μ + σt i * δψ t μ = discreteMicroSource x σt σs q ΦBar Φ J i μ) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, δψ (x 0) μ = microBoundarySourcePos ψInPos Φ J μ) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, δψ (x (Fin.last I)) μ = microBoundarySourceNeg ψInNeg Φ J μ)
@[simp, grind =] theorem isDiscreteMicroSolution_iff {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q ΦBar : Fin I → ℝ) (Φ J : Fin (I + 1) → ℝ) (ψInPos ψInNeg : ℝ → ℝ)
    (δψ : ℝ → ℝ → ℝ) (δψx : Fin I → ℝ → ℝ → ℝ) :
    IsDiscreteMicroSolution x σt σs q ΦBar Φ J ψInPos ψInNeg δψ δψx ↔
      (∀ i : Fin I, ContinuousOn (Function.uncurry δψ)
        (Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (-1) 1)) ∧
      (∀ i : Fin I, ContinuousOn (Function.uncurry (δψx i))
        (Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (-1) 1)) ∧
      (∀ i : Fin I, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ δψ s μ) (δψx i t μ) (Set.Icc (x i.castSucc) (x i.succ)) t) ∧
      (∀ i : Fin I, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        μ * δψx i t μ + σt i * δψ t μ = discreteMicroSource x σt σs q ΦBar Φ J i μ) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, δψ (x 0) μ = microBoundarySourcePos ψInPos Φ J μ) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, δψ (x (Fin.last I)) μ = microBoundarySourceNeg ψInNeg Φ J μ) :=
  Iff.rfl

/-- Tally-level micro balance and incoming half-range boundary moment predicate (applicable to
discontinuous particle-history Monte Carlo tallies as well as classical $C^1$ PDE solutions). -/
@[expose] def IsDiscreteMicroBalance {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (ψInPos ψInNeg : ℝ → ℝ) (δψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ i : Fin I, particleCurrent δψ (x i.succ) - particleCurrent δψ (x i.castSucc) +
    σt i * cellWidth x i * microCellMoment x δψ 0 i = 0) ∧
  IntervalIntegrable (δψ (x 0)) volume (-1) 0 ∧
  IntervalIntegrable (fun μ ↦ μ * δψ (x 0) μ) volume (-1) 0 ∧
  IntervalIntegrable (δψ (x 0)) volume 0 1 ∧
  IntervalIntegrable (fun μ ↦ μ * δψ (x 0) μ) volume 0 1 ∧
  IntervalIntegrable (δψ (x (Fin.last I))) volume (-1) 0 ∧
  IntervalIntegrable (fun μ ↦ μ * δψ (x (Fin.last I)) μ) volume (-1) 0 ∧
  IntervalIntegrable (δψ (x (Fin.last I))) volume 0 1 ∧
  IntervalIntegrable (fun μ ↦ μ * δψ (x (Fin.last I)) μ) volume 0 1 ∧
  (∫ μ in (0 : ℝ)..1, δψ (x 0) μ =
    inflowFluxPos ψInPos - ((1 / 2 : ℝ) * Φ 0 + (3 / 4 : ℝ) * J 0)) ∧
  (∫ μ in (0 : ℝ)..1, μ * δψ (x 0) μ =
    inflowCurrentPos ψInPos - ((1 / 4 : ℝ) * Φ 0 + (1 / 2 : ℝ) * J 0)) ∧
  (∫ μ in (-1 : ℝ)..0, δψ (x (Fin.last I)) μ =
    inflowFluxNeg ψInNeg - ((1 / 2 : ℝ) * Φ (Fin.last I) - (3 / 4 : ℝ) * J (Fin.last I))) ∧
  (∫ μ in (-1 : ℝ)..0, μ * δψ (x (Fin.last I)) μ =
    inflowCurrentNeg ψInNeg - (-(1 / 4 : ℝ) * Φ (Fin.last I) + (1 / 2 : ℝ) * J (Fin.last I)))
@[simp, grind =] theorem isDiscreteMicroBalance_iff {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (ψInPos ψInNeg : ℝ → ℝ) (δψ : ℝ → ℝ → ℝ) :
    IsDiscreteMicroBalance x σt Φ J ψInPos ψInNeg δψ ↔
      (∀ i : Fin I, particleCurrent δψ (x i.succ) - particleCurrent δψ (x i.castSucc) +
        σt i * cellWidth x i * microCellMoment x δψ 0 i = 0) ∧
      IntervalIntegrable (δψ (x 0)) volume (-1) 0 ∧
      IntervalIntegrable (fun μ ↦ μ * δψ (x 0) μ) volume (-1) 0 ∧
      IntervalIntegrable (δψ (x 0)) volume 0 1 ∧
      IntervalIntegrable (fun μ ↦ μ * δψ (x 0) μ) volume 0 1 ∧
      IntervalIntegrable (δψ (x (Fin.last I))) volume (-1) 0 ∧
      IntervalIntegrable (fun μ ↦ μ * δψ (x (Fin.last I)) μ) volume (-1) 0 ∧
      IntervalIntegrable (δψ (x (Fin.last I))) volume 0 1 ∧
      IntervalIntegrable (fun μ ↦ μ * δψ (x (Fin.last I)) μ) volume 0 1 ∧
      (∫ μ in (0 : ℝ)..1, δψ (x 0) μ =
        inflowFluxPos ψInPos - ((1 / 2 : ℝ) * Φ 0 + (3 / 4 : ℝ) * J 0)) ∧
      (∫ μ in (0 : ℝ)..1, μ * δψ (x 0) μ =
        inflowCurrentPos ψInPos - ((1 / 4 : ℝ) * Φ 0 + (1 / 2 : ℝ) * J 0)) ∧
      (∫ μ in (-1 : ℝ)..0, δψ (x (Fin.last I)) μ =
        inflowFluxNeg ψInNeg - ((1 / 2 : ℝ) * Φ (Fin.last I) - (3 / 4 : ℝ) * J (Fin.last I))) ∧
      (∫ μ in (-1 : ℝ)..0, μ * δψ (x (Fin.last I)) μ =
        inflowCurrentNeg ψInNeg - (-(1 / 4 : ℝ) * Φ (Fin.last I) + (1 / 2 : ℝ) * J (Fin.last I))) :=
  Iff.rfl

private lemma hasDerivWithinAt_angularMoment_Icc {w wx : ℝ → ℝ → ℝ} {a b : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Set.Icc a b ×ˢ Set.Icc (-1) 1))
    (hwx : ContinuousOn (Function.uncurry wx) (Set.Icc a b ×ˢ Set.Icc (-1) 1))
    (hderiv : ∀ t ∈ Set.Icc a b, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ w s μ) (wx t μ) (Set.Icc a b) t) (k : ℕ) :
    ContinuousOn (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * w t μ) (Set.Icc a b) ∧
      ContinuousOn (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * wx t μ) (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s ↦ ∫ μ in (-1 : ℝ)..1, μ ^ k * w s μ)
        (∫ μ in (-1 : ℝ)..1, μ ^ k * wx t μ) (Set.Icc a b) t := by
  have hswap : ∀ f : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc (-1) 1) →
      ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ k * f p.2 p.1) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) :=
    fun f hf ↦ ((continuous_pow k).comp continuous_fst |>.continuousOn).mul
      (hf.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hsw := hswap w hw; have hswx := hswap wx hwx
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  refine ⟨intervalIntegral.continuousOn_integral_of_continuousOn hsw continuousOn_const
      continuousOn_const (fun _ _ ↦ hm1) (fun _ _ ↦ h1),
    intervalIntegral.continuousOn_integral_of_continuousOn hswx continuousOn_const
      continuousOn_const (fun _ _ ↦ hm1) (fun _ _ ↦ h1), fun t ht ↦ ?_⟩
  simpa using intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun μ s ↦ μ ^ k * w s μ) (Ft := fun μ s ↦ μ ^ k * wx s μ) (s := fun _ ↦ (1 : ℝ))
    (A := -1) (B := 1) (t₁ := a) (t₂ := b) (a := -1) (t₀ := t) (s' := 0) hsw hswx
    (fun μ hμ s hs ↦ (hderiv s hs μ hμ).const_mul (μ ^ k))
    hm1 ht (Filter.Eventually.of_forall fun _ ↦ h1) (hasDerivWithinAt_const t (Set.Icc a b) 1)

private lemma sum_fin_succ_sub_castSucc_alg {N : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin (N + 1) → M) : (∑ α : Fin N, (f α.succ - f α.castSucc)) = f (Fin.last N) - f 0 := by
  have hind : ∀ k : Fin (N + 1),
      (∑ α : Fin N with α.val < k.val, (f α.succ - f α.castSucc)) = f k - f 0 := fun k ↦ by
    induction k using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hfilt : Finset.univ.filter (fun α : Fin N ↦ α.val < j.succ.val) =
          insert j (Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val)) := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), ih]; abel
  have h := hind (Fin.last N)
  rwa [show Finset.univ.filter (fun α : Fin N ↦ α.val < (Fin.last N).val) = Finset.univ by
    ext α; simp] at h

/-- Integrating the cellwise micro transport PDE driven by `discreteMicroSource` over $[-1, 1]$
and $[x_i, x_{i+1}]$ yields the exact micro cell particle-balance identity. -/
theorem micro_cell_balance_of_pde {I : ℕ} {x : Fin (I + 1) → ℝ} {σt σs q ΦBar : Fin I → ℝ}
    {Φ J : Fin (I + 1) → ℝ} {δψ δψx : ℝ → ℝ → ℝ} (i : Fin I) (hlt : x i.castSucc < x i.succ)
    (hbal : J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = q i * cellWidth x i)
    (hδψ_cont : ContinuousOn (Function.uncurry δψ)
      (Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (-1) 1))
    (hδψx_cont : ContinuousOn (Function.uncurry δψx)
      (Set.Icc (x i.castSucc) (x i.succ) ×ˢ Set.Icc (-1) 1))
    (hderiv : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ δψ s μ) (δψx t μ) (Set.Icc (x i.castSucc) (x i.succ)) t)
    (hpde : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * δψx t μ + σt i * δψ t μ = discreteMicroSource x σt σs q ΦBar Φ J i μ) :
    particleCurrent δψ (x i.succ) - particleCurrent δψ (x i.castSucc) +
      σt i * cellWidth x i * microCellMoment x δψ 0 i = 0 := by
  have hm0 := hasDerivWithinAt_angularMoment_Icc hδψ_cont hδψx_cont hderiv 0
  have hm1 := hasDerivWithinAt_angularMoment_Icc hδψ_cont hδψx_cont hderiv 1
  have hφ_cont : ContinuousOn (scalarFlux δψ) (Set.Icc (x i.castSucc) (x i.succ)) := by
    rw [show scalarFlux δψ = fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * δψ t μ from by
      ext t; simp [scalarFlux_def]]; exact hm0.1
  have hJ'_cont : ContinuousOn (particleCurrent δψx) (Set.Icc (x i.castSucc) (x i.succ)) := by
    rw [show particleCurrent δψx = fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * δψx t μ from by
      ext t; simp [particleCurrent_def]]; exact hm1.2.1
  have hJ_deriv : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), HasDerivWithinAt (particleCurrent δψ)
      (particleCurrent δψx t) (Set.Icc (x i.castSucc) (x i.succ)) t := fun t ht ↦ by
    rw [show particleCurrent δψ = fun s ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 1 * δψ s μ from by
      ext s; simp [particleCurrent_def],
      show particleCurrent δψx t = ∫ μ in (-1 : ℝ)..1, μ ^ 1 * δψx t μ by
      simp [particleCurrent_def]]; exact hm1.2.2 t ht
  have hint_src := integral_discreteMicroSource_eq_zero_of_balance (Φ := Φ)
    (sub_pos.mpr hlt).ne' hbal
  have hcell_bal : ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
      particleCurrent δψx t + (σt i - 0) * scalarFlux δψ t = 0 := fun t ht ↦ by
    have hw := hδψ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hμ ↦ ⟨ht, hμ⟩
    have hwx := hδψx_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hμ ↦ ⟨ht, hμ⟩
    have hi1 : IntervalIntegrable (fun μ ↦ μ * δψx t μ) volume (-1) 1 :=
      (continuousOn_id.mul hwx).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun μ ↦ σt i * δψ t μ) volume (-1) 1 :=
      (continuousOn_const.mul hw).intervalIntegrable_of_Icc (by norm_num)
    have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := -1) (b := 1) fun μ hμ ↦
      hpde t ht μ (by rwa [uIcc_of_le (by norm_num)] at hμ)
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hint_src,
      ← particleCurrent_def, ← scalarFlux_def] at hint_eq; linarith
  have hdb := discrete_balance_of_continuous (x := x) (σt := σt) (σs := 0) (q := 0) i hlt.le
    hJ_deriv hJ'_cont hφ_cont hcell_bal
  rw [Pi.zero_apply, sub_zero, zero_mul, ← microCellMoment_zero] at hdb; exact hdb

private lemma intervalIntegrable_of_eqOn_Ioc {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (heq : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, f μ = g μ) :
    IntervalIntegrable g volume 0 1 := by
  refine hf.congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_uIoc,
    show {μ : ℝ | ¬f μ = g μ} ∩ uIoc (0 : ℝ) 1 = ∅ by
      ext μ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hne hμ; rw [Set.uIoc_of_le (by norm_num)] at hμ; exact absurd (heq μ hμ) hne,
    measure_empty]

private lemma intervalIntegrable_of_eqOn_Ico {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 0) (heq : ∀ μ ∈ Set.Ico (-1 : ℝ) 0, f μ = g μ) :
    IntervalIntegrable g volume (-1) 0 := by
  refine hf.congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_uIoc]
  exact measure_mono_null (fun μ hμ ↦ by
    rw [Set.uIoc_of_le (by norm_num)] at hμ
    by_contra hne; exact hμ.1 (heq μ ⟨hμ.2.1.le, lt_of_le_of_ne hμ.2.2 hne⟩)) (measure_singleton 0)

private lemma interval_split_moments {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc (-1) 1)) :
    (∫ μ in (-1 : ℝ)..1, w μ) = (∫ μ in (-1 : ℝ)..0, w μ) + (∫ μ in (0 : ℝ)..1, w μ) ∧
    (∫ μ in (-1 : ℝ)..1, μ * w μ) =
      (∫ μ in (-1 : ℝ)..0, μ * w μ) + (∫ μ in (0 : ℝ)..1, μ * w μ) := by
  have hm10 : Set.Icc (-1 : ℝ) 0 ⊆ Set.Icc (-1 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
  have h01 : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
  exact ⟨(intervalIntegral.integral_add_adjacent_intervals
      ((hw.mono hm10).intervalIntegrable_of_Icc (by norm_num))
      ((hw.mono h01).intervalIntegrable_of_Icc (by norm_num))).symm,
    (intervalIntegral.integral_add_adjacent_intervals
      (((continuousOn_id.mul hw).mono hm10).intervalIntegrable_of_Icc (by norm_num))
      (((continuousOn_id.mul hw).mono h01).intervalIntegrable_of_Icc (by norm_num))).symm⟩

private lemma micro_left_boundary_current_of_balance {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (ψInPos : ℝ → ℝ) (C_L : ℝ) (w : ℝ → ℝ)
    (hwm10 : IntervalIntegrable w volume (-1) 0)
    (hwm10' : IntervalIntegrable (fun μ ↦ μ * w μ) volume (-1) 0)
    (hw01 : IntervalIntegrable w volume 0 1)
    (hw01' : IntervalIntegrable (fun μ ↦ μ * w μ) volume 0 1)
    (hpos0 : ∫ μ in (0 : ℝ)..1, w μ =
      inflowFluxPos ψInPos - ((1 / 2 : ℝ) * Φ 0 + (3 / 4 : ℝ) * J 0))
    (hpos1 : ∫ μ in (0 : ℝ)..1, μ * w μ =
      inflowCurrentPos ψInPos - ((1 / 4 : ℝ) * Φ 0 + (1 / 2 : ℝ) * J 0))
    (hloqd_bc : J 0 = C_L * (Φ 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos)
    (hfpCL : discreteLeftBoundaryFactor (Φ 0) (J 0)
      (∫ μ in (-1 : ℝ)..0, w μ) (∫ μ in (-1 : ℝ)..0, μ * w μ) = C_L)
    (hL_ne : (1 / 2 : ℝ) * Φ 0 - (3 / 4 : ℝ) * J 0 + (∫ μ in (-1 : ℝ)..0, w μ) ≠ 0) :
    (∫ μ in (-1 : ℝ)..1, μ * w μ) = C_L * (∫ μ in (-1 : ℝ)..1, w μ) := by
  have hsplit0 := (intervalIntegral.integral_add_adjacent_intervals hwm10 hw01).symm
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hwm10' hw01').symm
  rw [discreteLeftBoundaryFactor_def, div_eq_iff hL_ne] at hfpCL
  rw [hsplit0, hsplit1, hpos0, hpos1]; linarith

private lemma micro_right_boundary_current_of_balance {I : ℕ} (Φ J : Fin (I + 1) → ℝ)
    (ψInNeg : ℝ → ℝ) (C_R : ℝ) (w : ℝ → ℝ)
    (hwm10 : IntervalIntegrable w volume (-1) 0)
    (hwm10' : IntervalIntegrable (fun μ ↦ μ * w μ) volume (-1) 0)
    (hw01 : IntervalIntegrable w volume 0 1)
    (hw01' : IntervalIntegrable (fun μ ↦ μ * w μ) volume 0 1)
    (hneg0 : ∫ μ in (-1 : ℝ)..0, w μ =
      inflowFluxNeg ψInNeg - ((1 / 2 : ℝ) * Φ (Fin.last I) - (3 / 4 : ℝ) * J (Fin.last I)))
    (hneg1 : ∫ μ in (-1 : ℝ)..0, μ * w μ =
      inflowCurrentNeg ψInNeg - (-(1 / 4 : ℝ) * Φ (Fin.last I) + (1 / 2 : ℝ) * J (Fin.last I)))
    (hloqd_bc : J (Fin.last I) =
      C_R * (Φ (Fin.last I) - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg)
    (hfpCR : discreteRightBoundaryFactor (Φ (Fin.last I)) (J (Fin.last I))
      (∫ μ in (0 : ℝ)..1, w μ) (∫ μ in (0 : ℝ)..1, μ * w μ) = C_R)
    (hR_ne : (1 / 2 : ℝ) * Φ (Fin.last I) + (3 / 4 : ℝ) * J (Fin.last I) +
      (∫ μ in (0 : ℝ)..1, w μ) ≠ 0) :
    (∫ μ in (-1 : ℝ)..1, μ * w μ) = C_R * (∫ μ in (-1 : ℝ)..1, w μ) := by
  have hsplit0 := (intervalIntegral.integral_add_adjacent_intervals hwm10 hw01).symm
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hwm10' hw01').symm
  rw [discreteRightBoundaryFactor_def, div_eq_iff hR_ne] at hfpCR
  rw [hsplit0, hsplit1, hneg0, hneg1]; linarith

/-- Every classical cellwise micro PDE solution (`IsDiscreteMicroSolution`) whose macro fields
satisfy the discrete cell-balance law induces a tally-level `IsDiscreteMicroBalance`. -/
theorem IsDiscreteMicroSolution.toIsDiscreteMicroBalance {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    {σt σs q ΦBar : Fin I → ℝ} {Φ J : Fin (I + 1) → ℝ} {ψInPos ψInNeg : ℝ → ℝ}
    {δψ : ℝ → ℝ → ℝ} {δψx : Fin I → ℝ → ℝ → ℝ} (hmesh : IsSlabMesh X x)
    (hbal : ∀ i : Fin I,
      J i.succ - J i.castSucc + (σt i - σs i) * cellWidth x i * ΦBar i = q i * cellWidth x i)
    (hmicro : IsDiscreteMicroSolution x σt σs q ΦBar Φ J ψInPos ψInNeg δψ δψx) :
    IsDiscreteMicroBalance x σt Φ J ψInPos ψInNeg δψ := by
  rcases hmicro with ⟨hδψ_cont, hδψx_cont, hderiv, hpde, hbcL, hbcR⟩
  let i0 : Fin I := ⟨0, hmesh.pos⟩
  let iLast : Fin I := ⟨I - 1, Nat.sub_lt hmesh.pos Nat.one_pos⟩
  have hiLast : iLast.succ = Fin.last I := by
    ext; simp only [iLast, Fin.val_succ, Fin.val_last]; have := hmesh.pos; omega
  have hδψ0 : ContinuousOn (δψ (x 0)) (Set.Icc (-1) 1) :=
    (hδψ_cont i0).comp (continuousOn_const.prodMk continuousOn_id) fun _ hμ ↦
      ⟨⟨le_rfl, (hmesh.strictMono (Fin.castSucc_lt_succ (i := i0))).le⟩, hμ⟩
  have hδψI : ContinuousOn (δψ (x (Fin.last I))) (Set.Icc (-1) 1) :=
    (hδψ_cont iLast).comp (continuousOn_const.prodMk continuousOn_id) fun _ hμ ↦
      ⟨by rw [hiLast]; exact ⟨(hmesh.strictMono (Fin.castSucc_lt_succ (i := iLast))).le.trans_eq
        (by rw [hiLast]), le_rfl⟩, hμ⟩
  have hmL := continuous_macroEdgeP1 Φ J 0
  have hw01_L := (hδψ0.mono (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))).add hmL.continuousOn
  have hψ0_L : IntervalIntegrable ψInPos volume 0 1 :=
    intervalIntegrable_of_eqOn_Ioc (hw01_L.intervalIntegrable_of_Icc (by norm_num)) fun μ hμ ↦ by
      dsimp only [Pi.add_apply]; rw [hbcL μ hμ, microBoundarySourcePos_def]; ring
  have hψ1_L : IntervalIntegrable (fun μ ↦ μ * ψInPos μ) volume 0 1 :=
    intervalIntegrable_of_eqOn_Ioc
      ((continuousOn_id.mul hw01_L).intervalIntegrable_of_Icc (by norm_num)) fun μ hμ ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, id_eq]
        rw [hbcL μ hμ, microBoundarySourcePos_def]; ring
  have hcongrPos : ∀ {f g : ℝ → ℝ}, (∀ μ ∈ Set.Ioc (0 : ℝ) 1, f μ = g μ) →
      ∫ μ in (0 : ℝ)..1, f μ = ∫ μ in (0 : ℝ)..1, g μ := fun h ↦
    intervalIntegral.integral_congr_ae (by rw [Set.uIoc_of_le (by norm_num)]; exact .of_forall h)
  have hmR := continuous_macroEdgeP1 Φ J (Fin.last I)
  have hwm10_R :=
    (hδψI.mono (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1))).add hmR.continuousOn
  have hψ0_R : IntervalIntegrable ψInNeg volume (-1) 0 :=
    intervalIntegrable_of_eqOn_Ico (hwm10_R.intervalIntegrable_of_Icc (by norm_num)) fun μ hμ ↦ by
      dsimp only [Pi.add_apply]; rw [hbcR μ hμ, microBoundarySourceNeg_def]; ring
  have hψ1_R : IntervalIntegrable (fun μ ↦ μ * ψInNeg μ) volume (-1) 0 :=
    intervalIntegrable_of_eqOn_Ico
      ((continuousOn_id.mul hwm10_R).intervalIntegrable_of_Icc (by norm_num)) fun μ hμ ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, id_eq]
        rw [hbcR μ hμ, microBoundarySourceNeg_def]; ring
  have hcongrNeg : ∀ {f g : ℝ → ℝ}, (∀ μ ∈ Set.Ico (-1 : ℝ) 0, f μ = g μ) →
      ∫ μ in (-1 : ℝ)..0, f μ = ∫ μ in (-1 : ℝ)..0, g μ := fun h ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    filter_upwards [show ∀ᵐ μ ∂volume, μ ≠ (0 : ℝ) by rw [ae_iff]; simp] with μ hne hμ
    exact h μ ⟨hμ.1.le, lt_of_le_of_ne hμ.2 hne⟩
  refine ⟨fun i ↦ micro_cell_balance_of_pde i (hmesh.strictMono (Fin.castSucc_lt_succ (i := i)))
      (hbal i) (hδψ_cont i) (hδψx_cont i) (hderiv i) (hpde i),
    (hδψ0.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num),
    ((continuousOn_id.mul hδψ0).mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num),
    (hδψ0.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num),
    ((continuousOn_id.mul hδψ0).mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num),
    (hδψI.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num),
    ((continuousOn_id.mul hδψI).mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num),
    (hδψI.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by norm_num),
    ((continuousOn_id.mul hδψI).mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num),
    by rw [hcongrPos hbcL]; exact integral_microBoundarySourcePos Φ J hψ0_L,
    by
      have hμm : IntervalIntegrable (fun μ ↦ μ * macroEdgeP1 Φ J 0 μ) volume 0 1 :=
        (continuousOn_id.mul hmL.continuousOn).intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
      rw [hcongrPos (fun μ hμ ↦ by rw [hbcL μ hμ]), show (fun μ ↦ μ * microBoundarySourcePos ψInPos
          Φ J μ) = fun μ ↦ μ * ψInPos μ - μ * macroEdgeP1 Φ J 0 μ from by
          ext μ; rw [microBoundarySourcePos_def]; ring,
        intervalIntegral.integral_sub hψ1_L hμm, ← inflowCurrentPos_def,
        integral_mul_zero_one_macroEdgeP1],
    by rw [hcongrNeg hbcR]; exact integral_microBoundarySourceNeg Φ J hψ0_R,
    by
      have hμm : IntervalIntegrable (fun μ ↦ μ * macroEdgeP1 Φ J (Fin.last I) μ) volume (-1) 0 :=
        (continuousOn_id.mul hmR.continuousOn).intervalIntegrable_of_Icc
          (by norm_num : (-1 : ℝ) ≤ 0)
      rw [hcongrNeg (fun μ hμ ↦ by rw [hbcR μ hμ]), show (fun μ ↦ μ * microBoundarySourceNeg ψInNeg
          Φ J μ) = fun μ ↦ μ * ψInNeg μ - μ * macroEdgeP1 Φ J (Fin.last I) μ from by
          ext μ; rw [microBoundarySourceNeg_def]; ring,
        intervalIntegral.integral_sub hψ1_R hμm, ← inflowCurrentNeg_def,
        integral_mul_neg_one_zero_macroEdgeP1]⟩

/-- **HMMT Fixed-Point Consistency and Transport Balance Theorem (tally-balance form)**:
at any fixed point of the HMMT iteration whose micro solver satisfies `IsDiscreteMicroBalance`
(requiring no $C^1$ smoothness on $\delta\psi$), the reconstructed scalar flux and total current
satisfy exact cellwise and global particle balance, exact boundary closures $C_L, C_R$, and pure
LOQD reduction when micro moments vanish. -/
theorem hmmt_fixedPoint_transport_balance_of_balance {I : ℕ} {x : Fin (I + 1) → ℝ}
    {σt σs q : Fin I → ℝ} {ψInPos ψInNeg : ℝ → ℝ}
    {E : Fin (I + 1) → ℝ} {EBar : Fin I → ℝ} {C_L C_R : ℝ}
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hfp : IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve)
    (hmicro :
      let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
        (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      IsDiscreteMicroBalance x σt res.edgeFluxMacro res.edgeCurrent
        ψInPos ψInNeg (microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent))
    (hL_ne :
      let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
        (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      (1 / 2 : ℝ) * res.edgeFluxMacro 0 - (3 / 4 : ℝ) * res.edgeCurrent 0 +
        (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) ≠ 0)
    (hR_ne :
      let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
        (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      (1 / 2 : ℝ) * res.edgeFluxMacro (Fin.last I) + (3 / 4 : ℝ) * res.edgeCurrent (Fin.last I) +
        (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ) ≠ 0) :
    let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve
    let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
    let jTot := fun j ↦ res.edgeCurrent j + particleCurrent δψ (x j)
    (∀ i, jTot i.succ - jTot i.castSucc +
      (σt i * cellWidth x i * res.cellFluxTotal i -
        σs i * cellWidth x i * res.cellFluxMacro i) = q i * cellWidth x i) ∧
    (jTot (Fin.last I) - jTot 0 + ∑ i, (σt i * cellWidth x i * res.cellFluxTotal i -
      σs i * cellWidth x i * res.cellFluxMacro i) = ∑ i, q i * cellWidth x i) ∧
    (jTot 0 = C_L * (res.edgeFluxTotal 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos) ∧
    (jTot (Fin.last I) =
      C_R * (res.edgeFluxTotal (Fin.last I) - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg) ∧
    (particleCurrent δψ (x 0) = C_L * microEdgeMoment x δψ 0 0) ∧
    (particleCurrent δψ (x (Fin.last I)) = C_R * microEdgeMoment x δψ 0 (Fin.last I)) ∧
    (((∀ j, microEdgeMoment x δψ 0 j = 0) ∧ (∀ i, microCellMoment x δψ 0 i = 0) ∧
      (∀ j, microEdgeMoment x δψ 2 j = 0) ∧ (∀ i, microCellMoment x δψ 2 i = 0) ∧
      (∀ j, res.edgeFluxMacro j ≠ 0) ∧ (∀ i, res.cellFluxMacro i ≠ 0)) →
      res.edgeFluxTotal = res.edgeFluxMacro ∧ res.cellFluxTotal = res.cellFluxMacro ∧
      E = (fun _ ↦ (1 / 3 : ℝ)) ∧ EBar = (fun _ ↦ (1 / 3 : ℝ)) ∧
      (res.edgeCurrent (Fin.last I) - res.edgeCurrent 0 +
        ∑ i, (σt i - σs i) * cellWidth x i * res.cellFluxTotal i = ∑ i, q i * cellWidth x i)) := by
  intro res δψ jTot
  have hloqd := hmmtStep_isDiscreteLOQDSolution x σt σs q (inflowFluxPos ψInPos)
    (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg)
    E EBar C_L C_R hdx hσt hσs hE hEBar hCL hCR microSolve
  rcases hmicro with ⟨hmicro_bal, h0m, h0m', h0p, h0p', hIm, hIm', hIp, hIp',
    hpos0, hpos1, hneg0, hneg1⟩
  have hcell_tot : ∀ i : Fin I, jTot i.succ - jTot i.castSucc + (σt i * cellWidth x i *
      res.cellFluxTotal i - σs i * cellWidth x i * res.cellFluxMacro i) = q i * cellWidth x i :=
    fun i ↦ by
      have h1 := hloqd.balance i; have h2 := hmicro_bal i; change _ = _; dsimp only [jTot]
      rw [show res.cellFluxTotal i = res.cellFluxMacro i + microCellMoment x δψ 0 i from rfl]
      linarith
  have hglob_tot : jTot (Fin.last I) - jTot 0 + ∑ i, (σt i * cellWidth x i *
      res.cellFluxTotal i - σs i * cellWidth x i * res.cellFluxMacro i) =
      ∑ i, q i * cellWidth x i := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ hcell_tot i
    rwa [Finset.sum_add_distrib, sum_fin_succ_sub_castSucc_alg jTot] at hsum
  rw [isHMMTFixedPoint_iff] at hfp; rcases hfp with ⟨hfpE, hfpEBar, hfpCL, hfpCR⟩
  have hδJ0 : particleCurrent δψ (x 0) = C_L * microEdgeMoment x δψ 0 0 := by
    rw [microEdgeMoment_zero, particleCurrent_def, scalarFlux_def]
    exact micro_left_boundary_current_of_balance res.edgeFluxMacro res.edgeCurrent ψInPos C_L
      (δψ (x 0)) h0m h0m' h0p h0p' hpos0 hpos1 hloqd.left_bc hfpCL hL_ne
  have hδJI : particleCurrent δψ (x (Fin.last I)) = C_R * microEdgeMoment x δψ 0 (Fin.last I) := by
    rw [microEdgeMoment_zero, particleCurrent_def, scalarFlux_def]
    exact micro_right_boundary_current_of_balance res.edgeFluxMacro res.edgeCurrent ψInNeg C_R
      (δψ (x (Fin.last I))) hIm hIm' hIp hIp' hneg0 hneg1 hloqd.right_bc hfpCR hR_ne
  have hjTot0 : jTot 0 = C_L * (res.edgeFluxTotal 0 - inflowFluxPos ψInPos) +
      inflowCurrentPos ψInPos := by
    dsimp only [jTot]; rw [show res.edgeFluxTotal 0 =
      res.edgeFluxMacro 0 + microEdgeMoment x δψ 0 0 from rfl, hδJ0, hloqd.left_bc]; ring
  have hjTotI : jTot (Fin.last I) = C_R * (res.edgeFluxTotal (Fin.last I) -
      inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg := by
    dsimp only [jTot]; rw [show res.edgeFluxTotal (Fin.last I) =
      res.edgeFluxMacro (Fin.last I) + microEdgeMoment x δψ 0 (Fin.last I) from rfl,
      hδJI, hloqd.right_bc]; ring
  refine ⟨hcell_tot, hglob_tot, hjTot0, hjTotI, hδJ0, hδJI, ?_⟩
  rintro ⟨hm0e, hm0c, hm2e, hm2c, hΦe_ne, hΦc_ne⟩
  refine ⟨
    by ext j; change res.edgeFluxMacro j + microEdgeMoment x δψ 0 j = res.edgeFluxMacro j
       rw [hm0e j, add_zero],
    by ext i; change res.cellFluxMacro i + microCellMoment x δψ 0 i = res.cellFluxMacro i
       rw [hm0c i, add_zero],
    by ext j; have h := congrFun hfpE j; rw [← h]
       change (1 / 3 * res.edgeFluxMacro j + microEdgeMoment x δψ 2 j) /
         (res.edgeFluxMacro j + microEdgeMoment x δψ 0 j) = _
       rw [hm0e, hm2e]; simp only [add_zero]; field_simp [hΦe_ne j],
    by ext i; have h := congrFun hfpEBar i; rw [← h]
       change (1 / 3 * res.cellFluxMacro i + microCellMoment x δψ 2 i) /
         (res.cellFluxMacro i + microCellMoment x δψ 0 i) = _
       rw [hm0c, hm2c]; simp only [add_zero]; field_simp [hΦc_ne i],
    by have hbal := discrete_global_balance hloqd
       rwa [show res.cellFluxTotal = res.cellFluxMacro from by
         ext i; change res.cellFluxMacro i + microCellMoment x δψ 0 i = res.cellFluxMacro i
         rw [hm0c i, add_zero]]⟩

/-- **HMMT Fixed-Point Consistency and Transport Balance Theorem**: at any fixed point of the
deterministic HMMT iteration whose micro solver satisfies `IsDiscreteMicroSolution`, the
reconstructed scalar flux and total current satisfy exact cellwise and global particle balance,
exact boundary closures $C_L, C_R$, and pure LOQD reduction when micro moments vanish. -/
theorem hmmt_fixedPoint_transport_balance {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    {σt σs q : Fin I → ℝ} {ψInPos ψInNeg : ℝ → ℝ}
    {E : Fin (I + 1) → ℝ} {EBar : Fin I → ℝ} {C_L C_R : ℝ} (hmesh : IsSlabMesh X x)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hfp : IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve)
    (δψx : Fin I → ℝ → ℝ → ℝ)
    (hmicro :
      let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
        (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      IsDiscreteMicroSolution x σt σs q res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
        ψInPos ψInNeg (microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent) δψx)
    (hL_ne :
      let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
        (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      (1 / 2 : ℝ) * res.edgeFluxMacro 0 - (3 / 4 : ℝ) * res.edgeCurrent 0 +
        (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) ≠ 0)
    (hR_ne :
      let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
        (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR microSolve
      let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      (1 / 2 : ℝ) * res.edgeFluxMacro (Fin.last I) + (3 / 4 : ℝ) * res.edgeCurrent (Fin.last I) +
        (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ) ≠ 0) :
    let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve
    let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
    let jTot := fun j ↦ res.edgeCurrent j + particleCurrent δψ (x j)
    (∀ i, jTot i.succ - jTot i.castSucc +
      (σt i * cellWidth x i * res.cellFluxTotal i -
        σs i * cellWidth x i * res.cellFluxMacro i) = q i * cellWidth x i) ∧
    (jTot (Fin.last I) - jTot 0 + ∑ i, (σt i * cellWidth x i * res.cellFluxTotal i -
      σs i * cellWidth x i * res.cellFluxMacro i) = ∑ i, q i * cellWidth x i) ∧
    (jTot 0 = C_L * (res.edgeFluxTotal 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos) ∧
    (jTot (Fin.last I) =
      C_R * (res.edgeFluxTotal (Fin.last I) - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg) ∧
    (particleCurrent δψ (x 0) = C_L * microEdgeMoment x δψ 0 0) ∧
    (particleCurrent δψ (x (Fin.last I)) = C_R * microEdgeMoment x δψ 0 (Fin.last I)) ∧
    (((∀ j, microEdgeMoment x δψ 0 j = 0) ∧ (∀ i, microCellMoment x δψ 0 i = 0) ∧
      (∀ j, microEdgeMoment x δψ 2 j = 0) ∧ (∀ i, microCellMoment x δψ 2 i = 0) ∧
      (∀ j, res.edgeFluxMacro j ≠ 0) ∧ (∀ i, res.cellFluxMacro i ≠ 0)) →
      res.edgeFluxTotal = res.edgeFluxMacro ∧ res.cellFluxTotal = res.cellFluxMacro ∧
      E = (fun _ ↦ (1 / 3 : ℝ)) ∧ EBar = (fun _ ↦ (1 / 3 : ℝ)) ∧
      (res.edgeCurrent (Fin.last I) - res.edgeCurrent 0 +
        ∑ i, (σt i - σs i) * cellWidth x i * res.cellFluxTotal i = ∑ i, q i * cellWidth x i)) :=
  hmmt_fixedPoint_transport_balance_of_balance hdx hσt hσs hE hEBar hCL hCR microSolve hfp
    (hmicro.toIsDiscreteMicroBalance hmesh
      (hmmtStep_isDiscreteLOQDSolution x σt σs q (inflowFluxPos ψInPos)
        (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg)
        E EBar C_L C_R hdx hσt hσs hE hEBar hCL hCR microSolve).balance)
    hL_ne hR_ne

/-- Non-vacuity fixed-point witness on `uniformTwoCellMesh` with isotropic parameters. -/
theorem hmmtStep_isotropicTwoCell_fixedPoint :
    let E : Fin 3 → ℝ := fun _ ↦ initEddington
    let EBar : Fin 2 → ℝ := fun _ ↦ initEddington
    let hdx : ∀ i : Fin 2, 0 < cellWidth uniformTwoCellMesh i :=
      fun i ↦ cellWidth_pos isSlabMesh_uniformTwoCellMesh.strictMono i
    let hσt : ∀ _i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ one_pos
    let hσs : ∀ _i : Fin 2, (1 / 2 : ℝ) ≤ 1 := fun _ ↦ by norm_num
    let hE : ∀ j : Fin 3, 0 < E j := fun _ ↦ initEddington_pos
    let hEBar : ∀ i : Fin 2, 0 < EBar i := fun _ ↦ initEddington_pos
    let microZero : (Fin 2 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (ℝ → ℝ → ℝ) := fun _ _ _ _ _ ↦ 0
    let res := hmmtStep uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      1 (1 / 2) 1 (-1 / 2) E EBar initCL initCR hdx hσt hσs hE hEBar initCL_neg initCR_pos
      microZero
    IsHMMTFixedPoint uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      1 (1 / 2) 1 (-1 / 2) E EBar initCL initCR hdx hσt hσs hE hEBar initCL_neg initCR_pos
      microZero ∧ res.edgeFluxTotal = (fun _ ↦ 2) ∧ res.cellFluxTotal = (fun _ ↦ 2) ∧
      res.edgeCurrent = 0 := by
  intro E EBar hdx hσt hσs hE hEBar microZero res
  have hsol_eq : solveDiscreteLOQD uniformTwoCellMesh (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1)
      EBar E initCL initCR 1 (1 / 2) 1 (-1 / 2) hdx hσt hσs hE hEBar initCL_neg initCR_pos =
      (fun _ ↦ 2, fun _ ↦ 2, 0) :=
    solveDiscreteLOQD_eq_of_isDiscreteLOQDSolution _ _ _ _ _ _ _ _ _ _ _ _
      hdx hσt hσs hE hEBar initCL_neg initCR_pos (by
        simpa [E, EBar, initEddington_def, initCL_def, initCR_def] using
          isDiscreteLOQDSolution_isotropicTwoCell)
  have hm0 : ∀ k (j : Fin 3) (i : Fin 2), microEdgeMoment uniformTwoCellMesh (fun _ _ ↦ (0 : ℝ))
      k j = 0 ∧ microCellMoment uniformTwoCellMesh (fun _ _ ↦ (0 : ℝ)) k i = 0 :=
    fun _ _ _ ↦ ⟨by simp [microEdgeMoment_def], by simp [microCellMoment_def]⟩
  rw [isHMMTFixedPoint_iff]; dsimp only [res]; rw [hmmtStep, hsol_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · ext j; change exactDiscreteEdgeEddington (fun _ ↦ 2) _ _ j = initEddington
    rw [exactDiscreteEdgeEddington_def, (hm0 0 j 0).1, (hm0 2 j 0).1, initEddington_def]; norm_num
  · ext i; change exactDiscreteCellEddington (fun _ ↦ 2) _ _ i = initEddington
    rw [exactDiscreteCellEddington_def, (hm0 0 0 i).2, (hm0 2 0 i).2, initEddington_def]; norm_num
  · change discreteLeftBoundaryFactor _ _ (∫ _μ in (-1 : ℝ)..0, (0 : ℝ))
      (∫ μ in (-1 : ℝ)..0, μ * (0 : ℝ)) = initCL
    simp [discreteLeftBoundaryFactor_def, initCL_def]; norm_num
  · change discreteRightBoundaryFactor _ _ (∫ _μ in (0 : ℝ)..1, (0 : ℝ))
      (∫ μ in (0 : ℝ)..1, μ * (0 : ℝ)) = initCR
    simp [discreteRightBoundaryFactor_def, initCR_def]; norm_num
  · ext j; change totalEdgeScalarFlux (fun _ ↦ 2) _ j = 2
    rw [totalEdgeScalarFlux_def, (hm0 0 j 0).1, add_zero]
  · ext i; change totalCellScalarFlux (fun _ ↦ 2) _ i = 2
    rw [totalCellScalarFlux_def, (hm0 0 0 i).2, add_zero]

end HMMTAlgorithm

end Papers.arxiv_2607_01346

