module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14082.Defs
public import Papers.arxiv_2605_14082.ContinuousSystem
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Goal Functional and Continuous Adjoint Problem

This module formalizes Sections 2.2 and 2.3 of Sharma, Bartel, and Schaller (`arXiv:2605.14082`):
the energy-balance QoI (`eq:Iloc-i-full`, `eq:Iloc-global`), reduced goal functional `𝒥`
(`eq:J-def`, `eq:Gi-splitting`), norm-augmented weighted QoI (`eq:weighted_qoi_norm`), residual
form `𝒜` and Gâteaux derivatives `𝒢_i'`, `𝒥'` (`eq:residual-form`–`eq:dGi`), Remark 2.4
(`rem:adjoint-at-exact`), Lemma 2.5 (`lem:adjoint-strong`, `eq:adjoint-strong`,
`eq:adjoint-sources`), existence/uniqueness of the strong adjoint solution, and Erratum 2
(overdetermination of the unconstrained weak adjoint equation on `H¹(0, T; ℝʳ)`).

All results use standard Lean axioms only.
-/

namespace Papers.arxiv_2605_14082

open Matrix MeasureTheory
open scoped InnerProductSpace BigOperators

public section

variable {n m r N : ℕ} {T : ℝ}

/-! ### 1. Energy-Balance QoI on the Descriptor State (Eqs. (12)–(13)) -/

/-- Signed local energy-balance residual on `I_i = (t_i, t_{i+1}]` for a descriptor trajectory
`x : ℝ → StateVec n` (Eq. (12), `eq:Iloc-i-full`). -/
noncomputable def localEnergyResidualFull (sys : LinearPHDAE n m r) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x : ℝ → StateVec n) (i : Fin N) : ℝ :=
  (∫ t in G.nodes i.castSucc..G.nodes i.succ,
      (-⟪sys.output (x t), u t⟫_ℝ +
        ⟪matApply sys.Q (x t), matApply sys.R (matApply sys.Q (x t))⟫_ℝ)) +
    sys.hamiltonian (x (G.nodes i.succ)) - sys.hamiltonian (x (G.nodes i.castSucc))
theorem localEnergyResidualFull_def (sys : LinearPHDAE n m r) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x : ℝ → StateVec n) (i : Fin N) :
    localEnergyResidualFull sys G u x i =
      (∫ t in G.nodes i.castSucc..G.nodes i.succ,
          (-⟪sys.output (x t), u t⟫_ℝ +
            ⟪matApply sys.Q (x t), matApply sys.R (matApply sys.Q (x t))⟫_ℝ)) +
        sys.hamiltonian (x (G.nodes i.succ)) - sys.hamiltonian (x (G.nodes i.castSucc)) := by rfl

/-- Local squared energy-balance QoI `I_loc^i(x)` on subinterval `I_i` (Eq. (12)). -/
noncomputable def IlocInterval (sys : LinearPHDAE n m r) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x : ℝ → StateVec n) (i : Fin N) : ℝ :=
  (localEnergyResidualFull sys G u x i) ^ 2
theorem IlocInterval_def (sys : LinearPHDAE n m r) (G : TimeGrid N T) (u : ℝ → StateVec m)
    (x : ℝ → StateVec n) (i : Fin N) :
    IlocInterval sys G u x i = (localEnergyResidualFull sys G u x i) ^ 2 := by rfl
theorem IlocInterval_nonneg (sys : LinearPHDAE n m r) (G : TimeGrid N T) (u : ℝ → StateVec m)
    (x : ℝ → StateVec n) (i : Fin N) : 0 ≤ IlocInterval sys G u x i := sq_nonneg _

/-- Global energy-balance quantity of interest `I_loc(x) = ∑_i I_loc^i(x)` (Eq. (13)). -/
noncomputable def IlocGlobal (sys : LinearPHDAE n m r) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x : ℝ → StateVec n) : ℝ :=
  ∑ i : Fin N, IlocInterval sys G u x i
theorem IlocGlobal_def (sys : LinearPHDAE n m r) (G : TimeGrid N T) (u : ℝ → StateVec m)
    (x : ℝ → StateVec n) : IlocGlobal sys G u x = ∑ i : Fin N, IlocInterval sys G u x i := by rfl
theorem IlocGlobal_nonneg (sys : LinearPHDAE n m r) (G : TimeGrid N T) (u : ℝ → StateVec m)
    (x : ℝ → StateVec n) : 0 ≤ IlocGlobal sys G u x :=
  Finset.sum_nonneg fun i _ => IlocInterval_nonneg sys G u x i

/-- `I_loc(x) = 0` iff the energy balance holds with zero residual on every subinterval. -/
theorem IlocGlobal_eq_zero_iff (sys : LinearPHDAE n m r) (G : TimeGrid N T) (u : ℝ → StateVec m)
    (x : ℝ → StateVec n) :
    IlocGlobal sys G u x = 0 ↔ ∀ i : Fin N, localEnergyResidualFull sys G u x i = 0 := by
  rw [IlocGlobal_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ => IlocInterval_nonneg sys G u x i]
  simp only [Finset.mem_univ, forall_true_left, IlocInterval_def, sq_eq_zero_iff]

/-! ### 2. Reduced Goal Functional `𝒥` and Power Imbalance `g` (Eqs. (11), (15)–(16)) -/

/-- Reduced output `ŷ(x₁, u) = B₁ᵀ x₁ + B₂ᵀ x̂₂(x₁, u)` (Eq. (11), `eq:reduced-H`). -/
noncomputable def KernelSplitting.reducedOutput {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ : StateVec r) (u : StateVec m) : StateVec m :=
  matApply ks.B₁ᵀ x₁ + matApply ks.B₂ᵀ (ks.x₂Hat x₁ u)
theorem KernelSplitting.reducedOutput_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ : StateVec r) (u : StateVec m) :
    ks.reducedOutput x₁ u = matApply ks.B₁ᵀ x₁ + matApply ks.B₂ᵀ (ks.x₂Hat x₁ u) := by rfl

/-- Reduced dissipation `d̂(x₁, u) = ⟨Q(V x₁ + W x̂₂), R Q(V x₁ + W x̂₂)⟩`. -/
noncomputable def KernelSplitting.reducedDissipation {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (x₁ : StateVec r) (u : StateVec m) : ℝ :=
  let q := matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u))
  ⟪q, matApply sys.R q⟫_ℝ
theorem KernelSplitting.reducedDissipation_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ : StateVec r) (u : StateVec m) :
    ks.reducedDissipation x₁ u =
      ⟪matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u)),
        matApply sys.R (matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u)))⟫_ℝ := by
  rfl

/-- Power imbalance function `g(u, x₁) = -⟨ŷ(x₁, u), u⟩ + d̂(x₁, u)` (Section 2.2). -/
noncomputable def KernelSplitting.powerImbalance {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (u : StateVec m) (x₁ : StateVec r) : ℝ :=
  -⟪ks.reducedOutput x₁ u, u⟫_ℝ + ks.reducedDissipation x₁ u
theorem KernelSplitting.powerImbalance_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (u : StateVec m) (x₁ : StateVec r) :
    ks.powerImbalance u x₁ = -⟪ks.reducedOutput x₁ u, u⟫_ℝ + ks.reducedDissipation x₁ u := by rfl

/-- Linear sensitivity matrix `L_q = Q (V - W A₂₂⁻¹ A₂₁)` of `q(x₁, u)` in `x₁`. -/
noncomputable def KernelSplitting.qSensitivity {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin n) (Fin r) ℝ :=
  sys.Q * (ks.V - ks.W * ks.A₂₂⁻¹ * ks.A₂₁)
theorem KernelSplitting.qSensitivity_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.qSensitivity = sys.Q * (ks.V - ks.W * ks.A₂₂⁻¹ * ks.A₂₁) := by rfl

/-- Linear sensitivity matrix `L_y = B₁ᵀ - B₂ᵀ A₂₂⁻¹ A₂₁` of `ŷ(x₁, u)` in `x₁`. -/
noncomputable def KernelSplitting.outputSensitivity {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) : Matrix (Fin m) (Fin r) ℝ :=
  ks.B₁ᵀ - ks.B₂ᵀ * ks.A₂₂⁻¹ * ks.A₂₁
theorem KernelSplitting.outputSensitivity_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) :
    ks.outputSensitivity = ks.B₁ᵀ - ks.B₂ᵀ * ks.A₂₂⁻¹ * ks.A₂₁ := by rfl

/-- Exact gradient `∇_{x₁} g(u, x₁)` of the quadratic power imbalance `g(u, x₁)`. -/
noncomputable def KernelSplitting.gradPowerImbalance {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (u : StateVec m) (x₁ : StateVec r) : StateVec r :=
  -matApply ks.outputSensitivityᵀ u +
    (2 : ℝ) • matApply (ks.qSensitivityᵀ * sys.R)
      (matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u)))
theorem KernelSplitting.gradPowerImbalance_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (u : StateVec m) (x₁ : StateVec r) :
    ks.gradPowerImbalance u x₁ =
      -matApply ks.outputSensitivityᵀ u +
        (2 : ℝ) • matApply (ks.qSensitivityᵀ * sys.R)
          (matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u))) := by rfl

private lemma x₂Hat_add {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ h : StateVec r) (u : StateVec m) :
    ks.x₂Hat (x₁ + h) u = ks.x₂Hat x₁ u - matApply (ks.A₂₂⁻¹ * ks.A₂₁) h := by
  simp only [ks.x₂Hat_def, matApply_add, matApply_mul]; abel

private lemma reconQ_add {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ h : StateVec r) (u : StateVec m) :
    matApply sys.Q (matApply ks.V (x₁ + h) + matApply ks.W (ks.x₂Hat (x₁ + h) u)) =
      matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u)) +
        matApply ks.qSensitivity h := by
  simp only [x₂Hat_add, ks.qSensitivity_def, Matrix.mul_sub, matApply_sub_matrix, matApply_add,
    matApply_sub, matApply_mul]; abel

private lemma reducedOutput_add {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ h : StateVec r) (u : StateVec m) :
    ks.reducedOutput (x₁ + h) u = ks.reducedOutput x₁ u + matApply ks.outputSensitivity h := by
  simp only [ks.reducedOutput_def, x₂Hat_add, ks.outputSensitivity_def, matApply_add, matApply_sub,
    matApply_sub_matrix, matApply_mul]; abel

/-- Exact quadratic expansion of `ks.powerImbalance u` around `x₁`. -/
theorem KernelSplitting.powerImbalance_add {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (u : StateVec m) (x₁ h : StateVec r) :
    ks.powerImbalance u (x₁ + h) =
      ks.powerImbalance u x₁ + ⟪ks.gradPowerImbalance u x₁, h⟫_ℝ +
        ⟪matApply ks.qSensitivity h, matApply sys.R (matApply ks.qSensitivity h)⟫_ℝ := by
  let q := matApply sys.Q (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u))
  let dq := matApply ks.qSensitivity h
  have hsym : ⟪q, matApply sys.R dq⟫_ℝ = ⟪dq, matApply sys.R q⟫_ℝ := by
    rw [inner_matApply_right, show sys.Rᵀ = sys.R from sys.posSemidef_R.isHermitian.eq,
      real_inner_comm]
  have hlin_q : ⟪dq, matApply sys.R q⟫_ℝ = ⟪matApply (ks.qSensitivityᵀ * sys.R) q, h⟫_ℝ := by
    dsimp only [dq]; rw [inner_matApply_left, ← matApply_mul, real_inner_comm]
  have hlin_y : ⟪matApply ks.outputSensitivity h, u⟫_ℝ =
      ⟪matApply ks.outputSensitivityᵀ u, h⟫_ℝ := by rw [inner_matApply_left, real_inner_comm]
  rw [ks.powerImbalance_def, ks.powerImbalance_def, reducedOutput_add ks,
    ks.reducedDissipation_def, ks.reducedDissipation_def, reconQ_add ks, ks.gradPowerImbalance_def]
  change -⟪ks.reducedOutput x₁ u + matApply ks.outputSensitivity h, u⟫_ℝ +
      ⟪q + dq, matApply sys.R (q + dq)⟫_ℝ =
    -⟪ks.reducedOutput x₁ u, u⟫_ℝ + ⟪q, matApply sys.R q⟫_ℝ +
      ⟪-matApply ks.outputSensitivityᵀ u +
        (2 : ℝ) • matApply (ks.qSensitivityᵀ * sys.R) q, h⟫_ℝ + ⟪dq, matApply sys.R dq⟫_ℝ
  simp only [matApply_add, inner_add_left, inner_add_right, inner_neg_left, inner_smul_left,
    conj_trivial]
  rw [hsym, hlin_q, hlin_y]; ring

/-- Fréchet differentiability of `x₁ ↦ g(u, x₁)` with gradient `ks.gradPowerImbalance u x₁`. -/
theorem KernelSplitting.hasFDerivAt_powerImbalance {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (u : StateVec m) (x₁ : StateVec r) :
    HasFDerivAt (ks.powerImbalance u) (innerSL ℝ (ks.gradPowerImbalance u x₁)) x₁ := by
  let Lq : StateVec r →L[ℝ] StateVec n := ks.qSensitivity.toEuclideanLin.toContinuousLinearMap
  let LR : StateVec n →L[ℝ] StateVec n := sys.R.toEuclideanLin.toContinuousLinearMap
  let C : ℝ := ‖Lq‖ * (‖LR‖ * ‖Lq‖)
  have hbound : ∀ h : StateVec r, ‖ks.powerImbalance u (x₁ + h) - ks.powerImbalance u x₁ -
      innerSL ℝ (ks.gradPowerImbalance u x₁) h‖ ≤ C * ‖h‖ * ‖h‖ := fun h => by
    rw [show ks.powerImbalance u (x₁ + h) - ks.powerImbalance u x₁ -
          innerSL ℝ (ks.gradPowerImbalance u x₁) h = ⟪Lq h, LR (Lq h)⟫_ℝ by
        rw [ks.powerImbalance_add u x₁ h, innerSL_apply_apply,
          show matApply ks.qSensitivity h = Lq h by rw [matApply_def]; rfl,
          show matApply sys.R (Lq h) = LR (Lq h) by rw [matApply_def]; rfl]; ring]
    calc ‖⟪Lq h, LR (Lq h)⟫_ℝ‖ ≤ ‖Lq h‖ * ‖LR (Lq h)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Lq‖ * ‖h‖) * (‖LR‖ * (‖Lq‖ * ‖h‖)) := mul_le_mul (Lq.le_opNorm h)
            ((LR.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Lq.le_opNorm h) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * ‖h‖ * ‖h‖ := by ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  by_cases hC : C = 0
  · exact Filter.Eventually.of_forall fun h =>
      (hbound h).trans (by rw [hC, zero_mul, zero_mul]; exact mul_nonneg hc.le (norm_nonneg _))
  · have hCpos : 0 < C := lt_of_le_of_ne (by positivity) (Ne.symm hC)
    filter_upwards [Metric.ball_mem_nhds (0 : StateVec r) (div_pos hc hCpos)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    exact (hbound h).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' hCpos).mp hh.le)
      (norm_nonneg h))

/-- Local reduced energy-balance residual `𝒢_i(x₁)` on `I_i = (t_i, t_{i+1}]` (Eq. (16)). -/
noncomputable def KernelSplitting.localReducedResidual {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r)
    (i : Fin N) : ℝ :=
  (∫ t in G.nodes i.castSucc..G.nodes i.succ, ks.powerImbalance (u t) (x₁ t)) +
    ks.toReduced.reducedH (x₁ (G.nodes i.succ)) - ks.toReduced.reducedH (x₁ (G.nodes i.castSucc))
theorem KernelSplitting.localReducedResidual_def {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r)
    (i : Fin N) :
    ks.localReducedResidual G u x₁ i =
      (∫ t in G.nodes i.castSucc..G.nodes i.succ, ks.powerImbalance (u t) (x₁ t)) +
        ks.toReduced.reducedH (x₁ (G.nodes i.succ)) -
        ks.toReduced.reducedH (x₁ (G.nodes i.castSucc)) := by rfl

/-- Reduced goal functional `𝒥(x₁) = ∑_i |𝒢_i(x₁)|²` (Eq. (15), `eq:J-def`). -/
noncomputable def KernelSplitting.reducedQoI {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) : ℝ :=
  ∑ i : Fin N, (ks.localReducedResidual G u x₁ i) ^ 2
theorem KernelSplitting.reducedQoI_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) :
    ks.reducedQoI G u x₁ = ∑ i : Fin N, (ks.localReducedResidual G u x₁ i) ^ 2 := by rfl
theorem KernelSplitting.reducedQoI_nonneg {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) :
    0 ≤ ks.reducedQoI G u x₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Reconstructed Hamiltonian equals the reduced Hamiltonian:
`ℋ_DAE(V x₁ + W x₂) = ℋ(x₁)` (Eq. (11)). -/
theorem KernelSplitting.hamiltonian_recon {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ : StateVec r) (x₂ : StateVec (n - r)) :
    sys.hamiltonian (matApply ks.V x₁ + matApply ks.W x₂) = ks.toReduced.reducedH x₁ := by
  have hQE : sys.Qᵀ * sys.E = sys.Eᵀ * sys.Q := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using sys.posSemidef_EQ.isHermitian.eq
  have hzero : ∀ {p q : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin n) (Fin q) ℝ)
      (a : StateVec p) (b : StateVec q), Aᵀ * sys.Qᵀ * sys.E * B = 0 →
      ⟪matApply A a, matApply (sys.Eᵀ * sys.Q) (matApply B b)⟫_ℝ = 0 := fun A B a b h => by
    rw [← hQE, inner_matApply_left, ← matApply_mul, ← matApply_mul, ← Matrix.mul_assoc, h,
      matApply_zero_matrix, inner_zero_right]
  have h11 : ⟪matApply ks.V x₁, matApply (sys.Eᵀ * sys.Q) (matApply ks.V x₁)⟫_ℝ =
      energyNormSq ks.E₁₁ x₁ := by
    rw [energyNormSq_def, ← hQE, inner_matApply_left, ← matApply_mul, ← matApply_mul,
      ← Matrix.mul_assoc, ← ks.E₁₁_def, real_inner_comm]
  rw [sys.hamiltonian_def, ReducedPHSystem.reducedH_def, ks.toReduced_E₁₁, matApply_add,
    inner_add_left, inner_add_right, inner_add_right, h11, hzero _ _ _ _ ks.E_blocks_zero.1,
    hzero _ _ _ _ ks.E_blocks_zero.2.1, hzero _ _ _ _ ks.E_blocks_zero.2.2]; ring

/-- Reconstructed descriptor output equals the reduced output `ŷ(x₁, u)` (Eq. (11)). -/
theorem KernelSplitting.output_recon {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (x₁ : StateVec r) (u : StateVec m) :
    sys.output (matApply ks.V x₁ + matApply ks.W (ks.x₂Hat x₁ u)) = ks.reducedOutput x₁ u := by
  have hB1 : ks.B₁ᵀ = sys.Bᵀ * sys.Q * ks.V := by
    rw [ks.B₁_def]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hB2 : ks.B₂ᵀ = sys.Bᵀ * sys.Q * ks.W := by
    rw [ks.B₂_def]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [sys.output_def, ks.reducedOutput_def, hB1, hB2, matApply_add, ← matApply_mul, ← matApply_mul]

/-- `𝒥(x₁) = I_loc(V x₁ + W x̂₂(x₁, u))` on reconstructed trajectories (Section 2.2). -/
theorem KernelSplitting.reducedQoI_eq_IlocGlobal {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) :
    ks.reducedQoI G u x₁ =
      IlocGlobal sys G u
        (fun t => matApply ks.V (x₁ t) + matApply ks.W (ks.x₂Hat (x₁ t) (u t))) := by
  rw [ks.reducedQoI_def, IlocGlobal_def]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [IlocInterval_def, ks.localReducedResidual_def, localEnergyResidualFull_def,
    ks.hamiltonian_recon, ks.hamiltonian_recon]
  congr 3; exact intervalIntegral.integral_congr fun t _ => by
    rw [ks.powerImbalance_def, ks.reducedDissipation_def, ks.output_recon]

/-! ### 3. Norm-Augmented Weighted QoI (Section 2.3, Eq. (24)) -/

/-- Norm-augmented weighted QoI `I_{loc, ρ}(x) = I_loc(x) + ρ ∫₀ᵀ ℋ_DAE(x(t)) dt` (Eq. (24)). -/
noncomputable def weightedQoI (sys : LinearPHDAE n m r) (G : TimeGrid N T) (ρ : ℝ)
    (u : ℝ → StateVec m) (x : ℝ → StateVec n) : ℝ :=
  IlocGlobal sys G u x + ρ * ∫ t in (0 : ℝ)..T, sys.hamiltonian (x t)
theorem weightedQoI_def (sys : LinearPHDAE n m r) (G : TimeGrid N T) (ρ : ℝ)
    (u : ℝ → StateVec m) (x : ℝ → StateVec n) :
    weightedQoI sys G ρ u x =
      IlocGlobal sys G u x + ρ * ∫ t in (0 : ℝ)..T, sys.hamiltonian (x t) := by rfl

/-- Squared `L²`-in-time energy norm `‖x₁‖_ℰ² = ∫₀ᵀ ℋ(x₁(t)) dt` (Section 2.3). -/
noncomputable def energyTimeNormSq (red : ReducedPHSystem r) (T : ℝ) (x₁ : ℝ → StateVec r) : ℝ :=
  ∫ t in (0 : ℝ)..T, red.reducedH (x₁ t)
theorem energyTimeNormSq_def (red : ReducedPHSystem r) (T : ℝ) (x₁ : ℝ → StateVec r) :
    energyTimeNormSq red T x₁ = ∫ t in (0 : ℝ)..T, red.reducedH (x₁ t) := by rfl
theorem energyTimeNormSq_nonneg (red : ReducedPHSystem r) (hT : 0 ≤ T) (x₁ : ℝ → StateVec r) :
    0 ≤ energyTimeNormSq red T x₁ := by
  rw [energyTimeNormSq_def]
  exact intervalIntegral.integral_nonneg hT fun t _ => by
    rw [red.reducedH_def]; exact mul_nonneg (by norm_num)
      (energyNormSq_nonneg red.posDef_E₁₁.posSemidef _)

/-! ### 4. Residual Form, Bilinear Forms, and Gâteaux Derivatives (Eqs. (13)–(18), (23)) -/

/-- Primal residual form `𝒜(x₁)(φ) = ∫₀ᵀ ⟨E₁₁ x₁' + S x₁ - F, φ⟩ dt` (Eq. (13)). -/
noncomputable def residualForm (red : ReducedPHSystem r) (T : ℝ)
    (F x₁ x₁' φ : ℝ → StateVec r) : ℝ :=
  ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) - F t, φ t⟫_ℝ
theorem residualForm_def (red : ReducedPHSystem r) (T : ℝ) (F x₁ x₁' φ : ℝ → StateVec r) :
    residualForm red T F x₁ x₁' φ =
      ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (x₁' t) + matApply red.S (x₁ t) - F t, φ t⟫_ℝ := by rfl

/-- Primal bilinear form `𝒜'(v, w) = ∫₀ᵀ ⟨E₁₁ v' + S v, w⟩ dt` (Eq. (14)). -/
noncomputable def bilinearForm (red : ReducedPHSystem r) (T : ℝ) (v v' w : ℝ → StateVec r) : ℝ :=
  ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (v' t) + matApply red.S (v t), w t⟫_ℝ
theorem bilinearForm_def (red : ReducedPHSystem r) (T : ℝ) (v v' w : ℝ → StateVec r) :
    bilinearForm red T v v' w =
      ∫ t in (0 : ℝ)..T, ⟪matApply red.E₁₁ (v' t) + matApply red.S (v t), w t⟫_ℝ := by rfl

/-- Broken bilinear form `∑_i ∫_{t_i}^{t_{i+1}} ⟨E₁₁ v_i' + S v_i, w_i⟩ dt` on `BrokenH1 G r`. -/
noncomputable def brokenBilinearForm (red : ReducedPHSystem r) (G : TimeGrid N T)
    (v w : BrokenH1 G r) : ℝ :=
  ∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
    ⟪matApply red.E₁₁ (v.deriv i t) + matApply red.S (v.piece i t), w.piece i t⟫_ℝ
theorem brokenBilinearForm_def (red : ReducedPHSystem r) (G : TimeGrid N T) (v w : BrokenH1 G r) :
    brokenBilinearForm red G v w =
      ∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪matApply red.E₁₁ (v.deriv i t) + matApply red.S (v.piece i t), w.piece i t⟫_ℝ := by rfl

/-- Gâteaux derivative `𝒢_i'(x₁)(v)` of the local energy-balance residual (Eq. (18)). -/
noncomputable def dLocalResidual {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ v : ℝ → StateVec r) (i : Fin N) : ℝ :=
  (∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪ks.gradPowerImbalance (u t) (x₁ t), v t⟫_ℝ) +
    ⟪matApply ks.E₁₁ (x₁ (G.nodes i.succ)), v (G.nodes i.succ)⟫_ℝ -
    ⟪matApply ks.E₁₁ (x₁ (G.nodes i.castSucc)), v (G.nodes i.castSucc)⟫_ℝ
theorem dLocalResidual_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x₁ v : ℝ → StateVec r) (i : Fin N) :
    dLocalResidual ks G u x₁ v i =
      (∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪ks.gradPowerImbalance (u t) (x₁ t), v t⟫_ℝ) +
        ⟪matApply ks.E₁₁ (x₁ (G.nodes i.succ)), v (G.nodes i.succ)⟫_ℝ -
        ⟪matApply ks.E₁₁ (x₁ (G.nodes i.castSucc)), v (G.nodes i.castSucc)⟫_ℝ := by rfl

/-- Gâteaux derivative `𝒥'(x₁)(v) = 2 ∑_i 𝒢_i(x₁) 𝒢_i'(x₁)(v)` of the reduced QoI (Eq. (17)). -/
noncomputable def dReducedQoI {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ v : ℝ → StateVec r) : ℝ :=
  2 * ∑ i : Fin N, ks.localReducedResidual G u x₁ i * dLocalResidual ks G u x₁ v i
theorem dReducedQoI_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x₁ v : ℝ → StateVec r) :
    dReducedQoI ks G u x₁ v =
      2 * ∑ i : Fin N, ks.localReducedResidual G u x₁ i * dLocalResidual ks G u x₁ v i := by rfl

private lemma memLp_matApply' {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {μ : Measure ℝ}
    {f : ℝ → StateVec q} (hf : MemLp f 2 μ) : MemLp (fun s => matApply M (f s)) 2 μ := by
  let L : StateVec q →L[ℝ] StateVec p := M.toEuclideanLin.toContinuousLinearMap
  rw [show (fun s => matApply M (f s)) = L ∘ f by ext s i; rw [matApply_def]; rfl]
  exact L.comp_memLp' hf

private lemma memLp_of_continuousOn_Icc {q : ℕ} {a b : ℝ} {f : ℝ → StateVec q}
    (hf : ContinuousOn f (Set.Icc a b)) : MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound
    ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Set.Ioc_subset_Icc_self ht)

private lemma intervalIntegrable_inner_of_memLp {q : ℕ} {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → StateVec q} (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    IntervalIntegrable (fun t => ⟪f t, g t⟫_ℝ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => abs_real_inner_le_norm (f t) (g t))

private lemma memLp_x₂Hat {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) {a b : ℝ}
    {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    MemLp (fun t => ks.x₂Hat (x₁ t) (u t)) 2 (volume.restrict (Set.Ioc a b)) := by
  rw [show (fun t => ks.x₂Hat (x₁ t) (u t)) = fun t => matApply (-ks.A₂₂⁻¹)
      ((fun s => matApply ks.A₂₁ (x₁ s)) t + (fun s => matApply ks.B₂ (u s)) t) by
    ext t i; rw [ks.x₂Hat_def, matApply_neg_matrix]]
  exact memLp_matApply' _ ((memLp_matApply' ks.A₂₁ hx₁).add (memLp_matApply' ks.B₂ hu))

private lemma memLp_reconQ {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) {a b : ℝ}
    {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    MemLp (fun t => matApply sys.Q (matApply ks.V (x₁ t) + matApply ks.W (ks.x₂Hat (x₁ t) (u t))))
      2 (volume.restrict (Set.Ioc a b)) :=
  memLp_matApply' sys.Q
    ((memLp_matApply' ks.V hx₁).add (memLp_matApply' ks.W (memLp_x₂Hat ks hu hx₁)))

private lemma memLp_gradPowerImbalance {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    {a b : ℝ} {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    MemLp (fun t => ks.gradPowerImbalance (u t) (x₁ t)) 2 (volume.restrict (Set.Ioc a b)) := by
  rw [show (fun t => ks.gradPowerImbalance (u t) (x₁ t)) =
      (fun t => -matApply ks.outputSensitivityᵀ (u t)) +
        fun t => (2 : ℝ) • matApply (ks.qSensitivityᵀ * sys.R)
          (matApply sys.Q (matApply ks.V (x₁ t) + matApply ks.W (ks.x₂Hat (x₁ t) (u t)))) by
    ext t i; rw [ks.gradPowerImbalance_def]; rfl]
  exact (memLp_matApply' ks.outputSensitivityᵀ hu).neg.add
    ((memLp_matApply' (ks.qSensitivityᵀ * sys.R) (memLp_reconQ ks hu hx₁)).const_smul (2 : ℝ))

private lemma intervalIntegrable_powerImbalance {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) {a b : ℝ} (hab : a ≤ b) {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc a b)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc a b))) :
    IntervalIntegrable (fun t => ks.powerImbalance (u t) (x₁ t)) volume a b := by
  have hy : MemLp (fun t => ks.reducedOutput (x₁ t) (u t)) 2 (volume.restrict (Set.Ioc a b)) := by
    rw [show (fun t => ks.reducedOutput (x₁ t) (u t)) =
        (fun t => matApply ks.B₁ᵀ (x₁ t)) + fun t => matApply ks.B₂ᵀ (ks.x₂Hat (x₁ t) (u t)) by
      ext t i; rw [ks.reducedOutput_def]; rfl]
    exact (memLp_matApply' ks.B₁ᵀ hx₁).add (memLp_matApply' ks.B₂ᵀ (memLp_x₂Hat ks hu hx₁))
  have hq := memLp_reconQ ks hu hx₁
  rw [show (fun t => ks.powerImbalance (u t) (x₁ t)) =
      fun t => (-fun s => ⟪ks.reducedOutput (x₁ s) (u s), u s⟫_ℝ) t +
        ⟪matApply sys.Q (matApply ks.V (x₁ t) + matApply ks.W (ks.x₂Hat (x₁ t) (u t))),
          matApply sys.R (matApply sys.Q (matApply ks.V (x₁ t) +
            matApply ks.W (ks.x₂Hat (x₁ t) (u t))))⟫_ℝ by
    ext t; rw [ks.powerImbalance_def, ks.reducedDissipation_def]; rfl]
  exact (intervalIntegrable_inner_of_memLp hab hy hu).neg.add
    (intervalIntegrable_inner_of_memLp hab hq (memLp_matApply' sys.R hq))

/-- **Gâteaux derivative of the reduced goal functional `𝒥`** (Eqs. (17)–(18)):
for `x₁, v` continuous on `[0, T]` and `u ∈ L²(0, T; ℝᵐ)`,
`d/ds|_{s=0} 𝒥(x₁ + s v) = dReducedQoI ks G u x₁ v`. -/
theorem hasDerivAt_reducedQoI_gateaux {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) {u : ℝ → StateVec m} {x₁ v : ℝ → StateVec r}
    (hx₁ : ContinuousOn x₁ (Set.Icc 0 T)) (hv : ContinuousOn v (Set.Icc 0 T))
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T))) :
    HasDerivAt (fun s : ℝ => ks.reducedQoI G u (fun t => x₁ t + s • v t))
      (dReducedQoI ks G u x₁ v) 0 := by
  have hx₁_lp := memLp_of_continuousOn_Icc hx₁; have hv_lp := memLp_of_continuousOn_Icc hv
  have hEt : ks.E₁₁ᵀ = ks.E₁₁ := ks.posDef_E₁₁.isHermitian.eq
  have hloc : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ => ks.localReducedResidual G u (fun t => x₁ t + s • v t) i)
        (dLocalResidual ks G u x₁ v i) 0 := fun i => by
    let a := G.nodes i.castSucc; let b := G.nodes i.succ; have hab := G.node_le_succ i
    have hsub := Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc) (G.node_le_T i.succ)
    have hu_i := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hx_i := hx₁_lp.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hv_i := hv_lp.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hint0 := intervalIntegrable_powerImbalance ks hab hu_i hx_i
    have hint1 := intervalIntegrable_inner_of_memLp hab (memLp_gradPowerImbalance ks hu_i hx_i) hv_i
    have hint2 := intervalIntegrable_inner_of_memLp hab (memLp_matApply' ks.qSensitivity hv_i)
      (memLp_matApply' sys.R (memLp_matApply' ks.qSensitivity hv_i))
    let qTerm : ℝ := (∫ t in a..b, ⟪matApply ks.qSensitivity (v t),
        matApply sys.R (matApply ks.qSensitivity (v t))⟫_ℝ) +
      ks.toReduced.reducedH (v b) - ks.toReduced.reducedH (v a)
    have hpoly : ∀ s : ℝ, ks.localReducedResidual G u (fun t => x₁ t + s • v t) i =
        ks.localReducedResidual G u x₁ i + dLocalResidual ks G u x₁ v i * s + qTerm * s ^ 2 :=
      fun s => by
      have hH_add : ∀ w d : StateVec r, ks.toReduced.reducedH (w + s • d) =
          ks.toReduced.reducedH w + s * ⟪matApply ks.E₁₁ w, d⟫_ℝ +
            s ^ 2 * ks.toReduced.reducedH d := fun w d => by
        rw [ReducedPHSystem.reducedH_def, ReducedPHSystem.reducedH_def,
          ReducedPHSystem.reducedH_def, ks.toReduced_E₁₁,
          energyNormSq_add ks.posDef_E₁₁.isHermitian w (s • d),
          show ⟪matApply ks.E₁₁ (s • d), w⟫_ℝ = s * ⟪matApply ks.E₁₁ w, d⟫_ℝ by
            rw [matApply_smul, inner_smul_left, conj_trivial, inner_matApply_left, hEt,
              real_inner_comm],
          show energyNormSq ks.E₁₁ (s • d) = s ^ 2 * energyNormSq ks.E₁₁ d by
            rw [energyNormSq_def, energyNormSq_def, matApply_smul, inner_smul_left,
              inner_smul_right, conj_trivial]; ring]; ring
      rw [ks.localReducedResidual_def, ks.localReducedResidual_def, dLocalResidual_def]
      change (∫ t in a..b, ks.powerImbalance (u t) (x₁ t + s • v t)) +
          ks.toReduced.reducedH (x₁ b + s • v b) - ks.toReduced.reducedH (x₁ a + s • v a) = _
      simp_rw [show ∀ t : ℝ, ks.powerImbalance (u t) (x₁ t + s • v t) =
          (ks.powerImbalance (u t) (x₁ t) + s * ⟪ks.gradPowerImbalance (u t) (x₁ t), v t⟫_ℝ) +
            s ^ 2 * ⟪matApply ks.qSensitivity (v t),
              matApply sys.R (matApply ks.qSensitivity (v t))⟫_ℝ from fun t => by
        rw [ks.powerImbalance_add (u t) (x₁ t) (s • v t), inner_smul_right, matApply_smul,
          matApply_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring]
      rw [intervalIntegral.integral_add (hint0.add (hint1.const_mul s)) (hint2.const_mul (s ^ 2)),
        intervalIntegral.integral_add hint0 (hint1.const_mul s),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hH_add (x₁ b) (v b), hH_add (x₁ a) (v a)]; dsimp only [qTerm]; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall hpoly)
    simpa using
      (((hasDerivAt_const (0 : ℝ) (ks.localReducedResidual G u x₁ i)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (dLocalResidual ks G u x₁ v i))).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul qTerm))
  rw [show (fun s : ℝ => ks.reducedQoI G u (fun t => x₁ t + s • v t)) =
      ∑ i : Fin N, fun s : ℝ => (ks.localReducedResidual G u (fun t => x₁ t + s • v t) i) ^ 2 by
        ext s; simp only [KernelSplitting.reducedQoI_def, Finset.sum_apply],
    dReducedQoI_def, Finset.mul_sum]
  refine HasDerivAt.sum fun i _ => ?_
  have hsq := (hloc i).pow 2
  rw [show (fun t => x₁ t + (0 : ℝ) • v t) = x₁ by ext t j; simp] at hsq; convert hsq using 1; ring

private lemma sum_shift_boundary (hN : 0 < N) (g : Fin N → ℝ) (a : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, g i * (a i.succ - a i.castSucc) =
      (∑ i : Fin (N - 1), (g ⟨i.val, by omega⟩ - g ⟨i.val + 1, by omega⟩) *
          a ⟨i.val + 1, by omega⟩) +
        g ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ * a (Fin.last N) - g ⟨0, hN⟩ * a 0 := by
  have h1 : ∑ i : Fin N, g i * a i.succ =
      (∑ i : Fin (N - 1), g ⟨i.val, by omega⟩ * a ⟨i.val + 1, by omega⟩) +
        g ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ * a (Fin.last N) := by
    cases N with | zero => omega | succ M => rw [Fin.sum_univ_castSucc]; rfl
  have h2 : ∑ i : Fin N, g i * a i.castSucc =
      g ⟨0, hN⟩ * a 0 + ∑ i : Fin (N - 1), g ⟨i.val + 1, by omega⟩ * a ⟨i.val + 1, by omega⟩ := by
    cases N with | zero => omega | succ M => rw [Fin.sum_univ_succ]; rfl
  rw [show ∑ i : Fin N, g i * (a i.succ - a i.castSucc) =
      (∑ i : Fin N, g i * a i.succ) - ∑ i : Fin N, g i * a i.castSucc by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring, h1, h2]
  have hsub : (∑ i : Fin (N - 1), g ⟨i.val, by omega⟩ * a ⟨i.val + 1, by omega⟩) -
      (∑ i : Fin (N - 1), g ⟨i.val + 1, by omega⟩ * a ⟨i.val + 1, by omega⟩) =
      ∑ i : Fin (N - 1), (g ⟨i.val, by omega⟩ - g ⟨i.val + 1, by omega⟩) *
        a ⟨i.val + 1, by omega⟩ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- **Expanded RHS of the adjoint equation** (Eq. (23), `eq:adjoint-RHS-expanded`). -/
theorem dReducedQoI_expanded {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (u : ℝ → StateVec m) (x₁ φ : ℝ → StateVec r) :
    dReducedQoI ks G u x₁ φ =
      (∑ i : Fin N, 2 * ks.localReducedResidual G u x₁ i *
          ∫ t in G.nodes i.castSucc..G.nodes i.succ,
            ⟪ks.gradPowerImbalance (u t) (x₁ t), φ t⟫_ℝ) +
      (∑ i : Fin (N - 1),
          2 * (ks.localReducedResidual G u x₁ ⟨i.val, by omega⟩ -
                ks.localReducedResidual G u x₁ ⟨i.val + 1, by omega⟩) *
            ⟪matApply ks.E₁₁ (x₁ (G.nodes ⟨i.val + 1, by omega⟩)),
              φ (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ) +
      2 * ks.localReducedResidual G u x₁ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ *
        ⟪matApply ks.E₁₁ (x₁ T), φ T⟫_ℝ -
      2 * ks.localReducedResidual G u x₁ ⟨0, hN⟩ * ⟪matApply ks.E₁₁ (x₁ 0), φ 0⟫_ℝ := by
  let a : Fin (N + 1) → ℝ := fun j => ⟪matApply ks.E₁₁ (x₁ (G.nodes j)), φ (G.nodes j)⟫_ℝ
  let g : Fin N → ℝ := fun i => 2 * ks.localReducedResidual G u x₁ i
  rw [show dReducedQoI ks G u x₁ φ =
      (∑ i : Fin N, g i * ∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ⟪ks.gradPowerImbalance (u t) (x₁ t), φ t⟫_ℝ) +
        ∑ i : Fin N, g i * (a i.succ - a i.castSucc) by
        rw [dReducedQoI_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [dLocalResidual_def]; dsimp only [g, a]; ring,
    sum_shift_boundary hN g a]; dsimp only [g, a]; rw [G.node_last, G.node_zero]
  rw [Finset.sum_congr rfl fun (i : Fin (N - 1)) _ => (show
      (2 * ks.localReducedResidual G u x₁ ⟨i.val, by omega⟩ -
        2 * ks.localReducedResidual G u x₁ ⟨i.val + 1, by omega⟩) *
        ⟪matApply ks.E₁₁ (x₁ (G.nodes ⟨i.val + 1, by omega⟩)),
          φ (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ =
      2 * (ks.localReducedResidual G u x₁ ⟨i.val, by omega⟩ -
        ks.localReducedResidual G u x₁ ⟨i.val + 1, by omega⟩) *
        ⟪matApply ks.E₁₁ (x₁ (G.nodes ⟨i.val + 1, by omega⟩)),
          φ (G.nodes ⟨i.val + 1, by omega⟩)⟫_ℝ by ring)]; ring

/-! ### 5. Remark 2.4 (`rem:adjoint-at-exact`) -/

private lemma inner_B_red_sub_S_eq_neg_powerImbalance {sys : LinearPHDAE n m r}
    (ks : KernelSplitting sys) (x₁ : StateVec r) (u : StateVec m) :
    ⟪matApply ks.B_red u - matApply ks.S x₁, x₁⟫_ℝ = -ks.powerImbalance u x₁ := by
  let x₂ := ks.x₂Hat x₁ u; let q := matApply sys.Q (matApply ks.V x₁ + matApply ks.W x₂)
  have hA2_zero : matApply ks.A₂₁ x₁ + matApply ks.A₂₂ x₂ + matApply ks.B₂ u = 0 := by
    have hdet : IsUnit ks.A₂₂.det :=
      (Matrix.isUnit_iff_isUnit_det ks.A₂₂).mp (by rw [ks.A₂₂_def]; exact ks.isUnit_A₂₂)
    dsimp only [x₂]
    rw [ks.x₂Hat_def, matApply_neg, ← matApply_mul, Matrix.mul_nonsing_inv _ hdet, matApply_one]
    abel
  have hA1_eq : matApply ks.A₁₁ x₁ + matApply ks.A₁₂ x₂ + matApply ks.B₁ u =
      matApply ks.B_red u - matApply ks.S x₁ := by
    simp only [x₂, ks.x₂Hat_def, ks.B_red_def, ks.S_def, matApply_neg, matApply_add,
      matApply_sub_matrix, matApply_neg_matrix, matApply_mul]; abel
  have hsplit : q = matApply (sys.Q * ks.V) x₁ + matApply (sys.Q * ks.W) x₂ := by
    dsimp only [q]; rw [matApply_add, matApply_mul, matApply_mul]
  have hq_lhs : ⟪q, matApply (sys.J - sys.R) q + matApply sys.B u⟫_ℝ =
      ⟪matApply ks.B_red u - matApply ks.S x₁, x₁⟫_ℝ := by
    rw [show ⟪q, matApply (sys.J - sys.R) q + matApply sys.B u⟫_ℝ =
        ⟪x₁, matApply ks.A₁₁ x₁ + matApply ks.A₁₂ x₂ + matApply ks.B₁ u⟫_ℝ +
          ⟪x₂, matApply ks.A₂₁ x₁ + matApply ks.A₂₂ x₂ + matApply ks.B₂ u⟫_ℝ by
        rw [hsplit, inner_add_left, inner_matApply_left, inner_matApply_left, Matrix.transpose_mul,
          Matrix.transpose_mul]
        simp only [ks.A₁₁_def, ks.A₁₂_def, ks.B₁_def, ks.A₂₁_def, ks.A₂₂_def, ks.B₂_def,
          matApply_add, matApply_mul],
      hA2_zero, inner_zero_right, add_zero, hA1_eq, real_inner_comm]
  have hq_rhs : ⟪q, matApply (sys.J - sys.R) q + matApply sys.B u⟫_ℝ =
      -ks.powerImbalance u x₁ := by
    rw [inner_add_right, matApply_sub_matrix, inner_sub_right,
      show ⟪q, matApply sys.J q⟫_ℝ = 0 by
        rw [real_inner_comm]; exact inner_matApply_skew_self sys.skew_J q,
      show ⟪q, matApply sys.B u⟫_ℝ = ⟪ks.reducedOutput x₁ u, u⟫_ℝ by
        rw [inner_matApply_right, ← ks.output_recon, sys.output_def, matApply_mul],
      ks.powerImbalance_def, ks.reducedDissipation_def]
    change 0 - ⟪q, matApply sys.R q⟫_ℝ + ⟪ks.reducedOutput x₁ u, u⟫_ℝ =
      -(-⟪ks.reducedOutput x₁ u, u⟫_ℝ + ⟪q, matApply sys.R q⟫_ℝ); ring
  rw [← hq_lhs, hq_rhs]

/-- **Remark 2.4 (`rem:adjoint-at-exact`, local residual)**:
At an exact primal `H¹` solution of `E₁₁ x₁' + S x₁ = B_red u`, every `𝒢_i(x₁)` vanishes. -/
theorem localReducedResidual_eq_zero_of_exact {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) {u : ℝ → StateVec m} {x₁ x₁' : ℝ → StateVec r} (hx : IsH1On 0 T x₁ x₁')
    (hode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      matApply ks.E₁₁ (x₁' t) + matApply ks.S (x₁ t) = matApply ks.B_red (u t)) (i : Fin N) :
    ks.localReducedResidual G u x₁ i = 0 := by
  let a := G.nodes i.castSucc; let b := G.nodes i.succ; have hab := G.node_le_succ i
  have hibp := IsH1On.integral_inner_add_integral_inner hab ks.E₁₁
    (hx.mono G.T_nonneg (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ))
    (hx.mono G.T_nonneg (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ))
  have hEt : ks.E₁₁ᵀ = ks.E₁₁ := ks.posDef_E₁₁.isHermitian.eq
  simp_rw [show ∀ t, ⟪matApply ks.E₁₁ (x₁ t), x₁' t⟫_ℝ = ⟪matApply ks.E₁₁ (x₁' t), x₁ t⟫_ℝ from
    fun t => by rw [inner_matApply_left, hEt, real_inner_comm]] at hibp
  have hH_diff : ks.toReduced.reducedH (x₁ b) - ks.toReduced.reducedH (x₁ a) =
      ∫ t in a..b, ⟪matApply ks.E₁₁ (x₁' t), x₁ t⟫_ℝ := by
    rw [ReducedPHSystem.reducedH_def, ReducedPHSystem.reducedH_def, ks.toReduced_E₁₁,
      energyNormSq_def, energyNormSq_def]; linarith
  have hg_int : ∫ t in a..b, ks.powerImbalance (u t) (x₁ t) =
      -(∫ t in a..b, ⟪matApply ks.E₁₁ (x₁' t), x₁ t⟫_ℝ) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc)
      (G.node_le_T i.succ)) le_rfl) hode] with t ht
    rw [eq_sub_of_add_eq ht, inner_B_red_sub_S_eq_neg_powerImbalance, neg_neg]
  rw [ks.localReducedResidual_def]
  change (∫ t in a..b, ks.powerImbalance (u t) (x₁ t)) +
      ks.toReduced.reducedH (x₁ b) - ks.toReduced.reducedH (x₁ a) = 0; linarith

/-- **Remark 2.4 (`rem:adjoint-at-exact`, QoI)**: at an exact primal solution, `𝒥(x₁) = 0`. -/
theorem reducedQoI_eq_zero_of_exact {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) {u : ℝ → StateVec m} {x₁ x₁' : ℝ → StateVec r} (hx : IsH1On 0 T x₁ x₁')
    (hode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      matApply ks.E₁₁ (x₁' t) + matApply ks.S (x₁ t) = matApply ks.B_red (u t)) :
    ks.reducedQoI G u x₁ = 0 := by
  rw [ks.reducedQoI_def]; exact Finset.sum_eq_zero fun i _ => by
    rw [localReducedResidual_eq_zero_of_exact ks G hx hode i, zero_pow two_ne_zero]

/-- **Remark 2.4 (`rem:adjoint-at-exact`, Gâteaux derivative)**: `𝒥'(x₁)(v) = 0` for all `v`. -/
theorem dReducedQoI_eq_zero_of_exact {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) {u : ℝ → StateVec m} {x₁ x₁' : ℝ → StateVec r} (hx : IsH1On 0 T x₁ x₁')
    (hode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      matApply ks.E₁₁ (x₁' t) + matApply ks.S (x₁ t) = matApply ks.B_red (u t))
    (v : ℝ → StateVec r) : dReducedQoI ks G u x₁ v = 0 := by
  rw [dReducedQoI_def, Finset.sum_eq_zero fun i _ => by
    rw [localReducedResidual_eq_zero_of_exact ks G hx hode i, zero_mul], mul_zero]

/-! ### 6. Lemma 2.5 (`lem:adjoint-strong`, Eqs. (20)–(21)) & Existence/Uniqueness -/

/-- Distributed adjoint forcing `f_z(t) = 2 𝒢_i(x₁) ∇_{x₁} g(t, x₁(t))` (Eq. (21a)). -/
noncomputable def adjointForcing {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) (i : Fin N) (t : ℝ) :
    StateVec r :=
  (2 * ks.localReducedResidual G u x₁ i) • ks.gradPowerImbalance (u t) (x₁ t)
theorem adjointForcing_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) (i : Fin N) (t : ℝ) :
    adjointForcing ks G u x₁ i t =
      (2 * ks.localReducedResidual G u x₁ i) • ks.gradPowerImbalance (u t) (x₁ t) := by rfl

/-- Interior-node adjoint jump `j_z(t_{i+1}) = 2 (𝒢_{i+1} - 𝒢_i) E₁₁ x₁(t_{i+1})` (Eq. (21b)). -/
noncomputable def adjointJump {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) (i : ℕ) (hi : i + 1 < N) :
    StateVec r :=
  (2 * (ks.localReducedResidual G u x₁ ⟨i + 1, hi⟩ -
      ks.localReducedResidual G u x₁ ⟨i, Nat.lt_of_succ_lt hi⟩)) •
    matApply ks.E₁₁ (x₁ (G.nodes ⟨i + 1, Nat.lt_succ_of_lt hi⟩))
theorem adjointJump_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) (i : ℕ) (hi : i + 1 < N) :
    adjointJump ks G u x₁ i hi =
      (2 * (ks.localReducedResidual G u x₁ ⟨i + 1, hi⟩ -
          ks.localReducedResidual G u x₁ ⟨i, Nat.lt_of_succ_lt hi⟩)) •
        matApply ks.E₁₁ (x₁ (G.nodes ⟨i + 1, Nat.lt_succ_of_lt hi⟩)) := by rfl

/-- Terminal adjoint datum `b_z(T) = 2 𝒢_{N-1}(x₁) E₁₁ x₁(T)` (Eq. (21c)). -/
noncomputable def adjointTerminal {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) : StateVec r :=
  (2 * ks.localReducedResidual G u x₁ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) • matApply ks.E₁₁ (x₁ T)
theorem adjointTerminal_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (hN : 0 < N) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) :
    adjointTerminal ks G hN u x₁ =
      (2 * ks.localReducedResidual G u x₁ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) •
        matApply ks.E₁₁ (x₁ T) := by rfl

/-- Strong form of the backward-in-time adjoint system (Eqs. (20a)–(20c), `eq:adjoint-strong`). -/
def IsStrongAdjointSol {sys : LinearPHDAE n m r} (ks : KernelSplitting sys) (G : TimeGrid N T)
    (hN : 0 < N) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) (z : BrokenH1 G r) : Prop :=
  (∀ i : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ))),
      -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t) =
        adjointForcing ks G u x₁ i t) ∧
  (∀ (i : ℕ) (hi : i + 1 < N), matApply ks.E₁₁ (z.jump i hi) = adjointJump ks G u x₁ i hi) ∧
  matApply ks.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = adjointTerminal ks G hN u x₁
theorem isStrongAdjointSol_def {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) (z : BrokenH1 G r) :
    IsStrongAdjointSol ks G hN u x₁ z =
      ((∀ i : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ))),
          -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t) =
            adjointForcing ks G u x₁ i t) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), matApply ks.E₁₁ (z.jump i hi) = adjointJump ks G u x₁ i hi) ∧
      matApply ks.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) =
        adjointTerminal ks G hN u x₁) := by rfl
theorem isStrongAdjointSol_iff {sys : LinearPHDAE n m r} {ks : KernelSplitting sys}
    {G : TimeGrid N T} {hN : 0 < N} {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r} {z : BrokenH1 G r} :
    IsStrongAdjointSol ks G hN u x₁ z ↔
      (∀ i : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ))),
          -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t) =
            adjointForcing ks G u x₁ i t) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), matApply ks.E₁₁ (z.jump i hi) = adjointJump ks G u x₁ i hi) ∧
      matApply ks.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) =
        adjointTerminal ks G hN u x₁ := by rfl

/-- **Remark 2.4 (`z = 0` solves the adjoint at an exact primal solution)**:
both the strong adjoint system and the weak adjoint equation are solved by `z = 0`. -/
theorem zero_solves_adjoint_of_exact {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) {u : ℝ → StateVec m} {x₁ x₁' : ℝ → StateVec r}
    (hx : IsH1On 0 T x₁ x₁')
    (hode : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      matApply ks.E₁₁ (x₁' t) + matApply ks.S (x₁ t) = matApply ks.B_red (u t)) :
    let z₀ : BrokenH1 G r := BrokenH1.ofDiscrete G 0
    IsStrongAdjointSol ks G hN u x₁ z₀ ∧
      ∀ (φ φ' : ℝ → StateVec r) (hφ : IsH1On 0 T φ φ'),
        brokenBilinearForm ks.toReduced G (BrokenH1.ofH1 G hφ) z₀ = dReducedQoI ks G u x₁ φ := by
  have hG0 := localReducedResidual_eq_zero_of_exact ks G hx hode
  refine ⟨⟨fun i => Filter.Eventually.of_forall fun _ => by simp [adjointForcing_def, hG0 i],
    fun _ _ => by simp [BrokenH1.jump_def, adjointJump_def, hG0],
    by simp [adjointTerminal_def, hG0]⟩, fun φ _ _ => ?_⟩
  rw [brokenBilinearForm_def, dReducedQoI_eq_zero_of_exact ks G hx hode φ]; simp

/-- **Integration by parts for the broken bilinear form** (Eq. (22), `eq:adjoint-LHS-expanded`). -/
theorem brokenBilinearForm_ibp (red : ReducedPHSystem r) (G : TimeGrid N T) (hN : 0 < N)
    {φ φ' : ℝ → StateVec r} (hφ : IsH1On 0 T φ φ') (z : BrokenH1 G r) :
    brokenBilinearForm red G (BrokenH1.ofH1 G hφ) z =
      (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ⟪φ t, -matApply red.E₁₁ (z.deriv i t) + matApply red.Sᵀ (z.piece i t)⟫_ℝ) +
      ⟪φ T, matApply red.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⟫_ℝ -
      ⟪φ 0, matApply red.E₁₁ (z.rightLim ⟨0, hN⟩)⟫_ℝ -
      ∑ i : Fin (N - 1),
        ⟪φ (G.nodes ⟨i.val + 1, by omega⟩), matApply red.E₁₁ (z.jump i.val (by omega))⟫_ℝ := by
  have hEt : red.E₁₁ᵀ = red.E₁₁ := red.posDef_E₁₁.isHermitian.eq
  have hterm : ∀ i : Fin N,
      ∫ t in G.nodes i.castSucc..G.nodes i.succ,
          ⟪matApply red.E₁₁ (φ' t) + matApply red.S (φ t), z.piece i t⟫_ℝ =
        (∫ t in G.nodes i.castSucc..G.nodes i.succ,
            ⟪φ t, -matApply red.E₁₁ (z.deriv i t) + matApply red.Sᵀ (z.piece i t)⟫_ℝ) +
        (⟪φ (G.nodes i.succ), matApply red.E₁₁ (z.leftLim i)⟫_ℝ -
          ⟪φ (G.nodes i.castSucc), matApply red.E₁₁ (z.rightLim i)⟫_ℝ) := fun i => by
    let a := G.nodes i.castSucc; let b := G.nodes i.succ; have hab := G.node_le_succ i
    have hφ_i := hφ.mono G.T_nonneg (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)
    have hz_i := z.h1 i
    have hibp := IsH1On.integral_inner_add_integral_inner hab red.E₁₁ hφ_i hz_i
    have hL : ∫ t in a..b, ⟪matApply red.E₁₁ (φ' t) + matApply red.S (φ t), z.piece i t⟫_ℝ =
        (∫ t in a..b, ⟪matApply red.E₁₁ (φ' t), z.piece i t⟫_ℝ) +
          ∫ t in a..b, ⟪matApply red.S (φ t), z.piece i t⟫_ℝ := by
      simp_rw [inner_add_left]
      exact intervalIntegral.integral_add
        (intervalIntegrable_inner_of_memLp hab
          (memLp_matApply' red.E₁₁ (isH1On_def _ _ _ _ ▸ hφ_i).1) (hz_i.memLp hab))
        (intervalIntegrable_inner_of_memLp hab (memLp_matApply' red.S (hφ_i.memLp hab))
          (hz_i.memLp hab))
    have hR : ∫ t in a..b,
          ⟪φ t, -matApply red.E₁₁ (z.deriv i t) + matApply red.Sᵀ (z.piece i t)⟫_ℝ =
        -(∫ t in a..b, ⟪matApply red.E₁₁ (φ t), z.deriv i t⟫_ℝ) +
          ∫ t in a..b, ⟪matApply red.S (φ t), z.piece i t⟫_ℝ := by
      simp_rw [inner_add_right]
      rw [intervalIntegral.integral_add
        (by
          simpa only [Pi.neg_apply] using intervalIntegrable_inner_of_memLp hab (hφ_i.memLp hab)
            (memLp_matApply' red.E₁₁ (isH1On_def _ _ _ _ ▸ hz_i).1).neg)
        (intervalIntegrable_inner_of_memLp hab (hφ_i.memLp hab)
          (memLp_matApply' red.Sᵀ (hz_i.memLp hab)))]
      congr 1
      · rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [inner_neg_right, inner_matApply_left, hEt]
      · exact intervalIntegral.integral_congr fun t _ => (inner_matApply_left _ _ _).symm
    rw [show ⟪matApply red.E₁₁ (φ b), z.piece i b⟫_ℝ = ⟪φ b, matApply red.E₁₁ (z.leftLim i)⟫_ℝ by
        rw [z.leftLim_def, inner_matApply_left, hEt],
      show ⟪matApply red.E₁₁ (φ a), z.piece i a⟫_ℝ = ⟪φ a, matApply red.E₁₁ (z.rightLim i)⟫_ℝ by
        rw [z.rightLim_def, inner_matApply_left, hEt]] at hibp
    change ∫ t in a..b, ⟪matApply red.E₁₁ (φ' t) + matApply red.S (φ t), z.piece i t⟫_ℝ = _
    rw [hL, hR]
    change _ = -(∫ t in a..b, ⟪matApply red.E₁₁ (φ t), z.deriv i t⟫_ℝ) +
        (∫ t in a..b, ⟪matApply red.S (φ t), z.piece i t⟫_ℝ) +
        (⟪φ b, matApply red.E₁₁ (z.leftLim i)⟫_ℝ - ⟪φ a, matApply red.E₁₁ (z.rightLim i)⟫_ℝ)
    linarith
  rw [brokenBilinearForm_def]; simp only [BrokenH1.ofH1_piece, BrokenH1.ofH1_deriv]
  have hsum : (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪matApply red.E₁₁ (φ' t) + matApply red.S (φ t), z.piece i t⟫_ℝ) =
      (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
        ⟪φ t, -matApply red.E₁₁ (z.deriv i t) + matApply red.Sᵀ (z.piece i t)⟫_ℝ) +
      ((∑ i : Fin N, ⟪φ (G.nodes i.succ), matApply red.E₁₁ (z.leftLim i)⟫_ℝ) -
        ∑ i : Fin N, ⟪φ (G.nodes i.castSucc), matApply red.E₁₁ (z.rightLim i)⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hbd_L : ∑ i : Fin N, ⟪φ (G.nodes i.succ), matApply red.E₁₁ (z.leftLim i)⟫_ℝ =
      (∑ i : Fin (N - 1),
          ⟪φ (G.nodes ⟨i.val + 1, by omega⟩), matApply red.E₁₁ (z.leftLim ⟨i.val, by omega⟩)⟫_ℝ) +
        ⟪φ T, matApply red.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⟫_ℝ := by
    rcases N with _ | M
    · omega
    · rw [Fin.sum_univ_castSucc, show G.nodes (Fin.last M).succ = T from G.node_last]; rfl
  have hbd_R : ∑ i : Fin N, ⟪φ (G.nodes i.castSucc), matApply red.E₁₁ (z.rightLim i)⟫_ℝ =
      ⟪φ 0, matApply red.E₁₁ (z.rightLim ⟨0, hN⟩)⟫_ℝ +
        ∑ i : Fin (N - 1), ⟪φ (G.nodes ⟨i.val + 1, by omega⟩),
          matApply red.E₁₁ (z.rightLim ⟨i.val + 1, by omega⟩)⟫_ℝ := by
    rcases N with _ | M
    · omega
    · rw [Fin.sum_univ_succ, show G.nodes (0 : Fin (M + 1)).castSucc = 0 from G.node_zero]; rfl
  have hjumps :
      (∑ i : Fin (N - 1),
          ⟪φ (G.nodes ⟨i.val + 1, by omega⟩), matApply red.E₁₁ (z.leftLim ⟨i.val, by omega⟩)⟫_ℝ) -
      (∑ i : Fin (N - 1), ⟪φ (G.nodes ⟨i.val + 1, by omega⟩),
          matApply red.E₁₁ (z.rightLim ⟨i.val + 1, by omega⟩)⟫_ℝ) =
      -(∑ i : Fin (N - 1), ⟪φ (G.nodes ⟨i.val + 1, by omega⟩),
          matApply red.E₁₁ (z.jump i.val (by omega))⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [z.jump_def, matApply_sub, inner_sub_right]; ring
  rw [hsum, hbd_L, hbd_R]; linarith

/-! #### Private Test-Function Helpers for Lemma 2.5 -/

private lemma isH1On_of_supported_deriv {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    {φ φ' : ℝ → StateVec r} (hmem : MemLp φ' 2 (volume.restrict (Set.Ioc 0 T)))
    (hφ_left : ∀ t ≤ a, φ t = 0) (hφ'_left : ∀ t < a, φ' t = 0)
    (hmid : ∀ c, a ≤ c → c ≤ b → ∫ s in a..c, φ' s = φ c)
    (hφ_right : ∀ t ≥ b, φ t = φ b) (hφ'_right : ∀ t > b, φ' t = 0) : IsH1On 0 T φ φ' := by
  have hint_all : IntervalIntegrable φ' volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans (hab.le.trans hb))).mpr
      (hmem.integrable one_le_two)
  have hint_L : ∀ c, 0 ≤ c → c ≤ a → ∫ s in (0 : ℝ)..c, φ' s = 0 := fun c h0c hca => by
    rw [intervalIntegral.integral_of_le h0c]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume ({s : ℝ | ¬s ≠ a}) = 0))] with s hs hsa
    exact hφ'_left s (lt_of_le_of_ne (hs.2.trans hca) hsa)
  have hint_R : ∀ c, b ≤ c → ∫ s in b..c, φ' s = 0 := fun c hbc => by
    rw [intervalIntegral.integral_of_le hbc]; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hφ'_right s hs.1
  rw [isH1On_def]; refine ⟨hmem, fun t ht => ?_⟩; rw [hφ_left 0 ha, zero_add]
  have hsubI : ∀ x y, 0 ≤ x → x ≤ T → 0 ≤ y → y ≤ T → IntervalIntegrable φ' volume x y :=
    fun x y hx1 hx2 hy1 hy2 => hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le hx1 hx2) (Set.mem_uIcc_of_le hy1 hy2))
  by_cases hta : t ≤ a
  · rw [hint_L t ht.1 hta, hφ_left t hta]
  · push Not at hta
    have h0a := hsubI 0 a le_rfl (ha.trans (hab.le.trans hb)) ha (hab.le.trans hb)
    by_cases htb : t ≤ b
    · rw [← intervalIntegral.integral_add_adjacent_intervals h0a
          (hsubI a t ha (hab.le.trans hb) ht.1 ht.2),
        hint_L a ha le_rfl, zero_add, hmid t hta.le htb]
    · push Not at htb
      have hab' := hsubI a b ha (hab.le.trans hb) (ha.trans hab.le) hb
      rw [← intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab')
          (hsubI b t (ha.trans hab.le) hb ht.1 ht.2),
        ← intervalIntegral.integral_add_adjacent_intervals h0a hab', hint_L a ha le_rfl,
        hmid b hab.le le_rfl, hint_R t htb.le, zero_add, add_zero, hφ_right t htb.le]

private lemma isH1On_sinBump {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (k : ℕ)
    (v : StateVec r) :
    IsH1On 0 T
      (fun t => if t ∈ Set.Icc a b then Real.sin (k * Real.pi * (t - a) / (b - a)) • v else 0)
      (fun t => if t ∈ Set.Icc a b then
        (k * Real.pi / (b - a) * Real.cos (k * Real.pi * (t - a) / (b - a))) • v else 0) := by
  let ω : ℝ := k * Real.pi / (b - a); let f : ℝ → ℝ := fun t => Real.sin (ω * (t - a))
  let f' : ℝ → ℝ := fun t => ω * Real.cos (ω * (t - a))
  have harg : ∀ t : ℝ, (k : ℝ) * Real.pi * (t - a) / (b - a) = ω * (t - a) := fun _ => by
    dsimp only [ω]; ring
  have hfb : f b = 0 := by
    simp only [f, ω, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; exact Real.sin_nat_mul_pi k
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    simpa [f, f', mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul ω).sin
  have hf'_cont : Continuous (fun t => f' t • v) := by fun_prop
  have hmem : MemLp (fun t => if t ∈ Set.Icc a b then
      (k * Real.pi / (b - a) * Real.cos (k * Real.pi * (t - a) / (b - a))) • v else 0)
      2 (volume.restrict (Set.Ioc 0 T)) := by
    refine MemLp.of_bound
      ((hf'_cont.aestronglyMeasurable.indicator (measurableSet_Icc (a := a) (b := b))).congr
        (Filter.Eventually.of_forall fun t => by
          dsimp only [Set.indicator, f']; split_ifs <;> simp [ω, harg]))
      (|ω| * ‖v‖) (Filter.Eventually.of_forall fun t => ?_)
    split_ifs
    · rw [harg, norm_smul, Real.norm_eq_abs, abs_mul]
      calc |ω| * |Real.cos (ω * (t - a))| * ‖v‖ ≤ |ω| * 1 * ‖v‖ := by
              gcongr; exact Real.abs_cos_le_one _
        _ = |ω| * ‖v‖ := by ring
    · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine isH1On_of_supported_deriv ha hab hb hmem (fun t ht => ?_)
    (fun t ht => by simp [not_le.mpr ht]) (fun c hac hcb => ?_) (fun t ht => ?_)
    (fun t ht => by simp [show t ∉ Set.Icc a b from fun h => not_lt_of_ge h.2 ht])
  · split_ifs with hm; · rw [le_antisymm ht hm.1]; simp
    · rfl
  · rw [intervalIntegral.integral_congr (g := fun s => f' s • v) fun s hs => by
        rw [Set.uIcc_of_le hac] at hs; simp [hs.1, hs.2.trans hcb, f', ω, harg],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f s • v)
        (fun s _ => (hf_deriv s).smul_const v) (hf'_cont.intervalIntegrable a c)]
    simp [f, harg, hac, hcb]
  · rw [show (if b ∈ Set.Icc a b then Real.sin (↑k * Real.pi * (b - a) / (b - a)) • v else 0) = 0
        by simp [hab.le, harg, show Real.sin (ω * (b - a)) = 0 from hfb]]
    split_ifs with hm
    · rw [le_antisymm hm.2 ht, harg]; simp [show Real.sin (ω * (b - a)) = 0 from hfb]
    · rfl

private noncomputable def rampFn (a b t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t ≤ b then (t - a) / (b - a) else 1
private noncomputable def rampDeriv (a b t : ℝ) : ℝ :=
  if a < t ∧ t ≤ b then (b - a)⁻¹ else 0

private lemma isH1On_ramp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (v : StateVec r) :
    IsH1On 0 T (fun t => rampFn a b t • v) (fun t => rampDeriv a b t • v) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmem : MemLp (fun t => rampDeriv a b t • v) 2 (volume.restrict (Set.Ioc 0 T)) := by
    refine MemLp.of_bound
      (((continuous_const : Continuous fun _ : ℝ => (b - a)⁻¹ • v).aestronglyMeasurable.indicator
        (measurableSet_Ioc (a := a) (b := b))).congr
        (Filter.Eventually.of_forall fun t => by simp [rampDeriv, Set.indicator, Set.mem_Ioc]))
      ((b - a)⁻¹ * ‖v‖) (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [rampDeriv]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hba_pos)]
    · rw [zero_smul, norm_zero]; positivity
  refine isH1On_of_supported_deriv ha hab hb hmem (fun t ht => by simp [rampFn, ht])
    (fun t ht => by simp [rampDeriv, not_lt_of_gt ht]) (fun c hac hcb => ?_) (fun t ht => ?_)
    (fun t ht => by simp [rampDeriv, not_le.mpr ht])
  · rw [intervalIntegral.integral_of_le hac,
      setIntegral_congr_fun (g := fun _ => (b - a)⁻¹ • v) measurableSet_Ioc fun s hs => by
        simp [rampDeriv, hs.1, hs.2.trans hcb],
      setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hac), smul_smul]
    by_cases hca : c ≤ a
    · rw [le_antisymm hca hac]; simp [rampFn]
    · simp [rampFn, hca, hcb, div_eq_mul_inv]
  · rcases eq_or_lt_of_le ht with rfl | hgt
    · rfl
    · simp [rampFn, not_le.mpr (hab.trans hgt), not_le.mpr hgt, not_le.mpr hab,
        div_self hba_pos.ne']

/-- **Lemma 2.5 (`lem:adjoint-strong`, weak-strong equivalence on `X₀`)**:
For `0 < N`, `u ∈ L²(0, T; ℝᵐ)`, and `x₁ ∈ L²(0, T; ℝʳ)`, `z ∈ BrokenH1 G r` satisfies the weak
adjoint equation for all `φ ∈ X₀` (`IsH1On 0 T φ φ'` with `φ 0 = 0`) iff `IsStrongAdjointSol`. -/
theorem lemma_adjoint_strong_iff {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc 0 T))) (z : BrokenH1 G r) :
    (∀ (φ φ' : ℝ → StateVec r) (hφ : IsH1On 0 T φ φ'), φ 0 = 0 →
        brokenBilinearForm ks.toReduced G (BrokenH1.ofH1 G hφ) z = dReducedQoI ks G u x₁ φ) ↔
      IsStrongAdjointSol ks G hN u x₁ z := by
  let R : Fin N → ℝ → StateVec r := fun i t =>
    -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t) - adjointForcing ks G u x₁ i t
  let J : Fin (N - 1) → StateVec r := fun j =>
    matApply ks.E₁₁ (z.jump j.val (by omega)) - adjointJump ks G u x₁ j.val (by omega)
  let B : StateVec r :=
    matApply ks.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) - adjointTerminal ks G hN u x₁
  have hdiff : ∀ (φ φ' : ℝ → StateVec r) (hφ : IsH1On 0 T φ φ'), φ 0 = 0 →
      brokenBilinearForm ks.toReduced G (BrokenH1.ofH1 G hφ) z - dReducedQoI ks G u x₁ φ =
        (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪φ t, R i t⟫_ℝ) +
          ⟪φ T, B⟫_ℝ - ∑ j : Fin (N - 1), ⟪φ (G.nodes ⟨j.val + 1, by omega⟩), J j⟫_ℝ :=
    fun φ φ' hφ hφ0 => by
    rw [brokenBilinearForm_ibp ks.toReduced G hN hφ z, dReducedQoI_expanded ks G hN u x₁ φ,
      ks.toReduced_E₁₁, ks.toReduced_S, hφ0, inner_zero_left, inner_zero_right, mul_zero,
      sub_zero, sub_zero]
    have hdist :
        (∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ,
            ⟪φ t, -matApply ks.E₁₁ (z.deriv i t) + matApply ks.Sᵀ (z.piece i t)⟫_ℝ) -
        (∑ i : Fin N, 2 * ks.localReducedResidual G u x₁ i *
            ∫ t in G.nodes i.castSucc..G.nodes i.succ,
              ⟪ks.gradPowerImbalance (u t) (x₁ t), φ t⟫_ℝ) =
        ∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪φ t, R i t⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      have hab := G.node_le_succ i
      have hsub := Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc) (G.node_le_T i.succ)
      have hφ_i := (hφ.mono G.T_nonneg (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ)).memLp
        hab
      rw [show 2 * ks.localReducedResidual G u x₁ i *
            ∫ t in G.nodes i.castSucc..G.nodes i.succ,
              ⟪ks.gradPowerImbalance (u t) (x₁ t), φ t⟫_ℝ =
          ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪φ t, adjointForcing ks G u x₁ i t⟫_ℝ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t _ => by
            rw [adjointForcing_def, inner_smul_right, real_inner_comm],
        ← intervalIntegral.integral_sub
          (by
            simpa only [Pi.add_apply, Pi.neg_apply] using intervalIntegrable_inner_of_memLp hab
              hφ_i ((memLp_matApply' ks.E₁₁ (isH1On_def _ _ _ _ ▸ z.h1 i).1).neg.add
                (memLp_matApply' ks.Sᵀ ((z.h1 i).memLp hab))))
          (by
            simpa only [adjointForcing_def, Pi.smul_apply] using
              intervalIntegrable_inner_of_memLp hab hφ_i ((memLp_gradPowerImbalance ks
                (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
                (hx₁.mono_measure (Measure.restrict_mono hsub le_rfl))).const_smul _))]
      exact intervalIntegral.integral_congr fun t _ => by simp [R, inner_sub_right]
    have hB_eq : ⟪φ T, matApply ks.E₁₁ (z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⟫_ℝ -
        2 * ks.localReducedResidual G u x₁ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ *
          ⟪matApply ks.E₁₁ (x₁ T), φ T⟫_ℝ = ⟪φ T, B⟫_ℝ := by
      dsimp only [B]; rw [adjointTerminal_def, inner_sub_right, inner_smul_right,
        real_inner_comm (φ T)]
    have hJ_eq :
        (∑ j : Fin (N - 1), ⟪φ (G.nodes ⟨j.val + 1, by omega⟩),
            matApply ks.E₁₁ (z.jump j.val (by omega))⟫_ℝ) +
        (∑ j : Fin (N - 1), 2 * (ks.localReducedResidual G u x₁ ⟨j.val, by omega⟩ -
              ks.localReducedResidual G u x₁ ⟨j.val + 1, by omega⟩) *
            ⟪matApply ks.E₁₁ (x₁ (G.nodes ⟨j.val + 1, by omega⟩)),
              φ (G.nodes ⟨j.val + 1, by omega⟩)⟫_ℝ) =
        ∑ j : Fin (N - 1), ⟪φ (G.nodes ⟨j.val + 1, by omega⟩), J j⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp only [J]; rw [adjointJump_def, inner_sub_right, inner_smul_right,
          real_inner_comm (φ _)]; ring
    linarith
  constructor
  · intro hweak
    have hR0 : ∀ i : Fin N,
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (G.nodes i.castSucc) (G.nodes i.succ))), R i t = 0 :=
      fun i => by
      let a := G.nodes i.castSucc; let b := G.nodes i.succ
      have hab : a < b := G.strictMono i.castSucc_lt_succ
      have hsub := Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc) (G.node_le_T i.succ)
      have hR_lp : MemLp (R i) 2 (volume.restrict (Set.Ioc a b)) := by
        rw [show R i = ((fun t => -matApply ks.E₁₁ (z.deriv i t)) +
            fun t => matApply ks.Sᵀ (z.piece i t)) -
            (2 * ks.localReducedResidual G u x₁ i) •
              fun t => ks.gradPowerImbalance (u t) (x₁ t) by ext t j; simp [R, adjointForcing_def]]
        exact ((memLp_matApply' ks.E₁₁ (isH1On_def _ _ _ _ ▸ z.h1 i).1).neg.add
          (memLp_matApply' ks.Sᵀ ((z.h1 i).memLp hab.le))).sub
            ((memLp_gradPowerImbalance ks (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
              (hx₁.mono_measure (Measure.restrict_mono hsub le_rfl))).const_smul _)
      have hcoord : ∀ c : Fin r, (fun t => R i t c) =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
        fun c => by
        let ec : StateVec r := EuclideanSpace.single c (1 : ℝ)
        refine TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
          (by rw [show (fun t => R i t c) = fun t => (innerSL ℝ ec) (R i t) by
                ext t; simp [ec, EuclideanSpace.inner_single_left]]
              exact ((innerSL ℝ ec).comp_memLp' hR_lp).integrable one_le_two) fun k _ => ?_
        let φ : ℝ → StateVec r := fun t =>
          if t ∈ Set.Icc a b then Real.sin (k * Real.pi * (t - a) / (b - a)) • ec else 0
        have hφ := isH1On_sinBump (G.node_nonneg i.castSucc) hab (G.node_le_T i.succ) k ec
        have hφ_node : ∀ p : Fin (N + 1), φ (G.nodes p) = 0 := fun p => by
          dsimp only [φ]; split_ifs with hm
          · rcases (by change p.val ≤ i.val ∨ i.val + 1 ≤ p.val; omega :
                p ≤ i.castSucc ∨ i.succ ≤ p) with hle | hge
            · rw [le_antisymm (G.strictMono.monotone hle) hm.1]; dsimp only [a]; simp
            · rw [le_antisymm hm.2 (G.strictMono.monotone hge),
                mul_div_cancel_right₀ _ (sub_pos.mpr hab).ne', Real.sin_nat_mul_pi, zero_smul]
          · rfl
        have hφ0 : φ 0 = 0 := by rw [← G.node_zero]; exact hφ_node 0
        have hzero := hdiff φ _ hφ hφ0
        rw [hweak φ _ hφ hφ0, sub_self, show φ T = 0 by rw [← G.node_last]; exact hφ_node _,
          inner_zero_left, add_zero,
          show ∑ j : Fin (N - 1), ⟪φ (G.nodes ⟨j.val + 1, by omega⟩), J j⟫_ℝ = 0 from
            Finset.sum_eq_zero fun j _ => by rw [hφ_node, inner_zero_left], sub_zero] at hzero
        have hsum_single :
            ∑ l : Fin N, ∫ t in G.nodes l.castSucc..G.nodes l.succ, ⟪φ t, R l t⟫_ℝ =
              ∫ t in a..b, ⟪φ t, R i t⟫_ℝ := by
          refine Finset.sum_eq_single i (fun l _ hli => ?_) fun hi => (hi (Finset.mem_univ i)).elim
          rw [intervalIntegral.integral_of_le (G.node_le_succ l)]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hφt : φ t = 0 := by
            dsimp only [φ]; split_ifs with hm
            · rcases lt_or_gt_of_ne hli with hlt | hgt
              · have hle : G.nodes l.succ ≤ a :=
                  G.strictMono.monotone (show l.succ ≤ i.castSucc from Nat.succ_le_of_lt hlt)
                rw [le_antisymm (ht.2.trans hle) hm.1]; simp
              · have hge : b ≤ G.nodes l.castSucc :=
                  G.strictMono.monotone (show i.succ ≤ l.castSucc from Nat.succ_le_of_lt hgt)
                linarith [ht.1, hm.2]
            · rfl
          simp [hφt]
        rw [hsum_single, intervalIntegral.integral_congr
          (g := fun t => R i t c * Real.sin (k * Real.pi * (t - a) / (b - a))) fun t ht => by
            rw [Set.uIcc_of_le hab.le] at ht
            simp only [φ, ht, ↓reduceIte, inner_smul_left, conj_trivial, ec,
              EuclideanSpace.inner_single_left, one_mul, mul_comm]] at hzero
        exact hzero.symm
      filter_upwards [ae_all_iff.mpr hcoord] with t ht; ext c; exact ht c
    have hbd_only : ∀ (φ φ' : ℝ → StateVec r) (hφ : IsH1On 0 T φ φ'), φ 0 = 0 →
        ⟪φ T, B⟫_ℝ - ∑ j : Fin (N - 1), ⟪φ (G.nodes ⟨j.val + 1, by omega⟩), J j⟫_ℝ = 0 :=
      fun φ φ' hφ hφ0 => by
      have h0 := hdiff φ φ' hφ hφ0; rw [hweak φ φ' hφ hφ0, sub_self] at h0
      have hsum0 : ∑ i : Fin N, ∫ t in G.nodes i.castSucc..G.nodes i.succ, ⟪φ t, R i t⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [intervalIntegral.integral_of_le (G.node_le_succ i)]
          refine integral_eq_zero_of_ae ?_; filter_upwards [hR0 i] with t ht; simp [ht]
      linarith
    have hB0 : B = 0 := by
      let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      have hlt : G.nodes last.castSucc < T := (G.strictMono
        (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last, last]; omega)).trans_eq
        G.node_last
      have hval := hbd_only _ _ (isH1On_ramp (G.node_nonneg last.castSucc) hlt le_rfl B)
        (by simp [rampFn, G.node_nonneg last.castSucc])
      rw [show rampFn (G.nodes last.castSucc) T T • B = B by
          simp [rampFn, not_le.mpr hlt, div_self (sub_pos.mpr hlt).ne'],
        Finset.sum_eq_zero fun j _ => by
          have hle : G.nodes ⟨j.val + 1, by omega⟩ ≤ G.nodes last.castSucc :=
            G.strictMono.monotone (by simp only [Fin.le_def, Fin.val_castSucc, last]; omega)
          simp [rampFn, hle], sub_zero, inner_self_eq_zero] at hval; exact hval
    have hJ0 : ∀ j : Fin (N - 1), J j = 0 := fun j => by
      let n0 : Fin (N + 1) := ⟨j.val, by omega⟩; let n1 : Fin (N + 1) := ⟨j.val + 1, by omega⟩
      let n2 : Fin (N + 1) := ⟨j.val + 2, by omega⟩
      have h01 : G.nodes n0 < G.nodes n1 := G.strictMono (by change j.val < j.val + 1; omega)
      have h12 : G.nodes n1 < G.nodes n2 := G.strictMono (by change j.val + 1 < j.val + 2; omega)
      have hval := hbd_only _ _ ((isH1On_ramp (G.node_nonneg n0) h01 (G.node_le_T n1) (J j)).sub
        G.T_nonneg (isH1On_ramp (G.node_nonneg n1) h12 (G.node_le_T n2) (J j)))
        (by simp [rampFn, G.node_nonneg n0, G.node_nonneg n1])
      rw [hB0, inner_zero_right, zero_sub, neg_eq_zero,
        Finset.sum_eq_single j (fun l _ hlj => by
          rcases lt_or_gt_of_ne hlj with hlt | hgt
          · have hle0 : G.nodes ⟨l.val + 1, by omega⟩ ≤ G.nodes n0 :=
              G.strictMono.monotone (by change l.val + 1 ≤ j.val; omega)
            simp [rampFn, hle0, hle0.trans h01.le]
          · have hge2 : G.nodes n2 ≤ G.nodes ⟨l.val + 1, by omega⟩ :=
              G.strictMono.monotone (by change j.val + 2 ≤ l.val + 1; omega)
            have h1 : rampFn (G.nodes n0) (G.nodes n1) (G.nodes ⟨l.val + 1, by omega⟩) = 1 := by
              simp [rampFn, not_le.mpr ((h01.trans h12).trans_le hge2),
                not_le.mpr (h12.trans_le hge2)]
            have h2 : rampFn (G.nodes n1) (G.nodes n2) (G.nodes ⟨l.val + 1, by omega⟩) = 1 := by
              rcases eq_or_lt_of_le hge2 with heq | hlt2
              · simp [rampFn, ← heq, not_le.mpr h12, div_self (sub_pos.mpr h12).ne']
              · simp [rampFn, not_le.mpr (h12.trans_le hge2), not_le.mpr hlt2]
            rw [h1, h2, sub_self, inner_zero_left])
          fun hj => (hj (Finset.mem_univ j)).elim] at hval
      rw [show rampFn (G.nodes n0) (G.nodes n1) (G.nodes ⟨j.val + 1, by omega⟩) • J j -
            rampFn (G.nodes n1) (G.nodes n2) (G.nodes ⟨j.val + 1, by omega⟩) • J j = J j by
          change rampFn (G.nodes n0) (G.nodes n1) (G.nodes n1) • J j -
            rampFn (G.nodes n1) (G.nodes n2) (G.nodes n1) • J j = J j
          simp [rampFn, not_le.mpr h01, div_self (sub_pos.mpr h01).ne'],
        inner_self_eq_zero] at hval; exact hval
    rw [isStrongAdjointSol_iff]
    refine ⟨fun i => ?_, fun i hi => sub_eq_zero.mp (hJ0 ⟨i, by omega⟩), sub_eq_zero.mp hB0⟩
    filter_upwards [hR0 i] with t ht; exact sub_eq_zero.mp ht
  · intro hstrong φ φ' hφ hφ0; have h0 := hdiff φ φ' hφ hφ0
    rw [Finset.sum_eq_zero fun i _ => by
        rw [intervalIntegral.integral_of_le (G.node_le_succ i)]
        refine integral_eq_zero_of_ae ?_; filter_upwards [hstrong.1 i] with t ht; simp [R, ht],
      show B = 0 from sub_eq_zero.mpr hstrong.2.2,
      Finset.sum_eq_zero fun j _ => by simp [J, hstrong.2.1 j.val (by omega)],
      inner_zero_right, add_zero, sub_zero] at h0
    exact sub_eq_zero.mp h0

/-! #### Explicit Backward Variation-of-Constants Construction & Uniqueness -/

/-- Adjoint reduced port-Hamiltonian system `(E₁₁, Sᵀ)` (same symmetric part `S̃ ≥ 0`). -/
noncomputable def ReducedPHSystem.adjointSystem (red : ReducedPHSystem r) : ReducedPHSystem r where
  E₁₁ := red.E₁₁; S := red.Sᵀ; posDef_E₁₁ := red.posDef_E₁₁
  posSemidef_symS := by simpa only [symPart_transpose] using red.posSemidef_symS
@[simp] theorem ReducedPHSystem.adjointSystem_E₁₁ (red : ReducedPHSystem r) :
    red.adjointSystem.E₁₁ = red.E₁₁ := by rfl
@[simp] theorem ReducedPHSystem.adjointSystem_S (red : ReducedPHSystem r) :
    red.adjointSystem.S = red.Sᵀ := by rfl

private noncomputable def backwardPiece (red : ReducedPHSystem r) (b : ℝ) (zEnd : StateVec r)
    (f : ℝ → StateVec r) (t : ℝ) : StateVec r :=
  red.adjointSystem.varConstSol zEnd (fun s => f (b - s)) (b - t)

private noncomputable def backwardDeriv (red : ReducedPHSystem r) (b : ℝ) (zEnd : StateVec r)
    (f : ℝ → StateVec r) (t : ℝ) : StateVec r :=
  -red.adjointSystem.varConstDeriv zEnd (fun s => f (b - s)) (b - t)

private lemma memLp_comp_sub_left (b c d : ℝ) {f : ℝ → StateVec r}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc c d))) :
    MemLp (fun s => f (b - s)) 2 (volume.restrict (Set.Ioc (b - d) (b - c))) := by
  have hmeas : Measurable (fun s : ℝ => b - s) := measurable_const.sub measurable_id
  have hpre : (fun s : ℝ => b - s) ⁻¹' Set.Ico c d = Set.Ioc (b - d) (b - c) := by
    ext s; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmap : Measure.map (fun s : ℝ => b - s) (volume.restrict (Set.Ioc (b - d) (b - c))) =
      volume.restrict (Set.Ico c d) := by
    rw [← hpre, ← Measure.restrict_map hmeas measurableSet_Ico,
      (Measure.measurePreserving_sub_left volume b).map_eq]
  exact (show MemLp f 2 (volume.restrict (Set.Ico c d)) by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]).comp_measurePreserving ⟨hmeas, hmap⟩

private lemma backwardPiece_isH1On (red : ReducedPHSystem r) {a b : ℝ} (hab : a ≤ b)
    (zEnd : StateVec r) {f : ℝ → StateVec r} (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) :
    IsH1On a b (backwardPiece red b zEnd f) (backwardDeriv red b zEnd f) := by
  have hw := red.adjointSystem.varConstSol_isH1On (sub_nonneg.mpr hab) zEnd
    (by simpa only [sub_self] using memLp_comp_sub_left b a b hf)
  have hderiv_mem : MemLp (backwardDeriv red b zEnd f) 2 (volume.restrict (Set.Ioc a b)) := by
    have h1 := memLp_comp_sub_left b 0 (b - a) (isH1On_def _ _ _ _ ▸ hw).1
    rw [sub_sub_cancel, sub_zero] at h1; exact h1.neg
  rw [isH1On_def]; refine ⟨hderiv_mem, fun t ht => ?_⟩
  have hsub := hw.sub_eq_integral (sub_nonneg.mpr hab)
    ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩ ⟨sub_nonneg.mpr hab, le_rfl⟩
  rw [show ∫ s in a..t, backwardDeriv red b zEnd f s =
        -(∫ s in (b - t)..(b - a), red.adjointSystem.varConstDeriv zEnd (fun τ => f (b - τ)) s) by
      rw [show (fun s => backwardDeriv red b zEnd f s) =
          fun s => -(red.adjointSystem.varConstDeriv zEnd (fun τ => f (b - τ)) (b - s)) from rfl,
        intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left],
    ← hsub]; dsimp only [backwardPiece]; abel

private lemma backwardPiece_unique_on_Icc (red : ReducedPHSystem r) {a b : ℝ} (hab : a ≤ b)
    {f z₁ z₁' z₂ z₂' : ℝ → StateVec r} (hz₁ : IsH1On a b z₁ z₁') (hz₂ : IsH1On a b z₂ z₂')
    (hode₁ : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      -matApply red.E₁₁ (z₁' t) + matApply red.Sᵀ (z₁ t) = f t)
    (hode₂ : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      -matApply red.E₁₁ (z₂' t) + matApply red.Sᵀ (z₂ t) = f t)
    (hend : z₁ b = z₂ b) : ∀ t ∈ Set.Icc a b, z₁ t = z₂ t := by
  let d : ℝ → StateVec r := fun t => z₁ t - z₂ t; let d' : ℝ → StateVec r := fun t => z₁' t - z₂' t
  have hd : IsH1On a b d d' := hz₁.sub hab hz₂
  have hode_d : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      matApply red.E₁₁ (d' t) = matApply red.Sᵀ (d t) := by
    filter_upwards [hode₁, hode₂] with t h1 h2
    have hsub : (-matApply red.E₁₁ (z₁' t) + matApply red.Sᵀ (z₁ t)) -
        (-matApply red.E₁₁ (z₂' t) + matApply red.Sᵀ (z₂ t)) = 0 := by rw [h1, h2, sub_self]
    exact (sub_eq_zero.mp (by simp only [d, d', matApply_sub]; abel_nf at hsub ⊢; exact hsub)).symm
  intro t ht
  have hibp := IsH1On.integral_inner_add_integral_inner ht.2 red.E₁₁
    (hd.mono hab ht.1 ht.2 le_rfl) (hd.mono hab ht.1 ht.2 le_rfl)
  simp_rw [show ∀ s, ⟪matApply red.E₁₁ (d s), d' s⟫_ℝ = ⟪matApply red.E₁₁ (d' s), d s⟫_ℝ from
    fun s => by rw [inner_matApply_left, show red.E₁₁ᵀ = red.E₁₁ from red.posDef_E₁₁.isHermitian.eq,
      real_inner_comm]] at hibp
  have hint_nn : 0 ≤ ∫ s in t..b, ⟪matApply red.E₁₁ (d' s), d s⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht.2,
      show ∫ s in Set.Ioc t b, ⟪matApply red.E₁₁ (d' s), d s⟫_ℝ =
          ∫ s in Set.Ioc t b, ⟪matApply red.S (d s), d s⟫_ℝ by
        refine integral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht.1) le_rfl)
          hode_d] with s hs; rw [hs, inner_matApply_transpose_self]]
    exact integral_nonneg fun s => red.inner_S_nonneg (d s)
  have henergy : energyNormSq red.E₁₁ (d t) ≤ 0 := by
    rw [energyNormSq_def]
    have h0 : ⟪matApply red.E₁₁ (d b), d b⟫_ℝ = 0 := by
      rw [show d b = 0 from sub_eq_zero.mpr hend, matApply_zero, inner_zero_left]
    linarith
  exact sub_eq_zero.mp (by by_contra hne; linarith [energyNormSq_pos red.posDef_E₁₁ hne])

private noncomputable def adjointEndAux {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) (u : ℝ → StateVec m) (x₁ : ℝ → StateVec r) : ℕ → StateVec r
  | 0 => matApply ks.E₁₁⁻¹ (adjointTerminal ks G hN u x₁)
  | k + 1 =>
    if hk : k + 1 < N then
      let j : ℕ := N - 1 - (k + 1); let nextIdx : Fin N := ⟨j + 1, by omega⟩
      backwardPiece ks.toReduced (G.nodes nextIdx.succ) (adjointEndAux ks G hN u x₁ k)
        (adjointForcing ks G u x₁ nextIdx) (G.nodes nextIdx.castSucc) -
        matApply ks.E₁₁⁻¹ (adjointJump ks G u x₁ j (by omega))
    else 0

/-- **Existence and uniqueness of the strong (and weak) adjoint solution** (Section 2.2):
for `0 < N`, `u ∈ L²(0, T; ℝᵐ)`, and `x₁ ∈ L²(0, T; ℝʳ)`, there exists `z : BrokenH1 G r`
satisfying `IsStrongAdjointSol ks G hN u x₁ z` (and hence the weak adjoint equation on `X₀`),
and any two strong adjoint solutions agree on every closed subinterval `[t_i, t_{i+1}]`. -/
theorem existsUnique_strongAdjointSol {sys : LinearPHDAE n m r} (ks : KernelSplitting sys)
    (G : TimeGrid N T) (hN : 0 < N) {u : ℝ → StateVec m} {x₁ : ℝ → StateVec r}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc 0 T)))
    (hx₁ : MemLp x₁ 2 (volume.restrict (Set.Ioc 0 T))) :
    (∃ z : BrokenH1 G r, IsStrongAdjointSol ks G hN u x₁ z) ∧
      ∀ z₁ z₂ : BrokenH1 G r,
        IsStrongAdjointSol ks G hN u x₁ z₁ → IsStrongAdjointSol ks G hN u x₁ z₂ →
        ∀ (i : Fin N), ∀ t ∈ Set.Icc (G.nodes i.castSucc) (G.nodes i.succ),
          z₁.piece i t = z₂.piece i t := by
  have hE_det : IsUnit ks.E₁₁.det := (Matrix.isUnit_iff_isUnit_det _).mp ks.posDef_E₁₁.isUnit
  have hEE : ks.E₁₁ * ks.E₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv ks.E₁₁ hE_det
  have hEE_inv : ks.E₁₁⁻¹ * ks.E₁₁ = 1 := Matrix.nonsing_inv_mul ks.E₁₁ hE_det
  constructor
  · let zEnd : Fin N → StateVec r := fun i => adjointEndAux ks G hN u x₁ (N - 1 - i.val)
    let z : BrokenH1 G r :=
      { piece := fun i =>
          backwardPiece ks.toReduced (G.nodes i.succ) (zEnd i) (adjointForcing ks G u x₁ i)
        deriv := fun i =>
          backwardDeriv ks.toReduced (G.nodes i.succ) (zEnd i) (adjointForcing ks G u x₁ i)
        h1 := fun i => by
          have hsub := Set.Ioc_subset_Ioc (G.node_nonneg i.castSucc) (G.node_le_T i.succ)
          refine backwardPiece_isH1On ks.toReduced (G.node_le_succ i) (zEnd i) ?_
          rw [show adjointForcing ks G u x₁ i = (2 * ks.localReducedResidual G u x₁ i) •
              fun t => ks.gradPowerImbalance (u t) (x₁ t) by
            ext t j; rw [adjointForcing_def]; rfl]
          exact (memLp_gradPowerImbalance ks
            (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
            (hx₁.mono_measure (Measure.restrict_mono hsub le_rfl))).const_smul _ }
    refine ⟨z, fun i => Filter.Eventually.of_forall fun t => ?_, fun i hi => ?_, ?_⟩
    · dsimp only [z, backwardPiece, backwardDeriv]; rw [matApply_neg, neg_neg]
      simpa only [ReducedPHSystem.adjointSystem_E₁₁, ReducedPHSystem.adjointSystem_S,
        ks.toReduced_E₁₁, ks.toReduced_S, sub_sub_cancel] using
        ks.toReduced.adjointSystem.varConstSol_ode_eq (zEnd i)
          (fun s => adjointForcing ks G u x₁ i (G.nodes i.succ - s)) (G.nodes i.succ - t)
    · have hk : N - 1 - i = (N - 1 - (i + 1)) + 1 := by omega
      have hlt : (N - 1 - (i + 1)) + 1 < N := by omega
      have hleft : z.leftLim ⟨i, Nat.lt_of_succ_lt hi⟩ =
          z.rightLim ⟨i + 1, hi⟩ - matApply ks.E₁₁⁻¹ (adjointJump ks G u x₁ i hi) := by
        rw [z.leftLim_def, z.rightLim_def]; dsimp only [z, backwardPiece]
        rw [sub_self, ReducedPHSystem.varConstSol_zero]; dsimp only [zEnd]
        simp only [hk, adjointEndAux, hlt, ↓reduceDIte]
        have hj : N - 1 - (N - 1 - (i + 1) + 1) = i := by omega
        simp only [hj]; rfl
      rw [z.jump_def, hleft, sub_sub_cancel, ← matApply_mul, hEE, matApply_one]
    · have hleft : z.leftLim ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
          matApply ks.E₁₁⁻¹ (adjointTerminal ks G hN u x₁) := by
        rw [z.leftLim_def]; dsimp only [z, backwardPiece]
        rw [sub_self, ReducedPHSystem.varConstSol_zero]; dsimp only [zEnd]
        rw [Nat.sub_self, adjointEndAux]
      rw [hleft, ← matApply_mul, hEE, matApply_one]
  · intro z₁ z₂ hz₁ hz₂
    have hE_inj : ∀ u v : StateVec r, matApply ks.E₁₁ u = matApply ks.E₁₁ v → u = v := fun _ _ h =>
      by have h1 := congrArg (matApply ks.E₁₁⁻¹) h
         rwa [← matApply_mul, ← matApply_mul, hEE_inv, matApply_one, matApply_one] at h1
    have hind : ∀ (k : ℕ) (hk : k < N), let i : Fin N := ⟨N - 1 - k, by omega⟩
        ∀ t ∈ Set.Icc (G.nodes i.castSucc) (G.nodes i.succ), z₁.piece i t = z₂.piece i t := by
      intro k; induction k with
      | zero =>
        intro _; let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
        simpa only [Nat.sub_zero] using backwardPiece_unique_on_Icc ks.toReduced
          (G.node_le_succ last) (z₁.h1 last) (z₂.h1 last)
          (by simpa only [ks.toReduced_E₁₁, ks.toReduced_S] using hz₁.1 last)
          (by simpa only [ks.toReduced_E₁₁, ks.toReduced_S] using hz₂.1 last)
          (by rw [← z₁.leftLim_def, ← z₂.leftLim_def]
              exact hE_inj _ _ (hz₁.2.2.trans hz₂.2.2.symm))
      | succ k ih =>
        intro hk
        let i : Fin N := ⟨N - 1 - (k + 1), by omega⟩; let iNext : Fin N := ⟨N - 1 - k, by omega⟩
        have hnext_eq : z₁.rightLim iNext = z₂.rightLim iNext := by
          rw [z₁.rightLim_def, z₂.rightLim_def]
          exact ih (by omega) (G.nodes iNext.castSucc) ⟨le_rfl, G.node_le_succ iNext⟩
        have hi_lt : i.val + 1 < N := by change (N - 1 - (k + 1)) + 1 < N; omega
        have hjump_eq : z₁.jump i.val hi_lt = z₂.jump i.val hi_lt :=
          hE_inj _ _ ((hz₁.2.1 i.val hi_lt).trans (hz₂.2.1 i.val hi_lt).symm)
        have hfin_next : (⟨i.val + 1, hi_lt⟩ : Fin N) = iNext :=
          Fin.ext (by change (N - 1 - (k + 1)) + 1 = N - 1 - k; omega)
        have hfin_curr : (⟨i.val, Nat.lt_of_succ_lt hi_lt⟩ : Fin N) = i := Fin.ext rfl
        rw [z₁.jump_def, z₂.jump_def, hfin_next, hfin_curr, hnext_eq] at hjump_eq
        exact backwardPiece_unique_on_Icc ks.toReduced (G.node_le_succ i) (z₁.h1 i) (z₂.h1 i)
          (by simpa only [ks.toReduced_E₁₁, ks.toReduced_S] using hz₁.1 i)
          (by simpa only [ks.toReduced_E₁₁, ks.toReduced_S] using hz₂.1 i)
          (by rw [← z₁.leftLim_def, ← z₂.leftLim_def]; exact sub_right_injective hjump_eq)
    intro i t ht
    have hi_eq : (⟨N - 1 - (N - 1 - i.val), by omega⟩ : Fin N) = i := Fin.ext (by simp; omega)
    have hres := hind (N - 1 - i.val) (by omega); rw [hi_eq] at hres; exact hres t ht

/-! ### 7. Erratum 2 Counterexample: Unconstrained Weak Adjoint Is Overdetermined -/

/-- **Erratum 2 (`eq:adjoint-weak` overdetermination on unconstrained `X = H¹(0, T; ℝʳ)`)**:
Constructs an explicit index-1 linear pH-DAE (`n = 2, r = 1, m = 1`, `E = diag(1, 0)`,
`Q = R = I₂`, `J = 0`, `B = 0`), a single-interval grid `0 = t₀ < t₁ = 1`, `u ≡ 0`, and constant
nonzero `x₁ ≡ 1` with `𝒢₀(x₁) = 1 ≠ 0`, and proves that **no** `z : BrokenH1 G 1` satisfies
`brokenBilinearForm ks.toReduced G (BrokenH1.ofH1 G hφ) z = dReducedQoI ks G u x₁ φ` for all
unconstrained `φ ∈ H¹(0, 1; ℝ)` (without the homogeneous initial condition `φ 0 = 0`). -/
theorem adjoint_weak_uncoupled_overdetermined :
    ∃ (sys : LinearPHDAE 2 1 1) (ks : KernelSplitting sys) (G : TimeGrid 1 1)
      (u : ℝ → StateVec 1) (x₁ x₁' : ℝ → StateVec 1),
      MemLp u 2 (volume.restrict (Set.Ioc 0 1)) ∧ IsH1On 0 1 x₁ x₁' ∧
      ks.localReducedResidual G u x₁ 0 ≠ 0 ∧
      ¬ ∃ z : BrokenH1 G 1,
        ∀ (φ φ' : ℝ → StateVec 1) (hφ : IsH1On 0 1 φ φ'),
          brokenBilinearForm ks.toReduced G (BrokenH1.ofH1 G hφ) z = dReducedQoI ks G u x₁ φ := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hE_rank : E.rank = 1 := by
    have hrange : LinearMap.range E.mulVecLin = Submodule.span ℝ {![(1 : ℝ), 0]} := by
      refine le_antisymm (fun _ ⟨v, hv⟩ => ?_) (by
        rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨![1, 0], by ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct]⟩)
      rw [← hv, Submodule.mem_span_singleton]
      exact ⟨v 0, by ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct]⟩
    rw [Matrix.rank, hrange, finrank_span_singleton]
    intro h0; have := congrFun h0 0; simp at this
  have hEQ_psd : (Eᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [Matrix.mul_one, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E], fun v => ?_⟩
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.transpose_apply,
      E, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero,
      one_mul]; exact mul_self_nonneg (v 0)
  have hR_psd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨Matrix.isHermitian_one, fun v => ?_⟩
    simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  let sys : LinearPHDAE 2 1 1 :=
    { E := E, J := 0, R := 1, Q := 1, B := 0, rank_E := hE_rank, hr_lt := by omega
      isUnit_Q := isUnit_one, posSemidef_EQ := hEQ_psd, skew_J := by simp, posSemidef_R := hR_psd }
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let ks : KernelSplitting sys :=
    { V := V, W := W
      EW_zero := by ext i j; fin_cases i <;> fin_cases j <;> simp [sys, E, W, Matrix.mul_apply]
      VW_inj := fun v₁ v₂ h =>
        ⟨funext fun i => by fin_cases i; simpa [V, W, dotProduct] using congrFun h 0,
         funext fun i => by fin_cases i; simpa [V, W, dotProduct] using congrFun h 1⟩
      isUnit_A₂₂ := by
        rw [show Wᵀ * sys.Qᵀ * (sys.J - sys.R) * sys.Q * W = -(1 : Matrix (Fin 1) (Fin 1) ℝ) by
          ext i j; fin_cases i; fin_cases j; simp [sys, W, Matrix.mul_apply, Fin.sum_univ_two]]
        exact isUnit_one.neg }
  let G : TimeGrid 1 1 :=
    { nodes := ![0, 1], node_zero := rfl, node_last := rfl
      strictMono := Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; norm_num }
  let e0 : StateVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  let u : ℝ → StateVec 1 := fun _ => 0; let x₁ : ℝ → StateVec 1 := fun _ => e0
  have hE11 : ks.E₁₁ = 1 := by
    rw [ks.E₁₁_def]; ext i j; fin_cases i; fin_cases j
    simp [ks, sys, E, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hA21 : ks.A₂₁ = 0 := by
    rw [ks.A₂₁_def]; ext i j; fin_cases i; fin_cases j
    simp [ks, sys, V, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : ks.S = 1 := by
    rw [ks.S_def, show ks.A₁₁ = -(1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [ks.A₁₁_def]; ext i j; fin_cases i; fin_cases j
        simp [ks, sys, V, Matrix.mul_apply, Fin.sum_univ_two],
      show ks.A₁₂ = 0 by
        rw [ks.A₁₂_def]; ext i j; fin_cases i; fin_cases j
        simp [ks, sys, V, W, Matrix.mul_apply, Fin.sum_univ_two]]; simp
  have hq : matApply sys.Q (matApply ks.V e0 + matApply ks.W (ks.x₂Hat e0 0)) = matApply V e0 := by
    have hx2 : ks.x₂Hat e0 0 = 0 := by
      rw [ks.x₂Hat_def, hA21, show ks.B₂ = 0 by
        rw [ks.B₂_def]; ext i j; fin_cases i; fin_cases j; simp [sys]]; simp
    rw [hx2, matApply_zero, add_zero]; exact matApply_one _
  have hG0 : ks.localReducedResidual G u x₁ 0 = 1 := by
    have hpow : ks.powerImbalance 0 e0 = 1 := by
      rw [ks.powerImbalance_def, inner_zero_right, neg_zero, zero_add,
        ks.reducedDissipation_def, hq]
      change ⟪matApply V e0, matApply (1 : Matrix _ _ ℝ) (matApply V e0)⟫_ℝ = 1
      rw [matApply_one, PiLp.inner_apply, Fin.sum_univ_two]
      simp [matApply_apply, V, e0, EuclideanSpace.single, Matrix.mulVec, dotProduct]
    rw [ks.localReducedResidual_def]
    change (∫ _ in (0 : ℝ)..1, ks.powerImbalance 0 e0) +
        ks.toReduced.reducedH e0 - ks.toReduced.reducedH e0 = 1
    rw [hpow, intervalIntegral.integral_const]; norm_num
  have hgrad : ks.gradPowerImbalance 0 e0 = (2 : ℝ) • e0 := by
    rw [ks.gradPowerImbalance_def, matApply_zero, neg_zero, zero_add, hq,
      show ks.qSensitivity = V by
        rw [ks.qSensitivity_def, hA21, Matrix.mul_zero, sub_zero]; exact Matrix.one_mul V]
    change (2 : ℝ) • matApply (Vᵀ * 1) (matApply V e0) = (2 : ℝ) • e0
    rw [Matrix.mul_one, ← matApply_mul, show Vᵀ * V = 1 by
      ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply, Fin.sum_univ_two], matApply_one]
  refine ⟨sys, ks, G, u, x₁, fun _ => 0, memLp_const 0, IsH1On.const 0 1 e0,
    by rw [hG0]; norm_num, fun ⟨z, hz⟩ => ?_⟩
  have hstrong : IsStrongAdjointSol ks G Nat.one_pos u x₁ z :=
    (lemma_adjoint_strong_iff ks G Nat.one_pos (memLp_const 0) (memLp_const e0) z).mp
      fun φ φ' hφ _ => hz φ φ' hφ
  have h0s : G.nodes (0 : Fin 1).castSucc = 0 := rfl; have h1s : G.nodes (0 : Fin 1).succ = 1 := rfl
  have h0fin : (⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = 0 := rfl
  have hconst_eq := hz (fun _ => e0) (fun _ => 0) (IsH1On.const 0 1 e0)
  rw [brokenBilinearForm_ibp ks.toReduced G Nat.one_pos (IsH1On.const 0 1 e0) z,
    dReducedQoI_expanded ks G Nat.one_pos u x₁ (fun _ => e0),
    ks.toReduced_E₁₁, ks.toReduced_S] at hconst_eq
  have hdist_eq :
      (∫ t in (0 : ℝ)..1, ⟪e0, -matApply ks.E₁₁ (z.deriv 0 t) + matApply ks.Sᵀ (z.piece 0 t)⟫_ℝ) =
        2 * ks.localReducedResidual G u x₁ 0 *
          ∫ t in (0 : ℝ)..1, ⟪ks.gradPowerImbalance 0 e0, e0⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_; filter_upwards [hstrong.1 0] with t ht
    rw [ht, adjointForcing_def, inner_smul_right, real_inner_comm]
  have hT_eq : ⟪e0, matApply ks.E₁₁ (z.leftLim 0)⟫_ℝ =
      2 * ks.localReducedResidual G u x₁ 0 * ⟪matApply ks.E₁₁ e0, e0⟫_ℝ := by
    have hterm := hstrong.2.2; rw [h0fin, adjointTerminal_def, h0fin] at hterm
    rw [hterm, inner_smul_right, real_inner_comm]
  have hzero_fin0 : ∀ f : Fin (1 - 1) → ℝ, ∑ i : Fin (1 - 1), f i = 0 := fun _ =>
    Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val i.isLt).elim
  simp only [Fin.sum_univ_one, hzero_fin0, h0fin, sub_zero, add_zero] at hconst_eq
  have hz0 : z.piece 0 0 = (2 : ℝ) • e0 := by
    have h1 : ⟪e0, matApply ks.E₁₁ (z.rightLim 0)⟫_ℝ =
        2 * ks.localReducedResidual G u x₁ 0 * ⟪matApply ks.E₁₁ e0, e0⟫_ℝ := by
      change (∫ t in (0 : ℝ)..1, ⟪e0, -matApply ks.E₁₁ (z.deriv 0 t) +
          matApply ks.Sᵀ (z.piece 0 t)⟫_ℝ) + ⟪e0, matApply ks.E₁₁ (z.leftLim 0)⟫_ℝ -
          ⟪e0, matApply ks.E₁₁ (z.rightLim 0)⟫_ℝ = _ at hconst_eq
      change _ = 2 * ks.localReducedResidual G u x₁ 0 *
          (∫ t in (0 : ℝ)..1, ⟪ks.gradPowerImbalance 0 e0, e0⟫_ℝ) +
          2 * ks.localReducedResidual G u x₁ 0 * ⟪matApply ks.E₁₁ e0, e0⟫_ℝ -
          2 * ks.localReducedResidual G u x₁ 0 * ⟪matApply ks.E₁₁ e0, e0⟫_ℝ at hconst_eq
      linarith
    rw [z.rightLim_def, hE11, matApply_one, matApply_one, hG0, show ⟪e0, e0⟫_ℝ = 1 by simp [e0]]
      at h1
    ext i; fin_cases i; simpa [G, e0, EuclideanSpace.inner_single_left] using h1
  have hz1 : z.piece 0 1 = (2 : ℝ) • e0 := by
    have h1 := hstrong.2.2
    rw [h0fin, z.leftLim_def, adjointTerminal_def, h0fin, hE11, matApply_one, matApply_one, hG0]
      at h1
    simpa [G] using h1
  let zEx : ℝ → StateVec 1 := fun t => (4 - 2 * Real.exp (t - 1)) • e0
  let zEx' : ℝ → StateVec 1 := fun t => (-2 * Real.exp (t - 1)) • e0
  have hd : ∀ t : ℝ, HasDerivAt (fun s => 4 - 2 * Real.exp (s - 1)) (-2 * Real.exp (t - 1)) t :=
    fun t => by
      simpa using (hasDerivAt_const t (4 : ℝ)).fun_sub
        (((hasDerivAt_id t).sub_const 1).exp.const_mul (2 : ℝ))
  have hzEx_h1 : IsH1On 0 1 zEx zEx' := by
    rw [isH1On_def]; refine ⟨memLp_of_continuousOn_Icc (by fun_prop), fun t _ => ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hd s).smul_const e0)
      ((by fun_prop : Continuous zEx').intervalIntegrable 0 t)]; abel
  have hzEx_ode : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      -matApply ks.toReduced.E₁₁ (zEx' t) + matApply ks.toReduced.Sᵀ (zEx t) =
        adjointForcing ks G u x₁ 0 t := Filter.Eventually.of_forall fun t => by
    rw [ks.toReduced_E₁₁, ks.toReduced_S, hE11, hS, Matrix.transpose_one, matApply_one,
      matApply_one, adjointForcing_def, hG0, hgrad, smul_smul]
    simp only [zEx, zEx', ← neg_smul, ← add_smul]; congr 1; ring
  have h0_eq := backwardPiece_unique_on_Icc ks.toReduced zero_le_one (z.h1 0) hzEx_h1
    (by simpa only [ks.toReduced_E₁₁, ks.toReduced_S, h0s, h1s] using hstrong.1 0) hzEx_ode
    (by rw [hz1]; simp [zEx]; norm_num) 0 ⟨le_rfl, zero_le_one⟩
  rw [hz0] at h0_eq
  have hval : (2 : ℝ) = 4 - 2 * Real.exp (-1) := by
    simpa [zEx, e0] using congrArg (fun v : StateVec 1 => v 0) h0_eq
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end

end Papers.arxiv_2605_14082
