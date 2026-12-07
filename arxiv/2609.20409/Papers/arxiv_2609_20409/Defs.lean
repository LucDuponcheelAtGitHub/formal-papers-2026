module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry, and
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Process.Filtration

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Definitions, Assumptions, and Metrics for Nonlinear Two-Time-Scale Stochastic Approximation

This module formalizes the foundational objects, performance metrics, natural filtration, and
standing assumptions from Sections 1, 3, and 5 of Djamel Rassem Lamouri, Dorian Baudry, and
Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
Step-Sizes"* (`arXiv:2609.20409v1`):

- **Euclidean-to-matrix Jacobian bridge**: `Papers.arxiv_2609_20409.clmToMatrix`, partial Fréchet
  derivatives `Papers.arxiv_2609_20409.partialFDerivFst` and
  `Papers.arxiv_2609_20409.partialFDerivSnd`, and partial Jacobian matrices
  `Papers.arxiv_2609_20409.jacobianXX`, `Papers.arxiv_2609_20409.jacobianXY`,
  `Papers.arxiv_2609_20409.jacobianYX`, `Papers.arxiv_2609_20409.jacobianYY`, together with the
  Schur-complement drift matrix `Papers.arxiv_2609_20409.schurComplementDelta`.
- **Two-time-scale stochastic approximation (TTSA) recursion (Eq. (1),
  `Sections/introduction.tex:33`)**: `Papers.arxiv_2609_20409.IsTTSARecursion` for constant
  step-sizes `α, β`.
- **Mean-squared error and bias metrics**: `Papers.arxiv_2609_20409.mseX`,
  `Papers.arxiv_2609_20409.mseY`, `Papers.arxiv_2609_20409.biasX`,
  `Papers.arxiv_2609_20409.biasY`.
- **Natural filtration**: `Papers.arxiv_2609_20409.stepSigmaAlgebra` and
  `Papers.arxiv_2609_20409.natFiltration`.
- **Stationary averages and standing assumptions (`A.1`--`A.4`, `B.1`)**:
  `Papers.arxiv_2609_20409.avgFastField`, `Papers.arxiv_2609_20409.avgSlowField`,
  `Papers.arxiv_2609_20409.AssumptionA1`, `Papers.arxiv_2609_20409.AssumptionA2`,
  `Papers.arxiv_2609_20409.AssumptionA3`, `Papers.arxiv_2609_20409.AssumptionA4`,
  `Papers.arxiv_2609_20409.AssumptionB1`.

## Source correspondence

- Section 1 (Eq. (1), `\mathrm{MSE}^x_k`, `\mathrm{MSE}^y_k`, `\mathrm{Bias}^x_k`,
  `\mathrm{Bias}^y_k`): `IsTTSARecursion`, `mseX`, `mseY`, `biasX`, `biasY`.
- Section 3 (`A.1`--`A.4`, Eq. (3) at `Sections/settings_assumptions.tex:107`, `\nablafx`,
  `\nabla_y \bar{f}`, `\nabla_x \bar{g}`, `\nablagy`): `AssumptionA1`, `AssumptionA2`,
  `avgFastField`, `avgSlowField`, `AssumptionA3`, `AssumptionA4`, `jacobianXX`, `jacobianXY`,
  `jacobianYX`, `jacobianYY`.
- Section 5 (`B.1` at `Sections/bias.tex:5`, `\Delta`): `schurComplementDelta`, `AssumptionB1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Euclidean Continuous Linear Maps and Jacobian Matrices -/

section MatrixBridge

open scoped Matrix.Norms.L2Operator

/-- Converts a continuous `ℝ`-linear map `T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂`
into its standard-basis matrix representation in `Matrix ι₂ ι₁ ℝ`. -/
def clmToMatrix {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) : Matrix ι₂ ι₁ ℝ :=
  Matrix.of fun i j ↦ (T (EuclideanSpace.single j 1)) i

/-- Definitional expansion of `Papers.arxiv_2609_20409.clmToMatrix`. -/
theorem clmToMatrix_def {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    clmToMatrix T = Matrix.of fun i j ↦ (T (EuclideanSpace.single j 1)) i := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_20409.clmToMatrix`. -/
@[simp, grind =]
theorem clmToMatrix_apply {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    (T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) (i : ι₂) (j : ι₁) :
    clmToMatrix T i j = (T (EuclideanSpace.single j 1)) i := by rfl

private lemma euclideanSpace_eq_sum_single {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (v : EuclideanSpace ℝ ι₁) :
    v = ∑ j : ι₁, v j • EuclideanSpace.single j 1 := by
  ext i
  change v.ofLp i = (∑ j : ι₁, v.ofLp j • EuclideanSpace.single j (1 : ℝ)).ofLp i
  rw [WithLp.ofLp_sum]
  simp [Pi.single_apply]

/-- Action of `(clmToMatrix T).toEuclideanLin` coincides with `T`. -/
@[simp]
theorem toEuclideanLin_clmToMatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) (v : EuclideanSpace ℝ ι₁) :
    (clmToMatrix T).toEuclideanLin v = T v := by
  conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp_rw [map_smul]
  ext i
  change ((clmToMatrix T) *ᵥ v.ofLp) i = (∑ j : ι₁, v.ofLp j • T (EuclideanSpace.single j 1)).ofLp i
  rw [WithLp.ofLp_sum]
  simp [Matrix.mulVec, dotProduct, clmToMatrix_apply, mul_comm]

/-- Isometric equality between the `ℓ²` operator norm of `clmToMatrix T` and the operator norm
of `T`. -/
@[simp]
theorem l2_opNorm_clmToMatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    (T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    ‖clmToMatrix T‖ = ‖T‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  exact ContinuousLinearMap.ext fun v ↦ toEuclideanLin_clmToMatrix T v

/-- `clmToMatrix` maps the identity operator to the identity matrix `1`. -/
@[simp]
theorem clmToMatrix_id {ι₁ : Type*} [DecidableEq ι₁] :
    clmToMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι₁)) = 1 := by
  ext i j
  simp [clmToMatrix_apply, Matrix.one_apply]

/-- `clmToMatrix` preserves composition as matrix multiplication. -/
@[simp]
theorem clmToMatrix_comp {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (S : EuclideanSpace ℝ ι₂ →L[ℝ] EuclideanSpace ℝ ι₃)
    (T : EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂) :
    clmToMatrix (S.comp T) = clmToMatrix S * clmToMatrix T := by
  ext i k
  simp only [clmToMatrix_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hT : T (EuclideanSpace.single k 1) =
      ∑ j : ι₂, (T (EuclideanSpace.single k 1) j) • EuclideanSpace.single j 1 :=
    euclideanSpace_eq_sum_single _
  conv_lhs => rw [hT, map_sum]
  simp_rw [map_smul]
  change (∑ j : ι₂,
    (T (EuclideanSpace.single k 1)).ofLp j • S (EuclideanSpace.single j 1)).ofLp i = _
  rw [WithLp.ofLp_sum]
  simp [mul_comm]

end MatrixBridge

/-! ### 2. Partial Fréchet Derivatives and Partial Jacobian Matrices -/

section PartialJacobians

/-- Partial Fréchet derivative `∂₁ F(x, y)` with respect to the fast variable `x`. -/
def partialFDerivFst {ι_x ι_y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → E)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : EuclideanSpace ℝ ι_x →L[ℝ] E :=
  fderiv ℝ (fun x' ↦ F x' y) x

/-- Definitional expansion of `Papers.arxiv_2609_20409.partialFDerivFst`. -/
theorem partialFDerivFst_def {ι_x ι_y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → E)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    partialFDerivFst F x y = fderiv ℝ (fun x' ↦ F x' y) x := by rfl

/-- Partial Fréchet derivative `∂₂ F(x, y)` with respect to the slow variable `y`. -/
def partialFDerivSnd {ι_x ι_y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → E)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : EuclideanSpace ℝ ι_y →L[ℝ] E :=
  fderiv ℝ (fun y' ↦ F x y') y

/-- Definitional expansion of `Papers.arxiv_2609_20409.partialFDerivSnd`. -/
theorem partialFDerivSnd_def {ι_x ι_y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → E)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    partialFDerivSnd F x y = fderiv ℝ (fun y' ↦ F x y') y := by rfl

/-- Partial Jacobian matrix `∇_x f̄(x, y)` of the averaged fast field `f̄`. -/
def jacobianXX {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : Matrix ι_x ι_x ℝ :=
  clmToMatrix (partialFDerivFst f_bar x y)

/-- Definitional expansion of `Papers.arxiv_2609_20409.jacobianXX`. -/
theorem jacobianXX_def {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    jacobianXX f_bar x y = clmToMatrix (partialFDerivFst f_bar x y) := by rfl

/-- Partial Jacobian matrix `∇_y f̄(x, y)` of the averaged fast field `f̄`. -/
def jacobianXY {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : Matrix ι_x ι_y ℝ :=
  clmToMatrix (partialFDerivSnd f_bar x y)

/-- Definitional expansion of `Papers.arxiv_2609_20409.jacobianXY`. -/
theorem jacobianXY_def {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    jacobianXY f_bar x y = clmToMatrix (partialFDerivSnd f_bar x y) := by rfl

/-- Partial Jacobian matrix `∇_x ḡ(x, y)` of the averaged slow field `ḡ`. -/
def jacobianYX {ι_x ι_y : Type*} [DecidableEq ι_x] [Fintype ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : Matrix ι_y ι_x ℝ :=
  clmToMatrix (partialFDerivFst g_bar x y)

/-- Definitional expansion of `Papers.arxiv_2609_20409.jacobianYX`. -/
theorem jacobianYX_def {ι_x ι_y : Type*} [DecidableEq ι_x] [Fintype ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    jacobianYX g_bar x y = clmToMatrix (partialFDerivFst g_bar x y) := by rfl

/-- Partial Jacobian matrix `∇_y ḡ(x, y)` of the averaged slow field `ḡ`. -/
def jacobianYY {ι_x ι_y : Type*} [Fintype ι_y] [DecidableEq ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : Matrix ι_y ι_y ℝ :=
  clmToMatrix (partialFDerivSnd g_bar x y)

/-- Definitional expansion of `Papers.arxiv_2609_20409.jacobianYY`. -/
theorem jacobianYY_def {ι_x ι_y : Type*} [Fintype ι_y] [DecidableEq ι_y]
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    jacobianYY g_bar x y = clmToMatrix (partialFDerivSnd g_bar x y) := by rfl

/-- Schur-complement effective slow Jacobian `Δ = J_{yy} - J_{yx} J_{xx}⁻¹ J_{xy}` evaluated at
the equilibrium `(h(y^*), y^*)` (`\Delta` in Assumption B.1). -/
def schurComplementDelta {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y) :
    Matrix ι_y ι_y ℝ :=
  jacobianYY g_bar (h yStar) yStar -
    jacobianYX g_bar (h yStar) yStar * (jacobianXX f_bar (h yStar) yStar)⁻¹ *
      jacobianXY f_bar (h yStar) yStar

/-- Definitional expansion of `Papers.arxiv_2609_20409.schurComplementDelta`. -/
theorem schurComplementDelta_def {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y) :
    schurComplementDelta f_bar g_bar h yStar =
      jacobianYY g_bar (h yStar) yStar -
        jacobianYX g_bar (h yStar) yStar * (jacobianXX f_bar (h yStar) yStar)⁻¹ *
          jacobianXY f_bar (h yStar) yStar := by rfl

end PartialJacobians

/-! ### 3. TTSA Recursion, Performance Metrics, and Natural Filtration -/

section RecursionAndMetrics

/-- Constant-step-size nonlinear two-time-scale stochastic approximation (TTSA) recursion
(Eq. (1), `Sections/introduction.tex:33`):
`x_{k+1} = x_k - α • f(x_k, y_k, ξ_{k+1})` and `y_{k+1} = y_k - β • g(x_k, y_k, ξ_{k+1})`. -/
@[expose]
def IsTTSARecursion {ι_x ι_y Ξ Ω : Type*}
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (α β : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) : Prop :=
  ∀ k : ℕ, ∀ ω : Ω,
    x (k + 1) ω = x k ω - α • f (x k ω) (y k ω) (ξ (k + 1) ω) ∧
      y (k + 1) ω = y k ω - β • g (x k ω) (y k ω) (ξ (k + 1) ω)

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.IsTTSARecursion`. -/
@[simp, grind =]
theorem isTTSARecursion_iff {ι_x ι_y Ξ Ω : Type*}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {α β : ℝ} {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y}
    {ξ : ℕ → Ω → Ξ} :
    IsTTSARecursion f g α β x y ξ ↔
      ∀ k : ℕ, ∀ ω : Ω,
        x (k + 1) ω = x k ω - α • f (x k ω) (y k ω) (ξ (k + 1) ω) ∧
          y (k + 1) ω = y k ω - β • g (x k ω) (y k ω) (ξ (k + 1) ω) :=
  Iff.rfl

/-- Fast-iterate mean-squared tracking error `\mathrm{MSE}^x_k = \mathbb{E}[\|x_k - h(y_k)\|^2]`. -/
def mseX {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) : ℝ :=
  ∫ ω, ‖x k ω - h (y k ω)‖ ^ 2 ∂μ

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseX`. -/
theorem mseX_def {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    mseX μ h x y k = ∫ ω, ‖x k ω - h (y k ω)‖ ^ 2 ∂μ := by rfl

/-- Slow-iterate mean-squared error `\mathrm{MSE}^y_k = \mathbb{E}[\|y_k - y^*\|^2]`. -/
def mseY {ι_y Ω : Type*} [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (yStar : EuclideanSpace ℝ ι_y) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) : ℝ :=
  ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂μ

/-- Definitional expansion of `Papers.arxiv_2609_20409.mseY`. -/
theorem mseY_def {ι_y Ω : Type*} [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (yStar : EuclideanSpace ℝ ι_y) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    mseY μ yStar y k = ∫ ω, ‖y k ω - yStar‖ ^ 2 ∂μ := by rfl

/-- Fast-iterate bias vector `\mathrm{Bias}^x_k = \mathbb{E}[x_k] - h(y^*)`. -/
def biasX {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (k : ℕ) : EuclideanSpace ℝ ι_x :=
  (∫ ω, x k ω ∂μ) - h yStar

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasX`. -/
theorem biasX_def {ι_x ι_y Ω : Type*} [Fintype ι_x] [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (k : ℕ) :
    biasX μ h yStar x k = (∫ ω, x k ω ∂μ) - h yStar := by rfl

/-- Slow-iterate bias vector `\mathrm{Bias}^y_k = \mathbb{E}[y_k] - y^*`. -/
def biasY {ι_y Ω : Type*} [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (yStar : EuclideanSpace ℝ ι_y) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    EuclideanSpace ℝ ι_y :=
  (∫ ω, y k ω ∂μ) - yStar

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasY`. -/
theorem biasY_def {ι_y Ω : Type*} [Fintype ι_y] [MeasurableSpace Ω] (μ : Measure Ω)
    (yStar : EuclideanSpace ℝ ι_y) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (k : ℕ) :
    biasY μ yStar y k = (∫ ω, y k ω ∂μ) - yStar := by rfl

end RecursionAndMetrics

section FiltrationDef

variable {ι_x ι_y Ξ Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Step-`k` sub-`σ`-algebra generated by `(x_0, y_0)` at `k = 0` and `(x_m, y_m, ξ_m)_{1 ≤ m ≤ k}`
for `k ≥ 1`. -/
@[instance_reducible]
def stepSigmaAlgebra (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) : ℕ → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap (fun ω ↦ (x 0 ω, y 0 ω)) inferInstance
  | k + 1 =>
      stepSigmaAlgebra x y ξ k ⊔
        MeasurableSpace.comap (fun ω ↦ (x (k + 1) ω, y (k + 1) ω, ξ (k + 1) ω)) inferInstance

/-- Base case of `Papers.arxiv_2609_20409.stepSigmaAlgebra` at `k = 0`. -/
@[simp, grind =]
theorem stepSigmaAlgebra_zero (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ) :
    stepSigmaAlgebra x y ξ 0 = MeasurableSpace.comap (fun ω ↦ (x 0 ω, y 0 ω)) inferInstance := by
  rfl

/-- Inductive step of `Papers.arxiv_2609_20409.stepSigmaAlgebra` at `k + 1`. -/
@[simp, grind =]
theorem stepSigmaAlgebra_succ (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    stepSigmaAlgebra x y ξ (k + 1) =
      stepSigmaAlgebra x y ξ k ⊔
        MeasurableSpace.comap (fun ω ↦ (x (k + 1) ω, y (k + 1) ω, ξ (k + 1) ω)) inferInstance := by
  rfl

/-- Monotonicity of `Papers.arxiv_2609_20409.stepSigmaAlgebra`. -/
theorem stepSigmaAlgebra_mono (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ) :
    Monotone (stepSigmaAlgebra x y ξ) := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

/-- Sub-`σ`-algebra property `stepSigmaAlgebra x y ξ k ≤ mΩ` for measurable processes. -/
theorem stepSigmaAlgebra_le {x : ℕ → Ω → EuclideanSpace ℝ ι_x}
    {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (k : ℕ) :
    stepSigmaAlgebra x y ξ k ≤ mΩ := by
  induction k with
  | zero =>
    rw [stepSigmaAlgebra_zero]
    exact ((hx 0).prodMk (hy 0)).comap_le
  | succ k ih =>
    rw [stepSigmaAlgebra_succ]
    exact sup_le ih (((hx (k + 1)).prodMk ((hy (k + 1)).prodMk (hξ (k + 1)))).comap_le)

/-- Natural filtration `{ℱ_k}_{k ≥ 0}` of the TTSA process. -/
def natFiltration (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (ξ : ℕ → Ω → Ξ) (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k))
    (hξ : ∀ k, Measurable (ξ k)) : Filtration ℕ mΩ where
  seq := stepSigmaAlgebra x y ξ
  mono' _ _ hij := stepSigmaAlgebra_mono x y ξ hij
  le' k := stepSigmaAlgebra_le hx hy hξ k

/-- Definitional evaluation of `Papers.arxiv_2609_20409.natFiltration` at step `k`. -/
@[simp, grind =]
theorem natFiltration_apply (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ)
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (k : ℕ) :
    natFiltration x y ξ hx hy hξ k = stepSigmaAlgebra x y ξ k := by rfl

/-- `x k` is measurable with respect to `stepSigmaAlgebra x y ξ k` for every `k : ℕ`. -/
theorem measurable_fast_stepSigmaAlgebra (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[stepSigmaAlgebra x y ξ k] (x k) := by
  cases k with
  | zero =>
    rw [stepSigmaAlgebra_zero]
    exact measurable_fst.comp (comap_measurable fun ω ↦ (x 0 ω, y 0 ω))
  | succ k =>
    rw [stepSigmaAlgebra_succ]
    exact (measurable_fst.comp
      (comap_measurable fun ω ↦ (x (k + 1) ω, y (k + 1) ω, ξ (k + 1) ω))).mono
      le_sup_right le_rfl

/-- `y k` is measurable with respect to `stepSigmaAlgebra x y ξ k` for every `k : ℕ`. -/
theorem measurable_slow_stepSigmaAlgebra (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[stepSigmaAlgebra x y ξ k] (y k) := by
  cases k with
  | zero =>
    rw [stepSigmaAlgebra_zero]
    exact measurable_snd.comp (comap_measurable fun ω ↦ (x 0 ω, y 0 ω))
  | succ k =>
    rw [stepSigmaAlgebra_succ]
    exact (measurable_fst.comp (measurable_snd.comp
      (comap_measurable fun ω ↦ (x (k + 1) ω, y (k + 1) ω, ξ (k + 1) ω)))).mono
      le_sup_right le_rfl

/-- `ξ (k + 1)` is measurable with respect to `stepSigmaAlgebra x y ξ (k + 1)` for every `k : ℕ`. -/
theorem measurable_noise_succ_stepSigmaAlgebra (x : ℕ → Ω → EuclideanSpace ℝ ι_x)
    (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[stepSigmaAlgebra x y ξ (k + 1)] (ξ (k + 1)) := by
  rw [stepSigmaAlgebra_succ]
  exact (measurable_snd.comp (measurable_snd.comp
    (comap_measurable fun ω ↦ (x (k + 1) ω, y (k + 1) ω, ξ (k + 1) ω)))).mono
    le_sup_right le_rfl

end FiltrationDef

/-! ### 4. Stationary Averages and Standing Assumptions (`A.1`--`A.4`, `B.1`) -/

section Assumptions

/-- Stationary averaged fast vector field
`\bar{f}(x, y) = \sum_{\xi \in \Xi} \pi_{(x, y)}(\xi) f(x, y, \xi)`
(Eq. (3), `Sections/settings_assumptions.tex:107`). -/
def avgFastField {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (hK : ∀ x y, (K x y).IsUnichain)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : EuclideanSpace ℝ ι_x :=
  ∑ ξ : Ξ, (hK x y).stationary ξ • f x y ξ

/-- Definitional expansion of `Papers.arxiv_2609_20409.avgFastField`. -/
theorem avgFastField_def {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (hK : ∀ x y, (K x y).IsUnichain)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    avgFastField f K hK x y = ∑ ξ : Ξ, (hK x y).stationary ξ • f x y ξ := by rfl

/-- Stationary averaged slow vector field
`\bar{g}(x, y) = \sum_{\xi \in \Xi} \pi_{(x, y)}(\xi) g(x, y, \xi)`
(Eq. (3), `Sections/settings_assumptions.tex:107`). -/
def avgSlowField {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (hK : ∀ x y, (K x y).IsUnichain)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) : EuclideanSpace ℝ ι_y :=
  ∑ ξ : Ξ, (hK x y).stationary ξ • g x y ξ

/-- Definitional expansion of `Papers.arxiv_2609_20409.avgSlowField`. -/
theorem avgSlowField_def {ι_x ι_y Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ]
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (hK : ∀ x y, (K x y).IsUnichain)
    (x : EuclideanSpace ℝ ι_x) (y : EuclideanSpace ℝ ι_y) :
    avgSlowField g K hK x y = ∑ ξ : Ξ, (hK x y).stationary ξ • g x y ξ := by rfl

/-- **Assumption A.1**: there exist compact sets
`\mathcal{X} \subset \mathbb{R}^{d_x}` and `\mathcal{Y} \subset \mathbb{R}^{d_y}` such that
`x_k \in \mathcal{X}` and `y_k \in \mathcal{Y}` almost surely for all `k \ge 0`. -/
@[expose]
def AssumptionA1 {ι_x ι_y Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) : Prop :=
  IsCompact 𝒳 ∧ IsCompact 𝒴 ∧ ∀ k : ℕ, (∀ᵐ ω ∂μ, x k ω ∈ 𝒳) ∧ (∀ᵐ ω ∂μ, y k ω ∈ 𝒴)

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.AssumptionA1`. -/
@[simp, grind =]
theorem assumptionA1_iff {ι_x ι_y Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} :
    AssumptionA1 μ 𝒳 𝒴 x y ↔
      IsCompact 𝒳 ∧ IsCompact 𝒴 ∧ ∀ k : ℕ, (∀ᵐ ω ∂μ, x k ω ∈ 𝒳) ∧ (∀ᵐ ω ∂μ, y k ω ∈ 𝒴) :=
  Iff.rfl

/-- **Assumption A.2**: `(\xi_k)_{k \ge 1}` evolves on
the finite state space `\Xi` with state-dependent unichain transition kernel `K_{(x, y)}` that is
`L_K`-Lipschitz in `(x, y)` and satisfies the Markov property with respect to the natural
filtration `\{\mathcal{F}_k\}_{k \ge 1}`. -/
@[expose]
def AssumptionA2 {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [MeasurableSpace Ξ]
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (L_K : ℝ) : Prop :=
  0 ≤ L_K ∧
    (∀ x' y', (K x' y').IsUnichain) ∧
    (∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ ξ' : Ξ,
      μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
        fun ω ↦ K (x k ω) (y k ω) (ξ k ω) ξ'

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.AssumptionA2`. -/
@[simp, grind =]
theorem assumptionA2_iff {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ} {L_K : ℝ} :
    AssumptionA2 μ x y ξ K L_K ↔
      0 ≤ L_K ∧
        (∀ x' y', (K x' y').IsUnichain) ∧
        (∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
          |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ ξ' : Ξ,
          μ[Set.indicator {ω | ξ (k + 1) ω = ξ'} (fun _ ↦ (1 : ℝ)) | stepSigmaAlgebra x y ξ k] =ᵐ[μ]
            fun ω ↦ K (x k ω) (y k ω) (ξ k ω) ξ' :=
  Iff.rfl

/-- **Assumption A.3**: `f(\cdot, \cdot, \xi)` is
uniformly `L_f`-Lipschitz, `\bar{f}` is `\mu_f`-strongly monotone in its first argument on
`\mathcal{X}` for every `y \in \mathcal{Y}` (`\mu_f > 0`), and
`h : \mathbb{R}^{d_y} \to \mathbb{R}^{d_x}` is the fast equilibrium map satisfying
`h(y) \in \mathcal{X}` and `\bar{f}(h(y), y) = 0` for all `y \in \mathcal{Y}`. -/
@[expose]
def AssumptionA3 {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (L_f μ_f : ℝ) : Prop :=
  0 ≤ L_f ∧ 0 < μ_f ∧
    (∀ x₁ x₂ y₁ y₂ ξ,
      ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
    (∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y ∈ 𝒴,
      μ_f * ‖x₁ - x₂‖ ^ 2 ≤ ⟪f_bar x₁ y - f_bar x₂ y, x₁ - x₂⟫_ℝ) ∧
    (∀ y ∈ 𝒴, h y ∈ 𝒳 ∧ f_bar (h y) y = 0)

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.AssumptionA3`. -/
@[simp, grind =]
theorem assumptionA3_iff {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {L_f μ_f : ℝ} :
    AssumptionA3 f f_bar 𝒳 𝒴 h L_f μ_f ↔
      0 ≤ L_f ∧ 0 < μ_f ∧
        (∀ x₁ x₂ y₁ y₂ ξ,
          ‖f x₁ y₁ ξ - f x₂ y₂ ξ‖ ≤ L_f * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        (∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y ∈ 𝒴,
          μ_f * ‖x₁ - x₂‖ ^ 2 ≤ ⟪f_bar x₁ y - f_bar x₂ y, x₁ - x₂⟫_ℝ) ∧
        (∀ y ∈ 𝒴, h y ∈ 𝒳 ∧ f_bar (h y) y = 0) :=
  Iff.rfl

/-- **Assumption A.4**: `g(\cdot, \cdot, \xi)` is
uniformly `L_g`-Lipschitz, and for `\mu_g > 0`, `y \mapsto \bar{g}(h(y), y)` is 1-point
`\mu_g`-strongly monotone on `\mathcal{Y}` with respect to `y^* \in \mathcal{Y}` satisfying
`\bar{g}(h(y^*), y^*) = 0`. -/
@[expose]
def AssumptionA4 {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (yStar : EuclideanSpace ℝ ι_y) (L_g μ_g : ℝ) : Prop :=
  0 ≤ L_g ∧ 0 < μ_g ∧
    (∀ x₁ x₂ y₁ y₂ ξ,
      ‖g x₁ y₁ ξ - g x₂ y₂ ξ‖ ≤ L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
    yStar ∈ 𝒴 ∧ g_bar (h yStar) yStar = 0 ∧
    ∀ y ∈ 𝒴, μ_g * ‖y - yStar‖ ^ 2 ≤ ⟪g_bar (h y) y, y - yStar⟫_ℝ

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.AssumptionA4`. -/
@[simp, grind =]
theorem assumptionA4_iff {ι_x ι_y Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y}
    {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y} {L_g μ_g : ℝ} :
    AssumptionA4 g g_bar 𝒴 h yStar L_g μ_g ↔
      0 ≤ L_g ∧ 0 < μ_g ∧
        (∀ x₁ x₂ y₁ y₂ ξ,
          ‖g x₁ y₁ ξ - g x₂ y₂ ξ‖ ≤ L_g * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        yStar ∈ 𝒴 ∧ g_bar (h yStar) yStar = 0 ∧
        ∀ y ∈ 𝒴, μ_g * ‖y - yStar‖ ^ 2 ≤ ⟪g_bar (h y) y, y - yStar⟫_ℝ :=
  Iff.rfl

/-- **Assumption B.1**: `\bar{f}` and `\bar{g}` are `C^2` with
uniformly bounded second Fréchet derivatives, and `-J_{xx}` and
`-\Delta = -(J_{yy} - J_{yx} J_{xx}^{-1} J_{xy})` are Hurwitz stable. -/
@[expose]
def AssumptionB1 {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (yStar : EuclideanSpace ℝ ι_y) (M_2f M_2g : ℝ) : Prop :=
  0 ≤ M_2f ∧ 0 ≤ M_2g ∧
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar p.1 p.2) ∧
    ContDiff ℝ 2 (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar p.1 p.2) ∧
    (∀ p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y,
      ‖iteratedFDeriv ℝ 2 (fun q : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar q.1 q.2) p‖ ≤
        M_2f) ∧
    (∀ p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y,
      ‖iteratedFDeriv ℝ 2 (fun q : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar q.1 q.2) p‖ ≤
        M_2g) ∧
    (-jacobianXX f_bar (h yStar) yStar).IsHurwitzStable ∧
    (-schurComplementDelta f_bar g_bar h yStar).IsHurwitzStable

/-- Unfolding equivalence for `Papers.arxiv_2609_20409.AssumptionB1`. -/
@[simp, grind =]
theorem assumptionB1_iff {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y]
    {f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x}
    {yStar : EuclideanSpace ℝ ι_y} {M_2f M_2g : ℝ} :
    AssumptionB1 f_bar g_bar h yStar M_2f M_2g ↔
      0 ≤ M_2f ∧ 0 ≤ M_2g ∧
        ContDiff ℝ 2 (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar p.1 p.2) ∧
        ContDiff ℝ 2 (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar p.1 p.2) ∧
        (∀ p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y,
          ‖iteratedFDeriv ℝ 2
            (fun q : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f_bar q.1 q.2) p‖ ≤ M_2f) ∧
        (∀ p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y,
          ‖iteratedFDeriv ℝ 2
            (fun q : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g_bar q.1 q.2) p‖ ≤ M_2g) ∧
        (-jacobianXX f_bar (h yStar) yStar).IsHurwitzStable ∧
        (-schurComplementDelta f_bar g_bar h yStar).IsHurwitzStable :=
  Iff.rfl

end Assumptions

end Papers.arxiv_2609_20409
