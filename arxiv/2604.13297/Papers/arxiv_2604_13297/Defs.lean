module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Nam T. Nguyen, Truong X.
   Nghiem, "Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems",
   arXiv:2604.13297 (v1), https://arxiv.org/abs/2604.13297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Nonlinear Port-Hamiltonian Systems, Energy Dissipation, Equilibria, and Stability

Foundational definitions and preliminary identities for nonlinear port-Hamiltonian systems (PHS)
from Section II and Section III-C of
`arXiv:2604.13297v1`:

1. **Skew-symmetric and dissipative matrix parameterizations**: quadratic form vanishing
   $v^\top J v = 0$ for skew-symmetric matrices $J^\top = -J$, structure-preserving skew-symmetric
   decomposition $J = T_J - T_J^\top$, and dissipative Gram decomposition
   $R = T_R T_R^\top \succeq 0$.
2. **Nonlinear Port-Hamiltonian Systems (Equations (1)--(4))**: controlled state dynamics
   $\dot{\mathbf{x}} = (J(\mathbf{x}) - R(\mathbf{x})) \nabla_{\mathbf{x}} H(\mathbf{x})
   + G(\mathbf{x})\mathbf{u}$, output map
   $\mathbf{y} = G^\top(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x})$, autonomous dynamics
   ($\mathbf{u} = \mathbf{0}$), interval-scoped solution trajectories `IsTrajectoryOn` and
   `IsAutonomousTrajectoryOn`, and the energy dissipation balance identity
   $\dot{H}(\mathbf{x}) = -\nabla_{\mathbf{x}}^\top H(\mathbf{x}) R(\mathbf{x})
   \nabla_{\mathbf{x}} H(\mathbf{x}) + \mathbf{u}^\top \mathbf{y}$.
3. **Equilibria and Lyapunov stability (Definitions 1--2)**: equilibrium points of the autonomous
   PHS, Lyapunov stability (`IsLyapunovStable`, aliasing `ODE.IsLyapunovStable`), and local
   asymptotic stability (`IsAsymptoticallyStable`, aliasing `ODE.IsLocallyAsymptoticallyStable`)
   along continuous-time forward trajectories, together with exact equivalences to the interval
   formulations on $[t_0, T]$ and $[t_0, \infty)$.
4. **Learned PHS model and regularized trajectory loss (Equations (13)--(14))**: parameterized
   port-Hamiltonian models and the $L_2$-regularized multi-step prediction loss.

## Main declarations

- `Papers.arxiv_2604_13297.dotProduct_mulVec_eq_zero_of_skewSymmetric`,
  `Papers.arxiv_2604_13297.skewSymmetricParam`,
  `Papers.arxiv_2604_13297.dissipativeParam`,
  `Papers.arxiv_2604_13297.posSemidef_dissipativeParam`,
  `Papers.arxiv_2604_13297.posDef_dissipativeParam_of_vecMul_injective`.
- `Papers.arxiv_2604_13297.PortHamiltonianSystem`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.stateField`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.outputMap`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.autonomousField`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.dissipationRate`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.supplyRate`.
- `Papers.arxiv_2604_13297.PortHamiltonianSystem.inner_gradient_stateField_eq`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.inner_gradient_autonomousField_eq`,
  `PortHamiltonianSystem.IsTrajectoryOn`,
  `PortHamiltonianSystem.IsAutonomousTrajectoryOn`,
  `PortHamiltonianSystem.IsTrajectoryOn.hasDerivWithinAt_hamiltonian`,
  `PortHamiltonianSystem.IsAutonomousTrajectoryOn.hasDerivWithinAt_hamiltonian`,
  `PortHamiltonianSystem.IsAutonomousTrajectoryOn.antitoneOn_hamiltonian`.
- `Papers.arxiv_2604_13297.PortHamiltonianSystem.IsEquilibrium`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.IsLyapunovStable`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.isLyapunovStable_iff`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.IsAsymptoticallyStable`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.isAsymptoticallyStable_iff`.
- `Papers.arxiv_2604_13297.learnedPHS`,
  `Papers.arxiv_2604_13297.trainingLoss`.

## Source correspondence

In `2-ProblemStatement.tex` and
`3-Data-drivenModelReduction.tex` (`arXiv:2604.13297v1`):
- Equation (1) (`2-ProblemStatement.tex:6-15`): `PortHamiltonianSystem`,
  `PortHamiltonianSystem.stateField`, `PortHamiltonianSystem.outputMap`,
  `PortHamiltonianSystem.IsTrajectoryOn`.
- Equation (3) (`2-ProblemStatement.tex:23-33`): `dotProduct_mulVec_eq_zero_of_skewSymmetric`,
  `PortHamiltonianSystem.inner_gradient_stateField_eq`,
  `PortHamiltonianSystem.IsTrajectoryOn.hasDerivWithinAt_hamiltonian`,
  `PortHamiltonianSystem.IsTrajectoryOn.derivWithin_hamiltonian_le_supplyRate`.
- Equation (4) (`2-ProblemStatement.tex:43-52`): `PortHamiltonianSystem.autonomousField`,
  `PortHamiltonianSystem.IsAutonomousTrajectoryOn`,
  `PortHamiltonianSystem.IsAutonomousTrajectoryOn.hasDerivWithinAt_hamiltonian`,
  `PortHamiltonianSystem.IsAutonomousTrajectoryOn.antitoneOn_hamiltonian`.
- Definition 1 (`2-ProblemStatement.tex:55-58`): `PortHamiltonianSystem.IsEquilibrium`,
  `PortHamiltonianSystem.isEquilibrium_iff_mulVec_eq_zero`,
  `PortHamiltonianSystem.isEquilibrium_of_gradient_eq_zero`.
- Definition 2 (`2-ProblemStatement.tex:59-68`): `PortHamiltonianSystem.IsLyapunovStable`,
  `PortHamiltonianSystem.isLyapunovStable_iff`,
  `PortHamiltonianSystem.IsAsymptoticallyStable`,
  `PortHamiltonianSystem.isAsymptoticallyStable_iff`.
- Equation (13) (`3-Data-drivenModelReduction.tex:174`): `skewSymmetricParam`,
  `dissipativeParam`, `learnedPHS`.
- Equation (14) (`3-Data-drivenModelReduction.tex:195`): `trainingLoss`, `trainingLoss_nonneg`.
-/

public section

namespace Papers.arxiv_2604_13297

open Matrix Filter Topology
open scoped RealInnerProductSpace Gradient

noncomputable section

/-! ### 1. Skew-Symmetric and Dissipative Matrix Parameterizations -/

section MatrixParameterizations

variable {n m : Type*}

/-- Structure-preserving skew-symmetric matrix parameterization $J = T_J - T_J^\top$ from
Section III-C. -/
@[expose]
def skewSymmetricParam (T_J : Matrix n n ℝ) : Matrix n n ℝ :=
  T_J - T_Jᵀ

theorem skewSymmetricParam_def (T_J : Matrix n n ℝ) :
    skewSymmetricParam T_J = T_J - T_Jᵀ :=
  rfl

@[simp]
theorem skewSymmetricParam_apply (T_J : Matrix n n ℝ) (i j : n) :
    skewSymmetricParam T_J i j = T_J i j - T_J j i :=
  rfl

/-- For any square matrix $T_J$, the parameterized interconnection matrix
$J = T_J - T_J^\top$ is skew-symmetric. -/
@[simp]
theorem transpose_skewSymmetricParam (T_J : Matrix n n ℝ) :
    (skewSymmetricParam T_J)ᵀ = -skewSymmetricParam T_J := by
  simp [skewSymmetricParam, transpose_sub]

/-- The quadratic form of a real skew-symmetric matrix $J^\top = -J$ vanishes identically:
$v^\top J v = 0$ for all $v \in \mathbb{R}^n$. -/
theorem dotProduct_mulVec_eq_zero_of_skewSymmetric [Fintype n] {J : Matrix n n ℝ}
    (hJ : Jᵀ = -J) (v : n → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [hJ, neg_mulVec, neg_dotProduct, dotProduct_comm (J *ᵥ v) v] at h1
  linarith

/-- The quadratic form of `skewSymmetricParam T_J` vanishes identically. -/
@[simp]
theorem dotProduct_mulVec_skewSymmetricParam [Fintype n] (T_J : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (skewSymmetricParam T_J *ᵥ v) = 0 :=
  dotProduct_mulVec_eq_zero_of_skewSymmetric (transpose_skewSymmetricParam T_J) v

/-- Structure-preserving dissipative matrix parameterization $R = T_R T_R^\top$ from
Section III-C. -/
@[expose]
def dissipativeParam [Fintype m] (T_R : Matrix n m ℝ) : Matrix n n ℝ :=
  T_R * T_Rᵀ

theorem dissipativeParam_def [Fintype m] (T_R : Matrix n m ℝ) :
    dissipativeParam T_R = T_R * T_Rᵀ :=
  rfl

/-- For any matrix $T_R$, `dissipativeParam T_R` is symmetric. -/
@[simp]
theorem transpose_dissipativeParam [Fintype m] (T_R : Matrix n m ℝ) :
    (dissipativeParam T_R)ᵀ = dissipativeParam T_R := by
  simp [dissipativeParam, transpose_mul]

/-- The quadratic form of $R = T_R T_R^\top$ equals $\|T_R^\top v\|_2^2$. -/
theorem dotProduct_mulVec_dissipativeParam_eq [Fintype n] [Fintype m]
    (T_R : Matrix n m ℝ) (v : n → ℝ) :
    v ⬝ᵥ (dissipativeParam T_R *ᵥ v) = (T_Rᵀ *ᵥ v) ⬝ᵥ (T_Rᵀ *ᵥ v) := by
  rw [dissipativeParam, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- For any matrix $T_R$, $R = T_R T_R^\top$ is positive semidefinite. -/
theorem posSemidef_dissipativeParam [Finite n] [Fintype m] (T_R : Matrix n m ℝ) :
    (dissipativeParam T_R).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (transpose_dissipativeParam T_R) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_dissipativeParam_eq]
  exact dotProduct_self_star_nonneg (T_Rᵀ *ᵥ x)

/-- The quadratic form of $R = T_R T_R^\top$ is nonnegative. -/
theorem dotProduct_mulVec_dissipativeParam_nonneg [Fintype n] [Fintype m]
    (T_R : Matrix n m ℝ) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ (dissipativeParam T_R *ᵥ v) :=
  (posSemidef_dissipativeParam T_R).dotProduct_mulVec_nonneg v

/-- If $T_R^\top$ has injective matrix-vector multiplication (equivalently $T_R$ has injective
vector-matrix multiplication, e.g. when $T_R$ is nonsingular lower triangular), then
$R = T_R T_R^\top$ is positive definite. -/
theorem posDef_dissipativeParam_of_vecMul_injective [Fintype n] [Fintype m] {T_R : Matrix n m ℝ}
    (hT : Function.Injective T_R.vecMul) :
    (dissipativeParam T_R).PosDef := by
  simpa [dissipativeParam] using PosDef.mul_conjTranspose_self T_R hT

end MatrixParameterizations

/-! ### 2. Nonlinear Port-Hamiltonian Systems and Energy Dissipation Balance -/

section PortHamiltonianSystem

/-- A nonlinear port-Hamiltonian system (PHS) with state space $\mathbb{R}^n$ (`EuclideanSpace ℝ n`)
and $m$-dimensional input/output port space $\mathbb{R}^m$ (`EuclideanSpace ℝ m`), corresponding to
Equation (1):
$$
\begin{cases}
  \dot{\mathbf{x}} = (J(\mathbf{x}) - R(\mathbf{x})) \nabla_{\mathbf{x}} H(\mathbf{x})
    + G(\mathbf{x}) \mathbf{u}, \\
  \mathbf{y} = G^\top(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x}),
\end{cases}
$$
where $H : \mathbb{R}^n \to \mathbb{R}_{\ge 0}$ is the Hamiltonian energy function,
$J(\mathbf{x}) = -J^\top(\mathbf{x})$ is the skew-symmetric interconnection matrix,
$0 \preceq R(\mathbf{x}) = R^\top(\mathbf{x})$ is the symmetric positive semidefinite dissipation
matrix, and $G(\mathbf{x}) \in \mathbb{R}^{n \times m}$ is the port matrix. -/
@[ext]
structure PortHamiltonianSystem (n m : Type*) [Fintype n] [Fintype m] where
  /-- Hamiltonian internal energy function $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : EuclideanSpace ℝ n → ℝ
  /-- State-dependent interconnection structure matrix
  $J(\mathbf{x}) \in \mathbb{R}^{n \times n}$. -/
  J : EuclideanSpace ℝ n → Matrix n n ℝ
  /-- State-dependent resistive dissipation matrix $R(\mathbf{x}) \in \mathbb{R}^{n \times n}$. -/
  R : EuclideanSpace ℝ n → Matrix n n ℝ
  /-- State-dependent input/output port matrix $G(\mathbf{x}) \in \mathbb{R}^{n \times m}$. -/
  G : EuclideanSpace ℝ n → Matrix n m ℝ
  /-- The Hamiltonian takes nonnegative values $H(\mathbf{x}) \ge 0$. -/
  hamiltonian_nonneg : ∀ x, 0 ≤ H x
  /-- The interconnection matrix is skew-symmetric: $J(\mathbf{x})^\top = -J(\mathbf{x})$. -/
  skewSymmetric_J : ∀ x, (J x)ᵀ = -J x
  /-- The dissipation matrix is symmetric positive semidefinite: $R(\mathbf{x}) \succeq 0$. -/
  posSemidef_R : ∀ x, (R x).PosSemidef

namespace PortHamiltonianSystem

variable {n m : Type*} [Fintype n] [Fintype m] (S : PortHamiltonianSystem n m)

/-- The dissipation matrix $R(\mathbf{x})$ of a PHS is symmetric at every state $\mathbf{x}$. -/
@[simp]
theorem transpose_R (x : EuclideanSpace ℝ n) : (S.R x)ᵀ = S.R x :=
  (S.posSemidef_R x).isHermitian

/-- Controlled state vector field of the PHS (Equation (1a)):
$(J(\mathbf{x}) - R(\mathbf{x})) \nabla_{\mathbf{x}} H(\mathbf{x}) + G(\mathbf{x})\mathbf{u}$. -/
@[expose]
def stateField (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 ((S.J x - S.R x) *ᵥ (∇ S.H x).ofLp + S.G x *ᵥ u.ofLp)

theorem stateField_def (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    S.stateField x u =
      WithLp.toLp 2 ((S.J x - S.R x) *ᵥ (∇ S.H x).ofLp + S.G x *ᵥ u.ofLp) :=
  rfl

@[simp]
theorem ofLp_stateField (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    (S.stateField x u).ofLp = (S.J x - S.R x) *ᵥ (∇ S.H x).ofLp + S.G x *ᵥ u.ofLp :=
  rfl

/-- Port output map of the PHS (Equation (1b)):
$\mathbf{y} = G^\top(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x})$. -/
@[expose]
def outputMap (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 ((S.G x)ᵀ *ᵥ (∇ S.H x).ofLp)

theorem outputMap_def (x : EuclideanSpace ℝ n) :
    S.outputMap x = WithLp.toLp 2 ((S.G x)ᵀ *ᵥ (∇ S.H x).ofLp) :=
  rfl

@[simp]
theorem ofLp_outputMap (x : EuclideanSpace ℝ n) :
    (S.outputMap x).ofLp = (S.G x)ᵀ *ᵥ (∇ S.H x).ofLp :=
  rfl

/-- Autonomous state vector field of the PHS obtained by setting $\mathbf{u} = \mathbf{0}$
(Equation (4)):
$\dot{\mathbf{x}} = (J(\mathbf{x}) - R(\mathbf{x})) \nabla_{\mathbf{x}} H(\mathbf{x})$. -/
@[expose]
def autonomousField (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 ((S.J x - S.R x) *ᵥ (∇ S.H x).ofLp)

theorem autonomousField_def (x : EuclideanSpace ℝ n) :
    S.autonomousField x = WithLp.toLp 2 ((S.J x - S.R x) *ᵥ (∇ S.H x).ofLp) :=
  rfl

@[simp]
theorem ofLp_autonomousField (x : EuclideanSpace ℝ n) :
    (S.autonomousField x).ofLp = (S.J x - S.R x) *ᵥ (∇ S.H x).ofLp :=
  rfl

/-- Setting $\mathbf{u} = \mathbf{0}$ in the controlled PHS state vector field recovers the
autonomous PHS vector field. -/
@[simp]
theorem stateField_zero_right (x : EuclideanSpace ℝ n) :
    S.stateField x 0 = S.autonomousField x := by
  ext i
  simp [stateField, autonomousField]

/-- Resistive energy dissipation rate
$\nabla_{\mathbf{x}}^\top H(\mathbf{x}) R(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x})$ at state
$\mathbf{x}$. -/
@[expose]
def dissipationRate (x : EuclideanSpace ℝ n) : ℝ :=
  (∇ S.H x).ofLp ⬝ᵥ (S.R x *ᵥ (∇ S.H x).ofLp)

theorem dissipationRate_def (x : EuclideanSpace ℝ n) :
    S.dissipationRate x = (∇ S.H x).ofLp ⬝ᵥ (S.R x *ᵥ (∇ S.H x).ofLp) :=
  rfl

/-- Because $R(\mathbf{x}) \succeq 0$, the resistive dissipation rate is always nonnegative. -/
theorem dissipationRate_nonneg (x : EuclideanSpace ℝ n) :
    0 ≤ S.dissipationRate x :=
  (S.posSemidef_R x).dotProduct_mulVec_nonneg (∇ S.H x).ofLp

/-- Since $R(\mathbf{x}) \succeq 0$, the resistive dissipation rate vanishes if and only if
$R(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x}) = \mathbf{0}$. -/
theorem dissipationRate_eq_zero_iff (x : EuclideanSpace ℝ n) :
    S.dissipationRate x = 0 ↔ S.R x *ᵥ (∇ S.H x).ofLp = 0 :=
  (S.posSemidef_R x).dotProduct_mulVec_zero_iff

/-- When $R(\mathbf{x}) \succ 0$ and $\nabla_{\mathbf{x}} H(\mathbf{x}) \neq \mathbf{0}$, the
resistive dissipation rate is strictly positive. -/
theorem dissipationRate_pos_of_posDef {S : PortHamiltonianSystem n m} {x : EuclideanSpace ℝ n}
    (hR : (S.R x).PosDef) (hgrad : ∇ S.H x ≠ 0) :
    0 < S.dissipationRate x := by
  apply hR.dotProduct_mulVec_pos
  intro h0
  apply hgrad
  exact (WithLp.equiv 2 (n → ℝ)).injective h0

/-- External port supply rate $\mathbf{u}^\top \mathbf{y}$ at state $\mathbf{x}$ and input
$\mathbf{u}$. -/
@[expose]
def supplyRate (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : ℝ :=
  ⟪u, S.outputMap x⟫

theorem supplyRate_def (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    S.supplyRate x u = ⟪u, S.outputMap x⟫ :=
  rfl

@[simp]
theorem supplyRate_zero_right (x : EuclideanSpace ℝ n) :
    S.supplyRate x 0 = 0 := by
  simp [supplyRate]

/-- The port coupling term $\nabla_{\mathbf{x}}^\top H(\mathbf{x}) G(\mathbf{x}) \mathbf{u}$ equals
the supply rate $\mathbf{u}^\top \mathbf{y}$. -/
theorem inner_gradient_port_eq_supplyRate (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    (∇ S.H x).ofLp ⬝ᵥ (S.G x *ᵥ u.ofLp) = S.supplyRate x u := by
  rw [supplyRate, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_outputMap,
    dotProduct_mulVec, ← mulVec_transpose]

/-- Pointwise energy balance identity (Equation (3)):
$$
\nabla_{\mathbf{x}}^\top H(\mathbf{x}) \bigl((J(\mathbf{x}) - R(\mathbf{x}))
  \nabla_{\mathbf{x}} H(\mathbf{x}) + G(\mathbf{x})\mathbf{u}\bigr)
= -\nabla_{\mathbf{x}}^\top H(\mathbf{x}) R(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x})
  + \mathbf{u}^\top \mathbf{y}.
$$ -/
theorem inner_gradient_stateField_eq (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    ⟪∇ S.H x, S.stateField x u⟫ = -S.dissipationRate x + S.supplyRate x u := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_stateField,
    dotProduct_add, sub_mulVec, dotProduct_sub,
    dotProduct_mulVec_eq_zero_of_skewSymmetric (S.skewSymmetric_J x),
    zero_sub, dissipationRate, inner_gradient_port_eq_supplyRate]

/-- Pointwise passivity / dissipation inequality for the controlled PHS:
$\langle \nabla_{\mathbf{x}} H(\mathbf{x}), \dot{\mathbf{x}} \rangle
\le \mathbf{u}^\top \mathbf{y}$. -/
theorem inner_gradient_stateField_le_supplyRate (x : EuclideanSpace ℝ n)
    (u : EuclideanSpace ℝ m) :
    ⟪∇ S.H x, S.stateField x u⟫ ≤ S.supplyRate x u := by
  rw [S.inner_gradient_stateField_eq]
  linarith [S.dissipationRate_nonneg x]

/-- Pointwise autonomous energy dissipation identity: when $\mathbf{u} = \mathbf{0}$,
$\langle \nabla_{\mathbf{x}} H(\mathbf{x}), (J(\mathbf{x}) - R(\mathbf{x}))
\nabla_{\mathbf{x}} H(\mathbf{x}) \rangle =
-\nabla_{\mathbf{x}}^\top H(\mathbf{x}) R(\mathbf{x}) \nabla_{\mathbf{x}} H(\mathbf{x})$. -/
theorem inner_gradient_autonomousField_eq (x : EuclideanSpace ℝ n) :
    ⟪∇ S.H x, S.autonomousField x⟫ = -S.dissipationRate x := by
  simpa using S.inner_gradient_stateField_eq x 0

/-- Pointwise autonomous dissipation inequality:
$\langle \nabla_{\mathbf{x}} H(\mathbf{x}),
(J(\mathbf{x}) - R(\mathbf{x})) \nabla_{\mathbf{x}} H(\mathbf{x}) \rangle \le 0$. -/
theorem inner_gradient_autonomousField_nonpos (x : EuclideanSpace ℝ n) :
    ⟪∇ S.H x, S.autonomousField x⟫ ≤ 0 := by
  rw [S.inner_gradient_autonomousField_eq]
  linarith [S.dissipationRate_nonneg x]

/-- Predicate stating that $\mathbf{x} : \mathbb{R} \to \mathbb{R}^n$ is a solution trajectory of
the controlled PHS (Equation (1)) on $s \subseteq \mathbb{R}$ under input signal
$\mathbf{u} : \mathbb{R} \to \mathbb{R}^m$. -/
@[expose]
def IsTrajectoryOn (x : ℝ → EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (S.stateField (x t) (u t)) s t

/-- Predicate stating that $\mathbf{x} : \mathbb{R} \to \mathbb{R}^n$ is a solution trajectory of
the autonomous PHS (Equation (4), $\mathbf{u} = \mathbf{0}$) on $s \subseteq \mathbb{R}$. -/
@[expose]
def IsAutonomousTrajectoryOn (x : ℝ → EuclideanSpace ℝ n) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (S.autonomousField (x t)) s t

@[simp]
theorem isTrajectoryOn_zero_iff (x : ℝ → EuclideanSpace ℝ n) (s : Set ℝ) :
    S.IsTrajectoryOn x (fun _ ↦ 0) s ↔ S.IsAutonomousTrajectoryOn x s := by
  simp [IsTrajectoryOn, IsAutonomousTrajectoryOn]

theorem IsTrajectoryOn.continuousOn {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {u : ℝ → EuclideanSpace ℝ m} {s : Set ℝ}
    (hx : S.IsTrajectoryOn x u s) : ContinuousOn x s :=
  fun t ht ↦ (hx t ht).continuousWithinAt

theorem IsAutonomousTrajectoryOn.continuousOn {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {s : Set ℝ}
    (hx : S.IsAutonomousTrajectoryOn x s) : ContinuousOn x s :=
  fun t ht ↦ (hx t ht).continuousWithinAt

theorem IsTrajectoryOn.mono {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {u : ℝ → EuclideanSpace ℝ m} {s s' : Set ℝ}
    (hx : S.IsTrajectoryOn x u s) (hss' : s' ⊆ s) :
    S.IsTrajectoryOn x u s' :=
  fun t ht ↦ (hx t (hss' ht)).mono hss'

theorem IsAutonomousTrajectoryOn.mono {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {s s' : Set ℝ}
    (hx : S.IsAutonomousTrajectoryOn x s) (hss' : s' ⊆ s) :
    S.IsAutonomousTrajectoryOn x s' :=
  fun t ht ↦ (hx t (hss' ht)).mono hss'

/-- Energy balance equation (Equation (3)) along a trajectory of the
controlled PHS on $s \subseteq \mathbb{R}$:
$\frac{d}{dt} H(\mathbf{x}(t)) = -\nabla_{\mathbf{x}}^\top H(\mathbf{x}(t)) R(\mathbf{x}(t))
\nabla_{\mathbf{x}} H(\mathbf{x}(t)) + \mathbf{u}(t)^\top \mathbf{y}(t)$. -/
theorem IsTrajectoryOn.hasDerivWithinAt_hamiltonian {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {u : ℝ → EuclideanSpace ℝ m} {s : Set ℝ}
    (hx : S.IsTrajectoryOn x u s) {t : ℝ} (ht : t ∈ s) (hH : DifferentiableAt ℝ S.H (x t)) :
    HasDerivWithinAt (fun τ ↦ S.H (x τ))
      (-S.dissipationRate (x t) + S.supplyRate (x t) (u t)) s t := by
  have hchain : HasDerivWithinAt (fun τ ↦ S.H (x τ))
      (fderiv ℝ S.H (x t) (S.stateField (x t) (u t))) s t :=
    HasFDerivAt.comp_hasDerivWithinAt t hH.hasFDerivAt (hx t ht)
  rwa [← inner_gradient_left, S.inner_gradient_stateField_eq] at hchain

/-- Dissipativity inequality along a controlled PHS trajectory on $s \subseteq \mathbb{R}$:
$\frac{d}{dt} H(\mathbf{x}(t)) \le \mathbf{u}(t)^\top \mathbf{y}(t)$. -/
theorem IsTrajectoryOn.derivWithin_hamiltonian_le_supplyRate {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {u : ℝ → EuclideanSpace ℝ m} {s : Set ℝ}
    (hx : S.IsTrajectoryOn x u s) {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hH : DifferentiableAt ℝ S.H (x t)) :
    derivWithin (fun τ ↦ S.H (x τ)) s t ≤ S.supplyRate (x t) (u t) := by
  rw [(hx.hasDerivWithinAt_hamiltonian ht hH).derivWithin hs]
  linarith [S.dissipationRate_nonneg (x t)]

/-- Autonomous energy dissipation identity along a trajectory of Equation (4) on
$s \subseteq \mathbb{R}$:
$\frac{d}{dt} H(\mathbf{x}(t)) = -\nabla_{\mathbf{x}}^\top H(\mathbf{x}(t)) R(\mathbf{x}(t))
\nabla_{\mathbf{x}} H(\mathbf{x}(t))$. -/
theorem IsAutonomousTrajectoryOn.hasDerivWithinAt_hamiltonian {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {s : Set ℝ}
    (hx : S.IsAutonomousTrajectoryOn x s) {t : ℝ} (ht : t ∈ s)
    (hH : DifferentiableAt ℝ S.H (x t)) :
    HasDerivWithinAt (fun τ ↦ S.H (x τ)) (-S.dissipationRate (x t)) s t := by
  have htr : S.IsTrajectoryOn x (fun _ ↦ 0) s := (S.isTrajectoryOn_zero_iff x s).mpr hx
  simpa using htr.hasDerivWithinAt_hamiltonian ht hH

/-- Autonomous dissipation inequality $\dot{H}(\mathbf{x}(t)) \le 0$ along any trajectory of the
autonomous PHS (Equation (4)) on $s \subseteq \mathbb{R}$. -/
theorem IsAutonomousTrajectoryOn.derivWithin_hamiltonian_nonpos {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {s : Set ℝ}
    (hx : S.IsAutonomousTrajectoryOn x s) {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hH : DifferentiableAt ℝ S.H (x t)) :
    derivWithin (fun τ ↦ S.H (x τ)) s t ≤ 0 := by
  rw [(hx.hasDerivWithinAt_hamiltonian ht hH).derivWithin hs]
  linarith [S.dissipationRate_nonneg (x t)]

/-- Along any autonomous trajectory of a PHS with differentiable Hamiltonian $H$ on a convex
interval $s \subseteq \mathbb{R}$, the stored energy $t \mapsto H(\mathbf{x}(t))$ is
non-increasing (`AntitoneOn`). -/
theorem IsAutonomousTrajectoryOn.antitoneOn_hamiltonian {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {s : Set ℝ}
    (hx : S.IsAutonomousTrajectoryOn x s) (hs : Convex ℝ s) (hH : Differentiable ℝ S.H) :
    AntitoneOn (fun t ↦ S.H (x t)) s := by
  have hderiv : ∀ t ∈ interior s,
      HasDerivAt (fun τ ↦ S.H (x τ)) (-S.dissipationRate (x t)) t := by
    intro t ht
    have hdx : HasDerivAt x (S.autonomousField (x t)) t :=
      (hx t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    have hchain : HasDerivAt (fun τ ↦ S.H (x τ))
        (fderiv ℝ S.H (x t) (S.autonomousField (x t))) t :=
      HasFDerivAt.comp_hasDerivAt t (hH (x t)).hasFDerivAt hdx
    rwa [← inner_gradient_left, S.inner_gradient_autonomousField_eq] at hchain
  refine antitoneOn_of_deriv_nonpos hs (hH.continuous.comp_continuousOn hx.continuousOn)
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hderiv t ht).deriv]
  linarith [S.dissipationRate_nonneg (x t)]

/-! ### 3. Equilibria and Lyapunov Stability (Definitions 1 and 2) -/

/-- Definition 1: $\mathbf{x}_{\mathrm{eq}}$ is an equilibrium point of
the autonomous PHS (Equation (4)) if
$(J(\mathbf{x}_{\mathrm{eq}}) - R(\mathbf{x}_{\mathrm{eq}})) \nabla_{\mathbf{x}}
H(\mathbf{x}_{\mathrm{eq}}) = \mathbf{0}$. -/
@[expose]
def IsEquilibrium (x_eq : EuclideanSpace ℝ n) : Prop :=
  S.autonomousField x_eq = 0

theorem isEquilibrium_def (x_eq : EuclideanSpace ℝ n) :
    S.IsEquilibrium x_eq ↔ S.autonomousField x_eq = 0 :=
  Iff.rfl

@[simp]
theorem isEquilibrium_iff_mulVec_eq_zero (x_eq : EuclideanSpace ℝ n) :
    S.IsEquilibrium x_eq ↔ (S.J x_eq - S.R x_eq) *ᵥ (∇ S.H x_eq).ofLp = 0 := by
  rw [IsEquilibrium, ← (WithLp.equiv 2 (n → ℝ)).injective.eq_iff]
  rfl

/-- Any critical point of the Hamiltonian ($\nabla_{\mathbf{x}} H(\mathbf{x}_{\mathrm{eq}}) =
\mathbf{0}$) is an equilibrium point of the autonomous PHS. -/
theorem isEquilibrium_of_gradient_eq_zero {S : PortHamiltonianSystem n m}
    {x_eq : EuclideanSpace ℝ n} (h : ∇ S.H x_eq = 0) : S.IsEquilibrium x_eq := by
  rw [isEquilibrium_iff_mulVec_eq_zero, h]
  simp

/-- The constant curve $t \mapsto \mathbf{x}_{\mathrm{eq}}$ is an autonomous trajectory of the PHS
on a nonempty set $s \subseteq \mathbb{R}$ of unique differentiability if and only if
$\mathbf{x}_{\mathrm{eq}}$ is an equilibrium point. -/
theorem isAutonomousTrajectoryOn_const_iff (x_eq : EuclideanSpace ℝ n)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hne : s.Nonempty) :
    S.IsAutonomousTrajectoryOn (fun _ ↦ x_eq) s ↔ S.IsEquilibrium x_eq := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := hne
    have h1 := (h t ht).derivWithin (hs t ht)
    have h2 := (hasDerivWithinAt_const t s x_eq).derivWithin (hs t ht)
    exact h1.symm.trans h2
  · intro h t _
    rw [IsEquilibrium] at h
    rw [h]
    exact hasDerivWithinAt_const t s x_eq

private theorem IsAutonomousTrajectoryOn.to_localForwardODESol {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} {t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    (hx : S.IsAutonomousTrajectoryOn x (Set.Icc t₀ T)) :
    ODE.IsLocalForwardODESol S.autonomousField Set.univ (x t₀) (T - t₀) (fun s ↦ x (s + t₀)) := by
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ + t₀) (Set.Icc 0 (T - t₀)) (Set.Icc t₀ T) :=
    fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨sub_nonneg.mpr ht₀, by simp, fun _ _ ↦ Set.mem_univ _, fun s hs ↦ ?_⟩
  simpa only [one_smul, Function.comp_def] using
    (hx (s + t₀) (hmaps hs)).scomp s ((hasDerivAt_id' s).add_const t₀).hasDerivWithinAt hmaps

private theorem IsAutonomousTrajectoryOn.to_globalForwardODESol {S : PortHamiltonianSystem n m}
    {x : ℝ → EuclideanSpace ℝ n} (t₀ : ℝ)
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀)) :
    ODE.IsGlobalForwardODESol S.autonomousField Set.univ (x t₀) (fun s ↦ x (s + t₀)) := by
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ + t₀) (Set.Ici 0) (Set.Ici t₀) :=
    fun τ hτ ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hτ])
  refine ⟨by simp, fun _ _ ↦ Set.mem_univ _, fun s hs ↦ ?_⟩
  simpa only [one_smul, Function.comp_def] using
    (hx (s + t₀) (hmaps hs)).scomp s ((hasDerivAt_id' s).add_const t₀).hasDerivWithinAt hmaps

/-- Definition 2 (`2-ProblemStatement.tex:59-68`, first part): The autonomous PHS (Equation (4)) has
a (uniformly) Lyapunov-stable equilibrium at $\mathbf{x}_{\mathrm{eq}}$ in the canonical forward-ODE
sense (`ODE.IsLyapunovStable`). -/
abbrev IsLyapunovStable (x_eq : EuclideanSpace ℝ n) : Prop :=
  ODE.IsLyapunovStable S.autonomousField x_eq

theorem IsLyapunovStable.isEquilibrium {S : PortHamiltonianSystem n m}
    {x_eq : EuclideanSpace ℝ n} (h : S.IsLyapunovStable x_eq) : S.IsEquilibrium x_eq :=
  h.apply_eq_zero

/-- Equivalence between canonical `ODE.IsLyapunovStable` and the Definition 2
forward local trajectory formulation on arbitrary compact intervals $[t_0, T]$ with
$t_0 \le T$. -/
theorem isLyapunovStable_iff (x_eq : EuclideanSpace ℝ n) :
    S.IsLyapunovStable x_eq ↔
      S.IsEquilibrium x_eq ∧
        ∀ ε > 0, ∃ δ > 0, ∀ t₀ T : ℝ, t₀ ≤ T → ∀ x : ℝ → EuclideanSpace ℝ n,
          S.IsAutonomousTrajectoryOn x (Set.Icc t₀ T) → ‖x t₀ - x_eq‖ < δ →
            ∀ t ∈ Set.Icc t₀ T, ‖x t - x_eq‖ ≤ ε := by
  constructor
  · intro h
    refine ⟨h.isEquilibrium, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hstab⟩ := h.2 ε hε
    refine ⟨δ, hδ, fun t₀ T ht₀ x hx hinit t ht ↦ ?_⟩
    have hy : ODE.IsLocalForwardODESol S.autonomousField Set.univ
        ((fun s ↦ x (s + t₀)) 0) (T - t₀) (fun s ↦ x (s + t₀)) := by
      simpa only [zero_add] using hx.to_localForwardODESol ht₀
    have hlt := hstab (T - t₀) (sub_nonneg.mpr ht₀) (fun s ↦ x (s + t₀)) hy
      (by simpa only [zero_add] using hinit) (t - t₀)
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
    rw [sub_add_cancel] at hlt
    exact hlt.le
  · rintro ⟨heq, hstab⟩
    refine ⟨heq, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := hstab (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun T hT x hx hinit t ht ↦ ?_⟩
    have hle := hbound 0 T hT x (fun s hs ↦ hx.hasDerivWithinAt hs)
      (lt_of_lt_of_le hinit (min_le_left δ (ε / 2))) t ht
    linarith

/-- Under `IsLyapunovStable`, any local forward autonomous trajectory on $[t_0, T]$ starting
within $\delta$ of $\mathbf{x}_{\mathrm{eq}}$ satisfies
$\|\mathbf{x}(t) - \mathbf{x}_{\mathrm{eq}}\|_2 \le \epsilon$ for all $t \in [t_0, T]$. -/
theorem IsLyapunovStable.forall_mem_Icc_of_lt {S : PortHamiltonianSystem n m}
    {x_eq : EuclideanSpace ℝ n} (h : S.IsLyapunovStable x_eq) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t₀ T : ℝ, t₀ ≤ T → ∀ x : ℝ → EuclideanSpace ℝ n,
      S.IsAutonomousTrajectoryOn x (Set.Icc t₀ T) → ‖x t₀ - x_eq‖ < δ →
        ∀ t ∈ Set.Icc t₀ T, ‖x t - x_eq‖ ≤ ε :=
  ((S.isLyapunovStable_iff x_eq).mp h).2 ε hε

/-- Under `IsLyapunovStable`, any forward autonomous trajectory on $[t_0, \infty)$ starting
within $\delta$ of $\mathbf{x}_{\mathrm{eq}}$ satisfies
$\|\mathbf{x}(t) - \mathbf{x}_{\mathrm{eq}}\|_2 \le \epsilon$ for all $t \ge t_0$. -/
theorem IsLyapunovStable.forall_ge_of_lt {S : PortHamiltonianSystem n m}
    {x_eq : EuclideanSpace ℝ n} (h : S.IsLyapunovStable x_eq) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t₀ : ℝ, ∀ x : ℝ → EuclideanSpace ℝ n,
      S.IsAutonomousTrajectoryOn x (Set.Ici t₀) → ‖x t₀ - x_eq‖ < δ →
        ∀ t ≥ t₀, ‖x t - x_eq‖ ≤ ε := by
  obtain ⟨δ, hδ, hstab⟩ := h.forall_mem_Icc_of_lt hε
  refine ⟨δ, hδ, fun t₀ x hx ht₀ t ht ↦ ?_⟩
  exact hstab t₀ t ht x (hx.mono fun _ hτ ↦ hτ.1) ht₀ t ⟨ht, le_rfl⟩

/-- Definition 2 (`2-ProblemStatement.tex:59-68`, second part): An equilibrium
$\mathbf{x}_{\mathrm{eq}}$ of the autonomous PHS (Equation (4)) is (locally) asymptotically stable
in the canonical forward-ODE sense (`ODE.IsLocallyAsymptoticallyStable`). -/
abbrev IsAsymptoticallyStable (x_eq : EuclideanSpace ℝ n) : Prop :=
  ODE.IsLocallyAsymptoticallyStable S.autonomousField x_eq

theorem IsAsymptoticallyStable.isLyapunovStable {S : PortHamiltonianSystem n m}
    {x_eq : EuclideanSpace ℝ n} (h : S.IsAsymptoticallyStable x_eq) : S.IsLyapunovStable x_eq :=
  h.1

theorem IsAsymptoticallyStable.isEquilibrium {S : PortHamiltonianSystem n m}
    {x_eq : EuclideanSpace ℝ n} (h : S.IsAsymptoticallyStable x_eq) : S.IsEquilibrium x_eq :=
  h.1.1

/-- Equivalence between canonical `ODE.IsLocallyAsymptoticallyStable` and the Definition 2
(`2-ProblemStatement.tex:59-68`, second part) forward-trajectory formulation on $[t_0, \infty)$:
an equilibrium $\mathbf{x}_{\mathrm{eq}}$ is asymptotically stable if and only if it is
Lyapunov-stable and there exists an attraction radius $\delta_0 > 0$ such that every forward
autonomous trajectory on $[t_0, \infty)$ starting within $\delta_0$ of $\mathbf{x}_{\mathrm{eq}}$
satisfies $\lim_{t \to \infty} \|\mathbf{x}(t) - \mathbf{x}_{\mathrm{eq}}\|_2 = 0$. -/
theorem isAsymptoticallyStable_iff (x_eq : EuclideanSpace ℝ n) :
    S.IsAsymptoticallyStable x_eq ↔
      S.IsLyapunovStable x_eq ∧
        ∃ δ₀ > 0, ∀ t₀ : ℝ, ∀ x : ℝ → EuclideanSpace ℝ n,
          S.IsAutonomousTrajectoryOn x (Set.Ici t₀) → ‖x t₀ - x_eq‖ < δ₀ →
            Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hlyap, δ₀, hδ₀, hattr⟩
    refine ⟨hlyap, δ₀, hδ₀, fun t₀ x hx hinit ↦ ?_⟩
    have hy : ODE.IsGlobalForwardODESol S.autonomousField Set.univ
        ((fun s ↦ x (s + t₀)) 0) (fun s ↦ x (s + t₀)) := by
      simpa only [zero_add] using hx.to_globalForwardODESol t₀
    have hlim : Tendsto (fun s ↦ ‖x (s + t₀) - x_eq‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (hattr (fun s ↦ x (s + t₀)) hy (by simpa only [zero_add] using hinit))
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + t₀, fun t ht ↦ by linarith⟩
    simpa only [Function.comp_def, sub_add_cancel] using hlim.comp hshift
  · rintro ⟨hlyap, δ₀, hδ₀, hattr⟩
    refine ⟨hlyap, δ₀, hδ₀, fun x hx hinit ↦ ?_⟩
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (hattr 0 x (fun t ht ↦ hx.hasDerivWithinAt ht) hinit)

end PortHamiltonianSystem

end PortHamiltonianSystem

/-! ### 4. Learned Port-Hamiltonian Model and Regularized Trajectory Loss (Section III-C) -/

section LearnedModel

variable {n m k p : Type*} [Fintype n] [Fintype m] [Fintype k] [Fintype p]

/-- Structure-preserving learned port-Hamiltonian model (Equation (13)) built from
a nonnegative neural Hamiltonian $\hat{H}$, skew-symmetric factor matrix field $T_J(\mathbf{x})$
producing $\hat{J}(\mathbf{x}) = T_J(\mathbf{x}) - T_J^\top(\mathbf{x})$, dissipative factor matrix
field $T_R(\mathbf{x})$ producing $\hat{R}(\mathbf{x}) = T_R(\mathbf{x}) T_R^\top(\mathbf{x})$, and
port matrix field $\hat{G}(\mathbf{x})$. -/
@[expose]
def learnedPHS (H_hat : EuclideanSpace ℝ n → ℝ) (hH : ∀ x, 0 ≤ H_hat x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) :
    PortHamiltonianSystem n m where
  H := H_hat
  J x := skewSymmetricParam (T_J x)
  R x := dissipativeParam (T_R x)
  G := G_hat
  hamiltonian_nonneg := hH
  skewSymmetric_J x := transpose_skewSymmetricParam (T_J x)
  posSemidef_R x := posSemidef_dissipativeParam (T_R x)

@[simp]
theorem learnedPHS_H (H_hat : EuclideanSpace ℝ n → ℝ) (hH : ∀ x, 0 ≤ H_hat x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) :
    (learnedPHS H_hat hH T_J T_R G_hat).H = H_hat :=
  rfl

@[simp]
theorem learnedPHS_J (H_hat : EuclideanSpace ℝ n → ℝ) (hH : ∀ x, 0 ≤ H_hat x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) (x : EuclideanSpace ℝ n) :
    (learnedPHS H_hat hH T_J T_R G_hat).J x = skewSymmetricParam (T_J x) :=
  rfl

@[simp]
theorem learnedPHS_R (H_hat : EuclideanSpace ℝ n → ℝ) (hH : ∀ x, 0 ≤ H_hat x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) (x : EuclideanSpace ℝ n) :
    (learnedPHS H_hat hH T_J T_R G_hat).R x = dissipativeParam (T_R x) :=
  rfl

@[simp]
theorem learnedPHS_G (H_hat : EuclideanSpace ℝ n → ℝ) (hH : ∀ x, 0 ≤ H_hat x)
    (T_J : EuclideanSpace ℝ n → Matrix n n ℝ)
    (T_R : EuclideanSpace ℝ n → Matrix n k ℝ)
    (G_hat : EuclideanSpace ℝ n → Matrix n m ℝ) :
    (learnedPHS H_hat hH T_J T_R G_hat).G = G_hat :=
  rfl

/-- The regularized trajectory training loss (Equation (14)):
$$
\mathcal{L} = \frac{1}{N_d} \sum_{k=0}^{N_d - 1} \|\hat{\mathbf{x}}_{k+1} - \mathbf{x}_{k+1}\|_2^2
  + \lambda \|\boldsymbol{\theta}\|_2^2.
$$ -/
@[expose]
def trainingLoss (N_d : ℕ) (x_hat x_true : Fin N_d → EuclideanSpace ℝ n)
    (lam : ℝ) (theta : EuclideanSpace ℝ p) : ℝ :=
  (N_d : ℝ)⁻¹ * (∑ i : Fin N_d, ‖x_hat i - x_true i‖ ^ 2) + lam * ‖theta‖ ^ 2

theorem trainingLoss_def (N_d : ℕ) (x_hat x_true : Fin N_d → EuclideanSpace ℝ n)
    (lam : ℝ) (theta : EuclideanSpace ℝ p) :
    trainingLoss N_d x_hat x_true lam theta =
      (N_d : ℝ)⁻¹ * (∑ i : Fin N_d, ‖x_hat i - x_true i‖ ^ 2) + lam * ‖theta‖ ^ 2 :=
  rfl

/-- For any regularization weight $\lambda \ge 0$, the training loss $\mathcal{L}$ is
nonnegative. -/
theorem trainingLoss_nonneg {N_d : ℕ} (x_hat x_true : Fin N_d → EuclideanSpace ℝ n)
    {lam : ℝ} (hlam : 0 ≤ lam) (theta : EuclideanSpace ℝ p) :
    0 ≤ trainingLoss N_d x_hat x_true lam theta := by
  unfold trainingLoss
  refine add_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_d)) ?_)
    (mul_nonneg hlam (sq_nonneg ‖theta‖))
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖x_hat i - x_true i‖

/-- When $N_d > 0$ and $\lambda > 0$, the regularized training loss vanishes if and only if all
predicted states match the ground-truth states ($\hat{\mathbf{x}} = \mathbf{x}$) and the parameter
vector is zero ($\boldsymbol{\theta} = \mathbf{0}$). -/
theorem trainingLoss_eq_zero_iff {N_d : ℕ} (hN : 0 < N_d)
    (x_hat x_true : Fin N_d → EuclideanSpace ℝ n)
    {lam : ℝ} (hlam : 0 < lam) (theta : EuclideanSpace ℝ p) :
    trainingLoss N_d x_hat x_true lam theta = 0 ↔ x_hat = x_true ∧ theta = 0 := by
  have hN' : (0 : ℝ) < (N_d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hsum_nonneg : 0 ≤ ∑ i : Fin N_d, ‖x_hat i - x_true i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  constructor
  · intro h
    unfold trainingLoss at h
    have h1 : (N_d : ℝ)⁻¹ * (∑ i : Fin N_d, ‖x_hat i - x_true i‖ ^ 2) = 0 := by
      nlinarith [mul_nonneg hN'.le hsum_nonneg, mul_nonneg hlam.le (sq_nonneg ‖theta‖)]
    have h2 : lam * ‖theta‖ ^ 2 = 0 := by linarith
    have hsum0 : ∑ i : Fin N_d, ‖x_hat i - x_true i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left hN'.ne'
    have htheta0 : theta = 0 := by
      have hsq : ‖theta‖ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left hlam.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    refine ⟨funext fun i ↦ ?_, htheta0⟩
    have hi : ‖x_hat i - x_true i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
  · rintro ⟨rfl, rfl⟩
    simp [trainingLoss]

end LearnedModel

end

end Papers.arxiv_2604_13297
