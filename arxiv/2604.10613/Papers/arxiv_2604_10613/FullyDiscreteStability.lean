module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2604_10613.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fully Discrete $\mathrm{BDF}2$ Solvability, Jacobian Coercivity, and Stability

Riesz representation and local Lipschitz bounds for the discrete nonlinear collisional breakage
operator on closed Galerkin subspaces $V_h \subseteq L^2(\mathcal{D})$, coordinate residual
formulations and exact Fréchet Jacobian coercivity for the fully discrete scheme, single-step
Banach-contraction existence and uniqueness on bounded $L^2(\mathcal{D})$ balls, discrete
$\mathrm{BDF}2$ triple-norm stability estimates, and unconditional finite-horizon bootstrap
existence, uniqueness, and $h$-independent $L^2(\mathcal{D})$ stability, verified under standard
Lean axioms.

## Main declarations
- Discrete Riesz operator and Lipschitz bounds: `nonlinearFunctional`,
  `norm_nonlinearFunctional_le`, `discreteNonlinearOp`, `discreteNonlinearOp_mem`,
  `inner_discreteNonlinearOp`, `norm_discreteNonlinearOp_le`,
  `discreteNonlinearOp_diag_sub_diag`, `norm_discreteNonlinearOp_diag_sub_le`.
- Coordinate residuals, Jacobian Fréchet derivative, and local coercivity: `coordNonlinearVec`,
  `bdf1CoordResidual`, `bdf2CoordResidual`, `bdf1CoordResidual_eq_zero_iff`,
  `bdf2CoordResidual_eq_zero_iff`, `isBDF2Solution_iff_coordResiduals`, `bdf2Jacobian`,
  `hasFDerivAt_bdf2CoordResidual`, `dotProduct_bdf2Jacobian_mulVec_ge`,
  `dotProduct_bdf2Jacobian_mulVec_pos`, `isUnit_bdf2Jacobian`.
- Single-step Banach-contraction existence and uniqueness: `existsUnique_bdf1_step_in_ball`,
  `existsUnique_bdf2_step_in_ball`.
- Fully discrete $\mathrm{BDF}2$ stability and bootstrap solvability: `bdf2_stability_step_one`,
  `bdf2_stability_step_one_tripleNormSq`, `bdf2_stability_tripleNormSq_le`,
  `bdf2StabilityFactor`, `bdf2StabilityFactor_pos`, `bdf2_stability_norm_le_uniform`,
  `existsUnique_bdf2Solution_in_ball_and_norm_le`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`):
  - Section 4, Eq. (11) (lines 833–920): coordinate residual maps $\mathbf{F}$ and
    $\mathbf{G}$, Jacobian matrix $\mathbf{J}$ and strict coercivity
    $\mathbf{v}^\top \mathbf{J} \mathbf{v} > 0$ on bounded balls, and existence and uniqueness of
    the discrete solution at each time step.
  - Eqs. (12)–(13) (lines 999–1159): backward Euler startup bound,
    discrete triple-norm Grönwall estimate, $h$-independent $L^2(\mathcal{D})$ stability bound,
    and self-closing bootstrap removing a priori boundedness assumptions on discrete iterates.

## Formalization Notes
- In the fully discrete stability estimate (`NCFE.tex`, lines 999–1159), bounding the cubic
  diagonal term $\mathcal{B}(U_h^n, U_h^n; U_h^n) - \mathcal{A}(U_h^n, U_h^n; U_h^n) \le
  K \|U_h^n\|^3$ by a quadratic multiple of $\|U_h^n\|^2$ introduces the ball radius $R$ with
  $\|U_h^n\| \le R$, yielding discrete growth rate $K R$. Both the conditional stability bounds
  on $\|U_h^m\| \le R$ and the unconditional bootstrap theorem
  `existsUnique_bdf2Solution_in_ball_and_norm_le` closing the ball bound a priori from the
  initial datum are proved here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal InnerProductSpace Matrix

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

private lemma stabilityConst_nonneg_of_kernels {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) : 0 ≤ stabilityConst xMax C₀ b₀ :=
  stabilityConst_nonneg hx (isBoundedCollisionKernel_iff.mp hΓ).1
    (isBoundedBreakageKernel_iff.mp hβ).1

private lemma abs_breakForm_sub_aggForm_le {d : ℕ} {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (u v φ : TruncL2 xMax) :
    |breakForm xMax β Γ u v φ - aggForm xMax Γ u v φ| ≤
      stabilityConst xMax C₀ b₀ * ‖u‖ * ‖v‖ * ‖φ‖ :=
  (abs_sub _ _).trans <| (add_le_add (abs_breakForm_le hx hβ hΓ u v φ)
    (abs_aggForm_le hx hΓ u v φ)).trans_eq (by rw [stabilityConst_apply]; ring)

private lemma eq_of_mem_of_inner_eq {d : ℕ} {xMax : Fin d → ℝ}
    {V_h : Submodule ℝ (TruncL2 xMax)} {w₁ w₂ : TruncL2 xMax} (hw₁ : w₁ ∈ V_h) (hw₂ : w₂ ∈ V_h)
    (h : ∀ φ_h ∈ V_h, inner ℝ w₁ φ_h = inner ℝ w₂ φ_h) : w₁ = w₂ := by
  have h0 : inner ℝ (w₁ - w₂) (w₁ - w₂) = 0 := by
    rw [inner_sub_left, h _ (V_h.sub_mem hw₁ hw₂), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-! ### 1. Riesz Representation and Local Lipschitz Bound for the Discrete Nonlinear Operator -/

section DiscreteNonlinearOperator
variable {d : ℕ}

/-- Continuous linear functional $\varphi \mapsto \mathcal{B}(u, v; \varphi) -
\mathcal{A}(u, v; \varphi)$ on $L^2(\mathcal{D})$ for bounded collision and breakage kernels. -/
def nonlinearFunctional (xMax : Fin d → ℝ) {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (u v : TruncL2 xMax) : StrongDual ℝ (TruncL2 xMax) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ breakForm xMax β Γ u v φ - aggForm xMax Γ u v φ
      map_add' := fun φ₁ φ₂ ↦ by rw [breakForm_add_right hβ hΓ, aggForm_add_right hΓ]; ring
      map_smul' := fun c φ ↦ by
        rw [breakForm_smul_right, aggForm_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    (stabilityConst xMax C₀ b₀ * ‖u‖ * ‖v‖)
    fun φ ↦ by rw [Real.norm_eq_abs]; exact abs_breakForm_sub_aggForm_le hx hβ hΓ u v φ

section NonlinearFunctionalAPI
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
  {b₀ C₀ : ℝ} {hx : ∀ i, 0 ≤ xMax i} {hβ : IsBoundedBreakageKernel xMax β b₀}
  {hΓ : IsBoundedCollisionKernel xMax Γ C₀}

@[simp, grind =] theorem nonlinearFunctional_apply (u v φ : TruncL2 xMax) :
    nonlinearFunctional xMax hx hβ hΓ u v φ =
      breakForm xMax β Γ u v φ - aggForm xMax Γ u v φ := by rfl

/-- Dual-norm bound $\|\mathcal{N}(u, v)\|_{L^2(\mathcal{D})^*} \le K \|u\| \|v\|$. -/
theorem norm_nonlinearFunctional_le (u v : TruncL2 xMax) :
    ‖nonlinearFunctional xMax hx hβ hΓ u v‖ ≤ stabilityConst xMax C₀ b₀ * ‖u‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (stabilityConst_nonneg_of_kernels hx hβ hΓ) (norm_nonneg u))
      (norm_nonneg v)) _

end NonlinearFunctionalAPI

/-- Riesz representative in a complete subspace $V_h \subseteq L^2(\mathcal{D})$ of the net
collisional breakage functional $\varphi_h \mapsto \mathcal{B}(u, v; \varphi_h) -
\mathcal{A}(u, v; \varphi_h)$, coerced to $L^2(\mathcal{D})$. -/
def discreteNonlinearOp (xMax : Fin d → ℝ) {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] (u v : TruncL2 xMax) :
    TruncL2 xMax :=
  ((InnerProductSpace.toDual ℝ V_h).symm
    ((nonlinearFunctional xMax hx hβ hΓ u v).comp V_h.subtypeL) : V_h)

section DiscreteNonlinearOpAPI
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
  {b₀ C₀ : ℝ} {hx : ∀ i, 0 ≤ xMax i} {hβ : IsBoundedBreakageKernel xMax β b₀}
  {hΓ : IsBoundedCollisionKernel xMax Γ C₀} {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h]

theorem discreteNonlinearOp_def (u v : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h u v =
      ((InnerProductSpace.toDual ℝ V_h).symm
        ((nonlinearFunctional xMax hx hβ hΓ u v).comp V_h.subtypeL) : V_h) := by rfl

/-- Membership of `discreteNonlinearOp` in the Galerkin subspace $V_h$. -/
@[simp] theorem discreteNonlinearOp_mem (u v : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h u v ∈ V_h := SetLike.coe_mem _

/-- Riesz representation identity on $V_h$:
$\langle \mathcal{Q}_h(u, v), \varphi_h \rangle = \mathcal{B}(u, v; \varphi_h) -
\mathcal{A}(u, v; \varphi_h)$ for every $\varphi_h \in V_h$. -/
theorem inner_discreteNonlinearOp (u v : TruncL2 xMax) {φ_h : TruncL2 xMax} (hφ : φ_h ∈ V_h) :
    inner ℝ (discreteNonlinearOp xMax hx hβ hΓ V_h u v) φ_h =
      breakForm xMax β Γ u v φ_h - aggForm xMax Γ u v φ_h := by
  let φ' : V_h := ⟨φ_h, hφ⟩
  change inner ℝ ((InnerProductSpace.toDual ℝ V_h).symm
    ((nonlinearFunctional xMax hx hβ hΓ u v).comp V_h.subtypeL)) φ' = _
  rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- Hilbert-space norm bound $\|\mathcal{Q}_h(u, v)\|_{L^2(\mathcal{D})} \le K \|u\| \|v\|$. -/
theorem norm_discreteNonlinearOp_le (u v : TruncL2 xMax) :
    ‖discreteNonlinearOp xMax hx hβ hΓ V_h u v‖ ≤ stabilityConst xMax C₀ b₀ * ‖u‖ * ‖v‖ := by
  rw [discreteNonlinearOp_def]
  change ‖(InnerProductSpace.toDual ℝ V_h).symm
    ((nonlinearFunctional xMax hx hβ hΓ u v).comp V_h.subtypeL)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (stabilityConst_nonneg_of_kernels hx hβ hΓ) (norm_nonneg u))
      (norm_nonneg v)) fun w ↦ ?_
  calc ‖((nonlinearFunctional xMax hx hβ hΓ u v).comp V_h.subtypeL) w‖
      = ‖nonlinearFunctional xMax hx hβ hΓ u v (w : TruncL2 xMax)‖ := rfl
    _ ≤ ‖nonlinearFunctional xMax hx hβ hΓ u v‖ * ‖(w : TruncL2 xMax)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (stabilityConst xMax C₀ b₀ * ‖u‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (norm_nonlinearFunctional_le u v) (norm_nonneg w)

/-- Left additivity of `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_add_left (u₁ u₂ v : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h (u₁ + u₂) v =
      discreteNonlinearOp xMax hx hβ hΓ V_h u₁ v +
        discreteNonlinearOp xMax hx hβ hΓ V_h u₂ v := by
  refine eq_of_mem_of_inner_eq (discreteNonlinearOp_mem _ _)
    (V_h.add_mem (discreteNonlinearOp_mem _ _) (discreteNonlinearOp_mem _ _)) fun φ_h hφ ↦ ?_
  rw [inner_discreteNonlinearOp _ _ hφ, inner_add_left, inner_discreteNonlinearOp _ _ hφ,
    inner_discreteNonlinearOp _ _ hφ, breakForm_add_left hβ hΓ, aggForm_add_left hΓ]; ring

/-- Right additivity of `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_add_right (u v₁ v₂ : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h u (v₁ + v₂) =
      discreteNonlinearOp xMax hx hβ hΓ V_h u v₁ +
        discreteNonlinearOp xMax hx hβ hΓ V_h u v₂ := by
  refine eq_of_mem_of_inner_eq (discreteNonlinearOp_mem _ _)
    (V_h.add_mem (discreteNonlinearOp_mem _ _) (discreteNonlinearOp_mem _ _)) fun φ_h hφ ↦ ?_
  rw [inner_discreteNonlinearOp _ _ hφ, inner_add_left, inner_discreteNonlinearOp _ _ hφ,
    inner_discreteNonlinearOp _ _ hφ, breakForm_add_middle hβ hΓ, aggForm_add_middle hΓ]; ring

/-- Left scalar homogeneity of `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_smul_left (c : ℝ) (u v : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h (c • u) v =
      c • discreteNonlinearOp xMax hx hβ hΓ V_h u v := by
  refine eq_of_mem_of_inner_eq (discreteNonlinearOp_mem _ _)
    (V_h.smul_mem c (discreteNonlinearOp_mem _ _)) fun φ_h hφ ↦ ?_
  rw [inner_discreteNonlinearOp _ _ hφ, real_inner_smul_left, inner_discreteNonlinearOp _ _ hφ,
    breakForm_smul_left, aggForm_smul_left]; ring

/-- Right scalar homogeneity of `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_smul_right (c : ℝ) (u v : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h u (c • v) =
      c • discreteNonlinearOp xMax hx hβ hΓ V_h u v := by
  refine eq_of_mem_of_inner_eq (discreteNonlinearOp_mem _ _)
    (V_h.smul_mem c (discreteNonlinearOp_mem _ _)) fun φ_h hφ ↦ ?_
  rw [inner_discreteNonlinearOp _ _ hφ, real_inner_smul_left, inner_discreteNonlinearOp _ _ hφ,
    breakForm_smul_middle, aggForm_smul_middle]; ring

/-- Left subtraction linearity of `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_sub_left (u₁ u₂ v : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h (u₁ - u₂) v =
      discreteNonlinearOp xMax hx hβ hΓ V_h u₁ v -
        discreteNonlinearOp xMax hx hβ hΓ V_h u₂ v := by
  rw [sub_eq_add_neg, discreteNonlinearOp_add_left, ← neg_one_smul ℝ u₂,
    discreteNonlinearOp_smul_left, neg_one_smul, ← sub_eq_add_neg]

/-- Right subtraction linearity of `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_sub_right (u v₁ v₂ : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h u (v₁ - v₂) =
      discreteNonlinearOp xMax hx hβ hΓ V_h u v₁ -
        discreteNonlinearOp xMax hx hβ hΓ V_h u v₂ := by
  rw [sub_eq_add_neg, discreteNonlinearOp_add_right, ← neg_one_smul ℝ v₂,
    discreteNonlinearOp_smul_right, neg_one_smul, ← sub_eq_add_neg]

/-- Quadratic diagonal difference identity for `discreteNonlinearOp`. -/
theorem discreteNonlinearOp_diag_sub_diag (u w : TruncL2 xMax) :
    discreteNonlinearOp xMax hx hβ hΓ V_h u u - discreteNonlinearOp xMax hx hβ hΓ V_h w w =
      discreteNonlinearOp xMax hx hβ hΓ V_h (u - w) u +
        discreteNonlinearOp xMax hx hβ hΓ V_h w (u - w) := by
  rw [discreteNonlinearOp_sub_left, discreteNonlinearOp_sub_right]; abel

/-- Local Lipschitz bound on bounded $L^2(\mathcal{D})$ balls: if $\|u\| \le R$ and $\|w\| \le R$,
then $\|\mathcal{Q}_h(u, u) - \mathcal{Q}_h(w, w)\| \le 2 K R \|u - w\|$. -/
theorem norm_discreteNonlinearOp_diag_sub_le {u w : TruncL2 xMax} {R : ℝ}
    (hu : ‖u‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖discreteNonlinearOp xMax hx hβ hΓ V_h u u - discreteNonlinearOp xMax hx hβ hΓ V_h w w‖ ≤
      2 * stabilityConst xMax C₀ b₀ * R * ‖u - w‖ := by
  have hK : 0 ≤ stabilityConst xMax C₀ b₀ := stabilityConst_nonneg_of_kernels hx hβ hΓ
  rw [discreteNonlinearOp_diag_sub_diag]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖discreteNonlinearOp xMax hx hβ hΓ V_h (u - w) u‖ ≤
      stabilityConst xMax C₀ b₀ * ‖u - w‖ * R :=
    (norm_discreteNonlinearOp_le (u - w) u).trans
      (mul_le_mul_of_nonneg_left hu (mul_nonneg hK (norm_nonneg _)))
  have h2 : ‖discreteNonlinearOp xMax hx hβ hΓ V_h w (u - w)‖ ≤
      stabilityConst xMax C₀ b₀ * R * ‖u - w‖ :=
    (norm_discreteNonlinearOp_le w (u - w)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK) (norm_nonneg _))
  linarith

end DiscreteNonlinearOpAPI
end DiscreteNonlinearOperator

/-! ### 2. Algebraic Residual Maps, Jacobian Coercivity, and Single-Step Solvability -/

section AlgebraicResidualsAndSolvability
variable {d : ℕ}

section FiniteSumMultilinear
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
  {b₀ C₀ : ℝ}

private lemma aggForm_sum_left {ι : Type*} (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (s : Finset ι) (c : ι → ℝ) (ψ : ι → TruncL2 xMax) (v φ : TruncL2 xMax) :
    aggForm xMax Γ (∑ i ∈ s, c i • ψ i) v φ = ∑ i ∈ s, c i * aggForm xMax Γ (ψ i) v φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, aggForm_add_left hΓ, aggForm_smul_left, ih]

private lemma aggForm_sum_middle {ι : Type*} (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (s : Finset ι) (u : TruncL2 xMax) (c : ι → ℝ) (ψ : ι → TruncL2 xMax) (φ : TruncL2 xMax) :
    aggForm xMax Γ u (∑ i ∈ s, c i • ψ i) φ = ∑ i ∈ s, c i * aggForm xMax Γ u (ψ i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, aggForm_add_middle hΓ,
        aggForm_smul_middle, ih]

private lemma aggForm_sum_right {ι : Type*} (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (s : Finset ι) (u v : TruncL2 xMax) (c : ι → ℝ) (ψ : ι → TruncL2 xMax) :
    aggForm xMax Γ u v (∑ i ∈ s, c i • ψ i) = ∑ i ∈ s, c i * aggForm xMax Γ u v (ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, aggForm_add_right hΓ,
        aggForm_smul_right, ih]

private lemma breakForm_sum_left {ι : Type*} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (s : Finset ι) (c : ι → ℝ)
    (ψ : ι → TruncL2 xMax) (v φ : TruncL2 xMax) :
    breakForm xMax β Γ (∑ i ∈ s, c i • ψ i) v φ =
      ∑ i ∈ s, c i * breakForm xMax β Γ (ψ i) v φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, breakForm_add_left hβ hΓ,
        breakForm_smul_left, ih]

private lemma breakForm_sum_middle {ι : Type*} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (s : Finset ι) (u : TruncL2 xMax) (c : ι → ℝ)
    (ψ : ι → TruncL2 xMax) (φ : TruncL2 xMax) :
    breakForm xMax β Γ u (∑ i ∈ s, c i • ψ i) φ =
      ∑ i ∈ s, c i * breakForm xMax β Γ u (ψ i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, breakForm_add_middle hβ hΓ,
        breakForm_smul_middle, ih]

private lemma breakForm_sum_right {ι : Type*} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (s : Finset ι) (u v : TruncL2 xMax) (c : ι → ℝ)
    (ψ : ι → TruncL2 xMax) :
    breakForm xMax β Γ u v (∑ i ∈ s, c i • ψ i) =
      ∑ i ∈ s, c i * breakForm xMax β Γ u v (ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, breakForm_add_right hβ hΓ,
        breakForm_smul_right, ih]

end FiniteSumMultilinear

section CoordinateSystem
variable {M : ℕ}

/-- Coordinate vector $\mathbf{Q}(\boldsymbol{\alpha}) \in \mathbb{R}^M$ of the net nonlinear
collisional breakage load evaluated on $u_h = \sum_i \alpha_i \Phi_i$ against the basis $\Phi$. -/
def coordNonlinearVec (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (α : Fin M → ℝ) : Fin M → ℝ := fun j ↦
  breakForm xMax β Γ (∑ i, α i • (Φ i : TruncL2 xMax))
    (∑ i, α i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax) -
  aggForm xMax Γ (∑ i, α i • (Φ i : TruncL2 xMax))
    (∑ i, α i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax)

theorem coordNonlinearVec_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)}
    (Φ : Module.Basis (Fin M) ℝ V_h) :
    coordNonlinearVec xMax β Γ Φ = fun α j ↦
      breakForm xMax β Γ (∑ i, α i • (Φ i : TruncL2 xMax))
        (∑ i, α i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax) -
      aggForm xMax Γ (∑ i, α i • (Φ i : TruncL2 xMax))
        (∑ i, α i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax) := by rfl

@[simp, grind =] theorem coordNonlinearVec_apply (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h) (α : Fin M → ℝ)
    (j : Fin M) : coordNonlinearVec xMax β Γ Φ α j =
      breakForm xMax β Γ (∑ i, α i • (Φ i : TruncL2 xMax))
        (∑ i, α i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax) -
      aggForm xMax Γ (∑ i, α i • (Φ i : TruncL2 xMax))
        (∑ i, α i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax) := by rfl

/-- Backward Euler ($\mathrm{BDF}1$, step $n = 1$) coordinate residual map
$\mathbf{F}(\boldsymbol{\alpha}) = \mathbf{M} \tau^{-1}(\boldsymbol{\alpha} -
\boldsymbol{\alpha}_{\mathrm{prev}}) - \mathbf{Q}(\boldsymbol{\alpha})$. -/
def bdf1CoordResidual (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α_prev α : Fin M → ℝ) : Fin M → ℝ :=
  Matrix.gramMass V_h.subtype Φ *ᵥ (τ⁻¹ • (α - α_prev)) - coordNonlinearVec xMax β Γ Φ α

theorem bdf1CoordResidual_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α_prev : Fin M → ℝ) :
    bdf1CoordResidual xMax β Γ Φ τ α_prev = fun α ↦
      Matrix.gramMass V_h.subtype Φ *ᵥ (τ⁻¹ • (α - α_prev)) -
        coordNonlinearVec xMax β Γ Φ α := by rfl

@[simp, grind =] theorem bdf1CoordResidual_apply (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h) (τ : ℝ)
    (α_prev α : Fin M → ℝ) (j : Fin M) :
    bdf1CoordResidual xMax β Γ Φ τ α_prev α j =
      (Matrix.gramMass V_h.subtype Φ *ᵥ (τ⁻¹ • (α - α_prev))) j -
        coordNonlinearVec xMax β Γ Φ α j := by rfl

/-- Second-order $\mathrm{BDF}2$ (steps $n \ge 2$) coordinate residual map
$\mathbf{G}(\boldsymbol{\alpha}) = \mathbf{M} (2\tau)^{-1}(3\boldsymbol{\alpha} -
4\boldsymbol{\alpha}_{\mathrm{prev},1} + \boldsymbol{\alpha}_{\mathrm{prev},2}) -
\mathbf{Q}(\boldsymbol{\alpha})$. -/
def bdf2CoordResidual (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α_prev1 α_prev2 α : Fin M → ℝ) : Fin M → ℝ :=
  Matrix.gramMass V_h.subtype Φ *ᵥ
    ((2 * τ)⁻¹ • ((3 : ℝ) • α - (4 : ℝ) • α_prev1 + α_prev2)) - coordNonlinearVec xMax β Γ Φ α

theorem bdf2CoordResidual_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α_prev1 α_prev2 : Fin M → ℝ) :
    bdf2CoordResidual xMax β Γ Φ τ α_prev1 α_prev2 = fun α ↦
      Matrix.gramMass V_h.subtype Φ *ᵥ
        ((2 * τ)⁻¹ • ((3 : ℝ) • α - (4 : ℝ) • α_prev1 + α_prev2)) -
          coordNonlinearVec xMax β Γ Φ α := by rfl

@[simp, grind =] theorem bdf2CoordResidual_apply (xMax : Fin d → ℝ)
    (β : Euc[d] → Euc[d] → Euc[d] → ℝ) (Γ : Euc[d] → Euc[d] → ℝ)
    {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h) (τ : ℝ)
    (α_prev1 α_prev2 α : Fin M → ℝ) (j : Fin M) :
    bdf2CoordResidual xMax β Γ Φ τ α_prev1 α_prev2 α j =
      (Matrix.gramMass V_h.subtype Φ *ᵥ
        ((2 * τ)⁻¹ • ((3 : ℝ) • α - (4 : ℝ) • α_prev1 + α_prev2))) j -
          coordNonlinearVec xMax β Γ Φ α j := by rfl

private lemma gramMass_mulVec_apply {xMax : Fin d → ℝ} {V_h : Submodule ℝ (TruncL2 xMax)}
    (Φ : Module.Basis (Fin M) ℝ V_h) (c : Fin M → ℝ) (j : Fin M) :
    (Matrix.gramMass V_h.subtype Φ *ᵥ c) j =
      inner ℝ (∑ i, c i • (Φ i : TruncL2 xMax)) (Φ j : TruncL2 xMax) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.gramMass_apply, Submodule.subtype_apply, sum_inner,
    real_inner_smul_left]
  exact Finset.sum_congr rfl fun i _ ↦ by ring_nf

private lemma weakEq_iff_basis {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {V_h : Submodule ℝ (TruncL2 xMax)}
    (Φ : Module.Basis (Fin M) ℝ V_h) (w u : TruncL2 xMax) :
    (∀ φ_h ∈ V_h, inner ℝ w φ_h + aggForm xMax Γ u u φ_h = breakForm xMax β Γ u u φ_h) ↔
      ∀ j : Fin M,
        inner ℝ w (Φ j : TruncL2 xMax) + aggForm xMax Γ u u (Φ j : TruncL2 xMax) =
          breakForm xMax β Γ u u (Φ j : TruncL2 xMax) := by
  refine ⟨fun h j ↦ h (Φ j : TruncL2 xMax) (SetLike.coe_mem (Φ j)), fun h φ_h hφ ↦ ?_⟩
  let φ' : V_h := ⟨φ_h, hφ⟩
  have hRepr : φ_h = ∑ j, (Φ.repr φ' j) • (Φ j : TruncL2 xMax) := by
    have h0 := congr_arg (V_h.subtype : V_h →ₗ[ℝ] TruncL2 xMax) (Φ.sum_repr φ').symm
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using h0
  rw [hRepr, inner_sum, aggForm_sum_right hΓ, breakForm_sum_right hβ hΓ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, ← mul_add, h j]

/-- Vanishing of `bdf1CoordResidual` is equivalent to the backward Euler Galerkin step equation
on $V_h$. -/
theorem bdf1CoordResidual_eq_zero_iff {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {V_h : Submodule ℝ (TruncL2 xMax)}
    (Φ : Module.Basis (Fin M) ℝ V_h) (τ : ℝ) (α_prev α : Fin M → ℝ) :
    bdf1CoordResidual xMax β Γ Φ τ α_prev α = 0 ↔
      ∀ φ_h ∈ V_h,
        inner ℝ (τ⁻¹ • ((∑ i, α i • (Φ i : TruncL2 xMax)) -
          (∑ i, α_prev i • (Φ i : TruncL2 xMax)))) φ_h +
          aggForm xMax Γ (∑ i, α i • (Φ i : TruncL2 xMax))
            (∑ i, α i • (Φ i : TruncL2 xMax)) φ_h =
          breakForm xMax β Γ (∑ i, α i • (Φ i : TruncL2 xMax))
            (∑ i, α i • (Φ i : TruncL2 xMax)) φ_h := by
  rw [weakEq_iff_basis hβ hΓ Φ, funext_iff]
  have hDiff : ∑ i, (τ⁻¹ • (α - α_prev)) i • (Φ i : TruncL2 xMax) =
      τ⁻¹ • ((∑ i, α i • (Φ i : TruncL2 xMax)) -
        (∑ i, α_prev i • (Φ i : TruncL2 xMax))) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_sub, smul_smul, smul_eq_mul]
    rw [mul_sub, sub_smul]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, bdf1CoordResidual_apply, gramMass_mulVec_apply, hDiff,
    coordNonlinearVec_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Vanishing of `bdf2CoordResidual` is equivalent to the $\mathrm{BDF}2$ Galerkin step equation
on $V_h$. -/
theorem bdf2CoordResidual_eq_zero_iff {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {V_h : Submodule ℝ (TruncL2 xMax)}
    (Φ : Module.Basis (Fin M) ℝ V_h) (τ : ℝ) (α_prev1 α_prev2 α : Fin M → ℝ) :
    bdf2CoordResidual xMax β Γ Φ τ α_prev1 α_prev2 α = 0 ↔
      ∀ φ_h ∈ V_h,
        inner ℝ ((2 * τ)⁻¹ • ((3 : ℝ) • (∑ i, α i • (Φ i : TruncL2 xMax)) -
          (4 : ℝ) • (∑ i, α_prev1 i • (Φ i : TruncL2 xMax)) +
          (∑ i, α_prev2 i • (Φ i : TruncL2 xMax)))) φ_h +
          aggForm xMax Γ (∑ i, α i • (Φ i : TruncL2 xMax))
            (∑ i, α i • (Φ i : TruncL2 xMax)) φ_h =
          breakForm xMax β Γ (∑ i, α i • (Φ i : TruncL2 xMax))
            (∑ i, α i • (Φ i : TruncL2 xMax)) φ_h := by
  rw [weakEq_iff_basis hβ hΓ Φ, funext_iff]
  have hDiff : ∑ i, ((2 * τ)⁻¹ • ((3 : ℝ) • α - (4 : ℝ) • α_prev1 + α_prev2)) i •
        (Φ i : TruncL2 xMax) =
      (2 * τ)⁻¹ • ((3 : ℝ) • (∑ i, α i • (Φ i : TruncL2 xMax)) -
        (4 : ℝ) • (∑ i, α_prev1 i • (Φ i : TruncL2 xMax)) +
        (∑ i, α_prev2 i • (Φ i : TruncL2 xMax))) := by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_add, smul_sub, smul_smul,
      smul_eq_mul]
    rw [show (2 * τ)⁻¹ * (3 * α i - 4 * α_prev1 i + α_prev2 i) =
      (2 * τ)⁻¹ * (3 * α i) - (2 * τ)⁻¹ * (4 * α_prev1 i) + (2 * τ)⁻¹ * α_prev2 i by ring,
      add_smul, sub_smul]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, bdf2CoordResidual_apply, gramMass_mulVec_apply, hDiff,
    coordNonlinearVec_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Full equivalence between `IsBDF2Solution` on coordinate expansions
$U_h^n = \sum_i \alpha_i^n \Phi_i$ and the coordinate residual equations at steps $n = 1$ and
$n \ge 2$. -/
theorem isBDF2Solution_iff_coordResiduals {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {V_h : Submodule ℝ (TruncL2 xMax)}
    [CompleteSpace V_h] (Φ : Module.Basis (Fin M) ℝ V_h) (τ : ℝ) (N : ℕ)
    (u_in : TruncL2 xMax) (α : ℕ → Fin M → ℝ) :
    IsBDF2Solution xMax β Γ V_h τ N u_in (fun n ↦ ∑ i, α n i • (Φ i : TruncL2 xMax)) ↔
      α 0 = Φ.equivFun ⟨V_h.starProjection u_in, by
        rw [Submodule.starProjection_apply]; exact SetLike.coe_mem _⟩ ∧
      (1 ≤ N → bdf1CoordResidual xMax β Γ Φ τ (α 0) (α 1) = 0) ∧
      ∀ n, 2 ≤ n → n ≤ N → bdf2CoordResidual xMax β Γ Φ τ (α (n - 1)) (α (n - 2)) (α n) = 0 := by
  have hMem : ∀ n ≤ N, (∑ i, α n i • (Φ i : TruncL2 xMax)) ∈ V_h := fun n _ ↦
    V_h.sum_mem fun i _ ↦ V_h.smul_mem (α n i) (SetLike.coe_mem (Φ i))
  let p₀ : V_h := ⟨V_h.starProjection u_in, by
    rw [Submodule.starProjection_apply]; exact SetLike.coe_mem _⟩
  have hInit : (∑ i, α 0 i • (Φ i : TruncL2 xMax)) = V_h.starProjection u_in ↔
      α 0 = Φ.equivFun p₀ := by
    have hCoe : (∑ i, α 0 i • (Φ i : TruncL2 xMax)) =
        ((Φ.equivFun.symm (α 0) : V_h) : TruncL2 xMax) := by
      have h0 := congr_arg (V_h.subtype : V_h →ₗ[ℝ] TruncL2 xMax) (Φ.equivFun_symm_apply (α 0))
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using h0.symm
    rw [hCoe]
    change ((Φ.equivFun.symm (α 0) : V_h) : TruncL2 xMax) = (p₀ : TruncL2 xMax) ↔
      α 0 = Φ.equivFun p₀
    rw [Subtype.coe_inj]
    exact ⟨fun h ↦ by rw [← h, LinearEquiv.apply_symm_apply],
      fun h ↦ by rw [h, LinearEquiv.symm_apply_apply]⟩
  rw [isBDF2Solution_iff]
  simp only [backwardEulerDiff_apply, Nat.sub_self, bdf2Diff_apply,
    bdf1CoordResidual_eq_zero_iff hβ hΓ Φ, bdf2CoordResidual_eq_zero_iff hβ hΓ Φ, hInit]
  exact ⟨fun ⟨_, h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨hMem, h0, h1, h2⟩⟩

/-- Exact Jacobian matrix $\mathbf{J}(\boldsymbol{\alpha}) \in \mathbb{R}^{M \times M}$ of
`bdf2CoordResidual` with respect to the unknown coordinate vector $\boldsymbol{\alpha}$. -/
def bdf2Jacobian (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ (3 / (2 * τ)) * Matrix.gramMass V_h.subtype Φ i j -
    (breakForm xMax β Γ (∑ k, α k • (Φ k : TruncL2 xMax))
        (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax)
      + breakForm xMax β Γ (Φ j : TruncL2 xMax) (∑ k, α k • (Φ k : TruncL2 xMax))
          (Φ i : TruncL2 xMax)
      - aggForm xMax Γ (∑ k, α k • (Φ k : TruncL2 xMax))
          (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax)
      - aggForm xMax Γ (Φ j : TruncL2 xMax) (∑ k, α k • (Φ k : TruncL2 xMax))
          (Φ i : TruncL2 xMax))

theorem bdf2Jacobian_def (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α : Fin M → ℝ) : bdf2Jacobian xMax β Γ Φ τ α = Matrix.of fun i j ↦
      (3 / (2 * τ)) * Matrix.gramMass V_h.subtype Φ i j -
        (breakForm xMax β Γ (∑ k, α k • (Φ k : TruncL2 xMax))
            (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) +
          breakForm xMax β Γ (Φ j : TruncL2 xMax)
            (∑ k, α k • (Φ k : TruncL2 xMax)) (Φ i : TruncL2 xMax) -
          aggForm xMax Γ (∑ k, α k • (Φ k : TruncL2 xMax))
            (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) -
          aggForm xMax Γ (Φ j : TruncL2 xMax)
            (∑ k, α k • (Φ k : TruncL2 xMax)) (Φ i : TruncL2 xMax)) := by rfl

@[simp, grind =] theorem bdf2Jacobian_apply (xMax : Fin d → ℝ) (β : Euc[d] → Euc[d] → Euc[d] → ℝ)
    (Γ : Euc[d] → Euc[d] → ℝ) {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    (τ : ℝ) (α : Fin M → ℝ) (i j : Fin M) : bdf2Jacobian xMax β Γ Φ τ α i j =
      (3 / (2 * τ)) * Matrix.gramMass V_h.subtype Φ i j -
        (breakForm xMax β Γ (∑ k, α k • (Φ k : TruncL2 xMax))
            (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) +
          breakForm xMax β Γ (Φ j : TruncL2 xMax)
            (∑ k, α k • (Φ k : TruncL2 xMax)) (Φ i : TruncL2 xMax) -
          aggForm xMax Γ (∑ k, α k • (Φ k : TruncL2 xMax))
            (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) -
          aggForm xMax Γ (Φ j : TruncL2 xMax)
            (∑ k, α k • (Φ k : TruncL2 xMax)) (Φ i : TruncL2 xMax)) := by rfl

/-- Exact Fréchet differentiability of `bdf2CoordResidual` with respect to $\boldsymbol{\alpha}$,
with Fréchet derivative represented by `bdf2Jacobian`. -/
theorem hasFDerivAt_bdf2CoordResidual {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ : ℝ} (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) {V_h : Submodule ℝ (TruncL2 xMax)}
    (Φ : Module.Basis (Fin M) ℝ V_h) (τ : ℝ) (α_prev1 α_prev2 α : Fin M → ℝ) :
    HasFDerivAt (bdf2CoordResidual xMax β Γ Φ τ α_prev1 α_prev2)
      (Matrix.toLin' (bdf2Jacobian xMax β Γ Φ τ α)).toContinuousLinearMap α := by
  let P : Fin M → (Fin M → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  refine hasFDerivAt_pi'' fun i ↦ ?_
  let c : Fin M → Fin M → ℝ := fun j k ↦
    breakForm xMax β Γ (Φ j : TruncL2 xMax) (Φ k : TruncL2 xMax) (Φ i : TruncL2 xMax) -
      aggForm xMax Γ (Φ j : TruncL2 xMax) (Φ k : TruncL2 xMax) (Φ i : TruncL2 xMax)
  have hQuadEq : (fun γ : Fin M → ℝ ↦ coordNonlinearVec xMax β Γ Φ γ i) =
      ∑ j : Fin M, ∑ k : Fin M, fun γ : Fin M → ℝ ↦ (P j γ * P k γ) * c j k := by
    ext γ
    simp only [Finset.sum_apply, P, ContinuousLinearMap.proj_apply]
    rw [coordNonlinearVec_apply, breakForm_sum_left hβ hΓ, aggForm_sum_left hΓ,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [breakForm_sum_middle hβ hΓ, aggForm_sum_middle hΓ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
  let constTerm : ℝ := ∑ j : Fin M, Matrix.gramMass V_h.subtype Φ i j *
    ((2 * τ)⁻¹ * (-4 * α_prev1 j + α_prev2 j))
  have hLinEq : (fun γ : Fin M → ℝ ↦ (Matrix.gramMass V_h.subtype Φ *ᵥ
        ((2 * τ)⁻¹ • ((3 : ℝ) • γ - (4 : ℝ) • α_prev1 + α_prev2))) i) =
      (∑ j : Fin M, fun γ : Fin M → ℝ ↦
        P j γ * ((3 / (2 * τ)) * Matrix.gramMass V_h.subtype Φ i j)) + fun _ ↦ constTerm := by
    ext γ
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply, P, ContinuousLinearMap.proj_apply, constTerm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hLinDeriv : HasFDerivAt
      (fun γ : Fin M → ℝ ↦ (Matrix.gramMass V_h.subtype Φ *ᵥ
        ((2 * τ)⁻¹ • ((3 : ℝ) • γ - (4 : ℝ) • α_prev1 + α_prev2))) i)
      (∑ j : Fin M, ((3 / (2 * τ)) * Matrix.gramMass V_h.subtype Φ i j) • P j) α := by
    rw [hLinEq]
    simpa only [add_zero] using
      (HasFDerivAt.sum fun j _ ↦ (P j).hasFDerivAt.mul_const
        ((3 / (2 * τ)) * Matrix.gramMass V_h.subtype Φ i j)).add (hasFDerivAt_const constTerm α)
  have hQuadDeriv : HasFDerivAt (fun γ : Fin M → ℝ ↦ coordNonlinearVec xMax β Γ Φ γ i)
      (∑ j : Fin M, ∑ k : Fin M, c j k • (α j • P k + α k • P j)) α := by
    rw [hQuadEq]
    exact HasFDerivAt.sum fun j _ ↦ HasFDerivAt.sum fun k _ ↦
      ((P j).hasFDerivAt.mul (P k).hasFDerivAt).mul_const (c j k)
  refine (hLinDeriv.sub hQuadDeriv).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, bdf2Jacobian_apply, P, smul_eq_mul]
  have hSumQuad : (∑ j : Fin M, ∑ k : Fin M, c j k * (α j * v k + α k * v j)) =
      ∑ j : Fin M, (breakForm xMax β Γ (∑ k, α k • (Φ k : TruncL2 xMax))
          (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) +
        breakForm xMax β Γ (Φ j : TruncL2 xMax)
          (∑ k, α k • (Φ k : TruncL2 xMax)) (Φ i : TruncL2 xMax) -
        aggForm xMax Γ (∑ k, α k • (Φ k : TruncL2 xMax))
          (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) -
        aggForm xMax Γ (Φ j : TruncL2 xMax)
          (∑ k, α k • (Φ k : TruncL2 xMax)) (Φ i : TruncL2 xMax)) * v j := by
    have hSplit : (∑ j : Fin M, ∑ k : Fin M, c j k * (α j * v k + α k * v j)) =
        (∑ k : Fin M, ∑ j : Fin M, (α j * c j k) * v k) +
          ∑ j : Fin M, ∑ k : Fin M, (α k * c j k) * v j := by
      rw [Finset.sum_comm (f := fun k j ↦ (α j * c j k) * v k), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hSplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, breakForm_sum_left hβ hΓ, breakForm_sum_middle hβ hΓ,
      aggForm_sum_left hΓ, aggForm_sum_middle hΓ]
    have hL : (∑ x : Fin M, α x * c x j) =
        (∑ x : Fin M, α x * breakForm xMax β Γ (Φ x : TruncL2 xMax)
          (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax)) -
        ∑ x : Fin M, α x * aggForm xMax Γ (Φ x : TruncL2 xMax)
          (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [c]; ring
    have hR : (∑ x : Fin M, α x * c j x) =
        (∑ x : Fin M, α x * breakForm xMax β Γ (Φ j : TruncL2 xMax)
          (Φ x : TruncL2 xMax) (Φ i : TruncL2 xMax)) -
        ∑ x : Fin M, α x * aggForm xMax Γ (Φ j : TruncL2 xMax)
          (Φ x : TruncL2 xMax) (Φ i : TruncL2 xMax) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [c]; ring
    rw [hL, hR]; ring
  rw [hSumQuad, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quantitative lower bound for the Jacobian quadratic form
$\mathbf{v}^\top \mathbf{J} \mathbf{v}$ on bounded $L^2(\mathcal{D})$ balls. -/
theorem dotProduct_bdf2Jacobian_mulVec_ge {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    {α : Fin M → ℝ} (hα : ‖∑ i, α i • (Φ i : TruncL2 xMax)‖ ≤ R) (hτ : 0 < τ) (v : Fin M → ℝ) :
    ((3 - 4 * stabilityConst xMax C₀ b₀ * R * τ) / (2 * τ)) *
        ‖∑ i, v i • (Φ i : TruncL2 xMax)‖ ^ 2 ≤
      dotProduct v (bdf2Jacobian xMax β Γ Φ τ α *ᵥ v) := by
  let uα : TruncL2 xMax := ∑ i, α i • (Φ i : TruncL2 xMax)
  let w : TruncL2 xMax := ∑ i, v i • (Φ i : TruncL2 xMax)
  have hMass : dotProduct v (Matrix.gramMass V_h.subtype Φ *ᵥ v) = ‖w‖ ^ 2 := by
    simpa [w, map_sum, map_smul] using Matrix.dotProduct_mulVec_gramMass_self V_h.subtype Φ v
  have hQuad : dotProduct v (bdf2Jacobian xMax β Γ Φ τ α *ᵥ v) = (3 / (2 * τ)) * ‖w‖ ^ 2 -
      ((breakForm xMax β Γ uα w w - aggForm xMax Γ uα w w) +
        (breakForm xMax β Γ w uα w - aggForm xMax Γ w uα w)) := by
    have hExpand : dotProduct v (bdf2Jacobian xMax β Γ Φ τ α *ᵥ v) =
        (3 / (2 * τ)) * dotProduct v (Matrix.gramMass V_h.subtype Φ *ᵥ v) -
          ∑ i : Fin M, v i * ∑ j : Fin M, v j *
            (breakForm xMax β Γ uα (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) +
              breakForm xMax β Γ (Φ j : TruncL2 xMax) uα (Φ i : TruncL2 xMax) -
              aggForm xMax Γ uα (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) -
              aggForm xMax Γ (Φ j : TruncL2 xMax) uα (Φ i : TruncL2 xMax)) := by
      simp only [dotProduct, Matrix.mulVec, bdf2Jacobian_apply, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [uα]; ring
    rw [hExpand, hMass]; congr 1
    have hInner : ∀ i : Fin M, (∑ j : Fin M, v j *
          (breakForm xMax β Γ uα (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) +
            breakForm xMax β Γ (Φ j : TruncL2 xMax) uα (Φ i : TruncL2 xMax) -
            aggForm xMax Γ uα (Φ j : TruncL2 xMax) (Φ i : TruncL2 xMax) -
            aggForm xMax Γ (Φ j : TruncL2 xMax) uα (Φ i : TruncL2 xMax))) =
          breakForm xMax β Γ uα w (Φ i : TruncL2 xMax) +
            breakForm xMax β Γ w uα (Φ i : TruncL2 xMax) -
            aggForm xMax Γ uα w (Φ i : TruncL2 xMax) -
            aggForm xMax Γ w uα (Φ i : TruncL2 xMax) := fun i ↦ by
      dsimp [w]
      rw [breakForm_sum_middle hβ hΓ, breakForm_sum_left hβ hΓ, aggForm_sum_middle hΓ,
        aggForm_sum_left hΓ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hInner]; dsimp [w]
    rw [breakForm_sum_right hβ hΓ, breakForm_sum_right hβ hΓ, aggForm_sum_right hΓ,
      aggForm_sum_right hΓ]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hK : 0 ≤ stabilityConst xMax C₀ b₀ := stabilityConst_nonneg_of_kernels hx hβ hΓ
  have hB1 : breakForm xMax β Γ uα w w - aggForm xMax Γ uα w w ≤
      stabilityConst xMax C₀ b₀ * R * ‖w‖ ^ 2 := by
    refine (le_abs_self _).trans <| (abs_breakForm_sub_aggForm_le hx hβ hΓ uα w w).trans ?_
    calc stabilityConst xMax C₀ b₀ * ‖uα‖ * ‖w‖ * ‖w‖
        = (stabilityConst xMax C₀ b₀ * ‖uα‖) * ‖w‖ ^ 2 := by ring
      _ ≤ (stabilityConst xMax C₀ b₀ * R) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hK) (sq_nonneg ‖w‖)
  have hB2 : breakForm xMax β Γ w uα w - aggForm xMax Γ w uα w ≤
      stabilityConst xMax C₀ b₀ * R * ‖w‖ ^ 2 := by
    refine (le_abs_self _).trans <| (abs_breakForm_sub_aggForm_le hx hβ hΓ w uα w).trans ?_
    calc stabilityConst xMax C₀ b₀ * ‖w‖ * ‖uα‖ * ‖w‖
        = (stabilityConst xMax C₀ b₀ * ‖uα‖) * ‖w‖ ^ 2 := by ring
      _ ≤ (stabilityConst xMax C₀ b₀ * R) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hK) (sq_nonneg ‖w‖)
  have hIdent : ((3 - 4 * stabilityConst xMax C₀ b₀ * R * τ) / (2 * τ)) * ‖w‖ ^ 2 =
      (3 / (2 * τ)) * ‖w‖ ^ 2 - 2 * (stabilityConst xMax C₀ b₀ * R * ‖w‖ ^ 2) := by
    field_simp [hτ.ne']; ring
  dsimp only [w] at hQuad hB1 hB2 hIdent; linarith

/-- Strict coercivity $\mathbf{v}^\top \mathbf{J}(\boldsymbol{\alpha}) \mathbf{v} > 0$ for every
nonzero $\mathbf{v} \in \mathbb{R}^M$ whenever $\|\sum_i \alpha_i \Phi_i\|_{L^2(\mathcal{D})} \le
R$, $\tau > 0$, and $4 K R \tau < 3$. -/
theorem dotProduct_bdf2Jacobian_mulVec_pos {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    {α : Fin M → ℝ} (hα : ‖∑ i, α i • (Φ i : TruncL2 xMax)‖ ≤ R) (hτ : 0 < τ)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * τ < 3) {v : Fin M → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (bdf2Jacobian xMax β Γ Φ τ α *ᵥ v) := by
  have hw_ne : (∑ i, v i • (Φ i : TruncL2 xMax)) ≠ 0 := fun h0 ↦ by
    have hSub : (∑ i, v i • Φ i : V_h) = 0 := Subtype.ext <| by
      have hMap : (V_h.subtype (∑ i, v i • Φ i)) = ∑ i, v i • (Φ i : TruncL2 xMax) := by
        simp only [map_sum, map_smul, Submodule.subtype_apply]
      simpa only [Submodule.subtype_apply, Submodule.coe_zero] using hMap.trans h0
    exact hv (funext fun i ↦ Fintype.linearIndependent_iff.mp Φ.linearIndependent v hSub i)
  exact (mul_pos (div_pos (by linarith) (by positivity))
    (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))).trans_le
    (dotProduct_bdf2Jacobian_mulVec_ge hx hβ hΓ Φ hα hτ v)

/-- Nonsingularity (`IsUnit`) of the Jacobian matrix `bdf2Jacobian` on bounded balls under
$4 K R \tau < 3$. -/
theorem isUnit_bdf2Jacobian {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ : ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    {V_h : Submodule ℝ (TruncL2 xMax)} (Φ : Module.Basis (Fin M) ℝ V_h)
    {α : Fin M → ℝ} (hα : ‖∑ i, α i • (Φ i : TruncL2 xMax)‖ ≤ R) (hτ : 0 < τ)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * τ < 3) :
    IsUnit (bdf2Jacobian xMax β Γ Φ τ α) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun c₁ c₂ hEq ↦ ?_
  by_contra hne
  have hpos := dotProduct_bdf2Jacobian_mulVec_pos hx hβ hΓ Φ hα hτ hτK (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hEq, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

end CoordinateSystem

section SingleStepContraction
variable {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ}
  {b₀ C₀ : ℝ}

private lemma existsUnique_fixedPoint_affine_nonlinear
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀) (V_h : Submodule ℝ (TruncL2 xMax))
    [CompleteSpace V_h] {b : TruncL2 xMax} (hb_mem : b ∈ V_h) {R γ : ℝ} {q : ℝ≥0}
    (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hq : q < 1)
    (hSelf : ‖b‖ + γ * (stabilityConst xMax C₀ b₀ * R * R) ≤ R)
    (hLip : γ * (2 * stabilityConst xMax C₀ b₀ * R) ≤ q) :
    ∃! u : TruncL2 xMax, u ∈ V_h ∧ ‖u‖ ≤ R ∧
      u = b + γ • discreteNonlinearOp xMax hx hβ hΓ V_h u u := by
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K := stabilityConst_nonneg_of_kernels hx hβ hΓ
  let B : Set V_h := Metric.closedBall (0 : V_h) R
  let F : V_h → V_h := fun w ↦
    ⟨b + γ • discreteNonlinearOp xMax hx hβ hΓ V_h (w : TruncL2 xMax) (w : TruncL2 xMax),
      V_h.add_mem hb_mem (V_h.smul_mem γ (discreteNonlinearOp_mem _ _))⟩
  have hMaps : MapsTo F B B := fun w hw ↦ by
    have hwR : ‖(w : TruncL2 xMax)‖ ≤ R := by
      dsimp only [B] at hw; rw [Metric.mem_closedBall, dist_zero_right] at hw; exact hw
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    change ‖b + γ • discreteNonlinearOp xMax hx hβ hΓ V_h (w : TruncL2 xMax)
      (w : TruncL2 xMax)‖ ≤ R
    refine (norm_add_le b _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
    have hQ : ‖discreteNonlinearOp xMax hx hβ hΓ V_h (w : TruncL2 xMax) (w : TruncL2 xMax)‖ ≤
        K * R * R := (norm_discreteNonlinearOp_le _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hwR hK) hwR (norm_nonneg _) (mul_nonneg hK hR)
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hQ hγ) ‖b‖).trans hSelf
  have hContract : ContractingWith q (hMaps.restrict F B B) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    have hw₁ : ‖(w₁.1 : TruncL2 xMax)‖ ≤ R := by
      have h := w₁.2; dsimp only [B] at h
      rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    have hw₂ : ‖(w₂.1 : TruncL2 xMax)‖ ≤ R := by
      have h := w₂.2; dsimp only [B] at h
      rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    change dist (F w₁.1) (F w₂.1) ≤ (q : ℝ) * dist w₁.1 w₂.1
    rw [dist_eq_norm, dist_eq_norm]
    change ‖((F w₁.1 - F w₂.1 : V_h) : TruncL2 xMax)‖ ≤
      (q : ℝ) * ‖((w₁.1 - w₂.1 : V_h) : TruncL2 xMax)‖
    have hSub : ((F w₁.1 - F w₂.1 : V_h) : TruncL2 xMax) =
        γ • (discreteNonlinearOp xMax hx hβ hΓ V_h (w₁.1 : TruncL2 xMax) (w₁.1 : TruncL2 xMax) -
          discreteNonlinearOp xMax hx hβ hΓ V_h (w₂.1 : TruncL2 xMax) (w₂.1 : TruncL2 xMax)) := by
      simp only [F, Submodule.coe_sub, add_sub_add_left_eq_sub, smul_sub]
    rw [hSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
    calc γ * ‖discreteNonlinearOp xMax hx hβ hΓ V_h (w₁.1 : TruncL2 xMax) (w₁.1 : TruncL2 xMax) -
            discreteNonlinearOp xMax hx hβ hΓ V_h (w₂.1 : TruncL2 xMax) (w₂.1 : TruncL2 xMax)‖
        ≤ γ * (2 * K * R * ‖(w₁.1 : TruncL2 xMax) - (w₂.1 : TruncL2 xMax)‖) :=
          mul_le_mul_of_nonneg_left (norm_discreteNonlinearOp_diag_sub_le hw₁ hw₂) hγ
      _ = (γ * (2 * K * R)) * ‖((w₁.1 - w₂.1 : V_h) : TruncL2 xMax)‖ := by
          rw [Submodule.coe_sub]; ring
      _ ≤ (q : ℝ) * ‖((w₁.1 - w₂.1 : V_h) : TruncL2 xMax)‖ :=
          mul_le_mul_of_nonneg_right hLip (norm_nonneg _)
  obtain ⟨w_star, hw_mem, hw_fix, -⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps hContract
      (Metric.mem_closedBall_self hR : (0 : V_h) ∈ B) (edist_ne_top _ _)
  refine ⟨(w_star : TruncL2 xMax), ⟨SetLike.coe_mem w_star, ?_, ?_⟩,
      fun u ⟨hu_mem, huR, huEq⟩ ↦ ?_⟩
  · dsimp only [B] at hw_mem; rw [Metric.mem_closedBall, dist_zero_right] at hw_mem; exact hw_mem
  · exact (congr_arg Subtype.val hw_fix.eq).symm
  · let u' : B := ⟨⟨u, hu_mem⟩, by
      dsimp only [B]; rw [Metric.mem_closedBall, dist_zero_right]; exact huR⟩
    let w' : B := ⟨w_star, hw_mem⟩
    have huFix : Function.IsFixedPt (hMaps.restrict F B B) u' :=
      Subtype.ext (Subtype.ext huEq.symm)
    have hwFix : Function.IsFixedPt (hMaps.restrict F B B) w' :=
      Subtype.ext hw_fix.eq
    exact congr_arg (fun z : B ↦ (z.1 : TruncL2 xMax)) (hContract.fixedPoint_unique' huFix hwFix)

/-- Single-step existence and uniqueness on $\{w \in V_h \mid \|w\| \le R\}$ for the backward
Euler ($\mathrm{BDF}1$) startup equation when $\|U_0\| \le R / 2$ and $4 K R \tau \le 1$. -/
theorem existsUnique_bdf1_step_in_ball (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] {R τ : ℝ} {U₀ : TruncL2 xMax}
    (hR : 0 < R) (hτ : 0 < τ) (hU₀_mem : U₀ ∈ V_h) (hU₀_norm : ‖U₀‖ ≤ R / 2)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * τ ≤ 1) :
    ∃! U₁ : TruncL2 xMax, U₁ ∈ V_h ∧ ‖U₁‖ ≤ R ∧
      ∀ φ_h ∈ V_h,
        inner ℝ (τ⁻¹ • (U₁ - U₀)) φ_h + aggForm xMax Γ U₁ U₁ φ_h =
          breakForm xMax β Γ U₁ U₁ φ_h := by
  have hEquiv : ∀ U₁ : TruncL2 xMax, U₁ ∈ V_h →
      ((∀ φ_h ∈ V_h, inner ℝ (τ⁻¹ • (U₁ - U₀)) φ_h + aggForm xMax Γ U₁ U₁ φ_h =
          breakForm xMax β Γ U₁ U₁ φ_h) ↔
        U₁ = U₀ + τ • discreteNonlinearOp xMax hx hβ hΓ V_h U₁ U₁) := fun U₁ hU₁_mem ↦ by
    refine ⟨fun hWeak ↦ ?_, fun hFix φ_h hφ ↦ ?_⟩
    · have hVecEq : τ⁻¹ • (U₁ - U₀) = discreteNonlinearOp xMax hx hβ hΓ V_h U₁ U₁ :=
        eq_of_mem_of_inner_eq (V_h.smul_mem τ⁻¹ (V_h.sub_mem hU₁_mem hU₀_mem))
          (discreteNonlinearOp_mem U₁ U₁) fun φ_h hφ ↦ by
            rw [inner_discreteNonlinearOp U₁ U₁ hφ]; linarith [hWeak φ_h hφ]
      refine eq_add_of_sub_eq' ?_
      calc U₁ - U₀ = (τ * τ⁻¹) • (U₁ - U₀) := by rw [mul_inv_cancel₀ hτ.ne', one_smul]
        _ = τ • discreteNonlinearOp xMax hx hβ hΓ V_h U₁ U₁ := by rw [mul_smul, hVecEq]
    · rw [sub_eq_of_eq_add' hFix, inv_smul_smul₀ hτ.ne', inner_discreteNonlinearOp U₁ U₁ hφ]; ring
  obtain ⟨U₁, ⟨hMem, hNorm, hEq⟩, hUniq⟩ :=
    existsUnique_fixedPoint_affine_nonlinear hx hβ hΓ V_h hU₀_mem (q := (1 / 2 : ℝ≥0)) hR.le hτ.le
      (by norm_num) (by nlinarith)
      (by change τ * (2 * stabilityConst xMax C₀ b₀ * R) ≤ (1 / 2 : ℝ); linarith)
  exact ⟨U₁, ⟨hMem, hNorm, (hEquiv U₁ hMem).mpr hEq⟩,
    fun W ⟨hWMem, hWNorm, hWWeak⟩ ↦ hUniq W ⟨hWMem, hWNorm, (hEquiv W hWMem).mp hWWeak⟩⟩

/-- Single-step existence and uniqueness on $\{w \in V_h \mid \|w\| \le R\}$ for the
$\mathrm{BDF}2$ step equation when
$\|\frac{4}{3} U_{\mathrm{prev},1} - \frac{1}{3} U_{\mathrm{prev},2}\| \le \frac{2}{3} R$
and $2 K R \tau \le 1$. -/
theorem existsUnique_bdf2_step_in_ball (hx : ∀ i, 0 ≤ xMax i)
    (hβ : IsBoundedBreakageKernel xMax β b₀) (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] {R τ : ℝ}
    {U_prev1 U_prev2 : TruncL2 xMax} (hR : 0 < R) (hτ : 0 < τ)
    (hU1_mem : U_prev1 ∈ V_h) (hU2_mem : U_prev2 ∈ V_h)
    (hPrev_norm : ‖(4 / 3 : ℝ) • U_prev1 - (1 / 3 : ℝ) • U_prev2‖ ≤ (2 / 3 : ℝ) * R)
    (hτK : 2 * stabilityConst xMax C₀ b₀ * R * τ ≤ 1) :
    ∃! U_cur : TruncL2 xMax, U_cur ∈ V_h ∧ ‖U_cur‖ ≤ R ∧
      ∀ φ_h ∈ V_h,
        inner ℝ ((2 * τ)⁻¹ • ((3 : ℝ) • U_cur - (4 : ℝ) • U_prev1 + U_prev2)) φ_h +
          aggForm xMax Γ U_cur U_cur φ_h = breakForm xMax β Γ U_cur U_cur φ_h := by
  let b : TruncL2 xMax := (4 / 3 : ℝ) • U_prev1 - (1 / 3 : ℝ) • U_prev2
  have hb_mem : b ∈ V_h :=
    V_h.sub_mem (V_h.smul_mem (4 / 3 : ℝ) hU1_mem) (V_h.smul_mem (1 / 3 : ℝ) hU2_mem)
  have hEquiv : ∀ U_cur : TruncL2 xMax, U_cur ∈ V_h →
      ((∀ φ_h ∈ V_h,
          inner ℝ ((2 * τ)⁻¹ • ((3 : ℝ) • U_cur - (4 : ℝ) • U_prev1 + U_prev2)) φ_h +
            aggForm xMax Γ U_cur U_cur φ_h = breakForm xMax β Γ U_cur U_cur φ_h) ↔
        U_cur = b + ((2 / 3 : ℝ) * τ) • discreteNonlinearOp xMax hx hβ hΓ V_h U_cur U_cur) := by
    intro U_cur hCurMem
    have hComb : (3 : ℝ) • U_cur - (4 : ℝ) • U_prev1 + U_prev2 = (3 : ℝ) • (U_cur - b) := by
      dsimp [b]; simp only [smul_sub, smul_smul]; norm_num; abel
    refine ⟨fun hWeak ↦ ?_, fun hFix φ_h hφ ↦ ?_⟩
    · have hVecEq : (2 * τ)⁻¹ • ((3 : ℝ) • U_cur - (4 : ℝ) • U_prev1 + U_prev2) =
          discreteNonlinearOp xMax hx hβ hΓ V_h U_cur U_cur :=
        eq_of_mem_of_inner_eq (V_h.smul_mem (2 * τ)⁻¹ (V_h.add_mem
            (V_h.sub_mem (V_h.smul_mem 3 hCurMem) (V_h.smul_mem 4 hU1_mem)) hU2_mem))
          (discreteNonlinearOp_mem U_cur U_cur) fun φ_h hφ ↦ by
            rw [inner_discreteNonlinearOp U_cur U_cur hφ]; linarith [hWeak φ_h hφ]
      refine eq_add_of_sub_eq' ?_
      rw [← hVecEq, hComb, smul_smul, smul_smul,
        show 2 / 3 * τ * (2 * τ)⁻¹ * 3 = (1 : ℝ) by field_simp [hτ.ne'], one_smul]
    · have hVecEq : (2 * τ)⁻¹ • ((3 : ℝ) • U_cur - (4 : ℝ) • U_prev1 + U_prev2) =
          discreteNonlinearOp xMax hx hβ hΓ V_h U_cur U_cur := by
        rw [hComb, sub_eq_of_eq_add' hFix, smul_smul, smul_smul,
          show (2 * τ)⁻¹ * 3 * (2 / 3 * τ) = (1 : ℝ) by field_simp [hτ.ne'], one_smul]
      rw [hVecEq, inner_discreteNonlinearOp U_cur U_cur hφ]; ring
  obtain ⟨U_cur, ⟨hMem, hNorm, hEq⟩, hUniq⟩ :=
    existsUnique_fixedPoint_affine_nonlinear hx hβ hΓ V_h hb_mem (γ := (2 / 3 : ℝ) * τ)
      (q := (2 / 3 : ℝ≥0)) hR.le (by positivity) (by norm_num)
      (by have hbR : ‖b‖ ≤ (2 / 3 : ℝ) * R := hPrev_norm; nlinarith)
      (by change (2 / 3 : ℝ) * τ * (2 * stabilityConst xMax C₀ b₀ * R) ≤ (2 / 3 : ℝ); linarith)
  exact ⟨U_cur, ⟨hMem, hNorm, (hEquiv U_cur hMem).mpr hEq⟩,
    fun W ⟨hWMem, hWNorm, hWWeak⟩ ↦ hUniq W ⟨hWMem, hWNorm, (hEquiv W hWMem).mp hWWeak⟩⟩

end SingleStepContraction
end AlgebraicResidualsAndSolvability

/-! ### 3. Stability of the Fully Discrete $\mathrm{BDF}2$ Scheme and Unconditional Bootstrap -/

section BDF2StabilityAndBootstrap
variable {d : ℕ}

/-- First-step backward Euler $L^2(\mathcal{D})$ stability bound for `IsBDF2Solution` when
$\|U_h^1\| \le R$ and $2 K R \tau < 1$: both $\|U_h^1\|^2 \le (1 - 2 K R \tau)^{-1} \|U_h^0\|^2$
and $\|U_h^1\| \le (1 - 2 K R \tau)^{-1/2} \|U_h^0\|$. -/
theorem bdf2_stability_step_one {xMax : Fin d → ℝ} {β : Euc[d] → Euc[d] → Euc[d] → ℝ}
    {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ : ℝ} {V_h : Submodule ℝ (TruncL2 xMax)}
    [CompleteSpace V_h] {N : ℕ} {u_in : TruncL2 xMax} {U_h : ℕ → TruncL2 xMax}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsBDF2Solution xMax β Γ V_h τ N u_in U_h) (hN : 1 ≤ N) (hτ : 0 < τ)
    (hU₁ : ‖U_h 1‖ ≤ R) (hτK : 2 * stabilityConst xMax C₀ b₀ * R * τ < 1) :
    ‖U_h 1‖ ^ 2 ≤ (1 - 2 * stabilityConst xMax C₀ b₀ * R * τ)⁻¹ * ‖U_h 0‖ ^ 2 ∧
      ‖U_h 1‖ ≤ (1 - 2 * stabilityConst xMax C₀ b₀ * R * τ) ^ (-(1 : ℝ) / 2) * ‖U_h 0‖ := by
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K := stabilityConst_nonneg_of_kernels hx hβ hΓ
  obtain ⟨hMem, -, hStep1, -⟩ := isBDF2Solution_iff.mp hSol
  have hEq := hStep1 hN (U_h 1) (hMem 1 hN)
  rw [inner_backwardEulerDiff_self, Nat.sub_self] at hEq
  have hNonlin : breakForm xMax β Γ (U_h 1) (U_h 1) (U_h 1) -
      aggForm xMax Γ (U_h 1) (U_h 1) (U_h 1) ≤ K * R * ‖U_h 1‖ ^ 2 := by
    refine (le_abs_self _).trans <| (abs_breakForm_sub_aggForm_diag_le hx hβ hΓ (U_h 1)).trans ?_
    calc K * ‖U_h 1‖ ^ 3 = K * ‖U_h 1‖ * ‖U_h 1‖ ^ 2 := by ring
      _ ≤ K * R * ‖U_h 1‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU₁ hK) (sq_nonneg _)
  have hMul := mul_le_mul_of_nonneg_left
    (show (2 * τ)⁻¹ * (‖U_h 1‖ ^ 2 - ‖U_h 0‖ ^ 2 + ‖U_h 1 - U_h 0‖ ^ 2) ≤ K * R * ‖U_h 1‖ ^ 2
      by linarith) (show 0 ≤ 2 * τ by positivity)
  have hCancel : 2 * τ * ((2 * τ)⁻¹ * (‖U_h 1‖ ^ 2 - ‖U_h 0‖ ^ 2 + ‖U_h 1 - U_h 0‖ ^ 2)) =
      ‖U_h 1‖ ^ 2 - ‖U_h 0‖ ^ 2 + ‖U_h 1 - U_h 0‖ ^ 2 := by field_simp [hτ.ne']
  have hPosDen : 0 < 1 - 2 * K * R * τ := by linarith
  have hLin : (1 - 2 * K * R * τ) * ‖U_h 1‖ ^ 2 ≤ ‖U_h 0‖ ^ 2 := by
    nlinarith [sq_nonneg ‖U_h 1 - U_h 0‖]
  have hSq : ‖U_h 1‖ ^ 2 ≤ (1 - 2 * K * R * τ)⁻¹ * ‖U_h 0‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hLin (inv_nonneg.mpr hPosDen.le)
    rwa [inv_mul_cancel_left₀ hPosDen.ne'] at h1
  refine ⟨hSq, ?_⟩
  have hSqrt := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hPosDen.le),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_neg hPosDen.le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at hSqrt

/-- First-step discrete triple-norm bound for `IsBDF2Solution` when $\|U_h^1\| \le R$ and
$2 K R \tau < 1$. -/
theorem bdf2_stability_step_one_tripleNormSq {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ : ℝ}
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h] {N : ℕ} {u_in : TruncL2 xMax}
    {U_h : ℕ → TruncL2 xMax} (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsBDF2Solution xMax β Γ V_h τ N u_in U_h) (hN : 1 ≤ N) (hτ : 0 < τ)
    (hU₁ : ‖U_h 1‖ ≤ R) (hτK : 2 * stabilityConst xMax C₀ b₀ * R * τ < 1) :
    bdf2TripleNormSq (U_h 1) (U_h 0) ≤
      ((1 - 2 * stabilityConst xMax C₀ b₀ * R * τ)⁻¹ +
        (2 / Real.sqrt (1 - 2 * stabilityConst xMax C₀ b₀ * R * τ) + 1) ^ 2) * ‖U_h 0‖ ^ 2 := by
  let a := 1 - 2 * stabilityConst xMax C₀ b₀ * R * τ
  have ha : 0 < a := by dsimp [a]; linarith
  have hSq1 : ‖U_h 1‖ ^ 2 ≤ a⁻¹ * ‖U_h 0‖ ^ 2 :=
    (bdf2_stability_step_one hx hβ hΓ hSol hN hτ hU₁ hτK).1
  have hNorm1 : ‖U_h 1‖ ≤ (1 / Real.sqrt a) * ‖U_h 0‖ := by
    have hSqrt := Real.sqrt_le_sqrt hSq1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr ha.le),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv, ← one_div] at hSqrt
  have hTri : ‖(2 : ℝ) • U_h 1 - U_h 0‖ ≤ (2 / Real.sqrt a + 1) * ‖U_h 0‖ := by
    calc ‖(2 : ℝ) • U_h 1 - U_h 0‖ ≤ ‖(2 : ℝ) • U_h 1‖ + ‖U_h 0‖ := norm_sub_le _ _
      _ = 2 * ‖U_h 1‖ + ‖U_h 0‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ ≤ 2 * ((1 / Real.sqrt a) * ‖U_h 0‖) + ‖U_h 0‖ := by linarith
      _ = (2 / Real.sqrt a + 1) * ‖U_h 0‖ := by ring
  have hSq2 : ‖(2 : ℝ) • U_h 1 - U_h 0‖ ^ 2 ≤ (2 / Real.sqrt a + 1) ^ 2 * ‖U_h 0‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans_eq (mul_pow _ _ 2)
  rw [bdf2TripleNormSq_apply]; linarith

/-- Discrete Grönwall triple-norm stability estimate for `IsBDF2Solution` across steps
$2 \le n \le N$ when $\|U_h^m\| \le R$ for $2 \le m \le n$ and $4 K R \tau < 1$. -/
theorem bdf2_stability_tripleNormSq_le {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ : ℝ}
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h] {N n : ℕ} {u_in : TruncL2 xMax}
    {U_h : ℕ → TruncL2 xMax} (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsBDF2Solution xMax β Γ V_h τ N u_in U_h) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hτ : 0 < τ)
    (hUm : ∀ m, 2 ≤ m → m ≤ n → ‖U_h m‖ ≤ R)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * τ < 1) :
    bdf2TripleNormSq (U_h n) (U_h (n - 1)) ≤
      bdf2TripleNormSq (U_h 1) (U_h 0) / (1 - 4 * stabilityConst xMax C₀ b₀ * R * τ) *
        Real.exp (4 * stabilityConst xMax C₀ b₀ * R * τ * ((n : ℝ) - 2) /
          (1 - 4 * stabilityConst xMax C₀ b₀ * R * τ)) := by
  let K := stabilityConst xMax C₀ b₀
  let α := 4 * K * R * τ
  have hK : 0 ≤ K := stabilityConst_nonneg_of_kernels hx hβ hΓ
  have hR : 0 ≤ R := (norm_nonneg (U_h 2)).trans (hUm 2 le_rfl hn2)
  have hPosDen : 0 < 1 - α := by dsimp [α, K]; linarith
  obtain ⟨hMem, -, -, hStep⟩ := isBDF2Solution_iff.mp hSol
  have hOneStep : ∀ m, 2 ≤ m → m ≤ n →
      bdf2TripleNormSq (U_h m) (U_h (m - 1)) ≤
        bdf2TripleNormSq (U_h (m - 1)) (U_h (m - 2)) / (1 - α) := fun m hm2 hmn ↦ by
    have hmN : m ≤ N := hmn.trans hnN
    have hEq := hStep m hm2 hmN (U_h m) (hMem m hmN)
    rw [inner_bdf2Diff_self] at hEq
    have hNonlin : breakForm xMax β Γ (U_h m) (U_h m) (U_h m) -
        aggForm xMax Γ (U_h m) (U_h m) (U_h m) ≤
        K * R * bdf2TripleNormSq (U_h m) (U_h (m - 1)) := by
      refine (le_abs_self _).trans <|
        (abs_breakForm_sub_aggForm_diag_le hx hβ hΓ (U_h m)).trans ?_
      calc K * ‖U_h m‖ ^ 3 = K * ‖U_h m‖ * ‖U_h m‖ ^ 2 := by ring
        _ ≤ K * R * ‖U_h m‖ ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hUm m hm2 hmn) hK) (sq_nonneg _)
        _ ≤ K * R * bdf2TripleNormSq (U_h m) (U_h (m - 1)) :=
            mul_le_mul_of_nonneg_left (norm_sq_le_bdf2TripleNormSq _ _) (mul_nonneg hK hR)
    have hMul := mul_le_mul_of_nonneg_left
      (show (4 * τ)⁻¹ * (bdf2TripleNormSq (U_h m) (U_h (m - 1)) -
            bdf2TripleNormSq (U_h (m - 1)) (U_h (m - 2)) +
            ‖U_h m - (2 : ℝ) • U_h (m - 1) + U_h (m - 2)‖ ^ 2) ≤
          K * R * bdf2TripleNormSq (U_h m) (U_h (m - 1)) by linarith)
      (show 0 ≤ 4 * τ by positivity)
    have hCancel : 4 * τ * ((4 * τ)⁻¹ * (bdf2TripleNormSq (U_h m) (U_h (m - 1)) -
        bdf2TripleNormSq (U_h (m - 1)) (U_h (m - 2)) +
        ‖U_h m - (2 : ℝ) • U_h (m - 1) + U_h (m - 2)‖ ^ 2)) =
        bdf2TripleNormSq (U_h m) (U_h (m - 1)) - bdf2TripleNormSq (U_h (m - 1)) (U_h (m - 2)) +
          ‖U_h m - (2 : ℝ) • U_h (m - 1) + U_h (m - 2)‖ ^ 2 := by field_simp [hτ.ne']
    exact (le_div_iff₀ hPosDen).mpr
      (by dsimp [α]; nlinarith [sq_nonneg ‖U_h m - (2 : ℝ) • U_h (m - 1) + U_h (m - 2)‖])
  suffices ∀ k, 2 ≤ k → k ≤ n →
      bdf2TripleNormSq (U_h k) (U_h (k - 1)) ≤ bdf2TripleNormSq (U_h 1) (U_h 0) / (1 - α) *
        Real.exp (α * ((k : ℝ) - 2) / (1 - α)) from this n hn2 le_rfl
  intro k hk2
  induction k, hk2 using Nat.le_induction with
  | base => intro _; simpa using hOneStep 2 le_rfl hn2
  | succ k _ ih =>
      intro hk1n
      have hFactor : (1 - α)⁻¹ ≤ Real.exp (α / (1 - α)) := by
        rw [show (1 - α)⁻¹ = α / (1 - α) + 1 by field_simp [hPosDen.ne']; ring]
        exact Real.add_one_le_exp _
      calc bdf2TripleNormSq (U_h (k + 1)) (U_h k)
          ≤ bdf2TripleNormSq (U_h k) (U_h (k - 1)) * (1 - α)⁻¹ := by
            simpa [div_eq_mul_inv] using hOneStep (k + 1) (by omega) hk1n
        _ ≤ (bdf2TripleNormSq (U_h 1) (U_h 0) / (1 - α) *
              Real.exp (α * ((k : ℝ) - 2) / (1 - α))) * Real.exp (α / (1 - α)) :=
            mul_le_mul (ih (Nat.le_of_succ_le hk1n)) hFactor (inv_nonneg.mpr hPosDen.le)
              (mul_nonneg (div_nonneg (bdf2TripleNormSq_nonneg _ _) hPosDen.le)
                (Real.exp_nonneg _))
        _ = bdf2TripleNormSq (U_h 1) (U_h 0) / (1 - α) *
              Real.exp (α * (((k + 1 : ℕ) : ℝ) - 2) / (1 - α)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- Mesh-independent finite-horizon $\mathrm{BDF}2$ stability amplification factor $K_T$. -/
def bdf2StabilityFactor (K R T : ℝ) : ℝ :=
  Real.sqrt (2 * ((2 + (2 * Real.sqrt 2 + 1) ^ 2) * Real.exp (8 * K * R * T)))

theorem bdf2StabilityFactor_def : bdf2StabilityFactor = fun K R T : ℝ ↦
    Real.sqrt (2 * ((2 + (2 * Real.sqrt 2 + 1) ^ 2) * Real.exp (8 * K * R * T))) := by rfl

@[simp, grind =] theorem bdf2StabilityFactor_apply (K R T : ℝ) : bdf2StabilityFactor K R T =
    Real.sqrt (2 * ((2 + (2 * Real.sqrt 2 + 1) ^ 2) * Real.exp (8 * K * R * T))) := by rfl

/-- Strict positivity of `bdf2StabilityFactor K R T` for all real parameters. -/
theorem bdf2StabilityFactor_pos (K R T : ℝ) : 0 < bdf2StabilityFactor K R T := by
  rw [bdf2StabilityFactor_apply]; exact Real.sqrt_pos.mpr (by positivity)

/-- Lower bound $1 \le K_T$ for nonnegative $K, R, T$. -/
theorem one_le_bdf2StabilityFactor {K R T : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    1 ≤ bdf2StabilityFactor K R T := by
  rw [bdf2StabilityFactor_apply, ← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  have hExp : 1 ≤ Real.exp (8 * K * R * T) := Real.one_le_exp (by positivity)
  nlinarith [sq_nonneg (2 * Real.sqrt 2 + 1)]

private lemma bdf2_stability_norm_le_of_horizon {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R τ T : ℝ}
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h] {M n : ℕ} {u_in : TruncL2 xMax}
    {U_h : ℕ → TruncL2 xMax} (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsBDF2Solution xMax β Γ V_h τ M u_in U_h) (hM : 1 ≤ M) (hτ : 0 < τ)
    (hT : 0 ≤ T) (hMτ : (M : ℝ) * τ ≤ T)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * τ ≤ 1 / 2)
    (hUm : ∀ m ≤ M, ‖U_h m‖ ≤ R) (hn : n ≤ M) :
    ‖U_h n‖ ≤ bdf2StabilityFactor (stabilityConst xMax C₀ b₀) R T * ‖U_h 0‖ := by
  let K := stabilityConst xMax C₀ b₀
  have hK : 0 ≤ K := stabilityConst_nonneg_of_kernels hx hβ hΓ
  have hR : 0 ≤ R := (norm_nonneg (U_h 0)).trans (hUm 0 (Nat.zero_le M))
  have hKRτ_nonneg : 0 ≤ K * R * τ := by positivity
  have hFacSq : (bdf2StabilityFactor K R T) ^ 2 =
      2 * ((2 + (2 * Real.sqrt 2 + 1) ^ 2) * Real.exp (8 * K * R * T)) := by
    rw [bdf2StabilityFactor_apply]; exact Real.sq_sqrt (by positivity)
  have hExp1 : 1 ≤ Real.exp (8 * K * R * T) := Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_bdf2StabilityFactor hK hR hT) (norm_nonneg (U_h 0))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hn2
  · have hStep1 := (bdf2_stability_step_one hx hβ hΓ hSol hM hτ (hUm 1 hM) (by linarith)).1
    have hInv2 : (1 - 2 * K * R * τ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hSq : ‖U_h 1‖ ^ 2 ≤ (bdf2StabilityFactor K R T * ‖U_h 0‖) ^ 2 := by
      calc ‖U_h 1‖ ^ 2 ≤ 2 * ‖U_h 0‖ ^ 2 :=
            hStep1.trans (mul_le_mul_of_nonneg_right hInv2 (sq_nonneg _))
        _ ≤ (bdf2StabilityFactor K R T) ^ 2 * ‖U_h 0‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (by rw [hFacSq]; nlinarith [sq_nonneg (2 * Real.sqrt 2 + 1)]) (sq_nonneg _)
        _ = (bdf2StabilityFactor K R T * ‖U_h 0‖) ^ 2 := (mul_pow _ _ 2).symm
    have hSqrt := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (bdf2StabilityFactor_pos K R T).le (norm_nonneg _))] at hSqrt
  · have hE1 := bdf2_stability_step_one_tripleNormSq hx hβ hΓ hSol hM hτ (hUm 1 hM) (by linarith)
    have hInv2 : (1 - 2 * K * R * τ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hInv4 : (1 - 4 * K * R * τ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hSqrtLo : (Real.sqrt 2)⁻¹ ≤ Real.sqrt (1 - 2 * K * R * τ) := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt (by linarith)
    have hDivSqrt : 2 / Real.sqrt (1 - 2 * K * R * τ) ≤ 2 * Real.sqrt 2 := by
      have hInv := inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hSqrtLo
      rw [inv_inv] at hInv
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 2)
    have hBrackSq : (2 / Real.sqrt (1 - 2 * K * R * τ) + 1) ^ 2 ≤ (2 * Real.sqrt 2 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hE1Bound : bdf2TripleNormSq (U_h 1) (U_h 0) ≤
        (2 + (2 * Real.sqrt 2 + 1) ^ 2) * ‖U_h 0‖ ^ 2 :=
      hE1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have hEn := bdf2_stability_tripleNormSq_le hx hβ hΓ hSol hn2 hn hτ
      (fun m _ hmn ↦ hUm m (hmn.trans hn)) (by linarith)
    have hExpArg : 4 * K * R * τ * ((n : ℝ) - 2) / (1 - 4 * K * R * τ) ≤ 8 * K * R * T := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn_le_M : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
      have hNumNonneg : 0 ≤ 4 * K * R * τ * ((n : ℝ) - 2) := by
        have : 0 ≤ (n : ℝ) - 2 := by linarith
        positivity
      calc 4 * K * R * τ * ((n : ℝ) - 2) / (1 - 4 * K * R * τ)
          ≤ (4 * K * R * τ * ((n : ℝ) - 2)) * 2 := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hInv4 hNumNonneg
        _ ≤ 8 * K * R * ((M : ℝ) * τ) := by nlinarith
        _ ≤ 8 * K * R * T := mul_le_mul_of_nonneg_left hMτ (by positivity)
    have hPref : bdf2TripleNormSq (U_h 1) (U_h 0) / (1 - 4 * K * R * τ) ≤
        2 * (2 + (2 * Real.sqrt 2 + 1) ^ 2) * ‖U_h 0‖ ^ 2 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hE1Bound hInv4 (inv_nonneg.mpr (by linarith)) (by positivity)).trans_eq
        (by ring)
    have hSq : ‖U_h n‖ ^ 2 ≤ (bdf2StabilityFactor K R T * ‖U_h 0‖) ^ 2 := by
      calc ‖U_h n‖ ^ 2 ≤ bdf2TripleNormSq (U_h n) (U_h (n - 1)) := norm_sq_le_bdf2TripleNormSq _ _
        _ ≤ (2 * (2 + (2 * Real.sqrt 2 + 1) ^ 2) * ‖U_h 0‖ ^ 2) * Real.exp (8 * K * R * T) :=
            hEn.trans (mul_le_mul hPref (Real.exp_le_exp.mpr hExpArg) (Real.exp_nonneg _)
              (by positivity))
        _ = (bdf2StabilityFactor K R T * ‖U_h 0‖) ^ 2 := by rw [mul_pow, hFacSq]; ring
    have hSqrt := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (bdf2StabilityFactor_pos K R T).le (norm_nonneg _))] at hSqrt

/-- Uniform $h$-independent finite-horizon $L^2(\mathcal{D})$ stability bound
$\|U_h^n\| \le K_T \|U_h^0\|$ for all $0 \le n \le N$ when $\tau = T / N$ and
$4 K R \tau \le \frac{1}{2}$. -/
theorem bdf2_stability_norm_le_uniform {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R T : ℝ}
    {V_h : Submodule ℝ (TruncL2 xMax)} [CompleteSpace V_h] {N n : ℕ} {u_in : TruncL2 xMax}
    {U_h : ℕ → TruncL2 xMax} (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (hSol : IsBDF2Solution xMax β Γ V_h (timeStep T N) N u_in U_h) (hT : 0 < T) (hN : 1 ≤ N)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * timeStep T N ≤ 1 / 2)
    (hUm : ∀ m ≤ N, ‖U_h m‖ ≤ R) (hn : n ≤ N) :
    ‖U_h n‖ ≤ bdf2StabilityFactor (stabilityConst xMax C₀ b₀) R T * ‖U_h 0‖ := by
  have hNτ : (N : ℝ) * timeStep T N ≤ T := by rw [← timeNode_apply, timeNode_self (by omega)]
  exact bdf2_stability_norm_le_of_horizon hx hβ hΓ hSol hN (timeStep_pos hT hN) hT.le hNτ hτK
    hUm hn

/-- Unconditional bootstrap existence, uniqueness, and $h$-independent $L^2(\mathcal{D})$
stability of `IsBDF2Solution` on $\{w \in V_h \mid \|w\| \le R\}$ over $0 \le n \le N$ whenever
$4 K R \tau \le \frac{1}{2}$ and $\frac{5}{3} K_T \|\Pi_h u_{\mathrm{in}}\| \le \frac{2}{3} R$. -/
theorem existsUnique_bdf2Solution_in_ball_and_norm_le {xMax : Fin d → ℝ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {Γ : Euc[d] → Euc[d] → ℝ} {b₀ C₀ R T : ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (hβ : IsBoundedBreakageKernel xMax β b₀)
    (hΓ : IsBoundedCollisionKernel xMax Γ C₀)
    (V_h : Submodule ℝ (TruncL2 xMax)) [CompleteSpace V_h] {N : ℕ} (u_in : TruncL2 xMax)
    (hT : 0 < T) (hN : 1 ≤ N) (hR : 0 < R)
    (hτK : 4 * stabilityConst xMax C₀ b₀ * R * timeStep T N ≤ 1 / 2)
    (hInit : (5 / 3 : ℝ) * bdf2StabilityFactor (stabilityConst xMax C₀ b₀) R T *
      ‖V_h.starProjection u_in‖ ≤ (2 / 3 : ℝ) * R) :
    (∃ U_h : ℕ → TruncL2 xMax,
        IsBDF2Solution xMax β Γ V_h (timeStep T N) N u_in U_h ∧
        (∀ n ≤ N, ‖U_h n‖ ≤ R) ∧
        ∀ n ≤ N, ‖U_h n‖ ≤ bdf2StabilityFactor (stabilityConst xMax C₀ b₀) R T * ‖U_h 0‖) ∧
      ∀ U₁ U₂ : ℕ → TruncL2 xMax,
        IsBDF2Solution xMax β Γ V_h (timeStep T N) N u_in U₁ →
        IsBDF2Solution xMax β Γ V_h (timeStep T N) N u_in U₂ →
        (∀ n ≤ N, ‖U₁ n‖ ≤ R) → (∀ n ≤ N, ‖U₂ n‖ ≤ R) → ∀ n ≤ N, U₁ n = U₂ n := by
  classical
  let K := stabilityConst xMax C₀ b₀
  let τ := timeStep T N
  let U₀ : TruncL2 xMax := V_h.starProjection u_in
  have hN_ne : N ≠ 0 := by omega
  have hK : 0 ≤ K := stabilityConst_nonneg_of_kernels hx hβ hΓ
  have hτ : 0 < τ := timeStep_pos hT hN
  have hU₀_mem : U₀ ∈ V_h := by
    change V_h.starProjection u_in ∈ V_h
    rw [Submodule.starProjection_apply]; exact SetLike.coe_mem _
  have hU₀_le_S : ‖U₀‖ ≤ bdf2StabilityFactor K R T * ‖U₀‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_bdf2StabilityFactor hK hR.le hT.le) (norm_nonneg U₀)
  have hU₀_half : ‖U₀‖ ≤ R / 2 := by
    change ‖V_h.starProjection u_in‖ ≤ R / 2; dsimp [K, U₀] at hU₀_le_S; linarith
  have hStep1Ex := existsUnique_bdf1_step_in_ball hx hβ hΓ V_h hR hτ hU₀_mem hU₀_half
    (by dsimp [K, τ] at hτK ⊢; linarith)
  let U₁_val : TruncL2 xMax := hStep1Ex.exists.choose
  have hU₁_spec : U₁_val ∈ V_h ∧ ‖U₁_val‖ ≤ R ∧
      ∀ φ_h ∈ V_h, inner ℝ (τ⁻¹ • (U₁_val - U₀)) φ_h + aggForm xMax Γ U₁_val U₁_val φ_h =
        breakForm xMax β Γ U₁_val U₁_val φ_h := hStep1Ex.exists.choose_spec
  let nextStep (w₁ w₂ : TruncL2 xMax) : TruncL2 xMax :=
    if h : w₁ ∈ V_h ∧ w₂ ∈ V_h ∧ ‖(4 / 3 : ℝ) • w₁ - (1 / 3 : ℝ) • w₂‖ ≤ (2 / 3 : ℝ) * R then
      (existsUnique_bdf2_step_in_ball hx hβ hΓ V_h hR hτ h.1 h.2.1 h.2.2
        (by dsimp [K, τ] at hτK ⊢; linarith)).exists.choose
    else 0
  let pairSeq : ℕ → TruncL2 xMax × TruncL2 xMax := fun k ↦
    Nat.rec (U₀, U₁_val) (fun _ p ↦ (p.2, nextStep p.2 p.1)) k
  let U_h : ℕ → TruncL2 xMax := fun k ↦ (pairSeq k).1
  have hU_zero : U_h 0 = U₀ := rfl
  have hU_one : U_h 1 = U₁_val := rfl
  have hU_succ2 : ∀ k, U_h (k + 2) = nextStep (U_h (k + 1)) (U_h k) := fun _ ↦ rfl
  have hPrefix : ∀ M, 1 ≤ M → M ≤ N →
      IsBDF2Solution xMax β Γ V_h τ M u_in U_h ∧ ∀ m ≤ M, ‖U_h m‖ ≤ R := by
    intro M hM1
    induction M, hM1 using Nat.le_induction with
    | base =>
        intro _
        refine ⟨isBDF2Solution_iff.mpr ⟨?_, hU_zero, ?_, fun _ hn2 hn1 ↦ by omega⟩, ?_⟩
        · intro m hm; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
          · exact hU₀_mem
          · exact hU₁_spec.1
        · intro _ φ_h hφ
          rw [backwardEulerDiff_apply, Nat.sub_self, hU_zero, hU_one]; exact hU₁_spec.2.2 φ_h hφ
        · intro m hm; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
          · rw [hU_zero]; linarith
          · rw [hU_one]; exact hU₁_spec.2.1
    | succ M hM1 ih =>
        intro hM1N
        obtain ⟨hSolM, hBallM⟩ := ih (Nat.le_of_succ_le hM1N)
        have hMτ : (M : ℝ) * τ ≤ T := by
          have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_succ_le hM1N
          have hNτ : (N : ℝ) * τ = T := by dsimp [τ]; rw [← timeNode_apply, timeNode_self hN_ne]
          exact (mul_le_mul_of_nonneg_right hMN hτ.le).trans_eq hNτ
        have hUnifM : ∀ m ≤ M, ‖U_h m‖ ≤ bdf2StabilityFactor K R T * ‖U₀‖ := fun m hm ↦ by
          rw [← hU_zero]
          exact bdf2_stability_norm_le_of_horizon hx hβ hΓ hSolM hM1 hτ hT.le hMτ hτK hBallM hm
        have hPrev : ‖(4 / 3 : ℝ) • U_h M - (1 / 3 : ℝ) • U_h (M - 1)‖ ≤ (2 / 3 : ℝ) * R := by
          have h1 := hUnifM M le_rfl
          have h2 := hUnifM (M - 1) (Nat.sub_le M 1)
          calc ‖(4 / 3 : ℝ) • U_h M - (1 / 3 : ℝ) • U_h (M - 1)‖
              ≤ ‖(4 / 3 : ℝ) • U_h M‖ + ‖(1 / 3 : ℝ) • U_h (M - 1)‖ := norm_sub_le _ _
            _ = (4 / 3 : ℝ) * ‖U_h M‖ + (1 / 3 : ℝ) * ‖U_h (M - 1)‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
            _ ≤ (2 / 3 : ℝ) * R := by linarith
        obtain ⟨hMemM, -, hStep1M, hStep2M⟩ := isBDF2Solution_iff.mp hSolM
        have hCond : U_h M ∈ V_h ∧ U_h (M - 1) ∈ V_h ∧
            ‖(4 / 3 : ℝ) • U_h M - (1 / 3 : ℝ) • U_h (M - 1)‖ ≤ (2 / 3 : ℝ) * R :=
          ⟨hMemM M le_rfl, hMemM (M - 1) (Nat.sub_le M 1), hPrev⟩
        have hEqNext : U_h (M + 1) =
            (existsUnique_bdf2_step_in_ball hx hβ hΓ V_h hR hτ hCond.1 hCond.2.1 hCond.2.2
              (by dsimp [K, τ] at hτK ⊢; linarith)).exists.choose := by
          rw [show M + 1 = (M - 1) + 2 by omega, hU_succ2 (M - 1)]
          simp only [show (M - 1) + 1 = M by omega, nextStep]; split_ifs; rfl
        have hSpecNext := (existsUnique_bdf2_step_in_ball hx hβ hΓ V_h hR hτ hCond.1 hCond.2.1
          hCond.2.2 (by dsimp [K, τ] at hτK ⊢; linarith)).exists.choose_spec
        rw [← hEqNext] at hSpecNext
        refine ⟨isBDF2Solution_iff.mpr ⟨?_, hU_zero, fun _ ↦ hStep1M hM1, ?_⟩, ?_⟩
        · intro m hm; rcases Nat.of_le_succ hm with hmM | rfl
          · exact hMemM m hmM
          · exact hSpecNext.1
        · intro n hn2 hnSucc φ_h hφ; rcases Nat.of_le_succ hnSucc with hnM | rfl
          · exact hStep2M n hn2 hnM φ_h hφ
          · rw [bdf2Diff_apply, show M + 1 - 1 = M by omega, show M + 1 - 2 = M - 1 by omega]
            exact hSpecNext.2.2 φ_h hφ
        · intro m hm; rcases Nat.of_le_succ hm with hmM | rfl
          · exact hBallM m hmM
          · exact hSpecNext.2.1
  obtain ⟨hSolN, hBallN⟩ := hPrefix N hN le_rfl
  refine ⟨⟨U_h, hSolN, hBallN, fun n hn ↦
      bdf2_stability_norm_le_uniform hx hβ hΓ hSolN hT hN hτK hBallN hn⟩, ?_⟩
  intro W₁ W₂ hSol₁ hSol₂ hB₁ hB₂ n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hnN
      obtain ⟨hMem₁, hInit₁, hStep1₁, hStep2₁⟩ := isBDF2Solution_iff.mp hSol₁
      obtain ⟨hMem₂, hInit₂, hStep1₂, hStep2₂⟩ := isBDF2Solution_iff.mp hSol₂
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · exact hInit₁.trans hInit₂.symm
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with rfl | hn2
      · refine hStep1Ex.unique ⟨hMem₁ 1 hN, hB₁ 1 hN, ?_⟩ ⟨hMem₂ 1 hN, hB₂ 1 hN, ?_⟩
        · intro φ_h hφ
          have h1 := hStep1₁ hN φ_h hφ
          rwa [backwardEulerDiff_apply, Nat.sub_self, hInit₁] at h1
        · intro φ_h hφ
          have h2 := hStep1₂ hN φ_h hφ
          rwa [backwardEulerDiff_apply, Nat.sub_self, hInit₂] at h2
      · have hEqPrev1 : W₁ (n - 1) = W₂ (n - 1) := ih (n - 1) (by omega) (by omega)
        have hEqPrev2 : W₁ (n - 2) = W₂ (n - 2) := ih (n - 2) (by omega) (by omega)
        have hDiffMem : W₁ n - W₂ n ∈ V_h := V_h.sub_mem (hMem₁ n hnN) (hMem₂ n hnN)
        have hDiffVec : (3 / (2 * τ)) • (W₁ n - W₂ n) =
            discreteNonlinearOp xMax hx hβ hΓ V_h (W₁ n) (W₁ n) -
              discreteNonlinearOp xMax hx hβ hΓ V_h (W₂ n) (W₂ n) := by
          refine eq_of_mem_of_inner_eq (V_h.smul_mem _ hDiffMem)
            (V_h.sub_mem (discreteNonlinearOp_mem _ _) (discreteNonlinearOp_mem _ _))
            fun φ_h hφ ↦ ?_
          have hSubDiff : bdf2Diff τ W₁ n - bdf2Diff τ W₂ n = (3 / (2 * τ)) • (W₁ n - W₂ n) := by
            rw [bdf2Diff_apply, bdf2Diff_apply, hEqPrev1, hEqPrev2, ← smul_sub,
              show ((3 : ℝ) • W₁ n - (4 : ℝ) • W₂ (n - 1) + W₂ (n - 2)) -
                ((3 : ℝ) • W₂ n - (4 : ℝ) • W₂ (n - 1) + W₂ (n - 2)) = (3 : ℝ) • (W₁ n - W₂ n)
                by rw [smul_sub]; abel, smul_smul]
            ring_nf
          rw [← hSubDiff, inner_sub_left, inner_sub_left, inner_discreteNonlinearOp _ _ hφ,
            inner_discreteNonlinearOp _ _ hφ]
          linarith [hStep2₁ n hn2 hnN φ_h hφ, hStep2₂ n hn2 hnN φ_h hφ]
        have hNormIneq : (3 / (2 * τ)) * ‖W₁ n - W₂ n‖ ≤ 2 * K * R * ‖W₁ n - W₂ n‖ := by
          have h1 : ‖(3 / (2 * τ)) • (W₁ n - W₂ n)‖ = (3 / (2 * τ)) * ‖W₁ n - W₂ n‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [← h1, hDiffVec]
          exact norm_discreteNonlinearOp_diag_sub_le (hB₁ n hnN) (hB₂ n hnN)
        have hMul := mul_le_mul_of_nonneg_left hNormIneq (show 0 ≤ 2 * τ by positivity)
        have hLHS : 2 * τ * ((3 / (2 * τ)) * ‖W₁ n - W₂ n‖) = 3 * ‖W₁ n - W₂ n‖ := by
          field_simp [hτ.ne']
        have hZero : ‖W₁ n - W₂ n‖ = 0 := by
          have hNN := norm_nonneg (W₁ n - W₂ n)
          have hRHS : 2 * τ * (2 * K * R * ‖W₁ n - W₂ n‖) = (4 * K * R * τ) * ‖W₁ n - W₂ n‖ := by
            ring
          rw [hLHS, hRHS] at hMul
          have hStrict : 4 * K * R * τ < 3 := by dsimp [K, τ] at hτK ⊢; linarith
          nlinarith
        exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

end BDF2StabilityAndBootstrap

end

end Papers.arxiv_2604_10613
