module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiahua Jiang and Carmeliza Navasca, "Proximal Gradient-based Low Rank Tensor Decomposition for
State Dependent Riccati Equation", arXiv:2605.21885, https://arxiv.org/abs/2605.21885. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.HurwitzISS
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Infinite-Horizon Optimal Control, HJB Equations, and SDRE Stabilization

Formalization of Section 2 (Problem Formulation, Section 2.1 Optimality Conditions / HJB, and
Section 2.2 State-Dependent Riccati Equation & Stability) of Jiang and Navasca (2026),
arXiv:2605.21885:

1. **General infinite-horizon optimal control & HJB**: `OptimalControl.IsControlledTrajOn`,
   `OptimalControl.hjbHamiltonian`, `OptimalControl.IsHJBSolution`, exact finite-horizon HJB
   path identity and bounds, infinite-horizon verification theorems, and the convex first-order
   minimizer equivalence `OptimalControl.isMinOn_iff_fderiv_eq_zero_of_convexOn`.
2. **Control-affine quadratic LQR/SDRE & Riccati equations**: `OptimalControl.lqrRunningCost`,
   `OptimalControl.controlAffineDyn`, Euclidean quadratic-form gradients and the state-dependent
   product rule `OptimalControl.hasFDerivAt_stateDep_quadForm`, first-order HJB minimization
   equivalence, `OptimalControl.areResidual` and `OptimalControl.sdreResidual`, completion of
   squares `OptimalControl.lqr_hamiltonian_completion_of_squares`, and HJB-to-ARE equivalence.
3. **Lyapunov & Hurwitz stabilization**: ARE Lyapunov identity, Lyapunov-to-Hurwitz stability,
   constant closed-loop exponential decay (via
   `ContinuousLinearMap.IsHurwitzStable.exists_exp_decay`, `ODE.eq_exp_smul_of_isLinearSol_zero`,
   and `ODE.IsLinearCaratheodorySolFrom`), common-Lyapunov decay for state-dependent SDRE systems,
   and a smooth `Fin 2` counterexample showing frozen-state Hurwitz stability is insufficient.
4. **Non-vacuity witnesses on `Fin 2`**: constant LQR and state-dependent SDRE witnesses.

## Main declarations

* `OptimalControl.IsControlledTrajOn`, `OptimalControl.hjbHamiltonian`,
  `OptimalControl.IsHJBSolution`, `OptimalControl.hjb_path_identity`,
  `OptimalControl.hjb_finite_horizon_le`, `OptimalControl.hjb_finite_horizon_eq`,
  `OptimalControl.hjb_infinite_horizon_le`, `OptimalControl.hjb_infinite_horizon_eq`,
  `OptimalControl.hjb_infinite_horizon_le_of_integrableOn`,
  `OptimalControl.hjb_infinite_horizon_eq_of_integrableOn`,
  `OptimalControl.fderiv_eq_zero_of_isMinOn`,
  `OptimalControl.isMinOn_iff_fderiv_eq_zero_of_convexOn`,
  `OptimalControl.isMinOn_iff_gradient_eq_zero_of_convexOn`.
* `OptimalControl.lqrRunningCost`, `OptimalControl.controlAffineDyn`,
  `OptimalControl.hasGradientAt_quadForm_euclidean`,
  `OptimalControl.hasGradientAt_dotProduct_quadForm`,
  `OptimalControl.hasFDerivAt_stateDep_quadForm`,
  `OptimalControl.hasDerivAt_stateDep_quadForm_curve`,
  `OptimalControl.convexOn_hjbHamiltonian_lqr`, `OptimalControl.hasFDerivAt_hjbHamiltonian_lqr`,
  `OptimalControl.isMinOn_hjbHamiltonian_lqr_iff`,
  `OptimalControl.isMinOn_hjbHamiltonian_lqr_two_smul_iff`,
  `OptimalControl.transpose_gain_mulVec_eq_hjb2b`, `OptimalControl.areResidual`,
  `OptimalControl.sdreResidual`, `OptimalControl.lqr_hamiltonian_completion_of_squares`,
  `OptimalControl.sdre_hamiltonian_completion_of_squares`,
  `OptimalControl.isHJBSolution_lqr_iff_areResidual_eq_zero`,
  `OptimalControl.sdre_hjb_residual_vanish_of_eq_zero`.
* `OptimalControl.are_lyapunov_identity`, `OptimalControl.posDef_add_riccatiQuad`,
  `OptimalControl.isHurwitzStable_of_lyapunov`,
  `OptimalControl.isHurwitzStable_toEuclideanCLM_of_lyapunov`,
  `OptimalControl.isHurwitzStable_closedLoop_of_areResidual`,
  `OptimalControl.exists_exp_decay_euclidean_of_isHurwitzStable`,
  `OptimalControl.exists_exp_decay_of_isHurwitzStable`,
  `OptimalControl.tendsto_zero_of_isHurwitzStable`,
  `OptimalControl.exists_exp_decay_Ici_of_isHurwitzStable`,
  `OptimalControl.tendsto_zero_of_isHurwitzStable_Ici`,
  `OptimalControl.tendsto_zero_closedLoop_of_areResidual`,
  `OptimalControl.exists_exp_decay_of_stateDep_lyapunov`,
  `OptimalControl.tendsto_zero_of_stateDep_lyapunov`,
  `OptimalControl.tendsto_zero_sdre_of_common_lyapunov`,
  `OptimalControl.exists_smooth_pointwise_hurwitz_nonvanishing_fin_two`,
  `OptimalControl.finTwo_lqr_witness`, `OptimalControl.finTwo_sdre_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.21885`, dated 2026-05-21),
Section 2:
- Eq. (1), Eq. (2): `OptimalControl.controlAffineDyn`,
  `OptimalControl.lqrRunningCost`, `OptimalControl.IsControlledTrajOn`.
- Section 2.1 (Eq. (3), Eq. (4), Eq. (6), Eq. (7), Eq. (8)): `OptimalControl.hjbHamiltonian`,
  `OptimalControl.IsHJBSolution`, `OptimalControl.hjb_path_identity`,
  `OptimalControl.hjb_finite_horizon_le`, `OptimalControl.hjb_infinite_horizon_le`,
  `OptimalControl.hjb_infinite_horizon_eq`,
  `OptimalControl.isMinOn_iff_fderiv_eq_zero_of_convexOn`,
  `OptimalControl.isMinOn_hjbHamiltonian_lqr_iff`, `OptimalControl.transpose_gain_mulVec_eq_hjb2b`.
- Section 2.2 (SDRE, lines 188-200 & stabilization):
  `OptimalControl.hasGradientAt_quadForm_euclidean`,
  `OptimalControl.hasFDerivAt_stateDep_quadForm`, `OptimalControl.areResidual`,
  `OptimalControl.sdreResidual`, `OptimalControl.lqr_hamiltonian_completion_of_squares`,
  `OptimalControl.isHJBSolution_lqr_iff_areResidual_eq_zero`,
  `OptimalControl.are_lyapunov_identity`, `OptimalControl.isHurwitzStable_of_lyapunov`,
  `OptimalControl.isHurwitzStable_closedLoop_of_areResidual`,
  `OptimalControl.exists_exp_decay_of_isHurwitzStable`,
  `OptimalControl.exists_exp_decay_of_stateDep_lyapunov`,
  `OptimalControl.finTwo_lqr_witness`, `OptimalControl.finTwo_sdre_witness`.

See `README.md` for formalization notes.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_21885.OptimalControl

section PrivateHelpers
private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma inner_toEuclideanLin_eq_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (M : Matrix n m ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma eq_zero_of_isSymm_of_forall_quad_eq_zero {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ⬝ᵥ (S *ᵥ x) = 0) : S = 0 := by
  open scoped MatrixOrder in
  have hneg : (-S).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS.neg) fun x ↦ by
      simp [Matrix.neg_mulVec, dotProduct_neg, h x]
  have hpos : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by simp [h x]
  exact open scoped MatrixOrder in le_antisymm
    (by change (0 - S).PosSemidef; simpa using hneg)
    (by change (S - 0).PosSemidef; simpa using hpos)

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma real_imag_eigen_split {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {z : ℂ}
    {w : ι → ℂ} (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using congrArg Complex.re (congrFun hw i)
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

private lemma pi_norm_le_euclidean_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 v) i

private lemma euclidean_norm_le_sqrt_card_mul_pi_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ (Real.sqrt (Fintype.card ι : ℝ) + 1) * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖(WithLp.toLp 2 v) i‖ ^ 2
        ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma hasDerivAt_quadForm_const_vec {n : Type*} [Fintype n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) {x : ℝ → n → ℝ} {dx : n → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ)) (2 * (dx ⬝ᵥ (P *ᵥ x t))) t := by
  have hx_i : ∀ i, HasDerivAt (fun τ ↦ x τ i) (dx i) t := hasDerivAt_pi.1 hx
  have hPx_i : ∀ i, HasDerivAt (fun τ ↦ (P *ᵥ x τ) i) ((P *ᵥ dx) i) t := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hx_i j).const_mul (P i j)
  refine (HasDerivAt.fun_sum fun i _ ↦ (hx_i i).mul (hPx_i i)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  change dx ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ dx) = 2 * (dx ⬝ᵥ (P *ᵥ x t))
  rw [dotProduct_mulVec_symm hP (x t) dx]; ring

private lemma tendsto_exp_decay_mul_zero {C α M : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t) * M) atTop (𝓝 0) :=
  let harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
  by simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp harg).const_mul C).mul_const M

private lemma norm_le_of_euclidean_decay {n : Type*} [Fintype n]
    {C₀ α t : ℝ} {x : ℝ → n → ℝ} (hC₀ : 0 < C₀)
    (hbd : ‖WithLp.toLp 2 (x t)‖ ≤ C₀ * Real.exp (-α * t) * ‖WithLp.toLp 2 (x 0)‖) :
    ‖x t‖ ≤ C₀ * (Real.sqrt (Fintype.card n : ℝ) + 1) * Real.exp (-α * t) * ‖x 0‖ :=
  calc ‖x t‖ ≤ ‖WithLp.toLp 2 (x t)‖ := pi_norm_le_euclidean_norm (x t)
    _ ≤ C₀ * Real.exp (-α * t) * ‖WithLp.toLp 2 (x 0)‖ := hbd
    _ ≤ C₀ * Real.exp (-α * t) * ((Real.sqrt (Fintype.card n : ℝ) + 1) * ‖x 0‖) :=
        mul_le_mul_of_nonneg_left (euclidean_norm_le_sqrt_card_mul_pi_norm (x 0)) (by positivity)
    _ = C₀ * (Real.sqrt (Fintype.card n : ℝ) + 1) * Real.exp (-α * t) * ‖x 0‖ := by ring

private lemma isHurwitzStable_of_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace < 0) (hdet : 0 < M.det) : M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hMw
  let N : Matrix (Fin 2) (Fin 2) ℂ := z • 1 - M.map (algebraMap ℝ ℂ)
  have hNw : N *ᵥ w = 0 := by
    dsimp only [N]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw, sub_self]
  have hNdet : N.det = 0 := by
    by_contra hne
    have hmul : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hne)
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (N⁻¹ * N) *ᵥ w := by rw [hmul]
        _ = N⁻¹ *ᵥ (N *ᵥ w) := (Matrix.mulVec_mulVec w N⁻¹ N).symm
        _ = 0 := by rw [hNw, Matrix.mulVec_zero]
    exact hw hw0
  have hchar : z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
    rw [Matrix.det_fin_two] at hNdet
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.map_apply, Complex.coe_algebraMap, smul_eq_mul, mul_one, mul_zero, zero_sub]
        at hNdet
    push_cast
    linear_combination hNdet
  by_cases him : z.im = 0
  · have hre := congrArg Complex.re hchar
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, him, mul_zero, Complex.zero_re] at hre
    by_contra hge
    push Not at hge
    nlinarith
  · have him_eq := congrArg Complex.im hchar
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him_eq
    have hlin : (2 * z.re - M.trace) * z.im = 0 := by linarith
    have hre_eq : 2 * z.re - M.trace = 0 := (mul_eq_zero.mp hlin).resolve_right him
    linarith
end PrivateHelpers

/-! ### 1. General Infinite-Horizon Optimal Control and HJB Verification -/

section GeneralHJB
variable {E U : Type*}

/-- A state-control pair `(x, u)` satisfies `x'(t) = f (x t) (u t)` on `s`. -/
def IsControlledTrajOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (x : ℝ → E) (u : ℝ → U) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt x (f (x t) (u t)) t

theorem isControlledTrajOn_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → U → E) (x : ℝ → E) (u : ℝ → U) (s : Set ℝ) :
    IsControlledTrajOn f x u s = (∀ t ∈ s, HasDerivAt x (f (x t) (u t)) t) := (rfl)

@[simp, grind =] theorem isControlledTrajOn_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U → E} {x : ℝ → E} {u : ℝ → U} {s : Set ℝ} :
    IsControlledTrajOn f x u s ↔ ∀ t ∈ s, HasDerivAt x (f (x t) (u t)) t := (Iff.rfl)

/-- The Hamilton-Jacobi-Bellman Hamiltonian `⟪p, f x u⟫_ℝ + ℓ x u`. -/
def hjbHamiltonian [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (ℓ : E → U → ℝ) (p x : E) (u : U) : ℝ := ⟪p, f x u⟫_ℝ + ℓ x u

theorem hjbHamiltonian_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (ℓ : E → U → ℝ) (p x : E) (u : U) :
    hjbHamiltonian f ℓ p x u = ⟪p, f x u⟫_ℝ + ℓ x u := (rfl)

@[simp, grind =] theorem hjbHamiltonian_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → U → E) (ℓ : E → U → ℝ) (p x : E) (u : U) :
    hjbHamiltonian f ℓ p x u = ⟪p, f x u⟫_ℝ + ℓ x u := (rfl)

section HilbertHJB
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → U → E} {ℓ : E → U → ℝ} {V : E → ℝ} {gradV : E → E} {uStar : E → U}

/-- Classical `C^1` solution of the stationary HJB equation: `V` has gradient `gradV x`,
`0 ≤ hjbHamiltonian f ℓ (gradV x) x u` for all `x, u`, and `uStar x` makes it vanish. -/
def IsHJBSolution (f : E → U → E) (ℓ : E → U → ℝ) (V : E → ℝ) (gradV : E → E)
    (uStar : E → U) : Prop :=
  (∀ x, HasGradientAt V (gradV x) x) ∧ (∀ x u, 0 ≤ hjbHamiltonian f ℓ (gradV x) x u) ∧
    (∀ x, hjbHamiltonian f ℓ (gradV x) x (uStar x) = 0)

theorem isHJBSolution_def (f : E → U → E) (ℓ : E → U → ℝ) (V : E → ℝ) (gradV : E → E)
    (uStar : E → U) : IsHJBSolution f ℓ V gradV uStar =
      ((∀ x, HasGradientAt V (gradV x) x) ∧ (∀ x u, 0 ≤ hjbHamiltonian f ℓ (gradV x) x u) ∧
        (∀ x, hjbHamiltonian f ℓ (gradV x) x (uStar x) = 0)) := (rfl)

@[grind =] theorem isHJBSolution_iff : IsHJBSolution f ℓ V gradV uStar ↔
    (∀ x, HasGradientAt V (gradV x) x) ∧ (∀ x u, 0 ≤ hjbHamiltonian f ℓ (gradV x) x u) ∧
      (∀ x, hjbHamiltonian f ℓ (gradV x) x (uStar x) = 0) := (Iff.rfl)

/-- An HJB feedback policy `uStar x` globally minimizes `u ↦ hjbHamiltonian f ℓ (gradV x) x u`. -/
theorem IsHJBSolution.isMinOn_hamiltonian (hsol : IsHJBSolution f ℓ V gradV uStar) (x : E) :
    IsMinOn (fun u ↦ hjbHamiltonian f ℓ (gradV x) x u) Set.univ (uStar x) := fun u _ ↦ by
  dsimp only; rw [hsol.2.2 x]; exact hsol.2.1 x u

/-- **Finite-horizon exact HJB path identity** on `[0, T]` (`0 ≤ T`). -/
theorem hjb_path_identity {x : ℝ → E} {u : ℝ → U} {T : ℝ} (hT : 0 ≤ T)
    (hV : ∀ y, HasGradientAt V (gradV y) y) (hx : IsControlledTrajOn f x u (Set.Icc 0 T))
    (hint_dV : IntervalIntegrable (fun t ↦ ⟪gradV (x t), f (x t) (u t)⟫_ℝ) volume 0 T)
    (hint_ℓ : IntervalIntegrable (fun t ↦ ℓ (x t) (u t)) volume 0 T) :
    V (x 0) - V (x T) + ∫ t in (0 : ℝ)..T, hjbHamiltonian f ℓ (gradV (x t)) (x t) (u t) =
      ∫ t in (0 : ℝ)..T, ℓ (x t) (u t) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ V (x s)) ⟪gradV (x t), f (x t) (u t)⟫_ℝ t := fun t ht ↦ by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hV (x t)).hasFDerivAt.comp_hasDerivAt t (hx t (Set.uIcc_of_le hT ▸ ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_dV
  have hadd : (∫ t in (0 : ℝ)..T, hjbHamiltonian f ℓ (gradV (x t)) (x t) (u t)) =
      (∫ t in (0 : ℝ)..T, ⟪gradV (x t), f (x t) (u t)⟫_ℝ) +
        ∫ t in (0 : ℝ)..T, ℓ (x t) (u t) := by
    simp_rw [hjbHamiltonian_apply]; exact intervalIntegral.integral_add hint_dV hint_ℓ
  linarith

/-- **Finite-horizon HJB lower bound** on `[0, T]` (`0 ≤ T`). -/
theorem hjb_finite_horizon_le (hsol : IsHJBSolution f ℓ V gradV uStar) {x : ℝ → E} {u : ℝ → U}
    {T : ℝ} (hT : 0 ≤ T) (hx : IsControlledTrajOn f x u (Set.Icc 0 T))
    (hint_dV : IntervalIntegrable (fun t ↦ ⟪gradV (x t), f (x t) (u t)⟫_ℝ) volume 0 T)
    (hint_ℓ : IntervalIntegrable (fun t ↦ ℓ (x t) (u t)) volume 0 T) :
    V (x 0) - V (x T) ≤ ∫ t in (0 : ℝ)..T, ℓ (x t) (u t) := by
  have hid := hjb_path_identity hT hsol.1 hx hint_dV hint_ℓ
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, hjbHamiltonian f ℓ (gradV (x t)) (x t) (u t) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ hsol.2.1 (x t) (u t)
  linarith

/-- **Finite-horizon HJB exact cost attainment** along `uStar ∘ x`. -/
theorem hjb_finite_horizon_eq (hsol : IsHJBSolution f ℓ V gradV uStar) {x : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hx : IsControlledTrajOn f x (fun t ↦ uStar (x t)) (Set.Icc 0 T))
    (hint_ℓ : IntervalIntegrable (fun t ↦ ℓ (x t) (uStar (x t))) volume 0 T) :
    V (x 0) - V (x T) = ∫ t in (0 : ℝ)..T, ℓ (x t) (uStar (x t)) := by
  have hdV_eq : (fun t ↦ ⟪gradV (x t), f (x t) (uStar (x t))⟫_ℝ) =
      fun t ↦ -ℓ (x t) (uStar (x t)) := funext fun t ↦ by
    have hz := hsol.2.2 (x t); rw [hjbHamiltonian_apply] at hz; linarith
  have hid := hjb_path_identity hT hsol.1 hx (hdV_eq ▸ hint_ℓ.neg) hint_ℓ
  have hzero : ∫ t in (0 : ℝ)..T, hjbHamiltonian f ℓ (gradV (x t)) (x t) (uStar (x t)) = 0 := by
    simp only [hsol.2.2, intervalIntegral.integral_zero]
  linarith

/-- **Infinite-horizon HJB verification theorem (inequality)**: `V (x 0) ≤ J`. -/
theorem hjb_infinite_horizon_le (hsol : IsHJBSolution f ℓ V gradV uStar) {x : ℝ → E} {u : ℝ → U}
    {J : ℝ} (hx : IsControlledTrajOn f x u (Set.Ici 0))
    (hV_lim : Tendsto (fun T : ℝ ↦ V (x T)) atTop (𝓝 0))
    (hint_dV : ∀ T ≥ (0 : ℝ),
      IntervalIntegrable (fun t ↦ ⟪gradV (x t), f (x t) (u t)⟫_ℝ) volume 0 T)
    (hint_ℓ : ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun t ↦ ℓ (x t) (u t)) volume 0 T)
    (hJ : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ℓ (x t) (u t)) atTop (𝓝 J)) :
    V (x 0) ≤ J := by
  have hleft : Tendsto (fun T : ℝ ↦ V (x 0) - V (x T)) atTop (𝓝 (V (x 0))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hV_lim
  refine le_of_tendsto_of_tendsto hleft hJ ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact hjb_finite_horizon_le hsol hT (fun t ht ↦ hx t ht.1) (hint_dV T hT) (hint_ℓ T hT)

/-- **Infinite-horizon HJB verification theorem (equality)** along `uStar ∘ x`: `V (x 0) = J`. -/
theorem hjb_infinite_horizon_eq (hsol : IsHJBSolution f ℓ V gradV uStar) {x : ℝ → E} {J : ℝ}
    (hx : IsControlledTrajOn f x (fun t ↦ uStar (x t)) (Set.Ici 0))
    (hV_lim : Tendsto (fun T : ℝ ↦ V (x T)) atTop (𝓝 0))
    (hint_ℓ : ∀ T ≥ (0 : ℝ), IntervalIntegrable (fun t ↦ ℓ (x t) (uStar (x t))) volume 0 T)
    (hJ : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ℓ (x t) (uStar (x t))) atTop (𝓝 J)) :
    V (x 0) = J := by
  have hleft : Tendsto (fun T : ℝ ↦ V (x 0) - V (x T)) atTop (𝓝 (V (x 0))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hV_lim
  have hev : (fun T : ℝ ↦ V (x 0) - V (x T)) =ᶠ[atTop]
      fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, ℓ (x t) (uStar (x t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hjb_finite_horizon_eq hsol hT (fun t ht ↦ hx t ht.1) (hint_ℓ T hT)
  exact tendsto_nhds_unique hleft (hJ.congr' hev.symm)

/-- Infinite-horizon HJB lower bound formulated with `IntegrableOn` on `Set.Ioi 0`. -/
theorem hjb_infinite_horizon_le_of_integrableOn (hsol : IsHJBSolution f ℓ V gradV uStar)
    {x : ℝ → E} {u : ℝ → U} (hx : IsControlledTrajOn f x u (Set.Ici 0))
    (hV_lim : Tendsto (fun T : ℝ ↦ V (x T)) atTop (𝓝 0))
    (hint_dV : ∀ T ≥ (0 : ℝ),
      IntervalIntegrable (fun t ↦ ⟪gradV (x t), f (x t) (u t)⟫_ℝ) volume 0 T)
    (hint_ioi : IntegrableOn (fun t ↦ ℓ (x t) (u t)) (Set.Ioi 0)) :
    V (x 0) ≤ ∫ t in Set.Ioi (0 : ℝ), ℓ (x t) (u t) :=
  hjb_infinite_horizon_le hsol hx hV_lim hint_dV
    (fun _ hT ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hint_ioi.mono_set Set.Ioc_subset_Ioi_self))
    (intervalIntegral_tendsto_integral_Ioi 0 hint_ioi tendsto_id)

/-- Infinite-horizon HJB equality for `uStar ∘ x` with `IntegrableOn` on `Set.Ioi 0`. -/
theorem hjb_infinite_horizon_eq_of_integrableOn (hsol : IsHJBSolution f ℓ V gradV uStar)
    {x : ℝ → E} (hx : IsControlledTrajOn f x (fun t ↦ uStar (x t)) (Set.Ici 0))
    (hV_lim : Tendsto (fun T : ℝ ↦ V (x T)) atTop (𝓝 0))
    (hint_ioi : IntegrableOn (fun t ↦ ℓ (x t) (uStar (x t))) (Set.Ioi 0)) :
    V (x 0) = ∫ t in Set.Ioi (0 : ℝ), ℓ (x t) (uStar (x t)) :=
  hjb_infinite_horizon_eq hsol hx hV_lim
    (fun _ hT ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hint_ioi.mono_set Set.Ioc_subset_Ioi_self))
    (intervalIntegral_tendsto_integral_Ioi 0 hint_ioi tendsto_id)
end HilbertHJB

section FirstOrderOptimality
/-- Fermat's necessary condition for an unconstrained global minimum. -/
theorem fderiv_eq_zero_of_isMinOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {uStar : F} (hmin : IsMinOn g Set.univ uStar)
    (hg : DifferentiableAt ℝ g uStar) : fderiv ℝ g uStar = 0 :=
  (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hg.hasFDerivAt

/-- **First-order optimality equivalence for convex functions**: for convex `g : F → ℝ`
differentiable at `uStar`, `IsMinOn g Set.univ uStar ↔ fderiv ℝ g uStar = 0`. -/
theorem isMinOn_iff_fderiv_eq_zero_of_convexOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : F → ℝ} {uStar : F} (hconv : ConvexOn ℝ Set.univ g)
    (hg : DifferentiableAt ℝ g uStar) : IsMinOn g Set.univ uStar ↔ fderiv ℝ g uStar = 0 := by
  refine ⟨fun hmin ↦ fderiv_eq_zero_of_isMinOn hmin hg, fun hf0 u _ ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ g (uStar + t • (u - uStar))
  have hline : HasDerivAt (fun t : ℝ ↦ uStar + t • (u - uStar)) (u - uStar) 0 :=
    ((hasDerivAt_const (0 : ℝ) uStar).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (u - uStar))).congr_deriv (by simp)
  have hg' : HasFDerivAt g (fderiv ℝ g uStar) (uStar + (0 : ℝ) • (u - uStar)) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  have hφ : HasDerivAt φ (fderiv ℝ g uStar (u - uStar)) 0 := hg'.comp_hasDerivAt 0 hline
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Set.Ioi 0) ↦ ne_of_gt ht)
    simpa only [hf0, zero_apply] using h0
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope φ 0 t ≤ g u - g uStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : uStar + t • (u - uStar) = (1 - t) • uStar + t • u := by module
    have hc := hconv.2 (Set.mem_univ uStar) (Set.mem_univ u) (sub_nonneg.mpr ht.2.le)
      ht.1.le (sub_add_cancel 1 t)
    rw [← hpt] at hc; rw [slope_def_field, sub_zero]; dsimp only [φ]
    simp only [zero_smul, add_zero, smul_eq_mul] at hc ⊢
    rw [div_le_iff₀ ht.1]; nlinarith
  exact sub_nonneg.mp (le_of_tendsto hslope hle_ev)

/-- Gradient formulation of `OptimalControl.isMinOn_iff_fderiv_eq_zero_of_convexOn`. -/
theorem isMinOn_iff_gradient_eq_zero_of_convexOn {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {g : F → ℝ} {uStar : F}
    (hconv : ConvexOn ℝ Set.univ g) (hg : DifferentiableAt ℝ g uStar) :
    IsMinOn g Set.univ uStar ↔ gradient g uStar = 0 := by
  rw [isMinOn_iff_fderiv_eq_zero_of_convexOn hconv hg, TauCeti.gradient_eq_zero_iff]
end FirstOrderOptimality
end GeneralHJB

/-! ### 2. Control-Affine Quadratic Cost, Gradient Calculus, and SDRE -/

section LQRDefs
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Quadratic LQR/SDRE running cost `x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)`. -/
def lqrRunningCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

theorem lqrRunningCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (x : n → ℝ) (u : m → ℝ) :
    lqrRunningCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := (rfl)

@[simp, grind =] theorem lqrRunningCost_apply (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : lqrRunningCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := (rfl)

/-- State-dependent control-affine dynamics `x, u ↦ A x *ᵥ x + B x *ᵥ u` on `EuclideanSpace`. -/
def controlAffineDyn (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (A x.ofLp *ᵥ x.ofLp + B x.ofLp *ᵥ u.ofLp)

theorem controlAffineDyn_def (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    controlAffineDyn A B x u = WithLp.toLp 2 (A x.ofLp *ᵥ x.ofLp + B x.ofLp *ᵥ u.ofLp) := (rfl)

@[simp, grind =] theorem controlAffineDyn_apply (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    (controlAffineDyn A B x u).ofLp = A x.ofLp *ᵥ x.ofLp + B x.ofLp *ᵥ u.ofLp := (rfl)
end LQRDefs

section QuadraticGradientCalculus
variable {n : Type*} [Fintype n]

/-- Gradient of the quadratic form `x ↦ ⟪x, P.toEuclideanLin x⟫_ℝ` for symmetric `P`. -/
theorem hasGradientAt_quadForm_euclidean [DecidableEq n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y : EuclideanSpace ℝ n ↦ ⟪y, P.toEuclideanLin y⟫_ℝ)
      ((2 : ℝ) • P.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let Pclm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := P.toEuclideanLin.toContinuousLinearMap
  refine ((hasFDerivAt_id x).inner ℝ Pclm.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    Pclm, LinearMap.coe_toContinuousLinearMap', id_eq]
  have hsym : ⟪x, P.toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin x, v⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, dotProduct_mulVec_symm hP,
      real_inner_comm, inner_toEuclideanLin_eq_dotProduct]
  rw [hsym, real_inner_smul_left, real_inner_comm v (P.toEuclideanLin x)]; ring

/-- Gradient of `x ↦ x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)` for symmetric `P`. -/
theorem hasGradientAt_dotProduct_quadForm [DecidableEq n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y : EuclideanSpace ℝ n ↦ y.ofLp ⬝ᵥ (P *ᵥ y.ofLp))
      ((2 : ℝ) • P.toEuclideanLin x) x := by
  have heq : (fun y : EuclideanSpace ℝ n ↦ y.ofLp ⬝ᵥ (P *ᵥ y.ofLp)) =
      fun y : EuclideanSpace ℝ n ↦ ⟪y, P.toEuclideanLin y⟫_ℝ :=
    funext fun y ↦ (inner_toEuclideanLin_eq_dotProduct P y y).symm
  rw [heq]; exact hasGradientAt_quadForm_euclidean hP x

open scoped Matrix.Norms.Elementwise in
/-- **Exact Fréchet derivative of a state-dependent quadratic form**: when `P` has Fréchet
derivative `dP` at `x` and `(P x).IsSymm`, the derivative of `y ↦ ⟪y, (P y).toEuclideanLin y⟫_ℝ`
at `x` in direction `v` equals `2 * ⟪(P x).toEuclideanLin x, v⟫_ℝ + ⟪x, (dP v).toEuclideanLin x⟫_ℝ`,
exhibiting the extra `DP` term alongside `2 * P(x) * x`. -/
theorem hasFDerivAt_stateDep_quadForm [DecidableEq n] {P : EuclideanSpace ℝ n → Matrix n n ℝ}
    {dP : EuclideanSpace ℝ n →L[ℝ] Matrix n n ℝ} {x : EuclideanSpace ℝ n}
    (hP_symm : (P x).IsSymm) (hP : HasFDerivAt P dP x) :
    let L : EuclideanSpace ℝ n →L[ℝ] ℝ :=
      (2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) ((P x).toEuclideanLin x)) +
        ({ toFun := fun v ↦ ⟪x, (dP v).toEuclideanLin x⟫_ℝ
           map_add' := fun u v ↦ by simp [map_add, inner_add_right]
           map_smul' := fun c v ↦ by simp [map_smul, inner_smul_right] } :
          EuclideanSpace ℝ n →ₗ[ℝ] ℝ).toContinuousLinearMap
    HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ ⟪y, (P y).toEuclideanLin y⟫_ℝ) L x := by
  intro L
  let toEucl : Matrix n n ℝ →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap
  have hPy : HasFDerivAt (fun y ↦ (P y).toEuclideanLin y)
      ((toEucl (P x)).comp (ContinuousLinearMap.id ℝ _) + (toEucl.comp dP).flip x) x :=
    (toEucl.hasFDerivAt.comp x hP).clm_apply (hasFDerivAt_id x)
  refine ((hasFDerivAt_id x).inner ℝ hPy).congr_fderiv ?_
  ext v
  simp only [L, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
    fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, id_eq]
  have hsym : ⟪x, (P x).toEuclideanLin v⟫_ℝ = ⟪(P x).toEuclideanLin x, v⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct, dotProduct_mulVec_symm hP_symm,
      real_inner_comm, inner_toEuclideanLin_eq_dotProduct]
  change ⟪x, (P x).toEuclideanLin v + (dP v).toEuclideanLin x⟫_ℝ + ⟪v, (P x).toEuclideanLin x⟫_ℝ =
    2 * ⟪(P x).toEuclideanLin x, v⟫_ℝ + ⟪x, (dP v).toEuclideanLin x⟫_ℝ
  rw [inner_add_right, hsym, real_inner_comm v ((P x).toEuclideanLin x)]; ring

/-- Along a differentiable trajectory `x` and matrix curve `t ↦ P (x t)`, the quadratic energy
derivative equals `2 * (x'(t) ⬝ᵥ (P (x t) *ᵥ x t)) + x t ⬝ᵥ (dP *ᵥ x t)`. -/
theorem hasDerivAt_stateDep_quadForm_curve {P : (n → ℝ) → Matrix n n ℝ}
    {dP : Matrix n n ℝ} {x : ℝ → n → ℝ} {dx : n → ℝ} {t : ℝ}
    (hP_symm : (P (x t)).IsSymm) (hx : HasDerivAt x dx t)
    (hP : HasDerivAt (fun τ ↦ P (x τ)) dP t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P (x τ) *ᵥ x τ))
      (2 * (dx ⬝ᵥ (P (x t) *ᵥ x t)) + x t ⬝ᵥ (dP *ᵥ x t)) t := by
  have hx_i : ∀ i, HasDerivAt (fun τ ↦ x τ i) (dx i) t := hasDerivAt_pi.1 hx
  have hPx : HasDerivAt (fun τ ↦ P (x τ) *ᵥ x τ) (dP *ᵥ x t + P (x t) *ᵥ dx) t :=
    hasDerivAt_pi.2 fun i ↦ by
      have hterm : ∀ j ∈ (Finset.univ : Finset n), HasDerivAt (fun τ ↦ P (x τ) i j * x τ j)
          (dP i j * x t j + P (x t) i j * dx j) t := fun j _ ↦
        (hasDerivAt_pi.1 (hasDerivAt_pi.1 hP i) j).mul (hx_i j)
      simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum hterm
  have hterm2 : ∀ i ∈ (Finset.univ : Finset n), HasDerivAt (fun τ ↦ x τ i * (P (x τ) *ᵥ x τ) i)
      (dx i * (P (x t) *ᵥ x t) i + x t i * (dP *ᵥ x t + P (x t) *ᵥ dx) i) t := fun i _ ↦
    (hx_i i).mul (hasDerivAt_pi.1 hPx i)
  refine (HasDerivAt.fun_sum hterm2).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  change dx ⬝ᵥ (P (x t) *ᵥ x t) + x t ⬝ᵥ (dP *ᵥ x t + P (x t) *ᵥ dx) =
    2 * (dx ⬝ᵥ (P (x t) *ᵥ x t)) + x t ⬝ᵥ (dP *ᵥ x t)
  rw [dotProduct_add, dotProduct_mulVec_symm hP_symm (x t) dx]; ring
end QuadraticGradientCalculus

section HamiltonianFirstOrder
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Convexity in `u` of the control-affine quadratic HJB Hamiltonian when `R.PosSemidef`. -/
theorem convexOn_hjbHamiltonian_lqr (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ} (hR : R.PosSemidef)
    (p x : EuclideanSpace ℝ n) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ m ↦
      hjbHamiltonian (controlAffineDyn A B)
        (fun y v ↦ lqrRunningCost Q R y.ofLp v.ofLp) p x u) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [hjbHamiltonian_apply, lqrRunningCost_apply, smul_eq_mul]
  have hof : (a • u₁ + b • u₂).ofLp = a • u₁.ofLp + b • u₂.ofLp := rfl
  have hsplit : controlAffineDyn A B x (a • u₁ + b • u₂) =
      a • controlAffineDyn A B x u₁ + b • controlAffineDyn A B x u₂ := by
    ext i
    simp only [controlAffineDyn_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (A x.ofLp *ᵥ x.ofLp) i * hab.symm
  have hinner : ⟪p, controlAffineDyn A B x (a • u₁ + b • u₂)⟫_ℝ =
      a * ⟪p, controlAffineDyn A B x u₁⟫_ℝ + b * ⟪p, controlAffineDyn A B x u₂⟫_ℝ := by
    rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
  have hRsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hquad : (a • u₁ + b • u₂).ofLp ⬝ᵥ (R *ᵥ (a • u₁ + b • u₂).ofLp) =
      a * (u₁.ofLp ⬝ᵥ (R *ᵥ u₁.ofLp)) + b * (u₂.ofLp ⬝ᵥ (R *ᵥ u₂.ofLp)) -
        a * b * ((u₁.ofLp - u₂.ofLp) ⬝ᵥ (R *ᵥ (u₁.ofLp - u₂.ofLp))) := by
    rw [hof]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [dotProduct_mulVec_symm hRsymm u₂.ofLp u₁.ofLp]
    have ha2 : a ^ 2 = a - a * b := by linear_combination a * hab
    have hb2 : b ^ 2 = b - a * b := by linear_combination b * hab
    linear_combination (u₁.ofLp ⬝ᵥ (R *ᵥ u₁.ofLp)) * ha2 + (u₂.ofLp ⬝ᵥ (R *ᵥ u₂.ofLp)) * hb2
  have hnn : 0 ≤ a * b * ((u₁.ofLp - u₂.ofLp) ⬝ᵥ (R *ᵥ (u₁.ofLp - u₂.ofLp))) :=
    mul_nonneg (mul_nonneg ha hb) (posSemidef_quad_nonneg hR _)
  have hq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) =
      a * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + b * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
    linear_combination (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) * hab.symm
  linarith

/-- Fréchet derivative of `u ↦ hjbHamiltonian ... p x u` for the control-affine quadratic
problem when `R.IsSymm`. -/
theorem hasFDerivAt_hjbHamiltonian_lqr (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ} (hR : R.IsSymm)
    (p x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    HasFDerivAt (fun v : EuclideanSpace ℝ m ↦
        hjbHamiltonian (controlAffineDyn A B)
          (fun y w ↦ lqrRunningCost Q R y.ofLp w.ofLp) p x v)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)
        (WithLp.toLp 2 ((B x.ofLp)ᵀ *ᵥ p.ofLp + (2 : ℝ) • (R *ᵥ u.ofLp)))) u := by
  classical
  have heq : (fun v : EuclideanSpace ℝ m ↦
      hjbHamiltonian (controlAffineDyn A B)
        (fun y w ↦ lqrRunningCost Q R y.ofLp w.ofLp) p x v) =
      fun v : EuclideanSpace ℝ m ↦
        (p.ofLp ⬝ᵥ (A x.ofLp *ᵥ x.ofLp) + x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) +
          ⟪WithLp.toLp 2 ((B x.ofLp)ᵀ *ᵥ p.ofLp), v⟫_ℝ + ⟪v, R.toEuclideanLin v⟫_ℝ := by
    funext v; simp only [hjbHamiltonian_apply, lqrRunningCost_apply]
    have h1 : ⟪p, controlAffineDyn A B x v⟫_ℝ =
        p.ofLp ⬝ᵥ (A x.ofLp *ᵥ x.ofLp) + p.ofLp ⬝ᵥ (B x.ofLp *ᵥ v.ofLp) := by
      simp only [PiLp.inner_apply, controlAffineDyn_apply, RCLike.inner_apply, conj_trivial,
        dotProduct, Pi.add_apply]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ⟪WithLp.toLp 2 ((B x.ofLp)ᵀ *ᵥ p.ofLp), v⟫_ℝ = p.ofLp ⬝ᵥ (B x.ofLp *ᵥ v.ofLp) := by
      rw [← transpose_mulVec_dotProduct]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, inner_toEuclideanLin_eq_dotProduct]; ring
  rw [heq]
  have hconst := hasFDerivAt_const (𝕜 := ℝ) (E := EuclideanSpace ℝ m)
    (p.ofLp ⬝ᵥ (A x.ofLp *ᵥ x.ofLp) + x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) u
  have hlin := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)
    (WithLp.toLp 2 ((B x.ofLp)ᵀ *ᵥ p.ofLp))).hasFDerivAt (x := u)
  refine ((hconst.add hlin).add (hasGradientAt_quadForm_euclidean hR u).hasFDerivAt).congr_fderiv ?_
  ext h; simp only [add_apply, zero_add, InnerProductSpace.toDual_apply_apply]
  have h2eq : WithLp.toLp 2 ((B x.ofLp)ᵀ *ᵥ p.ofLp + (2 : ℝ) • (R *ᵥ u.ofLp)) =
      WithLp.toLp 2 ((B x.ofLp)ᵀ *ᵥ p.ofLp) + (2 : ℝ) • R.toEuclideanLin u := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [h2eq, inner_add_left]

/-- **First-order equivalence (`hjb2a` ↔ `hjb2b`) for control-affine quadratic HJB**:
when `R.PosDef`, `u` minimizes `hjbHamiltonian` over `Set.univ` iff
`(B x.ofLp)ᵀ *ᵥ p.ofLp + (2 : ℝ) • (R *ᵥ u.ofLp) = 0`. -/
theorem isMinOn_hjbHamiltonian_lqr_iff (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (p x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    IsMinOn (fun v : EuclideanSpace ℝ m ↦
      hjbHamiltonian (controlAffineDyn A B)
        (fun y w ↦ lqrRunningCost Q R y.ofLp w.ofLp) p x v) Set.univ u ↔
      (B x.ofLp)ᵀ *ᵥ p.ofLp + (2 : ℝ) • (R *ᵥ u.ofLp) = 0 := by
  have hd := hasFDerivAt_hjbHamiltonian_lqr A B Q
    (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian) p x u
  rw [isMinOn_iff_fderiv_eq_zero_of_convexOn (convexOn_hjbHamiltonian_lqr A B Q hR.posSemidef p x)
    hd.differentiableAt, hd.fderiv, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).injective]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ m ↦ z i) h,
    fun h ↦ by ext i; exact congrFun h i⟩

/-- Specialization of `OptimalControl.isMinOn_hjbHamiltonian_lqr_iff` at
`p = 2 • P.toEuclideanLin x`, matching `(B x)ᵀ *ᵥ (P *ᵥ x) + R *ᵥ u = 0`. -/
theorem isMinOn_hjbHamiltonian_lqr_two_smul_iff [DecidableEq n]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) (P : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    IsMinOn (fun v : EuclideanSpace ℝ m ↦
      hjbHamiltonian (controlAffineDyn A B)
        (fun y w ↦ lqrRunningCost Q R y.ofLp w.ofLp) ((2 : ℝ) • P.toEuclideanLin x) x v)
      Set.univ u ↔ (B x.ofLp)ᵀ *ᵥ (P *ᵥ x.ofLp) + R *ᵥ u.ofLp = 0 := by
  classical
  rw [isMinOn_hjbHamiltonian_lqr_iff A B Q hR]
  have hp : ((2 : ℝ) • P.toEuclideanLin x).ofLp = (2 : ℝ) • (P *ᵥ x.ofLp) := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [hp, Matrix.mulVec_smul, ← smul_add, smul_eq_zero]; simp

/-- Algebraic equivalence matching `2 xᵀ (P B + Kᵀ R) = 0`:
for symmetric `P` and `R`, `B_xᵀ *ᵥ (P *ᵥ x) + R *ᵥ (K *ᵥ x) = (P * B_x + Kᵀ * R)ᵀ *ᵥ x`. -/
theorem transpose_gain_mulVec_eq_hjb2b {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (B_x : Matrix n m ℝ) (K : Matrix m n ℝ) (x : n → ℝ) :
    B_xᵀ *ᵥ (P *ᵥ x) + R *ᵥ (K *ᵥ x) = (P * B_x + Kᵀ * R)ᵀ *ᵥ x := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP.eq, hR.eq, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end HamiltonianFirstOrder

section RiccatiEquations
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The constant-matrix algebraic Riccati residual `Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P`. -/
noncomputable def areResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P

theorem areResidual_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    areResidual A B Q R P = Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P := (rfl)

@[simp, grind =] theorem areResidual_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i j : n) :
    areResidual A B Q R P i j = (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P) i j := (rfl)

/-- Symmetry preservation of `OptimalControl.areResidual` when `Q`, `R`, and `P` are symmetric. -/
theorem isSymm_areResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) : (areResidual A B Q R P).IsSymm := by
  rw [areResidual_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_add]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq, hR.inv.eq, hP.eq,
    Matrix.mul_assoc]
  rw [add_comm (P * A) (Aᵀ * P)]

/-- The state-dependent Riccati residual
`(A x)ᵀ * P + P * (A x) + Q - P * (B x) * R⁻¹ * (B x)ᵀ * P`. -/
noncomputable def sdreResidual (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x : n → ℝ) : Matrix n n ℝ :=
  (A x)ᵀ * P + P * (A x) + Q - P * (B x) * R⁻¹ * (B x)ᵀ * P

theorem sdreResidual_def (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x : n → ℝ) :
    sdreResidual A B Q R P x =
      (A x)ᵀ * P + P * (A x) + Q - P * (B x) * R⁻¹ * (B x)ᵀ * P := (rfl)

@[simp, grind =] theorem sdreResidual_apply (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ)
    (x : n → ℝ) (i j : n) :
    sdreResidual A B Q R P x i j =
      ((A x)ᵀ * P + P * (A x) + Q - P * (B x) * R⁻¹ * (B x)ᵀ * P) i j := (rfl)

theorem sdreResidual_eq_areResidual (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (x : n → ℝ) :
    sdreResidual A B Q R P x = areResidual (A x) (B x) Q R P := (rfl)

/-- Symmetry preservation of `OptimalControl.sdreResidual` when `Q`, `R`, and `P` are symmetric. -/
theorem isSymm_sdreResidual (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) (x : n → ℝ) :
    (sdreResidual A B Q R P x).IsSymm :=
  isSymm_areResidual (A x) (B x) hQ hR hP

/-- **Completion of squares for the quadratic HJB Hamiltonian**: for symmetric `P, R` with
`IsUnit R`, setting `uStar := (-R⁻¹ * Bᵀ * P) *ᵥ x`,
`2 * ((P *ᵥ x) ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) =`
`x ⬝ᵥ (areResidual A B Q R P *ᵥ x) + (u - uStar) ⬝ᵥ (R *ᵥ (u - uStar))`. -/
theorem lqr_hamiltonian_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hRunit : IsUnit R) (x : n → ℝ) (u : m → ℝ) :
    2 * ((P *ᵥ x) ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) =
      x ⬝ᵥ (areResidual A B Q R P *ᵥ x) +
        (u - (-R⁻¹ * Bᵀ * P) *ᵥ x) ⬝ᵥ (R *ᵥ (u - (-R⁻¹ * Bᵀ * P) *ᵥ x)) := by
  set uStar := (-R⁻¹ * Bᵀ * P) *ᵥ x
  have hRu : R *ᵥ uStar = -(Bᵀ *ᵥ (P *ᵥ x)) := by
    dsimp only [uStar]
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hRunit),
      Matrix.one_mul, Matrix.mulVec_mulVec]
  have hcross : u ⬝ᵥ (R *ᵥ uStar) = -((P *ᵥ x) ⬝ᵥ (B *ᵥ u)) := by
    rw [hRu, dotProduct_neg, dotProduct_comm u (Bᵀ *ᵥ (P *ᵥ x)), transpose_mulVec_dotProduct]
  have huStarQuad : uStar ⬝ᵥ (R *ᵥ uStar) = x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [hRu]; dsimp only [uStar]
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg,
      neg_neg, dotProduct_comm _ (Bᵀ *ᵥ (P *ᵥ x)), transpose_mulVec_dotProduct,
      dotProduct_comm, ← dotProduct_mulVec_symm hP x]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hA_term : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct]
  have hPA_term : x ⬝ᵥ ((P * A) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_symm hP x (A *ᵥ x), dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hR uStar u, hcross, huStarQuad, areResidual_def, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, dotProduct_add,
    dotProduct_add, hA_term, hPA_term]
  ring

/-- Pointwise state-dependent completion of squares in terms of `OptimalControl.sdreResidual`. -/
theorem sdre_hamiltonian_completion_of_squares (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hRunit : IsUnit R) (x : n → ℝ) (u : m → ℝ) :
    2 * ((P *ᵥ x) ⬝ᵥ (A x *ᵥ x + B x *ᵥ u)) + x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) =
      x ⬝ᵥ (sdreResidual A B Q R P x *ᵥ x) +
        (u - (-R⁻¹ * (B x)ᵀ * P) *ᵥ x) ⬝ᵥ (R *ᵥ (u - (-R⁻¹ * (B x)ᵀ * P) *ᵥ x)) := by
  rw [sdreResidual_eq_areResidual]
  exact lqr_hamiltonian_completion_of_squares (A x) (B x) Q hP hR hRunit x u

/-- **HJB-to-ARE characterization**: for constant `(A, B)` and symmetric `P, Q` with `R.PosDef`,
the quadratic value function `V x = ⟪x, P.toEuclideanLin x⟫_ℝ` and feedback
`uStar x = WithLp.toLp 2 ((-R⁻¹ * Bᵀ * P) *ᵥ x.ofLp)` solve HJB iff `areResidual A B Q R P = 0`. -/
theorem isHJBSolution_lqr_iff_areResidual_eq_zero [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.PosDef) (hP : P.IsSymm) :
    IsHJBSolution (controlAffineDyn (fun _ ↦ A) (fun _ ↦ B))
      (fun x u ↦ lqrRunningCost Q R x.ofLp u.ofLp)
      (fun x ↦ ⟪x, P.toEuclideanLin x⟫_ℝ) (fun x ↦ (2 : ℝ) • P.toEuclideanLin x)
      (fun x ↦ WithLp.toLp 2 ((-R⁻¹ * Bᵀ * P) *ᵥ x.ofLp)) ↔ areResidual A B Q R P = 0 := by
  have hRsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hham (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
      hjbHamiltonian (controlAffineDyn (fun _ ↦ A) (fun _ ↦ B))
        (fun y v ↦ lqrRunningCost Q R y.ofLp v.ofLp) ((2 : ℝ) • P.toEuclideanLin x) x u =
        x.ofLp ⬝ᵥ (areResidual A B Q R P *ᵥ x.ofLp) +
          (u.ofLp - (-R⁻¹ * Bᵀ * P) *ᵥ x.ofLp) ⬝ᵥ
            (R *ᵥ (u.ofLp - (-R⁻¹ * Bᵀ * P) *ᵥ x.ofLp)) := by
    have hinner : ⟪(2 : ℝ) • P.toEuclideanLin x,
        controlAffineDyn (fun _ ↦ A) (fun _ ↦ B) x u⟫_ℝ =
        2 * ((P *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp + B *ᵥ u.ofLp)) := by
      rw [inner_smul_left, conj_trivial, real_inner_comm,
        inner_toEuclideanLin_eq_dotProduct P (controlAffineDyn (fun _ ↦ A) (fun _ ↦ B) x u) x,
        controlAffineDyn_apply, dotProduct_comm]
    rw [hjbHamiltonian_apply, lqrRunningCost_apply, hinner, ← add_assoc]
    exact lqr_hamiltonian_completion_of_squares A B Q hP hRsymm hR.isUnit x.ofLp u.ofLp
  refine ⟨fun hsol ↦ eq_zero_of_isSymm_of_forall_quad_eq_zero (isSymm_areResidual A B hQ hRsymm hP)
    fun xv ↦ ?_, fun hare ↦ ⟨hasGradientAt_quadForm_euclidean hP, fun x u ↦ ?_, fun x ↦ ?_⟩⟩
  · have hz := hsol.2.2 (WithLp.toLp 2 xv); rw [hham] at hz
    simpa only [sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero] using hz
  · rw [hham, hare, Matrix.zero_mulVec, dotProduct_zero, zero_add]
    exact posSemidef_quad_nonneg hR.posSemidef _
  · rw [hham, hare, Matrix.zero_mulVec, dotProduct_zero, zero_add]; simp

/-- If `sdreResidual A B Q R P x = 0`, then at state `x` the frozen feedback
`uStar := (-R⁻¹ * (B x)ᵀ * P) *ᵥ x` minimizes the control-affine quadratic Hamiltonian and makes
it vanish. -/
theorem sdre_hjb_residual_vanish_of_eq_zero (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hR : R.PosDef) {x : n → ℝ} (hsdre : sdreResidual A B Q R P x = 0) :
    let uStar := (-R⁻¹ * (B x)ᵀ * P) *ᵥ x
    (∀ u : m → ℝ, 0 ≤ 2 * ((P *ᵥ x) ⬝ᵥ (A x *ᵥ x + B x *ᵥ u)) + lqrRunningCost Q R x u) ∧
      2 * ((P *ᵥ x) ⬝ᵥ (A x *ᵥ x + B x *ᵥ uStar)) + lqrRunningCost Q R x uStar = 0 := by
  have hRsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  intro uStar; simp only [lqrRunningCost_apply, ← add_assoc]
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [sdre_hamiltonian_completion_of_squares A B Q hP hRsymm hR.isUnit x u,
      hsdre, Matrix.zero_mulVec, dotProduct_zero, zero_add]
    exact posSemidef_quad_nonneg hR.posSemidef _
  · rw [sdre_hamiltonian_completion_of_squares A B Q hP hRsymm hR.isUnit x uStar,
      hsdre, Matrix.zero_mulVec, dotProduct_zero, zero_add]; simp [uStar]
end RiccatiEquations

/-! ### 3. Lyapunov Identities, Hurwitz Stability, and Exponential Decay -/

section LyapunovAndHurwitz
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **ARE Lyapunov identity**: if `P, R` are symmetric and `areResidual A B Q R P = 0`, then for
`K := -R⁻¹ * Bᵀ * P`, `(A + B * K)ᵀ * P + P * (A + B * K) = -(Q + P * B * R⁻¹ * Bᵀ * P)`. -/
theorem are_lyapunov_identity [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hare : areResidual A B Q R P = 0) :
    let K := -R⁻¹ * Bᵀ * P
    (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + P * B * R⁻¹ * Bᵀ * P) := by
  intro K
  have hK_tr : Kᵀ = -P * B * R⁻¹ := by
    dsimp only [K]
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, hR.inv.eq, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hres : Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P = -Q := by
    rw [areResidual_def] at hare
    calc Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P
        = (Aᵀ * P + P * A + Q - P * B * R⁻¹ * Bᵀ * P) - Q := by abel
      _ = -Q := by rw [hare, zero_sub]
  calc (A + B * K)ᵀ * P + P * (A + B * K)
      = Aᵀ * P + P * A + Kᵀ * Bᵀ * P + P * B * K := by
          rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add]
          simp only [Matrix.mul_assoc]; abel
    _ = (Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P) - P * B * R⁻¹ * Bᵀ * P := by
          rw [hK_tr]; dsimp only [K]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          abel
    _ = -(Q + P * B * R⁻¹ * Bᵀ * P) := by rw [hres]; abel

/-- When `Q.PosDef`, `R.PosDef`, and `P.IsSymm`, `Q + P * B * R⁻¹ * Bᵀ * P` is positive
definite. -/
theorem posDef_add_riccatiQuad [DecidableEq m] {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (B : Matrix n m ℝ) (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.IsSymm) :
    (Q + P * B * R⁻¹ * Bᵀ * P).PosDef := by
  have hquad : P * B * R⁻¹ * Bᵀ * P = (Bᵀ * P)ᵀ * R⁻¹ * (Bᵀ * P) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]; simp only [Matrix.mul_assoc]
  rw [hquad]; exact hQ.add_posSemidef (posSemidef_transpose_mul_mul (Bᵀ * P) hR.inv.posSemidef)

/-- **Lyapunov implies Hurwitz stability**: if `P.PosDef` and `(-(Mᵀ * P + P * M)).PosDef`,
then `M.IsHurwitzStable`. -/
theorem isHurwitzStable_of_lyapunov [DecidableEq n] {M P : Matrix n n ℝ}
    (hP : P.PosDef) (hlyap : (-(Mᵀ * P + P * M)).PosDef) : M.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hMw
  let u : n → ℝ := fun i ↦ (w i).re; let v : n → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; apply hw; ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hsplit := real_imag_eigen_split hMw
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hpos_sum (S : Matrix n n ℝ) (hS : S.PosDef) : 0 < u ⬝ᵥ (S *ᵥ u) + v ⬝ᵥ (S *ᵥ v) := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hS.dotProduct_mulVec_pos hu)
        (posSemidef_quad_nonneg hS.posSemidef v)
    · exact add_pos_of_nonneg_of_pos (posSemidef_quad_nonneg hS.posSemidef u)
        (by simpa [star_trivial] using hS.dotProduct_mulVec_pos hv)
  have hE_pos := hpos_sum P hP
  have hD_pos := hpos_sum (-(Mᵀ * P + P * M)) hlyap
  have hlyap_id (y : n → ℝ) : y ⬝ᵥ ((-(Mᵀ * P + P * M)) *ᵥ y) = -(2 * (y ⬝ᵥ (P *ᵥ (M *ᵥ y)))) := by
    rw [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add,
      ← Matrix.mulVec_mulVec, dotProduct_comm y (Mᵀ *ᵥ (P *ᵥ y)), transpose_mulVec_dotProduct,
      ← Matrix.mulVec_mulVec, dotProduct_mulVec_symm hP_symm y (M *ᵥ y), dotProduct_comm (P *ᵥ y)]
    ring
  have hrate : u ⬝ᵥ (P *ᵥ (M *ᵥ u)) + v ⬝ᵥ (P *ᵥ (M *ᵥ v)) =
      z.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v)) := by
    rw [hsplit.1, hsplit.2, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, dotProduct_mulVec_symm hP_symm u v]
    ring
  rw [hlyap_id u, hlyap_id v] at hD_pos
  have hneg : z.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v)) < 0 := by linarith
  nlinarith

/-- Euclidean-operator form of `OptimalControl.isHurwitzStable_of_lyapunov`. -/
theorem isHurwitzStable_toEuclideanCLM_of_lyapunov [DecidableEq n] {M P : Matrix n n ℝ}
    (hP : P.PosDef) (hlyap : (-(Mᵀ * P + P * M)).PosDef) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsHurwitzStable :=
  (Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr (isHurwitzStable_of_lyapunov hP hlyap)

/-- **Closed-loop Hurwitz stabilization from ARE**: when `Q.PosDef`, `R.PosDef`, `P.PosDef`, and
`areResidual A B Q R P = 0`, the closed-loop matrix `A + B * (-R⁻¹ * Bᵀ * P)` is Hurwitz
stable. -/
theorem isHurwitzStable_closedLoop_of_areResidual [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hare : areResidual A B Q R P = 0) :
    (A + B * (-R⁻¹ * Bᵀ * P)).IsHurwitzStable := by
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  refine isHurwitzStable_of_lyapunov hP ?_
  rw [are_lyapunov_identity A B Q hP_symm hR_symm hare, neg_neg]
  exact posDef_add_riccatiQuad B hQ hR hP_symm
end LyapunovAndHurwitz

section ConstantClosedLoopDecay
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Exponential decay on `EuclideanSpace` for Hurwitz-stable matrices**, using
`ContinuousLinearMap.IsHurwitzStable.exists_exp_decay` and `ODE.eq_exp_smul_of_isLinearSol_zero`. -/
theorem exists_exp_decay_euclidean_of_isHurwitzStable {M : Matrix n n ℝ}
    (hM : M.IsHurwitzStable) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → EuclideanSpace ℝ n,
      (∀ t : ℝ, HasDerivAt x (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x t)) t) →
      ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨C, α, hC, hα, hdecay⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM).exists_exp_decay
  refine ⟨C, α, hC, hα, fun x hx t ht ↦ ?_⟩
  have hsol : ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 x :=
    ODE.isLinearSol_iff.mpr fun s ↦ by simpa only [Pi.zero_apply, add_zero] using hx s
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  rw [sub_zero] at heq; rw [heq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _))

/-- **Exponential decay on `n → ℝ` for Hurwitz-stable matrices**, proved via
`ContinuousLinearMap.IsHurwitzStable.exists_exp_decay` and `ODE.eq_exp_smul_of_isLinearSol_zero`. -/
theorem exists_exp_decay_of_isHurwitzStable {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → n → ℝ,
      (∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) →
      ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨C₀, α, hC₀, hα, hdecay⟩ := exists_exp_decay_euclidean_of_isHurwitzStable hM
  refine ⟨C₀ * (Real.sqrt (Fintype.card n : ℝ) + 1), α, by positivity, hα, fun x hx t ht ↦ ?_⟩
  have hy : ∀ s : ℝ, HasDerivAt (fun r ↦ WithLp.toLp 2 (x r))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 (x s))) s := fun s ↦ by
    refine ((EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s (hx s)).congr_deriv ?_
    ext i; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, EuclideanSpace.equiv]
  exact norm_le_of_euclidean_decay hC₀ (hdecay _ hy t ht)

/-- Every global solution of `x'(t) = M *ᵥ x(t)` for Hurwitz-stable `M` converges to `0`. -/
theorem tendsto_zero_of_isHurwitzStable {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {x : ℝ → n → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨C, α, _, hα, hdecay⟩ := exists_exp_decay_of_isHurwitzStable hM
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-α * t) * ‖x 0‖) ?_
    (tendsto_exp_decay_mul_zero hα)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdecay x hx t ht

/-- **Forward-ray `[0, ∞)` exponential decay** for `x'(t) = M *ᵥ x(t)` when `M` is Hurwitz
stable, reusing `ODE.IsLinearCaratheodorySolFrom` and `exists_exp_decay`. -/
theorem exists_exp_decay_Ici_of_isHurwitzStable {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → n → ℝ,
      (∀ t ≥ (0 : ℝ), HasDerivAt x (M *ᵥ x t) t) →
      ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨C₀, α, hC₀, hα, hdecay⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM).exists_exp_decay
  refine ⟨C₀ * (Real.sqrt (Fintype.card n : ℝ) + 1), α, by positivity, hα, fun x hx t ht ↦ ?_⟩
  let y : ℝ → EuclideanSpace ℝ n := fun s ↦ WithLp.toLp 2 (x s)
  have hy_deriv : ∀ s ≥ (0 : ℝ),
      HasDerivAt y (Matrix.toEuclideanCLM (𝕜 := ℝ) M (y s) + 0) s := fun s hs ↦ by
    refine ((EuclideanSpace.equiv n ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s (hx s hs)).congr_deriv ?_
    ext i; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, EuclideanSpace.equiv, y]
  have hy_car : ODE.IsLinearCaratheodorySolFrom (Matrix.toEuclideanCLM (𝕜 := ℝ) M) 0 0 y :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hy_deriv fun _ _ ↦ intervalIntegrable_const
  have hy_eq : y t = NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M) (y 0) := by
    simpa only [sub_zero, Pi.zero_apply, map_zero, intervalIntegral.integral_zero, add_zero] using
      hy_car.eq_variationOfConstants ht
  refine norm_le_of_euclidean_decay hC₀ ?_
  change ‖y t‖ ≤ C₀ * Real.exp (-α * t) * ‖y 0‖
  rw [hy_eq]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _))

/-- Forward-ray `[0, ∞)` asymptotic convergence `x(t) → 0` for Hurwitz-stable `M`. -/
theorem tendsto_zero_of_isHurwitzStable_Ici {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {x : ℝ → n → ℝ} (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (M *ᵥ x t) t) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨C, α, _, hα, hdecay⟩ := exists_exp_decay_Ici_of_isHurwitzStable hM
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-α * t) * ‖x 0‖) ?_
    (tendsto_exp_decay_mul_zero hα)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdecay x hx t ht
end ConstantClosedLoopDecay

/-- **Closed-loop ARE asymptotic stabilization**: if `Q.PosDef`, `R.PosDef`, `P.PosDef`, and
`areResidual A B Q R P = 0`, then every trajectory of `x'(t) = (A + B * (-R⁻¹ * Bᵀ * P)) *ᵥ x(t)`
on `[0, ∞)` converges exponentially to `0`. -/
theorem tendsto_zero_closedLoop_of_areResidual {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (hare : areResidual A B Q R P = 0) {x : ℝ → n → ℝ}
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x ((A + B * (-R⁻¹ * Bᵀ * P)) *ᵥ x t) t) :
    Tendsto x atTop (𝓝 0) := by
  classical
  exact tendsto_zero_of_isHurwitzStable_Ici
    (isHurwitzStable_closedLoop_of_areResidual A B hQ hR hP hare) hx

section StateDependentLyapunov
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Repaired state-dependent SDRE exponential-decay theorem**: if `x'(t) = M (x t) *ᵥ x t` on
`[0, ∞)` admits a common constant `P.PosDef` with `(-(M v)ᵀ * P - P * M v - c • 1).PosSemidef`
for some `c > 0`, then `‖x t‖ ≤ C * Real.exp (-α * t) * ‖x 0‖` for all `t ≥ 0`. -/
theorem exists_exp_decay_of_stateDep_lyapunov {M : (n → ℝ) → Matrix n n ℝ}
    {P : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (hP : P.PosDef)
    (hlyap : ∀ v : n → ℝ, (-(M v)ᵀ * P - P * M v - c • (1 : Matrix n n ℝ)).PosSemidef) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : ℝ → n → ℝ,
      (∀ t ≥ (0 : ℝ), HasDerivAt x (M (x t) *ᵥ x t) t) →
      ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ C * Real.exp (-α * t) * ‖x 0‖ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  refine ⟨Real.sqrt (c₂ / c₁) * (Real.sqrt (Fintype.card n : ℝ) + 1), c / (2 * c₂),
    by positivity, by positivity, fun x hx t ht ↦ ?_⟩
  let p : ℝ → EuclideanSpace ℝ n := fun s ↦ WithLp.toLp 2 (x s)
  let V : ℝ → ℝ := fun s ↦ x s ⬝ᵥ (P *ᵥ x s)
  let V' : ℝ → ℝ := fun s ↦ 2 * ((M (x s) *ᵥ x s) ⬝ᵥ (P *ᵥ x s))
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    (hasDerivAt_quadForm_const_vec hP_symm (hx s hs)).hasDerivWithinAt
  have hVcont : ContinuousOn V (Set.Ici (0 : ℝ)) := fun s hs ↦
    (hasDerivAt_quadForm_const_vec hP_symm (hx s hs)).continuousAt.continuousWithinAt
  have hlow : ∀ s ∈ Set.Ici (0 : ℝ), c₁ * ‖p s‖ ^ 2 ≤ V s := fun s _ ↦ by
    simpa only [V, Matrix.toQuadraticForm'_apply] using (hbds () (p s)).1
  have hup : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ c₂ * ‖p s‖ ^ 2 := fun s _ ↦ by
    simpa only [V, Matrix.toQuadraticForm'_apply] using (hbds () (p s)).2
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -c * ‖p s‖ ^ 2 := fun s _ ↦ by
    have hpsd := posSemidef_quad_nonneg (hlyap (x s)) (x s)
    have hnorm_sq : x s ⬝ᵥ x s = ‖p s‖ ^ 2 := by
      simpa [p, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq (p s)).symm
    have htr1 : x s ⬝ᵥ ((M (x s))ᵀ *ᵥ (P *ᵥ x s)) = (M (x s) *ᵥ x s) ⬝ᵥ (P *ᵥ x s) := by
      rw [dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
    have htr2 := dotProduct_mulVec_symm hP_symm (x s) (M (x s) *ᵥ x s)
    have heq : x s ⬝ᵥ ((-(M (x s))ᵀ * P - P * M (x s) - c • (1 : Matrix n n ℝ)) *ᵥ x s) =
        -V' s - c * ‖p s‖ ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.neg_mul, Matrix.neg_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_neg,
        dotProduct_smul, smul_eq_mul, hnorm_sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        htr1, htr2]
      dsimp only [V']; ring
    rw [heq] at hpsd; linarith
  have hdecay := (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ hc.le hVcont hVd hlow hup hdec ht).2
  rw [sub_zero, mul_right_comm] at hdecay
  exact norm_le_of_euclidean_decay (Real.sqrt_pos.mpr (div_pos hc₂ hc₁)) hdecay

/-- Convergence `x(t) → 0` under a common constant quadratic Lyapunov matrix for `x' = M(x)x`. -/
theorem tendsto_zero_of_stateDep_lyapunov {M : (n → ℝ) → Matrix n n ℝ}
    {P : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (hP : P.PosDef)
    (hlyap : ∀ v : n → ℝ, (-(M v)ᵀ * P - P * M v - c • (1 : Matrix n n ℝ)).PosSemidef)
    {x : ℝ → n → ℝ} (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (M (x t) *ᵥ x t) t) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨C, α, _, hα, hdecay⟩ := exists_exp_decay_of_stateDep_lyapunov hc hP hlyap
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-α * t) * ‖x 0‖) ?_
    (tendsto_exp_decay_mul_zero hα)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hdecay x hx t ht

/-- **Repaired SDRE stabilization theorem**: if `v ↦ A v + B v * K v` admits a common constant
`P.PosDef` with dissipation margin `c > 0`, every SDRE closed-loop trajectory converges to `0`. -/
theorem tendsto_zero_sdre_of_common_lyapunov {m : Type*} [Fintype m]
    (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ) (K : (n → ℝ) → Matrix m n ℝ)
    {P : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (hP : P.PosDef)
    (hlyap : ∀ v : n → ℝ,
      (-(A v + B v * K v)ᵀ * P - P * (A v + B v * K v) - c • (1 : Matrix n n ℝ)).PosSemidef)
    {x : ℝ → n → ℝ} (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x ((A (x t) + B (x t) * K (x t)) *ᵥ x t) t) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_stateDep_lyapunov hc hP hlyap hx

open scoped Matrix.Norms.Elementwise in
/-- **Counterexample to frozen-eigenvalue stabilization**: there exists a `C^∞` matrix field
`M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ` with `(M x).IsHurwitzStable` everywhere, yet
`t ↦ fun i ↦ if i = 0 then cos t else sin t` solves `x'(t) = M(x t) *ᵥ x t` and does not
converge to `0`. -/
theorem exists_smooth_pointwise_hurwitz_nonvanishing_fin_two :
    ∃ (M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ → Fin 2 → ℝ),
      ContDiff ℝ ⊤ M ∧ (∀ y, (M y).IsHurwitzStable) ∧
        (∀ t : ℝ, HasDerivAt x (M (x t) *ᵥ x t) t) ∧ x 0 ≠ 0 ∧ ¬ Tendsto x atTop (𝓝 0) := by
  let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then y 0 ^ 2 + y 0 * y 1 - y 1 ^ 2
      else -2 * y 0 ^ 2 + 2 * y 0 * y 1 - y 1 ^ 2)
    else (if j = 0 then y 0 ^ 2 + 2 * y 0 * y 1 + 2 * y 1 ^ 2
      else -y 0 ^ 2 - y 0 * y 1 + y 1 ^ 2)
  let M : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
    -(1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 / (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2)) • P y
  let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then Real.cos t else Real.sin t
  have hc0 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hcont_M : ContDiff ℝ ⊤ M := by
    refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
    have hα : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ 2 / (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2)) :=
      contDiff_const.div (contDiff_const.add (((hc0.pow 2).add (hc1.pow 2)).pow 2))
        fun y ↦ by positivity
    have hPij : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ P y i j) := by
      fin_cases i <;> fin_cases j <;> dsimp only [P, Matrix.of_apply]
      · exact ((hc0.pow 2).add (hc0.mul hc1)).sub (hc1.pow 2)
      · exact ((contDiff_const.mul (hc0.pow 2)).add
          ((contDiff_const.mul hc0).mul hc1)).sub (hc1.pow 2)
      · exact ((hc0.pow 2).add ((contDiff_const.mul hc0).mul hc1)).add
          (contDiff_const.mul (hc1.pow 2))
      · exact ((hc0.pow 2).neg.sub (hc0.mul hc1)).add (hc1.pow 2)
    exact contDiff_const.add (hα.mul hPij)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hhurw : ∀ y : Fin 2 → ℝ, (M y).IsHurwitzStable := fun y ↦ by
    refine isHurwitzStable_of_fin_two ?_ ?_
    · rw [Matrix.trace_fin_two]
      simp only [M, P, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, h10]
      set α : ℝ := 2 / (1 + (y 0 ^ 2 + y 1 ^ 2) ^ 2); linarith
    · rw [Matrix.det_fin_two]
      simp only [M, P, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne h01, Matrix.one_apply_ne h10,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, h10]
      set s : ℝ := y 0 ^ 2 + y 1 ^ 2; set α : ℝ := 2 / (1 + s ^ 2)
      have hid : (-1 + α * (y 0 ^ 2 + y 0 * y 1 - y 1 ^ 2)) *
            (-1 + α * (-y 0 ^ 2 - y 0 * y 1 + y 1 ^ 2)) -
          (-0 + α * (-2 * y 0 ^ 2 + 2 * y 0 * y 1 - y 1 ^ 2)) *
            (-0 + α * (y 0 ^ 2 + 2 * y 0 * y 1 + 2 * y 1 ^ 2)) = 1 + (α * s) ^ 2 := by
        dsimp only [s]; ring
      rw [hid]; positivity
  have hderiv : ∀ t : ℝ, HasDerivAt x (M (x t) *ᵥ x t) t := fun t ↦ by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    have hs1 : x t 0 ^ 2 + x t 1 ^ 2 = 1 := by simp [x, Real.cos_sq_add_sin_sq]
    have hα1 : 2 / (1 + (x t 0 ^ 2 + x t 1 ^ 2) ^ 2) = 1 := by rw [hs1]; norm_num
    have hc : x t 0 = Real.cos t := rfl; have hs : x t 1 = Real.sin t := by simp [x]
    fin_cases i
    · have hm0 : (M (x t) *ᵥ x t) 0 = -Real.sin t := by
        simp only [M, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hα1, one_mul, Fin.isValue]
        change (-1 + (x t 0 ^ 2 + x t 0 * x t 1 - x t 1 ^ 2)) * x t 0 +
          (-0 + (-2 * x t 0 ^ 2 + 2 * x t 0 * x t 1 - x t 1 ^ 2)) * x t 1 = -Real.sin t
        rw [hc, hs]; linear_combination (Real.cos t - Real.sin t) * Real.cos_sq_add_sin_sq t
      change HasDerivAt (fun s ↦ x s 0) ((M (x t) *ᵥ x t) 0) t
      rw [hm0]; exact Real.hasDerivAt_cos t
    · have hm1 : (M (x t) *ᵥ x t) 1 = Real.cos t := by
        simp only [M, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h10,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hα1, one_mul, Fin.isValue]
        change (-0 + (x t 0 ^ 2 + 2 * x t 0 * x t 1 + 2 * x t 1 ^ 2)) * x t 0 +
          (-1 + (-x t 0 ^ 2 - x t 0 * x t 1 + x t 1 ^ 2)) * x t 1 = Real.cos t
        rw [hc, hs]; linear_combination (Real.cos t + Real.sin t) * Real.cos_sq_add_sin_sq t
      change HasDerivAt (fun s ↦ x s 1) ((M (x t) *ᵥ x t) 1) t
      rw [hm1]; exact Real.hasDerivAt_sin t
  have hx0 : x 0 ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  have hnlim : ¬ Tendsto x atTop (𝓝 0) := fun hlim ↦ by
    have hcos : Tendsto (fun t : ℝ ↦ x t 0) atTop (𝓝 0) :=
      (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hlim
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hcos (1 / 2) (by norm_num)
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (T / (2 * Real.pi))
    have ht_ge : T ≤ (k : ℝ) * (2 * Real.pi) := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk]
    have hlt := hT ((k : ℝ) * (2 * Real.pi)) ht_ge
    have hcos_val : x ((k : ℝ) * (2 * Real.pi)) 0 = 1 := by simp [x, Real.cos_nat_mul_two_pi]
    rw [Real.dist_eq, sub_zero, hcos_val, abs_one] at hlt; norm_num at hlt
  exact ⟨M, x, hcont_M, hhurw, hderiv, hx0, hnlim⟩
end StateDependentLyapunov

/-! ### 4. Non-Vacuity Witnesses on `Fin 2` -/

section FinTwoWitnesses
/-- **Non-degenerate constant LQR witness on `Fin 2`**: `A = 1 ≠ 0`, `B = 1`, `Q = 3 • 1`,
`R = 1`, `P = 3 • 1`, `K = -3 • 1`, Hurwitz-stable `A + B * K = -2 • 1`, HJB solution, and
decaying nonzero trajectory `t ↦ fun _ ↦ exp (-2 * t)`. -/
theorem finTwo_lqr_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := -R⁻¹ * Bᵀ * P
    let x : ℝ → Fin 2 → ℝ := fun t _ ↦ Real.exp (-2 * t)
    A ≠ 0 ∧ Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ P.IsSymm ∧
      areResidual A B Q R P = 0 ∧ (A + B * K).IsHurwitzStable ∧
      IsHJBSolution (controlAffineDyn (fun _ ↦ A) (fun _ ↦ B))
        (fun y u ↦ lqrRunningCost Q R y.ofLp u.ofLp)
        (fun y ↦ ⟪y, P.toEuclideanLin y⟫_ℝ) (fun y ↦ (2 : ℝ) • P.toEuclideanLin y)
        (fun y ↦ WithLp.toLp 2 (K *ᵥ y.ofLp)) ∧
      (∀ t : ℝ, HasDerivAt x ((A + B * K) *ᵥ x t) t) ∧ x 0 ≠ 0 ∧ Tendsto x atTop (𝓝 0) := by
  intro A B Q R P K x
  have hA0 : A ≠ 0 := fun h ↦ zero_ne_one (α := ℝ) (by simpa [A] using congr_fun₂ h.symm 0 0)
  have hQ : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : R.PosDef := Matrix.PosDef.one
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hare : areResidual A B Q R P = 0 := by
    rw [areResidual_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Q, R, P] <;> norm_num
  have hK : K = (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [K, B, R, P]; simp [inv_one, Matrix.transpose_one, neg_smul]
  have hcl : A + B * K = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hK]; ext i j; simp [A, B]; ring
  have hhurw : (A + B * K).IsHurwitzStable := by
    rw [hcl]
    refine isHurwitzStable_of_fin_two ?_ ?_
    · rw [Matrix.trace_fin_two]; simp
    · rw [Matrix.det_fin_two]; simp
  have hhjb := (isHJBSolution_lqr_iff_areResidual_eq_zero A B hQ_symm hR hP_symm).mpr hare
  have hx_deriv : ∀ t : ℝ, HasDerivAt x ((A + B * K) *ᵥ x t) t := fun t ↦ by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    refine (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv ?_
    rw [hcl, Matrix.smul_mulVec, Matrix.one_mulVec]; simp [x]; ring
  have hx0 : x 0 ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  exact ⟨hA0, hQ, hR, hP, hP_symm, hare, hhurw, hhjb, hx_deriv, hx0,
    tendsto_zero_of_isHurwitzStable hhurw hx_deriv⟩

/-- **Non-degenerate state-dependent SDRE stabilization witness on `Fin 2`**: for non-constant
`A(v) = -(v 0 ^ 2 + v 1 ^ 2) • 1`, `B(v) = 1`, `Q = 3 • 1`, `R = 1`, `P(v) > 0` solves
`sdreResidual A B Q R (P v) v = 0`, and common Lyapunov matrix `1` with margin `2` yields
`x(t) → 0`. -/
theorem finTwo_sdre_witness :
    let r2 : (Fin 2 → ℝ) → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun v ↦ -r2 v • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun v ↦
      (-r2 v + Real.sqrt (r2 v ^ 2 + 3)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun v ↦ -R⁻¹ * (B v)ᵀ * P v
    A 0 ≠ A (fun _ ↦ 1) ∧ (∀ v, (P v).PosDef) ∧
      (∀ v, sdreResidual A B Q R (P v) v = 0) ∧
      (∀ v, (-(A v + B v * K v)ᵀ * 1 - 1 * (A v + B v * K v) - (2 : ℝ) • 1).PosSemidef) ∧
      (∀ x : ℝ → Fin 2 → ℝ,
        (∀ t ≥ (0 : ℝ), HasDerivAt x ((A (x t) + B (x t) * K (x t)) *ᵥ x t) t) →
        Tendsto x atTop (𝓝 0)) := by
  intro r2 A B Q R P K
  have hAne : A 0 ≠ A (fun _ ↦ 1) := fun h ↦ by
    have h0 := congr_fun₂ h 0 0; simp [A, r2] at h0; norm_num at h0
  have hP_pos : ∀ v : Fin 2 → ℝ, (P v).PosDef := fun v ↦ by
    have hr2 : 0 ≤ r2 v := by dsimp only [r2]; positivity
    have hgt : r2 v < Real.sqrt (r2 v ^ 2 + 3) := by rw [Real.lt_sqrt (by positivity)]; linarith
    exact Matrix.PosDef.one.smul (by linarith)
  have hsdre : ∀ v : Fin 2 → ℝ, sdreResidual A B Q R (P v) v = 0 := fun v ↦ by
    have hsq : Real.sqrt (r2 v ^ 2 + 3) ^ 2 = r2 v ^ 2 + 3 := Real.sq_sqrt (by positivity)
    set p : ℝ := -r2 v + Real.sqrt (r2 v ^ 2 + 3)
    have hp_eq : p * (-r2 v) + (-r2 v) * p + 3 - p * p = 0 := by dsimp only [p]; nlinarith [hsq]
    have hmat : sdreResidual A B Q R (P v) v =
        (p * (-r2 v) + (-r2 v) * p + 3 - p * p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sdreResidual_def]; dsimp only [A, B, Q, R, P, p]
      ext i j; fin_cases i <;> fin_cases j <;> simp [inv_one, Matrix.transpose_one]
    rw [hmat, hp_eq, zero_smul]
  have hlyap : ∀ v : Fin 2 → ℝ,
      (-(A v + B v * K v)ᵀ * 1 - 1 * (A v + B v * K v) - (2 : ℝ) • 1).PosSemidef := fun v ↦ by
    have hcl : A v + B v * K v =
        (-Real.sqrt (r2 v ^ 2 + 3)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [A, B, K, R, P]; ext i j; simp [inv_one, Matrix.transpose_one]; ring
    have hmat : -(A v + B v * K v)ᵀ * 1 - 1 * (A v + B v * K v) - (2 : ℝ) • 1 =
        (2 * Real.sqrt (r2 v ^ 2 + 3) - 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hcl]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hmat]
    have hsqrt_gt : 1 < Real.sqrt (r2 v ^ 2 + 3) := by
      rw [Real.lt_sqrt (by positivity)]; linarith [sq_nonneg (r2 v)]
    exact (Matrix.PosDef.one.smul (by linarith)).posSemidef
  exact ⟨hAne, hP_pos, hsdre, hlyap,
    fun x hx ↦ tendsto_zero_sdre_of_common_lyapunov A B K (by norm_num) Matrix.PosDef.one hlyap hx⟩
end FinTwoWitnesses

end Papers.arxiv_2605_21885.OptimalControl
