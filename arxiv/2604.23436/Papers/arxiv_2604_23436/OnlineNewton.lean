module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_23436.AcceleratedSketching
public import Papers.arxiv_2604_23436.MatrixAndStepBounds

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Online Newton Objective, Hessian Averaging, Probabilistic Assumptions, and Conditional Lemma 3.5

Formalizes the stochastic optimization setting, online Hessian averaging, Assumptions 3.1–3.4,
outer online Newton trajectory, and conditional identities of Lemma 3.5 for `arXiv:2604.23436v2`
under standard Lean axioms:
1. Assumption 3.1 (`\label{ass:1}`) & $C^2$ consequences (`HasSymmHessian`,
   `IsStronglyConvexSmoothObjective`, `IsStochasticObjective`, FTC, quadratic sandwich,
   `\eqref{equ:48}`, Lipschitz/strong monotonicity, global minimizer,
   `\eqref{equ:46}`/`\eqref{equ:59}`, and `\eqref{nequ:4}`).
2. Online Hessian averaging (`\eqref{def:B_t}`, `\eqref{ass:2:c2}`, `\eqref{equ:42}`).
3. Deterministic Borel sketch-law maps, uniform bounds (`\eqref{equ:uniform_bound_tK}`),
   i.i.d. product-law expectation, and `condExp_comp_indep_eq_integral`.
4. Assumptions 3.2–3.4, `onlineNewtonDir`, `IsOnlineNewtonTrajectory` (Lean `ℱ t` models
   $\mathcal{F}_{t-1}$, `ℱ (t + 1)` models $\mathcal{F}_t$), and conditional Lemma 3.5.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Smooth Strongly Convex Objective and Assumption 3.1 -/

section SmoothStronglyConvex

variable {d : ℕ}

/-- `f` has symmetric Hessian map `H` if `f` is $C^2$ and
`fderiv ℝ (gradient f) x = (H x).toEuclideanLin.toContinuousLinearMap` with `(H x).IsSymm`. -/
def HasSymmHessian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
    ∀ x, fderiv ℝ (gradient f) x = (H x).toEuclideanLin.toContinuousLinearMap ∧ (H x).IsSymm

/-- **Assumption 3.1 (`\label{ass:1}`, `main.tex:276–279`)** on `f`: $C^2$ with symmetric Hessian
`H` satisfying `γ_H • 1 ≤ H x ≤ Υ_H • 1` (`0 < γ_H < Υ_H`) and `Υ_L`-Lipschitz Hessian. -/
def IsStronglyConvexSmoothObjective (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (γ_H Υ_H Υ_L : ℝ) : Prop :=
  0 < γ_H ∧ γ_H < Υ_H ∧ 0 ≤ Υ_L ∧ HasSymmHessian f H ∧
    (∀ x, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H x ∧
      H x ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    (∀ x y, ‖H x - H y‖ ≤ Υ_L * ‖x - y‖)

/-- **Assumption 3.1 (`\label{ass:1}`, `main.tex:276–279`)** on `f` and stochastic realizations
`F (· ; ξ)` with symmetric Hessians `HF (· ; ξ)` satisfying `γ_H • 1 ≤ HF x ξ ≤ Υ_H • 1`. -/
def IsStochasticObjective {Ξ : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ) (γ_H Υ_H Υ_L : ℝ) : Prop :=
  IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L ∧
    ∀ ξ, HasSymmHessian (fun x ↦ F x ξ) (fun x ↦ HF x ξ) ∧
      ∀ x, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ HF x ξ ∧
        HF x ξ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ)

private lemma norm_le_of_posSemidef_of_le_smul_one {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) (hMc : M ≤ c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ‖M‖ ≤ c := by
  have heq : ‖M‖ = hM.isHermitian.isSymm.maxEigenvalue := hM.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]; rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact hc
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    refine hM.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
    have h := (Matrix.le_iff.mp hMc).dotProduct_mulVec_nonneg v
    rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h

private lemma inner_toEuclideanLin_bounds {M : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hlo : a • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M) (hhi : M ≤ b • (1 : Matrix (Fin d) (Fin d) ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    a * ‖v‖ ^ 2 ≤ ⟪M.toEuclideanLin v, v⟫_ℝ ∧ ⟪M.toEuclideanLin v, v⟫_ℝ ≤ b * ‖v‖ ^ 2 := by
  rw [show ⟪M.toEuclideanLin v, v⟫_ℝ = dotProduct v.ofLp (M *ᵥ v.ofLp) from by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl,
      show ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp from by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]]
  exact ⟨by simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
              sub_nonneg] using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v.ofLp,
         by simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
              sub_nonneg] using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg v.ofLp⟩

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
  change ∫ t in (0 : ℝ)..1, id t = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
    simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const 2) (continuous_id.intervalIntegrable 0 1)]
  norm_num

variable {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H Υ_L : ℝ}

/-- If `HasSymmHessian f H`, then `f` is differentiable everywhere. -/
theorem HasSymmHessian.differentiable (hf : HasSymmHessian f H) : Differentiable ℝ f :=
  hf.1.differentiable (by norm_num)
/-- If `HasSymmHessian f H`, then `f` is continuous. -/
theorem HasSymmHessian.continuous (hf : HasSymmHessian f H) : Continuous f :=
  hf.differentiable.continuous
/-- If `HasSymmHessian f H`, then `gradient f` is continuously differentiable ($C^1$). -/
theorem HasSymmHessian.contDiff_gradient (hf : HasSymmHessian f H) : ContDiff ℝ 1 (gradient f) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap).contDiff.comp
    (hf.1.fderiv_right (by norm_num))
/-- If `HasSymmHessian f H`, then `gradient f` is differentiable everywhere. -/
theorem HasSymmHessian.differentiable_gradient (hf : HasSymmHessian f H) :
    Differentiable ℝ (gradient f) := hf.contDiff_gradient.differentiable (by norm_num)
/-- If `HasSymmHessian f H`, then `gradient f` is continuous. -/
theorem HasSymmHessian.continuous_gradient (hf : HasSymmHessian f H) : Continuous (gradient f) :=
  hf.differentiable_gradient.continuous

private lemma continuous_hessian_line_apply (hf : HasSymmHessian f H)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ (H (x + t • v)).toEuclideanLin w) :=
  (((hf.contDiff_gradient.continuous_fderiv (by norm_num)).comp
    (continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const))).clm_apply
    (continuous_const (y := w))).congr fun t ↦ congrArg (fun L ↦ L w) (hf.2 (x + t • v)).1

private lemma hasDerivAt_line (x v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

/-- **FTC identity for the gradient**:
`gradient f y - gradient f x = ∫ t in (0 : ℝ)..1, (H (x + t • (y - x))).toEuclideanLin (y - x)`. -/
theorem gradient_sub_eq_integral_hessian (hf : HasSymmHessian f H)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gradient f y - gradient f x =
      ∫ t in (0 : ℝ)..1, (H (x + t • (y - x))).toEuclideanLin (y - x) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ gradient f (x + s • (y - x)))
      ((H (x + t • (y - x))).toEuclideanLin (y - x)) t := fun t _ ↦ by
    have hfd := (hf.differentiable_gradient (x + t • (y - x))).hasFDerivAt
    rw [(hf.2 (x + t • (y - x))).1] at hfd
    exact hfd.comp_hasDerivAt t (hasDerivAt_line x (y - x) t)
  simpa [zero_smul, one_smul, add_sub_cancel] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_hessian_line_apply hf x (y - x) (y - x)).intervalIntegrable 0 1)).symm

/-- **FTC identity for the objective**:
`f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ`. -/
theorem sub_eq_integral_gradient (hf : HasSymmHessian f H) (x y : EuclideanSpace ℝ (Fin d)) :
    f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
      ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := fun t _ ↦ by
    have h1 := (hf.differentiable (x + t • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_line x (y - x) t)
    rwa [InnerProductSpace.toDual_apply_apply] at h1
  have hcont : Continuous (fun t : ℝ ↦ ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ) :=
    (hf.continuous_gradient.comp (continuous_const.add
      ((continuous_id (X := ℝ)).smul continuous_const))).inner (𝕜 := ℝ) continuous_const
  simpa [zero_smul, one_smul, add_sub_cancel] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)).symm

/-- **Quadratic strong-convexity and smoothness bounds**: under Assumption 3.1,
`(γ_H / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪gradient f x, y - x⟫_ℝ ≤ (Υ_H / 2) * ‖y - x‖ ^ 2`. -/
theorem strong_convexity_quad_bounds (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (γ_H / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - ⟪gradient f x, y - x⟫_ℝ ∧
      f y - f x - ⟪gradient f x, y - x⟫_ℝ ≤ (Υ_H / 2) * ‖y - x‖ ^ 2 := by
  rcases hf with ⟨_, _, _, hH, hbounds, _⟩; set v := y - x
  have hline : Continuous (fun t : ℝ ↦ gradient f (x + t • v)) :=
    hH.continuous_gradient.comp (continuous_const.add
      ((continuous_id (X := ℝ)).smul continuous_const))
  have hsub : f y - f x - ⟪gradient f x, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ := by
    rw [sub_eq_integral_gradient hH x y,
      show ⟪gradient f x, v⟫_ℝ = ∫ _ in (0 : ℝ)..1, ⟪gradient f x, v⟫_ℝ by simp,
      ← intervalIntegral.integral_sub ((hline.inner (𝕜 := ℝ)
        (continuous_const (y := v))).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)]
    congr 1; ext t; rw [inner_sub_left]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t * (γ_H * ‖v‖ ^ 2) ≤ ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ ∧
        ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ ≤ t * (Υ_H * ‖v‖ ^ 2) := fun t ht ↦ by
    have hinner_eq : ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ =
        ∫ u in (0 : ℝ)..1, t * ⟪(H (x + u • (t • v))).toEuclideanLin v, v⟫_ℝ := by
      rw [show gradient f (x + t • v) - gradient f x =
          ∫ u in (0 : ℝ)..1, (H (x + u • (t • v))).toEuclideanLin (t • v) by
        simpa [add_sub_cancel_left] using gradient_sub_eq_integral_hessian hH x (x + t • v),
        real_inner_comm]
      change innerSL ℝ v (∫ u in (0 : ℝ)..1, (H (x + u • (t • v))).toEuclideanLin (t • v)) = _
      rw [← (innerSL ℝ v).intervalIntegral_comp_comm
        ((continuous_hessian_line_apply hH x (t • v) (t • v)).intervalIntegrable 0 1)]
      congr 1; ext u; simp only [innerSL_apply_apply, map_smul, real_inner_comm, smul_eq_mul]
    have hci : IntervalIntegrable (fun u : ℝ ↦ t * ⟪(H (x + u • (t • v))).toEuclideanLin v, v⟫_ℝ)
        volume 0 1 := ((continuous_const (y := t)).mul ((continuous_hessian_line_apply hH x
      (t • v) v).inner (𝕜 := ℝ) continuous_const)).intervalIntegrable 0 1
    rw [hinner_eq]
    exact ⟨by simpa using intervalIntegral.integral_mono_on zero_le_one
                (continuous_const.intervalIntegrable 0 1) hci fun u _ ↦ mul_le_mul_of_nonneg_left
                  (inner_toEuclideanLin_bounds (hbounds _).1 (hbounds _).2 v).1 ht.1,
           by simpa using intervalIntegral.integral_mono_on zero_le_one hci
                (continuous_const.intervalIntegrable 0 1) fun u _ ↦ mul_le_mul_of_nonneg_left
                  (inner_toEuclideanLin_bounds (hbounds _).1 (hbounds _).2 v).2 ht.1⟩
  have hcm : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (x + t • v) - gradient f x, v⟫_ℝ)
      volume 0 1 := ((hline.sub (continuous_const (y := gradient f x))).inner (𝕜 := ℝ)
    (continuous_const (y := v))).intervalIntegrable 0 1
  have hlin : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ t * c) volume 0 1 :=
    fun _ ↦ (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hint_c : ∀ c : ℝ, ∫ t in (0 : ℝ)..1, t * c = c / 2 := fun c ↦ by
    rw [intervalIntegral.integral_mul_const, integral_id_zero_one]; ring
  rw [hsub]
  exact ⟨by linarith [hint_c (γ_H * ‖v‖ ^ 2),
              intervalIntegral.integral_mono_on zero_le_one (hlin _) hcm fun t ht ↦ (hpt t ht).1],
         by linarith [hint_c (Υ_H * ‖v‖ ^ 2),
              intervalIntegral.integral_mono_on zero_le_one hcm (hlin _) fun t ht ↦ (hpt t ht).2]⟩

/-- **Descent lemma (`\eqref{equ:48}`, `appendix.tex:477`)**. -/
theorem descent_lemma (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (x v xStar : EuclideanSpace ℝ (Fin d)) :
    f (x + v) - f xStar ≤ (f x - f xStar) + ⟪gradient f x, v⟫_ℝ + (Υ_H / 2) * ‖v‖ ^ 2 := by
  have h := (strong_convexity_quad_bounds hf x (x + v)).2; rw [add_sub_cancel_left] at h; linarith

/-- **Gradient Lipschitz continuity**: `‖gradient f y - gradient f x‖ ≤ Υ_H * ‖y - x‖`. -/
theorem gradient_lipschitz (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (x y : EuclideanSpace ℝ (Fin d)) : ‖gradient f y - gradient f x‖ ≤ Υ_H * ‖y - x‖ := by
  rcases hf with ⟨hγ, hγΥ, _, hH, hbounds, _⟩; rw [gradient_sub_eq_integral_hessian hH x y]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := Υ_H * ‖y - x‖) (f := fun t : ℝ ↦ (H (x + t • (y - x))).toEuclideanLin (y - x))
    fun t _ ↦ ((H _).l2_opNorm_mulVec (y - x)).trans (mul_le_mul_of_nonneg_right
      (norm_le_of_posSemidef_of_le_smul_one (hγ.trans hγΥ).le
        (posDef_of_smul_one_le hγ (hbounds _).1).posSemidef (hbounds _).2) (norm_nonneg _))

/-- **Strong monotonicity of the gradient**:
`γ_H * ‖y - x‖ ^ 2 ≤ ⟪gradient f y - gradient f x, y - x⟫_ℝ`. -/
theorem gradient_strong_monotone (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    γ_H * ‖y - x‖ ^ 2 ≤ ⟪gradient f y - gradient f x, y - x⟫_ℝ := by
  have h1 := (strong_convexity_quad_bounds hf x y).1
  have h2 := (strong_convexity_quad_bounds hf y x).1
  rw [norm_sub_rev x y, show ⟪gradient f y, x - y⟫_ℝ = -⟪gradient f y, y - x⟫_ℝ by
    rw [← neg_sub y x, inner_neg_right]] at h2; rw [inner_sub_left]; linarith

/-- **Lower bound on gradient differences**: `γ_H * ‖y - x‖ ≤ ‖gradient f y - gradient f x‖`. -/
theorem mul_norm_le_norm_gradient_sub (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    (x y : EuclideanSpace ℝ (Fin d)) : γ_H * ‖y - x‖ ≤ ‖gradient f y - gradient f x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (y - x)) with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    linarith [gradient_strong_monotone hf x y,
      real_inner_le_norm (gradient f y - gradient f x) (y - x), sq ‖y - x‖]

/-- **Existence and uniqueness of the global minimizer `xStar`** with `gradient f xStar = 0`. -/
theorem existsUnique_minimizer (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) :
    ∃! xStar : EuclideanSpace ℝ (Fin d), (∀ x, f xStar ≤ f x) ∧ gradient f xStar = 0 := by
  have hγ : 0 < γ_H := hf.1; set R : ℝ := (2 / γ_H) * ‖gradient f 0‖ + 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self (by positivity)
  obtain ⟨xStar, _, hx_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      ⟨0, h0_mem⟩ hf.2.2.2.1.continuous.continuousOn
  have hglobal : ∀ x : EuclideanSpace ℝ (Fin d), f xStar ≤ f x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hx_min hx
    · have hgt : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hquad := (strong_convexity_quad_bounds hf 0 x).1; rw [sub_zero] at hquad
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (gradient f 0) x)
      have hmul : ‖gradient f 0‖ < (γ_H / 2) * ‖x‖ := by
        have := mul_lt_mul_of_pos_left (show (2 / γ_H) * ‖gradient f 0‖ < ‖x‖ by linarith)
          (by positivity : 0 < γ_H / 2)
        rwa [show (γ_H / 2) * ((2 / γ_H) * ‖gradient f 0‖) = ‖gradient f 0‖ by
          field_simp [hγ.ne']] at this
      exact (hx_min h0_mem).trans (by nlinarith [norm_nonneg x, sq ‖x‖])
  have hloc : IsLocalMin f xStar := Filter.Eventually.of_forall hglobal
  have hgrad0 : gradient f xStar = 0 := by rw [gradient, hloc.fderiv_eq_zero, map_zero]
  refine ⟨xStar, ⟨hglobal, hgrad0⟩, fun y ⟨hy_min, _⟩ ↦ ?_⟩
  have hq := (strong_convexity_quad_bounds hf xStar y).1
  rw [hgrad0, inner_zero_left, sub_zero] at hq
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hy_min xStar]) (sq_nonneg _))))

/-- **Objective gap and gradient bounds (`\eqref{equ:46}`, `\eqref{equ:59}`,
`appendix.tex:469–473`)** at `xStar` with `gradient f xStar = 0`. -/
theorem objective_gap_and_grad_bounds (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : gradient f xStar = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    (γ_H / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar ∧
      f x - f xStar ≤ (1 / (2 * γ_H)) * ‖gradient f x‖ ^ 2 ∧
      (1 / (2 * Υ_H)) * ‖gradient f x‖ ^ 2 ≤ f x - f xStar ∧
      f x - f xStar ≤ (Υ_H / 2) * ‖x - xStar‖ ^ 2 := by
  have hγ : 0 < γ_H := hf.1; have hΥ : 0 < Υ_H := hγ.trans hf.2.1
  have hq := strong_convexity_quad_bounds hf xStar x; rw [hxStar, inner_zero_left, sub_zero] at hq
  refine ⟨hq.1, ?_, ?_, hq.2⟩
  · have hlow := (strong_convexity_quad_bounds hf x xStar).1
    have hsq : 0 ≤ (γ_H / 2) * ‖(xStar - x) + (1 / γ_H) • gradient f x‖ ^ 2 := by positivity
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), inner_smul_right,
      real_inner_comm (gradient f x) (xStar - x)] at hsq
    have : (γ_H / 2) * (‖xStar - x‖ ^ 2 + 2 * ((1 / γ_H) * ⟪gradient f x, xStar - x⟫_ℝ) +
        ((1 / γ_H) * ‖gradient f x‖) ^ 2) = (γ_H / 2) * ‖xStar - x‖ ^ 2 +
        ⟪gradient f x, xStar - x⟫_ℝ + (1 / (2 * γ_H)) * ‖gradient f x‖ ^ 2 := by field_simp [hγ.ne']
    linarith
  · have hstep := descent_lemma hf x (-(1 / Υ_H) • gradient f x) xStar
    have hy := (strong_convexity_quad_bounds hf xStar (x + -(1 / Υ_H) • gradient f x)).1
    rw [hxStar, inner_zero_left, sub_zero] at hy
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 1 / Υ_H)] at hstep
    have : -(1 / Υ_H) * ‖gradient f x‖ ^ 2 + (Υ_H / 2) * ((1 / Υ_H) * ‖gradient f x‖) ^ 2 =
        -(1 / (2 * Υ_H)) * ‖gradient f x‖ ^ 2 := by field_simp [hΥ.ne']; ring
    nlinarith [sq_nonneg ‖x + -(1 / Υ_H) • gradient f x - xStar‖]

/-- **Quadratic Hessian Taylor remainder (`\eqref{nequ:4}`, `appendix.tex:780–781`)**:
`‖gradient f x - (H xStar).toEuclideanLin (x - xStar)‖ ≤ (Υ_L / 2) * ‖x - xStar‖ ^ 2`. -/
theorem hessian_taylor_remainder (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : gradient f xStar = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - (H xStar).toEuclideanLin (x - xStar)‖ ≤ (Υ_L / 2) * ‖x - xStar‖ ^ 2 := by
  rcases hf with ⟨_, _, _, hH, _, hLip⟩; set v := x - xStar
  have hcont := continuous_hessian_line_apply hH xStar v v
  have hdiff : gradient f x - (H xStar).toEuclideanLin v =
      ∫ t in (0 : ℝ)..1, (H (xStar + t • v) - H xStar).toEuclideanLin v := by
    have h1 := gradient_sub_eq_integral_hessian hH xStar x; rw [hxStar, sub_zero] at h1
    rw [h1, show (H xStar).toEuclideanLin v = ∫ _ in (0 : ℝ)..1, (H xStar).toEuclideanLin v by simp,
      ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1)]; congr 1; ext t; simp
  have hcd : Continuous (fun t : ℝ ↦ (H (xStar + t • v) - H xStar).toEuclideanLin v) :=
    (hcont.sub (continuous_const (y := (H xStar).toEuclideanLin v))).congr fun _ ↦ by simp
  have hrhs : IntervalIntegrable (fun t : ℝ ↦ t * (Υ_L * ‖v‖ ^ 2)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one (hcd.norm.intervalIntegrable 0 1) hrhs
      fun t ht ↦ ((H _ - H xStar).l2_opNorm_mulVec v).trans <|
        (mul_le_mul_of_nonneg_right (hLip _ xStar) (norm_nonneg _)).trans_eq <| by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring).trans_eq <| by
      rw [intervalIntegral.integral_mul_const, integral_id_zero_one]; ring

end SmoothStronglyConvex

/-! ### 2. Online Hessian Averaging (`\eqref{def:B_t}`, `\eqref{ass:2:c2}`, `\eqref{equ:42}`) -/

section HessianAveraging

variable {d : ℕ}

/-- **Online Hessian average** $B_t$ (`\eqref{def:B_t}`, `main.tex:177–180`):
$B_0$ at $t = 0$, and $B_t = \frac{1}{t}\sum_{i=0}^{t-1} H_i$ for $t \ge 1$. -/
noncomputable def hessianAvg (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => B₀
  | t + 1 => ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) • ∑ i ∈ Finset.range (t + 1), H_seq i

/-- Base value of `hessianAvg` at `t = 0`. -/
@[simp, grind =] theorem hessianAvg_zero (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) : hessianAvg B₀ H_seq 0 = B₀ := rfl

/-- Successor expansion of `hessianAvg`. -/
theorem hessianAvg_succ (B₀ : Matrix (Fin d) (Fin d) ℝ) (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℕ) : hessianAvg B₀ H_seq (t + 1) =
      ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) • ∑ i ∈ Finset.range (t + 1), H_seq i := rfl

/-- At `t = 1`, `hessianAvg B₀ H_seq 1 = H_seq 0`. -/
@[simp, grind =] theorem hessianAvg_one (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) : hessianAvg B₀ H_seq 1 = H_seq 0 := by simp [hessianAvg]

/-- **Online update identity (`\eqref{def:B_t}`, `main.tex:179`)**:
`B_{t+1} = (1 - 1 / (t + 1)) • B_t + (1 / (t + 1)) • H_t`. -/
theorem hessianAvg_online_update (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    hessianAvg B₀ H_seq (t + 1) =
      (1 - 1 / (t + 1 : ℝ)) • hessianAvg B₀ H_seq t + (1 / (t + 1 : ℝ)) • H_seq t := by
  cases t with
  | zero => simp [hessianAvg]
  | succ k =>
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk1 : (k + 1 + 1 : ℝ) ≠ 0 := by positivity
    rw [hessianAvg_succ, hessianAvg_succ, Finset.sum_range_succ (n := k + 1), smul_add, smul_smul]
    simp only [Nat.cast_add, Nat.cast_one]; congr 1; congr 1; field_simp [hk, hk1]; ring

private lemma posSemidef_finset_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i ∈ s, (M i).PosSemidef) : (∑ i ∈ s, M i).PosSemidef :=
  Finset.sum_induction M Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero hM

private lemma hessianAvg_sub_const (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    hessianAvg B₀ H_seq (k + 1) - M =
      ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) • ∑ i ∈ Finset.range (k + 1), (H_seq i - M) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hessianAvg_succ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, one_div_mul_cancel hk, one_smul]

/-- **Spectral and inverse bounds for `hessianAvg`** (`\eqref{ass:2:c2}`). -/
theorem hessianAvg_bounds {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H : ℝ} (hγ : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧
      B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hH : ∀ i, (H_seq i).IsSymm ∧ γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_seq i ∧
      H_seq i ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ)) (t : ℕ) :
    (hessianAvg B₀ H_seq t).IsSymm ∧
      γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianAvg B₀ H_seq t ∧
      hessianAvg B₀ H_seq t ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (hessianAvg B₀ H_seq t).PosDef ∧ IsUnit (hessianAvg B₀ H_seq t) ∧
      ‖hessianAvg B₀ H_seq t‖ ≤ Υ_H ∧ ‖(hessianAvg B₀ H_seq t)⁻¹‖ ≤ 1 / γ_H ∧
      ∀ BStar : Matrix (Fin d) (Fin d) ℝ, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ BStar →
        ‖(hessianAvg B₀ H_seq t)⁻¹ - BStar⁻¹‖ ≤
          (1 / γ_H ^ 2) * ‖hessianAvg B₀ H_seq t - BStar‖ := by
  have hcore : (hessianAvg B₀ H_seq t).IsSymm ∧
      γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianAvg B₀ H_seq t ∧
      hessianAvg B₀ H_seq t ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    cases t with
    | zero => exact ⟨hB₀s, hB₀.1, hB₀.2⟩
    | succ k =>
      refine ⟨by rw [hessianAvg_succ, Matrix.IsSymm, transpose_smul, transpose_sum]
                 exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (hH i).1.eq),
              by rw [Matrix.le_iff, hessianAvg_sub_const]
                 exact (posSemidef_finset_sum _ _ fun i _ ↦
                   Matrix.le_iff.mp (hH i).2.1).smul (by positivity),
              by rw [Matrix.le_iff, ← neg_sub, hessianAvg_sub_const, ← smul_neg,
                   ← Finset.sum_neg_distrib]; simp_rw [neg_sub]
                 exact (posSemidef_finset_sum _ _ fun i _ ↦
                   Matrix.le_iff.mp (hH i).2.2).smul (by positivity)⟩
  rcases hcore with ⟨hsymm, hlo, hhi⟩; have hpd := posDef_of_smul_one_le hγ hlo
  exact ⟨hsymm, hlo, hhi, hpd, hpd.isUnit,
    norm_le_of_posSemidef_of_le_smul_one (hγ.le.trans hγΥ) hpd.posSemidef hhi,
    norm_inv_le_of_smul_one_le hγ hlo, fun _ hBStar ↦ norm_inv_sub_inv_le hγ hlo hBStar⟩

/-- **Hessian average error decomposition (`\eqref{equ:42}`, `appendix.tex:535`)** for `t ≥ 1`. -/
theorem hessianAvg_sub_decomp (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    hessianAvg B₀ H_seq t - H xStar =
      ((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_seq i - H (x i)) +
        ((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H (x i) - H xStar) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [hessianAvg_sub_const, ← smul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by abel)

/-- **Norm bound for `hessianAvg` error (`\eqref{equ:42}`, `appendix.tex:537`)** for `t ≥ 1`. -/
theorem norm_hessianAvg_sub_le (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (H_seq : ℕ → Matrix (Fin d) (Fin d) ℝ) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d))
    {Υ_L : ℝ} (hLip : ∀ y, ‖H y - H xStar‖ ≤ Υ_L * ‖y - xStar‖) {t : ℕ} (ht : 1 ≤ t) :
    ‖hessianAvg B₀ H_seq t - H xStar‖ ≤
      ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_seq i - H (x i))‖ +
        (Υ_L / (t : ℝ)) * ∑ i ∈ Finset.range t, ‖x i - xStar‖ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  rw [hessianAvg_sub_decomp B₀ H_seq H x xStar ht]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))]
  exact ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hLip (x i))) (by positivity)).trans_eq <| by
    rw [← Finset.mul_sum]; ring)

end HessianAveraging

/-! ### 3. Deterministic Sketch-Law Parameters, Measurability, and Independence Fubini -/

section SketchLawAndFubini

variable {d s : ℕ}

/-- Symmetric part $\tfrac{1}{2}(Z + Z^\top)$ of a square real matrix. -/
noncomputable def matrixSymmPart (Z : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 : ℝ) / 2) • (Z + Zᵀ)

/-- `matrixSymmPart Z` is always symmetric. -/
theorem isSymm_matrixSymmPart (Z : Matrix (Fin d) (Fin d) ℝ) : (matrixSymmPart Z).IsSymm := by
  rw [Matrix.IsSymm, matrixSymmPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- When `Z` is symmetric, `matrixSymmPart Z = Z`. -/
theorem matrixSymmPart_eq_self {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsSymm) :
    matrixSymmPart Z = Z := by rw [matrixSymmPart, hZ.eq, ← two_smul ℝ Z, smul_smul]; norm_num

/-- Deterministic Borel lower spectral parameter $\mu(B)$ for sketching law `μ_S`. -/
noncomputable def sketchParamMu (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  paramMu (matrixSymmPart (expectedSketchProj μ_S B id)) (isSymm_matrixSymmPart _)

/-- Deterministic Borel upper spectral parameter $\nu(B)$ for sketching law `μ_S`. -/
noncomputable def sketchParamNu (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  paramNu (expectedSketchProj μ_S B id) (expectedSketchSecondMoment μ_S B id)

/-- Deterministic Borel Nesterov momentum parameter $\gamma(B)$ for sketching law `μ_S`. -/
noncomputable def sketchParamGamma (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (B : Matrix (Fin d) (Fin d) ℝ) : ℝ := paramGamma (sketchParamMu μ_S B) (sketchParamNu μ_S B)

/-- Deterministic Borel Nesterov stepsize parameter $\alpha(B)$ for sketching law `μ_S`. -/
noncomputable def sketchParamAlpha (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (B : Matrix (Fin d) (Fin d) ℝ) : ℝ := paramAlpha (sketchParamMu μ_S B) (sketchParamNu μ_S B)

/-- Deterministic Borel Nesterov momentum parameter $\beta(B)$ for sketching law `μ_S`. -/
noncomputable def sketchParamBeta (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (B : Matrix (Fin d) (Fin d) ℝ) : ℝ := paramBeta (sketchParamMu μ_S B) (sketchParamNu μ_S B)

/-- Deterministic Borel expected marginal operator $K(B) = \mathbb{E}[\tilde{K}]$ for `τ` steps. -/
noncomputable def sketchExpectedMarginalOp (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    (τ : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  expectedMarginalOp (sketchParamAlpha μ_S B) (sketchParamBeta μ_S B)
    (sketchParamGamma μ_S B) (expectedSketchProj μ_S B id) τ

/-- Random marginal sketching operator $\tilde{K}_t$ as a function of `B` and `S_tuple`. -/
noncomputable def sketchMarginalOpOfTuple (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (B : Matrix (Fin d) (Fin d) ℝ) (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  sketchMarginalOp (sketchParamAlpha μ_S B) (sketchParamBeta μ_S B) (sketchParamGamma μ_S B)
    (fun j ↦ if h : j < τ then sketchProj B (S_tuple ⟨j, h⟩) else 0) τ

/-- **Online Newton sketched search direction**
$\mathbf{z}_{t,\tau} = \texttt{NASketch}(B_t, -g_t; \alpha_t, \beta_t, \gamma_t, \tau)$
(`main.tex:260`), viewed in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def onlineNewtonDir (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (τ : ℕ)
    (B : Matrix (Fin d) (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d))
    (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (naSketch B g.ofLp (sketchParamAlpha μ_S B) (sketchParamBeta μ_S B)
    (sketchParamGamma μ_S B) (fun j ↦ if h : j < τ then S_tuple ⟨j, h⟩ else 0) τ)

private lemma measurable_comp_fun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f (g x)) := by simpa only [Function.comp_def] using hf.comp hg

private lemma measurable_comp₂ {α β₁ β₂ γ : Type*} [MeasurableSpace α] [MeasurableSpace β₁]
    [MeasurableSpace β₂] [MeasurableSpace γ] {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : Measurable (Function.uncurry f)) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable (fun x ↦ f (g₁ x) (g₂ x)) := by
  simpa only [Function.comp_def, Function.uncurry] using hf.comp (hg₁.prodMk hg₂)

private lemma measurable_matrix_mul {X : Type*} [MeasurableSpace X] {l m n : ℕ}
    {f : X → Matrix (Fin l) (Fin m) ℝ} {g : X → Matrix (Fin m) (Fin n) ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x * g x) :=
  measurable_comp₂ (f := HMul.hMul) (continuous_fst.matrix_mul continuous_snd).measurable hf hg

private lemma measurable_matrix_sub_fin {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {f g : X → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x - g x) :=
  measurable_comp₂ (f := HSub.hSub) (continuous_fst.sub continuous_snd).measurable hf hg

private lemma measurable_matrix_transpose {m n : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
  (show Continuous (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) from
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp
      (continuous_apply j)).measurable

private lemma integral_isSymm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → Matrix (Fin d) (Fin d) ℝ} (hInt : Integrable F μ) (hs : ∀ x, (F x).IsSymm) :
    (∫ x, F x ∂μ).IsSymm := by
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  change trCLM (∫ x, F x ∂μ) = ∫ x, F x ∂μ
  rw [← trCLM.integral_comp_comm hInt]; congr 1; funext x; exact (hs x).eq

private lemma integral_posSemidef {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → Matrix (Fin d) (Fin d) ℝ} (hInt : Integrable F μ) (hP : ∀ x, (F x).PosSemidef) :
    (∫ x, F x ∂μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (integral_isSymm hInt fun x ↦ (hP x).isHermitian.isSymm)) fun c ↦ ?_
  let qCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ dotProduct c (M *ᵥ c),
      map_add' := fun _ _ ↦ by rw [add_mulVec, dotProduct_add],
      map_smul' := fun _ _ ↦ by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
  rw [star_trivial]; change 0 ≤ qCLM (∫ x, F x ∂μ); rw [← qCLM.integral_comp_comm hInt]
  exact integral_nonneg fun x ↦ by
    simpa [star_trivial, qCLM] using (hP x).dotProduct_mulVec_nonneg c

private lemma integral_le_integral_loewner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → Matrix (Fin d) (Fin d) ℝ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hle : ∀ x, F x ≤ G x) : ∫ x, F x ∂μ ≤ ∫ x, G x ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hG hF]
  exact integral_posSemidef (hG.sub hF) fun x ↦ Matrix.le_iff.mp (hle x)

variable {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}

/-- `expectedSketchProj μ_S B id` is symmetric whenever `B` is symmetric. -/
theorem isSymm_expectedSketchProj [IsFiniteMeasure μ_S] {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) : (expectedSketchProj μ_S B id).IsSymm :=
  integral_isSymm (integrable_sketchProj (μ := μ_S) hB aestronglyMeasurable_id)
    (isSymm_sketchProj hB)

/-- When `B` is symmetric, `sketchParamMu μ_S B = paramMu (expectedSketchProj μ_S B id) _`. -/
theorem sketchParamMu_eq_paramMu [IsFiniteMeasure μ_S] {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) :
    sketchParamMu μ_S B = paramMu (expectedSketchProj μ_S B id) (isSymm_expectedSketchProj hB) := by
  simp only [sketchParamMu, paramMu_def, matrixSymmPart_eq_self (isSymm_expectedSketchProj hB)]

/-- Spectral, Loewner, and parameter range bounds for `expectedSketchProj`,
`expectedSketchSecondMoment`, `sketchParamMu`, `sketchParamNu`, `sketchParamAlpha`,
`sketchParamBeta`, and `sketchParamGamma` under `γ_S • 1 ≤ Z`. -/
theorem expectedSketchProj_and_param_bounds [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ_lo : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B id) :
    let Z := expectedSketchProj μ_S B id
    let A := expectedSketchSecondMoment μ_S B id
    Z.IsSymm ∧ 0 ≤ Z ∧ Z ≤ 1 ∧ Z.PosDef ∧ A.PosSemidef ∧ Z ≤ A ∧
      (∀ _ : Nonempty (Fin d),
        γ_S ≤ sketchParamMu μ_S B ∧ sketchParamMu μ_S B ≤ 1 ∧
        1 ≤ sketchParamNu μ_S B ∧ sketchParamNu μ_S B ≤ (sketchParamMu μ_S B)⁻¹ ∧
        0 < sketchParamAlpha μ_S B ∧ sketchParamAlpha μ_S B < 1 ∧
        0 ≤ sketchParamBeta μ_S B ∧ sketchParamBeta μ_S B < 1 ∧
        1 ≤ sketchParamGamma μ_S B ∧ sketchParamGamma μ_S B ≤ 1 / Real.sqrt γ_S) := by
  intro Z A
  have hZs : Z.IsSymm := isSymm_expectedSketchProj (μ_S := μ_S) hB
  have hZpd : Z.PosDef := posDef_of_smul_one_le hγS hZ_lo
  have hIntP : Integrable (fun S : Matrix (Fin d) (Fin s) ℝ ↦ sketchProj B S) μ_S :=
    integrable_sketchProj hB aestronglyMeasurable_id
  have hZ1 : Z ≤ 1 := by
    change (∫ S, sketchProj B S ∂μ_S) ≤ 1
    simpa [integral_const, probReal_univ] using integral_le_integral_loewner hIntP
      (integrable_const (1 : Matrix (Fin d) (Fin d) ℝ)) (sketchProj_le_one hB)
  have hIntA : Integrable (fun S : Matrix (Fin d) (Fin s) ℝ ↦
      sketchProj B S * Z⁻¹ * sketchProj B S) μ_S :=
    Integrable.of_bound (measurable_matrix_mul (measurable_matrix_mul
      (measurable_sketchProj B) measurable_const) (measurable_sketchProj B)).aestronglyMeasurable
      ‖Z⁻¹‖ (Eventually.of_forall fun S ↦ by
        have h1 := norm_sketchProj_le_one hB S
        have h2 : ‖sketchProj B S * Z⁻¹‖ ≤ ‖Z⁻¹‖ :=
          (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Z⁻¹])
        exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (sketchProj B S * Z⁻¹)]))
  have hApd : A.PosSemidef := integral_posSemidef hIntA fun S ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial, transpose_sketchProj hB S] using
      hZpd.inv.posSemidef.mul_mul_conjTranspose_same (sketchProj B S)
  have hZA : Z ≤ A := by
    have h1 : Integrable (fun S ↦ sketchProj B S * Z⁻¹ * sketchProj B S - sketchProj B S) μ_S :=
      hIntA.sub hIntP
    have h2 : Integrable (fun S ↦ sketchProj B S * Z⁻¹ * sketchProj B S - sketchProj B S -
        sketchProj B S) μ_S := h1.sub hIntP
    have hpsd := integral_posSemidef (F := fun S ↦ sketchProj B S * Z⁻¹ * sketchProj B S -
        sketchProj B S - sketchProj B S + Z) (h2.add (integrable_const Z)) fun S ↦ by
      rw [← sub_mul_inv_mul_sub_eq (P := sketchProj B S) hZpd.isUnit]
      simpa [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_sketchProj hB S,
        hZs.eq] using hZpd.inv.posSemidef.mul_mul_conjTranspose_same (sketchProj B S - Z)
    rw [integral_add h2 (integrable_const Z), integral_sub h1 hIntP, integral_sub hIntA hIntP,
      integral_const, probReal_univ, one_smul] at hpsd
    rw [Matrix.le_iff]; convert hpsd using 1; change A - Z = A - Z - Z + Z; abel
  refine ⟨hZs, by rw [Matrix.le_iff, sub_zero]; exact hZpd.posSemidef, hZ1, hZpd, hApd, hZA, ?_⟩
  intro _; have hmu_ge := le_paramMu_of_smul_one_le hZs hZ_lo
  have hmu_le := paramMu_le_one hZs hZ1; have hmu_pos : 0 < paramMu Z hZs := hγS.trans_le hmu_ge
  have hsand := one_le_paramNu_and_le_inv_paramMu hZpd hApd hZA (by
    change (∫ S, sketchProj B S * Z⁻¹ * sketchProj B S ∂μ_S) ≤
      (paramMu Z hZs)⁻¹ • (∫ S, sketchProj B S ∂μ_S)
    rw [← integral_smul]
    exact integral_le_integral_loewner hIntA (hIntP.smul (paramMu Z hZs)⁻¹) fun S ↦
      proj_mul_inv_mul_proj_le_inv_paramMu_smul hZpd (isSymm_sketchProj hB S)
        (sketchProj_mul_sketchProj hB S))
  have hα := paramAlpha_bounds hmu_pos (zero_lt_one.trans_le hsand.1)
  have hβ := paramBeta_bounds hmu_pos (hmu_le.trans hsand.1)
  have hγb := paramGamma_bounds hγS hmu_ge hsand.1 (by
    have hmul := mul_le_mul_of_nonneg_left hsand.2.1 hmu_pos.le
    rwa [mul_inv_cancel₀ hmu_pos.ne'] at hmul)
  simp only [sketchParamAlpha, sketchParamBeta, sketchParamGamma, sketchParamNu,
    sketchParamMu_eq_paramMu hB]
  exact ⟨hmu_ge, hmu_le, hsand.1, hsand.2.1, hα.1, hα.2, hβ.1, hβ.2, hγb.1, hγb.2.1.trans hγb.2.2⟩

/-! #### Measurability of deterministic sketch-law maps -/

private lemma measurable_matrix_inv :
    Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  rw [show (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
      fun M ↦ M.det⁻¹ • M.adjugate by ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      by_cases h : r = j
      · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne h]; fun_prop
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul hadj.measurable

private lemma measurable_sketchProj_uncurry :
    Measurable (Function.uncurry (sketchProj : Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin s) ℝ → Matrix (Fin d) (Fin d) ℝ)) := by
  have htr := measurable_comp_fun (f := Matrix.transpose) measurable_matrix_transpose
    (measurable_snd (α := Matrix (Fin d) (Fin d) ℝ) (β := Matrix (Fin d) (Fin s) ℝ))
  have hpinv := measurable_comp_fun measurable_pinv (measurable_matrix_mul
    (measurable_matrix_mul htr (continuous_fst.pow 2).measurable) measurable_snd)
  exact measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_mul measurable_fst measurable_snd) hpinv) htr) measurable_fst

/-- Borel measurability of `B ↦ expectedSketchProj μ_S B id`. -/
theorem measurable_expectedSketchProj_id (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S] :
    Measurable (fun B : Matrix (Fin d) (Fin d) ℝ ↦ expectedSketchProj μ_S B id) :=
  (measurable_sketchProj_uncurry.stronglyMeasurable.integral_prod_right).measurable

/-- Borel measurability of `B ↦ expectedSketchSecondMoment μ_S B id`. -/
theorem measurable_expectedSketchSecondMoment_id (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    [SFinite μ_S] :
    Measurable (fun B : Matrix (Fin d) (Fin d) ℝ ↦ expectedSketchSecondMoment μ_S B id) := by
  have hZinv : Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin s) ℝ ↦
      (expectedSketchProj μ_S p.1 id)⁻¹) := measurable_comp_fun measurable_matrix_inv
    (measurable_comp_fun (f := fun B ↦ expectedSketchProj μ_S B id)
      (measurable_expectedSketchProj_id μ_S) measurable_fst)
  exact ((measurable_matrix_mul (measurable_matrix_mul measurable_sketchProj_uncurry hZinv)
    measurable_sketchProj_uncurry).stronglyMeasurable.integral_prod_right).measurable

/-- Borel measurability of `sketchParamMu μ_S`. -/
theorem measurable_sketchParamMu (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S] :
    Measurable (sketchParamMu μ_S) := by
  have hcont : Continuous (fun Z : Matrix (Fin d) (Fin d) ℝ ↦
      paramMu (matrixSymmPart Z) (isSymm_matrixSymmPart Z)) := by
    refine Metric.continuous_iff.mpr fun Z ε hε ↦ ⟨ε, hε, fun Z' hZ' ↦ ?_⟩
    rw [Real.dist_eq, paramMu_def, paramMu_def]
    have hlip : ‖matrixSymmPart Z' - matrixSymmPart Z‖ ≤ ‖Z' - Z‖ := by
      rw [show matrixSymmPart Z' - matrixSymmPart Z = ((1 : ℝ) / 2) • ((Z' - Z) + (Z' - Z)ᵀ) by
        simp only [matrixSymmPart, transpose_sub, smul_add, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htr : ‖(Z' - Z)ᵀ‖ = ‖Z' - Z‖ := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose (Z' - Z)
      linarith [norm_add_le (Z' - Z) (Z' - Z)ᵀ]
    exact ((abs_minEigenvalue_sub_le_norm _ _).trans hlip).trans_lt
      (by simpa [dist_eq_norm] using hZ')
  exact hcont.measurable.comp (measurable_expectedSketchProj_id μ_S)

/-- Borel measurability of `sketchParamNu μ_S`. -/
theorem measurable_sketchParamNu (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S] :
    Measurable (sketchParamNu μ_S) := by
  have hsqrt := measurable_comp_fun measurable_matrix_inv
    (measurable_comp_fun measurable_cfc_sqrt (measurable_expectedSketchProj_id μ_S))
  exact (measurable_matrix_mul
    (measurable_matrix_mul hsqrt (measurable_expectedSketchSecondMoment_id μ_S)) hsqrt).norm

/-- Borel measurability of `sketchParamGamma μ_S`. -/
theorem measurable_sketchParamGamma (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S] :
    Measurable (sketchParamGamma μ_S) :=
  measurable_const.div ((measurable_sketchParamMu μ_S).mul (measurable_sketchParamNu μ_S)).sqrt

/-- Borel measurability of `sketchParamAlpha μ_S`. -/
theorem measurable_sketchParamAlpha (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S] :
    Measurable (sketchParamAlpha μ_S) := measurable_const.div
  (measurable_const.add ((measurable_sketchParamGamma μ_S).mul (measurable_sketchParamNu μ_S)))

/-- Borel measurability of `sketchParamBeta μ_S`. -/
theorem measurable_sketchParamBeta (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S] :
    Measurable (sketchParamBeta μ_S) :=
  measurable_const.sub ((measurable_sketchParamMu μ_S).div (measurable_sketchParamNu μ_S)).sqrt

private lemma measurable_sketchBlockStep_apply {X : Type*} [MeasurableSpace X]
    {α β γ : X → ℝ} {Z : X → Matrix (Fin d) (Fin d) ℝ}
    (hα : Measurable α) (hβ : Measurable β) (hγ : Measurable γ) (hZ : Measurable Z) :
    Measurable (fun x : X ↦ sketchBlockStep (α x) (β x) (γ x) (Z x)) := by
  have hcont : Continuous (fun p : ((ℝ × ℝ) × ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      sketchBlockStep p.1.1.1 p.1.1.2 p.1.2 p.2) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      cases i <;> cases j <;> simp only [sketchBlockStep_def, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul] <;> fun_prop
  exact measurable_comp₂ (f := fun p : (ℝ × ℝ) × ℝ ↦ sketchBlockStep p.1.1 p.1.2 p.2)
    hcont.measurable ((hα.prodMk hβ).prodMk hγ) hZ

private lemma measurable_toBlocks_sum :
    Measurable (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦ M.toBlocks₁₁ + M.toBlocks₁₂) :=
  (show Continuous (fun M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ ↦
      M.toBlocks₁₁ + M.toBlocks₁₂) from continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.add_apply, toBlocks₁₁, toBlocks₁₂, of_apply]; fun_prop).measurable

private lemma measurable_sketchBlockProd_general {X : Type*} [MeasurableSpace X]
    {α β γ : X → ℝ} {Z_seq : ℕ → X → Matrix (Fin d) (Fin d) ℝ} (hα : Measurable α)
    (hβ : Measurable β) (hγ : Measurable γ) (hZ : ∀ j, Measurable (Z_seq j)) (k : ℕ) :
    Measurable (fun x : X ↦ sketchBlockProd (α x) (β x) (γ x) (fun j ↦ Z_seq j x) k) := by
  induction k with
  | zero => simp_rw [sketchBlockProd_zero]; exact measurable_const
  | succ m ih =>
    simp_rw [sketchBlockProd_succ]
    exact measurable_comp₂ (f := HMul.hMul) (continuous_fst.matrix_mul continuous_snd).measurable
      (measurable_sketchBlockStep_apply hα hβ hγ (hZ m)) ih

/-- Borel measurability of `sketchExpectedMarginalOp μ_S τ`. -/
theorem measurable_sketchExpectedMarginalOp (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    [SFinite μ_S] (τ : ℕ) : Measurable (sketchExpectedMarginalOp μ_S τ) :=
  measurable_toBlocks_sum.comp <| (continuous_pow τ).measurable.comp <|
    measurable_sketchBlockStep_apply (measurable_sketchParamAlpha μ_S)
      (measurable_sketchParamBeta μ_S) (measurable_sketchParamGamma μ_S)
      (measurable_expectedSketchProj_id μ_S)

/-- Joint Borel measurability of `Function.uncurry (sketchMarginalOpOfTuple μ_S τ)`. -/
theorem measurable_sketchMarginalOpOfTuple (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ))
    [SFinite μ_S] (τ : ℕ) : Measurable (Function.uncurry (sketchMarginalOpOfTuple μ_S τ)) := by
  change Measurable ((fun M ↦ M.toBlocks₁₁ + M.toBlocks₁₂) ∘
    fun p : Matrix (Fin d) (Fin d) ℝ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦ sketchBlockProd
      (sketchParamAlpha μ_S p.1) (sketchParamBeta μ_S p.1) (sketchParamGamma μ_S p.1)
      (fun j ↦ if h : j < τ then sketchProj p.1 (p.2 ⟨j, h⟩) else 0) τ)
  exact measurable_toBlocks_sum.comp <| measurable_sketchBlockProd_general
    ((measurable_sketchParamAlpha μ_S).comp measurable_fst)
    ((measurable_sketchParamBeta μ_S).comp measurable_fst)
    ((measurable_sketchParamGamma μ_S).comp measurable_fst) (fun j ↦ by
      by_cases hj : j < τ
      · simp only [hj, ↓reduceDIte]
        exact measurable_comp₂ measurable_sketchProj_uncurry measurable_fst
          (measurable_comp_fun (measurable_pi_apply (⟨j, hj⟩ : Fin τ)) measurable_snd)
      · simp only [hj, ↓reduceDIte]; exact measurable_const) τ

private lemma measurable_mulVec {X : Type*} [MeasurableSpace X] {m n : ℕ}
    {M : X → Matrix (Fin m) (Fin n) ℝ} {v : X → Fin n → ℝ}
    (hM : Measurable M) (hv : Measurable v) : Measurable (fun x ↦ M x *ᵥ v x) :=
  measurable_comp₂ (f := Matrix.mulVec) (show Continuous (fun q : Matrix (Fin m) (Fin n) ℝ ×
    (Fin n → ℝ) ↦ q.1 *ᵥ q.2) from continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop).measurable hM hv

/-- Joint Borel measurability of `((B, g), S_tuple) ↦ onlineNewtonDir μ_S τ B g S_tuple`. -/
theorem measurable_onlineNewtonDir (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) [SFinite μ_S]
    (τ : ℕ) :
    Measurable (fun p : (Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) ×
        (Fin τ → Matrix (Fin d) (Fin s) ℝ) ↦ onlineNewtonDir μ_S τ p.1.1 p.1.2 p.2) := by
  let P := (Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d)) ×
    (Fin τ → Matrix (Fin d) (Fin s) ℝ)
  have hB : Measurable (fun p : P ↦ p.1.1) := measurable_fst.fst
  have hg : Measurable (fun p : P ↦ p.1.2.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_fst.snd : Measurable fun p : P ↦ p.1.2)
  have hstep : ∀ k : ℕ, Measurable (fun p : P ↦
      naSketchState p.1.1 p.1.2.ofLp (sketchParamAlpha μ_S p.1.1) (sketchParamBeta μ_S p.1.1)
        (sketchParamGamma μ_S p.1.1) (fun j ↦ if h : j < τ then p.2 ⟨j, h⟩ else 0) (0, 0) k) := by
    intro k; induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hα := (measurable_sketchParamAlpha μ_S).comp hB
      have hβ := (measurable_sketchParamBeta μ_S).comp hB
      have hSk : Measurable (fun p : P ↦ if h : k < τ then p.2 ⟨k, h⟩ else 0) := by
        by_cases hk : k < τ
        · simp only [hk, ↓reduceDIte]
          exact measurable_comp_fun (measurable_pi_apply (⟨k, hk⟩ : Fin τ)) measurable_snd
        · simp only [hk, ↓reduceDIte]; exact measurable_const
      have hy := (((measurable_const (a := (1 : ℝ))).sub hα).smul ih.fst).add (hα.smul ih.snd)
      have htr := measurable_comp_fun measurable_matrix_transpose hSk
      have hω := measurable_mulVec (measurable_matrix_mul (measurable_matrix_mul
        (measurable_matrix_mul hB hSk) (measurable_comp_fun measurable_pinv
          (measurable_matrix_mul (measurable_matrix_mul htr
            ((continuous_fst.fst.pow 2).measurable (α := P))) hSk))) htr)
        ((measurable_mulVec hB hy).add hg)
      exact (hy.sub hω).prodMk (((hβ.smul ih.snd).add
        (((measurable_const (a := (1 : ℝ))).sub hβ).smul hy)).sub
        (((measurable_sketchParamGamma μ_S).comp hB).smul hω))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (hstep τ).fst

/-! #### Uniform Operator Norm Bounds and Product-Measure Expectation -/

private lemma norm_fromBlocks_le (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  set w₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  set w₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have hw_sq : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, w₁, w₂]; rfl
  have hw₁ : ‖w₁‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
  have hw₂ : ‖w₂‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
  have hrow : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      ‖X.toEuclideanLin w₁ + Y.toEuclideanLin w₂‖ ≤ (‖X‖ + ‖Y‖) * ‖w‖ := fun X Y ↦
    (norm_add_le _ _).trans <| (add_le_add (X.l2_opNorm_mulVec w₁) (Y.l2_opNorm_mulVec w₂)).trans <|
      by nlinarith [norm_nonneg X, norm_nonneg Y]
  set u₁ := A.toEuclideanLin w₁ + B.toEuclideanLin w₂
  set u₂ := C.toEuclideanLin w₁ + D.toEuclideanLin w₂
  have hle_sum : ‖(Matrix.fromBlocks A B C D).toEuclideanLin w‖ ≤ ‖u₁‖ + ‖u₂‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      have hval : ((Matrix.fromBlocks A B C D).toEuclideanLin w).ofLp =
          Sum.elim u₁.ofLp u₂.ofLp := by
        change Matrix.fromBlocks A B C D *ᵥ w.ofLp = _
        rw [show w.ofLp = Sum.elim w₁.ofLp w₂.ofLp by ext (i | i) <;> rfl, fromBlocks_mulVec]; rfl
      have hsq : ‖(Matrix.fromBlocks A B C D).toEuclideanLin w‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, hval, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr]
      nlinarith [norm_nonneg u₁, norm_nonneg u₂]
  change ‖(Matrix.fromBlocks A B C D).toEuclideanLin w‖ ≤ _; linarith [hrow A B, hrow C D]

private lemma norm_toBlocks₁₁_add_toBlocks₁₂_le (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    ‖M.toBlocks₁₁ + M.toBlocks₁₂‖ ≤ Real.sqrt 2 * ‖M‖ := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w : EuclideanSpace ℝ (Fin d ⊕ Fin d) := WithLp.toLp 2 (Sum.elim v.ofLp v.ofLp)
  have hw_norm : ‖w‖ = Real.sqrt 2 * ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr]
    ring
  have hinl : ‖(M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin v‖ ≤ ‖M.toEuclideanLin w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp_rw [show ∀ i : Fin d, ((M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin v) i =
          (M.toEuclideanLin w) (Sum.inl i) from
        fun i ↦ (congrFun (mulVec_sum_elim_same_inl M v.ofLp) i).symm]
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
        fun x _ ↦ sq_nonneg ((M.toEuclideanLin w) (Sum.inr x))]
  change ‖(M.toBlocks₁₁ + M.toBlocks₁₂).toEuclideanLin v‖ ≤ _
  exact hinl.trans ((M.l2_opNorm_mulVec w).trans (by rw [hw_norm]; linarith))

private lemma norm_sketchBlockStep_le_general (α β γ : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    ‖sketchBlockStep α β γ Z‖ ≤ (|1 - α| + |α|) * ‖1 - Z‖ +
      (|(1 - α) * (1 - β)| + |β + α * (1 - β)|) * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ +
      (|(1 - α) * γ| + |α * γ|) * ‖Z‖ := by
  rw [sketchBlockStep_def]; refine (norm_fromBlocks_le _ _ _ _).trans ?_
  have h1 : ‖(1 - α) • ((1 : Matrix (Fin d) (Fin d) ℝ) - Z)‖ = |1 - α| * ‖1 - Z‖ := by
    simp only [norm_smul, Real.norm_eq_abs]
  have h2 : ‖α • ((1 : Matrix (Fin d) (Fin d) ℝ) - Z)‖ = |α| * ‖1 - Z‖ := by
    simp only [norm_smul, Real.norm_eq_abs]
  have h3 : ‖(1 - α) • ((1 - β) • (1 : Matrix (Fin d) (Fin d) ℝ) - γ • Z)‖ ≤
      |(1 - α) * (1 - β)| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + |(1 - α) * γ| * ‖Z‖ := by
    rw [smul_sub, smul_smul, smul_smul]; refine (norm_sub_le _ _).trans_eq ?_
    simp only [norm_smul, Real.norm_eq_abs]
  have h4 : ‖(β + α * (1 - β)) • (1 : Matrix (Fin d) (Fin d) ℝ) - (α * γ) • Z‖ ≤
      |β + α * (1 - β)| * ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + |α * γ| * ‖Z‖ := by
    refine (norm_sub_le _ _).trans_eq ?_; simp only [norm_smul, Real.norm_eq_abs]
  linarith

private lemma norm_one_matrix_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖(1 : Matrix ι ι ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖; simp

private lemma norm_sketchBlockProd_le_pow {α β γ C : ℝ} {Z_seq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {k : ℕ} (hC : ∀ j < k, ‖sketchBlockStep α β γ (Z_seq j)‖ ≤ C) :
    ‖sketchBlockProd α β γ Z_seq k‖ ≤ max C 1 ^ k := by
  induction k with
  | zero => rw [sketchBlockProd_zero, pow_zero]; exact norm_one_matrix_le_one
  | succ m ih =>
    rw [sketchBlockProd_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul ((hC m (Nat.lt_succ_self m)).trans (le_max_left C 1))
      (ih fun j hj ↦ hC j (Nat.lt_succ_of_lt hj)) (norm_nonneg _) (by positivity))

/-- **Uniform operator norm bound (`\eqref{equ:uniform_bound_tK}`, `appendix.tex:494–505`)**:
`‖sketchMarginalOpOfTuple μ_S τ B S_tuple‖ ≤ √2 * (2 + 1 / √γ_S) ^ τ`. -/
theorem norm_sketchMarginalOpOfTuple_le [IsProbabilityMeasure μ_S] {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ_lo : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B id)
    (τ : ℕ) (S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ) :
    ‖sketchMarginalOpOfTuple μ_S τ B S_tuple‖ ≤ Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [show sketchMarginalOpOfTuple μ_S τ B S_tuple = 0 from Subsingleton.elim _ _, norm_zero]
    positivity
  rcases (expectedSketchProj_and_param_bounds hB hγS hZ_lo).2.2.2.2.2.2 ⟨⟨0, hd_pos⟩⟩ with
    ⟨_, _, _, _, hα0, hα1, hβ0, hβ1, hγ1, hγ_hi⟩
  set α := sketchParamAlpha μ_S B; set β := sketchParamBeta μ_S B; set γ := sketchParamGamma μ_S B
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le; have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ1
  have hprod := norm_sketchBlockProd_le_pow (k := τ) (C := 2 + 1 / Real.sqrt γ_S)
    (Z_seq := fun j ↦ if h : j < τ then sketchProj B (S_tuple ⟨j, h⟩) else 0) (α := α) (β := β)
    (γ := γ) fun j hj ↦ by
      simp only [hj, ↓reduceDIte]; refine (norm_sketchBlockStep_le_general α β γ _).trans ?_
      rw [abs_of_nonneg h1α, abs_of_pos hα0, abs_of_nonneg (mul_nonneg h1α h1β),
        abs_of_nonneg (by nlinarith : 0 ≤ β + α * (1 - β)), abs_of_nonneg (mul_nonneg h1α hγ0),
        abs_of_nonneg (mul_nonneg hα0.le hγ0), show 1 - α + α = 1 by ring,
        show (1 - α) * (1 - β) + (β + α * (1 - β)) = 1 by ring,
        show (1 - α) * γ + α * γ = γ by ring]
      nlinarith [norm_one_matrix_le_one (ι := Fin d), norm_sketchProj_le_one hB (S_tuple ⟨j, hj⟩),
        norm_one_sub_sketchProj_le_one hB (S_tuple ⟨j, hj⟩)]
  rw [max_eq_left (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt γ_S by positivity])] at hprod
  rw [sketchMarginalOpOfTuple, sketchMarginalOp_def]
  exact (norm_toBlocks₁₁_add_toBlocks₁₂_le _).trans
    (mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _))

private lemma integral_sketchBlockStep_eq [IsProbabilityMeasure μ_S] {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) (α β γ : ℝ) :
    ∫ S, sketchBlockStep α β γ (sketchProj B S) ∂μ_S =
      sketchBlockStep α β γ (expectedSketchProj μ_S B id) := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ Matrix.fromBlocks (-(1 - α) • Z) (-α • Z)
          (-((1 - α) * γ) • Z) (-(α * γ) • Z)
        map_add' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp
        map_smul' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp <;> ring }
  set C₀ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks ((1 - α) • 1) (α • 1) (((1 - α) * (1 - β)) • 1) ((β + α * (1 - β)) • 1)
  have hIntP : Integrable (fun S : Matrix (Fin d) (Fin s) ℝ ↦ sketchProj B S) μ_S :=
    integrable_sketchProj (μ := μ_S) hB aestronglyMeasurable_id
  simp_rw [show ∀ Z, sketchBlockStep α β γ Z = C₀ + L Z from fun Z ↦ by
    ext (i | i) (j | j) <;> simp [sketchBlockStep_def, C₀, L] <;> ring]
  rw [integral_add (integrable_const C₀) (L.integrable_comp hIntP), integral_const, probReal_univ,
    one_smul, L.integral_comp_comm hIntP]; rfl

private lemma sketchBlockProd_congr {α β γ : ℝ} {Z₁ Z₂ : ℕ → Matrix (Fin d) (Fin d) ℝ} {k : ℕ}
    (h : ∀ j < k, Z₁ j = Z₂ j) : sketchBlockProd α β γ Z₁ k = sketchBlockProd α β γ Z₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sketchBlockProd_succ, sketchBlockProd_succ, h m (Nat.lt_succ_self m),
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

private lemma integrable_sketchBlockProd_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B : Matrix (Fin d) (Fin d) ℝ} {α β γ C : ℝ} {k : ℕ}
    {S_seq : ℕ → X → Matrix (Fin d) (Fin s) ℝ}
    (hC : ∀ S : Matrix (Fin d) (Fin s) ℝ, ‖sketchBlockStep α β γ (sketchProj B S)‖ ≤ C)
    (hS : ∀ j < k, Measurable (S_seq j)) : Integrable (fun x ↦ sketchBlockProd α β γ
      (fun j ↦ if j < k then sketchProj B (S_seq j x) else 0) k) μ :=
  Integrable.of_bound (measurable_sketchBlockProd_general measurable_const measurable_const
    measurable_const (fun j ↦ by
      by_cases hj : j < k
      · simp only [hj, ↓reduceIte]; exact measurable_comp_fun (measurable_sketchProj B) (hS j hj)
      · simp only [hj, ↓reduceIte]; exact measurable_const) k).aestronglyMeasurable
    (max C 1 ^ k) (Eventually.of_forall fun _ ↦ norm_sketchBlockProd_le_pow fun j hj ↦ by
      simp only [hj, ↓reduceIte]; exact hC _)

/-- Under `Measure.pi (fun _ : Fin τ ↦ μ_S)`, the Bochner expectation of
`sketchMarginalOpOfTuple μ_S τ B` equals `sketchExpectedMarginalOp μ_S τ B`. -/
theorem integral_sketchMarginalOpOfTuple_pi [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (τ : ℕ) :
    ∫ S_tuple, sketchMarginalOpOfTuple μ_S τ B S_tuple ∂(Measure.pi fun _ : Fin τ ↦ μ_S) =
      sketchExpectedMarginalOp μ_S τ B := by
  set ν := Measure.pi fun _ : Fin τ ↦ μ_S
  set α := sketchParamAlpha μ_S B; set β := sketchParamBeta μ_S B; set γ := sketchParamGamma μ_S B
  set P_seq : (Fin τ → Matrix (Fin d) (Fin s) ℝ) → ℕ → Matrix (Fin d) (Fin d) ℝ :=
    fun S_tuple j ↦ if h : j < τ then sketchProj B (S_tuple ⟨j, h⟩) else 0
  set C : ℝ := (|1 - α| + |α|) + (|(1 - α) * (1 - β)| + |β + α * (1 - β)|) *
    ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + (|(1 - α) * γ| + |α * γ|)
  have hC : ∀ S : Matrix (Fin d) (Fin s) ℝ, ‖sketchBlockStep α β γ (sketchProj B S)‖ ≤ C := fun S ↦
    (norm_sketchBlockStep_le_general α β γ (sketchProj B S)).trans (by
      nlinarith [norm_one_sub_sketchProj_le_one hB S, norm_sketchProj_le_one hB S,
        abs_nonneg (1 - α), abs_nonneg α, abs_nonneg ((1 - α) * γ), abs_nonneg (α * γ)])
  have hprod : ∀ k ≤ τ, (∫ S_tuple, sketchBlockProd α β γ (P_seq S_tuple) k ∂ν) =
      (sketchBlockStep α β γ (expectedSketchProj μ_S B id)) ^ k := fun k hk ↦ by
    induction k with
    | zero => simp_rw [sketchBlockProd_zero]; rw [integral_const, probReal_univ, one_smul, pow_zero]
    | succ k ih =>
      have hk_lt : k < τ := hk; let idx : Fin τ := ⟨k, hk_lt⟩; let s_idx : Finset (Fin τ) := {idx}
      let pre : Finset (Fin τ) := Finset.univ.filter fun j : Fin τ ↦ j.1 < k
      let idx_mem : s_idx := ⟨idx, Finset.mem_singleton_self idx⟩
      let f_step (u : s_idx → Matrix (Fin d) (Fin s) ℝ) :=
        sketchBlockStep α β γ (sketchProj B (u idx_mem))
      let S_pre (j : ℕ) (u : pre → Matrix (Fin d) (Fin s) ℝ) : Matrix (Fin d) (Fin s) ℝ :=
        if h : j < k then u ⟨⟨j, lt_trans h hk_lt⟩, by simp [pre, h]⟩ else 0
      let f_prod (u : pre → Matrix (Fin d) (Fin s) ℝ) :=
        sketchBlockProd α β γ (fun j ↦ if j < k then sketchProj B (S_pre j u) else 0) k
      have hprod_eq : ∀ S_tuple, sketchBlockProd α β γ (P_seq S_tuple) k =
          f_prod (fun j : pre ↦ S_tuple j.1) := fun _ ↦ sketchBlockProd_congr fun j hj ↦ by
        simp only [P_seq, S_pre, hj, lt_trans hj hk_lt, ↓reduceDIte, ↓reduceIte]
      have hproj : ∀ t : Finset (Fin τ),
          Measurable (fun ω : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦ fun j : t ↦ ω j.1) :=
        fun _ ↦ Measurable.of_eval fun j ↦ measurable_pi_apply j.1
      have : IsProbabilityMeasure (ν.map fun ω (j : s_idx) ↦ ω j.1) :=
        (Measure.isProbabilityMeasure_map_iff (hproj s_idx).aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (ν.map fun ω (j : pre) ↦ ω j.1) :=
        (Measure.isProbabilityMeasure_map_iff (hproj pre).aemeasurable).mpr inferInstance
      have hInt_step : Integrable f_step (ν.map fun ω (j : s_idx) ↦ ω j.1) :=
        Integrable.of_bound (measurable_sketchBlockStep_apply measurable_const measurable_const
          measurable_const (measurable_comp_fun (measurable_sketchProj B)
            (measurable_pi_apply idx_mem))).aestronglyMeasurable
          C (Eventually.of_forall fun _ ↦ hC _)
      have hInt_prod : Integrable f_prod (ν.map fun ω (j : pre) ↦ ω j.1) :=
        integrable_sketchBlockProd_of_bound hC fun j hj ↦ by
          simp only [S_pre, hj, ↓reduceDIte]
          exact measurable_pi_apply (⟨⟨j, lt_trans hj hk_lt⟩, by simp [pre, hj]⟩ : pre)
      let mulCLM := ContinuousLinearMap.mul ℝ (Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
      have hsplit : (∫ S_tuple, sketchBlockProd α β γ (P_seq S_tuple) (k + 1) ∂ν) =
          (∫ S_tuple, sketchBlockStep α β γ (sketchProj B (S_tuple idx)) ∂ν) *
          (∫ S_tuple, sketchBlockProd α β γ (P_seq S_tuple) k ∂ν) := by
        rw [show (fun S_tuple ↦ sketchBlockProd α β γ (P_seq S_tuple) (k + 1)) = fun S_tuple ↦
            mulCLM (f_step (fun j : s_idx ↦ S_tuple j.1)) (f_prod (fun j : pre ↦ S_tuple j.1)) by
          funext S_tuple; simp only [sketchBlockProd_succ, P_seq, hk_lt, ↓reduceDIte, hprod_eq,
            mulCLM, ContinuousLinearMap.mul_apply', f_step, idx_mem, idx]]
        simpa only [mulCLM, ContinuousLinearMap.mul_apply', f_step, idx_mem, id_eq, ← hprod_eq]
          using ((iIndepFun_pi (μ := fun _ : Fin τ ↦ μ_S) (X := fun _ ↦ id)
            fun _ ↦ aemeasurable_id).indepFun_finset s_idx pre (by
              rw [Finset.disjoint_singleton_left, Finset.mem_filter]; simp [idx])
            fun i ↦ measurable_pi_apply i).integral_bilin_comp_comp (hproj s_idx).aemeasurable
              (hproj pre).aemeasurable hInt_step hInt_prod mulCLM
      have hsm : AEStronglyMeasurable
          (fun S : Matrix (Fin d) (Fin s) ℝ ↦ sketchBlockStep α β γ (sketchProj B S)) μ_S :=
        (measurable_sketchBlockStep_apply measurable_const measurable_const measurable_const
          (measurable_sketchProj B)).aestronglyMeasurable
      have hmarg : (∫ S_tuple, sketchBlockStep α β γ (sketchProj B (S_tuple idx)) ∂ν) =
          sketchBlockStep α β γ (expectedSketchProj μ_S B id) := by
        rw [← integral_sketchBlockStep_eq hB α β γ,
          ← (measurePreserving_eval (fun _ : Fin τ ↦ μ_S) idx).map_eq,
          integral_map (measurable_pi_apply idx).aemeasurable
            (by rwa [(measurePreserving_eval (fun _ : Fin τ ↦ μ_S) idx).map_eq])]
      rw [hsplit, hmarg, ih (Nat.le_of_succ_le hk), pow_succ']
  let projCLM : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.toBlocks₁₁ + M.toBlocks₁₂
        map_add' := fun _ _ ↦ by ext i j; simp [toBlocks₁₁, toBlocks₁₂]; ring
        map_smul' := fun _ _ ↦ by ext i j; simp [toBlocks₁₁, toBlocks₁₂]; ring }
  have hInt_all : Integrable (fun S_tuple ↦ sketchBlockProd α β γ (P_seq S_tuple) τ) ν :=
    (integrable_sketchBlockProd_of_bound (μ := ν) (k := τ)
      (S_seq := fun j S_tuple ↦ if h : j < τ then S_tuple ⟨j, h⟩ else 0) hC fun j hj ↦ by
        simp only [hj, ↓reduceDIte]; exact measurable_pi_apply (⟨j, hj⟩ : Fin τ)).congr
      (Eventually.of_forall fun _ ↦ sketchBlockProd_congr fun j hj ↦ by
        simp only [P_seq, hj, ↓reduceDIte, ↓reduceIte])
  change (∫ S_tuple, projCLM (sketchBlockProd α β γ (P_seq S_tuple) τ) ∂ν) = _
  rw [projCLM.integral_comp_comm hInt_all, hprod τ le_rfl]; rfl

/-- Uniform operator norm bound for `sketchExpectedMarginalOp μ_S τ B`:
`‖sketchExpectedMarginalOp μ_S τ B‖ ≤ √2 * (2 + 1 / √γ_S) ^ τ`. -/
theorem norm_sketchExpectedMarginalOp_le [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ_lo : γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S B id) (τ : ℕ) :
    ‖sketchExpectedMarginalOp μ_S τ B‖ ≤ Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ := by
  rw [← integral_sketchMarginalOpOfTuple_pi hB τ]
  have hbd := norm_sketchMarginalOpOfTuple_le hB hγS hZ_lo τ
  have hmeas_s := measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ)
    (measurable_const (a := B)) measurable_id
  simpa [integral_const, probReal_univ] using (norm_integral_le_integral_norm _).trans
    (integral_mono (Integrable.of_bound hmeas_s.aestronglyMeasurable _
      (Eventually.of_forall hbd)).norm
      (integrable_const (μ := Measure.pi fun _ : Fin τ ↦ μ_S) _) hbd)

/-! #### Master Independence-Fubini Conditional Expectation Theorem -/

private lemma map_prod_eq_of_indep {Ω W V : Type*} {m m0 : MeasurableSpace Ω}
    [MeasurableSpace W] [MeasurableSpace V] {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {w : Ω → W} (hw : Measurable[m] w) {v : Ω → V} (hv : Measurable[m0] v)
    (hindep : Indep (MeasurableSpace.comap v inferInstance) m P) :
    P.map (fun ω ↦ (w ω, v ω)) = (P.map w).prod (P.map v) :=
  (indepFun_iff_map_prod_eq_prod_map_map (hw.mono hm le_rfl).aemeasurable hv.aemeasurable).mp
    (indep_of_indep_of_le_right hindep (measurable_iff_comap_le.mp hw)).symm

/-- **Conditional expectation via independence and Fubini**: for `m ≤ m0`, `m`-measurable `u`,
`v` independent of `m`, and jointly strongly measurable `Φ` with `Φ (u ·) (v ·)` integrable,
`P[fun ω ↦ Φ (u ω) (v ω) | m] =ᵐ[P] fun ω ↦ ∫ y, Φ (u ω) y ∂(P.map v)`. -/
theorem condExp_comp_indep_eq_integral
    {Ω U V E : Type*} {m m0 : MeasurableSpace Ω} [MeasurableSpace U] [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure[m0] Ω}
    [IsProbabilityMeasure P] (hm : m ≤ m0) {u : Ω → U} (hu : Measurable[m] u) {v : Ω → V}
    (hv : Measurable[m0] v) (hindep : Indep (MeasurableSpace.comap v inferInstance) m P)
    {Φ : U → V → E} (hΦ : StronglyMeasurable (Function.uncurry Φ))
    (hint : Integrable (fun ω ↦ Φ (u ω) (v ω)) P) :
    P[fun ω ↦ Φ (u ω) (v ω) | m] =ᵐ[P] fun ω ↦ ∫ y, Φ (u ω) y ∂(P.map v) := by
  have hu0 : Measurable[m0] u := hu.mono hm le_rfl
  have : IsProbabilityMeasure (P.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map u) :=
    (Measure.isProbabilityMeasure_map_iff hu0.aemeasurable).mpr inferInstance
  have hΦ_int : Integrable (Function.uncurry Φ) ((P.map u).prod (P.map v)) := by
    rw [← map_prod_eq_of_indep hm hu hv hindep]
    exact (integrable_map_measure hΦ.aestronglyMeasurable (hu0.prodMk hv).aemeasurable).mpr hint
  have hpsi_sm := hΦ.integral_prod_right (ν := P.map v)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun _ _ _ ↦ ((integrable_map_measure hpsi_sm.aestronglyMeasurable hu0.aemeasurable).mp
      hΦ_int.integral_prod_left).integrableOn)
    (fun s hs _ ↦ ?_) (hpsi_sm.comp_measurable hu).aestronglyMeasurable).symm
  classical
  let w : Ω → Bool × U := fun ω ↦ (decide (ω ∈ s), u ω)
  have hd : Measurable[m] (fun ω : Ω ↦ decide (ω ∈ s)) := fun t _ ↦ by
    rw [show (fun ω : Ω ↦ decide (ω ∈ s)) ⁻¹' t =
        (if true ∈ t then s else ∅) ∪ (if false ∈ t then sᶜ else ∅) by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]]
    exact MeasurableSet.union (by split_ifs <;> first | exact hs | exact @MeasurableSet.empty Ω m)
      (by split_ifs <;> first | exact hs.compl | exact @MeasurableSet.empty Ω m)
  have hw : Measurable[m] w := hd.prodMk hu; have hw0 : Measurable[m0] w := hw.mono hm le_rfl
  have : IsProbabilityMeasure (P.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw0.aemeasurable).mpr inferInstance
  let Ψ : (Bool × U) × V → E := fun p ↦ if p.1.1 then Φ p.1.2 p.2 else 0
  have hΨ_sm : StronglyMeasurable Ψ := by
    rw [show Ψ = Set.piecewise {p : (Bool × U) × V | p.1.1 = true} (fun p ↦ Φ p.1.2 p.2) 0 by
      ext p; by_cases h : p.1.1 = true <;> simp [Ψ, Set.piecewise, h]]
    exact (hΦ.comp_measurable
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).piecewise
      (measurable_fst.fst (MeasurableSet.singleton true)) stronglyMeasurable_const
  have hΨ_comp : (fun ω ↦ Ψ (w ω, v ω)) = s.indicator (fun ω ↦ Φ (u ω) (v ω)) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [Ψ, w, hω]
  have hΨ_int : Integrable Ψ ((P.map w).prod (P.map v)) := by
    rw [← map_prod_eq_of_indep hm hw hv hindep]
    exact (integrable_map_measure hΨ_sm.aestronglyMeasurable (hw0.prodMk hv).aemeasurable).mpr
      (by change Integrable (fun ω ↦ Ψ (w ω, v ω)) P; rw [hΨ_comp]; exact hint.indicator (hm _ hs))
  rw [← integral_indicator (hm _ hs), ← integral_indicator (hm _ hs), ← hΨ_comp,
    ← show (fun ω ↦ ∫ y, Ψ (w ω, y) ∂(P.map v)) =
        s.indicator ((fun x ↦ ∫ y, Φ x y ∂(P.map v)) ∘ u) by
      ext ω; by_cases hω : ω ∈ s <;> simp [Ψ, w, hω],
    ← integral_map hw0.aemeasurable hΨ_sm.integral_prod_right'.aestronglyMeasurable,
    ← integral_prod Ψ hΨ_int, ← map_prod_eq_of_indep hm hw hv hindep,
    integral_map (hw0.prodMk hv).aemeasurable hΨ_sm.aestronglyMeasurable]

end SketchLawAndFubini

/-! ### 4. Filtration, Assumptions 3.2–3.4, Outer Trajectory, and Conditional Lemma 3.5 -/

section AssumptionsAndLemma35

variable {d s : ℕ}

/-- **Assumption 3.2 (`\label{ass:2}`, `main.tex:283–289`)**: unbiased gradient estimator and
conditional `q_g`-th moment growth bound relative to `ℱ` (Lean `ℱ t` models $\mathcal{F}_{t-1}$). -/
def GradNoiseMomentBound {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure[m0] Ω) (ℱ : Filtration ℕ m0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (q_g C_g1 C_g2 : ℝ) : Prop :=
  1 ≤ q_g ∧ 0 < C_g1 ∧ 0 < C_g2 ∧
    ∀ t, Integrable (g t) P ∧ StronglyMeasurable[ℱ (t + 1)] (g t) ∧
      Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ q_g) P ∧
      P[g t | ℱ t] =ᵐ[P] (fun ω ↦ gradient f (x t ω)) ∧
      P[fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ q_g | ℱ t] ≤ᵐ[P]
        (fun ω ↦ C_g1 * ‖x t ω - xStar‖ ^ q_g + C_g2)

/-- **Assumption 3.3 (`\label{ass:2_Hessian}`, `main.tex:293–299`)**: unbiased Hessian estimator
and conditional `q_H`-th moment growth bound relative to `ℱ`. -/
def HessNoiseMomentBound {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure[m0] Ω)
    (ℱ : Filtration ℕ m0) (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (H_est : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (q_H C_H1 C_H2 : ℝ) : Prop :=
  1 ≤ q_H ∧ 0 < C_H1 ∧ 0 < C_H2 ∧
    ∀ t, Integrable (H_est t) P ∧ StronglyMeasurable[ℱ (t + 1)] (H_est t) ∧
      Integrable (fun ω ↦ ‖H_est t ω - H (x t ω)‖ ^ q_H) P ∧
      P[H_est t | ℱ t] =ᵐ[P] (fun ω ↦ H (x t ω)) ∧
      P[fun ω ↦ ‖H_est t ω - H (x t ω)‖ ^ q_H | ℱ t] ≤ᵐ[P]
        (fun ω ↦ C_H1 * ‖x t ω - xStar‖ ^ q_H + C_H2)

/-- **Assumption 3.4 (`\label{ass:3}`, `main.tex:304–307`)**: i.i.d. sketching matrices
`{S_{t,j}}` with shared law `μ_S`, independent of `ℱ t ⊔ σ(g t, H_est t)`, adapted to `ℱ (t + 1)`,
with `Z_t ≥ γ_S • 1` a.e. and `∫ (‖M‖ * ‖M.pinv‖)^q_S ∂μ_S ≤ Υ_S`. -/
def SketchAssumption {Ω : Type*} {m0 : MeasurableSpace Ω} {τ : ℕ} (P : Measure[m0] Ω)
    (ℱ : Filtration ℕ m0) (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (γ_S Υ_S q_S : ℝ) : Prop :=
  IsProbabilityMeasure μ_S ∧ 0 < γ_S ∧ 0 < Υ_S ∧ 0 ≤ q_S ∧
    Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ (‖M‖ * ‖M.pinv‖) ^ q_S) μ_S ∧
    (∫ M : Matrix (Fin d) (Fin s) ℝ, (‖M‖ * ‖M.pinv‖) ^ q_S ∂μ_S) ≤ Υ_S ∧
    ∀ t, iIndepFun (S t) P ∧ (∀ j : Fin τ, P.map (S t j) = μ_S) ∧
      (∀ j : Fin τ, Measurable[ℱ (t + 1)] (S t j)) ∧
      Indep (MeasurableSpace.comap (fun ω (j : Fin τ) ↦ S t j ω) inferInstance)
        (ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (g t ω, H_est t ω)) inferInstance) P ∧
      (∀ᵐ ω ∂P, γ_S • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ expectedSketchProj μ_S (B t ω) id)

/-- **Outer online Newton trajectory** (`\eqref{def:B_t}`, `\eqref{equ:update}`):
`x 0` is `ℱ 0`-measurable, `B t = hessianAvg B₀ (H_est ·) t`, and
`x (t + 1) = x t + φ t • onlineNewtonDir μ_S τ (B t) (g t) (S t ·)`. -/
def IsOnlineNewtonTrajectory {Ω : Type*} {m0 : MeasurableSpace Ω} {τ : ℕ} (ℱ : Filtration ℕ m0)
    (μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)) (B₀ : Matrix (Fin d) (Fin d) ℝ) (φ : ℕ → ℝ)
    (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ) : Prop :=
  Measurable[ℱ 0] (x 0) ∧ (∀ t ω, B t ω = hessianAvg B₀ (fun i ↦ H_est i ω) t) ∧
    (∀ t ω, x (t + 1) ω = x t ω + φ t • onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω))

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {τ : ℕ} {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0}
  {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {B₀ : Matrix (Fin d) (Fin d) ℝ} {φ : ℕ → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ} {q_g C_g1 C_g2 γ_S Υ_S q_S γ_H : ℝ}

/-- Adaptedness of the averaged Hessian sequence `B t`: `Measurable[ℱ t] (B t)`. -/
theorem IsOnlineNewtonTrajectory.measurable_hessianAvg
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ x g H_est B S)
    (hH_meas : ∀ i, Measurable[ℱ (i + 1)] (H_est i)) (t : ℕ) : Measurable[ℱ t] (B t) := by
  rw [show B t = fun ω ↦ hessianAvg B₀ (fun i ↦ H_est i ω) t from funext (htraj.2.1 t)]
  cases t with
  | zero => exact measurable_const
  | succ k =>
    exact @measurable_comp_fun Ω _ _ (ℱ (k + 1)) _ _
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) • M) _
      ((continuous_const (y := ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))).smul continuous_id).measurable
      (by simp_rw [← Finset.sum_apply]
          exact Finset.sum_induction _ (Measurable[ℱ (k + 1)]) (fun _ _ ha hb ↦ ha.add hb)
            measurable_const fun i hi ↦ (hH_meas i).mono (ℱ.mono (Finset.mem_range.mp hi)) le_rfl)

/-- Adaptedness of the outer iterate sequence `x t`: `Measurable[ℱ t] (x t)`. -/
theorem IsOnlineNewtonTrajectory.measurable_iterate [SFinite μ_S]
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ φ x g H_est B S)
    (hg_meas : ∀ i, Measurable[ℱ (i + 1)] (g i)) (hH_meas : ∀ i, Measurable[ℱ (i + 1)] (H_est i))
    (hS_meas : ∀ i (j : Fin τ), Measurable[ℱ (i + 1)] (S i j)) (t : ℕ) : Measurable[ℱ t] (x t) := by
  induction t with
  | zero => exact htraj.1
  | succ k ih =>
    rw [show x (k + 1) = fun ω ↦
        x k ω + φ k • onlineNewtonDir μ_S τ (B k ω) (g k ω) (fun j ↦ S k j ω) from
      funext (htraj.2.2 k)]
    exact (ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl).add (((measurable_onlineNewtonDir μ_S τ).comp
      ((((htraj.measurable_hessianAvg hH_meas k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).prodMk
        (hg_meas k)).prodMk (@Measurable.of_eval _ _ _ (ℱ (k + 1)) _ _ fun j ↦
          hS_meas k j))).const_smul (φ k))

private lemma map_sketchTuple_eq_pi [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (t : ℕ) :
    P.map (fun ω (j : Fin τ) ↦ S t j ω) = Measure.pi (fun _ : Fin τ ↦ μ_S) := by
  rcases hSketch.2.2.2.2.2.2 t with ⟨hind, hlaw, hmeas, _, _⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦
    ((hmeas j).mono (ℱ.le (t + 1)) le_rfl).aemeasurable).mp hind]; congr 1; funext j; exact hlaw j

private lemma halfSigmaAlg_le {t : ℕ} (hg : Measurable[ℱ (t + 1)] (g t))
    (hH : Measurable[ℱ (t + 1)] (H_est t)) :
    ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (g t ω, H_est t ω)) inferInstance ≤ m0 :=
  sup_le (ℱ.le t) ((measurable_iff_comap_le.mp (hg.prodMk hH)).trans (ℱ.le (t + 1)))

private noncomputable def matVecBilin :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }

private lemma mul_toEuclideanLin_apply (A C : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * C).toEuclideanLin v = A.toEuclideanLin (C.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; change (A * C) *ᵥ v.ofLp = A *ᵥ (C *ᵥ v.ofLp); rw [mulVec_mulVec]

private lemma integrable_bilin_of_ae_norm_le {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (C : ℝ) (hM : Measurable[m0] M) (hv : Integrable v P)
    (hbd : ∀ᵐ ω ∂P, ‖M ω‖ ≤ C) : Integrable (fun ω ↦ matVecBilin (M ω) (v ω)) P :=
  Integrable.mono' (hv.norm.const_mul C)
    (matVecBilin.continuous₂.comp_aestronglyMeasurable₂ hM.aestronglyMeasurable
      hv.aestronglyMeasurable) (by filter_upwards [hbd] with ω hMω using
      ((M ω).l2_opNorm_mulVec (v ω)).trans (mul_le_mul_of_nonneg_right hMω (norm_nonneg _)))

private lemma measurable_one_sub_expected_mul_inv [SFinite μ_S] {m : MeasurableSpace Ω}
    {B0 : Ω → Matrix (Fin d) (Fin d) ℝ} (hB : Measurable[m] B0) :
    Measurable[m] (fun ω ↦ (1 - sketchExpectedMarginalOp μ_S τ (B0 ω)) * (B0 ω)⁻¹) :=
  @measurable_matrix_mul Ω m d d d _ _ (@measurable_matrix_sub_fin Ω m d d _ _ measurable_const
    (@measurable_comp_fun _ _ _ m _ _ _ _ (measurable_sketchExpectedMarginalOp μ_S τ) hB))
    (@measurable_comp_fun _ _ _ m _ _ _ _ measurable_matrix_inv hB)

private lemma onlineNewtonDir_ae_eq_bilin (hγH : 0 < γ_H) {t : ℕ}
    (hB_lo : ∀ᵐ ω ∂P, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω) :
    (fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω)) =ᵐ[P]
      fun ω ↦ -matVecBilin (1 - sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω))
        ((B t ω)⁻¹.toEuclideanLin (g t ω)) := by
  filter_upwards [hB_lo] with ω hBlo
  have hna := naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec
    (posDef_of_smul_one_le hγH hBlo).isUnit (g t ω).ofLp (sketchParamAlpha μ_S (B t ω))
    (sketchParamBeta μ_S (B t ω)) (sketchParamGamma μ_S (B t ω))
    (fun j ↦ if h : j < τ then S t ⟨j, h⟩ ω else 0) τ
  rw [show (fun j ↦ sketchProj (B t ω) (if h : j < τ then S t ⟨j, h⟩ ω else 0)) =
      (fun j ↦ if h : j < τ then sketchProj (B t ω) (S t ⟨j, h⟩ ω) else 0) by
    ext j; split_ifs <;> simp] at hna
  exact (WithLp.ofLp_injective 2) hna

private lemma integrable_expected_dir
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (hγH : 0 < γ_H) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hg_int : Integrable (g t) P)
    (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm)
    (hB_lo : ∀ᵐ ω ∂P, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω) :
    Integrable (fun ω ↦ matVecBilin
      ((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹) (g t ω)) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  refine integrable_bilin_of_ae_norm_le ((1 + Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ) *
    (1 / γ_H)) (measurable_one_sub_expected_mul_inv (hB_meas.mono (ℱ.le t) le_rfl)) hg_int ?_
  filter_upwards [hB_symm, hB_lo, (hSketch.2.2.2.2.2.2 t).2.2.2.2] with ω hBs hBlo hZl
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (add_le_add
    norm_one_matrix_le_one (norm_sketchExpectedMarginalOp_le hBs hSketch.2.1 hZl τ)))
    (norm_inv_le_of_smul_one_le hγH hBlo) (norm_nonneg _) (by positivity))

private lemma integrable_sketchMarginalOp [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm) :
    Integrable (fun ω ↦ sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω)) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  rcases hSketch.2.2.2.2.2.2 t with ⟨_, _, hS_meas, _, hZ_lo⟩
  exact Integrable.of_bound (measurable_comp₂ (measurable_sketchMarginalOpOfTuple μ_S τ)
    (hB_meas.mono (ℱ.le t) le_rfl) (Measurable.of_eval fun j ↦ (hS_meas j).mono
      (ℱ.le (t + 1)) le_rfl)).aestronglyMeasurable _
    (by filter_upwards [hB_symm, hZ_lo] with ω hBs hZl using
      norm_sketchMarginalOpOfTuple_le hBs hSketch.2.1 hZl τ _)

private lemma integrable_one_sub_sketchMarginalOp_bilin
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (hγH : 0 < γ_H) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hg_int : Integrable (g t) P)
    (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm)
    (hB_lo : ∀ᵐ ω ∂P, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω) :
    Integrable (fun ω ↦ matVecBilin (1 - sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω))
      ((B t ω)⁻¹.toEuclideanLin (g t ω))) P := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  rcases hSketch.2.2.2.2.2.2 t with ⟨_, _, hS_meas, _, hZ_lo⟩
  refine integrable_bilin_of_ae_norm_le (1 + Real.sqrt 2 * (2 + 1 / Real.sqrt γ_S) ^ τ)
    (measurable_matrix_sub_fin measurable_const (measurable_comp₂
      (measurable_sketchMarginalOpOfTuple μ_S τ) (hB_meas.mono (ℱ.le t) le_rfl)
      (Measurable.of_eval fun j ↦ (hS_meas j).mono (ℱ.le (t + 1)) le_rfl)))
    (integrable_bilin_of_ae_norm_le (1 / γ_H) (measurable_comp_fun measurable_matrix_inv
      (hB_meas.mono (ℱ.le t) le_rfl)) hg_int
      (by filter_upwards [hB_lo] with ω hBlo using norm_inv_le_of_smul_one_le hγH hBlo)) ?_
  filter_upwards [hB_symm, hZ_lo] with ω hBs hZl
  exact (norm_sub_le _ _).trans
    (add_le_add norm_one_matrix_le_one (norm_sketchMarginalOpOfTuple_le hBs hSketch.2.1 hZl τ _))

/-- **Conditional expectation of $\tilde{K}_t$ given $\mathcal{F}_{t-0.5}$**. -/
theorem condExp_sketchMarginalOp_half_eq [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hg_meas : Measurable[ℱ (t + 1)] (g t))
    (hH_meas : Measurable[ℱ (t + 1)] (H_est t)) (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm) :
    P[fun ω ↦ sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω) |
        ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (g t ω, H_est t ω)) inferInstance] =ᵐ[P]
      fun ω ↦ sketchExpectedMarginalOp μ_S τ (B t ω) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  rcases hSketch.2.2.2.2.2.2 t with ⟨_, _, hS_meas, hind_half, _⟩
  have hce := condExp_comp_indep_eq_integral (halfSigmaAlg_le hg_meas hH_meas)
    (hB_meas.mono le_sup_left le_rfl)
    (Measurable.of_eval fun j ↦ (hS_meas j).mono (ℱ.le (t + 1)) le_rfl) hind_half
    (measurable_sketchMarginalOpOfTuple μ_S τ).stronglyMeasurable
    (integrable_sketchMarginalOp hSketch hB_meas hB_symm)
  rw [map_sketchTuple_eq_pi hSketch t] at hce
  filter_upwards [hce, hB_symm] with ω hω hBs; rw [hω, integral_sketchMarginalOpOfTuple_pi hBs τ]

/-- **Conditional expectation of $\tilde{K}_t$ given $\mathcal{F}_{t-1}$ (Lean `ℱ t`)**. -/
theorem condExp_sketchMarginalOp_eq [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hg_meas : Measurable[ℱ (t + 1)] (g t))
    (hH_meas : Measurable[ℱ (t + 1)] (H_est t)) (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm) :
    P[fun ω ↦ sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω) | ℱ t] =ᵐ[P]
      fun ω ↦ sketchExpectedMarginalOp μ_S τ (B t ω) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hK_sm : StronglyMeasurable[ℱ t] (fun ω ↦ sketchExpectedMarginalOp μ_S τ (B t ω)) :=
    (@measurable_comp_fun _ _ _ (ℱ t) _ _ _ _ (measurable_sketchExpectedMarginalOp μ_S τ)
      hB_meas).stronglyMeasurable
  refine ((condExp_condExp_of_le le_sup_left (halfSigmaAlg_le hg_meas hH_meas)).symm.trans
    (condExp_congr_ae (condExp_sketchMarginalOp_half_eq hSketch hB_meas hg_meas hH_meas
      hB_symm))).trans (Eventually.of_forall (congrFun (condExp_of_stronglyMeasurable (ℱ.le t)
        hK_sm (Integrable.of_bound (hK_sm.mono (ℱ.le t)).aestronglyMeasurable _
          (by filter_upwards [hB_symm, (hSketch.2.2.2.2.2.2 t).2.2.2.2] with ω hBs hZl using
            norm_sketchExpectedMarginalOp_le hBs hSketch.2.1 hZl τ)))))

/-- **Conditional expectation of $\mathbf{z}_{t,\tau}$ given $\mathcal{F}_{t-0.5}$**
(`appendix.tex:87–88`). -/
theorem condExp_onlineNewtonDir_half_eq [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (hγH : 0 < γ_H) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hg_meas : Measurable[ℱ (t + 1)] (g t))
    (hg_int : Integrable (g t) P) (hH_meas : Measurable[ℱ (t + 1)] (H_est t))
    (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm)
    (hB_lo : ∀ᵐ ω ∂P, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω) :
    P[fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) |
        ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (g t ω, H_est t ω)) inferInstance] =ᵐ[P]
      fun ω ↦ -(((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹).toEuclideanLin
        (g t ω)) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  set m_half := ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (g t ω, H_est t ω)) inferInstance
  have hBinv_g_sm : StronglyMeasurable[m_half] (fun ω ↦ (B t ω)⁻¹.toEuclideanLin (g t ω)) :=
    (matVecBilin.continuous₂.measurable.comp ((@measurable_comp_fun _ _ _ m_half _ _ _ _
      measurable_matrix_inv (hB_meas.mono le_sup_left le_rfl)).prodMk ((measurable_fst.comp
        (Measurable.of_comap_le le_rfl)).mono le_sup_right le_rfl))).stronglyMeasurable
  have hK_int := integrable_sketchMarginalOp hSketch hB_meas hB_symm
  have hce_1K : P[fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) -
      sketchMarginalOpOfTuple μ_S τ (B t ω) (fun j ↦ S t j ω) | m_half] =ᵐ[P]
      fun ω ↦ 1 - sketchExpectedMarginalOp μ_S τ (B t ω) := by
    refine (condExp_sub (integrable_const _) hK_int m_half).trans ?_
    rw [condExp_const (halfSigmaAlg_le hg_meas hH_meas)]
    filter_upwards [condExp_sketchMarginalOp_half_eq hSketch hB_meas hg_meas hH_meas hB_symm] with
      ω hω; simpa [Pi.sub_apply] using congrArg ((1 : Matrix (Fin d) (Fin d) ℝ) - ·) hω
  refine ((condExp_congr_ae (onlineNewtonDir_ae_eq_bilin hγH hB_lo)).trans
    (condExp_neg _ m_half)).trans ((condExp_bilin_of_stronglyMeasurable_right matVecBilin hBinv_g_sm
      (integrable_one_sub_sketchMarginalOp_bilin hSketch hγH hB_meas hg_int hB_symm hB_lo)
      ((integrable_const _).sub hK_int)).neg.trans ?_)
  filter_upwards [hce_1K] with ω hω
  simp only [Pi.neg_apply]; rw [hω, mul_toEuclideanLin_apply]; rfl

/-- **Conditional Lemma 3.5** (`\label{lem:inner_transition}`, `main.tex:349`):
`P[z_{t,τ} | ℱ t] =ᵐ[P] fun ω ↦ -(((1 - K t ω) * (B t ω)⁻¹).toEuclideanLin (gradient f (x t ω)))`.
-/
theorem condExp_onlineNewtonDir_eq [IsProbabilityMeasure P]
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (hγH : 0 < γ_H) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hH_meas : Measurable[ℱ (t + 1)] (H_est t))
    (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm)
    (hB_lo : ∀ᵐ ω ∂P, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω) :
    P[fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) | ℱ t] =ᵐ[P]
      fun ω ↦ -(((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹).toEuclideanLin
        (gradient f (x t ω))) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  rcases hGrad.2.2.2 t with ⟨hg_int, hg_sm, _, hg_ce, _⟩
  have hpull := condExp_bilin_of_stronglyMeasurable_left matVecBilin
    (measurable_one_sub_expected_mul_inv (τ := τ) (μ_S := μ_S) hB_meas).stronglyMeasurable
    (integrable_expected_dir hSketch hγH hB_meas hg_int hB_symm hB_lo) hg_int
  refine (((condExp_condExp_of_le le_sup_left (halfSigmaAlg_le hg_sm.measurable hH_meas)).symm.trans
    (condExp_congr_ae (condExp_onlineNewtonDir_half_eq hSketch hγH hB_meas hg_sm.measurable hg_int
      hH_meas hB_symm hB_lo))).trans (condExp_neg _ (ℱ t))).trans (hpull.neg.trans ?_)
  filter_upwards [hg_ce] with ω hω; simp only [Pi.neg_apply]; rw [hω]; rfl

/-- **Conditional Lemma 3.5 residual** (`\label{lem:inner_transition}`, `main.tex:351`):
`P[z_{t,τ} - (1 - K_t)(-B_t⁻¹ g_t) | ℱ t] =ᵐ[P] 0`. -/
theorem condExp_sketchResidual_eq_zero [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S q_S) (hγH : 0 < γ_H) {t : ℕ}
    (hB_meas : Measurable[ℱ t] (B t)) (hg_meas : Measurable[ℱ (t + 1)] (g t))
    (hg_int : Integrable (g t) P) (hH_meas : Measurable[ℱ (t + 1)] (H_est t))
    (hB_symm : ∀ᵐ ω ∂P, (B t ω).IsSymm)
    (hB_lo : ∀ᵐ ω ∂P, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B t ω) :
    P[fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) -
        (1 - sketchExpectedMarginalOp μ_S τ (B t ω)).toEuclideanLin
          (-((B t ω)⁻¹.toEuclideanLin (g t ω))) | ℱ t] =ᵐ[P] 0 := by
  set rhs : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 - sketchExpectedMarginalOp μ_S τ (B t ω)
    ).toEuclideanLin (-((B t ω)⁻¹.toEuclideanLin (g t ω)))
  have hrhs_eq : rhs = fun ω ↦ -matVecBilin
      ((1 - sketchExpectedMarginalOp μ_S τ (B t ω)) * (B t ω)⁻¹) (g t ω) := by
    ext ω i; dsimp only [rhs]; rw [map_neg, ← mul_toEuclideanLin_apply]; rfl
  have hz_int := ((integrable_one_sub_sketchMarginalOp_bilin hSketch hγH hB_meas hg_int hB_symm
    hB_lo).neg).congr (onlineNewtonDir_ae_eq_bilin hγH hB_lo).symm
  have hrhs_int : Integrable rhs P := by
    rw [hrhs_eq]; exact (integrable_expected_dir hSketch hγH hB_meas hg_int hB_symm hB_lo).neg
  refine (condExp_sub hz_int hrhs_int (ℱ t)).trans ?_
  filter_upwards [(condExp_condExp_of_le le_sup_left (halfSigmaAlg_le hg_meas hH_meas)).symm.trans
    (condExp_congr_ae (condExp_onlineNewtonDir_half_eq hSketch hγH hB_meas hg_meas hg_int hH_meas
      hB_symm hB_lo))] with ω hω
  change P[fun ω ↦ onlineNewtonDir μ_S τ (B t ω) (g t ω) (fun j ↦ S t j ω) | ℱ t] ω -
    P[rhs | ℱ t] ω = 0
  rw [hω, hrhs_eq]; exact sub_self _

end AssumptionsAndLemma35

end Papers.arxiv_2604_23436
