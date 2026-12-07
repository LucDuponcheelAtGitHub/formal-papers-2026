module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.Matrix.UnitarilyInvariantNorm
import PaperLib.Optimization.Control.Controllability.Basic
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Problem Setup, Standing Assumptions, Kernels, and Metrics (`arxiv-2609.39144`)

Shared definitions, standing assumptions, derived convex/smoothness estimates, Markov SGD kernels,
long-run covariance / Lyapunov Gaussian target, and Wasserstein metrics for Junghoon Seo,
*Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`).

## Main declarations

- **Objective & convexity/smoothness (`\eqref{eq:f-ass}`)**:
  `hessianMatrix`, `ObjectiveAssumptions`, `strongConvexOn_of_objective`,
  `hasLipschitzGrad_of_objective`, `minimizer`, `isMinOn_minimizer`, `gradient_minimizer`,
  `eqHessian`, `posDef_eqHessian`, `scaledStepMap`,
  `norm_scaledStepMap_sub_le` (`\eqref{eq:T-contract}`).
- **Markovian noise (`\eqref{eq:uniform-ergodicity}`--`\eqref{eq:xi-ass}`)**:
  `MarkovNoiseAssumptions`, `GammaLag`, `cGamma`, `sigmaM`, `targetSigma`, `targetGaussian`,
  `targetSigma_eq_integral_exp`, `posDef_targetSigma`, `minEigenvalue_targetSigma_ge`,
  `opNorm_targetSigma_le`.
- **Joint SGD Markov kernels & metrics**:
  `jointSgdStep`, `jointSgdKernel`, `unscaledSgdKernel`, `scaleMap`, `wOne`,
  `wOne_eq_toReal_wassersteinEDist`, `jointCost`, `HasFiniteFirstYMoment`, `wJoint`.

## Source correspondence

- Section 2 (`sec:setup`, `main.tex` L81--174): `\eqref{eq:f-ass}` (`L96`),
  `\eqref{eq:uniform-ergodicity}` (`L106`), `\eqref{eq:xi-ass}` (`L113`),
  `\eqref{eq:Gamma-def}` (`L123`), `\eqref{eq:Cgamma}` (`L128`), `\eqref{eq:long-run-covariance}`
  (`L60`), `\eqref{eq:lyapunov}` (`L65`), `targetGaussian` (`L133`), and `wOne` (`L85--87`).
- Section 3 (`main.tex` L179--256): `scaleMap` (`L182`), `scaledStepMap` (`L183`),
  `\eqref{eq:T-contract}` (`L192`), `jointSgdKernel` (`L196`), and `jointCost` / `wJoint`
  (`L209--213`).

## Formalization Notes

None. All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Gradient InnerProductSpace Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2609_39144

/-! ### 1. Matrix Norms, Hessian Matrix, and Objective Assumptions -/

section ObjectiveSetup

variable {d : ℕ}

/-- Frobenius norm on real matrices, explicitly separated from the `ℓ²`-operator norm `‖A‖`
(`Matrix.Norms.L2Operator`) so both norms can coexist unambiguously in downstream estimates. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  @norm (Matrix m n ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
  let : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  have h : ‖A‖ = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp [Real.norm_eq_abs, sq_abs]
  exact h

@[simp]
theorem frobNorm_eq_sqrt_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) :=
  frobNorm_def A

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A := by
  simp [frobNorm_eq_sqrt_sum_sq, Real.sqrt_nonneg]

theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_add_le A B

theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  let : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  let : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  change ‖c • A‖ = |c| * ‖A‖
  simpa only [Real.norm_eq_abs] using norm_smul c A

theorem frobNorm_le_nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    frobNorm A ≤ Matrix.nuclearNorm A := by
  let : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  exact Matrix.frobenius_norm_le_nuclearNorm A

/-- Hessian matrix `∇² f(x) ∈ ℝ^{d × d}` in the standard Euclidean basis of
`EuclideanSpace ℝ (Fin d)`. -/
def hessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

@[simp]
theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  have h : hessianMatrix f x = Matrix.of fun a b ↦
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    rw [hessianMatrix]
  rw [h]; rfl

theorem toEuclideanLin_hessianMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).toEuclideanLin = (TauCeti.hessianOperator f x).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (TauCeti.hessianOperator f x).toLinearMap =
      hessianMatrix f x := by
    ext i j
    rw [b.toMatrix_hessianOperator_apply, hessianMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply]
  have hlin : (hessianMatrix f x).toEuclideanLin =
      Matrix.toLin b.toBasis b.toBasis (hessianMatrix f x) := rfl
  rw [hlin, ← hmat, Matrix.toLin_toMatrix]

theorem isSymm_hessianMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem isHermitian_hessianMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hf x)

/-- Standing assumptions on the objective `f : ℝ^d → ℝ`:
`f ∈ C²`, `m I_d ⪯ ∇² f(x) ⪯ L I_d`, and `‖∇² f(x) - ∇² f(y)‖_op ≤ M ‖x - y‖` with
`0 < m ≤ L` and `0 ≤ M`. -/
structure ObjectiveAssumptions (f : EuclideanSpace ℝ (Fin d) → ℝ) (m L M : ℝ) : Prop where
  hm : 0 < m
  hmL : m ≤ L
  hM : 0 ≤ M
  hf_c2 : ContDiff ℝ 2 f
  hhess_lower : ∀ x : EuclideanSpace ℝ (Fin d),
    m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix f x
  hhess_upper : ∀ x : EuclideanSpace ℝ (Fin d),
    hessianMatrix f x ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)
  hhess_lip : ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖hessianMatrix f x - hessianMatrix f y‖ ≤ M * ‖x - y‖

theorem opNorm_hessianMatrix_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ ≤ M * ‖x - y‖ := by
  have hlin : (TauCeti.hessianOperator f x - TauCeti.hessianOperator f y) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x - hessianMatrix f y)) := by
    ext v i
    have hsub : (hessianMatrix f x - hessianMatrix f y).toEuclideanLin =
        ((TauCeti.hessianOperator f x - TauCeti.hessianOperator f y) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
      rw [map_sub, toEuclideanLin_hessianMatrix, toEuclideanLin_hessianMatrix]
    have hxy := congrArg
      (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ T v i) hsub
    simpa [Matrix.toEuclideanCLM_apply] using hxy.symm
  rw [hlin, Matrix.l2_opNorm_toEuclideanCLM]
  exact hf.hhess_lip x y

private lemma inner_smul_one_toEuclideanLin (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ = c * ‖v‖ ^ 2 := by
  rw [map_smul, LinearMap.smul_apply, inner_smul_right,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq]

private lemma isHermitian_smul_one (c : ℝ) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]

theorem inner_hessianOperator_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (x v : EuclideanSpace ℝ (Fin d)) :
    m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ ∧
      ⟪v, TauCeti.hessianOperator f x v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
  have hH := isHermitian_hessianMatrix hf.hf_c2 x
  have hlo := (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (isHermitian_smul_one m) hH).mp (hf.hhess_lower x) v
  have hhi := (Matrix.le_iff_forall_inner_toEuclideanLin_le
    hH (isHermitian_smul_one L)).mp (hf.hhess_upper x) v
  have hlin : (hessianMatrix f x).toEuclideanLin v = TauCeti.hessianOperator f x v :=
    congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ T v)
      (toEuclideanLin_hessianMatrix f x)
  rw [hlin] at hlo hhi
  rw [inner_smul_one_toEuclideanLin m v] at hlo
  rw [inner_smul_one_toEuclideanLin L v] at hhi
  exact ⟨hlo, hhi⟩

/-- Derived `m`-strong convexity of `f` on `Set.univ` from `m I_d ⪯ ∇² f(x)`. -/
theorem strongConvexOn_of_objective {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : StrongConvexOn Set.univ m f := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hphi_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ f z - m / 2 * ‖z‖ ^ 2) :=
    hf.hf_c2.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  let g : ℝ → ℝ := fun t ↦ (fun z ↦ f z - m / 2 * ‖z‖ ^ 2) (x + t • (y - x))
  have hg_cont : Continuous g :=
    hphi_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  let g' : ℝ → ℝ := fun t ↦ ⟪∇ f (x + t • (y - x)) - m • (x + t • (y - x)), y - x⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hgrad_raw :=
      (hf.hf_c2.differentiable (by simp) (x + t • (y - x))).hasGradientAt.hasFDerivAt
    have hgrad : HasFDerivAt f (innerSL ℝ (∇ f (x + t • (y - x)))) (x + t • (y - x)) := by
      rw [hasFDerivAt_iff_isLittleO] at hgrad_raw ⊢
      simpa only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using hgrad_raw
    have hq := TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := m) hgrad
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := hq.comp_hasDerivAt t hline
    exact hcomp.congr_deriv (innerSL_apply_apply ℝ _ _)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g'
      (⟪TauCeti.hessianOperator f (x + t • (y - x)) (y - x), y - x⟫_ℝ - m * ‖y - x‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hgrad_comp : HasDerivAt (fun s : ℝ ↦ ∇ f (x + s • (y - x)))
        (TauCeti.hessianOperator f (x + t • (y - x)) (y - x)) t :=
      (hf.hf_c2.contDiffAt).hasDerivAt_gradient_comp hline
    have hvec : HasDerivAt (fun s : ℝ ↦ ∇ f (x + s • (y - x)) - m • (x + s • (y - x)))
        (TauCeti.hessianOperator f (x + t • (y - x)) (y - x) - m • (y - x)) t :=
      hgrad_comp.sub (hline.const_smul m)
    have hdot := hvec.inner ℝ (hasDerivAt_const t (y - x))
    convert hdot using 1
    simp [inner_sub_left, inner_smul_left]
  have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hg_cont.continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ (HasDerivAt.congr_of_eventuallyEq (hg'_deriv t)
        (Filter.Eventually.of_forall fun s ↦ (hg_deriv s).deriv)).differentiableAt
        |>.differentiableWithinAt)
      (fun t _ ↦ ?_)
    have hderiv_g' : deriv^[2] g t =
        ⟪TauCeti.hessianOperator f (x + t • (y - x)) (y - x), y - x⟫_ℝ - m * ‖y - x‖ ^ 2 := by
      have hdg : deriv g = g' := funext fun s ↦ (hg_deriv s).deriv
      change deriv (deriv g) t = _
      rw [hdg]
      exact (hg'_deriv t).deriv
    rw [hderiv_g']
    have hlo := (inner_hessianOperator_bounds hf (x + t • (y - x)) (y - x)).1
    rw [real_inner_comm]
    linarith
  have hpt := hg_conv.2 (x := (0 : ℝ)) (by simp) (y := (1 : ℝ)) (by simp) ha hb hab
  have h_eq : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have hxy_eq : x + b • (y - x) = a • x + b • y := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    module
  rw [h_eq] at hpt
  simpa [g, hxy_eq] using hpt

/-- Derived `L`-smoothness `TauCeti.HasLipschitzGrad L f (∇ f)` from `m I_d ⪯ ∇² f(x) ⪯ L I_d`. -/
theorem hasLipschitzGrad_of_objective {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : TauCeti.HasLipschitzGrad L f (∇ f) := by
  have hL0 : 0 ≤ L := hf.hm.le.trans hf.hmL
  refine ⟨hL0, fun x ↦ (hf.hf_c2.differentiable (by simp) x).hasGradientAt, fun x y ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y + t • (x - y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ∇ f (γ s))
      (TauCeti.hessianOperator f (γ t) (x - y)) t := fun t ↦
    (hf.hf_c2.contDiffAt).hasDerivAt_gradient_comp
      (by simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y)
  have hcont_deriv : Continuous fun t ↦ TauCeti.hessianOperator f (γ t) (x - y) := by
    have h1 : Continuous fun z ↦ TauCeti.hessianOperator f z :=
      (hf.hf_c2.contDiff_hessianOperator (m := 0) (by simp)).continuous
    exact (h1.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hftc : ∇ f x - ∇ f y = ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator f (γ t) (x - y) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ hγ_deriv t) (hcont_deriv.intervalIntegrable 0 1)
    simpa [γ] using h.symm
  have hhess_op_le : ∀ z : EuclideanSpace ℝ (Fin d), ‖TauCeti.hessianOperator f z‖ ≤ L := by
    intro z
    have hH := isHermitian_hessianMatrix hf.hf_c2 z
    have hclm : TauCeti.hessianOperator f z =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f z) := by
      ext v i
      have hv := congrArg
        (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ T v i)
        (toEuclideanLin_hessianMatrix f z)
      simpa [Matrix.toEuclideanCLM_apply] using hv.symm
    rw [hclm, Matrix.l2_opNorm_toEuclideanCLM]
    have hpos : (hessianMatrix f z).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun v ↦ ?_⟩
      have hlo := (inner_hessianOperator_bounds hf z (WithLp.toLp 2 v)).1
      have hlin_v : TauCeti.hessianOperator f z (WithLp.toLp 2 v) =
          (hessianMatrix f z).toEuclideanLin (WithLp.toLp 2 v) :=
        (congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦
          T (WithLp.toLp 2 v)) (toEuclideanLin_hessianMatrix f z)).symm
      have hid : ⟪WithLp.toLp 2 v, TauCeti.hessianOperator f z (WithLp.toLp 2 v)⟫_ℝ =
          v ⬝ᵥ (hessianMatrix f z) *ᵥ v := by
        rw [hlin_v, ← Matrix.toEuclideanCLM_apply]
        exact Matrix.inner_toEuclideanCLM (hessianMatrix f z) (WithLp.toLp 2 v) (WithLp.toLp 2 v)
      rw [hid] at hlo
      have hnorm : 0 ≤ m * ‖WithLp.toLp 2 v‖ ^ 2 := mul_nonneg hf.hm.le (sq_nonneg _)
      simpa only [star_trivial] using hnorm.trans hlo
    by_cases hd : d = 0
    · subst hd
      have h1 : hessianMatrix f z = 0 := Subsingleton.elim _ _
      simp only [h1, norm_zero]
      exact hL0
    · have : NeZero d := ⟨hd⟩
      rw [hpos.l2_opNorm_eq_maxEigenvalue, hH.maxEigenvalue_eq_sSup_range]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩
      have hi := (Matrix.le_iff_forall_inner_toEuclideanLin_le hH
        (isHermitian_smul_one L)).mp (hf.hhess_upper z) (hH.eigenvectorBasis i)
      have hev : (hessianMatrix f z).toEuclideanLin (hH.eigenvectorBasis i) =
          (hH.eigenvalues i) • (hH.eigenvectorBasis i) :=
        Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hH i
      rw [hev, inner_smul_right, real_inner_self_eq_norm_sq,
        hH.eigenvectorBasis.norm_eq_one i, inner_smul_one_toEuclideanLin,
        hH.eigenvectorBasis.norm_eq_one i] at hi
      simpa using hi
  rw [hftc]
  calc ‖∫ t in (0 : ℝ)..1, TauCeti.hessianOperator f (γ t) (x - y)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖TauCeti.hessianOperator f (γ t) (x - y)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, L * ‖x - y‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_deriv.norm.intervalIntegrable 0 1) (intervalIntegrable_const) fun t _ ↦ ?_
        exact ((TauCeti.hessianOperator f (γ t)).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (hhess_op_le (γ t)) (norm_nonneg _))
    _ = L * ‖x - y‖ := by simp

/-- Global minimizer `x⋆` of `f` (`Classical.epsilon` on global existence; unique when
`ObjectiveAssumptions f m L M` holds). -/
def minimizer (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon fun x ↦ IsMinOn f Set.univ x

theorem existsUnique_isMinOn_of_objective {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) :
    ∃! x : EuclideanSpace ℝ (Fin d), IsMinOn f Set.univ x := by
  have hsc := strongConvexOn_of_objective hf
  have hsm := hasLipschitzGrad_of_objective hf
  have hlb : ∀ x : EuclideanSpace ℝ (Fin d),
      f 0 - ‖∇ f 0‖ * ‖x‖ + m / 2 * ‖x‖ ^ 2 ≤ f x := by
    intro x
    have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt 0) x
    rw [sub_zero] at h1
    have hcs : -⟪∇ f 0, x⟫_ℝ ≤ ‖∇ f 0‖ * ‖x‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (∇ f 0) x)
    linarith
  let R : ℝ := max 1 (2 * (‖∇ f 0‖ + 1) / m)
  have hR_pos : 0 < R := lt_max_of_lt_left zero_lt_one
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨x₀, _, hmin_ball⟩ := hcomp.exists_isMinOn hne hf.hf_c2.continuous.continuousOn
  have hmin_univ : IsMinOn f Set.univ x₀ := by
    intro x _
    by_cases hx : ‖x‖ ≤ R
    · exact hmin_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
      have h0_in : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R :=
        Metric.mem_closedBall_self hR_pos.le
      have hx_ge_R : 2 * (‖∇ f 0‖ + 1) / m ≤ ‖x‖ :=
        (le_max_right 1 _).trans hx_gt.le
      have hquad : 0 ≤ m / 2 * ‖x‖ ^ 2 - ‖∇ f 0‖ * ‖x‖ := by
        have hm2 : 2 * (‖∇ f 0‖ + 1) ≤ m * ‖x‖ := by
          calc 2 * (‖∇ f 0‖ + 1) = (2 * (‖∇ f 0‖ + 1) / m) * m := by field_simp [hf.hm.ne']
            _ ≤ ‖x‖ * m := mul_le_mul_of_nonneg_right hx_ge_R hf.hm.le
            _ = m * ‖x‖ := mul_comm _ _
        nlinarith [norm_nonneg x]
      have hfx : f 0 ≤ f x := by linarith [hlb x]
      exact (hmin_ball h0_in).trans hfx
  refine ⟨x₀, hmin_univ, fun y hy ↦ ?_⟩
  have hsub := hsc.half_mul_norm_sub_sq_le_of_isMin hmin_univ y
  have hfy : f y ≤ f x₀ := hy (Set.mem_univ x₀)
  have hsq : ‖y - x₀‖ ^ 2 ≤ 0 := by nlinarith [hf.hm]
  have hzero : ‖y - x₀‖ = 0 := by nlinarith [sq_nonneg ‖y - x₀‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem isMinOn_minimizer {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : IsMinOn f Set.univ (minimizer f) :=
  Classical.epsilon_spec (existsUnique_isMinOn_of_objective hf).exists

theorem eq_minimizer_of_isMinOn {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {x : EuclideanSpace ℝ (Fin d)} (hx : IsMinOn f Set.univ x) :
    x = minimizer f :=
  (existsUnique_isMinOn_of_objective hf).unique hx (isMinOn_minimizer hf)

theorem gradient_minimizer {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : ∇ f (minimizer f) = 0 :=
  (hasLipschitzGrad_of_objective hf).grad_eq_zero_of_isMin (isMinOn_minimizer hf)

/-- Hessian matrix `H := ∇² f(x⋆)` at the unique global minimizer. -/
def eqHessian (f : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix f (minimizer f)

theorem eqHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    eqHessian f = hessianMatrix f (minimizer f) := by rfl

theorem isSymm_eqHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : (eqHessian f).IsSymm :=
  isSymm_hessianMatrix hf.hf_c2 (minimizer f)

theorem isHermitian_eqHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : (eqHessian f).IsHermitian :=
  isHermitian_hessianMatrix hf.hf_c2 (minimizer f)

theorem posDef_eqHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : (eqHessian f).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_eqHessian hf, fun x hx ↦ ?_⟩
  have hlo := (inner_hessianOperator_bounds hf (minimizer f) (WithLp.toLp 2 x)).1
  have hlin_x : TauCeti.hessianOperator f (minimizer f) (WithLp.toLp 2 x) =
      (eqHessian f).toEuclideanLin (WithLp.toLp 2 x) :=
    (congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦
      T (WithLp.toLp 2 x)) (toEuclideanLin_hessianMatrix f (minimizer f))).symm
  have hid : ⟪WithLp.toLp 2 x, TauCeti.hessianOperator f (minimizer f) (WithLp.toLp 2 x)⟫_ℝ =
      star x ⬝ᵥ (eqHessian f) *ᵥ x := by
    rw [hlin_x, ← Matrix.toEuclideanCLM_apply, star_trivial]
    exact Matrix.inner_toEuclideanCLM (eqHessian f) (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  rw [hid] at hlo
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hx
    exact congrArg WithLp.ofLp h0
  nlinarith [hf.hm, sq_pos_of_pos hnorm_pos]

theorem m_le_eqHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ eqHessian f :=
  hf.hhess_lower (minimizer f)

theorem eqHessian_le_L {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : eqHessian f ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  hf.hhess_upper (minimizer f)

theorem opNorm_eqHessian_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) : ‖eqHessian f‖ ≤ L := by
  have hpos := (posDef_eqHessian hf).posSemidef
  have hH := isHermitian_eqHessian hf
  by_cases hd : d = 0
  · subst hd
    have h1 : eqHessian f = 0 := Subsingleton.elim _ _
    simp [h1, hf.hm.le.trans hf.hmL]
  · have : NeZero d := ⟨hd⟩
    rw [hpos.l2_opNorm_eq_maxEigenvalue, hH.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    have hi := (Matrix.le_iff_forall_inner_toEuclideanLin_le hH
      (isHermitian_smul_one L)).mp (eqHessian_le_L hf) (hH.eigenvectorBasis i)
    have hev : (eqHessian f).toEuclideanLin (hH.eigenvectorBasis i) =
        (hH.eigenvalues i) • (hH.eigenvectorBasis i) :=
      Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hH i
    rw [hev, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.norm_eq_one i, inner_smul_one_toEuclideanLin,
      hH.eigenvectorBasis.norm_eq_one i] at hi
    simpa using hi

/-- Scaled deterministic SGD update map `𝒯_α(y) = y - √α ∇f(x⋆ + √α y)`. -/
def scaledStepMap (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  y - Real.sqrt α • ∇ f (minimizer f + Real.sqrt α • y)

theorem scaledStepMap_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    scaledStepMap f α y = y - Real.sqrt α • ∇ f (minimizer f + Real.sqrt α • y) := by rfl

theorem scaledStepMap_zero {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (α : ℝ) : scaledStepMap f α 0 = 0 := by
  simp [scaledStepMap_def, gradient_minimizer hf]

@[fun_prop]
theorem continuous_scaledStepMap {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (α : ℝ) :
    Continuous (scaledStepMap f α) := by
  change Continuous fun y ↦ y - Real.sqrt α • ∇ f (minimizer f + Real.sqrt α • y)
  exact continuous_id.sub
    (Continuous.const_smul
      ((hf.continuous_gradient (by simp)).comp
        (continuous_const.add (continuous_id.const_smul (Real.sqrt α))))
      (Real.sqrt α))

@[fun_prop]
theorem measurable_scaledStepMap {f : EuclideanSpace ℝ (Fin d) → ℝ} (α : ℝ) :
    Measurable (scaledStepMap f α) := by
  change Measurable fun y ↦ y - Real.sqrt α • ∇ f (minimizer f + Real.sqrt α • y)
  exact measurable_id.sub
    (Measurable.const_smul
      ((TauCeti.measurable_gradient f).comp
        (measurable_const.add (measurable_id.const_smul (Real.sqrt α))))
      (Real.sqrt α))

/-- One-step contraction: `‖𝒯_α(y) - 𝒯_α(y')‖ ≤ (1 - m α) ‖y - y'‖` for `0 ≤ α ≤ L⁻¹`. -/
theorem norm_scaledStepMap_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    (y y' : EuclideanSpace ℝ (Fin d)) :
    ‖scaledStepMap f α y - scaledStepMap f α y'‖ ≤ (1 - m * α) * ‖y - y'‖ := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp [scaledStepMap_def]
  · have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hL_pos : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
    have hmα1 : m * α ≤ 1 := by
      calc m * α ≤ m * L⁻¹ := mul_le_mul_of_nonneg_left hαL hf.hm.le
        _ ≤ L * L⁻¹ := mul_le_mul_of_nonneg_right hf.hmL (inv_nonneg.mpr hL_pos.le)
        _ = 1 := mul_inv_cancel₀ hL_pos.ne'
    have hα_2mL : α ≤ 2 / (m + L) := by
      refine hαL.trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hL_pos (by linarith [hf.hm, hf.hmL])]
      linarith [hf.hmL]
    have hsc := strongConvexOn_of_objective hf
    have hsm := hasLipschitzGrad_of_objective hf
    let x := minimizer f + Real.sqrt α • y
    let x' := minimizer f + Real.sqrt α • y'
    have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
      hf.hm hL_pos hsc hsm hα0 hα_2mL hmα1 x x'
    have hdiff : x - α • ∇ f x - (x' - α • ∇ f x') =
        Real.sqrt α • (scaledStepMap f α y - scaledStepMap f α y') := by
      simp only [x, x', scaledStepMap_def, smul_sub, smul_smul, Real.mul_self_sqrt hα0]
      module
    have hxx' : x - x' = Real.sqrt α • (y - y') := by simp [x, x', smul_sub]
    rw [hdiff, hxx', norm_smul, norm_smul, Real.norm_of_nonneg hsqrt_pos.le] at hstep
    nlinarith [hsqrt_pos]

end ObjectiveSetup

/-! ### 2. Markovian Noise Assumptions and Long-Run Covariance -/

section MarkovSetup

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Standing uniform-ergodicity and bounded centered noise assumptions on a Markov kernel `P`
and invariant probability measure `π` on `Z`. Since
`MeasureTheory.tvDist μ ν = 2 sup_B |μ B - ν B|`, uniform geometric ergodicity is encoded as
`tvDist ((P ^ k) z) π ≤ 2 * C_Z * ρ ^ k`. -/
structure MarkovNoiseAssumptions (P : Kernel Z Z) (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (C_Z ρ b : ℝ) : Prop where
  hinv : ProbabilityTheory.Kernel.Invariant P π
  hρ : ρ ∈ Set.Ioo (0 : ℝ) 1
  hTV : ∀ (k : ℕ) (z : Z), MeasureTheory.tvDist ((P ^ k) z) π ≤ 2 * C_Z * ρ ^ k
  hξ_meas : Measurable ξ
  hξ_mean : ∫ z, ξ z ∂π = 0
  hξ_bdd : ∀ z, ‖ξ z‖ ≤ b

theorem C_Z_nonneg {P : Kernel Z Z} {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (h : MarkovNoiseAssumptions P π ξ C_Z ρ b) : 0 ≤ C_Z := by
  have ⟨z₀⟩ := MeasureTheory.Measure.nonempty_of_neZero π
  have h0 := h.hTV 0 z₀
  have htv0 : 0 ≤ MeasureTheory.tvDist ((P ^ 0) z₀) π := ENNReal.toReal_nonneg
  have h0' : MeasureTheory.tvDist ((P ^ 0) z₀) π ≤ 2 * C_Z := by
    simpa only [pow_zero, mul_one] using h0
  linarith [htv0, h0']

theorem b_nonneg {P : Kernel Z Z} {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (h : MarkovNoiseAssumptions P π ξ C_Z ρ b) : 0 ≤ b := by
  have ⟨z₀⟩ := MeasureTheory.Measure.nonempty_of_neZero π
  exact (norm_nonneg (ξ z₀)).trans (h.hξ_bdd z₀)

theorem abs_measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ MeasureTheory.tvDist μ ν / 2 := by
  have huniv : μ Set.univ = ν Set.univ := by simp
  have hetv : MeasureTheory.etvDist μ ν = 2 * ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A :=
    MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv
  have hne : MeasureTheory.etvDist μ ν ≠ ∞ := MeasureTheory.etvDist_ne_top μ ν
  have hμs : μ.real s - ν.real s ≤ MeasureTheory.tvDist μ ν / 2 := by
    have hle : μ s - ν s ≤ ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A :=
      le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ μ A - ν A) s hs
    have h2 : 2 * (μ s - ν s) ≤ MeasureTheory.etvDist μ ν := by
      rw [hetv]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hreal : (2 * (μ s - ν s)).toReal ≤ MeasureTheory.tvDist μ ν :=
      ENNReal.toReal_mono hne h2
    rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by rfl] at hreal
    rcases le_total (ν s) (μ s) with hνμ | hμν
    · rw [ENNReal.toReal_sub_of_le hνμ (measure_ne_top μ s)] at hreal
      change 2 * (μ.real s - ν.real s) ≤ MeasureTheory.tvDist μ ν at hreal
      linarith
    · have : μ.real s ≤ ν.real s := ENNReal.toReal_mono (measure_ne_top ν s) hμν
      have hnn : 0 ≤ MeasureTheory.tvDist μ ν := ENNReal.toReal_nonneg
      linarith
  have h2 : ν.real s - μ.real s ≤ MeasureTheory.tvDist μ ν / 2 := by
    have hetv' : MeasureTheory.etvDist ν μ =
        2 * ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A :=
      MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv.symm
    have hle : ν s - μ s ≤ ⨆ (A : Set α) (_ : MeasurableSet A), ν A - μ A :=
      le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ ν A - μ A) s hs
    have h2' : 2 * (ν s - μ s) ≤ MeasureTheory.etvDist ν μ := by
      rw [hetv']
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hreal : (2 * (ν s - μ s)).toReal ≤ MeasureTheory.tvDist ν μ :=
      ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top ν μ) h2'
    rw [MeasureTheory.tvDist_comm] at hreal
    rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by rfl] at hreal
    rcases le_total (μ s) (ν s) with hμν | hνμ
    · rw [ENNReal.toReal_sub_of_le hμν (measure_ne_top ν s)] at hreal
      change 2 * (ν.real s - μ.real s) ≤ MeasureTheory.tvDist μ ν at hreal
      linarith
    · have : ν.real s ≤ μ.real s := ENNReal.toReal_mono (measure_ne_top μ s) hνμ
      have hnn : 0 ≤ MeasureTheory.tvDist μ ν := ENNReal.toReal_nonneg
      linarith
  exact abs_sub_le_iff.mpr ⟨hμs, h2⟩

/-- Stationary autocovariance matrix `Γ_ℓ = 𝔼_π[ξ(Z_0) ξ(Z_ℓ)ᵀ]` for `ℓ ≥ 0`, and
`Γ_{-ℓ} = Γ_ℓᵀ` for `ℓ ≥ 1`. -/
def GammaLag (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (ℓ : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  if 0 ≤ ℓ then
    ∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω 0)) (ξ (ω ℓ.toNat))
      ∂(TauCeti.Probability.markovChainLaw π P)
  else
    (∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω 0)) (ξ (ω (-ℓ).toNat))
      ∂(TauCeti.Probability.markovChainLaw π P))ᵀ

theorem GammaLag_nonneg (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (ℓ : ℕ) :
    GammaLag P π ξ (ℓ : ℤ) =
      ∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω 0)) (ξ (ω ℓ))
        ∂(TauCeti.Probability.markovChainLaw π P) := by
  simp [GammaLag]

theorem GammaLag_neg (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (ℓ : ℤ) :
    GammaLag P π ξ (-ℓ) = (GammaLag P π ξ ℓ)ᵀ := by
  rcases lt_trichotomy ℓ 0 with hlt | rfl | hgt
  · have hpos : 0 ≤ -ℓ := by omega
    have hnot : ¬ (0 ≤ ℓ) := by omega
    simp only [GammaLag, neg_neg, ite_eq_left hpos, ite_eq_right hnot, Matrix.transpose_transpose]
  · simp only [neg_zero, GammaLag, le_refl, ↓reduceIte, Int.toNat_zero]
    let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ
        ).toContinuousLinearEquiv.toContinuousLinearMap
    have hmeas : Measurable fun ω : ℕ → Z ↦ Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      have h0 : Measurable fun ω : ℕ → Z ↦ (ξ (ω 0)).ofLp :=
        (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (hnoise.hξ_meas.comp (measurable_pi_apply 0))
      have hi : Measurable fun ω : ℕ → Z ↦ (ξ (ω 0)).ofLp i :=
        (measurable_pi_apply i).comp h0
      have hj : Measurable fun ω : ℕ → Z ↦ (ξ (ω 0)).ofLp j :=
        (measurable_pi_apply j).comp h0
      exact hi.mul hj
    have hint : Integrable (fun ω : ℕ → Z ↦ Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp)
        (TauCeti.Probability.markovChainLaw π P) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((Fintype.card (Fin d) : ℝ) * b ^ 2) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hentry : ∀ i j, ‖Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp i j‖ ≤ b ^ 2 := by
        intro i j
        simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, abs_mul]
        have hi : |ξ (ω 0) i| ≤ b := (PiLp.norm_apply_le _ i).trans (hnoise.hξ_bdd (ω 0))
        have hj : |ξ (ω 0) j| ≤ b := (PiLp.norm_apply_le _ j).trans (hnoise.hξ_bdd (ω 0))
        nlinarith [abs_nonneg (ξ (ω 0) i), abs_nonneg (ξ (ω 0) j)]
      exact Matrix.l2_opNorm_le_card_mul_of_entry_le (sq_nonneg b) hentry
    have htr := trCLM.integral_comp_comm hint
    have hsym : (fun ω : ℕ → Z ↦ trCLM (Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp)) =
        fun ω : ℕ → Z ↦ Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp := by
      funext ω; ext i j
      simp [trCLM, Matrix.vecMulVec_apply, mul_comm]
    have htr_lhs : trCLM (∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp
        ∂TauCeti.Probability.markovChainLaw π P) =
        (∫ ω : ℕ → Z, Matrix.vecMulVec (ξ (ω 0)).ofLp (ξ (ω 0)).ofLp
          ∂TauCeti.Probability.markovChainLaw π P)ᵀ := rfl
    rw [hsym, htr_lhs] at htr
    exact htr
  · have hneg : ¬ (0 ≤ -ℓ) := by omega
    simp only [GammaLag, neg_neg, hneg, ↓reduceIte, hgt.le]

/-- Absolute nuclear-norm sum `C_Γ = ∑_{ℓ ∈ ℤ} ‖Γ_ℓ‖_*`. -/
def cGamma (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' ℓ : ℤ, Matrix.nuclearNorm (GammaLag P π ξ ℓ)

theorem cGamma_def (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    cGamma P π ξ = ∑' ℓ : ℤ, Matrix.nuclearNorm (GammaLag P π ξ ℓ) := by rfl

/-- Long-run covariance matrix `Σ_M = ∑_{ℓ ∈ ℤ} Γ_ℓ`. -/
def sigmaM (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' ℓ : ℤ, GammaLag P π ξ ℓ

theorem sigmaM_def (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    sigmaM P π ξ = ∑' ℓ : ℤ, GammaLag P π ξ ℓ := by rfl

/-- Target covariance `Σ` solving the continuous Lyapunov equation `H Σ + Σ H = Σ_M`. -/
def targetSigma (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.lyapunovSolve (eqHessian f) (sigmaM P π ξ)

theorem targetSigma_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    targetSigma f P π ξ = Matrix.lyapunovSolve (eqHessian f) (sigmaM P π ξ) := by rfl

/-- Limiting centered Gaussian law `γ = 𝒩(0, Σ)`. -/
def targetGaussian (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian 0 (targetSigma f P π ξ)

theorem targetGaussian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    targetGaussian f P π ξ = ProbabilityTheory.multivariateGaussian 0 (targetSigma f P π ξ) := by
  rfl

theorem isSymm_sigmaM (P : Kernel Z Z) [IsMarkovKernel P] (π : Measure Z) [IsProbabilityMeasure π]
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    (hsum : Summable fun ℓ : ℤ ↦ GammaLag P π ξ ℓ) :
    (sigmaM P π ξ).IsSymm := by
  rw [sigmaM_def]
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  change trCLM (∑' ℓ : ℤ, GammaLag P π ξ ℓ) = ∑' ℓ : ℤ, GammaLag P π ξ ℓ
  rw [ContinuousLinearMap.map_tsum trCLM hsum]
  have heq : (fun ℓ : ℤ ↦ trCLM (GammaLag P π ξ ℓ)) = fun ℓ : ℤ ↦ GammaLag P π ξ (-ℓ) := by
    funext ℓ
    exact (GammaLag_neg P π ξ hnoise ℓ).symm
  rw [heq]
  exact Equiv.tsum_eq (Equiv.neg ℤ) fun ℓ ↦ GammaLag P π ξ ℓ

theorem eqHessian_mul_targetSigma_add {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) :
    eqHessian f * targetSigma f P π ξ + targetSigma f P π ξ * eqHessian f = sigmaM P π ξ :=
  (posDef_eqHessian hf).mul_lyapunovSolve_add (sigmaM P π ξ)

theorem isSymm_targetSigma {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) [IsProbabilityMeasure π] (ξ : Z → EuclideanSpace ℝ (Fin d)) {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    (hsum : Summable fun ℓ : ℤ ↦ GammaLag P π ξ ℓ) :
    (targetSigma f P π ξ).IsSymm :=
  (posDef_eqHessian hf).isSymm_lyapunovSolve_of_isSymm (isSymm_sigmaM P π ξ hnoise hsum)

private lemma neg_eqHessian_isHurwitzStable {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) :
    Matrix.IsHurwitzStable (-eqHessian f) := by
  rw [Matrix.isHurwitzStable_def]
  intro z hz
  have hnegH : (-eqHessian f).IsHermitian := (isHermitian_eqHessian hf).neg
  rw [hnegH.charpoly_eq] at hz
  simp only [map_prod, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at hz
  obtain ⟨i, hi⟩ := hz
  have hre : z.re = hnegH.eigenvalues i := by
    simpa using congrArg Complex.re hi
  rw [hre]
  let v := hnegH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hnegH.eigenvectorBasis.norm_eq_one i
  have hev : (-eqHessian f).toEuclideanLin v = (hnegH.eigenvalues i) • v :=
    Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hnegH i
  have heig_eq : hnegH.eigenvalues i = -⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
    have h1 : ⟪v, (-eqHessian f).toEuclideanLin v⟫_ℝ = hnegH.eigenvalues i := by
      rw [hev, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    rw [← h1, map_neg, LinearMap.neg_apply, inner_neg_right]
  rw [heig_eq, neg_lt_zero]
  have hlo : m * ‖v‖ ^ 2 ≤ ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
    have h0 := (inner_hessianOperator_bounds hf (minimizer f) v).1
    have hlin_v : TauCeti.hessianOperator f (minimizer f) v =
        (eqHessian f).toEuclideanLin v :=
      (congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ T v)
        (toEuclideanLin_hessianMatrix f (minimizer f))).symm
    rwa [hlin_v] at h0
  rw [hv_norm, one_pow, mul_one] at hlo
  exact hf.hm.trans_le hlo

theorem targetSigma_eq_integral_exp {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) :
    targetSigma f P π ξ =
      ∫ t in Set.Ici (0 : ℝ),
        NormedSpace.exp ((-t) • eqHessian f) * sigmaM P π ξ *
          NormedSpace.exp ((-t) • eqHessian f) := by
  have hhurw := neg_eqHessian_isHurwitzStable hf
  have hsymm_H := isSymm_eqHessian hf
  let B := CFC.sqrt (sigmaM P π ξ)
  have hB_symm : B.IsSymm := hpos.cfc_sqrt.isHermitian.isSymm
  have hBB : B * Bᵀ = sigmaM P π ξ := by
    rw [hB_symm.eq]
    exact CFC.sqrt_mul_sqrt_self (sigmaM P π ξ)
  have hlyap := hhurw.mul_infiniteControllabilityGramian_add_mul_transpose B
  rw [hBB] at hlyap
  have htr : (-eqHessian f)ᵀ = -eqHessian f := by rw [Matrix.transpose_neg, hsymm_H.eq]
  have hneg_add : eqHessian f * Matrix.infiniteControllabilityGramian (-eqHessian f) B +
      Matrix.infiniteControllabilityGramian (-eqHessian f) B * eqHessian f = sigmaM P π ξ := by
    rw [htr, Matrix.neg_mul, Matrix.mul_neg] at hlyap
    have : -(eqHessian f * Matrix.infiniteControllabilityGramian (-eqHessian f) B +
        Matrix.infiniteControllabilityGramian (-eqHessian f) B * eqHessian f) = -sigmaM P π ξ := by
      simpa only [neg_add] using hlyap
    exact neg_inj.mp this
  rw [targetSigma_def, (posDef_eqHessian hf).lyapunovSolve_eq_of_eq hneg_add,
    Matrix.infiniteControllabilityGramian_def]
  congr 1
  ext t i j
  rw [hBB, htr, smul_neg, neg_smul]

theorem posDef_targetSigma {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) :
    (targetSigma f P π ξ).PosDef := by
  have hhurw := neg_eqHessian_isHurwitzStable hf
  have hsymm_H := isSymm_eqHessian hf
  let B := CFC.sqrt (sigmaM P π ξ)
  have hB_symm : B.IsSymm := hpos.cfc_sqrt.isHermitian.isSymm
  have hBB : B * Bᵀ = sigmaM P π ξ := by
    rw [hB_symm.eq]
    exact CFC.sqrt_mul_sqrt_self (sigmaM P π ξ)
  have hctrl : (-eqHessian f).IsControllable B := by
    rw [Matrix.isControllable_iff_forall_exists_control_zero]
    intro x
    refine ⟨1, fun _ ↦ B⁻¹ *ᵥ x, ?_⟩
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, Matrix.mulVec_zero, zero_add,
      Matrix.mulVec_mulVec]
    have hmul : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hpos.cfc_sqrt.isUnit)
    rw [hmul, Matrix.one_mulVec]
  have hpd_inf := hhurw.posDef_infiniteControllabilityGramian hctrl
  have hlyap := hhurw.mul_infiniteControllabilityGramian_add_mul_transpose B
  rw [hBB] at hlyap
  have htr : (-eqHessian f)ᵀ = -eqHessian f := by rw [Matrix.transpose_neg, hsymm_H.eq]
  have hneg_add : eqHessian f * Matrix.infiniteControllabilityGramian (-eqHessian f) B +
      Matrix.infiniteControllabilityGramian (-eqHessian f) B * eqHessian f = sigmaM P π ξ := by
    rw [htr, Matrix.neg_mul, Matrix.mul_neg] at hlyap
    have : -(eqHessian f * Matrix.infiniteControllabilityGramian (-eqHessian f) B +
        Matrix.infiniteControllabilityGramian (-eqHessian f) B * eqHessian f) = -sigmaM P π ξ := by
      simpa only [neg_add] using hlyap
    exact neg_inj.mp this
  rwa [targetSigma_def, (posDef_eqHessian hf).lyapunovSolve_eq_of_eq hneg_add]

theorem minEigenvalue_targetSigma_ge [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) :
    hpos.isHermitian.minEigenvalue / (2 * L) ≤
      (posDef_targetSigma hf P π ξ hpos).isHermitian.minEigenvalue := by
  have hSigma_pd := posDef_targetSigma hf P π ξ hpos
  have hSigma_herm := hSigma_pd.isHermitian
  have hL_pos : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  obtain ⟨i, hi_eq⟩ := hSigma_herm.isLeast_range_eigenvalues_minEigenvalue.1
  let v := hSigma_herm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hSigma_herm.eigenvectorBasis.norm_eq_one i
  have hlyap := eqHessian_mul_targetSigma_add hf P π ξ
  have hquad : ⟪v, (eqHessian f * targetSigma f P π ξ +
      targetSigma f P π ξ * eqHessian f).toEuclideanLin v⟫_ℝ =
      ⟪v, (sigmaM P π ξ).toEuclideanLin v⟫_ℝ := by rw [hlyap]
  have heig : (targetSigma f P π ξ).toEuclideanLin v = hSigma_herm.minEigenvalue • v := by
    rw [← hi_eq]
    exact Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hSigma_herm i
  have hleft : ⟪v, (eqHessian f * targetSigma f P π ξ +
      targetSigma f P π ξ * eqHessian f).toEuclideanLin v⟫_ℝ =
      2 * hSigma_herm.minEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
    have h1 : ⟪v, (eqHessian f * targetSigma f P π ξ).toEuclideanLin v⟫_ℝ =
        hSigma_herm.minEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change ⟪v, (eqHessian f).toEuclideanLin ((targetSigma f P π ξ).toEuclideanLin v)⟫_ℝ = _
      rw [heig, map_smul, inner_smul_right]
    have h2 : ⟪v, (targetSigma f P π ξ * eqHessian f).toEuclideanLin v⟫_ℝ =
        hSigma_herm.minEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change ⟪v, (targetSigma f P π ξ).toEuclideanLin ((eqHessian f).toEuclideanLin v)⟫_ℝ = _
      rw [Matrix.inner_toEuclideanLin_comm hSigma_herm, heig, inner_smul_left, conj_trivial]
    rw [map_add, LinearMap.add_apply, inner_add_right, h1, h2]
    ring
  have hH_hi : ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ ≤ L := by
    have h0 := (inner_hessianOperator_bounds hf (minimizer f) v).2
    have hlin_v : TauCeti.hessianOperator f (minimizer f) v = (eqHessian f).toEuclideanLin v :=
      (congrArg (fun T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) ↦ T v)
        (toEuclideanLin_hessianMatrix f (minimizer f))).symm
    rw [hlin_v, hv_norm, one_pow, mul_one] at h0
    exact h0
  have hsig_lo : hpos.isHermitian.minEigenvalue ≤ ⟪v, (sigmaM P π ξ).toEuclideanLin v⟫_ℝ := by
    have h0 := hpos.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v
    simpa [hv_norm] using h0
  have hmin_pos : 0 < hSigma_herm.minEigenvalue := hSigma_pd.minEigenvalue_pos
  have hmul : hpos.isHermitian.minEigenvalue ≤ 2 * L * hSigma_herm.minEigenvalue := by
    have hle : 2 * hSigma_herm.minEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ ≤
        2 * hSigma_herm.minEigenvalue * L :=
      mul_le_mul_of_nonneg_left hH_hi (by positivity)
    linarith [hquad, hleft, hsig_lo]
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem opNorm_targetSigma_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) (P : Kernel Z Z) [IsMarkovKernel P]
    (π : Measure Z) (ξ : Z → EuclideanSpace ℝ (Fin d)) (hpos : (sigmaM P π ξ).PosDef) :
    ‖targetSigma f P π ξ‖ ≤ ‖sigmaM P π ξ‖ / (2 * m) := by
  by_cases hd : d = 0
  · subst hd
    have h1 : targetSigma f P π ξ = 0 := Subsingleton.elim _ _
    have h2 : sigmaM P π ξ = 0 := Subsingleton.elim _ _
    simp [h1, h2]
  · have : NeZero d := ⟨hd⟩
    have hSigma_pd := posDef_targetSigma hf P π ξ hpos
    have hSigma_herm := hSigma_pd.isHermitian
    have hSigma_psd := hSigma_pd.posSemidef
    rw [hSigma_psd.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨i, hi_eq⟩ := hSigma_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v := hSigma_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hSigma_herm.eigenvectorBasis.norm_eq_one i
    have hlyap := eqHessian_mul_targetSigma_add hf P π ξ
    have hquad : ⟪v, (eqHessian f * targetSigma f P π ξ +
        targetSigma f P π ξ * eqHessian f).toEuclideanLin v⟫_ℝ =
        ⟪v, (sigmaM P π ξ).toEuclideanLin v⟫_ℝ := by rw [hlyap]
    have heig : (targetSigma f P π ξ).toEuclideanLin v = hSigma_herm.maxEigenvalue • v := by
      rw [← hi_eq]
      exact Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hSigma_herm i
    have hleft : ⟪v, (eqHessian f * targetSigma f P π ξ +
        targetSigma f P π ξ * eqHessian f).toEuclideanLin v⟫_ℝ =
        2 * hSigma_herm.maxEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
      have h1 : ⟪v, (eqHessian f * targetSigma f P π ξ).toEuclideanLin v⟫_ℝ =
          hSigma_herm.maxEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        change ⟪v, (eqHessian f).toEuclideanLin ((targetSigma f P π ξ).toEuclideanLin v)⟫_ℝ = _
        rw [heig, map_smul, inner_smul_right]
      have h2 : ⟪v, (targetSigma f P π ξ * eqHessian f).toEuclideanLin v⟫_ℝ =
          hSigma_herm.maxEigenvalue * ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        change ⟪v, (targetSigma f P π ξ).toEuclideanLin ((eqHessian f).toEuclideanLin v)⟫_ℝ = _
        rw [Matrix.inner_toEuclideanLin_comm hSigma_herm, heig, inner_smul_left, conj_trivial]
      rw [map_add, LinearMap.add_apply, inner_add_right, h1, h2]
      ring
    have hH_lo : m ≤ ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by
      have hm_le := (Matrix.le_iff_forall_inner_toEuclideanLin_le
        (isHermitian_smul_one m) (isHermitian_eqHessian hf)).mp (m_le_eqHessian hf) v
      rw [inner_smul_one_toEuclideanLin, hv_norm, one_pow, mul_one] at hm_le
      exact hm_le
    have hsig_hi : ⟪v, (sigmaM P π ξ).toEuclideanLin v⟫_ℝ ≤ ‖sigmaM P π ξ‖ := by
      have hcs := real_inner_le_norm v ((sigmaM P π ξ).toEuclideanLin v)
      have hop : ‖(sigmaM P π ξ).toEuclideanLin v‖ ≤ ‖sigmaM P π ξ‖ * ‖v‖ := by
        simpa [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (sigmaM P π ξ)).le_opNorm v
      rw [hv_norm, one_mul] at hcs
      rw [hv_norm, mul_one] at hop
      exact hcs.trans hop
    have hmax_nn : 0 ≤ hSigma_herm.maxEigenvalue :=
      hSigma_herm.minEigenvalue_le_maxEigenvalue.trans' hSigma_pd.minEigenvalue_pos.le
    have hmul : 2 * m * hSigma_herm.maxEigenvalue ≤ ‖sigmaM P π ξ‖ := by
      have := hquad ▸ hleft
      have h1 : 2 * hSigma_herm.maxEigenvalue * m ≤ 2 * hSigma_herm.maxEigenvalue *
          ⟪v, (eqHessian f).toEuclideanLin v⟫_ℝ := by nlinarith [hmax_nn, hH_lo]
      linarith
    rw [le_div_iff₀ (mul_pos zero_lt_two hf.hm)]
    linarith

end MarkovSetup

/-! ### 3. Joint SGD Transition Kernels and Wasserstein Distances -/

section KernelsAndMetrics

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Deterministic update of the joint Markov recursion `(y, z) ↦ (𝒯_α(y) + √α ξ(z), z')`. -/
def jointSgdStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) (z z' : Z) :
    EuclideanSpace ℝ (Fin d) × Z :=
  (scaledStepMap f α y + Real.sqrt α • ξ z, z')

omit [MeasurableSpace Z] in
theorem jointSgdStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) (z z' : Z) :
    jointSgdStep f ξ α y z z' = (scaledStepMap f α y + Real.sqrt α • ξ z, z') := by
  unfold jointSgdStep; rfl

@[fun_prop]
theorem measurable_jointSgdStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) (z : Z) :
    Measurable fun z' : Z ↦ jointSgdStep f ξ α y z z' :=
  measurable_const.prodMk measurable_id

/-- Joint scaled SGD Markov transition kernel `P_α`:
`((y, z) ↦ (𝒯_α(y) + √α ξ(z), Z'))` where `Z' ~ P(z, ·)`. -/
def jointSgdKernel (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) :
    Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
  Kernel.deterministic (fun p ↦ scaledStepMap f α p.1 + Real.sqrt α • ξ p.2)
    (((measurable_scaledStepMap α).comp measurable_fst).add
      ((hξ.comp measurable_snd).const_smul (Real.sqrt α))) ×ₖ
    (P.comap Prod.snd measurable_snd)

@[simp]
theorem jointSgdKernel_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ)
    (p : EuclideanSpace ℝ (Fin d) × Z) :
    jointSgdKernel f P ξ α hξ p = (P p.2).map (fun z' ↦ jointSgdStep f ξ α p.1 p.2 z') := by
  ext s hs
  rw [Measure.map_apply (measurable_jointSgdStep ξ α p.1 p.2) hs]
  simp only [jointSgdKernel, Kernel.prod_apply, Measure.prod_apply hs,
    Kernel.deterministic_apply, Kernel.comap_apply]
  rw [MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rfl

instance jointSgdKernel_isMarkovKernel (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) :
    IsMarkovKernel (jointSgdKernel f P ξ α hξ) := by
  unfold jointSgdKernel
  infer_instance

/-- Unscaled joint SGD Markov transition kernel `(x, z) ↦ (x - α ∇f(x) + α ξ(z), Z')`. -/
def unscaledSgdKernel (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) :
    Kernel (EuclideanSpace ℝ (Fin d) × Z) (EuclideanSpace ℝ (Fin d) × Z) :=
  Kernel.deterministic (fun p ↦ p.1 - α • ∇ f p.1 + α • ξ p.2)
    ((measurable_fst.sub
      (((TauCeti.measurable_gradient f).comp measurable_fst).const_smul α)).add
      ((hξ.comp measurable_snd).const_smul α)) ×ₖ (P.comap Prod.snd measurable_snd)

@[simp]
theorem unscaledSgdKernel_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ)
    (p : EuclideanSpace ℝ (Fin d) × Z) :
    unscaledSgdKernel f P ξ α hξ p =
      (P p.2).map (fun z' ↦ (p.1 - α • ∇ f p.1 + α • ξ p.2, z')) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  simp only [unscaledSgdKernel, Kernel.prod_apply, Measure.prod_apply hs,
    Kernel.deterministic_apply, Kernel.comap_apply]
  rw [MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

instance unscaledSgdKernel_isMarkovKernel (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (ξ : Z → EuclideanSpace ℝ (Fin d)) (α : ℝ) (hξ : Measurable ξ) :
    IsMarkovKernel (unscaledSgdKernel f P ξ α hξ) := by
  unfold unscaledSgdKernel
  infer_instance

/-- Linear rescaling map `(y, z) ↦ (x⋆ + √α y, z)` connecting `P_α` and the unscaled recursion. -/
def scaleMap (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    EuclideanSpace ℝ (Fin d) × Z → EuclideanSpace ℝ (Fin d) × Z :=
  fun p ↦ (minimizer f + Real.sqrt α • p.1, p.2)

omit [MeasurableSpace Z] in
theorem scaleMap_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × Z) :
    scaleMap f α p = (minimizer f + Real.sqrt α • p.1, p.2) := by rfl

@[fun_prop]
theorem measurable_scaleMap (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    Measurable (scaleMap (Z := Z) f α) :=
  (measurable_const.add (measurable_fst.const_smul (Real.sqrt α))).prodMk measurable_snd

omit [MeasurableSpace Z] in
theorem scaleMap_comp_jointSgdStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 ≤ α)
    (y : EuclideanSpace ℝ (Fin d)) (z z' : Z) :
    scaleMap f α (jointSgdStep f ξ α y z z') =
      (minimizer f + Real.sqrt α • y - α • ∇ f (minimizer f + Real.sqrt α • y) + α • ξ z, z') := by
  simp only [scaleMap_def, jointSgdStep, scaledStepMap_def, smul_add, smul_sub, smul_smul,
    Real.mul_self_sqrt hα]
  ext1
  · module
  · rfl

theorem map_jointSgdKernel_scaleMap (f : EuclideanSpace ℝ (Fin d) → ℝ) (P : Kernel Z Z)
    [IsMarkovKernel P] (ξ : Z → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 ≤ α)
    (hξ : Measurable ξ) (p : EuclideanSpace ℝ (Fin d) × Z) :
    (jointSgdKernel f P ξ α hξ p).map (scaleMap f α) =
      unscaledSgdKernel f P ξ α hξ (scaleMap f α p) := by
  ext s hs
  rw [Measure.map_apply (measurable_scaleMap f α) hs]
  have hstep : minimizer f + Real.sqrt α • (scaledStepMap f α p.1 + Real.sqrt α • ξ p.2) =
      (scaleMap f α p).1 - α • ∇ f (scaleMap f α p).1 + α • ξ (scaleMap f α p).2 := by
    simp only [scaleMap_def, scaledStepMap_def, smul_add, smul_sub, smul_smul,
      Real.mul_self_sqrt hα]
    module
  simp only [jointSgdKernel, unscaledSgdKernel, Kernel.prod_apply,
    Measure.prod_apply hs, Measure.prod_apply (hs.preimage (measurable_scaleMap f α)),
    Kernel.deterministic_apply, Kernel.comap_apply]
  rw [MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_left
    (hs.preimage (measurable_scaleMap f α))),
    MeasureTheory.lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  have hpre : Prod.mk (scaledStepMap f α p.1 + Real.sqrt α • ξ p.2) ⁻¹'
      (scaleMap f α ⁻¹' s) =
      Prod.mk ((scaleMap f α p).1 - α • ∇ f (scaleMap f α p).1 +
        α • ξ (scaleMap f α p).2) ⁻¹' s := by
    ext z'
    simp only [Set.mem_preimage, scaleMap_def]
    rw [hstep, scaleMap_def]
  rw [hpre]
  rfl

/-- Kantorovich–Rubinstein 1-Wasserstein distance `W_1(μ, ν)`:
`W_1(μ, ν) = sup { |∫ h dμ - ∫ h dν| : Lip(h) ≤ 1 }`. -/
def wOne {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ ν : Measure E) : ℝ :=
  sSup {r : ℝ | ∃ h : E → ℝ, LipschitzWith 1 h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}

theorem wOne_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ ν : Measure E) :
    wOne μ ν = sSup {r : ℝ | ∃ h : E → ℝ, LipschitzWith 1 h ∧ r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} :=
  by rfl

/-- Joint transportation cost `d_{α,κ}((y, z), (y', z')) = ‖y - y'‖ + κ √α 1_{z ≠ z'}`. -/
def jointCost (α κ : ℝ) (p p' : EuclideanSpace ℝ (Fin d) × Z) : ℝ :=
  ‖p.1 - p'.1‖ + κ * Real.sqrt α * (by classical exact if p.2 = p'.2 then 0 else 1)

omit [MeasurableSpace Z] in
theorem jointCost_def (α κ : ℝ) (p p' : EuclideanSpace ℝ (Fin d) × Z) :
    jointCost α κ p p' =
      ‖p.1 - p'.1‖ + κ * Real.sqrt α * (by classical exact if p.2 = p'.2 then 0 else 1) := by rfl

/-- Finite first `Y`-moment condition on product-space measures. -/
def HasFiniteFirstYMoment (μ : Measure (EuclideanSpace ℝ (Fin d) × Z)) : Prop :=
  Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ ‖p.1‖) μ

theorem hasFiniteFirstYMoment_iff (μ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
    HasFiniteFirstYMoment μ ↔ Integrable (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ ‖p.1‖) μ :=
  Iff.rfl

/-- Joint Kantorovich–Rubinstein distance `W_{d_{α,κ}}(μ₁, μ₂)`. -/
def wJoint (α κ : ℝ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)) : ℝ :=
  sSup {r : ℝ | ∃ h : EuclideanSpace ℝ (Fin d) × Z → ℝ,
    Measurable h ∧ (∀ p p', |h p - h p'| ≤ jointCost α κ p p') ∧
      r = |∫ p, h p ∂μ₁ - ∫ p, h p ∂μ₂|}

theorem wJoint_def (α κ : ℝ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d) × Z)) :
    wJoint α κ μ₁ μ₂ = sSup {r : ℝ | ∃ h : EuclideanSpace ℝ (Fin d) × Z → ℝ,
      Measurable h ∧ (∀ p p', |h p - h p'| ≤ jointCost α κ p p') ∧
        r = |∫ p, h p ∂μ₁ - ∫ p, h p ∂μ₂|} := by
  unfold wJoint; rfl

end KernelsAndMetrics

end Papers.arxiv_2609_39144
