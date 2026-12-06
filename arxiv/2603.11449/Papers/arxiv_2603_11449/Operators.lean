module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Group.Integral

/-!
# Wirtinger Operators, the $(\alpha,\beta)$-Laplacian, Integral Means, and Function Spaces

Foundational differential operators, boundary convergence predicates, probability measures on the
unit circle, $L^p(\mathbb{T})$ norms, circular integral means $M_p(r, f)$, Hardy spaces
$H_G^p(\mathbb{D})$ and $h_{\alpha,\beta}^p(\mathbb{D})$, and circle subharmonicity bridged to
`TauCeti.SubharmonicOn` for $(\alpha,\beta)$-harmonic functions under standard Lean axioms.

## Main declarations

- **Wirtinger and Euler operators**: `wirtingerDz`, `wirtingerDbar`, `eulerDiffOp`, with
  linearity, product, rotation, conjugation, mixed-partial commutativity
  (`wirtingerDz_wirtingerDbar_comm`), and Laplacian comparison
  (`wirtingerDz_wirtingerDbar_eq_quarter_laplacian`).
- **The $(\alpha,\beta)$-Laplacian and $(\alpha,\beta)$-harmonicity**: `deltaAlphaBeta`,
  `deltaAlphaBeta_conj`, `deltaAlphaBeta_conj_ofReal`, `IsAlphaBetaHarmonic`,
  `IsAlphaHarmonic`, `IsRealKernelAlphaHarmonic`,
  `isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd`, and the complex-parameter conjugation
  counterexample `not_isAlphaBetaHarmonic_conj_counterexample`.
- **Dirichlet boundary condition**: `TendstoUniformlyOnCircle` (with equivalences to $\delta$
  bounds, `[0, 2π]` uniform convergence, and `iSup` convergence) and `SolvesAlphaBetaDirichlet`.
- **Circle measure, $L^p(\mathbb{T})$, integral means, and Hardy spaces**: `circleProbMeasure`,
  `circleLpNorm`, `MemCircleLp`, `diskIntegralMean`,
  `diskIntegralMean_ofReal_eq_diskIntegralMeanLp`, `MemGenHardySpace`, `MemAlphaBetaHardySpace`.
- **Subharmonicity**: `IsCircleSubharmonicOn`, `subharmonicOn_iff_circleAverage`,
  `isCircleSubharmonicOn_iff_subharmonicOn`, `subharmonicOn_of_laplacian_nonneg`, and
  `isCircleSubharmonicOn_of_laplacian_nonneg`.

## Source correspondence

Corresponds to `Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`):
- Section 1 (Introduction): Wirtinger operators $\partial_z, \partial_{\bar{z}}$, the operator
  $\Delta_{\alpha,\beta}$, $(\alpha,\beta)$-harmonic functions, $\alpha$-harmonic and real-kernel
  $\alpha$-harmonic specializations, and the Dirichlet problem on $\mathbb{D}$ and $\mathbb{T}$.
- Section 2 (Preliminaries): circular integral means $M_p(r, f)$, generalized Hardy spaces
  $H_G^p(\mathbb{D})$, $(\alpha,\beta)$-harmonic Hardy spaces $h_{\alpha,\beta}^p(\mathbb{D})$,
  boundary spaces $L^p(\mathbb{T})$, and subharmonic functions on connected open domains in
  $\mathbb{C}$.
- Section 4 (Properties of $(\alpha,\beta)$-harmonic functions): the angular differential operator
  $\mathcal{D} = z \partial_z - \bar{z} \partial_{\bar{z}}$.

## Formalization Notes

In Section 1 of `arXiv:2603.11449`, it is stated that if $w$ is $(\alpha,\beta)$-harmonic for
$\alpha, \beta \in \mathbb{C}$, then $\overline{w}$ is $(\beta,\alpha)$-harmonic. When $\alpha$ or
$\beta$ has nonzero imaginary part, complex conjugation conjugates the parameters to
$(\overline{\beta}, \overline{\alpha})$ rather than $(\beta, \alpha)$: for $\alpha = 1$,
$\beta = i$, and $w(z) = 1 + i |z|^2$, we have $\Delta_{1,i} w = 0$ on $\mathbb{D}$ while
$\Delta_{i,1}(\overline{w}) = -2i \ne 0$ (`not_isAlphaBetaHarmonic_conj_counterexample`). The
repaired statements `deltaAlphaBeta_conj` and `IsAlphaBetaHarmonic.conj` hold with
$(\overline{\beta}, \overline{\alpha})$ in general, and with $(\beta, \alpha)$ for real parameters
(`deltaAlphaBeta_conj_ofReal`, `IsAlphaBetaHarmonic.conj_ofReal`).
-/

@[expose] public section

namespace Papers.arxiv_2603_11449

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-! ### 1. Wirtinger Operators and the Euler Angular Operator -/

section WirtingerOperators

/-- The scalar holomorphic Wirtinger derivative $\partial_z w(z)$ on $\mathbb{C}$. -/
noncomputable def wirtingerDz (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv w z 1

/-- The scalar antiholomorphic Wirtinger derivative $\partial_{\bar{z}} w(z)$ on $\mathbb{C}$. -/
noncomputable def wirtingerDbar (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv w z 1

lemma wirtingerDz_def (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDz w z = TauCeti.wirtingerDeriv w z 1 := rfl

lemma wirtingerDbar_def (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDbar w z = TauCeti.conjWirtingerDeriv w z 1 := rfl

@[simp] lemma wirtingerDz_zero (z : ℂ) : wirtingerDz 0 z = 0 := by simp [wirtingerDz_def]

@[simp] lemma wirtingerDbar_zero (z : ℂ) : wirtingerDbar 0 z = 0 := by simp [wirtingerDbar_def]

@[simp] lemma wirtingerDz_const (c z : ℂ) : wirtingerDz (fun _ ↦ c) z = 0 := by
  rw [wirtingerDz_def, TauCeti.wirtingerDeriv_apply, (hasFDerivAt_const c z).fderiv]; simp

@[simp] lemma wirtingerDbar_const (c z : ℂ) : wirtingerDbar (fun _ ↦ c) z = 0 := by
  rw [wirtingerDbar_def, TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_const c z).fderiv]; simp

@[simp] lemma wirtingerDz_id (z : ℂ) : wirtingerDz id z = 1 := by
  rw [wirtingerDz_def, TauCeti.wirtingerDeriv_id]; rfl

@[simp] lemma wirtingerDbar_id (z : ℂ) : wirtingerDbar id z = 0 := by
  rw [wirtingerDbar_def, TauCeti.conjWirtingerDeriv_id]; rfl

lemma wirtingerDz_fun_id (z : ℂ) : wirtingerDz (fun w ↦ w) z = 1 := wirtingerDz_id z

lemma wirtingerDbar_fun_id (z : ℂ) : wirtingerDbar (fun w ↦ w) z = 0 := wirtingerDbar_id z

lemma wirtingerDz_congr_nhds {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h : w₁ =ᶠ[𝓝 z] w₂) :
    wirtingerDz w₁ z = wirtingerDz w₂ z := by
  rw [wirtingerDz_def, wirtingerDz_def, h.wirtingerDeriv_eq]

lemma wirtingerDbar_congr_nhds {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h : w₁ =ᶠ[𝓝 z] w₂) :
    wirtingerDbar w₁ z = wirtingerDbar w₂ z := by
  rw [wirtingerDbar_def, wirtingerDbar_def, h.conjWirtingerDeriv_eq]

@[simp] lemma wirtingerDz_const_mul (c : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDz (fun y ↦ c * w y) z = c * wirtingerDz w z := by
  have hfun : (fun y ↦ c * w y) = c • w := rfl
  rw [wirtingerDz_def, TauCeti.wirtingerDeriv_apply, hfun, fderiv_const_smul_field c,
    wirtingerDz_def, TauCeti.wirtingerDeriv_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

@[simp] lemma wirtingerDbar_const_mul (c : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDbar (fun y ↦ c * w y) z = c * wirtingerDbar w z := by
  have hfun : (fun y ↦ c * w y) = c • w := rfl
  rw [wirtingerDbar_def, hfun, TauCeti.conjWirtingerDeriv_const_smul]; rfl

@[simp] lemma wirtingerDz_mul_const (w : ℂ → ℂ) (c z : ℂ) :
    wirtingerDz (fun y ↦ w y * c) z = wirtingerDz w z * c := by
  simpa only [mul_comm] using wirtingerDz_const_mul c w z

@[simp] lemma wirtingerDbar_mul_const (w : ℂ → ℂ) (c z : ℂ) :
    wirtingerDbar (fun y ↦ w y * c) z = wirtingerDbar w z * c := by
  simpa only [mul_comm] using wirtingerDbar_const_mul c w z

@[simp] lemma wirtingerDz_neg (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDz (fun y ↦ -w y) z = -wirtingerDz w z := by
  simpa only [neg_one_mul] using wirtingerDz_const_mul (-1) w z

@[simp] lemma wirtingerDbar_neg (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDbar (fun y ↦ -w y) z = -wirtingerDbar w z := by
  simpa only [neg_one_mul] using wirtingerDbar_const_mul (-1) w z

lemma wirtingerDz_add {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    wirtingerDz (fun y ↦ w₁ y + w₂ y) z = wirtingerDz w₁ z + wirtingerDz w₂ z := by
  have hfun : (fun y ↦ w₁ y + w₂ y) = w₁ + w₂ := rfl
  rw [wirtingerDz_def, hfun, TauCeti.wirtingerDeriv_add h₁ h₂]; rfl

lemma wirtingerDbar_add {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    wirtingerDbar (fun y ↦ w₁ y + w₂ y) z = wirtingerDbar w₁ z + wirtingerDbar w₂ z := by
  have hfun : (fun y ↦ w₁ y + w₂ y) = w₁ + w₂ := rfl
  rw [wirtingerDbar_def, hfun, TauCeti.conjWirtingerDeriv_add h₁ h₂]; rfl

lemma wirtingerDz_sub {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    wirtingerDz (fun y ↦ w₁ y - w₂ y) z = wirtingerDz w₁ z - wirtingerDz w₂ z := by
  have hfun : (fun y ↦ w₁ y - w₂ y) = w₁ - w₂ := rfl
  rw [wirtingerDz_def, hfun, TauCeti.wirtingerDeriv_sub h₁ h₂]; rfl

lemma wirtingerDbar_sub {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    wirtingerDbar (fun y ↦ w₁ y - w₂ y) z = wirtingerDbar w₁ z - wirtingerDbar w₂ z := by
  have hfun : (fun y ↦ w₁ y - w₂ y) = w₁ - w₂ := rfl
  rw [wirtingerDbar_def, hfun, TauCeti.conjWirtingerDeriv_sub h₁ h₂]; rfl

lemma wirtingerDz_mul {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    wirtingerDz (fun y ↦ w₁ y * w₂ y) z =
      w₁ z * wirtingerDz w₂ z + w₂ z * wirtingerDz w₁ z := by
  simpa only [wirtingerDz_def, smul_eq_mul, add_comm, mul_comm] using
    TauCeti.wirtingerDeriv_smul_apply h₁ h₂ 1

lemma wirtingerDbar_mul {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    wirtingerDbar (fun y ↦ w₁ y * w₂ y) z =
      w₁ z * wirtingerDbar w₂ z + w₂ z * wirtingerDbar w₁ z := by
  have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_mul h₁ h₂)
  simpa only [wirtingerDbar_def, add_apply, smul_apply, smul_eq_mul] using h

lemma wirtingerDz_eq_deriv {w : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℂ w z) :
    wirtingerDz w z = deriv w z := by
  rw [wirtingerDz_def, hw.wirtingerDeriv_eq_fderiv, hw.hasDerivAt.hasFDerivAt.fderiv]; simp

lemma wirtingerDbar_eq_zero_of_differentiableAt {w : ℂ → ℂ} {z : ℂ}
    (hw : DifferentiableAt ℂ w z) : wirtingerDbar w z = 0 := by
  rw [wirtingerDbar_def, hw.conjWirtingerDeriv_eq_zero]; rfl

lemma wirtingerDz_conj (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDz (fun y ↦ star (w y)) z = star (wirtingerDbar w z) := by
  change wirtingerDz (Complex.conjCLE ∘ w) z = _
  rw [wirtingerDz_def, wirtingerDbar_def, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, Complex.conjCLE.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, star_mul, star_inv₀, star_ofNat, star_add,
    Complex.star_def, Complex.conj_I]
  ring

lemma wirtingerDbar_conj (w : ℂ → ℂ) (z : ℂ) :
    wirtingerDbar (fun y ↦ star (w y)) z = star (wirtingerDz w z) := by
  change wirtingerDbar (Complex.conjCLE ∘ w) z = _
  rw [wirtingerDbar_def, wirtingerDz_def, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply, Complex.conjCLE.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, star_mul, star_inv₀, star_ofNat, star_sub,
    Complex.star_def, Complex.conj_I]
  ring

lemma wirtingerDz_star (z : ℂ) : wirtingerDz star z = 0 := by
  simpa using wirtingerDz_conj id z

lemma wirtingerDbar_star (z : ℂ) : wirtingerDbar star z = 1 := by
  simpa using wirtingerDbar_conj id z

private noncomputable def mulRightCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun z := z * c
  invFun z := z * c⁻¹
  left_inv z := by simp [mul_assoc, mul_inv_cancel₀ hc]
  right_inv z := by simp [mul_assoc, inv_mul_cancel₀ hc]
  map_add' x y := add_mul x y c
  map_smul' r x := by simp [mul_assoc]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

lemma wirtingerDz_comp_mul (g : ℂ → ℂ) (z c : ℂ) :
    wirtingerDz (fun y ↦ g (y * c)) z = c * wirtingerDz g (z * c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  let L := mulRightCLE c hc
  have hfun : (fun y ↦ g (y * c)) = g ∘ L := rfl
  have hL1 : L 1 = c := one_mul c
  have hLI : L (Complex.I • 1) = Complex.I • c := by simp [L, mulRightCLE, mul_comm]
  rw [wirtingerDz_def, hfun, TauCeti.wirtingerDeriv_apply, L.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL1, hLI]
  rw [← TauCeti.wirtingerDeriv_apply g (L z) c,
    TauCeti.wirtingerDeriv_apply_eq_smul_apply_one (f := g) (L z) c, smul_eq_mul]
  rfl

lemma wirtingerDbar_comp_mul (g : ℂ → ℂ) (z c : ℂ) :
    wirtingerDbar (fun y ↦ g (y * c)) z = star c * wirtingerDbar g (z * c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  let L := mulRightCLE c hc
  have hfun : (fun y ↦ g (y * c)) = g ∘ L := rfl
  have hL1 : L 1 = c := one_mul c
  have hLI : L (Complex.I • 1) = Complex.I • c := by simp [L, mulRightCLE, mul_comm]
  rw [wirtingerDbar_def, hfun, TauCeti.conjWirtingerDeriv_apply, L.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL1, hLI]
  rw [← TauCeti.conjWirtingerDeriv_apply g (L z) c,
    TauCeti.conjWirtingerDeriv_apply_eq_conj_smul_apply_one (f := g) (L z) c, smul_eq_mul]
  rfl

private lemma differentiableAt_wirtingerDbar {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z) :
    DifferentiableAt ℝ (wirtingerDbar w) z :=
  (hw.conjWirtingerDeriv_apply (m := 1) (by norm_num) 1).differentiableAt one_ne_zero

private lemma hasFDerivAt_wirtingerDz {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z) :
    HasFDerivAt (wirtingerDz w)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ w) z).flip 1 -
        Complex.I • (fderiv ℝ (fderiv ℝ w) z).flip (Complex.I • 1))) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ w) z :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const 1 z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • 1) z)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
    (.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply w y 1) |>.congr_fderiv ?_
  ext a; simp

/-- For a $C^2$ function $w : \mathbb{C} \to \mathbb{C}$ at $z$,
$\partial_z (\partial_{\bar{z}} w)(z) = \frac{1}{4} \Delta w(z)$. -/
theorem wirtingerDz_wirtingerDbar_eq_quarter_laplacian {w : ℂ → ℂ} {z : ℂ}
    (hw : ContDiffAt ℝ 2 w z) :
    wirtingerDz (wirtingerDbar w) z = (4 : ℂ)⁻¹ * Laplacian.laplacian w z := by
  have hsymm := hw.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ w) z :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcw : HasFDerivAt (wirtingerDbar w)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ w) z).flip 1 +
        Complex.I • (fderiv ℝ (fderiv ℝ w) z).flip (Complex.I • 1))) z :=
    hw.hasFDerivAt_conjWirtingerDeriv_apply 1
  have hlap : Laplacian.laplacian w z =
      fderiv ℝ (fderiv ℝ w) z 1 1 + fderiv ℝ (fderiv ℝ w) z Complex.I Complex.I := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD,
      fderiv_clm_apply hD (differentiableAt_const _),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [wirtingerDz_def, TauCeti.wirtingerDeriv_apply, hcw.fderiv, hlap]
  simp only [FunLike.coe_smul, ContinuousLinearMap.flip_apply, Pi.smul_apply,
    add_apply, smul_eq_mul, mul_one, hsymm 1 Complex.I]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Mixed Wirtinger derivatives commute on $C^2$ functions:
$\partial_z (\partial_{\bar{z}} w)(z) = \partial_{\bar{z}} (\partial_z w)(z)$. -/
theorem wirtingerDz_wirtingerDbar_comm {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z) :
    wirtingerDz (wirtingerDbar w) z = wirtingerDbar (wirtingerDz w) z := by
  have hsymm := hw.isSymmSndFDerivAt (by simp)
  have hcw : HasFDerivAt (wirtingerDbar w)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ w) z).flip 1 +
        Complex.I • (fderiv ℝ (fderiv ℝ w) z).flip (Complex.I • 1))) z :=
    hw.hasFDerivAt_conjWirtingerDeriv_apply 1
  have hdw := hasFDerivAt_wirtingerDz hw
  rw [wirtingerDz_def, wirtingerDbar_def, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, hcw.fderiv, hdw.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.flip_apply, Pi.smul_apply,
    add_apply, sub_apply, smul_eq_mul, mul_one, hsymm 1 Complex.I]
  ring

/-- The angular Euler differential operator $\mathcal{D} w(z) = z \partial_z w(z) -
\bar{z} \partial_{\bar{z}} w(z)$. -/
noncomputable def eulerDiffOp (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * wirtingerDz w z - star z * wirtingerDbar w z

lemma eulerDiffOp_def (w : ℂ → ℂ) (z : ℂ) :
    eulerDiffOp w z = z * wirtingerDz w z - star z * wirtingerDbar w z := rfl

@[simp]
lemma eulerDiffOp_zero (z : ℂ) : eulerDiffOp 0 z = 0 := by simp [eulerDiffOp_def]

@[simp]
lemma eulerDiffOp_const (c z : ℂ) : eulerDiffOp (fun _ ↦ c) z = 0 := by simp [eulerDiffOp_def]

@[simp]
lemma eulerDiffOp_const_mul (c : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    eulerDiffOp (fun y ↦ c * w y) z = c * eulerDiffOp w z := by
  simp only [eulerDiffOp_def, wirtingerDz_const_mul, wirtingerDbar_const_mul]; ring

@[simp]
lemma eulerDiffOp_neg (w : ℂ → ℂ) (z : ℂ) :
    eulerDiffOp (fun y ↦ -w y) z = -eulerDiffOp w z := by
  simp only [eulerDiffOp_def, wirtingerDz_neg, wirtingerDbar_neg]; ring

lemma eulerDiffOp_add {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    eulerDiffOp (fun y ↦ w₁ y + w₂ y) z = eulerDiffOp w₁ z + eulerDiffOp w₂ z := by
  simp only [eulerDiffOp_def, wirtingerDz_add h₁ h₂, wirtingerDbar_add h₁ h₂]; ring

lemma eulerDiffOp_sub {w₁ w₂ : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℝ w₁ z)
    (h₂ : DifferentiableAt ℝ w₂ z) :
    eulerDiffOp (fun y ↦ w₁ y - w₂ y) z = eulerDiffOp w₁ z - eulerDiffOp w₂ z := by
  simp only [eulerDiffOp_def, wirtingerDz_sub h₁ h₂, wirtingerDbar_sub h₁ h₂]; ring

lemma eulerDiffOp_conj (w : ℂ → ℂ) (z : ℂ) :
    eulerDiffOp (fun y ↦ star (w y)) z = -star (eulerDiffOp w z) := by
  simp only [eulerDiffOp_def, wirtingerDz_conj, wirtingerDbar_conj, star_sub, star_mul,
    star_star]; ring

lemma eulerDiffOp_comp_mul (g : ℂ → ℂ) (z c : ℂ) :
    eulerDiffOp (fun y ↦ g (y * c)) z = eulerDiffOp g (z * c) := by
  simp only [eulerDiffOp_def, wirtingerDz_comp_mul, wirtingerDbar_comp_mul, star_mul]; ring

lemma hasDerivAt_circle_eq_eulerDiffOp {w : ℂ → ℂ} {z : ℂ} (hw : DifferentiableAt ℝ w z) :
    HasDerivAt (fun θ : ℝ ↦ w (z * Complex.exp ((θ : ℂ) * Complex.I)))
      (Complex.I * eulerDiffOp w z) 0 := by
  have hγ : HasDerivAt (fun θ : ℝ ↦ z * Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.I * z) 0 := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    simpa [mul_comm] using hlin.cexp.const_mul z
  have hw0 : HasFDerivAt w (fderiv ℝ w z) (z * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    simpa using hw.hasFDerivAt
  have hcomp : HasDerivAt (fun θ : ℝ ↦ w (z * Complex.exp ((θ : ℂ) * Complex.I)))
      (fderiv ℝ w z (Complex.I * z)) 0 := hw0.comp_hasDerivAt (0 : ℝ) hγ
  convert hcomp using 1
  rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_I,
    ← wirtingerDz_def, ← wirtingerDbar_def, eulerDiffOp_def]
  change _ = (Complex.I * z) * wirtingerDz w z + (-Complex.I * star z) * wirtingerDbar w z
  ring

end WirtingerOperators

/-! ### 2. The $(\alpha,\beta)$-Laplacian and $(\alpha,\beta)$-Harmonic Functions -/

section AlphaBetaHarmonic

/-- The second-order $(\alpha,\beta)$-Laplacian
$\Delta_{\alpha,\beta} w(z) = (1 - |z|^2)\partial_z\partial_{\bar{z}} w(z) +
\alpha z \partial_z w(z) + \beta \bar{z} \partial_{\bar{z}} w(z) - \alpha\beta w(z)$. -/
noncomputable def deltaAlphaBeta (α β : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * wirtingerDz (wirtingerDbar w) z +
    α * z * wirtingerDz w z + β * star z * wirtingerDbar w z - α * β * w z

lemma deltaAlphaBeta_def (α β : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    deltaAlphaBeta α β w z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * wirtingerDz (wirtingerDbar w) z +
        α * z * wirtingerDz w z + β * star z * wirtingerDbar w z - α * β * w z := rfl

@[simp]
lemma deltaAlphaBeta_zero (α β z : ℂ) : deltaAlphaBeta α β 0 z = 0 := by
  have hzero : wirtingerDbar (0 : ℂ → ℂ) = 0 := funext wirtingerDbar_zero
  simp [deltaAlphaBeta_def, hzero]

@[simp]
lemma deltaAlphaBeta_const (α β c z : ℂ) :
    deltaAlphaBeta α β (fun _ ↦ c) z = -(α * β * c) := by
  have hc : wirtingerDbar (fun _ : ℂ ↦ c) = fun _ ↦ 0 := funext (wirtingerDbar_const c)
  simp [deltaAlphaBeta_def, hc]

@[simp]
lemma deltaAlphaBeta_const_mul (α β c : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    deltaAlphaBeta α β (fun y ↦ c * w y) z = c * deltaAlphaBeta α β w z := by
  have hbar : wirtingerDbar (fun y ↦ c * w y) = fun y ↦ c * wirtingerDbar w y :=
    funext (wirtingerDbar_const_mul c w)
  rw [deltaAlphaBeta_def, hbar, wirtingerDz_const_mul, wirtingerDz_const_mul, deltaAlphaBeta_def]
  dsimp only; ring

@[simp]
lemma deltaAlphaBeta_neg (α β : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    deltaAlphaBeta α β (fun y ↦ -w y) z = -deltaAlphaBeta α β w z := by
  simpa only [neg_one_mul] using deltaAlphaBeta_const_mul α β (-1) w z

lemma deltaAlphaBeta_add {α β : ℂ} {w₁ w₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : ContDiffAt ℝ 2 w₁ z) (h₂ : ContDiffAt ℝ 2 w₂ z) :
    deltaAlphaBeta α β (fun y ↦ w₁ y + w₂ y) z =
      deltaAlphaBeta α β w₁ z + deltaAlphaBeta α β w₂ z := by
  have h1d : DifferentiableAt ℝ w₁ z := h₁.differentiableAt (by norm_num)
  have h2d : DifferentiableAt ℝ w₂ z := h₂.differentiableAt (by norm_num)
  have hbar_ev : wirtingerDbar (fun y ↦ w₁ y + w₂ y) =ᶠ[𝓝 z]
      fun y ↦ wirtingerDbar w₁ y + wirtingerDbar w₂ y := by
    filter_upwards [(h₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num),
      (h₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)]
      with y hy1 hy2
    exact wirtingerDbar_add hy1 hy2
  rw [deltaAlphaBeta_def, wirtingerDz_congr_nhds hbar_ev,
    wirtingerDz_add (differentiableAt_wirtingerDbar h₁) (differentiableAt_wirtingerDbar h₂),
    wirtingerDz_add h1d h2d, wirtingerDbar_add h1d h2d, deltaAlphaBeta_def, deltaAlphaBeta_def]
  ring

lemma deltaAlphaBeta_sub {α β : ℂ} {w₁ w₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : ContDiffAt ℝ 2 w₁ z) (h₂ : ContDiffAt ℝ 2 w₂ z) :
    deltaAlphaBeta α β (fun y ↦ w₁ y - w₂ y) z =
      deltaAlphaBeta α β w₁ z - deltaAlphaBeta α β w₂ z := by
  have hfun : (fun y ↦ w₁ y - w₂ y) = fun y ↦ w₁ y + (-w₂ y) := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hfun, deltaAlphaBeta_add h₁ h₂.neg, deltaAlphaBeta_neg]; ring

lemma deltaAlphaBeta_comp_mul (α β : ℂ) (w : ℂ → ℂ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    deltaAlphaBeta α β (fun y ↦ w (y * c)) z = deltaAlphaBeta α β w (z * c) := by
  have hbar : wirtingerDbar (fun y ↦ w (y * c)) = fun y ↦ star c * wirtingerDbar w (y * c) :=
    funext fun y ↦ wirtingerDbar_comp_mul w y c
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hc, Complex.ofReal_one, one_pow]
  have hnorm : ‖z * c‖ = ‖z‖ := by rw [norm_mul, hc, mul_one]
  rw [deltaAlphaBeta_def, hbar, wirtingerDz_const_mul, wirtingerDz_comp_mul,
    wirtingerDz_comp_mul, deltaAlphaBeta_def, hnorm]
  dsimp only
  calc ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (star c * (c * wirtingerDz (wirtingerDbar w) (z * c))) +
      α * z * (c * wirtingerDz w (z * c)) +
      β * star z * (star c * wirtingerDbar w (z * c)) - α * β * w (z * c)
      = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((star c * c) * wirtingerDz (wirtingerDbar w) (z * c)) +
          α * (z * c) * wirtingerDz w (z * c) +
          β * star (z * c) * wirtingerDbar w (z * c) - α * β * w (z * c) := by
            rw [star_mul]; ring
    _ = _ := by rw [hcc, one_mul]

lemma deltaAlphaBeta_zero_zero_eq_laplacian {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z) :
    deltaAlphaBeta 0 0 w z = ((1 - ‖z‖ ^ 2 : ℝ) / 4 : ℂ) * Laplacian.laplacian w z := by
  rw [deltaAlphaBeta_def, wirtingerDz_wirtingerDbar_eq_quarter_laplacian hw]; push_cast; ring

lemma deltaAlphaBeta_eq_laplacian_add {α β : ℂ} {w : ℂ → ℂ} {z : ℂ}
    (hw : ContDiffAt ℝ 2 w z) :
    deltaAlphaBeta α β w z =
      ((1 - ‖z‖ ^ 2 : ℝ) / 4 : ℂ) * Laplacian.laplacian w z +
        α * z * wirtingerDz w z + β * star z * wirtingerDbar w z - α * β * w z := by
  rw [deltaAlphaBeta_def, wirtingerDz_wirtingerDbar_eq_quarter_laplacian hw]; push_cast; ring

/-- Conjugation law for $\Delta_{\alpha,\beta}$: for complex parameters $\alpha, \beta \in
\mathbb{C}$ and $w$ of class $C^2$ at $z$,
$\Delta_{\overline{\beta},\overline{\alpha}}(\overline{w})(z) =
\overline{\Delta_{\alpha,\beta} w(z)}$. -/
theorem deltaAlphaBeta_conj {α β : ℂ} {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z) :
    deltaAlphaBeta (star β) (star α) (fun y ↦ star (w y)) z =
      star (deltaAlphaBeta α β w z) := by
  have hbar : wirtingerDbar (fun y ↦ star (w y)) = fun y ↦ star (wirtingerDz w y) :=
    funext fun y ↦ wirtingerDbar_conj w y
  rw [deltaAlphaBeta_def, hbar, wirtingerDz_conj, ← wirtingerDz_wirtingerDbar_comm hw,
    wirtingerDz_conj, deltaAlphaBeta_def]
  dsimp only
  simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- Real-parameter conjugation law for $\Delta_{\alpha,\beta}$: for $\alpha, \beta \in \mathbb{R}$
and $w$ of class $C^2$ at $z$,
$\Delta_{\beta,\alpha}(\overline{w})(z) = \overline{\Delta_{\alpha,\beta} w(z)}$. -/
theorem deltaAlphaBeta_conj_ofReal {α β : ℝ} {w : ℂ → ℂ} {z : ℂ} (hw : ContDiffAt ℝ 2 w z) :
    deltaAlphaBeta (β : ℂ) (α : ℂ) (fun y ↦ star (w y)) z =
      star (deltaAlphaBeta (α : ℂ) (β : ℂ) w z) := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using
    deltaAlphaBeta_conj (α := (α : ℂ)) (β := (β : ℂ)) hw

/-- A function $w : \mathbb{C} \to \mathbb{C}$ is $(\alpha,\beta)$-harmonic on the open unit disk
$\mathbb{D}$ if $w \in C^2(\mathbb{D})$ and $\Delta_{\alpha,\beta} w = 0$ on $\mathbb{D}$. -/
def IsAlphaBetaHarmonic (α β : ℂ) (w : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 2 w (Metric.ball (0 : ℂ) 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, deltaAlphaBeta α β w z = 0

lemma isAlphaBetaHarmonic_def (α β : ℂ) (w : ℂ → ℂ) :
    IsAlphaBetaHarmonic α β w ↔
      ContDiffOn ℝ 2 w (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, deltaAlphaBeta α β w z = 0 := Iff.rfl

@[simp, grind =]
lemma isAlphaBetaHarmonic_iff {α β : ℂ} {w : ℂ → ℂ} :
    IsAlphaBetaHarmonic α β w ↔
      ContDiffOn ℝ 2 w (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, deltaAlphaBeta α β w z = 0 := Iff.rfl

lemma IsAlphaBetaHarmonic.contDiffOn {α β : ℂ} {w : ℂ → ℂ} (hw : IsAlphaBetaHarmonic α β w) :
    ContDiffOn ℝ 2 w (Metric.ball (0 : ℂ) 1) := hw.1

lemma IsAlphaBetaHarmonic.delta_eq_zero {α β : ℂ} {w : ℂ → ℂ} (hw : IsAlphaBetaHarmonic α β w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deltaAlphaBeta α β w z = 0 := hw.2 z hz

lemma IsAlphaBetaHarmonic.continuousOn {α β : ℂ} {w : ℂ → ℂ} (hw : IsAlphaBetaHarmonic α β w) :
    ContinuousOn w (Metric.ball (0 : ℂ) 1) := hw.contDiffOn.continuousOn

lemma isAlphaBetaHarmonic_zero (α β : ℂ) : IsAlphaBetaHarmonic α β 0 :=
  ⟨contDiffOn_const, fun z _ ↦ deltaAlphaBeta_zero α β z⟩

lemma IsAlphaBetaHarmonic.const_mul {α β : ℂ} {w : ℂ → ℂ} (c : ℂ)
    (hw : IsAlphaBetaHarmonic α β w) : IsAlphaBetaHarmonic α β (fun z ↦ c * w z) :=
  ⟨contDiffOn_const.mul hw.contDiffOn,
    fun z hz ↦ by rw [deltaAlphaBeta_const_mul, hw.delta_eq_zero hz, mul_zero]⟩

lemma IsAlphaBetaHarmonic.add {α β : ℂ} {w₁ w₂ : ℂ → ℂ}
    (h₁ : IsAlphaBetaHarmonic α β w₁) (h₂ : IsAlphaBetaHarmonic α β w₂) :
    IsAlphaBetaHarmonic α β (fun z ↦ w₁ z + w₂ z) := by
  refine ⟨h₁.contDiffOn.add h₂.contDiffOn, fun z hz ↦ ?_⟩
  rw [deltaAlphaBeta_add (h₁.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz))
      (h₂.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)),
    h₁.delta_eq_zero hz, h₂.delta_eq_zero hz, add_zero]

lemma IsAlphaBetaHarmonic.comp_mul {α β : ℂ} {w : ℂ → ℂ} (hw : IsAlphaBetaHarmonic α β w)
    {c : ℂ} (hc : ‖c‖ = 1) : IsAlphaBetaHarmonic α β (fun z ↦ w (z * c)) := by
  have hmaps : MapsTo (fun z : ℂ ↦ z * c) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, hc] using hz
  refine ⟨hw.contDiffOn.comp (contDiffOn_id.mul contDiffOn_const) hmaps, fun z hz ↦ ?_⟩
  rw [deltaAlphaBeta_comp_mul α β w hc z]
  exact hw.delta_eq_zero (hmaps hz)

/-- Conjugation symmetry of $(\alpha,\beta)$-harmonicity: $w$ is $(\alpha,\beta)$-harmonic on
$\mathbb{D}$ if and only if $\overline{w}$ is $(\overline{\beta},\overline{\alpha})$-harmonic on
$\mathbb{D}$. -/
theorem IsAlphaBetaHarmonic.conj {α β : ℂ} {w : ℂ → ℂ} :
    IsAlphaBetaHarmonic (star β) (star α) (fun z ↦ star (w z)) ↔
      IsAlphaBetaHarmonic α β w := by
  constructor <;> intro hw
  · have hcd : ContDiffOn ℝ 2 w (Metric.ball (0 : ℂ) 1) :=
      (Complex.conjCLE.contDiff.comp_contDiffOn hw.contDiffOn).congr fun x _ ↦ by simp
    refine ⟨hcd, fun z hz ↦ ?_⟩
    have hconj := deltaAlphaBeta_conj (α := α) (β := β) (hcd.contDiffAt (isOpen_ball.mem_nhds hz))
    rw [hw.delta_eq_zero hz] at hconj
    exact star_eq_zero.mp hconj.symm
  · refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hw.contDiffOn, fun z hz ↦ ?_⟩
    rw [deltaAlphaBeta_conj (hw.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)),
      hw.delta_eq_zero hz, star_zero]

/-- For real parameters $\alpha, \beta \in \mathbb{R}$, $w$ is $(\alpha,\beta)$-harmonic on
$\mathbb{D}$ if and only if $\overline{w}$ is $(\beta,\alpha)$-harmonic on $\mathbb{D}$. -/
theorem IsAlphaBetaHarmonic.conj_ofReal {α β : ℝ} {w : ℂ → ℂ} :
    IsAlphaBetaHarmonic (β : ℂ) (α : ℂ) (fun z ↦ star (w z)) ↔
      IsAlphaBetaHarmonic (α : ℂ) (β : ℂ) w := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using
    (IsAlphaBetaHarmonic.conj (α := (α : ℂ)) (β := (β : ℂ)) (w := w))

private lemma norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl

private lemma wirtingerDz_norm_sq (z : ℂ) :
    wirtingerDz (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) z = star z := by
  have h1 : (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ y * star y :=
    funext norm_sq_eq_mul_star
  have hstar : DifferentiableAt ℝ (fun y : ℂ ↦ star y) z := Complex.conjCLE.differentiableAt
  rw [h1, wirtingerDz_mul differentiableAt_fun_id hstar,
    wirtingerDz_star, mul_zero, zero_add, wirtingerDz_fun_id, mul_one]

private lemma wirtingerDbar_norm_sq (z : ℂ) :
    wirtingerDbar (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) z = z := by
  have h1 : (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = fun y ↦ y * star y :=
    funext norm_sq_eq_mul_star
  have hstar : DifferentiableAt ℝ (fun y : ℂ ↦ star y) z := Complex.conjCLE.differentiableAt
  rw [h1, wirtingerDbar_mul differentiableAt_fun_id hstar,
    wirtingerDbar_star, mul_one, wirtingerDbar_fun_id, mul_zero, add_zero]

/-- Non-vacuity benchmark: for every $\beta \in \mathbb{C}$, $w(z) = 1 + \beta |z|^2$ is
$(1,\beta)$-harmonic on $\mathbb{D}$. -/
theorem isAlphaBetaHarmonic_one_beta_canonical (β : ℂ) :
    IsAlphaBetaHarmonic 1 β (fun z : ℂ ↦ 1 + β * ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have hnorm_sq : ContDiff ℝ 2 (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  have hwcd : ContDiff ℝ 2 (fun z : ℂ ↦ 1 + β * ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
    contDiff_const.add (contDiff_const.mul hnorm_sq)
  refine ⟨hwcd.contDiffOn, fun z _ ↦ ?_⟩
  rw [deltaAlphaBeta_add contDiffAt_const (contDiffAt_const.mul hnorm_sq.contDiffAt),
    deltaAlphaBeta_const, deltaAlphaBeta_const_mul, deltaAlphaBeta_def]
  have hbar_fun : wirtingerDbar (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = id :=
    funext wirtingerDbar_norm_sq
  rw [hbar_fun, wirtingerDz_id, wirtingerDz_norm_sq, norm_sq_eq_mul_star]
  change -(1 * β * 1) + β * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * 1 + 1 * z * star z + β * star z * z -
    1 * β * (z * star z)) = 0
  rw [Complex.ofReal_sub, Complex.ofReal_one, norm_sq_eq_mul_star]
  ring

/-- Counterexample showing that for complex parameters $\alpha, \beta \in \mathbb{C}$,
$(\alpha,\beta)$-harmonicity of $w$ does not imply $(\beta,\alpha)$-harmonicity of $\overline{w}$
without conjugating $\alpha$ and $\beta$: taking $\alpha = 1$, $\beta = i$, and
$w(z) = 1 + i |z|^2$, $w$ is $(1,i)$-harmonic on $\mathbb{D}$ while
$\Delta_{i,1}(\overline{w})(0) = -2i \ne 0$. -/
theorem not_isAlphaBetaHarmonic_conj_counterexample :
    ∃ (α β : ℂ) (w : ℂ → ℂ),
      IsAlphaBetaHarmonic α β w ∧ ¬ IsAlphaBetaHarmonic β α (fun z ↦ star (w z)) := by
  refine ⟨1, Complex.I, fun z : ℂ ↦ 1 + Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ),
    isAlphaBetaHarmonic_one_beta_canonical Complex.I, fun hbad ↦ ?_⟩
  have h0 : deltaAlphaBeta Complex.I 1
      (fun z : ℂ ↦ star (1 + Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ))) 0 = 0 :=
    hbad.delta_eq_zero (mem_ball_self zero_lt_one)
  have hns : ∀ z : ℂ,
      star (1 + Complex.I * ((‖z‖ ^ 2 : ℝ) : ℂ)) = 1 + (-Complex.I) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; simp
  have hnorm_sq : ContDiff ℝ 2 (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  have hbar_fun : wirtingerDbar (fun y : ℂ ↦ ((‖y‖ ^ 2 : ℝ) : ℂ)) = id :=
    funext wirtingerDbar_norm_sq
  simp_rw [hns] at h0
  rw [deltaAlphaBeta_add contDiffAt_const (contDiffAt_const.mul hnorm_sq.contDiffAt),
    deltaAlphaBeta_const, deltaAlphaBeta_const_mul, deltaAlphaBeta_def, hbar_fun,
    wirtingerDz_id] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Complex.ofReal_one, mul_one, mul_zero, zero_mul, add_zero, Complex.ofReal_zero,
    star_zero, id_eq] at h0
  have hcontra : (-2 : ℂ) * Complex.I = 0 := by linear_combination h0
  exact absurd (mul_eq_zero.mp hcontra) (by simp)

/-- Classical harmonic characterization: $w$ is $(0,0)$-harmonic on $\mathbb{D}$ if and only if
$w$ is harmonic on `Metric.ball (0 : ℂ) 1` in Mathlib's `InnerProductSpace.HarmonicOnNhd`. -/
theorem isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd {w : ℂ → ℂ} :
    IsAlphaBetaHarmonic 0 0 w ↔ HarmonicOnNhd w (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro hw z hz
    refine ⟨hw.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz),
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ ?_⟩
    have hycd : ContDiffAt ℝ 2 w y := hw.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hy)
    have hzero := hw.delta_eq_zero hy
    rw [deltaAlphaBeta_zero_zero_eq_laplacian hycd] at hzero
    have hyn : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hlt : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    have hne : ((1 - ‖y‖ ^ 2 : ℝ) / 4 : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne') (by norm_num)
    exact (mul_eq_zero.mp hzero).resolve_left hne
  · intro hw
    refine ⟨hw.contDiffOn, fun z hz ↦ ?_⟩
    rw [deltaAlphaBeta_zero_zero_eq_laplacian (hw z hz).1, (hw z hz).2.self_of_nhds,
      Pi.zero_apply, mul_zero]

/-- An $\alpha$-harmonic function on $\mathbb{D}$ is a $(0, \alpha)$-harmonic function. -/
def IsAlphaHarmonic (α : ℝ) (w : ℂ → ℂ) : Prop :=
  IsAlphaBetaHarmonic 0 (α : ℂ) w

lemma isAlphaHarmonic_def (α : ℝ) (w : ℂ → ℂ) :
    IsAlphaHarmonic α w ↔ IsAlphaBetaHarmonic 0 (α : ℂ) w := Iff.rfl

@[simp, grind =]
lemma isAlphaHarmonic_iff {α : ℝ} {w : ℂ → ℂ} :
    IsAlphaHarmonic α w ↔ IsAlphaBetaHarmonic 0 (α : ℂ) w := Iff.rfl

/-- A real-kernel $\alpha$-harmonic function on $\mathbb{D}$ is an
$(\alpha/2, \alpha/2)$-harmonic function. -/
def IsRealKernelAlphaHarmonic (α : ℝ) (w : ℂ → ℂ) : Prop :=
  IsAlphaBetaHarmonic ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) w

lemma isRealKernelAlphaHarmonic_def (α : ℝ) (w : ℂ → ℂ) :
    IsRealKernelAlphaHarmonic α w ↔
      IsAlphaBetaHarmonic ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) w := Iff.rfl

@[simp, grind =]
lemma isRealKernelAlphaHarmonic_iff {α : ℝ} {w : ℂ → ℂ} :
    IsRealKernelAlphaHarmonic α w ↔
      IsAlphaBetaHarmonic ((α / 2 : ℝ) : ℂ) ((α / 2 : ℝ) : ℂ) w := Iff.rfl

lemma isAlphaHarmonic_zero_iff_harmonicOnNhd {w : ℂ → ℂ} :
    IsAlphaHarmonic 0 w ↔ HarmonicOnNhd w (Metric.ball (0 : ℂ) 1) := by
  simpa using isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd (w := w)

lemma isRealKernelAlphaHarmonic_zero_iff_harmonicOnNhd {w : ℂ → ℂ} :
    IsRealKernelAlphaHarmonic 0 w ↔ HarmonicOnNhd w (Metric.ball (0 : ℂ) 1) := by
  simpa using isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd (w := w)

end AlphaBetaHarmonic

/-! ### 3. Dirichlet Boundary Condition on $\mathbb{T}$ -/

section DirichletBoundary

private lemma exists_mem_Icc_two_pi_exp_eq {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp ((θ : ℂ) * Complex.I) = ζ := by
  have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hexp : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ζ
  have harg := Complex.arg_mem_Ioc ζ
  rcases le_or_gt 0 (Complex.arg ζ) with h0 | h0
  · exact ⟨Complex.arg ζ, ⟨h0, harg.2.trans (by linarith [Real.pi_pos])⟩, hexp⟩
  · refine ⟨Complex.arg ζ + 2 * Real.pi, ⟨by linarith [harg.1], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp]

/-- Uniform convergence $w_r \to f$ in $C(\mathbb{T})$ as $r \to 1^-$, where
$w_r(\zeta) = w(r \zeta)$ for $\zeta \in \mathbb{T}$. -/
def TendstoUniformlyOnCircle (w f : ℂ → ℂ) : Prop :=
  TendstoUniformlyOn (fun (r : ℝ) (ζ : ℂ) ↦ w ((r : ℂ) * ζ)) f
    (nhdsWithin 1 (Set.Iio 1)) (Metric.sphere (0 : ℂ) 1)

lemma tendstoUniformlyOnCircle_def (w f : ℂ → ℂ) :
    TendstoUniformlyOnCircle w f ↔
      TendstoUniformlyOn (fun (r : ℝ) (ζ : ℂ) ↦ w ((r : ℂ) * ζ)) f
        (nhdsWithin 1 (Set.Iio 1)) (Metric.sphere (0 : ℂ) 1) := Iff.rfl

theorem tendstoUniformlyOnCircle_iff_forall_lt (w f : ℂ → ℂ) :
    TendstoUniformlyOnCircle w f ↔
      ∀ ε > 0, ∃ δ : ℝ, δ < 1 ∧ ∀ r ∈ Set.Ico δ 1, ∀ θ : ℝ,
        ‖w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          f (Complex.exp ((θ : ℂ) * Complex.I))‖ < ε := by
  rw [tendstoUniformlyOnCircle_def, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    have hev := h ε hε
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset] at hev
    rcases hev with ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun r hr θ ↦ ?_⟩
    have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    simpa [dist_eq_norm, norm_sub_rev] using hsub hr (Complex.exp ((θ : ℂ) * Complex.I)) hmem
  · intro h ε hε
    rcases h ε hε with ⟨δ, hδ, hbound⟩
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset]
    refine ⟨δ, hδ, fun r hr ζ hζ ↦ ?_⟩
    obtain ⟨θ, _, rfl⟩ := exists_mem_Icc_two_pi_exp_eq hζ
    simpa [dist_eq_norm, norm_sub_rev] using hbound r hr θ

theorem tendstoUniformlyOnCircle_iff_tendstoUniformlyOn_Icc (w f : ℂ → ℂ) :
    TendstoUniformlyOnCircle w f ↔
      TendstoUniformlyOn (fun (r : ℝ) (θ : ℝ) ↦ w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (fun θ ↦ f (Complex.exp ((θ : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (Set.Icc 0 (2 * Real.pi)) := by
  rw [tendstoUniformlyOnCircle_iff_forall_lt, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨δ, hδ, hbound⟩
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset]
    exact ⟨δ, hδ, fun r hr θ _ ↦ by simpa [dist_eq_norm, norm_sub_rev] using hbound r hr θ⟩
  · intro h ε hε
    have hev := h ε hε
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset] at hev
    rcases hev with ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun r hr θ ↦ ?_⟩
    have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    obtain ⟨θ', hθ', heq⟩ := exists_mem_Icc_two_pi_exp_eq hmem
    simpa [heq, dist_eq_norm, norm_sub_rev] using hsub hr θ' hθ'

theorem tendstoUniformlyOnCircle_iff_tendsto_iSup {w f : ℂ → ℂ}
    (hw : ContinuousOn w (Metric.ball (0 : ℂ) 1))
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) :
    TendstoUniformlyOnCircle w f ↔
      Filter.Tendsto
        (fun r : ℝ ↦ ⨆ θ : ℝ,
          ‖w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            f (Complex.exp ((θ : ℂ) * Complex.I))‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hbdd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      BddAbove (Set.range fun θ : ℝ ↦
        ‖w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          f (Complex.exp ((θ : ℂ) * Complex.I))‖) := by
    intro r hr
    have hw_cont : Continuous (fun θ : ℝ ↦ w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
      hw.comp_continuous (by fun_prop) fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
    have hf_cont : Continuous (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) :=
      hf.comp_continuous (by fun_prop) fun θ ↦ by simp
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
        (hw_cont.sub hf_cont).norm.continuousOn
    refine ⟨M, ?_⟩
    rintro _ ⟨θ, rfl⟩
    have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    obtain ⟨θ', hθ', heq⟩ := exists_mem_Icc_two_pi_exp_eq hmem
    simpa [heq, Real.norm_of_nonneg (norm_nonneg _)] using hM θ' hθ'
  rw [tendstoUniformlyOnCircle_iff_forall_lt, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨δ, hδ, hbound⟩
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset]
    refine ⟨max δ (1 / 2), max_lt hδ (by norm_num), fun r hr ↦ ?_⟩
    have hr_mem : r ∈ Set.Ico δ 1 := ⟨le_trans (le_max_left _ _) hr.1, hr.2⟩
    have hle : (⨆ θ : ℝ, ‖w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        f (Complex.exp ((θ : ℂ) * Complex.I))‖) ≤ ε / 2 :=
      ciSup_le fun θ ↦ (hbound r hr_mem θ).le
    change dist (⨆ θ : ℝ, ‖w ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      f (Complex.exp ((θ : ℂ) * Complex.I))‖) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    linarith
  · intro h ε hε
    have hev := h ε hε
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset] at hev
    rcases hev with ⟨δ, hδ, hsub⟩
    refine ⟨max δ (1 / 2), max_lt hδ (by norm_num), fun r hr θ ↦ ?_⟩
    have hr_pos : 0 < r := by linarith [le_trans (le_max_right δ (1 / 2)) hr.1]
    have hlt : dist (⨆ θ' : ℝ, ‖w ((r : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I)) -
        f (Complex.exp ((θ' : ℂ) * Complex.I))‖) 0 < ε :=
      hsub ⟨le_trans (le_max_left _ _) hr.1, hr.2⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)] at hlt
    exact (le_ciSup (hbdd r ⟨hr_pos, hr.2⟩) θ).trans_lt hlt

lemma TendstoUniformlyOnCircle.conj {w f : ℂ → ℂ} (h : TendstoUniformlyOnCircle w f) :
    TendstoUniformlyOnCircle (fun z ↦ star (w z)) (fun ζ ↦ star (f ζ)) := by
  rw [tendstoUniformlyOnCircle_iff_forall_lt] at h ⊢
  intro ε hε
  rcases h ε hε with ⟨δ, hδ, hbound⟩
  exact ⟨δ, hδ, fun r hr θ ↦ by simpa only [← star_sub, norm_star] using hbound r hr θ⟩

lemma TendstoUniformlyOnCircle.const_mul {w f : ℂ → ℂ} (c : ℂ)
    (h : TendstoUniformlyOnCircle w f) :
    TendstoUniformlyOnCircle (fun z ↦ c * w z) (fun ζ ↦ c * f ζ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [tendstoUniformlyOnCircle_iff_forall_lt]
    exact fun ε hε ↦ ⟨0, zero_lt_one, fun _ _ _ ↦ by simpa using hε⟩
  rw [tendstoUniformlyOnCircle_iff_forall_lt] at h ⊢
  intro ε hε
  rcases h (ε / ‖c‖) (div_pos hε (norm_pos_iff.mpr hc)) with ⟨δ, hδ, hbound⟩
  refine ⟨δ, hδ, fun r hr θ ↦ ?_⟩
  rw [← mul_sub, norm_mul]
  exact (mul_lt_mul_of_pos_left (hbound r hr θ) (norm_pos_iff.mpr hc)).trans_eq
    (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc))

lemma tendstoUniformlyOnCircle_const (c : ℂ) :
    TendstoUniformlyOnCircle (fun _ ↦ c) (fun _ ↦ c) := by
  rw [tendstoUniformlyOnCircle_iff_forall_lt]
  exact fun ε hε ↦ ⟨0, zero_lt_one, fun _ _ _ ↦ by simpa using hε⟩

/-- Solution predicate for the $(\alpha,\beta)$-harmonic Dirichlet boundary value problem on
$\mathbb{D}$ with continuous boundary data $f \in C(\mathbb{T})$. -/
def SolvesAlphaBetaDirichlet (α β : ℂ) (w f : ℂ → ℂ) : Prop :=
  IsAlphaBetaHarmonic α β w ∧ ContinuousOn f (Metric.sphere (0 : ℂ) 1) ∧
    TendstoUniformlyOnCircle w f

lemma solvesAlphaBetaDirichlet_def (α β : ℂ) (w f : ℂ → ℂ) :
    SolvesAlphaBetaDirichlet α β w f ↔
      IsAlphaBetaHarmonic α β w ∧ ContinuousOn f (Metric.sphere (0 : ℂ) 1) ∧
        TendstoUniformlyOnCircle w f := Iff.rfl

@[simp, grind =]
lemma solvesAlphaBetaDirichlet_iff {α β : ℂ} {w f : ℂ → ℂ} :
    SolvesAlphaBetaDirichlet α β w f ↔
      IsAlphaBetaHarmonic α β w ∧ ContinuousOn f (Metric.sphere (0 : ℂ) 1) ∧
        TendstoUniformlyOnCircle w f := Iff.rfl

lemma SolvesAlphaBetaDirichlet.isAlphaBetaHarmonic {α β : ℂ} {w f : ℂ → ℂ}
    (h : SolvesAlphaBetaDirichlet α β w f) : IsAlphaBetaHarmonic α β w := h.1

lemma SolvesAlphaBetaDirichlet.continuousOn {α β : ℂ} {w f : ℂ → ℂ}
    (h : SolvesAlphaBetaDirichlet α β w f) : ContinuousOn f (Metric.sphere (0 : ℂ) 1) := h.2.1

lemma SolvesAlphaBetaDirichlet.tendstoUniformlyOnCircle {α β : ℂ} {w f : ℂ → ℂ}
    (h : SolvesAlphaBetaDirichlet α β w f) : TendstoUniformlyOnCircle w f := h.2.2

lemma SolvesAlphaBetaDirichlet.conj {α β : ℂ} {w f : ℂ → ℂ}
    (h : SolvesAlphaBetaDirichlet α β w f) :
    SolvesAlphaBetaDirichlet (star β) (star α) (fun z ↦ star (w z)) (fun ζ ↦ star (f ζ)) :=
  ⟨IsAlphaBetaHarmonic.conj.mpr h.isAlphaBetaHarmonic,
    Complex.conjCLE.continuous.comp_continuousOn h.continuousOn,
    h.tendstoUniformlyOnCircle.conj⟩

lemma solvesAlphaBetaDirichlet_zero_zero_const (c : ℂ) :
    SolvesAlphaBetaDirichlet 0 0 (fun _ ↦ c) (fun _ ↦ c) :=
  ⟨isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd.mpr (harmonicOnNhd_const c),
    continuousOn_const, tendstoUniformlyOnCircle_const c⟩

end DirichletBoundary

/-! ### 4. Circle Probability Measure, $L^p(\mathbb{T})$, Integral Means, and Hardy Spaces -/

section CircleMeasureAndHardy

/-- The normalized Lebesgue probability measure $\frac{d\theta}{2\pi}$ on $(0, 2\pi]$. -/
noncomputable def circleProbMeasure : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi)⁻¹) • MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))

lemma circleProbMeasure_def :
    circleProbMeasure =
      (ENNReal.ofReal (2 * Real.pi)⁻¹) •
        MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)) := rfl

lemma circleProbMeasure_univ : circleProbMeasure Set.univ = 1 := by
  rw [circleProbMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

instance instIsProbabilityMeasureCircleProbMeasure :
    MeasureTheory.IsProbabilityMeasure circleProbMeasure := ⟨circleProbMeasure_univ⟩

lemma lintegral_circleProbMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ θ, f θ ∂circleProbMeasure =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), f θ := by
  rw [circleProbMeasure_def, lintegral_smul_measure, smul_eq_mul]

lemma integral_circleProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ θ, f θ ∂circleProbMeasure =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
  rw [circleProbMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.two_pi_pos.le),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

lemma aestronglyMeasurable_circleProbMeasure_iff {E : Type*} [TopologicalSpace E] {f : ℝ → E} :
    AEStronglyMeasurable f circleProbMeasure ↔
      AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
  have hc0 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  rw [circleProbMeasure_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure _⟩
  have hinv : (ENNReal.ofReal (2 * Real.pi)⁻¹)⁻¹ •
      ((ENNReal.ofReal (2 * Real.pi)⁻¹) •
        MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) =
      MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]
  simpa only [hinv] using h.smul_measure (ENNReal.ofReal (2 * Real.pi)⁻¹)⁻¹

lemma integrable_circleProbMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable f circleProbMeasure ↔
      IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) := by
  have hc0 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  rw [circleProbMeasure_def, integrable_smul_measure hc0 ENNReal.ofReal_ne_top,
    intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  rfl

/-- The $L^p(\mathbb{T})$ norm $\|f\|_{L^p}$ with respect to normalized arc-length measure
$\frac{d\theta}{2\pi}$ on $\mathbb{T}$. -/
noncomputable def circleLpNorm (f : ℂ → ℂ) (p : ℝ≥0∞) : ℝ :=
  (MeasureTheory.eLpNorm
    (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure).toReal

lemma circleLpNorm_def (f : ℂ → ℂ) (p : ℝ≥0∞) :
    circleLpNorm f p =
      (MeasureTheory.eLpNorm
        (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure).toReal := rfl

/-- Membership in $L^p(\mathbb{T})$ with respect to `circleProbMeasure`. -/
def MemCircleLp (f : ℂ → ℂ) (p : ℝ≥0∞) : Prop :=
  MeasureTheory.MemLp (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure

lemma memCircleLp_def (f : ℂ → ℂ) (p : ℝ≥0∞) :
    MemCircleLp f p ↔
      MeasureTheory.MemLp
        (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure := Iff.rfl

@[simp, grind =]
lemma memCircleLp_iff {f : ℂ → ℂ} {p : ℝ≥0∞} :
    MemCircleLp f p ↔
      MeasureTheory.MemLp
        (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure := Iff.rfl

lemma circleLpNorm_nonneg (f : ℂ → ℂ) (p : ℝ≥0∞) : 0 ≤ circleLpNorm f p :=
  ENNReal.toReal_nonneg

@[simp]
lemma circleLpNorm_zero (p : ℝ≥0∞) : circleLpNorm 0 p = 0 := by simp [circleLpNorm_def]

@[simp]
lemma circleLpNorm_neg (f : ℂ → ℂ) (p : ℝ≥0∞) : circleLpNorm (-f) p = circleLpNorm f p := by
  have h : (fun θ : ℝ ↦ (-f) (Complex.exp ((θ : ℂ) * Complex.I))) =
      -(fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) := rfl
  rw [circleLpNorm_def, h, toReal_eLpNorm, lpNorm_neg, ← toReal_eLpNorm, circleLpNorm_def]

lemma circleLpNorm_conj (f : ℂ → ℂ) (p : ℝ≥0∞) :
    circleLpNorm (fun z ↦ star (f z)) p = circleLpNorm f p := by
  rw [circleLpNorm_def, toReal_eLpNorm]
  exact lpNorm_conj (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure

lemma circleLpNorm_const (c : ℂ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    circleLpNorm (fun _ ↦ c) p = ‖c‖ := by
  rw [circleLpNorm_def, toReal_eLpNorm, lpNorm_const hp (IsProbabilityMeasure.ne_zero _),
    measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]

lemma circleLpNorm_const_mul (c : ℂ) (f : ℂ → ℂ) (p : ℝ≥0∞) :
    circleLpNorm (fun z ↦ c * f z) p = ‖c‖ * circleLpNorm f p := by
  have h : (fun θ : ℝ ↦ c * f (Complex.exp ((θ : ℂ) * Complex.I))) =
      c • (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) := rfl
  rw [circleLpNorm_def, h, toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm,
    ← toReal_eLpNorm, circleLpNorm_def]

lemma circleLpNorm_add_le {f g : ℂ → ℂ} {p : ℝ≥0∞} (hf : MemCircleLp f p) (hp : 1 ≤ p) :
    circleLpNorm (fun z ↦ f z + g z) p ≤ circleLpNorm f p + circleLpNorm g p := by
  have h : (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I)) +
      g (Complex.exp ((θ : ℂ) * Complex.I))) =
      (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) +
        (fun θ : ℝ ↦ g (Complex.exp ((θ : ℂ) * Complex.I))) := rfl
  rw [circleLpNorm_def, h, toReal_eLpNorm]
  exact lpNorm_add_le hf hp

theorem circleLpNorm_eq_integral_rpow {f : ℂ → ℂ} {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (hf : AEStronglyMeasurable
      (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure) :
    circleLpNorm f p =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖f (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [circleLpNorm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp₀ hp hf,
    integral_circleProbMeasure, smul_eq_mul, one_div]

theorem circleLpNorm_ofReal_eq_integral_rpow {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable
      (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure) :
    circleLpNorm f (ENNReal.ofReal p) =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖f (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^ (1 / p) := by
  rw [circleLpNorm_eq_integral_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]

theorem circleLpNorm_top_eq_eLpNormEssSup {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable
      (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure) :
    circleLpNorm f ∞ =
      (MeasureTheory.eLpNormEssSup
        (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure).toReal := by
  rw [circleLpNorm_def, eLpNorm_exponent_top hf]

lemma MemCircleLp.continuousOn_sphere {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) 1)) (p : ℝ≥0∞) : MemCircleLp f p := by
  have hcont : Continuous (fun θ : ℝ ↦ f (Complex.exp ((θ : ℂ) * Complex.I))) :=
    hf.comp_continuous (by fun_prop) fun θ ↦ by simp
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun θ ↦ ?_)
  have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  obtain ⟨θ', hθ', heq⟩ := exists_mem_Icc_two_pi_exp_eq hmem
  simpa [heq, Real.norm_of_nonneg (norm_nonneg _)] using hC θ' hθ'

lemma MemCircleLp.mono_exponent {f : ℂ → ℂ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hf : MemCircleLp f q) : MemCircleLp f p := MemLp.mono_exponent hf hpq

lemma circleLpNorm_mono_exponent {f : ℂ → ℂ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hf : MemCircleLp f q) : circleLpNorm f p ≤ circleLpNorm f q := by
  rw [circleLpNorm_def, circleLpNorm_def]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- The circular $L^p$ integral mean $M_p(r, f)$ on $|z| = r$ with respect to normalized
arc-length measure $\frac{d\theta}{2\pi}$. -/
noncomputable def diskIntegralMean (p : ℝ≥0∞) (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (MeasureTheory.eLpNorm
    (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure).toReal

lemma diskIntegralMean_def (p : ℝ≥0∞) (r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMean p r f = (MeasureTheory.eLpNorm
      (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure).toReal :=
  rfl

lemma diskIntegralMean_eq_circleLpNorm (p : ℝ≥0∞) (r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMean p r f = circleLpNorm (fun ζ ↦ f ((r : ℂ) * ζ)) p := rfl

lemma diskIntegralMean_nonneg (p : ℝ≥0∞) (r : ℝ) (f : ℂ → ℂ) :
    0 ≤ diskIntegralMean p r f := ENNReal.toReal_nonneg

@[simp] lemma diskIntegralMean_zero (p : ℝ≥0∞) (r : ℝ) : diskIntegralMean p r 0 = 0 := by
  simp [diskIntegralMean_def]

@[simp] lemma diskIntegralMean_neg (p : ℝ≥0∞) (r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMean p r (-f) = diskIntegralMean p r f :=
  circleLpNorm_neg (fun ζ ↦ f ((r : ℂ) * ζ)) p

lemma diskIntegralMean_conj (p : ℝ≥0∞) (r : ℝ) (f : ℂ → ℂ) :
    diskIntegralMean p r (fun z ↦ star (f z)) = diskIntegralMean p r f :=
  circleLpNorm_conj (fun ζ ↦ f ((r : ℂ) * ζ)) p

lemma diskIntegralMean_const_mul (p : ℝ≥0∞) (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    diskIntegralMean p r (fun z ↦ c * f z) = ‖c‖ * diskIntegralMean p r f :=
  circleLpNorm_const_mul c (fun ζ ↦ f ((r : ℂ) * ζ)) p

theorem diskIntegralMean_eq_integral_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (r : ℝ)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable
      (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure) :
    diskIntegralMean p r f = ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [diskIntegralMean_eq_circleLpNorm]; exact circleLpNorm_eq_integral_rpow hp₀ hp hf

theorem diskIntegralMean_top_eq_eLpNormEssSup (r : ℝ) {f : ℂ → ℂ} (hf : AEStronglyMeasurable
      (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure) :
    diskIntegralMean ∞ r f = (MeasureTheory.eLpNormEssSup
      (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure).toReal := by
  rw [diskIntegralMean_eq_circleLpNorm]; exact circleLpNorm_top_eq_eLpNormEssSup hf

/-- Compatibility between `diskIntegralMean (ENNReal.ofReal p)` and
`Complex.diskIntegralMeanLp p` for $0 < p$ on circle-measurable functions. -/
theorem diskIntegralMean_ofReal_eq_diskIntegralMeanLp {p : ℝ} (hp : 0 < p) (r : ℝ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable
      (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) circleProbMeasure) :
    diskIntegralMean (ENNReal.ofReal p) r f = Complex.diskIntegralMeanLp p r f := by
  rw [diskIntegralMean_eq_circleLpNorm, circleLpNorm_ofReal_eq_integral_rpow hp hf,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, Complex.diskIntegralMeanLp_def]

theorem diskIntegralMean_ofReal_eq_diskIntegralMeanLp_of_continuousOn {p : ℝ} (hp : 0 < p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) :
    diskIntegralMean (ENNReal.ofReal p) r f = Complex.diskIntegralMeanLp p r f :=
  diskIntegralMean_ofReal_eq_diskIntegralMeanLp hp r <| (hf.comp_continuous (by fun_prop) fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2).aestronglyMeasurable

/-- Membership predicate for the generalized Hardy space $H_G^p(\mathbb{D})$ ($0 < p \le \infty$):
measurable functions $f$ on $\mathbb{D}$ whose circular $L^p$ norms on $|z| = r$ are uniformly
bounded for $r \in [0, 1)$. -/
def MemGenHardySpace (f : ℂ → ℂ) (p : ℝ≥0∞) : Prop :=
  Measurable (fun z : Metric.ball (0 : ℂ) 1 ↦ f z) ∧ 0 < p ∧ ∃ M ≥ 0, ∀ r ∈ Set.Ico (0 : ℝ) 1,
    MeasureTheory.eLpNorm (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) p
      circleProbMeasure ≤ ENNReal.ofReal M

lemma memGenHardySpace_def (f : ℂ → ℂ) (p : ℝ≥0∞) :
    MemGenHardySpace f p ↔ Measurable (fun z : Metric.ball (0 : ℂ) 1 ↦ f z) ∧ 0 < p ∧
      ∃ M ≥ 0, ∀ r ∈ Set.Ico (0 : ℝ) 1, MeasureTheory.eLpNorm
        (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure ≤
        ENNReal.ofReal M := Iff.rfl

@[simp, grind =] lemma memGenHardySpace_iff {f : ℂ → ℂ} {p : ℝ≥0∞} :
    MemGenHardySpace f p ↔ Measurable (fun z : Metric.ball (0 : ℂ) 1 ↦ f z) ∧ 0 < p ∧
      ∃ M ≥ 0, ∀ r ∈ Set.Ico (0 : ℝ) 1, MeasureTheory.eLpNorm
        (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure ≤
        ENNReal.ofReal M := Iff.rfl

lemma MemGenHardySpace.measurable_ball {f : ℂ → ℂ} {p : ℝ≥0∞} (hf : MemGenHardySpace f p) :
    Measurable (fun z : Metric.ball (0 : ℂ) 1 ↦ f z) := hf.1

lemma MemGenHardySpace.pos {f : ℂ → ℂ} {p : ℝ≥0∞} (hf : MemGenHardySpace f p) : 0 < p := hf.2.1

theorem memGenHardySpace_iff_diskIntegralMean {f : ℂ → ℂ} {p : ℝ≥0∞} :
    MemGenHardySpace f p ↔ Measurable (fun z : Metric.ball (0 : ℂ) 1 ↦ f z) ∧ 0 < p ∧
      ∃ M ≥ 0, ∀ r ∈ Set.Ico (0 : ℝ) 1,
        MemLp (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) p circleProbMeasure ∧
          diskIntegralMean p r f ≤ M := by
  refine ⟨fun hf ↦ ?_, fun ⟨hm, hp, M, hM, hbound⟩ ↦ ⟨hm, hp, M, hM, fun r hr ↦ ?_⟩⟩
  · rcases hf.2.2 with ⟨M, hM, hbound⟩
    refine ⟨hf.measurable_ball, hf.pos, M, hM, fun r hr ↦ ?_⟩
    have hle := hbound r hr
    refine ⟨hle.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    rw [diskIntegralMean_def]
    exact (ENNReal.toReal_le_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hle |>.trans_eq (ENNReal.toReal_ofReal hM)
  · rcases hbound r hr with ⟨hmem, hle⟩
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hle

lemma memGenHardySpace_of_continuousOn_bounded {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {p : ℝ≥0∞} (hp : 0 < p)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    MemGenHardySpace f p := by
  refine ⟨(continuousOn_iff_continuous_domRestrict.mp hf).measurable, hp, M, hM, fun r hr ↦ ?_⟩
  have hcont : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hf.comp_continuous (by fun_prop) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  have hconst : eLpNorm (fun _ : ℝ ↦ M) p circleProbMeasure ≤ ENNReal.ofReal M := by
    rcases eq_or_ne p ∞ with rfl | hptop
    · rw [eLpNorm_exponent_top aestronglyMeasurable_const]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg hM])
    · rw [eLpNorm_const M hp.ne' (IsProbabilityMeasure.ne_zero _), circleProbMeasure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_of_nonneg hM]
  refine (eLpNorm_mono_real hcont.aestronglyMeasurable fun θ ↦ hbound _ ?_).trans hconst
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2

lemma MemGenHardySpace.mono_exponent {f : ℂ → ℂ} {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (hf : MemGenHardySpace f q) : MemGenHardySpace f p := by
  rcases hf.2.2 with ⟨M, hM, hbound⟩
  exact ⟨hf.measurable_ball, hp, M, hM,
    fun r hr ↦ (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans (hbound r hr)⟩

theorem memGenHardySpace_ofReal_iff_memDiskHardySpace {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 < p) :
    MemGenHardySpace f (ENNReal.ofReal p) ↔ Complex.MemDiskHardySpace f p := by
  rw [Complex.memDiskHardySpace_iff, memGenHardySpace_iff_diskIntegralMean]
  have hcont : ContinuousOn f (Metric.ball (0 : ℂ) 1) := hf.continuousOn
  have hm : Measurable (fun z : Metric.ball (0 : ℂ) 1 ↦ f z) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  refine ⟨fun ⟨_, _, M, hM, hbound⟩ ↦ ⟨hf, hp, M, hM, fun r hr ↦ by
    rw [← diskIntegralMean_ofReal_eq_diskIntegralMeanLp_of_continuousOn hp hr hcont]
    exact (hbound r hr).2⟩, fun ⟨_, _, M, hM, hbound⟩ ↦
    ⟨hm, ENNReal.ofReal_pos.mpr hp, M, hM, fun r hr ↦ ?_⟩⟩
  have hcirc : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hcont.comp_continuous (by fun_prop) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcirc.continuousOn
  refine ⟨MemLp.of_bound hcirc.aestronglyMeasurable C (Eventually.of_forall fun θ ↦ ?_), by
    rw [diskIntegralMean_ofReal_eq_diskIntegralMeanLp_of_continuousOn hp hr hcont]
    exact hbound r hr⟩
  obtain ⟨θ', hθ', heq⟩ := exists_mem_Icc_two_pi_exp_eq (by simp : Complex.exp ((θ : ℂ) * Complex.I)
    ∈ Metric.sphere (0 : ℂ) 1)
  have heq' : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) := by rw [heq]
  simpa [heq', Real.norm_of_nonneg (norm_nonneg _)] using hC θ' hθ'

/-- Membership predicate for the $(\alpha,\beta)$-harmonic Hardy space
$h_{\alpha,\beta}^p(\mathbb{D})$. -/
def MemAlphaBetaHardySpace (α β : ℂ) (w : ℂ → ℂ) (p : ℝ≥0∞) : Prop :=
  IsAlphaBetaHarmonic α β w ∧ MemGenHardySpace w p

lemma memAlphaBetaHardySpace_def (α β : ℂ) (w : ℂ → ℂ) (p : ℝ≥0∞) :
    MemAlphaBetaHardySpace α β w p ↔ IsAlphaBetaHarmonic α β w ∧ MemGenHardySpace w p := Iff.rfl

@[simp, grind =] lemma memAlphaBetaHardySpace_iff {α β : ℂ} {w : ℂ → ℂ} {p : ℝ≥0∞} :
    MemAlphaBetaHardySpace α β w p ↔ IsAlphaBetaHarmonic α β w ∧ MemGenHardySpace w p := Iff.rfl

lemma MemAlphaBetaHardySpace.isAlphaBetaHarmonic {α β : ℂ} {w : ℂ → ℂ} {p : ℝ≥0∞}
    (hw : MemAlphaBetaHardySpace α β w p) : IsAlphaBetaHarmonic α β w := hw.1

lemma MemAlphaBetaHardySpace.memGenHardySpace {α β : ℂ} {w : ℂ → ℂ} {p : ℝ≥0∞}
    (hw : MemAlphaBetaHardySpace α β w p) : MemGenHardySpace w p := hw.2

lemma memAlphaBetaHardySpace_one_beta_canonical (β : ℂ) {p : ℝ≥0∞} (hp : 0 < p) :
    MemAlphaBetaHardySpace 1 β (fun z : ℂ ↦ 1 + β * ((‖z‖ ^ 2 : ℝ) : ℂ)) p := by
  have harm := isAlphaBetaHarmonic_one_beta_canonical β
  refine ⟨harm, memGenHardySpace_of_continuousOn_bounded harm.continuousOn hp
    (M := 1 + ‖β‖) (by positivity) fun z hz ↦ ?_⟩
  have hzn : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hzsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  calc ‖1 + β * ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖β * ((‖z‖ ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = 1 + ‖β‖ * ‖z‖ ^ 2 := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ 1 + ‖β‖ := by nlinarith [norm_nonneg β]

end CircleMeasureAndHardy

/-! ### 5. Subharmonicity via Circular Averages -/

section Subharmonicity

/-- A real-valued continuous function $f$ on an open connected domain $G \subseteq \mathbb{C}$
is **circle-subharmonic** on $G$ if for every closed disk $\overline{B(a, r)} \subseteq G$
with $r > 0$, $f(a) \le \frac{1}{2\pi} \int_0^{2\pi} f(a + r e^{i\theta})\,d\theta$. -/
def IsCircleSubharmonicOn (f : ℂ → ℝ) (G : Set ℂ) : Prop :=
  IsOpen G ∧ IsConnected G ∧ ContinuousOn f G ∧
    ∀ a : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall a r ⊆ G →
      f a ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

lemma isCircleSubharmonicOn_def (f : ℂ → ℝ) (G : Set ℂ) :
    IsCircleSubharmonicOn f G ↔ IsOpen G ∧ IsConnected G ∧ ContinuousOn f G ∧
      ∀ a : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall a r ⊆ G → f a ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  Iff.rfl

@[simp, grind =] lemma isCircleSubharmonicOn_iff {f : ℂ → ℝ} {G : Set ℂ} :
    IsCircleSubharmonicOn f G ↔ IsOpen G ∧ IsConnected G ∧ ContinuousOn f G ∧
      ∀ a : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall a r ⊆ G → f a ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  Iff.rfl

lemma IsCircleSubharmonicOn.isOpen {f : ℂ → ℝ} {G : Set ℂ}
    (h : IsCircleSubharmonicOn f G) : IsOpen G := h.1

lemma IsCircleSubharmonicOn.isConnected {f : ℂ → ℝ} {G : Set ℂ}
    (h : IsCircleSubharmonicOn f G) : IsConnected G := h.2.1

lemma IsCircleSubharmonicOn.continuousOn {f : ℂ → ℝ} {G : Set ℂ}
    (h : IsCircleSubharmonicOn f G) : ContinuousOn f G := h.2.2.1

lemma IsCircleSubharmonicOn.le_circleAverage {f : ℂ → ℝ} {G : Set ℂ}
    (h : IsCircleSubharmonicOn f G) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall a r ⊆ G) :
    f a ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  h.2.2.2 a r hr hsub

private lemma setIntegral_ball_zero_eq_polar {g : ℂ → ℝ} {R : ℝ}
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) R)) :
    (∫ y in Metric.ball (0 : ℂ) R, g y = ∫ s in Set.Ioo (0 : ℝ) R, s *
      ∫ θ in (0 : ℝ)..2 * Real.pi, g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∧
    IntegrableOn (fun s : ℝ ↦ s * ∫ θ in (0 : ℝ)..2 * Real.pi,
      g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Ioo (0 : ℝ) R) := by
  have hpol_eq : ∀ p : ℝ × ℝ,
      Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := fun p ↦ by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h1 : ∫ y in Metric.ball (0 : ℂ) R, g y =
      ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * g ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball,
      ← Complex.integral_comp_polarCoord_symm,
      ← MeasureTheory.integral_indicator polarCoord.open_target.measurableSet,
      ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have ht : p ∈ polarCoord.target := ⟨hp.1.1, hp.2⟩
      have hb : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]; exact hp.1.2
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hp, smul_eq_mul,
        Set.indicator_of_mem hb, hpol_eq p]
    · rw [Set.indicator_of_notMem hp]
      by_cases ht : p ∈ polarCoord.target
      · have hnb : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := fun hb ↦ by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos ht.1] at hb
          exact hp ⟨⟨ht.1, hb⟩, ht.2⟩
        rw [Set.indicator_of_mem ht, smul_eq_mul, Set.indicator_of_notMem hnb, mul_zero]
      · rw [Set.indicator_of_notMem ht]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      p.1 * g ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    continuousOn_fst.mul (hg.comp
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn)
      fun p hp ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.1,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hp.1.2)
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 * g ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hinner : ∀ s : ℝ, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      s * g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      s * ∫ θ in (0 : ℝ)..2 * Real.pi, g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    fun s ↦ by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hper : Function.Periodic (fun θ : ℝ ↦ g ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (2 * Real.pi) := fun θ ↦ by
        dsimp only; congr 2
        rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 from by
            push_cast; exact Complex.exp_two_pi_mul_I, mul_one]
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
        congrArg (s * ·) (hper.intervalIntegral_add_eq (-Real.pi) 0)
  refine ⟨?_, ?_⟩
  · rw [h1, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.setIntegral_prod _ hint]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ hinner s
  · have hint' : Integrable (fun p : ℝ × ℝ ↦
        p.1 * g ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rwa [Measure.prod_restrict]
    exact hint'.integral_prod_left.congr (ae_of_all _ fun s ↦ hinner s)

/-- On an open set $G \subseteq \mathbb{C}$, `TauCeti.SubharmonicOn f G` holds if and only if $f$
is continuous on $G$ and satisfies the circular mean-value inequality on every closed disk
$\overline{B(a, r)} \subseteq G$ with $r > 0$. -/
theorem subharmonicOn_iff_circleAverage {f : ℂ → ℝ} {G : Set ℂ} (hG : IsOpen G) :
    TauCeti.SubharmonicOn f G ↔ ContinuousOn f G ∧
      ∀ a : ℂ, ∀ r : ℝ, 0 < r → Metric.closedBall a r ⊆ G → f a ≤ (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, f (a + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  constructor
  · intro hsub; refine ⟨hsub.continuousOn, fun a r hr hball ↦ ?_⟩
    have hfc : ContinuousOn f (Metric.closedBall a r) := hsub.continuousOn.mono hball
    obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hfc.mono sphere_subset_closedBall)
    have hle : f a ≤ h a := (hsub.mono (ball_subset_closedBall.trans hball)).le_of_le_sphere hfc
      hh_harm hh_cont (fun z hz ↦ (hh_eq hz).ge) a (mem_closedBall_self hr.le)
    have hhc : HarmonicContOnCl h (Metric.ball a |r|) := by
      rw [abs_of_pos hr]; exact ⟨hh_harm, by rwa [closure_ball a hr.ne']⟩
    have hmean : h a = Real.circleAverage f a r := by
      rw [← hhc.circleAverage_eq]
      exact Real.circleAverage_congr_sphere fun z hz ↦ hh_eq (by rwa [abs_of_pos hr] at hz)
    rw [hmean, Real.circleAverage_def, smul_eq_mul] at hle; simpa only [circleMap] using hle
  · rintro ⟨hcont, hcirc⟩; refine ⟨hcont, fun a ha ↦ ?_⟩
    obtain ⟨ε, hε, hεG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.mem_nhds ha)
    refine Filter.Eventually.frequently ?_; filter_upwards [Ioo_mem_nhdsGT hε] with R hR
    have hRG : Metric.closedBall a R ⊆ G := (closedBall_subset_closedBall hR.2.le).trans hεG
    have hpos : 0 < volume.real (Metric.ball a R) := by
      rw [MeasureTheory.measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume a hR.1).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos, Measure.addHaar_real_ball_center,
      TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add]
    have hg_cont : ContinuousOn (fun y : ℂ ↦ f (a + y)) (Metric.closedBall (0 : ℂ) R) :=
      (hcont.mono hRG).comp (continuousOn_const.add continuousOn_id) fun y hy ↦ by
        simpa [mem_closedBall, dist_eq_norm] using hy
    have hpol_c := setIntegral_ball_zero_eq_polar (g := fun _ ↦ f a) (R := R) continuousOn_const
    have hpol_g := setIntegral_ball_zero_eq_polar (g := fun y ↦ f (a + y)) hg_cont
    rw [show volume.real (Metric.ball (0 : ℂ) R) * f a = ∫ y in Metric.ball (0 : ℂ) R, f a from by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul], hpol_c.1,
      show (fun y : ℂ ↦ f (y + a)) = fun y ↦ f (a + y) from funext fun y ↦ by rw [add_comm],
      hpol_g.1]
    refine MeasureTheory.setIntegral_mono_on hpol_c.2 hpol_g.2 measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_left ?_ hs.1.le
    have havg := hcirc a s hs.1 ((closedBall_subset_closedBall hs.2.le).trans hRG)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (le_inv_mul_iff₀ (by positivity)).mp havg

/-- A function is circle-subharmonic on $G \subseteq \mathbb{C}$ if and only if $G$ is open and
connected and `TauCeti.SubharmonicOn f G` holds. -/
theorem isCircleSubharmonicOn_iff_subharmonicOn {f : ℂ → ℝ} {G : Set ℂ} :
    IsCircleSubharmonicOn f G ↔ IsOpen G ∧ IsConnected G ∧ TauCeti.SubharmonicOn f G :=
  ⟨fun h ↦ ⟨h.1, h.2.1, (subharmonicOn_iff_circleAverage h.1).mpr ⟨h.2.2.1, h.2.2.2⟩⟩,
    fun ⟨hG, hconn, hsub⟩ ↦ ⟨hG, hconn, ((subharmonicOn_iff_circleAverage hG).mp hsub).1,
      ((subharmonicOn_iff_circleAverage hG).mp hsub).2⟩⟩

/-- Any $C^2$ function $f : \mathbb{C} \to \mathbb{R}$ on an open set $G \subseteq \mathbb{C}$
satisfying $\Delta f \ge 0$ on $G$ is subharmonic on $G$ (`TauCeti.SubharmonicOn`). -/
theorem subharmonicOn_of_laplacian_nonneg {f : ℂ → ℝ} {G : Set ℂ}
    (hG_open : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hΔ : ∀ z ∈ G, 0 ≤ Laplacian.laplacian f z) : TauCeti.SubharmonicOn f G := by
  refine ⟨hf.continuousOn, fun a ha ↦ ?_⟩
  obtain ⟨ε, hε, hεG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG_open.mem_nhds ha)
  refine Filter.Eventually.frequently ?_; filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrG : Metric.closedBall a r ⊆ G := (closedBall_subset_closedBall hr.2.le).trans hεG
  exact TauCeti.le_setAverage_ball_of_laplacian_nonneg
    (hf.mono (ball_subset_closedBall.trans hrG)) (hf.continuousOn.mono hrG)
    (fun z hz ↦ hΔ z (hrG (ball_subset_closedBall hz))) hr.1

/-- Any $C^2$ function $f : \mathbb{C} \to \mathbb{R}$ on an open connected set $G \subseteq
\mathbb{C}$ satisfying $\Delta f \ge 0$ on $G$ is circle-subharmonic on $G$. -/
theorem isCircleSubharmonicOn_of_laplacian_nonneg {f : ℂ → ℝ} {G : Set ℂ}
    (hG_open : IsOpen G) (hG_conn : IsConnected G) (hf : ContDiffOn ℝ 2 f G)
    (hΔ : ∀ z ∈ G, 0 ≤ Laplacian.laplacian f z) : IsCircleSubharmonicOn f G :=
  isCircleSubharmonicOn_iff_subharmonicOn.mpr
    ⟨hG_open, hG_conn, subharmonicOn_of_laplacian_nonneg hG_open hf hΔ⟩

lemma isCircleSubharmonicOn_of_harmonicOnNhd {f : ℂ → ℝ} {G : Set ℂ}
    (hG_open : IsOpen G) (hG_conn : IsConnected G) (hf : HarmonicOnNhd f G) :
    IsCircleSubharmonicOn f G :=
  isCircleSubharmonicOn_iff_subharmonicOn.mpr ⟨hG_open, hG_conn, hf.subharmonicOn⟩

lemma isCircleSubharmonicOn_const (c : ℝ) {G : Set ℂ} (hG_open : IsOpen G)
    (hG_conn : IsConnected G) : IsCircleSubharmonicOn (fun _ ↦ c) G :=
  isCircleSubharmonicOn_of_harmonicOnNhd hG_open hG_conn (harmonicOnNhd_const c)

lemma IsCircleSubharmonicOn.add {f g : ℂ → ℝ} {G : Set ℂ}
    (hf : IsCircleSubharmonicOn f G) (hg : IsCircleSubharmonicOn g G) :
    IsCircleSubharmonicOn (fun z ↦ f z + g z) G := by
  refine ⟨hf.isOpen, hf.isConnected, hf.continuousOn.add hg.continuousOn, fun a r hr hsub ↦ ?_⟩
  have hfi : CircleIntegrable f a r := ContinuousOn.circleIntegrable'
    (hf.continuousOn.mono (by rw [abs_of_pos hr]; exact sphere_subset_closedBall.trans hsub))
  have hgi : CircleIntegrable g a r := ContinuousOn.circleIntegrable'
    (hg.continuousOn.mono (by rw [abs_of_pos hr]; exact sphere_subset_closedBall.trans hsub))
  rw [CircleIntegrable] at hfi hgi
  have h1 := hf.le_circleAverage hr hsub; have h2 := hg.le_circleAverage hr hsub
  rw [intervalIntegral.integral_add (by simpa [circleMap] using hfi)
    (by simpa [circleMap] using hgi), mul_add]; linarith

lemma IsCircleSubharmonicOn.smul_nonneg {f : ℂ → ℝ} {G : Set ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsCircleSubharmonicOn f G) : IsCircleSubharmonicOn (fun z ↦ c * f z) G := by
  refine ⟨hf.isOpen, hf.isConnected, continuousOn_const.mul hf.continuousOn,
    fun a r hr hsub ↦ ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hf.le_circleAverage hr hsub) hc).trans_eq (by ring)

end Subharmonicity

end Papers.arxiv_2603_11449
