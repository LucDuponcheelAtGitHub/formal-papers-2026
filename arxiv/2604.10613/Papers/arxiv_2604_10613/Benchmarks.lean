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

public import Papers.arxiv_2604_10613.SemidiscreteStability
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Benchmark Error Metrics, Kostoglou–Karabelas Solution, and Exact Moment Laws

Formalizes the analytical benchmarks, error metrics, and exact moment dynamics from Section 5 of
`arXiv:2604.10613v1`:
- spatial $L^p(\mathcal{D})$, $L^1(\mathcal{D})$, $L^2(\mathcal{D})$, $H^1(\mathcal{D})$,
  nodal $L^\infty$ errors, relative $L^\infty(\mathcal{D})$ error, experimental order of
  convergence ($\mathrm{EOC}$), and relative moment error;
- exact one-dimensional Kostoglou–Karabelas analytical solution
  $u(t, x) = (1 + t)^2 e^{-x(1 + t)}$ for the product collision kernel $\Gamma(x, y) = x y$ and
  binary breakage kernel $\beta(x, y, z) = 2 / y$, including its moments
  $\mathcal{M}_0(t) = 1 + t$ and $\mathcal{M}_1(t) = 1$, gain/loss evaluation, and verification of
  `IsContNCBESolution`;
- multidimensional product-kernel shatter fragmentation
  ($\Gamma(x, y) = \prod_i x_i \prod_i y_i$, $\beta(x, y, z) = 2^d / \prod_i y_i$), proving both
  continuous and truncated conservation hypotheses (`IsBoundedCollisionKernel` and
  `IsBoundedCombinedKernel`) and the exact moment laws $\mathcal{M}_1(t) = 1$,
  $\mathcal{M}_0(t) = 1 + (2^d - 1) t$ (specializing to $1 + t$, $1 + 3t$, and $1 + 7t$ in
  $d = 1, 2, 3$);
- constant-kernel binary fragmentation ($\Gamma = 1$, $\nu = 2$) Riccati zeroth-moment law
  $\mathcal{M}_0(t) = (1 - t)^{-1}$ and finite-time blow-up horizon $T < 1$,
verified under standard Lean axioms.

## Main declarations
- Error metrics and convergence rate: `lpError`, `l1Error`, `l2Error`, `h1Error`,
  `nodalSupError`, `relEssSupError`, `expOrderOfConv`, `expOrderOfConv_pow_eq`,
  `expOrderOfConv_halving`, `relMomentError`, `relMomentError_eq_zero_iff`.
- Exact 1D Kostoglou–Karabelas benchmark: `productCollision1D`, `binaryBreakage1D`,
  `kostoglouInit1D`, `kostoglouExact1D`, `totalNumber_kostoglouExact1D`,
  `totalHypervol_kostoglouExact1D`, `contLoss_kostoglouExact1D`, `contGain_kostoglouExact1D`,
  `isContNCBESolution_kostoglouExact1D`.
- Multidimensional product-shatter benchmark: `productCollisionKernel`, `shatterBreakageKernel`,
  `hasFragmentMultiplicity_shatterBreakageKernel`,
  `conservesFragmentHypervolume_shatterBreakageKernel`,
  `isBoundedCollisionKernel_productCollisionKernel`, `isBoundedCombinedKernel_shatter_product`,
  `breakForm_eq_aggForm_shatter_product`, `breakForm_sub_aggForm_shatter_product`,
  `contGain_sub_contLoss_totalNumber_shatter_product`, `shatter_product_moments_eq`,
  `shatter_product_moments_1D`, `shatter_product_moments_2D`, `shatter_product_moments_3D`.
- Constant-kernel Riccati benchmark: `constCollisionKernel`,
  `contGain_sub_contLoss_totalNumber_const_binary`, `riccati_moment_eq_inv_one_sub`,
  `riccati_moment_horizon_lt_one`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`):
  - Error metrics and EOC (Section 5, display equations for $L^p$, $L^1$, $L^2$, $H^1$,
    nodal $L^\infty$, $\mathrm{RelError}_{L^\infty}$, $\mathrm{EOC}$, and
    $\mathrm{RelError}_{\mathcal{M}}$).
  - Test Case 1: 1D product kernel + binary breakage exact solution and moments $1 + t$, $1$.
  - Test Case 2: 1D constant kernel + binary breakage Riccati moment $(1 - t)^{-1}$.
  - Test Cases 5 & 6: 2D and 3D product-kernel shatter moments $1 + 3t$ and $1 + 7t$.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Decidability of membership in `lowerBox y`. -/
local instance instDecidableMemLowerBox {d : ℕ} (x y : Euc[d]) : Decidable (x ∈ lowerBox y) :=
  decidable_of_iff' (∀ i, 0 < x i ∧ x i ≤ y i) mem_lowerBox_iff

/-! ### 1. Discretization Error Metrics and Experimental Order of Convergence -/

section ErrorMetrics

/-- Spatial $L^p(\mathcal{D})$ discretization error $\|u - u_h\|_{L^p(\mathcal{D})}$. -/
def lpError {d : ℕ} (xMax : Fin d → ℝ) (p : ℝ≥0∞) (u u_h : Euc[d] → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm (u - u_h) p (truncMeasure xMax)).toReal
theorem lpError_def {d : ℕ} (xMax : Fin d → ℝ) (p : ℝ≥0∞) :
    lpError xMax p = fun u u_h ↦
      (MeasureTheory.eLpNorm (u - u_h) p (truncMeasure xMax)).toReal := by rfl
@[simp, grind =] theorem lpError_apply {d : ℕ} (xMax : Fin d → ℝ) (p : ℝ≥0∞)
    (u u_h : Euc[d] → ℝ) : lpError xMax p u u_h =
      (MeasureTheory.eLpNorm (u - u_h) p (truncMeasure xMax)).toReal := by rfl

theorem lpError_nonneg {d : ℕ} (xMax : Fin d → ℝ) (p : ℝ≥0∞) (u u_h : Euc[d] → ℝ) :
    0 ≤ lpError xMax p u u_h := ENNReal.toReal_nonneg

theorem lpError_self {d : ℕ} (xMax : Fin d → ℝ) (p : ℝ≥0∞) (u : Euc[d] → ℝ) :
    lpError xMax p u u = 0 := by simp [lpError_apply]

theorem lpError_comm {d : ℕ} (xMax : Fin d → ℝ) (p : ℝ≥0∞) (u u_h : Euc[d] → ℝ) :
    lpError xMax p u u_h = lpError xMax p u_h u := by
  simp only [lpError_apply, show u - u_h = -(u_h - u) by ext x; simp, eLpNorm_neg]

theorem lpError_eq_zero_of_ae_eq {d : ℕ} {xMax : Fin d → ℝ} (p : ℝ≥0∞) {u u_h : Euc[d] → ℝ}
    (h : u =ᵐ[truncMeasure xMax] u_h) : lpError xMax p u u_h = 0 := by
  have h0 : u - u_h =ᵐ[truncMeasure xMax] (0 : Euc[d] → ℝ) := by
    filter_upwards [h] with x hx; simp [hx]
  rw [lpError_apply, eLpNorm_congr_ae h0, eLpNorm_zero, ENNReal.toReal_zero]

theorem lpError_eq_integral_rpow {d : ℕ} {xMax : Fin d → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpT : p ≠ ⊤) {u u_h : Euc[d] → ℝ} (hMem : MemLp (u - u_h) p (truncMeasure xMax)) :
    lpError xMax p u u_h =
      (∫ x in (truncDomain xMax : Set Euc[d]), |u x - u_h x| ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [lpError_apply, hMem.eLpNorm_eq_integral_rpow_norm hp0 hpT,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    truncMeasure_def]
  congr 1

/-- Spatial $L^1(\mathcal{D})$ discretization error $\|u - u_h\|_{L^1(\mathcal{D})}$. -/
def l1Error {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) : ℝ := lpError xMax 1 u u_h
theorem l1Error_def {d : ℕ} (xMax : Fin d → ℝ) :
    l1Error xMax = fun u u_h ↦ lpError xMax 1 u u_h := by rfl
@[simp, grind =] theorem l1Error_apply {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    l1Error xMax u u_h = lpError xMax 1 u u_h := by rfl

theorem l1Error_nonneg {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    0 ≤ l1Error xMax u u_h := lpError_nonneg xMax 1 u u_h

theorem l1Error_self {d : ℕ} (xMax : Fin d → ℝ) (u : Euc[d] → ℝ) :
    l1Error xMax u u = 0 := by simp

theorem l1Error_eq_zero_of_ae_eq {d : ℕ} {xMax : Fin d → ℝ} {u u_h : Euc[d] → ℝ}
    (h : u =ᵐ[truncMeasure xMax] u_h) : l1Error xMax u u_h = 0 :=
  lpError_eq_zero_of_ae_eq 1 h

theorem l1Error_eq_integral_abs {d : ℕ} {xMax : Fin d → ℝ} {u u_h : Euc[d] → ℝ}
    (hm : AEStronglyMeasurable (u - u_h) (truncMeasure xMax)) :
    l1Error xMax u u_h = ∫ x in (truncDomain xMax : Set Euc[d]), |u x - u_h x| := by
  have hMeas : truncMeasure xMax = volume.restrict (truncDomain xMax : Set Euc[d]) :=
    truncMeasure_def xMax
  have hm' : AEStronglyMeasurable (u - u_h) (volume.restrict (truncDomain xMax : Set Euc[d])) := by
    rwa [← hMeas]
  rw [l1Error_apply, lpError_apply, hMeas, MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hm',
    ← MeasureTheory.integral_norm_eq_lintegral_eNorm hm']
  rfl

/-- Spatial $L^2(\mathcal{D})$ discretization error $\|u - u_h\|_{L^2(\mathcal{D})}$. -/
def l2Error {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) : ℝ := lpError xMax 2 u u_h
theorem l2Error_def {d : ℕ} (xMax : Fin d → ℝ) :
    l2Error xMax = fun u u_h ↦ lpError xMax 2 u u_h := by rfl
@[simp, grind =] theorem l2Error_apply {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    l2Error xMax u u_h = lpError xMax 2 u u_h := by rfl

theorem l2Error_nonneg {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    0 ≤ l2Error xMax u u_h := lpError_nonneg xMax 2 u u_h

theorem l2Error_self {d : ℕ} (xMax : Fin d → ℝ) (u : Euc[d] → ℝ) :
    l2Error xMax u u = 0 := by simp

theorem l2Error_eq_zero_of_ae_eq {d : ℕ} {xMax : Fin d → ℝ} {u u_h : Euc[d] → ℝ}
    (h : u =ᵐ[truncMeasure xMax] u_h) : l2Error xMax u u_h = 0 :=
  lpError_eq_zero_of_ae_eq 2 h

/-- Exact identification of `l2Error` with the Hilbert norm `‖u - u_h‖` on `TruncL2 xMax`. -/
theorem l2Error_eq_norm {d : ℕ} (xMax : Fin d → ℝ) (u u_h : TruncL2 xMax) :
    l2Error xMax (u : Euc[d] → ℝ) (u_h : Euc[d] → ℝ) = ‖u - u_h‖ := by
  rw [l2Error_apply, lpError_apply, MeasureTheory.Lp.norm_def,
    eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub u u_h).symm]

theorem l2Error_eq_integral_sq {d : ℕ} {xMax : Fin d → ℝ} {u u_h : Euc[d] → ℝ}
    (hMem : MemLp (u - u_h) 2 (truncMeasure xMax)) :
    l2Error xMax u u_h = Real.sqrt (∫ x in (truncDomain xMax : Set Euc[d]), (u x - u_h x) ^ 2) := by
  rw [l2Error_apply, lpError_eq_integral_rpow (by norm_num) (by norm_num) hMem, Real.sqrt_eq_rpow]
  norm_num [sq_abs]

private lemma integrable_coord_sq_of_lp {d : ℕ} {μ : Measure Euc[d]} (g : Lp Euc[d] 2 μ)
    (i : Fin d) : Integrable (fun x ↦ (g x i) ^ 2) μ := by
  have hgSq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
    (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (Eventually.of_forall fun x ↦ by norm_num)
  refine hgSq.mono' ((((EuclideanSpace.proj i).continuous.pow 2).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable g))) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hi : |g x i| ≤ ‖g x‖ := PiLp.norm_apply_le (g x) i
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

private lemma integral_sum_coord_sq_eq_norm_sq {d : ℕ} {μ : Measure Euc[d]} (g : Lp Euc[d] 2 μ) :
    (∑ i : Fin d, (MeasureTheory.eLpNorm (fun x ↦ g x i) 2 μ).toReal ^ 2) = ‖g‖ ^ 2 := by
  have hEach : ∀ i : Fin d,
      (MeasureTheory.eLpNorm (fun x ↦ g x i) 2 μ).toReal ^ 2 = ∫ x, (g x i) ^ 2 ∂μ := by
    intro i
    have hMem : MemLp (fun x ↦ g x i) 2 μ :=
      (Lp.memLp g).of_le
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable g))
        (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (g x) i)
    rw [hMem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  simp_rw [hEach]
  have hSum : (∑ i ∈ Finset.univ, ∫ x, (g x i) ^ 2 ∂μ) =
      ∫ x, (∑ i ∈ Finset.univ, (g x i) ^ 2) ∂μ := by
    have hGen : ∀ s : Finset (Fin d),
        (∑ i ∈ s, ∫ x, (g x i) ^ 2 ∂μ) = ∫ x, (∑ i ∈ s, (g x i) ^ 2) ∂μ ∧
          Integrable (fun x ↦ ∑ i ∈ s, (g x i) ^ 2) μ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        refine ⟨?_, ((integrable_coord_sq_of_lp g a).add ih.2).congr
          (Eventually.of_forall fun x ↦ by simp [ha])⟩
        rw [Finset.sum_cons, ih.1,
          ← MeasureTheory.integral_add (integrable_coord_sq_of_lp g a) ih.2]
        simp_rw [Finset.sum_cons]
    exact (hGen Finset.univ).1
  rw [hSum]
  have hPt : (fun x : Euc[d] ↦ ∑ i : Fin d, (g x i) ^ 2) = fun x ↦ ‖g x‖ ^ 2 := by
    ext x; rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  rw [hPt, MeasureTheory.Lp.norm_def,
    (Lp.memLp g).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Spatial $H^1(\mathcal{D})$ error
$\|\mathcal{E}\|_{H^1(\mathcal{D})} = \big(\|\mathcal{E}\|_{L^2(\mathcal{D})}^2 +
\sum_{i=1}^d \|\partial_{x_i}\mathcal{E}\|_{L^2(\mathcal{D})}^2\big)^{1/2}$. -/
def h1Error {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) : ℝ :=
  Real.sqrt ((l2Error xMax u u_h) ^ 2 +
    ∑ i : Fin d, (lpError xMax 2 (fun x ↦ fderiv ℝ (u - u_h) x (EuclideanSpace.single i 1)) 0) ^ 2)
theorem h1Error_def {d : ℕ} (xMax : Fin d → ℝ) :
    h1Error xMax = fun u u_h ↦ Real.sqrt ((l2Error xMax u u_h) ^ 2 +
      ∑ i : Fin d,
        (lpError xMax 2 (fun x ↦ fderiv ℝ (u - u_h) x (EuclideanSpace.single i 1)) 0) ^ 2) := by
  rfl
@[simp, grind =] theorem h1Error_apply {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    h1Error xMax u u_h = Real.sqrt ((l2Error xMax u u_h) ^ 2 +
      ∑ i : Fin d,
        (lpError xMax 2 (fun x ↦ fderiv ℝ (u - u_h) x (EuclideanSpace.single i 1)) 0) ^ 2) := by
  rfl

theorem h1Error_nonneg {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    0 ≤ h1Error xMax u u_h := Real.sqrt_nonneg _

theorem h1Error_self {d : ℕ} (xMax : Fin d → ℝ) (u : Euc[d] → ℝ) :
    h1Error xMax u u = 0 := by simp [h1Error_apply]

theorem l2Error_le_h1Error {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    l2Error xMax u u_h ≤ h1Error xMax u u_h := by
  rw [h1Error_apply]
  exact (Real.sqrt_sq (l2Error_nonneg xMax u u_h)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Exact identification of the `TauCeti.Wkp` norm `‖u - u_h‖` on $W^{1,2}(\mathcal{D})$ with
the sum of squared $L^2(\mathcal{D})$ value and coordinate weak-derivative norms. -/
theorem sobolevNorm_eq_l2Error_sq_add_coord_sq {d : ℕ} (xMax : Fin d → ℝ)
    (u_wkp u_h_wkp : TauCeti.Wkp volume (truncDomain xMax) 2 1) :
    ‖u_wkp - u_h_wkp‖ = Real.sqrt
      ((l2Error xMax (TauCeti.Wkp.value 1 u_wkp) (TauCeti.Wkp.value 1 u_h_wkp)) ^ 2 +
        ∑ i : Fin d,
          (lpError xMax 2
            (fun x ↦ TauCeti.Wkp.iteratedGradient 0 (u_wkp - u_h_wkp) x i) 0) ^ 2) := by
  let e := u_wkp - u_h_wkp
  have hMeas : truncMeasure xMax = volume.restrict (truncDomain xMax : Set Euc[d]) :=
    truncMeasure_def xMax
  have hVal : l2Error xMax (TauCeti.Wkp.value 1 u_wkp) (TauCeti.Wkp.value 1 u_h_wkp) =
      ‖TauCeti.Wkp.lowerOrder 0 e‖ := by
    rw [TauCeti.Wkp.lowerOrder_zero, ← TauCeti.Wkp.value_one, l2Error_apply, lpError_apply,
      hMeas, MeasureTheory.Lp.norm_def,
      show TauCeti.Wkp.value 1 e = TauCeti.Wkp.value 1 u_wkp - TauCeti.Wkp.value 1 u_h_wkp from by
        simp only [e, ← TauCeti.Wkp.valueL_apply, ContinuousLinearMap.map_sub]]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub
        (TauCeti.Wkp.value 1 u_wkp) (TauCeti.Wkp.value 1 u_h_wkp)).symm)
  have hGrad : (∑ i : Fin d,
      (lpError xMax 2 (fun x ↦ TauCeti.Wkp.iteratedGradient 0 e x i) 0) ^ 2) =
      ‖TauCeti.Wkp.iteratedGradient 0 e‖ ^ 2 := by
    simp only [lpError_apply, sub_zero, hMeas]
    exact integral_sum_coord_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 0 e)
  rw [hVal, hGrad, ← TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 e,
    Real.sqrt_sq (norm_nonneg e)]

/-- Exact identification of `h1Error` with the canonical Sobolev $W^{1,2}(\mathcal{D})$ norm
`‖e‖` for $C^1(\mathcal{D})$ representatives. -/
theorem h1Error_eq_sobolevNorm {d : ℕ} {xMax : Fin d → ℝ}
    (e : TauCeti.Wkp volume (truncDomain xMax) 2 1) {u u_h : Euc[d] → ℝ}
    (hDiff : ContDiffOn ℝ 1 (u - u_h) (truncDomain xMax))
    (hVal : (TauCeti.Wkp.value 1 e : Euc[d] → ℝ) =ᵐ[truncMeasure xMax] u - u_h) :
    h1Error xMax u u_h = ‖e‖ := by
  have hMeas : truncMeasure xMax = volume.restrict (truncDomain xMax : Set Euc[d]) :=
    truncMeasure_def xMax
  have hVal' : (TauCeti.Wkp.value 1 e : Euc[d] → ℝ) =ᵐ[volume.restrict (truncDomain xMax)]
      u - u_h := by
    have hAux : ∀ {μ₁ μ₂ : Measure Euc[d]} (hμ : μ₁ = μ₂) (f g : Euc[d] → ℝ),
        f =ᵐ[μ₁] g → f =ᵐ[μ₂] g := by
      intro μ₁ μ₂ hμ f g h; subst hμ; exact h
    exact hAux hMeas _ _ hVal
  have hL2 : l2Error xMax u u_h = ‖TauCeti.Wkp.lowerOrder 0 e‖ := by
    rw [TauCeti.Wkp.lowerOrder_zero, ← TauCeti.Wkp.value_one, l2Error_apply, lpError_apply,
      hMeas, MeasureTheory.Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hVal'.symm)
  have hGradAe := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 e hDiff hVal'
  have hCoordAe : ∀ i : Fin d,
      (fun x ↦ fderiv ℝ (u - u_h) x (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (truncDomain xMax)]
        fun x ↦ TauCeti.Wkp.iteratedGradient 0 e x i := by
    intro i
    filter_upwards [hGradAe] with x hx
    have hx' : (TauCeti.Wkp.iteratedGradient 0 e : Euc[d] → Euc[d]) x =
        (InnerProductSpace.toDual ℝ Euc[d]).symm (fderiv ℝ (u - u_h) x) := by
      simpa [TauCeti.iteratedGradientChain_zero, gradient] using hx
    have hInn : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (TauCeti.Wkp.iteratedGradient 0 e x) =
        fderiv ℝ (u - u_h) x (EuclideanSpace.single i 1) := by
      rw [hx', real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simpa [EuclideanSpace.inner_single_left] using hInn.symm
  have hGradSum : (∑ i : Fin d,
      (lpError xMax 2 (fun x ↦ fderiv ℝ (u - u_h) x (EuclideanSpace.single i 1)) 0) ^ 2) =
      ‖TauCeti.Wkp.iteratedGradient 0 e‖ ^ 2 := by
    simp only [lpError_apply, sub_zero, hMeas]
    rw [Finset.sum_congr rfl fun i _ ↦
      congrArg (· ^ 2) (congrArg ENNReal.toReal (eLpNorm_congr_ae (hCoordAe i)))]
    exact integral_sum_coord_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 0 e)
  rw [h1Error_apply, hL2, hGradSum,
    ← TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 e,
    Real.sqrt_sq (norm_nonneg e)]

/-- Discrete nodal $L^\infty$ error $\max_{1 \le j \le N} |u(\mathbf{x}_j) - u_h(\mathbf{x}_j)|$
for $N > 0$ mesh nodes. -/
def nodalSupError {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d]) (u u_h : Euc[d] → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦ |u (nodes j) - u_h (nodes j)|
theorem nodalSupError_def {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d]) :
    nodalSupError hN nodes = fun u u_h ↦
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦ |u (nodes j) - u_h (nodes j)| := by
  rfl
@[simp, grind =] theorem nodalSupError_apply {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d])
    (u u_h : Euc[d] → ℝ) : nodalSupError hN nodes u u_h =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦ |u (nodes j) - u_h (nodes j)| := by
  rfl

theorem nodalSupError_nonneg {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d])
    (u u_h : Euc[d] → ℝ) : 0 ≤ nodalSupError hN nodes u u_h :=
  (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |u (nodes j) - u_h (nodes j)|)
    (Finset.mem_univ ⟨0, hN⟩))

theorem nodalSupError_self {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d])
    (u : Euc[d] → ℝ) : nodalSupError hN nodes u u = 0 := by
  rw [nodalSupError_apply]
  exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    (Finset.le_sup' (fun j ↦ |u (nodes j) - u (nodes j)|) (Finset.mem_univ ⟨0, hN⟩)
      |> le_trans (by simp))

theorem abs_sub_le_nodalSupError {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d])
    (u u_h : Euc[d] → ℝ) (j : Fin N) :
    |u (nodes j) - u_h (nodes j)| ≤ nodalSupError hN nodes u u_h :=
  Finset.le_sup' (fun k ↦ |u (nodes k) - u_h (nodes k)|) (Finset.mem_univ j)

theorem nodalSupError_le_iff {d N : ℕ} (hN : 0 < N) (nodes : Fin N → Euc[d])
    (u u_h : Euc[d] → ℝ) (C : ℝ) :
    nodalSupError hN nodes u u_h ≤ C ↔ ∀ j : Fin N, |u (nodes j) - u_h (nodes j)| ≤ C :=
  ⟨fun h j ↦ (abs_sub_le_nodalSupError hN nodes u u_h j).trans h,
   fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

/-- Normalized relative $L^\infty(\mathcal{D})$ error
$\|u - u_h\|_{L^\infty(\mathcal{D})} / \|u\|_{L^\infty(\mathcal{D})}$. -/
def relEssSupError {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm (u - u_h) ⊤ (truncMeasure xMax)).toReal /
    (MeasureTheory.eLpNorm u ⊤ (truncMeasure xMax)).toReal
theorem relEssSupError_def {d : ℕ} (xMax : Fin d → ℝ) :
    relEssSupError xMax = fun u u_h ↦
      (MeasureTheory.eLpNorm (u - u_h) ⊤ (truncMeasure xMax)).toReal /
        (MeasureTheory.eLpNorm u ⊤ (truncMeasure xMax)).toReal := by rfl
@[simp, grind =] theorem relEssSupError_apply {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    relEssSupError xMax u u_h =
      (MeasureTheory.eLpNorm (u - u_h) ⊤ (truncMeasure xMax)).toReal /
        (MeasureTheory.eLpNorm u ⊤ (truncMeasure xMax)).toReal := by rfl

/-- Nonnegativity of `relEssSupError`. -/
theorem relEssSupError_nonneg {d : ℕ} (xMax : Fin d → ℝ) (u u_h : Euc[d] → ℝ) :
    0 ≤ relEssSupError xMax u u_h :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Vanishing of `relEssSupError` at identical functions. -/
theorem relEssSupError_self {d : ℕ} (xMax : Fin d → ℝ) (u : Euc[d] → ℝ) :
    relEssSupError xMax u u = 0 := by simp

/-- Vanishing of `relEssSupError` when $u = u_h$ almost everywhere on $\mathcal{D}$. -/
theorem relEssSupError_eq_zero_of_ae_eq {d : ℕ} {xMax : Fin d → ℝ} {u u_h : Euc[d] → ℝ}
    (h : u =ᵐ[truncMeasure xMax] u_h) : relEssSupError xMax u u_h = 0 := by
  have h0 : u - u_h =ᵐ[truncMeasure xMax] (0 : Euc[d] → ℝ) := by
    filter_upwards [h] with x hx; simp [hx]
  rw [relEssSupError_apply, eLpNorm_congr_ae h0, eLpNorm_zero, ENNReal.toReal_zero, zero_div]

/-- Nonzero evaluation witness `relEssSupError xMax (fun _ ↦ 2) (fun _ ↦ 1) = 1 / 2` on
$\mathcal{D}$ with positive hypervolume. -/
theorem relEssSupError_const_witness {d : ℕ} {xMax : Fin d → ℝ} (hx : ∀ i, 0 < xMax i) :
    relEssSupError xMax (fun _ ↦ 2) (fun _ ↦ 1) = 1 / 2 := by
  have hNe0 : truncMeasure xMax ≠ 0 := by
    intro h0
    have hReal : (truncMeasure xMax).real univ = 0 := by rw [h0]; simp [Measure.real_def]
    rw [truncMeasure_real_univ (fun i ↦ (hx i).le)] at hReal
    exact (truncVol_pos hx).ne' hReal
  have hDiff : eLpNorm (fun _ : Euc[d] ↦ (2 : ℝ) - 1) ⊤ (truncMeasure xMax) = (1 : ENNReal) := by
    rw [eLpNorm_const _ ENNReal.top_ne_zero hNe0]
    simp [Real.eNorm_eq_ofReal_abs]; norm_num
  have hU : eLpNorm (fun _ : Euc[d] ↦ (2 : ℝ)) ⊤ (truncMeasure xMax) = (2 : ENNReal) := by
    rw [eLpNorm_const _ ENNReal.top_ne_zero hNe0]
    simp [Real.eNorm_eq_ofReal_abs]
  rw [relEssSupError_apply, Pi.sub_def, hDiff, hU]
  norm_num

/-- Experimental order of convergence
$\mathrm{EOC} = \ln(\mathcal{E}_1 / \mathcal{E}_2) / \ln(h_1 / h_2)$ across two mesh sizes. -/
def expOrderOfConv (err₁ err₂ h₁ h₂ : ℝ) : ℝ :=
  Real.log (err₁ / err₂) / Real.log (h₁ / h₂)
theorem expOrderOfConv_def :
    expOrderOfConv = fun err₁ err₂ h₁ h₂ ↦ Real.log (err₁ / err₂) / Real.log (h₁ / h₂) := by rfl
@[simp, grind =] theorem expOrderOfConv_apply (err₁ err₂ h₁ h₂ : ℝ) :
    expOrderOfConv err₁ err₂ h₁ h₂ = Real.log (err₁ / err₂) / Real.log (h₁ / h₂) := by rfl

/-- Exact recovery of convergence exponent $p$ for power-law errors $\mathcal{E}(h) = C h^p$. -/
theorem expOrderOfConv_pow_eq {C p h₁ h₂ : ℝ} (hC : 0 < C) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hne : h₁ ≠ h₂) : expOrderOfConv (C * h₁ ^ p) (C * h₂ ^ p) h₁ h₂ = p := by
  have hRatioPos : 0 < h₁ / h₂ := div_pos hh₁ hh₂
  have hLogNe : Real.log (h₁ / h₂) ≠ 0 := by
    rw [ne_eq, Real.log_eq_zero]
    rintro (h0 | h1 | hm1)
    · linarith [hRatioPos]
    · exact hne ((div_eq_one_iff_eq hh₂.ne').mp h1)
    · linarith [hRatioPos]
  rw [expOrderOfConv_apply, mul_div_mul_left _ _ hC.ne', ← Real.div_rpow hh₁.le hh₂.le p,
    Real.log_rpow hRatioPos, mul_div_cancel_right₀ p hLogNe]

/-- Dyadic mesh-halving specialization $h_2 = h / 2$ of `expOrderOfConv`. -/
theorem expOrderOfConv_halving {err₁ err₂ h : ℝ} (hh : 0 < h) :
    expOrderOfConv err₁ err₂ h (h / 2) = Real.log (err₁ / err₂) / Real.log 2 := by
  rw [expOrderOfConv_apply, show h / (h / 2) = 2 by field_simp [hh.ne']]

/-- Relative moment error $|\mathcal{M} - \mathcal{M}_h| / |\mathcal{M}|$. -/
def relMomentError (mExact mNum : ℝ) : ℝ := |mExact - mNum| / |mExact|
theorem relMomentError_def : relMomentError = fun mExact mNum ↦ |mExact - mNum| / |mExact| := by
  rfl
@[simp, grind =] theorem relMomentError_apply (mExact mNum : ℝ) :
    relMomentError mExact mNum = |mExact - mNum| / |mExact| := by rfl

/-- Nonnegativity of `relMomentError`. -/
theorem relMomentError_nonneg (mExact mNum : ℝ) : 0 ≤ relMomentError mExact mNum :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Vanishing of `relMomentError` when exact and numerical moments agree. -/
theorem relMomentError_self (mExact : ℝ) : relMomentError mExact mExact = 0 := by simp

/-- Exact zero characterization of `relMomentError` for nonzero target moment. -/
theorem relMomentError_eq_zero_iff {mExact mNum : ℝ} (hm : mExact ≠ 0) :
    relMomentError mExact mNum = 0 ↔ mNum = mExact := by
  rw [relMomentError_apply, div_eq_zero_iff, abs_eq_zero, abs_eq_zero]
  exact ⟨fun h ↦ (sub_eq_zero.mp (h.resolve_right hm)).symm,
    fun h ↦ Or.inl (sub_eq_zero.mpr h.symm)⟩

end ErrorMetrics

/-! ### 2. Test Case 1: Exact 1D Kostoglou–Karabelas Solution -/

section KostoglouKarabelas1D

/-- One-dimensional product collision kernel $\Gamma(x, y) = x y$. -/
def productCollision1D (x y : Euc[1]) : ℝ := x 0 * y 0
theorem productCollision1D_def : productCollision1D = fun x y : Euc[1] ↦ x 0 * y 0 := by rfl
@[simp, grind =] theorem productCollision1D_apply (x y : Euc[1]) :
    productCollision1D x y = x 0 * y 0 := by rfl

/-- One-dimensional uniform binary breakage kernel $\beta(x, y, z) = 2 / y$ for $0 < x \le y$. -/
def binaryBreakage1D (x y _z : Euc[1]) : ℝ := if 0 < x 0 ∧ x 0 ≤ y 0 then 2 / y 0 else 0
theorem binaryBreakage1D_def :
    binaryBreakage1D = fun x y _z : Euc[1] ↦ if 0 < x 0 ∧ x 0 ≤ y 0 then 2 / y 0 else 0 := by rfl
@[simp, grind =] theorem binaryBreakage1D_apply (x y z : Euc[1]) :
    binaryBreakage1D x y z = if 0 < x 0 ∧ x 0 ≤ y 0 then 2 / y 0 else 0 := by rfl

/-- Exponential initial particle size distribution $u_0(x) = e^{-x}$. -/
def kostoglouInit1D (x : Euc[1]) : ℝ := Real.exp (-x 0)
theorem kostoglouInit1D_def : kostoglouInit1D = fun x : Euc[1] ↦ Real.exp (-x 0) := by rfl
@[simp, grind =] theorem kostoglouInit1D_apply (x : Euc[1]) :
    kostoglouInit1D x = Real.exp (-x 0) := by rfl

/-- Exact Kostoglou–Karabelas number density $u(t, x) = (1 + t)^2 e^{-x(1 + t)}$. -/
def kostoglouExact1D (t : ℝ) (x : Euc[1]) : ℝ := (1 + t) ^ 2 * Real.exp (-x 0 * (1 + t))
theorem kostoglouExact1D_def :
    kostoglouExact1D = fun t (x : Euc[1]) ↦ (1 + t) ^ 2 * Real.exp (-x 0 * (1 + t)) := by rfl
@[simp, grind =] theorem kostoglouExact1D_apply (t : ℝ) (x : Euc[1]) :
    kostoglouExact1D t x = (1 + t) ^ 2 * Real.exp (-x 0 * (1 + t)) := by rfl

/-- Initial value `kostoglouExact1D 0 = kostoglouInit1D`. -/
theorem kostoglouExact1D_zero (x : Euc[1]) : kostoglouExact1D 0 x = kostoglouInit1D x := by
  simp [kostoglouExact1D_apply, kostoglouInit1D_apply]

/-- Symmetry and nonnegativity of `productCollision1D` on $\mathbb{R}_+^1$. -/
theorem isSymmetricCollisionKernel_productCollision1D :
    IsSymmetricCollisionKernel (posOrthant 1) productCollision1D := by
  rw [isSymmetricCollisionKernel_iff]
  exact fun y hy z hz ↦ ⟨mul_comm _ _,
    mul_nonneg (mem_posOrthant_iff.mp hy 0).le (mem_posOrthant_iff.mp hz 0).le⟩

/-- Absence of oversize fragments for `binaryBreakage1D`. -/
theorem hasNoOversizeFragments_binaryBreakage1D :
    HasNoOversizeFragments (posOrthant 1) binaryBreakage1D := by
  rw [hasNoOversizeFragments_iff]
  rintro x _ y _ z _ ⟨i, hxy⟩
  rw [Subsingleton.elim i 0] at hxy
  rw [binaryBreakage1D_apply, ite_eq_right_iff]
  rintro ⟨_, hle⟩; linarith

private def euc1MeasEquiv : Euc[1] ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euc1MeasEquiv_apply (x : Euc[1]) : euc1MeasEquiv x = x 0 := rfl

private lemma measurePreserving_euc1MeasEquiv : MeasurePreserving euc1MeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

private lemma preimage_euc1_Ioi_zero : euc1MeasEquiv ⁻¹' Ioi (0 : ℝ) = posOrthant 1 := by
  ext x; simp [euc1MeasEquiv_apply, Fin.forall_fin_one]

private lemma preimage_euc1_Ici (x : Euc[1]) : euc1MeasEquiv ⁻¹' Ici (x 0) = upperRay x := by
  ext y; simp [euc1MeasEquiv_apply, Fin.forall_fin_one]

private lemma preimage_euc1_Ioc (y : Euc[1]) : euc1MeasEquiv ⁻¹' Ioc 0 (y 0) = lowerBox y := by
  ext x; simp [euc1MeasEquiv_apply, Fin.forall_fin_one]

private lemma setIntegral_posOrthant1 (g : ℝ → ℝ) :
    (∫ x in posOrthant 1, g (x 0)) = ∫ r in Ioi (0 : ℝ), g r := by
  rw [← preimage_euc1_Ioi_zero]
  exact measurePreserving_euc1MeasEquiv.setIntegral_preimage_emb
    euc1MeasEquiv.measurableEmbedding g (Ioi 0)

private lemma setIntegral_upperRay1 (x : Euc[1]) (g : ℝ → ℝ) :
    (∫ y in upperRay x, g (y 0)) = ∫ r in Ioi (x 0), g r := by
  rw [← preimage_euc1_Ici x]
  exact (measurePreserving_euc1MeasEquiv.setIntegral_preimage_emb
    euc1MeasEquiv.measurableEmbedding g (Ici (x 0))).trans integral_Ici_eq_integral_Ioi

private lemma setIntegral_lowerBox1 (y : Euc[1]) (g : ℝ → ℝ) :
    (∫ x in lowerBox y, g (x 0)) = ∫ r in Ioc 0 (y 0), g r := by
  rw [← preimage_euc1_Ioc y]
  exact measurePreserving_euc1MeasEquiv.setIntegral_preimage_emb
    euc1MeasEquiv.measurableEmbedding g (Ioc 0 (y 0))

private lemma integrableOn_posOrthant1 {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    IntegrableOn (fun x : Euc[1] ↦ g (x 0)) (posOrthant 1) := by
  rw [← preimage_euc1_Ioi_zero]
  exact (measurePreserving_euc1MeasEquiv.integrableOn_comp_preimage
    euc1MeasEquiv.measurableEmbedding).mpr hg

private lemma integrableOn_upperRay1 (x : Euc[1]) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (x 0))) :
    IntegrableOn (fun y : Euc[1] ↦ g (y 0)) (upperRay x) := by
  rw [← preimage_euc1_Ici x]
  refine (measurePreserving_euc1MeasEquiv.integrableOn_comp_preimage
    euc1MeasEquiv.measurableEmbedding).mpr ?_
  rwa [IntegrableOn, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]

private lemma integrableOn_lowerBox1 (y : Euc[1]) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 (y 0))) :
    IntegrableOn (fun x : Euc[1] ↦ g (x 0)) (lowerBox y) := by
  rw [← preimage_euc1_Ioc y]
  exact (measurePreserving_euc1MeasEquiv.integrableOn_comp_preimage
    euc1MeasEquiv.measurableEmbedding).mpr hg

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r * a)) (Ioi c) := by
  have hEq : (fun r : ℝ ↦ Real.exp (-r * a)) = fun r ↦ Real.exp ((-a) * r) :=
    funext fun r ↦ by ring_nf
  rw [hEq]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) c

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ r in Ioi c, Real.exp (-r * a)) = Real.exp (-c * a) / a := by
  have hEq : (fun r : ℝ ↦ Real.exp (-r * a)) = fun r ↦ Real.exp ((-a) * r) :=
    funext fun r ↦ by ring_nf
  rw [hEq, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) c]
  have hne : a ≠ 0 := ha.ne'
  have hc : (-a) * c = -c * a := by ring
  rw [hc]; field_simp [hne]

private lemma integrableOn_mul_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r * a)) (Ioi 0) := by
  let F : ℝ → ℝ := fun r ↦ -((a * r + 1) / a ^ 2) * Real.exp (-r * a)
  have hDer : ∀ r : ℝ, HasDerivAt F (r * Real.exp (-r * a)) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -((a * s + 1) / a ^ 2)) (-a / a ^ 2) r :=
      ((((hasDerivAt_id r).const_mul a).add_const 1).div_const (a ^ 2)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * a)) (-a * Real.exp (-r * a)) r :=
      (((hasDerivAt_id r).neg.mul_const a).exp).congr_deriv (by simp; ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [ha.ne']; ring
  have hTendsto : Tendsto F atTop (𝓝 0) := by
    have hScale : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
    have hT1 : Tendsto (fun r : ℝ ↦ (a * r) * Real.exp (-(a * r))) atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hScale).congr fun r ↦ by simp
    have hT2 : Tendsto (fun r : ℝ ↦ Real.exp (-(a * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
    have h0 := (hT1.add hT2).const_mul (-(1 / a ^ 2))
    simp only [add_zero, mul_zero] at h0
    refine h0.congr fun r ↦ ?_
    dsimp only [F]
    rw [show -(a * r) = -r * a by ring]; ring
  exact integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hDer r)
    (fun r hr ↦ mul_nonneg hr.le (Real.exp_pos _).le) hTendsto

private lemma integral_mul_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-r * a)) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ -((a * r + 1) / a ^ 2) * Real.exp (-r * a)
  have hDer : ∀ r : ℝ, HasDerivAt F (r * Real.exp (-r * a)) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -((a * s + 1) / a ^ 2)) (-a / a ^ 2) r :=
      ((((hasDerivAt_id r).const_mul a).add_const 1).div_const (a ^ 2)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * a)) (-a * Real.exp (-r * a)) r :=
      (((hasDerivAt_id r).neg.mul_const a).exp).congr_deriv (by simp; ring)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [ha.ne']; ring
  have hTendsto : Tendsto F atTop (𝓝 0) := by
    have hScale : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
    have hT1 : Tendsto (fun r : ℝ ↦ (a * r) * Real.exp (-(a * r))) atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hScale).congr fun r ↦ by simp
    have hT2 : Tendsto (fun r : ℝ ↦ Real.exp (-(a * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
    have h0 := (hT1.add hT2).const_mul (-(1 / a ^ 2))
    simp only [add_zero, mul_zero] at h0
    refine h0.congr fun r ↦ ?_
    dsimp only [F]
    rw [show -(a * r) = -r * a by ring]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hDer r)
    (integrableOn_mul_exp_neg_mul_Ioi_zero ha) hTendsto]
  simp [F]

/-- Binary fragment multiplicity $\nu = 2$ for `binaryBreakage1D` on $\mathbb{R}_+^1$. -/
theorem hasFragmentMultiplicity_binaryBreakage1D :
    HasFragmentMultiplicity (posOrthant 1) binaryBreakage1D (fun _ _ ↦ 2) := by
  rw [hasFragmentMultiplicity_iff]
  intro y hy z _
  have hy0 : 0 < y 0 := mem_posOrthant_iff.mp hy 0
  have hEq : ∀ x ∈ lowerBox y, binaryBreakage1D x y z = 2 / y 0 := fun x hx ↦ by
    rw [binaryBreakage1D_apply, ite_eq_left_iff]
    exact fun h ↦ absurd (mem_lowerBox_iff.mp hx 0) h
  have hInt1 : IntegrableOn (fun _ : ℝ ↦ 2 / y 0) (Ioc 0 (y 0)) :=
    continuous_const.integrableOn_Ioc
  refine ⟨(integrableOn_lowerBox1 y hInt1).congr_fun (fun x hx ↦ (hEq x hx).symm)
      (measurableSet_lowerBox y), ?_, le_rfl⟩
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEq,
    setIntegral_lowerBox1 y (fun _ ↦ 2 / y 0), ← intervalIntegral.integral_of_le hy0.le,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hy0.ne']

/-- Local fragment hypervolume conservation for `binaryBreakage1D` on $\mathbb{R}_+^1$. -/
theorem conservesFragmentHypervolume_binaryBreakage1D :
    ConservesFragmentHypervolume (posOrthant 1) binaryBreakage1D := by
  rw [conservesFragmentHypervolume_iff]
  intro y hy z _
  have hy0 : 0 < y 0 := mem_posOrthant_iff.mp hy 0
  have hEq : ∀ x ∈ lowerBox y, hypervolWeight x * binaryBreakage1D x y z = (2 / y 0) * x 0 :=
    fun x hx ↦ by
      rw [hypervolWeight_apply, Fin.prod_univ_one, binaryBreakage1D_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_lowerBox_iff.mp hx 0) h, mul_comm]
  have hInt1 : IntegrableOn (fun r : ℝ ↦ (2 / y 0) * r) (Ioc 0 (y 0)) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  refine ⟨(integrableOn_lowerBox1 y hInt1).congr_fun (fun x hx ↦ (hEq x hx).symm)
      (measurableSet_lowerBox y), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEq,
    setIntegral_lowerBox1 y (fun r ↦ (2 / y 0) * r), ← intervalIntegral.integral_of_le hy0.le,
    intervalIntegral.integral_const_mul, integral_id, hypervolWeight_apply, Fin.prod_univ_one]
  field_simp [hy0.ne']; ring

/-- Exact total particle number $\mathcal{M}_0(t) = 1 + t$ of `kostoglouExact1D`. -/
theorem totalNumber_kostoglouExact1D {t : ℝ} (ht : 0 ≤ t) :
    totalNumber (kostoglouExact1D t) = 1 + t := by
  have ha : 0 < 1 + t := by linarith
  rw [totalNumber_apply, show (fun x : Euc[1] ↦ kostoglouExact1D t x) =
      fun x ↦ (1 + t) ^ 2 * Real.exp (-x 0 * (1 + t)) from rfl,
    setIntegral_posOrthant1 (fun r ↦ (1 + t) ^ 2 * Real.exp (-r * (1 + t))),
    integral_const_mul, integral_exp_neg_mul_Ioi ha 0]
  simp only [neg_zero, zero_mul, Real.exp_zero]
  field_simp [ha.ne']

/-- Exact total hypervolume $\mathcal{M}_1(t) = 1$ of `kostoglouExact1D`. -/
theorem totalHypervol_kostoglouExact1D {t : ℝ} (ht : 0 ≤ t) :
    totalHypervol (kostoglouExact1D t) = 1 := by
  have ha : 0 < 1 + t := by linarith
  have hFn : (fun x : Euc[1] ↦ hypervolWeight x * kostoglouExact1D t x) =
      fun x ↦ (1 + t) ^ 2 * (x 0 * Real.exp (-x 0 * (1 + t))) := by
    ext x; rw [hypervolWeight_apply, Fin.prod_univ_one, kostoglouExact1D_apply]; ring
  rw [totalHypervol_apply, hFn,
    setIntegral_posOrthant1 (fun r ↦ (1 + t) ^ 2 * (r * Real.exp (-r * (1 + t)))),
    integral_const_mul, integral_mul_exp_neg_mul_Ioi_zero ha,
    mul_one_div_cancel (pow_ne_zero 2 ha.ne')]

/-- Exact collisional loss evaluation for `kostoglouExact1D` on $\mathbb{R}_+^1$. -/
theorem contLoss_kostoglouExact1D {t : ℝ} (ht : 0 ≤ t) {x : Euc[1]} (_hx : x ∈ posOrthant 1) :
    contLoss productCollision1D (kostoglouExact1D t) x =
      x 0 * (1 + t) ^ 2 * Real.exp (-x 0 * (1 + t)) := by
  have ha : 0 < 1 + t := by linarith
  rw [contLoss_apply]
  have hCongr : ∀ y ∈ posOrthant 1,
      productCollision1D x y * kostoglouExact1D t x * kostoglouExact1D t y =
        (x 0 * (1 + t) ^ 4 * Real.exp (-x 0 * (1 + t))) *
          (y 0 * Real.exp (-y 0 * (1 + t))) := fun y _ ↦ by
    rw [productCollision1D_apply, kostoglouExact1D_apply, kostoglouExact1D_apply]
    ring
  rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hCongr,
    setIntegral_posOrthant1 (fun r ↦ (x 0 * (1 + t) ^ 4 * Real.exp (-x 0 * (1 + t))) *
      (r * Real.exp (-r * (1 + t)))),
    integral_const_mul, integral_mul_exp_neg_mul_Ioi_zero ha]
  field_simp [ha.ne']

private lemma integral_upperRay_kostoglouExact1D {t : ℝ} (ht : 0 ≤ t) {x : Euc[1]}
    (hx : x ∈ posOrthant 1) (z : Euc[1]) :
    (∫ y in upperRay x, binaryBreakage1D x y z * productCollision1D y z *
      kostoglouExact1D t y * kostoglouExact1D t z) =
      (2 * (1 + t) ^ 3 * Real.exp (-x 0 * (1 + t))) *
        (z 0 * Real.exp (-z 0 * (1 + t))) := by
  have ha : 0 < 1 + t := by linarith
  have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
  have hInner : ∀ y ∈ upperRay x,
      binaryBreakage1D x y z * productCollision1D y z *
        kostoglouExact1D t y * kostoglouExact1D t z =
      (2 * z 0 * (1 + t) ^ 4 * Real.exp (-z 0 * (1 + t))) *
        Real.exp (-y 0 * (1 + t)) := fun y hy ↦ by
    have hyx : x 0 ≤ y 0 := mem_upperRay_iff.mp hy 0
    have hy0 : 0 < y 0 := hx0.trans_le hyx
    rw [binaryBreakage1D_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx0, hyx⟩ h),
      productCollision1D_apply, kostoglouExact1D_apply, kostoglouExact1D_apply]
    field_simp [hy0.ne']
  rw [setIntegral_congr_fun (measurableSet_upperRay x) hInner,
    setIntegral_upperRay1 x (fun r ↦ (2 * z 0 * (1 + t) ^ 4 * Real.exp (-z 0 * (1 + t))) *
      Real.exp (-r * (1 + t))),
    integral_const_mul, integral_exp_neg_mul_Ioi ha (x 0)]
  field_simp [ha.ne']

/-- Exact breakage gain evaluation for `kostoglouExact1D` on $\mathbb{R}_+^1$. -/
theorem contGain_kostoglouExact1D {t : ℝ} (ht : 0 ≤ t) {x : Euc[1]} (hx : x ∈ posOrthant 1) :
    contGain binaryBreakage1D productCollision1D (kostoglouExact1D t) x =
      2 * (1 + t) * Real.exp (-x 0 * (1 + t)) := by
  have ha : 0 < 1 + t := by linarith
  rw [contGain_apply, setIntegral_congr_fun (measurableSet_posOrthant 1)
    (fun z _ ↦ integral_upperRay_kostoglouExact1D ht hx z),
    setIntegral_posOrthant1 (fun r ↦ (2 * (1 + t) ^ 3 * Real.exp (-x 0 * (1 + t))) *
      (r * Real.exp (-r * (1 + t)))),
    integral_const_mul, integral_mul_exp_neg_mul_Ioi_zero ha]
  field_simp [ha.ne']

/-- Verification that `kostoglouExact1D` is an exact classical solution of the 1D continuous
nonlinear collisional breakage equation on $[0, T] \times \mathbb{R}_+^1$. -/
theorem isContNCBESolution_kostoglouExact1D (T : ℝ) :
    IsContNCBESolution binaryBreakage1D productCollision1D kostoglouInit1D
      kostoglouExact1D T := by
  rw [isContNCBESolution_iff]
  refine ⟨fun x _ ↦ kostoglouExact1D_zero x,
    fun t _ x _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le,
    fun t ht x hx z _ ↦ ?_, fun t ht x hx ↦ ?_, fun t ht x _ ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have ha : 0 < 1 + t := by linarith [ht.1]
    have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
    refine (integrableOn_upperRay1 x ((integrableOn_exp_neg_mul_Ioi ha (x 0)).const_mul
      (2 * z 0 * (1 + t) ^ 4 * Real.exp (-z 0 * (1 + t))))).congr_fun
      (fun y hy ↦ ?_) (measurableSet_upperRay x)
    have hyx : x 0 ≤ y 0 := mem_upperRay_iff.mp hy 0
    have hy0 : 0 < y 0 := hx0.trans_le hyx
    symm
    rw [binaryBreakage1D_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx0, hyx⟩ h),
      productCollision1D_apply, kostoglouExact1D_apply, kostoglouExact1D_apply]
    field_simp [hy0.ne']
  · have ha : 0 < 1 + t := by linarith [ht.1]
    exact (integrableOn_posOrthant1 ((integrableOn_mul_exp_neg_mul_Ioi_zero ha).const_mul
      (2 * (1 + t) ^ 3 * Real.exp (-x 0 * (1 + t))))).congr_fun
      (fun z _ ↦ (integral_upperRay_kostoglouExact1D ht.1 hx z).symm)
      (measurableSet_posOrthant 1)
  · have ha : 0 < 1 + t := by linarith [ht.1]
    exact (integrableOn_posOrthant1 ((integrableOn_mul_exp_neg_mul_Ioi_zero ha).const_mul
      (x 0 * (1 + t) ^ 4 * Real.exp (-x 0 * (1 + t))))).congr_fun
      (fun y _ ↦ by
        rw [productCollision1D_apply, kostoglouExact1D_apply, kostoglouExact1D_apply]; ring)
      (measurableSet_posOrthant 1)
  · rw [contGain_kostoglouExact1D ht.1 hx, contLoss_kostoglouExact1D ht.1 hx]
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t :=
      (((hasDerivAt_id t).const_add 1).pow 2).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-x 0 * (1 + s)))
        (-x 0 * Real.exp (-x 0 * (1 + t))) t :=
      ((((hasDerivAt_id t).const_add 1).const_mul (-x 0)).exp).congr_deriv (by simp; ring)
    exact (h1.mul h2).congr_deriv (by ring)

end KostoglouKarabelas1D

/-! ### 3. Multidimensional Product-Kernel Shatter Fragmentation and Exact Moment Laws -/

section MultidimProductShatter

private lemma continuous_fin_prod {X : Type*} [TopologicalSpace X] {d : ℕ}
    {g : Fin d → X → ℝ} (hg : ∀ i, Continuous (g i)) :
    Continuous fun x ↦ ∏ i : Fin d, g i x := by
  have h : ∀ s : Finset (Fin d), Continuous fun x ↦ ∏ i ∈ s, g i x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      rw [show (fun x ↦ ∏ i ∈ Finset.cons a s ha, g i x) = g a * fun x ↦ ∏ i ∈ s, g i x from
        funext fun _ ↦ Finset.prod_cons ha]
      exact (hg a).mul ih
  exact h Finset.univ

private lemma continuous_hypervolWeight {d : ℕ} : Continuous (hypervolWeight : Euc[d] → ℝ) := by
  rw [hypervolWeight_def]
  exact continuous_fin_prod fun i ↦ (EuclideanSpace.proj i).continuous

/-- Multidimensional product collision kernel
$\Gamma(x, y) = \big(\prod_{i=1}^d x_i\big) \big(\prod_{i=1}^d y_i\big)$. -/
def productCollisionKernel {d : ℕ} (x y : Euc[d]) : ℝ :=
  hypervolWeight x * hypervolWeight y
theorem productCollisionKernel_def {d : ℕ} : productCollisionKernel (d := d) =
    fun x y ↦ hypervolWeight x * hypervolWeight y := by rfl
@[simp, grind =] theorem productCollisionKernel_apply {d : ℕ} (x y : Euc[d]) :
    productCollisionKernel x y = hypervolWeight x * hypervolWeight y := by rfl

/-- One-dimensional specialization `productCollisionKernel = productCollision1D`. -/
theorem productCollisionKernel_fin1 (x y : Euc[1]) :
    productCollisionKernel x y = productCollision1D x y := by
  simp [productCollisionKernel_apply, productCollision1D_apply, hypervolWeight_apply]

/-- Multidimensional uniform shatter breakage kernel
$\beta(x, y, z) = 2^d / \prod_{i=1}^d y_i$ on $(0, y]$. -/
def shatterBreakageKernel {d : ℕ} (x y _z : Euc[d]) : ℝ :=
  if x ∈ lowerBox y then (2 : ℝ) ^ d / hypervolWeight y else 0
theorem shatterBreakageKernel_def {d : ℕ} : shatterBreakageKernel (d := d) =
    fun x y _z ↦ if x ∈ lowerBox y then (2 : ℝ) ^ d / hypervolWeight y else 0 := by rfl
@[simp, grind =] theorem shatterBreakageKernel_apply {d : ℕ} (x y z : Euc[d]) :
    shatterBreakageKernel x y z =
      if x ∈ lowerBox y then (2 : ℝ) ^ d / hypervolWeight y else 0 := by rfl

/-- One-dimensional specialization `shatterBreakageKernel = binaryBreakage1D`. -/
theorem shatterBreakageKernel_fin1 (x y z : Euc[1]) :
    shatterBreakageKernel x y z = binaryBreakage1D x y z := by
  simp only [shatterBreakageKernel_apply, binaryBreakage1D_apply, hypervolWeight_apply,
    Fin.prod_univ_one]
  by_cases h : 0 < x 0 ∧ x 0 ≤ y 0
  · have hxl : x ∈ lowerBox y := mem_lowerBox_iff.mpr (Fin.forall_fin_one.mpr h)
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hxl hc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      pow_one]
  · have hxl : x ∉ lowerBox y := fun hm ↦ h (Fin.forall_fin_one.mp (mem_lowerBox_iff.mp hm))
    rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hxl, ite_eq_right_iff.mpr fun hm ↦ absurd hm h]

/-- Symmetry and nonnegativity of `productCollisionKernel` on $\mathbb{R}_+^d$. -/
theorem isSymmetricCollisionKernel_productCollisionKernel {d : ℕ} :
    IsSymmetricCollisionKernel (posOrthant d) (productCollisionKernel (d := d)) := by
  rw [isSymmetricCollisionKernel_iff]
  refine fun y hy z hz ↦ ⟨mul_comm _ _, ?_⟩
  simp only [productCollisionKernel_apply, hypervolWeight_apply]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ (mem_posOrthant_iff.mp hy i).le)
    (Finset.prod_nonneg fun i _ ↦ (mem_posOrthant_iff.mp hz i).le)

/-- Absence of oversize fragments for `shatterBreakageKernel` on any domain $S \subseteq
\mathbb{R}^d$. -/
theorem hasNoOversizeFragments_shatterBreakageKernel {d : ℕ} (S : Set Euc[d]) :
    HasNoOversizeFragments S (shatterBreakageKernel (d := d)) := by
  rw [hasNoOversizeFragments_iff]
  rintro x _ y _ z _ ⟨i, hxy⟩
  rw [shatterBreakageKernel_apply, ite_eq_right_iff]
  intro hx; linarith [(mem_lowerBox_iff.mp hx i).2]

private lemma volume_restrict_univ_pi {d : ℕ} (s : Fin d → Set ℝ)
    (_hs : ∀ i, MeasurableSet (s i)) :
    (volume : Measure (Fin d → ℝ)).restrict (Set.pi univ s) =
      Measure.pi fun i ↦ volume.restrict (s i) := by
  symm; refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
    volume_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (ht i)).symm

private lemma preimage_toLp_symm_lowerBox {d : ℕ} (y : Euc[d]) :
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi univ fun i ↦ Ioc 0 (y i)) =
      lowerBox y := by
  ext x; simp

private lemma volume_lowerBox_eq {d : ℕ} (y : Euc[d]) :
    volume (lowerBox y) = ∏ i : Fin d, ENNReal.ofReal (y i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← preimage_toLp_symm_lowerBox y,
    he.measure_preimage_emb e.measurableEmbedding (Set.pi univ fun i ↦ Ioc 0 (y i)),
    Real.volume_pi_Ioc]
  simp only [sub_zero]

private lemma volume_lowerBox_lt_top {d : ℕ} (y : Euc[d]) : volume (lowerBox y) < ⊤ := by
  rw [volume_lowerBox_eq]; exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma volume_real_lowerBox_of_nonneg {d : ℕ} {y : Euc[d]} (hy : ∀ i, 0 ≤ y i) :
    volume.real (lowerBox y) = hypervolWeight y := by
  rw [Measure.real_def, volume_lowerBox_eq, ENNReal.toReal_prod, hypervolWeight_apply]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hy i)

/-- Fragment multiplicity $\nu = 2^d \ge 2$ for `shatterBreakageKernel` on $\mathbb{R}_+^d$
($d \ge 1$). -/
theorem hasFragmentMultiplicity_shatterBreakageKernel {d : ℕ} (hd : 0 < d) :
    HasFragmentMultiplicity (posOrthant d) shatterBreakageKernel (fun _ _ ↦ (2 : ℝ) ^ d) := by
  rw [hasFragmentMultiplicity_iff]
  intro y hy z _
  have hyPos : 0 < hypervolWeight y := by
    rw [hypervolWeight_apply]; exact Finset.prod_pos fun i _ ↦ mem_posOrthant_iff.mp hy i
  have hEq : ∀ x ∈ lowerBox y, shatterBreakageKernel x y z = (2 : ℝ) ^ d / hypervolWeight y :=
    fun x hx ↦ by rw [shatterBreakageKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  refine ⟨(integrableOn_const (hs := (volume_lowerBox_lt_top y).ne)).congr_fun
      (fun x hx ↦ (hEq x hx).symm) (measurableSet_lowerBox y), ?_, h2le⟩
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hEq, setIntegral_const, smul_eq_mul,
    volume_real_lowerBox_of_nonneg (fun i ↦ (mem_posOrthant_iff.mp hy i).le),
    mul_div_cancel₀ _ hyPos.ne']

/-- Fragment multiplicity $\nu = 2^d \ge 2$ for `shatterBreakageKernel` on $\mathcal{D}$. -/
theorem hasFragmentMultiplicity_truncDomain_shatterBreakageKernel {d : ℕ} (hd : 0 < d)
    (xMax : Fin d → ℝ) :
    HasFragmentMultiplicity (truncDomain xMax : Set Euc[d]) shatterBreakageKernel
      (fun _ _ ↦ (2 : ℝ) ^ d) := by
  rw [hasFragmentMultiplicity_iff]
  intro y hy z hz
  exact (hasFragmentMultiplicity_iff.mp (hasFragmentMultiplicity_shatterBreakageKernel hd))
    y (truncDomain_subset_posOrthant xMax hy) z (truncDomain_subset_posOrthant xMax hz)

/-- Local fragment hypervolume conservation for `shatterBreakageKernel` on $\mathbb{R}_+^d$. -/
theorem conservesFragmentHypervolume_shatterBreakageKernel {d : ℕ} :
    ConservesFragmentHypervolume (posOrthant d) (shatterBreakageKernel (d := d)) := by
  rw [conservesFragmentHypervolume_iff]
  intro y hy z _
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let f : Fin d → ℝ → ℝ := fun i t ↦ 2 * t / y i
  have hProdEq : ∀ x ∈ lowerBox y,
      hypervolWeight x * shatterBreakageKernel x y z = ∏ i : Fin d, f i (e x i) := fun x hx ↦ by
    rw [shatterBreakageKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    dsimp only [f]
    have heq : ∀ i : Fin d, e x i = x i := fun _ ↦ rfl
    simp_rw [heq, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin, ← hypervolWeight_apply]
    ring
  have hCoordInt : ∀ i : Fin d, Integrable (f i) (volume.restrict (Ioc 0 (y i))) :=
    fun i ↦ Continuous.integrableOn_Ioc (by dsimp only [f]; fun_prop)
  have hPiInt : IntegrableOn (fun w : Fin d → ℝ ↦ ∏ i, f i (w i))
      (Set.pi univ fun i ↦ Ioc 0 (y i)) := by
    rw [IntegrableOn, volume_restrict_univ_pi _ (fun _ ↦ measurableSet_Ioc)]
    exact Integrable.fintype_prod_dep hCoordInt
  have hEucInt : IntegrableOn (fun x : Euc[d] ↦ ∏ i, f i (e x i)) (lowerBox y) := by
    rw [← preimage_toLp_symm_lowerBox y]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hPiInt
  refine ⟨hEucInt.congr_fun (fun x hx ↦ (hProdEq x hx).symm) (measurableSet_lowerBox y), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_lowerBox y) hProdEq, ← preimage_toLp_symm_lowerBox y,
    he.setIntegral_preimage_emb e.measurableEmbedding (fun w : Fin d → ℝ ↦ ∏ i, f i (w i)) _,
    volume_restrict_univ_pi _ (fun _ ↦ measurableSet_Ioc),
    MeasureTheory.integral_fintype_prod_eq_prod, hypervolWeight_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hyi : 0 < y i := mem_posOrthant_iff.mp hy i
  have hLin : (fun t : ℝ ↦ f i t) = fun t ↦ (2 / y i) * t := funext fun t ↦ by dsimp [f]; ring
  rw [hLin, ← intervalIntegral.integral_of_le hyi.le, intervalIntegral.integral_const_mul,
    integral_id]
  field_simp [hyi.ne']; ring

/-- Local fragment hypervolume conservation for `shatterBreakageKernel` on $\mathcal{D}$. -/
theorem conservesFragmentHypervolume_truncDomain_shatterBreakageKernel {d : ℕ}
    (xMax : Fin d → ℝ) :
    ConservesFragmentHypervolume (truncDomain xMax : Set Euc[d]) shatterBreakageKernel := by
  rw [conservesFragmentHypervolume_iff]
  intro y hy z hz
  exact (conservesFragmentHypervolume_iff.mp conservesFragmentHypervolume_shatterBreakageKernel)
    y (truncDomain_subset_posOrthant xMax hy) z (truncDomain_subset_posOrthant xMax hz)

private lemma measurableSet_fst_mem_lowerBox {d : ℕ} :
    MeasurableSet {p : Euc[d] × Euc[d] × Euc[d] | p.1 ∈ lowerBox p.2.1} := by
  rw [show {p : Euc[d] × Euc[d] × Euc[d] | p.1 ∈ lowerBox p.2.1} =
      ⋂ i : Fin d, ({p | 0 < p.1 i} ∩ {p | p.1 i ≤ p.2.1 i}) by ext; simp]
  exact .iInter fun i ↦
    ((isOpen_lt continuous_const
      ((EuclideanSpace.proj i).continuous.comp continuous_fst)).measurableSet).inter
    ((isClosed_le ((EuclideanSpace.proj i).continuous.comp continuous_fst)
      ((EuclideanSpace.proj i).continuous.comp
        (continuous_fst.comp continuous_snd))).measurableSet)

/-- Boundedness `IsBoundedCollisionKernel xMax productCollisionKernel (truncVol xMax ^ 2)` on
$\mathcal{D}$. -/
theorem isBoundedCollisionKernel_productCollisionKernel {d : ℕ} {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ xMax i) :
    IsBoundedCollisionKernel xMax productCollisionKernel ((truncVol xMax) ^ 2) := by
  rw [isBoundedCollisionKernel_iff]
  have hCont : Continuous (Function.uncurry (productCollisionKernel (d := d))) := by
    rw [Function.uncurry_def]
    exact (continuous_hypervolWeight.comp continuous_fst).mul
      (continuous_hypervolWeight.comp continuous_snd)
  refine ⟨sq_nonneg _, hCont.continuousOn, fun x hxD y hyD ↦ ?_⟩
  have hxNonneg : 0 ≤ hypervolWeight x := by
    rw [hypervolWeight_apply]
    exact Finset.prod_nonneg fun i _ ↦ (mem_truncDomain_iff.mp hxD i).1.le
  have hyNonneg : 0 ≤ hypervolWeight y := by
    rw [hypervolWeight_apply]
    exact Finset.prod_nonneg fun i _ ↦ (mem_truncDomain_iff.mp hyD i).1.le
  have hxLe : hypervolWeight x ≤ truncVol xMax := by
    rw [hypervolWeight_apply, truncVol_apply]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (mem_truncDomain_iff.mp hxD i).1.le)
      fun i _ ↦ (mem_truncDomain_iff.mp hxD i).2.le
  have hyLe : hypervolWeight y ≤ truncVol xMax := by
    rw [hypervolWeight_apply, truncVol_apply]
    exact Finset.prod_le_prod₀ (fun i _ ↦ (mem_truncDomain_iff.mp hyD i).1.le)
      fun i _ ↦ (mem_truncDomain_iff.mp hyD i).2.le
  refine ⟨mul_nonneg hxNonneg hyNonneg, ?_⟩
  rw [productCollisionKernel_apply, sq]
  exact mul_le_mul hxLe hyLe hyNonneg (truncVol_nonneg hx)

/-- Combined-kernel boundedness
`IsBoundedCombinedKernel xMax shatterBreakageKernel productCollisionKernel (2^d * truncVol xMax)`
on $\mathcal{D}$, demonstrating joint non-vacuity for singular shatter kernels. -/
theorem isBoundedCombinedKernel_shatter_product {d : ℕ} {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ xMax i) :
    IsBoundedCombinedKernel xMax shatterBreakageKernel productCollisionKernel
      ((2 : ℝ) ^ d * truncVol xMax) := by
  rw [isBoundedCombinedKernel_iff]
  have hMeasβ : Measurable fun p : Euc[d] × Euc[d] × Euc[d] ↦
      shatterBreakageKernel p.1 p.2.1 p.2.2 := by
    have hEq : (fun p : Euc[d] × Euc[d] × Euc[d] ↦ shatterBreakageKernel p.1 p.2.1 p.2.2) =
        {p | p.1 ∈ lowerBox p.2.1}.indicator
          (fun p ↦ (2 : ℝ) ^ d / hypervolWeight p.2.1) := by
      ext p; rw [shatterBreakageKernel_apply]
      by_cases hp : p.1 ∈ lowerBox p.2.1
      · have hBox : p ∈ {q : Euc[d] × Euc[d] × Euc[d] | q.1 ∈ lowerBox q.2.1} := hp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, indicator_of_mem hBox]
      · have hNotBox : p ∉ {q : Euc[d] × Euc[d] × Euc[d] | q.1 ∈ lowerBox q.2.1} := hp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, indicator_of_notMem hNotBox]
    rw [hEq]
    exact (measurable_const.div
      (continuous_hypervolWeight.comp (continuous_fst.comp continuous_snd)).measurable).indicator
      measurableSet_fst_mem_lowerBox
  have hMeasΓ : Measurable fun p : Euc[d] × Euc[d] × Euc[d] ↦
      productCollisionKernel p.2.1 p.2.2 :=
    ((continuous_hypervolWeight.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_hypervolWeight.comp (continuous_snd.comp continuous_snd))).measurable
  refine ⟨mul_nonneg (by positivity) (truncVol_nonneg hx),
    (hMeasβ.mul hMeasΓ).aestronglyMeasurable, fun x _ y hyD z hzD ↦ ?_⟩
  rw [shatterBreakageKernel_apply]
  split_ifs with hxy
  · have hyPos : 0 < hypervolWeight y := by
      rw [hypervolWeight_apply]
      exact Finset.prod_pos fun i _ ↦ (mem_truncDomain_iff.mp hyD i).1
    have hzNonneg : 0 ≤ hypervolWeight z := by
      rw [hypervolWeight_apply]
      exact Finset.prod_nonneg fun i _ ↦ (mem_truncDomain_iff.mp hzD i).1.le
    have hzLe : hypervolWeight z ≤ truncVol xMax := by
      rw [hypervolWeight_apply, truncVol_apply]
      exact Finset.prod_le_prod₀ (fun i _ ↦ (mem_truncDomain_iff.mp hzD i).1.le)
        fun i _ ↦ (mem_truncDomain_iff.mp hzD i).2.le
    rw [productCollisionKernel_apply,
      show (2 : ℝ) ^ d / hypervolWeight y * (hypervolWeight y * hypervolWeight z) =
        (2 : ℝ) ^ d * hypervolWeight z by field_simp [hyPos.ne'],
      abs_of_nonneg (mul_nonneg (by positivity) hzNonneg)]
    exact mul_le_mul_of_nonneg_left hzLe (by positivity)
  · rw [zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (truncVol_nonneg hx)

/-- Unconditional hypervolume cancellation
$\mathcal{B}(u, v; \prod_i x_i) = \mathcal{A}(u, v; \prod_i x_i)$ on $\mathcal{D}$ for
`(shatterBreakageKernel, productCollisionKernel)`. -/
theorem breakForm_eq_aggForm_shatter_product {d : ℕ} {xMax : Fin d → ℝ} (hx : ∀ i, 0 ≤ xMax i)
    (u v : TruncL2 xMax) :
    breakForm xMax shatterBreakageKernel productCollisionKernel u v (truncHypervolL2 xMax hx) =
      aggForm xMax productCollisionKernel u v (truncHypervolL2 xMax hx) :=
  breakForm_eq_aggForm_truncHypervolL2 hx (isBoundedCollisionKernel_productCollisionKernel hx)
    (isBoundedCombinedKernel_shatter_product hx)
    (conservesFragmentHypervolume_truncDomain_shatterBreakageKernel xMax) u v

/-- Exact factored zeroth-moment form identity on $\mathcal{D}$ for
`(shatterBreakageKernel, productCollisionKernel)`. -/
theorem breakForm_sub_aggForm_shatter_product {d : ℕ} (hd : 0 < d) {xMax : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ xMax i) (u v : TruncL2 xMax) :
    breakForm xMax shatterBreakageKernel productCollisionKernel u v (truncConstOneL2 xMax) -
        aggForm xMax productCollisionKernel u v (truncConstOneL2 xMax) =
      ((2 : ℝ) ^ d - 1) * truncHypervolMoment xMax hx u * truncHypervolMoment xMax hx v := by
  rw [breakForm_sub_aggForm_truncConstOneL2 (isBoundedCollisionKernel_productCollisionKernel hx)
    (isBoundedCombinedKernel_shatter_product hx)
    (hasFragmentMultiplicity_truncDomain_shatterBreakageKernel hd xMax)]
  have hAeD : ∀ᵐ q ∂truncMeasure xMax, q ∈ truncDomain xMax := by
    rw [truncMeasure_def]; exact ae_restrict_mem (measurableSet_truncDomain xMax)
  have hOuter : (fun z : Euc[d] ↦ ∫ y, ((2 : ℝ) ^ d - 1) * productCollisionKernel y z *
        (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z ∂truncMeasure xMax) =ᵐ[truncMeasure xMax]
      fun z ↦ (((2 : ℝ) ^ d - 1) * truncHypervolMoment xMax hx u) *
        (hypervolWeight z * (v : Euc[d] → ℝ) z) := by
    filter_upwards [hAeD] with z _
    have hInner : (fun y : Euc[d] ↦ ((2 : ℝ) ^ d - 1) * productCollisionKernel y z *
          (u : Euc[d] → ℝ) y * (v : Euc[d] → ℝ) z) =ᵐ[truncMeasure xMax]
        fun y ↦ (((2 : ℝ) ^ d - 1) * (hypervolWeight z * (v : Euc[d] → ℝ) z)) *
          (hypervolWeight y * (u : Euc[d] → ℝ) y) := by
      filter_upwards [hAeD] with y _
      rw [productCollisionKernel_apply]
      ring
    rw [integral_congr_ae hInner, integral_const_mul, ← truncHypervolMoment_eq_integral xMax hx u]
    ring
  rw [integral_congr_ae hOuter, integral_const_mul, ← truncHypervolMoment_eq_integral xMax hx v,
    mul_assoc]

/-- Exact continuous zeroth-moment production rate $((2^d - 1) \mathcal{M}_1(u)^2)$ on
$\mathbb{R}_+^d$ for `(shatterBreakageKernel, productCollisionKernel)`. -/
theorem contGain_sub_contLoss_totalNumber_shatter_product {d : ℕ} (hd : 0 < d) {u : Euc[d] → ℝ}
    (hu : IntegrableOn (fun x ↦ hypervolWeight x * u x) (posOrthant d)) :
    (∫ x in posOrthant d,
        (contGain shatterBreakageKernel productCollisionKernel u x -
          contLoss productCollisionKernel u x)) =
      ((2 : ℝ) ^ d - 1) * (totalHypervol u) ^ 2 := by
  let wPos : Euc[d] → ℝ := (posOrthant d).indicator fun x ↦ hypervolWeight x * u x
  let uPos : Euc[d] → ℝ := (posOrthant d).indicator u
  have hwInt : Integrable wPos volume :=
    (integrable_indicator_iff (measurableSet_posOrthant d)).mpr hu
  have huMeas : AEStronglyMeasurable uPos volume := by
    rw [aestronglyMeasurable_indicator_iff (measurableSet_posOrthant d)]
    have hEqOn : EqOn u (fun x ↦ (hypervolWeight x)⁻¹ * (hypervolWeight x * u x))
        (posOrthant d) := fun x hx ↦ by
      have hxPos : 0 < hypervolWeight x := by
        rw [hypervolWeight_apply]; exact Finset.prod_pos fun i _ ↦ mem_posOrthant_iff.mp hx i
      field_simp [hxPos.ne']
    exact ((continuous_hypervolWeight.measurable.inv.aemeasurable.restrict.mul
      hu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).congr
      (ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun x hx ↦ (hEqOn hx).symm)
  have hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦
      productCollisionKernel q.1 q.2 * u q.1 * u q.2) (posOrthant d ×ˢ posOrthant d) := by
    have hMeasR : (volume : Measure (Euc[d] × Euc[d])).restrict (posOrthant d ×ˢ posOrthant d) =
        (volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d)) := by
      rw [Measure.prod_restrict]; rfl
    have hProd : IntegrableOn (fun q : Euc[d] × Euc[d] ↦
        (hypervolWeight q.1 * u q.1) * (hypervolWeight q.2 * u q.2))
        (posOrthant d ×ˢ posOrthant d) := by
      rw [IntegrableOn, hMeasR]; exact hu.mul_prod hu
    refine hProd.congr_fun (fun ⟨y, z⟩ _ ↦ ?_)
      ((measurableSet_posOrthant d).prod (measurableSet_posOrthant d))
    dsimp only; rw [productCollisionKernel_apply]; ring
  let B : Set (Euc[d] × Euc[d] × Euc[d]) := {p | p.1 ∈ lowerBox p.2.1}
  let G := (contGainDomain d).indicator fun p : Euc[d] × Euc[d] × Euc[d] ↦
    shatterBreakageKernel p.1 p.2.1 p.2.2 * productCollisionKernel p.2.1 p.2.2 *
      u p.2.1 * u p.2.2
  have hGEq : G = B.indicator fun p ↦ (2 : ℝ) ^ d * uPos p.2.1 * wPos p.2.2 := by
    ext ⟨x, y, z⟩
    by_cases hxl : x ∈ lowerBox y
    · have hy : y ∈ posOrthant d := mem_posOrthant_iff.mpr fun i ↦
        (mem_lowerBox_iff.mp hxl i).1.trans_le (mem_lowerBox_iff.mp hxl i).2
      have hyPos : 0 < hypervolWeight y := by
        rw [hypervolWeight_apply]; exact Finset.prod_pos fun i _ ↦ mem_posOrthant_iff.mp hy i
      have hxy := mem_posOrthant_and_mem_upperRay_iff.mpr ⟨hy, hxl⟩
      have hMemBox : (x, y, z) ∈ B := hxl
      by_cases hz : z ∈ posOrthant d
      · have hMem : (x, y, z) ∈ contGainDomain d :=
          mem_contGainDomain_iff.mpr ⟨hxy.1, hxy.2, hz⟩
        dsimp only [G]
        rw [indicator_of_mem hMem, indicator_of_mem hMemBox]
        simp only [uPos, wPos, indicator_of_mem hy, indicator_of_mem hz,
          shatterBreakageKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hxl h,
          productCollisionKernel_apply]
        field_simp [hyPos.ne']
      · have hNotMem : (x, y, z) ∉ contGainDomain d :=
          fun h ↦ hz (mem_contGainDomain_iff.mp h).2.2
        dsimp only [G, wPos]
        rw [indicator_of_notMem hNotMem, indicator_of_mem hMemBox, indicator_of_notMem hz,
          mul_zero]
    · have hNotMem : (x, y, z) ∉ contGainDomain d := fun h ↦
        hxl (mem_posOrthant_and_mem_upperRay_iff.mp
          ⟨(mem_contGainDomain_iff.mp h).1, (mem_contGainDomain_iff.mp h).2.1⟩).2
      have hNotBox : (x, y, z) ∉ B := hxl
      dsimp only [G]
      rw [indicator_of_notMem hNotMem, indicator_of_notMem hNotBox]
  have hGMeas : AEStronglyMeasurable G
      ((volume : Measure Euc[d]).prod ((volume : Measure Euc[d]).prod volume)) := by
    rw [hGEq]
    have hW : AEStronglyMeasurable (fun q : Euc[d] × Euc[d] ↦ wPos q.2)
        ((volume : Measure Euc[d]).prod volume) :=
      hwInt.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hYZ : AEStronglyMeasurable (fun q : Euc[d] × Euc[d] ↦ (2 : ℝ) ^ d * uPos q.1 * wPos q.2)
        ((volume : Measure Euc[d]).prod volume) :=
      ((huMeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).const_mul
        ((2 : ℝ) ^ d)).mul hW
    exact (hYZ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator
      measurableSet_fst_mem_lowerBox
  have hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      shatterBreakageKernel p.1 p.2.1 p.2.2 * productCollisionKernel p.2.1 p.2.2 *
        u p.2.1 * u p.2.2) (contGainDomain d) := by
    rw [← integrable_indicator_iff (measurableSet_contGainDomain d)]
    change Integrable G ((volume : Measure Euc[d]).prod ((volume : Measure Euc[d]).prod volume))
    rw [MeasureTheory.integrable_prod_iff' hGMeas]
    refine ⟨Eventually.of_forall fun ⟨y, z⟩ ↦ ?_, ?_⟩
    · simp only [hGEq]
      have hSlice : (fun x : Euc[d] ↦
          B.indicator (fun p ↦ (2 : ℝ) ^ d * uPos p.2.1 * wPos p.2.2) (x, y, z)) =
          (lowerBox y).indicator fun _ ↦ (2 : ℝ) ^ d * uPos y * wPos z := by
        ext x
        by_cases hx : x ∈ lowerBox y
        · have hB : (x, y, z) ∈ B := hx
          rw [indicator_of_mem hB, indicator_of_mem hx]
        · have hNB : (x, y, z) ∉ B := hx
          rw [indicator_of_notMem hNB, indicator_of_notMem hx]
      rw [hSlice, integrable_indicator_iff (measurableSet_lowerBox y)]
      exact integrableOn_const (hs := (volume_lowerBox_lt_top y).ne)
    · have hNormEq : (fun q : Euc[d] × Euc[d] ↦ ∫ x : Euc[d], ‖G (x, q)‖) =
          fun q ↦ ((2 : ℝ) ^ d * ‖wPos q.1‖) * ‖wPos q.2‖ := by
        ext ⟨y, z⟩
        have hSlice : (fun x : Euc[d] ↦ ‖G (x, y, z)‖) =
            (lowerBox y).indicator fun _ ↦ ‖(2 : ℝ) ^ d * uPos y * wPos z‖ := by
          ext x; simp only [hGEq]
          by_cases hx : x ∈ lowerBox y
          · have hB : (x, y, z) ∈ B := hx
            rw [indicator_of_mem hB, indicator_of_mem hx]
          · have hNB : (x, y, z) ∉ B := hx
            rw [indicator_of_notMem hNB, indicator_of_notMem hx, norm_zero]
        rw [hSlice, integral_indicator (measurableSet_lowerBox y), setIntegral_const, smul_eq_mul]
        by_cases hy : y ∈ posOrthant d
        · have hyNonneg : 0 ≤ hypervolWeight y := by
            rw [hypervolWeight_apply]
            exact Finset.prod_nonneg fun i _ ↦ (mem_posOrthant_iff.mp hy i).le
          rw [volume_real_lowerBox_of_nonneg (fun i ↦ (mem_posOrthant_iff.mp hy i).le)]
          simp only [uPos, wPos, indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ d), abs_of_nonneg hyNonneg]
          ring
        · simp [uPos, wPos, hy]
      rw [hNormEq]
      exact (hwInt.norm.const_mul ((2 : ℝ) ^ d)).mul_prod hwInt.norm
  rw [contGain_sub_contLoss_totalNumber_eq (hasFragmentMultiplicity_shatterBreakageKernel hd)
    hGain hLoss]
  have hOuter : ∀ z ∈ posOrthant d,
      (∫ y in posOrthant d, ((2 : ℝ) ^ d - 1) * productCollisionKernel y z * u y * u z) =
      (((2 : ℝ) ^ d - 1) * totalHypervol u) * (hypervolWeight z * u z) := fun z _ ↦ by
    have hInner : ∀ y ∈ posOrthant d,
        ((2 : ℝ) ^ d - 1) * productCollisionKernel y z * u y * u z =
        (((2 : ℝ) ^ d - 1) * (hypervolWeight z * u z)) * (hypervolWeight y * u y) := fun y _ ↦ by
      rw [productCollisionKernel_apply]; ring
    rw [setIntegral_congr_fun (measurableSet_posOrthant d) hInner, integral_const_mul,
      ← totalHypervol_apply]
    ring
  rw [setIntegral_congr_fun (measurableSet_posOrthant d) hOuter, integral_const_mul,
    ← totalHypervol_apply, sq, mul_assoc]

/-- Exact solution $\mathcal{M}_1(t) = 1$, $\mathcal{M}_0(t) = 1 + (2^d - 1) t$ of the coupled
multidimensional product-shatter moment ODE system on $[0, T]$. -/
theorem shatter_product_moments_eq {d : ℕ} {M₀ M₁ : ℝ → ℝ} {T : ℝ}
    (hM₀0 : M₀ 0 = 1) (hM₁0 : M₁ 0 = 1)
    (hM₁' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₁ 0 (Icc 0 T) t)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ (((2 : ℝ) ^ d - 1) * (M₁ t) ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, M₁ t = 1 ∧ M₀ t = 1 + ((2 : ℝ) ^ d - 1) * t := by
  intro t ht
  have h0Mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM₁Eq : ∀ s ∈ Icc 0 T, M₁ s = 1 := fun s hs ↦
    (isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hM₁' hs h0Mem).trans hM₁0
  refine ⟨hM₁Eq t ht, ?_⟩
  let g : ℝ → ℝ := fun s ↦ M₀ s - (1 + ((2 : ℝ) ^ d - 1) * s)
  have hg' : ∀ s ∈ Icc 0 T, HasDerivWithinAt g 0 (Icc 0 T) s := fun s hs ↦ by
    have hLin : HasDerivWithinAt (fun r : ℝ ↦ 1 + ((2 : ℝ) ^ d - 1) * r)
        ((2 : ℝ) ^ d - 1) (Icc 0 T) s :=
      ((((hasDerivAt_id s).const_mul ((2 : ℝ) ^ d - 1)).const_add 1).hasDerivWithinAt).congr_deriv
        (by simp)
    exact ((hM₀' s hs).sub hLin).congr_deriv (by rw [hM₁Eq s hs]; ring)
  have hgEq := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hg' ht h0Mem
  dsimp only [g] at hgEq
  linarith [hM₀0]

/-- One-dimensional moment specialization $\mathcal{M}_1(t) = 1$, $\mathcal{M}_0(t) = 1 + t$
(Test Case 1). -/
theorem shatter_product_moments_1D {M₀ M₁ : ℝ → ℝ} {T : ℝ}
    (hM₀0 : M₀ 0 = 1) (hM₁0 : M₁ 0 = 1)
    (hM₁' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₁ 0 (Icc 0 T) t)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ ((M₁ t) ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, M₁ t = 1 ∧ M₀ t = 1 + t := by
  intro t ht
  have h := shatter_product_moments_eq (d := 1) hM₀0 hM₁0 hM₁'
    (fun s hs ↦ by norm_num; exact hM₀' s hs) t ht
  exact ⟨h.1, by linarith [h.2]⟩

/-- Two-dimensional moment specialization $\mathcal{M}_{11}(t) = 1$,
$\mathcal{M}_{00}(t) = 1 + 3t$ (Test Case 5). -/
theorem shatter_product_moments_2D {M₀ M₁ : ℝ → ℝ} {T : ℝ}
    (hM₀0 : M₀ 0 = 1) (hM₁0 : M₁ 0 = 1)
    (hM₁' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₁ 0 (Icc 0 T) t)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ (3 * (M₁ t) ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, M₁ t = 1 ∧ M₀ t = 1 + 3 * t := by
  intro t ht
  have h := shatter_product_moments_eq (d := 2) hM₀0 hM₁0 hM₁'
    (fun s hs ↦ by norm_num; exact hM₀' s hs) t ht
  exact ⟨h.1, by norm_num at h; exact h.2⟩

/-- Three-dimensional moment specialization $\mathcal{M}_{111}(t) = 1$,
$\mathcal{M}_{000}(t) = 1 + 7t$ (Test Case 6). -/
theorem shatter_product_moments_3D {M₀ M₁ : ℝ → ℝ} {T : ℝ}
    (hM₀0 : M₀ 0 = 1) (hM₁0 : M₁ 0 = 1)
    (hM₁' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₁ 0 (Icc 0 T) t)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ (7 * (M₁ t) ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, M₁ t = 1 ∧ M₀ t = 1 + 7 * t := by
  intro t ht
  have h := shatter_product_moments_eq (d := 3) hM₀0 hM₁0 hM₁'
    (fun s hs ↦ by norm_num; exact hM₀' s hs) t ht
  exact ⟨h.1, by norm_num at h; exact h.2⟩

end MultidimProductShatter

/-! ### 4. Test Case 2: Constant Collision Kernel and Riccati Moment Blow-Up Law -/

section ConstantKernelRiccati

/-- Constant unit collision kernel $\Gamma(x, y) = 1$. -/
def constCollisionKernel {d : ℕ} (_x _y : Euc[d]) : ℝ := 1
theorem constCollisionKernel_def {d : ℕ} :
    constCollisionKernel (d := d) = fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem constCollisionKernel_apply {d : ℕ} (x y : Euc[d]) :
    constCollisionKernel x y = 1 := by rfl

/-- Symmetry and nonnegativity of `constCollisionKernel` on any domain
$S \subseteq \mathbb{R}^d$. -/
theorem isSymmetricCollisionKernel_constCollisionKernel {d : ℕ} (S : Set Euc[d]) :
    IsSymmetricCollisionKernel S (constCollisionKernel (d := d)) := by
  rw [isSymmetricCollisionKernel_iff]; exact fun _ _ _ _ ↦ ⟨rfl, zero_le_one⟩

/-- Truncated boundedness `IsBoundedCollisionKernel xMax constCollisionKernel 1`. -/
theorem isBoundedCollisionKernel_constCollisionKernel {d : ℕ} (xMax : Fin d → ℝ) :
    IsBoundedCollisionKernel xMax constCollisionKernel 1 := by
  rw [isBoundedCollisionKernel_iff]
  exact ⟨zero_le_one, continuousOn_const, fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩

/-- Quadratic zeroth-moment production rate $\mathcal{M}_0(u)^2$ for `constCollisionKernel` and
any binary breakage kernel ($\nu = 2$). -/
theorem contGain_sub_contLoss_totalNumber_const_binary {d : ℕ}
    {β : Euc[d] → Euc[d] → Euc[d] → ℝ} {u : Euc[d] → ℝ}
    (hMult : HasFragmentMultiplicity (posOrthant d) β (fun _ _ ↦ 2))
    (hu : IntegrableOn u (posOrthant d))
    (hGain : IntegrableOn (fun p : Euc[d] × Euc[d] × Euc[d] ↦
      β p.1 p.2.1 p.2.2 * constCollisionKernel p.2.1 p.2.2 * u p.2.1 * u p.2.2)
      (contGainDomain d)) :
    (∫ x in posOrthant d,
        (contGain β constCollisionKernel u x - contLoss constCollisionKernel u x)) =
      (totalNumber u) ^ 2 := by
  have hLoss : IntegrableOn (fun q : Euc[d] × Euc[d] ↦
      constCollisionKernel q.1 q.2 * u q.1 * u q.2) (posOrthant d ×ˢ posOrthant d) := by
    have hMeasR : (volume : Measure (Euc[d] × Euc[d])).restrict (posOrthant d ×ˢ posOrthant d) =
        (volume.restrict (posOrthant d)).prod (volume.restrict (posOrthant d)) := by
      rw [Measure.prod_restrict]; rfl
    have hProd : IntegrableOn (fun q : Euc[d] × Euc[d] ↦ u q.1 * u q.2)
        (posOrthant d ×ˢ posOrthant d) := by
      rw [IntegrableOn, hMeasR]; exact hu.mul_prod hu
    simpa only [constCollisionKernel_apply, one_mul] using hProd
  rw [contGain_sub_contLoss_totalNumber_eq hMult hGain hLoss]
  simp only [constCollisionKernel_apply, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  simp_rw [integral_mul_const, integral_const_mul, ← totalNumber_apply, sq]

private lemma riccati_inv_add_eq_one {M₀ : ℝ → ℝ} {T : ℝ}
    (hM₀0 : M₀ 0 = 1)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ ((M₀ t) ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, 1 ≤ M₀ t ∧ (M₀ t)⁻¹ + t = 1 := by
  intro t ht
  have h0Mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hMono : MonotoneOn M₀ (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (f' := fun s ↦ (M₀ s) ^ 2)
      (fun s hs ↦ (hM₀' s hs).continuousWithinAt) (fun s hs ↦ ?_) (fun s _ ↦ sq_nonneg (M₀ s))
    rw [interior_Icc] at hs ⊢
    exact ((hM₀' s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt
  have hGe1 : ∀ s ∈ Icc 0 T, 1 ≤ M₀ s := fun s hs ↦ hM₀0 ▸ hMono h0Mem hs hs.1
  let q : ℝ → ℝ := fun s ↦ (M₀ s)⁻¹ + s
  have hq' : ∀ s ∈ Icc 0 T, HasDerivWithinAt q 0 (Icc 0 T) s := fun s hs ↦ by
    have hPos : 0 < M₀ s := zero_lt_one.trans_le (hGe1 s hs)
    have hInv : HasDerivWithinAt (fun r ↦ (M₀ r)⁻¹) (-1) (Icc 0 T) s := by
      refine ((hasDerivAt_inv hPos.ne').comp_hasDerivWithinAt s (hM₀' s hs)).congr_deriv ?_
      field_simp [hPos.ne']
    exact (hInv.add (hasDerivWithinAt_id s (Icc 0 T))).congr_deriv (neg_add_cancel 1)
  have hqEq := isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hq' ht h0Mem
  refine ⟨hGe1 t ht, ?_⟩
  dsimp only [q] at hqEq
  rw [hM₀0, inv_one, add_zero] at hqEq
  exact hqEq

/-- Exact Riccati blow-up moment formula $\mathcal{M}_0(t) = (1 - t)^{-1}$ for
$\mathcal{M}_0' = \mathcal{M}_0^2$, $\mathcal{M}_0(0) = 1$ on $[0, T]$ (Test Case 2). -/
theorem riccati_moment_eq_inv_one_sub {M₀ : ℝ → ℝ} {T : ℝ}
    (hM₀0 : M₀ 0 = 1)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ ((M₀ t) ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, M₀ t = 1 / (1 - t) := by
  intro t ht
  obtain ⟨_, hInvAdd⟩ := riccati_inv_add_eq_one hM₀0 hM₀' t ht
  have hInv : (M₀ t)⁻¹ = 1 - t := by linarith
  rw [← inv_inv (M₀ t), hInv, one_div]

/-- Finite-time blow-up horizon $T < 1$ for any differentiable solution of $\mathcal{M}_0' =
\mathcal{M}_0^2$, $\mathcal{M}_0(0) = 1$ on $[0, T]$ ($T \ge 0$). -/
theorem riccati_moment_horizon_lt_one {M₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hM₀0 : M₀ 0 = 1)
    (hM₀' : ∀ t ∈ Icc 0 T, HasDerivWithinAt M₀ ((M₀ t) ^ 2) (Icc 0 T) t) :
    T < 1 := by
  obtain ⟨hGe1, hInvAdd⟩ := riccati_inv_add_eq_one hM₀0 hM₀' T ⟨hT, le_rfl⟩
  have hInvPos : 0 < (M₀ T)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hGe1)
  linarith

end ConstantKernelRiccati

end

end Papers.arxiv_2604_10613
