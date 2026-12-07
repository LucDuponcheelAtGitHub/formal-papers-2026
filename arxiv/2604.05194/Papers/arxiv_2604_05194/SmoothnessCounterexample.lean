module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Koch, Akhilesh P. Nandan,
   "Generalized saddle-node ghosts and their composite structures in dynamical systems",
   arXiv:2604.05194 (v3), https://arxiv.org/abs/2604.05194v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.SaddleNodeGhost
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Smoothness Counterexample for Non-Analytic Systems

This module formalizes Peter Ashwin's $C^\infty$ counterexample from Supplementary Section 1.7 of
D. Koch and A. P. Nandan (*Generalized saddle-node ghosts and their composite structures in
dynamical systems*, `arXiv:2604.05194v3`), showing why the real-analyticity ($C^\omega$) hypothesis
in `Dynamics.IsSaddleNodeEquilibrium` cannot be weakened to $C^\infty$ without losing continuous
eigenvector branches across the bifurcation point:

1. **Flat $C^\infty$ transition function (`ashwinFlatBump`)**: $a(p) = e^{-1/p^2}$ for $p > 0$ and
   $a(p) = 0$ for $p \le 0$ is $C^\infty$ on $\mathbb{R}$ with $a^{(m)}(0) = 0$ for all $m$.
2. **Parameter-dependent Jacobian family (`ashwinJacobian`)**: $D_f(p, q, r)$ equals
   $\begin{pmatrix} q & a(p) \\ 0 & r \end{pmatrix}$ for $p \ge 0$ and
   $\begin{pmatrix} q & 0 \\ a(-p) & r \end{pmatrix}$ for $p < 0$, vanishing at $\rho = 0$ with
   zero multiplicity $2$, $\partial_q D_f(0) = E_{11}$, and $\partial_r D_f(0) = E_{22}$.
3. **Discontinuous eigenvector flip across $p = 0$**: for $p > 0$ (resp. $p < 0$) at $q = r = 0$,
   $\ker D_f(p, 0, 0)$ is $1$-dimensional along $e_1$ (resp. $e_2$), ruling out any continuous
   nonzero eigenvector branch along $(p, 0, 0)$ or continuous eigenvector frame near $0$.
4. **Explicit $C^\infty$ vector field (`ashwinVectorField`)**:
   $f(x, \rho) = (q, r)^T + D_f(\rho) x + (x_1^2, x_2^2)^T$ is $C^\infty$ with $f(0, 0) = 0$,
   $D_x f(0, \rho) = D_f(\rho)$, parameter transversality (SN2), Jacobian transversality, and
   quadratic non-degeneracy (SN3) at $(0, 0)$, yet fails
   `Dynamics.IsSaddleNodeEquilibrium ashwinVectorField 2 0 0 0`.

## Main declarations

* `Papers.arxiv_2604_05194.ashwinFlatBump`, `ashwinFlatBump_def`, `ashwinFlatBump_apply`,
  `ashwinFlatBump_pos`, `ashwinFlatBump_of_nonpos`, `ashwinFlatBump_zero`, `ashwinFlatBump_nonneg`,
  `contDiff_infty_ashwinFlatBump`, `iteratedDeriv_ashwinFlatBump_zero`, `deriv_ashwinFlatBump_zero`.
* `Papers.arxiv_2604_05194.ashwinJacobian`, `ashwinJacobian_def`, `ashwinJacobian_apply`,
  `ashwinJacobian_apply_of_nonneg`, `ashwinJacobian_apply_of_neg`, `contDiff_infty_ashwinJacobian`,
  `ashwinJacobian_zero`, `finrank_ker_ashwinJacobian_zero`, `roots_count_zero_ashwinJacobian_zero`,
  `fderiv_ashwinJacobian_zero_dq`, `fderiv_ashwinJacobian_zero_dr`.
* `Papers.arxiv_2604_05194.ker_ashwinJacobian_pos_p`, `ker_ashwinJacobian_neg_p`,
  `ashwin_no_continuous_nonzero_eigenvector`, `ashwin_no_continuous_eigenvector_frame`.
* `Papers.arxiv_2604_05194.ashwinVectorField`, `ashwinVectorField_def`, `ashwinVectorField_apply`,
  `contDiff_infty_ashwinVectorField`, `ashwinVectorField_zero_zero`,
  `fderiv_ashwinVectorField_zero`, `fderiv_param_ashwinVectorField_zero`,
  `iteratedFDeriv_two_ashwinVectorField_zero`, `ashwinVectorField_sn2`,
  `ashwinVectorField_sn2_jacobian`, `ashwinVectorField_sn3`,
  `not_isSaddleNodeEquilibrium_ashwinVectorField`.

## Source correspondence

* D. Koch and A. P. Nandan, *Generalized saddle-node ghosts and their composite structures in
  dynamical systems*, `arXiv:2604.05194v3` (2026), Supplementary Section 1.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05194

open Filter Metric Polynomial Set Topology
open scoped ContDiff

/-! ### Flat $C^\infty$ transition function -/

section FlatBump

/-- Flat transition function $a(p) = e^{-1/p^2}$ for $p > 0$ and $a(p) = 0$ for $p \le 0$. -/
noncomputable def ashwinFlatBump (p : ℝ) : ℝ := if 0 < p then Real.exp (-1 / p ^ 2) else 0

/-- Definitional equality for `ashwinFlatBump`. -/
lemma ashwinFlatBump_def :
    ashwinFlatBump = fun p : ℝ ↦ if 0 < p then Real.exp (-1 / p ^ 2) else 0 := by rfl

/-- Pointwise evaluation of `ashwinFlatBump`. -/
@[simp, grind =]
lemma ashwinFlatBump_apply (p : ℝ) :
    ashwinFlatBump p = if 0 < p then Real.exp (-1 / p ^ 2) else 0 := by rfl

/-- `ashwinFlatBump` is strictly positive on $(0, \infty)$. -/
lemma ashwinFlatBump_pos {p : ℝ} (hp : 0 < p) : 0 < ashwinFlatBump p := by simp [hp, Real.exp_pos]

/-- `ashwinFlatBump` vanishes identically on $(-\infty, 0]$. -/
lemma ashwinFlatBump_of_nonpos {p : ℝ} (hp : p ≤ 0) : ashwinFlatBump p = 0 := by
  simp [not_lt_of_ge hp]

/-- Value of `ashwinFlatBump` at the origin. -/
lemma ashwinFlatBump_zero : ashwinFlatBump 0 = 0 := ashwinFlatBump_of_nonpos le_rfl

/-- `ashwinFlatBump` is everywhere non-negative on $\mathbb{R}$. -/
lemma ashwinFlatBump_nonneg (p : ℝ) : 0 ≤ ashwinFlatBump p := by
  rcases le_or_gt p 0 with hp | hp <;> [rw [ashwinFlatBump_of_nonpos hp];
    exact (ashwinFlatBump_pos hp).le]

private noncomputable def polyInvBump (P : ℝ[X]) (p : ℝ) : ℝ := P.eval p⁻¹ * ashwinFlatBump p

private noncomputable def stepPoly (P : ℝ[X]) : ℝ[X] :=
  X ^ 2 * (2 * X * P - Polynomial.derivative P)

private lemma tendsto_polyInvBump_zero (P : ℝ[X]) : Tendsto (polyInvBump P) (𝓝 0) (𝓝 0) := by
  have hatTop : Tendsto (fun u : ℝ ↦ P.eval u * Real.exp (-(u ^ 2))) atTop (𝓝 0) := by
    have hg : Tendsto (fun u : ℝ ↦ ‖P.eval u / Real.exp u‖) atTop (𝓝 0) := by
      simpa using (Polynomial.tendsto_div_exp_atTop P).norm
    have hle : ∀ᶠ u in atTop, ‖P.eval u * Real.exp (-(u ^ 2))‖ ≤ ‖P.eval u / Real.exp u‖ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ hu (by norm_num)))) (abs_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hg)
  have hGT : Tendsto (polyInvBump P) (𝓝[>] 0) (𝓝 0) :=
    (hatTop.comp tendsto_inv_nhdsGT_zero).congr'
      (Eventually.mono self_mem_nhdsWithin fun p (hp : 0 < p) ↦ by
        simp only [Function.comp_apply, polyInvBump, ashwinFlatBump_apply, hp, ↓reduceIte]
        rw [show -1 / p ^ 2 = -(p⁻¹ ^ 2) by field_simp])
  have hLE : Tendsto (polyInvBump P) (𝓝[≤] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun p (hp : p ≤ 0) ↦ by
      simp only [polyInvBump, ashwinFlatBump_of_nonpos hp, mul_zero])
  exact (show 𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] 0 = 𝓝 0 by
    rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]) ▸ hLE.sup hGT

private lemma hasDerivAt_polyInvBump (P : ℝ[X]) (p : ℝ) :
    HasDerivAt (polyInvBump P) (polyInvBump (stepPoly P) p) p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [show polyInvBump (stepPoly P) p = 0 by
      simp only [polyInvBump, ashwinFlatBump_of_nonpos hp.le, mul_zero]]
    exact (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hp) fun y (hy : y < 0) ↦ by
        simp only [polyInvBump, ashwinFlatBump_of_nonpos hy.le, mul_zero])
  · rw [show polyInvBump (stepPoly P) 0 = 0 by simp [polyInvBump], hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_polyInvBump_zero (P * X)).mono_left inf_le_left).congr'
      (Eventually.mono self_mem_nhdsWithin fun y (hy : y ≠ 0) ↦ by
        simp only [slope_def_field, sub_zero, polyInvBump, ashwinFlatBump_zero, mul_zero,
          Polynomial.eval_mul, Polynomial.eval_X]; ring)
  · have hg := (P.hasDerivAt p⁻¹).mul ((hasDerivAt_pow 2 p⁻¹).neg.exp)
    refine ((hg.comp p (hasDerivAt_inv hp.ne')).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [polyInvBump, stepPoly, ashwinFlatBump_apply, hp, ↓reduceIte,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, Pi.neg_apply, Nat.reduceSub, pow_one]
      rw [show -1 / p ^ 2 = -(p⁻¹ ^ 2) by field_simp]
      field_simp [hp.ne']; ring
    · filter_upwards [Ioi_mem_nhds hp] with y (hy : 0 < y)
      simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, polyInvBump,
        ashwinFlatBump_apply, hy, ↓reduceIte]
      rw [show -1 / y ^ 2 = -(y⁻¹ ^ 2) by field_simp]

private lemma deriv_polyInvBump (P : ℝ[X]) : deriv (polyInvBump P) = polyInvBump (stepPoly P) :=
  funext fun p ↦ (hasDerivAt_polyInvBump P p).deriv

private lemma contDiff_polyInvBump {n : ℕ∞} (P : ℝ[X]) : ContDiff ℝ n (polyInvBump P) := by
  have hdiff : ∀ Q : ℝ[X], Differentiable ℝ (polyInvBump Q) :=
    fun Q p ↦ (hasDerivAt_polyInvBump Q p).differentiableAt
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing P with
  | zero => exact contDiff_zero.2 (hdiff P).continuous
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨hdiff P, by simp, ?_⟩
    rw [deriv_polyInvBump]; exact ihm (stepPoly P)

private lemma iteratedDeriv_polyInvBump_zero (m : ℕ) (P : ℝ[X]) :
    iteratedDeriv m (polyInvBump P) 0 = 0 := by
  induction m generalizing P with
  | zero => simp [polyInvBump]
  | succ m ihm => rw [iteratedDeriv_succ', deriv_polyInvBump]; exact ihm (stepPoly P)

private lemma polyInvBump_one_eq : polyInvBump 1 = ashwinFlatBump := by ext p; simp [polyInvBump]

/-- `ashwinFlatBump` is infinitely smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_infty_ashwinFlatBump : ContDiff ℝ (⊤ : ℕ∞) ashwinFlatBump := by
  rw [← polyInvBump_one_eq]; exact contDiff_polyInvBump 1

/-- Every iterated derivative of `ashwinFlatBump` vanishes at $0$. -/
theorem iteratedDeriv_ashwinFlatBump_zero (m : ℕ) : iteratedDeriv m ashwinFlatBump 0 = 0 := by
  rw [← polyInvBump_one_eq]; exact iteratedDeriv_polyInvBump_zero m 1

/-- First derivative of `ashwinFlatBump` at $0$. -/
@[simp]
lemma deriv_ashwinFlatBump_zero : deriv ashwinFlatBump 0 = 0 := by
  simpa using iteratedDeriv_ashwinFlatBump_zero 1

end FlatBump

/-! ### Ashwin's $C^\infty$ parameter-dependent Jacobian family -/

section AshwinJacobian

private noncomputable def coord2CLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coord2CLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : coord2CLM i x = x i :=
  rfl

private noncomputable def coord3CLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

private lemma coord3CLM_apply (i : Fin 3) (ρ : EuclideanSpace ℝ (Fin 3)) : coord3CLM i ρ = ρ i :=
  rfl

private noncomputable def e2BasisVec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i (1 : ℝ)

@[simp]
private lemma e2BasisVec_apply (i j : Fin 2) : e2BasisVec i j = if j = i then 1 else 0 := by
  simp [e2BasisVec]

/-- Ashwin's $C^\infty$ parameter-dependent Jacobian family $D_f(p, q, r)$ on $\mathbb{R}^2$ for
$\rho = (p, q, r) \in \mathbb{R}^3$. -/
noncomputable def ashwinJacobian (ρ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
        (if 0 ≤ ρ 0 then ![ρ 1 * x 0 + ashwinFlatBump (ρ 0) * x 1, ρ 2 * x 1]
         else ![ρ 1 * x 0, ashwinFlatBump (-ρ 0) * x 0 + ρ 2 * x 1])
      map_add' := fun x y ↦ by
        ext i; by_cases hp : 0 ≤ ρ 0 <;> fin_cases i <;>
          simp only [PiLp.continuousLinearEquiv_symm_apply, PiLp.add_apply, hp, ↓reduceIte,
            Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
      map_smul' := fun c x ↦ by
        ext i; by_cases hp : 0 ≤ ρ 0 <;> fin_cases i <;>
          simp only [PiLp.continuousLinearEquiv_symm_apply, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply, hp, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> ring }

/-- Evaluation of `ashwinJacobian` when $0 \le p$. -/
lemma ashwinJacobian_apply_of_nonneg {ρ : EuclideanSpace ℝ (Fin 3)} (hp : 0 ≤ ρ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian ρ x = WithLp.toLp 2 ![ρ 1 * x 0 + ashwinFlatBump (ρ 0) * x 1, ρ 2 * x 1] := by
  ext i; simp only [ashwinJacobian, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.continuousLinearEquiv_symm_apply, hp, ↓reduceIte]

/-- Evaluation of `ashwinJacobian` when $p < 0$. -/
lemma ashwinJacobian_apply_of_neg {ρ : EuclideanSpace ℝ (Fin 3)} (hp : ρ 0 < 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian ρ x = WithLp.toLp 2 ![ρ 1 * x 0, ashwinFlatBump (-ρ 0) * x 0 + ρ 2 * x 1] := by
  ext i; simp only [ashwinJacobian, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.continuousLinearEquiv_symm_apply, not_le_of_gt hp, ↓reduceIte]

/-- Piecewise evaluation of `ashwinJacobian` matching the defining cases $p \ge 0$ and $p < 0$. -/
lemma ashwinJacobian_def (ρ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian ρ x =
      if 0 ≤ ρ 0 then WithLp.toLp 2 ![ρ 1 * x 0 + ashwinFlatBump (ρ 0) * x 1, ρ 2 * x 1]
      else WithLp.toLp 2 ![ρ 1 * x 0, ashwinFlatBump (-ρ 0) * x 0 + ρ 2 * x 1] := by
  by_cases hp : 0 ≤ ρ 0
  · simp only [hp, ↓reduceIte, ashwinJacobian_apply_of_nonneg hp]
  · simp only [hp, ↓reduceIte, ashwinJacobian_apply_of_neg (lt_of_not_ge hp)]

/-- Unified pointwise evaluation of `ashwinJacobian`. -/
@[simp, grind =]
lemma ashwinJacobian_apply (ρ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian ρ x =
      WithLp.toLp 2
        ![ρ 1 * x 0 + ashwinFlatBump (ρ 0) * x 1, ashwinFlatBump (-ρ 0) * x 0 + ρ 2 * x 1] := by
  rcases le_or_gt 0 (ρ 0) with hp | hp
  · rw [ashwinJacobian_apply_of_nonneg hp, ashwinFlatBump_of_nonpos (neg_nonpos.mpr hp),
      zero_mul, zero_add]
  · rw [ashwinJacobian_apply_of_neg hp, ashwinFlatBump_of_nonpos hp.le, zero_mul, add_zero]

private lemma ashwinJacobian_eq_basis_sum (ρ : EuclideanSpace ℝ (Fin 3)) :
    ashwinJacobian ρ =
      ρ 1 • (coord2CLM 0).smulRight (e2BasisVec 0) +
        ashwinFlatBump (ρ 0) • (coord2CLM 1).smulRight (e2BasisVec 0) +
        ashwinFlatBump (-ρ 0) • (coord2CLM 0).smulRight (e2BasisVec 1) +
        ρ 2 • (coord2CLM 1).smulRight (e2BasisVec 1) := by
  ext x i; fin_cases i <;>
    simp only [ashwinJacobian_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, coord2CLM_apply, e2BasisVec_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;> ring

/-- The parameter-dependent Jacobian family $\rho \mapsto D_f(\rho)$ is $C^\infty$ on
$\mathbb{R}^3$. -/
@[fun_prop]
theorem contDiff_infty_ashwinJacobian : ContDiff ℝ (⊤ : ℕ∞) ashwinJacobian := by
  rw [funext ashwinJacobian_eq_basis_sum]
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun ρ : EuclideanSpace ℝ (Fin 3) ↦ ρ 0) :=
    (coord3CLM 0).contDiff
  exact ((((coord3CLM 1).contDiff.smul contDiff_const).add
    ((contDiff_infty_ashwinFlatBump.comp hp0).smul contDiff_const)).add
    ((contDiff_infty_ashwinFlatBump.comp hp0.neg).smul contDiff_const)).add
    ((coord3CLM 2).contDiff.smul contDiff_const)

/-- At $\rho = (0, 0, 0)$, `ashwinJacobian 0` is the zero operator. -/
@[simp]
theorem ashwinJacobian_zero : ashwinJacobian 0 = 0 := by ext x i; fin_cases i <;> simp

/-- At $\rho = (0, 0, 0)$, the kernel of `ashwinJacobian 0` has dimension $2$. -/
theorem finrank_ker_ashwinJacobian_zero :
    Module.finrank ℝ (LinearMap.ker (ashwinJacobian 0).toLinearMap) = 2 := by
  rw [ashwinJacobian_zero, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero,
    finrank_top, finrank_euclideanSpace_fin]

/-- At $\rho = (0, 0, 0)$, the complexified characteristic polynomial of `ashwinJacobian 0` has
$0$ as a root of algebraic multiplicity $2$. -/
theorem roots_count_zero_ashwinJacobian_zero :
    ((ashwinJacobian 0).toLinearMap.charpoly.map (algebraMap ℝ ℂ)).roots.count 0 = 2 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hcp : (ashwinJacobian 0).toLinearMap.charpoly = Polynomial.X ^ 2 := by
    rw [← LinearMap.charpoly_toMatrix (ashwinJacobian 0).toLinearMap e,
      show LinearMap.toMatrix e e (ashwinJacobian 0).toLinearMap = 0 by
        rw [ashwinJacobian_zero, ContinuousLinearMap.toLinearMap_zero, map_zero],
      Matrix.charpoly_zero, Fintype.card_fin]
  rw [hcp]; simp

private noncomputable def dAshwinJacobianZero :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  (coord3CLM 1).smulRight ((coord2CLM 0).smulRight (e2BasisVec 0)) +
    (coord3CLM 2).smulRight ((coord2CLM 1).smulRight (e2BasisVec 1))

private lemma hasFDerivAt_bump_smul (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (𝕜 := ℝ) (fun ρ : EuclideanSpace ℝ (Fin 3) ↦ ashwinFlatBump (L ρ) • M) 0 0 := by
  have hbump : HasDerivAt ashwinFlatBump 0 (L 0) := by
    rw [map_zero, ← polyInvBump_one_eq]; simpa [polyInvBump] using hasDerivAt_polyInvBump 1 0
  have hL : HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin 3) ↦ L ρ) L 0 := L.hasFDerivAt
  have hcomp : HasFDerivAt (fun ρ : EuclideanSpace ℝ (Fin 3) ↦ ashwinFlatBump (L ρ))
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    (hbump.comp_hasFDerivAt 0 hL).congr_fderiv (by ext v; simp)
  exact (hcomp.smul_const M).congr_fderiv (by ext v x i; simp)

private lemma hasFDerivAt_ashwinJacobian_zero :
    HasFDerivAt ashwinJacobian dAshwinJacobianZero 0 := by
  have hsum : HasFDerivAt _ dAshwinJacobianZero 0 :=
    ((((coord3CLM 1).hasFDerivAt.smul_const ((coord2CLM 0).smulRight (e2BasisVec 0))).add
      (hasFDerivAt_bump_smul (coord3CLM 0) ((coord2CLM 1).smulRight (e2BasisVec 0)))).add
      (hasFDerivAt_bump_smul (-coord3CLM 0) ((coord2CLM 0).smulRight (e2BasisVec 1)))).add
      ((coord3CLM 2).hasFDerivAt.smul_const ((coord2CLM 1).smulRight (e2BasisVec 1)))
      |>.congr_fderiv (by ext v x i; simp [dAshwinJacobianZero])
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ ashwinJacobian_eq_basis_sum ρ)

private lemma fderiv_ashwinJacobian_zero_coord (x : EuclideanSpace ℝ (Fin 2)) (l : Fin 3) :
    fderiv ℝ (fun ρ ↦ ashwinJacobian ρ x) 0 (EuclideanSpace.single l (1 : ℝ)) =
      (dAshwinJacobianZero (EuclideanSpace.single l (1 : ℝ))) x ∧
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ ashwinJacobian 0 (EuclideanSpace.single l (1 : ℝ))).toLinearMap =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (dAshwinJacobianZero (EuclideanSpace.single l (1 : ℝ))).toLinearMap := by
  have happ : HasFDerivAt (fun ρ ↦ ashwinJacobian ρ x)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) x).comp
        dAshwinJacobianZero) 0 :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) x).hasFDerivAt.comp 0
      hasFDerivAt_ashwinJacobian_zero
  rw [happ.fderiv, hasFDerivAt_ashwinJacobian_zero.fderiv]; exact ⟨rfl, rfl⟩

private lemma dAshwinJacobianZero_matrix (l : Fin 3) (hl : l = 1 ∨ l = 2) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (dAshwinJacobianZero (EuclideanSpace.single l (1 : ℝ))).toLinearMap =
      if l = 1 then Matrix.single 0 0 (1 : ℝ) else Matrix.single 1 1 (1 : ℝ) := by
  rcases hl with rfl | rfl <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, dAshwinJacobianZero, coord3CLM_apply, coord2CLM_apply,
          Matrix.single]

/-- Parameter derivative of `ashwinJacobian` at $\rho = 0$ along $\partial_q$: evaluation on $x$
yields $(x_1, 0)^T$ and its matrix in the standard basis is $E_{11}$. -/
theorem fderiv_ashwinJacobian_zero_dq (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun ρ ↦ ashwinJacobian ρ x) 0 (EuclideanSpace.single 1 (1 : ℝ)) =
      WithLp.toLp 2 ![x 0, 0] ∧
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ ashwinJacobian 0 (EuclideanSpace.single 1 (1 : ℝ))).toLinearMap =
      Matrix.single 0 0 (1 : ℝ) := by
  obtain ⟨h1, h2⟩ := fderiv_ashwinJacobian_zero_coord x 1
  rw [h1, h2, dAshwinJacobianZero_matrix 1 (Or.inl rfl)]
  refine ⟨by ext i; fin_cases i <;> simp [dAshwinJacobianZero, coord3CLM_apply, coord2CLM_apply],
    rfl⟩

/-- Parameter derivative of `ashwinJacobian` at $\rho = 0$ along $\partial_r$: evaluation on $x$
yields $(0, x_2)^T$ and its matrix in the standard basis is $E_{22}$. -/
theorem fderiv_ashwinJacobian_zero_dr (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun ρ ↦ ashwinJacobian ρ x) 0 (EuclideanSpace.single 2 (1 : ℝ)) =
      WithLp.toLp 2 ![0, x 1] ∧
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ ashwinJacobian 0 (EuclideanSpace.single 2 (1 : ℝ))).toLinearMap =
      Matrix.single 1 1 (1 : ℝ) := by
  obtain ⟨h1, h2⟩ := fderiv_ashwinJacobian_zero_coord x 2
  rw [h1, h2, dAshwinJacobianZero_matrix 2 (Or.inr rfl)]
  refine ⟨by ext i; fin_cases i <;> simp [dAshwinJacobianZero, coord3CLM_apply, coord2CLM_apply],
    rfl⟩

end AshwinJacobian

/-! ### Discontinuous eigenvector flip across $p = 0$ -/

section EigenvectorObstruction

private lemma ashwinJacobian_slice_pos {p : ℝ} (hp : 0 ≤ p) (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) x =
      WithLp.toLp 2 ![ashwinFlatBump p * x 1, 0] := by
  rw [ashwinJacobian_apply_of_nonneg (by simpa using hp)]; ext i; fin_cases i <;> simp

private lemma ashwinJacobian_slice_neg {p : ℝ} (hp : p < 0) (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) x =
      WithLp.toLp 2 ![0, ashwinFlatBump (-p) * x 0] := by
  rw [ashwinJacobian_apply_of_neg (by simpa using hp)]; ext i; fin_cases i <;> simp

private lemma ker_pos_coord1 {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap) : x 1 = 0 := by
  have hx' : ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) x = 0 := LinearMap.mem_ker.mp hx
  rw [ashwinJacobian_slice_pos hp.le] at hx'
  have h0 : ashwinFlatBump p * x 1 = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx'
  exact (mul_eq_zero.mp h0).resolve_left (ashwinFlatBump_pos hp).ne'

private lemma ker_neg_coord0 {p : ℝ} (hp : p < 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap) : x 0 = 0 := by
  have hx' : ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) x = 0 := LinearMap.mem_ker.mp hx
  rw [ashwinJacobian_slice_neg hp] at hx'
  have h1 : ashwinFlatBump (-p) * x 0 = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx'
  exact (mul_eq_zero.mp h1).resolve_left (ashwinFlatBump_pos (neg_pos.mpr hp)).ne'

private noncomputable def kerPosEquiv {p : ℝ} (hp : 0 < p) :
    LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap ≃ₗ[ℝ] ℝ where
  toFun u := u.1 0
  invFun c := ⟨WithLp.toLp 2 ![c, 0], LinearMap.mem_ker.mpr
    ((ashwinJacobian_slice_pos hp.le _).trans (by ext i; fin_cases i <;> simp))⟩
  left_inv u := by ext i; fin_cases i <;> simp [ker_pos_coord1 hp u.2]
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For $p > 0$ at $(p, 0, 0)$, the kernel of `ashwinJacobian` is $1$-dimensional and every kernel
vector has second coordinate $0$. -/
theorem ker_ashwinJacobian_pos_p {p : ℝ} (hp : 0 < p) :
    Module.finrank ℝ
        (LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap) = 1 ∧
      ∀ x ∈ LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap, x 1 = 0 :=
  ⟨(kerPosEquiv hp).finrank_eq.trans (Module.finrank_self ℝ), fun _ hx ↦ ker_pos_coord1 hp hx⟩

private noncomputable def kerNegEquiv {p : ℝ} (hp : p < 0) :
    LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap ≃ₗ[ℝ] ℝ where
  toFun u := u.1 1
  invFun c := ⟨WithLp.toLp 2 ![0, c], LinearMap.mem_ker.mpr
    ((ashwinJacobian_slice_neg hp _).trans (by ext i; fin_cases i <;> simp))⟩
  left_inv u := by ext i; fin_cases i <;> simp [ker_neg_coord0 hp u.2]
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For $p < 0$ at $(p, 0, 0)$, the kernel of `ashwinJacobian` is $1$-dimensional and every kernel
vector has first coordinate $0$. -/
theorem ker_ashwinJacobian_neg_p {p : ℝ} (hp : p < 0) :
    Module.finrank ℝ
        (LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap) = 1 ∧
      ∀ x ∈ LinearMap.ker (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])).toLinearMap, x 0 = 0 :=
  ⟨(kerNegEquiv hp).finrank_eq.trans (Module.finrank_self ℝ), fun _ hx ↦ ker_neg_coord0 hp hx⟩

private lemma ashwinJacobian_sq_zero (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ashwinJacobian (WithLp.toLp 2 ![p, 0, 0])
      (ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) x) = 0 := by
  rcases le_or_gt 0 p with hp | hp <;>
    [rw [ashwinJacobian_slice_pos hp, ashwinJacobian_slice_pos hp];
     rw [ashwinJacobian_slice_neg hp, ashwinJacobian_slice_neg hp]] <;>
    · ext i; fin_cases i <;> simp

/-- No continuous family of nonzero eigenvectors $v(p)$ of $D_f(p, 0, 0)$ exists on any open
interval around $p = 0$. -/
theorem ashwin_no_continuous_nonzero_eigenvector :
    ¬ ∃ (δ : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2)) (ev : ℝ → ℝ),
      0 < δ ∧ ContinuousOn v (Metric.ball 0 δ) ∧ v 0 ≠ 0 ∧
      ∀ p ∈ Metric.ball 0 δ, ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) (v p) = ev p • v p := by
  rintro ⟨δ, v, ev, hδ, hv_cont, hv0, heig⟩
  have hv_at : ContinuousAt v 0 := hv_cont.continuousAt (Metric.ball_mem_nhds 0 hδ)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hv_at.eventually_ne hv0).and (Metric.ball_mem_nhds 0 hδ))
  have hker : ∀ p ∈ Metric.ball 0 δ, v p ≠ 0 →
      ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) (v p) = 0 := fun p hp hvp ↦ by
    have hsq := ashwinJacobian_sq_zero p (v p)
    rw [heig p hp, map_smul, heig p hp, smul_smul] at hsq
    rw [heig p hp, mul_self_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_right hvp), zero_smul]
  let pPos : ℕ → ℝ := fun n ↦ (ε / 2) / (n + 1 : ℝ)
  have hpPos_mem : ∀ n : ℕ, pPos n ∈ Metric.ball 0 ε := fun n ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one
      (by exact_mod_cast Nat.succ_pos n)).trans_lt (by simpa using half_lt_self hε)
  have ht_pos : Tendsto pPos atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hker_mem : ∀ p ∈ Metric.ball 0 ε,
      ashwinJacobian (WithLp.toLp 2 ![p, 0, 0]) (v p) = 0 := fun p hp ↦
    hker p (hball p hp).2 (hball p hp).1
  have hv0_1 : v 0 1 = 0 := tendsto_nhds_unique
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.comp hv_at).tendsto.comp ht_pos)
    (tendsto_const_nhds.congr fun n ↦
      (ker_pos_coord1 (by positivity) (LinearMap.mem_ker.mpr (hker_mem _ (hpPos_mem n)))).symm)
  have hv0_0 : v 0 0 = 0 := tendsto_nhds_unique
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.comp hv_at).tendsto.comp
      (by simpa using ht_pos.neg))
    (tendsto_const_nhds.congr fun n ↦ (ker_neg_coord0 (neg_lt_zero.mpr (by positivity))
      (LinearMap.mem_ker.mpr (hker_mem _ (by
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hpPos_mem n)))).symm)
  exact hv0 (by ext i; fin_cases i <;> simp [hv0_0, hv0_1])

/-- No continuous linearly independent frame of two eigenvectors of `ashwinJacobian` exists on
any open neighborhood of $0 \in \mathbb{R}^3$. -/
theorem ashwin_no_continuous_eigenvector_frame :
    ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (v : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (ev : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧
      (∀ i : Fin 2, ContinuousOn (v i) U) ∧
      (∀ ρ ∈ U, LinearIndependent ℝ (fun i : Fin 2 ↦ v i ρ)) ∧
      (∀ ρ ∈ U, ∀ i : Fin 2, ashwinJacobian ρ (v i ρ) = ev i ρ • v i ρ) := by
  rintro ⟨U, v, ev, hU, h0U, hv_cont, hv_lin, hv_eig⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ WithLp.toLp 2 ![p, 0, 0]
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun p ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ by
        fin_cases i <;> [exact continuousAt_id; exact continuousAt_const; exact continuousAt_const])
  have hγ_maps : MapsTo γ (Metric.ball 0 δ) U := fun p hp ↦ hball <| by
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    rwa [show ‖γ p‖ = ‖p‖ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_three]; simp [γ]]
  refine ashwin_no_continuous_nonzero_eigenvector
    ⟨δ, fun p ↦ v 0 (γ p), fun p ↦ ev 0 (γ p), hδ,
      (hv_cont 0).comp hγ_cont.continuousOn hγ_maps, ?_, fun p hp ↦ hv_eig (γ p) (hγ_maps hp) 0⟩
  change v 0 (γ 0) ≠ 0; rw [show γ 0 = 0 by ext i; fin_cases i <;> rfl]
  exact (hv_lin 0 h0U).ne_zero 0

end EigenvectorObstruction

/-! ### Explicit $C^\infty$ vector field realizing `ashwinJacobian` -/

section AshwinVectorField

/-- Explicit $C^\infty$ planar vector field
$f(x, \rho) = (q, r)^T + D_f(\rho) x + (x_1^2, x_2^2)^T$ ($\rho = (p, q, r)$) realizing
`ashwinJacobian` as its spatial Jacobian at $x = 0$ together with actual parameter transversality
(SN2) and quadratic non-degeneracy (SN3). -/
noncomputable def ashwinVectorField
    (x : EuclideanSpace ℝ (Fin 2)) (ρ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ 1, ρ 2] + ashwinJacobian ρ x + WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2]

/-- Definitional equality for `ashwinVectorField`. -/
lemma ashwinVectorField_def :
    ashwinVectorField = fun x ρ ↦
      WithLp.toLp 2 ![ρ 1, ρ 2] + ashwinJacobian ρ x + WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2] := by rfl

/-- Pointwise evaluation of `ashwinVectorField`. -/
@[simp, grind =]
lemma ashwinVectorField_apply (x : EuclideanSpace ℝ (Fin 2)) (ρ : EuclideanSpace ℝ (Fin 3)) :
    ashwinVectorField x ρ =
      WithLp.toLp 2 ![ρ 1, ρ 2] + ashwinJacobian ρ x + WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2] := by rfl

private noncomputable def paramProj2D :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ ↦ WithLp.toLp 2 ![ρ 1, ρ 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp]
private lemma paramProj2D_apply (ρ : EuclideanSpace ℝ (Fin 3)) :
    paramProj2D ρ = WithLp.toLp 2 ![ρ 1, ρ 2] := rfl

private noncomputable def quadPart2D (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2]

private lemma contDiff_infty_quadPart2D : ContDiff ℝ (⊤ : ℕ∞) quadPart2D := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_); fin_cases i <;>
    exact ((coord2CLM _).contDiff :
      ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦ y _)).pow 2

/-- The joint map $(x, \rho) \mapsto f(x, \rho)$ is infinitely smooth ($C^\infty$) on
$\mathbb{R}^2 \times \mathbb{R}^3$. -/
@[fun_prop]
theorem contDiff_infty_ashwinVectorField :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ashwinVectorField) :=
  (((paramProj2D.contDiff.comp contDiff_snd).add
    ((contDiff_infty_ashwinJacobian.comp contDiff_snd).clm_apply contDiff_fst)).add
    (contDiff_infty_quadPart2D.comp contDiff_fst))

/-- The origin $(0, 0)$ is an equilibrium of `ashwinVectorField`. -/
theorem ashwinVectorField_zero_zero : ashwinVectorField 0 0 = 0 := by ext i; fin_cases i <;> simp

private noncomputable def quadSecondBilinear :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousBilinearMap
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 ![2 * u 0 * v 0, 2 * u 1 * v 1]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun _ _ ↦ by ext v i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext v i; fin_cases i <;> simp <;> ring }

private lemma hasFDerivAt_quadPart2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadPart2D (quadSecondBilinear x) x := by
  let toE := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ![y 0 ^ 2, y 1 ^ 2])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (2 * x 0) • coord2CLM 0 else (2 * x 1) • coord2CLM 1) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i <;>
      simpa [coord2CLM_apply] using ((coord2CLM _).hasFDerivAt (x := x) :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y _) (coord2CLM _) x).pow 2
  exact (show toE.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then (2 * x 0) • coord2CLM 0 else (2 * x 1) • coord2CLM 1) = quadSecondBilinear x by
    ext v i; fin_cases i <;> simp [toE, quadSecondBilinear, coord2CLM_apply]) ▸
    (toE.hasFDerivAt.comp x hpi)

/-- At $x = 0$ and any $\rho \in \mathbb{R}^3$, the spatial Fréchet derivative of
`ashwinVectorField` equals `ashwinJacobian ρ`. -/
theorem fderiv_ashwinVectorField_zero (ρ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun x ↦ ashwinVectorField x ρ) 0 = ashwinJacobian ρ := by
  have hf : HasFDerivAt (fun x ↦ ashwinVectorField x ρ) (0 + ashwinJacobian ρ + 0) 0 :=
    ((hasFDerivAt_const (WithLp.toLp 2 ![ρ 1, ρ 2]) 0).add (ashwinJacobian ρ).hasFDerivAt).add
      ((by ext v i; fin_cases i <;> simp : quadSecondBilinear 0 = 0) ▸ hasFDerivAt_quadPart2D 0)
  simpa only [zero_add, add_zero] using hf.fderiv

/-- Exact parameter Fréchet derivative of `ashwinVectorField` at $x = 0$ and any $\rho \in
\mathbb{R}^3$, projecting $v = (v_p, v_q, v_r)$ to $(v_q, v_r)^T$. -/
theorem fderiv_param_ashwinVectorField_zero (ρ v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun ρ' ↦ ashwinVectorField 0 ρ') ρ v = WithLp.toLp 2 ![v 1, v 2] := by
  rw [show (fun ρ' ↦ ashwinVectorField 0 ρ') = paramProj2D from funext fun ρ' ↦ by
    ext i; fin_cases i <;> simp, paramProj2D.fderiv]; rfl

/-- Exact second spatial Fréchet derivative of `ashwinVectorField` at $(0, 0)$ along $(u, u)$. -/
theorem iteratedFDeriv_two_ashwinVectorField_zero (u : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun x ↦ ashwinVectorField x 0) 0 ![u, u] =
      WithLp.toLp 2 ![2 * u 0 ^ 2, 2 * u 1 ^ 2] := by
  have hfn : (fun y ↦ fderiv ℝ (fun x ↦ ashwinVectorField x 0) y) = quadSecondBilinear := by
    ext y v i
    have hf : HasFDerivAt (fun x ↦ ashwinVectorField x 0)
        (0 + ashwinJacobian 0 + quadSecondBilinear y) y :=
      ((hasFDerivAt_const (WithLp.toLp 2 ![(0 : EuclideanSpace ℝ (Fin 3)) 1,
        (0 : EuclideanSpace ℝ (Fin 3)) 2]) y).add (ashwinJacobian 0).hasFDerivAt).add
        (hasFDerivAt_quadPart2D y)
    rw [hf.fderiv, ashwinJacobian_zero, add_zero, zero_add]
  have hdf : HasFDerivAt (fun y ↦ fderiv ℝ (fun x ↦ ashwinVectorField x 0) y)
      quadSecondBilinear 0 := hfn ▸ quadSecondBilinear.hasFDerivAt
  rw [iteratedFDeriv_two_apply, hdf.fderiv]
  ext i; fin_cases i <;> simp [quadSecondBilinear] <;> ring

/-- Actual parameter transversality (SN2) of `ashwinVectorField` at $(0, 0)$: for each standard
left eigenvector $w_i = e_i^*$ ($i \in \mathrm{Fin}\, 2$), there exists a parameter basis direction
$e_l$ along which $w_i(D_\rho f(0, 0)(e_l)) = 1 \neq 0$. -/
theorem ashwinVectorField_sn2 :
    let w : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    ∀ i : Fin 2, ∃ l : Fin 3,
      w i (fderiv ℝ (fun ρ ↦ ashwinVectorField 0 ρ) 0 (EuclideanSpace.single l (1 : ℝ))) ≠ 0 := by
  intro w i; fin_cases i
  · exact ⟨1, by rw [fderiv_param_ashwinVectorField_zero]; simp [w]⟩
  · exact ⟨2, by rw [fderiv_param_ashwinVectorField_zero]; simp [w]⟩

/-- Quadratic non-degeneracy at $(0, 0)$: for every nonzero $u \in \ker D_x f(0, 0)$, at least one
standard left eigenvector $w_i = e_i^*$ pairs non-trivially with $D_x^2 f(0, 0)(u, u)$. -/
theorem ashwinVectorField_sn3 :
    let w : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      fderiv ℝ (fun x ↦ ashwinVectorField x 0) 0 u = 0 →
      ∃ i : Fin 2, w i (iteratedFDeriv ℝ 2 (fun x ↦ ashwinVectorField x 0) 0 ![u, u]) ≠ 0 := by
  intro w u hu _; rw [iteratedFDeriv_two_ashwinVectorField_zero]
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> simp [hu0, h1])
    exact ⟨1, by simp [w, hu1]⟩
  · exact ⟨0, by simp [w, hu0]⟩

/-- Jacobian parameter transversality at $(0, 0)$: differentiating $\rho \mapsto D_x f(0, \rho)$
at $\rho = 0$ along $\partial_q$ and $\partial_r$ produces $E_{11}$ and $E_{22}$, pairing
non-trivially with the standard left eigenvectors $w_1 = e_1^*$ and $w_2 = e_2^*$. -/
theorem ashwinVectorField_sn2_jacobian :
    let w : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
    let D : EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun ρ ↦ fderiv ℝ (fun x ↦ ashwinVectorField x ρ) 0
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ D 0 (EuclideanSpace.single 1 (1 : ℝ))).toLinearMap =
        Matrix.single 0 0 (1 : ℝ)) ∧
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fderiv ℝ D 0 (EuclideanSpace.single 2 (1 : ℝ))).toLinearMap =
        Matrix.single 1 1 (1 : ℝ)) ∧
      w 0 ((fderiv ℝ D 0 (EuclideanSpace.single 1 (1 : ℝ)))
        (EuclideanSpace.single 0 (1 : ℝ))) ≠ 0 ∧
      w 1 ((fderiv ℝ D 0 (EuclideanSpace.single 2 (1 : ℝ)))
        (EuclideanSpace.single 1 (1 : ℝ))) ≠ 0 := by
  dsimp only
  rw [show (fun ρ ↦ fderiv ℝ (fun x ↦ ashwinVectorField x ρ) 0) = ashwinJacobian from
    funext fderiv_ashwinVectorField_zero, hasFDerivAt_ashwinJacobian_zero.fderiv]
  exact ⟨by simpa using dAshwinJacobianZero_matrix 1 (Or.inl rfl),
    by simpa using dAshwinJacobianZero_matrix 2 (Or.inr rfl),
    by simp [dAshwinJacobianZero, coord3CLM_apply, coord2CLM_apply],
    by simp [dAshwinJacobianZero, coord3CLM_apply, coord2CLM_apply]⟩

/-- `ashwinVectorField` is not a $(2, 0)$ saddle-node equilibrium at $(0, 0)$ in the sense of
`Dynamics.IsSaddleNodeEquilibrium`, because no continuous eigenvector frame exists on any open
neighborhood of $\rho = 0$. -/
theorem not_isSaddleNodeEquilibrium_ashwinVectorField :
    ¬ Dynamics.IsSaddleNodeEquilibrium ashwinVectorField 2 0 0 0 := by
  intro h
  rcases Dynamics.isSaddleNodeEquilibrium_iff.mp h with
    ⟨-, -, -, -, ⟨U, v, _, eig, hU, h0U, hv_cont, _, _, _, hv_lin, _, hv_eig, -⟩, -⟩
  refine ashwin_no_continuous_eigenvector_frame ⟨U, v, eig, hU, h0U, hv_cont, hv_lin, ?_⟩
  intro ρ hρ i; have hi := hv_eig ρ hρ i; dsimp only at hi
  rwa [fderiv_ashwinVectorField_zero ρ] at hi

end AshwinVectorField

end Papers.arxiv_2604_05194
