module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BauerHouseholder
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equivalence of Rescaling Criteria on Two-Weight and $L$-Weight Toy Models

Formalizes Appendix C of `arXiv:2602.19799v2` under standard
Lean axioms: exact gradient and Hessian formulas, canonical `ℓ₂` operator-norm and condition-number
identifications (`Matrix.l2CondNumber`, `Matrix.IsHermitian.spectralCondNumber`), explicit `argmin`
equivalences along positive rescaling orbits for all four Appendix C criteria on two-weight and
$L$-weight product models, and genuine-carrier sharpness counterexamples for boundary regimes.

## Main declarations

- **Two-weight model**: `twoWeightPhi`, `twoWeightLoss`, `twoWeightGrad`, `twoWeightHessian`,
  `hasFDerivAt_twoWeightLoss`, `hasFDerivAt_twoWeightGrad`, `twoWeightHessian_eq_second_partial`,
  `twoWeightGrad_normSq_rescale`, `twoWeightHessian_trace_rescale`, `twoWeightHessian_det_rescale`,
  `twoWeightEigMax`, `twoWeightEigMin`, `twoWeightCond`, `twoWeightHessian_opNorm_eq`,
  `twoWeightHessian_l2CondNumber_eq_twoWeightCond`,
  `twoWeightHessian_spectralCondNumber_eq_twoWeightCond`.
- **Two-weight `argmin` equivalences**: `twoWeight_argmin_gradNorm_iff_argmin_thetaNorm`,
  `twoWeight_argmin_gradEuclideanNorm_iff`, `twoWeight_argmin_hessianTrace_iff_argmin_normSq`,
  `twoWeight_argmin_opNorm_iff_argmin_normSq`,
  `twoWeight_argmin_l2CondNumber_iff_argmin_normSq`,
  `twoWeightHessian_opNorm_and_cond_eq_of_min`.
- **$L$-weight product model**: `multiWeightPhi`, `multiWeightLoss`, `multiWeightGrad`,
  `multiWeightHessian`, `hasFDerivAt_multiWeightLoss`, `hasFDerivAt_multiWeightGrad`,
  `multiWeight_invSqSum_min_iff`, `multiWeight_gradNormSq_and_hessianTrace_rescale`,
  `multiWeight_argmin_gradNormSq_iff_argmin_invNormSq`,
  `multiWeight_argmin_hessianTrace_iff_argmin_invNormSq`.
- **Boundary-regime counterexamples**: `counterexample_twoWeight_asymmetric_norm`,
  `counterexample_twoWeight_zero_deriv`, `counterexample_twoWeight_nonpos_second_deriv`,
  `counterexample_twoWeight_zero_second_deriv_opNorm_and_cond`,
  `counterexample_twoWeight_singular_hessian_cond`, `counterexample_multiWeight_edge_cases`.

## Source correspondence

- Appendix C (`\label{sec:minequivalenceex}`, lines 972–1039 of
  `new_file.tex`):
  - `\label{eq:MinGradNormIsMinThetaNorm}`: `twoWeightGrad_normSq_rescale`,
    `twoWeight_argmin_gradNorm_iff_argmin_thetaNorm`, `twoWeight_argmin_gradEuclideanNorm_iff`.
  - `\label{eq:MinHessianTraceIsMinThetaNorm}`: `twoWeightHessian_trace_rescale`,
    `twoWeight_argmin_hessianTrace_iff_argmin_normSq`.
  - `\label{eq:MinCondOrOpNormIsMinThetaNorm}`: `twoWeightHessian_det_rescale`,
    `twoWeightHessian_opNorm_eq`, `twoWeightHessian_l2CondNumber_eq_twoWeightCond`,
    `twoWeightHessian_spectralCondNumber_eq_twoWeightCond`,
    `twoWeight_argmin_opNorm_iff_argmin_normSq`,
    `twoWeight_argmin_l2CondNumber_iff_argmin_normSq`,
    `twoWeightHessian_opNorm_and_cond_eq_of_min`.
  - `\label{eq:MinGradNormOrHessianTraceIsMinThetaInvNorm}`: `multiWeightPhi`, `multiWeightLoss`,
    `multiWeightGrad`, `multiWeightHessian`, `multiWeight_gradNormSq_and_hessianTrace_rescale`,
    `multiWeight_argmin_gradNormSq_iff_argmin_invNormSq`,
    `multiWeight_argmin_hessianTrace_iff_argmin_invNormSq`.

## Formalization Notes

None. (Section 3 records boundary sharpness counterexamples verifying the necessity of the
non-degeneracy and norm-symmetry hypotheses.)
-/

public section

namespace Papers.arxiv_2602_19799

noncomputable section

open scoped Matrix

/-! ### 1. Two-weight model: derivatives, spectrum, and condition number -/

section TwoWeightModel

/-- Two-weight path-lifting `Φ₂(u, v) = u * v`. -/
def twoWeightPhi (u v : ℝ) : ℝ := u * v

/-- Definitional unfolding of `twoWeightPhi`. -/
theorem twoWeightPhi_def (u v : ℝ) : twoWeightPhi u v = u * v := by rfl

/-- Two-weight composite loss `L₂(u, v) = ℓ(u * v)`. -/
def twoWeightLoss (ℓ : ℝ → ℝ) (u v : ℝ) : ℝ := ℓ (u * v)

/-- Definitional unfolding of `twoWeightLoss`. -/
theorem twoWeightLoss_def (ℓ : ℝ → ℝ) (u v : ℝ) : twoWeightLoss ℓ u v = ℓ (u * v) := by rfl

/-- Exact gradient `∇ L₂(u, v) = (ℓ'(uv) v, ℓ'(uv) u)` of the two-weight composite loss. -/
def twoWeightGrad (ℓ : ℝ → ℝ) (u v : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => deriv ℓ (u * v) * v | 1 => deriv ℓ (u * v) * u

/-- Definitional unfolding of `twoWeightGrad`. -/
theorem twoWeightGrad_def (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightGrad ℓ u v = fun i ↦ match i with
      | 0 => deriv ℓ (u * v) * v | 1 => deriv ℓ (u * v) * u := by rfl

/-- First coordinate of `twoWeightGrad ℓ u v`. -/
@[simp] theorem twoWeightGrad_zero (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightGrad ℓ u v 0 = deriv ℓ (u * v) * v := by rfl

/-- Second coordinate of `twoWeightGrad ℓ u v`. -/
@[simp] theorem twoWeightGrad_one (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightGrad ℓ u v 1 = deriv ℓ (u * v) * u := by rfl

/-- Exact Hessian matrix `∇² L₂(u, v)` of the two-weight composite loss `ℓ(u * v)`. -/
def twoWeightHessian (ℓ : ℝ → ℝ) (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => deriv (deriv ℓ) (u * v) * v ^ 2
    | 0, 1 => deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v)
    | 1, 0 => deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v)
    | 1, 1 => deriv (deriv ℓ) (u * v) * u ^ 2

/-- Definitional unfolding of `twoWeightHessian`. -/
theorem twoWeightHessian_def (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightHessian ℓ u v = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => deriv (deriv ℓ) (u * v) * v ^ 2
      | 0, 1 => deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v)
      | 1, 0 => deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v)
      | 1, 1 => deriv (deriv ℓ) (u * v) * u ^ 2 := by rfl

/-- Top-left `(0, 0)` entry of `twoWeightHessian ℓ u v`. -/
@[simp] theorem twoWeightHessian_zero_zero (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightHessian ℓ u v 0 0 = deriv (deriv ℓ) (u * v) * v ^ 2 := by rfl

/-- Top-right `(0, 1)` entry of `twoWeightHessian ℓ u v`. -/
@[simp] theorem twoWeightHessian_zero_one (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightHessian ℓ u v 0 1 = deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v) := by rfl

/-- Bottom-left `(1, 0)` entry of `twoWeightHessian ℓ u v`. -/
@[simp] theorem twoWeightHessian_one_zero (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightHessian ℓ u v 1 0 = deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v) := by rfl

/-- Bottom-right `(1, 1)` entry of `twoWeightHessian ℓ u v`. -/
@[simp] theorem twoWeightHessian_one_one (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightHessian ℓ u v 1 1 = deriv (deriv ℓ) (u * v) * u ^ 2 := by rfl

/-- Equivalence of `twoWeightHessian` with the `iteratedDeriv 2 ℓ` representation. -/
theorem twoWeightHessian_eq_iteratedDeriv (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightHessian ℓ u v = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => iteratedDeriv 2 ℓ (u * v) * v ^ 2
      | 0, 1 => iteratedDeriv 2 ℓ (u * v) * (u * v) + deriv ℓ (u * v)
      | 1, 0 => iteratedDeriv 2 ℓ (u * v) * (u * v) + deriv ℓ (u * v)
      | 1, 1 => iteratedDeriv 2 ℓ (u * v) * u ^ 2 := by
  simp only [twoWeightHessian_def, iteratedDeriv_succ, iteratedDeriv_zero]

private lemma hasFDerivAt_coord {L : ℕ} (i : Fin L) (x : Fin L → ℝ) :
    HasFDerivAt (fun y : Fin L → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_twoWeightProd (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 * y 1)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
  refine ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)).congr_fderiv ?_
  ext dx; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- First Fréchet derivative of `fun x : Fin 2 → ℝ ↦ ℓ (x 0 * x 1)` is given by `twoWeightGrad`. -/
theorem hasFDerivAt_twoWeightLoss {ℓ : ℝ → ℝ} (x : Fin 2 → ℝ)
    (hℓ : DifferentiableAt ℝ ℓ (x 0 * x 1)) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ ℓ (y 0 * y 1))
      (∑ i : Fin 2, twoWeightGrad ℓ (x 0) (x 1) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x := by
  refine (hℓ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_twoWeightProd x)).congr_fderiv ?_
  ext dx
  simp only [Fin.sum_univ_two, twoWeightGrad_zero, twoWeightGrad_one, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma differentiable_deriv_of_contDiff_two {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) :
    Differentiable ℝ (deriv ℓ) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hℓ).2.2.differentiable (by decide)

/-- Second Fréchet derivative (Jacobian of the gradient) of `fun x : Fin 2 → ℝ ↦ ℓ (x 0 * x 1)`
is given by `twoWeightHessian`. -/
theorem hasFDerivAt_twoWeightGrad {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ twoWeightGrad ℓ (y 0) (y 1))
      (twoWeightHessian ℓ (x 0) (x 1)).mulVecLin.toContinuousLinearMap x := by
  have hd := ((differentiable_deriv_of_contDiff_two hℓ) (x 0 * x 1)).hasDerivAt.comp_hasFDerivAt
    x (hasFDerivAt_twoWeightProd x)
  rw [hasFDerivAt_pi']
  intro i; fin_cases i
  · refine (hd.mul (hasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext dx; change _ = (twoWeightHessian ℓ (x 0) (x 1) *ᵥ dx) 0
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, twoWeightHessian_zero_zero, twoWeightHessian_zero_one, add_apply,
      smul_apply, smul_eq_mul]
    ring
  · refine (hd.mul (hasFDerivAt_coord 0 x)).congr_fderiv ?_
    ext dx; change _ = (twoWeightHessian ℓ (x 0) (x 1) *ᵥ dx) 1
    simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, twoWeightHessian_one_zero, twoWeightHessian_one_one, add_apply,
      smul_apply, smul_eq_mul]
    ring

private lemma hasDerivAt_update {L : ℕ} (u : Fin L → ℝ) (i : Fin L) :
    HasDerivAt (fun t ↦ Function.update u i t) (Pi.single i (1 : ℝ)) (u i) := by
  rw [hasDerivAt_pi]; intro j
  rcases eq_or_ne j i with rfl | hji
  · simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (u j)
  · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using hasDerivAt_const (u i) (u j)

/-- Entrywise second partial derivative characterization of `twoWeightHessian`. -/
theorem twoWeightHessian_eq_second_partial {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (x : Fin 2 → ℝ) (i j : Fin 2) :
    deriv (fun t ↦ deriv (fun s ↦ ℓ ((Function.update (Function.update x i t) j s) 0 *
      (Function.update (Function.update x i t) j s) 1))
      ((Function.update x i t) j)) (x i) = twoWeightHessian ℓ (x 0) (x 1) i j := by
  have hℓ1 : Differentiable ℝ ℓ := hℓ.differentiable (by decide)
  have hinner : ∀ y : Fin 2 → ℝ,
      deriv (fun s ↦ ℓ ((Function.update y j s) 0 * (Function.update y j s) 1)) (y j) =
        twoWeightGrad ℓ (y 0) (y 1) j := fun y ↦ by
    have hfd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ ℓ (y 0 * y 1))
        (∑ i : Fin 2, twoWeightGrad ℓ (y 0) (y 1) i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
        (Function.update y j (y j)) := by
      simpa only [Function.update_eq_self] using hasFDerivAt_twoWeightLoss y (hℓ1 (y 0 * y 1))
    have hd := (hfd.comp_hasDerivAt (y j) (hasDerivAt_update y j)).deriv
    dsimp only [Function.comp_def] at hd
    simpa only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] using hd
  have hfn : (fun t ↦ deriv (fun s ↦ ℓ ((Function.update (Function.update x i t) j s) 0 *
      (Function.update (Function.update x i t) j s) 1)) ((Function.update x i t) j)) =
      fun t ↦ twoWeightGrad ℓ ((Function.update x i t) 0) ((Function.update x i t) 1) j :=
    funext fun t ↦ hinner (Function.update x i t)
  rw [hfn]
  have hfd_grad : HasFDerivAt (fun y : Fin 2 → ℝ ↦ twoWeightGrad ℓ (y 0) (y 1))
      (twoWeightHessian ℓ (x 0) (x 1)).mulVecLin.toContinuousLinearMap
      (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hasFDerivAt_twoWeightGrad hℓ x
  have hd := ((hasDerivAt_pi.mp (hfd_grad.comp_hasDerivAt (x i) (hasDerivAt_update x i))) j).deriv
  dsimp only [Function.comp_def] at hd
  change deriv (fun t ↦ twoWeightGrad ℓ (Function.update x i t 0)
    (Function.update x i t 1) j) (x i) = (twoWeightHessian ℓ (x 0) (x 1) *ᵥ Pi.single i 1) j at hd
  rw [hd, Matrix.mulVec_single_one]
  fin_cases i <;> fin_cases j <;> simp

/-- The two-weight Hessian matrix `twoWeightHessian ℓ u v` is symmetric (`IsHermitian`). -/
theorem twoWeightHessian_isHermitian (ℓ : ℝ → ℝ) (u v : ℝ) :
    (twoWeightHessian ℓ u v).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma rescale_mul_eq (u v : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam * u) * (lam⁻¹ * v) = u * v := by
  field_simp [hlam]

/-- Coordinate sum-of-squares of `twoWeightGrad` along the rescaling orbit
`(lam * u, lam⁻¹ * v)`. -/
theorem twoWeightGrad_sum_sq_rescale (ℓ : ℝ → ℝ) (u v : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ∑ i : Fin 2, (twoWeightGrad ℓ (lam * u) (lam⁻¹ * v) i) ^ 2 =
      (deriv ℓ (u * v)) ^ 2 * ((lam * u) ^ 2 + (lam⁻¹ * v) ^ 2) := by
  rw [Fin.sum_univ_two, twoWeightGrad_zero, twoWeightGrad_one, rescale_mul_eq u v hlam]; ring

/-- Euclidean norm squared of `twoWeightGrad` along the rescaling orbit
`(lam * u, lam⁻¹ * v)`. -/
theorem twoWeightGrad_normSq_rescale (ℓ : ℝ → ℝ) (u v : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (twoWeightGrad ℓ (lam * u) (lam⁻¹ * v))‖ ^ 2 =
      (deriv ℓ (u * v)) ^ 2 * ((lam * u) ^ 2 + (lam⁻¹ * v) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs] using
    twoWeightGrad_sum_sq_rescale ℓ u v hlam

/-- Trace of `twoWeightHessian` along the rescaling orbit `(lam * u, lam⁻¹ * v)`. -/
theorem twoWeightHessian_trace_rescale (ℓ : ℝ → ℝ) (u v : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).trace =
      deriv (deriv ℓ) (u * v) * ((lam * u) ^ 2 + (lam⁻¹ * v) ^ 2) := by
  rw [Matrix.trace_fin_two, twoWeightHessian_zero_zero, twoWeightHessian_one_one,
    rescale_mul_eq u v hlam]; ring

/-- Determinant of `twoWeightHessian` is invariant along the rescaling orbit
`(lam * u, lam⁻¹ * v)`. -/
theorem twoWeightHessian_det_rescale (ℓ : ℝ → ℝ) (u v : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).det =
      -(deriv ℓ (u * v)) * (2 * deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v)) := by
  rw [Matrix.det_fin_two, twoWeightHessian_zero_zero, twoWeightHessian_zero_one,
    twoWeightHessian_one_zero, twoWeightHessian_one_one, rescale_mul_eq u v hlam]
  field_simp [hlam]; ring

/-- Larger eigenvalue `λ₊` of `twoWeightHessian ℓ u v`. -/
def twoWeightEigMax (ℓ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ((twoWeightHessian ℓ u v).trace +
    Real.sqrt ((twoWeightHessian ℓ u v).trace ^ 2 - 4 * (twoWeightHessian ℓ u v).det)) / 2

/-- Definitional unfolding of `twoWeightEigMax`. -/
theorem twoWeightEigMax_def (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightEigMax ℓ u v = ((twoWeightHessian ℓ u v).trace +
      Real.sqrt ((twoWeightHessian ℓ u v).trace ^ 2 - 4 * (twoWeightHessian ℓ u v).det)) / 2 := by
  rfl

/-- Smaller eigenvalue `λ₋` of `twoWeightHessian ℓ u v`. -/
def twoWeightEigMin (ℓ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ((twoWeightHessian ℓ u v).trace -
    Real.sqrt ((twoWeightHessian ℓ u v).trace ^ 2 - 4 * (twoWeightHessian ℓ u v).det)) / 2

/-- Definitional unfolding of `twoWeightEigMin`. -/
theorem twoWeightEigMin_def (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightEigMin ℓ u v = ((twoWeightHessian ℓ u v).trace -
      Real.sqrt ((twoWeightHessian ℓ u v).trace ^ 2 - 4 * (twoWeightHessian ℓ u v).det)) / 2 := by
  rfl

/-- Condition ratio `λ₊ / |λ₋|` of `twoWeightHessian ℓ u v` (guarded by `det ≠ 0`, equivalently
`twoWeightEigMin ≠ 0`, in all conditioning theorems below). -/
def twoWeightCond (ℓ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  twoWeightEigMax ℓ u v / |twoWeightEigMin ℓ u v|

/-- Definitional unfolding of `twoWeightCond`. -/
theorem twoWeightCond_def (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightCond ℓ u v = twoWeightEigMax ℓ u v / |twoWeightEigMin ℓ u v| := by rfl

private lemma twoWeightHessian_disc_nonneg (ℓ : ℝ → ℝ) (u v : ℝ) :
    0 ≤ (twoWeightHessian ℓ u v).trace ^ 2 - 4 * (twoWeightHessian ℓ u v).det := by
  have h := (twoWeightHessian_isHermitian ℓ u v).four_mul_re_det_le_sq_re_trace
  simp only [RCLike.re_to_real] at h; linarith

/-- Ordering `λ₋ ≤ λ₊` between the two eigenvalues of `twoWeightHessian`. -/
theorem twoWeightEigMin_le_twoWeightEigMax (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightEigMin ℓ u v ≤ twoWeightEigMax ℓ u v := by
  rw [twoWeightEigMin_def, twoWeightEigMax_def]
  linarith [Real.sqrt_nonneg ((twoWeightHessian ℓ u v).trace ^ 2 -
    4 * (twoWeightHessian ℓ u v).det)]

/-- Sum of eigenvalues `λ₊ + λ₋ = tr(∇² L₂)`. -/
theorem twoWeightEigMax_add_twoWeightEigMin (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightEigMax ℓ u v + twoWeightEigMin ℓ u v = (twoWeightHessian ℓ u v).trace := by
  rw [twoWeightEigMax_def, twoWeightEigMin_def]; ring

/-- Product of eigenvalues `λ₊ * λ₋ = det(∇² L₂)`. -/
theorem twoWeightEigMax_mul_twoWeightEigMin (ℓ : ℝ → ℝ) (u v : ℝ) :
    twoWeightEigMax ℓ u v * twoWeightEigMin ℓ u v = (twoWeightHessian ℓ u v).det := by
  rw [twoWeightEigMax_def, twoWeightEigMin_def]
  have hsq := Real.sq_sqrt (twoWeightHessian_disc_nonneg ℓ u v)
  nlinarith

/-- Nonsingularity `det(∇² L₂) ≠ 0` implies `twoWeightEigMin ≠ 0`. -/
theorem twoWeightEigMin_ne_zero_of_det_ne_zero {ℓ : ℝ → ℝ} {u v : ℝ}
    (hdet : (twoWeightHessian ℓ u v).det ≠ 0) :
    twoWeightEigMin ℓ u v ≠ 0 :=
  fun h0 ↦ hdet (by rw [← twoWeightEigMax_mul_twoWeightEigMin, h0, mul_zero])

/-- Identification of `maxEigenvalue` and `minEigenvalue` of `twoWeightHessian` with
`twoWeightEigMax` and `twoWeightEigMin`. -/
theorem twoWeightHessian_maxMinEigenvalues_eq (ℓ : ℝ → ℝ) (u v : ℝ) :
    (twoWeightHessian_isHermitian ℓ u v).maxEigenvalue = twoWeightEigMax ℓ u v ∧
      (twoWeightHessian_isHermitian ℓ u v).minEigenvalue = twoWeightEigMin ℓ u v := by
  have hH := twoWeightHessian_isHermitian ℓ u v
  exact ⟨by simpa [twoWeightEigMax_def, RCLike.re_to_real] using hH.maxEigenvalue_fin_two,
    by simpa [twoWeightEigMin_def, RCLike.re_to_real] using hH.minEigenvalue_fin_two⟩

/-- Identification of the sorted Hermitian eigenvalues
`(twoWeightHessian ℓ u v).IsHermitian.eigenvalues₀` with `twoWeightEigMax` and `twoWeightEigMin`. -/
theorem twoWeightHessian_eigenvalues_eq (ℓ : ℝ → ℝ) (u v : ℝ) :
    Matrix.IsHermitian.eigenvalues₀ (twoWeightHessian_isHermitian ℓ u v) 0 =
        twoWeightEigMax ℓ u v ∧
      Matrix.IsHermitian.eigenvalues₀ (twoWeightHessian_isHermitian ℓ u v) 1 =
        twoWeightEigMin ℓ u v := by
  obtain ⟨hmax, hmin⟩ := twoWeightHessian_maxMinEigenvalues_eq ℓ u v
  exact ⟨by simpa [Matrix.IsHermitian.maxEigenvalue_def] using hmax,
    by rw [← hmin, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]; rfl⟩

/-- When `0 ≤ tr(∇² L₂)`, the `ℓ² → ℓ²` operator norm of `twoWeightHessian ℓ u v` equals its
largest eigenvalue `twoWeightEigMax ℓ u v`. -/
theorem twoWeightHessian_opNorm_eq {ℓ : ℝ → ℝ} {u v : ℝ}
    (htr : 0 ≤ (twoWeightHessian ℓ u v).trace) :
    ‖(twoWeightHessian ℓ u v).toEuclideanLin.toContinuousLinearMap‖ = twoWeightEigMax ℓ u v := by
  open scoped Matrix.Norms.L2Operator in
  have hH := twoWeightHessian_isHermitian ℓ u v
  obtain ⟨hmax, hmin⟩ := twoWeightHessian_maxMinEigenvalues_eq ℓ u v
  have hsum := twoWeightEigMax_add_twoWeightEigMin ℓ u v
  have hle := twoWeightEigMin_le_twoWeightEigMax ℓ u v
  have hmax_nn : 0 ≤ twoWeightEigMax ℓ u v := by linarith
  have habs : |twoWeightEigMin ℓ u v| ≤ twoWeightEigMax ℓ u v := abs_le.mpr ⟨by linarith, hle⟩
  have hnorm : ‖twoWeightHessian ℓ u v‖ = twoWeightEigMax ℓ u v := by
    rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hmax, hmin, abs_of_nonneg hmax_nn]
    exact max_eq_right habs
  simpa [Matrix.l2_opNorm_def] using hnorm

/-- Canonical `ℓ₂` condition number identification: whenever `0 ≤ tr(∇² L₂)` and
`det(∇² L₂) ≠ 0`, `Matrix.l2CondNumber` of `twoWeightHessian ℓ u v` equals
`twoWeightCond ℓ u v = λ₊ / |λ₋|`. -/
theorem twoWeightHessian_l2CondNumber_eq_twoWeightCond {ℓ : ℝ → ℝ} {u v : ℝ}
    (htr : 0 ≤ (twoWeightHessian ℓ u v).trace)
    (hdet : (twoWeightHessian ℓ u v).det ≠ 0) :
    (twoWeightHessian ℓ u v).l2CondNumber = twoWeightCond ℓ u v := by
  open scoped Matrix.Norms.L2Operator in
  let H := twoWeightHessian ℓ u v
  have hH : H.IsHermitian := twoWeightHessian_isHermitian ℓ u v
  obtain ⟨hmax, hmin⟩ := twoWeightHessian_maxMinEigenvalues_eq ℓ u v
  have hsum := twoWeightEigMax_add_twoWeightEigMin ℓ u v
  have hprod := twoWeightEigMax_mul_twoWeightEigMin ℓ u v
  have hle := twoWeightEigMin_le_twoWeightEigMax ℓ u v
  have hmax_ne : twoWeightEigMax ℓ u v ≠ 0 := fun h0 ↦ hdet (by rw [← hprod, h0, zero_mul])
  have hmin_ne : twoWeightEigMin ℓ u v ≠ 0 := twoWeightEigMin_ne_zero_of_det_ne_zero hdet
  have hmax_nn : 0 ≤ twoWeightEigMax ℓ u v := by linarith
  have habs_le : |twoWeightEigMin ℓ u v| ≤ twoWeightEigMax ℓ u v := abs_le.mpr ⟨by linarith, hle⟩
  have hnormH : ‖H‖ = twoWeightEigMax ℓ u v := by
    rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hmax, hmin, abs_of_nonneg hmax_nn]
    exact max_eq_right habs_le
  have hHinv : H⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hH.eq]
  have hinv_det : H⁻¹.det = H.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hinv_trace : H⁻¹.trace = H.det⁻¹ * H.trace := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hμ_sum : hHinv.maxEigenvalue + hHinv.minEigenvalue =
      (twoWeightEigMax ℓ u v)⁻¹ + (twoWeightEigMin ℓ u v)⁻¹ := by
    have h1 := hHinv.add_eigenvalues_fin_two
    rw [RCLike.re_to_real, hinv_trace, ← hsum, ← hprod] at h1
    rw [h1]; field_simp [hmax_ne, hmin_ne]; ring
  have hμ_prod : hHinv.maxEigenvalue * hHinv.minEigenvalue =
      (twoWeightEigMax ℓ u v)⁻¹ * (twoWeightEigMin ℓ u v)⁻¹ := by
    have h1 := hHinv.mul_eigenvalues_fin_two
    rw [RCLike.re_to_real, hinv_det, ← hprod, mul_inv] at h1; exact h1
  have hquad : (hHinv.maxEigenvalue - (twoWeightEigMax ℓ u v)⁻¹) *
      (hHinv.maxEigenvalue - (twoWeightEigMin ℓ u v)⁻¹) = 0 := by
    linear_combination hHinv.maxEigenvalue * hμ_sum - hμ_prod
  have hmax_inv_le : |(twoWeightEigMax ℓ u v)⁻¹| ≤ |(twoWeightEigMin ℓ u v)⁻¹| := by
    rw [abs_inv, abs_inv, abs_of_nonneg hmax_nn]
    exact inv_anti₀ (abs_pos.mpr hmin_ne) habs_le
  have hnormHinv : ‖H⁻¹‖ = |twoWeightEigMin ℓ u v|⁻¹ := by
    rw [hHinv.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    rcases mul_eq_zero.mp hquad with h1 | h2
    · have ha : hHinv.maxEigenvalue = (twoWeightEigMax ℓ u v)⁻¹ := sub_eq_zero.mp h1
      have hb : hHinv.minEigenvalue = (twoWeightEigMin ℓ u v)⁻¹ := by linarith
      rw [ha, hb, max_eq_left hmax_inv_le, abs_inv]
    · have ha : hHinv.maxEigenvalue = (twoWeightEigMin ℓ u v)⁻¹ := sub_eq_zero.mp h2
      have hb : hHinv.minEigenvalue = (twoWeightEigMax ℓ u v)⁻¹ := by linarith
      rw [ha, hb, max_eq_right hmax_inv_le, abs_inv]
  rw [Matrix.l2CondNumber_def, hnormH, hnormHinv, twoWeightCond_def, div_eq_mul_inv]

/-- For positive-definite `twoWeightHessian ℓ u v`, the canonical Hermitian spectral condition
number `Matrix.IsHermitian.spectralCondNumber` equals `twoWeightCond ℓ u v`. -/
theorem twoWeightHessian_spectralCondNumber_eq_twoWeightCond {ℓ : ℝ → ℝ} {u v : ℝ}
    (hH : (twoWeightHessian ℓ u v).PosDef) :
    hH.isHermitian.spectralCondNumber = twoWeightCond ℓ u v := by
  have htd := hH.isHermitian.posDef_fin_two_iff_trace_pos_and_det_pos.mp hH
  rw [hH.spectralCondNumber_eq_l2CondNumber]
  exact twoWeightHessian_l2CondNumber_eq_twoWeightCond htd.1.le htd.2.ne'

/-- Monotonicity of `twoWeightEigMax` with respect to `(lam * u)^2 + (lam⁻¹ * v)^2` along the
positive rescaling orbit when `0 < deriv (deriv ℓ) (u * v)`. -/
theorem twoWeightEigMax_le_iff_sum_sq_le {ℓ : ℝ → ℝ} {u v : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ2 : 0 < deriv (deriv ℓ) (u * v))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    twoWeightEigMax ℓ (lam₁ * u) (lam₁⁻¹ * v) ≤ twoWeightEigMax ℓ (lam₂ * u) (lam₂⁻¹ * v) ↔
      (lam₁ * u) ^ 2 + (lam₁⁻¹ * v) ^ 2 ≤ (lam₂ * u) ^ 2 + (lam₂⁻¹ * v) ^ 2 := by
  set D := (twoWeightHessian ℓ u v).det
  have hD : ∀ {t : ℝ}, 0 < t → (twoWeightHessian ℓ (t * u) (t⁻¹ * v)).det = D := fun {t} ht ↦
    (twoWeightHessian_det_rescale ℓ u v ht.ne').trans
      (by simpa [D] using (twoWeightHessian_det_rescale ℓ u v one_ne_zero).symm)
  set T₁ := (twoWeightHessian ℓ (lam₁ * u) (lam₁⁻¹ * v)).trace
  set T₂ := (twoWeightHessian ℓ (lam₂ * u) (lam₂⁻¹ * v)).trace
  have hT₁ : T₁ = deriv (deriv ℓ) (u * v) * ((lam₁ * u) ^ 2 + (lam₁⁻¹ * v) ^ 2) :=
    twoWeightHessian_trace_rescale ℓ u v hlam₁.ne'
  have hT₂ : T₂ = deriv (deriv ℓ) (u * v) * ((lam₂ * u) ^ 2 + (lam₂⁻¹ * v) ^ 2) :=
    twoWeightHessian_trace_rescale ℓ u v hlam₂.ne'
  have hT₁_pos : 0 < T₁ := by rw [hT₁]; positivity
  have hT₂_pos : 0 < T₂ := by rw [hT₂]; positivity
  have hdisc₁ : 0 ≤ T₁ ^ 2 - 4 * D := hD hlam₁ ▸ twoWeightHessian_disc_nonneg ℓ _ _
  have hdisc₂ : 0 ≤ T₂ ^ 2 - 4 * D := hD hlam₂ ▸ twoWeightHessian_disc_nonneg ℓ _ _
  rw [show ((lam₁ * u) ^ 2 + (lam₁⁻¹ * v) ^ 2 ≤ (lam₂ * u) ^ 2 + (lam₂⁻¹ * v) ^ 2) ↔ T₁ ≤ T₂ by
    rw [hT₁, hT₂, mul_le_mul_iff_right₀ hℓ2]]
  rw [twoWeightEigMax_def, twoWeightEigMax_def, hD hlam₁, hD hlam₂]
  change (T₁ + Real.sqrt (T₁ ^ 2 - 4 * D)) / 2 ≤ (T₂ + Real.sqrt (T₂ ^ 2 - 4 * D)) / 2 ↔ T₁ ≤ T₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; rw [not_le] at hnot
    have hsq : T₂ ^ 2 < T₁ ^ 2 := sq_lt_sq' (by linarith) hnot
    have := Real.sqrt_lt_sqrt hdisc₂ (by linarith : T₂ ^ 2 - 4 * D < T₁ ^ 2 - 4 * D)
    linarith
  · have hsq : T₁ ^ 2 ≤ T₂ ^ 2 := sq_le_sq' (by linarith) h
    have := Real.sqrt_le_sqrt (by linarith : T₁ ^ 2 - 4 * D ≤ T₂ ^ 2 - 4 * D)
    linarith

/-- Monotonicity of the condition ratio `twoWeightCond` with respect to
`(lam * u)^2 + (lam⁻¹ * v)^2` along the positive rescaling orbit when `0 < deriv (deriv ℓ) (u * v)`
and `det(∇² L₂) ≠ 0` (which guarantees `twoWeightEigMin ≠ 0` along the entire orbit). -/
theorem twoWeightCond_le_iff_sum_sq_le {ℓ : ℝ → ℝ} {u v : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ2 : 0 < deriv (deriv ℓ) (u * v))
    (hdet : (twoWeightHessian ℓ u v).det ≠ 0)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    twoWeightCond ℓ (lam₁ * u) (lam₁⁻¹ * v) ≤ twoWeightCond ℓ (lam₂ * u) (lam₂⁻¹ * v) ↔
      (lam₁ * u) ^ 2 + (lam₁⁻¹ * v) ^ 2 ≤ (lam₂ * u) ^ 2 + (lam₂⁻¹ * v) ^ 2 := by
  set D := (twoWeightHessian ℓ u v).det
  have hmax_pos : ∀ {t : ℝ}, 0 < t → 0 < twoWeightEigMax ℓ (t * u) (t⁻¹ * v) := fun {t} ht ↦ by
    have htr : 0 < (twoWeightHessian ℓ (t * u) (t⁻¹ * v)).trace := by
      rw [twoWeightHessian_trace_rescale ℓ u v ht.ne']; positivity
    rw [twoWeightEigMax_def]; linarith [Real.sqrt_nonneg ((twoWeightHessian ℓ (t * u)
      (t⁻¹ * v)).trace ^ 2 - 4 * (twoWeightHessian ℓ (t * u) (t⁻¹ * v)).det)]
  have hcond_eq : ∀ {t : ℝ}, 0 < t →
      twoWeightCond ℓ (t * u) (t⁻¹ * v) = twoWeightEigMax ℓ (t * u) (t⁻¹ * v) ^ 2 / |D| := by
    intro t ht
    have hmp := hmax_pos ht
    have hprod : twoWeightEigMax ℓ (t * u) (t⁻¹ * v) * twoWeightEigMin ℓ (t * u) (t⁻¹ * v) = D := by
      rw [twoWeightEigMax_mul_twoWeightEigMin, twoWeightHessian_det_rescale ℓ u v ht.ne']
      simpa [D] using (twoWeightHessian_det_rescale ℓ u v one_ne_zero).symm
    have hmin_abs : |twoWeightEigMin ℓ (t * u) (t⁻¹ * v)| =
        |D| / twoWeightEigMax ℓ (t * u) (t⁻¹ * v) := by
      rw [eq_div_iff hmp.ne', mul_comm, ← abs_of_pos hmp, ← abs_mul, hprod]
    rw [twoWeightCond_def, hmin_abs, div_div_eq_mul_div, sq]
  rw [hcond_eq hlam₁, hcond_eq hlam₂, div_le_div_iff_of_pos_right (abs_pos.mpr hdet),
    sq_le_sq₀ (hmax_pos hlam₁).le (hmax_pos hlam₂).le]
  exact twoWeightEigMax_le_iff_sum_sq_le hu hv hℓ2 hlam₁ hlam₂

/-- Unique minimization of `(lam * u)^2 + (lam⁻¹ * v)^2` over `lam > 0` at
`lam = Real.sqrt (|v| / |u|)`. -/
theorem twoWeightSumSq_min_iff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (∀ t : ℝ, 0 < t → (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (t * u) ^ 2 + (t⁻¹ * v) ^ 2) ↔
      lam = Real.sqrt (|v| / |u|) := by
  have hu_abs : 0 < |u| := abs_pos.mpr hu
  have hv_abs : 0 < |v| := abs_pos.mpr hv
  let lam₀ := Real.sqrt (|v| / |u|)
  have hlam₀_pos : 0 < lam₀ := Real.sqrt_pos.mpr (div_pos hv_abs hu_abs)
  have hlam₀_sq : lam₀ ^ 2 = |v| / |u| := Real.sq_sqrt (div_nonneg hv_abs.le hu_abs.le)
  have hdiff : ∀ t : ℝ, 0 < t →
      (t * u) ^ 2 + (t⁻¹ * v) ^ 2 - 2 * (|u| * |v|) = (t * |u| - t⁻¹ * |v|) ^ 2 := fun t ht ↦ by
    have h1 : (t * u) ^ 2 = (t * |u|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    have h2 : (t⁻¹ * v) ^ 2 = (t⁻¹ * |v|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [h1, h2]; field_simp [ht.ne']; ring
  have hval₀ : (lam₀ * u) ^ 2 + (lam₀⁻¹ * v) ^ 2 = 2 * (|u| * |v|) := by
    have h1 : (lam₀ * u) ^ 2 = lam₀ ^ 2 * |u| ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : (lam₀⁻¹ * v) ^ 2 = (lam₀ ^ 2)⁻¹ * |v| ^ 2 := by rw [mul_pow, inv_pow, sq_abs]
    rw [h1, h2, hlam₀_sq]; field_simp [hu_abs.ne', hv_abs.ne']; ring
  refine ⟨fun hmin ↦ ?_, fun hEq t ht ↦ by
    rw [hEq, hval₀]; linarith [hdiff t ht, sq_nonneg (t * |u| - t⁻¹ * |v|)]⟩
  have hle : (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ 2 * (|u| * |v|) := hval₀ ▸ hmin lam₀ hlam₀_pos
  have hsub : lam * |u| = lam⁻¹ * |v| :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith [hdiff lam hlam]) (sq_nonneg _)))
  have hlam_sq : lam ^ 2 = |v| / |u| := by
    rw [eq_div_iff hu_abs.ne']
    calc lam ^ 2 * |u| = lam * (lam * |u|) := by ring
      _ = lam * (lam⁻¹ * |v|) := by rw [hsub]
      _ = |v| := by field_simp [hlam.ne']
  rw [← hlam_sq, Real.sqrt_sq hlam.le]

private lemma twoWeight_eq_sqrt_iff_sq_eq {u v lam : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlam : 0 < lam) :
    lam = Real.sqrt (|v| / |u|) ↔ (lam * u) ^ 2 = (lam⁻¹ * v) ^ 2 := by
  have hu_abs : 0 < |u| := abs_pos.mpr hu
  have hv_abs : 0 < |v| := abs_pos.mpr hv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : lam ^ 2 = |v| / |u| := by rw [h, Real.sq_sqrt (div_nonneg hv_abs.le hu_abs.le)]
    rw [mul_pow, mul_pow, inv_pow, ← sq_abs u, ← sq_abs v, hsq]
    field_simp [hu_abs.ne', hv_abs.ne']
  · have h1 : (lam * |u|) ^ 2 = (lam⁻¹ * |v|) ^ 2 := by simpa only [mul_pow, sq_abs] using h
    have h2 : lam * |u| = lam⁻¹ * |v| :=
      (sq_eq_sq₀ (mul_pos hlam hu_abs).le (mul_pos (inv_pos.mpr hlam) hv_abs).le).mp h1
    have hsq : lam ^ 2 = |v| / |u| := by
      rw [eq_div_iff hu_abs.ne']
      calc lam ^ 2 * |u| = lam * (lam * |u|) := by ring
        _ = lam * (lam⁻¹ * |v|) := by rw [h2]
        _ = |v| := by field_simp [hlam.ne']
    rw [← hsq, Real.sqrt_sq hlam.le]

/-- Explicit `argmin` equivalence (`eq:MinGradNormIsMinThetaNorm`) for any absolutely homogeneous,
coordinate-swap-invariant functional `N : (Fin 2 → ℝ) → ℝ` when `deriv ℓ (u * v) ≠ 0`. -/
theorem twoWeight_argmin_gradNorm_iff_argmin_thetaNorm {ℓ : ℝ → ℝ} {u v lam : ℝ}
    {N : (Fin 2 → ℝ) → ℝ}
    (hN_hom : ∀ (c : ℝ) (w : Fin 2 → ℝ), N (c • w) = |c| * N w)
    (hN_swap : ∀ x y : ℝ, N ![x, y] = N ![y, x])
    (hℓ' : deriv ℓ (u * v) ≠ 0) (hlam : 0 < lam) :
    (∀ lam' : ℝ, 0 < lam' →
        N (twoWeightGrad ℓ (lam * u) (lam⁻¹ * v)) ≤
          N (twoWeightGrad ℓ (lam' * u) (lam'⁻¹ * v))) ↔
      (∀ lam' : ℝ, 0 < lam' →
        N ![lam * u, lam⁻¹ * v] ≤ N ![lam' * u, lam'⁻¹ * v]) := by
  have hgn : ∀ t : ℝ, 0 < t →
      N (twoWeightGrad ℓ (t * u) (t⁻¹ * v)) =
        |deriv ℓ (u * v)| * N ![t * u, t⁻¹ * v] := fun t ht ↦ by
    have hvec : twoWeightGrad ℓ (t * u) (t⁻¹ * v) = deriv ℓ (u * v) • ![t⁻¹ * v, t * u] := by
      ext i; fin_cases i <;> simp [rescale_mul_eq u v ht.ne']
    rw [hvec, hN_hom, hN_swap]
  exact forall₂_congr fun lam' hlam' ↦ by
    rw [hgn lam hlam, hgn lam' hlam', mul_le_mul_iff_right₀ (abs_pos.mpr hℓ')]

/-- Euclidean specialization of `twoWeight_argmin_gradNorm_iff_argmin_thetaNorm`: minimizing the
Euclidean gradient norm, minimizing the Euclidean parameter norm, and balancing
`(lam * u)^2 = (lam⁻¹ * v)^2` are all equivalent along the positive rescaling orbit. -/
theorem twoWeight_argmin_gradEuclideanNorm_iff {ℓ : ℝ → ℝ} {u v lam : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ' : deriv ℓ (u * v) ≠ 0) (hlam : 0 < lam) :
    ((∀ lam' : ℝ, 0 < lam' →
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (twoWeightGrad ℓ (lam * u) (lam⁻¹ * v))‖ ≤
          ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (twoWeightGrad ℓ (lam' * u) (lam'⁻¹ * v))‖) ↔
      (∀ lam' : ℝ, 0 < lam' →
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![lam * u, lam⁻¹ * v]‖ ≤
          ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![lam' * u, lam'⁻¹ * v]‖)) ∧
    ((∀ lam' : ℝ, 0 < lam' →
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![lam * u, lam⁻¹ * v]‖ ≤
          ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![lam' * u, lam'⁻¹ * v]‖) ↔
      (lam * u) ^ 2 = (lam⁻¹ * v) ^ 2) := by
  let N : (Fin 2 → ℝ) → ℝ := fun w ↦ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm w‖
  have hN_sq : ∀ x y : ℝ, N ![x, y] ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
    simp only [N, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.equiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hN_hom : ∀ (c : ℝ) (w : Fin 2 → ℝ), N (c • w) = |c| * N w := fun c w ↦ by
    change ‖c • (WithLp.equiv 2 (Fin 2 → ℝ)).symm w‖ = |c| * N w
    rw [norm_smul, Real.norm_eq_abs]
  have hN_swap : ∀ x y : ℝ, N ![x, y] = N ![y, x] := fun x y ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hN_sq, hN_sq]; ring)
  refine ⟨twoWeight_argmin_gradNorm_iff_argmin_thetaNorm hN_hom hN_swap hℓ' hlam, ?_⟩
  have hiff : (∀ lam' : ℝ, 0 < lam' → N ![lam * u, lam⁻¹ * v] ≤ N ![lam' * u, lam'⁻¹ * v]) ↔
      (∀ lam' : ℝ, 0 < lam' → (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤
        (lam' * u) ^ 2 + (lam'⁻¹ * v) ^ 2) :=
    forall₂_congr fun lam' _ ↦ by
      rw [← hN_sq, ← hN_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact hiff.trans
    ((twoWeightSumSq_min_iff hu hv hlam).trans (twoWeight_eq_sqrt_iff_sq_eq hu hv hlam))

/-- Explicit `argmin` equivalence (`eq:MinHessianTraceIsMinThetaNorm`): minimizing the Hessian
trace, minimizing `(lam * u)^2 + (lam⁻¹ * v)^2`, and balancing `(lam * u)^2 = (lam⁻¹ * v)^2`
are all equivalent along the positive rescaling orbit when `0 < deriv (deriv ℓ) (u * v)`. -/
theorem twoWeight_argmin_hessianTrace_iff_argmin_normSq {ℓ : ℝ → ℝ} {u v lam : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ'' : 0 < deriv (deriv ℓ) (u * v)) (hlam : 0 < lam) :
    ((∀ lam' : ℝ, 0 < lam' →
        (twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).trace ≤
          (twoWeightHessian ℓ (lam' * u) (lam'⁻¹ * v)).trace) ↔
      (∀ lam' : ℝ, 0 < lam' →
        (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (lam' * u) ^ 2 + (lam'⁻¹ * v) ^ 2)) ∧
    ((∀ lam' : ℝ, 0 < lam' →
        (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (lam' * u) ^ 2 + (lam'⁻¹ * v) ^ 2) ↔
      (lam * u) ^ 2 = (lam⁻¹ * v) ^ 2) := by
  refine ⟨forall₂_congr fun lam' hlam' ↦ ?_,
    (twoWeightSumSq_min_iff hu hv hlam).trans (twoWeight_eq_sqrt_iff_sq_eq hu hv hlam)⟩
  rw [twoWeightHessian_trace_rescale ℓ u v hlam.ne',
    twoWeightHessian_trace_rescale ℓ u v hlam'.ne', mul_le_mul_iff_right₀ hℓ'']

/-- Explicit `argmin` equivalence (`eq:MinCondOrOpNormIsMinThetaNorm`, operator norm): minimizing
the `ℓ² → ℓ²` operator norm of `twoWeightHessian` is equivalent to minimizing
`(lam * u)^2 + (lam⁻¹ * v)^2` when `0 < deriv (deriv ℓ) (u * v)`. -/
theorem twoWeight_argmin_opNorm_iff_argmin_normSq {ℓ : ℝ → ℝ} {u v lam : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ'' : 0 < deriv (deriv ℓ) (u * v)) (hlam : 0 < lam) :
    (∀ lam' : ℝ, 0 < lam' →
        ‖(twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖(twoWeightHessian ℓ (lam' * u) (lam'⁻¹ * v)).toEuclideanLin.toContinuousLinearMap‖) ↔
      (∀ lam' : ℝ, 0 < lam' →
        (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (lam' * u) ^ 2 + (lam'⁻¹ * v) ^ 2) := by
  have htr : ∀ t : ℝ, 0 < t → 0 ≤ (twoWeightHessian ℓ (t * u) (t⁻¹ * v)).trace := fun t ht ↦ by
    rw [twoWeightHessian_trace_rescale ℓ u v ht.ne']; positivity
  exact forall₂_congr fun lam' hlam' ↦ by
    rw [twoWeightHessian_opNorm_eq (htr lam hlam), twoWeightHessian_opNorm_eq (htr lam' hlam'),
      twoWeightEigMax_le_iff_sum_sq_le hu hv hℓ'' hlam hlam']

/-- Explicit `argmin` equivalence (`eq:MinCondOrOpNormIsMinThetaNorm`, canonical `ℓ₂` condition
number): minimizing `Matrix.l2CondNumber` of `twoWeightHessian` is equivalent to minimizing
`(lam * u)^2 + (lam⁻¹ * v)^2` when `0 < deriv (deriv ℓ) (u * v)` and `det(∇² L₂) ≠ 0`. -/
theorem twoWeight_argmin_l2CondNumber_iff_argmin_normSq {ℓ : ℝ → ℝ} {u v lam : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ'' : 0 < deriv (deriv ℓ) (u * v))
    (hdet : (twoWeightHessian ℓ u v).det ≠ 0) (hlam : 0 < lam) :
    (∀ lam' : ℝ, 0 < lam' →
        (twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).l2CondNumber ≤
          (twoWeightHessian ℓ (lam' * u) (lam'⁻¹ * v)).l2CondNumber) ↔
      (∀ lam' : ℝ, 0 < lam' →
        (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (lam' * u) ^ 2 + (lam'⁻¹ * v) ^ 2) := by
  have htr : ∀ t : ℝ, 0 < t → 0 ≤ (twoWeightHessian ℓ (t * u) (t⁻¹ * v)).trace := fun t ht ↦ by
    rw [twoWeightHessian_trace_rescale ℓ u v ht.ne']; positivity
  have hdet_o : ∀ t : ℝ, 0 < t → (twoWeightHessian ℓ (t * u) (t⁻¹ * v)).det ≠ 0 := fun t ht ↦ by
    have h1 := twoWeightHessian_det_rescale ℓ u v ht.ne'
    have h2 : (twoWeightHessian ℓ u v).det =
        -deriv ℓ (u * v) * (2 * deriv (deriv ℓ) (u * v) * (u * v) + deriv ℓ (u * v)) := by
      simpa using twoWeightHessian_det_rescale ℓ u v one_ne_zero
    rw [h1, ← h2]; exact hdet
  exact forall₂_congr fun lam' hlam' ↦ by
    rw [twoWeightHessian_l2CondNumber_eq_twoWeightCond (htr lam hlam) (hdet_o lam hlam),
      twoWeightHessian_l2CondNumber_eq_twoWeightCond (htr lam' hlam') (hdet_o lam' hlam'),
      twoWeightCond_le_iff_sum_sq_le hu hv hℓ'' hdet hlam hlam']

/-- Combined equivalence of rescaling criteria on the two-weight model when `u ≠ 0`, `v ≠ 0`,
and `0 < deriv (deriv ℓ) (u * v)`. -/
theorem twoWeightHessian_opNorm_and_cond_eq_of_min {ℓ : ℝ → ℝ} {u v : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hℓ2 : 0 < deriv (deriv ℓ) (u * v))
    {lam : ℝ} (hlam : 0 < lam) :
    ‖(twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).toEuclideanLin.toContinuousLinearMap‖ =
        twoWeightEigMax ℓ (lam * u) (lam⁻¹ * v) ∧
      ((∀ t : ℝ, 0 < t →
          twoWeightEigMax ℓ (lam * u) (lam⁻¹ * v) ≤ twoWeightEigMax ℓ (t * u) (t⁻¹ * v)) ↔
        (∀ t : ℝ, 0 < t → (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (t * u) ^ 2 + (t⁻¹ * v) ^ 2)) ∧
      ((twoWeightHessian ℓ u v).det ≠ 0 →
        ((∀ t : ℝ, 0 < t →
            twoWeightCond ℓ (lam * u) (lam⁻¹ * v) ≤ twoWeightCond ℓ (t * u) (t⁻¹ * v)) ↔
          (∀ t : ℝ, 0 < t → (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (t * u) ^ 2 + (t⁻¹ * v) ^ 2))) ∧
      ((∀ t : ℝ, 0 < t → (lam * u) ^ 2 + (lam⁻¹ * v) ^ 2 ≤ (t * u) ^ 2 + (t⁻¹ * v) ^ 2) ↔
        lam = Real.sqrt (|v| / |u|)) := by
  have htr_nn : 0 ≤ (twoWeightHessian ℓ (lam * u) (lam⁻¹ * v)).trace := by
    rw [twoWeightHessian_trace_rescale ℓ u v hlam.ne']; positivity
  refine ⟨twoWeightHessian_opNorm_eq htr_nn,
    forall₂_congr fun t ht ↦ twoWeightEigMax_le_iff_sum_sq_le hu hv hℓ2 hlam ht,
    fun hdet ↦ forall₂_congr fun t ht ↦ twoWeightCond_le_iff_sum_sq_le hu hv hℓ2 hdet hlam ht,
    twoWeightSumSq_min_iff hu hv hlam⟩

end TwoWeightModel

/-! ### 2. $L$-weight product model and AM-GM equivalence -/

section MultiWeightModel

/-- $L$-weight path-lifting `Φ_L(u) = ∏ i : Fin L, u i`. -/
def multiWeightPhi {L : ℕ} (u : Fin L → ℝ) : ℝ := ∏ j : Fin L, u j

/-- Definitional unfolding of `multiWeightPhi`. -/
theorem multiWeightPhi_def {L : ℕ} (u : Fin L → ℝ) :
    multiWeightPhi u = ∏ j : Fin L, u j := by rfl

/-- $L$-weight composite loss `L_L(u) = ℓ (∏ i : Fin L, u i)`. -/
def multiWeightLoss {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) : ℝ := ℓ (multiWeightPhi u)

/-- Definitional unfolding of `multiWeightLoss`. -/
theorem multiWeightLoss_def {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) :
    multiWeightLoss ℓ u = ℓ (multiWeightPhi u) := by rfl

/-- Exact gradient `∇ L_L(u)` of the $L$-weight composite loss. -/
def multiWeightGrad {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) (i : Fin L) : ℝ :=
  deriv ℓ (multiWeightPhi u) * ∏ j ∈ Finset.univ.erase i, u j

/-- Definitional unfolding of `multiWeightGrad`. -/
theorem multiWeightGrad_def {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) (i : Fin L) :
    multiWeightGrad ℓ u i = deriv ℓ (multiWeightPhi u) * ∏ j ∈ Finset.univ.erase i, u j := by rfl

/-- Exact Hessian matrix `∇² L_L(u)` of the $L$-weight composite loss. -/
def multiWeightHessian {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      deriv (deriv ℓ) (multiWeightPhi u) * (∏ k ∈ Finset.univ.erase i, u k) ^ 2
    else
      deriv (deriv ℓ) (multiWeightPhi u) *
        (∏ k ∈ Finset.univ.erase i, u k) * (∏ k ∈ Finset.univ.erase j, u k) +
        deriv ℓ (multiWeightPhi u) * ∏ k ∈ (Finset.univ.erase i).erase j, u k

/-- Definitional unfolding of `multiWeightHessian`. -/
theorem multiWeightHessian_def {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) :
    multiWeightHessian ℓ u = Matrix.of fun i j ↦
      if i = j then
        deriv (deriv ℓ) (multiWeightPhi u) * (∏ k ∈ Finset.univ.erase i, u k) ^ 2
      else
        deriv (deriv ℓ) (multiWeightPhi u) *
          (∏ k ∈ Finset.univ.erase i, u k) * (∏ k ∈ Finset.univ.erase j, u k) +
          deriv ℓ (multiWeightPhi u) * ∏ k ∈ (Finset.univ.erase i).erase j, u k := by rfl

/-- Diagonal `(i, i)` entry of `multiWeightHessian ℓ u`. -/
@[simp] theorem multiWeightHessian_diag {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ) (i : Fin L) :
    multiWeightHessian ℓ u i i =
      deriv (deriv ℓ) (multiWeightPhi u) * (∏ k ∈ Finset.univ.erase i, u k) ^ 2 := by
  simp [multiWeightHessian_def]

/-- Off-diagonal `(i, j)` entry (`i ≠ j`) of `multiWeightHessian ℓ u`. -/
@[simp] theorem multiWeightHessian_offDiag {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ)
    {i j : Fin L} (hij : i ≠ j) :
    multiWeightHessian ℓ u i j =
      deriv (deriv ℓ) (multiWeightPhi u) *
        (∏ k ∈ Finset.univ.erase i, u k) * (∏ k ∈ Finset.univ.erase j, u k) +
        deriv ℓ (multiWeightPhi u) * ∏ k ∈ (Finset.univ.erase i).erase j, u k := by
  simp [multiWeightHessian_def, hij]

/-- Fréchet derivative of `multiWeightPhi` at `u : Fin L → ℝ`. -/
theorem hasFDerivAt_multiWeightPhi {L : ℕ} (u : Fin L → ℝ) :
    HasFDerivAt (multiWeightPhi (L := L))
      (∑ i : Fin L, (∏ j ∈ Finset.univ.erase i, u j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) i) u :=
  HasFDerivAt.finsetProd (fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) ↦ hasFDerivAt_coord i u)

/-- Fréchet derivative of `multiWeightLoss ℓ` at `u : Fin L → ℝ`. -/
theorem hasFDerivAt_multiWeightLoss {L : ℕ} {ℓ : ℝ → ℝ} (u : Fin L → ℝ)
    (hℓ : DifferentiableAt ℝ ℓ (multiWeightPhi u)) :
    HasFDerivAt (multiWeightLoss ℓ)
      (∑ i : Fin L, multiWeightGrad ℓ u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) i) u := by
  refine (hℓ.hasDerivAt.comp_hasFDerivAt u (hasFDerivAt_multiWeightPhi u)).congr_fderiv ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, multiWeightGrad_def]

/-- Exact $i$-th partial derivative of `multiWeightLoss ℓ` via coordinate update. -/
theorem deriv_multiWeightLoss_update {L : ℕ} {ℓ : ℝ → ℝ} (u : Fin L → ℝ)
    (hℓ : DifferentiableAt ℝ ℓ (multiWeightPhi u)) (i : Fin L) :
    deriv (fun t ↦ multiWeightLoss ℓ (Function.update u i t)) (u i) = multiWeightGrad ℓ u i := by
  have hfd : HasFDerivAt (multiWeightLoss ℓ)
      (∑ j : Fin L, multiWeightGrad ℓ u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) j)
      (Function.update u i (u i)) := by
    simpa only [Function.update_eq_self] using hasFDerivAt_multiWeightLoss u hℓ
  have hd := (hfd.comp_hasDerivAt (u i) (hasDerivAt_update u i)).deriv
  dsimp only [Function.comp_def] at hd
  simpa only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hd

/-- Second Fréchet derivative (Jacobian of `multiWeightGrad ℓ`) of `multiWeightLoss ℓ` at `u`. -/
theorem hasFDerivAt_multiWeightGrad {L : ℕ} {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (u : Fin L → ℝ) :
    HasFDerivAt (multiWeightGrad ℓ)
      (multiWeightHessian ℓ u).mulVecLin.toContinuousLinearMap u := by
  have hd_ell' := ((differentiable_deriv_of_contDiff_two hℓ) (multiWeightPhi u)).hasDerivAt
    |>.comp_hasFDerivAt u (hasFDerivAt_multiWeightPhi u)
  rw [hasFDerivAt_pi']; intro i
  have herase : HasFDerivAt (fun y : Fin L → ℝ ↦ ∏ k ∈ Finset.univ.erase i, y k)
      (∑ j ∈ Finset.univ.erase i, (∏ k ∈ (Finset.univ.erase i).erase j, u k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ ℝ) j) u :=
    HasFDerivAt.finsetProd fun j _ ↦ hasFDerivAt_coord j u
  refine (hd_ell'.mul herase).congr_fderiv ?_
  ext du; change _ = (multiWeightHessian ℓ u *ᵥ du) i
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Function.comp_apply, Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin L, multiWeightHessian ℓ u i j * du j =
      multiWeightHessian ℓ u i i * du i +
        ∑ j ∈ Finset.univ.erase i, multiWeightHessian ℓ u i j * du j :=
    (Finset.add_sum_erase _ (fun j ↦ multiWeightHessian ℓ u i j * du j)
      (Finset.mem_univ i)).symm
  have hsplit2 : ∑ j : Fin L, (∏ k ∈ Finset.univ.erase j, u k) * du j =
      (∏ k ∈ Finset.univ.erase i, u k) * du i +
        ∑ j ∈ Finset.univ.erase i, (∏ k ∈ Finset.univ.erase j, u k) * du j :=
    (Finset.add_sum_erase _ (fun j ↦ (∏ k ∈ Finset.univ.erase j, u k) * du j)
      (Finset.mem_univ i)).symm
  rw [hsplit, hsplit2, multiWeightHessian_diag]
  have hsum_eq : (∑ j ∈ Finset.univ.erase i, multiWeightHessian ℓ u i j * du j) =
      deriv ℓ (multiWeightPhi u) *
        (∑ j ∈ Finset.univ.erase i, (∏ k ∈ (Finset.univ.erase i).erase j, u k) * du j) +
      (∏ k ∈ Finset.univ.erase i, u k) * (deriv (deriv ℓ) (multiWeightPhi u) *
        (∑ j ∈ Finset.univ.erase i, (∏ k ∈ Finset.univ.erase j, u k) * du j)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [multiWeightHessian_offDiag ℓ u (Finset.ne_of_mem_erase hj).symm]; ring
  rw [hsum_eq]; ring

/-- Exact diagonal second partial derivative `∂²_{ii} L_L(u)` of `multiWeightLoss ℓ`. -/
theorem second_deriv_multiWeightLoss_diag {L : ℕ} {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (u : Fin L → ℝ) (i : Fin L) :
    deriv (fun t ↦ deriv (fun s ↦ multiWeightLoss ℓ (Function.update (Function.update u i t) i s))
      t) (u i) = multiWeightHessian ℓ u i i := by
  have hℓ1 : Differentiable ℝ ℓ := hℓ.differentiable (by decide)
  have hfn : (fun t ↦ deriv (fun s ↦
      multiWeightLoss ℓ (Function.update (Function.update u i t) i s)) t) =
      fun t ↦ multiWeightGrad ℓ (Function.update u i t) i := funext fun t ↦ by
    simpa only [Function.update_idem, Function.update_self] using
      deriv_multiWeightLoss_update (Function.update u i t) (hℓ1 _) i
  rw [hfn]
  have hfd_grad : HasFDerivAt (multiWeightGrad ℓ)
      (multiWeightHessian ℓ u).mulVecLin.toContinuousLinearMap
      (Function.update u i (u i)) := by
    simpa only [Function.update_eq_self] using hasFDerivAt_multiWeightGrad hℓ u
  have hd := ((hasDerivAt_pi.mp (hfd_grad.comp_hasDerivAt (u i) (hasDerivAt_update u i))) i).deriv
  dsimp only [Function.comp_def] at hd
  change deriv (fun t ↦ multiWeightGrad ℓ (Function.update u i t) i) (u i) =
    (multiWeightHessian ℓ u *ᵥ Pi.single i 1) i at hd
  rw [hd, Matrix.mulVec_single_one, Matrix.col_apply]

private lemma prod_erase_eq_mul_inv {L : ℕ} (u : Fin L → ℝ) {i : Fin L} (hui : u i ≠ 0) :
    (∏ j ∈ Finset.univ.erase i, u j) = multiWeightPhi u * (u i)⁻¹ := by
  have hmul := Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)
  rw [← multiWeightPhi_def] at hmul
  rw [← hmul]; field_simp [hui]

/-- Closed-form gradient `∂_i L_L(u) = ℓ'(Φ_L(u)) * Φ_L(u) * u_i⁻¹` when `u_i ≠ 0`. -/
theorem multiWeightGrad_eq_of_ne_zero {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ)
    {i : Fin L} (hui : u i ≠ 0) :
    multiWeightGrad ℓ u i = deriv ℓ (multiWeightPhi u) * multiWeightPhi u * (u i)⁻¹ := by
  rw [multiWeightGrad_def, prod_erase_eq_mul_inv u hui, mul_assoc]

/-- Closed-form diagonal second derivative `∂²_{ii} L_L(u) = Φ_L(u)^2 * ℓ''(Φ_L(u)) * u_i⁻²`
when `u_i ≠ 0`. -/
theorem multiWeightHessian_diag_eq_of_ne_zero {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ)
    {i : Fin L} (hui : u i ≠ 0) :
    multiWeightHessian ℓ u i i =
      (multiWeightPhi u) ^ 2 * deriv (deriv ℓ) (multiWeightPhi u) * (u i)⁻¹ ^ 2 := by
  rw [multiWeightHessian_diag, prod_erase_eq_mul_inv u hui]; ring

/-- Closed-form off-diagonal second derivative `∂²_{ij} L_L(u)` (`i ≠ j`) when `u_i ≠ 0` and
`u_j ≠ 0`. -/
theorem multiWeightHessian_offDiag_eq_of_ne_zero {L : ℕ} (ℓ : ℝ → ℝ) (u : Fin L → ℝ)
    {i j : Fin L} (hij : i ≠ j) (hui : u i ≠ 0) (huj : u j ≠ 0) :
    multiWeightHessian ℓ u i j =
      (multiWeightPhi u) ^ 2 * deriv (deriv ℓ) (multiWeightPhi u) * (u i)⁻¹ * (u j)⁻¹ +
        deriv ℓ (multiWeightPhi u) * multiWeightPhi u * (u i)⁻¹ * (u j)⁻¹ := by
  have hi := prod_erase_eq_mul_inv u hui
  have hj := prod_erase_eq_mul_inv u huj
  have hij_p : (∏ k ∈ (Finset.univ.erase i).erase j, u k) =
      multiWeightPhi u * (u i)⁻¹ * (u j)⁻¹ := by
    have hmul := Finset.mul_prod_erase (Finset.univ.erase i) u
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [hi] at hmul; rw [← hmul]; field_simp [huj]
  rw [multiWeightHessian_offDiag ℓ u hij, hi, hj, hij_p]; ring

private lemma multiWeightPhi_rescale {L : ℕ} (u lam : Fin L → ℝ)
    (hlam_prod : ∏ i : Fin L, lam i = 1) :
    multiWeightPhi (fun i ↦ lam i * u i) = multiWeightPhi u := by
  rw [multiWeightPhi_def, multiWeightPhi_def, Finset.prod_mul_distrib, hlam_prod, one_mul]

/-- AM-GM unique minimization of `∑ i : Fin L, (lam i * u i)⁻¹ ^ 2` along the positive
rescaling orbit (`∀ i, 0 < lam i`, `∏ i, lam i = 1`). -/
theorem multiWeight_invSqSum_min_iff {L : ℕ} {u : Fin L → ℝ} (hu : ∀ i : Fin L, u i ≠ 0)
    {lam : Fin L → ℝ} (hlam_pos : ∀ i : Fin L, 0 < lam i) (hlam_prod : ∏ i : Fin L, lam i = 1) :
    (∀ lam' : Fin L → ℝ, (∀ i : Fin L, 0 < lam' i) → (∏ i : Fin L, lam' i = 1) →
        ∑ i : Fin L, (lam i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2) ↔
      ∀ i j : Fin L, (lam i * u i) ^ 2 = (lam j * u j) ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨fun _ i ↦ Fin.elim0 i, fun _ _ _ _ ↦ le_rfl⟩
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let w : Fin L → ℝ := fun _ ↦ (L : ℝ)⁻¹
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 < w i := fun _ _ ↦ inv_pos.mpr hL_pos
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin L)), w i = 1 := by
    simp [w, mul_inv_cancel₀ hL_ne]
  let M : ℝ := (∏ i : Fin L, (u i)⁻¹ ^ 2) ^ ((L : ℝ)⁻¹)
  have hgeom : ∀ lam' : Fin L → ℝ, (∏ i, lam' i = 1) →
      ∏ i ∈ (Finset.univ : Finset (Fin L)), ((lam' i * u i)⁻¹ ^ 2) ^ w i = M := fun lam' hp ↦ by
    have hprod : ∏ i : Fin L, (lam' i * u i)⁻¹ ^ 2 = ∏ i : Fin L, (u i)⁻¹ ^ 2 := by
      simp_rw [mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow,
        Finset.prod_inv_distrib, hp, inv_one, one_pow, one_mul]
    simpa only [w, hprod] using Real.finsetProd_rpow Finset.univ
      (fun i ↦ (lam' i * u i)⁻¹ ^ 2) (fun _ _ ↦ sq_nonneg _) (L : ℝ)⁻¹
  have hamgm : ∀ lam' : Fin L → ℝ, (∏ i, lam' i = 1) →
      (L : ℝ) * M ≤ ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2 := fun lam' hp ↦ by
    have hle := Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun i ↦ (lam' i * u i)⁻¹ ^ 2) (fun i hi ↦ (hw_pos i hi).le) hw_sum (fun _ _ ↦ sq_nonneg _)
    rw [hgeom lam' hp, show ∑ i : Fin L, w i * (lam' i * u i)⁻¹ ^ 2 =
      (L : ℝ)⁻¹ * ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2 by simp [w, Finset.mul_sum]] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hL_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul] at hmul
  have heq_iff : ∀ lam' : Fin L → ℝ, (∏ i, lam' i = 1) →
      ((L : ℝ) * M = ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2 ↔
        ∀ i j : Fin L, (lam' i * u i) ^ 2 = (lam' j * u j) ^ 2) := fun lam' hp ↦ by
    have hm := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w
      (fun i ↦ (lam' i * u i)⁻¹ ^ 2) hw_pos hw_sum (fun _ _ ↦ sq_nonneg _)
    rw [hgeom lam' hp, show ∑ i : Fin L, w i * (lam' i * u i)⁻¹ ^ 2 =
      (L : ℝ)⁻¹ * ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2 by simp [w, Finset.mul_sum]] at hm
    have hsc : (L : ℝ) * M = ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2 ↔
        M = (L : ℝ)⁻¹ * ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2 :=
      ⟨fun h ↦ by rw [← h, ← mul_assoc, inv_mul_cancel₀ hL_ne, one_mul],
       fun h ↦ by rw [h, ← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul]⟩
    rw [hsc, hm]
    exact ⟨fun h i j ↦ inv_inj.mp (by
      simpa only [inv_pow] using h i (Finset.mem_univ _) j (Finset.mem_univ _)),
      fun h i _ j _ ↦ by rw [inv_pow, inv_pow, h i j]⟩
  refine ⟨fun hmin ↦ ?_, fun hc lam' _ hp' ↦ (heq_iff lam hlam_prod).mpr hc ▸ hamgm lam' hp'⟩
  let R : ℝ := (∏ j : Fin L, |u j|) ^ ((L : ℝ)⁻¹)
  have hP : 0 < ∏ j : Fin L, |u j| := Finset.prod_pos fun j _ ↦ abs_pos.mpr (hu j)
  let lamS : Fin L → ℝ := fun i ↦ |u i|⁻¹ * R
  have hS_pos : ∀ i, 0 < lamS i :=
    fun i ↦ mul_pos (inv_pos.mpr (abs_pos.mpr (hu i))) (Real.rpow_pos_of_pos hP _)
  have hS_prod : ∏ i : Fin L, lamS i = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.rpow_natCast R L, ← Real.rpow_mul hP.le, inv_mul_cancel₀ hL_ne,
      Real.rpow_one, inv_mul_cancel₀ hP.ne']
  have hS_const : ∀ i j : Fin L, (lamS i * u i) ^ 2 = (lamS j * u j) ^ 2 := fun i j ↦ by
    have hsq : ∀ k, (lamS k * u k) ^ 2 = R ^ 2 := fun k ↦ by
      dsimp only [lamS]; rw [mul_pow, mul_pow, inv_pow, ← sq_abs (u k)]
      field_simp [(abs_pos.mpr (hu k)).ne']
    rw [hsq i, hsq j]
  have hsumS := ((heq_iff lamS hS_prod).mpr hS_const).symm
  exact (heq_iff lam hlam_prod).mp
    (le_antisymm (hamgm lam hlam_prod) (hsumS ▸ hmin lamS hS_pos hS_prod))

/-- Proportionality and AM-GM minimization of gradient norm squared and Hessian trace on the
$L$-weight product model along the positive rescaling orbit. -/
theorem multiWeight_gradNormSq_and_hessianTrace_rescale {L : ℕ} (ℓ : ℝ → ℝ)
    {u : Fin L → ℝ} (hu : ∀ i : Fin L, u i ≠ 0)
    {lam : Fin L → ℝ} (hlam_pos : ∀ i : Fin L, 0 < lam i) (hlam_prod : ∏ i : Fin L, lam i = 1) :
    let u' : Fin L → ℝ := fun i ↦ lam i * u i
    ∑ i : Fin L, (multiWeightGrad ℓ u' i) ^ 2 =
        (deriv ℓ (multiWeightPhi u) * multiWeightPhi u) ^ 2 * ∑ i : Fin L, (u' i)⁻¹ ^ 2 ∧
      (multiWeightHessian ℓ u').trace =
        ((multiWeightPhi u) ^ 2 * deriv (deriv ℓ) (multiWeightPhi u)) *
          ∑ i : Fin L, (u' i)⁻¹ ^ 2 ∧
      ((∀ lam' : Fin L → ℝ, (∀ i : Fin L, 0 < lam' i) → (∏ i : Fin L, lam' i = 1) →
          ∑ i : Fin L, (lam i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2) ↔
        ∀ i j : Fin L, (lam i * u i) ^ 2 = (lam j * u j) ^ 2) := by
  intro u'
  have hu' : ∀ i : Fin L, u' i ≠ 0 := fun i ↦ mul_ne_zero (hlam_pos i).ne' (hu i)
  have hphi := multiWeightPhi_rescale u lam hlam_prod
  refine ⟨?_, ?_, multiWeight_invSqSum_min_iff hu hlam_pos hlam_prod⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [multiWeightGrad_eq_of_ne_zero ℓ u' (hu' i), hphi, mul_pow]
  · simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [multiWeightHessian_diag_eq_of_ne_zero ℓ u' (hu' i), hphi]

/-- Explicit `argmin` equivalence (`eq:MinGradNormOrHessianTraceIsMinThetaInvNorm`, gradient norm
squared): minimizing `∑ i, (multiWeightGrad ℓ u' i)^2` over admissible rescalings is equivalent
to minimizing `∑ i, (u' i)⁻¹ ^ 2` when `∀ i, u i ≠ 0` and `deriv ℓ (multiWeightPhi u) ≠ 0`. -/
theorem multiWeight_argmin_gradNormSq_iff_argmin_invNormSq {L : ℕ} {ℓ : ℝ → ℝ}
    {u lam : Fin L → ℝ} (hu : ∀ i : Fin L, u i ≠ 0)
    (hℓ' : deriv ℓ (multiWeightPhi u) ≠ 0)
    (hlam_pos : ∀ i : Fin L, 0 < lam i) (hlam_prod : ∏ i : Fin L, lam i = 1) :
    (∀ lam' : Fin L → ℝ, (∀ i : Fin L, 0 < lam' i) → (∏ i : Fin L, lam' i = 1) →
        ∑ i : Fin L, (multiWeightGrad ℓ (fun i ↦ lam i * u i) i) ^ 2 ≤
          ∑ i : Fin L, (multiWeightGrad ℓ (fun i ↦ lam' i * u i) i) ^ 2) ↔
      (∀ lam' : Fin L → ℝ, (∀ i : Fin L, 0 < lam' i) → (∏ i : Fin L, lam' i = 1) →
        ∑ i : Fin L, (lam i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2) := by
  have hphi_ne : multiWeightPhi u ≠ 0 :=
    multiWeightPhi_def u ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i
  have hc : 0 < (deriv ℓ (multiWeightPhi u) * multiWeightPhi u) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hℓ' hphi_ne)
  exact forall₃_congr fun lam' hpos' hprod' ↦ by
    rw [(multiWeight_gradNormSq_and_hessianTrace_rescale ℓ hu hlam_pos hlam_prod).1,
      (multiWeight_gradNormSq_and_hessianTrace_rescale ℓ hu hpos' hprod').1,
      mul_le_mul_iff_right₀ hc]

/-- Explicit `argmin` equivalence (`eq:MinGradNormOrHessianTraceIsMinThetaInvNorm`, Hessian trace):
minimizing `(multiWeightHessian ℓ u').trace` over admissible rescalings is equivalent to minimizing
`∑ i, (u' i)⁻¹ ^ 2` when `∀ i, u i ≠ 0` and `0 < deriv (deriv ℓ) (multiWeightPhi u)`. -/
theorem multiWeight_argmin_hessianTrace_iff_argmin_invNormSq {L : ℕ} {ℓ : ℝ → ℝ}
    {u lam : Fin L → ℝ} (hu : ∀ i : Fin L, u i ≠ 0)
    (hℓ'' : 0 < deriv (deriv ℓ) (multiWeightPhi u))
    (hlam_pos : ∀ i : Fin L, 0 < lam i) (hlam_prod : ∏ i : Fin L, lam i = 1) :
    (∀ lam' : Fin L → ℝ, (∀ i : Fin L, 0 < lam' i) → (∏ i : Fin L, lam' i = 1) →
        (multiWeightHessian ℓ (fun i ↦ lam i * u i)).trace ≤
          (multiWeightHessian ℓ (fun i ↦ lam' i * u i)).trace) ↔
      (∀ lam' : Fin L → ℝ, (∀ i : Fin L, 0 < lam' i) → (∏ i : Fin L, lam' i = 1) →
        ∑ i : Fin L, (lam i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin L, (lam' i * u i)⁻¹ ^ 2) := by
  have hphi_ne : multiWeightPhi u ≠ 0 :=
    multiWeightPhi_def u ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i
  have hc : 0 < (multiWeightPhi u) ^ 2 * deriv (deriv ℓ) (multiWeightPhi u) :=
    mul_pos (sq_pos_of_ne_zero hphi_ne) hℓ''
  exact forall₃_congr fun lam' hpos' hprod' ↦ by
    rw [(multiWeight_gradNormSq_and_hessianTrace_rescale ℓ hu hlam_pos hlam_prod).2.1,
      (multiWeight_gradNormSq_and_hessianTrace_rescale ℓ hu hpos' hprod').2.1,
      mul_le_mul_iff_right₀ hc]

end MultiWeightModel

/-! ### 3. Sharpness counterexamples for Appendix C boundary regimes -/

section Counterexamples

private lemma deriv_neg_half_sq : deriv (fun z : ℝ ↦ -(z ^ 2) / 2) = fun z ↦ -z := by
  ext z
  have h : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-(2 * z) / 2) z :=
    ((by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z).neg).div_const 2
  rw [h.deriv]; ring

private lemma deriv_deriv_neg_half_sq (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ -(t ^ 2) / 2)) z = -1 := by
  rw [deriv_neg_half_sq]; exact (hasDerivAt_id z).neg.deriv

private lemma deriv_half_sub_one_sq : deriv (fun z : ℝ ↦ (z - 1) ^ 2 / 2) = fun z ↦ z - 1 := by
  ext z
  have h : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 2) ((2 : ℝ) * (z - 1) ^ (2 - 1) * 1 / 2) z :=
    (((hasDerivAt_id z).sub_const 1).pow 2).div_const 2
  rw [h.deriv]; ring

private lemma deriv_deriv_half_sub_one_sq (z : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (t - 1) ^ 2 / 2)) z = 1 := by
  rw [deriv_half_sub_one_sq]; exact ((hasDerivAt_id z).sub_const 1).deriv

/-- Counterexample showing `eq:MinGradNormIsMinThetaNorm` requires coordinate-swap invariance of
the norm: `N w = |w 0| + 2 * |w 1|` is a genuine norm on `Fin 2 → ℝ`, `deriv id (1 * 1) = 1 ≠ 0`,
and `lam = Real.sqrt 2` minimizes `N ![lam' * 1, lam'⁻¹ * 1]` over `lam' > 0` without minimizing
`N (twoWeightGrad id (lam' * 1) (lam'⁻¹ * 1))`. -/
theorem counterexample_twoWeight_asymmetric_norm :
    let N : (Fin 2 → ℝ) → ℝ := fun w ↦ |w 0| + 2 * |w 1|
    (∀ w, 0 ≤ N w) ∧
    (∀ c w, N (c • w) = |c| * N w) ∧
    (∀ w₁ w₂, N (w₁ + w₂) ≤ N w₁ + N w₂) ∧
    (∀ w, N w = 0 ↔ w = 0) ∧
    deriv (id : ℝ → ℝ) (1 * 1) ≠ 0 ∧
    (0 < Real.sqrt 2) ∧
    (∀ lam' : ℝ, 0 < lam' →
      N ![Real.sqrt 2 * 1, (Real.sqrt 2)⁻¹ * 1] ≤ N ![lam' * 1, lam'⁻¹ * 1]) ∧
    ¬ (∀ lam' : ℝ, 0 < lam' →
      N (twoWeightGrad id (Real.sqrt 2 * 1) ((Real.sqrt 2)⁻¹ * 1)) ≤
        N (twoWeightGrad id (lam' * 1) (lam'⁻¹ * 1))) := by
  intro N
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_sqrt2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp [hsqrt2_pos.ne']; linarith [hsqrt2_sq]
  have hN_nonneg : ∀ w, 0 ≤ N w := fun w ↦ by dsimp [N]; positivity
  have hN_hom : ∀ c w, N (c • w) = |c| * N w := fun c w ↦ by
    dsimp [N, Pi.smul_apply]; rw [abs_mul, abs_mul]; ring
  have hN_tri : ∀ w₁ w₂, N (w₁ + w₂) ≤ N w₁ + N w₂ := fun w₁ w₂ ↦ by
    dsimp [N, Pi.add_apply]; linarith [abs_add_le (w₁ 0) (w₂ 0), abs_add_le (w₁ 1) (w₂ 1)]
  have hN_zero : ∀ w, N w = 0 ↔ w = 0 := fun w ↦
    ⟨fun h ↦ by
      dsimp [N] at h
      ext i; fin_cases i
      · change w 0 = 0
        exact abs_eq_zero.mp (by linarith [abs_nonneg (w 0), abs_nonneg (w 1)])
      · change w 1 = 0
        exact abs_eq_zero.mp (by linarith [abs_nonneg (w 0), abs_nonneg (w 1)]),
     fun h ↦ by subst h; simp [N]⟩
  refine ⟨hN_nonneg, hN_hom, hN_tri, hN_zero, by simp, hsqrt2_pos, ?_, ?_⟩
  · intro lam' hlam'
    have h1 : N ![Real.sqrt 2 * 1, (Real.sqrt 2)⁻¹ * 1] = 2 * Real.sqrt 2 := by
      dsimp [N]; simp only [mul_one, abs_of_pos hsqrt2_pos,
        abs_of_pos (inv_pos.mpr hsqrt2_pos)]; linarith
    have h2 : N ![lam' * 1, lam'⁻¹ * 1] = lam' + 2 * lam'⁻¹ := by
      dsimp [N]; simp only [mul_one, abs_of_pos hlam', abs_of_pos (inv_pos.mpr hlam')]
    rw [h1, h2]
    have hdiff : (lam' + 2 * lam'⁻¹ - 2 * Real.sqrt 2) * lam' = (lam' - Real.sqrt 2) ^ 2 := by
      field_simp [hlam'.ne']; linarith
    nlinarith [sq_nonneg (lam' - Real.sqrt 2)]
  · intro hmin
    have hle := hmin 1 one_pos
    have hL : N (twoWeightGrad id (Real.sqrt 2 * 1) ((Real.sqrt 2)⁻¹ * 1)) =
        (Real.sqrt 2)⁻¹ + 2 * Real.sqrt 2 := by
      dsimp [N]; simp only [twoWeightGrad_zero, twoWeightGrad_one, deriv_id, one_mul, mul_one,
        abs_of_pos hsqrt2_pos, abs_of_pos (inv_pos.mpr hsqrt2_pos)]
    have hR : N (twoWeightGrad id (1 * 1) ((1 : ℝ)⁻¹ * 1)) = 3 := by
      dsimp [N]; simp only [twoWeightGrad_zero, twoWeightGrad_one, deriv_id, one_mul, inv_one,
        abs_one]; norm_num
    rw [hL, hR] at hle
    have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by linarith
    rw [hinv] at hle; nlinarith

/-- Counterexample showing `eq:MinGradNormIsMinThetaNorm` fails when `deriv ℓ (u * v) = 0`. -/
theorem counterexample_twoWeight_zero_deriv :
    let ℓ : ℝ → ℝ := fun _ ↦ 0
    (∀ lam' : ℝ, 0 < lam' →
      ∑ i : Fin 2, (twoWeightGrad ℓ (2 * 1) ((2 : ℝ)⁻¹ * 1) i) ^ 2 ≤
        ∑ i : Fin 2, (twoWeightGrad ℓ (lam' * 1) (lam'⁻¹ * 1) i) ^ 2) ∧
    ¬ (∀ lam' : ℝ, 0 < lam' →
      ((2 : ℝ) * 1) ^ 2 + ((2 : ℝ)⁻¹ * 1) ^ 2 ≤ (lam' * 1) ^ 2 + (lam'⁻¹ * 1) ^ 2) := by
  intro ℓ
  exact ⟨fun _ _ ↦ by simp [ℓ, twoWeightGrad_def], fun hmin ↦ by
    have := hmin 1 one_pos; norm_num at this⟩

/-- Counterexample showing `eq:MinHessianTraceIsMinThetaNorm` fails when
`deriv (deriv ℓ) (u * v) ≤ 0`. -/
theorem counterexample_twoWeight_nonpos_second_deriv :
    let ℓ : ℝ → ℝ := fun z ↦ -(z ^ 2) / 2
    deriv (deriv ℓ) (1 * 1) < 0 ∧
    (∀ lam' : ℝ, 0 < lam' →
      ((1 : ℝ) * 1) ^ 2 + ((1 : ℝ)⁻¹ * 1) ^ 2 ≤ (lam' * 1) ^ 2 + (lam'⁻¹ * 1) ^ 2) ∧
    ¬ (∀ lam' : ℝ, 0 < lam' →
      (twoWeightHessian ℓ (1 * 1) ((1 : ℝ)⁻¹ * 1)).trace ≤
        (twoWeightHessian ℓ (lam' * 1) (lam'⁻¹ * 1)).trace) := by
  intro ℓ
  have hℓ'' : deriv (deriv ℓ) (1 * 1) = -1 := deriv_deriv_neg_half_sq (1 * 1)
  refine ⟨by linarith, (twoWeightSumSq_min_iff one_ne_zero one_ne_zero one_pos).mpr (by norm_num),
    fun hmin ↦ ?_⟩
  have hle := hmin 2 (by norm_num)
  rw [twoWeightHessian_trace_rescale ℓ 1 1 one_ne_zero,
    twoWeightHessian_trace_rescale ℓ 1 1 (by norm_num), hℓ''] at hle
  norm_num at hle

/-- Counterexample showing `eq:MinCondOrOpNormIsMinThetaNorm` fails when
`deriv (deriv ℓ) (u * v) = 0` (even with `a ≥ 0` and `det ≠ 0`). -/
theorem counterexample_twoWeight_zero_second_deriv_opNorm_and_cond :
    deriv (deriv (id : ℝ → ℝ)) (1 * 1) = 0 ∧
    deriv (id : ℝ → ℝ) (1 * 1) ≠ 0 ∧
    (∀ lam' : ℝ, 0 < lam' →
      ‖(twoWeightHessian id (lam' * 1) (lam'⁻¹ * 1)).toEuclideanLin.toContinuousLinearMap‖ = 1) ∧
    (∀ lam' : ℝ, 0 < lam' →
      (twoWeightHessian id (lam' * 1) (lam'⁻¹ * 1)).l2CondNumber = 1) ∧
    (∀ lam' : ℝ, 0 < lam' →
      ‖(twoWeightHessian id (2 * 1) ((2 : ℝ)⁻¹ * 1)).toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖(twoWeightHessian id (lam' * 1) (lam'⁻¹ * 1)).toEuclideanLin.toContinuousLinearMap‖) ∧
    (∀ lam' : ℝ, 0 < lam' →
      (twoWeightHessian id (2 * 1) ((2 : ℝ)⁻¹ * 1)).l2CondNumber ≤
        (twoWeightHessian id (lam' * 1) (lam'⁻¹ * 1)).l2CondNumber) ∧
    ¬ (∀ lam' : ℝ, 0 < lam' →
      ((2 : ℝ) * 1) ^ 2 + ((2 : ℝ)⁻¹ * 1) ^ 2 ≤ (lam' * 1) ^ 2 + (lam'⁻¹ * 1) ^ 2) := by
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun z ↦ deriv_id z
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (1 * 1) = 0 := by rw [hd1]; exact deriv_const (1 * 1) 1
  have htr : ∀ t : ℝ, 0 < t → (twoWeightHessian id (t * 1) (t⁻¹ * 1)).trace = 0 := fun t ht ↦ by
    rw [twoWeightHessian_trace_rescale id 1 1 ht.ne', hd2, zero_mul]
  have hdet : ∀ t : ℝ, 0 < t → (twoWeightHessian id (t * 1) (t⁻¹ * 1)).det = -1 := fun t ht ↦ by
    rw [twoWeightHessian_det_rescale id 1 1 ht.ne', hd2, deriv_id]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hop : ∀ t : ℝ, 0 < t →
      ‖(twoWeightHessian id (t * 1) (t⁻¹ * 1)).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    intro t ht
    rw [twoWeightHessian_opNorm_eq (by rw [htr t ht]), twoWeightEigMax_def, htr t ht, hdet t ht,
      show (0 : ℝ) ^ 2 - 4 * -1 = 4 by norm_num, hsqrt4]
    norm_num
  have hcond : ∀ t : ℝ, 0 < t → (twoWeightHessian id (t * 1) (t⁻¹ * 1)).l2CondNumber = 1 := by
    intro t ht
    rw [twoWeightHessian_l2CondNumber_eq_twoWeightCond (by rw [htr t ht])
      (by rw [hdet t ht]; norm_num),
      twoWeightCond_def, twoWeightEigMax_def, twoWeightEigMin_def, htr t ht, hdet t ht,
      show (0 : ℝ) ^ 2 - 4 * -1 = 4 by norm_num, hsqrt4]
    norm_num
  refine ⟨hd2, by simp, hop, hcond,
    fun t ht ↦ by rw [hop 2 (by norm_num), hop t ht],
    fun t ht ↦ by rw [hcond 2 (by norm_num), hcond t ht],
    fun hmin ↦ by have := hmin 1 one_pos; norm_num at this⟩

/-- Counterexample showing `eq:MinCondOrOpNormIsMinThetaNorm` for the condition number requires
nonsingularity `det(∇² L₂) ≠ 0`: for `ℓ(z) = (z - 1)^2 / 2` and `u = v = 1`, `0 < ℓ''(1)`, yet
`det = 0`, `twoWeightEigMin = 0`, and `l2CondNumber = 0` for all `lam' > 0`. -/
theorem counterexample_twoWeight_singular_hessian_cond :
    let ℓ : ℝ → ℝ := fun z ↦ (z - 1) ^ 2 / 2
    0 < deriv (deriv ℓ) (1 * 1) ∧
    (∀ lam' : ℝ, 0 < lam' → (twoWeightHessian ℓ (lam' * 1) (lam'⁻¹ * 1)).det = 0) ∧
    (∀ lam' : ℝ, 0 < lam' → twoWeightEigMin ℓ (lam' * 1) (lam'⁻¹ * 1) = 0) ∧
    (∀ lam' : ℝ, 0 < lam' → (twoWeightHessian ℓ (lam' * 1) (lam'⁻¹ * 1)).l2CondNumber = 0) ∧
    (∀ lam' : ℝ, 0 < lam' →
      (twoWeightHessian ℓ (2 * 1) ((2 : ℝ)⁻¹ * 1)).l2CondNumber ≤
        (twoWeightHessian ℓ (lam' * 1) (lam'⁻¹ * 1)).l2CondNumber) ∧
    ¬ (∀ lam' : ℝ, 0 < lam' →
      ((2 : ℝ) * 1) ^ 2 + ((2 : ℝ)⁻¹ * 1) ^ 2 ≤ (lam' * 1) ^ 2 + (lam'⁻¹ * 1) ^ 2) := by
  intro ℓ
  have hℓ' : deriv ℓ (1 * 1) = 0 := by
    rw [show deriv ℓ (1 * 1) = (1 * 1 : ℝ) - 1 from congrFun deriv_half_sub_one_sq (1 * 1)]
    norm_num
  have hℓ'' : deriv (deriv ℓ) (1 * 1) = 1 := deriv_deriv_half_sub_one_sq (1 * 1)
  have hdet0 : ∀ t : ℝ, 0 < t → (twoWeightHessian ℓ (t * 1) (t⁻¹ * 1)).det = 0 := fun t ht ↦ by
    rw [twoWeightHessian_det_rescale ℓ 1 1 ht.ne', hℓ']; ring
  have htr_nn : ∀ t : ℝ, 0 < t → 0 ≤ (twoWeightHessian ℓ (t * 1) (t⁻¹ * 1)).trace := fun t ht ↦ by
    rw [twoWeightHessian_trace_rescale ℓ 1 1 ht.ne', hℓ'']; positivity
  have hmin0 : ∀ t : ℝ, 0 < t → twoWeightEigMin ℓ (t * 1) (t⁻¹ * 1) = 0 := fun t ht ↦ by
    rw [twoWeightEigMin_def, hdet0 t ht, mul_zero, sub_zero, Real.sqrt_sq (htr_nn t ht),
      sub_self, zero_div]
  have hcond0 : ∀ t : ℝ, 0 < t → (twoWeightHessian ℓ (t * 1) (t⁻¹ * 1)).l2CondNumber = 0 :=
    fun t ht ↦ Matrix.l2CondNumber_eq_zero_of_det_eq_zero (hdet0 t ht)
  refine ⟨by linarith, hdet0, hmin0, hcond0,
    fun t ht ↦ by rw [hcond0 2 (by norm_num), hcond0 t ht],
    fun hmin ↦ by have := hmin 1 one_pos; norm_num at this⟩

/-- Counterexamples showing `eq:MinGradNormOrHessianTraceIsMinThetaInvNorm` fails on `L = 2`,
`u = ![1, 1]` for `ℓ = 0` (`ℓ' = 0`), for `ℓ(z) = -(z^2)/2` (`ℓ'' < 0`), and for the asymmetric
norm `N w = |w 0| + 2 * |w 1|` with `ℓ = id`. -/
theorem counterexample_multiWeight_edge_cases :
    let u : Fin 2 → ℝ := ![1, 1]
    let ℓ₀ : ℝ → ℝ := fun _ ↦ 0
    let ℓneg : ℝ → ℝ := fun z ↦ -(z ^ 2) / 2
    let N : (Fin 2 → ℝ) → ℝ := fun w ↦ |w 0| + 2 * |w 1|
    let lam2 : Fin 2 → ℝ := ![2, (2 : ℝ)⁻¹]
    let lam1 : Fin 2 → ℝ := ![1, 1]
    ((∀ i : Fin 2, 0 < lam2 i) ∧ (∏ i : Fin 2, lam2 i = 1) ∧
      (∀ lam' : Fin 2 → ℝ, (∀ i, 0 < lam' i) → (∏ i, lam' i = 1) →
        ∑ i : Fin 2, (multiWeightGrad ℓ₀ (fun i ↦ lam2 i * u i) i) ^ 2 ≤
          ∑ i : Fin 2, (multiWeightGrad ℓ₀ (fun i ↦ lam' i * u i) i) ^ 2) ∧
      ¬ (∀ lam' : Fin 2 → ℝ, (∀ i, 0 < lam' i) → (∏ i, lam' i = 1) →
        ∑ i : Fin 2, (lam2 i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin 2, (lam' i * u i)⁻¹ ^ 2)) ∧
    ((∀ i : Fin 2, 0 < lam1 i) ∧ (∏ i : Fin 2, lam1 i = 1) ∧
      (∀ lam' : Fin 2 → ℝ, (∀ i, 0 < lam' i) → (∏ i, lam' i = 1) →
        ∑ i : Fin 2, (lam1 i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin 2, (lam' i * u i)⁻¹ ^ 2) ∧
      ¬ (∀ lam' : Fin 2 → ℝ, (∀ i, 0 < lam' i) → (∏ i, lam' i = 1) →
        (multiWeightHessian ℓneg (fun i ↦ lam1 i * u i)).trace ≤
          (multiWeightHessian ℓneg (fun i ↦ lam' i * u i)).trace)) ∧
    (¬ (∀ lam' : Fin 2 → ℝ, (∀ i, 0 < lam' i) → (∏ i, lam' i = 1) →
      N (multiWeightGrad id (fun i ↦ lam1 i * u i)) ≤
        N (multiWeightGrad id (fun i ↦ lam' i * u i)))) := by
  intro u ℓ₀ ℓneg N lam2 lam1
  have hu : ∀ i : Fin 2, u i ≠ 0 := fun i ↦ by fin_cases i <;> simp [u]
  have hphi_u : multiWeightPhi u = 1 := by simp [multiWeightPhi_def, Fin.prod_univ_two, u]
  have hlam2_pos : ∀ i : Fin 2, 0 < lam2 i := fun i ↦ by fin_cases i <;> norm_num [lam2]
  have hlam2_prod : ∏ i : Fin 2, lam2 i = 1 := by simp [Fin.prod_univ_two, lam2]
  have hlam1_pos : ∀ i : Fin 2, 0 < lam1 i := fun i ↦ by fin_cases i <;> norm_num [lam1]
  have hlam1_prod : ∏ i : Fin 2, lam1 i = 1 := by simp [Fin.prod_univ_two, lam1]
  have hlam1_min : ∀ lam' : Fin 2 → ℝ, (∀ i, 0 < lam' i) → (∏ i, lam' i = 1) →
      ∑ i : Fin 2, (lam1 i * u i)⁻¹ ^ 2 ≤ ∑ i : Fin 2, (lam' i * u i)⁻¹ ^ 2 :=
    (multiWeight_invSqSum_min_iff hu hlam1_pos hlam1_prod).mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [lam1, u]
  refine ⟨⟨hlam2_pos, hlam2_prod, fun _ _ _ ↦ by simp [ℓ₀, multiWeightGrad_def], ?_⟩,
    ⟨hlam1_pos, hlam1_prod, hlam1_min, ?_⟩, ?_⟩
  · intro hmin
    have hle := hmin lam1 hlam1_pos hlam1_prod
    simp only [Fin.sum_univ_two, lam2, lam1, u, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  · intro hmin
    have hle := hmin lam2 hlam2_pos hlam2_prod
    rw [(multiWeight_gradNormSq_and_hessianTrace_rescale ℓneg hu hlam1_pos hlam1_prod).2.1,
      (multiWeight_gradNormSq_and_hessianTrace_rescale ℓneg hu hlam2_pos hlam2_prod).2.1,
      hphi_u, deriv_deriv_neg_half_sq 1] at hle
    simp only [Fin.sum_univ_two, lam1, lam2, u, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  · intro hmin
    let lamS : Fin 2 → ℝ := ![(Real.sqrt 2)⁻¹, Real.sqrt 2]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hinv_sqrt2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      field_simp [hsqrt2_pos.ne']; linarith [hsqrt2_sq]
    have hS_pos : ∀ i : Fin 2, 0 < lamS i := fun i ↦ by
      fin_cases i
      · simp only [lamS]; exact inv_pos.mpr hsqrt2_pos
      · simp only [lamS]; exact hsqrt2_pos
    have hS_prod : ∏ i : Fin 2, lamS i = 1 := by
      rw [Fin.prod_univ_two]
      simp only [lamS, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact inv_mul_cancel₀ hsqrt2_pos.ne'
    have hgrad1 : ∀ i : Fin 2, multiWeightGrad id (fun j ↦ lam1 j * u j) i = 1 := fun i ↦ by
      rw [multiWeightGrad_eq_of_ne_zero id _ (mul_ne_zero (hlam1_pos i).ne' (hu i)),
        multiWeightPhi_rescale u lam1 hlam1_prod, hphi_u, deriv_id]
      fin_cases i <;> simp [lam1, u]
    have hgradS : ∀ i : Fin 2, multiWeightGrad id (fun j ↦ lamS j * u j) i = (lamS i)⁻¹ :=
      fun i ↦ by
        rw [multiWeightGrad_eq_of_ne_zero id _ (mul_ne_zero (hS_pos i).ne' (hu i)),
          multiWeightPhi_rescale u lamS hS_prod, hphi_u, deriv_id]
        fin_cases i <;> simp [lamS, u]
    have hle := hmin lamS hS_pos hS_prod
    have hL : N (multiWeightGrad id (fun i ↦ lam1 i * u i)) = 3 := by
      dsimp [N]; rw [hgrad1 0, hgrad1 1]; norm_num
    have hR : N (multiWeightGrad id (fun i ↦ lamS i * u i)) = 2 * Real.sqrt 2 := by
      dsimp [N]; rw [hgradS 0, hgradS 1]
      simp only [lamS, Matrix.cons_val_zero, Matrix.cons_val_one, inv_inv,
        abs_of_pos hsqrt2_pos, abs_of_pos (inv_pos.mpr hsqrt2_pos)]
      linarith
    rw [hL, hR] at hle; nlinarith

end Counterexamples

end

end Papers.arxiv_2602_19799
