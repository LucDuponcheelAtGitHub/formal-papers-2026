module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2603_18772.HarmonicStates

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Linearized Equations and Spectra at Harmonic States

Formalization of Section 6 (`\label{sstab}`, `\eqref{J2}`–`\eqref{lam14}`) of Komech and
Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: mixed states*
(`arXiv:2603.18772`), establishing Fréchet differentiability of the averaged vector field, exact
characteristic polynomials on both harmonic branches $Z^r_1$ and $Z^r_2$, linear stability iff
$\mathbf{S}_3 > 0$, the missing factor `1/2` in §6, and the spectral coalescence / Jordan-block
witness at $\mathbf{S}_3 = \gamma_1^2 / (4 b \varkappa_1)$.

## Main declarations

- `phaseToVec5`, `avgJacobianMat`, `avgFieldFDeriv`, `hasFDerivAt_avgField`, `contDiff_avgField`:
  Fréchet differentiability, $C^\infty$ regularity, and $5 \times 5$ Jacobian matrix
  $J(\mathbf{M}, \mathbf{S})$ of `avgField P A0`.
- `charpoly_two_smul_avgJacobianMat_branchOne`,
  `charpoly_two_smul_avgJacobianMat_branchOne_map_complex`,
  `charpoly_two_smul_avgJacobianMat_branchTwo`, `charpoly_avgJacobianMat_branchTwo`,
  `charpoly_smul_avgJacobianMat_branchTwo`: exact characteristic polynomials and complex
  factorizations on $Z^r_1$ and $Z^r_2$ (`\eqref{J2}`–`\eqref{eig2}`).
- `lam2JPlus`, `lam2JMinus`, `lamJPlus`, `lamJMinus`,
  `charpoly_two_smul_avgJacobianMat_branchTwo_map_complex`,
  `charpoly_smul_avgJacobianMat_branchTwo_map_complex`, `re_lam2J_neg_iff`,
  `re_p_mul_lamJ_neg_iff`: eigenvalue branches and linear stability criterion `\eqref{lam14}`.
- `eigenvalue_missing_half_counterexample`, `eigenvalue_coalescence_witness`: disproof of the
  missing factor `1/2` in §6 and the Jordan-block coalescence witness for §7.

## Source correspondence

- §6 (`\label{sstab}`, `\eqref{J2}`–`\eqref{lam14}`): `avgJacobianMat`, `avgFieldFDeriv`,
  `hasFDerivAt_avgField`, `charpoly_two_smul_avgJacobianMat_branchOne`,
  `charpoly_two_smul_avgJacobianMat_branchTwo`, `charpoly_smul_avgJacobianMat_branchTwo`,
  `lam2JPlus`, `lam2JMinus`, `re_lam2J_neg_iff`, `re_p_mul_lamJ_neg_iff`.

## Formalization Notes

- §6 (lines 1396–1403): the eigenvalues of the linearized averaged system `\eqref{aveq}` at $Z^r_2$
  are $p\lambda_k/2$ rather than $p\lambda_k$ (`eigenvalue_missing_half_counterexample`).
- §7 (line 1472, spectral witness): at $S_3 = \gamma_1^2 / (4 b \varkappa_1)$, the nonzero
  eigenvalues coalesce with geometric multiplicity strictly smaller than algebraic multiplicity
  (`eigenvalue_coalescence_witness`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped ComplexOrder Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

/-! ### 1. Jacobian, Characteristic Polynomials, and Eigenvalues (Section 6) -/

section LinearizedSpectra

/-- Continuous $\mathbb{R}$-linear equivalence between $\mathbb{C} \times \mathbb{R}^3$ and
`Fin 5 → ℝ` sending `(M, S)` to `(M.re, M.im, S 0, S 1, S 2)`. -/
noncomputable def phaseToVec5 : (ℂ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (Fin 5 → ℝ) :=
  { toFun := fun X ↦ ![X.1.re, X.1.im, X.2 0, X.2 1, X.2 2]
    invFun := fun v ↦ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I, WithLp.toLp 2 ![v 2, v 3, v 4])
    map_add' := fun X Y ↦ funext fun i ↦ by fin_cases i <;> simp
    map_smul' := fun r X ↦ funext fun i ↦ by fin_cases i <;> simp
    left_inv := fun X ↦ Prod.ext (Complex.ext (by simp) (by simp))
      (PiLp.ext fun i ↦ by fin_cases i <;> rfl)
    right_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> simp
    continuous_toFun := by
      refine continuous_pi fun i ↦ ?_
      have hc (k : Fin 3) : Continuous fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.2 k :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
      fin_cases i
      · exact Complex.continuous_re.comp continuous_fst
      · exact Complex.continuous_im.comp continuous_fst
      · exact hc 0
      · exact hc 1
      · exact hc 2
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
          ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
      · refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_apply 2
        · exact continuous_apply 3
        · exact continuous_apply 4 }

@[simp, grind =] lemma phaseToVec5_apply_zero (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseToVec5 X 0 = X.1.re := rfl
@[simp, grind =] lemma phaseToVec5_apply_one (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseToVec5 X 1 = X.1.im := rfl
@[simp, grind =] lemma phaseToVec5_apply_two (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseToVec5 X 2 = X.2 0 := rfl
@[simp, grind =] lemma phaseToVec5_apply_three (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseToVec5 X 3 = X.2 1 := rfl
@[simp, grind =] lemma phaseToVec5_apply_four (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseToVec5 X 4 = X.2 2 := rfl

/-- Explicit $5 \times 5$ Jacobian matrix $J(\mathbf{M}, \mathbf{S})$ of `avgField P A0`
(Section 6). -/
noncomputable def avgJacobianMat (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • Matrix.of
    ![![-P.gamma1, 0, P.kappa1, 0, 0],
      ![0, -P.gamma1, 0, P.kappa1, 0],
      ![-P.bParam * S 2, 0, 0, 0, -P.bParam * (M.re + A0.re)],
      ![0, -P.bParam * S 2, 0, 0, -P.bParam * (M.im + A0.im)],
      ![P.bParam * S 0, P.bParam * S 1, P.bParam * (M.re + A0.re), P.bParam * (M.im + A0.im), 0]]

lemma avgJacobianMat_def (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    avgJacobianMat P A0 M S = (1 / 2 : ℝ) • Matrix.of
      ![![-P.gamma1, 0, P.kappa1, 0, 0],
        ![0, -P.gamma1, 0, P.kappa1, 0],
        ![-P.bParam * S 2, 0, 0, 0, -P.bParam * (M.re + A0.re)],
        ![0, -P.bParam * S 2, 0, 0, -P.bParam * (M.im + A0.im)],
        ![P.bParam * S 0, P.bParam * S 1, P.bParam * (M.re + A0.re),
          P.bParam * (M.im + A0.im), 0]] := rfl

/-- Explicit Fréchet derivative continuous linear map of `avgField P A0` at `(M, S)`. -/
noncomputable def avgFieldFDeriv (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    (ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  (phaseToVec5.symm.toContinuousLinearMap.comp
    ((Matrix.toLin' (avgJacobianMat P A0 M S)).toContinuousLinearMap)).comp
      phaseToVec5.toContinuousLinearMap

lemma phaseToVec5_comp_avgFieldFDeriv (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) (dX : ℂ × EuclideanSpace ℝ (Fin 3)) :
    phaseToVec5 (avgFieldFDeriv P A0 M S dX) = avgJacobianMat P A0 M S *ᵥ phaseToVec5 dX := by
  simp [avgFieldFDeriv]

private noncomputable def coordRe : (ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3)))
private noncomputable def coordIm : (ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3)))
private noncomputable def coordS (k : Fin 3) : (ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3)))

/-- `avgField P A0` is Fréchet differentiable everywhere with derivative `avgFieldFDeriv`. -/
theorem hasFDerivAt_avgField (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (avgField P A0) (avgFieldFDeriv P A0 M S) (M, S) := by
  have hm_re : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.1.re) coordRe (M, S) :=
    coordRe.hasFDerivAt
  have hm_im : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.1.im) coordIm (M, S) :=
    coordIm.hasFDerivAt
  have hs (k : Fin 3) :
      HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.2 k) (coordS k) (M, S) :=
    (coordS k).hasFDerivAt
  have hm1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.1.re + A0.re) coordRe (M, S) :=
    hm_re.add_const A0.re
  have hm2 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.1.im + A0.im) coordIm (M, S) :=
    hm_im.add_const A0.im
  have h0 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).1.re)
      ((-P.gamma1 / 2) • coordRe + (P.kappa1 / 2) • coordS 0) (M, S) := by
    have hc := (hm_re.const_mul (-(P.gamma1 / 2))).add ((hs 0).const_mul (P.kappa1 / 2))
    have hc1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).1.re)
        (-(P.gamma1 / 2) • coordRe + (P.kappa1 / 2) • coordS 0) (M, S) :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
        simp only [avgField_fst, avgMaxwellField_re]; rfl)
    refine hc1.congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
    simp [coordRe, coordS]; ring
  have h1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).1.im)
      ((-P.gamma1 / 2) • coordIm + (P.kappa1 / 2) • coordS 1) (M, S) := by
    have hc := (hm_im.const_mul (-(P.gamma1 / 2))).add ((hs 1).const_mul (P.kappa1 / 2))
    have hc1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).1.im)
        (-(P.gamma1 / 2) • coordIm + (P.kappa1 / 2) • coordS 1) (M, S) :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
        simp only [avgField_fst, avgMaxwellField_im]; rfl)
    refine hc1.congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
    simp [coordIm, coordS]; ring
  have h2 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).2 0)
      ((-(P.bParam / 2) * S 2) • coordRe + (-(P.bParam / 2) * (M.re + A0.re)) • coordS 2)
      (M, S) := by
    have hc := ((hs 2).mul hm1).const_mul (-(P.bParam / 2))
    have hc1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).2 0) _
        (M, S) :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
        simp only [avgField_snd, avgBlochField_apply_zero]; rfl)
    refine hc1.congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
    simp [coordRe, coordS]; ring
  have h3 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).2 1)
      ((-(P.bParam / 2) * S 2) • coordIm + (-(P.bParam / 2) * (M.im + A0.im)) • coordS 2)
      (M, S) := by
    have hc := ((hs 2).mul hm2).const_mul (-(P.bParam / 2))
    have hc1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).2 1) _
        (M, S) :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
        simp only [avgField_snd, avgBlochField_apply_one]; rfl)
    refine hc1.congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
    simp [coordIm, coordS]; ring
  have h4 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).2 2)
      ((P.bParam / 2 * S 0) • coordRe + (P.bParam / 2 * S 1) • coordIm +
        (P.bParam / 2 * (M.re + A0.re)) • coordS 0 +
        (P.bParam / 2 * (M.im + A0.im)) • coordS 1) (M, S) := by
    have hc := (((hs 0).mul hm1).add ((hs 1).mul hm2)).const_mul (P.bParam / 2)
    have hc1 : HasFDerivAt (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ (avgField P A0 X).2 2) _
        (M, S) :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
        simp only [avgField_snd, avgBlochField_apply_two]; rfl)
    refine hc1.congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
    simp [coordRe, coordIm, coordS]; ring
  let dVec : Fin 5 → ((ℂ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    | 0 => (-P.gamma1 / 2) • coordRe + (P.kappa1 / 2) • coordS 0
    | 1 => (-P.gamma1 / 2) • coordIm + (P.kappa1 / 2) • coordS 1
    | 2 => (-(P.bParam / 2) * S 2) • coordRe + (-(P.bParam / 2) * (M.re + A0.re)) • coordS 2
    | 3 => (-(P.bParam / 2) * S 2) • coordIm + (-(P.bParam / 2) * (M.im + A0.im)) • coordS 2
    | 4 => (P.bParam / 2 * S 0) • coordRe + (P.bParam / 2 * S 1) • coordIm +
        (P.bParam / 2 * (M.re + A0.re)) • coordS 0 +
        (P.bParam / 2 * (M.im + A0.im)) • coordS 1
  have hpi0 : HasFDerivAt (fun X i ↦ phaseToVec5 (avgField P A0 X) i)
      (ContinuousLinearMap.pi dVec) (M, S) := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> assumption
  have hpi : HasFDerivAt (fun X ↦ phaseToVec5 (avgField P A0 X))
      ((Matrix.toLin' (avgJacobianMat P A0 M S)).toContinuousLinearMap.comp
        phaseToVec5.toContinuousLinearMap) (M, S) := by
    refine hpi0.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dX ↦ funext fun i ↦ ?_
    have hmul : ∀ j : Fin 5, ((Matrix.toLin' (avgJacobianMat P A0 M S)).toContinuousLinearMap.comp
          phaseToVec5.toContinuousLinearMap) dX j =
        ∑ k : Fin 5, avgJacobianMat P A0 M S j k * phaseToVec5 dX k := fun j ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [ContinuousLinearMap.pi_apply, hmul]
    fin_cases i <;>
      · dsimp only [dVec]
        simp only [avgJacobianMat_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, add_apply,
          smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', coordRe, coordIm, coordS, Complex.reCLM_apply,
          Complex.imCLM_apply, EuclideanSpace.coe_proj, Fin.sum_univ_five,
          phaseToVec5_apply_zero, phaseToVec5_apply_one, phaseToVec5_apply_two,
          phaseToVec5_apply_three, phaseToVec5_apply_four]
        norm_num [Fin.isValue]
        ring
  have hcomp := phaseToVec5.symm.hasFDerivAt.comp (M, S) hpi
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun X ↦ (phaseToVec5.symm_apply_apply (avgField P A0 X)).symm)

/-- Smoothness (`C^∞`) of `avgField P A0` on $\mathbb{C} \times \mathbb{R}^3$. -/
theorem contDiff_avgField (P : MBEParams) (A0 : ℂ) : ContDiff ℝ ⊤ (avgField P A0) := by
  have hc : ContDiff ℝ ⊤
      (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ phaseToVec5 (avgField P A0 X)) := by
    rw [contDiff_pi]; intro i
    have hre : ContDiff ℝ ⊤ (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.1.re) := coordRe.contDiff
    have him : ContDiff ℝ ⊤ (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.1.im) := coordIm.contDiff
    have hsk (k : Fin 3) : ContDiff ℝ ⊤ (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ X.2 k) :=
      (coordS k).contDiff
    fin_cases i
    · have h : (fun X ↦ phaseToVec5 (avgField P A0 X) 0) =
          fun X ↦ -(P.gamma1 / 2) * X.1.re + (P.kappa1 / 2) * X.2 0 := funext fun X ↦ by
        simp only [phaseToVec5_apply_zero, avgField_fst, avgMaxwellField_re]
      simpa only [Fin.reduceFinMk, h] using
        (contDiff_const.mul hre).add (contDiff_const.mul (hsk 0))
    · have h : (fun X ↦ phaseToVec5 (avgField P A0 X) 1) =
          fun X ↦ -(P.gamma1 / 2) * X.1.im + (P.kappa1 / 2) * X.2 1 := funext fun X ↦ by
        simp only [phaseToVec5_apply_one, avgField_fst, avgMaxwellField_im]
      simpa only [Fin.reduceFinMk, h] using
        (contDiff_const.mul him).add (contDiff_const.mul (hsk 1))
    · change ContDiff ℝ ⊤
        (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ -(P.bParam / 2) * (X.2 2 * (X.1.re + A0.re)))
      exact contDiff_const.mul ((hsk 2).mul (hre.add contDiff_const))
    · change ContDiff ℝ ⊤
        (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦ -(P.bParam / 2) * (X.2 2 * (X.1.im + A0.im)))
      exact contDiff_const.mul ((hsk 2).mul (him.add contDiff_const))
    · change ContDiff ℝ ⊤ (fun X : ℂ × EuclideanSpace ℝ (Fin 3) ↦
        (P.bParam / 2) * (X.2 0 * (X.1.re + A0.re) + X.2 1 * (X.1.im + A0.im)))
      exact contDiff_const.mul
        (((hsk 0).mul (hre.add contDiff_const)).add ((hsk 1).mul (him.add contDiff_const)))
  have hcomp := phaseToVec5.symm.contDiff.comp hc
  have heq : (phaseToVec5.symm ∘ fun X ↦ phaseToVec5 (avgField P A0 X)) = avgField P A0 :=
    funext fun X ↦ phaseToVec5.symm_apply_apply _
  rwa [heq] at hcomp

private lemma two_smul_avgJacobianMat_apply (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (2 : ℝ) • avgJacobianMat P A0 M S = Matrix.of
      ![![-P.gamma1, 0, P.kappa1, 0, 0],
        ![0, -P.gamma1, 0, P.kappa1, 0],
        ![-P.bParam * S 2, 0, 0, 0, -P.bParam * (M.re + A0.re)],
        ![0, -P.bParam * S 2, 0, 0, -P.bParam * (M.im + A0.im)],
        ![P.bParam * S 0, P.bParam * S 1, P.bParam * (M.re + A0.re),
          P.bParam * (M.im + A0.im), 0]] := by
  rw [avgJacobianMat_def, smul_smul]; norm_num

private lemma charpoly_five_block_branchOne {R : Type*} [CommRing R]
    (g1 k1 b1 b2 bS1 bS2 : R) (hperp : bS1 * b1 + bS2 * b2 = 0) :
    (Matrix.of
      ![![-g1, 0, k1, 0, 0],
        ![0, -g1, 0, k1, 0],
        ![0, 0, 0, 0, -b1],
        ![0, 0, 0, 0, -b2],
        ![bS1, bS2, b1, b2, 0]] : Matrix (Fin 5) (Fin 5) R).charpoly =
      (X + C g1) ^ 2 * X * (X ^ 2 + C (b1 ^ 2 + b2 ^ 2)) := by
  let A : Matrix (Fin 5) (Fin 5) R[X] := (Matrix.of
    ![![-g1, 0, k1, 0, 0],
      ![0, -g1, 0, k1, 0],
      ![0, 0, 0, 0, -b1],
      ![0, 0, 0, 0, -b2],
      ![bS1, bS2, b1, b2, 0]]).charmatrix
  change A.det = _
  have hA00 : A 0 0 = X + C g1 := by simp [A, Matrix.charmatrix]
  have hA01 : A 0 1 = 0 := by simp [A, Matrix.charmatrix]
  have hA02 : A 0 2 = -C k1 := by simp [A, Matrix.charmatrix]
  have hA03 : A 0 3 = 0 := by simp [A, Matrix.charmatrix]
  have hA04 : A 0 4 = 0 := by simp [A, Matrix.charmatrix]
  have hdet0 : (A.submatrix Fin.succ (Fin.succAbove 0)).det =
      (X + C g1) * (X ^ 3 + X * C (b1 ^ 2 + b2 ^ 2)) + C k1 * (X * (C bS2 * C b2)) := by
    let N0 : Matrix (Fin 4) (Fin 4) R[X] := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => X + C g1 | 0, 2 => -C k1 | 1, 1 => X | 1, 3 => C b1
      | 2, 2 => X | 2, 3 => C b2 | 3, 0 => -C bS2 | 3, 1 => -C b1
      | 3, 2 => -C b2 | 3, 3 => X | _, _ => 0
    have hM : A.submatrix Fin.succ (Fin.succAbove 0) = N0 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [N0, A, Matrix.charmatrix]
    rw [hM, Matrix.det_fin_four]
    dsimp only [N0, Matrix.of_apply]
    simp only [map_add, map_pow]
    ring
  have hdet2 : (A.submatrix Fin.succ (Fin.succAbove 2)).det =
      -(X + C g1) * (X * (C bS1 * C b1)) := by
    let N2 : Matrix (Fin 4) (Fin 4) R[X] := Matrix.of fun i j ↦ match i, j with
      | 0, 1 => X + C g1 | 0, 2 => -C k1 | 1, 3 => C b1 | 2, 2 => X
      | 2, 3 => C b2 | 3, 0 => -C bS1 | 3, 1 => -C bS2 | 3, 2 => -C b2
      | 3, 3 => X | _, _ => 0
    have hM : A.submatrix Fin.succ (Fin.succAbove 2) = N2 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [N2, A, Matrix.charmatrix, Fin.succAbove]
    rw [hM, Matrix.det_fin_four]
    dsimp only [N2, Matrix.of_apply]
    simp only [zero_mul, mul_zero, add_zero, sub_zero, zero_add, zero_sub]
    ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
    one_mul, neg_one_mul, hA00, hA01, hA02, hA03, hA04, zero_mul, mul_zero, add_zero,
    hdet0, hdet2]
  have hperpC : C bS1 * C b1 + C bS2 * C b2 = 0 := by
    simpa only [map_add, map_mul, map_zero] using congrArg C hperp
  linear_combination (C k1 * (X + C g1) * X) * hperpC

/-- Characteristic polynomial of $2 J(\mathbf{M}, \mathbf{S})$ on $Z^r_1$ (Section 6, Case I). -/
theorem charpoly_two_smul_avgJacobianMat_branchOne {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchOne P A0) :
    ((2 : ℝ) • avgJacobianMat P A0 M S).charpoly =
      (X + C P.gamma1) ^ 2 * X *
        (X ^ 2 + C (P.bParam ^ 2 * ((M.re + A0.re) ^ 2 + (M.im + A0.im) ^ 2))) := by
  rw [mem_harmonicBranchOne_iff, mem_circleHarmonic_iff_dot] at h
  rcases h with ⟨_, hdot, hS0, hS1, hS2⟩
  dsimp only at hdot hS0 hS1 hS2
  have hmat : (2 : ℝ) • avgJacobianMat P A0 M S = Matrix.of
      ![![-P.gamma1, 0, P.kappa1, 0, 0],
        ![0, -P.gamma1, 0, P.kappa1, 0],
        ![0, 0, 0, 0, -(P.bParam * (M.re + A0.re))],
        ![0, 0, 0, 0, -(P.bParam * (M.im + A0.im))],
        ![P.bParam * S 0, P.bParam * S 1, P.bParam * (M.re + A0.re),
          P.bParam * (M.im + A0.im), 0]] := by
    rw [two_smul_avgJacobianMat_apply, hS2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [neg_mul]
  have hperp : (P.bParam * S 0) * (P.bParam * (M.re + A0.re)) +
      (P.bParam * S 1) * (P.bParam * (M.im + A0.im)) = 0 := by
    rw [hS0, hS1]; linear_combination P.bParam ^ 2 * P.alphaR * hdot
  rw [hmat, charpoly_five_block_branchOne _ _ _ _ _ _ hperp]
  congr 1; congr 1; ring_nf

/-- Complex factorization of the characteristic polynomial of $2 J(\mathbf{M}, \mathbf{S})$ on
$Z^r_1$, exhibiting the spectrum $\lambda_{1,2} = -\gamma_1$, $\lambda_3 = 0$, and
$\lambda_{4,5} = \pm i b \|\mathbf{M} + \mathbf{A}^e\|$ (Section 6, Case I). -/
theorem charpoly_two_smul_avgJacobianMat_branchOne_map_complex {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchOne P A0) :
    ((2 : ℝ) • avgJacobianMat P A0 M S).charpoly.map (algebraMap ℝ ℂ) =
      (X - C (-(P.gamma1 : ℂ))) ^ 2 * X *
        (X - C (Complex.I * ((P.bParam * ‖M + A0‖ : ℝ) : ℂ))) *
        (X - C (-Complex.I * ((P.bParam * ‖M + A0‖ : ℝ) : ℂ))) := by
  rw [charpoly_two_smul_avgJacobianMat_branchOne h]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]
  have hnorm : (M.re + A0.re) ^ 2 + (M.im + A0.im) ^ 2 = ‖M + A0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, sq, sq]
  have hquad :
      X ^ 2 + C ((P.bParam ^ 2 * ((M.re + A0.re) ^ 2 + (M.im + A0.im) ^ 2) : ℝ) : ℂ) =
        (X - C (Complex.I * ((P.bParam * ‖M + A0‖ : ℝ) : ℂ))) *
          (X - C (-Complex.I * ((P.bParam * ‖M + A0‖ : ℝ) : ℂ))) := by
    rw [hnorm]
    have hC : ((P.bParam ^ 2 * ‖M + A0‖ ^ 2 : ℝ) : ℂ) =
        (Complex.I * ((P.bParam * ‖M + A0‖ : ℝ) : ℂ)) *
          (-Complex.I * ((P.bParam * ‖M + A0‖ : ℝ) : ℂ)) := by
      push_cast; linear_combination (P.bParam * ‖M + A0‖ : ℂ) ^ 2 * Complex.I_sq
    rw [hC, map_mul]
    simp only [neg_mul, map_neg]
    ring
  change (X + C (P.gamma1 : ℂ)) ^ 2 * X *
      (X ^ 2 + C ((P.bParam ^ 2 * ((M.re + A0.re) ^ 2 + (M.im + A0.im) ^ 2) : ℝ) : ℂ)) = _
  rw [hquad, map_neg, sub_neg_eq_add]
  ring

private def permBranchTwo : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 1, 3, 4]
  invFun := ![0, 2, 1, 3, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def fin2SumFin2Equiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | .inl 0 => 0 | .inl 1 => 1 | .inr 0 => 2 | .inr 1 => 3
  invFun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 0 | 3 => .inr 1
  left_inv x := by rcases x with i | j <;> (first | (fin_cases i <;> rfl) | (fin_cases j <;> rfl))
  right_inv i := by fin_cases i <;> rfl

private def fin4SumFin1Equiv : Fin 4 ⊕ Fin 1 ≃ Fin 5 where
  toFun
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3 | .inr 0 => 4
  invFun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j; rfl
  right_inv i := by fin_cases i <;> rfl

private lemma charpoly_block2_formula {R : Type*} [CommRing R] (c g1 k1 b s3 : R) :
    (Matrix.of ![![-(c * g1), c * k1], ![-(c * b * s3), 0]] : Matrix (Fin 2) (Fin 2) R).charpoly =
      X ^ 2 + C (c * g1) * X + C (c ^ 2 * b * k1 * s3) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num only [Fin.reduceEq, ite_true, ite_false]
  simp only [map_neg, map_mul, map_pow, map_zero, sub_zero]
  ring

private lemma charpoly_scaled_branchTwo_general (c : ℝ) {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchTwo P A0) :
    (c • avgJacobianMat P A0 M S).charpoly =
      X * (X ^ 2 + C ((c / 2) * P.gamma1) * X +
        C ((c / 2) ^ 2 * P.bParam * P.kappa1 * S 2)) ^ 2 := by
  rw [mem_harmonicBranchTwo_iff] at h
  dsimp only at h
  have hm1 : M.re + A0.re = 0 := by simp [h.2.1]
  have hm2 : M.im + A0.im = 0 := by simp [h.2.1]
  let B2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![-((c / 2) * P.gamma1), (c / 2) * P.kappa1], ![-(c / 2 * P.bParam * S 2), 0]]
  let B4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.reindex fin2SumFin2Equiv fin2SumFin2Equiv
    (Matrix.fromBlocks B2 0 0 B2)
  let row5 : Matrix (Fin 1) (Fin 4) ℝ :=
    Matrix.of ![![(c / 2) * P.bParam * S 0, 0, (c / 2) * P.bParam * S 1, 0]]
  let B5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.reindex fin4SumFin1Equiv fin4SumFin1Equiv
    (Matrix.fromBlocks B4 0 row5 0)
  have hre : Matrix.reindex permBranchTwo permBranchTwo (c • avgJacobianMat P A0 M S) = B5 := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, avgJacobianMat_def]
    fin_cases i <;> fin_cases j <;>
      dsimp [permBranchTwo, B5, B4, B2, row5, fin4SumFin1Equiv, fin2SumFin2Equiv] <;>
      simp [hm1, hm2] <;> ring
  have hcp5 : (c • avgJacobianMat P A0 M S).charpoly = B5.charpoly := by
    rw [← Matrix.charpoly_reindex permBranchTwo (c • avgJacobianMat P A0 M S), hre]
  rw [hcp5]
  dsimp only [B5]
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  dsimp only [B4]
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero,
    Fintype.card_fin, pow_one, charpoly_block2_formula (c / 2) P.gamma1 P.kappa1 P.bParam (S 2)]
  ring

/-- Characteristic polynomial `\eqref{J2}`–`\eqref{eig2}` of $2 J(\mathbf{M}, \mathbf{S})$ on
$Z^r_2$ (Section 6, Case II). -/
theorem charpoly_two_smul_avgJacobianMat_branchTwo {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchTwo P A0) :
    ((2 : ℝ) • avgJacobianMat P A0 M S).charpoly =
      X * (X ^ 2 + C P.gamma1 * X + C (P.bParam * P.kappa1 * S 2)) ^ 2 := by
  simpa using charpoly_scaled_branchTwo_general 2 h

/-- Characteristic polynomial of $J(\mathbf{M}, \mathbf{S})$ on $Z^r_2$ (Section 6, Case II). -/
theorem charpoly_avgJacobianMat_branchTwo {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchTwo P A0) :
    (avgJacobianMat P A0 M S).charpoly =
      X * (X ^ 2 + C (P.gamma1 / 2) * X + C (P.bParam * P.kappa1 * S 2 / 4)) ^ 2 := by
  have h1 := charpoly_scaled_branchTwo_general 1 h
  rw [one_smul] at h1
  convert h1 using 4 <;> ring_nf

/-- Characteristic polynomial of the linearized system $p J(\mathbf{M}, \mathbf{S})$ on $Z^r_2$. -/
theorem charpoly_smul_avgJacobianMat_branchTwo {P : MBEParams} (hp : P.p ≠ 0) {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchTwo P A0) :
    (P.p • avgJacobianMat P A0 M S).charpoly =
      X * (X ^ 2 + C (P.gamma / 2) * X + C (P.p ^ 2 * P.bParam * P.kappa1 * S 2 / 4)) ^ 2 := by
  have h1 := charpoly_scaled_branchTwo_general P.p h
  have hg : P.p / 2 * P.gamma1 = P.gamma / 2 := by
    rw [MBEParams.gamma1_def]; field_simp [hp]
  rw [hg] at h1
  convert h1 using 4; ring_nf

/-- First branch of the eigenvalues $\lambda_{1,2}(\mathbf{S}_3)$ of $2J$ at $Z^r_2$
(`\eqref{eig2}`). -/
noncomputable def lam2JPlus (P : MBEParams) (s3 : ℝ) : ℂ :=
  (-(P.gamma1 : ℂ) + Complex.sqrt (((P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3 : ℝ) : ℂ))) / 2

/-- Second branch of the eigenvalues $\lambda_{3,4}(\mathbf{S}_3)$ of $2J$ at $Z^r_2$
(`\eqref{eig2}`). -/
noncomputable def lam2JMinus (P : MBEParams) (s3 : ℝ) : ℂ :=
  (-(P.gamma1 : ℂ) - Complex.sqrt (((P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3 : ℝ) : ℂ))) / 2

/-- Eigenvalue branch $\lambda_{1,2}(\mathbf{S}_3)/2$ of $J$ at $Z^r_2$. -/
noncomputable def lamJPlus (P : MBEParams) (s3 : ℝ) : ℂ := lam2JPlus P s3 / 2

/-- Eigenvalue branch $\lambda_{3,4}(\mathbf{S}_3)/2$ of $J$ at $Z^r_2$. -/
noncomputable def lamJMinus (P : MBEParams) (s3 : ℝ) : ℂ := lam2JMinus P s3 / 2

lemma lam2JPlus_def (P : MBEParams) (s3 : ℝ) :
    lam2JPlus P s3 =
      (-(P.gamma1 : ℂ) +
        Complex.sqrt (((P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3 : ℝ) : ℂ))) / 2 := rfl

lemma lam2JMinus_def (P : MBEParams) (s3 : ℝ) :
    lam2JMinus P s3 =
      (-(P.gamma1 : ℂ) -
        Complex.sqrt (((P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3 : ℝ) : ℂ))) / 2 := rfl

lemma lamJPlus_def (P : MBEParams) (s3 : ℝ) : lamJPlus P s3 = lam2JPlus P s3 / 2 := rfl
lemma lamJMinus_def (P : MBEParams) (s3 : ℝ) : lamJMinus P s3 = lam2JMinus P s3 / 2 := rfl

private lemma complex_sqrt_ofReal_sq (x : ℝ) :
    (Complex.sqrt (x : ℂ)) ^ 2 = (x : ℂ) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hx), Complex.ofReal_re,
      ← Complex.ofReal_pow, Real.sq_sqrt hx]
  · have hpos : (0 : ℂ) ≤ ((-x : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
    have hneg : Complex.sqrt (-((-x : ℝ) : ℂ)) = Complex.I * Complex.sqrt ((-x : ℝ) : ℂ) :=
      Complex.sqrt_neg_of_nonneg hpos
    rw [show (x : ℂ) = -((-x : ℝ) : ℂ) by push_cast; ring, hneg, mul_pow, Complex.I_sq,
      Complex.sqrt_of_nonneg hpos, Complex.ofReal_re, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith)]
    push_cast; ring

private lemma quadratic_factor_lam2J (P : MBEParams) (s3 : ℝ) :
    (X ^ 2 + C (P.gamma1 : ℂ) * X + C ((P.bParam * P.kappa1 * s3 : ℝ) : ℂ)) =
      (X - C (lam2JPlus P s3)) * (X - C (lam2JMinus P s3)) := by
  have hsum : lam2JPlus P s3 + lam2JMinus P s3 = -(P.gamma1 : ℂ) := by
    rw [lam2JPlus_def, lam2JMinus_def]; ring
  have hmul : lam2JPlus P s3 * lam2JMinus P s3 = ((P.bParam * P.kappa1 * s3 : ℝ) : ℂ) := by
    rw [lam2JPlus_def, lam2JMinus_def]
    calc ((-(P.gamma1 : ℂ) + Complex.sqrt _) / 2) * ((-(P.gamma1 : ℂ) - Complex.sqrt _) / 2)
        = ((P.gamma1 : ℂ) ^ 2 - (Complex.sqrt _) ^ 2) / 4 := by ring
      _ = ((P.gamma1 : ℂ) ^ 2 -
            ((P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3 : ℝ) : ℂ)) / 4 := by
          rw [complex_sqrt_ofReal_sq]
      _ = ((P.bParam * P.kappa1 * s3 : ℝ) : ℂ) := by push_cast; ring
  calc X ^ 2 + C (P.gamma1 : ℂ) * X + C ((P.bParam * P.kappa1 * s3 : ℝ) : ℂ)
      = X ^ 2 - C (lam2JPlus P s3 + lam2JMinus P s3) * X +
          C (lam2JPlus P s3 * lam2JMinus P s3) := by rw [hsum, hmul, map_neg]; ring
    _ = (X - C (lam2JPlus P s3)) * (X - C (lam2JMinus P s3)) := by
        rw [map_add, map_mul]; ring

/-- Complex factorization of the characteristic polynomial of $2J$ at $Z^r_2$ into linear
factors over $\mathbb{C}$ (`\eqref{eig2}`). -/
theorem charpoly_two_smul_avgJacobianMat_branchTwo_map_complex {P : MBEParams} {A0 M : ℂ}
    {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchTwo P A0) :
    ((2 : ℝ) • avgJacobianMat P A0 M S).charpoly.map (algebraMap ℝ ℂ) =
      X * (X - C (lam2JPlus P (S 2))) ^ 2 * (X - C (lam2JMinus P (S 2))) ^ 2 := by
  rw [charpoly_two_smul_avgJacobianMat_branchTwo h]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]
  change X * (X ^ 2 + C (P.gamma1 : ℂ) * X + C ((P.bParam * P.kappa1 * S 2 : ℝ) : ℂ)) ^ 2 = _
  rw [quadratic_factor_lam2J P (S 2), mul_pow, mul_assoc]

/-- Complex factorization of the characteristic polynomial of $p J$ at $Z^r_2$, proving that
the eigenvalues of the linearized averaged system are $0$ and
$\frac{p}{2}\lambda_k(\mathbf{S}_3)$. -/
theorem charpoly_smul_avgJacobianMat_branchTwo_map_complex {P : MBEParams} (hp : P.p ≠ 0)
    {A0 M : ℂ} {S : EuclideanSpace ℝ (Fin 3)} (h : (M, S) ∈ harmonicBranchTwo P A0) :
    (P.p • avgJacobianMat P A0 M S).charpoly.map (algebraMap ℝ ℂ) =
      X * (X - C ((P.p : ℂ) * lamJPlus P (S 2))) ^ 2 *
        (X - C ((P.p : ℂ) * lamJMinus P (S 2))) ^ 2 := by
  rw [charpoly_smul_avgJacobianMat_branchTwo hp h]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C]
  change X * (X ^ 2 + C ((P.gamma / 2 : ℝ) : ℂ) * X +
      C ((P.p ^ 2 * P.bParam * P.kappa1 * S 2 / 4 : ℝ) : ℂ)) ^ 2 = _
  have hquad :
      X ^ 2 + C ((P.gamma / 2 : ℝ) : ℂ) * X +
          C ((P.p ^ 2 * P.bParam * P.kappa1 * S 2 / 4 : ℝ) : ℂ) =
        (X - C ((P.p : ℂ) * lamJPlus P (S 2))) * (X - C ((P.p : ℂ) * lamJMinus P (S 2))) := by
    have hsum : (P.p : ℂ) * lamJPlus P (S 2) + (P.p : ℂ) * lamJMinus P (S 2) =
        -((P.gamma / 2 : ℝ) : ℂ) := by
      rw [lamJPlus_def, lamJMinus_def, lam2JPlus_def, lam2JMinus_def, P.gamma1_def]
      push_cast; field_simp [hp]; ring
    have hmul : ((P.p : ℂ) * lamJPlus P (S 2)) * ((P.p : ℂ) * lamJMinus P (S 2)) =
        ((P.p ^ 2 * P.bParam * P.kappa1 * S 2 / 4 : ℝ) : ℂ) := by
      rw [lamJPlus_def, lamJMinus_def, lam2JPlus_def, lam2JMinus_def]
      calc ((P.p : ℂ) * ((-(P.gamma1 : ℂ) + Complex.sqrt _) / 2 / 2)) *
            ((P.p : ℂ) * ((-(P.gamma1 : ℂ) - Complex.sqrt _) / 2 / 2))
          = (P.p : ℂ) ^ 2 * ((P.gamma1 : ℂ) ^ 2 - (Complex.sqrt _) ^ 2) / 16 := by ring
        _ = (P.p : ℂ) ^ 2 * ((P.gamma1 : ℂ) ^ 2 -
              ((P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * S 2 : ℝ) : ℂ)) / 16 := by
            rw [complex_sqrt_ofReal_sq]
        _ = ((P.p ^ 2 * P.bParam * P.kappa1 * S 2 / 4 : ℝ) : ℂ) := by push_cast; ring
    calc X ^ 2 + C ((P.gamma / 2 : ℝ) : ℂ) * X +
          C ((P.p ^ 2 * P.bParam * P.kappa1 * S 2 / 4 : ℝ) : ℂ)
        = X ^ 2 - C ((P.p : ℂ) * lamJPlus P (S 2) + (P.p : ℂ) * lamJMinus P (S 2)) * X +
            C (((P.p : ℂ) * lamJPlus P (S 2)) * ((P.p : ℂ) * lamJMinus P (S 2))) := by
          rw [hsum, hmul, map_neg]; ring
      _ = (X - C ((P.p : ℂ) * lamJPlus P (S 2))) *
            (X - C ((P.p : ℂ) * lamJMinus P (S 2))) := by
          simp only [map_add, map_mul]; ring
  rw [hquad, mul_pow, mul_assoc]

/-- Linear stability equivalence (`\eqref{lam14}`): for `0 < P.p`, all four nonzero eigenvalues
`lam2JPlus`, `lam2JMinus` have strictly negative real part iff `0 < s3`. -/
theorem re_lam2J_neg_iff {P : MBEParams} (hp : 0 < P.p) (s3 : ℝ) :
    ((lam2JPlus P s3).re < 0 ∧ (lam2JMinus P s3).re < 0) ↔ 0 < s3 := by
  have hg1 : 0 < P.gamma1 := P.gamma1_pos hp
  have hbk : 0 < P.bParam * P.kappa1 := mul_pos P.bParam_pos P.kappa1_pos
  let disc : ℝ := P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3
  have hre_p : (lam2JPlus P s3).re = (-P.gamma1 + Real.sqrt disc) / 2 := by
    rw [lam2JPlus_def]
    change ((-(P.gamma1 : ℂ) + Complex.sqrt (disc : ℂ)) / 2).re = (-P.gamma1 + Real.sqrt disc) / 2
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sqrt_ofReal]
  have hre_m : (lam2JMinus P s3).re = (-P.gamma1 - Real.sqrt disc) / 2 := by
    rw [lam2JMinus_def]
    change ((-(P.gamma1 : ℂ) - Complex.sqrt (disc : ℂ)) / 2).re = (-P.gamma1 - Real.sqrt disc) / 2
    simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sqrt_ofReal]
  rw [hre_p, hre_m]
  rcases le_or_gt 0 disc with hd | hd
  · have hlt : Real.sqrt disc < P.gamma1 ↔ 0 < s3 := by
      have hsqrt_nn : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg _
      constructor
      · intro h; have hsq := (sq_lt_sq₀ hsqrt_nn hg1.le).mpr h
        rw [Real.sq_sqrt hd] at hsq
        dsimp only [disc] at hsq
        have hpos : 0 < 4 * P.bParam * P.kappa1 * s3 := by linarith
        nlinarith
      · intro hs
        refine (sq_lt_sq₀ hsqrt_nn hg1.le).mp ?_
        rw [Real.sq_sqrt hd]
        dsimp only [disc]
        nlinarith
    constructor
    · intro ⟨hp', _⟩; exact hlt.mp (by linarith)
    · intro hs; exact ⟨by linarith [hlt.mpr hs], by linarith [Real.sqrt_nonneg disc]⟩
  · have hz : Real.sqrt disc = 0 := Real.sqrt_eq_zero_of_nonpos hd.le
    have hs_pos : 0 < s3 := by
      dsimp only [disc] at hd
      nlinarith [sq_nonneg P.gamma1]
    rw [hz]
    exact ⟨fun _ ↦ hs_pos, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- Scaled linear stability equivalence (`\eqref{lam14}`) for the true eigenvalues
$p \lambda_k(\mathbf{S}_3) / 2$ of $p J(\mathbf{M}, \mathbf{S})$ when $p > 0$. -/
theorem re_p_mul_lamJ_neg_iff {P : MBEParams} (hp : 0 < P.p) (s3 : ℝ) :
    (((P.p : ℂ) * lamJPlus P s3).re < 0 ∧ ((P.p : ℂ) * lamJMinus P s3).re < 0) ↔ 0 < s3 := by
  have hp_re : ∀ z : ℂ, ((P.p : ℂ) * (z / 2)).re = (P.p / 2) * z.re := fun z ↦ by simp; ring
  have hp2 : 0 < P.p / 2 := half_pos hp
  rw [lamJPlus_def, lamJMinus_def, hp_re, hp_re, mul_neg_iff, mul_neg_iff]
  have heq : (0 < P.p / 2 ∧ (lam2JPlus P s3).re < 0 ∨ P.p / 2 < 0 ∧ 0 < (lam2JPlus P s3).re) ∧
      (0 < P.p / 2 ∧ (lam2JMinus P s3).re < 0 ∨ P.p / 2 < 0 ∧ 0 < (lam2JMinus P s3).re) ↔
      ((lam2JPlus P s3).re < 0 ∧ (lam2JMinus P s3).re < 0) := by
    simp [hp2, not_lt.mpr hp2.le]
  exact heq.trans (re_lam2J_neg_iff hp s3)

/-- Counterexample witnessing the missing factor `1/2` in Section 6 (lines 1396–1403):
for a concrete harmonic state in $Z^r_+$, the paper's formula
$-\frac{\gamma}{2} \pm \frac{1}{2}\sqrt{\gamma^2 - 4 p^2 b \varkappa_1 S_3}$ has real part
$-\frac{1}{2}$, which is not a root of the true linearized characteristic polynomial
$\det(\lambda I - p J)$ (whose nonzero eigenvalues all have real part $-\frac{1}{4}$). -/
theorem eigenvalue_missing_half_counterexample :
    ∃ (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)),
      0 < P.p ∧ P.Omega = P.omega ∧ (M, S) ∈ harmonicBranchPlus P A0 ∧
      let wrongLam : ℂ :=
        (-(P.gamma : ℂ) +
          Complex.sqrt
            (((P.gamma ^ 2 - 4 * P.p ^ 2 * P.bParam * P.kappa1 * S 2 : ℝ) : ℂ))) / 2
      wrongLam.re = -1 / 2 ∧
      ¬ ((P.p • avgJacobianMat P A0 M S).charpoly.map (algebraMap ℝ ℂ)).IsRoot wrongLam := by
  let P : MBEParams :=
    { Omega := 1, omega := 1, c := 1, hbar := 2, p := 1, gamma := 1
      Omega_pos := one_pos, omega_pos := one_pos, c_pos := one_pos, hbar_pos := two_pos,
      gamma_pos := one_pos }
  let S : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hS2 : ((0 : ℂ), S) ∈ harmonicBranchTwo P 0 := by
    rw [mem_harmonicBranchTwo_iff, mem_blochBall_iff_sum_sq]
    refine ⟨by simp [S], by simp, by simp [S], by simp [S]⟩
  have hSp : ((0 : ℂ), S) ∈ harmonicBranchPlus P 0 := by
    rw [mem_harmonicBranchPlus_iff]; exact ⟨hS2, by simp [S]⟩
  have hdisc1 : P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * S 2 = -3 := by
    simp [P, S, MBEParams.gamma1_def, MBEParams.bParam_def, MBEParams.kappa1_def]
    norm_num
  have hdisc : P.gamma ^ 2 - 4 * P.p ^ 2 * P.bParam * P.kappa1 * S 2 = -3 := by
    simp [P, S, MBEParams.bParam_def, MBEParams.kappa1_def]
    norm_num
  have hwrong_re :
      ((-(P.gamma : ℂ) +
        Complex.sqrt
          (((P.gamma ^ 2 - 4 * P.p ^ 2 * P.bParam * P.kappa1 * S 2 : ℝ) : ℂ))) / 2).re =
        -1 / 2 := by
    rw [hdisc, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.re_sqrt_ofReal, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num [P]
  refine ⟨P, 0, 0, S, one_pos, rfl, hSp, hwrong_re, ?_⟩
  intro hroot
  rw [charpoly_smul_avgJacobianMat_branchTwo_map_complex (P := P) one_ne_zero hS2] at hroot
  simp only [Polynomial.IsRoot, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hroot
  have htrue_p : ((P.p : ℂ) * lamJPlus P (S 2)).re = -1 / 4 := by
    rw [lamJPlus_def, lam2JPlus_def, hdisc1]
    simp only [show (P.p : ℂ) = 1 from by simp [P], one_mul, Complex.div_ofNat_re,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_sqrt_ofReal]
    rw [Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num [P, MBEParams.gamma1_def]
  have htrue_m : ((P.p : ℂ) * lamJMinus P (S 2)).re = -1 / 4 := by
    rw [lamJMinus_def, lam2JMinus_def, hdisc1]
    simp only [show (P.p : ℂ) = 1 from by simp [P], one_mul, Complex.div_ofNat_re,
      Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.re_sqrt_ofReal]
    rw [Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num [P, MBEParams.gamma1_def]
  rcases mul_eq_zero.mp hroot with h1 | h2
  · rcases mul_eq_zero.mp h1 with h0 | hp2
    · have hz := congrArg Complex.re h0
      rw [hwrong_re, Complex.zero_re] at hz; norm_num at hz
    · have hsub := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hp2)
      have hz := congrArg Complex.re hsub
      rw [hwrong_re, htrue_p] at hz; norm_num at hz
  · have hsub := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
    have hz := congrArg Complex.re hsub
    rw [hwrong_re, htrue_m] at hz; norm_num at hz

/-- Coalescence witness for §7 (line 1472): at $s_3^* = \gamma_1^2 / (4 b \varkappa_1) \in
(0, \beta_r]$, the roots $\lambda_{1,2}$ and $\lambda_{3,4}$ coalesce at $-\gamma_1 / 2$, the
algebraic multiplicity of $-\gamma_1/2$ in `(2 • J).charpoly` jumps from `0` (for `s3 ≠ s3*` in
$Z^r_+$) to `4`, and `2 • J` has eigenspace dimension strictly less than `4` at $-\gamma_1/2$. -/
theorem eigenvalue_coalescence_witness :
    ∃ (P : MBEParams) (A0 : ℂ) (s3star : ℝ),
      0 < P.p ∧ P.Omega = P.omega ∧ |P.alphaR| * ‖A0‖ < 1 ∧
      s3star = P.gamma1 ^ 2 / (4 * P.bParam * P.kappa1) ∧
      s3star ∈ Ioc 0 (betaR P A0) ∧
      let Y := branchTwoPoint P A0 s3star
      let A := (2 : ℝ) • avgJacobianMat P A0 Y.1 Y.2
      Y ∈ harmonicBranchPlus P A0 ∧
      lam2JPlus P s3star = lam2JMinus P s3star ∧
      A.charpoly.rootMultiplicity (-P.gamma1 / 2) = 4 ∧
      (∀ s3 ∈ Ioc 0 (betaR P A0), s3 ≠ s3star →
        branchTwoPoint P A0 s3 ∈ harmonicBranchPlus P A0 ∧
          ((2 : ℝ) • avgJacobianMat P A0 (-A0)
            (branchTwoPoint P A0 s3).2).charpoly.rootMultiplicity (-P.gamma1 / 2) = 0) ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) (-P.gamma1 / 2)) < 4 := by
  let P : MBEParams :=
    { Omega := 1, omega := 1, c := 1, hbar := 1, p := 1, gamma := 1
      Omega_pos := one_pos, omega_pos := one_pos, c_pos := one_pos, hbar_pos := one_pos,
      gamma_pos := one_pos }
  let s3star : ℝ := P.gamma1 ^ 2 / (4 * P.bParam * P.kappa1)
  have hs3_val : s3star = 1 / 8 := by
    simp [s3star, P, MBEParams.gamma1_def, MBEParams.bParam_def, MBEParams.kappa1_def]
    norm_num
  have hbeta : betaR P 0 = 1 := by simp [betaR_def]
  let Y := branchTwoPoint P 0 s3star
  have hY2 : (Y.1, Y.2) ∈ harmonicBranchTwo P 0 :=
    (branchTwoPoint_mem_harmonicBranchTwo_iff one_ne_zero (by simp) _).mpr
      ⟨by rw [hbeta, hs3_val]; norm_num, by rw [hbeta, hs3_val]; norm_num⟩
  have hYp : Y ∈ harmonicBranchPlus P 0 :=
    (branchTwoPoint_mem_harmonicBranchPlus_iff one_ne_zero (by simp) _).mpr
      ⟨by rw [hs3_val]; norm_num, by rw [hbeta, hs3_val]; norm_num⟩
  have hnz_eval : (X : ℝ[X]).eval (-P.gamma1 / 2) ≠ 0 := by
    simp [P, MBEParams.gamma1_def]
  refine ⟨P, 0, s3star, one_pos, rfl, by simp, rfl,
    ⟨by rw [hs3_val]; norm_num, by rw [hbeta, hs3_val]; norm_num⟩, hYp, ?_, ?_, ?_, ?_⟩
  · have hdisc : P.gamma1 ^ 2 - 4 * P.bParam * P.kappa1 * s3star = 0 := by
      rw [hs3_val]; norm_num [P, MBEParams.gamma1_def, MBEParams.bParam_def, MBEParams.kappa1_def]
    simp [lam2JPlus_def, lam2JMinus_def, hdisc]
  · have hcp : ((2 : ℝ) • avgJacobianMat P 0 Y.1 Y.2).charpoly =
        X * (X - C (-P.gamma1 / 2)) ^ 4 := by
      rw [charpoly_two_smul_avgJacobianMat_branchTwo hY2]
      have hfac : X ^ 2 + C P.gamma1 * X + C (P.bParam * P.kappa1 * Y.2 2) =
          (X - C (-P.gamma1 / 2)) ^ 2 := by
        have hbk : P.bParam * P.kappa1 * Y.2 2 = (-P.gamma1 / 2) ^ 2 := by
          simp [Y, hs3_val, P, MBEParams.gamma1_def, MBEParams.bParam_def, MBEParams.kappa1_def]
          norm_num
        have hC : C P.gamma1 = -(2 * C (-P.gamma1 / 2)) := by
          rw [show (2 : ℝ[X]) = C (2 : ℝ) from rfl, ← map_mul, ← map_neg]; congr 1; ring
        rw [hbk, hC, map_pow]
        ring
      rw [hfac, ← pow_mul]
    rw [hcp]
    have hnz : (X * (X - C (-P.gamma1 / 2)) ^ 4 : ℝ[X]) ≠ 0 :=
      mul_ne_zero X_ne_zero (pow_ne_zero 4 (X_sub_C_ne_zero _))
    rw [rootMultiplicity_mul hnz, rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero hnz_eval, zero_add]
  · intro s3 hs3 hne
    have hY3_p : branchTwoPoint P 0 s3 ∈ harmonicBranchPlus P 0 :=
      (branchTwoPoint_mem_harmonicBranchPlus_iff one_ne_zero (by simp) _).mpr hs3
    refine ⟨hY3_p, ?_⟩
    have hY3_2 : ((-0 : ℂ), (branchTwoPoint P 0 s3).2) ∈ harmonicBranchTwo P 0 := by
      simpa [branchTwoPoint_def] using hY3_p.1
    rw [charpoly_two_smul_avgJacobianMat_branchTwo hY3_2]
    have hcp_ne : (X * (X ^ 2 + C P.gamma1 * X +
        C (P.bParam * P.kappa1 * (branchTwoPoint P 0 s3).2 2)) ^ 2 : ℝ[X]).eval (-P.gamma1 / 2) ≠
        0 := by
      simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, branchTwoPoint_snd_two]
      have hg1 : P.gamma1 = 1 := by simp [P, MBEParams.gamma1_def]
      have hbk : P.bParam * P.kappa1 = 2 := by
        simp [P, MBEParams.bParam_def, MBEParams.kappa1_def]
      rw [hg1, hbk]
      have hne' : s3 ≠ 1 / 8 := hs3_val ▸ hne
      intro heq
      rcases mul_eq_zero.mp heq with h1 | h2
      · norm_num at h1
      · have h3 := eq_zero_of_pow_eq_zero h2
        apply hne'; linarith
    exact Polynomial.rootMultiplicity_eq_zero hcp_ne
  · let φ : Module.End.eigenspace
        (Matrix.toLin' ((2 : ℝ) • avgJacobianMat P 0 Y.1 Y.2)) (-P.gamma1 / 2) →ₗ[ℝ]
        (Fin 2 → ℝ) :=
      { toFun := fun v ↦ ![v.1 0, v.1 1]
        map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> rfl
        map_smul' := fun r v ↦ funext fun i ↦ by fin_cases i <;> rfl }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro ⟨v, hv⟩ hzero
      rw [Module.End.mem_eigenspace_iff] at hv
      have hv0 : v 0 = 0 := congrFun hzero 0
      have hv1 : v 1 = 0 := congrFun hzero 1
      have hrow0 := congrFun hv 0
      have hrow1 := congrFun hv 1
      have hrow4 := congrFun hv 4
      simp only [two_smul_avgJacobianMat_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, Y, branchTwoPoint_fst, branchTwoPoint_snd_zero, branchTwoPoint_snd_one,
        Complex.zero_re, Complex.zero_im, neg_zero, mul_zero,
        add_zero, Pi.smul_apply, smul_eq_mul, P, MBEParams.gamma1_def,
        MBEParams.kappa1_def, MBEParams.bParam_def] at hrow0 hrow1 hrow4
      norm_num at hrow0 hrow1 hrow4
      rw [hv0] at hrow0; rw [hv1] at hrow1
      have hv_eq : v = 0 := by
        ext i; fin_cases i <;> dsimp
        · exact hv0
        · exact hv1
        · linarith
        · linarith
        · exact hrow4
      exact Subtype.ext hv_eq
    have hle := φ.finrank_le_finrank_of_injective hφ_inj
    have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    change Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((2 : ℝ) • avgJacobianMat P 0 Y.1 Y.2)) (-P.gamma1 / 2)) < 4
    omega

end LinearizedSpectra

end Papers.arxiv_2603_18772
