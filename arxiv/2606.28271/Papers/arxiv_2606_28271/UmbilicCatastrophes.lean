module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ThimbleFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Umbilic Catastrophes ($D_4^-$, $D_4^+$, $D_5$): Critical Geometry and Transseries

This module formalizes the two-dimensional umbilic diffraction catastrophes of Appendix A.2 in
`arXiv:2606.28271v2` under standard Lean axioms: elliptic umbilic ($D_4^-$), hyperbolic umbilic
($D_4^+$), and parabolic umbilic ($D_5$) phase functions, holomorphic critical-point equations,
complex Hessians and determinants, critical-point Taylor expansions, 2D complex Gaussian moment
integrability, parity vanishing, and Wick recurrences, and general-$m$ integral representations
and evaluations of the transseries coefficients $T_{D_4^-, m}^{(j)}$, $T_{D_4^+, m}^{(j)}$, and
$T_{D_5, m}^{(j)}$.

## Main declarations

- `Papers.«arxiv-2606.28271».catastropheD4Minus`, `Papers.«arxiv-2606.28271».catastropheD4Plus`,
  `Papers.«arxiv-2606.28271».catastropheD5`, and their `_iff`, `complexHessian_*`, and
  `*_taylor_of_critical` lemmas.
- `Papers.«arxiv-2606.28271».gaussian2DMoment`,
  `Papers.«arxiv-2606.28271».integrable_cexp_quadratic2D_mul_monomial`,
  `Papers.«arxiv-2606.28271».integrable_cexp_quadratic2D_prod_mul_monomial`,
  `Papers.«arxiv-2606.28271».gaussian2DMoment_odd_eq_zero`,
  `Papers.«arxiv-2606.28271».gaussian2DMoment_succ_left`,
  `Papers.«arxiv-2606.28271».gaussian2DMoment_succ_right`,
  `Papers.«arxiv-2606.28271».integral_quadratic_gaussian_mul_odd_eq_zero`,
  `Papers.«arxiv-2606.28271».integral_catastropheD4Minus_cubic_odd_pow_eq_zero`, and
  `Papers.«arxiv-2606.28271».integral_catastropheD4Plus_cubic_odd_pow_eq_zero`.
- `Papers.«arxiv-2606.28271».ellipticUmbilicTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».integrable_ellipticUmbilicTransseriesIntegrand`,
  `Papers.«arxiv-2606.28271».ellipticUmbilicTransseriesIntegralCoeff_eq_sum`,
  `Papers.«arxiv-2606.28271».hyperbolicUmbilicTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».integrable_hyperbolicUmbilicTransseriesIntegrand`,
  `Papers.«arxiv-2606.28271».hyperbolicUmbilicTransseriesIntegralCoeff_eq_sum`,
  `Papers.«arxiv-2606.28271».parabolicUmbilicTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».integrable_parabolicUmbilicTransseriesIntegrand`, and
  `Papers.«arxiv-2606.28271».parabolicUmbilicTransseriesIntegralCoeff_eq_sum`.

## Source correspondence

- Appendix A.2 and Eq. (61) (`main.tex` lines 1284--1291,
  1701--1750): $D_4^-, D_4^+, D_5$ phases, Hessians, Taylor expansions, 2D Gaussian moments,
  transseries coefficients $T_{D_n, m}^{(j)}$, and odd-power vanishing.
-/

public section

namespace Papers.arxiv_2606_28271

open MeasureTheory Set WithLp
open scoped Topology

noncomputable section

/-! ### 1. 2D Complex Coordinate Calculus Helpers -/

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (z : EuclideanSpace ℂ (Fin d)) :
    coordCLM i z = z i := rfl

private lemma clm2_eq {a₁ b₁ a₂ b₂ : ℂ}
    (h : ∀ w₀ w₁ : ℂ, a₁ * w₀ + b₁ * w₁ = a₂ * w₀ + b₂ * w₁) :
    a₁ • coordCLM (0 : Fin 2) + b₁ • coordCLM (1 : Fin 2) =
      a₂ • coordCLM (0 : Fin 2) + b₂ • coordCLM (1 : Fin 2) := by
  ext w; simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul]; exact h (w 0) (w 1)

private lemma isHolomorphicCriticalPoint_fin_two_iff {F A B : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : ∀ p, HasFDerivAt F (A p • coordCLM (0 : Fin 2) + B p • coordCLM (1 : Fin 2)) p)
    (p : EuclideanSpace ℂ (Fin 2)) :
    IsHolomorphicCriticalPoint F p ↔ A p = 0 ∧ B p = 0 := by
  rw [isHolomorphicCriticalPoint_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ⟨(hF p).differentiableAt, ?_⟩⟩
  · have hfd := (hF p).fderiv.symm.trans h0
    exact ⟨by simpa [coordCLM_apply] using
        ContinuousLinearMap.ext_iff.mp hfd (complexBasisVec 2 0),
      by simpa [coordCLM_apply] using ContinuousLinearMap.ext_iff.mp hfd (complexBasisVec 2 1)⟩
  · rw [(hF p).fderiv, hA, hB]; ext v; simp

private lemma complexHessian_fin_two_entries
    {F A B A₀ A₁ B₀ B₁ : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : ∀ p, HasFDerivAt F (A p • coordCLM (0 : Fin 2) + B p • coordCLM (1 : Fin 2)) p)
    (hA : ∀ p, HasFDerivAt A (A₀ p • coordCLM (0 : Fin 2) + A₁ p • coordCLM (1 : Fin 2)) p)
    (hB : ∀ p, HasFDerivAt B (B₀ p • coordCLM (0 : Fin 2) + B₁ p • coordCLM (1 : Fin 2)) p)
    (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian F p 0 0 = A₀ p ∧ complexHessian F p 0 1 = B₀ p ∧
      complexHessian F p 1 0 = A₁ p ∧ complexHessian F p 1 1 = B₁ p := by
  let L₀ : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM (0 : Fin 2))
  let L₁ : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM (1 : Fin 2))
  have h1 : fderiv ℂ F = ⇑L₀ ∘ A + ⇑L₁ ∘ B := by ext q v; rw [(hF q).fderiv]; rfl
  have h2 := (L₀.hasFDerivAt.comp p (hA p)).add (L₁.hasFDerivAt.comp p (hB p))
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [complexHessian_apply, h1, h2.fderiv]; simp [L₀, L₁, coordCLM_apply]

/-! ### 4. Appendix A.2: $D$-Type Catastrophes ($D_4^-, D_4^+, D_5$) on 2D Complex Space -/

/-- Elliptic umbilic ($D_4^-$) phase $u^3 - 3 u v^2 + z (u^2 + v^2) + y v + x u$. -/
def catastropheD4Minus (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (p 0) ^ 3 - 3 * p 0 * (p 1) ^ 2 + z * ((p 0) ^ 2 + (p 1) ^ 2) + y * p 1 + x * p 0
/-- Unapplied definitional form of `catastropheD4Minus`. -/
theorem catastropheD4Minus_def (x y z : ℂ) : catastropheD4Minus x y z = fun p ↦
    (p 0) ^ 3 - 3 * p 0 * (p 1) ^ 2 + z * ((p 0) ^ 2 + (p 1) ^ 2) + y * p 1 + x * p 0 := by rfl
/-- Evaluation of `catastropheD4Minus`. -/
@[simp, grind =] theorem catastropheD4Minus_apply (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    catastropheD4Minus x y z p =
      (p 0) ^ 3 - 3 * p 0 * (p 1) ^ 2 + z * ((p 0) ^ 2 + (p 1) ^ 2) + y * p 1 + x * p 0 := by rfl

/-- Hyperbolic umbilic ($D_4^+$) phase $u^3 + v^3 + z u v + y v + x u$. -/
def catastropheD4Plus (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (p 0) ^ 3 + (p 1) ^ 3 + z * p 0 * p 1 + y * p 1 + x * p 0
/-- Unapplied definitional form of `catastropheD4Plus`. -/
theorem catastropheD4Plus_def (x y z : ℂ) : catastropheD4Plus x y z = fun p ↦
    (p 0) ^ 3 + (p 1) ^ 3 + z * p 0 * p 1 + y * p 1 + x * p 0 := by rfl
/-- Evaluation of `catastropheD4Plus`. -/
@[simp, grind =] theorem catastropheD4Plus_apply (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    catastropheD4Plus x y z p = (p 0) ^ 3 + (p 1) ^ 3 + z * p 0 * p 1 + y * p 1 + x * p 0 := by
  rfl

/-- Parabolic umbilic ($D_5$) phase $u^4 + u v^2 + w_0 u^2 + z v^2 + y v + x u$. -/
def catastropheD5 (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (p 0) ^ 4 + p 0 * (p 1) ^ 2 + w₀ * (p 0) ^ 2 + z * (p 1) ^ 2 + y * p 1 + x * p 0
/-- Unapplied definitional form of `catastropheD5`. -/
theorem catastropheD5_def (x y z w₀ : ℂ) : catastropheD5 x y z w₀ = fun p ↦
    (p 0) ^ 4 + p 0 * (p 1) ^ 2 + w₀ * (p 0) ^ 2 + z * (p 1) ^ 2 + y * p 1 + x * p 0 := by rfl
/-- Evaluation of `catastropheD5`. -/
@[simp, grind =] theorem catastropheD5_apply (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    catastropheD5 x y z w₀ p =
      (p 0) ^ 4 + p 0 * (p 1) ^ 2 + w₀ * (p 0) ^ 2 + z * (p 1) ^ 2 + y * p 1 + x * p 0 := by rfl

private lemma hasFDerivAt_coord_pow {d : ℕ} (i : Fin d) (n : ℕ) (p : EuclideanSpace ℂ (Fin d)) :
    HasFDerivAt (fun q : EuclideanSpace ℂ (Fin d) ↦ (q i) ^ n)
      (((n : ℂ) * (p i) ^ (n - 1)) • coordCLM i) p :=
  (hasDerivAt_pow n (p i)).comp_hasFDerivAt p (coordCLM i).hasFDerivAt

private lemma hasFDerivAt_poly2D (a₄₀ a₃₀ a₀₃ a₁₂ a₂₀ a₁₁ a₀₂ a₁₀ a₀₁ a₀₀ : ℂ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℂ (Fin 2) ↦
        a₄₀ * (q 0) ^ 4 + a₃₀ * (q 0) ^ 3 + a₀₃ * (q 1) ^ 3 + a₁₂ * q 0 * (q 1) ^ 2 +
          a₂₀ * (q 0) ^ 2 + a₁₁ * q 0 * q 1 + a₀₂ * (q 1) ^ 2 + a₁₀ * q 0 + a₀₁ * q 1 + a₀₀)
      ((4 * a₄₀ * (p 0) ^ 3 + 3 * a₃₀ * (p 0) ^ 2 + a₁₂ * (p 1) ^ 2 + 2 * a₂₀ * p 0 +
          a₁₁ * p 1 + a₁₀) • coordCLM (0 : Fin 2) +
        (3 * a₀₃ * (p 1) ^ 2 + 2 * a₁₂ * p 0 * p 1 + a₁₁ * p 0 + 2 * a₀₂ * p 1 + a₀₁) •
          coordCLM (1 : Fin 2)) p := by
  have hu : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 0) (coordCLM 0) p :=
    (coordCLM (0 : Fin 2)).hasFDerivAt
  have hv : HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 1) (coordCLM 1) p :=
    (coordCLM (1 : Fin 2)).hasFDerivAt
  have hv2 := hasFDerivAt_coord_pow (1 : Fin 2) 2 p
  exact (((((((((((hasFDerivAt_coord_pow (0 : Fin 2) 4 p).const_mul a₄₀).add
    ((hasFDerivAt_coord_pow (0 : Fin 2) 3 p).const_mul a₃₀)).add
    ((hasFDerivAt_coord_pow (1 : Fin 2) 3 p).const_mul a₀₃)).add
    ((hu.const_mul a₁₂).mul hv2)).add
    ((hasFDerivAt_coord_pow (0 : Fin 2) 2 p).const_mul a₂₀)).add
    ((hu.const_mul a₁₁).mul hv)).add (hv2.const_mul a₀₂)).add (hu.const_mul a₁₀)).add
    (hv.const_mul a₀₁)).add (hasFDerivAt_const a₀₀ p)).congr_fderiv
    (by ext w; simp [coordCLM_apply]; ring)

private lemma hasFDerivAt_catastropheD4Minus (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (catastropheD4Minus x y z)
      ((3 * (p 0) ^ 2 - 3 * (p 1) ^ 2 + 2 * z * p 0 + x) • coordCLM (0 : Fin 2) +
        (-6 * p 0 * p 1 + 2 * z * p 1 + y) • coordCLM (1 : Fin 2)) p :=
  ((hasFDerivAt_poly2D 0 1 0 (-3) z 0 z x y 0 p).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      simp only [catastropheD4Minus_apply]; ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)

private lemma hasFDerivAt_catastropheD4Plus (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (catastropheD4Plus x y z)
      ((3 * (p 0) ^ 2 + x + z * p 1) • coordCLM (0 : Fin 2) +
        (3 * (p 1) ^ 2 + y + z * p 0) • coordCLM (1 : Fin 2)) p :=
  ((hasFDerivAt_poly2D 0 1 1 0 0 z 0 x y 0 p).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      simp only [catastropheD4Plus_apply]; ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)

private lemma hasFDerivAt_catastropheD5 (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (catastropheD5 x y z w₀)
      ((4 * (p 0) ^ 3 + (p 1) ^ 2 + 2 * w₀ * p 0 + x) • coordCLM (0 : Fin 2) +
        (2 * p 0 * p 1 + 2 * z * p 1 + y) • coordCLM (1 : Fin 2)) p :=
  ((hasFDerivAt_poly2D 1 0 0 1 w₀ 0 z x y 0 p).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by
      simp only [catastropheD5_apply]; ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)

/-- Critical-point characterization for `catastropheD4Minus`. -/
theorem isHolomorphicCriticalPoint_catastropheD4Minus_iff (x y z : ℂ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    IsHolomorphicCriticalPoint (catastropheD4Minus x y z) p ↔
      3 * (p 0) ^ 2 - 3 * (p 1) ^ 2 + 2 * z * p 0 + x = 0 ∧
        -6 * p 0 * p 1 + 2 * z * p 1 + y = 0 :=
  isHolomorphicCriticalPoint_fin_two_iff (hasFDerivAt_catastropheD4Minus x y z) p

/-- Critical-point characterization for `catastropheD4Plus`. -/
theorem isHolomorphicCriticalPoint_catastropheD4Plus_iff (x y z : ℂ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    IsHolomorphicCriticalPoint (catastropheD4Plus x y z) p ↔
      3 * (p 0) ^ 2 + x + z * p 1 = 0 ∧ 3 * (p 1) ^ 2 + y + z * p 0 = 0 :=
  isHolomorphicCriticalPoint_fin_two_iff (hasFDerivAt_catastropheD4Plus x y z) p

/-- Critical-point characterization for `catastropheD5`. -/
theorem isHolomorphicCriticalPoint_catastropheD5_iff (x y z w₀ : ℂ)
    (p : EuclideanSpace ℂ (Fin 2)) :
    IsHolomorphicCriticalPoint (catastropheD5 x y z w₀) p ↔
      4 * (p 0) ^ 3 + (p 1) ^ 2 + 2 * w₀ * p 0 + x = 0 ∧
        2 * p 0 * p 1 + 2 * z * p 1 + y = 0 :=
  isHolomorphicCriticalPoint_fin_two_iff (hasFDerivAt_catastropheD5 x y z w₀) p

private lemma complexHessian_catastropheD4Minus_all (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Minus x y z) p 0 0 = 6 * p 0 + 2 * z ∧
      complexHessian (catastropheD4Minus x y z) p 0 1 = -6 * p 1 ∧
      complexHessian (catastropheD4Minus x y z) p 1 0 = -6 * p 1 ∧
      complexHessian (catastropheD4Minus x y z) p 1 1 = -6 * p 0 + 2 * z := by
  have hA : ∀ q : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt
        (fun r : EuclideanSpace ℂ (Fin 2) ↦ 3 * (r 0) ^ 2 - 3 * (r 1) ^ 2 + 2 * z * r 0 + x)
        ((6 * q 0 + 2 * z) • coordCLM (0 : Fin 2) +
          (-6 * q 1) • coordCLM (1 : Fin 2)) q := fun q ↦
    ((hasFDerivAt_poly2D 0 0 0 0 3 0 (-3) (2 * z) 0 x q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)
  have hB : ∀ q : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun r : EuclideanSpace ℂ (Fin 2) ↦ -6 * r 0 * r 1 + 2 * z * r 1 + y)
        ((-6 * q 1) • coordCLM (0 : Fin 2) +
          (-6 * q 0 + 2 * z) • coordCLM (1 : Fin 2)) q := fun q ↦
    ((hasFDerivAt_poly2D 0 0 0 0 0 (-6) 0 0 (2 * z) y q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)
  exact complexHessian_fin_two_entries (hasFDerivAt_catastropheD4Minus x y z) hA hB p

/-- Diagonal `(0, 0)` complex Hessian entry of `catastropheD4Minus`. -/
theorem complexHessian_catastropheD4Minus_00 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Minus x y z) p 0 0 = 6 * p 0 + 2 * z :=
  (complexHessian_catastropheD4Minus_all x y z p).1
/-- Off-diagonal `(0, 1)` complex Hessian entry of `catastropheD4Minus`. -/
theorem complexHessian_catastropheD4Minus_01 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Minus x y z) p 0 1 = -6 * p 1 :=
  (complexHessian_catastropheD4Minus_all x y z p).2.1
/-- Off-diagonal `(1, 0)` complex Hessian entry of `catastropheD4Minus`. -/
theorem complexHessian_catastropheD4Minus_10 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Minus x y z) p 1 0 = -6 * p 1 :=
  (complexHessian_catastropheD4Minus_all x y z p).2.2.1
/-- Diagonal `(1, 1)` complex Hessian entry of `catastropheD4Minus`. -/
theorem complexHessian_catastropheD4Minus_11 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Minus x y z) p 1 1 = -6 * p 0 + 2 * z :=
  (complexHessian_catastropheD4Minus_all x y z p).2.2.2
/-- Complex Hessian determinant of `catastropheD4Minus`. -/
theorem complexHessian_catastropheD4Minus_det (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    (complexHessian (catastropheD4Minus x y z) p).det =
      4 * z ^ 2 - 36 * ((p 0) ^ 2 + (p 1) ^ 2) := by
  rw [Matrix.det_fin_two, complexHessian_catastropheD4Minus_00,
    complexHessian_catastropheD4Minus_01, complexHessian_catastropheD4Minus_10,
    complexHessian_catastropheD4Minus_11]
  ring

private lemma complexHessian_catastropheD4Plus_all (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Plus x y z) p 0 0 = 6 * p 0 ∧
      complexHessian (catastropheD4Plus x y z) p 0 1 = z ∧
      complexHessian (catastropheD4Plus x y z) p 1 0 = z ∧
      complexHessian (catastropheD4Plus x y z) p 1 1 = 6 * p 1 := by
  have hA : ∀ q : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun r : EuclideanSpace ℂ (Fin 2) ↦ 3 * (r 0) ^ 2 + x + z * r 1)
        ((6 * q 0) • coordCLM (0 : Fin 2) + z • coordCLM (1 : Fin 2)) q := fun q ↦
    ((hasFDerivAt_poly2D 0 0 0 0 3 0 0 0 z x q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)
  have hB : ∀ q : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun r : EuclideanSpace ℂ (Fin 2) ↦ 3 * (r 1) ^ 2 + y + z * r 0)
        (z • coordCLM (0 : Fin 2) + (6 * q 1) • coordCLM (1 : Fin 2)) q := fun q ↦
    ((hasFDerivAt_poly2D 0 0 0 0 0 0 3 z 0 y q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)
  exact complexHessian_fin_two_entries (hasFDerivAt_catastropheD4Plus x y z) hA hB p

/-- Diagonal `(0, 0)` complex Hessian entry of `catastropheD4Plus`. -/
theorem complexHessian_catastropheD4Plus_00 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Plus x y z) p 0 0 = 6 * p 0 :=
  (complexHessian_catastropheD4Plus_all x y z p).1
/-- Off-diagonal `(0, 1)` complex Hessian entry of `catastropheD4Plus`. -/
theorem complexHessian_catastropheD4Plus_01 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Plus x y z) p 0 1 = z :=
  (complexHessian_catastropheD4Plus_all x y z p).2.1
/-- Off-diagonal `(1, 0)` complex Hessian entry of `catastropheD4Plus`. -/
theorem complexHessian_catastropheD4Plus_10 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Plus x y z) p 1 0 = z :=
  (complexHessian_catastropheD4Plus_all x y z p).2.2.1
/-- Diagonal `(1, 1)` complex Hessian entry of `catastropheD4Plus`. -/
theorem complexHessian_catastropheD4Plus_11 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD4Plus x y z) p 1 1 = 6 * p 1 :=
  (complexHessian_catastropheD4Plus_all x y z p).2.2.2
/-- Complex Hessian determinant of `catastropheD4Plus`: $36 p_0 p_1 - z^2$. -/
theorem complexHessian_catastropheD4Plus_det (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    (complexHessian (catastropheD4Plus x y z) p).det = 36 * p 0 * p 1 - z ^ 2 := by
  rw [Matrix.det_fin_two, complexHessian_catastropheD4Plus_00,
    complexHessian_catastropheD4Plus_01, complexHessian_catastropheD4Plus_10,
    complexHessian_catastropheD4Plus_11]
  ring

private lemma complexHessian_catastropheD5_all (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD5 x y z w₀) p 0 0 = 12 * (p 0) ^ 2 + 2 * w₀ ∧
      complexHessian (catastropheD5 x y z w₀) p 0 1 = 2 * p 1 ∧
      complexHessian (catastropheD5 x y z w₀) p 1 0 = 2 * p 1 ∧
      complexHessian (catastropheD5 x y z w₀) p 1 1 = 2 * p 0 + 2 * z := by
  have hA : ∀ q : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt
        (fun r : EuclideanSpace ℂ (Fin 2) ↦ 4 * (r 0) ^ 3 + (r 1) ^ 2 + 2 * w₀ * r 0 + x)
        ((12 * (q 0) ^ 2 + 2 * w₀) • coordCLM (0 : Fin 2) +
          (2 * q 1) • coordCLM (1 : Fin 2)) q := fun q ↦
    ((hasFDerivAt_poly2D 0 4 0 0 0 0 1 (2 * w₀) 0 x q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)
  have hB : ∀ q : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun r : EuclideanSpace ℂ (Fin 2) ↦ 2 * r 0 * r 1 + 2 * z * r 1 + y)
        ((2 * q 1) • coordCLM (0 : Fin 2) +
          (2 * q 0 + 2 * z) • coordCLM (1 : Fin 2)) q := fun q ↦
    ((hasFDerivAt_poly2D 0 0 0 0 0 2 0 0 (2 * z) y q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_fderiv (clm2_eq fun _ _ ↦ by ring)
  exact complexHessian_fin_two_entries (hasFDerivAt_catastropheD5 x y z w₀) hA hB p

/-- Diagonal `(0, 0)` complex Hessian entry of `catastropheD5`. -/
theorem complexHessian_catastropheD5_00 (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD5 x y z w₀) p 0 0 = 12 * (p 0) ^ 2 + 2 * w₀ :=
  (complexHessian_catastropheD5_all x y z w₀ p).1
/-- Off-diagonal `(0, 1)` complex Hessian entry of `catastropheD5`. -/
theorem complexHessian_catastropheD5_01 (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD5 x y z w₀) p 0 1 = 2 * p 1 :=
  (complexHessian_catastropheD5_all x y z w₀ p).2.1
/-- Off-diagonal `(1, 0)` complex Hessian entry of `catastropheD5`. -/
theorem complexHessian_catastropheD5_10 (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD5 x y z w₀) p 1 0 = 2 * p 1 :=
  (complexHessian_catastropheD5_all x y z w₀ p).2.2.1
/-- Diagonal `(1, 1)` complex Hessian entry of `catastropheD5`. -/
theorem complexHessian_catastropheD5_11 (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    complexHessian (catastropheD5 x y z w₀) p 1 1 = 2 * p 0 + 2 * z :=
  (complexHessian_catastropheD5_all x y z w₀ p).2.2.2
/-- Complex Hessian determinant of `catastropheD5`. -/
theorem complexHessian_catastropheD5_det (x y z w₀ : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    (complexHessian (catastropheD5 x y z w₀) p).det =
      (12 * (p 0) ^ 2 + 2 * w₀) * (2 * p 0 + 2 * z) - 4 * (p 1) ^ 2 := by
  rw [Matrix.det_fin_two, complexHessian_catastropheD5_00, complexHessian_catastropheD5_01,
    complexHessian_catastropheD5_10, complexHessian_catastropheD5_11]
  ring

/-- Exact 2D critical-point Taylor expansion of `catastropheD4Minus` around a critical point. -/
theorem catastropheD4Minus_taylor_of_critical {x y z : ℂ} {p_j : EuclideanSpace ℂ (Fin 2)}
    (hcrit : IsHolomorphicCriticalPoint (catastropheD4Minus x y z) p_j)
    (Δ : EuclideanSpace ℂ (Fin 2)) :
    catastropheD4Minus x y z (p_j + Δ) = catastropheD4Minus x y z p_j +
      (1 / 2 : ℂ) * (∑ i : Fin 2, ∑ j : Fin 2,
        Δ i * complexHessian (catastropheD4Minus x y z) p_j i j * Δ j) +
      (Δ 0) ^ 3 - 3 * Δ 0 * (Δ 1) ^ 2 := by
  obtain ⟨hu, hv⟩ := (isHolomorphicCriticalPoint_catastropheD4Minus_iff x y z p_j).mp hcrit
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, catastropheD4Minus_apply,
    complexHessian_catastropheD4Minus_00, complexHessian_catastropheD4Minus_01,
    complexHessian_catastropheD4Minus_10, complexHessian_catastropheD4Minus_11]
  linear_combination (Δ 0) * hu + (Δ 1) * hv

/-- Exact 2D critical-point Taylor expansion of `catastropheD4Plus` around a critical point. -/
theorem catastropheD4Plus_taylor_of_critical {x y z : ℂ} {p_j : EuclideanSpace ℂ (Fin 2)}
    (hcrit : IsHolomorphicCriticalPoint (catastropheD4Plus x y z) p_j)
    (Δ : EuclideanSpace ℂ (Fin 2)) :
    catastropheD4Plus x y z (p_j + Δ) = catastropheD4Plus x y z p_j +
      (1 / 2 : ℂ) * (∑ i : Fin 2, ∑ j : Fin 2,
        Δ i * complexHessian (catastropheD4Plus x y z) p_j i j * Δ j) +
      (Δ 0) ^ 3 + (Δ 1) ^ 3 := by
  obtain ⟨hu, hv⟩ := (isHolomorphicCriticalPoint_catastropheD4Plus_iff x y z p_j).mp hcrit
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, catastropheD4Plus_apply,
    complexHessian_catastropheD4Plus_00, complexHessian_catastropheD4Plus_01,
    complexHessian_catastropheD4Plus_10, complexHessian_catastropheD4Plus_11]
  linear_combination (Δ 0) * hu + (Δ 1) * hv

/-- Exact 2D critical-point Taylor expansion of `catastropheD5` around a critical point. -/
theorem catastropheD5_taylor_of_critical {x y z w₀ : ℂ} {p_j : EuclideanSpace ℂ (Fin 2)}
    (hcrit : IsHolomorphicCriticalPoint (catastropheD5 x y z w₀) p_j)
    (Δ : EuclideanSpace ℂ (Fin 2)) :
    catastropheD5 x y z w₀ (p_j + Δ) = catastropheD5 x y z w₀ p_j +
      (1 / 2 : ℂ) * (∑ i : Fin 2, ∑ j : Fin 2,
        Δ i * complexHessian (catastropheD5 x y z w₀) p_j i j * Δ j) +
      4 * p_j 0 * (Δ 0) ^ 3 + Δ 0 * (Δ 1) ^ 2 + (Δ 0) ^ 4 := by
  obtain ⟨hu, hv⟩ := (isHolomorphicCriticalPoint_catastropheD5_iff x y z w₀ p_j).mp hcrit
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, catastropheD5_apply,
    complexHessian_catastropheD5_00, complexHessian_catastropheD5_01,
    complexHessian_catastropheD5_10, complexHessian_catastropheD5_11]
  linear_combination (Δ 0) * hu + (Δ 1) * hv

private lemma integrable_cexp_quadratic2D_mul_bound {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2)
    {P : EuclideanSpace ℝ (Fin 2) → ℂ} (hP_cont : Continuous P)
    {M : ℝ} {p q : ℕ}
    (hP_bound : ∀ Δ : EuclideanSpace ℝ (Fin 2), ‖P Δ‖ ≤ M * (1 + |Δ 0| ^ p) * (1 + |Δ 1| ^ q)) :
    Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) * P Δ := by
  let a : ℝ := (H 0 0).im
  let b : ℝ := (H 0 1).im
  let c : ℝ := (H 1 1).im
  let D : ℝ := a * c - b ^ 2
  have ha : 0 < a := hH₀
  have hD : 0 < D := hdet
  have hc : 0 < c := pos_of_mul_pos_right (by nlinarith [sq_nonneg b]) ha.le
  let α : ℝ := D / (4 * c)
  let β : ℝ := D / (4 * a)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hM : 0 ≤ M := by
    have h0 := (norm_nonneg (P 0)).trans (hP_bound 0)
    simp only [PiLp.zero_apply, abs_zero] at h0
    have h1p : (0 : ℝ) < (1 + (0 : ℝ) ^ p) * (1 + (0 : ℝ) ^ q) := by positivity
    nlinarith
  let f₁ : ℝ → ℝ := fun u ↦ (1 + |u| ^ p) * Real.exp (-α * u ^ 2)
  let f₂ : ℝ → ℝ := fun v ↦ (1 + |v| ^ q) * Real.exp (-β * v ^ 2)
  have hf₁ : Integrable f₁ := by
    have h1 : Integrable (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) := integrable_exp_neg_mul_sq hα
    have h2 : Integrable (fun u : ℝ ↦ |u| ^ p * Real.exp (-α * u ^ 2)) := by
      have hp_gt : (-1 : ℝ) < (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
      simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        (integrable_rpow_mul_exp_neg_mul_sq hα hp_gt).norm
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun u ↦ by dsimp [f₁]; ring)
  have hf₂ : Integrable f₂ := by
    have h1 : Integrable (fun v : ℝ ↦ Real.exp (-β * v ^ 2)) := integrable_exp_neg_mul_sq hβ
    have h2 : Integrable (fun v : ℝ ↦ |v| ^ q * Real.exp (-β * v ^ 2)) := by
      have hq_gt : (-1 : ℝ) < (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
      simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        (integrable_rpow_mul_exp_neg_mul_sq hβ hq_gt).norm
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun v ↦ by dsimp [f₂]; ring)
  have hprod : Integrable (fun u : ℝ × ℝ ↦ M * (f₁ u.1 * f₂ u.2)) :=
    (hf₁.mul_prod hf₂).const_mul M
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.measurePreserving_finTwoArrow volume)
  have hdom : Integrable (fun Δ : EuclideanSpace ℝ (Fin 2) ↦ M * (f₁ (Δ 0) * f₂ (Δ 1))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hprod
  have hmeas : AEStronglyMeasurable
      (fun Δ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * H i j * (Δ j : ℂ)) * P Δ) volume :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul (by fun_prop))).mul hP_cont).aestronglyMeasurable
  refine hdom.mono hmeas (Filter.Eventually.of_forall fun Δ ↦ ?_)
  have hre : ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * H i j * (Δ j : ℂ)).re =
      -(1 / 2) * (a * (Δ 0) ^ 2 + 2 * b * (Δ 0) * (Δ 1) + c * (Δ 1) ^ 2) := by
    simp only [Fin.sum_univ_two, hsym]
    simp only [a, b, c, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hquad_ge : (D / (2 * c)) * (Δ 0) ^ 2 + (D / (2 * a)) * (Δ 1) ^ 2 ≤
      a * (Δ 0) ^ 2 + 2 * b * (Δ 0) * (Δ 1) + c * (Δ 1) ^ 2 := by
    have hid : a * (Δ 0) ^ 2 + 2 * b * (Δ 0) * (Δ 1) + c * (Δ 1) ^ 2 -
        ((D / (2 * c)) * (Δ 0) ^ 2 + (D / (2 * a)) * (Δ 1) ^ 2) =
        (c * (Δ 1) + b * (Δ 0)) ^ 2 / (2 * c) + (a * (Δ 0) + b * (Δ 1)) ^ 2 / (2 * a) := by
      dsimp only [D]; field_simp [ha.ne', hc.ne']; ring
    have hnn : 0 ≤ (c * (Δ 1) + b * (Δ 0)) ^ 2 / (2 * c) +
        (a * (Δ 0) + b * (Δ 1)) ^ 2 / (2 * a) := by positivity
    linarith
  have hexp_le : ‖Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * H i j * (Δ j : ℂ))‖ ≤
      Real.exp (-α * (Δ 0) ^ 2) * Real.exp (-β * (Δ 1) ^ 2) := by
    rw [Complex.norm_exp, hre, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [show -α * (Δ 0) ^ 2 + -β * (Δ 1) ^ 2 =
      -(1 / 2) * ((D / (2 * c)) * (Δ 0) ^ 2 + (D / (2 * a)) * (Δ 1) ^ 2) by
      dsimp only [α, β]; ring]
    linarith
  calc
    ‖Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) * P Δ‖
      = ‖Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * H i j * (Δ j : ℂ))‖ * ‖P Δ‖ := norm_mul _ _
    _ ≤ (Real.exp (-α * (Δ 0) ^ 2) * Real.exp (-β * (Δ 1) ^ 2)) *
          (M * (1 + |Δ 0| ^ p) * (1 + |Δ 1| ^ q)) :=
        mul_le_mul hexp_le (hP_bound Δ) (norm_nonneg _) (by positivity)
    _ = M * (f₁ (Δ 0) * f₂ (Δ 1)) := by dsimp [f₁, f₂]; ring
    _ ≤ ‖M * (f₁ (Δ 0) * f₂ (Δ 1))‖ := Real.le_norm_self _

private lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (k n : ℕ) :
    (1 + x ^ k) ^ n ≤ 2 ^ n * (1 + x ^ (k * n)) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : 1 + x ^ k ≤ 2 := by linarith [pow_le_one₀ hx hx1 (n := k)]
    have hpow : (1 + x ^ k) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) h1 n
    have hxn : (1 : ℝ) ≤ 1 + x ^ (k * n) := by linarith [pow_nonneg hx (k * n)]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  · have hxk : 1 ≤ x ^ k := one_le_pow₀ hx1.le
    have h1 : 1 + x ^ k ≤ 2 * x ^ k := by linarith
    have hpow : (1 + x ^ k) ^ n ≤ (2 * x ^ k) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    rw [mul_pow, ← pow_mul] at hpow
    have hxn : x ^ (k * n) ≤ 1 + x ^ (k * n) := by linarith
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

/-- Any integrable odd perturbation $P(-\Delta) = -P(\Delta)$ integrated against a quadratic
complex Gaussian kernel over `EuclideanSpace ℝ (Fin 2)` vanishes by reflection
$\Delta \mapsto -\Delta$. -/
theorem integral_quadratic_gaussian_mul_odd_eq_zero (H : Matrix (Fin 2) (Fin 2) ℂ)
    {P : EuclideanSpace ℝ (Fin 2) → ℂ} (hP : ∀ Δ, P (-Δ) = -P Δ)
    (hint : Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) * P Δ) :
    (∫ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) * P Δ) = 0 := by
  let _ := hint
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun Δ ↦
    Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2, (Δ i : ℂ) * H i j * (Δ j : ℂ)) * P Δ
  have hodd : ∀ Δ : EuclideanSpace ℝ (Fin 2), g (-Δ) = -g Δ := fun Δ ↦ by
    dsimp only [g]
    have hq : (∑ i : Fin 2, ∑ j : Fin 2, ((-Δ) i : ℂ) * H i j * ((-Δ) j : ℂ)) =
        ∑ i : Fin 2, ∑ j : Fin 2, (Δ i : ℂ) * H i j * (Δ j : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [PiLp.neg_apply, Complex.ofReal_neg]; ring
    rw [hq, hP, mul_neg]
  have hneg : ∫ Δ : EuclideanSpace ℝ (Fin 2), g Δ = -(∫ Δ : EuclideanSpace ℝ (Fin 2), g Δ) := by
    conv_lhs => rw [← MeasureTheory.integral_neg_eq_self g volume]
    simp_rw [hodd, MeasureTheory.integral_neg]
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2), g Δ = 0 by
    linear_combination hneg)).resolve_left two_ne_zero

/-- Odd powers of the elliptic umbilic ($D_4^-$) cubic perturbation integrate to $0$ when `H` is
symmetric with positive-definite imaginary part. -/
theorem integral_catastropheD4Minus_cubic_odd_pow_eq_zero {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (m : ℕ) :
    (∫ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m + 1)) = 0 := by
  have hint : Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m + 1) := by
    refine integrable_cexp_quadratic2D_mul_bound hsym hH₀ hdet (by fun_prop)
      (M := 16 ^ (2 * m + 1)) (p := 3 * (2 * m + 1)) (q := 2 * (2 * m + 1)) fun Δ ↦ ?_
    have hbase : ‖(Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2‖ ≤
        4 * (1 + |Δ 0| ^ 3) * (1 + |Δ 1| ^ 2) := by
      have htri := norm_sub_le ((Δ 0 : ℂ) ^ 3) (3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2)
      simp only [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs] at htri
      have h1 : |Δ 0| ≤ 1 + |Δ 0| ^ 3 := by
        rcases le_or_gt |Δ 0| 1 with h | h
        · linarith [pow_nonneg (abs_nonneg (Δ 0)) 3]
        · have : |Δ 0| ≤ |Δ 0| ^ 3 := le_self_pow₀ h.le (by decide)
          linarith
      have h3 : 3 * |Δ 0| * |Δ 1| ^ 2 ≤ 3 * (1 + |Δ 0| ^ 3) * |Δ 1| ^ 2 := by gcongr
      nlinarith [sq_nonneg (Δ 1), pow_nonneg (abs_nonneg (Δ 0)) 3]
    calc
      ‖((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m + 1)‖
        = ‖(Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2‖ ^ (2 * m + 1) := norm_pow _ _
      _ ≤ (4 * (1 + |Δ 0| ^ 3) * (1 + |Δ 1| ^ 2)) ^ (2 * m + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hbase _
      _ = 4 ^ (2 * m + 1) * (1 + |Δ 0| ^ 3) ^ (2 * m + 1) * (1 + |Δ 1| ^ 2) ^ (2 * m + 1) := by
          rw [mul_pow, mul_pow]
      _ ≤ 4 ^ (2 * m + 1) * (2 ^ (2 * m + 1) * (1 + |Δ 0| ^ (3 * (2 * m + 1)))) *
            (2 ^ (2 * m + 1) * (1 + |Δ 1| ^ (2 * (2 * m + 1)))) := by
          gcongr
          · exact one_add_pow_le (abs_nonneg _) 3 _
          · exact one_add_pow_le (abs_nonneg _) 2 _
      _ = 16 ^ (2 * m + 1) * (1 + |Δ 0| ^ (3 * (2 * m + 1))) *
            (1 + |Δ 1| ^ (2 * (2 * m + 1))) := by
          rw [show (16 : ℝ) = 4 * 2 * 2 by norm_num, mul_pow, mul_pow]; ring
  refine integral_quadratic_gaussian_mul_odd_eq_zero H (fun Δ ↦ ?_) hint
  simp only [PiLp.neg_apply, Complex.ofReal_neg]
  rw [show (-(Δ 0 : ℂ)) ^ 3 - 3 * -(Δ 0 : ℂ) * (-(Δ 1 : ℂ)) ^ 2 =
      -((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) by ring]
  exact Odd.neg_pow ⟨m, rfl⟩ _

/-- Odd powers of the hyperbolic umbilic ($D_4^+$) cubic perturbation integrate to $0$ when `H` is
symmetric with positive-definite imaginary part. -/
theorem integral_catastropheD4Plus_cubic_odd_pow_eq_zero {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (m : ℕ) :
    (∫ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m + 1)) = 0 := by
  have hint : Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m + 1) := by
    refine integrable_cexp_quadratic2D_mul_bound hsym hH₀ hdet (by fun_prop)
      (M := 4 ^ (2 * m + 1)) (p := 3 * (2 * m + 1)) (q := 3 * (2 * m + 1)) fun Δ ↦ ?_
    have hbase : ‖(Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3‖ ≤
        (1 + |Δ 0| ^ 3) * (1 + |Δ 1| ^ 3) := by
      have htri := norm_add_le ((Δ 0 : ℂ) ^ 3) ((Δ 1 : ℂ) ^ 3)
      simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs] at htri
      nlinarith [pow_nonneg (abs_nonneg (Δ 0)) 3, pow_nonneg (abs_nonneg (Δ 1)) 3]
    calc
      ‖((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m + 1)‖
        = ‖(Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3‖ ^ (2 * m + 1) := norm_pow _ _
      _ ≤ ((1 + |Δ 0| ^ 3) * (1 + |Δ 1| ^ 3)) ^ (2 * m + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hbase _
      _ = (1 + |Δ 0| ^ 3) ^ (2 * m + 1) * (1 + |Δ 1| ^ 3) ^ (2 * m + 1) := mul_pow _ _ _
      _ ≤ (2 ^ (2 * m + 1) * (1 + |Δ 0| ^ (3 * (2 * m + 1)))) *
            (2 ^ (2 * m + 1) * (1 + |Δ 1| ^ (3 * (2 * m + 1)))) := by
          gcongr
          · exact one_add_pow_le (abs_nonneg _) 3 _
          · exact one_add_pow_le (abs_nonneg _) 3 _
      _ = 4 ^ (2 * m + 1) * (1 + |Δ 0| ^ (3 * (2 * m + 1))) *
            (1 + |Δ 1| ^ (3 * (2 * m + 1))) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  refine integral_quadratic_gaussian_mul_odd_eq_zero H (fun Δ ↦ ?_) hint
  simp only [PiLp.neg_apply, Complex.ofReal_neg]
  rw [show (-(Δ 0 : ℂ)) ^ 3 + (-(Δ 1 : ℂ)) ^ 3 = -((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) by ring]
  exact Odd.neg_pow ⟨m, rfl⟩ _

private lemma gaussian2D_integral_eq_two_pi_I_div_det {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hsym : complexHessian f p_j 1 0 = complexHessian f p_j 0 1)
    (hH₀ : 0 < (complexHessian f p_j 0 0).im)
    (hdet : 0 < (complexHessian f p_j 0 0).im * (complexHessian f p_j 1 1).im -
      (complexHessian f p_j 0 1).im ^ 2)
    (hbranch : 0 ≤ (complexHessian f p_j).det.im) :
    (∫ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian f p_j i j * (Δ j : ℂ))) =
      (2 * Real.pi * Complex.I) / (complexHessian f p_j).det ^ (1 / 2 : ℂ) := by
  have hg := oscillatoryGaussianIntegral_dim_two f p_j one_pos hsym hH₀ hdet hbranch
  rw [saddleGaussianTerm_def] at hg
  have hpref : oscillatoryPrefactor 2 1 = 1 / (2 * Real.pi * Complex.I) := by
    rw [oscillatoryPrefactor_def, Nat.cast_ofNat, Complex.ofReal_one, div_self two_ne_zero,
      Complex.cpow_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hexp_ne : Complex.exp (Complex.I * 1 * f p_j) ≠ 0 := Complex.exp_ne_zero _
  have hpull :
      (∫ u : EuclideanSpace ℝ (Fin 2), Complex.exp (Complex.I * 1 * (f p_j + (1 / 2 : ℂ) *
          ∑ p : Fin 2, ∑ q : Fin 2, (u p : ℂ) * complexHessian f p_j p q * (u q : ℂ)))) =
        Complex.exp (Complex.I * 1 * f p_j) *
          ∫ Δ : EuclideanSpace ℝ (Fin 2), Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * complexHessian f p_j i j * (Δ j : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext Δ
    rw [mul_add, Complex.exp_add]
    congr 2; ring
  rw [hpref, Complex.ofReal_one, hpull] at hg
  have hdiv := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I) *
    (z / Complex.exp (Complex.I * 1 * f p_j))) hg
  dsimp only at hdiv
  calc
    (∫ Δ : EuclideanSpace ℝ (Fin 2), Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian f p_j i j * (Δ j : ℂ))) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          (((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.exp (Complex.I * 1 * f p_j) *
            ∫ Δ : EuclideanSpace ℝ (Fin 2), Complex.exp ((Complex.I / 2) *
              ∑ i : Fin 2, ∑ j : Fin 2,
                (Δ i : ℂ) * complexHessian f p_j i j * (Δ j : ℂ)))) /
            Complex.exp (Complex.I * 1 * f p_j)) := by
      field_simp [h2piI, hexp_ne]
    _ = (2 * (Real.pi : ℂ) * Complex.I) *
          ((Complex.exp (Complex.I * 1 * f p_j) / (complexHessian f p_j).det ^ (1 / 2 : ℂ)) /
            Complex.exp (Complex.I * 1 * f p_j)) := hdiv
    _ = (2 * (Real.pi : ℂ) * Complex.I) / (complexHessian f p_j).det ^ (1 / 2 : ℂ) := by
      field_simp [hexp_ne]

/-- Integral representation of the $m$-th elliptic umbilic ($D_4^-$) transseries coefficient
$T_{D_4^-, m}^{(j)}$ around a critical point $p_j$. -/
def ellipticUmbilicTransseriesIntegralCoeff (x y z : ℂ) (p_j : EuclideanSpace ℂ (Fin 2))
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
    Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
      ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m)
/-- Unapplied definitional form of `ellipticUmbilicTransseriesIntegralCoeff`. -/
theorem ellipticUmbilicTransseriesIntegralCoeff_def :
    ellipticUmbilicTransseriesIntegralCoeff = fun x y z p_j m ↦
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
          ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m) := by rfl
/-- Evaluation of `ellipticUmbilicTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem ellipticUmbilicTransseriesIntegralCoeff_apply
    (x y z : ℂ) (p_j : EuclideanSpace ℂ (Fin 2)) (m : ℕ) :
    ellipticUmbilicTransseriesIntegralCoeff x y z p_j m =
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
          ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m) := by rfl
/-- Leading $m = 0$ term of `ellipticUmbilicTransseriesIntegralCoeff`. -/
theorem ellipticUmbilicTransseriesIntegralCoeff_zero {x y z : ℂ} {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD4Minus x y z) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD4Minus x y z) p_j 0 0).im *
        (complexHessian (catastropheD4Minus x y z) p_j 1 1).im -
      (complexHessian (catastropheD4Minus x y z) p_j 0 1).im ^ 2)
    (hbranch : 0 ≤ (complexHessian (catastropheD4Minus x y z) p_j).det.im) :
    ellipticUmbilicTransseriesIntegralCoeff x y z p_j 0 =
      (2 * Real.pi * Complex.I) /
        (complexHessian (catastropheD4Minus x y z) p_j).det ^ (1 / 2 : ℂ) := by
  have hsym : complexHessian (catastropheD4Minus x y z) p_j 1 0 =
      complexHessian (catastropheD4Minus x y z) p_j 0 1 := by
    rw [complexHessian_catastropheD4Minus_10, complexHessian_catastropheD4Minus_01]
  rw [ellipticUmbilicTransseriesIntegralCoeff_apply]
  simp only [pow_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  exact gaussian2D_integral_eq_two_pi_I_div_det hsym hH₀ hdet hbranch

/-- Integral representation of the $m$-th hyperbolic umbilic ($D_4^+$) transseries coefficient
$T_{D_4^+, m}^{(j)}$ around a critical point $p_j$. -/
def hyperbolicUmbilicTransseriesIntegralCoeff (x y z : ℂ) (p_j : EuclideanSpace ℂ (Fin 2))
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
    Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
      ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m)
/-- Unapplied definitional form of `hyperbolicUmbilicTransseriesIntegralCoeff`. -/
theorem hyperbolicUmbilicTransseriesIntegralCoeff_def :
    hyperbolicUmbilicTransseriesIntegralCoeff = fun x y z p_j m ↦
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
          ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m) := by rfl
/-- Evaluation of `hyperbolicUmbilicTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem hyperbolicUmbilicTransseriesIntegralCoeff_apply
    (x y z : ℂ) (p_j : EuclideanSpace ℂ (Fin 2)) (m : ℕ) :
    hyperbolicUmbilicTransseriesIntegralCoeff x y z p_j m =
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
          ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m) := by rfl
/-- Leading $m = 0$ term of `hyperbolicUmbilicTransseriesIntegralCoeff`. -/
theorem hyperbolicUmbilicTransseriesIntegralCoeff_zero {x y z : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD4Plus x y z) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD4Plus x y z) p_j 0 0).im *
        (complexHessian (catastropheD4Plus x y z) p_j 1 1).im -
      (complexHessian (catastropheD4Plus x y z) p_j 0 1).im ^ 2)
    (hbranch : 0 ≤ (complexHessian (catastropheD4Plus x y z) p_j).det.im) :
    hyperbolicUmbilicTransseriesIntegralCoeff x y z p_j 0 =
      (2 * Real.pi * Complex.I) /
        (complexHessian (catastropheD4Plus x y z) p_j).det ^ (1 / 2 : ℂ) := by
  have hsym : complexHessian (catastropheD4Plus x y z) p_j 1 0 =
      complexHessian (catastropheD4Plus x y z) p_j 0 1 := by
    rw [complexHessian_catastropheD4Plus_10, complexHessian_catastropheD4Plus_01]
  rw [hyperbolicUmbilicTransseriesIntegralCoeff_apply]
  simp only [pow_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  exact gaussian2D_integral_eq_two_pi_I_div_det hsym hH₀ hdet hbranch

/-- Integral representation of the $m$-th parabolic umbilic ($D_5$) transseries coefficient
$T_{D_5, m}^{(j)}$ around a critical point $p_j$. -/
def parabolicUmbilicTransseriesIntegralCoeff (x y z w₀ : ℂ) (p_j : EuclideanSpace ℂ (Fin 2))
    (k : ℝ) (m : ℕ) : ℂ :=
  (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
    Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
      ((4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
        (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m
/-- Unapplied definitional form of `parabolicUmbilicTransseriesIntegralCoeff`. -/
theorem parabolicUmbilicTransseriesIntegralCoeff_def :
    parabolicUmbilicTransseriesIntegralCoeff =
      fun (x y z w₀ : ℂ) (p_j : EuclideanSpace ℂ (Fin 2)) (k : ℝ) (m : ℕ) ↦
        (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
          Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
            ((4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
              (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m := by rfl
/-- Evaluation of `parabolicUmbilicTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem parabolicUmbilicTransseriesIntegralCoeff_apply
    (x y z w₀ : ℂ) (p_j : EuclideanSpace ℂ (Fin 2)) (k : ℝ) (m : ℕ) :
    parabolicUmbilicTransseriesIntegralCoeff x y z w₀ p_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
          ((4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
            (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m := by rfl
/-- Leading $m = 0$ term of `parabolicUmbilicTransseriesIntegralCoeff`. -/
theorem parabolicUmbilicTransseriesIntegralCoeff_zero {x y z w₀ : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD5 x y z w₀) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD5 x y z w₀) p_j 0 0).im *
        (complexHessian (catastropheD5 x y z w₀) p_j 1 1).im -
      (complexHessian (catastropheD5 x y z w₀) p_j 0 1).im ^ 2)
    (hbranch : 0 ≤ (complexHessian (catastropheD5 x y z w₀) p_j).det.im) (k : ℝ) :
    parabolicUmbilicTransseriesIntegralCoeff x y z w₀ p_j k 0 =
      (2 * Real.pi * Complex.I) /
        (complexHessian (catastropheD5 x y z w₀) p_j).det ^ (1 / 2 : ℂ) := by
  have hsym : complexHessian (catastropheD5 x y z w₀) p_j 1 0 =
      complexHessian (catastropheD5 x y z w₀) p_j 0 1 := by
    rw [complexHessian_catastropheD5_10, complexHessian_catastropheD5_01]
  rw [parabolicUmbilicTransseriesIntegralCoeff_apply]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  exact gaussian2D_integral_eq_two_pi_I_div_det hsym hH₀ hdet hbranch

/-! ### 5. Two-Dimensional Complex Gaussian Moments, Wick Recurrences,
  and General-$m$ Evaluations -/

/-- Two-dimensional complex Gaussian monomial moment
$\int_{\mathbb{R}^2} \exp(\frac{i}{2} \Delta^\top H \Delta)\, \Delta_0^p \Delta_1^q \,
\mathrm{d}\Delta$. -/
def gaussian2DMoment (H : Matrix (Fin 2) (Fin 2) ℂ) (p q : ℕ) : ℂ :=
  ∫ Δ : EuclideanSpace ℝ (Fin 2),
    Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * H i j * (Δ j : ℂ)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q

/-- Unapplied definitional form of `gaussian2DMoment`. -/
theorem gaussian2DMoment_def (H : Matrix (Fin 2) (Fin 2) ℂ) :
    gaussian2DMoment H = fun p q ↦
      ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * H i j * (Δ j : ℂ)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q := by rfl

/-- Evaluation of `gaussian2DMoment`. -/
@[simp, grind =]
theorem gaussian2DMoment_apply (H : Matrix (Fin 2) (Fin 2) ℂ) (p q : ℕ) :
    gaussian2DMoment H p q =
      ∫ Δ : EuclideanSpace ℝ (Fin 2),
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * H i j * (Δ j : ℂ)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q := by rfl

private def euclid2ToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclid2ToProd :
    MeasurePreserving euclid2ToProd volume volume := by
  rw [Measure.volume_eq_prod]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.measurePreserving_finTwoArrow volume)

private lemma quad2D_sum_eq {H : Matrix (Fin 2) (Fin 2) ℂ} (hsym : H 1 0 = H 0 1)
    (Δ : EuclideanSpace ℝ (Fin 2)) :
    (∑ i : Fin 2, ∑ j : Fin 2, (Δ i : ℂ) * H i j * (Δ j : ℂ)) =
      H 0 0 * (Δ 0 : ℂ) ^ 2 + 2 * H 0 1 * (Δ 0 : ℂ) * (Δ 1 : ℂ) + H 1 1 * (Δ 1 : ℂ) ^ 2 := by
  simp only [Fin.sum_univ_two, hsym]; ring

/-- General monomial integrability against a 2D complex Gaussian kernel on
`EuclideanSpace ℝ (Fin 2)` whenever `H` is symmetric with positive-definite imaginary part. -/
theorem integrable_cexp_quadratic2D_mul_monomial {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q := by
  have hint := integrable_cexp_quadratic2D_mul_bound hsym hH₀ hdet
    (P := fun Δ : EuclideanSpace ℝ (Fin 2) ↦ (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q) (by fun_prop)
    (M := 1) (p := p) (q := q) fun Δ ↦ by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, one_mul]
      have h0 : |Δ 0| ^ p ≤ 1 + |Δ 0| ^ p := by linarith
      have h1 : |Δ 1| ^ q ≤ 1 + |Δ 1| ^ q := by linarith
      exact mul_le_mul h0 h1 (pow_nonneg (abs_nonneg _) _) (by positivity)
  exact hint.congr (Filter.Eventually.of_forall fun Δ ↦ by ring)

/-- General monomial integrability against a 2D complex Gaussian kernel on $\mathbb{R} \times
\mathbb{R}$ whenever `H` is symmetric with positive-definite imaginary part. -/
theorem integrable_cexp_quadratic2D_prod_mul_monomial {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    Integrable fun x : ℝ × ℝ ↦
      Complex.exp ((Complex.I / 2) *
        (H 0 0 * (x.1 : ℂ) ^ 2 + 2 * H 0 1 * (x.1 : ℂ) * (x.2 : ℂ) +
          H 1 1 * (x.2 : ℂ) ^ 2)) * (x.1 : ℂ) ^ p * (x.2 : ℂ) ^ q := by
  have he := measurePreserving_euclid2ToProd
  rw [← he.integrable_comp_emb euclid2ToProd.measurableEmbedding]
  refine (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet p q).congr
    (Filter.Eventually.of_forall fun Δ ↦ ?_)
  change (fun Δ : EuclideanSpace ℝ (Fin 2) ↦ _) Δ = _
  dsimp only
  rw [quad2D_sum_eq hsym]
  rfl

/-- Product-measure formula for `gaussian2DMoment H p q` on $\mathbb{R} \times \mathbb{R}$. -/
theorem gaussian2DMoment_eq_integral_prod {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (p q : ℕ) :
    gaussian2DMoment H p q =
      ∫ x : ℝ × ℝ,
        Complex.exp ((Complex.I / 2) *
          (H 0 0 * (x.1 : ℂ) ^ 2 + 2 * H 0 1 * (x.1 : ℂ) * (x.2 : ℂ) +
            H 1 1 * (x.2 : ℂ) ^ 2)) * (x.1 : ℂ) ^ p * (x.2 : ℂ) ^ q := by
  rw [gaussian2DMoment_apply, ← measurePreserving_euclid2ToProd.integral_comp'
    (g := fun x : ℝ × ℝ ↦
      Complex.exp ((Complex.I / 2) *
        (H 0 0 * (x.1 : ℂ) ^ 2 + 2 * H 0 1 * (x.1 : ℂ) * (x.2 : ℂ) +
          H 1 1 * (x.2 : ℂ) ^ 2)) * (x.1 : ℂ) ^ p * (x.2 : ℂ) ^ q)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Δ ↦ ?_)
  change Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
      (Δ i : ℂ) * H i j * (Δ j : ℂ)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q =
    Complex.exp ((Complex.I / 2) *
      (H 0 0 * (Δ 0 : ℂ) ^ 2 + 2 * H 0 1 * (Δ 0 : ℂ) * (Δ 1 : ℂ) +
        H 1 1 * (Δ 1 : ℂ) ^ 2)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q
  rw [quad2D_sum_eq hsym]

/-- Every odd total-degree 2D complex Gaussian moment vanishes when `H` is symmetric with
positive-definite imaginary part. -/
theorem gaussian2DMoment_odd_eq_zero {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) {p q : ℕ} (hodd : Odd (p + q)) :
    gaussian2DMoment H p q = 0 := by
  rw [gaussian2DMoment_apply]
  have hrew : (fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * H i j * (Δ j : ℂ)) * (Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q) =
      fun Δ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
          (Δ i : ℂ) * H i j * (Δ j : ℂ)) * ((Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q) :=
    funext fun Δ ↦ mul_assoc _ _ _
  rw [hrew]
  refine integral_quadratic_gaussian_mul_odd_eq_zero H (fun Δ ↦ ?_) ?_
  · simp only [PiLp.neg_apply, Complex.ofReal_neg]
    rw [neg_eq_neg_one_mul (Δ 0 : ℂ), neg_eq_neg_one_mul (Δ 1 : ℂ), mul_pow, mul_pow]
    calc
      ((-1 : ℂ) ^ p * (Δ 0 : ℂ) ^ p) * ((-1 : ℂ) ^ q * (Δ 1 : ℂ) ^ q) =
          (-1 : ℂ) ^ (p + q) * ((Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q) := by rw [pow_add]; ring
      _ = -((Δ 0 : ℂ) ^ p * (Δ 1 : ℂ) ^ q) := by rw [hodd.neg_one_pow]; ring
  · rw [← hrew]; exact integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet p q

private lemma det_ne_zero_of_im_pos_def {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) : H.det ≠ 0 := by
  intro h0
  rw [Matrix.det_fin_two, hsym] at h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hid : ((H 0 0).re ^ 2 + (H 0 0).im ^ 2) *
      ((H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) +
      ((H 0 0).im * (H 0 1).re - (H 0 0).re * (H 0 1).im) ^ 2 = 0 := by
    linear_combination -(H 0 0).im ^ 2 * hre + (H 0 0).re * (H 0 0).im * him
  have hpos : 0 < ((H 0 0).re ^ 2 + (H 0 0).im ^ 2) *
      ((H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) := by positivity
  nlinarith [sq_nonneg ((H 0 0).im * (H 0 1).re - (H 0 0).re * (H 0 1).im)]

private lemma integrable_slice_u {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH₀ : 0 < (H 0 0).im) (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2)
    (v : ℝ) (k : ℕ) :
    Integrable fun u : ℝ ↦
      Complex.exp ((Complex.I / 2) *
        (H 0 0 * (u : ℂ) ^ 2 + 2 * H 0 1 * (u : ℂ) * (v : ℂ) + H 1 1 * (v : ℂ) ^ 2)) *
        (u : ℂ) ^ k := by
  let a : ℝ := (H 0 0).im; let b : ℝ := (H 0 1).im; let c : ℝ := (H 1 1).im
  let D : ℝ := a * c - b ^ 2
  have hc : 0 < c := pos_of_mul_pos_right (by nlinarith [sq_nonneg b]) hH₀.le
  let α : ℝ := D / (4 * c)
  have hα : 0 < α := by dsimp [α, D]; positivity
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (integrable_rpow_mul_exp_neg_mul_sq hα hk_gt).norm.mono
    ((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul
      (Complex.continuous_ofReal.pow k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hre : ((Complex.I / 2) *
      (H 0 0 * (u : ℂ) ^ 2 + 2 * H 0 1 * (u : ℂ) * (v : ℂ) + H 1 1 * (v : ℂ) ^ 2)).re =
      -(1 / 2) * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
    simp only [a, b, c, sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hq : (D / (2 * c)) * u ^ 2 ≤ a * u ^ 2 + 2 * b * u * v + c * v ^ 2 := by
    have hid : a * u ^ 2 + 2 * b * u * v + c * v ^ 2 - (D / (2 * c)) * u ^ 2 =
        (c * v + b * u) ^ 2 / c + (D / (2 * c)) * u ^ 2 := by
      dsimp only [D]; field_simp [hc.ne']; ring
    have hnn : 0 ≤ (c * v + b * u) ^ 2 / c + (D / (2 * c)) * u ^ 2 := by positivity
    linarith
  rw [Real.rpow_natCast, norm_mul, Complex.norm_exp, hre, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, norm_norm, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg _) _)
  rw [show -α * u ^ 2 = -(1 / 2) * ((D / (2 * c)) * u ^ 2) by dsimp [α]; ring]
  linarith

private lemma gaussian2DMoment_ibp_u {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    H 0 0 * gaussian2DMoment H (p + 1) q + H 0 1 * gaussian2DMoment H p (q + 1) =
      Complex.I * (p : ℂ) * gaussian2DMoment H (p - 1) q := by
  let E : ℝ → ℝ → ℂ := fun u v ↦ Complex.exp ((Complex.I / 2) *
    (H 0 0 * (u : ℂ) ^ 2 + 2 * H 0 1 * (u : ℂ) * (v : ℂ) + H 1 1 * (v : ℂ) ^ 2))
  have hslice : ∀ v : ℝ,
      ∫ u : ℝ, (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ)) * (E u v * (u : ℂ) ^ p) =
        Complex.I * (p : ℂ) * ∫ u : ℝ, E u v * (u : ℂ) ^ (p - 1) := fun v ↦ by
    let f : ℝ → ℂ := fun u ↦ (u : ℂ) ^ p
    let f' : ℝ → ℂ := fun u ↦ (p : ℂ) * (u : ℂ) ^ (p - 1)
    let g : ℝ → ℂ := fun u ↦ E u v
    let g' : ℝ → ℂ := fun u ↦ Complex.I * (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ)) * E u v
    have hf_d : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
      simpa [f, f'] using (hasDerivAt_pow p (u : ℂ)).comp_ofReal
    have hg_d : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have hpoly : HasDerivAt
          (fun w : ℝ ↦ (Complex.I / 2) *
            (H 0 0 * (w : ℂ) ^ 2 + 2 * H 0 1 * (w : ℂ) * (v : ℂ) + H 1 1 * (v : ℂ) ^ 2))
          (Complex.I * (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ))) u := by
        have h1 := ((hasDerivAt_pow 2 (u : ℂ)).const_mul (H 0 0)).comp_ofReal
        have h2 := (((hasDerivAt_id (u : ℂ)).const_mul (2 * H 0 1)).mul_const (v : ℂ)).comp_ofReal
        have h3 := hasDerivAt_const u (H 1 1 * (v : ℂ) ^ 2)
        exact (((h1.add h2).add h3).const_mul (Complex.I / 2)).congr_deriv (by push_cast; ring)
      exact hpoly.cexp.congr_deriv (by dsimp [g', E]; ring)
    have hfg' : Integrable (f * g') := by
      have h1 := (integrable_slice_u hH₀ hdet v (p + 1)).const_mul (Complex.I * H 0 0)
      have h2 := (integrable_slice_u hH₀ hdet v p).const_mul (Complex.I * H 0 1 * (v : ℂ))
      exact (h1.add h2).congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp [f, g', E]; rw [pow_succ]; ring)
    have hf'g : Integrable (f' * g) :=
      ((integrable_slice_u hH₀ hdet v (p - 1)).const_mul (p : ℂ)).congr
        (Filter.Eventually.of_forall fun u ↦ by dsimp [f', g, E]; ring)
    have hfg : Integrable (f * g) :=
      (integrable_slice_u hH₀ hdet v p).congr
        (Filter.Eventually.of_forall fun u ↦ by dsimp [f, g, E]; ring)
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun u _ ↦ hf_d u) (fun u _ ↦ hg_d u) hfg' hf'g hfg
    have hmul : ∫ u : ℝ, f u * g' u =
        Complex.I * ∫ u : ℝ, (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ)) * (E u v * (u : ℂ) ^ p) := by
      rw [← integral_const_mul]; congr 1; ext u; dsimp [f, g']; ring
    have hrhs : ∫ u : ℝ, f' u * g u = (p : ℂ) * ∫ u : ℝ, E u v * (u : ℂ) ^ (p - 1) := by
      rw [← integral_const_mul]; congr 1; ext u; dsimp [f', g]; ring
    rw [hmul, hrhs] at hibp
    have hmulI := congrArg (fun z : ℂ ↦ -Complex.I * z) hibp
    calc
      ∫ u : ℝ, (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ)) * (E u v * (u : ℂ) ^ p) =
          -Complex.I * (Complex.I *
            ∫ u : ℝ, (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ)) * (E u v * (u : ℂ) ^ p)) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * -((p : ℂ) * ∫ u : ℝ, E u v * (u : ℂ) ^ (p - 1)) := hmulI
      _ = Complex.I * (p : ℂ) * ∫ u : ℝ, E u v * (u : ℂ) ^ (p - 1) := by ring
  have hprod : ∀ a b : ℕ, gaussian2DMoment H a b =
      ∫ v : ℝ, ∫ u : ℝ, E u v * (u : ℂ) ^ a * (v : ℂ) ^ b := fun a b ↦ by
    rw [gaussian2DMoment_eq_integral_prod hsym a b, Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.integral_prod_symm _
      (Measure.volume_eq_prod ℝ ℝ ▸ integrable_cexp_quadratic2D_prod_mul_monomial hsym hH₀ hdet a b)
  rw [hprod (p + 1) q, hprod p (q + 1), hprod (p - 1) q]
  have hv1 : Integrable fun v : ℝ ↦ ∫ u : ℝ, E u v * (u : ℂ) ^ (p + 1) * (v : ℂ) ^ q :=
    (Measure.volume_eq_prod ℝ ℝ ▸
      integrable_cexp_quadratic2D_prod_mul_monomial hsym hH₀ hdet (p + 1) q).swap.integral_prod_left
  have hv2 : Integrable fun v : ℝ ↦ ∫ u : ℝ, E u v * (u : ℂ) ^ p * (v : ℂ) ^ (q + 1) :=
    (Measure.volume_eq_prod ℝ ℝ ▸
      integrable_cexp_quadratic2D_prod_mul_monomial hsym hH₀ hdet p (q + 1)).swap.integral_prod_left
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hv1.const_mul _) (hv2.const_mul _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hu1 := (integrable_slice_u hH₀ hdet v (p + 1)).mul_const (H 0 0 * (v : ℂ) ^ q)
  have hu2 := (integrable_slice_u hH₀ hdet v p).mul_const (H 0 1 * (v : ℂ) ^ (q + 1))
  have hlhs : H 0 0 * (∫ u : ℝ, E u v * (u : ℂ) ^ (p + 1) * (v : ℂ) ^ q) +
      H 0 1 * (∫ u : ℝ, E u v * (u : ℂ) ^ p * (v : ℂ) ^ (q + 1)) =
      (v : ℂ) ^ q * ∫ u : ℝ, (H 0 0 * (u : ℂ) + H 0 1 * (v : ℂ)) * (E u v * (u : ℂ) ^ p) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · congr 1; ext u; rw [pow_succ, pow_succ]; ring
    · exact hu1.congr (Filter.Eventually.of_forall fun u ↦ by ring)
    · exact hu2.congr (Filter.Eventually.of_forall fun u ↦ by ring)
  rw [hlhs, hslice v, mul_left_comm, ← integral_const_mul]
  congr 1; congr 1; ext u; ring

private lemma gaussian2DMoment_swap {H : Matrix (Fin 2) (Fin 2) ℂ} (hsym : H 1 0 = H 0 1)
    (hH₀ : 0 < (H 0 0).im) (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    let H' : Matrix (Fin 2) (Fin 2) ℂ := !![H 1 1, H 0 1; H 0 1, H 0 0]
    gaussian2DMoment H p q = gaussian2DMoment H' q p := by
  intro H'
  have hsym' : H' 1 0 = H' 0 1 := rfl
  have hc : 0 < (H' 0 0).im := by
    change 0 < (H 1 1).im
    exact pos_of_mul_pos_right (by nlinarith [sq_nonneg (H 0 1).im]) hH₀.le
  have hdet' : 0 < (H' 0 0).im * (H' 1 1).im - (H' 0 1).im ^ 2 := by
    simpa [H', mul_comm] using hdet
  rw [gaussian2DMoment_eq_integral_prod hsym p q, gaussian2DMoment_eq_integral_prod hsym' q p,
    Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.integral_prod _
      (Measure.volume_eq_prod ℝ ℝ ▸
        integrable_cexp_quadratic2D_prod_mul_monomial hsym hH₀ hdet p q),
    MeasureTheory.integral_prod_symm _
      (Measure.volume_eq_prod ℝ ℝ ▸
        integrable_cexp_quadratic2D_prod_mul_monomial hsym' hc hdet' q p)]
  congr 1; ext u; congr 1; ext v
  have hq : H 0 0 * (u : ℂ) ^ 2 + 2 * H 0 1 * (u : ℂ) * (v : ℂ) + H 1 1 * (v : ℂ) ^ 2 =
      H' 0 0 * (v : ℂ) ^ 2 + 2 * H' 0 1 * (v : ℂ) * (u : ℂ) + H' 1 1 * (u : ℂ) ^ 2 := by
    dsimp only [H', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hq]; ring

private lemma gaussian2DMoment_ibp_v {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    H 0 1 * gaussian2DMoment H (p + 1) q + H 1 1 * gaussian2DMoment H p (q + 1) =
      Complex.I * (q : ℂ) * gaussian2DMoment H p (q - 1) := by
  let H' : Matrix (Fin 2) (Fin 2) ℂ := !![H 1 1, H 0 1; H 0 1, H 0 0]
  have hsym' : H' 1 0 = H' 0 1 := rfl
  have hc : 0 < (H' 0 0).im := by
    change 0 < (H 1 1).im
    exact pos_of_mul_pos_right (by nlinarith [sq_nonneg (H 0 1).im]) hH₀.le
  have hdet' : 0 < (H' 0 0).im * (H' 1 1).im - (H' 0 1).im ^ 2 := by
    simpa [H', mul_comm] using hdet
  have h := gaussian2DMoment_ibp_u hsym' hc hdet' q p
  rw [← gaussian2DMoment_swap hsym hH₀ hdet p (q + 1),
    ← gaussian2DMoment_swap hsym hH₀ hdet (p + 1) q,
    ← gaussian2DMoment_swap hsym hH₀ hdet p (q - 1)] at h
  dsimp only [H', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linear_combination h

/-- **2D Complex Gaussian Wick Recurrence (first index)**: for any symmetric $2 \times 2$ complex
Hessian $H$ with positive-definite imaginary part, `gaussian2DMoment H (p + 1) q` reduces to
lower-degree moments via the inverse Hessian $(i H^{-1})$. -/
theorem gaussian2DMoment_succ_left {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    gaussian2DMoment H (p + 1) q =
      (Complex.I / H.det) *
        (H 1 1 * (p : ℂ) * gaussian2DMoment H (p - 1) q -
          H 0 1 * (q : ℂ) * gaussian2DMoment H p (q - 1)) := by
  have hd : H.det ≠ 0 := det_ne_zero_of_im_pos_def hsym hH₀ hdet
  have hu := gaussian2DMoment_ibp_u hsym hH₀ hdet p q
  have hv := gaussian2DMoment_ibp_v hsym hH₀ hdet p q
  have hmul : H.det * gaussian2DMoment H (p + 1) q =
      Complex.I * (H 1 1 * (p : ℂ) * gaussian2DMoment H (p - 1) q -
        H 0 1 * (q : ℂ) * gaussian2DMoment H p (q - 1)) := by
    rw [Matrix.det_fin_two, hsym]; linear_combination H 1 1 * hu - H 0 1 * hv
  field_simp [hd]
  linear_combination hmul

/-- **2D Complex Gaussian Wick Recurrence (second index)**: for any symmetric $2 \times 2$ complex
Hessian $H$ with positive-definite imaginary part, `gaussian2DMoment H p (q + 1)` reduces to
lower-degree moments via the inverse Hessian $(i H^{-1})$. -/
theorem gaussian2DMoment_succ_right {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : H 1 0 = H 0 1) (hH₀ : 0 < (H 0 0).im)
    (hdet : 0 < (H 0 0).im * (H 1 1).im - (H 0 1).im ^ 2) (p q : ℕ) :
    gaussian2DMoment H p (q + 1) =
      (Complex.I / H.det) *
        (-H 0 1 * (p : ℂ) * gaussian2DMoment H (p - 1) q +
          H 0 0 * (q : ℂ) * gaussian2DMoment H p (q - 1)) := by
  have hd : H.det ≠ 0 := det_ne_zero_of_im_pos_def hsym hH₀ hdet
  have hu := gaussian2DMoment_ibp_u hsym hH₀ hdet p q
  have hv := gaussian2DMoment_ibp_v hsym hH₀ hdet p q
  have hmul : H.det * gaussian2DMoment H p (q + 1) =
      Complex.I * (-H 0 1 * (p : ℂ) * gaussian2DMoment H (p - 1) q +
        H 0 0 * (q : ℂ) * gaussian2DMoment H p (q - 1)) := by
    rw [Matrix.det_fin_two, hsym]; linear_combination -H 0 1 * hu + H 0 0 * hv
  field_simp [hd]
  linear_combination hmul

private lemma sum_range_even_eq_2d (m : ℕ) (f : ℕ → ℂ) (hodd : ∀ r, Odd r → f r = 0) :
    ∑ r ∈ Finset.range (m + 1), f r = ∑ j ∈ Finset.range (m / 2 + 1), f (2 * j) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Even]
  have hzero : ∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ ¬ Even r), f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ hodd r (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hr).2)
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hj
    exact ⟨by omega, ⟨j, by ring⟩⟩
  · intro j₁ _ j₂ _ h; omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨j, hj⟩ := hr.2
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩

private lemma integrable_finset_sum_2d {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_2d {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x : EuclideanSpace ℝ (Fin 2), f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_2d s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [hrew, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- General-$m$ 2D Lebesgue integrability of the elliptic umbilic ($D_4^-$) transseries integrand
whenever the complex Hessian imaginary part is positive definite. -/
theorem integrable_ellipticUmbilicTransseriesIntegrand {x y z : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD4Minus x y z) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD4Minus x y z) p_j 0 0).im *
        (complexHessian (catastropheD4Minus x y z) p_j 1 1).im -
      (complexHessian (catastropheD4Minus x y z) p_j 0 1).im ^ 2) (m : ℕ) :
    Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m) := by
  have hsym : complexHessian (catastropheD4Minus x y z) p_j 1 0 =
      complexHessian (catastropheD4Minus x y z) p_j 0 1 := by
    rw [complexHessian_catastropheD4Minus_10, complexHessian_catastropheD4Minus_01]
  have hrew : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (((2 * m).choose r : ℂ) * (-3 : ℂ) ^ (2 * m - r)) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (3 * r + (2 * m - r)) * (Δ 1 : ℂ) ^ (2 * (2 * m - r))) := fun Δ ↦ by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show -(3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) = (-3 : ℂ) * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2 by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  simp_rw [hrew]
  exact integrable_finset_sum_2d _ fun r _ ↦
    (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _

/-- General-$m$ moment expansion of `ellipticUmbilicTransseriesIntegralCoeff` in terms of
`gaussian2DMoment`. -/
theorem ellipticUmbilicTransseriesIntegralCoeff_eq_sum {x y z : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD4Minus x y z) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD4Minus x y z) p_j 0 0).im *
        (complexHessian (catastropheD4Minus x y z) p_j 1 1).im -
      (complexHessian (catastropheD4Minus x y z) p_j 0 1).im ^ 2) (m : ℕ) :
    let H := complexHessian (catastropheD4Minus x y z) p_j
    ellipticUmbilicTransseriesIntegralCoeff x y z p_j m =
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
        ∑ r ∈ Finset.range (2 * m + 1),
          ((2 * m).choose r : ℂ) * (-3 : ℂ) ^ (2 * m - r) *
            gaussian2DMoment H (2 * m + 2 * r) (4 * m - 2 * r) := by
  intro H
  have hsym : H 1 0 = H 0 1 := by
    dsimp only [H]; rw [complexHessian_catastropheD4Minus_10, complexHessian_catastropheD4Minus_01]
  rw [ellipticUmbilicTransseriesIntegralCoeff_apply]
  congr 1
  have hrew : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD4Minus x y z) p_j i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 - 3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (((2 * m).choose r : ℂ) * (-3 : ℂ) ^ (2 * m - r)) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (3 * r + (2 * m - r)) * (Δ 1 : ℂ) ^ (2 * (2 * m - r))) := fun Δ ↦ by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show -(3 * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) = (-3 : ℂ) * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2 by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; dsimp only [H]; ring
  simp_rw [hrew]
  rw [integral_finset_sum_2d _ fun r _ ↦
    (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ 2 * m := by rw [Finset.mem_range] at hr; omega
  rw [integral_const_mul, show 3 * r + (2 * m - r) = 2 * m + 2 * r by omega,
    show 2 * (2 * m - r) = 4 * m - 2 * r by omega, gaussian2DMoment_apply]

/-- General-$m$ 2D Lebesgue integrability of the hyperbolic umbilic ($D_4^+$) transseries integrand
whenever the complex Hessian imaginary part is positive definite. -/
theorem integrable_hyperbolicUmbilicTransseriesIntegrand {x y z : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD4Plus x y z) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD4Plus x y z) p_j 0 0).im *
        (complexHessian (catastropheD4Plus x y z) p_j 1 1).im -
      (complexHessian (catastropheD4Plus x y z) p_j 0 1).im ^ 2) (m : ℕ) :
    Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m) := by
  have hsym : complexHessian (catastropheD4Plus x y z) p_j 1 0 =
      complexHessian (catastropheD4Plus x y z) p_j 0 1 := by
    rw [complexHessian_catastropheD4Plus_10, complexHessian_catastropheD4Plus_01]
  have hrew : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1),
        ((2 * m).choose r : ℂ) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (3 * r) * (Δ 1 : ℂ) ^ (3 * (2 * m - r))) := fun Δ ↦ by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, ← pow_mul]; ring
  simp_rw [hrew]
  exact integrable_finset_sum_2d _ fun r _ ↦
    (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _

/-- General-$m$ moment expansion of `hyperbolicUmbilicTransseriesIntegralCoeff` in terms of
`gaussian2DMoment`. -/
theorem hyperbolicUmbilicTransseriesIntegralCoeff_eq_sum {x y z : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD4Plus x y z) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD4Plus x y z) p_j 0 0).im *
        (complexHessian (catastropheD4Plus x y z) p_j 1 1).im -
      (complexHessian (catastropheD4Plus x y z) p_j 0 1).im ^ 2) (m : ℕ) :
    let H := complexHessian (catastropheD4Plus x y z) p_j
    hyperbolicUmbilicTransseriesIntegralCoeff x y z p_j m =
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
        ∑ r ∈ Finset.range (2 * m + 1),
          ((2 * m).choose r : ℂ) * gaussian2DMoment H (3 * r) (3 * (2 * m - r)) := by
  intro H
  have hsym : H 1 0 = H 0 1 := by
    dsimp only [H]; rw [complexHessian_catastropheD4Plus_10, complexHessian_catastropheD4Plus_01]
  rw [hyperbolicUmbilicTransseriesIntegralCoeff_apply]
  congr 1
  have hrew : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD4Plus x y z) p_j i j * (Δ j : ℂ)) *
        ((Δ 0 : ℂ) ^ 3 + (Δ 1 : ℂ) ^ 3) ^ (2 * m) =
      ∑ r ∈ Finset.range (2 * m + 1),
        ((2 * m).choose r : ℂ) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (3 * r) * (Δ 1 : ℂ) ^ (3 * (2 * m - r))) := fun Δ ↦ by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, ← pow_mul]; dsimp only [H]; ring
  simp_rw [hrew]
  rw [integral_finset_sum_2d _ fun r _ ↦
    (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, gaussian2DMoment_apply]

/-- General-$m$ 2D Lebesgue integrability of the parabolic umbilic ($D_5$) transseries integrand
whenever the complex Hessian imaginary part is positive definite. -/
theorem integrable_parabolicUmbilicTransseriesIntegrand {x y z w₀ : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD5 x y z w₀) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD5 x y z w₀) p_j 0 0).im *
        (complexHessian (catastropheD5 x y z w₀) p_j 1 1).im -
      (complexHessian (catastropheD5 x y z w₀) p_j 0 1).im ^ 2) (k : ℝ) (m : ℕ) :
    Integrable fun Δ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
        ((4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
          (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m := by
  have hsym : complexHessian (catastropheD5 x y z w₀) p_j 1 0 =
      complexHessian (catastropheD5 x y z w₀) p_j 0 1 := by
    rw [complexHessian_catastropheD5_10, complexHessian_catastropheD5_01]
  let c₁ : ℂ := 4 * p_j 0 / (k : ℂ) ^ (3 / 2 : ℂ)
  let c₂ : ℂ := 1 / (k : ℂ) ^ (3 / 2 : ℂ)
  let c₃ : ℂ := 1 / (k : ℂ) ^ 2
  have hrew : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
        ((4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
          (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * c₁ ^ (r - s) * c₂ ^ s * c₃ ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (s + 3 * (r - s) + 4 * (m - r)) * (Δ 1 : ℂ) ^ (2 * s)) := fun Δ ↦ by
    rw [show (4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
          (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2 =
        (c₂ * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2 + c₁ * (Δ 0 : ℂ) ^ 3) + c₃ * (Δ 0 : ℂ) ^ 4 by
          dsimp [c₁, c₂, c₃]; ring,
      add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  simp_rw [hrew]
  exact integrable_finset_sum_2d _ fun r _ ↦ integrable_finset_sum_2d _ fun s _ ↦
    (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _

/-- General-$m$ parity-reduced moment expansion of `parabolicUmbilicTransseriesIntegralCoeff`:
odd cubic-power terms vanish identically by reflection symmetry $\Delta \mapsto -\Delta$, leaving
only even-degree moments in `gaussian2DMoment`. -/
theorem parabolicUmbilicTransseriesIntegralCoeff_eq_sum {x y z w₀ : ℂ}
    {p_j : EuclideanSpace ℂ (Fin 2)}
    (hH₀ : 0 < (complexHessian (catastropheD5 x y z w₀) p_j 0 0).im)
    (hdet : 0 < (complexHessian (catastropheD5 x y z w₀) p_j 0 0).im *
        (complexHessian (catastropheD5 x y z w₀) p_j 1 1).im -
      (complexHessian (catastropheD5 x y z w₀) p_j 0 1).im ^ 2) (k : ℝ) (m : ℕ) :
    let H := complexHessian (catastropheD5 x y z w₀) p_j
    parabolicUmbilicTransseriesIntegralCoeff x y z w₀ p_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) *
        ∑ j ∈ Finset.range (m / 2 + 1), ∑ s ∈ Finset.range (2 * j + 1),
          (m.choose (2 * j) : ℂ) * ((2 * j).choose s : ℂ) *
            (4 * p_j 0 / (k : ℂ) ^ (3 / 2 : ℂ)) ^ (2 * j - s) *
            ((1 : ℂ) / (k : ℂ) ^ (3 / 2 : ℂ)) ^ s *
            ((1 : ℂ) / (k : ℂ) ^ 2) ^ (m - 2 * j) *
            gaussian2DMoment H (4 * m - 2 * j - 2 * s) (2 * s) := by
  intro H
  have hsym : H 1 0 = H 0 1 := by
    dsimp only [H]; rw [complexHessian_catastropheD5_10, complexHessian_catastropheD5_01]
  let c₁ : ℂ := 4 * p_j 0 / (k : ℂ) ^ (3 / 2 : ℂ)
  let c₂ : ℂ := 1 / (k : ℂ) ^ (3 / 2 : ℂ)
  let c₃ : ℂ := 1 / (k : ℂ) ^ 2
  rw [parabolicUmbilicTransseriesIntegralCoeff_apply]
  congr 1
  have hrew : ∀ Δ : EuclideanSpace ℝ (Fin 2),
      Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        (Δ i : ℂ) * complexHessian (catastropheD5 x y z w₀) p_j i j * (Δ j : ℂ)) *
        ((4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
          (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * c₁ ^ (r - s) * c₂ ^ s * c₃ ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (s + 3 * (r - s) + 4 * (m - r)) * (Δ 1 : ℂ) ^ (2 * s)) := fun Δ ↦ by
    rw [show (4 * p_j 0 * (Δ 0 : ℂ) ^ 3 + (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2) / (k : ℂ) ^ (3 / 2 : ℂ) +
          (Δ 0 : ℂ) ^ 4 / (k : ℂ) ^ 2 =
        (c₂ * (Δ 0 : ℂ) * (Δ 1 : ℂ) ^ 2 + c₁ * (Δ 0 : ℂ) ^ 3) + c₃ * (Δ 0 : ℂ) ^ 4 by
          dsimp [c₁, c₂, c₃]; ring,
      add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add]
    dsimp only [H]; ring
  simp_rw [hrew]
  rw [integral_finset_sum_2d _ fun r _ ↦ integrable_finset_sum_2d _ fun s _ ↦
    (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _]
  have hinner : ∀ r ∈ Finset.range (m + 1),
      (∫ Δ : EuclideanSpace ℝ (Fin 2), ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * c₁ ^ (r - s) * c₂ ^ s * c₃ ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * ∑ i : Fin 2, ∑ j : Fin 2,
            (Δ i : ℂ) * H i j * (Δ j : ℂ)) *
            (Δ 0 : ℂ) ^ (s + 3 * (r - s) + 4 * (m - r)) * (Δ 1 : ℂ) ^ (2 * s))) =
      ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * c₁ ^ (r - s) * c₂ ^ s * c₃ ^ (m - r)) *
          gaussian2DMoment H (s + 3 * (r - s) + 4 * (m - r)) (2 * s) := fun r _ ↦ by
    rw [integral_finset_sum_2d _ fun s _ ↦
      (integrable_cexp_quadratic2D_mul_monomial hsym hH₀ hdet _ _).const_mul _]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul, gaussian2DMoment_apply]
  rw [Finset.sum_congr rfl hinner, sum_range_even_eq_2d m _ fun r hr ↦ ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have h2j : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hsj : s ≤ 2 * j := by rw [Finset.mem_range] at hs; omega
    rw [show s + 3 * (2 * j - s) + 4 * (m - 2 * j) = 4 * m - 2 * j - 2 * s by omega]
  · obtain ⟨q, rfl⟩ := hr
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsq : s ≤ 2 * q + 1 := by rw [Finset.mem_range] at hs; omega
    have hodd : Odd (s + 3 * (2 * q + 1 - s) + 4 * (m - (2 * q + 1)) + 2 * s) :=
      ⟨3 * q + 1 + 2 * (m - (2 * q + 1)), by omega⟩
    rw [gaussian2DMoment_odd_eq_zero hsym hH₀ hdet hodd, mul_zero]

end

end Papers.arxiv_2606_28271
