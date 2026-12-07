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
public import PaperLib.Data.Nat.DoubleFactorial
public import TauCeti.Geometry.Manifold.Morse.Cell.Examples.DoubleWell
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# One-Dimensional Catastrophe Series, Path-Integral Action, and Smooth Wick Rotation

This module formalizes the one-dimensional diffraction catastrophe asymptotic expansions of Appendix
A.1 ($A_2$--$A_5$; 2D umbilic catastrophes $D_4^-, D_4^+, D_5$ live in `UmbilicCatastrophes.lean`)
and the classical action, Euler--Lagrange variation, and smooth Cherman--Dorigoni--Ünsal Wick
rotation of Section VII in `arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- **Appendix A.1 ($A_2$--$A_5$ catastrophes, Fresnel moments, and fold transseries)**:
  `Papers.«arxiv-2606.28271».catastropheA2Phase`, `Papers.«arxiv-2606.28271».catastropheA2`,
  `Papers.«arxiv-2606.28271».catastropheA3Phase`, `Papers.«arxiv-2606.28271».catastropheA3`,
  `Papers.«arxiv-2606.28271».catastropheA4Phase`, `Papers.«arxiv-2606.28271».catastropheA4`,
  `Papers.«arxiv-2606.28271».catastropheA5Phase`, `Papers.«arxiv-2606.28271».catastropheA5`,
  `Papers.«arxiv-2606.28271».integrable_cexp_quadratic_mul_pow`,
  `Papers.«arxiv-2606.28271».integral_cexp_half_I_mul_sq_pow`,
  `Papers.«arxiv-2606.28271».foldTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».foldTransseriesIntegralCoeff_eq_of_im_pos`,
  `Papers.«arxiv-2606.28271».cuspTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».integrable_cuspTransseriesIntegrand`,
  `Papers.«arxiv-2606.28271».cuspTransseriesIntegralCoeff_eq_of_im_pos`,
  `Papers.«arxiv-2606.28271».swallowtailTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».integrable_swallowtailTransseriesIntegrand`,
  `Papers.«arxiv-2606.28271».swallowtailTransseriesIntegralCoeff_eq_of_im_pos`,
  `Papers.«arxiv-2606.28271».swallowtailTransseriesIntegralCoeff_zero_saddle_odd`,
  `Papers.«arxiv-2606.28271».butterflyTransseriesIntegralCoeff`,
  `Papers.«arxiv-2606.28271».integrable_butterflyTransseriesIntegrand`, and
  `Papers.«arxiv-2606.28271».butterflyTransseriesIntegralCoeff_eq_of_im_pos`.
- **Section VII (Lagrangian action, Euler--Lagrange repair, and smooth Wick rotation)**:
  `Papers.«arxiv-2606.28271».particleLagrangian`,
  `Papers.«arxiv-2606.28271».isActionStationary_particleLagrangian_iff`,
  `Papers.«arxiv-2606.28271».eulerLagrange_printed_second_deriv_counterexample`,
  `Papers.«arxiv-2606.28271».wickRotatedExpAction`,
  `Papers.«arxiv-2606.28271».euclideanParticleAction`,
  `Papers.«arxiv-2606.28271».wickRotatedExpAction_zero`,
  `Papers.«arxiv-2606.28271».wickRotatedExpAction_pi_div_two`,
  `Papers.«arxiv-2606.28271».euclideanParticleAction_ge_of_bddBelow`,
  `Papers.«arxiv-2606.28271».doubleWell_nonneg`,
  `Papers.«arxiv-2606.28271».euclideanParticleAction_doubleWell_nonneg`, and
  `Papers.«arxiv-2606.28271».not_integrable_rotated_cubic_phase`.

## Source correspondence

- Appendix A, Eq. (89) (`main.tex` lines 1606--1698): $A_2$--$A_5$ phases,
  critical-point Taylor expansions, Fresnel moments, and fold transseries $T_{A_2, m}^{(j)}$.
- Section VII, Eq. (74), and Section V.B (`main.tex` lines 755--760,
  1517--1566): particle action, repaired Euler--Lagrange equation and harmonic-oscillator
  counterexample to line 1532, smooth Wick rotation $i S_\vartheta$, double-well action positivity
  on `TauCeti.doubleWell`, and cubic divergence.
-/

public section

namespace Papers.arxiv_2606_28271

open MeasureTheory Set WithLp
open scoped Topology ENNReal

noncomputable section

/-! ### 1. Coordinate Calculus Helpers on 1D Complex Euclidean Space -/

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (z : EuclideanSpace ℂ (Fin d)) :
    coordCLM i z = z i := rfl

private lemma hasFDerivAt_fin_one_comp {g : ℂ → ℂ} {g' : ℂ} {z : EuclideanSpace ℂ (Fin 1)}
    (hg : HasDerivAt g g' (z 0)) :
    HasFDerivAt (fun p : EuclideanSpace ℂ (Fin 1) ↦ g (p 0)) (g' • coordCLM (0 : Fin 1)) z :=
  hg.comp_hasFDerivAt z (coordCLM (0 : Fin 1)).hasFDerivAt

private lemma isHolomorphicCriticalPoint_fin_one_iff {g g' : ℂ → ℂ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (z : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (fun p : EuclideanSpace ℂ (Fin 1) ↦ g (p 0)) z ↔ g' (z 0) = 0 := by
  have hfd := hasFDerivAt_fin_one_comp (hg (z 0))
  rw [isHolomorphicCriticalPoint_iff]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun h0 ↦ ⟨hfd.differentiableAt, ?_⟩⟩
  · simpa [coordCLM_apply] using
      ContinuousLinearMap.ext_iff.mp (hfd.fderiv.symm.trans h0) (complexBasisVec 1 0)
  · rw [hfd.fderiv, h0]; ext v; simp

private lemma complexHessian_fin_one_apply {g g' g'' : ℂ → ℂ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hg' : ∀ u, HasDerivAt g' (g'' u) u)
    (z : EuclideanSpace ℂ (Fin 1)) :
    complexHessian (fun p : EuclideanSpace ℂ (Fin 1) ↦ g (p 0)) z 0 0 = g'' (z 0) := by
  let L : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM (0 : Fin 1))
  have h1 : fderiv ℂ (fun p : EuclideanSpace ℂ (Fin 1) ↦ g (p 0)) = L ∘ fun p ↦ g' (p 0) := by
    ext p v; rw [(hasFDerivAt_fin_one_comp (hg (p 0))).fderiv]; rfl
  have h2 := L.hasFDerivAt.comp z (hasFDerivAt_fin_one_comp (hg' (z 0)))
  rw [complexHessian_apply, h1, h2.fderiv]; simp [L, coordCLM_apply]

private lemma hasDerivAt_poly6 (c₆ c₅ c₄ c₃ c₂ c₁ c₀ u : ℂ) :
    HasDerivAt
      (fun v : ℂ ↦ c₆ * v ^ 6 + c₅ * v ^ 5 + c₄ * v ^ 4 + c₃ * v ^ 3 + c₂ * v ^ 2 + c₁ * v + c₀)
      (6 * c₆ * u ^ 5 + 5 * c₅ * u ^ 4 + 4 * c₄ * u ^ 3 + 3 * c₃ * u ^ 2 + 2 * c₂ * u + c₁) u :=
  ((((((((hasDerivAt_pow 6 u).const_mul c₆).add ((hasDerivAt_pow 5 u).const_mul c₅)).add
    ((hasDerivAt_pow 4 u).const_mul c₄)).add ((hasDerivAt_pow 3 u).const_mul c₃)).add
    ((hasDerivAt_pow 2 u).const_mul c₂)).add ((hasDerivAt_id u).const_mul c₁)).add
    (hasDerivAt_const u c₀)).congr_deriv (by push_cast; ring)

/-! ### 2. Appendix A.1: $A$-Type Catastrophe Phases, Critical Points, and Taylor Expansions -/

/-- One-dimensional fold ($A_2$) catastrophe phase function $f_{A_2}(u) = u^3 + x u$. -/
def catastropheA2Phase (x u : ℂ) : ℂ := u ^ 3 + x * u
/-- Unapplied definitional form of `catastropheA2Phase`. -/
theorem catastropheA2Phase_def (x : ℂ) : catastropheA2Phase x = fun u ↦ u ^ 3 + x * u := by rfl
/-- Evaluation of `catastropheA2Phase`. -/
@[simp, grind =] theorem catastropheA2Phase_apply (x u : ℂ) :
    catastropheA2Phase x u = u ^ 3 + x * u := by rfl

/-- Fold ($A_2$) catastrophe phase on `EuclideanSpace ℂ (Fin 1)`. -/
def catastropheA2 (x : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ := catastropheA2Phase x (p 0)
/-- Unapplied definitional form of `catastropheA2`. -/
theorem catastropheA2_def (x : ℂ) : catastropheA2 x = fun p ↦ catastropheA2Phase x (p 0) := by rfl
/-- Evaluation of `catastropheA2`. -/
@[simp, grind =] theorem catastropheA2_apply (x : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    catastropheA2 x p = (p 0) ^ 3 + x * p 0 := by rfl

/-- One-dimensional cusp ($A_3$) catastrophe phase function $f_{A_3}(u) = u^4 + y u^2 + x u$. -/
def catastropheA3Phase (x y u : ℂ) : ℂ := u ^ 4 + y * u ^ 2 + x * u
/-- Unapplied definitional form of `catastropheA3Phase`. -/
theorem catastropheA3Phase_def (x y : ℂ) :
    catastropheA3Phase x y = fun u ↦ u ^ 4 + y * u ^ 2 + x * u := by rfl
/-- Evaluation of `catastropheA3Phase`. -/
@[simp, grind =] theorem catastropheA3Phase_apply (x y u : ℂ) :
    catastropheA3Phase x y u = u ^ 4 + y * u ^ 2 + x * u := by rfl

/-- Cusp ($A_3$) catastrophe phase on `EuclideanSpace ℂ (Fin 1)`. -/
def catastropheA3 (x y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ := catastropheA3Phase x y (p 0)
/-- Unapplied definitional form of `catastropheA3`. -/
theorem catastropheA3_def (x y : ℂ) :
    catastropheA3 x y = fun p ↦ catastropheA3Phase x y (p 0) := by rfl
/-- Evaluation of `catastropheA3`. -/
@[simp, grind =] theorem catastropheA3_apply (x y : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    catastropheA3 x y p = (p 0) ^ 4 + y * (p 0) ^ 2 + x * p 0 := by rfl

/-- One-dimensional swallowtail ($A_4$) phase $f_{A_4}(u) = u^5 + z u^3 + y u^2 + x u$. -/
def catastropheA4Phase (x y z u : ℂ) : ℂ := u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u
/-- Unapplied definitional form of `catastropheA4Phase`. -/
theorem catastropheA4Phase_def (x y z : ℂ) :
    catastropheA4Phase x y z = fun u ↦ u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u := by rfl
/-- Evaluation of `catastropheA4Phase`. -/
@[simp, grind =] theorem catastropheA4Phase_apply (x y z u : ℂ) :
    catastropheA4Phase x y z u = u ^ 5 + z * u ^ 3 + y * u ^ 2 + x * u := by rfl

/-- Swallowtail ($A_4$) catastrophe phase on `EuclideanSpace ℂ (Fin 1)`. -/
def catastropheA4 (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ := catastropheA4Phase x y z (p 0)
/-- Unapplied definitional form of `catastropheA4`. -/
theorem catastropheA4_def (x y z : ℂ) :
    catastropheA4 x y z = fun p ↦ catastropheA4Phase x y z (p 0) := by rfl
/-- Evaluation of `catastropheA4`. -/
@[simp, grind =] theorem catastropheA4_apply (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    catastropheA4 x y z p = (p 0) ^ 5 + z * (p 0) ^ 3 + y * (p 0) ^ 2 + x * p 0 := by rfl

/-- One-dimensional butterfly ($A_5$) phase $f_{A_5}(u) = u^6 + w u^4 + z u^3 + y u^2 + x u$. -/
def catastropheA5Phase (x y z w u : ℂ) : ℂ := u ^ 6 + w * u ^ 4 + z * u ^ 3 + y * u ^ 2 + x * u
/-- Unapplied definitional form of `catastropheA5Phase`. -/
theorem catastropheA5Phase_def (x y z w : ℂ) : catastropheA5Phase x y z w =
    fun u ↦ u ^ 6 + w * u ^ 4 + z * u ^ 3 + y * u ^ 2 + x * u := by rfl
/-- Evaluation of `catastropheA5Phase`. -/
@[simp, grind =] theorem catastropheA5Phase_apply (x y z w u : ℂ) :
    catastropheA5Phase x y z w u = u ^ 6 + w * u ^ 4 + z * u ^ 3 + y * u ^ 2 + x * u := by rfl

/-- Butterfly ($A_5$) catastrophe phase on `EuclideanSpace ℂ (Fin 1)`. -/
def catastropheA5 (x y z w : ℂ) (p : EuclideanSpace ℂ (Fin 1)) : ℂ :=
  catastropheA5Phase x y z w (p 0)
/-- Unapplied definitional form of `catastropheA5`. -/
theorem catastropheA5_def (x y z w : ℂ) :
    catastropheA5 x y z w = fun p ↦ catastropheA5Phase x y z w (p 0) := by rfl
/-- Evaluation of `catastropheA5`. -/
@[simp, grind =] theorem catastropheA5_apply (x y z w : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    catastropheA5 x y z w p =
      (p 0) ^ 6 + w * (p 0) ^ 4 + z * (p 0) ^ 3 + y * (p 0) ^ 2 + x * p 0 := by rfl

private lemma hasDerivAt_catastropheA2Phase (x u : ℂ) :
    HasDerivAt (catastropheA2Phase x) (3 * u ^ 2 + x) u :=
  ((hasDerivAt_poly6 0 0 0 1 0 x 0 u).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by simp only [catastropheA2Phase_apply]; ring)).congr_deriv
    (by ring)
private lemma hasDerivAt_catastropheA3Phase (x y u : ℂ) :
    HasDerivAt (catastropheA3Phase x y) (4 * u ^ 3 + 2 * y * u + x) u :=
  ((hasDerivAt_poly6 0 0 1 0 y x 0 u).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun v ↦ by simp only [catastropheA3Phase_apply]; ring)).congr_deriv (by ring)
private lemma hasDerivAt_catastropheA4Phase (x y z u : ℂ) :
    HasDerivAt (catastropheA4Phase x y z) (5 * u ^ 4 + 3 * z * u ^ 2 + 2 * y * u + x) u :=
  ((hasDerivAt_poly6 0 1 0 z y x 0 u).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun v ↦ by simp only [catastropheA4Phase_apply]; ring)).congr_deriv (by ring)
private lemma hasDerivAt_catastropheA5Phase (x y z w u : ℂ) :
    HasDerivAt (catastropheA5Phase x y z w)
      (6 * u ^ 5 + 4 * w * u ^ 3 + 3 * z * u ^ 2 + 2 * y * u + x) u :=
  ((hasDerivAt_poly6 1 0 w z y x 0 u).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun v ↦ by simp only [catastropheA5Phase_apply]; ring)).congr_deriv (by ring)

private lemma hasDerivAt_d2_A2 (x u : ℂ) : HasDerivAt (fun v : ℂ ↦ 3 * v ^ 2 + x) (6 * u) u :=
  ((hasDerivAt_poly6 0 0 0 0 3 0 x u).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by ring)).congr_deriv (by ring)
private lemma hasDerivAt_d2_A3 (x y u : ℂ) :
    HasDerivAt (fun v : ℂ ↦ 4 * v ^ 3 + 2 * y * v + x) (12 * u ^ 2 + 2 * y) u :=
  ((hasDerivAt_poly6 0 0 0 4 0 (2 * y) x u).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by ring)).congr_deriv (by ring)
private lemma hasDerivAt_d2_A4 (x y z u : ℂ) :
    HasDerivAt (fun v : ℂ ↦ 5 * v ^ 4 + 3 * z * v ^ 2 + 2 * y * v + x)
      (20 * u ^ 3 + 6 * z * u + 2 * y) u :=
  ((hasDerivAt_poly6 0 0 5 0 (3 * z) (2 * y) x u).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by ring)).congr_deriv (by ring)
private lemma hasDerivAt_d2_A5 (x y z w u : ℂ) :
    HasDerivAt (fun v : ℂ ↦ 6 * v ^ 5 + 4 * w * v ^ 3 + 3 * z * v ^ 2 + 2 * y * v + x)
      (30 * u ^ 4 + 12 * w * u ^ 2 + 6 * z * u + 2 * y) u :=
  ((hasDerivAt_poly6 0 6 0 (4 * w) (3 * z) (2 * y) x u).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ by ring)).congr_deriv (by ring)

/-- First complex derivative of `catastropheA2Phase`. -/
@[simp] theorem deriv_catastropheA2Phase (x u : ℂ) :
    deriv (catastropheA2Phase x) u = 3 * u ^ 2 + x := (hasDerivAt_catastropheA2Phase x u).deriv
/-- Second complex derivative of `catastropheA2Phase`. -/
@[simp] theorem deriv_deriv_catastropheA2Phase (x u : ℂ) :
    deriv (deriv (catastropheA2Phase x)) u = 6 * u := by
  rw [funext (deriv_catastropheA2Phase x)]; exact (hasDerivAt_d2_A2 x u).deriv

/-- First complex derivative of `catastropheA3Phase`. -/
@[simp] theorem deriv_catastropheA3Phase (x y u : ℂ) :
    deriv (catastropheA3Phase x y) u = 4 * u ^ 3 + 2 * y * u + x :=
  (hasDerivAt_catastropheA3Phase x y u).deriv
/-- Second complex derivative of `catastropheA3Phase`. -/
@[simp] theorem deriv_deriv_catastropheA3Phase (x y u : ℂ) :
    deriv (deriv (catastropheA3Phase x y)) u = 12 * u ^ 2 + 2 * y := by
  rw [funext (deriv_catastropheA3Phase x y)]; exact (hasDerivAt_d2_A3 x y u).deriv

/-- First complex derivative of `catastropheA4Phase`. -/
@[simp] theorem deriv_catastropheA4Phase (x y z u : ℂ) :
    deriv (catastropheA4Phase x y z) u = 5 * u ^ 4 + 3 * z * u ^ 2 + 2 * y * u + x :=
  (hasDerivAt_catastropheA4Phase x y z u).deriv
/-- Second complex derivative of `catastropheA4Phase`. -/
@[simp] theorem deriv_deriv_catastropheA4Phase (x y z u : ℂ) :
    deriv (deriv (catastropheA4Phase x y z)) u = 20 * u ^ 3 + 6 * z * u + 2 * y := by
  rw [funext (deriv_catastropheA4Phase x y z)]; exact (hasDerivAt_d2_A4 x y z u).deriv

/-- First complex derivative of `catastropheA5Phase`. -/
@[simp] theorem deriv_catastropheA5Phase (x y z w u : ℂ) : deriv (catastropheA5Phase x y z w) u =
    6 * u ^ 5 + 4 * w * u ^ 3 + 3 * z * u ^ 2 + 2 * y * u + x :=
  (hasDerivAt_catastropheA5Phase x y z w u).deriv
/-- Second complex derivative of `catastropheA5Phase`. -/
@[simp] theorem deriv_deriv_catastropheA5Phase (x y z w u : ℂ) :
    deriv (deriv (catastropheA5Phase x y z w)) u =
      30 * u ^ 4 + 12 * w * u ^ 2 + 6 * z * u + 2 * y := by
  rw [funext (deriv_catastropheA5Phase x y z w)]; exact (hasDerivAt_d2_A5 x y z w u).deriv

/-- Critical-point characterization for `catastropheA2`: $3 z_0^2 + x = 0$. -/
theorem isHolomorphicCriticalPoint_catastropheA2_iff (x : ℂ) (z : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (catastropheA2 x) z ↔ 3 * (z 0) ^ 2 + x = 0 := by
  rw [catastropheA2_def]
  exact isHolomorphicCriticalPoint_fin_one_iff (hasDerivAt_catastropheA2Phase x) z
/-- Complex Hessian entry of `catastropheA2`: $\mathcal{H} f_{A_2}(z)_{00} = 6 z_0$. -/
theorem complexHessian_catastropheA2_apply (x : ℂ) (z : EuclideanSpace ℂ (Fin 1)) :
    complexHessian (catastropheA2 x) z 0 0 = 6 * z 0 := by
  rw [catastropheA2_def]
  exact complexHessian_fin_one_apply (hasDerivAt_catastropheA2Phase x) (hasDerivAt_d2_A2 x) z

/-- Critical-point characterization for `catastropheA3`: $4 z_0^3 + 2 y z_0 + x = 0$. -/
theorem isHolomorphicCriticalPoint_catastropheA3_iff (x y : ℂ) (z : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (catastropheA3 x y) z ↔ 4 * (z 0) ^ 3 + 2 * y * z 0 + x = 0 := by
  rw [catastropheA3_def]
  exact isHolomorphicCriticalPoint_fin_one_iff (hasDerivAt_catastropheA3Phase x y) z
/-- Complex Hessian entry of `catastropheA3`: $\mathcal{H} f_{A_3}(z)_{00} = 12 z_0^2 + 2 y$. -/
theorem complexHessian_catastropheA3_apply (x y : ℂ) (z : EuclideanSpace ℂ (Fin 1)) :
    complexHessian (catastropheA3 x y) z 0 0 = 12 * (z 0) ^ 2 + 2 * y := by
  rw [catastropheA3_def]
  exact complexHessian_fin_one_apply (hasDerivAt_catastropheA3Phase x y) (hasDerivAt_d2_A3 x y) z

/-- Critical-point characterization for `catastropheA4`: $5 p_0^4 + 3 z p_0^2 + 2 y p_0 + x = 0$. -/
theorem isHolomorphicCriticalPoint_catastropheA4_iff (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (catastropheA4 x y z) p ↔
      5 * (p 0) ^ 4 + 3 * z * (p 0) ^ 2 + 2 * y * p 0 + x = 0 := by
  rw [catastropheA4_def]
  exact isHolomorphicCriticalPoint_fin_one_iff (hasDerivAt_catastropheA4Phase x y z) p
/-- Complex Hessian entry of `catastropheA4`: $20 p_0^3 + 6 z p_0 + 2 y$. -/
theorem complexHessian_catastropheA4_apply (x y z : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    complexHessian (catastropheA4 x y z) p 0 0 = 20 * (p 0) ^ 3 + 6 * z * p 0 + 2 * y := by
  rw [catastropheA4_def]
  exact complexHessian_fin_one_apply (hasDerivAt_catastropheA4Phase x y z)
    (hasDerivAt_d2_A4 x y z) p

/-- Critical-point characterization for `catastropheA5`. -/
theorem isHolomorphicCriticalPoint_catastropheA5_iff (x y z w : ℂ)
    (p : EuclideanSpace ℂ (Fin 1)) :
    IsHolomorphicCriticalPoint (catastropheA5 x y z w) p ↔
      6 * (p 0) ^ 5 + 4 * w * (p 0) ^ 3 + 3 * z * (p 0) ^ 2 + 2 * y * p 0 + x = 0 := by
  rw [catastropheA5_def]
  exact isHolomorphicCriticalPoint_fin_one_iff (hasDerivAt_catastropheA5Phase x y z w) p
/-- Complex Hessian entry of `catastropheA5`: $30 p_0^4 + 12 w p_0^2 + 6 z p_0 + 2 y$. -/
theorem complexHessian_catastropheA5_apply (x y z w : ℂ) (p : EuclideanSpace ℂ (Fin 1)) :
    complexHessian (catastropheA5 x y z w) p 0 0 =
      30 * (p 0) ^ 4 + 12 * w * (p 0) ^ 2 + 6 * z * p 0 + 2 * y := by
  rw [catastropheA5_def]
  exact complexHessian_fin_one_apply (hasDerivAt_catastropheA5Phase x y z w)
    (hasDerivAt_d2_A5 x y z w) p

/-- Exact critical-point Taylor expansion of `catastropheA2Phase` around $3 u_j^2 + x = 0$. -/
theorem catastropheA2Phase_taylor_of_critical {x u_j : ℂ} (hcrit : 3 * u_j ^ 2 + x = 0) (Δu : ℂ) :
    catastropheA2Phase x (u_j + Δu) = catastropheA2Phase x u_j +
      (1 / 2 : ℂ) * deriv (deriv (catastropheA2Phase x)) u_j * Δu ^ 2 + Δu ^ 3 := by
  rw [deriv_deriv_catastropheA2Phase, catastropheA2Phase_apply, catastropheA2Phase_apply]
  linear_combination Δu * hcrit

/-- Exact critical-point Taylor expansion of `catastropheA3Phase` around
$4 u_j^3 + 2 y u_j + x = 0$. -/
theorem catastropheA3Phase_taylor_of_critical {x y u_j : ℂ}
    (hcrit : 4 * u_j ^ 3 + 2 * y * u_j + x = 0) (Δu : ℂ) :
    catastropheA3Phase x y (u_j + Δu) = catastropheA3Phase x y u_j +
      (1 / 2 : ℂ) * deriv (deriv (catastropheA3Phase x y)) u_j * Δu ^ 2 +
      4 * u_j * Δu ^ 3 + Δu ^ 4 := by
  rw [deriv_deriv_catastropheA3Phase, catastropheA3Phase_apply, catastropheA3Phase_apply]
  linear_combination Δu * hcrit

/-- Exact critical-point Taylor expansion of `catastropheA4Phase` around a critical point. -/
theorem catastropheA4Phase_taylor_of_critical {x y z u_j : ℂ}
    (hcrit : 5 * u_j ^ 4 + 3 * z * u_j ^ 2 + 2 * y * u_j + x = 0) (Δu : ℂ) :
    catastropheA4Phase x y z (u_j + Δu) = catastropheA4Phase x y z u_j +
      (1 / 2 : ℂ) * deriv (deriv (catastropheA4Phase x y z)) u_j * Δu ^ 2 +
      (10 * u_j ^ 2 + z) * Δu ^ 3 + 5 * u_j * Δu ^ 4 + Δu ^ 5 := by
  rw [deriv_deriv_catastropheA4Phase, catastropheA4Phase_apply, catastropheA4Phase_apply]
  linear_combination Δu * hcrit

/-- Exact critical-point Taylor expansion of `catastropheA5Phase` around a critical point. -/
theorem catastropheA5Phase_taylor_of_critical {x y z w u_j : ℂ}
    (hcrit : 6 * u_j ^ 5 + 4 * w * u_j ^ 3 + 3 * z * u_j ^ 2 + 2 * y * u_j + x = 0) (Δu : ℂ) :
    catastropheA5Phase x y z w (u_j + Δu) = catastropheA5Phase x y z w u_j +
      (1 / 2 : ℂ) * deriv (deriv (catastropheA5Phase x y z w)) u_j * Δu ^ 2 +
      (20 * u_j ^ 3 + 4 * u_j * w + z) * Δu ^ 3 + (15 * u_j ^ 2 + w) * Δu ^ 4 +
      6 * u_j * Δu ^ 5 + Δu ^ 6 := by
  rw [deriv_deriv_catastropheA5Phase, catastropheA5Phase_apply, catastropheA5Phase_apply]
  linear_combination Δu * hcrit

/-! ### 3. Complex Fresnel / Gaussian Polynomial Moments and Catastrophe Transseries -/

private lemma half_I_mul_re_eq (lam : ℂ) (u : ℝ) :
    ((Complex.I / 2) * lam * (u : ℂ) ^ 2).re = -(lam.im / 2) * u ^ 2 := by
  rw [← Complex.ofReal_pow, mul_comm _ ((u ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]
  simp only [div_eq_mul_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Polynomial-moment integrability of $\exp((i / 2) \lambda u^2) u^p$ when
$\mathrm{Im}(\lambda) > 0$. -/
theorem integrable_cexp_quadratic_mul_pow {lam : ℂ} (hlam : 0 < lam.im) (p : ℕ) :
    Integrable fun u : ℝ ↦
      Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ p := by
  have hp_gt : (-1 : ℝ) < (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hdom := (integrable_rpow_mul_exp_neg_mul_sq (half_pos hlam) hp_gt).norm
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ p) volume :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.pow 2))).mul
      (Complex.continuous_ofReal.pow p)).aestronglyMeasurable
  refine hdom.mono hmeas (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.rpow_natCast]
  simp only [norm_mul, Complex.norm_exp, half_I_mul_re_eq, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_abs]
  exact le_of_eq (mul_comm _ _)

/-- Odd-degree Fresnel / Gaussian moments vanish identically when $\mathrm{Im}(\lambda) > 0$
by reflection $u \mapsto -u$. -/
theorem integral_cexp_half_I_mul_sq_odd {lam : ℂ} (hlam : 0 < lam.im) (m : ℕ) :
    (∫ u : ℝ,
      Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * m + 1)) = 0 := by
  let _ := hlam
  let g : ℝ → ℂ := fun u ↦
    Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * m + 1)
  have hodd : ∀ u : ℝ, g (-u) = -g u := fun u ↦ by
    dsimp only [g]; rw [Complex.ofReal_neg, neg_sq, Odd.neg_pow ⟨m, rfl⟩, mul_neg]
  have hneg : ∫ u : ℝ, g u = -(∫ u : ℝ, g u) := by
    conv_lhs => rw [← MeasureTheory.integral_neg_eq_self g volume]
    simp_rw [hodd, MeasureTheory.integral_neg]
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∫ u : ℝ, g u = 0 by
    linear_combination hneg)).resolve_left two_ne_zero

/-- Even-degree Fresnel / Gaussian moment formula when $\mathrm{Im}(\lambda) > 0$. -/
theorem integral_cexp_half_I_mul_sq_even {lam : ℂ} (hlam : 0 < lam.im) (m : ℕ) :
    (∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * m)) =
      (2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) * (2 * Complex.I / lam) ^ m *
        ((Int.doubleFactorial (2 * (m : ℤ) - 1) : ℕ) : ℂ) / (2 : ℂ) ^ m := by
  have hlam_ne : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  induction m with
  | zero =>
    have hb_re : ((Complex.I / 2) * lam).re < 0 := by
      have h := half_I_mul_re_eq lam 1
      simp only [Complex.ofReal_one, one_pow, mul_one] at h; linarith
    have hbase := integral_cexp_quadratic (b := (Complex.I / 2) * lam) hb_re 0 0
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero,
      mul_one] at hbase
    have hb_ne : -((Complex.I / 2) * lam) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero) hlam_ne)
    have harg : (Real.pi : ℂ) / -((Complex.I / 2) * lam) =
        2 * (Real.pi : ℂ) * Complex.I / lam := by
      rw [div_eq_div_iff hb_ne hlam_ne]; linear_combination (Real.pi : ℂ) * lam * Complex.I_sq
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_sub,
      Int.doubleFactorial_neg_one, Nat.cast_one, div_one, hbase, harg]
  | succ m ih =>
    let f : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (2 * m + 1)
    let f' : ℝ → ℂ := fun u ↦ ((2 * m + 1 : ℕ) : ℂ) * (u : ℂ) ^ (2 * m)
    let g : ℝ → ℂ := fun u ↦
      (Complex.I * lam)⁻¹ * Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2)
    let g' : ℝ → ℂ := fun u ↦ Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ)
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
      simpa [f, f'] using (hasDerivAt_pow (2 * m + 1) (u : ℂ)).comp_ofReal
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have hq : HasDerivAt (fun v : ℝ ↦ (Complex.I / 2) * lam * (v : ℂ) ^ 2)
          (Complex.I * lam * (u : ℂ)) u :=
        (((hasDerivAt_pow 2 (u : ℂ)).const_mul
          ((Complex.I / 2) * lam)).comp_ofReal).congr_deriv (by push_cast; ring)
      have hIl : Complex.I * lam ≠ 0 := mul_ne_zero Complex.I_ne_zero hlam_ne
      exact (hq.cexp.const_mul (Complex.I * lam)⁻¹).congr_deriv (by dsimp [g']; field_simp [hIl])
    have hfg' : ∀ u : ℝ, f u * g' u =
        Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * (m + 1)) := fun u ↦ by
      dsimp [f, g']; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring
    have hf'g : ∀ u : ℝ, f' u * g u = (((2 * m + 1 : ℕ) : ℂ) * (Complex.I * lam)⁻¹) *
        (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * m)) := fun u ↦ by
      dsimp [f', g]; ring
    have hfg : ∀ u : ℝ, f u * g u = (Complex.I * lam)⁻¹ *
        (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * m + 1)) := fun u ↦ by
      dsimp [f, g]; ring
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun u _ ↦ hf_deriv u) (fun u _ ↦ hg_deriv u)
      ((funext hfg' : f * g' = _) ▸ integrable_cexp_quadratic_mul_pow hlam (2 * (m + 1)))
      ((funext hf'g : f' * g = _) ▸ (integrable_cexp_quadratic_mul_pow hlam (2 * m)).const_mul _)
      ((funext hfg : f * g = _) ▸
        (integrable_cexp_quadratic_mul_pow hlam (2 * m + 1)).const_mul _)
    simp_rw [hfg', hf'g] at hibp; rw [MeasureTheory.integral_const_mul] at hibp
    have hIl_inv : (Complex.I * lam)⁻¹ = -Complex.I / lam :=
      inv_eq_of_mul_eq_one_right (by field_simp [hlam_ne]; simp)
    have hdf : ((Int.doubleFactorial (2 * ((m + 1 : ℕ) : ℤ) - 1) : ℕ) : ℂ) =
        (2 * (m : ℂ) + 1) * ((Int.doubleFactorial (2 * (m : ℤ) - 1) : ℕ) : ℂ) := by
      rw [show (2 * ((m + 1 : ℕ) : ℤ) - 1) = (2 * (m : ℤ) - 1) + 2 by push_cast; ring,
        Int.cast_doubleFactorial_add_two (by omega : (-1 : ℤ) ≤ 2 * (m : ℤ) - 1)]
      push_cast; ring
    rw [hibp, ih, hIl_inv, hdf]; push_cast; simp only [pow_succ, div_eq_mul_inv, mul_inv]; ring

private lemma integral_cexp_half_I_mul_sq_zero {lam : ℂ} (hlam : 0 < lam.im) :
    (∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2)) =
      (2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) := by
  simpa [Int.doubleFactorial_neg_one] using integral_cexp_half_I_mul_sq_even hlam 0

/-- Full parity-split complex Fresnel / Gaussian moment formula for all $p \in \mathbb{N}$. -/
theorem integral_cexp_half_I_mul_sq_pow {lam : ℂ} (hlam : 0 < lam.im) (p : ℕ) :
    (∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ p) =
      if Even p then
        (2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) * (2 * Complex.I / lam) ^ (p / 2) *
          ((Int.doubleFactorial ((p : ℤ) - 1) : ℕ) : ℂ) / (2 : ℂ) ^ (p / 2)
      else 0 := by
  split_ifs with hp
  · obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hp
    rw [show 2 * m / 2 = m by omega, show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; rfl,
      integral_cexp_half_I_mul_sq_even hlam m]
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hp
    exact integral_cexp_half_I_mul_sq_odd hlam m

/-- Odd cubic-perturbation terms in the fold catastrophe expansion vanish whenever
$\mathrm{Im}(\lambda) > 0$ and $n$ is odd. -/
theorem foldCubicExpansion_odd_eq_zero {lam : ℂ} (hlam : 0 < lam.im) {n : ℕ} (hn : Odd n) :
    Complex.I ^ n / (n.factorial : ℂ) *
        (∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (3 * n)) = 0 := by
  obtain ⟨m, hm⟩ := Odd.mul (by decide : Odd 3) hn
  rw [hm, integral_cexp_half_I_mul_sq_odd hlam, mul_zero]

/-- Integral representation of the $m$-th fold transseries coefficient $T_{A_2, m}^{(j)}$. -/
def foldTransseriesIntegralCoeff (lam : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
    ∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (6 * m)
/-- Unapplied definitional form of `foldTransseriesIntegralCoeff`. -/
theorem foldTransseriesIntegralCoeff_def : foldTransseriesIntegralCoeff = fun (lam : ℂ) (m : ℕ) ↦
    (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
      ∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (6 * m) := by rfl
/-- Evaluation of `foldTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem foldTransseriesIntegralCoeff_apply (lam : ℂ) (m : ℕ) :
    foldTransseriesIntegralCoeff lam m = (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
      ∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) * (u : ℂ) ^ (6 * m) := by rfl

/-- Closed-form evaluation of `foldTransseriesIntegralCoeff` when $\mathrm{Im}(\lambda) > 0$. -/
theorem foldTransseriesIntegralCoeff_eq_of_im_pos {lam : ℂ} (hlam : 0 < lam.im) (m : ℕ) :
    foldTransseriesIntegralCoeff lam m =
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
        (((Int.doubleFactorial (6 * (m : ℤ) - 1) : ℕ) : ℂ) / (2 : ℂ) ^ (3 * m)) *
        (2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) * (2 * Complex.I / lam) ^ (3 * m) := by
  rw [foldTransseriesIntegralCoeff_apply, show 6 * m = 2 * (3 * m) by omega,
    integral_cexp_half_I_mul_sq_even hlam (3 * m),
    show (2 * ((3 * m : ℕ) : ℤ) - 1) = 6 * (m : ℤ) - 1 by push_cast; ring]
  ring

/-- Closed-form fold catastrophe transseries coefficients $T_{A_2, m}^{(j)}$ at a saddle $u_j$. -/
theorem foldTransseriesIntegralCoeff_catastropheA2Phase {x u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA2Phase x)) u_j).im) (m : ℕ) :
    foldTransseriesIntegralCoeff (deriv (deriv (catastropheA2Phase x)) u_j) m =
      (-1 : ℂ) ^ m / ((2 * m).factorial : ℂ) *
        (((Int.doubleFactorial (6 * (m : ℤ) - 1) : ℕ) : ℂ) / (2 : ℂ) ^ (3 * m)) *
        (2 * Real.pi * Complex.I / deriv (deriv (catastropheA2Phase x)) u_j) ^ (1 / 2 : ℂ) *
        (2 * Complex.I / deriv (deriv (catastropheA2Phase x)) u_j) ^ (3 * m) :=
  foldTransseriesIntegralCoeff_eq_of_im_pos hlam m

/-- Leading $m = 0$ fold transseries coefficient: $T_{A_2, 0} = (2 \pi i / \lambda)^{1/2}$. -/
theorem foldTransseriesIntegralCoeff_zero {lam : ℂ} (hlam : 0 < lam.im) :
    foldTransseriesIntegralCoeff lam 0 = (2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) := by
  rw [foldTransseriesIntegralCoeff_eq_of_im_pos hlam 0]; simp [Int.doubleFactorial_neg_one]

/-- Integral representation of the $m$-th cusp ($A_3$) diffraction expansion term around $u_j$. -/
def cuspTransseriesIntegralCoeff (x y u_j : ℂ) (k : ℝ) (m : ℕ) : ℂ :=
  (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
    Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j * (u : ℂ) ^ 2) *
      (4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m
/-- Unapplied definitional form of `cuspTransseriesIntegralCoeff`. -/
theorem cuspTransseriesIntegralCoeff_def :
    cuspTransseriesIntegralCoeff = fun (x y u_j : ℂ) (k : ℝ) (m : ℕ) ↦
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
        Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j * (u : ℂ) ^ 2) *
          (4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m := by
  rfl
/-- Evaluation of `cuspTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem cuspTransseriesIntegralCoeff_apply (x y u_j : ℂ) (k : ℝ) (m : ℕ) :
    cuspTransseriesIntegralCoeff x y u_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
        Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j * (u : ℂ) ^ 2) *
          (4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m := by
  rfl
/-- Leading $m = 0$ term of `cuspTransseriesIntegralCoeff`. -/
theorem cuspTransseriesIntegralCoeff_zero {x y u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA3Phase x y)) u_j).im) (k : ℝ) :
    cuspTransseriesIntegralCoeff x y u_j k 0 =
      (2 * Real.pi * Complex.I / deriv (deriv (catastropheA3Phase x y)) u_j) ^ (1 / 2 : ℂ) := by
  rw [cuspTransseriesIntegralCoeff_apply]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  exact integral_cexp_half_I_mul_sq_zero hlam

/-- Integral representation of the $m$-th swallowtail ($A_4$) diffraction term around $u_j$. -/
def swallowtailTransseriesIntegralCoeff (x y z u_j : ℂ) (k : ℝ) (m : ℕ) : ℂ :=
  (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
    Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j * (u : ℂ) ^ 2) *
      ((10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
        5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ)) ^ m
/-- Unapplied definitional form of `swallowtailTransseriesIntegralCoeff`. -/
theorem swallowtailTransseriesIntegralCoeff_def :
    swallowtailTransseriesIntegralCoeff = fun (x y z u_j : ℂ) (k : ℝ) (m : ℕ) ↦
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
        Complex.exp
            ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j * (u : ℂ) ^ 2) *
          ((10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
            5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ)) ^ m := by
  rfl
/-- Evaluation of `swallowtailTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem swallowtailTransseriesIntegralCoeff_apply
    (x y z u_j : ℂ) (k : ℝ) (m : ℕ) :
    swallowtailTransseriesIntegralCoeff x y z u_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
        Complex.exp
            ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j * (u : ℂ) ^ 2) *
          ((10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
            5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ)) ^ m := by
  rfl
/-- Leading $m = 0$ term of `swallowtailTransseriesIntegralCoeff`. -/
theorem swallowtailTransseriesIntegralCoeff_zero {x y z u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA4Phase x y z)) u_j).im) (k : ℝ) :
    swallowtailTransseriesIntegralCoeff x y z u_j k 0 =
      (2 * Real.pi * Complex.I / deriv (deriv (catastropheA4Phase x y z)) u_j) ^ (1 / 2 : ℂ) := by
  rw [swallowtailTransseriesIntegralCoeff_apply]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  exact integral_cexp_half_I_mul_sq_zero hlam

/-- Integral representation of the $m$-th butterfly ($A_5$) diffraction term around $u_j$. -/
def butterflyTransseriesIntegralCoeff (x y z w u_j : ℂ) (k : ℝ) (m : ℕ) : ℂ :=
  (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
    Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j * (u : ℂ) ^ 2) *
      ((20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
        (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
        6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3) ^ m
/-- Unapplied definitional form of `butterflyTransseriesIntegralCoeff`. -/
theorem butterflyTransseriesIntegralCoeff_def :
    butterflyTransseriesIntegralCoeff = fun (x y z w u_j : ℂ) (k : ℝ) (m : ℕ) ↦
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
        Complex.exp
            ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j * (u : ℂ) ^ 2) *
          ((20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
            (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
            6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3) ^ m := by
  rfl
/-- Evaluation of `butterflyTransseriesIntegralCoeff`. -/
@[simp, grind =] theorem butterflyTransseriesIntegralCoeff_apply
    (x y z w u_j : ℂ) (k : ℝ) (m : ℕ) :
    butterflyTransseriesIntegralCoeff x y z w u_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) * ∫ u : ℝ,
        Complex.exp
            ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j * (u : ℂ) ^ 2) *
          ((20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
            (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
            6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3) ^ m := by
  rfl
/-- Leading $m = 0$ term of `butterflyTransseriesIntegralCoeff`. -/
theorem butterflyTransseriesIntegralCoeff_zero {x y z w u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA5Phase x y z w)) u_j).im) (k : ℝ) :
    butterflyTransseriesIntegralCoeff x y z w u_j k 0 =
      (2 * Real.pi * Complex.I /
        deriv (deriv (catastropheA5Phase x y z w)) u_j) ^ (1 / 2 : ℂ) := by
  rw [butterflyTransseriesIntegralCoeff_apply]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one]
  exact integral_cexp_half_I_mul_sq_zero hlam

private lemma sum_range_even_eq (m : ℕ) (f : ℕ → ℂ) (hodd : ∀ r, Odd r → f r = 0) :
    ∑ r ∈ Finset.range (m + 1), f r = ∑ j ∈ Finset.range (m / 2 + 1), f (2 * j) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Even]
  have hzero : ∑ r ∈ (Finset.range (m + 1)).filter (fun r ↦ ¬ Even r), f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ hodd r (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hr).2)
  rw [hzero, add_zero]
  refine (Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_range] at hj
    exact ⟨by omega, ⟨j, by ring⟩⟩
  · intro j₁ _ j₂ _ h; omega
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨j, hj⟩ := hr.2
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩

private lemma cusp_poly_pow_eq (a b u : ℂ) (m : ℕ) :
    (a * u ^ 3 + b * u ^ 4) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℂ) * a ^ r * b ^ (m - r)) * u ^ (3 * r + 4 * (m - r)) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

private lemma swallowtail_poly_pow_eq (a b c u : ℂ) (m : ℕ) :
    (a * u ^ 3 + b * u ^ 4 + c * u ^ 5) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * a ^ s * c ^ (r - s) * b ^ (m - r)) *
          u ^ (3 * s + 5 * (r - s) + 4 * (m - r)) := by
  rw [show a * u ^ 3 + b * u ^ 4 + c * u ^ 5 = (a * u ^ 3 + c * u ^ 5) + b * u ^ 4 by ring,
    add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring

private lemma butterfly_poly_pow_eq (a b c d u : ℂ) (m : ℕ) :
    (a * u ^ 3 + b * u ^ 4 + c * u ^ 5 + d * u ^ 6) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (m - r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * ((m - r).choose t : ℂ) *
          a ^ s * c ^ (r - s) * b ^ t * d ^ (m - r - t)) *
          u ^ (3 * s + 5 * (r - s) + 4 * t + 6 * (m - r - t)) := by
  rw [show a * u ^ 3 + b * u ^ 4 + c * u ^ 5 + d * u ^ 6 =
      (a * u ^ 3 + c * u ^ 5) + (b * u ^ 4 + d * u ^ 6) by ring, add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [add_pow, add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    pow_add, pow_add, pow_add]; ring

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable fun x : ℝ ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hrew, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- General-$m$ Lebesgue integrability of the cusp ($A_3$) transseries integrand over $\mathbb{R}$
whenever $\mathrm{Im}(f_{A_3}''(u_j)) > 0$. -/
theorem integrable_cuspTransseriesIntegrand {x y u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA3Phase x y)) u_j).im) (k : ℝ) (m : ℕ) :
    Integrable fun u : ℝ ↦
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j * (u : ℂ) ^ 2) *
        (4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m := by
  let a : ℂ := 4 * u_j / (k : ℂ) ^ (3 / 2 : ℂ)
  let b : ℂ := 1 / (k : ℂ) ^ 2
  have hrew : ∀ u : ℝ,
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j * (u : ℂ) ^ 2) *
        (4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℂ) * a ^ r * b ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j *
            (u : ℂ) ^ 2) * (u : ℂ) ^ (3 * r + 4 * (m - r))) := fun u ↦ by
    rw [show 4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2 =
        a * (u : ℂ) ^ 3 + b * (u : ℂ) ^ 4 by dsimp [a, b]; ring,
      cusp_poly_pow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hrew]
  exact integrable_finset_sum' _ fun r _ ↦
    (integrable_cexp_quadratic_mul_pow hlam (3 * r + 4 * (m - r))).const_mul _

/-- General-$m$ exact closed-form evaluation of `cuspTransseriesIntegralCoeff` whenever
$\mathrm{Im}(f_{A_3}''(u_j)) > 0$: odd cubic-power terms vanish identically, leaving the exact
even-index Gaussian moment sum. -/
theorem cuspTransseriesIntegralCoeff_eq_of_im_pos {x y u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA3Phase x y)) u_j).im) (k : ℝ) (m : ℕ) :
    let lam := deriv (deriv (catastropheA3Phase x y)) u_j
    cuspTransseriesIntegralCoeff x y u_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) *
        ∑ j ∈ Finset.range (m / 2 + 1),
          (m.choose (2 * j) : ℂ) * (4 * u_j / (k : ℂ) ^ (3 / 2 : ℂ)) ^ (2 * j) *
            ((1 : ℂ) / (k : ℂ) ^ 2) ^ (m - 2 * j) *
            ((2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) *
              (2 * Complex.I / lam) ^ (2 * m - j) *
              ((Int.doubleFactorial (2 * ((2 * m - j : ℕ) : ℤ) - 1) : ℕ) : ℂ) /
              (2 : ℂ) ^ (2 * m - j)) := by
  intro lam
  let a : ℂ := 4 * u_j / (k : ℂ) ^ (3 / 2 : ℂ)
  let b : ℂ := 1 / (k : ℂ) ^ 2
  rw [cuspTransseriesIntegralCoeff_apply]
  congr 1
  have hrew : ∀ u : ℝ,
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA3Phase x y)) u_j * (u : ℂ) ^ 2) *
        (4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℂ) * a ^ r * b ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * r + 4 * (m - r))) := fun u ↦ by
    rw [show 4 * u_j * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) + (u : ℂ) ^ 4 / (k : ℂ) ^ 2 =
        a * (u : ℂ) ^ 3 + b * (u : ℂ) ^ 4 by dsimp [a, b]; ring,
      cusp_poly_pow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by dsimp [lam]; ring
  simp_rw [hrew]
  rw [integral_finset_sum' _ fun r _ ↦
    (integrable_cexp_quadratic_mul_pow hlam (3 * r + 4 * (m - r))).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_range_even_eq m _ fun r hr ↦ ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h2j : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hexp : 3 * (2 * j) + 4 * (m - 2 * j) = 2 * (2 * m - j) := by omega
    rw [hexp, integral_cexp_half_I_mul_sq_even hlam (2 * m - j)]
  · obtain ⟨q, rfl⟩ := hr
    have hexp : 3 * (2 * q + 1) + 4 * (m - (2 * q + 1)) =
        2 * (3 * q + 1 + 2 * (m - (2 * q + 1))) + 1 := by omega
    rw [hexp, integral_cexp_half_I_mul_sq_odd hlam, mul_zero]

/-- General-$m$ Lebesgue integrability of the swallowtail ($A_4$) transseries integrand over
$\mathbb{R}$ whenever $\mathrm{Im}(f_{A_4}''(u_j)) > 0$. -/
theorem integrable_swallowtailTransseriesIntegrand {x y z u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA4Phase x y z)) u_j).im) (k : ℝ) (m : ℕ) :
    Integrable fun u : ℝ ↦
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j * (u : ℂ) ^ 2) *
        ((10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ)) ^ m := by
  let a : ℂ := (10 * u_j ^ 2 + z) / (k : ℂ) ^ (3 / 2 : ℂ)
  let b : ℂ := 5 * u_j / (k : ℂ) ^ 2
  let c : ℂ := 1 / (k : ℂ) ^ (5 / 2 : ℂ)
  have hrew : ∀ u : ℝ,
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j * (u : ℂ) ^ 2) *
        ((10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ)) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * a ^ s * c ^ (r - s) * b ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j *
            (u : ℂ) ^ 2) * (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * (m - r))) := fun u ↦ by
    rw [show (10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) =
        a * (u : ℂ) ^ 3 + b * (u : ℂ) ^ 4 + c * (u : ℂ) ^ 5 by dsimp [a, b, c]; ring,
      swallowtail_poly_pow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hrew]
  exact integrable_finset_sum' _ fun r _ ↦ integrable_finset_sum' _ fun s _ ↦
    (integrable_cexp_quadratic_mul_pow hlam (3 * s + 5 * (r - s) + 4 * (m - r))).const_mul _

/-- General-$m$ exact closed-form evaluation of `swallowtailTransseriesIntegralCoeff` whenever
$\mathrm{Im}(f_{A_4}''(u_j)) > 0$: odd total-degree multinomial terms vanish identically, leaving
the exact even-index Gaussian moment double sum. -/
theorem swallowtailTransseriesIntegralCoeff_eq_of_im_pos {x y z u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA4Phase x y z)) u_j).im) (k : ℝ) (m : ℕ) :
    let lam := deriv (deriv (catastropheA4Phase x y z)) u_j
    swallowtailTransseriesIntegralCoeff x y z u_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) *
        ∑ j ∈ Finset.range (m / 2 + 1), ∑ s ∈ Finset.range (2 * j + 1),
          (m.choose (2 * j) : ℂ) * ((2 * j).choose s : ℂ) *
            ((10 * u_j ^ 2 + z) / (k : ℂ) ^ (3 / 2 : ℂ)) ^ s *
            ((1 : ℂ) / (k : ℂ) ^ (5 / 2 : ℂ)) ^ (2 * j - s) *
            (5 * u_j / (k : ℂ) ^ 2) ^ (m - 2 * j) *
            ((2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) *
              (2 * Complex.I / lam) ^ (2 * m + j - s) *
              ((Int.doubleFactorial (2 * ((2 * m + j - s : ℕ) : ℤ) - 1) : ℕ) : ℂ) /
              (2 : ℂ) ^ (2 * m + j - s)) := by
  intro lam
  let a : ℂ := (10 * u_j ^ 2 + z) / (k : ℂ) ^ (3 / 2 : ℂ)
  let b : ℂ := 5 * u_j / (k : ℂ) ^ 2
  let c : ℂ := 1 / (k : ℂ) ^ (5 / 2 : ℂ)
  rw [swallowtailTransseriesIntegralCoeff_apply]
  congr 1
  have hrew : ∀ u : ℝ,
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA4Phase x y z)) u_j *
          (u : ℂ) ^ 2) *
        ((10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ)) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * a ^ s * c ^ (r - s) * b ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * (m - r))) := fun u ↦ by
    rw [show (10 * u_j ^ 2 + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          5 * u_j * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 + (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) =
        a * (u : ℂ) ^ 3 + b * (u : ℂ) ^ 4 + c * (u : ℂ) ^ 5 by dsimp [a, b, c]; ring,
      swallowtail_poly_pow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by dsimp [lam]; ring
  simp_rw [hrew]
  rw [integral_finset_sum' _ fun r _ ↦ integrable_finset_sum' _ fun s _ ↦
    (integrable_cexp_quadratic_mul_pow hlam (3 * s + 5 * (r - s) + 4 * (m - r))).const_mul _]
  have hinner : ∀ r ∈ Finset.range (m + 1),
      (∫ u : ℝ, ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * a ^ s * c ^ (r - s) * b ^ (m - r)) *
          (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * (m - r)))) =
      ∑ s ∈ Finset.range (r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * a ^ s * c ^ (r - s) * b ^ (m - r)) *
          ∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * (m - r)) := fun r _ ↦ by
    rw [integral_finset_sum' _ fun s _ ↦
      (integrable_cexp_quadratic_mul_pow hlam _).const_mul _]
    simp_rw [integral_const_mul]; rfl
  rw [Finset.sum_congr rfl hinner, sum_range_even_eq m _ fun r hr ↦ ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have h2j : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hsj : s ≤ 2 * j := by rw [Finset.mem_range] at hs; omega
    have hexp : 3 * s + 5 * (2 * j - s) + 4 * (m - 2 * j) = 2 * (2 * m + j - s) := by omega
    rw [hexp, integral_cexp_half_I_mul_sq_even hlam (2 * m + j - s)]
  · obtain ⟨q, rfl⟩ := hr
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsq : s ≤ 2 * q + 1 := by rw [Finset.mem_range] at hs; omega
    have hexp : 3 * s + 5 * (2 * q + 1 - s) + 4 * (m - (2 * q + 1)) =
        2 * (5 * q + 2 - s + 2 * (m - (2 * q + 1))) + 1 := by omega
    rw [hexp, integral_cexp_half_I_mul_sq_odd hlam, mul_zero]

/-- At the symmetric saddle $u_j = 0$, every odd-index swallowtail ($A_4$) transseries coefficient
vanishes identically whenever $\mathrm{Im}(2 y) > 0$. -/
theorem swallowtailTransseriesIntegralCoeff_zero_saddle_odd {x y z : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA4Phase x y z)) 0).im) (k : ℝ) (n : ℕ) :
    swallowtailTransseriesIntegralCoeff x y z 0 k (2 * n + 1) = 0 := by
  rw [swallowtailTransseriesIntegralCoeff_eq_of_im_pos hlam k (2 * n + 1)]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun s _ ↦ ?_)
  have hsub : 2 * n + 1 - 2 * j ≠ 0 := by rw [Finset.mem_range] at hj; omega
  simp [zero_pow hsub]

/-- General-$m$ Lebesgue integrability of the butterfly ($A_5$) transseries integrand over
$\mathbb{R}$ whenever $\mathrm{Im}(f_{A_5}''(u_j)) > 0$. -/
theorem integrable_butterflyTransseriesIntegrand {x y z w u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA5Phase x y z w)) u_j).im) (k : ℝ) (m : ℕ) :
    Integrable fun u : ℝ ↦
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j *
          (u : ℂ) ^ 2) *
        ((20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
          6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3) ^ m := by
  let a : ℂ := (20 * u_j ^ 3 + 4 * u_j * w + z) / (k : ℂ) ^ (3 / 2 : ℂ)
  let b : ℂ := (15 * u_j ^ 2 + w) / (k : ℂ) ^ 2
  let c : ℂ := 6 * u_j / (k : ℂ) ^ (5 / 2 : ℂ)
  let d : ℂ := 1 / (k : ℂ) ^ 3
  have hrew : ∀ u : ℝ,
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j *
          (u : ℂ) ^ 2) *
        ((20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
          6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (m - r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * ((m - r).choose t : ℂ) *
          a ^ s * c ^ (r - s) * b ^ t * d ^ (m - r - t)) *
          (Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j *
            (u : ℂ) ^ 2) * (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * t + 6 * (m - r - t))) :=
    fun u ↦ by
      rw [show (20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
            (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
            6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3 =
          a * (u : ℂ) ^ 3 + b * (u : ℂ) ^ 4 + c * (u : ℂ) ^ 5 + d * (u : ℂ) ^ 6 by
            dsimp [a, b, c, d]; ring,
        butterfly_poly_pow_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hrew]
  exact integrable_finset_sum' _ fun r _ ↦ integrable_finset_sum' _ fun s _ ↦
    integrable_finset_sum' _ fun t _ ↦
      (integrable_cexp_quadratic_mul_pow hlam
        (3 * s + 5 * (r - s) + 4 * t + 6 * (m - r - t))).const_mul _

/-- General-$m$ exact closed-form evaluation of `butterflyTransseriesIntegralCoeff` whenever
$\mathrm{Im}(f_{A_5}''(u_j)) > 0$: odd total-degree multinomial terms vanish identically, leaving
the exact even-index Gaussian moment triple sum. -/
theorem butterflyTransseriesIntegralCoeff_eq_of_im_pos {x y z w u_j : ℂ}
    (hlam : 0 < (deriv (deriv (catastropheA5Phase x y z w)) u_j).im) (k : ℝ) (m : ℕ) :
    let lam := deriv (deriv (catastropheA5Phase x y z w)) u_j
    butterflyTransseriesIntegralCoeff x y z w u_j k m =
      (Complex.I * (k : ℂ)) ^ m / (m.factorial : ℂ) *
        ∑ j ∈ Finset.range (m / 2 + 1), ∑ s ∈ Finset.range (2 * j + 1),
          ∑ t ∈ Finset.range (m - 2 * j + 1),
            (m.choose (2 * j) : ℂ) * ((2 * j).choose s : ℂ) * ((m - 2 * j).choose t : ℂ) *
              ((20 * u_j ^ 3 + 4 * u_j * w + z) / (k : ℂ) ^ (3 / 2 : ℂ)) ^ s *
              (6 * u_j / (k : ℂ) ^ (5 / 2 : ℂ)) ^ (2 * j - s) *
              ((15 * u_j ^ 2 + w) / (k : ℂ) ^ 2) ^ t *
              ((1 : ℂ) / (k : ℂ) ^ 3) ^ (m - 2 * j - t) *
              ((2 * Real.pi * Complex.I / lam) ^ (1 / 2 : ℂ) *
                (2 * Complex.I / lam) ^ (3 * m - j - s - t) *
                ((Int.doubleFactorial (2 * ((3 * m - j - s - t : ℕ) : ℤ) - 1) : ℕ) : ℂ) /
                (2 : ℂ) ^ (3 * m - j - s - t)) := by
  intro lam
  let a : ℂ := (20 * u_j ^ 3 + 4 * u_j * w + z) / (k : ℂ) ^ (3 / 2 : ℂ)
  let b : ℂ := (15 * u_j ^ 2 + w) / (k : ℂ) ^ 2
  let c : ℂ := 6 * u_j / (k : ℂ) ^ (5 / 2 : ℂ)
  let d : ℂ := 1 / (k : ℂ) ^ 3
  rw [butterflyTransseriesIntegralCoeff_apply]
  congr 1
  have hrew : ∀ u : ℝ,
      Complex.exp ((Complex.I / 2) * deriv (deriv (catastropheA5Phase x y z w)) u_j *
          (u : ℂ) ^ 2) *
        ((20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
          6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3) ^ m =
      ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (m - r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * ((m - r).choose t : ℂ) *
          a ^ s * c ^ (r - s) * b ^ t * d ^ (m - r - t)) *
          (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * t + 6 * (m - r - t))) := fun u ↦ by
    rw [show (20 * u_j ^ 3 + 4 * u_j * w + z) * (u : ℂ) ^ 3 / (k : ℂ) ^ (3 / 2 : ℂ) +
          (15 * u_j ^ 2 + w) * (u : ℂ) ^ 4 / (k : ℂ) ^ 2 +
          6 * u_j * (u : ℂ) ^ 5 / (k : ℂ) ^ (5 / 2 : ℂ) + (u : ℂ) ^ 6 / (k : ℂ) ^ 3 =
        a * (u : ℂ) ^ 3 + b * (u : ℂ) ^ 4 + c * (u : ℂ) ^ 5 + d * (u : ℂ) ^ 6 by
          dsimp [a, b, c, d]; ring,
      butterfly_poly_pow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by dsimp [lam]; ring
  simp_rw [hrew]
  rw [integral_finset_sum' _ fun r _ ↦ integrable_finset_sum' _ fun s _ ↦
    integrable_finset_sum' _ fun t _ ↦
      (integrable_cexp_quadratic_mul_pow hlam _).const_mul _]
  have hinner : ∀ r ∈ Finset.range (m + 1),
      (∫ u : ℝ, ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (m - r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * ((m - r).choose t : ℂ) *
          a ^ s * c ^ (r - s) * b ^ t * d ^ (m - r - t)) *
          (Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * t + 6 * (m - r - t)))) =
      ∑ s ∈ Finset.range (r + 1), ∑ t ∈ Finset.range (m - r + 1),
        ((m.choose r : ℂ) * (r.choose s : ℂ) * ((m - r).choose t : ℂ) *
          a ^ s * c ^ (r - s) * b ^ t * d ^ (m - r - t)) *
          ∫ u : ℝ, Complex.exp ((Complex.I / 2) * lam * (u : ℂ) ^ 2) *
            (u : ℂ) ^ (3 * s + 5 * (r - s) + 4 * t + 6 * (m - r - t)) := fun r _ ↦ by
    rw [integral_finset_sum' _ fun s _ ↦ integrable_finset_sum' _ fun t _ ↦
      (integrable_cexp_quadratic_mul_pow hlam _).const_mul _]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finset_sum' _ fun t _ ↦
      (integrable_cexp_quadratic_mul_pow hlam _).const_mul _]
    simp_rw [integral_const_mul]; rfl
  rw [Finset.sum_congr rfl hinner, sum_range_even_eq m _ fun r hr ↦ ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s hs ↦
      Finset.sum_congr rfl fun t ht ↦ ?_
    have h2j : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
    have hsj : s ≤ 2 * j := by rw [Finset.mem_range] at hs; omega
    have htm : t ≤ m - 2 * j := by rw [Finset.mem_range] at ht; omega
    have hexp : 3 * s + 5 * (2 * j - s) + 4 * t + 6 * (m - 2 * j - t) =
        2 * (3 * m - j - s - t) := by omega
    rw [hexp, integral_cexp_half_I_mul_sq_even hlam (3 * m - j - s - t)]
  · obtain ⟨q, rfl⟩ := hr
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ ?_
    have hsq : s ≤ 2 * q + 1 := by rw [Finset.mem_range] at hs; omega
    have htm : t ≤ m - (2 * q + 1) := by rw [Finset.mem_range] at ht; omega
    have hexp : 3 * s + 5 * (2 * q + 1 - s) + 4 * t + 6 * (m - (2 * q + 1) - t) =
        2 * (5 * q + 2 - s + 2 * t + 3 * (m - (2 * q + 1) - t)) + 1 := by omega
    rw [hexp, integral_cexp_half_I_mul_sq_odd hlam, mul_zero]

/-! ### 4. Section VII: Classical Particle Action, Euler--Lagrange Repair, and Wick Rotation -/

/-- Classical mechanical Lagrangian $L(t, (q, v)) = \frac{1}{2} m v^2 - V(q)$. -/
def particleLagrangian (m : ℝ) (V : ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun _ p ↦ (1 / 2) * m * p.2 ^ 2 - V p.1
/-- Unapplied definitional form of `particleLagrangian`. -/
theorem particleLagrangian_def (m : ℝ) (V : ℝ → ℝ) :
    particleLagrangian m V = fun _ p ↦ (1 / 2) * m * p.2 ^ 2 - V p.1 := by rfl
/-- Evaluation of `particleLagrangian`. -/
@[simp, grind =] theorem particleLagrangian_apply (m : ℝ) (V : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    particleLagrangian m V t p = (1 / 2) * m * p.2 ^ 2 - V p.1 := by rfl

/-- Explicit interval-integral form of `TauCeti.lagrangianAction` for `particleLagrangian`. -/
theorem lagrangianAction_particleLagrangian (m : ℝ) (V x : ℝ → ℝ) (T : ℝ) :
    TauCeti.lagrangianAction (particleLagrangian m V) x 0 T =
      ∫ t in 0..T, ((1 / 2) * m * (deriv x t) ^ 2 - V (x t)) := by
  simp [TauCeti.lagrangianAction_def]

/-- Repaired Euler--Lagrange characterization of classical stationary paths: for $T > 0$, a $C^2$
trajectory $x$ on $[0, T]$, and a potential $V$ that is $C^2$ along $x$, Hamilton's principle
`TauCeti.IsActionStationary 2 (particleLagrangian m V) x 0 T` holds if and only if
$m \ddot{x}(t) = -V'(x(t))$ on $(0, T)$. -/
theorem isActionStationary_particleLagrangian_iff {m T : ℝ} {V x : ℝ → ℝ} (hT : 0 < T)
    (hq : ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 x t)
    (hV : ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 V (x t)) :
    TauCeti.IsActionStationary 2 (particleLagrangian m V) x 0 T ↔
      ∀ t ∈ Set.Ioo 0 T, m * deriv (deriv x) t = -deriv V (x t) := by
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT.le
  have huIoo : Set.uIoo 0 T = Set.Ioo 0 T := Set.uIoo_of_le hT.le
  have hL : ∀ t ∈ Set.uIcc 0 T,
      ContDiffAt ℝ 2 (Function.uncurry (particleLagrangian m V)) (t, (x t, deriv x t)) := by
    intro t ht; rw [huIcc] at ht
    exact (((contDiffAt_const (c := (1 / 2) * m)).mul (contDiffAt_snd.snd.pow 2)).sub
      ((hV t ht).comp (t, (x t, deriv x t)) contDiffAt_snd.fst)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by simp [Function.uncurry])
  have hq_uIcc : ∀ t ∈ Set.uIcc 0 T, ContDiffAt ℝ 2 x t := by rwa [huIcc]
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by decide) hq_uIcc hL, huIoo]
  have hmom_eq : ∀ s : ℝ,
      fderiv ℝ (fun u : ℝ ↦ particleLagrangian m V s (x s, u)) (deriv x s) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (m * deriv x s) := fun s ↦ by
    simp only [particleLagrangian_apply]
    exact ((((hasDerivAt_pow 2 (deriv x s)).const_mul ((1 / 2) * m)).sub
      (hasDerivAt_const (deriv x s) (V (x s)))).congr_deriv
      (by push_cast; ring)).hasFDerivAt.fderiv
  refine forall₂_congr fun t ht ↦ ?_
  have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hforce_eq :
      fderiv ℝ (fun y : ℝ ↦ particleLagrangian m V t (y, deriv x t)) (x t) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (-deriv V (x t)) := by
    simp only [particleLagrangian_apply]
    have hVd : DifferentiableAt ℝ V (x t) := (hV t htIcc).differentiableAt (by decide)
    exact (((hasDerivAt_const (x t) ((1 / 2) * m * (deriv x t) ^ 2)).sub
      hVd.hasDerivAt).congr_deriv (by ring)).hasFDerivAt.fderiv
  have hdx_diff : DifferentiableAt ℝ (deriv x) t :=
    ((hq t htIcc).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hL_eq : ∀ c : ℝ, L c = (ContinuousLinearMap.id ℝ ℝ).smulRight c := fun c ↦
    ContinuousLinearMap.ext fun v ↦ by simp [L, mul_comm]
  have hL_deriv : HasDerivAt (fun s : ℝ ↦ L (m * deriv x s)) (L (m * deriv (deriv x) t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hdx_diff.hasDerivAt.const_mul m)
  simp_rw [hmom_eq, hforce_eq, ← hL_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hL_deriv⟩
  simpa [L] using ContinuousLinearMap.ext_iff.mp (hL_deriv.unique h) 1

/-- Harmonic-oscillator counterexample refuting the second-derivative force equation
$m \ddot{x}(t) = -V''(x(t))$: for $m = 1$, $T = \pi$, $V(q) = \frac{1}{2} q^2$, and
$x(t) = \cos t$, `IsActionStationary` holds whereas $m \ddot{x}(\pi / 2) = 0 \neq -1$. -/
theorem eulerLagrange_printed_second_deriv_counterexample :
    (0 < Real.pi ∧
      BddBelow (Set.range (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) ∧
      ContDiff ℝ (⊤ : ℕ∞) Real.cos) ∧
    TauCeti.IsActionStationary 2
      (particleLagrangian 1 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2)) Real.cos 0 Real.pi ∧
    ¬ (∀ t ∈ Set.Ioo 0 Real.pi,
        (1 : ℝ) * deriv (deriv Real.cos) t =
          -deriv (deriv (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2)) (Real.cos t)) := by
  have hV_d1 : deriv (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) = fun q ↦ q := by
    ext q
    exact (((hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ)).congr_deriv (by push_cast; ring)).deriv
  have hV_d2 : deriv (deriv (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2)) = fun _ ↦ 1 := by
    rw [hV_d1]; ext q; exact deriv_id q
  have hcos_d2 : deriv (deriv Real.cos) = fun t ↦ -Real.cos t := by
    rw [show deriv Real.cos = fun t ↦ -Real.sin t from funext fun _ ↦ Real.deriv_cos]
    ext t; exact (Real.hasDerivAt_sin t).neg.deriv
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  have hV_smooth2 : ContDiff ℝ 2 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  refine ⟨⟨Real.pi_pos, ⟨0, ?_⟩, hV_smooth, Real.contDiff_cos⟩, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩; positivity
  · rw [isActionStationary_particleLagrangian_iff Real.pi_pos
      (fun _ _ ↦ Real.contDiff_cos.contDiffAt) (fun _ _ ↦ hV_smooth2.contDiffAt)]
    intro t _; rw [hcos_d2, hV_d1]; ring
  · intro hfalse
    have hval := hfalse (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    rw [hcos_d2, hV_d2, Real.cos_pi_div_two] at hval; norm_num at hval

/-- Smooth Cherman--Dorigoni--Ünsal Wick-rotated exponent
$i S_\vartheta[x] = i e^{i\vartheta} \int_0^T [\frac{1}{2} m \dot{x}(t)^2 -
e^{-2 i \vartheta} V(x(t))]\,\mathrm{d}t$. -/
def wickRotatedExpAction (m : ℝ) (V : ℝ → ℝ) (T ϑ : ℝ) (x : ℝ → ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (ϑ : ℂ)) *
    ∫ t in 0..T, ((1 / 2 : ℂ) * (m : ℂ) * ((deriv x t : ℝ) : ℂ) ^ 2 -
      Complex.exp (-Complex.I * 2 * (ϑ : ℂ)) * (V (x t) : ℂ))
/-- Unapplied definitional form of `wickRotatedExpAction`. -/
theorem wickRotatedExpAction_def :
    wickRotatedExpAction = fun (m : ℝ) (V : ℝ → ℝ) (T ϑ : ℝ) (x : ℝ → ℝ) ↦
      Complex.I * Complex.exp (Complex.I * (ϑ : ℂ)) *
        ∫ t in 0..T, ((1 / 2 : ℂ) * (m : ℂ) * ((deriv x t : ℝ) : ℂ) ^ 2 -
          Complex.exp (-Complex.I * 2 * (ϑ : ℂ)) * (V (x t) : ℂ)) := by rfl
/-- Evaluation of `wickRotatedExpAction`. -/
@[simp, grind =] theorem wickRotatedExpAction_apply (m : ℝ) (V : ℝ → ℝ) (T ϑ : ℝ) (x : ℝ → ℝ) :
    wickRotatedExpAction m V T ϑ x = Complex.I * Complex.exp (Complex.I * (ϑ : ℂ)) *
      ∫ t in 0..T, ((1 / 2 : ℂ) * (m : ℂ) * ((deriv x t : ℝ) : ℂ) ^ 2 -
        Complex.exp (-Complex.I * 2 * (ϑ : ℂ)) * (V (x t) : ℂ)) := by rfl

/-- Euclidean particle action
$S_E[x] = \int_0^T [\frac{1}{2} m \dot{x}(t)^2 + V(x(t))]\,\mathrm{d}t$. -/
def euclideanParticleAction (m : ℝ) (V : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) : ℝ :=
  ∫ t in 0..T, ((1 / 2) * m * (deriv x t) ^ 2 + V (x t))
/-- Unapplied definitional form of `euclideanParticleAction`. -/
theorem euclideanParticleAction_def :
    euclideanParticleAction = fun (m : ℝ) (V : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) ↦
      ∫ t in 0..T, ((1 / 2) * m * (deriv x t) ^ 2 + V (x t)) := by rfl
/-- Evaluation of `euclideanParticleAction`. -/
@[simp, grind =] theorem euclideanParticleAction_apply (m : ℝ) (V : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    euclideanParticleAction m V T x = ∫ t in 0..T, ((1 / 2) * m * (deriv x t) ^ 2 + V (x t)) := by
  rfl

/-- At $\vartheta = 0$, the Wick-rotated exponent $i S_0[x]$ recovers $i S[x]$. -/
theorem wickRotatedExpAction_zero (m : ℝ) (V : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    wickRotatedExpAction m V T 0 x =
      Complex.I * (TauCeti.lagrangianAction (particleLagrangian m V) x 0 T : ℂ) := by
  rw [wickRotatedExpAction_apply, lagrangianAction_particleLagrangian]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul]
  congr 1; rw [← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring

/-- At $\vartheta = \pi / 2$, the Wick-rotated exponent satisfies $i S_{\pi/2}[x] = -S_E[x]$. -/
theorem wickRotatedExpAction_pi_div_two (m : ℝ) (V : ℝ → ℝ) (T : ℝ) (x : ℝ → ℝ) :
    wickRotatedExpAction m V T (Real.pi / 2) x = -(euclideanParticleAction m V T x : ℂ) := by
  rw [wickRotatedExpAction_apply, euclideanParticleAction_apply]
  have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]; simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  have hexp2 : Complex.exp (-Complex.I * 2 * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    rw [show -Complex.I * 2 * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp1, hexp2, Complex.I_mul_I, neg_one_mul, neg_inj, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring

/-- Lower bound on the Euclidean action for bounded-below potentials: if $m \ge 0$, $T \ge 0$, and
$V(q) \ge M$ everywhere, then $S_E[x] \ge T M$. -/
theorem euclideanParticleAction_ge_of_bddBelow {m T M : ℝ} {V x : ℝ → ℝ}
    (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hkin : IntervalIntegrable (fun t ↦ (deriv x t) ^ 2) volume 0 T)
    (hpot : IntervalIntegrable (fun t ↦ V (x t)) volume 0 T)
    (hM : ∀ q, M ≤ V q) :
    T * M ≤ euclideanParticleAction m V T x := by
  rw [euclideanParticleAction_apply, ← show ∫ _ in 0..T, M = T * M by simp]
  refine intervalIntegral.integral_mono_on hT intervalIntegrable_const
    ((hkin.const_mul ((1 / 2) * m)).add hpot) fun t _ ↦ ?_
  have hsq : 0 ≤ (1 / 2) * m * (deriv x t) ^ 2 := by positivity
  linarith [hM (x t)]

/-- The canonical double-well potential `TauCeti.doubleWell` is nonnegative everywhere. -/
theorem doubleWell_nonneg (q : ℝ) : 0 ≤ TauCeti.doubleWell q := by
  rw [TauCeti.doubleWell_def]; exact sq_nonneg (q ^ 2 - 1)

/-- The range of `TauCeti.doubleWell` is bounded from below. -/
theorem bddBelow_range_doubleWell : BddBelow (Set.range TauCeti.doubleWell) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact doubleWell_nonneg q⟩

/-- Nonnegativity of the Euclidean action for the double-well potential `TauCeti.doubleWell`. -/
theorem euclideanParticleAction_doubleWell_nonneg {m T : ℝ} {x : ℝ → ℝ}
    (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hkin : IntervalIntegrable (fun t ↦ (deriv x t) ^ 2) volume 0 T)
    (hpot : IntervalIntegrable (fun t ↦ TauCeti.doubleWell (x t)) volume 0 T) :
    0 ≤ euclideanParticleAction m TauCeti.doubleWell T x := by
  simpa using euclideanParticleAction_ge_of_bddBelow hm hT hkin hpot doubleWell_nonneg

/-- Divergence of the naive Wick-rotated integral on $\mathbb{R}$ for the unbounded cubic Airy
potential $f(u) = u^3 / 3 + y u$: for every $k > 0$, $\theta \in (0, \pi / 2]$, and $y \in
\mathbb{R}$, $u \mapsto \exp(i k e^{i\theta} (u^3 / 3 + y u))$ is not integrable on $\mathbb{R}$. -/
theorem not_integrable_rotated_cubic_phase {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Set.Ioc 0 (Real.pi / 2)) (y : ℝ) :
    ¬ Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((u ^ 3 / 3 + y * u : ℝ) : ℂ))) := by
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      ((u ^ 3 / 3 + y * u : ℝ) : ℂ))
  intro (hint : Integrable g)
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  let R : ℝ := -(1 + 3 * |y|)
  have hge : ∀ u ∈ Set.Iic R, (1 : ℝ≥0∞) ≤ ‖g u‖₊ := fun u hu ↦ by
    have hu_le : u ≤ -(1 + 3 * |y|) := hu
    have hu_neg : u < 0 := by linarith [abs_nonneg y]
    have hu2_ge : 3 * |y| ≤ u ^ 2 := by nlinarith [abs_nonneg y]
    have hquad_nonneg : 0 ≤ u ^ 2 / 3 + y := by linarith [neg_abs_le y]
    have hcubic_nonpos : u ^ 3 / 3 + y * u ≤ 0 := by
      rw [show u ^ 3 / 3 + y * u = u * (u ^ 2 / 3 + y) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hu_neg.le hquad_nonneg
    have hre : (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
        ((u ^ 3 / 3 + y * u : ℝ) : ℂ)).re = -k * Real.sin θ * (u ^ 3 / 3 + y * u) := by
      rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnorm_ge : 1 ≤ ‖g u‖ := by
      dsimp only [g]; rw [Complex.norm_exp, hre]
      exact Real.one_le_exp (by nlinarith [mul_pos hk hsin])
    exact ENNReal.one_le_coe_iff.mpr (by exact_mod_cast hnorm_ge)
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ u in Set.Iic R, ‖g u‖₊ := by
    calc
      (⊤ : ℝ≥0∞) = volume (Set.Iic R) := Real.volume_Iic.symm
      _ = ∫⁻ _ in Set.Iic R, (1 : ℝ≥0∞) := (setLIntegral_one (Set.Iic R)).symm
      _ ≤ _ := setLIntegral_mono' measurableSet_Iic hge
  exact lt_irrefl ⊤ (htop.trans_lt hint.integrableOn.2)

private lemma integrable_exp_neg_mul_pow_four {r : ℝ} (hr : 0 < r) :
    Integrable fun u : ℝ ↦ Real.exp (-r * u ^ 4) := by
  refine ((integrable_exp_neg_mul_sq (half_pos hr)).const_mul (Real.exp (r / 2))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (1 / 2 : ℝ) * u ^ 2 ≤ u ^ 4 + 1 / 2 := by nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]
  nlinarith

private lemma integrable_pow_four_mul_exp_neg_mul_pow_four {r : ℝ} (hr : 0 < r) :
    Integrable fun u : ℝ ↦ u ^ 4 * Real.exp (-r * u ^ 4) := by
  refine ((integrable_exp_neg_mul_pow_four (half_pos hr)).const_mul (2 / r)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : (r / 2) * u ^ 4 ≤ Real.exp ((r / 2) * u ^ 4) :=
    le_trans (by linarith) (Real.add_one_le_exp ((r / 2) * u ^ 4))
  have hmul : (r / 2) * u ^ 4 * Real.exp (-r * u ^ 4) ≤
      Real.exp ((r / 2) * u ^ 4) * Real.exp (-r * u ^ 4) :=
    mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
  rw [← Real.exp_add, show (r / 2) * u ^ 4 + -r * u ^ 4 = -(r / 2) * u ^ 4 by ring] at hmul
  have hr2 : 0 < r / 2 := half_pos hr
  calc u ^ 4 * Real.exp (-r * u ^ 4)
      = (2 / r) * ((r / 2) * u ^ 4 * Real.exp (-r * u ^ 4)) := by
        field_simp [hr.ne']
    _ ≤ (2 / r) * Real.exp (-(r / 2) * u ^ 4) := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Positivity of the canonical real quartic exponential integral $\int_{\mathbb{R}} e^{-u^4}\,
\mathrm{d}u$. -/
theorem integral_exp_neg_pow_four_pos : 0 < ∫ u : ℝ, Real.exp (-(u ^ 4)) := by
  have hint : Integrable fun u : ℝ ↦ Real.exp (-(u ^ 4)) := by
    simpa using integrable_exp_neg_mul_pow_four one_pos
  have hlt : 0 < ∫ u in Set.Icc (0 : ℝ) 1, Real.exp (-(u ^ 4)) := by
    have hlo : ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.exp (-1) ≤ Real.exp (-(u ^ 4)) := fun u hu ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hu4 : u ^ 4 ≤ 1 := pow_le_one₀ hu.1 hu.2
      linarith
    have hint_on : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u ^ 4))) (Set.Icc 0 1) :=
      hint.integrableOn
    have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) (Set.Icc (0 : ℝ) 1) :=
      integrableOn_const (hs := by simp)
    have hle := MeasureTheory.setIntegral_mono_on hconst hint_on measurableSet_Icc hlo
    simp only [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal
      zero_le_one, smul_eq_mul, one_mul] at hle
    exact (Real.exp_pos (-1)).trans_le hle
  have hge := MeasureTheory.setIntegral_le_integral (s := Set.Icc 0 1) hint
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  exact hlt.trans_le hge

/-- Exact analytic quartic exponential integral: for every $a \in \mathbb{C}$ with
$\mathrm{Re}(a) > 0$,
$\int_{\mathbb{R}} \exp(-a u^4)\,\mathrm{d}u = \left(\int_{\mathbb{R}} e^{-u^4}\,\mathrm{d}u
\right) a^{-1/4}$. -/
theorem integral_cexp_neg_mul_pow_four {a : ℂ} (ha : 0 < a.re) :
    (∫ u : ℝ, Complex.exp (-a * (u : ℂ) ^ 4)) =
      ((∫ u : ℝ, Real.exp (-(u ^ 4)) : ℝ) : ℂ) * a ^ (-(1 / 4 : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let C₀ : ℝ := ∫ u : ℝ, Real.exp (-(u ^ 4))
  let F : ℂ → ℂ := fun z ↦ ∫ u : ℝ, Complex.exp (-z * (u : ℂ) ^ 4)
  let G : ℂ → ℂ := fun z ↦ (C₀ : ℂ) * z ^ (-(1 / 4 : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    have hpc : IsPathConnected U := ⟨1, by simp [U], fun z hz ↦ by
      refine ⟨⟨⟨fun t ↦ ((1 - t : ℝ) : ℂ) • (1 : ℂ) + (t : ℂ) • z, by fun_prop⟩,
        by simp, by simp⟩, fun t ↦ ?_⟩
      change 0 < ((((1 - (t : ℝ) : ℝ) : ℂ) • (1 : ℂ) + ((t : ℝ) : ℂ) • z).re)
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_one, sub_zero, zero_mul]
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; linarith
      · have : 0 < (t : ℝ) * z.re := mul_pos ht0' hz
        linarith⟩
    exact hpc.isConnected.isPreconnected
  have hF_diff : DifferentiableOn ℂ F U := fun z₀ hz₀ ↦ by
    have hz₀_pos : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀_pos
    let s : Set ℂ := Metric.ball z₀ r
    have hs : s ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hr
    let Fp : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-z * (u : ℂ) ^ 4)
    let Fp' : ℂ → ℝ → ℂ := fun z u ↦ -((u : ℂ) ^ 4) * Complex.exp (-z * (u : ℂ) ^ 4)
    let bnd : ℝ → ℝ := fun u ↦ u ^ 4 * Real.exp (-r * u ^ 4)
    have hre_ball : ∀ z ∈ s, r < z.re := fun z hz ↦ by
      have hd : dist z z₀ < r := hz
      have hre_le : z₀.re - z.re ≤ ‖z - z₀‖ := by
        calc z₀.re - z.re = (z₀ - z).re := rfl
          _ ≤ ‖z₀ - z‖ := Complex.re_le_norm _
          _ = ‖z - z₀‖ := norm_sub_rev _ _
      rw [Complex.dist_eq] at hd
      dsimp [r] at *; linarith
    have hFp_int : ∀ z ∈ s, Integrable (Fp z) volume := fun z hz ↦ by
      have hz_re : 0 < z.re := lt_trans hr (hre_ball z hz)
      refine (integrable_exp_neg_mul_pow_four hz_re).mono'
        (by dsimp [Fp]; fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp [Fp]
      rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hderiv : ∀ z ∈ s, ∀ u : ℝ, HasDerivAt (fun w ↦ Fp w u) (Fp' z u) z := fun z _ u ↦ by
      dsimp [Fp, Fp']
      exact (((hasDerivAt_id z).neg.mul_const ((u : ℂ) ^ 4)).cexp).congr_deriv (by simp; ring)
    have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := Fp) (F' := Fp') (bound := bnd) hs
      (Filter.eventually_of_mem hs fun z hz ↦ (hFp_int z hz).aestronglyMeasurable)
      (hFp_int z₀ (Metric.mem_ball_self hr))
      (by dsimp [Fp']; fun_prop)
      (Filter.Eventually.of_forall fun u z hz ↦ by
        dsimp [Fp', bnd]
        have hpow4 : |(u : ℝ)| ^ 4 = u ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        rw [norm_mul, norm_neg, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, hpow4,
          Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hzr : r < z.re := hre_ball z hz
        have hu4 : 0 ≤ u ^ 4 := by positivity
        nlinarith)
      (integrable_pow_four_mul_exp_neg_mul_pow_four hr)
      (Filter.Eventually.of_forall fun u z hz ↦ hderiv z hz u)
    exact hhas.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun z₀ hz₀ ↦
    ((hasDerivAt_id z₀).cpow_const (Or.inl hz₀) |>.const_mul
      (C₀ : ℂ)).differentiableAt.differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal_eq : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := fun x hx ↦ by
    have hcomp : F (x : ℂ) = ↑(∫ u : ℝ, Real.exp (-x * u ^ 4)) := by
      dsimp only [F]
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hx4 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hsubst : (∫ u : ℝ, Real.exp (-x * u ^ 4)) = x ^ (-(1 / 4 : ℝ)) * C₀ := by
      have hfn : (fun u : ℝ ↦ Real.exp (-x * u ^ 4)) =
          fun u : ℝ ↦ Real.exp (-((x ^ (1 / 4 : ℝ) * u) ^ 4)) := by
        ext u
        congr 1
        rw [mul_pow, hx4]
        ring
      rw [hfn, MeasureTheory.Measure.integral_comp_mul_left
        (fun v : ℝ ↦ Real.exp (-(v ^ 4))) (x ^ (1 / 4 : ℝ))]
      have hpos4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
      rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hpos4), ← Real.rpow_neg hx.le]
    dsimp only [G]
    rw [hcomp, hsubst, Complex.ofReal_mul, mul_comm, Complex.ofReal_cpow hx.le]
    push_cast
    ring
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, F z = G z := by
    rw [Filter.frequently_iff]
    intro V hV
    rcases mem_nhdsWithin.mp hV with ⟨W, hW_open, hW1, hWV⟩
    rcases Metric.isOpen_iff.mp hW_open 1 hW1 with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let x : ℝ := 1 + δ
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hx_ne : (x : ℂ) ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [x, Complex.ofReal_re, Complex.one_re] at hre
      linarith
    have hx_ball : (x : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq, show (x : ℂ) - 1 = (δ : ℂ) by
        dsimp [x]; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    exact ⟨(x : ℂ), hWV ⟨hball hx_ball, hx_ne⟩, hreal_eq x hx_pos⟩
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_pre (by simp [U]) hfreq ha

/-- Boundary limit $\theta \to 0^+$ of the rotated quartic oscillatory integral
$\int_{\mathbb{R}} \exp(i k e^{i\theta} u^4)\,\mathrm{d}u$ for $k > 0$. -/
theorem tendsto_integral_cexp_I_mul_exp_I_mul_pow_four {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun θ : ℝ ↦ ∫ u : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ) ^ 4))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (((∫ u : ℝ, Real.exp (-(u ^ 4)) : ℝ) : ℂ) *
        (-Complex.I * (k : ℂ)) ^ (-(1 / 4 : ℂ)))) := by
  let a : ℝ → ℂ := fun θ ↦ -Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let C₀ : ℝ := ∫ u : ℝ, Real.exp (-(u ^ 4))
  let g : ℝ → ℂ := fun θ ↦ (C₀ : ℂ) * (a θ) ^ (-(1 / 4 : ℂ))
  have heq : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (∫ u : ℝ, Complex.exp
        (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ) ^ 4)) = g θ := by
    intro θ hθ
    have ha_re : 0 < (a θ).re := by
      have hre : (a θ).re = k * Real.sin θ := by
        dsimp [a]
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre]
      exact mul_pos hk (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    simpa [a, C₀, g] using integral_cexp_neg_mul_pow_four ha_re
  have ha0 : a 0 = -Complex.I * (k : ℂ) := by simp [a]
  have hslit : a 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [ha0]; simp [hk.ne']))
  have ha_cont : Continuous a := by unfold a; fun_prop
  have hlim_g : Filter.Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (g 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_const_nhds.mul ((continuousAt_cpow_const hslit).tendsto.comp ha_cont.continuousAt))
  rw [show g 0 = (C₀ : ℂ) * (-Complex.I * (k : ℂ)) ^ (-(1 / 4 : ℂ)) by simp [g, ha0]] at hlim_g
  exact hlim_g.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun _ hθ ↦
    (heq _ hθ).symm)

/-- Nonzero boundary limit $\theta \to 0^+$ of the prefactor-normalized quartic oscillatory
integral for $k > 0$. -/
theorem exists_ne_zero_tendsto_oscillatoryPrefactor_quartic {k : ℝ} (hk : 0 < k) :
    ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun θ : ℝ ↦ oscillatoryPrefactor 1 k * ∫ u : ℝ,
        Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ) ^ 4))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L) := by
  refine ⟨oscillatoryPrefactor 1 k * (((∫ u : ℝ, Real.exp (-(u ^ 4)) : ℝ) : ℂ) *
      (-Complex.I * (k : ℂ)) ^ (-(1 / 4 : ℂ))), ?_,
    tendsto_const_nhds.mul (tendsto_integral_cexp_I_mul_exp_I_mul_pow_four hk)⟩
  have hp : oscillatoryPrefactor 1 k ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
    (Complex.ofReal_ne_zero.mpr hk.ne') (by simp [Real.pi_ne_zero, Complex.I_ne_zero])))
  exact mul_ne_zero hp (mul_ne_zero (Complex.ofReal_ne_zero.mpr integral_exp_neg_pow_four_pos.ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [Complex.I_ne_zero, hk.ne']))))

end

end Papers.arxiv_2606_28271
