module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2604_27951.Cb2TestFun
public import Papers.arxiv_2604_27951.Model

import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Basic Adjoint Relationship and Discontinuous Riemann Boundary Value Problem

This module formalizes Section 2 of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951`), deriving the kernel functional equation (Basic Adjoint Relationship), the
boundary-density relation $\pi_\pm(u) = \frac{1}{2}\pi(u, 0)$, the discontinuous Riemann
boundary value problem $\varphi_+(t) = G(t)\varphi_-(t)$, and the geometric and analytic
properties of the coefficient curve $G(\mathbb{R})$.

## Main declarations

* `kernelPoly`, `boundaryPolyPos`, `boundaryPolyNeg`: the diffusion symbol
  $K(x, y) = \frac{1}{2}(x^2 + y^2) + \mu_1 x + \mu_2 y$ and boundary reflection symbols
  $k_\pm(x, y) = r_\pm x + y$.
* `bivariateLaplace`, `lateralLaplacePos`, `lateralLaplaceNeg`: the stationary Laplace
  transform $\phi(x, y)$ on $\mathbb{H}_+$ and lateral boundary Laplace transforms $\phi_\pm(x)$.
* `IsBasicAdjointMeasureTriple`, `kernel_functional_equation`: the stationary Basic Adjoint
  Relationship and Proposition `prop:FE`
  ($K(x, y)\phi(x, y) + \sum_\pm k_\pm(x, y)\phi_\pm(x) = 0$).
* `lateral_density_eq_half_boundary_density`: Corollary 2.3 relating the lateral densities
  $\pi_\pm(u)$ to $\frac{1}{2}\pi(u, 0)$ via the Abelian initial-value limit and Fourier
  uniqueness.
* `kernelRootNeg`, `varphiPos`, `varphiNeg`, `bvpCoeffG`, `discontinuous_bvp`: Proposition
  `prop:bvp_disc` establishing analyticity of $\varphi_\pm$ in the upper and lower half-planes and
  the boundary jump relation $\varphi_+(t) = G(t)\varphi_-(t)$ on $\mathbb{R}$.
* `bvpCoeffG_neg`, `continuous_bvpCoeffG`, `bvpCoeffG_zero`, `tendsto_bvpCoeffG_atTop`,
  `tendsto_bvpCoeffG_atBot`, `bvpCoeffG_notMem_nonposReal`: Lemma `lemma:G(R)` characterizing
  the Hermitian symmetry, continuity at $0$, endpoints at $\pm\infty$, and avoidance of
  $(-\infty, 0]$ by $G(\mathbb{R})$.

## Source correspondence

Corresponds to `main.tex` (Section 2):

* `\label{prop:FE}`, `\label{eq:FE}`: `kernelPoly`, `boundaryPolyPos`, `boundaryPolyNeg`,
  `bivariateLaplace`, `lateralLaplacePos`, `lateralLaplaceNeg`, `IsBasicAdjointMeasureTriple`,
  `kernel_functional_equation`.
* Corollary 2.3 (lines 178--194): `lateral_density_eq_half_boundary_density`.
* `\label{prop:bvp_disc}`, `\label{eq:G}`: `kernelRootNeg`, `varphiPos`,
  `varphiNeg`, `bvpCoeffG`, `discontinuous_bvp`.
* `\label{lemma:G(R)}`: `bvpCoeffG_neg`, `continuous_bvpCoeffG`, `bvpCoeffG_zero`,
  `tendsto_bvpCoeffG_atTop`, `tendsto_bvpCoeffG_atBot`, `bvpCoeffG_notMem_nonposReal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real InnerProductSpace FourierTransform

namespace Papers.arxiv_2604_27951

/-! ### 1. Kernel Polynomials, Laplace Transforms, and Basic Adjoint Relationship -/

section FunctionalEquation

/-- Diffusion kernel polynomial $K(x, y) = \frac{1}{2}(x^2 + y^2) + \mu_1 x + \mu_2 y$. -/
def kernelPoly (mu1 mu2 : ℝ) (x y : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (x ^ 2 + y ^ 2) + (mu1 : ℂ) * x + (mu2 : ℂ) * y

/-- Right-boundary polynomial $k_+(x, y) = r_+ x + y$. -/
def boundaryPolyPos (rPos : ℝ) (x y : ℂ) : ℂ := (rPos : ℂ) * x + y

/-- Left-boundary polynomial $k_-(x, y) = r_- x + y$. -/
def boundaryPolyNeg (rNeg : ℝ) (x y : ℂ) : ℂ := (rNeg : ℂ) * x + y

lemma kernelPoly_def (mu1 mu2 : ℝ) (x y : ℂ) :
    kernelPoly mu1 mu2 x y =
      (1 / 2 : ℂ) * (x ^ 2 + y ^ 2) + (mu1 : ℂ) * x + (mu2 : ℂ) * y := rfl

lemma boundaryPolyPos_def (rPos : ℝ) (x y : ℂ) :
    boundaryPolyPos rPos x y = (rPos : ℂ) * x + y := rfl

lemma boundaryPolyNeg_def (rNeg : ℝ) (x y : ℂ) :
    boundaryPolyNeg rNeg x y = (rNeg : ℂ) * x + y := rfl

/-- Generator action on exponential test functions $f(u, v) = e^{xu + yv}$:
$\frac{1}{2}(x^2 + y^2) e^{xu + yv} + \mu_1 x e^{xu + yv} + \mu_2 y e^{xu + yv}
= K(x, y) e^{xu + yv}$. -/
theorem generator_exp_identity (mu1 mu2 : ℝ) (x y : ℂ) (u v : ℝ) :
    ((1 / 2 : ℂ) * (x ^ 2 + y ^ 2) + (mu1 : ℂ) * x + (mu2 : ℂ) * y) *
        Complex.exp (x * (u : ℂ) + y * (v : ℂ)) =
      kernelPoly mu1 mu2 x y * Complex.exp (x * (u : ℂ) + y * (v : ℂ)) := rfl

/-- Bivariate Laplace transform $\phi(x, y) = \iint \exp(xu + yv)\,d\boldsymbol{\pi}(u, v)$. -/
def bivariateLaplace (πMeasure : Measure (ℝ × ℝ)) (x y : ℂ) : ℂ :=
  ∫ p : ℝ × ℝ, Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ)) ∂πMeasure

/-- Right lateral Laplace transform $\phi_+(x) = \int \exp(xu)\,d\boldsymbol{\pi}_+(u)$. -/
def lateralLaplacePos (πPos : Measure ℝ) (x : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (x * (u : ℂ)) ∂πPos

/-- Left lateral Laplace transform $\phi_-(x) = \int \exp(xu)\,d\boldsymbol{\pi}_-(u)$. -/
def lateralLaplaceNeg (πNeg : Measure ℝ) (x : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (x * (u : ℂ)) ∂πNeg

lemma bivariateLaplace_def (πMeasure : Measure (ℝ × ℝ)) (x y : ℂ) :
    bivariateLaplace πMeasure x y =
      ∫ p : ℝ × ℝ, Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ)) ∂πMeasure := rfl

lemma lateralLaplacePos_def (πPos : Measure ℝ) (x : ℂ) :
    lateralLaplacePos πPos x = ∫ u : ℝ, Complex.exp (x * (u : ℂ)) ∂πPos := rfl

lemma lateralLaplaceNeg_def (πNeg : Measure ℝ) (x : ℂ) :
    lateralLaplaceNeg πNeg x = ∫ u : ℝ, Complex.exp (x * (u : ℂ)) ∂πNeg := rfl

lemma norm_exp_bivariate_le_one {x y : ℂ} (hx : x.re = 0) (hy : y.re ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane2D) :
    ‖Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (x * (p.1 : ℂ) + y * (p.2 : ℂ)).re = y.re * p.2 := by
    simp [hx]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hy hp)

/-- Absolute integrability of $(u, v) \mapsto e^{xu + yv}$ under $\boldsymbol{\pi}$ supported on
$\mathbb{H}_+$ for $\mathrm{Re}(x) = 0$ and $\mathrm{Re}(y) \le 0$. -/
theorem integrable_exp_bivariate {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    {x y : ℂ} (hx : x.re = 0) (hy : y.re ≤ 0) :
    Integrable (fun p : ℝ × ℝ ↦ Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ))) πMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hsupp] with p hp
  exact norm_exp_bivariate_le_one hx hy hp

/-- Uniform bound $\|\phi(x, y)\| \le \boldsymbol{\pi}(\mathbb{R}^2)$ on
$\{\mathrm{Re}(x) = 0,\ \mathrm{Re}(y) \le 0\}$. -/
theorem norm_bivariateLaplace_le {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    {x y : ℂ} (hx : x.re = 0) (hy : y.re ≤ 0) :
    ‖bivariateLaplace πMeasure x y‖ ≤ πMeasure.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := πMeasure) (C := 1)
    (f := fun p : ℝ × ℝ ↦ Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ))) ?_
  · simpa [bivariateLaplace] using h
  · filter_upwards [hsupp] with p hp
    exact norm_exp_bivariate_le_one hx hy hp

/-- Absolute integrability of $u \mapsto e^{xu}$ under $\boldsymbol{\pi}_+$ supported on
$\mathbb{R}_+$ for $\mathrm{Re}(x) \le 0$. -/
theorem integrable_exp_posAxis {πPos : Measure ℝ} [IsFiniteMeasure πPos]
    (hsupp : ∀ᵐ u ∂πPos, u ∈ posAxis) {x : ℂ} (hx : x.re ≤ 0) :
    Integrable (fun u : ℝ ↦ Complex.exp (x * (u : ℂ))) πPos := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hsupp] with u hu
  rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx hu)

/-- Uniform bound $\|\phi_+(x)\| \le \boldsymbol{\pi}_+(\mathbb{R})$ for
$\mathrm{Re}(x) \le 0$. -/
theorem norm_lateralLaplacePos_le {πPos : Measure ℝ} [IsFiniteMeasure πPos]
    (hsupp : ∀ᵐ u ∂πPos, u ∈ posAxis) {x : ℂ} (hx : x.re ≤ 0) :
    ‖lateralLaplacePos πPos x‖ ≤ πPos.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := πPos) (C := 1)
    (f := fun u : ℝ ↦ Complex.exp (x * (u : ℂ))) ?_
  · simpa [lateralLaplacePos] using h
  · filter_upwards [hsupp] with u hu
    rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx hu)

/-- Absolute integrability of $u \mapsto e^{xu}$ under $\boldsymbol{\pi}_-$ supported on
$\mathbb{R}_-$ for $0 \le \mathrm{Re}(x)$. -/
theorem integrable_exp_negAxis {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ u ∂πNeg, u ∈ negAxis) {x : ℂ} (hx : 0 ≤ x.re) :
    Integrable (fun u : ℝ ↦ Complex.exp (x * (u : ℂ))) πNeg := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hsupp] with u hu
  rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx hu)

/-- Uniform bound $\|\phi_-(x)\| \le \boldsymbol{\pi}_-(\mathbb{R})$ for
$0 \le \mathrm{Re}(x)$. -/
theorem norm_lateralLaplaceNeg_le {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ u ∂πNeg, u ∈ negAxis) {x : ℂ} (hx : 0 ≤ x.re) :
    ‖lateralLaplaceNeg πNeg x‖ ≤ πNeg.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := πNeg) (C := 1)
    (f := fun u : ℝ ↦ Complex.exp (x * (u : ℂ))) ?_
  · simpa [lateralLaplaceNeg] using h
  · filter_upwards [hsupp] with u hu
    rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx hu)

/-- Stationary Basic Adjoint Relationship (BAR) for a triple $(\boldsymbol{\pi}, \boldsymbol{\pi}_+,
\boldsymbol{\pi}_-)$ associated with a half-plane reflected Brownian motion with parameters
$(\mathrm{I}_2, R_+, R_-, \mu)$ (`Harrison_Williams_1987`, Proposition `prop:FE`): for every
$C_b^2(\mathbb{H}_+)$ test function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$
(`IsCb2TestFun f`) whose generator image $\mathcal{L} f$ and boundary oblique derivatives
$\nabla f(\cdot, 0) \cdot R_\pm$ are integrable,
$$\iint \mathcal{L} f(u, v)\,d\boldsymbol{\pi}(u, v) +
\sum_{\pm} \int (\nabla f(u, 0) \cdot R_\pm)\,d\boldsymbol{\pi}_\pm(u) = 0.$$ -/
def IsBasicAdjointMeasureTriple (rPos rNeg mu1 mu2 : ℝ)
    (πMeasure : Measure (ℝ × ℝ)) (πPos πNeg : Measure ℝ) : Prop :=
  ∀ (f Lf : ℝ × ℝ → ℂ) (bPos bNeg : ℝ → ℂ),
    IsCb2TestFun f →
    (∀ u v : ℝ, Lf (u, v) =
      (1 / 2 : ℂ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) u +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) v) +
      (mu1 : ℂ) * deriv (fun r : ℝ ↦ f (r, v)) u +
      (mu2 : ℂ) * deriv (fun r : ℝ ↦ f (u, r)) v) →
    (∀ u : ℝ, bPos u =
      (rPos : ℂ) * deriv (fun r : ℝ ↦ f (r, 0)) u + deriv (fun r : ℝ ↦ f (u, r)) 0) →
    (∀ u : ℝ, bNeg u =
      (rNeg : ℂ) * deriv (fun r : ℝ ↦ f (r, 0)) u + deriv (fun r : ℝ ↦ f (u, r)) 0) →
    Integrable Lf πMeasure → Integrable bPos πPos → Integrable bNeg πNeg →
    (∫ p : ℝ × ℝ, Lf p ∂πMeasure) + (∫ u : ℝ, bPos u ∂πPos) + (∫ u : ℝ, bNeg u ∂πNeg) = 0

lemma deriv_exp_mul_ofReal (c a : ℂ) (t : ℝ) :
    deriv (fun r : ℝ ↦ Complex.exp (c * (r : ℂ) + a)) t =
      c * Complex.exp (c * (t : ℂ) + a) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ c * (r : ℂ) + a) c t := by
    simpa using (((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_mul c).add_const a
  exact (Complex.hasDerivAt_exp (c * (t : ℂ) + a) |>.scomp t h1).deriv

/-- Proposition `prop:FE` (Kernel functional equation): for all $x \in i\mathbb{R}$ and
$y \in \mathbb{C}$ with $\mathrm{Re}(y) \le 0$,
$$K(x, y)\phi(x, y) + k_+(x, y)\phi_+(x) + k_-(x, y)\phi_-(x) = 0.$$ -/
theorem kernel_functional_equation {rPos rNeg mu1 mu2 : ℝ}
    {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    {x y : ℂ} (hx : x.re = 0) (hy : y.re ≤ 0) :
    kernelPoly mu1 mu2 x y * bivariateLaplace πMeasure x y +
      boundaryPolyPos rPos x y * lateralLaplacePos πPos x +
      boundaryPolyNeg rNeg x y * lateralLaplaceNeg πNeg x = 0 := by
  let f : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (x * (p.1 : ℂ) + y * (p.2 : ℂ))
  let Lf : ℝ × ℝ → ℂ := fun p ↦ kernelPoly mu1 mu2 x y * f p
  let bPos : ℝ → ℂ := fun u ↦ boundaryPolyPos rPos x y * Complex.exp (x * (u : ℂ))
  let bNeg : ℝ → ℂ := fun u ↦ boundaryPolyNeg rNeg x y * Complex.exp (x * (u : ℂ))
  have hLf : ∀ u v : ℝ, Lf (u, v) =
      (1 / 2 : ℂ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) u +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) v) +
      (mu1 : ℂ) * deriv (fun r : ℝ ↦ f (r, v)) u +
      (mu2 : ℂ) * deriv (fun r : ℝ ↦ f (u, r)) v := by
    intro u v
    have hdu : ∀ s : ℝ, deriv (fun r : ℝ ↦ f (r, v)) s = x * f (s, v) :=
      fun s ↦ deriv_exp_mul_ofReal x (y * (v : ℂ)) s
    have hd2u : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) u = x ^ 2 * f (u, v) := by
      simp_rw [hdu]; rw [deriv_const_mul_field, hdu]; ring
    have hdv : ∀ s : ℝ, deriv (fun r : ℝ ↦ f (u, r)) s = y * f (u, s) := by
      intro s
      have heq : (fun r : ℝ ↦ f (u, r)) = fun r : ℝ ↦ Complex.exp (y * (r : ℂ) + x * (u : ℂ)) := by
        ext r; simp [f, add_comm]
      rw [heq, deriv_exp_mul_ofReal]; simp [f, add_comm]
    have hd2v : deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) v = y ^ 2 * f (u, v) := by
      simp_rw [hdv]; rw [deriv_const_mul_field, hdv]; ring
    rw [hd2u, hd2v, hdu u, hdv v]
    simp only [Lf, kernelPoly]
    ring
  have hb_exp : ∀ r u : ℝ, ((r : ℂ) * x + y) * Complex.exp (x * (u : ℂ)) =
      (r : ℂ) * deriv (fun s : ℝ ↦ f (s, 0)) u + deriv (fun s : ℝ ↦ f (u, s)) 0 := fun r u ↦ by
    have hdu : deriv (fun s : ℝ ↦ f (s, 0)) u = x * f (u, 0) :=
      deriv_exp_mul_ofReal x (y * ((0 : ℝ) : ℂ)) u
    have hdv : deriv (fun s : ℝ ↦ f (u, s)) 0 = y * f (u, 0) := by
      have heq : (fun s : ℝ ↦ f (u, s)) = fun s : ℝ ↦ Complex.exp (y * (s : ℂ) + x * (u : ℂ)) := by
        ext s; simp [f, add_comm]
      rw [heq, deriv_exp_mul_ofReal]; simp [f, add_comm]
    rw [hdu, hdv]; simp [f]; ring
  have hiL : Integrable Lf πMeasure := (integrable_exp_bivariate hsupp hx hy).const_mul _
  have hip : Integrable bPos πPos :=
    (integrable_exp_posAxis hsuppPos (hx ▸ le_rfl)).const_mul _
  have hin : Integrable bNeg πNeg :=
    (integrable_exp_negAxis hsuppNeg (hx ▸ le_rfl)).const_mul _
  have hrel := hbar f Lf bPos bNeg (isCb2TestFun_exp_bivariate hx hy)
    hLf (hb_exp rPos) (hb_exp rNeg) hiL hip hin
  simpa only [Lf, bPos, bNeg, f, bivariateLaplace, lateralLaplacePos, lateralLaplaceNeg,
    integral_const_mul] using hrel

/-- Initial-value Abelian theorem for the Laplace transform on $(0, \infty)$: if
$g : \mathbb{R} \to \mathbb{C}$ is integrable on $(0, \infty)$ and
$\lim_{v \to 0^+} g(v) = L$, then
$$\lim_{\lambda \to +\infty} \lambda \int_{v \in (0, \infty)} e^{-\lambda v} g(v)\,dv = L.$$ -/
theorem tendsto_mul_laplace_atTop_of_tendsto_nhdsGT_zero {g : ℝ → ℂ} {L : ℂ}
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)))
    (hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun lam : ℝ ↦ (lam : ℂ) *
      ∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ) * g v) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_lim (ε / 2) (half_pos hε)
  set Ig : ℝ := ∫ v in Ioi (0 : ℝ), ‖g v‖
  set C : ℝ := max Ig 0 + ‖L‖
  have h_tail : Tendsto (fun lam : ℝ ↦ lam * Real.exp (-((lam - 1) * η)) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun lam : ℝ ↦ (Real.exp η / η) *
        ((η * lam) * Real.exp (-(η * lam))) * C) atTop (𝓝 ((Real.exp η / η) * 0 * C)) :=
      ((tendsto_const_nhds.mul (h1.comp (tendsto_id.const_mul_atTop' hη_pos))).mul
        tendsto_const_nhds)
    rw [mul_zero, zero_mul] at h2
    refine h2.congr fun lam ↦ ?_
    have hexp : Real.exp η * Real.exp (-(η * lam)) = Real.exp (-((lam - 1) * η)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp η / η) * ((η * lam) * Real.exp (-(η * lam))) * C
      _ = lam * (Real.exp η * Real.exp (-(η * lam))) * C := by field_simp [hη_pos.ne']
      _ = lam * Real.exp (-((lam - 1) * η)) * C := by rw [hexp]
  obtain ⟨Λ₀, hΛ₀⟩ := Metric.tendsto_atTop.mp h_tail (ε / 2) (half_pos hε)
  refine ⟨max Λ₀ 1, fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_right Λ₀ 1).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hlam0 : Λ₀ ≤ lam := (le_max_left Λ₀ 1).trans hlam
  have hint_exp : IntegrableOn (fun v : ℝ ↦ Real.exp (-(lam * v))) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul_Ioi hlam_pos
  have hint_exp1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-(1 * v))) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul_Ioi zero_lt_one
  have hint_eg : IntegrableOn (fun v : ℝ ↦ (Real.exp (-(lam * v)) : ℂ) * g v) (Ioi (0 : ℝ)) := by
    rw [IntegrableOn]
    refine Integrable.mono' hg_int.norm
      ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).neg.rexp)
        |>.aestronglyMeasurable).mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))
  have hint_eL : IntegrableOn (fun v : ℝ ↦ (Real.exp (-(lam * v)) : ℂ) * L) (Ioi (0 : ℝ)) :=
    hint_exp.ofReal.mul_const L
  have hL_eq : L = (lam : ℂ) * ∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ) * L := by
    have hof : (∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ)) =
        ((∫ v in Ioi (0 : ℝ), Real.exp (-(lam * v)) : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_exp
    rw [integral_mul_const, hof, integral_exp_neg_mul_Ioi hlam_pos]
    have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    push_cast; field_simp [hne]
  have hdiff : (lam : ℂ) * (∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ) * g v) - L =
      (lam : ℂ) * ∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ) * (g v - L) := by
    conv_lhs => rw [hL_eq]
    rw [← mul_sub, ← integral_sub hint_eg hint_eL]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (mul_sub _ _ _).symm
  have hint_sub : IntegrableOn (fun v : ℝ ↦ (Real.exp (-(lam * v)) : ℂ) * (g v - L))
      (Ioi (0 : ℝ)) :=
    (hint_eg.sub hint_eL).congr_fun (fun v _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioi
  let rhsBound : ℝ → ℝ := fun v ↦
    (ε / 2) * Real.exp (-(lam * v)) +
      Real.exp (-((lam - 1) * η)) * (‖g v‖ + ‖L‖ * Real.exp (-(1 * v)))
  have hrhs_int : IntegrableOn rhsBound (Ioi (0 : ℝ)) :=
    (hint_exp.const_mul (ε / 2)).add
      ((hg_int.norm.add (hint_exp1.const_mul ‖L‖)).const_mul (Real.exp (-((lam - 1) * η))))
  have hnorm_le : (∫ v in Ioi (0 : ℝ), ‖(Real.exp (-(lam * v)) : ℂ) * (g v - L)‖) ≤
      ∫ v in Ioi (0 : ℝ), rhsBound v := by
    refine integral_mono_ae hint_sub.norm hrhs_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    dsimp only [rhsBound]
    by_cases hvη : v < η
    · have hlt_dist : dist v 0 < η := by simpa [Real.dist_eq, abs_of_pos hv] using hvη
      have hgv : ‖g v - L‖ ≤ ε / 2 := (dist_eq_norm (g v) L ▸ (hη hv hlt_dist).le)
      have h1 : Real.exp (-(lam * v)) * ‖g v - L‖ ≤ (ε / 2) * Real.exp (-(lam * v)) := by
        linarith [mul_le_mul_of_nonneg_left hgv (Real.exp_nonneg (-(lam * v)))]
      have h2 : 0 ≤ Real.exp (-((lam - 1) * η)) * (‖g v‖ + ‖L‖ * Real.exp (-(1 * v))) := by
        positivity
      linarith
    · have hv_ge : η ≤ v := not_lt.mp hvη
      have htri : ‖g v - L‖ ≤ ‖g v‖ + ‖L‖ := norm_sub_le (g v) L
      have hexp1 : Real.exp (-(lam * v)) ≤ Real.exp (-((lam - 1) * η)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp2 : Real.exp (-(lam * v)) ≤
          Real.exp (-((lam - 1) * η)) * Real.exp (-(1 * v)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : Real.exp (-(lam * v)) * ‖g v - L‖ ≤
          Real.exp (-(lam * v)) * ‖g v‖ + Real.exp (-(lam * v)) * ‖L‖ := by
        nlinarith [Real.exp_pos (-(lam * v))]
      have h2 : Real.exp (-(lam * v)) * ‖g v‖ ≤ Real.exp (-((lam - 1) * η)) * ‖g v‖ :=
        mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      have h3 : Real.exp (-(lam * v)) * ‖L‖ ≤
          Real.exp (-((lam - 1) * η)) * (‖L‖ * Real.exp (-(1 * v))) := by
        calc Real.exp (-(lam * v)) * ‖L‖
          _ ≤ (Real.exp (-((lam - 1) * η)) * Real.exp (-(1 * v))) * ‖L‖ :=
              mul_le_mul_of_nonneg_right hexp2 (norm_nonneg _)
          _ = Real.exp (-((lam - 1) * η)) * (‖L‖ * Real.exp (-(1 * v))) := by ring
      have h4 : 0 ≤ (ε / 2) * Real.exp (-(lam * v)) := by positivity
      linarith
  have hrhs_val : ∫ v in Ioi (0 : ℝ), rhsBound v =
      (ε / 2) * (1 / lam) + Real.exp (-((lam - 1) * η)) * (Ig + ‖L‖) := by
    have hsum1 := integral_add (hint_exp.const_mul (ε / 2))
      ((hg_int.norm.add (hint_exp1.const_mul ‖L‖)).const_mul (Real.exp (-((lam - 1) * η))))
    have hsum2 := integral_add hg_int.norm (hint_exp1.const_mul ‖L‖)
    dsimp only [Pi.add_apply] at hsum1 hsum2
    dsimp only [rhsBound]
    rw [hsum1, integral_const_mul, integral_exp_neg_mul_Ioi hlam_pos, integral_const_mul,
      hsum2, integral_const_mul, integral_exp_neg_mul_Ioi zero_lt_one]
    simp [Ig]
  rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have hstep1 : lam * ‖∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ) * (g v - L)‖ ≤
      lam * ((ε / 2) * (1 / lam) + Real.exp (-((lam - 1) * η)) * C) := by
    have hleC : Ig + ‖L‖ ≤ C := add_le_add_left (le_max_left Ig 0) ‖L‖
    refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
    calc ‖∫ v in Ioi (0 : ℝ), (Real.exp (-(lam * v)) : ℂ) * (g v - L)‖
      _ ≤ ∫ v in Ioi (0 : ℝ), ‖(Real.exp (-(lam * v)) : ℂ) * (g v - L)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v in Ioi (0 : ℝ), rhsBound v := hnorm_le
      _ = (ε / 2) * (1 / lam) + Real.exp (-((lam - 1) * η)) * (Ig + ‖L‖) := hrhs_val
      _ ≤ (ε / 2) * (1 / lam) + Real.exp (-((lam - 1) * η)) * C := by gcongr
  have htail_lt : lam * Real.exp (-((lam - 1) * η)) * C < ε / 2 := by
    have hd := hΛ₀ lam hlam0
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hcancel : lam * ((ε / 2) * (1 / lam) + Real.exp (-((lam - 1) * η)) * C) =
      ε / 2 + lam * Real.exp (-((lam - 1) * η)) * C := by
    field_simp [hlam_pos.ne']
  linarith

/-- Corollary 2.3 (`\pi_\pm(u) = \frac{1}{2}\pi(u, 0)` a.e. on $\mathbb{R}_\pm$): if the
stationary measure $\boldsymbol{\pi}$ has a nonnegative measurable density $\pi(u, v)$ supported
on $\mathbb{H}_+$ with boundary trace $\lim_{v \to 0^+} \pi(u, v) = \pi(u, 0)$ a.e. and local
$L^1(\mathbb{R})$ dominance near $v = 0^+$, and the lateral measures $\boldsymbol{\pi}_\pm$ have
integrable densities $\pi_\pm$ supported on $\mathbb{R}_\pm$, then the Abelian initial-value limit
$\lim_{y \to -\infty} y\,\phi(it, y) = -\int_{\mathbb{R}} e^{itu}\pi(u, 0)\,du$ holds, the Fourier
transform of $F(u) := \mathbf{1}_{(0,\infty)}(u)(\pi_+(u) - \frac{1}{2}\pi(u, 0)) +
\mathbf{1}_{(-\infty,0]}(u)(\pi_-(u) - \frac{1}{2}\pi(u, 0))$ vanishes identically, and $F = 0$
almost everywhere on $\mathbb{R}$. -/
theorem lateral_density_eq_half_boundary_density {rPos rNeg mu1 mu2 : ℝ}
    {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    (pi : ℝ → ℝ → ℝ) (piPos piNeg : ℝ → ℝ)
    (hπ_eq : πMeasure = volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (pi p.1 p.2)))
    (hπ_meas : Measurable (Function.uncurry pi))
    (hπ_nonneg : ∀ u v : ℝ, 0 ≤ pi u v)
    (hπ_supp : ∀ u v : ℝ, v < 0 → pi u v = 0)
    (hπ_trace : ∀ᵐ u ∂volume, Tendsto (fun v : ℝ ↦ pi u v) (𝓝[>] 0) (𝓝 (pi u 0)))
    (hπ_dom : ∃ δ > 0, ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ v ∈ Ioo 0 δ, ∀ᵐ u ∂volume, pi u v ≤ dom u)
    (hpiPos_meas : Measurable piPos) (hpiNeg_meas : Measurable piNeg)
    (hpiPos_int : Integrable piPos) (hpiNeg_int : Integrable piNeg)
    (hpiPos_supp : ∀ u < 0, piPos u = 0)
    (hpiNeg_supp : ∀ u > 0, piNeg u = 0)
    (hpiPos_nonneg : ∀ u, 0 ≤ piPos u)
    (hpiNeg_nonneg : ∀ u, 0 ≤ piNeg u)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u)))
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u)))) :
    let F : ℝ → ℝ := fun u ↦ if 0 < u then piPos u - pi u 0 / 2 else piNeg u - pi u 0 / 2
    (∀ t : ℝ, Tendsto (fun y : ℝ ↦ (y : ℂ) * bivariateLaplace πMeasure (Complex.I * t) y)
      atBot (𝓝 (-∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u 0 : ℂ)))) ∧
    (∀ w : ℝ, (𝓕 (fun u : ℝ ↦ (F u : ℂ)) : ℝ → ℂ) w = 0) ∧
    (F =ᵐ[volume] 0) ∧
    (∀ᵐ u ∂volume, (0 < u → piPos u = pi u 0 / 2) ∧ (u < 0 → piNeg u = pi u 0 / 2)) := by
  have hpi_meas : Measurable (fun p : ℝ × ℝ ↦ pi p.1 p.2) := hπ_meas
  have hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D := by
    rw [hπ_eq, ae_withDensity_iff hpi_meas.ennreal_ofReal]
    refine Eventually.of_forall fun p hp ↦ ?_
    by_contra hnot
    exact hp (by simp [hπ_supp p.1 p.2 (not_le.mp hnot)])
  have hπ_int : Integrable (fun p : ℝ × ℝ ↦ pi p.1 p.2) volume := by
    refine ⟨hpi_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p : ℝ × ℝ ↦ hπ_nonneg p.1 p.2)]
    have hlt : πMeasure univ < ⊤ := measure_lt_top πMeasure univ
    simpa [hπ_eq, withDensity_apply _ MeasurableSet.univ] using hlt
  obtain ⟨δ, hδ_pos, dom, hdom_int, hdom_le⟩ := hπ_dom
  have hpi0_meas : Measurable (fun u : ℝ ↦ pi u 0) :=
    hπ_meas.comp (measurable_id.prodMk measurable_const)
  have hpi0_int : Integrable (fun u : ℝ ↦ pi u 0) volume := by
    let vn : ℕ → ℝ := fun n ↦ (δ / 2) / ((n : ℝ) + 1)
    have hvn_mem : ∀ n : ℕ, vn n ∈ Ioo 0 δ := fun n ↦ ⟨by dsimp [vn]; positivity, by
      have h1 : vn n ≤ δ / 2 := div_le_self (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith⟩
    have hvn_lim : Tendsto vn atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within vn
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ (hvn_mem n).1)
    have hdom_all : ∀ᵐ u ∂volume, ∀ n : ℕ, pi u (vn n) ≤ dom u :=
      ae_all_iff.mpr fun n ↦ hdom_le (vn n) (hvn_mem n)
    refine hdom_int.norm.mono' hpi0_meas.aestronglyMeasurable ?_
    filter_upwards [hπ_trace, hdom_all] with u hu hle
    rw [Real.norm_of_nonneg (hπ_nonneg u 0), Real.norm_eq_abs]
    exact (le_of_tendsto (hu.comp hvn_lim) (Eventually.of_forall hle)).trans (le_abs_self _)
  have h_init : ∀ t : ℝ,
      Tendsto (fun y : ℝ ↦ (y : ℂ) * bivariateLaplace πMeasure (Complex.I * t) y)
        atBot (𝓝 (-∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u 0 : ℂ))) := by
    intro t
    let g : ℝ → ℂ := fun v ↦ ∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u v : ℂ)
    have hf0_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) * (pi p.1 p.2 : ℂ))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine hπ_int.mono'
        (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ))).measurable.mul
          (Complex.continuous_ofReal.measurable.comp hπ_meas)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, show Complex.I * (t : ℂ) * (p.1 : ℂ) = ((t * p.1 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hπ_nonneg p.1 p.2)]
    have hg_int : Integrable g volume := hf0_int.integral_prod_right
    have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
      refine tendsto_integral_filter_of_dominated_convergence dom
        (Eventually.of_forall fun v ↦
          (((by fun_prop : Continuous fun u : ℝ ↦
              Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))).measurable.mul
            (Complex.continuous_ofReal.measurable.comp
              (hπ_meas.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable))
        ?_ hdom_int ?_
      · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with v hv
        filter_upwards [hdom_le v hv] with u hu
        rw [norm_mul, show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hπ_nonneg u v)]
        exact hu
      · filter_upwards [hπ_trace] with u hu
        exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto (pi u 0)).comp hu)
    have h_fub : ∀ y : ℝ, y < 0 → bivariateLaplace πMeasure (Complex.I * t) y =
        ∫ v in Ioi (0 : ℝ), (Real.exp (-((-y) * v)) : ℂ) * g v := by
      intro y hy
      let fy : ℝ × ℝ → ℂ := fun p ↦
        Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ) + (y : ℂ) * (p.2 : ℂ)) * (pi p.1 p.2 : ℂ)
      have hfy_int : Integrable fy (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        refine hπ_int.mono'
          (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
              Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ) + (y : ℂ) * (p.2 : ℂ))).measurable.mul
            (Complex.continuous_ofReal.measurable.comp hπ_meas)).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ ?_)
        dsimp only [fy, Function.uncurry]
        by_cases hp2 : p.2 < 0
        · simp [hπ_supp p.1 p.2 hp2]
        · have hp2_ge : 0 ≤ p.2 := not_lt.mp hp2
          rw [norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (hπ_nonneg p.1 p.2),
            show (Complex.I * (t : ℂ) * (p.1 : ℂ) + (y : ℂ) * (p.2 : ℂ)).re = y * p.2 by simp]
          exact mul_le_of_le_one_left (hπ_nonneg p.1 p.2)
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hy.le hp2_ge))
      have hbiv : bivariateLaplace πMeasure (Complex.I * t) y = ∫ p : ℝ × ℝ, fy p ∂volume := by
        rw [bivariateLaplace_def, hπ_eq,
          integral_withDensity_eq_integral_toReal_smul hpi_meas.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only [fy]; rw [ENNReal.toReal_ofReal (hπ_nonneg p.1 p.2), Complex.real_smul, mul_comm]
      rw [hbiv, Measure.volume_eq_prod, integral_prod_symm fy hfy_int,
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v (hv : v ≠ 0)
      by_cases hvp : 0 < v
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hvp)]
        dsimp only [fy, g]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [Complex.exp_add, show (y : ℂ) * (v : ℂ) = ((-((-y) * v) : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_exp]
        ring
      · have hvn : v < 0 := lt_of_le_of_ne (not_lt.mp hvp) hv
        rw [Set.indicator_of_notMem (by simpa using hvp)]
        simp [fy, hπ_supp _ v hvn]
    have hab := ((tendsto_mul_laplace_atTop_of_tendsto_nhdsGT_zero hg_int.integrableOn hg_lim).comp
      Filter.tendsto_neg_atBot_atTop).neg
    refine hab.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    dsimp only [Function.comp_apply]
    rw [h_fub y hy]
    push_cast; ring
  let πPos := volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u))
  let πNeg := volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u))
  have : IsFiniteMeasure πPos := isFiniteMeasure_withDensity_ofReal hpiPos_int.2
  have : IsFiniteMeasure πNeg := isFiniteMeasure_withDensity_ofReal hpiNeg_int.2
  have hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis :=
    (ae_withDensity_iff hpiPos_meas.ennreal_ofReal).mpr (Eventually.of_forall fun u hu ↦
      by_contra fun hnot ↦ hu (by simp [hpiPos_supp u (not_le.mp hnot)]))
  have hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis :=
    (ae_withDensity_iff hpiNeg_meas.ennreal_ofReal).mpr (Eventually.of_forall fun u hu ↦
      by_contra fun hnot ↦ hu (by simp [hpiNeg_supp u (not_le.mp hnot)]))
  have hlat_wd : ∀ {h : ℝ → ℝ} (hh_m : Measurable h) (hh_nn : ∀ u, 0 ≤ h u) (x : ℂ),
      (∫ u : ℝ, Complex.exp (x * (u : ℂ)) ∂volume.withDensity (fun u ↦ ENNReal.ofReal (h u))) =
        ∫ u : ℝ, Complex.exp (x * u) * (h u : ℂ) := fun hh_m hh_nn x ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hh_m.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hh_nn u), Complex.real_smul, mul_comm]
  have hlatPos_eq : ∀ x : ℂ,
      lateralLaplacePos πPos x = ∫ u : ℝ, Complex.exp (x * u) * (piPos u : ℂ) :=
    hlat_wd hpiPos_meas hpiPos_nonneg
  have hlatNeg_eq : ∀ x : ℂ,
      lateralLaplaceNeg πNeg x = ∫ u : ℝ, Complex.exp (x * u) * (piNeg u : ℂ) :=
    hlat_wd hpiNeg_meas hpiNeg_nonneg
  intro F
  have hfourier : ∀ w : ℝ, (𝓕 (fun u : ℝ ↦ (F u : ℂ)) : ℝ → ℂ) w = 0 := by
    intro w
    set t : ℝ := -2 * Real.pi * w
    have h_lim_lhs : Tendsto (fun y : ℝ ↦
        (kernelPoly mu1 mu2 (Complex.I * t) y / (y : ℂ)) *
          bivariateLaplace πMeasure (Complex.I * t) y +
        (boundaryPolyPos rPos (Complex.I * t) y / (y : ℂ)) *
          lateralLaplacePos πPos (Complex.I * t) +
        (boundaryPolyNeg rNeg (Complex.I * t) y / (y : ℂ)) *
          lateralLaplaceNeg πNeg (Complex.I * t)) atBot (𝓝 (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne
      have hfe := kernel_functional_equation hsupp hsuppPos hsuppNeg hbar
        (by simp : (Complex.I * (t : ℂ)).re = 0) (y := (y : ℂ)) (by simpa using hy.le)
      calc (0 : ℂ) = (kernelPoly mu1 mu2 (Complex.I * t) y *
            bivariateLaplace πMeasure (Complex.I * t) y +
          boundaryPolyPos rPos (Complex.I * t) y * lateralLaplacePos πPos (Complex.I * t) +
          boundaryPolyNeg rNeg (Complex.I * t) y * lateralLaplaceNeg πNeg (Complex.I * t)) /
          (y : ℂ) := by rw [hfe, zero_div]
        _ = _ := by ring
    have hy_inv : Tendsto (fun y : ℝ ↦ (y : ℂ)⁻¹) atBot (𝓝 (0 : ℂ)) := by
      simpa using tendsto_inv_atBot_zero.ofReal
    have h_term1 : Tendsto (fun y : ℝ ↦
        (kernelPoly mu1 mu2 (Complex.I * t) y / (y : ℂ)) *
          bivariateLaplace πMeasure (Complex.I * t) y)
        atBot (𝓝 (-(1 / 2 : ℂ) * ∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u 0 : ℂ))) := by
      have h_quot : Tendsto (fun y : ℝ ↦
          (1 / 2 : ℂ) + (mu2 : ℂ) * (y : ℂ)⁻¹ +
            ((1 / 2 : ℂ) * (Complex.I * t) ^ 2 + (mu1 : ℂ) * (Complex.I * t)) *
              ((y : ℂ)⁻¹) ^ 2) atBot (𝓝 (1 / 2 : ℂ)) := by
        simpa using ((tendsto_const_nhds (x := (1 / 2 : ℂ))).add
          (tendsto_const_nhds.mul hy_inv)).add (tendsto_const_nhds.mul (hy_inv.pow 2))
      have h_prod := h_quot.mul (h_init t)
      rw [show (1 / 2 : ℂ) * (-∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u 0 : ℂ)) =
        -(1 / 2 : ℂ) * ∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u 0 : ℂ) by ring] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne
      simp only [kernelPoly]; field_simp [hyc]; ring
    have h_bnd : ∀ (r : ℝ) (c : ℂ), Tendsto (fun y : ℝ ↦
        (((r : ℂ) * (Complex.I * t) + y) / (y : ℂ)) * c) atBot (𝓝 c) := fun r c ↦ by
      have hq : Tendsto (fun y : ℝ ↦ (1 : ℂ) + (r : ℂ) * (Complex.I * t) * (y : ℂ)⁻¹)
          atBot (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (tendsto_const_nhds.mul hy_inv)
      simpa using (hq.mul tendsto_const_nhds).congr' (by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
        have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne
        field_simp [hyc]; ring)
    have h_eq_zero :
        -(1 / 2 : ℂ) * (∫ u : ℝ, Complex.exp (Complex.I * t * u) * (pi u 0 : ℂ)) +
          lateralLaplacePos πPos (Complex.I * t) + lateralLaplaceNeg πNeg (Complex.I * t) = 0 :=
      tendsto_nhds_unique ((h_term1.add (h_bnd rPos _)).add (h_bnd rNeg _)) h_lim_lhs
    rw [hlatPos_eq, hlatNeg_eq] at h_eq_zero
    have hint_exp_mul : ∀ {h : ℝ → ℝ}, Measurable h → Integrable h →
        Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * t * u) * (h u : ℂ)) :=
      fun hh_m hh_i ↦ hh_i.norm.ofReal.mono'
        (((by fun_prop : Continuous fun u : ℝ ↦
            Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))).measurable.mul
          (Complex.continuous_ofReal.measurable.comp hh_m)).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ by
          rw [norm_mul, show Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
          exact le_rfl)
    have hint0 := hint_exp_mul hpi0_meas hpi0_int
    have hintP := hint_exp_mul hpiPos_meas hpiPos_int
    have hintN := hint_exp_mul hpiNeg_meas hpiNeg_int
    rw [Real.fourier_eq']
    have h_int1 := integral_add (hint0.const_mul (-(1 / 2 : ℂ))) hintP
    rw [integral_const_mul] at h_int1
    have h_int2 := integral_add ((hint0.const_mul (-(1 / 2 : ℂ))).add hintP) hintN
    dsimp only [Pi.add_apply] at h_int2
    have h_eq_int :
        ∫ a : ℝ, -(1 / 2 : ℂ) * (Complex.exp (Complex.I * t * a) * (pi a 0 : ℂ)) +
          Complex.exp (Complex.I * t * a) * (piPos a : ℂ) +
          Complex.exp (Complex.I * t * a) * (piNeg a : ℂ) = 0 := by
      rw [h_int2, h_int1]; exact h_eq_zero
    refine (integral_congr_ae ?_).trans h_eq_int
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [show Complex.exp (((-2 * Real.pi * (w * u) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) by congr 1; simp only [t]; push_cast; ring]
    by_cases hpos : 0 < u
    · simp only [F, ite_eq_left hpos, hpiNeg_supp u hpos, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    · have hlt : u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu
      simp only [F, ite_eq_right hpos, hpiPos_supp u hlt, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hpiPos_meas.sub (hpi0_meas.div_const 2)) (hpiNeg_meas.sub (hpi0_meas.div_const 2))
  have hF_int : Integrable F volume := by
    refine (Integrable.piecewise (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet
      (hpiPos_int.sub (hpi0_int.div_const 2)).integrableOn
      (hpiNeg_int.sub (hpi0_int.div_const 2)).integrableOn).congr (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : 0 < u <;> simp [F, hu]
  have hF_ae : F =ᵐ[volume] 0 := ae_eq_zero_of_fourier_eq_zero hF_meas hF_int hfourier
  refine ⟨h_init, hfourier, hF_ae, ?_⟩
  filter_upwards [hF_ae] with u (hu : F u = 0)
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · simp only [F, ite_eq_left hpos] at hu; linarith
  · simp only [F, ite_eq_right (not_lt.mpr hneg.le)] at hu; linarith

end FunctionalEquation

/-! ### 2. Discontinuous Riemann Boundary Value Problem
(Proposition `prop:bvp_disc` and Lemma `lemma:G(R)`) -/

section DiscontinuousBVP

/-- The root $Y^-(x) = -\mu_2 - \sqrt{\mu_2^2 - 2\mu_1 x - x^2}$ of $K(x, Y^-(x)) = 0$. -/
def kernelRootNeg (mu1 mu2 : ℝ) (x : ℂ) : ℂ :=
  -(mu2 : ℂ) - Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)

lemma kernelRootNeg_def (mu1 mu2 : ℝ) (x : ℂ) :
    kernelRootNeg mu1 mu2 x =
      -(mu2 : ℂ) - Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2) := rfl

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, Complex.sqrt, ← Complex.cpow_add _ _ hz]
    norm_num

/-- $K(x, Y^-(x)) = 0$ for all $x \in \mathbb{C}$. -/
theorem kernelPoly_kernelRootNeg_eq_zero (mu1 mu2 : ℝ) (x : ℂ) :
    kernelPoly mu1 mu2 x (kernelRootNeg mu1 mu2 x) = 0 := by
  simp only [kernelPoly, kernelRootNeg]
  have hsq := complex_sq_sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * x - x ^ 2)
  linear_combination (1 / 2 : ℂ) * hsq

/-- Real part $u(t) = \sqrt{\frac{\mu_2^2 + t^2 + \sqrt{(\mu_2^2 + t^2)^2 + 4\mu_1^2 t^2}}{2}}$
of $\sqrt{\mu_2^2 - 2\mu_1 i t + t^2}$. -/
def sqrtDeltaRe (mu1 mu2 t : ℝ) : ℝ :=
  Real.sqrt ((mu2 ^ 2 + t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2)

/-- Imaginary part
$v(t) = -\mathrm{sgn}(\mu_1 t)
\sqrt{\frac{-\mu_2^2 - t^2 + \sqrt{(\mu_2^2 + t^2)^2 + 4\mu_1^2 t^2}}{2}}$
of $\sqrt{\mu_2^2 - 2\mu_1 i t + t^2}$. -/
def sqrtDeltaIm (mu1 mu2 t : ℝ) : ℝ :=
  -Real.sign (mu1 * t) *
    Real.sqrt ((-mu2 ^ 2 - t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2)

lemma sqrtDeltaRe_def (mu1 mu2 t : ℝ) :
    sqrtDeltaRe mu1 mu2 t =
      Real.sqrt ((mu2 ^ 2 + t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2) :=
  rfl

lemma sqrtDeltaIm_def (mu1 mu2 t : ℝ) :
    sqrtDeltaIm mu1 mu2 t =
      -Real.sign (mu1 * t) *
        Real.sqrt
          ((-mu2 ^ 2 - t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2) :=
  rfl

lemma sqrtDeltaRe_ge_abs_mu2 (mu1 mu2 t : ℝ) :
    |mu2| ≤ sqrtDeltaRe mu1 mu2 t := by
  have hR : |mu2 ^ 2 + t ^ 2| ≤ Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have h1 : mu2 ^ 2 ≤
      (mu2 ^ 2 + t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2 := by
    have h2 : mu2 ^ 2 + t ^ 2 ≤ Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) :=
      (le_abs_self _).trans hR
    nlinarith [sq_nonneg t]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

lemma sqrtDeltaRe_gt_abs_mu2_of_ne_zero (mu1 mu2 : ℝ) {t : ℝ} (ht : t ≠ 0) :
    |mu2| < sqrtDeltaRe mu1 mu2 t := by
  have hR : mu2 ^ 2 + t ^ 2 ≤ Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) := by
    have h0 : (mu2 ^ 2 + t ^ 2) ^ 2 ≤ (mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2 :=
      le_add_of_nonneg_right (by positivity)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h0)
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have h1 : mu2 ^ 2 <
      (mu2 ^ 2 + t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2 := by
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg mu2) h1

/-- Exact decomposition $\sqrt{\mu_2^2 - 2\mu_1 i t + t^2} = u(t) + i v(t)$. -/
theorem complex_sqrt_delta_eq (mu1 mu2 t : ℝ) :
    Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2) =
      (sqrtDeltaRe mu1 mu2 t : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 t : ℂ) := by
  set Δ : ℂ := (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2
  have hΔ_eq : Δ = ((mu2 ^ 2 + t ^ 2 : ℝ) : ℂ) + Complex.I * ((-2 * (mu1 * t) : ℝ) : ℂ) := by
    dsimp [Δ]
    push_cast
    calc (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (t : ℂ)) - (Complex.I * (t : ℂ)) ^ 2
      _ = (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (t : ℂ)) - Complex.I ^ 2 * (t : ℂ) ^ 2 := by
          ring
      _ = (mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * (t : ℂ)) - (-1) * (t : ℂ) ^ 2 := by
          rw [Complex.I_sq]
      _ = (mu2 : ℂ) ^ 2 + (t : ℂ) ^ 2 + Complex.I * (-2 * ((mu1 : ℂ) * (t : ℂ))) := by ring
  have hΔ_re : Δ.re = mu2 ^ 2 + t ^ 2 := by
    rw [hΔ_eq]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, zero_mul,
      add_zero]
  have hΔ_im : Δ.im = -2 * (mu1 * t) := by
    rw [hΔ_eq]
    simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_re, I_im, mul_zero,
      one_mul]
  have hΔ_norm : ‖Δ‖ = Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hΔ_re, hΔ_im]
    congr 1; ring
  rw [Complex.sqrt_eq_real_add_ite, hΔ_norm, hΔ_re]
  apply Complex.ext
  · by_cases him : 0 ≤ Δ.im <;> simp [him, sqrtDeltaRe] <;> ring_nf
  · simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_re, I_im, mul_zero,
      one_mul, sqrtDeltaIm]
    have hsub : (Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) - (mu2 ^ 2 + t ^ 2)) / 2 =
        (-mu2 ^ 2 - t ^ 2 + Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2 := by
      ring
    rw [hsub]
    rcases lt_trichotomy (mu1 * t) 0 with hlt | heq0 | hgt
    · have him : 0 ≤ Δ.im := by rw [hΔ_im]; linarith
      rw [ite_eq_left him, Real.sign_of_neg hlt]
      simp
    · have h4 : 4 * mu1 ^ 2 * t ^ 2 = 0 := by
        calc 4 * mu1 ^ 2 * t ^ 2 = 4 * (mu1 * t) ^ 2 := by ring
          _ = 4 * 0 ^ 2 := by rw [heq0]
          _ = 0 := by ring
      have him0 : Δ.im = 0 := by rw [hΔ_im, heq0]; ring
      simp [h4, Real.sqrt_sq (by positivity : 0 ≤ mu2 ^ 2 + t ^ 2), him0]
    · have him : ¬ (0 ≤ Δ.im) := by rw [hΔ_im]; linarith
      rw [ite_eq_right him, Real.sign_of_pos hgt]
      simp

/-- On the imaginary axis $x = it$, $\mathrm{Re}(Y^-(it)) \le 0$ whenever $\mu_2 \le 0$. -/
theorem re_kernelRootNeg_mul_I_nonpos {mu1 mu2 : ℝ} (hmu2 : mu2 ≤ 0) (t : ℝ) :
    (kernelRootNeg mu1 mu2 (Complex.I * t)).re ≤ 0 := by
  simp only [kernelRootNeg, complex_sqrt_delta_eq]
  simp only [sub_re, neg_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, zero_mul]
  have habs : |mu2| = -mu2 := abs_of_nonpos hmu2
  linarith [sqrtDeltaRe_ge_abs_mu2 mu1 mu2 t]

/-- Rotated Laplace transforms $\varphi_\pm(z) := \phi_\pm(i z)$. -/
def varphiPos (πPos : Measure ℝ) (z : ℂ) : ℂ :=
  lateralLaplacePos πPos (Complex.I * z)

/-- Rotated left Laplace transform $\varphi_-(z) := \phi_-(i z)$. -/
def varphiNeg (πNeg : Measure ℝ) (z : ℂ) : ℂ :=
  lateralLaplaceNeg πNeg (Complex.I * z)

lemma varphiPos_def (πPos : Measure ℝ) (z : ℂ) :
    varphiPos πPos z = lateralLaplacePos πPos (Complex.I * z) := rfl

lemma varphiNeg_def (πNeg : Measure ℝ) (z : ℂ) :
    varphiNeg πNeg z = lateralLaplaceNeg πNeg (Complex.I * z) := rfl

/-- Continuity of $\varphi_+$ on the closed upper half-plane $\{\mathrm{Im}(z) \ge 0\}$. -/
theorem continuousOn_varphiPos {πPos : Measure ℝ} [IsFiniteMeasure πPos]
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis) :
    ContinuousOn (varphiPos πPos) {z : ℂ | 0 ≤ z.im} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro z₀
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun z : {z : ℂ // 0 ≤ z.im} ↦ fun u : ℝ ↦
      Complex.exp (Complex.I * (z : ℂ) * (u : ℂ)))
    (f := fun u : ℝ ↦ Complex.exp (Complex.I * (z₀ : ℂ) * (u : ℂ)))
    (bound := fun _ ↦ (1 : ℝ)) (l := 𝓝 z₀)
    (Eventually.of_forall fun z ↦ by fun_prop)
    (Eventually.of_forall fun z ↦ ?_)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun u ↦ ?_)
  · filter_upwards [hsuppPos] with u hu
    rw [Complex.norm_exp]
    have hre : (Complex.I * (z : ℂ) * (u : ℂ)).re = -(z : ℂ).im * u := by simp
    rw [hre]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr z.2) hu)
  · have hcont : Continuous (fun z : {z : ℂ // 0 ≤ z.im} ↦
        Complex.exp (Complex.I * (z : ℂ) * (u : ℂ))) := by fun_prop
    exact hcont.continuousAt.tendsto

private lemma varphiNeg_eq_varphiPos_map_neg (πNeg : Measure ℝ) (z : ℂ) :
    varphiNeg πNeg z = varphiPos (πNeg.map Neg.neg) (-z) := by
  rw [varphiNeg_def, varphiPos_def, lateralLaplaceNeg_def, lateralLaplacePos_def,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [Complex.ofReal_neg]; ring_nf

private lemma ae_posAxis_map_neg {πNeg : Measure ℝ} (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis) :
    ∀ᵐ u ∂(πNeg.map Neg.neg), u ∈ posAxis := by
  refine (ae_map_iff measurable_neg.aemeasurable
    (p := fun u : ℝ ↦ u ∈ posAxis) measurableSet_Ici).mpr ?_
  filter_upwards [hsuppNeg] with u (hu : u ≤ 0)
  exact neg_nonneg.mpr hu

/-- Continuity of $\varphi_-$ on the closed lower half-plane $\{\mathrm{Im}(z) \le 0\}$. -/
theorem continuousOn_varphiNeg {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis) :
    ContinuousOn (varphiNeg πNeg) {z : ℂ | z.im ≤ 0} := by
  rw [funext (varphiNeg_eq_varphiPos_map_neg πNeg)]
  exact (continuousOn_varphiPos (ae_posAxis_map_neg hsuppNeg)).comp continuousOn_neg
    fun z (hz : z.im ≤ 0) ↦ by simp; linarith

/-- Holomorphy of $\varphi_+$ on the open upper half-plane $\{\mathrm{Im}(z) > 0\}$. -/
theorem differentiableOn_varphiPos {πPos : Measure ℝ} [IsFiniteMeasure πPos]
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis) :
    DifferentiableOn ℂ (varphiPos πPos) {z : ℂ | 0 < z.im} := by
  intro z₀ (hz₀ : 0 < z₀.im)
  have hball_mem : Metric.ball z₀ (z₀.im / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by linarith)
  have h_bound_const : ∃ C : ℝ, ∀ u ≥ (0 : ℝ), u * Real.exp (-(z₀.im / 2) * u) ≤ C := by
    let a : ℝ := z₀.im / 2
    have ha : 0 < a := by positivity
    refine ⟨a⁻¹, fun u hu ↦ ?_⟩
    have hexp : a * u + 1 ≤ Real.exp (a * u) := by
      have := Real.add_one_le_exp (a * u); linarith
    have hinv : Real.exp (-(a * u)) ≤ (a * u + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp
    calc u * Real.exp (-(z₀.im / 2) * u)
      _ = u * Real.exp (-(a * u)) := by dsimp [a]; ring_nf
      _ ≤ u * (a * u + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv hu
      _ ≤ a⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
            le_div_iff₀ ha]
          nlinarith
  obtain ⟨C, hC⟩ := h_bound_const
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := πPos)
    (F := fun z : ℂ ↦ fun u : ℝ ↦ Complex.exp (Complex.I * z * (u : ℂ)))
    (F' := fun z : ℂ ↦ fun u : ℝ ↦ Complex.I * (u : ℂ) * Complex.exp (Complex.I * z * (u : ℂ)))
    hball_mem
    (Eventually.of_forall fun z ↦ (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (Complex.I * z * (u : ℂ))).aestronglyMeasurable)
    (integrable_exp_posAxis hsuppPos (by simp; linarith))
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.I * (u : ℂ) * Complex.exp (Complex.I * z₀ * (u : ℂ))).aestronglyMeasurable
    (by
      filter_upwards [hsuppPos] with u (hu : 0 ≤ u) z (hz : dist z z₀ < z₀.im / 2)
      have hzim : z₀.im / 2 < z.im := by
        have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
        rw [dist_eq_norm] at hz
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 hz)).1]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hu, Complex.norm_exp,
        show (Complex.I * z * (u : ℂ)).re = -z.im * u by simp]
      calc u * Real.exp (-z.im * u)
        _ ≤ u * Real.exp (-(z₀.im / 2) * u) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hu
        _ ≤ C := hC u hu)
    (integrable_const C)
    (Eventually.of_forall fun u z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (u : ℂ)) (Complex.I * (u : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (u : ℂ)
      have h2 := (Complex.hasDerivAt_exp (Complex.I * z * (u : ℂ))).comp z h1
      dsimp [Function.comp_def] at h2
      convert h2 using 1
      ring)
  exact hderiv.2.differentiableAt.differentiableWithinAt

/-- Holomorphy of $\varphi_-$ on the open lower half-plane $\{\mathrm{Im}(z) < 0\}$. -/
theorem differentiableOn_varphiNeg {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis) :
    DifferentiableOn ℂ (varphiNeg πNeg) {z : ℂ | z.im < 0} := by
  rw [funext (varphiNeg_eq_varphiPos_map_neg πNeg)]
  exact (differentiableOn_varphiPos (ae_posAxis_map_neg hsuppNeg)).comp (differentiableOn_neg _)
    fun z (hz : z.im < 0) ↦ by simp; linarith

/-- Boundary coefficient $G(t)$ (`\label{eq:G}`, extended continuously to $t = 0$ via
Lemma `lemma:G(R)`). -/
def bvpCoeffG (rPos rNeg mu1 mu2 t : ℝ) : ℂ :=
  if t = 0 then
    -((mu1 - rNeg * mu2) / (mu1 - rPos * mu2) : ℝ)
  else
    -(boundaryPolyNeg rNeg (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t)) /
      boundaryPolyPos rPos (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t)))

lemma bvpCoeffG_def (rPos rNeg mu1 mu2 t : ℝ) :
    bvpCoeffG rPos rNeg mu1 mu2 t =
      if t = 0 then
        -(((mu1 - rNeg * mu2) / (mu1 - rPos * mu2) : ℝ) : ℂ)
      else
        -(boundaryPolyNeg rNeg (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t)) /
          boundaryPolyPos rPos (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t))) := rfl

lemma boundaryPolyPos_kernelRootNeg_ne_zero {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {t : ℝ} (ht : t ≠ 0) :
    boundaryPolyPos rPos (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t)) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [boundaryPolyPos, kernelRootNeg, complex_sqrt_delta_eq, add_re, mul_re, sub_re,
    neg_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, add_zero, sub_zero,
    zero_re] at hre
  have hu_gt : -mu2 < sqrtDeltaRe mu1 mu2 t :=
    (abs_of_neg hrec.1) ▸ sqrtDeltaRe_gt_abs_mu2_of_ne_zero mu1 mu2 ht
  linarith

/-- Explicit real and imaginary decomposition of $G(t)$ (`\label{lemma:G(R)}`, proof line 236):
$$G(t) = -\frac{(\mu_2 + u)^2 + (r_- t - v)(r_+ t - v)}{(\mu_2 + u)^2 + (r_+ t - v)^2}
+ i\frac{(\mu_2 + u)(r_- - r_+) t}{(\mu_2 + u)^2 + (r_+ t - v)^2}.$$ -/
theorem bvpCoeffG_re_im_of_ne_zero {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) {t : ℝ} (ht : t ≠ 0) :
    let u := sqrtDeltaRe mu1 mu2 t
    let v := sqrtDeltaIm mu1 mu2 t
    let denom := (mu2 + u) ^ 2 + (rPos * t - v) ^ 2
    0 < denom ∧
    bvpCoeffG rPos rNeg mu1 mu2 t =
      ((-((mu2 + u) ^ 2 + (rNeg * t - v) * (rPos * t - v)) / denom : ℝ) : ℂ) +
        Complex.I * (((mu2 + u) * (rNeg - rPos) * t / denom : ℝ) : ℂ) := by
  intro u v denom
  have hu_gt : -mu2 < u :=
    (abs_of_neg hrec.1) ▸ sqrtDeltaRe_gt_abs_mu2_of_ne_zero mu1 mu2 ht
  have h1 : 0 < (mu2 + u) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 ≤ (rPos * t - v) ^ 2 := sq_nonneg _
  have hdenom : 0 < denom := by dsimp [denom]; linarith
  refine ⟨hdenom, ?_⟩
  simp only [bvpCoeffG, ite_eq_right ht, boundaryPolyNeg, boundaryPolyPos, kernelRootNeg,
    complex_sqrt_delta_eq]
  dsimp [u, v, denom]
  have hnum_eq : (rNeg : ℂ) * (Complex.I * t) + (-(mu2 : ℂ) - ((u : ℂ) + Complex.I * (v : ℂ))) =
      -((mu2 + u : ℝ) : ℂ) + Complex.I * ((rNeg * t - v : ℝ) : ℂ) := by push_cast; ring
  have hden_eq : (rPos : ℂ) * (Complex.I * t) + (-(mu2 : ℂ) - ((u : ℂ) + Complex.I * (v : ℂ))) =
      -((mu2 + u : ℝ) : ℂ) + Complex.I * ((rPos * t - v : ℝ) : ℂ) := by push_cast; ring
  rw [hnum_eq, hden_eq]
  have hden_ne : -((mu2 + u : ℝ) : ℂ) + Complex.I * ((rPos * t - v : ℝ) : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← neg_div, div_eq_iff hden_ne]
  let a : ℝ := -((mu2 + u) ^ 2 + (rNeg * t - v) * (rPos * t - v)) / denom
  let b : ℝ := (mu2 + u) * (rNeg - rPos) * t / denom
  change -(-((mu2 + u : ℝ) : ℂ) + Complex.I * ((rNeg * t - v : ℝ) : ℂ)) =
    ((a : ℂ) + Complex.I * (b : ℂ)) * (-((mu2 + u : ℝ) : ℂ) + Complex.I * ((rPos * t - v : ℝ) : ℂ))
  have ha_eq : a * (-(mu2 + u)) - b * (rPos * t - v) = mu2 + u := by
    dsimp [a, b, denom]; field_simp [hdenom.ne']; ring
  have hb_eq : a * (rPos * t - v) + b * (-(mu2 + u)) = -(rNeg * t - v) := by
    dsimp [a, b, denom]; field_simp [hdenom.ne']; ring
  have hprod : ((a : ℂ) + Complex.I * (b : ℂ)) *
      (-((mu2 + u : ℝ) : ℂ) + Complex.I * ((rPos * t - v : ℝ) : ℂ)) =
      ((a * (-(mu2 + u)) - b * (rPos * t - v) : ℝ) : ℂ) +
        Complex.I * ((a * (rPos * t - v) + b * (-(mu2 + u)) : ℝ) : ℂ) := by
    push_cast
    linear_combination (b : ℂ) * ((rPos : ℂ) * (t : ℂ) - (v : ℂ)) * Complex.I_mul_I
  rw [hprod, ha_eq, hb_eq]
  push_cast
  ring

/-- Lemma `lemma:G(R)` (1): Hermitian symmetry $G(-t) = \overline{G(t)}$ for all
$t \in \mathbb{R}$. -/
theorem bvpCoeffG_neg {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2) (t : ℝ) :
    bvpCoeffG rPos rNeg mu1 mu2 (-t) = starRingEnd ℂ (bvpCoeffG rPos rNeg mu1 mu2 t) := by
  by_cases ht : t = 0
  · subst ht; simp [bvpCoeffG]
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    obtain ⟨_, h1⟩ := bvpCoeffG_re_im_of_ne_zero hrec hnt
    obtain ⟨_, h2⟩ := bvpCoeffG_re_im_of_ne_zero hrec ht
    have hu : sqrtDeltaRe mu1 mu2 (-t) = sqrtDeltaRe mu1 mu2 t := by
      simp [sqrtDeltaRe]
    have hv : sqrtDeltaIm mu1 mu2 (-t) = -sqrtDeltaIm mu1 mu2 t := by
      simp [sqrtDeltaIm, mul_neg, Real.sign_neg]
    rw [h1, h2]
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, Complex.conj_re, hu, hv]
      ring
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        Complex.conj_im, hu, hv]
      ring

/-- Lemma `lemma:G(R)` (2): value and strict positivity at $t = 0$,
$G(0) = -\frac{\mu_1 - r_- \mu_2}{\mu_1 - r_+ \mu_2} > 0$. -/
theorem bvpCoeffG_zero {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    bvpCoeffG rPos rNeg mu1 mu2 0 = -((mu1 - rNeg * mu2) / (mu1 - rPos * mu2) : ℝ) ∧
      0 < (bvpCoeffG rPos rNeg mu1 mu2 0).re := by
  have h1 : bvpCoeffG rPos rNeg mu1 mu2 0 = -((mu1 - rNeg * mu2) / (mu1 - rPos * mu2) : ℝ) := by
    simp [bvpCoeffG]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [neg_re, ofReal_re]
  have hnum : 0 < mu1 - rNeg * mu2 := hrec.mu1_sub_rNeg_mul_mu2_pos
  have hden : mu1 - rPos * mu2 < 0 := by linarith [hrec.rPos_mul_mu2_sub_mu1_pos]
  have hdiv : (mu1 - rNeg * mu2) / (mu1 - rPos * mu2) < 0 := div_neg_of_pos_of_neg hnum hden
  linarith

/-- Continuity of $\sqrt{\Delta}(t) = u(t) + i v(t)$ on $\mathbb{R}$. -/
theorem continuous_sqrtDelta (mu1 mu2 : ℝ) :
    Continuous (fun t : ℝ ↦
      Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2)) := by
  have heq : (fun t : ℝ ↦
      Complex.sqrt ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2)) =
    fun t : ℝ ↦ (sqrtDeltaRe mu1 mu2 t : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 t : ℂ) :=
    funext (complex_sqrt_delta_eq mu1 mu2)
  rw [heq]
  have hu_cont : Continuous (sqrtDeltaRe mu1 mu2) := by unfold sqrtDeltaRe; fun_prop
  have hv_cont : Continuous (sqrtDeltaIm mu1 mu2) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases hmt : mu1 * t = 0
    · rw [ContinuousAt, show sqrtDeltaIm mu1 mu2 t = 0 by simp [sqrtDeltaIm, hmt]]
      refine squeeze_zero_norm (a := fun s : ℝ ↦ Real.sqrt ((-mu2 ^ 2 - s ^ 2 +
          Real.sqrt ((mu2 ^ 2 + s ^ 2) ^ 2 + 4 * mu1 ^ 2 * s ^ 2)) / 2))
        (fun s ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        simp only [sqrtDeltaIm, abs_mul, abs_neg]
        have hsign : |Real.sign (mu1 * s)| ≤ 1 := by
          rcases lt_trichotomy (mu1 * s) 0 with h | h | h <;>
            simp [Real.sign_of_neg, Real.sign_of_pos, h]
        calc |Real.sign (mu1 * s)| *
              |Real.sqrt ((-mu2 ^ 2 - s ^ 2 +
                Real.sqrt ((mu2 ^ 2 + s ^ 2) ^ 2 + 4 * mu1 ^ 2 * s ^ 2)) / 2)|
          _ ≤ 1 * Real.sqrt ((-mu2 ^ 2 - s ^ 2 +
                Real.sqrt ((mu2 ^ 2 + s ^ 2) ^ 2 + 4 * mu1 ^ 2 * s ^ 2)) / 2) := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_mul_of_nonneg_right hsign (Real.sqrt_nonneg _)
          _ = Real.sqrt ((-mu2 ^ 2 - s ^ 2 +
                Real.sqrt ((mu2 ^ 2 + s ^ 2) ^ 2 + 4 * mu1 ^ 2 * s ^ 2)) / 2) := one_mul _
      · have hc : Continuous fun s : ℝ ↦
            Real.sqrt ((-mu2 ^ 2 - s ^ 2 +
              Real.sqrt ((mu2 ^ 2 + s ^ 2) ^ 2 + 4 * mu1 ^ 2 * s ^ 2)) / 2) := by fun_prop
        have hval : Real.sqrt ((-mu2 ^ 2 - t ^ 2 +
            Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2)) / 2) = 0 := by
          have h4 : 4 * mu1 ^ 2 * t ^ 2 = 0 := by linear_combination (4 * mu1 * t) * hmt
          have hsq_in : Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2) = mu2 ^ 2 + t ^ 2 :=
            Real.sqrt_sq (by positivity)
          rw [h4, add_zero, hsq_in,
            show (-mu2 ^ 2 - t ^ 2 + (mu2 ^ 2 + t ^ 2)) / 2 = 0 by ring, Real.sqrt_zero]
        rw [← hval]
        exact (hc.continuousAt (x := t)).tendsto
    · have hev : ∀ᶠ s : ℝ in 𝓝 t, Real.sign (mu1 * s) = Real.sign (mu1 * t) := by
        have hmul : Continuous fun s : ℝ ↦ mu1 * s := continuous_const.mul continuous_id
        rcases lt_or_gt_of_ne hmt with hlt | hgt
        · filter_upwards [hmul.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with
            s (hs : mu1 * s < 0)
          rw [Real.sign_of_neg hs, Real.sign_of_neg hlt]
        · filter_upwards [hmul.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)] with
            s (hs : 0 < mu1 * s)
          rw [Real.sign_of_pos hs, Real.sign_of_pos hgt]
      have hconst_fn : Continuous fun s : ℝ ↦ -Real.sign (mu1 * t) *
          Real.sqrt ((-mu2 ^ 2 - s ^ 2 +
            Real.sqrt ((mu2 ^ 2 + s ^ 2) ^ 2 + 4 * mu1 ^ 2 * s ^ 2)) / 2) := by fun_prop
      refine hconst_fn.continuousAt.congr (hev.mono fun s hs ↦ ?_)
      dsimp [sqrtDeltaIm]
      rw [hs]
  exact (Complex.continuous_ofReal.comp hu_cont).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hv_cont))

private lemma two_mul_sqrtDeltaRe_mul_sqrtDeltaIm (mu1 mu2 t : ℝ) :
    2 * sqrtDeltaRe mu1 mu2 t * sqrtDeltaIm mu1 mu2 t = -2 * mu1 * t := by
  have hsq := congrArg Complex.im (complex_sq_sqrt
    ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2))
  rw [complex_sqrt_delta_eq] at hsq
  simp [sq] at hsq
  linarith

/-- Continuity of $G$ on $\mathbb{R}$, including the limit $G(t) \to G(0)$ as $t \to 0$
(Lemma `lemma:G(R)` (2)). -/
theorem continuous_bvpCoeffG {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Continuous (bvpCoeffG rPos rNeg mu1 mu2) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hu_cont : Continuous (sqrtDeltaRe mu1 mu2) := by unfold sqrtDeltaRe; fun_prop
  have hv_cont : Continuous (sqrtDeltaIm mu1 mu2) := by
    have h1 := Complex.continuous_im.comp (continuous_sqrtDelta mu1 mu2)
    refine h1.congr fun t ↦ ?_
    simp [complex_sqrt_delta_eq]
  have hu0 : sqrtDeltaRe mu1 mu2 0 = -mu2 := by
    simp only [sqrtDeltaRe, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero]
    rw [Real.sqrt_sq (sq_nonneg mu2),
      show (mu2 ^ 2 + mu2 ^ 2) / 2 = mu2 ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_neg hrec.1]
  have hv0 : sqrtDeltaIm mu1 mu2 0 = 0 := by simp [sqrtDeltaIm]
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, (bvpCoeffG_zero hrec).1]
    have hv_div_t : Tendsto (fun t : ℝ ↦ sqrtDeltaIm mu1 mu2 t / t) (𝓝[≠] 0)
        (𝓝 (mu1 / mu2)) := by
      have hsq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          sqrtDeltaIm mu1 mu2 t = -mu1 * t / sqrtDeltaRe mu1 mu2 t := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        have hsq2 := two_mul_sqrtDeltaRe_mul_sqrtDeltaIm mu1 mu2 t
        have hu_pos : 0 < sqrtDeltaRe mu1 mu2 t := by
          have := sqrtDeltaRe_gt_abs_mu2_of_ne_zero mu1 mu2 ht
          linarith [abs_nonneg mu2]
        field_simp [hu_pos.ne']
        linarith
      have hlim : Tendsto (fun t : ℝ ↦ -mu1 / sqrtDeltaRe mu1 mu2 t) (𝓝[≠] 0)
          (𝓝 (-mu1 / (-mu2))) :=
        tendsto_const_nhds.div
          (hu0 ▸ hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by linarith [hrec.1])
      rw [show -mu1 / (-mu2) = mu1 / mu2 by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [hsq, self_mem_nhdsWithin] with t h1 (ht : t ≠ 0)
      rw [h1]; field_simp [ht]
    have hu_add_div_t : Tendsto (fun t : ℝ ↦ (mu2 + sqrtDeltaRe mu1 mu2 t) / t) (𝓝[≠] 0)
        (𝓝 0) := by
      have h_id : ∀ t : ℝ, (mu2 + sqrtDeltaRe mu1 mu2 t) * (sqrtDeltaRe mu1 mu2 t - mu2) =
          t ^ 2 + sqrtDeltaIm mu1 mu2 t ^ 2 := by
        intro t
        have hsq := congrArg Complex.re (complex_sq_sqrt
          ((mu2 : ℂ) ^ 2 - 2 * (mu1 : ℂ) * (Complex.I * t) - (Complex.I * t) ^ 2))
        rw [complex_sqrt_delta_eq] at hsq
        simp [sq] at hsq
        linarith
      have hlim : Tendsto (fun t : ℝ ↦
          (t + (sqrtDeltaIm mu1 mu2 t / t) * sqrtDeltaIm mu1 mu2 t) /
            (sqrtDeltaRe mu1 mu2 t - mu2)) (𝓝[≠] 0) (𝓝 0) := by
        have hv0_lim : Tendsto (sqrtDeltaIm mu1 mu2) (𝓝[≠] 0) (𝓝 0) := by
          have h0 : Tendsto (sqrtDeltaIm mu1 mu2) (𝓝 0) (𝓝 0) := by
            conv_rhs => rw [← hv0]
            exact (hv_cont.continuousAt (x := 0)).tendsto
          exact h0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        have hnum : Tendsto (fun t : ℝ ↦
            t + (sqrtDeltaIm mu1 mu2 t / t) * sqrtDeltaIm mu1 mu2 t) (𝓝[≠] 0)
            (𝓝 (0 + (mu1 / mu2) * 0)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).add (hv_div_t.mul hv0_lim)
        rw [zero_add, mul_zero] at hnum
        have hden : Tendsto (fun t : ℝ ↦ sqrtDeltaRe mu1 mu2 t - mu2) (𝓝[≠] 0)
            (𝓝 (-mu2 - mu2)) :=
          (hu0 ▸ hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
        have hq := hnum.div hden (by linarith [hrec.1])
        rwa [zero_div] at hq
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hden_pos : 0 < sqrtDeltaRe mu1 mu2 t - mu2 := by
        have := sqrtDeltaRe_ge_abs_mu2 mu1 mu2 t
        rw [abs_of_neg hrec.1] at this
        linarith [hrec.1]
      have h1 := h_id t
      field_simp [ht, hden_pos.ne']
      nlinarith
    have hfac_lim : ∀ r : ℝ, Tendsto (fun t : ℝ ↦
        -(((mu2 + sqrtDeltaRe mu1 mu2 t) / t : ℝ) : ℂ) +
          Complex.I * ((r - sqrtDeltaIm mu1 mu2 t / t : ℝ) : ℂ))
        (𝓝[≠] 0) (𝓝 (Complex.I * ((r - mu1 / mu2 : ℝ) : ℂ))) := fun r ↦ by
      have h1 : Tendsto (fun t : ℝ ↦ -(((mu2 + sqrtDeltaRe mu1 mu2 t) / t : ℝ) : ℂ))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hu_add_div_t).neg
      simpa using h1.add (tendsto_const_nhds.mul
        (Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_const_nhds.sub hv_div_t)))
    have hden_ne : Complex.I * ((rPos - mu1 / mu2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [hrec.2.1]))
    have hquot : Tendsto (fun t : ℝ ↦
        -((-(((mu2 + sqrtDeltaRe mu1 mu2 t) / t : ℝ) : ℂ) +
            Complex.I * ((rNeg - sqrtDeltaIm mu1 mu2 t / t : ℝ) : ℂ)) /
          (-(((mu2 + sqrtDeltaRe mu1 mu2 t) / t : ℝ) : ℂ) +
            Complex.I * ((rPos - sqrtDeltaIm mu1 mu2 t / t : ℝ) : ℂ))))
        (𝓝[≠] 0)
        (𝓝 (-((Complex.I * ((rNeg - mu1 / mu2 : ℝ) : ℂ)) /
          (Complex.I * ((rPos - mu1 / mu2 : ℝ) : ℂ))))) := by
      simpa [Pi.div_apply] using ((hfac_lim rNeg).div (hfac_lim rPos) hden_ne).neg
    have htarget : -((Complex.I * ((rNeg - mu1 / mu2 : ℝ) : ℂ)) /
        (Complex.I * ((rPos - mu1 / mu2 : ℝ) : ℂ))) =
        -((mu1 - rNeg * mu2) / (mu1 - rPos * mu2) : ℝ) := by
      rw [mul_div_mul_left _ _ Complex.I_ne_zero, ← Complex.ofReal_div]
      congr 2
      have hmu2 : mu2 ≠ 0 := hrec.1.ne
      rw [div_eq_div_iff (by linarith [hrec.2.1])
        (by linarith [hrec.rPos_mul_mu2_sub_mu1_pos])]
      field_simp [hmu2]; ring
    rw [htarget] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [bvpCoeffG, ite_eq_right ht, boundaryPolyNeg, boundaryPolyPos, kernelRootNeg,
      complex_sqrt_delta_eq]
    have hfac_id : ∀ r : ℝ, (r : ℂ) * (Complex.I * t) +
        (-(mu2 : ℂ) - ((sqrtDeltaRe mu1 mu2 t : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 t : ℂ))) =
        (t : ℂ) * (-(((mu2 + sqrtDeltaRe mu1 mu2 t) / t : ℝ) : ℂ) +
          Complex.I * ((r - sqrtDeltaIm mu1 mu2 t / t : ℝ) : ℂ)) := fun r ↦ by
      push_cast; field_simp [ht]; ring
    rw [hfac_id rNeg, hfac_id rPos, mul_div_mul_left _ _ htc]
  · have hcont_root : Continuous fun t : ℝ ↦ kernelRootNeg mu1 mu2 (Complex.I * t) := by
      have heq : (fun t : ℝ ↦ kernelRootNeg mu1 mu2 (Complex.I * t)) =
          fun t : ℝ ↦ -(mu2 : ℂ) -
            ((sqrtDeltaRe mu1 mu2 t : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 t : ℂ)) := by
        ext t; simp [kernelRootNeg, complex_sqrt_delta_eq]
      rw [heq]
      fun_prop
    have hcont_full : ContinuousAt (fun t : ℝ ↦
        -(boundaryPolyNeg rNeg (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t)) /
          boundaryPolyPos rPos (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t)))) t₀ := by
      refine ContinuousAt.neg (ContinuousAt.div ?_ ?_
        (boundaryPolyPos_kernelRootNeg_ne_zero hrec ht₀))
      · exact (by unfold boundaryPolyNeg; fun_prop : Continuous fun t : ℝ ↦
          boundaryPolyNeg rNeg (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t))).continuousAt
      · exact (by unfold boundaryPolyPos; fun_prop : Continuous fun t : ℝ ↦
          boundaryPolyPos rPos (Complex.I * t) (kernelRootNeg mu1 mu2 (Complex.I * t))).continuousAt
    refine hcont_full.congr ?_
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    simp [bvpCoeffG, ite_eq_right ht]

/-- Proposition `prop:bvp_disc` (Discontinuous BVP boundary condition): for all $t \in \mathbb{R}$,
$$\varphi_+(t) = G(t)\,\varphi_-(t).$$ -/
theorem discontinuous_bvp {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    (t : ℝ) :
    varphiPos πPos t = bvpCoeffG rPos rNeg mu1 mu2 t * varphiNeg πNeg t := by
  have h_ne : ∀ s : ℝ, s ≠ 0 →
      varphiPos πPos s = bvpCoeffG rPos rNeg mu1 mu2 s * varphiNeg πNeg s := by
    intro s hs
    have hx : (Complex.I * (s : ℂ)).re = 0 := by simp
    have hy : (kernelRootNeg mu1 mu2 (Complex.I * s)).re ≤ 0 :=
      re_kernelRootNeg_mul_I_nonpos hrec.1.le s
    have hfe := kernel_functional_equation hsupp hsuppPos hsuppNeg hbar hx hy
    rw [kernelPoly_kernelRootNeg_eq_zero, zero_mul, zero_add] at hfe
    have hden_ne : boundaryPolyPos rPos (Complex.I * s)
        (kernelRootNeg mu1 mu2 (Complex.I * s)) ≠ 0 :=
      boundaryPolyPos_kernelRootNeg_ne_zero hrec hs
    simp only [varphiPos, varphiNeg, bvpCoeffG, ite_eq_right hs]
    rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm, div_mul_eq_mul_div,
      div_add' _ _ _ hden_ne, div_eq_zero_iff]
    exact Or.inl (by linear_combination hfe)
  by_cases ht : t = 0
  · subst ht
    have hcontL : Continuous (fun s : ℝ ↦ varphiPos πPos s) :=
      (continuousOn_varphiPos hsuppPos).comp_continuous Complex.continuous_ofReal
        (fun s ↦ by simp)
    have hcontR : Continuous (fun s : ℝ ↦ bvpCoeffG rPos rNeg mu1 mu2 s * varphiNeg πNeg s) :=
      (continuous_bvpCoeffG hrec).mul
        ((continuousOn_varphiNeg hsuppNeg).comp_continuous Complex.continuous_ofReal
          (fun s ↦ by simp))
    refine tendsto_nhds_unique
      (hcontL.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      ((hcontR.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    exact (h_ne s hs).symm
  · exact h_ne t ht

/-- Lemma `lemma:G(R)` (3a): right endpoint
$\lim_{t \to +\infty} G(t) = -\frac{r_- + i}{r_+ + i}$. -/
theorem tendsto_bvpCoeffG_atTop (rPos rNeg mu1 mu2 : ℝ) :
    Tendsto (bvpCoeffG rPos rNeg mu1 mu2) atTop
      (𝓝 (-(((rNeg : ℂ) + Complex.I) / ((rPos : ℂ) + Complex.I)))) := by
  have hu_div : Tendsto (fun t : ℝ ↦ sqrtDeltaRe mu1 mu2 t / t) atTop (𝓝 1) := by
    have hsq : Tendsto (fun t : ℝ ↦ (sqrtDeltaRe mu1 mu2 t / t) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦
          ((mu2 / t) ^ 2 + 1 + Real.sqrt (((mu2 / t) ^ 2 + 1) ^ 2 + 4 * (mu1 / t) ^ 2)) / 2)
          atTop
          (𝓝 (((0 : ℝ) ^ 2 + 1 + Real.sqrt (((0 : ℝ) ^ 2 + 1) ^ 2 + 4 * (0 : ℝ) ^ 2)) / 2)) := by
        have hmu2_t : Tendsto (fun t : ℝ ↦ mu2 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hmu1_t : Tendsto (fun t : ℝ ↦ mu1 / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine (((hmu2_t.pow 2).add tendsto_const_nhds).add
          ((Real.continuous_sqrt.tendsto _).comp
            ((((hmu2_t.pow 2).add tendsto_const_nhds).pow 2).add
              (tendsto_const_nhds.mul (hmu1_t.pow 2))))).div_const 2
      norm_num at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [sqrtDeltaRe]
      rw [div_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
      have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne'
      have hrt : Real.sqrt (((mu2 / t) ^ 2 + 1) ^ 2 + 4 * (mu1 / t) ^ 2) =
          Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) / t ^ 2 := by
        calc Real.sqrt (((mu2 / t) ^ 2 + 1) ^ 2 + 4 * (mu1 / t) ^ 2)
          _ = Real.sqrt (((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) / (t ^ 2) ^ 2) := by
              congr 1; field_simp [ht.ne']
          _ = Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) /
                Real.sqrt ((t ^ 2) ^ 2) := Real.sqrt_div (by positivity) _
          _ = Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) / t ^ 2 := by
              rw [show Real.sqrt ((t ^ 2) ^ 2) = t ^ 2 from Real.sqrt_sq ht2.le]
      rw [hrt]
      field_simp [ht.ne']
    have hpos : ∀ᶠ t : ℝ in atTop, 0 ≤ sqrtDeltaRe mu1 mu2 t / t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (Real.sqrt_nonneg _) ht.le
    simpa using (Real.continuous_sqrt.tendsto 1 |>.comp hsq).congr'
      (hpos.mono fun t ht ↦ Real.sqrt_sq ht)
  have hv_div : Tendsto (fun t : ℝ ↦ sqrtDeltaIm mu1 mu2 t / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_nhds (x := |mu1|).div_atTop tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hu_ge : t ≤ sqrtDeltaRe mu1 mu2 t := by
      have hR : t ^ 2 ≤ Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) := by
        calc t ^ 2 = Real.sqrt ((t ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg t)).symm
          _ ≤ Real.sqrt ((mu2 ^ 2 + t ^ 2) ^ 2 + 4 * mu1 ^ 2 * t ^ 2) := by
              apply Real.sqrt_le_sqrt
              nlinarith [sq_nonneg mu2, sq_nonneg (mu1 * t), sq_nonneg t]
      calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
        _ ≤ sqrtDeltaRe mu1 mu2 t := by
            apply Real.sqrt_le_sqrt
            nlinarith [sq_nonneg mu2]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
    have hv_eq : |sqrtDeltaIm mu1 mu2 t| = |mu1| * t / sqrtDeltaRe mu1 mu2 t := by
      have h1 := congrArg abs (two_mul_sqrtDeltaRe_mul_sqrtDeltaIm mu1 mu2 t)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (lt_of_lt_of_le ht hu_ge), show |-2 * mu1 * t| = 2 * (|mu1| * t) by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht]
          ring] at h1
      field_simp [(lt_of_lt_of_le ht hu_ge).ne']; linarith
    rw [hv_eq, div_div, mul_comm (sqrtDeltaRe mu1 mu2 t) t, ← div_div,
      mul_div_cancel_right₀ _ ht.ne']
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht hu_ge
  have hfac_lim : ∀ r : ℝ, Tendsto (fun t : ℝ ↦
      (r : ℂ) * Complex.I - ((mu2 / t : ℝ) : ℂ) -
        ((sqrtDeltaRe mu1 mu2 t / t : ℝ) : ℂ) - Complex.I * ((sqrtDeltaIm mu1 mu2 t / t : ℝ) : ℂ))
      atTop (𝓝 ((r : ℂ) * Complex.I - 0 - 1 - Complex.I * 0)) := fun r ↦
    ((tendsto_const_nhds.sub
      (Complex.continuous_ofReal.tendsto 0 |>.comp (tendsto_const_nhds.div_atTop tendsto_id))).sub
      (Complex.continuous_ofReal.tendsto 1 |>.comp hu_div)).sub
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0 |>.comp hv_div))
  have hden_lim_ne : (rPos : ℂ) * Complex.I - 0 - 1 - Complex.I * 0 ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  have hquot := ((hfac_lim rNeg).div (hfac_lim rPos) hden_lim_ne).neg
  have htarget : -(((rNeg : ℂ) * Complex.I - 0 - 1 - Complex.I * 0) /
      ((rPos : ℂ) * Complex.I - 0 - 1 - Complex.I * 0)) =
      -(((rNeg : ℂ) + Complex.I) / ((rPos : ℂ) + Complex.I)) := by
    congr 1
    have hid : ∀ r : ℝ, (r : ℂ) * Complex.I - 0 - 1 - Complex.I * 0 =
        Complex.I * ((r : ℂ) + Complex.I) := fun r ↦ by rw [mul_add, ← sq, Complex.I_sq]; ring
    rw [hid rNeg, hid rPos, mul_div_mul_left _ _ Complex.I_ne_zero]
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [bvpCoeffG, ite_eq_right ht.ne', boundaryPolyNeg, boundaryPolyPos, kernelRootNeg,
    complex_sqrt_delta_eq]
  congr 1
  have hfac_id : ∀ r : ℝ, (r : ℂ) * (Complex.I * t) +
      (-(mu2 : ℂ) - ((sqrtDeltaRe mu1 mu2 t : ℂ) + Complex.I * (sqrtDeltaIm mu1 mu2 t : ℂ))) =
      (t : ℂ) * ((r : ℂ) * Complex.I - ((mu2 / t : ℝ) : ℂ) -
        ((sqrtDeltaRe mu1 mu2 t / t : ℝ) : ℂ) -
        Complex.I * ((sqrtDeltaIm mu1 mu2 t / t : ℝ) : ℂ)) := fun r ↦ by
    push_cast; field_simp [ht.ne']; ring
  rw [hfac_id rNeg, hfac_id rPos]; dsimp [Pi.div_apply]; rw [mul_div_mul_left _ _ htc]

/-- Lemma `lemma:G(R)` (3b): left endpoint $\lim_{t \to -\infty} G(t) = -\frac{r_- - i}{r_+ - i}$,
deduced from $G(-t) = \overline{G(t)}$. -/
theorem tendsto_bvpCoeffG_atBot {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (bvpCoeffG rPos rNeg mu1 mu2) atBot
      (𝓝 (-(((rNeg : ℂ) - Complex.I) / ((rPos : ℂ) - Complex.I)))) := by
  have h1 := ((continuous_star.tendsto _).comp
    ((tendsto_bvpCoeffG_atTop rPos rNeg mu1 mu2).comp Filter.tendsto_neg_atBot_atTop))
  rw [show star (-(((rNeg : ℂ) + Complex.I) / ((rPos : ℂ) + Complex.I))) =
    -(((rNeg : ℂ) - Complex.I) / ((rPos : ℂ) - Complex.I)) by
    simp [Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]] at h1
  exact h1.congr fun t ↦ by
    dsimp only [Function.comp_apply]; rw [bvpCoeffG_neg hrec t, starRingEnd_apply, star_star]

/-- Lemma `lemma:G(R)` (4): $\mathrm{Im}(G(t)) = 0 \iff t = 0$, and $G(\mathbb{R})$ lies
entirely in the slit plane $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem bvpCoeffG_im_eq_zero_iff {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    (t : ℝ) :
    (bvpCoeffG rPos rNeg mu1 mu2 t).im = 0 ↔ t = 0 := by
  refine ⟨fun him ↦ ?_, fun ht ↦ ?_⟩
  · by_contra ht
    obtain ⟨hdenom, hG⟩ := bvpCoeffG_re_im_of_ne_zero hrec ht
    rw [hG] at him
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_add,
      one_mul] at him
    have hu_gt : 0 < mu2 + sqrtDeltaRe mu1 mu2 t := by
      have := sqrtDeltaRe_gt_abs_mu2_of_ne_zero mu1 mu2 ht
      rw [abs_of_neg hrec.1] at this; linarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hu_gt.ne' (sub_pos.mpr hrec.rPos_lt_rNeg).ne') ht)
      hdenom.ne' him
  · subst ht; rw [(bvpCoeffG_zero hrec).1, ← Complex.ofReal_neg, Complex.ofReal_im]

/-- Lemma `lemma:G(R)` (4): $G(t) \in \mathbb{C} \setminus (-\infty, 0]$ for every
$t \in \mathbb{R}$. -/
theorem bvpCoeffG_mem_slitPlane {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    (t : ℝ) :
    bvpCoeffG rPos rNeg mu1 mu2 t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases ht : t = 0
  · exact Or.inl (ht ▸ (bvpCoeffG_zero hrec).2)
  · exact Or.inr (fun him ↦ ht ((bvpCoeffG_im_eq_zero_iff hrec t).mp him))

end DiscontinuousBVP

end Papers.arxiv_2604_27951
