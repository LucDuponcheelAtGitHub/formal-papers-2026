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
public import PaperLib.Analysis.Asymptotics.SteepestDescent2D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow

/-!
# Multidimensional Cauchy--Riemann Gradient Flow, Thimble Geometry, and Gaussian Saddles

This module establishes the analytical and dynamical foundations of multidimensional steepest
descent and ascent manifolds (Lefschetz thimbles and dual thimbles) on $\mathbb{C}^d$, Borel-plane
ray projections and green-region bounds, Euclidean Wick-rotation flow invariance on $\mathbb{R}^d$
at $\theta = \pi / 2$, and exact 1D and 2D complex Gaussian saddle-point integrals for
`arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- **Wirtinger / Cauchy--Riemann gradient calculus**:
  `Papers.«arxiv-2606.28271».differentiableAt_real_rotatedActionRe`,
  `Papers.«arxiv-2606.28271».differentiableAt_real_rotatedActionIm`,
  `Papers.«arxiv-2606.28271».gradient_rotatedActionIm_eq`,
  `Papers.«arxiv-2606.28271».inner_gradient_rotatedActionIm_rotatedActionRe`,
  `Papers.«arxiv-2606.28271».norm_gradient_rotatedActionIm_eq`,
  `Papers.«arxiv-2606.28271».gradient_rotatedActionRe_eq_zero_iff`,
  `Papers.«arxiv-2606.28271».isHolomorphicCriticalPoint_iff_gradient_rotatedActionRe_eq_zero`.
- **Conservation of $H_\theta$, strict Lyapunov descent of $h_\theta$, and Borel rays**:
  `Papers.«arxiv-2606.28271».hasDerivWithinAt_rotatedActionIm_along_flow`,
  `Papers.«arxiv-2606.28271».rotatedActionIm_const_along_flow`,
  `Papers.«arxiv-2606.28271».rotatedActionIm_eq_of_mem_steepestDescent`,
  `Papers.«arxiv-2606.28271».rotatedActionIm_eq_of_mem_steepestAscent`,
  `Papers.«arxiv-2606.28271».rotatedActionRe_le_of_mem_steepestDescent`,
  `Papers.«arxiv-2606.28271».rotatedActionRe_ge_of_mem_steepestAscent`,
  `Papers.«arxiv-2606.28271».rotatedActionRe_lt_of_mem_steepestDescent_ne`,
  `Papers.«arxiv-2606.28271».rotatedActionRe_gt_of_mem_steepestAscent_ne`,
  `Papers.«arxiv-2606.28271».rotatedBorelValue_mem_rightRay_of_mem_steepestDescent`,
  `Papers.«arxiv-2606.28271».rotatedBorelValue_mem_leftRay_of_mem_steepestAscent`.
- **Real critical points, height obstruction, and Borel green region**:
  `Papers.«arxiv-2606.28271».mem_steepestAscent_self`,
  `Papers.«arxiv-2606.28271».mem_steepestDescent_self`,
  `Papers.«arxiv-2606.28271».realCriticalPoint_mem_ascent_inter_realLocus`,
  `Papers.«arxiv-2606.28271».steepestAscent_inter_realLocus_eq_singleton_of_cos_pos`,
  `Papers.«arxiv-2606.28271».actionRe_le_zero_of_ascent_inter_realLocus`,
  `Papers.«arxiv-2606.28271».actionRe_lt_zero_of_complex_ascent_inter_realLocus`,
  `Papers.«arxiv-2606.28271».borelRealDomain_subset_of_bounded_below`,
  `Papers.«arxiv-2606.28271».borelGreenRegion_of_bounded_below`,
  `Papers.«arxiv-2606.28271».ascent_inter_realLocus_eq_empty_of_borelValue_re_neg`,
  `Papers.«arxiv-2606.28271».ascent_inter_realLocus_eq_empty_of_borelValue_im_gt`.
- **Euclidean $\theta = \pi / 2$ Schwarz-reflection flow invariance**:
  `Papers.«arxiv-2606.28271».rotatedActionRe_pi_div_two_conjSpace`,
  `Papers.«arxiv-2606.28271».gradient_rotatedActionRe_pi_div_two_conjSpace`,
  `Papers.«arxiv-2606.28271».mem_realLocus_along_flow_pi_div_two_Ici`,
  `Papers.«arxiv-2606.28271».mem_realLocus_along_flow_pi_div_two_Iic`,
  `Papers.«arxiv-2606.28271».steepestAscent_pi_div_two_inter_realLocus_eq_empty`,
  `Papers.«arxiv-2606.28271».steepestDescent_pi_div_two_inter_realLocus_eq_empty`,
  `Papers.«arxiv-2606.28271».steepestAscent_pi_div_two_inter_realLocus_of_strictLocalMin`,
  `Papers.«arxiv-2606.28271».steepestAscent_pi_div_two_inter_realLocus_of_strictMin`,
  `Papers.«arxiv-2606.28271».mem_realLocus_along_flow_pi_div_two_Ici_witness`,
  `Papers.«arxiv-2606.28271».schwarzSymmetric_steepestAscent_pi_div_two_witness`.
- **Exact 1D and 2D complex Gaussian saddle-point integrals**:
  `Papers.«arxiv-2606.28271».oscillatoryGaussianIntegral_dim_one`,
  `Papers.«arxiv-2606.28271».oscillatoryGaussianIntegral_dim_two_det2D`,
  `Papers.«arxiv-2606.28271».oscillatoryGaussianIntegral_dim_two`,
  `Papers.«arxiv-2606.28271».oscillatoryGaussianIntegral_dim_two_witness`.

## Source correspondence

- Section II (`main.tex` lines 125--213) and Eq. (5) (lines 140--144):
  Cauchy--Riemann gradient orthogonality, conservation of $H_\theta$, Lyapunov monotonicity of
  $h_\theta$, real critical-point intersection, height bound $h(z_j) \le 0$, and 1D/2D Gaussian
  saddle evaluation.
- Section III.C (`main.tex` line 478) and Section V (`main.tex` lines
  621--646, Eq. (43)): horizontal Borel rays of $\mathcal{J}_j(\theta)$ and
  $\mathcal{K}_j(\theta)$, Borel green region to the right of $D$, and $\mathbb{R}^d$-invariance of
  the Euclidean downward flow at $\theta = \pi / 2$.
-/

public section

namespace Papers.arxiv_2606_28271

open Filter InnerProductSpace MeasureTheory Set WithLp
open scoped Gradient Topology

noncomputable section

/-! ### 1. Multidimensional Cauchy--Riemann Gradient Calculus -/

private def phaseFactor (θ : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (θ : ℂ))

private lemma phaseFactor_ne_zero (θ : ℝ) : phaseFactor θ ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

private lemma real_inner_I_smul_left {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    @inner ℝ _ _ (Complex.I • u) v = -@inner ℝ _ _ u (Complex.I • v) := by
  simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Complex.inner, map_mul,
    Complex.conj_I, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im]
  ring

private lemma real_inner_I_smul_self_left {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    @inner ℝ _ _ (Complex.I • u) u = 0 := by
  simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Complex.inner, map_mul,
    Complex.conj_I]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasFDerivAt_rotatedActionRe {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    HasFDerivAt (rotatedActionRe f θ)
      (Complex.reCLM.comp ((phaseFactor θ • fderiv ℂ f z).restrictScalars ℝ)) z := by
  have hW : HasFDerivAt (fun w ↦ phaseFactor θ • f w) (phaseFactor θ • fderiv ℂ f z) z :=
    hf.hasFDerivAt.const_smul (phaseFactor θ)
  exact Complex.reCLM.hasFDerivAt.comp z (hW.restrictScalars ℝ)

private lemma hasFDerivAt_rotatedActionIm {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    HasFDerivAt (rotatedActionIm f θ)
      (Complex.imCLM.comp ((phaseFactor θ • fderiv ℂ f z).restrictScalars ℝ)) z := by
  have hW : HasFDerivAt (fun w ↦ phaseFactor θ • f w) (phaseFactor θ • fderiv ℂ f z) z :=
    hf.hasFDerivAt.const_smul (phaseFactor θ)
  exact Complex.imCLM.hasFDerivAt.comp z (hW.restrictScalars ℝ)

/-- If $f : \mathbb{C}^d \to \mathbb{C}$ is complex differentiable at $z$, then the real part
$h_\theta(z) = \mathrm{Re}(i e^{i\theta} f(z))$ of the rotated action is $\mathbb{R}$-differentiable
at $z$. -/
theorem differentiableAt_real_rotatedActionRe {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    DifferentiableAt ℝ (rotatedActionRe f θ) z :=
  (hasFDerivAt_rotatedActionRe hf θ).differentiableAt

/-- If $f : \mathbb{C}^d \to \mathbb{C}$ is complex differentiable at $z$, then the imaginary part
$H_\theta(z) = \mathrm{Im}(i e^{i\theta} f(z))$ of the rotated action is $\mathbb{R}$-differentiable
at $z$. -/
theorem differentiableAt_real_rotatedActionIm {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    DifferentiableAt ℝ (rotatedActionIm f θ) z :=
  (hasFDerivAt_rotatedActionIm hf θ).differentiableAt

/-- If $f : \mathbb{C}^d \to \mathbb{C}$ is complex differentiable everywhere, then
`rotatedActionRe f θ` is continuous on $\mathbb{C}^d$. -/
theorem continuous_rotatedActionRe {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) (θ : ℝ) :
    Continuous (rotatedActionRe f θ) :=
  Complex.continuous_re.comp (continuous_const.mul hf.continuous)

/-- If $f : \mathbb{C}^d \to \mathbb{C}$ is complex differentiable everywhere, then
`rotatedActionIm f θ` is continuous on $\mathbb{C}^d$. -/
theorem continuous_rotatedActionIm {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) (θ : ℝ) :
    Continuous (rotatedActionIm f θ) :=
  Complex.continuous_im.comp (continuous_const.mul hf.continuous)

/-- If $f : \mathbb{C}^d \to \mathbb{C}$ is of class $C^n$ over $\mathbb{C}$, then
`rotatedActionRe f θ` is of class $C^n$ over $\mathbb{R}$. -/
theorem contDiff_real_rotatedActionRe {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} {n : WithTop ℕ∞}
    (hf : ContDiff ℂ n f) (θ : ℝ) :
    ContDiff ℝ n (rotatedActionRe f θ) :=
  Complex.reCLM.contDiff.comp ((contDiff_const.mul hf).restrict_scalars ℝ)

private lemma inner_gradient_rotatedActionRe_eq {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ)
    (v : EuclideanSpace ℂ (Fin d)) :
    @inner ℝ _ _ (gradient (rotatedActionRe f θ) z) v =
      (phaseFactor θ * fderiv ℂ f z v).re := by
  rw [inner_gradient_left, (hasFDerivAt_rotatedActionRe hf θ).fderiv]
  rfl

private lemma inner_gradient_rotatedActionIm_eq {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ)
    (v : EuclideanSpace ℂ (Fin d)) :
    @inner ℝ _ _ (gradient (rotatedActionIm f θ) z) v =
      (phaseFactor θ * fderiv ℂ f z v).im := by
  rw [inner_gradient_left, (hasFDerivAt_rotatedActionIm hf θ).fderiv]
  rfl

/-- Multidimensional Cauchy--Riemann relation between the $\mathbb{R}$-gradients of the imaginary
and real components of the rotated action: $\nabla H_\theta(z) = i \nabla h_\theta(z)$. -/
theorem gradient_rotatedActionIm_eq {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    gradient (rotatedActionIm f θ) z = Complex.I • gradient (rotatedActionRe f θ) z := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_rotatedActionIm_eq hf θ v, real_inner_I_smul_left,
    inner_gradient_rotatedActionRe_eq hf θ (Complex.I • v), (fderiv ℂ f z).map_smul, smul_eq_mul,
    show phaseFactor θ * (Complex.I * fderiv ℂ f z v) =
      Complex.I * (phaseFactor θ * fderiv ℂ f z v) by ring]
  simp [Complex.mul_re]

/-- Multidimensional Cauchy--Riemann orthogonality: at any point where $f$ is complex
differentiable, the real gradients $\nabla H_\theta(z)$ and $\nabla h_\theta(z)$ are orthogonal
with respect to the canonical Euclidean inner product on $\mathbb{C}^d$. -/
theorem inner_gradient_rotatedActionIm_rotatedActionRe {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    @inner ℝ _ _ (gradient (rotatedActionIm f θ) z) (gradient (rotatedActionRe f θ) z) = 0 := by
  rw [gradient_rotatedActionIm_eq hf θ, real_inner_I_smul_self_left]

/-- At any point where $f$ is complex differentiable, the real gradients of `rotatedActionIm f θ`
and `rotatedActionRe f θ` have equal Euclidean norms. -/
theorem norm_gradient_rotatedActionIm_eq {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    ‖gradient (rotatedActionIm f θ) z‖ = ‖gradient (rotatedActionRe f θ) z‖ := by
  rw [gradient_rotatedActionIm_eq hf θ, norm_smul, Complex.norm_I, one_mul]

/-- Critical points of `rotatedActionRe f θ` are independent of the phase angle $\theta$: at any
point where $f$ is complex differentiable, $\nabla h_\theta(z) = 0$ if and only if the complex
Fréchet derivative of $f$ vanishes. -/
theorem gradient_rotatedActionRe_eq_zero_iff {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z : EuclideanSpace ℂ (Fin d)} (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    gradient (rotatedActionRe f θ) z = 0 ↔ fderiv ℂ f z = 0 := by
  refine ⟨fun hg ↦ ?_, fun hf' ↦ ?_⟩
  · ext v
    have hre := inner_gradient_rotatedActionRe_eq hf θ v
    have him := inner_gradient_rotatedActionIm_eq hf θ v
    rw [gradient_rotatedActionIm_eq hf θ, hg, smul_zero, inner_zero_left] at him
    rw [hg, inner_zero_left] at hre
    have hmul : phaseFactor θ * fderiv ℂ f z v = 0 := Complex.ext hre.symm him.symm
    exact (mul_eq_zero.mp hmul).resolve_left (phaseFactor_ne_zero θ)
  · refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_rotatedActionRe_eq hf θ v, hf']
    simp

/-- Equivalence between `IsHolomorphicCriticalPoint f z` and vanishing of the real gradient
`gradient (rotatedActionRe f θ) z` for any phase rotation $\theta \in \mathbb{R}$. -/
theorem isHolomorphicCriticalPoint_iff_gradient_rotatedActionRe_eq_zero {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} {z : EuclideanSpace ℂ (Fin d)}
    (hf : DifferentiableAt ℂ f z) (θ : ℝ) :
    IsHolomorphicCriticalPoint f z ↔ gradient (rotatedActionRe f θ) z = 0 := by
  rw [isHolomorphicCriticalPoint_iff, and_iff_right hf, gradient_rotatedActionRe_eq_zero_iff hf θ]

/-! ### 2. Conservation of $H_\theta$, Strict Lyapunov Descent of $h_\theta$, and Borel Rays -/

/-- Along any downward gradient-flow trajectory of `rotatedActionRe f θ`, the directional time
derivative of the imaginary component `rotatedActionIm f θ` vanishes identically. -/
theorem hasDerivWithinAt_rotatedActionIm_along_flow {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {θ : ℝ} {γ : ℝ → EuclideanSpace ℂ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) s) (ht : t ∈ s)
    (hf : DifferentiableAt ℂ f (γ t)) :
    HasDerivWithinAt (rotatedActionIm f θ ∘ γ) 0 s t := by
  have hcomp := (differentiableAt_real_rotatedActionIm hf θ).hasFDerivAt.comp_hasDerivWithinAt t
    (hγ t ht)
  refine hcomp.congr_deriv ?_
  rw [map_neg, ← inner_gradient_left, inner_gradient_rotatedActionIm_rotatedActionRe hf θ, neg_zero]

/-- On any convex time interval $s \subseteq \mathbb{R}$, the imaginary action component
`rotatedActionIm f θ` is conserved along downward gradient-flow trajectories of
`rotatedActionRe f θ`. -/
theorem rotatedActionIm_const_along_flow {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ} {θ : ℝ}
    {γ : ℝ → EuclideanSpace ℂ (Fin d)} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f θ) z) s)
    (hf : ∀ t ∈ s, DifferentiableAt ℂ f (γ t)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    rotatedActionIm f θ (γ t₁) = rotatedActionIm f θ (γ t₂) := by
  have hcont : ContinuousOn (rotatedActionIm f θ ∘ γ) s := fun t ht ↦
    (differentiableAt_real_rotatedActionIm (hf t ht) θ).continuousAt.comp_continuousWithinAt
      (hγ.continuousWithinAt ht)
  have hder : ∀ t ∈ interior s,
      HasDerivWithinAt (rotatedActionIm f θ ∘ γ) 0 (interior s) t := fun t ht ↦
    (hasDerivWithinAt_rotatedActionIm_along_flow hγ (interior_subset ht)
      (hf t (interior_subset ht))).mono interior_subset
  have hmono : MonotoneOn (rotatedActionIm f θ ∘ γ) s :=
    monotoneOn_of_hasDerivWithinAt_nonneg hs hcont hder fun _ _ ↦ le_rfl
  have hanti : AntitoneOn (rotatedActionIm f θ ∘ γ) s :=
    antitoneOn_of_hasDerivWithinAt_nonpos hs hcont hder fun _ _ ↦ le_rfl
  rcases le_total t₁ t₂ with hle | hle
  · exact le_antisymm (hmono ht₁ ht₂ hle) (hanti ht₁ ht₂ hle)
  · exact le_antisymm (hanti ht₂ ht₁ hle) (hmono ht₂ ht₁ hle)

/-- For an entire function $f : \mathbb{C}^d \to \mathbb{C}$, the imaginary action `rotatedActionIm`
is constant across the steepest descent manifold $\mathcal{J}_j(\theta)$ of $z_j$. -/
theorem rotatedActionIm_eq_of_mem_steepestDescent {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)}
    (hz : z₀ ∈ steepestDescentManifold f θ z_j) :
    rotatedActionIm f θ z₀ = rotatedActionIm f θ z_j := by
  rcases hz with ⟨γ, hγ, rfl, hlim⟩
  have hconst : (fun t ↦ rotatedActionIm f θ (γ t)) =ᶠ[atBot]
      fun _ ↦ rotatedActionIm f θ (γ 0) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact rotatedActionIm_const_along_flow (convex_Iic 0) hγ (fun u _ ↦ hf (γ u)) ht le_rfl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm)
    (((continuous_rotatedActionIm hf θ).tendsto z_j).comp hlim)

/-- For an entire function $f : \mathbb{C}^d \to \mathbb{C}$, the imaginary action `rotatedActionIm`
is constant across the steepest ascent manifold $\mathcal{K}_j(\theta)$ of $z_j$. -/
theorem rotatedActionIm_eq_of_mem_steepestAscent {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)}
    (hz : z₀ ∈ steepestAscentManifold f θ z_j) :
    rotatedActionIm f θ z₀ = rotatedActionIm f θ z_j := by
  rcases hz with ⟨γ, hγ, rfl, hlim⟩
  have hconst : (fun t ↦ rotatedActionIm f θ (γ t)) =ᶠ[atTop]
      fun _ ↦ rotatedActionIm f θ (γ 0) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact rotatedActionIm_const_along_flow (convex_Ici 0) hγ (fun u _ ↦ hf (γ u)) ht le_rfl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm)
    (((continuous_rotatedActionIm hf θ).tendsto z_j).comp hlim)

/-- Every point on the steepest descent manifold $\mathcal{J}_j(\theta)$ has real exponent
$h_\theta(z_0) \le h_\theta(z_j)$. -/
theorem rotatedActionRe_le_of_mem_steepestDescent {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)}
    (hz : z₀ ∈ steepestDescentManifold f θ z_j) :
    rotatedActionRe f θ z₀ ≤ rotatedActionRe f θ z_j := by
  rcases hz with ⟨γ, hγ, rfl, hlim⟩
  have hanti := hγ.antitoneOn_comp_neg_gradient (convex_Iic 0) fun t _ ↦
    differentiableAt_real_rotatedActionRe (hf (γ t)) θ
  refine ge_of_tendsto (((continuous_rotatedActionRe hf θ).tendsto z_j).comp hlim) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  exact hanti ht le_rfl ht

/-- Every point on the steepest ascent manifold $\mathcal{K}_j(\theta)$ has real exponent
$h_\theta(z_j) \le h_\theta(z_0)$. -/
theorem rotatedActionRe_ge_of_mem_steepestAscent {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)}
    (hz : z₀ ∈ steepestAscentManifold f θ z_j) :
    rotatedActionRe f θ z_j ≤ rotatedActionRe f θ z₀ := by
  rcases hz with ⟨γ, hγ, rfl, hlim⟩
  have hanti := hγ.antitoneOn_comp_neg_gradient (convex_Ici 0) fun t _ ↦
    differentiableAt_real_rotatedActionRe (hf (γ t)) θ
  refine le_of_tendsto (((continuous_rotatedActionRe hf θ).tendsto z_j).comp hlim) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hanti le_rfl ht ht

private lemma eq_of_const_lyapunov_on_Iic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {γ : ℝ → E} {p : E}
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -gradient g x) (Iic 0))
    (hg : ∀ t ∈ Iic (0 : ℝ), DifferentiableAt ℝ g (γ t))
    (hg_cont : ContinuousAt g p)
    (hlim : Tendsto γ atBot (𝓝 p)) (heq : g (γ 0) = g p) :
    γ 0 = p := by
  have hanti := hγ.antitoneOn_comp_neg_gradient (convex_Iic 0) hg
  have hval : ∀ t ∈ Iic (0 : ℝ), g (γ t) = g (γ 0) := fun t ht ↦ by
    refine le_antisymm ?_ (hanti ht le_rfl ht)
    rw [heq]
    refine ge_of_tendsto (hg_cont.tendsto.comp hlim) ?_
    filter_upwards [eventually_le_atBot t] with s hs
    exact hanti (hs.trans ht) ht hs
  have hgrad : ∀ t ∈ Iio (0 : ℝ), deriv γ t = 0 := fun t ht ↦ by
    have hnhds : Iic (0 : ℝ) ∈ 𝓝 t := Iic_mem_nhds ht
    have hd1 : HasDerivAt (g ∘ γ) (-‖gradient g (γ t)‖ ^ 2) t :=
      (hγ.hasDerivWithinAt_comp_neg_gradient ht.le (hg t ht.le)).hasDerivAt hnhds
    have hd2 : HasDerivAt (g ∘ γ) 0 t :=
      (hasDerivAt_const t (g (γ 0))).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun s hs ↦ hval s hs)
    have hzero : gradient g (γ t) = 0 := by
      simpa only [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] using hd1.unique hd2
    simp [((hγ t ht.le).hasDerivAt hnhds).deriv, hzero]
  have hdiff : DifferentiableOn ℝ γ (Iio 0) := fun t ht ↦
    ((hγ t ht.le).hasDerivAt (Iic_mem_nhds ht)).differentiableAt.differentiableWithinAt
  have hconst_Iio : ∀ t ∈ Iio (0 : ℝ), γ t = γ (-1) := fun t ht ↦
    isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio 0).isPreconnected hdiff hgrad ht (by norm_num)
  have hp_eq : γ (-1) = p := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (hconst_Iio t ht).symm
  have hseq : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hseq_mem : ∀ n : ℕ, -((1 : ℝ) / ((n : ℝ) + 1)) ∈ Iic (0 : ℝ) := fun n ↦
    neg_nonpos.mpr (by positivity)
  have h0_eq : γ (-1) = γ 0 := by
    refine tendsto_nhds_unique ?_
      ((hγ.continuousWithinAt le_rfl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall hseq_mem)))
    refine tendsto_const_nhds.congr fun n ↦ ?_
    exact (hconst_Iio _ (neg_neg_of_pos (by positivity))).symm
  exact h0_eq.symm.trans hp_eq

/-- Strict Lyapunov descent on $\mathcal{J}_j(\theta)$: every point $z_0 \in \mathcal{J}_j(\theta)$
distinct from $z_j$ satisfies $h_\theta(z_0) < h_\theta(z_j)$. -/
theorem rotatedActionRe_lt_of_mem_steepestDescent_ne {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)}
    (hz : z₀ ∈ steepestDescentManifold f θ z_j) (hne : z₀ ≠ z_j) :
    rotatedActionRe f θ z₀ < rotatedActionRe f θ z_j := by
  refine lt_of_le_of_ne (rotatedActionRe_le_of_mem_steepestDescent hf hz) fun heq ↦ hne ?_
  rcases hz with ⟨γ, hγ, rfl, hlim⟩
  exact eq_of_const_lyapunov_on_Iic hγ
    (fun t _ ↦ differentiableAt_real_rotatedActionRe (hf (γ t)) θ)
    (continuous_rotatedActionRe hf θ).continuousAt hlim heq

private lemma rotatedActionRe_add_pi {d : ℕ} (f : EuclideanSpace ℂ (Fin d) → ℂ) (θ : ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionRe f (θ + Real.pi) z = -rotatedActionRe f θ z := by
  rw [rotatedActionRe_def, rotatedActionRe_def]
  have hexp : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    ring
  rw [hexp, ← Complex.neg_re]
  congr 1
  ring

private lemma mem_steepestAscent_iff_mem_steepestDescent_add_pi {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)} :
    z₀ ∈ steepestAscentManifold f θ z_j ↔ z₀ ∈ steepestDescentManifold f (θ + Real.pi) z_j := by
  have hfun : rotatedActionRe f (θ + Real.pi) = -rotatedActionRe f θ :=
    funext (rotatedActionRe_add_pi f θ)
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl, hlim⟩
    refine ⟨fun t ↦ γ (-t), fun t ht ↦ ?_, by simp, hlim.comp tendsto_neg_atBot_atTop⟩
    have ht' : -t ∈ Ici (0 : ℝ) := neg_nonneg.mpr ht
    have hneg : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun s hs ↦ neg_nonneg.mpr hs
    have hd := HasFDerivWithinAt.comp_hasDerivWithinAt t (hγ (-t) ht')
      (hasDerivAt_neg t).hasDerivWithinAt hneg
    refine hd.congr_deriv ?_
    dsimp only
    rw [ContinuousLinearMap.toSpanSingleton_apply, hfun, TauCeti.gradient_neg]
    simp
  · rintro ⟨γ, hγ, rfl, hlim⟩
    refine ⟨fun t ↦ γ (-t), fun t ht ↦ ?_, by simp, hlim.comp tendsto_neg_atTop_atBot⟩
    have ht' : -t ∈ Iic (0 : ℝ) := neg_nonpos.mpr ht
    have hneg : MapsTo Neg.neg (Ici (0 : ℝ)) (Iic (0 : ℝ)) := fun s hs ↦ neg_nonpos.mpr hs
    have hd := HasFDerivWithinAt.comp_hasDerivWithinAt t (hγ (-t) ht')
      (hasDerivAt_neg t).hasDerivWithinAt hneg
    refine hd.congr_deriv ?_
    dsimp only
    rw [ContinuousLinearMap.toSpanSingleton_apply, hfun, TauCeti.gradient_neg]
    simp

/-- Strict Lyapunov ascent on $\mathcal{K}_j(\theta)$: every point $z_0 \in \mathcal{K}_j(\theta)$
distinct from $z_j$ satisfies $h_\theta(z_j) < h_\theta(z_0)$. -/
theorem rotatedActionRe_gt_of_mem_steepestAscent_ne {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) {θ : ℝ} {z_j z₀ : EuclideanSpace ℂ (Fin d)}
    (hz : z₀ ∈ steepestAscentManifold f θ z_j) (hne : z₀ ≠ z_j) :
    rotatedActionRe f θ z_j < rotatedActionRe f θ z₀ := by
  have hz' := mem_steepestAscent_iff_mem_steepestDescent_add_pi.mp hz
  have hlt := rotatedActionRe_lt_of_mem_steepestDescent_ne hf hz' hne
  rw [rotatedActionRe_add_pi, rotatedActionRe_add_pi, neg_lt_neg_iff] at hlt
  exact hlt

/-- In rotated Borel coordinates $e^{i\theta} t(z) = -i e^{i\theta} f(z)$, the steepest descent
manifold $\mathcal{J}_j(\theta)$ projects onto the horizontal ray extending to the right of
$e^{i\theta} t(z_j)$. -/
theorem rotatedBorelValue_mem_rightRay_of_mem_steepestDescent {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f) {θ : ℝ}
    {z_j z₀ : EuclideanSpace ℂ (Fin d)} (hz : z₀ ∈ steepestDescentManifold f θ z_j) :
    ∃ r : ℝ, 0 ≤ r ∧ rotatedBorelValue f θ z₀ = rotatedBorelValue f θ z_j + (r : ℂ) := by
  refine ⟨rotatedActionRe f θ z_j - rotatedActionRe f θ z₀,
    sub_nonneg.mpr (rotatedActionRe_le_of_mem_steepestDescent hf hz), ?_⟩
  apply Complex.ext
  · simp [rotatedBorelValue_re]; ring
  · simp [rotatedBorelValue_im, rotatedActionIm_eq_of_mem_steepestDescent hf hz]

/-- In rotated Borel coordinates $e^{i\theta} t(z) = -i e^{i\theta} f(z)$, the steepest ascent
manifold $\mathcal{K}_j(\theta)$ projects onto the horizontal ray extending to the left of
$e^{i\theta} t(z_j)$. -/
theorem rotatedBorelValue_mem_leftRay_of_mem_steepestAscent {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f) {θ : ℝ}
    {z_j z₀ : EuclideanSpace ℂ (Fin d)} (hz : z₀ ∈ steepestAscentManifold f θ z_j) :
    ∃ r : ℝ, 0 ≤ r ∧ rotatedBorelValue f θ z₀ = rotatedBorelValue f θ z_j - (r : ℂ) := by
  refine ⟨rotatedActionRe f θ z₀ - rotatedActionRe f θ z_j,
    sub_nonneg.mpr (rotatedActionRe_ge_of_mem_steepestAscent hf hz), ?_⟩
  apply Complex.ext
  · simp [rotatedBorelValue_re]; ring
  · simp [rotatedBorelValue_im, rotatedActionIm_eq_of_mem_steepestAscent hf hz]

/-! ### 3. Real Critical Points, Height Obstruction, and Borel Green Region -/

/-- Every holomorphic critical point $z_j$ belongs to its own steepest ascent manifold
$\mathcal{K}_j(\theta)$ via the stationary trajectory. -/
theorem mem_steepestAscent_self {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z_j : EuclideanSpace ℂ (Fin d)} (hcrit : IsHolomorphicCriticalPoint f z_j) (θ : ℝ) :
    z_j ∈ steepestAscentManifold f θ z_j := by
  have hg : gradient (rotatedActionRe f θ) z_j = 0 :=
    (isHolomorphicCriticalPoint_iff_gradient_rotatedActionRe_eq_zero hcrit.1 θ).mp hcrit
  exact ⟨fun _ ↦ z_j, (TauCeti.isIntegralCurve_const_neg_gradient_iff.mpr hg).isIntegralCurveOn _,
    rfl, tendsto_const_nhds⟩

/-- Every holomorphic critical point $z_j$ belongs to its own steepest descent manifold
$\mathcal{J}_j(\theta)$ via the stationary trajectory. -/
theorem mem_steepestDescent_self {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z_j : EuclideanSpace ℂ (Fin d)} (hcrit : IsHolomorphicCriticalPoint f z_j) (θ : ℝ) :
    z_j ∈ steepestDescentManifold f θ z_j := by
  have hg : gradient (rotatedActionRe f θ) z_j = 0 :=
    (isHolomorphicCriticalPoint_iff_gradient_rotatedActionRe_eq_zero hcrit.1 θ).mp hcrit
  exact ⟨fun _ ↦ z_j, (TauCeti.isIntegralCurve_const_neg_gradient_iff.mpr hg).isIntegralCurveOn _,
    rfl, tendsto_const_nhds⟩

/-- Every real holomorphic critical point $z_j \in \mathbb{R}^d$ has nonempty intersection between
its steepest ascent manifold $\mathcal{K}_j(\theta)$ and `realLocus d` for all $\theta$. -/
theorem realCriticalPoint_mem_ascent_inter_realLocus {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z_j : EuclideanSpace ℂ (Fin d)} (hz_real : z_j ∈ realLocus d)
    (hcrit : IsHolomorphicCriticalPoint f z_j) (θ : ℝ) :
    (steepestAscentManifold f θ z_j ∩ realLocus d).Nonempty :=
  ⟨z_j, mem_steepestAscent_self hcrit θ, hz_real⟩

private lemma im_eq_zero_of_mem_realLocus {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hreal : IsRealOnRealLocus f) {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ realLocus d) :
    (f z).im = 0 := by
  rcases hz with ⟨x, rfl⟩
  exact hreal x

/-- When $f$ is entire and real-valued on $\mathbb{R}^d$ and $\cos \theta > 0$ (in particular for
$\theta \in [0, \pi / 2)$), the steepest ascent manifold $\mathcal{K}_j(\theta)$ of a real
critical point $z_j \in \mathbb{R}^d$ intersects `realLocus d` strictly at the singleton $\{z_j\}$.
-/
theorem steepestAscent_inter_realLocus_eq_singleton_of_cos_pos {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f) (hreal : IsRealOnRealLocus f)
    {θ : ℝ} (hcos : 0 < Real.cos θ) {z_j : EuclideanSpace ℂ (Fin d)} (hz_real : z_j ∈ realLocus d)
    (hcrit : IsHolomorphicCriticalPoint f z_j) :
    steepestAscentManifold f θ z_j ∩ realLocus d = {z_j} := by
  refine Subset.antisymm (fun z₀ ⟨hz_asc, hz₀_real⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨mem_steepestAscent_self hcrit θ, hz_real⟩)
  rw [mem_singleton_iff]
  by_contra hne
  have him₀ : (f z₀).im = 0 := im_eq_zero_of_mem_realLocus hreal hz₀_real
  have him_j : (f z_j).im = 0 := im_eq_zero_of_mem_realLocus hreal hz_real
  have hH := rotatedActionIm_eq_of_mem_steepestAscent hf hz_asc
  rw [rotatedActionIm_eq, rotatedActionIm_eq, him₀, him_j, mul_zero, sub_zero, sub_zero] at hH
  have hre : (f z₀).re = (f z_j).re := mul_left_cancel₀ hcos.ne' hH
  have hh_eq : rotatedActionRe f θ z₀ = rotatedActionRe f θ z_j := by
    rw [rotatedActionRe_eq, rotatedActionRe_eq, him₀, him_j, hre]
  exact (rotatedActionRe_gt_of_mem_steepestAscent_ne hf hz_asc hne).ne hh_eq.symm

/-- Necessary height condition for relevance at $\theta = 0$: if the steepest ascent manifold
$\mathcal{K}_j(0)$ intersects $\mathbb{R}^d$, then $h(z_j) \le 0$ (equivalently
$\mathrm{Re}(t(z_j)) \ge 0$). -/
theorem actionRe_le_zero_of_ascent_inter_realLocus {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) (hreal : IsRealOnRealLocus f) {z_j : EuclideanSpace ℂ (Fin d)}
    (hinter : (steepestAscentManifold f 0 z_j ∩ realLocus d).Nonempty) :
    actionRe f z_j ≤ 0 := by
  rcases hinter with ⟨z₀, hz_asc, hz₀_real⟩
  have hle := rotatedActionRe_ge_of_mem_steepestAscent hf hz_asc
  rwa [← actionRe_def, rotatedActionRe_zero, im_eq_zero_of_mem_realLocus hreal hz₀_real,
    neg_zero] at hle

/-- Strict height obstruction for non-real points at $\theta = 0$: if $z_j \notin \mathbb{R}^d$ and
$\mathcal{K}_j(0)$ intersects $\mathbb{R}^d$, then $h(z_j) < 0$ (equivalently
$\mathrm{Re}(t(z_j)) > 0$). -/
theorem actionRe_lt_zero_of_complex_ascent_inter_realLocus {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f) (hreal : IsRealOnRealLocus f)
    {z_j : EuclideanSpace ℂ (Fin d)} (hz_not_real : z_j ∉ realLocus d)
    (hinter : (steepestAscentManifold f 0 z_j ∩ realLocus d).Nonempty) :
    actionRe f z_j < 0 := by
  rcases hinter with ⟨z₀, hz_asc, hz₀_real⟩
  have hne : z₀ ≠ z_j := fun h ↦ hz_not_real (h ▸ hz₀_real)
  have hlt := rotatedActionRe_gt_of_mem_steepestAscent_ne hf hz_asc hne
  rwa [← actionRe_def, rotatedActionRe_zero, im_eq_zero_of_mem_realLocus hreal hz₀_real,
    neg_zero] at hlt

/-- If $f$ is real-valued on $\mathbb{R}^d$ and bounded below by $M$ along $\mathbb{R}^d$, then the
Borel image $D = \{-i f(x) \mid x \in \mathbb{R}^d\}$ lies inside the downward imaginary ray
$\{w \in \mathbb{C} \mid \mathrm{Re}(w) = 0 \wedge \mathrm{Im}(w) \le -M\}$. -/
theorem borelRealDomain_subset_of_bounded_below {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hreal : IsRealOnRealLocus f) {M : ℝ}
    (hM : ∀ x : EuclideanSpace ℝ (Fin d), M ≤ (f (realToComplex d x)).re) :
    borelRealDomain f ⊆ {w : ℂ | w.re = 0 ∧ w.im ≤ -M} := by
  rintro w ⟨z, ⟨x, rfl⟩, rfl⟩
  exact ⟨by simp [hreal x], by simp [neg_le_neg (hM x)]⟩

/-- Borel green-region confinement for bounded-below phases: if $f$ is entire, real-valued on
$\mathbb{R}^d$, and bounded below by $M$ on $\mathbb{R}^d$, then every point $z_j$ whose steepest
ascent manifold $\mathcal{K}_j(0)$ intersects $\mathbb{R}^d$ satisfies
$\mathrm{Im}(t(z_j)) \le -M$ and either lies on $\mathbb{R}^d$ or strictly in the right half-plane
$\mathrm{Re}(t(z_j)) > 0$. -/
theorem borelGreenRegion_of_bounded_below {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hf : Differentiable ℂ f) (hreal : IsRealOnRealLocus f) {M : ℝ}
    (hM : ∀ x : EuclideanSpace ℝ (Fin d), M ≤ (f (realToComplex d x)).re)
    {z_j : EuclideanSpace ℂ (Fin d)}
    (hinter : (steepestAscentManifold f 0 z_j ∩ realLocus d).Nonempty) :
    (borelValue f z_j).im ≤ -M ∧ (z_j ∈ realLocus d ∨ 0 < (borelValue f z_j).re) := by
  refine ⟨?_, ?_⟩
  · rcases hinter with ⟨z₀, hz_asc, ⟨x, rfl⟩⟩
    have hH := rotatedActionIm_eq_of_mem_steepestAscent hf hz_asc
    rw [rotatedActionIm_zero, rotatedActionIm_zero] at hH
    rw [borelValue_im, ← hH]
    exact neg_le_neg (hM x)
  · by_cases hz : z_j ∈ realLocus d
    · exact Or.inl hz
    · refine Or.inr ?_
      have hlt := actionRe_lt_zero_of_complex_ascent_inter_realLocus hf hreal hz hinter
      rw [borelValue_re_eq_neg_actionRe]
      linarith

/-- Any point $z_j$ lying strictly to the left of the imaginary axis in the Borel plane
($\mathrm{Re}(t(z_j)) < 0$) has empty steepest-ascent intersection with $\mathbb{R}^d$ at
$\theta = 0$. -/
theorem ascent_inter_realLocus_eq_empty_of_borelValue_re_neg {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f) (hreal : IsRealOnRealLocus f)
    {z_j : EuclideanSpace ℂ (Fin d)} (hre : (borelValue f z_j).re < 0) :
    steepestAscentManifold f 0 z_j ∩ realLocus d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z₀ hz₀
  have hle := actionRe_le_zero_of_ascent_inter_realLocus hf hreal ⟨z₀, hz₀⟩
  rw [borelValue_re_eq_neg_actionRe] at hre
  linarith

/-- For a phase bounded below by $M$ on $\mathbb{R}^d$, any point $z_j$ whose Borel image lies
strictly above $-i M$ ($\mathrm{Im}(t(z_j)) > -M$) has empty steepest-ascent intersection with
$\mathbb{R}^d$ at $\theta = 0$. -/
theorem ascent_inter_realLocus_eq_empty_of_borelValue_im_gt {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f) (hreal : IsRealOnRealLocus f)
    {M : ℝ} (hM : ∀ x : EuclideanSpace ℝ (Fin d), M ≤ (f (realToComplex d x)).re)
    {z_j : EuclideanSpace ℂ (Fin d)} (him : -M < (borelValue f z_j).im) :
    steepestAscentManifold f 0 z_j ∩ realLocus d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z₀ hz₀
  have hle := (borelGreenRegion_of_bounded_below hf hreal hM ⟨z₀, hz₀⟩).1
  linarith

/-! ### 4. Euclidean $\theta = \pi / 2$ Schwarz-Reflection Flow Invariance -/

/-- Under Schwarz reflection symmetry $f(\overline{z}) = \overline{f(z)}$, the Euclidean real
exponent $h_{\pi / 2}(z) = -\mathrm{Re}(f(z))$ is invariant under `conjSpace d`. -/
theorem rotatedActionRe_pi_div_two_conjSpace {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hS : IsSchwarzSymmetric f) (z : EuclideanSpace ℂ (Fin d)) :
    rotatedActionRe f (Real.pi / 2) (conjSpace d z) = rotatedActionRe f (Real.pi / 2) z := by
  rw [rotatedActionRe_pi_div_two, rotatedActionRe_pi_div_two, hS z, Complex.conj_re]

/-- Under Schwarz reflection symmetry, the Euclidean gradient $\nabla h_{\pi / 2}$ is equivariant
with respect to coordinatewise complex conjugation `conjSpace d`. -/
theorem gradient_rotatedActionRe_pi_div_two_conjSpace {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hS : IsSchwarzSymmetric f) (z : EuclideanSpace ℂ (Fin d)) :
    gradient (rotatedActionRe f (Real.pi / 2)) (conjSpace d z) =
      conjSpace d (gradient (rotatedActionRe f (Real.pi / 2)) z) := by
  have hcomp : rotatedActionRe f (Real.pi / 2) ∘ conjSpace d = rotatedActionRe f (Real.pi / 2) :=
    funext (rotatedActionRe_pi_div_two_conjSpace hS)
  have h := TauCeti.gradient_comp_linearIsometryEquiv_right (conjSpace d)
    (rotatedActionRe f (Real.pi / 2)) z
  rw [hcomp, conjSpace_symm] at h
  simpa only [conjSpace_conjSpace] using (congrArg (conjSpace d) h).symm

private lemma isIntegralCurveOn_conjSpace_pi_div_two {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hS : IsSchwarzSymmetric f) {γ : ℝ → EuclideanSpace ℂ (Fin d)} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) s) :
    IsIntegralCurveOn (fun t ↦ conjSpace d (γ t))
      (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) s := by
  intro t ht
  have hlin : HasFDerivAt (conjSpace d) (conjSpace d).toLinearIsometry.toContinuousLinearMap
      (γ t) := (conjSpace d).toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  refine (hlin.comp_hasDerivWithinAt t (hγ t ht)).congr_deriv ?_
  change conjSpace d (-gradient (rotatedActionRe f (Real.pi / 2)) (γ t)) =
    -gradient (rotatedActionRe f (Real.pi / 2)) (conjSpace d (γ t))
  rw [map_neg, gradient_rotatedActionRe_pi_div_two_conjSpace hS]

private lemma lipschitzOnWith_of_contDiff_on_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {K_set : Set E}
    (hK : IsCompact K_set) :
    ∃ L, LipschitzOnWith L v K_set :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x _ ↦
    let ⟨L, u, hu, hL⟩ := hv.locallyLipschitz x
    ⟨L, u, nhdsWithin_le_nhds hu, hL⟩

/-- Forward $\mathbb{R}^d$-invariance of the Euclidean downward flow at $\theta = \pi / 2$: if
`rotatedActionRe f (Real.pi / 2)` is $C^2$ and $f$ is Schwarz-symmetric, every downward trajectory
starting on `realLocus d` at $t = 0$ remains in `realLocus d` for all $t \ge 0$. -/
theorem mem_realLocus_along_flow_pi_div_two_Ici {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2))) (hS : IsSchwarzSymmetric f)
    {γ : ℝ → EuclideanSpace ℂ (Fin d)}
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) (Ici 0))
    (h0 : γ 0 ∈ realLocus d) {T : ℝ} (hT : 0 ≤ T) :
    γ T ∈ realLocus d := by
  let v : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z
  have hv : ContDiff ℝ 1 v := (hC2.gradient_right (m := 1) le_rfl).neg
  let γ_bar : ℝ → EuclideanSpace ℂ (Fin d) := fun t ↦ conjSpace d (γ t)
  have hγ_bar : IsIntegralCurveOn γ_bar (fun _ z ↦ v z) (Ici 0) :=
    isIntegralCurveOn_conjSpace_pi_div_two hS hγ
  have hcont : ContinuousOn γ (Icc 0 T) := (hγ.mono Icc_subset_Ici_self).continuousOn
  have hcont_bar : ContinuousOn γ_bar (Icc 0 T) := (hγ_bar.mono Icc_subset_Ici_self).continuousOn
  let S : Set (EuclideanSpace ℂ (Fin d)) := γ '' Icc 0 T ∪ γ_bar '' Icc 0 T
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hcont).union
      (isCompact_Icc.image_of_continuousOn hcont_bar)
  obtain ⟨L, hL⟩ := lipschitzOnWith_of_contDiff_on_compact hv hS_comp
  have heq : EqOn γ_bar γ (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ v z) (s := fun _ ↦ S)
      (fun _ _ ↦ hL) hcont_bar
      (fun t ht ↦ (hγ_bar t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun t ht ↦ Or.inr (mem_image_of_mem γ_bar (Ico_subset_Icc_self ht)))
      hcont
      (fun t ht ↦ (hγ t ht.1).mono (Ici_subset_Ici.mpr ht.1))
      (fun t ht ↦ Or.inl (mem_image_of_mem γ (Ico_subset_Icc_self ht)))
      (conjSpace_eq_self_iff_mem_realLocus.mpr h0)
  exact conjSpace_eq_self_iff_mem_realLocus.mp (heq ⟨hT, le_rfl⟩)

/-- Backward $\mathbb{R}^d$-invariance of the Euclidean downward flow at $\theta = \pi / 2$: if
`rotatedActionRe f (Real.pi / 2)` is $C^2$ and $f$ is Schwarz-symmetric, every downward trajectory
on $(-\infty, 0]$ passing through `realLocus d` at $t = 0$ remains in `realLocus d` for all
$t \le 0$. -/
theorem mem_realLocus_along_flow_pi_div_two_Iic {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2))) (hS : IsSchwarzSymmetric f)
    {γ : ℝ → EuclideanSpace ℂ (Fin d)}
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) (Iic 0))
    (h0 : γ 0 ∈ realLocus d) {T : ℝ} (hT : T ≤ 0) :
    γ T ∈ realLocus d := by
  let v : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z
  have hv : ContDiff ℝ 1 v := (hC2.gradient_right (m := 1) le_rfl).neg
  let γ_bar : ℝ → EuclideanSpace ℂ (Fin d) := fun t ↦ conjSpace d (γ t)
  have hγ_bar : IsIntegralCurveOn γ_bar (fun _ z ↦ v z) (Iic 0) :=
    isIntegralCurveOn_conjSpace_pi_div_two hS hγ
  have hcont : ContinuousOn γ (Icc T 0) := (hγ.mono Icc_subset_Iic_self).continuousOn
  have hcont_bar : ContinuousOn γ_bar (Icc T 0) := (hγ_bar.mono Icc_subset_Iic_self).continuousOn
  let S : Set (EuclideanSpace ℂ (Fin d)) := γ '' Icc T 0 ∪ γ_bar '' Icc T 0
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hcont).union
      (isCompact_Icc.image_of_continuousOn hcont_bar)
  obtain ⟨L, hL⟩ := lipschitzOnWith_of_contDiff_on_compact hv hS_comp
  have heq : EqOn γ_bar γ (Icc T 0) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ z ↦ v z) (s := fun _ ↦ S)
      (fun _ _ ↦ hL) hcont_bar
      (fun t ht ↦ (hγ_bar t ht.2).mono (Iic_subset_Iic.mpr ht.2))
      (fun t ht ↦ Or.inr (mem_image_of_mem γ_bar (Ioc_subset_Icc_self ht)))
      hcont
      (fun t ht ↦ (hγ t ht.2).mono (Iic_subset_Iic.mpr ht.2))
      (fun t ht ↦ Or.inl (mem_image_of_mem γ (Ioc_subset_Icc_self ht)))
      (conjSpace_eq_self_iff_mem_realLocus.mpr h0)
  exact conjSpace_eq_self_iff_mem_realLocus.mp (heq ⟨le_rfl, hT⟩)

/-- Euclidean irrelevance of non-real points on dual thimbles: at $\theta = \pi / 2$, if
`rotatedActionRe f (Real.pi / 2)` is $C^2$, $f$ is Schwarz-symmetric, and $z_j \notin \mathbb{R}^d$,
then the steepest ascent manifold $\mathcal{K}_j(\pi / 2)$ does not intersect `realLocus d`. -/
theorem steepestAscent_pi_div_two_inter_realLocus_eq_empty {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)))
    (hS : IsSchwarzSymmetric f) {z_j : EuclideanSpace ℂ (Fin d)} (hz_j : z_j ∉ realLocus d) :
    steepestAscentManifold f (Real.pi / 2) z_j ∩ realLocus d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro z₀ ⟨⟨γ, hγ, rfl, hlim⟩, hz₀⟩
  apply hz_j
  refine (isClosed_realLocus d).mem_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mem_realLocus_along_flow_pi_div_two_Ici hC2 hS hγ hz₀ ht

/-- Euclidean irrelevance of non-real points on Lefschetz thimbles: at $\theta = \pi / 2$, if
`rotatedActionRe f (Real.pi / 2)` is $C^2$, $f$ is Schwarz-symmetric, and $z_j \notin \mathbb{R}^d$,
then the steepest descent manifold $\mathcal{J}_j(\pi / 2)$ does not intersect `realLocus d`. -/
theorem steepestDescent_pi_div_two_inter_realLocus_eq_empty {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)))
    (hS : IsSchwarzSymmetric f) {z_j : EuclideanSpace ℂ (Fin d)} (hz_j : z_j ∉ realLocus d) :
    steepestDescentManifold f (Real.pi / 2) z_j ∩ realLocus d = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro z₀ ⟨⟨γ, hγ, rfl, hlim⟩, hz₀⟩
  apply hz_j
  refine (isClosed_realLocus d).mem_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  exact mem_realLocus_along_flow_pi_div_two_Iic hC2 hS hγ hz₀ ht

/-- Euclidean singleton dual-thimble intersection at a strict real local minimum: if $f$ is entire,
Schwarz-symmetric, `rotatedActionRe f (π/2)` is $C^2$, and $z_j \in \mathbb{R}^d$ is a critical
point that strictly minimizes $\mathrm{Re}(f)$ locally on $\mathbb{R}^d$, then
$\mathcal{K}_j(\pi / 2) \cap \mathbb{R}^d = \{z_j\}$. -/
theorem steepestAscent_pi_div_two_inter_realLocus_of_strictLocalMin {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f)
    (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2))) (hS : IsSchwarzSymmetric f)
    {z_j : EuclideanSpace ℂ (Fin d)} (hz_real : z_j ∈ realLocus d)
    (hcrit : IsHolomorphicCriticalPoint f z_j) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin d), realToComplex d x ∈ Metric.ball z_j δ →
      realToComplex d x ≠ z_j → (f z_j).re < (f (realToComplex d x)).re) :
    steepestAscentManifold f (Real.pi / 2) z_j ∩ realLocus d = {z_j} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨mem_steepestAscent_self hcrit (Real.pi / 2), hz_real⟩)
  rintro z ⟨⟨γ, hγ, rfl, hlim⟩, hz₀⟩
  rw [Set.mem_singleton_iff]
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds z_j hδ))
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  have hT_ball : γ T ∈ Metric.ball z_j δ := hT₀ T (le_max_right 0 T₀)
  have hT_real : γ T ∈ realLocus d :=
    mem_realLocus_along_flow_pi_div_two_Ici hC2 hS hγ hz₀ hT_nonneg
  have hanti := hγ.antitoneOn_comp_neg_gradient (convex_Ici 0) fun t _ ↦
    differentiableAt_real_rotatedActionRe (hf (γ t)) (Real.pi / 2)
  have hre_ge : rotatedActionRe f (Real.pi / 2) z_j ≤ rotatedActionRe f (Real.pi / 2) (γ T) := by
    refine le_of_tendsto (((continuous_rotatedActionRe hf (Real.pi / 2)).tendsto z_j).comp hlim) ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hanti hT_nonneg (hT_nonneg.trans ht) ht
  rw [rotatedActionRe_pi_div_two, rotatedActionRe_pi_div_two, neg_le_neg_iff] at hre_ge
  rcases mem_realLocus_iff.mp hT_real with ⟨xT, hxT⟩
  have hγT_eq : γ T = z_j := by
    by_contra hne
    exact absurd hre_ge (not_le.mpr (hmin xT (hxT.symm ▸ hT_ball) (hxT.symm ▸ hne) |>.trans_eq
      (congrArg (fun p ↦ (f p).re) hxT)))
  let v : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun p ↦ -gradient (rotatedActionRe f (Real.pi / 2)) p
  have hv : ContDiff ℝ 1 v := (hC2.gradient_right (m := 1) le_rfl).neg
  have hvz : v z_j = 0 := by
    dsimp only [v]
    rw [(isHolomorphicCriticalPoint_iff_gradient_rotatedActionRe_eq_zero (hf z_j)
      (Real.pi / 2)).mp hcrit, neg_zero]
  have hcont_γ : ContinuousOn γ (Icc 0 T) := (hγ.mono Icc_subset_Ici_self).continuousOn
  have hcont_c : ContinuousOn (fun _ : ℝ ↦ z_j) (Icc 0 T) := continuousOn_const
  let S : Set (EuclideanSpace ℂ (Fin d)) := γ '' Icc 0 T ∪ {z_j}
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hcont_γ).union isCompact_singleton
  obtain ⟨L, hL⟩ := lipschitzOnWith_of_contDiff_on_compact hv hS_comp
  have heq : EqOn γ (fun _ ↦ z_j) (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ p ↦ v p) (s := fun _ ↦ S)
      (fun _ _ ↦ hL) hcont_γ
      (fun t ht ↦ ((hγ t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).hasDerivWithinAt)
      (fun t ht ↦ Or.inl (mem_image_of_mem γ (Ioc_subset_Icc_self ht)))
      hcont_c (fun t _ ↦ by rw [hvz]; exact (hasDerivAt_const t z_j).hasDerivWithinAt)
      (fun _ _ ↦ Or.inr (Set.mem_singleton z_j)) hγT_eq
  exact heq ⟨le_rfl, hT_nonneg⟩

/-- Euclidean singleton dual-thimble intersection at a strict global real minimum. -/
theorem steepestAscent_pi_div_two_inter_realLocus_of_strictMin {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hf : Differentiable ℂ f)
    (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2))) (hS : IsSchwarzSymmetric f)
    {z_j : EuclideanSpace ℂ (Fin d)} (hz_real : z_j ∈ realLocus d)
    (hcrit : IsHolomorphicCriticalPoint f z_j)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin d), realToComplex d x ≠ z_j →
      (f z_j).re < (f (realToComplex d x)).re) :
    steepestAscentManifold f (Real.pi / 2) z_j ∩ realLocus d = {z_j} :=
  steepestAscent_pi_div_two_inter_realLocus_of_strictLocalMin hf hC2 hS hz_real hcrit
    one_pos (fun x _ hx ↦ hmin x hx)

private def coordCLM2 (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

private lemma coordCLM2_apply (i : Fin 2) (z : EuclideanSpace ℂ (Fin 2)) :
    coordCLM2 i z = z i := rfl

private lemma contDiff_coord2 (i : Fin 2) :
    ContDiff ℂ 2 (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i) :=
  (coordCLM2 i).contDiff

/-- Concrete non-trivial flow trajectory witness for `IsSchwarzSymmetric` and
`mem_realLocus_along_flow_pi_div_two_Ici` on $d = 2$ with $f(z) = -(z_0^2 + z_1^2) / 2$. -/
theorem mem_realLocus_along_flow_pi_div_two_Ici_witness :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ -(((z 0) ^ 2 + (z 1) ^ 2) / 2)
    let γ : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ Real.exp (-t) • complexBasisVec 2 0
    ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)) ∧
      IsSchwarzSymmetric f ∧
      IsIntegralCurveOn γ
        (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) (Ici 0) ∧
      γ 0 ∈ realLocus 2 ∧
      γ 1 ≠ γ 0 ∧
      ∀ T : ℝ, 0 ≤ T → γ T ∈ realLocus 2 := by
  intro f γ
  have hC2c : ContDiff ℂ 2 f :=
    ((((contDiff_coord2 0).pow 2).add ((contDiff_coord2 1).pow 2)).div_const 2).neg
  have hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)) :=
    contDiff_real_rotatedActionRe hC2c (Real.pi / 2)
  have hS : IsSchwarzSymmetric f := fun z ↦ by
    simp only [f, conjSpace_apply, map_neg, map_div₀, map_add, map_pow, map_ofNat]
  have hfderiv : ∀ z : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt f (-((z 0) • coordCLM2 0 + (z 1) • coordCLM2 1)) z := fun z ↦ by
    have h0 := (coordCLM2 0).hasFDerivAt (x := z)
    have h1 := (coordCLM2 1).hasFDerivAt (x := z)
    have hsq := ((h0.pow 2).add (h1.pow 2)).const_mul (-(1 / 2 : ℂ))
    refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [f, coordCLM2_apply, Pi.add_apply]; ring)).congr_fderiv ?_
    ext w
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, coordCLM2_apply]
    ring
  have hgrad : ∀ t : ℝ,
      gradient (rotatedActionRe f (Real.pi / 2)) (γ t) = γ t := fun t ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hfAt : DifferentiableAt ℂ f (γ t) := (hfderiv (γ t)).differentiableAt
    rw [inner_gradient_rotatedActionRe_eq hfAt (Real.pi / 2) v, (hfderiv (γ t)).fderiv]
    have hpf : phaseFactor (Real.pi / 2) = -1 := by
      dsimp only [phaseFactor]
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
    rw [hpf]
    set r : ℝ := Real.exp (-t)
    have hγ0 : (γ t) 0 = (r : ℂ) := by simp [γ, r]
    have hγ1 : (γ t) 1 = 0 := by simp [γ]
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, coordCLM2_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Complex.inner, hγ0, hγ1]
    simp [Complex.mul_re]
    ring
  have hγ : IsIntegralCurveOn γ
      (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) (Ici 0) := by
    intro t _
    change HasDerivWithinAt γ (-gradient (rotatedActionRe f (Real.pi / 2)) (γ t)) (Ici 0) t
    rw [hgrad t]
    have hscalar : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hγd : HasDerivAt γ (-γ t) t := by
      simpa [γ, neg_smul] using hscalar.smul_const (complexBasisVec 2 0)
    exact hγd.hasDerivWithinAt
  have h0 : γ 0 ∈ realLocus 2 := by
    rw [mem_realLocus_iff_im_eq_zero]
    intro i; fin_cases i <;> simp [γ]
  have hne : γ 1 ≠ γ 0 := by
    intro h
    have h0' := congrArg (fun p : EuclideanSpace ℂ (Fin 2) ↦ (p 0).re) h
    simp only [γ, PiLp.smul_apply, complexBasisVec_apply, Fin.isValue, ↓reduceIte,
      Complex.real_smul, Complex.ofReal_re, mul_one, neg_zero, Real.exp_zero] at h0'
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne h0'
  exact ⟨hC2, hS, hγ, h0, hne,
    fun T hT ↦ mem_realLocus_along_flow_pi_div_two_Ici hC2 hS hγ h0 hT⟩

/-- Unconditional non-degenerate 2D witness for `IsSchwarzSymmetric`,
`steepestAscent_pi_div_two_inter_realLocus_eq_empty`, and
`steepestDescent_pi_div_two_inter_realLocus_eq_empty` on the cubic phase
$f(z) = z_0^3 + z_1^3 + z_0 z_1 + z_0 + z_1$ at $z_j = (i, i) \notin \mathbb{R}^2$. -/
theorem schwarzSymmetric_steepestAscent_pi_div_two_witness :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ :=
      fun z ↦ (z 0) ^ 3 + (z 1) ^ 3 + z 0 * z 1 + z 0 + z 1
    let z_j : EuclideanSpace ℂ (Fin 2) := toLp 2 ![Complex.I, Complex.I]
    ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)) ∧
      IsSchwarzSymmetric f ∧
      z_j ∉ realLocus 2 ∧
      steepestAscentManifold f (Real.pi / 2) z_j ∩ realLocus 2 = ∅ ∧
      steepestDescentManifold f (Real.pi / 2) z_j ∩ realLocus 2 = ∅ := by
  intro f z_j
  have hC2c : ContDiff ℂ 2 f :=
    ((((((contDiff_coord2 0).pow 3).add ((contDiff_coord2 1).pow 3)).add
      ((contDiff_coord2 0).mul (contDiff_coord2 1))).add (contDiff_coord2 0)).add
      (contDiff_coord2 1))
  have hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)) :=
    contDiff_real_rotatedActionRe hC2c (Real.pi / 2)
  have hS : IsSchwarzSymmetric f := fun z ↦ by
    simp only [f, conjSpace_apply, map_add, map_mul, map_pow]
  have hz_j : z_j ∉ realLocus 2 := by
    rw [mem_realLocus_iff_im_eq_zero]
    push Not
    exact ⟨0, by simp [z_j]⟩
  exact ⟨hC2, hS, hz_j,
    steepestAscent_pi_div_two_inter_realLocus_eq_empty hC2 hS hz_j,
    steepestDescent_pi_div_two_inter_realLocus_eq_empty hC2 hS hz_j⟩

/-! ### 5. Exact 1D and 2D Complex Gaussian Saddle-Point Integrals -/

private lemma integral_euclideanSpace_fin_one (g : ℝ → ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin 1), g (x 0)) = ∫ u : ℝ, g u := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.measurePreserving_funUnique volume (Fin 1))
  exact he.integral_comp' g

private lemma integral_euclideanSpace_fin_two (g : ℝ × ℝ → ℂ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), g (x 0, x 1)) = ∫ u : ℝ × ℝ, g u := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.measurePreserving_finTwoArrow volume)
  exact he.integral_comp' g

private lemma cpow_half_re_pos_and_sq {A : ℂ} (hA : 0 < A.re) :
    0 < (A ^ (1 / 2 : ℂ)).re ∧ A ^ (1 / 2 : ℂ) ≠ 0 ∧ (A ^ (1 / 2 : ℂ)) ^ 2 = A := by
  have h := Asymptotics.complex_sqrt_mul_schur2D (a := A) (b := 0) (c := 1) hA (by simp [hA])
  have hs : Asymptotics.schur2D A 0 1 ^ (1 / 2 : ℂ) = 1 := by
    rw [Asymptotics.schur2D_zero_mid, Complex.one_cpow]
  have hd : Asymptotics.det2D A 0 1 = A := by simp [Asymptotics.det2D_zero_mid]
  rcases h with ⟨hre, hne, hsq, _⟩
  rw [hs, mul_one] at hre hne hsq
  rw [hd] at hsq
  exact ⟨hre, hne, hsq⟩

private lemma prefactor_mul_gaussian_1D {k : ℝ} (hk : 0 < k) {H : ℂ} (hH : 0 < H.im) :
    oscillatoryPrefactor 1 k *
        ((Real.pi : ℂ) / -((1 / 2 : ℂ) * Complex.I * (k : ℂ) * H)) ^ (1 / 2 : ℂ) =
      1 / H ^ (1 / 2 : ℂ) := by
  let A : ℂ := -Complex.I * H
  have hA_re : 0 < A.re := by simp [A, hH]
  obtain ⟨hs_re, hs_ne, hs_sq⟩ := cpow_half_re_pos_and_sq hA_re
  set s : ℂ := A ^ (1 / 2 : ℂ)
  have hr2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let ζ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  let ζc : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
  have hζ_sq : ζ ^ 2 = Complex.I := by
    dsimp only [ζ]
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 : ℂ) / 2 * hI2
  have hζc_sq : ζc ^ 2 = -Complex.I := by
    dsimp only [ζc]
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt two_pos.le]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 : ℂ) / 2 * hI2
  have hζ_mul : ζ * ζc = 1 := by
    dsimp only [ζ, ζc]
    rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt two_pos.le]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(1 : ℂ) / 2 * hI2
  have hk2p_pos : 0 < k / (2 * Real.pi) := div_pos hk Real.two_pi_pos
  have hp2k_pos : 0 < 2 * Real.pi / k := div_pos Real.two_pi_pos hk
  have hu_eq : oscillatoryPrefactor 1 k = ↑(Real.sqrt (k / (2 * Real.pi))) * ζc := by
    rw [oscillatoryPrefactor_def, Nat.cast_one]
    symm
    apply Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos
    · rw [mul_pow, hζc_sq, ← Complex.ofReal_pow, Real.sq_sqrt hk2p_pos.le]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi_ne, Complex.I_ne_zero]
      simp
    · have hpos : 0 < Real.sqrt (k / (2 * Real.pi)) / Real.sqrt 2 :=
        div_pos (Real.sqrt_pos.mpr hk2p_pos) hr2_pos
      simpa [ζc, Complex.div_ofReal_re, Complex.re_ofReal_mul] using hpos
  have hv_eq : ((Real.pi : ℂ) / -((1 / 2 : ℂ) * Complex.I * (k : ℂ) * H)) ^ (1 / 2 : ℂ) =
      ↑(Real.sqrt (2 * Real.pi / k)) / s := by
    symm
    apply Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos
    · rw [div_pow, hs_sq, ← Complex.ofReal_pow, Real.sq_sqrt hp2k_pos.le]
      dsimp only [A]
      have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      have hH_ne : H ≠ 0 := fun h ↦ by simp [h] at hH
      push_cast
      field_simp [hk_ne, hH_ne, Complex.I_ne_zero]
    · rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr hp2k_pos) hs_re) (Complex.normSq_pos.mpr hs_ne)
  have hH_eq : H ^ (1 / 2 : ℂ) = ζ * s := by
    symm
    apply Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos
    · rw [mul_pow, hζ_sq, hs_sq]
      dsimp only [A]
      linear_combination -H * Complex.I_sq
    · have hs_diff : 0 < s.re ^ 2 - s.im ^ 2 := by
        have hre := congrArg Complex.re hs_sq
        simpa [sq, Complex.mul_re] using hre.trans_gt hA_re
      have hsub_pos : 0 < s.re - s.im := by
        by_contra hle
        have him_ge : s.re ≤ s.im := by linarith
        nlinarith
      have hre_ζs : (ζ * s).re = (s.re - s.im) / Real.sqrt 2 := by
        dsimp only [ζ]
        rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
        simp [Complex.mul_re]
      rw [hre_ζs]
      exact div_pos hsub_pos hr2_pos
  rw [hu_eq, hv_eq, hH_eq]
  have hprod_sqrt : Real.sqrt (k / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / k) = 1 := by
    rw [← Real.sqrt_mul hk2p_pos.le,
      show k / (2 * Real.pi) * (2 * Real.pi / k) = 1 by field_simp [hk.ne', Real.two_pi_pos.ne'],
      Real.sqrt_one]
  have hζ_ne : ζ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hζ_mul; exact zero_ne_one hζ_mul
  calc
    ↑(Real.sqrt (k / (2 * Real.pi))) * ζc * (↑(Real.sqrt (2 * Real.pi / k)) / s)
      = ↑(Real.sqrt (k / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / k)) * (ζc / s) := by
        push_cast; ring
    _ = (ζ * ζc) / (ζ * s) := by
        rw [hprod_sqrt, Complex.ofReal_one, one_mul, mul_div_mul_left _ _ hζ_ne]
    _ = 1 / (ζ * s) := by rw [hζ_mul]

/-- Exact one-dimensional complex Gaussian saddle-point integral: for $k > 0$ and any saddle
$z_j \in \mathbb{C}^1$ with $\mathrm{Im}(\mathcal{H} f(z_j)_{00}) > 0$, integrating the quadratic
expansion of $f$ around $z_j$ over $\mathbb{R}^1$ with `oscillatoryPrefactor 1 k` yields
`saddleGaussianTerm f z_j k`. -/
theorem oscillatoryGaussianIntegral_dim_one (f : EuclideanSpace ℂ (Fin 1) → ℂ)
    (z_j : EuclideanSpace ℂ (Fin 1)) {k : ℝ} (hk : 0 < k)
    (hH : 0 < (complexHessian f z_j 0 0).im) :
    oscillatoryPrefactor 1 k *
        (∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp (Complex.I * (k : ℂ) *
            (f z_j + (1 / 2 : ℂ) * complexHessian f z_j 0 0 * ((x 0 : ℂ) - z_j 0) ^ 2))) =
      saddleGaussianTerm f z_j k := by
  set H : ℂ := complexHessian f z_j 0 0
  let b : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.I * (k : ℂ) * H
  let c : ℂ := -(Complex.I * (k : ℂ) * H * z_j 0)
  let d₀ : ℂ :=
    Complex.I * (k : ℂ) * f z_j + ((1 / 2 : ℝ) : ℂ) * Complex.I * (k : ℂ) * H * z_j 0 ^ 2
  have hb_re : b.re < 0 := by
    have hre : b.re = -(k / 2) * H.im := by
      dsimp only [b]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre]
    nlinarith
  have hrewrite : ∀ u : ℝ,
      Complex.I * (k : ℂ) * (f z_j + (1 / 2 : ℂ) * H * ((u : ℂ) - z_j 0) ^ 2) =
        b * (u : ℂ) ^ 2 + c * (u : ℂ) + d₀ := fun u ↦ by
    dsimp only [b, c, d₀]
    push_cast
    ring
  rw [integral_euclideanSpace_fin_one fun u ↦
      Complex.exp (Complex.I * (k : ℂ) * (f z_j + (1 / 2 : ℂ) * H * ((u : ℂ) - z_j 0) ^ 2))]
  simp_rw [hrewrite]
  rw [integral_cexp_quadratic hb_re c d₀, ← mul_assoc]
  have hb_def : b = (1 / 2 : ℂ) * Complex.I * (k : ℂ) * H := by dsimp only [b]; push_cast; ring
  rw [hb_def, prefactor_mul_gaussian_1D hk hH]
  have hH_ne : H ≠ 0 := fun h ↦ by simp [h] at hH
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hexp_arg : d₀ - c ^ 2 / (4 * ((1 / 2 : ℂ) * Complex.I * (k : ℂ) * H)) =
      Complex.I * (k : ℂ) * f z_j := by
    dsimp only [c, d₀]
    push_cast
    field_simp [hk_ne, hH_ne, Complex.I_ne_zero]
    ring
  rw [hexp_arg, saddleGaussianTerm_def, Matrix.det_fin_one, one_div_mul_eq_div]

/-- Exact two-dimensional complex Gaussian saddle-point integral in `det2D` form: for $k > 0$ and a
symmetric complex Hessian $\mathcal{H} f(z_j)$ whose imaginary part is positive definite, the
normalized 2D Gaussian integral around $z_j$ evaluates to
$\exp(i k f(z_j)) / (i w / k)$, where
$w = \mathrm{det2D}(-i k H_{00}, -i k H_{01}, -i k H_{11})^{1/2}$ satisfies
$(i w / k)^2 = \det \mathcal{H} f(z_j)$. -/
theorem oscillatoryGaussianIntegral_dim_two_det2D (f : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z_j : EuclideanSpace ℂ (Fin 2)) {k : ℝ} (hk : 0 < k)
    (hsym : complexHessian f z_j 1 0 = complexHessian f z_j 0 1)
    (hH₀ : 0 < (complexHessian f z_j 0 0).im)
    (hdet : 0 < (complexHessian f z_j 0 0).im * (complexHessian f z_j 1 1).im -
      (complexHessian f z_j 0 1).im ^ 2) :
    let H := complexHessian f z_j
    let w := (Asymptotics.det2D (-Complex.I * (k : ℂ) * H 0 0)
      (-Complex.I * (k : ℂ) * H 0 1) (-Complex.I * (k : ℂ) * H 1 1)) ^ (1 / 2 : ℂ)
    (Complex.I * (w / (k : ℂ))) ^ 2 = H.det ∧
      oscillatoryPrefactor 2 k *
        (∫ u : EuclideanSpace ℝ (Fin 2),
          Complex.exp (Complex.I * (k : ℂ) *
            (f z_j + (1 / 2 : ℂ) * ∑ p : Fin 2, ∑ q : Fin 2,
              (u p : ℂ) * H p q * (u q : ℂ)))) =
      Complex.exp (Complex.I * (k : ℂ) * f z_j) / (Complex.I * (w / (k : ℂ))) := by
  intro H w
  have hsymH : H 1 0 = H 0 1 := hsym
  let a : ℂ := -Complex.I * (k : ℂ) * H 0 0
  let b : ℂ := -Complex.I * (k : ℂ) * H 0 1
  let c : ℂ := -Complex.I * (k : ℂ) * H 1 1
  have ha_re : a.re = k * (H 0 0).im := by simp [a, Complex.mul_re, Complex.mul_im]
  have hb_re : b.re = k * (H 0 1).im := by simp [b, Complex.mul_re, Complex.mul_im]
  have hc_re : c.re = k * (H 1 1).im := by simp [c, Complex.mul_re, Complex.mul_im]
  have ha_pos : 0 < a.re := by rw [ha_re]; exact mul_pos hk hH₀
  have hdet_pos : 0 < a.re * c.re - b.re ^ 2 := by
    rw [ha_re, hb_re, hc_re]
    nlinarith [mul_pos (sq_pos_of_pos hk) hdet]
  obtain ⟨_, hw_ne_aux, hw_sq, hw_eq⟩ := Asymptotics.complex_sqrt_mul_schur2D ha_pos hdet_pos
  have hw_def : (Asymptotics.det2D a b c) ^ (1 / 2 : ℂ) = w := rfl
  have hw_ne : w ≠ 0 := by rw [← hw_def, ← hw_eq]; exact hw_ne_aux
  have hw_sq' : w ^ 2 = Asymptotics.det2D a b c := by
    rw [← hw_def, ← hw_eq, hw_sq]
  have hdet_H : H.det = H 0 0 * H 1 1 - H 0 1 * H 0 1 := by
    rw [Matrix.det_fin_two]
    congr 2
  have hdet2D : Asymptotics.det2D a b c = -(k : ℂ) ^ 2 * H.det := by
    rw [Asymptotics.det2D_def, hdet_H]
    dsimp only [a, b, c]
    linear_combination (k : ℂ) ^ 2 * (H 0 0 * H 1 1 - H 0 1 * H 0 1) * Complex.I_sq
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq_H : (Complex.I * (w / (k : ℂ))) ^ 2 = H.det := by
    rw [mul_pow, div_pow, Complex.I_sq, hw_sq', hdet2D]
    field_simp [hk_ne]
  refine ⟨hsq_H, ?_⟩
  have hsum : ∀ u₀ u₁ : ℝ,
      Complex.I * (k : ℂ) * (f z_j + (1 / 2 : ℂ) *
          ((u₀ : ℂ) * H 0 0 * (u₀ : ℂ) + (u₀ : ℂ) * H 0 1 * (u₁ : ℂ) +
           ((u₁ : ℂ) * H 1 0 * (u₀ : ℂ) + (u₁ : ℂ) * H 1 1 * (u₁ : ℂ)))) =
        Complex.I * (k : ℂ) * f z_j +
          (-(1 / 2 : ℂ) * (a * (u₀ : ℂ) ^ 2 + 2 * b * (u₀ : ℂ) * (u₁ : ℂ) + c * (u₁ : ℂ) ^ 2)) := by
    intro u₀ u₁
    rw [hsymH]
    dsimp only [a, b, c]
    ring
  have hint_eq :
      (∫ u : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (k : ℂ) *
          (f z_j + (1 / 2 : ℂ) * ∑ p : Fin 2, ∑ q : Fin 2,
            (u p : ℂ) * H p q * (u q : ℂ)))) =
      Complex.exp (Complex.I * (k : ℂ) * f z_j) *
        ∫ v : ℝ × ℝ, Complex.exp (-(1 / 2 : ℂ) *
          (a * (v.1 : ℂ) ^ 2 + 2 * b * (v.1 : ℂ) * (v.2 : ℂ) + c * (v.2 : ℂ) ^ 2)) := by
    simp_rw [Fin.sum_univ_two]
    rw [integral_euclideanSpace_fin_two fun v ↦
      Complex.exp (Complex.I * (k : ℂ) * (f z_j + (1 / 2 : ℂ) *
        ((v.1 : ℂ) * H 0 0 * (v.1 : ℂ) + (v.1 : ℂ) * H 0 1 * (v.2 : ℂ) +
         ((v.2 : ℂ) * H 1 0 * (v.1 : ℂ) + (v.2 : ℂ) * H 1 1 * (v.2 : ℂ)))))]
    simp_rw [hsum, Complex.exp_add]
    exact MeasureTheory.integral_const_mul _ _
  have hpref : oscillatoryPrefactor 2 k = (k : ℂ) / (2 * Real.pi * Complex.I) := by
    rw [oscillatoryPrefactor_def, Nat.cast_ofNat, div_self two_ne_zero, Complex.cpow_one]
  rw [hint_eq, Asymptotics.integral_cexp_neg_half_quad2D ha_pos hdet_pos, hw_def, hpref]
  field_simp [hk_ne, hpi_ne, Complex.I_ne_zero, hw_ne]

/-- Exact two-dimensional complex Gaussian saddle-point integral on the principal square-root
branch: when $k > 0$, $\mathcal{H} f(z_j)$ is symmetric with positive-definite imaginary part, and
$\mathrm{Im}(\det \mathcal{H} f(z_j)) \ge 0$, the normalized 2D Gaussian saddle integral equals
`saddleGaussianTerm f z_j k`. -/
theorem oscillatoryGaussianIntegral_dim_two (f : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z_j : EuclideanSpace ℂ (Fin 2)) {k : ℝ} (hk : 0 < k)
    (hsym : complexHessian f z_j 1 0 = complexHessian f z_j 0 1)
    (hH₀ : 0 < (complexHessian f z_j 0 0).im)
    (hdet : 0 < (complexHessian f z_j 0 0).im * (complexHessian f z_j 1 1).im -
      (complexHessian f z_j 0 1).im ^ 2)
    (hbranch : 0 ≤ (complexHessian f z_j).det.im) :
    oscillatoryPrefactor 2 k *
        (∫ u : EuclideanSpace ℝ (Fin 2),
          Complex.exp (Complex.I * (k : ℂ) *
            (f z_j + (1 / 2 : ℂ) * ∑ p : Fin 2, ∑ q : Fin 2,
              (u p : ℂ) * complexHessian f z_j p q * (u q : ℂ)))) =
      saddleGaussianTerm f z_j k := by
  obtain ⟨hq_sq, hint⟩ := oscillatoryGaussianIntegral_dim_two_det2D f z_j hk hsym hH₀ hdet
  set H := complexHessian f z_j
  let a : ℂ := -Complex.I * (k : ℂ) * H 0 0
  let b : ℂ := -Complex.I * (k : ℂ) * H 0 1
  let c : ℂ := -Complex.I * (k : ℂ) * H 1 1
  set w : ℂ := (Asymptotics.det2D a b c) ^ (1 / 2 : ℂ)
  rw [hint, saddleGaussianTerm_def]
  congr 1
  have ha_pos : 0 < a.re := by
    have : a.re = k * (H 0 0).im := by simp [a, Complex.mul_re, Complex.mul_im]
    rw [this]; exact mul_pos hk hH₀
  have hdet_pos : 0 < a.re * c.re - b.re ^ 2 := by
    have ha' : a.re = k * (H 0 0).im := by simp [a, Complex.mul_re, Complex.mul_im]
    have hb' : b.re = k * (H 0 1).im := by simp [b, Complex.mul_re, Complex.mul_im]
    have hc' : c.re = k * (H 1 1).im := by simp [c, Complex.mul_re, Complex.mul_im]
    rw [ha', hb', hc']
    nlinarith [mul_pos (sq_pos_of_pos hk) hdet]
  obtain ⟨hw_re_aux, _, hw_sq_aux, hw_eq_aux⟩ :=
    Asymptotics.complex_sqrt_mul_schur2D ha_pos hdet_pos
  have hw_re : 0 < w.re := by dsimp only [w]; rwa [← hw_eq_aux]
  have hdet_H : H.det = H 0 0 * H 1 1 - H 0 1 * H 0 1 := by
    rw [Matrix.det_fin_two]
    congr 2
  have hw_sq : w ^ 2 = -(k : ℂ) ^ 2 * H.det := by
    have hd : Asymptotics.det2D a b c = -(k : ℂ) ^ 2 * H.det := by
      rw [Asymptotics.det2D_def, hdet_H]
      dsimp only [a, b, c]
      linear_combination (k : ℂ) ^ 2 * (H 0 0 * H 1 1 - H 0 1 * H 0 1) * Complex.I_sq
    dsimp only [w]
    rw [← hw_eq_aux, hw_sq_aux, hd]
  have hw2_im : 2 * w.re * w.im = -k ^ 2 * H.det.im := by
    have him := congrArg Complex.im hw_sq
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im] at him
    linarith
  rcases lt_or_eq_of_le hbranch with hpos | him_zero
  · refine Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos hq_sq ?_
    have hw_im_neg : w.im < 0 := by
      nlinarith [mul_pos (sq_pos_of_pos hk) hpos]
    have hq_re : (Complex.I * (w / (k : ℂ))).re = -w.im / k := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hq_re]
    exact div_pos (neg_pos.mpr hw_im_neg) hk
  · have hw_im_zero : w.im = 0 := by nlinarith
    have hw_real : w = (w.re : ℂ) := Complex.ext rfl hw_im_zero
    let r : ℝ := w.re / k
    have hr_pos : 0 < r := div_pos hw_re hk
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hq_eq : Complex.I * (w / (k : ℂ)) = Complex.I * (r : ℂ) := by
      rw [hw_real]
      dsimp only [r]
      push_cast
      rfl
    have hD_eq : H.det = -((r ^ 2 : ℝ) : ℂ) := by
      rw [← hq_sq, hq_eq, mul_pow, Complex.I_sq]
      push_cast
      ring
    have hneg_ne : (-((r ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [neg_ne_zero, Complex.ofReal_ne_zero]
      exact (sq_pos_of_pos hr_pos).ne'
    rw [hq_eq, hD_eq, Complex.cpow_def_of_ne_zero hneg_ne]
    have hlog : Complex.log (-((r ^ 2 : ℝ) : ℂ)) * (1 / 2 : ℂ) =
        (Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num, mul_comm, Complex.re_ofReal_mul,
          Complex.log_re, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r),
          Real.log_pow]
        simp
      · rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num, mul_comm, Complex.im_ofReal_mul,
          Complex.log_im]
        have harg : (-((r ^ 2 : ℝ) : ℂ)).arg = Real.pi := by
          rw [← Complex.ofReal_neg]
          exact Complex.arg_ofReal_of_neg (neg_neg_of_pos (sq_pos_of_pos hr_pos))
        rw [harg]
        simp [Complex.mul_im]
        ring
    rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos,
      show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
    ring

/-- Unconditional non-degenerate 2D witness jointly inhabiting all hypotheses of
`oscillatoryGaussianIntegral_dim_two` for the coupled quadratic phase
$f(z) = \frac{1 + i}{2} z_0^2 + z_0 z_1 + \frac{1 + 2 i}{2} z_1^2$ at $z_j = 0$ and $k = 1$. -/
theorem oscillatoryGaussianIntegral_dim_two_witness :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦
      ((1 + Complex.I) / 2) * (z 0) ^ 2 + z 0 * z 1 + ((1 + 2 * Complex.I) / 2) * (z 1) ^ 2
    let z_j : EuclideanSpace ℂ (Fin 2) := 0
    (0 : ℝ) < 1 ∧
      complexHessian f z_j 1 0 = complexHessian f z_j 0 1 ∧
      0 < (complexHessian f z_j 0 0).im ∧
      0 < (complexHessian f z_j 0 0).im * (complexHessian f z_j 1 1).im -
        (complexHessian f z_j 0 1).im ^ 2 ∧
      0 ≤ (complexHessian f z_j).det.im ∧
      oscillatoryPrefactor 2 1 *
          (∫ u : EuclideanSpace ℝ (Fin 2),
            Complex.exp (Complex.I * (1 : ℂ) *
              (f z_j + (1 / 2 : ℂ) * ∑ p : Fin 2, ∑ q : Fin 2,
                (u p : ℂ) * complexHessian f z_j p q * (u q : ℂ)))) =
        saddleGaussianTerm f z_j 1 := by
  intro f z_j
  have hF : ∀ p : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt f
        (((1 + Complex.I) * p 0 + p 1) • coordCLM2 0 +
          (p 0 + (1 + 2 * Complex.I) * p 1) • coordCLM2 1) p := fun p ↦ by
    have h0 := (coordCLM2 0).hasFDerivAt (x := p)
    have h1 := (coordCLM2 1).hasFDerivAt (x := p)
    have h := (((h0.pow 2).const_mul ((1 + Complex.I) / 2)).add (h0.mul h1)).add
      ((h1.pow 2).const_mul ((1 + 2 * Complex.I) / 2))
    refine h.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, coordCLM2_apply]
    ring
  have hA : ∀ p : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ (1 + Complex.I) * q 0 + q 1)
        ((1 + Complex.I) • coordCLM2 0 + (1 : ℂ) • coordCLM2 1) p := fun p ↦ by
    have h0 := (coordCLM2 0).hasFDerivAt (x := p)
    have h1 := (coordCLM2 1).hasFDerivAt (x := p)
    refine ((h0.const_mul (1 + Complex.I)).add h1).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, coordCLM2_apply]
    ring
  have hB : ∀ p : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 0 + (1 + 2 * Complex.I) * q 1)
        ((1 : ℂ) • coordCLM2 0 + (1 + 2 * Complex.I) • coordCLM2 1) p := fun p ↦ by
    have h0 := (coordCLM2 0).hasFDerivAt (x := p)
    have h1 := (coordCLM2 1).hasFDerivAt (x := p)
    refine (h0.add (h1.const_mul (1 + 2 * Complex.I))).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, coordCLM2_apply]
    ring
  have hfd : fderiv ℂ f =
      ⇑((ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM2 0)) ∘
          (fun q : EuclideanSpace ℂ (Fin 2) ↦ (1 + Complex.I) * q 0 + q 1) +
        ⇑((ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM2 1)) ∘
          (fun q : EuclideanSpace ℂ (Fin 2) ↦ q 0 + (1 + 2 * Complex.I) * q 1) := by
    ext q v
    rw [(hF q).fderiv]
    rfl
  let L₀ : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM2 0)
  let L₁ : ℂ →L[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (coordCLM2 1)
  have h2 := (L₀.hasFDerivAt.comp z_j (hA z_j)).add (L₁.hasFDerivAt.comp z_j (hB z_j))
  have h00 : complexHessian f z_j 0 0 = 1 + Complex.I := by
    rw [complexHessian_apply, hfd, h2.fderiv]
    simp [L₀, L₁, coordCLM2_apply]
  have h01 : complexHessian f z_j 0 1 = 1 := by
    rw [complexHessian_apply, hfd, h2.fderiv]
    simp [L₀, L₁, coordCLM2_apply]
  have h10 : complexHessian f z_j 1 0 = 1 := by
    rw [complexHessian_apply, hfd, h2.fderiv]
    simp [L₀, L₁, coordCLM2_apply]
  have h11 : complexHessian f z_j 1 1 = 1 + 2 * Complex.I := by
    rw [complexHessian_apply, hfd, h2.fderiv]
    simp [L₀, L₁, coordCLM2_apply]
  have hk : (0 : ℝ) < 1 := one_pos
  have hsym : complexHessian f z_j 1 0 = complexHessian f z_j 0 1 := by rw [h10, h01]
  have hH₀ : 0 < (complexHessian f z_j 0 0).im := by rw [h00]; norm_num
  have hdet : 0 < (complexHessian f z_j 0 0).im * (complexHessian f z_j 1 1).im -
      (complexHessian f z_j 0 1).im ^ 2 := by
    rw [h00, h01, h11]; norm_num
  have hbranch : 0 ≤ (complexHessian f z_j).det.im := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    have hcalc : ((1 + Complex.I) * (1 + 2 * Complex.I) - 1 * 1 : ℂ) = -2 + 3 * Complex.I := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination 2 * hI2
    rw [hcalc]
    norm_num
  exact ⟨hk, hsym, hH₀, hdet, hbranch,
    oscillatoryGaussianIntegral_dim_two f z_j hk hsym hH₀ hdet hbranch⟩

end

end Papers.arxiv_2606_28271
