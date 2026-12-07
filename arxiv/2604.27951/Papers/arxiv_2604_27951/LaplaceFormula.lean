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

public import Papers.arxiv_2604_27951.BvpUniqueness

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Normalization System and Explicit Laplace Transform Formula

This module formalizes Equation (16) and Theorem 3.6 of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951v2`), determining the unique proportionality constant in Proposition 3.5
from the stationary lateral mass linear system at the origin and deriving the explicit
Cauchy-integral formulas for $\phi_\pm(x)$ both off and on the imaginary axis $i\mathbb{R}$.

## Main declarations

* `lateral_mass_system`: Equation (16) deriving the unique positive total masses
  $\phi_\pm(0) = \pm\frac{\mu_1 - \mu_2 r_\mp}{r_- - r_+}$ from the Basic Adjoint Relationship.
* `bvp_solution_constant_exists_unique`: existence and uniqueness of the proportionality constant
  relating $(\psi_+, \psi_-)$ to `canonicalBvpSolution`.
* `explicit_laplace_off_imag`, `explicit_laplace_on_imag`: Theorem 3.6 (a) and (b).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Origin Mass System and Proportionality Constant -/

section ExplicitLaplaceFormula

/-- Normalization system at the origin (Equation (16), `main.tex` lines 429--448):
evaluating the kernel functional equation at $x = 0$, dividing by $y \neq 0$ and letting
$y \to 0^-$, and evaluating at $y = 0$, dividing by $x = it \neq 0$ and letting $t \to 0$,
yields the linear system
$$r_- \phi_-(0) + r_+ \phi_+(0) = -\mu_1, \qquad \phi_-(0) + \phi_+(0) = -\mu_2,$$
with unique positive solution $\phi_\pm(0) = \pm\frac{\mu_1 - \mu_2 r_\mp}{r_- - r_+}$. -/
theorem lateral_mass_system {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    (lateralLaplacePos πPos 0).re = (mu1 - mu2 * rNeg) / (rNeg - rPos) ∧
    (lateralLaplaceNeg πNeg 0).re = -(mu1 - mu2 * rPos) / (rNeg - rPos) ∧
    0 < (lateralLaplacePos πPos 0).re ∧
    0 < (lateralLaplaceNeg πNeg 0).re := by
  let step : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ inv_pos.mpr (by positivity)
  have hstep_lim : Tendsto (fun n : ℕ ↦ (step n : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  -- Equation 1: evaluate kernel_functional_equation at x = i * step n, y = 0, divide by x, n → ∞
  have heq1 : (mu1 : ℂ) + (rPos : ℂ) * lateralLaplacePos πPos 0 +
      (rNeg : ℂ) * lateralLaplaceNeg πNeg 0 = 0 := by
    let xn : ℕ → ℂ := fun n ↦ Complex.I * (step n : ℂ)
    have hxn_re : ∀ n : ℕ, (xn n).re = 0 := fun n ↦ by simp [xn]
    have hxn_ne : ∀ n : ℕ, xn n ≠ 0 := fun n ↦
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hstep_pos n).ne')
    have hxn_lim : Tendsto xn atTop (𝓝 0) := by
      simpa [xn] using tendsto_const_nhds.mul hstep_lim
    have hseq : ∀ n : ℕ,
        ((1 / 2 : ℂ) * xn n + (mu1 : ℂ)) * bivariateLaplace πMeasure (xn n) 0 +
          (rPos : ℂ) * lateralLaplacePos πPos (xn n) +
          (rNeg : ℂ) * lateralLaplaceNeg πNeg (xn n) = 0 := by
      intro n
      have hfe := kernel_functional_equation hsupp hsuppPos hsuppNeg hbar
        (x := xn n) (y := 0) (hxn_re n) (by simp)
      rw [kernelPoly_def, boundaryPolyPos_def, boundaryPolyNeg_def] at hfe
      have hfac : xn n *
          (((1 / 2 : ℂ) * xn n + (mu1 : ℂ)) * bivariateLaplace πMeasure (xn n) 0 +
            (rPos : ℂ) * lateralLaplacePos πPos (xn n) +
            (rNeg : ℂ) * lateralLaplaceNeg πNeg (xn n)) = 0 := by
        linear_combination hfe
      exact (mul_eq_zero.mp hfac).resolve_left (hxn_ne n)
    have hbiv_lim : Tendsto (fun n : ℕ ↦ bivariateLaplace πMeasure (xn n) 0) atTop (𝓝 1) := by
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := πMeasure)
        (fun _ : ℝ × ℝ ↦ (1 : ℝ))
        (F := fun n (p : ℝ × ℝ) ↦ Complex.exp (xn n * (p.1 : ℂ) + (0 : ℂ) * (p.2 : ℂ)))
        (f := fun _ : ℝ × ℝ ↦ (1 : ℂ))
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
        (fun n ↦ by
          filter_upwards [hsupp] with p hp
          exact norm_exp_bivariate_le_one (hxn_re n) (by simp) hp)
        (Eventually.of_forall fun p ↦ by
          have h1 : Tendsto (fun n : ℕ ↦ xn n * (p.1 : ℂ) + (0 : ℂ) * (p.2 : ℂ)) atTop (𝓝 0) := by
            have hmul : Tendsto (fun n : ℕ ↦ xn n * (p.1 : ℂ)) atTop (𝓝 (0 * (p.1 : ℂ))) :=
              hxn_lim.mul tendsto_const_nhds
            simpa using hmul
          have h2 := (Complex.continuous_exp.tendsto 0).comp h1
          simpa [Function.comp_def] using h2)
      simpa [bivariateLaplace_def] using hlim
    have hpos_lim : Tendsto (fun n : ℕ ↦ lateralLaplacePos πPos (xn n)) atTop
        (𝓝 (lateralLaplacePos πPos 0)) := by
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := πPos)
        (fun _ : ℝ ↦ (1 : ℝ))
        (F := fun n (u : ℝ) ↦ Complex.exp (xn n * (u : ℂ)))
        (f := fun (u : ℝ) ↦ Complex.exp ((0 : ℂ) * (u : ℂ)))
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
        (fun n ↦ by
          filter_upwards [hsuppPos] with u _
          rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, hxn_re n]
          simp)
        (Eventually.of_forall fun u ↦ by
          have h1 : Tendsto (fun n : ℕ ↦ xn n * (u : ℂ)) atTop (𝓝 ((0 : ℂ) * (u : ℂ))) :=
            hxn_lim.mul tendsto_const_nhds
          exact (Complex.continuous_exp.tendsto _).comp h1)
      simpa [lateralLaplacePos_def] using hlim
    have hneg_lim : Tendsto (fun n : ℕ ↦ lateralLaplaceNeg πNeg (xn n)) atTop
        (𝓝 (lateralLaplaceNeg πNeg 0)) := by
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := πNeg)
        (fun _ : ℝ ↦ (1 : ℝ))
        (F := fun n (u : ℝ) ↦ Complex.exp (xn n * (u : ℂ)))
        (f := fun (u : ℝ) ↦ Complex.exp ((0 : ℂ) * (u : ℂ)))
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
        (fun n ↦ by
          filter_upwards [hsuppNeg] with u _
          rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, hxn_re n]
          simp)
        (Eventually.of_forall fun u ↦ by
          have h1 : Tendsto (fun n : ℕ ↦ xn n * (u : ℂ)) atTop (𝓝 ((0 : ℂ) * (u : ℂ))) :=
            hxn_lim.mul tendsto_const_nhds
          exact (Complex.continuous_exp.tendsto _).comp h1)
      simpa [lateralLaplaceNeg_def] using hlim
    have htot : Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℂ) * xn n + (mu1 : ℂ)) * bivariateLaplace πMeasure (xn n) 0 +
          (rPos : ℂ) * lateralLaplacePos πPos (xn n) +
          (rNeg : ℂ) * lateralLaplaceNeg πNeg (xn n)) atTop
        (𝓝 (((1 / 2 : ℂ) * 0 + (mu1 : ℂ)) * 1 +
          (rPos : ℂ) * lateralLaplacePos πPos 0 +
          (rNeg : ℂ) * lateralLaplaceNeg πNeg 0)) :=
      ((((tendsto_const_nhds.mul hxn_lim).add tendsto_const_nhds).mul hbiv_lim).add
        (tendsto_const_nhds.mul hpos_lim)).add (tendsto_const_nhds.mul hneg_lim)
    have h0 : Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℂ) * xn n + (mu1 : ℂ)) * bivariateLaplace πMeasure (xn n) 0 +
          (rPos : ℂ) * lateralLaplacePos πPos (xn n) +
          (rNeg : ℂ) * lateralLaplaceNeg πNeg (xn n)) atTop (𝓝 0) := by
      simpa only [hseq] using tendsto_const_nhds
    have hlim_eq := tendsto_nhds_unique htot h0
    simpa using hlim_eq
  -- Equation 2: evaluate kernel_functional_equation at x = 0, y = -step n, divide by y, n → ∞
  have heq2 : (mu2 : ℂ) + lateralLaplacePos πPos 0 + lateralLaplaceNeg πNeg 0 = 0 := by
    let yn : ℕ → ℂ := fun n ↦ -(step n : ℂ)
    have hyn_re : ∀ n : ℕ, (yn n).re ≤ 0 := fun n ↦ by
      simpa [yn] using (hstep_pos n).le
    have hyn_ne : ∀ n : ℕ, yn n ≠ 0 := fun n ↦
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hstep_pos n).ne')
    have hyn_lim : Tendsto yn atTop (𝓝 0) := by
      simpa [yn] using hstep_lim.neg
    have hseq : ∀ n : ℕ,
        ((1 / 2 : ℂ) * yn n + (mu2 : ℂ)) * bivariateLaplace πMeasure 0 (yn n) +
          lateralLaplacePos πPos 0 + lateralLaplaceNeg πNeg 0 = 0 := by
      intro n
      have hfe := kernel_functional_equation hsupp hsuppPos hsuppNeg hbar
        (x := 0) (y := yn n) (by simp) (hyn_re n)
      rw [kernelPoly_def, boundaryPolyPos_def, boundaryPolyNeg_def] at hfe
      have hfac : yn n *
          (((1 / 2 : ℂ) * yn n + (mu2 : ℂ)) * bivariateLaplace πMeasure 0 (yn n) +
            lateralLaplacePos πPos 0 + lateralLaplaceNeg πNeg 0) = 0 := by
        linear_combination hfe
      exact (mul_eq_zero.mp hfac).resolve_left (hyn_ne n)
    have hbiv_lim : Tendsto (fun n : ℕ ↦ bivariateLaplace πMeasure 0 (yn n)) atTop (𝓝 1) := by
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := πMeasure)
        (fun _ : ℝ × ℝ ↦ (1 : ℝ))
        (F := fun n (p : ℝ × ℝ) ↦ Complex.exp ((0 : ℂ) * (p.1 : ℂ) + yn n * (p.2 : ℂ)))
        (f := fun _ : ℝ × ℝ ↦ (1 : ℂ))
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const _)
        (fun n ↦ by
          filter_upwards [hsupp] with p hp
          exact norm_exp_bivariate_le_one (by simp) (hyn_re n) hp)
        (Eventually.of_forall fun p ↦ by
          have h1 : Tendsto (fun n : ℕ ↦ (0 : ℂ) * (p.1 : ℂ) + yn n * (p.2 : ℂ)) atTop (𝓝 0) := by
            have hmul : Tendsto (fun n : ℕ ↦ yn n * (p.2 : ℂ)) atTop (𝓝 (0 * (p.2 : ℂ))) :=
              hyn_lim.mul tendsto_const_nhds
            simpa using hmul
          have h2 := (Complex.continuous_exp.tendsto 0).comp h1
          simpa [Function.comp_def] using h2)
      simpa [bivariateLaplace_def] using hlim
    have htot : Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℂ) * yn n + (mu2 : ℂ)) * bivariateLaplace πMeasure 0 (yn n) +
          lateralLaplacePos πPos 0 + lateralLaplaceNeg πNeg 0) atTop
        (𝓝 (((1 / 2 : ℂ) * 0 + (mu2 : ℂ)) * 1 +
          lateralLaplacePos πPos 0 + lateralLaplaceNeg πNeg 0)) :=
      ((((tendsto_const_nhds.mul hyn_lim).add tendsto_const_nhds).mul hbiv_lim).add
        tendsto_const_nhds).add tendsto_const_nhds
    have h0 : Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℂ) * yn n + (mu2 : ℂ)) * bivariateLaplace πMeasure 0 (yn n) +
          lateralLaplacePos πPos 0 + lateralLaplaceNeg πNeg 0) atTop (𝓝 0) := by
      simpa only [hseq] using tendsto_const_nhds
    have hlim_eq := tendsto_nhds_unique htot h0
    simpa using hlim_eq
  have hre1 : mu1 + rPos * (lateralLaplacePos πPos 0).re +
      rNeg * (lateralLaplaceNeg πNeg 0).re = 0 := by
    have := congrArg Complex.re heq1
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at this
    exact this
  have hre2 : mu2 + (lateralLaplacePos πPos 0).re + (lateralLaplaceNeg πNeg 0).re = 0 := by
    have := congrArg Complex.re heq2
    simp only [add_re, ofReal_re, zero_re] at this
    exact this
  have hdiff : 0 < rNeg - rPos := sub_pos.mpr hrec.rPos_lt_rNeg
  have hpos_val : (lateralLaplacePos πPos 0).re = (mu1 - mu2 * rNeg) / (rNeg - rPos) := by
    rw [eq_div_iff hdiff.ne']
    linear_combination -hre1 + rNeg * hre2
  have hneg_val : (lateralLaplaceNeg πNeg 0).re = -(mu1 - mu2 * rPos) / (rNeg - rPos) := by
    rw [eq_div_iff hdiff.ne']
    linear_combination hre1 - rPos * hre2
  refine ⟨hpos_val, hneg_val, ?_, ?_⟩
  · rw [hpos_val]
    exact div_pos (by linarith [hrec.mu1_sub_rNeg_mul_mu2_pos]) hdiff
  · rw [hneg_val]
    exact div_pos (by linarith [hrec.rPos_mul_mu2_sub_mu1_pos]) hdiff

private lemma nhdsWithin_im_pos_neBot (t : ℝ) :
    NeBot (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) := by
  rw [neBot_iff]
  intro hbot
  have hemp : (∅ : Set ℂ) ∈ 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ) := by rw [hbot]; trivial
  rw [mem_nhdsWithin] at hemp
  obtain ⟨U, hU_open, htU, hsub⟩ := hemp
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨δ, hδ, hball⟩ := hU_open (t : ℂ) htU
  let w : ℂ := (t : ℂ) + Complex.I * ((δ / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ Metric.ball (t : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm,
      show w - (t : ℂ) = Complex.I * ((δ / 2 : ℝ) : ℂ) by dsimp [w]; ring,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hw_im : 0 < w.im := by simp [w, hδ]
  exact hsub ⟨hball hw_ball, hw_im⟩

private lemma nhdsWithin_im_neg_neBot (t : ℝ) :
    NeBot (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) := by
  rw [neBot_iff]
  intro hbot
  have hemp : (∅ : Set ℂ) ∈ 𝓝[{z : ℂ | z.im < 0}] (t : ℂ) := by rw [hbot]; trivial
  rw [mem_nhdsWithin] at hemp
  obtain ⟨U, hU_open, htU, hsub⟩ := hemp
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨δ, hδ, hball⟩ := hU_open (t : ℂ) htU
  let w : ℂ := (t : ℂ) - Complex.I * ((δ / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ Metric.ball (t : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm,
      show w - (t : ℂ) = -(Complex.I * ((δ / 2 : ℝ) : ℂ)) by dsimp [w]; ring,
      norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hw_im : w.im < 0 := by simp [w, hδ]
  exact hsub ⟨hball hw_ball, hw_im⟩

/-- Existence and uniqueness of the proportionality constant $c \in \mathbb{C}$ relating the
continuous BVP solution $(\psi_+, \psi_-)$ of a stationary measure triple to
`canonicalBvpSolution` (Theorem 3.6 setup). -/
theorem bvp_solution_constant_exists_unique {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    ∃! c : ℂ,
      (∀ z : ℂ, 0 < z.im → psiPos rPos rNeg πPos z = c * canonicalBvpSolution rPos rNeg mu1 mu2 z) ∧
      (∀ z : ℂ, z.im < 0 → psiNeg rPos rNeg πNeg z = c * canonicalBvpSolution rPos rNeg mu1 mu2 z) ∧
      (∀ t : ℝ, psiPos rPos rNeg πPos t = c * canonicalBvpSolutionPos rPos rNeg mu1 mu2 t) ∧
      (∀ t : ℝ, psiNeg rPos rNeg πNeg t = c * canonicalBvpSolutionNeg rPos rNeg mu1 mu2 t) := by
  let Ψ : ℂ → ℂ := fun z ↦ if 0 ≤ z.im then psiPos rPos rNeg πPos z else psiNeg rPos rNeg πNeg z
  obtain ⟨hdiffPos, hcontPos⟩ := differentiableOn_and_continuousOn_psiPos rPos rNeg hsuppPos
  obtain ⟨hdiffNeg, hcontNeg⟩ := differentiableOn_and_continuousOn_psiNeg rPos rNeg hsuppNeg
  have hΨ_diffPos : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.im} := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    intro z (hz : 0 < z.im)
    refine ((hdiffPos z hz).differentiableAt
      (hopen.mem_nhds (s := {z : ℂ | 0 < z.im}) hz)).differentiableWithinAt.congr_of_eventuallyEq
      ?_ (by simp [Ψ, hz.le])
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (s := {z : ℂ | 0 < z.im}) hz)] with
      w (hw : 0 < w.im)
    simp [Ψ, hw.le]
  have hΨ_diffNeg : DifferentiableOn ℂ Ψ {z : ℂ | z.im < 0} := by
    have hopen : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    intro z (hz : z.im < 0)
    refine ((hdiffNeg z hz).differentiableAt
      (hopen.mem_nhds (s := {z : ℂ | z.im < 0}) hz)).differentiableWithinAt.congr_of_eventuallyEq
      ?_ (by simp [Ψ, not_le.mpr hz])
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (s := {z : ℂ | z.im < 0}) hz)] with
      w (hw : w.im < 0)
    simp [Ψ, not_le.mpr hw]
  have htendPos : ∀ t : ℝ, Tendsto Ψ (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 (psiPos rPos rNeg πPos t)) := by
    intro t
    have h1 : Tendsto (psiPos rPos rNeg πPos) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
        (𝓝 (psiPos rPos rNeg πPos t)) :=
      (hcontPos (t : ℂ) (by simp)).mono_left
        (nhdsWithin_mono (t : ℂ) (fun _ (hw : 0 < _) ↦ hw.le))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w.im)
    simp [Ψ, hw.le]
  have htendNeg : ∀ t : ℝ, Tendsto Ψ (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 (psiNeg rPos rNeg πNeg t)) := by
    intro t
    have h1 : Tendsto (psiNeg rPos rNeg πNeg) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
        (𝓝 (psiNeg rPos rNeg πNeg t)) :=
      (hcontNeg (t : ℂ) (by simp)).mono_left
        (nhdsWithin_mono (t : ℂ) (fun _ (hw : _ < 0) ↦ hw.le))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w.im < 0)
    simp [Ψ, not_le.mpr hw]
  have hgrowth : Tendsto (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖Ψ z‖ / ‖(z : ℂ)‖)
      (comap (fun z : {z : ℂ // z.im ≠ 0} ↦ ‖(z : ℂ)‖) atTop) (𝓝 0) := by
    have hgPos := psiPos_sublinear_growth hrec hsuppPos
    have hgNeg := psiNeg_sublinear_growth hrec hsuppNeg
    rw [Metric.tendsto_nhds] at hgPos hgNeg ⊢
    intro ε hε
    have h1_ev : ∀ᶠ z : {z : ℂ // 0 ≤ z.im} in
        comap (fun z : {z : ℂ // 0 ≤ z.im} ↦ ‖(z : ℂ)‖) atTop,
        dist (‖psiPos rPos rNeg πPos z‖ / ‖(z : ℂ)‖) 0 < ε := hgPos ε hε
    have h2_ev : ∀ᶠ z : {z : ℂ // z.im ≤ 0} in
        comap (fun z : {z : ℂ // z.im ≤ 0} ↦ ‖(z : ℂ)‖) atTop,
        dist (‖psiNeg rPos rNeg πNeg z‖ / ‖(z : ℂ)‖) 0 < ε := hgNeg ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_comap.mp h1_ev)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_comap.mp h2_ev)
    refine eventually_comap.mpr (eventually_atTop.mpr ⟨max N₁ N₂, fun r hr z hz_eq ↦ ?_⟩)
    subst hz_eq
    by_cases him : 0 ≤ (z : ℂ).im
    · have h1 := hN₁ ‖(z : ℂ)‖ (le_trans (le_max_left _ _) hr) ⟨z, him⟩ rfl
      simpa [Ψ, him] using h1
    · have h1 := hN₂ ‖(z : ℂ)‖ (le_trans (le_max_right _ _) hr) ⟨z, (not_le.mp him).le⟩ rfl
      simpa [Ψ, him] using h1
  obtain ⟨c, hc⟩ := bvp_solution_proportional hrec hΨ_diffPos hΨ_diffNeg htendPos htendNeg
    (continuous_bvp hrec hsupp hsuppPos hsuppNeg hbar) hgrowth
  have hc_pos : ∀ z : ℂ, 0 < z.im →
      psiPos rPos rNeg πPos z = c * canonicalBvpSolution rPos rNeg mu1 mu2 z := by
    intro z hz
    have h1 := hc z hz.ne'
    simpa [Ψ, hz.le] using h1
  have hc_neg : ∀ z : ℂ, z.im < 0 →
      psiNeg rPos rNeg πNeg z = c * canonicalBvpSolution rPos rNeg mu1 mu2 z := by
    intro z hz
    have h1 := hc z hz.ne
    simpa [Ψ, not_le.mpr hz] using h1
  have hc_pos_bdry : ∀ t : ℝ,
      psiPos rPos rNeg πPos t = c * canonicalBvpSolutionPos rPos rNeg mu1 mu2 t := by
    intro t
    have hlhs := (hcontPos (t : ℂ) (by simp)).mono_left
      (nhdsWithin_mono (t : ℂ) (s := {z : ℂ | 0 < z.im}) (fun _ (hw : 0 < _) ↦ hw.le))
    have hrhs : Tendsto (fun z : ℂ ↦ c * canonicalBvpSolution rPos rNeg mu1 mu2 z)
        (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (c * canonicalBvpSolutionPos rPos rNeg mu1 mu2 t)) :=
      tendsto_const_nhds.mul (tendsto_canonicalBvpSolution_above hrec t)
    have hev : (psiPos rPos rNeg πPos) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)]
        fun z : ℂ ↦ c * canonicalBvpSolution rPos rNeg mu1 mu2 z := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w.im)
      exact hc_pos w hw
    have : NeBot (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) := nhdsWithin_im_pos_neBot t
    exact tendsto_nhds_unique (hlhs.congr' hev) hrhs
  have hc_neg_bdry : ∀ t : ℝ,
      psiNeg rPos rNeg πNeg t = c * canonicalBvpSolutionNeg rPos rNeg mu1 mu2 t := by
    intro t
    have hlhs := (hcontNeg (t : ℂ) (by simp)).mono_left
      (nhdsWithin_mono (t : ℂ) (s := {z : ℂ | z.im < 0}) (fun _ (hw : _ < 0) ↦ hw.le))
    have hrhs : Tendsto (fun z : ℂ ↦ c * canonicalBvpSolution rPos rNeg mu1 mu2 z)
        (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) (𝓝 (c * canonicalBvpSolutionNeg rPos rNeg mu1 mu2 t)) :=
      tendsto_const_nhds.mul (tendsto_canonicalBvpSolution_below hrec t)
    have hev : (psiNeg rPos rNeg πNeg) =ᶠ[𝓝[{z : ℂ | z.im < 0}] (t : ℂ)]
        fun z : ℂ ↦ c * canonicalBvpSolution rPos rNeg mu1 mu2 z := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w.im < 0)
      exact hc_neg w hw
    have : NeBot (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)) := nhdsWithin_im_neg_neBot t
    exact tendsto_nhds_unique (hlhs.congr' hev) hrhs
  refine ⟨c, ⟨hc_pos, hc_neg, hc_pos_bdry, hc_neg_bdry⟩, fun c' ⟨_, _, hc'_pos0, _⟩ ↦ ?_⟩
  have h0 : c' * canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 =
      c * canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 := by
    rw [← hc'_pos0 0, hc_pos_bdry 0]
  rw [canonicalBvpSolutionPos_def] at h0
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h0

/-! ### 2. Explicit Laplace Transform Formulas (Theorem 3.6) -/

/-- Theorem 3.6 (a): explicit Cauchy-integral formulas for $\phi_+(x)$
($\mathrm{Re}(x) < 0$) and $\phi_-(x)$ ($\mathrm{Re}(x) > 0$) off the imaginary axis,
with normalization $\phi_+(0) = \frac{\mu_1 - \mu_2 r_-}{r_- - r_+}$. -/
theorem explicit_laplace_off_imag {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    ∃! c : ℂ,
      c = ((Complex.I ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
          (((mu1 - mu2 * rNeg) / (rNeg - rPos) : ℝ) : ℂ)) /
        canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 ∧
      (∀ x : ℂ, x.re < 0 →
        lateralLaplacePos πPos x =
          c * ((-Complex.I * (x - 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * x)) ∧
      (∀ x : ℂ, 0 < x.re →
        lateralLaplaceNeg πNeg x =
          c * (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
              (-Complex.I * (x + 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * x)) := by
  obtain ⟨c, ⟨hc_pos, hc_neg, hc_pos0, _⟩, hc_uniq⟩ :=
    bvp_solution_constant_exists_unique hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨hpos0_re, _, _, _⟩ := lateral_mass_system hrec hsupp hsuppPos hsuppNeg hbar
  have hphi0_im : (lateralLaplacePos πPos 0).im = 0 := by
    rw [lateralLaplacePos_def]; simp
  have hphi0_eq : lateralLaplacePos πPos 0 =
      (((mu1 - mu2 * rNeg) / (rNeg - rPos) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; exact hpos0_re
    · rw [Complex.ofReal_im]; exact hphi0_im
  have hc_val : c = ((Complex.I ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
      (((mu1 - mu2 * rNeg) / (rNeg - rPos) : ℝ) : ℂ)) /
      canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 := by
    have h0 := hc_pos0 0
    rw [psiPos_def, varphiPos_def] at h0
    simp only [Complex.ofReal_zero, zero_add, mul_zero] at h0
    rw [hphi0_eq] at h0
    have hne : canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 ≠ 0 := by
      rw [canonicalBvpSolutionPos_def]; exact Complex.exp_ne_zero _
    exact (eq_div_iff hne).mpr h0.symm
  refine ⟨c, ⟨hc_val, ?_, ?_⟩, fun c' ⟨hc'_val, _, _⟩ ↦ hc'_val.trans hc_val.symm⟩
  · intro x hx
    set z : ℂ := -Complex.I * x
    have hzim : 0 < z.im := by simp [z, hx]
    have hIz : Complex.I * z = x := by
      dsimp [z]
      calc Complex.I * (-Complex.I * x) = -(Complex.I ^ 2) * x := by ring
        _ = -(-1) * x := by rw [Complex.I_sq]
        _ = x := by ring
    have hz_add : z + Complex.I = -Complex.I * (x - 1) := by dsimp [z]; ring
    have hne_pow : (-Complex.I * (x - 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) ≠ 0 := by
      rw [← hz_add]
      exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (add_I_mem_slitPlane_of_im_nonneg hzim.le)))
    have hpsi := hc_pos z hzim
    rw [psiPos_def, varphiPos_def, hIz, hz_add] at hpsi
    calc lateralLaplacePos πPos x
      _ = ((-Complex.I * (x - 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (((-Complex.I * (x - 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
              lateralLaplacePos πPos x) := by
          rw [inv_mul_cancel_left₀ hne_pow]
      _ = ((-Complex.I * (x - 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (c * canonicalBvpSolution rPos rNeg mu1 mu2 z) := by rw [hpsi]
      _ = c * ((-Complex.I * (x - 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * x) := by
          dsimp [z]; ring
  · intro x hx
    set z : ℂ := -Complex.I * x
    have hzim : z.im < 0 := by simp [z, hx]
    have hIz : Complex.I * z = x := by
      dsimp [z]
      calc Complex.I * (-Complex.I * x) = -(Complex.I ^ 2) * x := by ring
        _ = -(-1) * x := by rw [Complex.I_sq]
        _ = x := by ring
    have hz_sub : z - Complex.I = -Complex.I * (x + 1) := by dsimp [z]; ring
    have hne_pow : (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
        (-Complex.I * (x + 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      rw [← hz_sub]
      exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (sub_I_mem_slitPlane_of_im_nonpos hzim.le)))
    have hpsi := hc_neg z hzim
    rw [psiNeg_def, varphiNeg_def, hIz, hz_sub] at hpsi
    calc lateralLaplaceNeg πNeg x
      _ = (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
            (-Complex.I * (x + 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
              (-Complex.I * (x + 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) *
              lateralLaplaceNeg πNeg x) := by
          rw [inv_mul_cancel_left₀ hne_pow]
      _ = (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
            (-Complex.I * (x + 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (c * canonicalBvpSolution rPos rNeg mu1 mu2 z) := by rw [hpsi]
      _ = c * (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
            (-Complex.I * (x + 1)) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            canonicalBvpSolution rPos rNeg mu1 mu2 (-Complex.I * x) := by
          dsimp [z]; ring

/-- Theorem 3.6 (b): explicit Cauchy principal-value boundary formulas for
$\phi_\pm(it)$ ($t \in \mathbb{R}$) along the imaginary axis $i\mathbb{R}$, featuring the
half-index boundary factor $\exp\bigl(\pm\frac{1}{2}\log\widetilde{G}(t)\bigr)$ (whose square is
$\widetilde{G}(t)^{\pm 1}$). -/
theorem explicit_laplace_on_imag {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsProbabilityMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg) :
    ∃! c : ℂ,
      c = ((Complex.I ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
          (((mu1 - mu2 * rNeg) / (rNeg - rPos) : ℝ) : ℂ)) /
        canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 ∧
      (∀ t : ℝ,
        lateralLaplacePos πPos (Complex.I * t) =
          c * (((t : ℂ) + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            Complex.exp ((1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
            Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
              cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
                (logGTildeLimit rPos rNeg) t)) ∧
      (∀ t : ℝ,
        lateralLaplaceNeg πNeg (Complex.I * t) =
          c * (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
              ((t : ℂ) - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            Complex.exp (-(1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
            Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
              cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
                (logGTildeLimit rPos rNeg) t)) := by
  obtain ⟨c, ⟨_, _, hc_pos0, hc_neg0⟩, _⟩ :=
    bvp_solution_constant_exists_unique hrec hsupp hsuppPos hsuppNeg hbar
  obtain ⟨hpos0_re, _, _, _⟩ := lateral_mass_system hrec hsupp hsuppPos hsuppNeg hbar
  have hphi0_eq : lateralLaplacePos πPos 0 =
      (((mu1 - mu2 * rNeg) / (rNeg - rPos) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; exact hpos0_re
    · rw [Complex.ofReal_im, lateralLaplacePos_def]; simp
  have hc_val : c = ((Complex.I ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
      (((mu1 - mu2 * rNeg) / (rNeg - rPos) : ℝ) : ℂ)) /
      canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 := by
    have h0 := hc_pos0 0
    rw [psiPos_def, varphiPos_def] at h0
    simp only [Complex.ofReal_zero, zero_add, mul_zero] at h0
    rw [hphi0_eq] at h0
    have hne : canonicalBvpSolutionPos rPos rNeg mu1 mu2 0 ≠ 0 := by
      rw [canonicalBvpSolutionPos_def]; exact Complex.exp_ne_zero _
    exact (eq_div_iff hne).mpr h0.symm
  refine ⟨c, ⟨hc_val, ?_, ?_⟩, fun c' ⟨hc'_val, _, _⟩ ↦ hc'_val.trans hc_val.symm⟩
  · intro t
    have hne_pow : ((t : ℂ) + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (add_I_mem_slitPlane_of_im_nonneg (by simp))))
    have hpsi := hc_pos0 t
    rw [psiPos_def, varphiPos_def, canonicalBvpSolutionPos_def, canonicalLogCauchyPos_def,
      Complex.exp_add] at hpsi
    calc lateralLaplacePos πPos (Complex.I * t)
      _ = (((t : ℂ) + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            ((((t : ℂ) + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
              lateralLaplacePos πPos (Complex.I * t)) := by
          rw [inv_mul_cancel_left₀ hne_pow]
      _ = (((t : ℂ) + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (c * (Complex.exp ((1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
              Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
                cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
                  (logGTildeLimit rPos rNeg) t))) := by rw [hpsi]
      _ = c * (((t : ℂ) + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            Complex.exp ((1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
            Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
              cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
                (logGTildeLimit rPos rNeg) t) := by ring
  · intro t
    have hne_pow : (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
        ((t : ℂ) - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (sub_I_mem_slitPlane_of_im_nonpos (by simp))))
    have hpsi := hc_neg0 t
    rw [psiNeg_def, varphiNeg_def, canonicalBvpSolutionNeg_def, canonicalLogCauchyNeg_def,
      Complex.exp_add] at hpsi
    calc lateralLaplaceNeg πNeg (Complex.I * t)
      _ = (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
            ((t : ℂ) - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
              ((t : ℂ) - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) *
              lateralLaplaceNeg πNeg (Complex.I * t)) := by
          rw [inv_mul_cancel_left₀ hne_pow]
      _ = (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
            ((t : ℂ) - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            (c * (Complex.exp (-(1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
              Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
                cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
                  (logGTildeLimit rPos rNeg) t))) := by rw [hpsi]
      _ = c * (Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
            ((t : ℂ) - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ))⁻¹ *
            Complex.exp (-(1 / 2 : ℂ) * continuousLogGTilde rPos rNeg mu1 mu2 t) *
            Complex.exp ((2 * Real.pi * Complex.I)⁻¹ *
              cauchyPrincipalValue (continuousLogGTilde rPos rNeg mu1 mu2)
                (logGTildeLimit rPos rNeg) t) := by ring

end ExplicitLaplaceFormula

end Papers.arxiv_2604_27951
