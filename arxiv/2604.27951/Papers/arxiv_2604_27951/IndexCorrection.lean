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

public import Papers.arxiv_2604_27951.BoundaryValueProblem

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Argument Index, Correction Factor, and Continuous Riemann Boundary Value Problem

This module formalizes the second half of Section 2 of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951v2`), computing the winding index $\mathrm{Ind}(G) = 1 - \alpha$, introducing
the correction factor $\varepsilon_\alpha(t)$ and corrected coefficient
$\widetilde{G}(t) = \varepsilon_\alpha(t) G(t)$, constructing a globally continuous logarithm
$\log \widetilde{G}(t)$ with matching limits at $\pm\infty$, and reducing the discontinuous BVP
to the continuous BVP $\psi_+(t) = \widetilde{G}(t)\psi_-(t)$ with sublinear growth
$\psi_\pm(z) = o(|z|)$.

## Main declarations

* `curveIndex`, `curveIndex_add`: index
  $\mathrm{Ind}(f) = \frac{1}{2\pi}[\arg f]_{-\infty}^{+\infty}$ and its additivity under
  multiplication.
* `arg_bvpCoeffGAtTop`, `arg_bvpCoeffGAtBot`, `index_bvpCoeffG_eq_one_sub_alpha`: computation of
  the limiting arguments $\pm\pi(1 - \alpha)$ of $G(\pm\infty)$ and $\mathrm{Ind}(G) = 1 - \alpha$.
* `correctionFactor`, `correctedCoeffGTilde`, `continuousLogGTilde`: the correction factor
  $\varepsilon_\alpha(t) = \exp(i(\alpha - 1)(2\arctan t + \pi))$, corrected symbol
  $\widetilde{G}(t) = \varepsilon_\alpha(t) G(t)$, and globally continuous determination
  $\log \widetilde{G}(t)$ with $\log \widetilde{G}(-\infty) = \log \widetilde{G}(+\infty)$
  (Proposition 2.9).
* `psiPos`, `psiNeg`, `continuous_bvp`: Proposition 2.10 showing analyticity of
  $\psi_\pm$ on the open upper/lower half-planes, continuity up to $\mathbb{R}$, and
  $\psi_+(t) = \widetilde{G}(t)\psi_-(t)$.
* `psiPos_sublinear_growth`, `psiNeg_sublinear_growth`: Lemma 2.11 proving
  $\psi_\pm(z) = o(|z|)$ as $|z| \to \infty$ in their respective half-planes.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 259--349):

* Line 260 & Proposition 2.7 (lines 265--272): `curveIndex`, `curveIndex_add`,
  `index_bvpCoeffG_eq_one_sub_alpha`.
* Equations (11)--(12) & Proposition 2.9 (lines 295--314):
  `correctionFactor`, `correctedCoeffGTilde`, `continuousLogGTilde`,
  `exp_continuousLogGTilde`, `continuous_continuousLogGTilde`,
  `tendsto_continuousLogGTilde_atTop`, `tendsto_continuousLogGTilde_atBot`.
* Proposition 2.10 & Equation (13) (lines 323--332): `psiPos`, `psiNeg`, `continuous_bvp`.
* Lemma 2.11 (lines 340--349): `psiPos_sublinear_growth`, `psiNeg_sublinear_growth`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 1. Index Functional and Index of $G$ -/

section IndexOfG

/-- Index $\mathrm{Ind}(f) = \frac{1}{2\pi}(\theta(+\infty) - \theta(-\infty))$ of a nonvanishing
continuous curve on $\mathbb{R}$ with continuous argument endpoints $\theta(-\infty)$ and
$\theta(+\infty)$. -/
@[expose] def curveIndex (θMinus θPlus : ℝ) : ℝ := (θPlus - θMinus) / (2 * Real.pi)

/-- Additivity of the index under pointwise multiplication (addition of continuous arguments):
$\mathrm{Ind}(f g) = \mathrm{Ind}(f) + \mathrm{Ind}(g)$. -/
theorem curveIndex_add (θ₁Minus θ₁Plus θ₂Minus θ₂Plus : ℝ) :
    curveIndex (θ₁Minus + θ₂Minus) (θ₁Plus + θ₂Plus) =
      curveIndex θ₁Minus θ₁Plus + curveIndex θ₂Minus θ₂Plus := by
  simp only [curveIndex]
  ring

/-- Right endpoint $G(+\infty) = -\frac{r_- + i}{r_+ + i}$. -/
def bvpCoeffGAtTop (rPos rNeg : ℝ) : ℂ :=
  -(((rNeg : ℂ) + Complex.I) / ((rPos : ℂ) + Complex.I))

/-- Left endpoint $G(-\infty) = -\frac{r_- - i}{r_+ - i}$. -/
def bvpCoeffGAtBot (rPos rNeg : ℝ) : ℂ :=
  -(((rNeg : ℂ) - Complex.I) / ((rPos : ℂ) - Complex.I))

lemma bvpCoeffGAtTop_def (rPos rNeg : ℝ) :
    bvpCoeffGAtTop rPos rNeg = -(((rNeg : ℂ) + Complex.I) / ((rPos : ℂ) + Complex.I)) := by rfl

lemma bvpCoeffGAtBot_def (rPos rNeg : ℝ) :
    bvpCoeffGAtBot rPos rNeg = -(((rNeg : ℂ) - Complex.I) / ((rPos : ℂ) - Complex.I)) := by rfl

lemma bvpCoeffGAtTop_re_im (rPos rNeg : ℝ) :
    (bvpCoeffGAtTop rPos rNeg).re = -(1 + rPos * rNeg) / (rPos ^ 2 + 1) ∧
    (bvpCoeffGAtTop rPos rNeg).im = (rNeg - rPos) / (rPos ^ 2 + 1) := by
  have hden : (rPos : ℂ) + Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have hpos : (0 : ℝ) < rPos ^ 2 + 1 := by positivity
  have hmulL : bvpCoeffGAtTop rPos rNeg * ((rPos : ℂ) + Complex.I) =
      -((rNeg : ℂ) + Complex.I) := by
    simp only [bvpCoeffGAtTop]; field_simp [hden]
  set a : ℝ := -(1 + rPos * rNeg) / (rPos ^ 2 + 1)
  set b : ℝ := (rNeg - rPos) / (rPos ^ 2 + 1)
  have hmulR : ((a : ℂ) + Complex.I * (b : ℂ)) * ((rPos : ℂ) + Complex.I) =
      -((rNeg : ℂ) + Complex.I) := by
    apply Complex.ext
    · simp; dsimp [a, b]; field_simp [hpos.ne']; ring
    · simp; dsimp [a, b]; field_simp [hpos.ne']; ring
  have heq : bvpCoeffGAtTop rPos rNeg = (a : ℂ) + Complex.I * (b : ℂ) :=
    mul_right_cancel₀ hden (hmulL.trans hmulR.symm)
  rw [heq]
  simp

lemma norm_bvpCoeffGAtTop (rPos rNeg : ℝ) :
    ‖bvpCoeffGAtTop rPos rNeg‖ = Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2) := by
  simp only [bvpCoeffGAtTop, norm_neg, norm_div]
  have h1 : ‖(rNeg : ℂ) + Complex.I‖ = Real.sqrt (1 + rNeg ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add, mul_one]
    congr 1; ring
  have h2 : ‖(rPos : ℂ) + Complex.I‖ = Real.sqrt (1 + rPos ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add, mul_one]
    congr 1; ring
  rw [h1, h2]

lemma bvpCoeffGAtTop_mem_slitPlane {rPos rNeg : ℝ} (hr : rPos < rNeg) :
    bvpCoeffGAtTop rPos rNeg ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [(bvpCoeffGAtTop_re_im rPos rNeg).2]
  exact div_ne_zero (sub_ne_zero.mpr hr.ne') (by positivity)

lemma bvpCoeffGAtBot_mem_slitPlane {rPos rNeg : ℝ} (hr : rPos < rNeg) :
    bvpCoeffGAtBot rPos rNeg ∈ Complex.slitPlane := by
  have hconj : bvpCoeffGAtBot rPos rNeg = starRingEnd ℂ (bvpCoeffGAtTop rPos rNeg) := by
    simp [bvpCoeffGAtBot, bvpCoeffGAtTop, sub_eq_add_neg]
  rw [hconj, Complex.mem_slitPlane_iff]
  right
  simp only [Complex.conj_im, neg_ne_zero]
  rw [(bvpCoeffGAtTop_re_im rPos rNeg).2]
  exact div_ne_zero (sub_ne_zero.mpr hr.ne') (by positivity)

/-- Exact principal argument of $G(+\infty)$: $\arg(G(+\infty)) = \pi(1 - \alpha) \in (0, \pi)$. -/
theorem arg_bvpCoeffGAtTop {rPos rNeg : ℝ} (hr : rPos < rNeg) :
    Complex.arg (bvpCoeffGAtTop rPos rNeg) = Real.pi * (1 - vwAlpha rPos rNeg) := by
  set θ : ℝ := Real.pi * (1 - vwAlpha rPos rNeg)
  have hα : vwAlpha rPos rNeg ∈ Ioo 0 1 :=
    ⟨(vwAlpha_pos_iff rPos rNeg).mpr hr, (vwAlpha_mem_Ioo rPos rNeg).2⟩
  have hθ_pos : 0 < θ := mul_pos Real.pi_pos (sub_pos.mpr hα.2)
  have hθ_lt_pi : θ < Real.pi := by nlinarith [Real.pi_pos, hα.1]
  have hθ_eq : θ = Real.pi - (Real.arctan rNeg - Real.arctan rPos) := by
    dsimp [θ]; rw [vwAlpha_def]; field_simp [Real.pi_ne_zero]
  have hcos : Real.cos θ =
      -(1 + rPos * rNeg) / (Real.sqrt (1 + rNeg ^ 2) * Real.sqrt (1 + rPos ^ 2)) := by
    rw [hθ_eq, Real.cos_pi_sub, Real.cos_sub, Real.cos_arctan, Real.sin_arctan,
      Real.cos_arctan, Real.sin_arctan]
    have hsq1 : 0 < Real.sqrt (1 + rNeg ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : 0 < Real.sqrt (1 + rPos ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hsq1.ne', hsq2.ne']
  have hsin : Real.sin θ =
      (rNeg - rPos) / (Real.sqrt (1 + rNeg ^ 2) * Real.sqrt (1 + rPos ^ 2)) := by
    rw [hθ_eq, Real.sin_pi_sub, Real.sin_sub, Real.cos_arctan, Real.sin_arctan,
      Real.cos_arctan, Real.sin_arctan]
    have hsq1 : 0 < Real.sqrt (1 + rNeg ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : 0 < Real.sqrt (1 + rPos ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hsq1.ne', hsq2.ne']
  have hpolar : (‖bvpCoeffGAtTop rPos rNeg‖ : ℂ) *
      (Real.cos θ + Real.sin θ * Complex.I) = bvpCoeffGAtTop rPos rNeg := by
    rw [norm_bvpCoeffGAtTop, hcos, hsin]
    apply Complex.ext
    · rw [(bvpCoeffGAtTop_re_im rPos rNeg).1]
      simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero]
      have hsq2 : Real.sqrt (1 + rPos ^ 2) ^ 2 = 1 + rPos ^ 2 := Real.sq_sqrt (by positivity)
      have hp1 : Real.sqrt (1 + rNeg ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hp2 : Real.sqrt (1 + rPos ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hp1, hp2, (by positivity : rPos ^ 2 + 1 ≠ 0)]
      rw [hsq2]; ring
    · rw [(bvpCoeffGAtTop_re_im rPos rNeg).2]
      simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
        zero_mul, add_zero, mul_one]
      have hsq2 : Real.sqrt (1 + rPos ^ 2) ^ 2 = 1 + rPos ^ 2 := Real.sq_sqrt (by positivity)
      have hp1 : Real.sqrt (1 + rNeg ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hp2 : Real.sqrt (1 + rPos ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hp1, hp2, (by positivity : rPos ^ 2 + 1 ≠ 0)]
      rw [hsq2]; ring
  have hnorm_pos : 0 < ‖bvpCoeffGAtTop rPos rNeg‖ := by
    rw [norm_bvpCoeffGAtTop]; positivity
  have harg := Complex.arg_mul_cos_add_sin_mul_I hnorm_pos ⟨by linarith, hθ_lt_pi.le⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at harg
  rw [← hpolar, harg]

/-- Exact principal argument of $G(-\infty)$:
$\arg(G(-\infty)) = -\pi(1 - \alpha) \in (-\pi, 0)$. -/
theorem arg_bvpCoeffGAtBot {rPos rNeg : ℝ} (hr : rPos < rNeg) :
    Complex.arg (bvpCoeffGAtBot rPos rNeg) = -(Real.pi * (1 - vwAlpha rPos rNeg)) := by
  have hconj : bvpCoeffGAtBot rPos rNeg = starRingEnd ℂ (bvpCoeffGAtTop rPos rNeg) := by
    simp [bvpCoeffGAtBot, bvpCoeffGAtTop, sub_eq_add_neg]
  have harg_ne_pi : Complex.arg (bvpCoeffGAtTop rPos rNeg) ≠ Real.pi := by
    rw [arg_bvpCoeffGAtTop hr]
    have hα := (vwAlpha_pos_iff rPos rNeg).mpr hr
    nlinarith [Real.pi_pos]
  rw [hconj, Complex.arg_conj, ite_eq_right harg_ne_pi, arg_bvpCoeffGAtTop hr]

/-- Continuity of $t \mapsto \arg(G(t))$ on $\mathbb{R}$. -/
theorem continuous_arg_bvpCoeffG {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Continuous (fun t : ℝ ↦ Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (Complex.continuousAt_arg (bvpCoeffG_mem_slitPlane hrec t)).comp
    (continuous_bvpCoeffG hrec).continuousAt

/-- Convergence of $\arg(G(t))$ as $t \to +\infty$ to $\pi(1 - \alpha)$. -/
theorem tendsto_arg_bvpCoeffG_atTop {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (fun t : ℝ ↦ Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t)) atTop
      (𝓝 (Real.pi * (1 - vwAlpha rPos rNeg))) := by
  rw [← arg_bvpCoeffGAtTop hrec.rPos_lt_rNeg]
  exact (Complex.continuousAt_arg (bvpCoeffGAtTop_mem_slitPlane hrec.rPos_lt_rNeg)).tendsto.comp
    (tendsto_bvpCoeffG_atTop rPos rNeg mu1 mu2)

/-- Convergence of $\arg(G(t))$ as $t \to -\infty$ to $-\pi(1 - \alpha)$. -/
theorem tendsto_arg_bvpCoeffG_atBot {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (fun t : ℝ ↦ Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t)) atBot
      (𝓝 (-(Real.pi * (1 - vwAlpha rPos rNeg)))) := by
  rw [← arg_bvpCoeffGAtBot hrec.rPos_lt_rNeg]
  exact (Complex.continuousAt_arg (bvpCoeffGAtBot_mem_slitPlane hrec.rPos_lt_rNeg)).tendsto.comp
    (tendsto_bvpCoeffG_atBot hrec)

/-- Proposition (Index of $G$, `main.tex` line 265): $\mathrm{Ind}(G) = 1 - \alpha \in (0, 1)$. -/
theorem index_bvpCoeffG_eq_one_sub_alpha {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    curveIndex (-(Real.pi * (1 - vwAlpha rPos rNeg))) (Real.pi * (1 - vwAlpha rPos rNeg)) =
      1 - vwAlpha rPos rNeg ∧
    1 - vwAlpha rPos rNeg ∈ Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · simp only [curveIndex]; field_simp [Real.pi_ne_zero]; ring
  · have hα := hrec.vwAlpha_mem_Ioo
    exact ⟨by linarith [hα.2], by linarith [hα.1]⟩

end IndexOfG

/-! ### 2. Correction Factor $\varepsilon_\alpha$, Corrected Symbol $\widetilde{G}$,
and Continuous $\log \widetilde{G}$ -/

section CorrectionAndLog

/-- Trigonometric closed-form correction factor:
$$\varepsilon_\alpha(t) = \exp\bigl(i(\alpha - 1)(2\arctan(t) + \pi)\bigr).$$ -/
def correctionFactor (α t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((α - 1 : ℝ) : ℂ) * ((2 * Real.arctan t + Real.pi : ℝ) : ℂ))

/-- Continuous argument branch $\theta_\alpha(t) = (\alpha - 1)(2\arctan(t) + \pi)$ of
$\varepsilon_\alpha(t)$. -/
def correctionFactorArg (α t : ℝ) : ℝ :=
  (α - 1) * (2 * Real.arctan t + Real.pi)

lemma correctionFactor_def (α t : ℝ) :
    correctionFactor α t =
      Complex.exp (Complex.I * ((α - 1 : ℝ) : ℂ) * ((2 * Real.arctan t + Real.pi : ℝ) : ℂ)) :=
  by rfl

lemma correctionFactorArg_def (α t : ℝ) :
    correctionFactorArg α t = (α - 1) * (2 * Real.arctan t + Real.pi) := by rfl

lemma correctionFactor_eq_exp_arg (α t : ℝ) :
    correctionFactor α t = Complex.exp (Complex.I * (correctionFactorArg α t : ℂ)) := by
  simp only [correctionFactor, correctionFactorArg, Complex.ofReal_mul, mul_assoc]

/-- $|\varepsilon_\alpha(t)| = 1$ for all $\alpha, t \in \mathbb{R}$. -/
theorem norm_correctionFactor (α t : ℝ) : ‖correctionFactor α t‖ = 1 := by
  rw [correctionFactor_eq_exp_arg, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of $\varepsilon_\alpha$ on $\mathbb{R}$. -/
theorem continuous_correctionFactor (α : ℝ) : Continuous (correctionFactor α) := by
  unfold correctionFactor; fun_prop

/-- Left limit $\lim_{t \to -\infty} \varepsilon_\alpha(t) = 1$. -/
theorem tendsto_correctionFactor_atBot (α : ℝ) :
    Tendsto (correctionFactor α) atBot (𝓝 1) := by
  have h1 : Tendsto (correctionFactorArg α) atBot (𝓝 0) := by
    unfold correctionFactorArg
    have hat : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
    have h2 := (tendsto_const_nhds (x := α - 1)).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hat).add (tendsto_const_nhds (x := Real.pi)))
    convert h2 using 2
    ring
  rw [funext (correctionFactor_eq_exp_arg α)]
  have h2 : Tendsto (fun t : ℝ ↦ Complex.I * (correctionFactorArg α t : ℂ)) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.tendsto 0 |>.comp h1)
  have h3 := (Complex.continuous_exp.tendsto 0).comp h2
  simpa [Function.comp_def, Complex.exp_zero] using h3

/-- Right limit $\lim_{t \to +\infty} \varepsilon_\alpha(t) = e^{2\pi i(\alpha - 1)}$. -/
theorem tendsto_correctionFactor_atTop (α : ℝ) :
    Tendsto (correctionFactor α) atTop
      (𝓝 (Complex.exp (Complex.I * ((2 * Real.pi * (α - 1) : ℝ) : ℂ)))) := by
  have h1 : Tendsto (correctionFactorArg α) atTop (𝓝 (2 * Real.pi * (α - 1))) := by
    unfold correctionFactorArg
    have hat : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have h2 := (tendsto_const_nhds (x := α - 1)).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hat).add (tendsto_const_nhds (x := Real.pi)))
    convert h2 using 2
    ring
  rw [funext (correctionFactor_eq_exp_arg α)]
  exact (Complex.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.tendsto _ |>.comp h1))

/-- Index of $\varepsilon_\alpha$: $\mathrm{Ind}(\varepsilon_\alpha) = -(1 - \alpha)$. -/
theorem index_correctionFactor (α : ℝ) :
    curveIndex 0 (2 * Real.pi * (α - 1)) = -(1 - α) := by
  simp only [curveIndex, sub_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- Corrected boundary coefficient $\widetilde{G}(t) = \varepsilon_\alpha(t) G(t)$
(Equation (12)). -/
def correctedCoeffGTilde (rPos rNeg mu1 mu2 t : ℝ) : ℂ :=
  correctionFactor (vwAlpha rPos rNeg) t * bvpCoeffG rPos rNeg mu1 mu2 t

/-- Globally continuous logarithm $\log \widetilde{G}(t)$ on $\mathbb{R}$
(Proposition 2.9):
$\log \widetilde{G}(t) := \log |G(t)| + i(\arg G(t) + (\alpha - 1)(2\arctan t + \pi))$. -/
def continuousLogGTilde (rPos rNeg mu1 mu2 t : ℝ) : ℂ :=
  (Real.log ‖bvpCoeffG rPos rNeg mu1 mu2 t‖ : ℂ) +
    Complex.I * ((Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t) +
      correctionFactorArg (vwAlpha rPos rNeg) t : ℝ) : ℂ)

lemma correctedCoeffGTilde_def (rPos rNeg mu1 mu2 t : ℝ) :
    correctedCoeffGTilde rPos rNeg mu1 mu2 t =
      correctionFactor (vwAlpha rPos rNeg) t * bvpCoeffG rPos rNeg mu1 mu2 t := by rfl

lemma continuousLogGTilde_def (rPos rNeg mu1 mu2 t : ℝ) :
    continuousLogGTilde rPos rNeg mu1 mu2 t =
      (Real.log ‖bvpCoeffG rPos rNeg mu1 mu2 t‖ : ℂ) +
        Complex.I * ((Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t) +
          correctionFactorArg (vwAlpha rPos rNeg) t : ℝ) : ℂ) := by rfl

/-- Exponential identity $\exp(\log \widetilde{G}(t)) = \widetilde{G}(t)$ for all
$t \in \mathbb{R}$. -/
theorem exp_continuousLogGTilde {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    (t : ℝ) :
    Complex.exp (continuousLogGTilde rPos rNeg mu1 mu2 t) =
      correctedCoeffGTilde rPos rNeg mu1 mu2 t := by
  have hG_ne : bvpCoeffG rPos rNeg mu1 mu2 t ≠ 0 :=
    Complex.slitPlane_ne_zero (bvpCoeffG_mem_slitPlane hrec t)
  simp only [continuousLogGTilde, correctedCoeffGTilde, correctionFactor_eq_exp_arg,
    Complex.ofReal_add, mul_add, ← add_assoc, Complex.exp_add]
  have hlogG : Complex.exp (Real.log ‖bvpCoeffG rPos rNeg mu1 mu2 t‖ : ℂ) *
      Complex.exp (Complex.I * (Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t) : ℂ)) =
      bvpCoeffG rPos rNeg mu1 mu2 t := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hG_ne),
      mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I]
  rw [hlogG]
  ring

/-- Global continuity of $\log \widetilde{G}$ on $\mathbb{R}$. -/
theorem continuous_continuousLogGTilde {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Continuous (continuousLogGTilde rPos rNeg mu1 mu2) := by
  unfold continuousLogGTilde correctionFactorArg
  have hG_cont := continuous_bvpCoeffG hrec
  have hG_ne : ∀ t : ℝ, ‖bvpCoeffG rPos rNeg mu1 mu2 t‖ ≠ 0 := fun t ↦
    norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (bvpCoeffG_mem_slitPlane hrec t))
  have hlog_norm : Continuous fun t : ℝ ↦ Real.log ‖bvpCoeffG rPos rNeg mu1 mu2 t‖ :=
    Continuous.log hG_cont.norm hG_ne
  have harg_cont := continuous_arg_bvpCoeffG hrec
  fun_prop

/-- Common limit value $\log \widetilde{G}(\pm\infty) =
\log \frac{\sqrt{1 + r_-^2}}{\sqrt{1 + r_+^2}} - i\pi(1 - \alpha)$ at both infinities. -/
def logGTildeLimit (rPos rNeg : ℝ) : ℂ :=
  (Real.log (Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2)) : ℂ) +
    Complex.I * ((-(Real.pi * (1 - vwAlpha rPos rNeg)) : ℝ) : ℂ)

lemma logGTildeLimit_def (rPos rNeg : ℝ) :
    logGTildeLimit rPos rNeg =
      (Real.log (Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2)) : ℂ) +
        Complex.I * ((-(Real.pi * (1 - vwAlpha rPos rNeg)) : ℝ) : ℂ) := by rfl

/-- Proposition 2.9 (right infinity):
$\lim_{t \to +\infty} \log \widetilde{G}(t) = \log \widetilde{G}(\infty)$. -/
theorem tendsto_continuousLogGTilde_atTop {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (continuousLogGTilde rPos rNeg mu1 mu2) atTop (𝓝 (logGTildeLimit rPos rNeg)) := by
  unfold continuousLogGTilde logGTildeLimit correctionFactorArg
  have hnorm_lim : Tendsto (fun t : ℝ ↦ Real.log ‖bvpCoeffG rPos rNeg mu1 mu2 t‖) atTop
      (𝓝 (Real.log (Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2)))) := by
    rw [← norm_bvpCoeffGAtTop rPos rNeg]
    refine (Real.continuousAt_log ?_).tendsto.comp
      (continuous_norm.tendsto _ |>.comp (tendsto_bvpCoeffG_atTop rPos rNeg mu1 mu2))
    rw [norm_bvpCoeffGAtTop]; positivity
  have harg_lim : Tendsto (fun t : ℝ ↦
      Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t) +
        (vwAlpha rPos rNeg - 1) * (2 * Real.arctan t + Real.pi)) atTop
      (𝓝 (-(Real.pi * (1 - vwAlpha rPos rNeg)))) := by
    have hat : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have h2 := (tendsto_arg_bvpCoeffG_atTop hrec).add
      ((tendsto_const_nhds (x := vwAlpha rPos rNeg - 1)).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hat).add (tendsto_const_nhds (x := Real.pi))))
    convert h2 using 2
    ring
  exact (Complex.continuous_ofReal.tendsto _ |>.comp hnorm_lim).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.tendsto _ |>.comp harg_lim))

/-- Proposition 2.9 (left infinity):
$\lim_{t \to -\infty} \log \widetilde{G}(t) = \log \widetilde{G}(\infty)$, matching $+\infty$. -/
theorem tendsto_continuousLogGTilde_atBot {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (continuousLogGTilde rPos rNeg mu1 mu2) atBot (𝓝 (logGTildeLimit rPos rNeg)) := by
  unfold continuousLogGTilde logGTildeLimit correctionFactorArg
  have hnorm_eq : ∀ t : ℝ,
      ‖bvpCoeffG rPos rNeg mu1 mu2 (-t)‖ = ‖bvpCoeffG rPos rNeg mu1 mu2 t‖ := by
    intro t; rw [bvpCoeffG_neg hrec t, Complex.norm_conj]
  have hnorm_lim : Tendsto (fun t : ℝ ↦ Real.log ‖bvpCoeffG rPos rNeg mu1 mu2 t‖) atBot
      (𝓝 (Real.log (Real.sqrt (1 + rNeg ^ 2) / Real.sqrt (1 + rPos ^ 2)))) := by
    rw [← norm_bvpCoeffGAtTop rPos rNeg]
    have htop_ne : ‖bvpCoeffGAtTop rPos rNeg‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero
        (bvpCoeffGAtTop_mem_slitPlane hrec.rPos_lt_rNeg))
    have h1 := ((Real.continuousAt_log htop_ne).tendsto.comp
      (continuous_norm.tendsto _ |>.comp (tendsto_bvpCoeffG_atTop rPos rNeg mu1 mu2))).comp
      Filter.tendsto_neg_atBot_atTop
    refine h1.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hnorm_eq]
  have harg_lim : Tendsto (fun t : ℝ ↦
      Complex.arg (bvpCoeffG rPos rNeg mu1 mu2 t) +
        (vwAlpha rPos rNeg - 1) * (2 * Real.arctan t + Real.pi)) atBot
      (𝓝 (-(Real.pi * (1 - vwAlpha rPos rNeg)))) := by
    have hat : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
    have h2 := (tendsto_arg_bvpCoeffG_atBot hrec).add
      ((tendsto_const_nhds (x := vwAlpha rPos rNeg - 1)).mul
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hat).add (tendsto_const_nhds (x := Real.pi))))
    convert h2 using 2
    ring
  exact (Complex.continuous_ofReal.tendsto _ |>.comp hnorm_lim).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.tendsto _ |>.comp harg_lim))

/-- Equality of left and right limits of $\widetilde{G}$ and $\log \widetilde{G}$ at $\pm\infty$
(Proposition 2.9). -/
theorem tendsto_correctedCoeffGTilde_both_infinities {rPos rNeg mu1 mu2 : ℝ}
    (hrec : IsRecurrent rPos rNeg mu1 mu2) :
    Tendsto (correctedCoeffGTilde rPos rNeg mu1 mu2) atTop
      (𝓝 (Complex.exp (logGTildeLimit rPos rNeg))) ∧
    Tendsto (correctedCoeffGTilde rPos rNeg mu1 mu2) atBot
      (𝓝 (Complex.exp (logGTildeLimit rPos rNeg))) := by
  refine ⟨?_, ?_⟩
  · exact ((Complex.continuous_exp.tendsto _).comp
      (tendsto_continuousLogGTilde_atTop hrec)).congr (exp_continuousLogGTilde hrec)
  · exact ((Complex.continuous_exp.tendsto _).comp
      (tendsto_continuousLogGTilde_atBot hrec)).congr (exp_continuousLogGTilde hrec)

end CorrectionAndLog

/-! ### 3. Continuous BVP and Growth Estimate
(Proposition 2.10 and Lemma 2.11) -/

section ContinuousBVPAndGrowth

/-- Upper-half-plane sectionally analytic function
$\psi_+(z) := (z + i)^{1 - \alpha} \varphi_+(z)$. -/
def psiPos (rPos rNeg : ℝ) (πPos : Measure ℝ) (z : ℂ) : ℂ :=
  (z + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) * varphiPos πPos z

/-- Lower-half-plane sectionally analytic function
$\psi_-(z) := e^{2\pi i(1 - \alpha)} (z - i)^{1 - \alpha} \varphi_-(z)$
using the principal branch of $(z - i)^{1 - \alpha}$ on $\{\mathrm{Im}(z) \le 0\}$ (so the factor
$e^{2\pi i(1 - \alpha)} (z - i)^{1 - \alpha}$ has argument $2\pi(1 - \alpha)$ as
$\mathrm{Re}(z) \to +\infty$ and $\pi(1 - \alpha)$ as $\mathrm{Re}(z) \to -\infty$). -/
def psiNeg (rPos rNeg : ℝ) (πNeg : Measure ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
    (z - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) * varphiNeg πNeg z

lemma psiPos_def (rPos rNeg : ℝ) (πPos : Measure ℝ) (z : ℂ) :
    psiPos rPos rNeg πPos z =
      (z + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) * varphiPos πPos z := by rfl

lemma psiNeg_def (rPos rNeg : ℝ) (πNeg : Measure ℝ) (z : ℂ) :
    psiNeg rPos rNeg πNeg z =
      Complex.exp (2 * Real.pi * Complex.I * ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) *
        (z - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ) * varphiNeg πNeg z := by rfl

lemma add_I_mem_slitPlane_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    z + Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp; linarith

lemma sub_I_mem_slitPlane_of_im_nonpos {z : ℂ} (hz : z.im ≤ 0) :
    z - Complex.I ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp; linarith

private lemma differentiableAt_cpow_const_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) (c : ℂ) :
    DifferentiableAt ℂ (fun u : ℂ ↦ u ^ c) w := by
  have h_eq : (fun u : ℂ ↦ u ^ c) =ᶠ[𝓝 w] fun u ↦ Complex.exp (Complex.log u * c) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with u hu
    exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu) c
  exact (((Complex.hasDerivAt_log hw).differentiableAt.mul_const c).cexp).congr_of_eventuallyEq h_eq

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (r : ℝ) :
    ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, mul_re, Complex.log_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

/-- Analyticity of $\psi_+$ on $\{\mathrm{Im}(z) > 0\}$ and continuity on
$\{\mathrm{Im}(z) \ge 0\}$ (Proposition 2.10). -/
theorem differentiableOn_and_continuousOn_psiPos (rPos rNeg : ℝ)
    {πPos : Measure ℝ} [IsFiniteMeasure πPos]
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis) :
    DifferentiableOn ℂ (psiPos rPos rNeg πPos) {z : ℂ | 0 < z.im} ∧
    ContinuousOn (psiPos rPos rNeg πPos) {z : ℂ | 0 ≤ z.im} := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hdiff1 : DifferentiableAt ℂ
        (fun u : ℂ ↦ (u + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) z :=
      (differentiableAt_cpow_const_slitPlane (add_I_mem_slitPlane_of_im_nonneg hz.le) _).comp z
        (differentiableAt_id.add (differentiableAt_const _))
    exact hdiff1.differentiableWithinAt.mul (differentiableOn_varphiPos hsuppPos z hz)
  · refine ContinuousOn.mul ?_ (continuousOn_varphiPos hsuppPos)
    intro z hz
    have hdiff1 : DifferentiableAt ℂ
        (fun u : ℂ ↦ (u + Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) z :=
      (differentiableAt_cpow_const_slitPlane (add_I_mem_slitPlane_of_im_nonneg hz) _).comp z
        (differentiableAt_id.add (differentiableAt_const _))
    exact hdiff1.continuousAt.continuousWithinAt

/-- Analyticity of $\psi_-$ on $\{\mathrm{Im}(z) < 0\}$ and continuity on
$\{\mathrm{Im}(z) \le 0\}$ (Proposition 2.10). -/
theorem differentiableOn_and_continuousOn_psiNeg (rPos rNeg : ℝ)
    {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis) :
    DifferentiableOn ℂ (psiNeg rPos rNeg πNeg) {z : ℂ | z.im < 0} ∧
    ContinuousOn (psiNeg rPos rNeg πNeg) {z : ℂ | z.im ≤ 0} := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hdiff1 : DifferentiableAt ℂ
        (fun u : ℂ ↦ (u - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) z :=
      (differentiableAt_cpow_const_slitPlane (sub_I_mem_slitPlane_of_im_nonpos hz.le) _).comp z
        (differentiableAt_id.sub (differentiableAt_const _))
    exact (hdiff1.const_mul _).differentiableWithinAt.mul (differentiableOn_varphiNeg hsuppNeg z hz)
  · refine ContinuousOn.mul ?_ (continuousOn_varphiNeg hsuppNeg)
    intro z hz
    have hdiff1 : DifferentiableAt ℂ
        (fun u : ℂ ↦ (u - Complex.I) ^ ((1 - vwAlpha rPos rNeg : ℝ) : ℂ)) z :=
      (differentiableAt_cpow_const_slitPlane (sub_I_mem_slitPlane_of_im_nonpos hz) _).comp z
        (differentiableAt_id.sub (differentiableAt_const _))
    exact (hdiff1.const_mul _).continuousAt.continuousWithinAt

/-- Exact branch identity on $\mathbb{R}$:
$(t + i)^{1 - \alpha} = \varepsilon_\alpha(t) e^{2\pi i(1 - \alpha)} (t - i)^{1 - \alpha}$
for all $t \in \mathbb{R}$. -/
theorem real_cpow_add_I_eq_correctionFactor_mul_cpow_sub_I (α t : ℝ) :
    ((t : ℂ) + Complex.I) ^ ((1 - α : ℝ) : ℂ) =
      correctionFactor α t *
        (Complex.exp (2 * Real.pi * Complex.I * ((1 - α : ℝ) : ℂ)) *
          ((t : ℂ) - Complex.I) ^ ((1 - α : ℝ) : ℂ)) := by
  have h_add_ne : (t : ℂ) + Complex.I ≠ 0 :=
    Complex.slitPlane_ne_zero (add_I_mem_slitPlane_of_im_nonneg (by simp))
  have h_sub_ne : (t : ℂ) - Complex.I ≠ 0 :=
    Complex.slitPlane_ne_zero (sub_I_mem_slitPlane_of_im_nonpos (by simp))
  have hnorm_eq : ‖(t : ℂ) + Complex.I‖ = ‖(t : ℂ) - Complex.I‖ := by
    simp only [Complex.norm_def, Complex.normSq_apply, add_re, sub_re, ofReal_re, I_re, add_zero,
      sub_zero, add_im, sub_im, ofReal_im, I_im, zero_add, zero_sub, mul_neg, mul_one, neg_neg]
  have harg_add : Complex.arg ((t : ℂ) + Complex.I) = Real.pi / 2 - Real.arctan t := by
    have hnorm : ‖(t : ℂ) + Complex.I‖ = Real.sqrt (1 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add, mul_one]
      congr 1; ring
    have hpolar : (‖(t : ℂ) + Complex.I‖ : ℂ) *
        (Real.cos (deltaPos t) + Real.sin (deltaPos t) * Complex.I) = (t : ℂ) + Complex.I := by
      rw [hnorm, cos_deltaPos, sin_deltaPos]
      have hsq : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      apply Complex.ext <;> simp <;> field_simp [hsq]
    have hmem := deltaPos_mem_Ioo t
    have harg := Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr h_add_ne)
      ⟨by linarith [hmem.1, Real.pi_pos], hmem.2.le⟩
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at harg
    rw [← hpolar, harg, deltaPos_def]
  have harg_sub : Complex.arg ((t : ℂ) - Complex.I) = -(Real.pi / 2 - Real.arctan t) := by
    have hconj : (t : ℂ) - Complex.I = starRingEnd ℂ ((t : ℂ) + Complex.I) := by
      simp [sub_eq_add_neg]
    have hne_pi : Complex.arg ((t : ℂ) + Complex.I) ≠ Real.pi := by
      rw [harg_add]; linarith [Real.neg_pi_div_two_lt_arctan t]
    rw [hconj, Complex.arg_conj, ite_eq_right hne_pi, harg_add]
  rw [Complex.cpow_def_of_ne_zero h_add_ne, Complex.cpow_def_of_ne_zero h_sub_ne,
    Complex.log, Complex.log, hnorm_eq, harg_add, harg_sub,
    correctionFactor_eq_exp_arg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [correctionFactorArg, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Proposition 2.10 (Continuous BVP boundary condition): for all $t \in \mathbb{R}$,
$$\psi_+(t) = \widetilde{G}(t)\,\psi_-(t).$$ -/
theorem continuous_bvp {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    {πPos πNeg : Measure ℝ} [IsFiniteMeasure πPos] [IsFiniteMeasure πNeg]
    (hsupp : ∀ᵐ p ∂πMeasure, p ∈ upperHalfPlane2D)
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis)
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure πPos πNeg)
    (t : ℝ) :
    psiPos rPos rNeg πPos t =
      correctedCoeffGTilde rPos rNeg mu1 mu2 t * psiNeg rPos rNeg πNeg t := by
  simp only [psiPos, psiNeg, correctedCoeffGTilde]
  rw [discontinuous_bvp hrec hsupp hsuppPos hsuppNeg hbar t,
    real_cpow_add_I_eq_correctionFactor_mul_cpow_sub_I]
  ring

/-- Lemma 2.11 (upper half-plane): $\psi_+(z) = o(|z|)$ as $|z| \to \infty$ in
$\{\mathrm{Im}(z) \ge 0\}$. -/
theorem psiPos_sublinear_growth {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πPos : Measure ℝ} [IsFiniteMeasure πPos]
    (hsuppPos : ∀ᵐ u ∂πPos, u ∈ posAxis) :
    Tendsto (fun z : {z : ℂ // 0 ≤ z.im} ↦ ‖psiPos rPos rNeg πPos z‖ / ‖(z : ℂ)‖)
      (comap (fun z : {z : ℂ // 0 ≤ z.im} ↦ ‖(z : ℂ)‖) atTop) (𝓝 0) := by
  set α := vwAlpha rPos rNeg
  have hα : α ∈ Ioo 0 1 := hrec.vwAlpha_mem_Ioo
  have h_bound : ∀ z : {z : ℂ // 0 ≤ z.im},
      ‖psiPos rPos rNeg πPos z‖ ≤
        (‖(z : ℂ)‖ + 1) ^ (1 - α) * πPos.real univ := by
    intro z
    have h_add_ne : (z : ℂ) + Complex.I ≠ 0 :=
      Complex.slitPlane_ne_zero (add_I_mem_slitPlane_of_im_nonneg z.2)
    simp only [psiPos, norm_mul]
    rw [norm_cpow_ofReal_of_ne_zero h_add_ne]
    have hnorm_le : ‖(z : ℂ) + Complex.I‖ ≤ ‖(z : ℂ)‖ + 1 := by
      simpa using norm_add_le (z : ℂ) Complex.I
    have hrpow : ‖(z : ℂ) + Complex.I‖ ^ (1 - α) ≤ (‖(z : ℂ)‖ + 1) ^ (1 - α) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith [hα.2])
    have hphi : ‖varphiPos πPos z‖ ≤ πPos.real univ := by
      rw [varphiPos_def]
      exact norm_lateralLaplacePos_le hsuppPos (by
        simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, Left.neg_nonpos_iff]
        exact z.2)
    exact mul_le_mul hrpow hphi (norm_nonneg _) (by positivity)
  refine squeeze_zero_norm'
    (a := fun z : {z : ℂ // 0 ≤ z.im} ↦ (2 ^ (1 - α) * πPos.real univ) * ‖(z : ℂ)‖ ^ (-α)) ?_ ?_
  · filter_upwards [(tendsto_comap (f := fun z : {z : ℂ // 0 ≤ z.im} ↦ ‖(z : ℂ)‖)).eventually
      (eventually_ge_atTop (1 : ℝ))] with z hz1
    have hz_pos : 0 < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one hz1
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _), abs_of_pos hz_pos]
    calc ‖psiPos rPos rNeg πPos z‖ / ‖(z : ℂ)‖
      _ ≤ ((‖(z : ℂ)‖ + 1) ^ (1 - α) * πPos.real univ) / ‖(z : ℂ)‖ :=
          div_le_div_of_nonneg_right (h_bound z) hz_pos.le
      _ ≤ ((2 * ‖(z : ℂ)‖) ^ (1 - α) * πPos.real univ) / ‖(z : ℂ)‖ := by
          gcongr
          · exact sub_nonneg.mpr hα.2.le
          · linarith
      _ = (2 ^ (1 - α) * πPos.real univ) * ‖(z : ℂ)‖ ^ (-α) := by
          rw [Real.mul_rpow (by norm_num) hz_pos.le,
            show (1 - α : ℝ) = (-α) + 1 by ring,
            Real.rpow_add hz_pos, Real.rpow_one]
          field_simp [hz_pos.ne']
  · have hlim_r : Tendsto (fun r : ℝ ↦ (2 ^ (1 - α) * πPos.real univ) * r ^ (-α)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hα.1)
    exact hlim_r.comp (tendsto_comap (f := fun z : {z : ℂ // 0 ≤ z.im} ↦ ‖(z : ℂ)‖))

/-- Lemma 2.11 (lower half-plane): $\psi_-(z) = o(|z|)$ as $|z| \to \infty$ in
$\{\mathrm{Im}(z) \le 0\}$. -/
theorem psiNeg_sublinear_growth {rPos rNeg mu1 mu2 : ℝ} (hrec : IsRecurrent rPos rNeg mu1 mu2)
    {πNeg : Measure ℝ} [IsFiniteMeasure πNeg]
    (hsuppNeg : ∀ᵐ u ∂πNeg, u ∈ negAxis) :
    Tendsto (fun z : {z : ℂ // z.im ≤ 0} ↦ ‖psiNeg rPos rNeg πNeg z‖ / ‖(z : ℂ)‖)
      (comap (fun z : {z : ℂ // z.im ≤ 0} ↦ ‖(z : ℂ)‖) atTop) (𝓝 0) := by
  set α := vwAlpha rPos rNeg
  have hα : α ∈ Ioo 0 1 := hrec.vwAlpha_mem_Ioo
  have h_bound : ∀ z : {z : ℂ // z.im ≤ 0},
      ‖psiNeg rPos rNeg πNeg z‖ ≤
        (‖(z : ℂ)‖ + 1) ^ (1 - α) * πNeg.real univ := by
    intro z
    have h_sub_ne : (z : ℂ) - Complex.I ≠ 0 :=
      Complex.slitPlane_ne_zero (sub_I_mem_slitPlane_of_im_nonpos z.2)
    simp only [psiNeg, norm_mul]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 - α : ℝ) : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 - α : ℝ) : ℂ) =
        ((2 * Real.pi * (1 - α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul, norm_cpow_ofReal_of_ne_zero h_sub_ne]
    have hnorm_le : ‖(z : ℂ) - Complex.I‖ ≤ ‖(z : ℂ)‖ + 1 := by
      simpa using norm_sub_le (z : ℂ) Complex.I
    have hrpow : ‖(z : ℂ) - Complex.I‖ ^ (1 - α) ≤ (‖(z : ℂ)‖ + 1) ^ (1 - α) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith [hα.2])
    have hphi : ‖varphiNeg πNeg z‖ ≤ πNeg.real univ := by
      rw [varphiNeg_def]
      exact norm_lateralLaplaceNeg_le hsuppNeg (by
        simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, Left.nonneg_neg_iff]
        exact z.2)
    exact mul_le_mul hrpow hphi (norm_nonneg _) (by positivity)
  refine squeeze_zero_norm'
    (a := fun z : {z : ℂ // z.im ≤ 0} ↦ (2 ^ (1 - α) * πNeg.real univ) * ‖(z : ℂ)‖ ^ (-α)) ?_ ?_
  · filter_upwards [(tendsto_comap (f := fun z : {z : ℂ // z.im ≤ 0} ↦ ‖(z : ℂ)‖)).eventually
      (eventually_ge_atTop (1 : ℝ))] with z hz1
    have hz_pos : 0 < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one hz1
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _), abs_of_pos hz_pos]
    calc ‖psiNeg rPos rNeg πNeg z‖ / ‖(z : ℂ)‖
      _ ≤ ((‖(z : ℂ)‖ + 1) ^ (1 - α) * πNeg.real univ) / ‖(z : ℂ)‖ :=
          div_le_div_of_nonneg_right (h_bound z) hz_pos.le
      _ ≤ ((2 * ‖(z : ℂ)‖) ^ (1 - α) * πNeg.real univ) / ‖(z : ℂ)‖ := by
          gcongr
          · exact sub_nonneg.mpr hα.2.le
          · linarith
      _ = (2 ^ (1 - α) * πNeg.real univ) * ‖(z : ℂ)‖ ^ (-α) := by
          rw [Real.mul_rpow (by norm_num) hz_pos.le,
            show (1 - α : ℝ) = (-α) + 1 by ring,
            Real.rpow_add hz_pos, Real.rpow_one]
          field_simp [hz_pos.ne']
  · have hlim_r : Tendsto (fun r : ℝ ↦ (2 ^ (1 - α) * πNeg.real univ) * r ^ (-α)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hα.1)
    exact hlim_r.comp (tendsto_comap (f := fun z : {z : ℂ // z.im ≤ 0} ↦ ‖(z : ℂ)‖))

end ContinuousBVPAndGrowth

end Papers.arxiv_2604_27951
