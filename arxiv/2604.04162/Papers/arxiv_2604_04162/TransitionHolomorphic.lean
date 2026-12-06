module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.Defs
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Complex.HalfPlaneSpace.VerticalHalfStrip
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralInversion
import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralVerticalDecay
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Holomorphic and Finite-Pole Transition Formulas

This module formalizes Section 3 (`lem:prehol`, `thm:hol`, `cor:finitepoles`) of
Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- uniform vertical-strip bounds for $F(s)/s$ via Phragmén–Lindelöf (`lem_prehol`,
  `lem_prehol_of_finite_poles`),
- equality of the left and right determining functions $\mu_l = \mu_r$ when $F$ is holomorphic
  on $\Omega_{a, b}$ (`thm_hol`, `eq_of_isLaplacePair_of_differentiableOn`),
- the finite-pole transition formula expressing $\mu_r(t) - \mu_l(t)$ as the sum of residues of
  $(e^{s t} - 1) F(s) / s$ on the separatrix (`cor_finitepoles`,
  `cor_finitepoles_of_separatrix`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Lemma 3.1 (L200–224): `lem_prehol`, `lem_prehol_of_finite_poles`.
  - Theorem 3.2 (L226–297): `thm_hol`, `eq_of_isLaplacePair_of_differentiableOn`.
  - Corollary 3.3 (L299–334): `cor_finitepoles`,
    `cor_finitepoles_of_separatrix`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

private lemma convex_verticalStrip (a b : EReal) : Convex ℝ (verticalStrip a b) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_verticalStrip_iff] at hx hy ⊢
  have hre : (u • x + v • y).re = u * x.re + v * y.re := by simp
  rw [hre]
  have hmin : min x.re y.re ≤ u * x.re + v * y.re := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left x.re y.re) hu
    have h2 := mul_le_mul_of_nonneg_left (min_le_right x.re y.re) hv
    linarith [show (u + v) * min x.re y.re = min x.re y.re by rw [huv, one_mul]]
  have hmax : u * x.re + v * y.re ≤ max x.re y.re := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left x.re y.re) hu
    have h2 := mul_le_mul_of_nonneg_left (le_max_right x.re y.re) hv
    linarith [show (u + v) * max x.re y.re = max x.re y.re by rw [huv, one_mul]]
  constructor
  · refine lt_of_lt_of_le ?_ (EReal.coe_le_coe_iff.2 hmin)
    rcases le_total x.re y.re with hxy | hyx
    · simpa [min_eq_left hxy] using hx.1
    · simpa [min_eq_right hyx] using hy.1
  · refine lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hmax) ?_
    rcases le_total x.re y.re with hxy | hyx
    · simpa [max_eq_right hxy] using hy.2
    · simpa [max_eq_left hyx] using hx.2

private lemma vertical_line_ne_zero (x y : ℝ) (hx : x ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
  exact hx hre

private lemma continuous_div_on_vertical_line {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ)
    (hF : BilateralLaplace.HasBilateralLaplaceOnStrip μ a b F)
    {x : ℝ} (hx : x ≠ 0) (hxa : a < (x : EReal)) (hxb : (x : EReal) < b) :
    Continuous (fun y : ℝ ↦
      F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hdiff : DifferentiableOn ℂ F (verticalStrip a b) := by
    simpa only [verticalStrip_def] using BilateralLaplace.differentiableOn_strip hμ hF
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  have hs : (x : ℂ) + (y : ℂ) * Complex.I ∈ verticalStrip a b := by
    rw [mem_verticalStrip_iff]
    simpa using ⟨hxa, hxb⟩
  have hFs : ContinuousAt F ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (hdiff.differentiableAt ((isOpen_verticalStrip a b).mem_nhds hs)).continuousAt
  have hline : ContinuousAt (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * Complex.I) y :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  have hcomp : ContinuousAt (fun u : ℝ ↦ F ((x : ℂ) + (u : ℂ) * Complex.I)) y :=
    ContinuousAt.comp (f := fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * Complex.I) hFs hline
  exact hcomp.div hline (vertical_line_ne_zero x y hx)

private lemma bound_div_on_vertical_line {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ)
    (hF : BilateralLaplace.HasBilateralLaplaceOnStrip μ a b F)
    {x : ℝ} (hx : x ≠ 0) (hxa : a < (x : EReal)) (hxb : (x : EReal) < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ,
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨Y, hY0, hY⟩ :=
    BilateralLaplace.tendsto_div_im_uniform_of_hasBilateralLaplaceOnStrip
      hμ hF hxa le_rfl hxb zero_lt_one
  have hcont : ContinuousOn
      (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I))
      (Icc (-Y) Y) :=
    (continuous_div_on_vertical_line hμ hF hx hxa hxb).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left 1 C), fun y ↦ ?_⟩
  by_cases hy : Y < |y|
  · have hy_pos : 0 < |y| := hY0.trans hy
    have hlt := hY x ⟨le_rfl, le_rfl⟩ y hy
    have him : |y| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    have hdiv : ‖F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ‖F ((x : ℂ) + (y : ℂ) * Complex.I) / (y : ℂ)‖ := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hy_pos him
    exact (hdiv.trans hlt.le).trans (le_max_left 1 C)
  · have hy_mem : y ∈ Icc (-Y) Y := abs_le.mp (le_of_not_gt hy)
    exact (hC y hy_mem).trans (le_max_right 1 C)

private lemma lem_prehol_of_finite_poles_at {a c b : ℝ}
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {δ : ℝ} (_hδ0 : 0 < δ) (hδa : a < c - δ) (hδb : c + δ < b) (hδc : c ≠ 0 → δ < |c|) :
    ∃ R₀ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ R : ℝ, R₀ ≤ R → ∀ x ∈ Icc (c - δ) (c + δ),
      ‖F ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ M ∧
        ‖F ((x : ℂ) - (R : ℂ) * Complex.I) / ((x : ℂ) - (R : ℂ) * Complex.I)‖ ≤ M := by
  have hcl_ne : c - δ ≠ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · linarith
    · have := hδc hc.ne'
      rw [abs_of_pos hc] at this
      linarith
  have hcr_ne : c + δ ≠ 0 := by
    rcases le_or_gt 0 c with hc | hc
    · linarith
    · have := hδc hc.ne
      rw [abs_of_neg hc] at this
      linarith
  obtain ⟨M_L, _, hML⟩ := bound_div_on_vertical_line hLP.lbv_left hLP.rep_left hcl_ne
    (EReal.coe_lt_coe_iff.2 hδa) (EReal.coe_lt_coe_iff.2 (by linarith))
  obtain ⟨M_R, _, hMR⟩ := bound_div_on_vertical_line hLP.lbv_right hLP.rep_right hcr_ne
    (EReal.coe_lt_coe_iff.2 (by linarith)) (EReal.coe_lt_coe_iff.2 hδb)
  obtain ⟨A, hA, B, hB, Y, hY, K, hK0, hK, hbd⟩ := hPL.exists_bound
  let R₀ : ℝ := max Y (max 1 (∑ p ∈ P, |p| + 1))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
  have hYR₀ : Y ≤ R₀ := le_max_left _ _
  have h1R₀ : 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hp_lt_R₀ : ∀ p ∈ P, |p| < R₀ := fun p hp ↦ by
    have hs : |p| ≤ ∑ q ∈ P, |q| := Finset.single_le_sum (fun q _ ↦ abs_nonneg q) hp
    exact lt_of_lt_of_le (by linarith) ((le_max_right 1 _).trans (le_max_right Y _))
  have hK_strip : K < Real.pi / ((c + δ) - (c - δ)) := by
    have hba : |b - a| = b - a := abs_of_pos (by linarith)
    rw [hba] at hK
    exact hK.trans (div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith))
  have hAn_strip : ∀ z : ℂ, c - δ ≤ z.re → z.re ≤ c + δ → R₀ ≤ |z.im| →
      AnalyticAt ℂ F z ∧ z ≠ 0 := fun z hz1 hz2 hzim ↦ by
    have hz_mem : z ∈ verticalStrip (a : EReal) (b : EReal) := by
      rw [mem_verticalStrip_iff]
      exact ⟨EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hz_ne : z ≠ 0 := by
      intro h0
      have him0 : |z.im| = 0 := by simp [h0]
      linarith
    refine ⟨hAn z hz_mem fun p hp heq ↦ ?_, hz_ne⟩
    have him : |z.im| = |p| := by
      have : z.im = p := by simpa using congrArg Complex.im heq
      rw [this]
    linarith [hp_lt_R₀ p hp]
  have hcont_top : ContinuousOn
      (fun x : ℝ ↦ F ((x : ℂ) + (R₀ : ℂ) * Complex.I) / ((x : ℂ) + (R₀ : ℂ) * Complex.I))
      (Icc (c - δ) (c + δ)) := fun x hx ↦ by
    have hz := hAn_strip ((x : ℂ) + (R₀ : ℂ) * Complex.I)
      (by simpa using hx.1) (by simpa using hx.2) (by simp [abs_of_pos hR₀_pos])
    have hlin : ContinuousAt (fun u : ℝ ↦ (u : ℂ) + (R₀ : ℂ) * Complex.I) x :=
      (Complex.continuous_ofReal.add continuous_const).continuousAt
    have hcomp : ContinuousAt (fun u : ℝ ↦ F ((u : ℂ) + (R₀ : ℂ) * Complex.I)) x :=
      ContinuousAt.comp (f := fun u : ℝ ↦ (u : ℂ) + (R₀ : ℂ) * Complex.I) hz.1.continuousAt hlin
    exact (hcomp.div hlin hz.2).continuousWithinAt
  have hcont_bot : ContinuousOn
      (fun x : ℝ ↦ F ((x : ℂ) - (R₀ : ℂ) * Complex.I) / ((x : ℂ) - (R₀ : ℂ) * Complex.I))
      (Icc (c - δ) (c + δ)) := fun x hx ↦ by
    have hz := hAn_strip ((x : ℂ) - (R₀ : ℂ) * Complex.I)
      (by simpa using hx.1) (by simpa using hx.2) (by simp [abs_of_pos hR₀_pos])
    have hlin : ContinuousAt (fun u : ℝ ↦ (u : ℂ) - (R₀ : ℂ) * Complex.I) x :=
      (Complex.continuous_ofReal.sub continuous_const).continuousAt
    have hcomp : ContinuousAt (fun u : ℝ ↦ F ((u : ℂ) - (R₀ : ℂ) * Complex.I)) x :=
      ContinuousAt.comp (f := fun u : ℝ ↦ (u : ℂ) - (R₀ : ℂ) * Complex.I) hz.1.continuousAt hlin
    exact (hcomp.div hlin hz.2).continuousWithinAt
  obtain ⟨M_top, hMtop⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_top
  obtain ⟨M_bot, hMbot⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_bot
  let M : ℝ := max 1 (max (max M_L M_R) (max M_top M_bot))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hML_M : M_L ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMR_M : M_R ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMtop_M : M_top ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMbot_M : M_bot ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdiff_up : DiffContOnCl ℂ (fun s : ℂ ↦ F s / s)
      {z : ℂ | c - δ < z.re ∧ z.re < c + δ ∧ R₀ < z.im} := by
    let C : Set ℂ :=
      Complex.re ⁻¹' Ici (c - δ) ∩ (Complex.re ⁻¹' Iic (c + δ) ∩ Complex.im ⁻¹' Ici R₀)
    have hC_closed : IsClosed C :=
      (isClosed_Ici.preimage Complex.continuous_re).inter
        ((isClosed_Iic.preimage Complex.continuous_re).inter
          (isClosed_Ici.preimage Complex.continuous_im))
    have hsub : closure {z : ℂ | c - δ < z.re ∧ z.re < c + δ ∧ R₀ < z.im} ⊆ C :=
      closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hC_closed
    have hC_diff : ∀ z ∈ C, DifferentiableAt ℂ (fun s : ℂ ↦ F s / s) z := fun z hz ↦ by
      have hzim : R₀ ≤ z.im := hz.2.2
      have hza := hAn_strip z hz.1 hz.2.1 (by rwa [abs_of_nonneg (hR₀_pos.le.trans hzim)])
      exact hza.1.differentiableAt.div differentiableAt_id hza.2
    exact ⟨fun z hz ↦ (hC_diff z ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩).differentiableWithinAt,
      fun z hz ↦ (hC_diff z (hsub hz)).continuousAt.continuousWithinAt⟩
  have hdiff_lo : DiffContOnCl ℂ (fun s : ℂ ↦ F s / s)
      {z : ℂ | c - δ < z.re ∧ z.re < c + δ ∧ z.im < -R₀} := by
    let C : Set ℂ :=
      Complex.re ⁻¹' Ici (c - δ) ∩ (Complex.re ⁻¹' Iic (c + δ) ∩ Complex.im ⁻¹' Iic (-R₀))
    have hC_closed : IsClosed C :=
      (isClosed_Ici.preimage Complex.continuous_re).inter
        ((isClosed_Iic.preimage Complex.continuous_re).inter
          (isClosed_Iic.preimage Complex.continuous_im))
    have hsub : closure {z : ℂ | c - δ < z.re ∧ z.re < c + δ ∧ z.im < -R₀} ⊆ C :=
      closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hC_closed
    have hC_diff : ∀ z ∈ C, DifferentiableAt ℂ (fun s : ℂ ↦ F s / s) z := fun z hz ↦ by
      have hzim : z.im ≤ -R₀ := hz.2.2
      have habs : R₀ ≤ |z.im| := by
        rw [abs_of_nonpos (hzim.trans (neg_nonpos.2 hR₀_pos.le))]
        linarith
      have hza := hAn_strip z hz.1 hz.2.1 habs
      exact hza.1.differentiableAt.div differentiableAt_id hza.2
    exact ⟨fun z hz ↦ (hC_diff z ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩).differentiableWithinAt,
      fun z hz ↦ (hC_diff z (hsub hz)).continuousAt.continuousWithinAt⟩
  have hpl_up := PhragmenLindelof.vertical_half_strip_upper (f := fun s ↦ F s / s)
    (a := c - δ) (b := c + δ) (d := R₀) (M := M) (K := K) (A := A) (B := B)
    (by linarith) hK_strip hdiff_up
    (fun z hz _ ↦ by
      have hzeq : z = ((c - δ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
        simpa [hz] using (Complex.re_add_im z).symm
      rw [hzeq]
      exact (hML z.im).trans hML_M)
    (fun z hz _ ↦ by
      have hzeq : z = ((c + δ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
        simpa [hz] using (Complex.re_add_im z).symm
      rw [hzeq]
      exact (hMR z.im).trans hMR_M)
    (fun z hz1 hz2 hzd ↦ by
      have hzeq : z = (z.re : ℂ) + (R₀ : ℂ) * Complex.I := by
        simpa [hzd] using (Complex.re_add_im z).symm
      rw [hzeq]
      exact (hMtop z.re ⟨hz1, hz2⟩).trans hMtop_M)
    (fun z hz1 hz2 hzd ↦ by
      have h1z : 1 ≤ ‖z‖ := h1R₀.trans (hzd.le.trans (by
        simpa [abs_of_pos (hR₀_pos.trans hzd)] using Complex.abs_im_le_norm z))
      have hdiv : ‖F z / z‖ ≤ ‖F z‖ := by
        rw [norm_div]
        exact div_le_self (norm_nonneg _) h1z
      have hzeq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
      calc ‖F z / z‖ ≤ ‖F z‖ := hdiv
        _ = ‖F ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ := by rw [hzeq]
        _ ≤ A * Real.exp (B * Real.exp (K * |z.im|)) := hbd z.re ⟨by linarith, by linarith⟩ z.im
            (by rw [abs_of_pos (hR₀_pos.trans hzd)]; exact hYR₀.trans hzd.le))
  have hpl_lo := PhragmenLindelof.vertical_half_strip_lower (f := fun s ↦ F s / s)
    (a := c - δ) (b := c + δ) (d := -R₀) (M := M) (K := K) (A := A) (B := B)
    (by linarith) hK_strip hdiff_lo
    (fun z hz _ ↦ by
      have hzeq : z = ((c - δ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
        simpa [hz] using (Complex.re_add_im z).symm
      rw [hzeq]
      exact (hML z.im).trans hML_M)
    (fun z hz _ ↦ by
      have hzeq : z = ((c + δ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
        simpa [hz] using (Complex.re_add_im z).symm
      rw [hzeq]
      exact (hMR z.im).trans hMR_M)
    (fun z hz1 hz2 hzd ↦ by
      have hzeq : z = (z.re : ℂ) - (R₀ : ℂ) * Complex.I := by
        have := (Complex.re_add_im z).symm
        rw [hzd, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at this
        exact this
      rw [hzeq]
      exact (hMbot z.re ⟨hz1, hz2⟩).trans hMbot_M)
    (fun z hz1 hz2 hzd ↦ by
      have him_pos : R₀ < |z.im| := by
        rw [abs_of_neg (hzd.trans (neg_lt_zero.2 hR₀_pos))]
        linarith
      have h1z : 1 ≤ ‖z‖ := h1R₀.trans (him_pos.le.trans (Complex.abs_im_le_norm z))
      have hdiv : ‖F z / z‖ ≤ ‖F z‖ := by
        rw [norm_div]
        exact div_le_self (norm_nonneg _) h1z
      have hzeq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
      calc ‖F z / z‖ ≤ ‖F z‖ := hdiv
        _ = ‖F ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ := by rw [hzeq]
        _ ≤ A * Real.exp (B * Real.exp (K * |z.im|)) :=
            hbd z.re ⟨by linarith, by linarith⟩ z.im (hYR₀.trans him_pos.le))
  refine ⟨R₀, hR₀_pos, M, hM_pos, fun R hR x hx ↦ ⟨?_, ?_⟩⟩
  · exact hpl_up ((x : ℂ) + (R : ℂ) * Complex.I) (by simpa using hx.1)
      (by simpa using hx.2) (by simpa using hR)
  · exact hpl_lo ((x : ℂ) - (R : ℂ) * Complex.I) (by simpa using hx.1)
      (by simpa using hx.2) (by simpa using neg_le_neg hR)

/-- **Uniform Phragmén–Lindelöf quotient bound with finitely many separatrix poles**
(`lem:prehol`, generalized to allow finite pole set $P$ on $\mathrm{Re}\,s = 0$): for a Laplace
pair $(\mu_l, \mu_r)$ on $\Omega_{a, b}$ ($a < 0 < b$) satisfying `SatisfiesPLCondition F a b`
and analytic away from $\{i p : p \in P\}$, $|F(x \pm i R) / (x \pm i R)| \le M$ uniformly for
$|x| \le \delta$ and $R \ge R_0$. -/
theorem lem_prehol_of_finite_poles {a b : ℝ} (_ha : a < 0) (_hb : 0 < b)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < min (-a) (min b 1)) :
    ∃ R₀ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ R : ℝ, R₀ ≤ R → ∀ x ∈ Icc (-δ) δ,
      ‖F ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ M ∧
        ‖F ((x : ℂ) - (R : ℂ) * Complex.I) / ((x : ℂ) - (R : ℂ) * Complex.I)‖ ≤ M := by
  have h1 : a < 0 - δ := by linarith [lt_of_lt_of_le hδ (min_le_left (-a) (min b 1))]
  have h2 : 0 + δ < b := by
    linarith [lt_of_lt_of_le hδ ((min_le_right (-a) (min b 1)).trans (min_le_left b 1))]
  simpa using lem_prehol_of_finite_poles_at hLP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp)) hδ0 h1 h2 (fun h ↦ absurd rfl h)

/-- **Uniform Phragmén–Lindelöf quotient bound** (`lem:prehol`): for a holomorphic Laplace pair
$(\mu_l, \mu_r)$ on $\Omega_{a, b}$ ($a < 0 < b$) satisfying `SatisfiesPLCondition F a b`, there
exist $R_0 > 0$ and $M > 0$ such that $|F(x \pm i R) / (x \pm i R)| \le M$ for all $R \ge R_0$
and $|x| \le \delta$. -/
theorem lem_prehol {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b)
    (hF : DifferentiableOn ℂ F (verticalStrip (a : EReal) (b : EReal)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < min (-a) (min b 1)) :
    ∃ R₀ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ R : ℝ, R₀ ≤ R → ∀ x ∈ Icc (-δ) δ,
      ‖F ((x : ℂ) + (R : ℂ) * Complex.I) / ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ M ∧
        ‖F ((x : ℂ) - (R : ℂ) * Complex.I) / ((x : ℂ) - (R : ℂ) * Complex.I)‖ ≤ M :=
  lem_prehol_of_finite_poles ha hb hLP hPL (P := ∅)
    (fun _ hs _ ↦ hF.analyticAt ((isOpen_verticalStrip _ _).mem_nhds hs)) hδ0 hδ

private lemma tendsto_inversion_contour_sub_zero {μ : ℝ → ℂ} {a b : EReal} {F : ℂ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) (hμ_norm : Function.IsMidpointNormalized μ)
    (hF : BilateralLaplace.HasBilateralLaplaceOnStrip μ a b F) {x : ℝ} (hx : x ≠ 0)
    (hxa : a < (x : EReal)) (hxb : (x : EReal) < b) (t : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I •
        ∫ y in (-R)..R, (Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * t) - 1) *
          F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (μ t)) := by
  have hcont_div := continuous_div_on_vertical_line hμ hF hx hxa hxb
  have hcont_t : Continuous (fun y : ℝ ↦
      (F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * t) * Complex.I) :=
    (hcont_div.mul (Complex.continuous_exp.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const))).mul continuous_const
  have hcont_0 : Continuous (fun y : ℝ ↦
      (F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * ((0 : ℝ) : ℂ)) * Complex.I) :=
    (hcont_div.mul (Complex.continuous_exp.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const))).mul continuous_const
  have hcongr_int : ∀ R : ℝ,
      (∫ y in (-R)..R,
          (F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)) *
            Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * t) * Complex.I) -
        (∫ y in (-R)..R,
          (F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I)) *
            Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * ((0 : ℝ) : ℂ)) * Complex.I) =
        Complex.I • ∫ y in (-R)..R,
          (Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * t) - 1) *
            F ((x : ℂ) + (y : ℂ) * Complex.I) / ((x : ℂ) + (y : ℂ) * Complex.I) := fun R ↦ by
    rw [← intervalIntegral.integral_sub
      (hcont_t.intervalIntegrable (μ := volume) (-R) R)
      (hcont_0.intervalIntegrable (μ := volume) (-R) R),
      smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have ht := BilateralLaplace.tendsto_inversion_contour_of_neg
      hμ hμ_norm.apply_eq hF hx_neg hxa hxb t
    have h0 := BilateralLaplace.tendsto_inversion_contour_of_neg
      hμ hμ_norm.apply_eq hF hx_neg hxa hxb 0
    have hlim : (μ t - limUnder atTop μ) - (μ 0 - limUnder atTop μ) = μ t := by
      rw [hμ_norm.zero, zero_sub, sub_neg_eq_add, sub_add_cancel]
    refine (hlim ▸ ht.sub h0).congr fun R ↦ ?_
    rw [← mul_sub ((2 * (Real.pi : ℂ) * Complex.I)⁻¹), hcongr_int R]
  · have ht := BilateralLaplace.tendsto_inversion_contour_of_pos
      hμ hμ_norm.apply_eq hF hx_pos hxa hxb t
    have h0 := BilateralLaplace.tendsto_inversion_contour_of_pos
      hμ hμ_norm.apply_eq hF hx_pos hxa hxb 0
    have hlim : (μ t - limUnder atBot μ) - (μ 0 - limUnder atBot μ) = μ t := by
      rw [hμ_norm.zero, zero_sub, sub_neg_eq_add, sub_add_cancel]
    refine (hlim ▸ ht.sub h0).congr fun R ↦ ?_
    rw [← mul_sub ((2 * (Real.pi : ℂ) * Complex.I)⁻¹), hcongr_int R]

private lemma residue_kernel_zero_eq_zero {F : ℂ → ℂ} (hF0 : AnalyticAt ℂ F 0) (t : ℝ) :
    TauCeti.Contour.residue
      (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * F s / s) 0 = 0 := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z * t)
  have hg : AnalyticAt ℂ g 0 :=
    ((differentiable_id.mul_const (t : ℂ)).cexp).analyticAt 0
  have hprod : AnalyticAt ℂ (fun s ↦ dslope g 0 s * F s) 0 := (hg.dslope 0).mul hF0
  have hfg : (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * F s / s) =ᶠ[𝓝[≠] 0]
      fun s ↦ dslope g 0 s * F s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := mem_compl_singleton_iff.mp hs
    rw [dslope_of_ne g hs0, slope_def_field]
    simp only [g, zero_mul, Complex.exp_zero, sub_zero]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hfg, TauCeti.Contour.residue_eq_zero_of_analyticAt hprod]

/-- **Finite-pole transition formula on an arbitrary separatrix** (`cor:finitepoles` on
$\mathrm{Re}\,s = c$): for a meromorphic Laplace pair $(\mu_l, \mu_r)$ on $\Omega_{a, b}$ with
separatrix $\mathrm{Re}\,s = c$ ($a < c < b$), satisfying `SatisfiesPLCondition F a b` and
analytic on $\Omega_{a, b}$ away from finitely many poles $c + i p$ ($p \in P$),
$\mu_r(t) - \mu_l(t) = \sum_{p \in P} \mathrm{Res}_{s = c + i p}((e^{s t} - 1) F(s) / s)$. -/
theorem cor_finitepoles_of_separatrix {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I) → AnalyticAt ℂ F s) :
    ∀ t : ℝ, μ_r t - μ_l t =
      ∑ p ∈ P, TauCeti.Contour.residue
        (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * F s / s) ((c : ℂ) + (p : ℂ) * Complex.I) := by
  classical
  intro t
  let G : ℂ → ℂ := fun s ↦ (Complex.exp (s * t) - 1) * F s / s
  let S : Finset ℂ := P.image (fun p : ℝ ↦ (c : ℂ) + (p : ℂ) * Complex.I)
  let rhs : ℂ := ∑ p ∈ P, TauCeti.Contour.residue G ((c : ℂ) + (p : ℂ) * Complex.I)
  by_contra hne
  let ε : ℝ := ‖(μ_r t - μ_l t) - rhs‖
  have hε : 0 < ε := norm_sub_pos_iff.mpr hne
  let δ₁ : ℝ := min (c - a) (min (b - c) (if c = 0 then 1 else min |c| 1)) / 2
  have hmid_pos : 0 < if c = 0 then (1 : ℝ) else min |c| 1 := by
    split_ifs with hc
    · exact zero_lt_one
    · exact lt_min (abs_pos.mpr hc) zero_lt_one
  have hδ₁_pos : 0 < δ₁ := half_pos (lt_min (sub_pos.mpr hac) (lt_min (sub_pos.mpr hcb) hmid_pos))
  have hδ₁_a : a < c - δ₁ := by
    have : δ₁ < c - a := (half_lt_self (lt_min (sub_pos.mpr hac)
      (lt_min (sub_pos.mpr hcb) hmid_pos))).trans_le (min_le_left _ _)
    linarith
  have hδ₁_b : c + δ₁ < b := by
    have : δ₁ < b - c := (half_lt_self (lt_min (sub_pos.mpr hac)
      (lt_min (sub_pos.mpr hcb) hmid_pos))).trans_le
      ((min_le_right (c - a) _).trans (min_le_left (b - c) _))
    linarith
  have hδ₁_c : c ≠ 0 → δ₁ < |c| := fun hc ↦ by
    have hle : δ₁ < if c = 0 then (1 : ℝ) else min |c| 1 :=
      (half_lt_self (lt_min (sub_pos.mpr hac) (lt_min (sub_pos.mpr hcb) hmid_pos))).trans_le
        ((min_le_right (c - a) _).trans (min_le_right (b - c) _))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hle
    exact hle.trans_le (min_le_left _ _)
  obtain ⟨R₀, hR₀_pos, M, hM_pos, hpre⟩ :=
    lem_prehol_of_finite_poles_at hLP hPL hAn hδ₁_pos hδ₁_a hδ₁_b hδ₁_c
  let K_hor : ℝ := (Real.exp ((|c| + δ₁) * |t|) + 1) * M
  have hK_hor_pos : 0 < K_hor := mul_pos (by positivity) hM_pos
  let δ : ℝ := min δ₁ (ε / (16 * K_hor))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos hε (by positivity))
  have hδ_le : δ ≤ δ₁ := min_le_left _ _
  have hδ_a : a < c - δ := by linarith
  have hδ_b : c + δ < b := by linarith
  have hδ_c : c ≠ 0 → δ < |c| := fun hc ↦ hδ_le.trans_lt (hδ₁_c hc)
  have hδ_hor : K_hor * (2 * δ) ≤ ε / 8 := by
    have hle : δ ≤ ε / (16 * K_hor) := min_le_right _ _
    calc K_hor * (2 * δ) ≤ K_hor * (2 * (ε / (16 * K_hor))) := by gcongr
      _ = ε / 8 := by field_simp [hK_hor_pos.ne']; norm_num
  have hcl_ne : c - δ ≠ 0 := by
    rcases le_or_gt c 0 with hc | hc
    · linarith
    · have := hδ_c hc.ne'; rw [abs_of_pos hc] at this; linarith
  have hcr_ne : c + δ ≠ 0 := by
    rcases le_or_gt 0 c with hc | hc
    · linarith
    · have := hδ_c hc.ne; rw [abs_of_neg hc] at this; linarith
  have ht_r := tendsto_inversion_contour_sub_zero hLP.lbv_right hLP.norm_right hLP.rep_right
    hcr_ne (EReal.coe_lt_coe_iff.2 (by linarith)) (EReal.coe_lt_coe_iff.2 hδ_b) t
  have ht_l := tendsto_inversion_contour_sub_zero hLP.lbv_left hLP.norm_left hLP.rep_left
    hcl_ne (EReal.coe_lt_coe_iff.2 hδ_a) (EReal.coe_lt_coe_iff.2 (by linarith)) t
  have hdiff_lim := ht_r.sub ht_l
  obtain ⟨R₂, hR₂⟩ :=
    (hdiff_lim.eventually
      (Metric.ball_mem_nhds (μ_r t - μ_l t) (half_pos hε))).exists_forall_of_atTop
  let R : ℝ := max (max R₀ (∑ p ∈ P, |p| + 1)) (max 1 R₂)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_R₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR_ge_1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_1
  have hp_lt_R : ∀ p ∈ P, |p| < R := fun p hp ↦ by
    have hs : |p| ≤ ∑ q ∈ P, |q| := Finset.single_le_sum (fun q _ ↦ abs_nonneg q) hp
    exact lt_of_lt_of_le (by linarith) ((le_max_right R₀ _).trans (le_max_left _ _))
  let z : ℂ := ((c - δ : ℝ) : ℂ) - (R : ℂ) * Complex.I
  let w : ℂ := ((c + δ : ℝ) : ℂ) + (R : ℂ) * Complex.I
  have hrect_sub : Complex.Rectangle z w ⊆ verticalStrip (a : EReal) (b : EReal) := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hs
    have hre_icc : s.re ∈ Icc (c - δ) (c + δ) := by
      have hs1 := hs.1
      have hzw_re : z.re ≤ w.re := by simp [z, w]; linarith
      rw [uIcc_of_le hzw_re] at hs1
      simpa [z, w] using hs1
    rw [mem_verticalStrip_iff]
    exact ⟨EReal.coe_lt_coe_iff.2 (by linarith [hre_icc.1]),
      EReal.coe_lt_coe_iff.2 (by linarith [hre_icc.2])⟩
  let S' : Finset ℂ := insert 0 S
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z w), s ∉ (S' : Set ℂ) := fun s hs hmem ↦ by
    rw [Complex.frontier_rectangle] at hs
    have hS_im : ∀ q ∈ S', q.re = c ∨ q = 0 := fun q hq ↦ by
      rcases Finset.mem_insert.1 hq with rfl | hqS
      · exact Or.inr rfl
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hqS
        exact Or.inl (by simp)
    have hS_im_lt : ∀ q ∈ S', |q.im| < R := fun q hq ↦ by
      rcases Finset.mem_insert.1 hq with rfl | hqS
      · simpa using hR_pos
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hqS
        simpa using hp_lt_R p hp
    rcases hs with hhor | hver
    · rw [Complex.mem_reProdIm] at hhor
      rcases hhor.2 with him | him
      · have hs_im : s.im = -R := by simpa [z] using him
        have := hS_im_lt s hmem
        rw [hs_im, abs_neg, abs_of_pos hR_pos] at this
        exact lt_irrefl R this
      · have hs_im : s.im = R := by simpa [w] using him
        have := hS_im_lt s hmem
        rw [hs_im, abs_of_pos hR_pos] at this
        exact lt_irrefl R this
    · rw [Complex.mem_reProdIm] at hver
      rcases hver.1 with hre | hre
      · have hs_re : s.re = c - δ := by simpa [z] using hre
        rcases hS_im s hmem with hsc | rfl
        · linarith
        · simp at hs_re; exact hcl_ne hs_re.symm
      · have hs_re : s.re = c + δ := by simpa [w] using hre
        rcases hS_im s hmem with hsc | rfl
        · linarith
        · simp at hs_re; exact hcr_ne hs_re.symm
  have hG_diff : DifferentiableOn ℂ G (verticalStrip (a : EReal) (b : EReal) \ (S' : Set ℂ)) :=
    fun s hs ↦ by
      have hs_strip : s ∈ verticalStrip (a : EReal) (b : EReal) := hs.1
      have hs0 : s ≠ 0 := fun h0 ↦ hs.2 (by simp [S', h0])
      have hs_P : ∀ p ∈ P, s ≠ (c : ℂ) + (p : ℂ) * Complex.I := fun p hp heq ↦
        hs.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p, hp, heq.symm⟩)))
      have hFs : DifferentiableAt ℂ F s := (hAn s hs_strip hs_P).differentiableAt
      have hexp : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.exp (u * t) - 1) s :=
        ((differentiable_id.mul_const (t : ℂ)).cexp.sub_const 1) s
      exact ((hexp.mul hFs).div differentiableAt_id hs0).differentiableWithinAt
  have hG_mero : ∀ s ∈ S', s ∈ verticalStrip (a : EReal) (b : EReal) → MeromorphicAt G s :=
    fun s _ hs ↦ by
      have hexp : MeromorphicAt (fun u : ℂ ↦ Complex.exp (u * t) - 1) s :=
        (((differentiable_id.mul_const (t : ℂ)).cexp.sub_const 1).analyticAt s).meromorphicAt
      exact (hexp.mul (hLP.meromorphicOn s hs)).div (MeromorphicAt.id s)
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_starConvex
    ((convex_verticalStrip (a : EReal) (b : EReal)).starConvex (x := (c : ℂ))
      ((mem_verticalStrip_iff _ _ _).2
        ⟨by simpa using EReal.coe_lt_coe_iff.2 hac,
         by simpa using EReal.coe_lt_coe_iff.2 hcb⟩))
    (isOpen_verticalStrip (a : EReal) (b : EReal))
    hG_diff hG_mero
    (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun u _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle u))
    (by simp)
    (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
  have hsum_eq : ∑ s ∈ S', TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
      TauCeti.Contour.residue G s = rhs := by
    have hS_wind : ∀ s ∈ S,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s = 1 := fun s hs ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
      rw [Complex.mem_reProdIm]
      refine ⟨⟨?_, ?_⟩, by simp [z, w, abs_lt.mp (hp_lt_R p hp)]⟩
      · have hzre : z.re = c - δ := by simp [z]
        rw [hzre]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, sub_lt_self_iff]
        exact hδ_pos
      · have hwre : w.re = c + δ := by simp [w]
        rw [hwre]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, lt_add_iff_pos_right]
        exact hδ_pos
    have hS_sum : ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
        TauCeti.Contour.residue G s = rhs := by
      calc ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
              TauCeti.Contour.residue G s
          = ∑ s ∈ S, TauCeti.Contour.residue G s :=
              Finset.sum_congr rfl fun s hs ↦ by rw [hS_wind s hs, one_mul]
        _ = rhs := Finset.sum_image fun p₁ _ p₂ _ heq ↦ by
              have him := congrArg Complex.im heq
              simpa using him
    by_cases h0S : (0 : ℂ) ∈ S
    · simp only [S', Finset.insert_eq_of_mem h0S, hS_sum]
    · rw [Finset.sum_insert h0S, hS_sum]
      have h0_term : TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 0 *
          TauCeti.Contour.residue G 0 = 0 := by
        by_cases h0_rect : (0 : ℂ) ∈ Complex.Rectangle z w
        · have h0_strip : (0 : ℂ) ∈ verticalStrip (a : EReal) (b : EReal) := hrect_sub h0_rect
          have h0_P : ∀ p ∈ P, (0 : ℂ) ≠ (c : ℂ) + (p : ℂ) * Complex.I := fun p hp heq ↦
            h0S (Finset.mem_image.2 ⟨p, hp, heq.symm⟩)
          rw [residue_kernel_zero_eq_zero (hAn 0 h0_strip h0_P) t, mul_zero]
        · rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero h0_rect, zero_mul]
      rw [h0_term, zero_add]
  rw [hsum_eq] at hres_thm
  have hG_front : ContinuousOn G (frontier (Complex.Rectangle z w)) := fun s hs ↦
    (hG_diff.differentiableAt ((isOpen_verticalStrip _ _).sdiff S'.finite_toSet.isClosed |>.mem_nhds
      ⟨hrect_sub ((Complex.isClosed_rectangle z w).frontier_subset hs),
        hfront_off s hs⟩)).continuousAt.continuousWithinAt
  have hrect_int := Complex.integral_rectBoundary (z := z) (w := w) hG_front
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  have hrhs_eq : rhs = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ u in (0 : ℝ)..4, deriv (Complex.rectBoundary z w) u • G (Complex.rectBoundary z w u) := by
    rw [hres_thm, inv_mul_cancel_left₀ h2piI_ne]
  have hnorm_hor : ∀ (y_im : ℝ), y_im = R ∨ y_im = -R →
      ‖∫ x in (c - δ)..(c + δ), G ((x : ℂ) + (y_im : ℂ) * Complex.I)‖ ≤ ε / 8 := by
    intro y_im hyim
    have hle_bd : ∀ x ∈ uIoc (c - δ) (c + δ),
        ‖G ((x : ℂ) + (y_im : ℂ) * Complex.I)‖ ≤ K_hor := fun x hx ↦ by
      rw [uIoc_of_le (by linarith : c - δ ≤ c + δ)] at hx
      have hx_icc : x ∈ Icc (c - δ) (c + δ) := ⟨hx.1.le, hx.2⟩
      have hx_icc₁ : x ∈ Icc (c - δ₁) (c + δ₁) := ⟨by linarith [hx_icc.1], by linarith [hx_icc.2]⟩
      have hquo : ‖F ((x : ℂ) + (y_im : ℂ) * Complex.I) /
          ((x : ℂ) + (y_im : ℂ) * Complex.I)‖ ≤ M := by
        rcases hyim with rfl | rfl
        · exact (hpre R hR_ge_R₀ x hx_icc₁).1
        · simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using
            (hpre R hR_ge_R₀ x hx_icc₁).2
      have hexp_bd : ‖Complex.exp (((x : ℂ) + (y_im : ℂ) * Complex.I) * t) - 1‖ ≤
          Real.exp ((|c| + δ₁) * |t|) + 1 := by
        calc ‖Complex.exp (((x : ℂ) + (y_im : ℂ) * Complex.I) * t) - 1‖
            ≤ ‖Complex.exp (((x : ℂ) + (y_im : ℂ) * Complex.I) * t)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = Real.exp (x * t) + 1 := by
              rw [Complex.norm_exp, norm_one]; simp
          _ ≤ Real.exp ((|c| + δ₁) * |t|) + 1 := by
              have hxt : x * t ≤ (|c| + δ₁) * |t| := by
                have hx_abs : |x| ≤ |c| + δ₁ := abs_le.mpr
                  ⟨by linarith [neg_le_abs c, hx_icc₁.1], by linarith [le_abs_self c, hx_icc₁.2]⟩
                exact (le_abs_self (x * t)).trans
                  (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx_abs (abs_nonneg t))
              gcongr
      calc ‖G ((x : ℂ) + (y_im : ℂ) * Complex.I)‖
          = ‖Complex.exp (((x : ℂ) + (y_im : ℂ) * Complex.I) * t) - 1‖ *
              ‖F ((x : ℂ) + (y_im : ℂ) * Complex.I) /
                ((x : ℂ) + (y_im : ℂ) * Complex.I)‖ := by
              simp only [G, mul_div_assoc, norm_mul]
        _ ≤ (Real.exp ((|c| + δ₁) * |t|) + 1) * M :=
              mul_le_mul hexp_bd hquo (norm_nonneg _) (by positivity)
    calc ‖∫ x in (c - δ)..(c + δ), G ((x : ℂ) + (y_im : ℂ) * Complex.I)‖
        ≤ K_hor * |(c + δ) - (c - δ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle_bd
      _ = K_hor * (2 * δ) := by
          rw [show (c + δ) - (c - δ) = 2 * δ by ring, abs_of_pos (by linarith)]
      _ ≤ ε / 8 := hδ_hor
  let V : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (Complex.I • ∫ y in (-R)..R, G ((c + δ : ℝ) + (y : ℂ) * Complex.I)) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I • ∫ y in (-R)..R, G ((c - δ : ℝ) + (y : ℂ) * Complex.I))
  have hV_near : ‖V - (μ_r t - μ_l t)‖ < ε / 2 := by
    have hball := Metric.mem_ball.1 (hR₂ R hR_ge_R₂)
    rw [dist_eq_norm] at hball
    exact hball
  have hV_rhs : V - rhs = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ x in (c - δ)..(c + δ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (c - δ)..(c + δ), G ((x : ℂ) + (R : ℂ) * Complex.I))) := by
    rw [hrhs_eq, hrect_int]
    have hzre : z.re = c - δ := by simp [z]
    have hwre : w.re = c + δ := by simp [w]
    have hzim : z.im = -R := by simp [z]
    have hwim : w.im = R := by simp [w]
    rw [hzre, hwre, hzim, hwim]
    dsimp only [V]
    ring
  have hnorm_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hV_rhs_norm : ‖V - rhs‖ ≤ ε / 4 := by
    rw [hV_rhs, norm_mul, norm_neg]
    calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          ‖(∫ x in (c - δ)..(c + δ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
            (∫ x in (c - δ)..(c + δ), G ((x : ℂ) + (R : ℂ) * Complex.I))‖
        ≤ 1 * (‖∫ x in (c - δ)..(c + δ), G ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ +
            ‖∫ x in (c - δ)..(c + δ), G ((x : ℂ) + (R : ℂ) * Complex.I)‖) :=
          mul_le_mul hnorm_inv (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (ε / 8 + ε / 8) := by
          gcongr
          · exact hnorm_hor (-R) (Or.inr rfl)
          · exact hnorm_hor R (Or.inl rfl)
      _ = ε / 4 := by ring
  have htri : ε ≤ ‖(μ_r t - μ_l t) - V‖ + ‖V - rhs‖ := by
    simpa [ε, sub_add_sub_cancel] using norm_add_le ((μ_r t - μ_l t) - V) (V - rhs)
  rw [norm_sub_rev (μ_r t - μ_l t) V] at htri
  linarith

/-- **Finite-pole transition formula** (`cor:finitepoles`): for a meromorphic Laplace pair
$(\mu_l, \mu_r)$ on $\Omega_{a, b}$ ($a < 0 < b$) satisfying `SatisfiesPLCondition F a b` and
analytic on $\Omega_{a, b}$ away from finitely many poles $i p$ ($p \in P$) on the imaginary axis,
$\mu_r(t) - \mu_l(t) = \sum_{p \in P} \mathrm{Res}_{s = i p}((e^{s t} - 1) F(s) / s)$ for every
$t \in \mathbb{R}$. -/
theorem cor_finitepoles {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b) {P : Finset ℝ}
    (hAn : ∀ s ∈ verticalStrip (a : EReal) (b : EReal),
      (∀ p ∈ P, s ≠ (p : ℂ) * Complex.I) → AnalyticAt ℂ F s) :
    ∀ t : ℝ, μ_r t - μ_l t =
      ∑ p ∈ P, TauCeti.Contour.residue
        (fun s : ℂ ↦ (Complex.exp (s * t) - 1) * F s / s) ((p : ℂ) * Complex.I) := by
  simpa using cor_finitepoles_of_separatrix ha hb hLP hPL (P := P)
    (fun s hs hp ↦ hAn s hs (by simpa using hp))

/-- **Uniqueness of determining functions across a holomorphic separatrix** (`thm:hol` for
arbitrary separatrix $\mathrm{Re}\,s = c$): if $(\mu_l, \mu_r)$ is a Laplace pair for $F$ on
$\Omega_{a, b}$ ($a < c < b$) satisfying `SatisfiesPLCondition F a b` and $F$ is complex
differentiable on $\Omega_{a, b}$, then $\mu_l = \mu_r$. -/
theorem eq_of_isLaplacePair_of_differentiableOn {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) c (b : EReal))
    (hPL : SatisfiesPLCondition F a b)
    (hF : DifferentiableOn ℂ F (verticalStrip (a : EReal) (b : EReal))) :
    μ_l = μ_r := by
  ext t
  have h := cor_finitepoles_of_separatrix hac hcb hLP hPL (P := ∅)
    (fun _ hs _ ↦ hF.analyticAt ((isOpen_verticalStrip _ _).mem_nhds hs)) t
  simp only [Finset.sum_empty, sub_eq_zero] at h
  exact h.symm

/-- **Holomorphic transition theorem** (`thm:hol`): if $(\mu_l, \mu_r)$ is a Laplace pair on
$\Omega_{a, b}$ ($a < 0 < b$) satisfying `SatisfiesPLCondition F a b` and $F$ is holomorphic on
$\Omega_{a, b}$, then $\mu_r(t) = \mu_l(t)$ for all $t \in \mathbb{R}$. -/
theorem thm_hol {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    (hLP : IsLaplacePair F μ_l μ_r (a : EReal) 0 (b : EReal))
    (hPL : SatisfiesPLCondition F a b)
    (hF : DifferentiableOn ℂ F (verticalStrip (a : EReal) (b : EReal))) :
    ∀ t : ℝ, μ_r t = μ_l t := fun t ↦
  (congrFun (eq_of_isLaplacePair_of_differentiableOn ha hb hLP hPL hF) t).symm

end Papers.arxiv_2604_04162
