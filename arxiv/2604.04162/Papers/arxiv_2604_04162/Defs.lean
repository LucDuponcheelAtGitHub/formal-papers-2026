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

public import PaperLib.Analysis.Complex.IsolatedSingularity
public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralStrip
public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.BilateralVerticalDecay
public import Mathlib.Analysis.Complex.Hadamard

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Shared Definitions for Laplace Measure Transitions and Ghosts

This module defines the paper-specific predicates and basic properties from Section 2
(`sec_definitions`) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- open vertical strips $\Omega_{a,b}$ (linked to `Complex.HadamardThreeLines.verticalStrip`),
- midpoint normalization invariance of the bilateral Laplace–Stieltjes transform (`def_normalized`),
- Laplace pairs $(\mu_l, \mu_r)$ and absolutely continuous Laplace pairs $(f_l, f_r)$, together with
  separatrix pole localization (`rem_polos_na_separatriz`),
- the Phragmén–Lindelöf vertical-strip growth condition (`def:PL`) and pole-localization remark
  (`def:containnopoles`).

See `Papers.arxiv_2604_04162.Polarity` for co-positive/co-negative definite and polar functions
(`def_coco`) and their correspondence to Bochner's theorem.
All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - `def_normalized` (L88–94) and Remark (L95–96): `Function.IsMidpointNormalized`,
    `hasBilateralLaplace_midpointNormalize`.
  - Definition (Laplace pair, L97–102): `IsLaplacePair`.
  - Remark 2.3 (L104–107): `IsLaplacePair.differentiableOn_left`,
    `IsLaplacePair.differentiableOn_right`, `IsLaplacePair.analyticAt_of_re_ne`,
    `IsLaplacePair.re_eq_of_isPoleAt`.
  - Remark 2.4 (L109–114): `absContPrimitive`, `IsAbsContLaplacePair`,
    `IsAbsContLaplacePair.toIsLaplacePair`.
  - Definition 2.10 (Eq. (4), L178–187) and Remark 2.11 (L189–191):
    `SatisfiesPLCondition`, `SatisfiesPLCondition.not_isPoleAt_of_abs_im_ge`,
    `SatisfiesPLCondition.isRemovableSingularityAt_of_abs_im_ge`,
    `SatisfiesPLCondition.analyticAt_of_abs_im_ge`.

## Source notes

None in Section 2 definitions (see `README.md`, `## Formalization Notes`,
for Sections 3–6).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

/-! ### Open Vertical Strips -/

/-- The open vertical strip $\Omega_{a, b} = \{s \in \mathbb{C} : a < \mathrm{Re}\, s < b\}$
for extended real endpoints $a, b \in [-\infty, +\infty]$. -/
def verticalStrip (a b : EReal) : Set ℂ :=
  {s : ℂ | a < (s.re : EReal) ∧ (s.re : EReal) < b}

/-- Function-level unfolding of `verticalStrip`. -/
theorem verticalStrip_def (a b : EReal) :
    verticalStrip a b = {s : ℂ | a < (s.re : EReal) ∧ (s.re : EReal) < b} := by
  unfold verticalStrip; rfl

/-- Membership characterization for `verticalStrip`. -/
@[simp, grind =]
theorem mem_verticalStrip_iff (a b : EReal) (s : ℂ) :
    s ∈ verticalStrip a b ↔ a < (s.re : EReal) ∧ (s.re : EReal) < b := by
  unfold verticalStrip; rfl

/-- On finite real endpoints, `verticalStrip` coincides with
`Complex.HadamardThreeLines.verticalStrip`. -/
@[simp]
theorem verticalStrip_coe_coe_eq (a b : ℝ) :
    verticalStrip (a : EReal) (b : EReal) = Complex.HadamardThreeLines.verticalStrip a b := by
  ext s
  simp [Complex.HadamardThreeLines.verticalStrip]

/-- `verticalStrip a b` is an open subset of `ℂ`. -/
theorem isOpen_verticalStrip (a b : EReal) : IsOpen (verticalStrip a b) := by
  have h1 : IsOpen {s : ℂ | a < (s.re : EReal)} :=
    (isOpen_Ioi (a := a)).preimage (EReal.continuous_coe_iff.mpr Complex.continuous_re)
  have h2 : IsOpen {s : ℂ | (s.re : EReal) < b} :=
    (isOpen_Iio (a := b)).preimage (EReal.continuous_coe_iff.mpr Complex.continuous_re)
  exact h1.inter h2

/-- `verticalStrip a b` is preconnected (and connected whenever `a < b`). -/
theorem isPreconnected_verticalStrip (a b : EReal) : IsPreconnected (verticalStrip a b) := by
  have hconvex : Convex ℝ (verticalStrip a b) := by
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
  exact hconvex.isPreconnected

/-! ### Midpoint Normalization Preserves Bilateral Convergence -/

private lemma tendsto_cexp_rightLim_sub_atTop {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {s L : ℂ}
    (hL : BilateralLaplace.HasBilateralLaplace μ s L) :
    Tendsto (fun B : ℝ ↦ Complex.exp (-s * B) * (Function.rightLim μ B - μ B))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Lp, _, htop, _, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  obtain ⟨B₀, hB₀⟩ :=
    (htop.eventually (Metric.ball_mem_nhds Lp (by positivity : 0 < ε / 3))).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop B₀] with B hB
  rw [dist_zero_right]
  have hdiff : ∀ B' : ℝ, B < B' →
      ‖(Complex.exp (-s * B') * μ B' - Complex.exp (-s * B) * μ B) +
        s * ∫ t in B..B', Complex.exp (-s * t) * μ t‖ < 2 * (ε / 3) := by
    intro B' hBB'
    have h1 : BilateralLaplace.riemannStieltjesCExp μ s 0 B' -
        BilateralLaplace.riemannStieltjesCExp μ s 0 B =
        (Complex.exp (-s * B') * μ B' - Complex.exp (-s * B) * μ B) +
          s * ∫ t in B..B', Complex.exp (-s * t) * μ t := by
      rw [← BilateralLaplace.riemannStieltjesCExp_add (hμ.intervalIntegrable 0 B)
        (hμ.intervalIntegrable B B'), add_sub_cancel_left,
        BilateralLaplace.riemannStieltjesCExp_apply]
    rw [← h1]
    have d1 := Metric.mem_ball.1 (hB₀ B' (hB.trans hBB'.le))
    have d2 := Metric.mem_ball.1 (hB₀ B hB)
    rw [dist_eq_norm] at d1 d2
    calc ‖BilateralLaplace.riemannStieltjesCExp μ s 0 B' -
            BilateralLaplace.riemannStieltjesCExp μ s 0 B‖
        = ‖(BilateralLaplace.riemannStieltjesCExp μ s 0 B' - Lp) -
            (BilateralLaplace.riemannStieltjesCExp μ s 0 B - Lp)‖ := by ring_nf
      _ ≤ ‖BilateralLaplace.riemannStieltjesCExp μ s 0 B' - Lp‖ +
            ‖BilateralLaplace.riemannStieltjesCExp μ s 0 B - Lp‖ := norm_sub_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add d1 d2
      _ = 2 * (ε / 3) := by ring
  have hlim : Tendsto (fun B' : ℝ ↦
      (Complex.exp (-s * B') * μ B' - Complex.exp (-s * B) * μ B) +
        s * ∫ t in B..B', Complex.exp (-s * t) * μ t) (𝓝[>] B)
      (𝓝 (Complex.exp (-s * B) * (Function.rightLim μ B - μ B))) := by
    have hexp : Tendsto (fun B' : ℝ ↦ Complex.exp (-s * B')) (𝓝[>] B)
        (𝓝 (Complex.exp (-s * B))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-s * x)).continuousWithinAt
    have hint_lim : Tendsto (fun B' : ℝ ↦ ∫ t in B..B', Complex.exp (-s * t) * μ t) (𝓝[>] B)
        (𝓝 0) := by
      have hcont : Continuous fun B' : ℝ ↦ ∫ t in B..B', Complex.exp (-s * t) * μ t :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (hμ.intervalIntegrable a b).continuousOn_mul (by fun_prop)) B
      have h0 := hcont.tendsto B
      rw [intervalIntegral.integral_same] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hcomb := ((hexp.mul (hμ.tendsto_rightLim B)).sub_const
      (Complex.exp (-s * B) * μ B)).add ((tendsto_const_nhds (x := s)).mul hint_lim)
    rw [mul_zero, add_zero, ← mul_sub] at hcomb
    exact hcomb
  have hle : ‖Complex.exp (-s * B) * (Function.rightLim μ B - μ B)‖ ≤ 2 * (ε / 3) :=
    le_of_tendsto hlim.norm (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun B' hBB' ↦
      (hdiff B' hBB').le))
  linarith

private lemma tendsto_cexp_leftLim_sub_atTop {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {s L : ℂ}
    (hL : BilateralLaplace.HasBilateralLaplace μ s L) :
    Tendsto (fun B : ℝ ↦ Complex.exp (-s * B) * (Function.leftLim μ B - μ B))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Lp, _, htop, _, _⟩ := hL.exists_tendsto_atTop_atBot hμ
  obtain ⟨B₀, hB₀⟩ :=
    (htop.eventually (Metric.ball_mem_nhds Lp (by positivity : 0 < ε / 3))).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (B₀ + 1)] with B hB
  rw [dist_zero_right]
  have hdiff : ∀ B' : ℝ, B₀ ≤ B' → B' < B →
      ‖(Complex.exp (-s * B) * μ B - Complex.exp (-s * B') * μ B') +
        s * ∫ t in B'..B, Complex.exp (-s * t) * μ t‖ < 2 * (ε / 3) := by
    intro B' hB₀B' hB'B
    have h1 : BilateralLaplace.riemannStieltjesCExp μ s 0 B -
        BilateralLaplace.riemannStieltjesCExp μ s 0 B' =
        (Complex.exp (-s * B) * μ B - Complex.exp (-s * B') * μ B') +
          s * ∫ t in B'..B, Complex.exp (-s * t) * μ t := by
      rw [← BilateralLaplace.riemannStieltjesCExp_add (hμ.intervalIntegrable 0 B')
        (hμ.intervalIntegrable B' B), add_sub_cancel_left,
        BilateralLaplace.riemannStieltjesCExp_apply]
    rw [← h1]
    have d1 := Metric.mem_ball.1 (hB₀ B (by linarith))
    have d2 := Metric.mem_ball.1 (hB₀ B' hB₀B')
    rw [dist_eq_norm] at d1 d2
    calc ‖BilateralLaplace.riemannStieltjesCExp μ s 0 B -
            BilateralLaplace.riemannStieltjesCExp μ s 0 B'‖
        = ‖(BilateralLaplace.riemannStieltjesCExp μ s 0 B - Lp) -
            (BilateralLaplace.riemannStieltjesCExp μ s 0 B' - Lp)‖ := by ring_nf
      _ ≤ ‖BilateralLaplace.riemannStieltjesCExp μ s 0 B - Lp‖ +
            ‖BilateralLaplace.riemannStieltjesCExp μ s 0 B' - Lp‖ := norm_sub_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add d1 d2
      _ = 2 * (ε / 3) := by ring
  have hlim : Tendsto (fun B' : ℝ ↦
      (Complex.exp (-s * B) * μ B - Complex.exp (-s * B') * μ B') +
        s * ∫ t in B'..B, Complex.exp (-s * t) * μ t) (𝓝[<] B)
      (𝓝 (Complex.exp (-s * B) * (μ B - Function.leftLim μ B))) := by
    have hexp : Tendsto (fun B' : ℝ ↦ Complex.exp (-s * B')) (𝓝[<] B)
        (𝓝 (Complex.exp (-s * B))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-s * x)).continuousWithinAt
    have hint_lim : Tendsto (fun B' : ℝ ↦ ∫ t in B'..B, Complex.exp (-s * t) * μ t) (𝓝[<] B)
        (𝓝 0) := by
      have hcont : Continuous fun B' : ℝ ↦ ∫ t in B..B', Complex.exp (-s * t) * μ t :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (hμ.intervalIntegrable a b).continuousOn_mul (by fun_prop)) B
      have h0 : Tendsto (fun B' : ℝ ↦ ∫ t in B'..B, Complex.exp (-s * t) * μ t) (𝓝 B)
          (𝓝 0) := by
        have hneg := (hcont.tendsto B).neg
        rw [intervalIntegral.integral_same, neg_zero] at hneg
        exact hneg.congr fun B' ↦ by rw [intervalIntegral.integral_symm, neg_neg]
      exact h0.mono_left nhdsWithin_le_nhds
    have hcomb := ((tendsto_const_nhds (x := Complex.exp (-s * B) * μ B)).sub
      (hexp.mul (hμ.tendsto_leftLim B))).add ((tendsto_const_nhds (x := s)).mul hint_lim)
    rw [mul_zero, add_zero, ← mul_sub] at hcomb
    exact hcomb
  have hev : ∀ᶠ B' in 𝓝[<] B, B₀ ≤ B' ∧ B' < B :=
    (Ico_mem_nhdsLT (by linarith : B₀ < B))
  have hle : ‖Complex.exp (-s * B) * (μ B - Function.leftLim μ B)‖ ≤ 2 * (ε / 3) :=
    le_of_tendsto hlim.norm (hev.mono fun B' hB' ↦ (hdiff B' hB'.1 hB'.2).le)
  rw [show Complex.exp (-s * B) * (Function.leftLim μ B - μ B) =
      -(Complex.exp (-s * B) * (μ B - Function.leftLim μ B)) by ring, norm_neg]
  linarith

private lemma tendsto_cexp_midpointNormalize_defect_atTop {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {s L : ℂ}
    (hL : BilateralLaplace.HasBilateralLaplace μ s L) :
    Tendsto (fun B : ℝ ↦ Complex.exp (-s * B) *
      (Function.midpointNormalize μ B -
        (μ B - (2⁻¹ : ℝ) • (Function.rightLim μ 0 + Function.leftLim μ 0))))
      atTop (𝓝 0) := by
  have hR := tendsto_cexp_rightLim_sub_atTop hμ hL
  have hL' := tendsto_cexp_leftLim_sub_atTop hμ hL
  have hcomb := (hR.add hL').const_smul (2⁻¹ : ℝ)
  rw [add_zero, smul_zero] at hcomb
  refine hcomb.congr fun B ↦ ?_
  simp only [Function.midpointNormalize_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  ring

private lemma locallyBoundedVariationOn_reflect {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) :
    LocallyBoundedVariationOn (fun t : ℝ ↦ -μ (-t)) univ := by
  intro a b _ _
  have himg : ∀ p q : ℝ, (fun t : ℝ ↦ -t) '' (univ ∩ Icc p q) = univ ∩ Icc (-q) (-p) :=
    fun p q ↦ by
      ext y; simp only [mem_image, mem_inter_iff, mem_univ, mem_Icc, true_and]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩,
        by rintro ⟨hy1, hy2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
  have heq : eVariationOn (fun t : ℝ ↦ -μ (-t)) (univ ∩ Icc a b) =
      eVariationOn μ (univ ∩ Icc (-b) (-a)) := by
    rw [show (fun t : ℝ ↦ -μ (-t)) = (fun z : ℂ ↦ -z) ∘ (μ ∘ fun t : ℝ ↦ -t) from rfl,
      eVariationOn.comp_eq_of_edist_eq (fun _ _ _ _ ↦ edist_neg_neg _ _)]
    refine le_antisymm (eVariationOn.comp_le_of_antitoneOn μ _ (fun _ _ _ _ h ↦ neg_le_neg h)
      (by rw [← himg a b]; exact mapsTo_image _ _)) ?_
    have himg2 : (fun t : ℝ ↦ -t) '' (univ ∩ Icc (-b) (-a)) = univ ∩ Icc a b := by
      simpa only [neg_neg] using himg (-b) (-a)
    rw [← eVariationOn.eq_of_eqOn (by intro y _; simp :
      EqOn ((μ ∘ fun t : ℝ ↦ -t) ∘ fun t : ℝ ↦ -t) μ (univ ∩ Icc (-b) (-a)))]
    exact eVariationOn.comp_le_of_antitoneOn (μ ∘ fun t : ℝ ↦ -t) _ (fun _ _ _ _ h ↦ neg_le_neg h)
      (by rw [← himg2]; exact mapsTo_image _ _)
  change eVariationOn (fun t : ℝ ↦ -μ (-t)) (univ ∩ Icc a b) ≠ ⊤
  rw [heq]; exact hμ (-b) (-a) (mem_univ _) (mem_univ _)

/-- Midpoint normalization of a locally bounded-variation function preserves convergence and value
of the bilateral Laplace–Stieltjes transform (Remark L94–96). -/
theorem hasBilateralLaplace_midpointNormalize {μ : ℝ → ℂ}
    (hμ : LocallyBoundedVariationOn μ univ) {s L : ℂ}
    (hL : BilateralLaplace.HasBilateralLaplace μ s L) :
    BilateralLaplace.HasBilateralLaplace (Function.midpointNormalize μ) s L := by
  let c₀ : ℂ := (2⁻¹ : ℝ) • (Function.rightLim μ 0 + Function.leftLim μ 0)
  have h_eq : ∀ A B : ℝ,
      BilateralLaplace.riemannStieltjesCExp (Function.midpointNormalize μ) s A B -
        BilateralLaplace.riemannStieltjesCExp μ s A B =
        Complex.exp (-s * B) * (Function.midpointNormalize μ B - (μ B - c₀)) -
          Complex.exp (-s * A) * (Function.midpointNormalize μ A - (μ A - c₀)) := fun A B ↦ by
    have hint : ∫ t in A..B, Complex.exp (-s * t) * Function.midpointNormalize μ t =
        ∫ t in A..B, Complex.exp (-s * t) * (μ t - c₀) :=
      intervalIntegral.integral_congr_ae <| by
        filter_upwards [hμ.ae_eq_sub_const_midpointNormalize] with t ht _; rw [ht]
    rw [← BilateralLaplace.riemannStieltjesCExp_sub_const c₀ s (hμ.intervalIntegrable A B),
      BilateralLaplace.riemannStieltjesCExp_apply,
      BilateralLaplace.riemannStieltjesCExp_apply, hint]
    ring
  have hpos := tendsto_cexp_midpointNormalize_defect_atTop hμ hL
  have hL_neg := (BilateralLaplace.hasBilateralLaplace_reflect_iff μ s L).2 hL
  have hpos_neg := tendsto_cexp_midpointNormalize_defect_atTop
    (locallyBoundedVariationOn_reflect hμ) hL_neg
  have hneg : Tendsto (fun A : ℝ ↦
      Complex.exp (-s * A) * (Function.midpointNormalize μ A - (μ A - c₀)))
      atBot (𝓝 0) := by
    have hcomp := (hpos_neg.neg).comp tendsto_neg_atBot_atTop
    rw [neg_zero] at hcomp
    refine hcomp.congr fun A ↦ ?_
    have hneg_Ioi : ∀ x : ℝ, Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-x)) (𝓝[<] x) := fun x ↦
      tendsto_nhdsWithin_iff.2
        ⟨(by simpa using continuous_neg.tendsto (-x) :
            Tendsto (fun t : ℝ ↦ -t) (𝓝 (-x)) (𝓝 x)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ neg_lt.2 ht)⟩
    have hneg_Iio : ∀ x : ℝ, Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (-x)) (𝓝[>] x) := fun x ↦
      tendsto_nhdsWithin_iff.2
        ⟨(by simpa using continuous_neg.tendsto (-x) :
            Tendsto (fun t : ℝ ↦ -t) (𝓝 (-x)) (𝓝 x)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t ht ↦ lt_neg.2 ht)⟩
    have hRL : ∀ x : ℝ, Function.rightLim (fun t ↦ -μ (-t)) (-x) = -Function.leftLim μ x :=
      fun x ↦ _root_.rightLim_eq_of_tendsto <| by
        simpa [Function.comp_def, neg_neg] using (hμ.tendsto_leftLim x).neg.comp (hneg_Ioi x)
    have hLR : ∀ x : ℝ, Function.leftLim (fun t ↦ -μ (-t)) (-x) = -Function.rightLim μ x :=
      fun x ↦ _root_.leftLim_eq_of_tendsto <| by
        simpa [Function.comp_def, neg_neg] using (hμ.tendsto_rightLim x).neg.comp (hneg_Iio x)
    have hRL0 : Function.rightLim (fun t ↦ -μ (-t)) 0 = -Function.leftLim μ 0 := by
      simpa using hRL 0
    have hLR0 : Function.leftLim (fun t ↦ -μ (-t)) 0 = -Function.rightLim μ 0 := by
      simpa using hLR 0
    dsimp only [Function.comp_def]
    simp only [c₀, Function.midpointNormalize_apply, hRL A, hLR A, hRL0, hLR0, Complex.ofReal_neg,
      neg_mul, mul_neg, neg_neg, Complex.real_smul]
    ring
  have hdiff : Tendsto (fun p : ℝ × ℝ ↦
      Complex.exp (-s * p.2) * (Function.midpointNormalize μ p.2 - (μ p.2 - c₀)) -
        Complex.exp (-s * p.1) * (Function.midpointNormalize μ p.1 - (μ p.1 - c₀)))
      (atBot ×ˢ atTop) (𝓝 0) := by
    have hsub := (hpos.comp tendsto_snd).sub (hneg.comp tendsto_fst)
    rw [sub_zero] at hsub
    exact hsub.congr fun p ↦ rfl
  rw [BilateralLaplace.hasBilateralLaplace_iff] at hL ⊢
  have h := hL.add hdiff
  rw [add_zero] at h
  exact h.congr fun p ↦ by rw [← h_eq p.1 p.2]; ring

/-! ### Laplace Pairs and Pole Localization on the Separatrix -/

/-- A function $F : \mathbb{C} \to \mathbb{C}$ forms a *Laplace pair* $(\mu_l, \mu_r)$ on the
vertical strip $\Omega_{a, b}$ with separatrix $\mathrm{Re}\,s = c$ ($a < c < b$) if $F$ is
meromorphic on $\Omega_{a, b}$, $\mu_l, \mu_r$ are normalized determining functions of locally
bounded variation, $F = \mathcal{L}(\mu_l)$ on $\Omega_{a, c}$, and $F = \mathcal{L}(\mu_r)$ on
$\Omega_{c, b}$. -/
structure IsLaplacePair (F : ℂ → ℂ) (μ_l μ_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) :
    Prop where
  /-- The separatrix lies strictly to the right of $a$. -/
  hac : a < (c : EReal)
  /-- The separatrix lies strictly to the left of $b$. -/
  hcb : (c : EReal) < b
  /-- $F$ is meromorphic on $\Omega_{a, b}$. -/
  meromorphicOn : MeromorphicOn F (verticalStrip a b)
  /-- $\mu_l$ has locally bounded variation on $\mathbb{R}$. -/
  lbv_left : LocallyBoundedVariationOn μ_l univ
  /-- $\mu_r$ has locally bounded variation on $\mathbb{R}$. -/
  lbv_right : LocallyBoundedVariationOn μ_r univ
  /-- $\mu_l$ is midpoint-normalized. -/
  norm_left : Function.IsMidpointNormalized μ_l
  /-- $\mu_r$ is midpoint-normalized. -/
  norm_right : Function.IsMidpointNormalized μ_r
  /-- $F = \mathcal{L}(\mu_l)$ on the left substrip $\Omega_{a, c}$. -/
  rep_left : BilateralLaplace.HasBilateralLaplaceOnStrip μ_l a (c : EReal) F
  /-- $F = \mathcal{L}(\mu_r)$ on the right substrip $\Omega_{c, b}$. -/
  rep_right : BilateralLaplace.HasBilateralLaplaceOnStrip μ_r (c : EReal) b F

/-- On the left substrip $\Omega_{a, c}$, a Laplace pair is complex differentiable. -/
theorem IsLaplacePair.differentiableOn_left {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsLaplacePair F μ_l μ_r a c b) :
    DifferentiableOn ℂ F (verticalStrip a (c : EReal)) := by
  simpa only [verticalStrip_def] using
    BilateralLaplace.differentiableOn_strip h.lbv_left h.rep_left

/-- On the right substrip $\Omega_{c, b}$, a Laplace pair is complex differentiable. -/
theorem IsLaplacePair.differentiableOn_right {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsLaplacePair F μ_l μ_r a c b) :
    DifferentiableOn ℂ F (verticalStrip (c : EReal) b) := by
  simpa only [verticalStrip_def] using
    BilateralLaplace.differentiableOn_strip h.lbv_right h.rep_right

/-- Away from the separatrix $\mathrm{Re}\,s = c$ inside $\Omega_{a, b}$, a Laplace pair is
analytic (`rem_polos_na_separatriz`). -/
theorem IsLaplacePair.analyticAt_of_re_ne {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsLaplacePair F μ_l μ_r a c b)
    {s : ℂ} (hs : s ∈ verticalStrip a b) (hne : s.re ≠ c) :
    AnalyticAt ℂ F s := by
  rw [mem_verticalStrip_iff] at hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsL : s ∈ verticalStrip a (c : EReal) := by
      rw [mem_verticalStrip_iff]; exact ⟨hs.1, EReal.coe_lt_coe_iff.2 hlt⟩
    exact (h.differentiableOn_left.analyticOnNhd
      (isOpen_verticalStrip a (c : EReal))) s hsL
  · have hsR : s ∈ verticalStrip (c : EReal) b := by
      rw [mem_verticalStrip_iff]; exact ⟨EReal.coe_lt_coe_iff.2 hgt, hs.2⟩
    exact (h.differentiableOn_right.analyticOnNhd
      (isOpen_verticalStrip (c : EReal) b)) s hsR

/-- Any pole of a Laplace pair inside $\Omega_{a, b}$ must lie on the separatrix
$\mathrm{Re}\,s = c$ (`rem_polos_na_separatriz`). -/
theorem IsLaplacePair.re_eq_of_isPoleAt {F : ℂ → ℂ} {μ_l μ_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsLaplacePair F μ_l μ_r a c b)
    {s : ℂ} (hs : s ∈ verticalStrip a b) (hpole : Complex.IsPoleAt F s) :
    s.re = c := by
  by_contra hne
  have han : AnalyticAt ℂ F s := h.analyticAt_of_re_ne hs hne
  exact hpole.not_isRemovableSingularityAt (Complex.isRemovableSingularityAt_of_analyticAt han)

/-! ### Absolutely Continuous Determining Functions and Laplace Pairs -/

/-- The normalized cumulative primitive $\mu(t) = \int_0^t f(u)\,du$ of a locally integrable
function $f : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def absContPrimitive (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, f u

/-- Function-level unfolding of `absContPrimitive`. -/
theorem absContPrimitive_def (f : ℝ → ℂ) :
    absContPrimitive f = fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u := by
  unfold absContPrimitive; rfl

/-- Pointwise evaluation of `absContPrimitive`. -/
@[simp, grind =]
theorem absContPrimitive_apply (f : ℝ → ℂ) (t : ℝ) :
    absContPrimitive f t = ∫ u in (0 : ℝ)..t, f u := by
  unfold absContPrimitive; rfl

/-- `absContPrimitive f` vanishes at $0$. -/
theorem absContPrimitive_zero (f : ℝ → ℂ) : absContPrimitive f 0 = 0 := by
  simp [absContPrimitive_apply]

/-- `absContPrimitive f` is continuous on $\mathbb{R}$ whenever $f$ is locally integrable. -/
theorem continuous_absContPrimitive {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (absContPrimitive f) := by
  simpa only [absContPrimitive_def] using
    intervalIntegral.continuous_primitive
      (fun a b ↦ (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0

/-- `absContPrimitive f` has locally bounded variation on $\mathbb{R}$ whenever $f$ is locally
integrable. -/
theorem locallyBoundedVariationOn_absContPrimitive {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    LocallyBoundedVariationOn (absContPrimitive f) univ := by
  intro a b _ _
  let lo := min a b
  let hi := max a b
  have hint_norm : IntervalIntegrable (fun u : ℝ ↦ ‖f u‖) volume lo hi :=
    (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.norm
  change eVariationOn (absContPrimitive f) (univ ∩ Icc a b) ≠ ⊤
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ x in lo..hi, ‖f x‖)) ?_
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hterm : ∀ i ∈ Finset.range n,
      edist (absContPrimitive f (u (i + 1))) (absContPrimitive f (u i)) ≤
        ENNReal.ofReal (∫ x in u i..u (i + 1), ‖f x‖) := fun i hi_mem ↦ by
    have hii1 : i ∈ Iic n := Nat.le_of_lt (Finset.mem_range.1 hi_mem)
    have hi1 : i + 1 ∈ Iic n := Finset.mem_range.1 hi_mem
    have hle_u : u i ≤ u (i + 1) := (hu_mono.monotoneOn hii1 hi1) (Nat.le_succ i)
    have hdiff : absContPrimitive f (u (i + 1)) - absContPrimitive f (u i) =
        ∫ x in u i..u (i + 1), f x := by
      simp only [absContPrimitive_apply]
      have h01 := (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable (a := 0) (b := u i)
      have h12 :=
        (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable (a := u i) (b := u (i + 1))
      linear_combination -(intervalIntegral.integral_add_adjacent_intervals h01 h12)
    rw [edist_dist, dist_eq_norm, hdiff]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hle_u)
  have hsum : ∑ i ∈ Finset.range n,
      edist (absContPrimitive f (u (i + 1))) (absContPrimitive f (u i)) ≤
      ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ x in u i..u (i + 1), ‖f x‖) :=
    Finset.sum_le_sum hterm
  refine hsum.trans ?_
  have hnonneg : ∀ i ∈ Finset.range n, 0 ≤ ∫ x in u i..u (i + 1), ‖f x‖ := fun i hi_mem ↦
    intervalIntegral.integral_nonneg
      ((hu_mono.monotoneOn (Nat.le_of_lt (Finset.mem_range.1 hi_mem))
        (Finset.mem_range.1 hi_mem)) (Nat.le_succ i))
      fun _ _ ↦ norm_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hteles : ∑ i ∈ Finset.range n, ∫ x in u i..u (i + 1), ‖f x‖ =
      ∫ x in u 0..u n, ‖f x‖ :=
    intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.norm
  rw [hteles]
  have hu0 : lo ≤ u 0 := by
    have hm := (hu_mem 0 (Nat.zero_le n)).2
    exact le_trans (min_le_left a b) hm.1
  have hun : u n ≤ hi := by
    have hm := (hu_mem n (mem_Iic.2 le_rfl)).2
    exact le_trans hm.2 (le_max_right a b)
  have hu0n : u 0 ≤ u n :=
    hu_mono.monotoneOn (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 le_rfl) (Nat.zero_le n)
  rw [intervalIntegral.integral_of_le hu0n,
    intervalIntegral.integral_of_le (hu0.trans (hu0n.trans hun))]
  have hIoc_sub : Ioc (u 0) (u n) ⊆ Ioc lo hi := Ioc_subset_Ioc hu0 hun
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hu0.trans (hu0n.trans hun))).1 hint_norm)
    (ae_of_all _ fun _ ↦ norm_nonneg _) hIoc_sub.eventuallySubset

/-- `absContPrimitive f` is automatically midpoint-normalized whenever $f$ is locally integrable.
-/
theorem isMidpointNormalized_absContPrimitive {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    Function.IsMidpointNormalized (absContPrimitive f) := by
  rw [Function.isMidpointNormalized_iff]
  refine ⟨absContPrimitive_zero f, fun t ↦ ?_⟩
  have hcont := (continuous_absContPrimitive hf).continuousAt (x := t)
  rw [hcont.continuousWithinAt.rightLim_eq, hcont.continuousWithinAt.leftLim_eq,
    ← two_smul ℝ (absContPrimitive f t), smul_smul]
  norm_num

/-- For a locally integrable function $f : \mathbb{R} \to \mathbb{C}$, bilateral Stieltjes
convergence of `absContPrimitive f` is equivalent to improper integral convergence of
$\int_A^B e^{-s t} f(t)\,dt$. -/
theorem hasBilateralLaplace_absContPrimitive_iff {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (s L : ℂ) :
    BilateralLaplace.HasBilateralLaplace (absContPrimitive f) s L ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * t) * f t)
        (atBot ×ˢ atTop) (𝓝 L) := by
  rw [BilateralLaplace.hasBilateralLaplace_iff]
  refine tendsto_congr fun p ↦ ?_
  exact BilateralLaplace.riemannStieltjesCExp_absCont hf (absContPrimitive_apply f) s p.1 p.2

/-- If $t \mapsto e^{-s t} f(t)$ is Lebesgue integrable on $\mathbb{R}$, then `absContPrimitive f`
has bilateral Laplace transform $\int_{\mathbb{R}} e^{-s t} f(t)\,dt$ at $s$. -/
theorem hasBilateralLaplace_absContPrimitive_of_integrable {f : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) {s : ℂ}
    (hint : Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) volume) :
    BilateralLaplace.HasBilateralLaplace (absContPrimitive f) s
      (∫ t : ℝ, Complex.exp (-s * t) * f t) := by
  rw [hasBilateralLaplace_absContPrimitive_iff hf]
  have htop := intervalIntegral_tendsto_integral_Ioi 0 hint.integrableOn tendsto_id
  have hbot := intervalIntegral_tendsto_integral_Iic 0 hint.integrableOn tendsto_id
  have hsplit : ∫ t : ℝ, Complex.exp (-s * t) * f t =
      (∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * f t) +
        ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  rw [hsplit]
  have hcomb := (hbot.comp tendsto_fst).add (htop.comp tendsto_snd)
  refine hcomb.congr fun p ↦ ?_
  have hi_loc : LocallyIntegrable (fun t : ℝ ↦ Complex.exp (-s * t) * f t) volume := by
    simpa only [mul_comm] using hf.continuous_mul (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * t))
  have hi1 := (hi_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable (a := p.1) (b := 0)
  have hi2 := (hi_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable (a := 0) (b := p.2)
  exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2

/-- An *absolutely continuous Laplace pair* $(f_l, f_r)$ for $F$ on $\Omega_{a, b}$ with
separatrix $\mathrm{Re}\,s = c$. -/
structure IsAbsContLaplacePair (F : ℂ → ℂ) (f_l f_r : ℝ → ℂ) (a : EReal) (c : ℝ) (b : EReal) :
    Prop where
  /-- The separatrix lies strictly to the right of $a$. -/
  hac : a < (c : EReal)
  /-- The separatrix lies strictly to the left of $b$. -/
  hcb : (c : EReal) < b
  /-- $F$ is meromorphic on $\Omega_{a, b}$. -/
  meromorphicOn : MeromorphicOn F (verticalStrip a b)
  /-- $f_l$ is locally integrable on $\mathbb{R}$. -/
  locInt_left : LocallyIntegrable f_l volume
  /-- $f_r$ is locally integrable on $\mathbb{R}$. -/
  locInt_right : LocallyIntegrable f_r volume
  /-- $F(s) = \int_{-\infty}^{+\infty} e^{-s t} f_l(t)\,dt$ on $\Omega_{a, c}$. -/
  rep_left : ∀ s ∈ verticalStrip a (c : EReal),
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * t) * f_l t)
      (atBot ×ˢ atTop) (𝓝 (F s))
  /-- $F(s) = \int_{-\infty}^{+\infty} e^{-s t} f_r(t)\,dt$ on $\Omega_{c, b}$. -/
  rep_right : ∀ s ∈ verticalStrip (c : EReal) b,
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * t) * f_r t)
      (atBot ×ˢ atTop) (𝓝 (F s))

/-- Every absolutely continuous Laplace pair $(f_l, f_r)$ induces a Laplace pair
$(\mu_l, \mu_r)$ with $\mu_{l,r}(t) = \int_0^t f_{l,r}(u)\,du$. -/
theorem IsAbsContLaplacePair.toIsLaplacePair {F : ℂ → ℂ} {f_l f_r : ℝ → ℂ}
    {a : EReal} {c : ℝ} {b : EReal} (h : IsAbsContLaplacePair F f_l f_r a c b) :
    IsLaplacePair F (absContPrimitive f_l) (absContPrimitive f_r) a c b where
  hac := h.hac
  hcb := h.hcb
  meromorphicOn := h.meromorphicOn
  lbv_left := locallyBoundedVariationOn_absContPrimitive h.locInt_left
  lbv_right := locallyBoundedVariationOn_absContPrimitive h.locInt_right
  norm_left := isMidpointNormalized_absContPrimitive h.locInt_left
  norm_right := isMidpointNormalized_absContPrimitive h.locInt_right
  rep_left := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsa hsc ↦
    (hasBilateralLaplace_absContPrimitive_iff h.locInt_left s (F s)).2
      (h.rep_left s ((mem_verticalStrip_iff _ _ _).2 ⟨hsa, hsc⟩))
  rep_right := (BilateralLaplace.hasBilateralLaplaceOnStrip_iff _ _ _ _).2 fun s hsc hsb ↦
    (hasBilateralLaplace_absContPrimitive_iff h.locInt_right s (F s)).2
      (h.rep_right s ((mem_verticalStrip_iff _ _ _).2 ⟨hsc, hsb⟩))

/-! ### Phragmén–Lindelöf Strip Condition (`def:PL`) and Pole Localization (`def:containnopoles`)
-/

/-- A function $F : \mathbb{C} \to \mathbb{C}$ satisfies the *Phragmén–Lindelöf condition* on the
vertical strip $\Omega_{a, b}$ ($a < b$) if it is meromorphic on $\Omega_{a, b}$, continuous on the
boundary lines $\mathrm{Re}\,s = a, b$ within $\overline{\Omega_{a, b}}$, and admits positive
constants $A, B, Y$ and $0 < K < \frac{\pi}{|b - a|}$ such that
$|F(x + i y)| \le A e^{B e^{K|y|}}$ whenever $a < x < b$ and $|y| \ge Y$. -/
structure SatisfiesPLCondition (F : ℂ → ℂ) (a b : ℝ) : Prop where
  /-- The strip has positive width $a < b$. -/
  hab : a < b
  /-- $F$ is meromorphic on $\Omega_{a, b}$. -/
  meromorphicOn : MeromorphicOn F (verticalStrip a b)
  /-- $F$ is continuous up to the boundary lines $\mathrm{Re}\,s = a, b$. -/
  continuousOn_boundary : ∀ s : ℂ, s.re = a ∨ s.re = b →
    ContinuousWithinAt F (closure (verticalStrip a b)) s
  /-- Double-exponential vertical growth bound on $\Omega_{a, b}$ for $|y| \ge Y$. -/
  exists_bound : ∃ A > 0, ∃ B > 0, ∃ Y > 0, ∃ K > 0,
    K < Real.pi / |b - a| ∧
      ∀ x ∈ Ioo a b, ∀ y : ℝ, Y ≤ |y| →
        ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * Real.exp (B * Real.exp (K * |y|))

/-- Every pole inside $\Omega_{a, b}$ of a meromorphic function satisfying `SatisfiesPLCondition`
must lie in the bounded height region $|\mathrm{Im}\,s| < Y$ (`def:containnopoles`). -/
theorem SatisfiesPLCondition.not_isPoleAt_of_abs_im_ge {F : ℂ → ℂ} {a b A B Y K : ℝ}
    (hbd : ∀ x ∈ Ioo a b, ∀ y : ℝ, Y ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * Real.exp (B * Real.exp (K * |y|)))
    {s : ℂ} (hs : s ∈ verticalStrip a b) (hYs : Y ≤ |s.im|) :
    ¬ Complex.IsPoleAt F s := by
  intro hpole
  have hlim := (Complex.isPoleAt_iff_tendsto_norm_atTop hpole.hasIsolatedSingularityAt).1 hpole
  have hs_re : s.re ∈ Ioo a b := by
    rw [mem_verticalStrip_iff] at hs
    exact ⟨EReal.coe_lt_coe_iff.1 hs.1, EReal.coe_lt_coe_iff.1 hs.2⟩
  let M : ℝ := max A 0 * Real.exp (max B 0 * Real.exp (max K 0 * (|s.im| + 1))) + 1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (Ioi_mem_atTop M))
  let ε : ℝ := min (r / 2) (min ((s.re - a) / 2) (min ((b - s.re) / 2) (1 / 2)))
  have hε : 0 < ε := lt_min (half_pos hr) (lt_min (half_pos (sub_pos.2 hs_re.1))
    (lt_min (half_pos (sub_pos.2 hs_re.2)) (by norm_num)))
  let δ : ℝ := if 0 ≤ s.im then ε else -ε
  have hδ_ne : δ ≠ 0 := by
    dsimp [δ]; split_ifs <;> [exact hε.ne'; exact neg_ne_zero.2 hε.ne']
  let z : ℂ := s + (δ : ℂ) * Complex.I
  have hz_ne : z ≠ s := by
    intro hzs
    have him : z.im = s.im + δ := by
      simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    have him_eq : z.im = s.im := congrArg Complex.im hzs
    exact hδ_ne (by linarith)
  have hz_dist : dist z s < r := by
    rw [dist_eq_norm, show z - s = (δ : ℂ) * Complex.I by simp [z], norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
    have habsδ : |δ| = ε := by
      dsimp [δ]; split_ifs <;> [exact abs_of_pos hε; exact abs_neg _ |>.trans (abs_of_pos hε)]
    rw [habsδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hz_large : M < ‖F z‖ := hball ⟨hz_dist, hz_ne⟩
  have hz_re : z.re ∈ Ioo a b := by simpa [z] using hs_re
  have hz_im : z.im = s.im + δ := by simp [z]
  have hz_abs_im : |s.im| ≤ |z.im| := by
    rw [hz_im]
    dsimp [δ]
    split_ifs with hs0
    · rw [abs_of_nonneg hs0, abs_of_nonneg (add_nonneg hs0 hε.le)]; linarith
    · rw [abs_of_neg (lt_of_not_ge hs0), abs_of_neg (by linarith)]; linarith
  have hz_abs_im_le : |z.im| ≤ |s.im| + 1 := by
    rw [hz_im]
    calc |s.im + δ| ≤ |s.im| + |δ| := abs_add_le _ _
      _ ≤ |s.im| + 1 := by
          have habsδ : |δ| = ε := by
            dsimp [δ]; split_ifs <;> [exact abs_of_pos hε; exact abs_neg _ |>.trans (abs_of_pos hε)]
          rw [habsδ]
          linarith [min_le_right (r / 2) (min ((s.re - a) / 2) (min ((b - s.re) / 2) (1 / 2))),
            min_le_right ((s.re - a) / 2) (min ((b - s.re) / 2) (1 / 2)),
            min_le_right ((b - s.re) / 2) (1 / 2)]
  have hF_bd := hbd z.re hz_re z.im (hYs.trans hz_abs_im)
  have hzeq : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
  rw [hzeq] at hF_bd
  have hup : A * Real.exp (B * Real.exp (K * |z.im|)) < M := by
    have hK : K * |z.im| ≤ max K 0 * (|s.im| + 1) :=
      mul_le_mul (le_max_left _ _) hz_abs_im_le (abs_nonneg _) (le_max_right _ _)
    have hB : B * Real.exp (K * |z.im|) ≤ max B 0 * Real.exp (max K 0 * (|s.im| + 1)) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hK) (Real.exp_pos _).le (le_max_right _ _)
    have hA : A * Real.exp (B * Real.exp (K * |z.im|)) ≤
        max A 0 * Real.exp (max B 0 * Real.exp (max K 0 * (|s.im| + 1))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hB) (Real.exp_pos _).le (le_max_right _ _)
    linarith
  linarith

/-- Inside $\Omega_{a, b}$, a function satisfying `SatisfiesPLCondition` has a removable singularity
for $|\mathrm{Im}\,s| \ge Y$ (`def:containnopoles`). -/
theorem SatisfiesPLCondition.isRemovableSingularityAt_of_abs_im_ge {F : ℂ → ℂ} {a b A B Y K : ℝ}
    (hmer : MeromorphicOn F (verticalStrip a b))
    (hbd : ∀ x ∈ Ioo a b, ∀ y : ℝ, Y ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * Real.exp (B * Real.exp (K * |y|)))
    {s : ℂ} (hs : s ∈ verticalStrip a b) (hYs : Y ≤ |s.im|) :
    Complex.IsRemovableSingularityAt F s := by
  have hnot : ¬ Complex.IsPoleAt F s :=
    SatisfiesPLCondition.not_isPoleAt_of_abs_im_ge hbd hs hYs
  have hm : MeromorphicAt F s := hmer s hs
  have hnonneg : 0 ≤ meromorphicOrderAt F s := by
    by_contra hlt
    exact hnot ⟨hm, lt_of_not_ge hlt⟩
  exact (Complex.isRemovableSingularityAt_iff_meromorphicOrderAt_nonneg hm).2 hnonneg

/-- Inside $\Omega_{a, b}$, a continuous function satisfying `SatisfiesPLCondition` is analytic for
$|\mathrm{Im}\,s| \ge Y$ (`def:containnopoles`). -/
theorem SatisfiesPLCondition.analyticAt_of_abs_im_ge {F : ℂ → ℂ} {a b : ℝ}
    (hPL : SatisfiesPLCondition F a b) :
    ∃ Y > 0, ∀ s ∈ verticalStrip a b, Y ≤ |s.im| →
      ContinuousAt F s → AnalyticAt ℂ F s := by
  obtain ⟨A, -, B, -, Y, hY, K, -, -, _⟩ := hPL.exists_bound
  exact ⟨Y, hY, fun s hs _ hcont ↦ (hPL.meromorphicOn s hs).analyticAt hcont⟩

end Papers.arxiv_2604_04162
