module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2610_07404.SphereUniform

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multivariate and Projected Convex Orders for Radial Distributions

This module formalizes Section 2.3.1 of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`), building on
`Papers.«arxiv-2610.07404».SphereUniform`:

1. **Multivariate convex order for radial distributions (Proposition 3)**:
   `radial_convexOrderRV_iff` proves that for $d \ge 2$, $U_d \sim \mathrm{Unif}(\mathbb{S}^{d-1})$,
   and $L^1$ nonnegative radii $R, S$ independent of $U_d$,
   $R U_d \lesssim_{\mathrm{cx}} S U_d \iff R \lesssim_{\mathrm{icx}} S$.
2. **Symmetric laws and projected convex order for radial distributions (Lemma 3, Proposition 4)**:
   `symmetric_real_convexOrderRV_iff` and `radial_projectedConvexOrderRV_iff` establish the
   three-way `List.TFAE` equivalence between $X \lesssim_{\mathrm{1d-proj-cx}} Y$,
   $R V_d \lesssim_{\mathrm{cx}} S V_d$, and $R |V_d| \lesssim_{\mathrm{icx}} S |V_d|$.

## Main declarations

* `Papers.«arxiv-2610.07404».radial_convexOrderRV_iff`: Proposition 3.
* `Papers.«arxiv-2610.07404».symmetric_real_convexOrderRV_iff`: Lemma 3.
* `Papers.«arxiv-2610.07404».radial_projectedConvexOrderRV_iff`: Proposition 4.

## Source correspondence

* Section 2.3.1, Proposition 3: `radial_convexOrderRV_iff`.
* Section 2.3.1, Lemma 3: `symmetric_real_convexOrderRV_iff`.
* Section 2.3.1, Proposition 4: `radial_projectedConvexOrderRV_iff`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 1. Multivariate convex order for radial distributions (Proposition 3) -/

section RadialConvexOrder

private lemma ae_norm_eq_one_of_hasLaw_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    ∀ᵐ ω ∂P, ‖U ω‖ = 1 := by
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [← ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ = 1) hU.aemeasurable hm,
    hU.map_eq]
  exact ae_norm_eq_one_uniformSphereMeasure hd

private lemma integrable_smul_of_hasLaw_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {R : Ω → ℝ} (hR : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    Integrable (fun ω ↦ R ω • U ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ R ω • U ω) P :=
    hR.aestronglyMeasurable.smul hU.aemeasurable.aestronglyMeasurable
  refine hR.norm.mono' hmeas ?_
  filter_upwards [ae_norm_eq_one_of_hasLaw_sphere hd hU] with ω hω
  rw [norm_smul, hω, mul_one]

private lemma map_pair_eq_prod_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR_meas : AEMeasurable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P)
    (hRU : ProbabilityTheory.IndepFun R U P) :
    P.map (fun ω ↦ (R ω, U ω)) = (P.map R).prod (uniformSphereMeasure d) := by
  rw [← hU.map_eq]
  exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hR_meas hU.aemeasurable).mp hRU

private lemma integral_lipschitz_smul_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P)
    (hRU : ProbabilityTheory.IndepFun R U P)
    {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_lip : LipschitzWith K φ) :
    ∫ ω, φ (R ω • U ω) ∂P =
      ∫ ω, (∫ u, φ (R ω • u) ∂(uniformSphereMeasure d)) ∂P := by
  have : IsProbabilityMeasure (uniformSphereMeasure d) :=
    isProbabilityMeasure_uniformSphereMeasure hd
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ φ (p.1 • p.2)
  have hF_cont : Continuous F := hφ_lip.continuous.comp (continuous_fst.smul continuous_snd)
  have hF_int : Integrable F ((P.map R).prod (uniformSphereMeasure d)) := by
    have hR_abs : Integrable (fun r : ℝ ↦ |r|) (P.map R) :=
      (integrable_map_measure continuous_abs.aestronglyMeasurable hR.aemeasurable).mpr hR.abs
    have hU_norm : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖)
        (uniformSphereMeasure d) :=
      (integrable_const (1 : ℝ)).congr
        ((ae_norm_eq_one_uniformSphereMeasure hd).mono fun _ hu ↦ hu.symm)
    have hprod_mul : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ |p.1| * ‖p.2‖)
        ((P.map R).prod (uniformSphereMeasure d)) := by
      simpa only [smul_eq_mul] using hR_abs.smul_prod hU_norm
    refine ((integrable_const ‖φ 0‖).add (hprod_mul.const_mul (K : ℝ))).mono'
      hF_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hd_le : ‖φ (p.1 • p.2) - φ 0‖ ≤ (K : ℝ) * (|p.1| * ‖p.2‖) := by
      simpa only [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs] using
        hφ_lip.dist_le_mul (p.1 • p.2) 0
    calc ‖F p‖ = ‖φ 0 + (φ (p.1 • p.2) - φ 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖φ 0‖ + ‖φ (p.1 • p.2) - φ 0‖ := norm_add_le _ _
      _ ≤ ‖φ 0‖ + (K : ℝ) * (|p.1| * ‖p.2‖) := add_le_add_right hd_le _
  let g : ℝ → ℝ := fun r ↦ ∫ u, φ (r • u) ∂(uniformSphereMeasure d)
  have hg_meas : AEStronglyMeasurable g (P.map R) :=
    hF_int.integral_prod_left.aestronglyMeasurable
  calc ∫ ω, φ (R ω • U ω) ∂P
      = ∫ p, F p ∂(P.map (fun ω ↦ (R ω, U ω))) :=
          (integral_map (hR.aemeasurable.prodMk hU.aemeasurable)
            hF_cont.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((P.map R).prod (uniformSphereMeasure d)) := by
          rw [map_pair_eq_prod_sphere hR.aemeasurable hU hRU]
    _ = ∫ r, g r ∂(P.map R) := integral_prod F hF_int
    _ = ∫ ω, g (R ω) ∂P := integral_map hR.aemeasurable hg_meas

private lemma convexOn_stopLoss_norm_sub (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) : ConvexOn ℝ Set.univ (fun x : E ↦ max (‖x‖ - t) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ - t ≤ a * (‖x‖ - t) + b * (‖y‖ - t) := by
    have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le (a • x) (b • y)).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    linarith [show a * t + b * t = t by rw [← add_mul, hab, one_mul]]
  have hle : a * (‖x‖ - t) + b * (‖y‖ - t) ≤ a * max (‖x‖ - t) 0 + b * max (‖y‖ - t) 0 :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hnn : 0 ≤ a * max (‖x‖ - t) 0 + b * max (‖y‖ - t) 0 :=
    add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  simpa only [smul_eq_mul] using max_le (htri.trans hle) hnn

private lemma ae_stopLoss_norm_sub_smul_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {R : Ω → ℝ} (hR_nn : ∀ᵐ ω ∂P, 0 ≤ R ω)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) (t : ℝ) :
    (fun ω ↦ max (‖R ω • U ω‖ - t) 0) =ᵐ[P] fun ω ↦ max (R ω - t) 0 := by
  filter_upwards [hR_nn, ae_norm_eq_one_of_hasLaw_sphere hd hU] with ω hR0 hU0
  rw [norm_smul, hU0, mul_one, Real.norm_of_nonneg hR0]

private lemma integrable_comp_lipschitz_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    Integrable (fun ω ↦ g (Z ω)) P := by
  refine ((integrable_const ‖g 0‖).add (hZ.norm.const_mul (K : ℝ))).mono'
    (hg.continuous.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hd_le : ‖g (Z ω) - g 0‖ ≤ (K : ℝ) * ‖Z ω‖ := by
    simpa only [dist_eq_norm, sub_zero] using hg.dist_le_mul (Z ω) 0
  calc ‖g (Z ω)‖ = ‖g 0 + (g (Z ω) - g 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g 0‖ + ‖g (Z ω) - g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + (K : ℝ) * ‖Z ω‖ := add_le_add_right hd_le _

/-- **Proposition 3**: for `d ≥ 2`, `U₁, U₂` uniformly distributed on
$\mathbb{S}^{d-1}$, nonnegative `L¹` radii `R, S` independent of `U₁, U₂`, and random vectors
`X 𝒟= R • U₁`, `Y 𝒟= S • U₂`, multivariate convex order `X ≲_cx Y` holds if and only if
increasing convex order `R ≲_icx S` holds for the radii. -/
theorem radial_convexOrderRV_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {d : ℕ} (hd : 2 ≤ d)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {X : Ω₁ → EuclideanSpace ℝ (Fin d)} {Y : Ω₂ → EuclideanSpace ℝ (Fin d)}
    {R : Ω₁ → ℝ} {S : Ω₂ → ℝ}
    {U₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {U₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hR_int : Integrable R ℙ₁) (hS_int : Integrable S ℙ₂)
    (hR_nn : ∀ᵐ ω ∂ℙ₁, 0 ≤ R ω) (hS_nn : ∀ᵐ ω ∂ℙ₂, 0 ≤ S ω)
    (hU₁ : ProbabilityTheory.HasLaw U₁ (uniformSphereMeasure d) ℙ₁)
    (hU₂ : ProbabilityTheory.HasLaw U₂ (uniformSphereMeasure d) ℙ₂)
    (hRU₁ : ProbabilityTheory.IndepFun R U₁ ℙ₁)
    (hSU₂ : ProbabilityTheory.IndepFun S U₂ ℙ₂)
    (hX : ProbabilityTheory.IdentDistrib X (fun ω ↦ R ω • U₁ ω) ℙ₁ ℙ₁)
    (hY : ProbabilityTheory.IdentDistrib Y (fun ω ↦ S ω • U₂ ω) ℙ₂ ℙ₂) :
    ConvexOrderRV ℙ₁ X ℙ₂ Y ↔ IncreasingConvexOrderRV ℙ₁ R ℙ₂ S := by
  have hd1 : 1 ≤ d := by omega
  have hRU₁_int : Integrable (fun ω ↦ R ω • U₁ ω) ℙ₁ :=
    integrable_smul_of_hasLaw_sphere hd1 hR_int hU₁
  have hSU₂_int : Integrable (fun ω ↦ S ω • U₂ ω) ℙ₂ :=
    integrable_smul_of_hasLaw_sphere hd1 hS_int hU₂
  rw [IdentDistrib.convexOrderRV_iff hX hY]
  refine ⟨fun hcx ↦ ?_, fun hicx ↦ ?_⟩
  · rw [increasingConvexOrderRV_iff_stopLoss hR_int hS_int]
    intro t
    have hae₁ := ae_stopLoss_norm_sub_smul_sphere hd1 hR_nn hU₁ t
    have hae₂ := ae_stopLoss_norm_sub_smul_sphere hd1 hS_nn hU₂ t
    have hφ₁ : Integrable (fun ω ↦ max (‖R ω • U₁ ω‖ - t) 0) ℙ₁ :=
      ((hR_int.sub (integrable_const t)).pos_part).congr hae₁.symm
    have hφ₂ : Integrable (fun ω ↦ max (‖S ω • U₂ ω‖ - t) 0) ℙ₂ :=
      ((hS_int.sub (integrable_const t)).pos_part).congr hae₂.symm
    have hle := hcx.integral_convexOn_le (convexOn_stopLoss_norm_sub _ t) hφ₁ hφ₂
    rwa [integral_congr_ae hae₁, integral_congr_ae hae₂] at hle
  · rw [convexOrderRV_iff_forall_lipschitz hRU₁_int hSU₂_int]
    intro K φ hφ_conv hφ_lip
    have : IsProbabilityMeasure (uniformSphereMeasure d) :=
      isProbabilityMeasure_uniformSphereMeasure hd1
    let g : ℝ → ℝ := fun r ↦ ∫ u, φ (r • u) ∂(uniformSphereMeasure d)
    let gtilde : ℝ → ℝ := fun r ↦ g (max r 0)
    have hint_sphere (r : ℝ) :
        Integrable (fun u ↦ φ (r • u)) (uniformSphereMeasure d) := by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (r • u)) :=
        hφ_lip.continuous.comp (continuous_const_smul r)
      refine ((integrable_const (‖φ 0‖ + (K : ℝ) * |r|)).mono'
        hcont.aestronglyMeasurable ?_)
      filter_upwards [ae_norm_eq_one_uniformSphereMeasure hd1] with u hu
      have hd_le : ‖φ (r • u) - φ 0‖ ≤ (K : ℝ) * |r| := by
        simpa only [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, hu, mul_one] using
          hφ_lip.dist_le_mul (r • u) 0
      calc ‖φ (r • u)‖ = ‖φ 0 + (φ (r • u) - φ 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖φ 0‖ + ‖φ (r • u) - φ 0‖ := norm_add_le _ _
        _ ≤ ‖φ 0‖ + (K : ℝ) * |r| := add_le_add_right hd_le _
    have hg_even (r : ℝ) : g (-r) = g r := by
      dsimp only [g]
      let O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        LinearIsometryEquiv.neg ℝ
      have hL : ∫ u, φ (r • O u) ∂(uniformSphereMeasure d) = ∫ u, φ ((-r) • u)
          ∂(uniformSphereMeasure d) := by
        congr 1; ext u; simp [O, neg_smul, smul_neg]
      have hM : ∫ u, φ (r • u) ∂((uniformSphereMeasure d).map O) =
          ∫ u, φ (r • O u) ∂(uniformSphereMeasure d) :=
        integral_map O.continuous.measurable.aemeasurable
          (hφ_lip.continuous.comp (continuous_const_smul r)).aestronglyMeasurable
      rw [← hL, ← hM, isRadialMeasure_iff.mp (isRadialMeasure_uniformSphereMeasure d) O]
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only [g]
      have hpt : (fun u : EuclideanSpace ℝ (Fin d) ↦ φ ((a * r₁ + b * r₂) • u)) ≤
          fun u ↦ a * φ (r₁ • u) + b * φ (r₂ • u) := fun u ↦ by
        dsimp only
        have heq : (a * r₁ + b * r₂) • u = a • (r₁ • u) + b • (r₂ • u) := by
          rw [add_smul, mul_smul, mul_smul]
        rw [heq]
        exact hφ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
      have hint_rhs : Integrable (fun u ↦ a * φ (r₁ • u) + b * φ (r₂ • u))
          (uniformSphereMeasure d) :=
        ((hint_sphere r₁).const_mul a).add ((hint_sphere r₂).const_mul b)
      have hmono := integral_mono (hint_sphere (a * r₁ + b * r₂)) hint_rhs hpt
      rw [integral_add ((hint_sphere r₁).const_mul a) ((hint_sphere r₂).const_mul b),
        integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hg_mono_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → g x ≤ g y := by
      intro x y hx hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · have hy_pos : 0 < y := hx.trans_lt hlt
        let a : ℝ := (y + x) / (2 * y)
        let b : ℝ := (y - x) / (2 * y)
        have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
        have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hy_pos.ne']; ring
        have hcomb : a • y + b • (-y) = x := by
          dsimp only [a, b]; simp only [smul_eq_mul]; field_simp [hy_pos.ne']; ring
        have hcv := hg_conv.2 (mem_univ y) (mem_univ (-y)) ha hb hab
        rw [hcomb, hg_even y] at hcv
        simp only [smul_eq_mul] at hcv
        linarith [show a * g y + b * g y = g y by rw [← add_mul, hab, one_mul]]
    have hgt_mono : Monotone gtilde := fun x y hxy ↦
      hg_mono_nn (le_max_right x 0) (max_le_max_right 0 hxy)
    have hgt_conv : ConvexOn ℝ Set.univ gtilde := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only [gtilde]
      have hmax_le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
        max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
          (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      have h1 : g (max (a * x + b * y) 0) ≤ g (a * max x 0 + b * max y 0) :=
        hg_mono_nn (le_max_right _ 0) hmax_le
      have h2 := hg_conv.2 (mem_univ (max x 0)) (mem_univ (max y 0)) ha hb hab
      simpa only [smul_eq_mul] using h1.trans h2
    have hg_lip : LipschitzWith K g := by
      refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hint_sphere r₁) (hint_sphere r₂)]
      have hpt : ∀ᵐ u ∂uniformSphereMeasure d,
          ‖φ (r₁ • u) - φ (r₂ • u)‖ ≤ (K : ℝ) * |r₁ - r₂| := by
        filter_upwards [ae_norm_eq_one_uniformSphereMeasure hd1] with u hu
        have hd_le := hφ_lip.dist_le_mul (r₁ • u) (r₂ • u)
        rw [Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one,
          Real.norm_eq_abs] at hd_le
        exact hd_le
      calc |∫ u, (φ (r₁ • u) - φ (r₂ • u)) ∂uniformSphereMeasure d|
          ≤ ∫ u, ‖φ (r₁ • u) - φ (r₂ • u)‖ ∂uniformSphereMeasure d := by
              rw [← Real.norm_eq_abs]
              exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (K : ℝ) * |r₁ - r₂| ∂uniformSphereMeasure d :=
              integral_mono_ae ((hint_sphere r₁).sub (hint_sphere r₂)).norm (integrable_const _)
                hpt
        _ = (K : ℝ) * |r₁ - r₂| := by rw [integral_const, probReal_univ, one_smul]
    have hgt_lip : LipschitzWith K gtilde :=
      (by simpa only [mul_one, id_eq, Function.comp_def] using
        hg_lip.comp (LipschitzWith.id.max_const (0 : ℝ)) :
        LipschitzWith K (fun r ↦ g (max r 0)))
    have hext := hicx.extendedExpectation_le hgt_mono hgt_conv
    rw [extendedExpectation_comp_eq_coe_integral (integrable_comp_lipschitz_real hR_int hgt_lip),
      extendedExpectation_comp_eq_coe_integral (integrable_comp_lipschitz_real hS_int hgt_lip),
      EReal.coe_le_coe_iff] at hext
    have hae_R : (fun ω ↦ gtilde (R ω)) =ᵐ[ℙ₁] fun ω ↦ g (R ω) :=
      hR_nn.mono fun ω hω ↦ by dsimp only [gtilde]; rw [max_eq_left hω]
    have hae_S : (fun ω ↦ gtilde (S ω)) =ᵐ[ℙ₂] fun ω ↦ g (S ω) :=
      hS_nn.mono fun ω hω ↦ by dsimp only [gtilde]; rw [max_eq_left hω]
    rw [integral_congr_ae hae_R, integral_congr_ae hae_S] at hext
    rw [integral_lipschitz_smul_sphere hd1 hR_int hU₁ hRU₁ hφ_lip,
      integral_lipschitz_smul_sphere hd1 hS_int hU₂ hSU₂ hφ_lip]
    exact hext

end RadialConvexOrder

/-! ### 2. Symmetric laws and radial projected convex order (Lemma 3 & Proposition 4) -/

section RadialProjectedOrder

/-- **Lemma 3**: for real-valued `L¹` random variables `Ξ` and `Υ`
with symmetric distributions, `Ξ ≲_cx Υ` holds if and only if `|Ξ| ≲_icx |Υ|`. -/
theorem symmetric_real_convexOrderRV_iff {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {Ξ : Ω₁ → ℝ} (hΞ : Integrable Ξ ℙ₁)
    (hsymΞ : IsSymmetricRV ℙ₁ Ξ)
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Υ : Ω₂ → ℝ} (hΥ : Integrable Υ ℙ₂)
    (hsymΥ : IsSymmetricRV ℙ₂ Υ) :
    ConvexOrderRV ℙ₁ Ξ ℙ₂ Υ ↔
      IncreasingConvexOrderRV ℙ₁ (fun ω ↦ |Ξ ω|) ℙ₂ (fun ω ↦ |Υ ω|) :=
  convexOrderRV_iff_increasingConvexOrderRV_abs hΞ hsymΞ hΥ hsymΥ

private lemma identDistrib_mul_coord_isometry_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR : AEMeasurable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P)
    (hRU : ProbabilityTheory.IndepFun R U P)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ R ω * (O (U ω)).ofLp ⟨0, hd⟩)
      (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) P P := by
  have hm₁ : AEMeasurable (fun ω ↦ R ω * (O (U ω)).ofLp ⟨0, hd⟩) P :=
    hR.mul (((continuous_apply (⟨0, hd⟩ : Fin d)).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp
        O.continuous)).measurable.comp_aemeasurable hU.aemeasurable)
  have hm₂ : AEMeasurable (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) P :=
    hR.mul (((continuous_apply (⟨0, hd⟩ : Fin d)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp_aemeasurable hU.aemeasurable)
  refine ⟨hm₁, hm₂, ?_⟩
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ p.1 * p.2.ofLp ⟨0, hd⟩
  have hg_meas : Measurable g :=
    measurable_fst.mul (((continuous_apply (⟨0, hd⟩ : Fin d)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp measurable_snd)
  have hOU_meas : AEMeasurable (fun ω ↦ O (U ω)) P :=
    O.continuous.measurable.comp_aemeasurable hU.aemeasurable
  have hmap_O : P.map (fun ω ↦ (R ω, O (U ω))) = (P.map R).prod (uniformSphereMeasure d) := by
    have hU_O : ProbabilityTheory.HasLaw (O ∘ U) (uniformSphereMeasure d) P := by
      refine ⟨hOU_meas, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable O.continuous.measurable.aemeasurable
        hU.aemeasurable, hU.map_eq,
        isRadialMeasure_iff.mp (isRadialMeasure_uniformSphereMeasure d) O]
    have hRU_O : ProbabilityTheory.IndepFun R (O ∘ U) P :=
      hRU.comp measurable_id O.continuous.measurable
    exact map_pair_eq_prod_sphere hR hU_O hRU_O
  have hcomp₁ : (fun ω ↦ R ω * (O (U ω)).ofLp ⟨0, hd⟩) = g ∘ fun ω ↦ (R ω, O (U ω)) := rfl
  have hcomp₂ : (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) = g ∘ fun ω ↦ (R ω, U ω) := rfl
  rw [hcomp₁, hcomp₂,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hR.prodMk hOU_meas),
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hR.prodMk hU.aemeasurable),
    hmap_O, map_pair_eq_prod_sphere hR hU hRU]

private lemma integrable_mul_firstCoord_of_hasLaw_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {R : Ω → ℝ} (hR : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    Integrable (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) P :=
    hR.aestronglyMeasurable.mul
      (((continuous_apply (⟨0, hd⟩ : Fin d)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).measurable.comp_aemeasurable
        hU.aemeasurable).aestronglyMeasurable
  refine hR.norm.mono' hm ?_
  filter_upwards [ae_norm_eq_one_of_hasLaw_sphere hd hU] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  have hcoord : |(U ω).ofLp ⟨0, hd⟩| ≤ 1 := by
    have hle := PiLp.norm_apply_le (U ω) (⟨0, hd⟩ : Fin d)
    simpa [Real.norm_eq_abs, hω] using hle
  exact mul_le_of_le_one_right (abs_nonneg _) hcoord

private lemma isSymmetricRV_mul_firstCoord_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → ℝ} (hR : Integrable R P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P)
    (hRU : ProbabilityTheory.IndepFun R U P) :
    IsSymmetricRV P (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩) := by
  have hid := identDistrib_mul_coord_isometry_sphere hd hR.aemeasurable hU hRU
    (LinearIsometryEquiv.neg ℝ)
  have hneg : (fun ω ↦ R ω * ((LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (U ω)).ofLp ⟨0, hd⟩) =
      fun ω ↦ -(R ω * (U ω).ofLp ⟨0, hd⟩) := by
    ext ω; simp [mul_neg]
  rw [hneg] at hid
  have hmap : P.map (fun ω ↦ -(R ω * (U ω).ofLp ⟨0, hd⟩)) =
      (P.map (fun ω ↦ R ω * (U ω).ofLp ⟨0, hd⟩)).map (fun x : ℝ ↦ -x) :=
    (AEMeasurable.map_map_of_aemeasurable continuous_neg.measurable.aemeasurable
      (integrable_mul_firstCoord_of_hasLaw_sphere hd hR hU).aemeasurable).symm
  rw [isSymmetricRV_iff, ← hmap]
  exact hid.map_eq

private lemma identDistrib_abs_mul_firstCoord_sphere {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 1 ≤ d) {P : Measure Ω} {R : Ω → ℝ} (hR : Integrable R P)
    (hRnn : ∀ᵐ ω ∂P, 0 ≤ R ω)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ProbabilityTheory.HasLaw U (uniformSphereMeasure d) P) :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ |R ω * (U ω).ofLp ⟨0, hd⟩|) (fun ω ↦ R ω * |(U ω).ofLp ⟨0, hd⟩|) P P := by
  have hm : AEMeasurable (fun ω ↦ R ω * |(U ω).ofLp ⟨0, hd⟩|) P :=
    hR.aemeasurable.mul
      ((continuous_abs.comp ((continuous_apply (⟨0, hd⟩ : Fin d)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))).measurable.comp_aemeasurable
          hU.aemeasurable)
  refine ⟨(integrable_mul_firstCoord_of_hasLaw_sphere hd hR hU).abs.aemeasurable, hm,
    Measure.map_congr ?_⟩
  filter_upwards [hRnn] with ω hω
  rw [abs_mul, abs_of_nonneg hω]

/-- **Proposition 4**: for `d ≥ 2`, `U₁, U₂` uniformly
distributed on $\mathbb{S}^{d-1}$, nonnegative `L¹` radii `R, S` independent of `U₁, U₂`, and
random vectors `X 𝒟= R • U₁`, `Y 𝒟= S • U₂`, writing $V_d = e_1' U_d$, the following are
equivalent:
1. `ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y`;
2. `ConvexOrderRV ℙ₁ (R * V₁) ℙ₂ (S * V₂)`;
3. `IncreasingConvexOrderRV ℙ₁ (R * |V₁|) ℙ₂ (S * |V₂|)`. -/
theorem radial_projectedConvexOrderRV_iff {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ} (hd : 2 ≤ d)
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁]
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂]
    {X : Ω₁ → EuclideanSpace ℝ (Fin d)} {Y : Ω₂ → EuclideanSpace ℝ (Fin d)}
    {R : Ω₁ → ℝ} {S : Ω₂ → ℝ}
    {U₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {U₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hR_int : Integrable R ℙ₁) (hS_int : Integrable S ℙ₂)
    (hR_nn : ∀ᵐ ω ∂ℙ₁, 0 ≤ R ω) (hS_nn : ∀ᵐ ω ∂ℙ₂, 0 ≤ S ω)
    (hU₁ : ProbabilityTheory.HasLaw U₁ (uniformSphereMeasure d) ℙ₁)
    (hU₂ : ProbabilityTheory.HasLaw U₂ (uniformSphereMeasure d) ℙ₂)
    (hRU₁ : ProbabilityTheory.IndepFun R U₁ ℙ₁)
    (hSU₂ : ProbabilityTheory.IndepFun S U₂ ℙ₂)
    (hX : ProbabilityTheory.IdentDistrib X (fun ω ↦ R ω • U₁ ω) ℙ₁ ℙ₁)
    (hY : ProbabilityTheory.IdentDistrib Y (fun ω ↦ S ω • U₂ ω) ℙ₂ ℙ₂) :
    List.TFAE [
      ProjectedConvexOrderRV ℙ₁ X ℙ₂ Y,
      ConvexOrderRV ℙ₁ (fun ω ↦ R ω * (U₁ ω).ofLp ⟨0, by omega⟩)
        ℙ₂ (fun ω ↦ S ω * (U₂ ω).ofLp ⟨0, by omega⟩),
      IncreasingConvexOrderRV ℙ₁ (fun ω ↦ R ω * |(U₁ ω).ofLp ⟨0, by omega⟩|)
        ℙ₂ (fun ω ↦ S ω * |(U₂ ω).ofLp ⟨0, by omega⟩|)] := by
  have hd1 : 1 ≤ d := by omega
  let i₀ : Fin d := ⟨0, hd1⟩
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have he₁_sphere : e₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i₀
  have hRU₁_int : Integrable (fun ω ↦ R ω • U₁ ω) ℙ₁ :=
    integrable_smul_of_hasLaw_sphere hd1 hR_int hU₁
  have hSU₂_int : Integrable (fun ω ↦ S ω • U₂ ω) ℙ₂ :=
    integrable_smul_of_hasLaw_sphere hd1 hS_int hU₂
  have hRV₁_int : Integrable (fun ω ↦ R ω * (U₁ ω).ofLp i₀) ℙ₁ :=
    integrable_mul_firstCoord_of_hasLaw_sphere hd1 hR_int hU₁
  have hSV₂_int : Integrable (fun ω ↦ S ω * (U₂ ω).ofLp i₀) ℙ₂ :=
    integrable_mul_firstCoord_of_hasLaw_sphere hd1 hS_int hU₂
  tfae_have 1 ↔ 2 := by
    rw [IdentDistrib.projectedConvexOrderRV_iff hX hY,
      projectedConvexOrderRV_iff_sphere hRU₁_int hSU₂_int]
    have hξ_iff : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ConvexOrderRV ℙ₁ (fun ω ↦ ⟪ξ, R ω • U₁ ω⟫) ℙ₂ (fun ω ↦ ⟪ξ, S ω • U₂ ω⟫) ↔
          ConvexOrderRV ℙ₁ (fun ω ↦ R ω * (U₁ ω).ofLp i₀)
            ℙ₂ (fun ω ↦ S ω * (U₂ ω).ofLp i₀) := by
      intro ξ hξ
      have hnorm : ‖ξ‖ = ‖e₁‖ := by
        rw [Metric.mem_sphere, dist_zero_right] at hξ he₁_sphere
        rw [hξ, he₁_sphere]
      let O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        Submodule.reflection (ℝ ∙ (ξ - e₁))ᗮ
      have hOξ : O ξ = e₁ := Submodule.reflection_sub hnorm
      have hinner_eq (u : EuclideanSpace ℝ (Fin d)) : ⟪ξ, u⟫ = (O u).ofLp i₀ := by
        rw [← O.inner_map_map, hOξ]
        simp [e₁, EuclideanSpace.inner_single_left]
      have hid₁ : ProbabilityTheory.IdentDistrib (fun ω ↦ ⟪ξ, R ω • U₁ ω⟫)
          (fun ω ↦ R ω * (U₁ ω).ofLp i₀) ℙ₁ ℙ₁ := by
        have heq : (fun ω ↦ ⟪ξ, R ω • U₁ ω⟫) = fun ω ↦ R ω * (O (U₁ ω)).ofLp i₀ := by
          ext ω; rw [inner_smul_right, hinner_eq]
        rw [heq]
        exact identDistrib_mul_coord_isometry_sphere hd1 hR_int.aemeasurable hU₁ hRU₁ O
      have hid₂ : ProbabilityTheory.IdentDistrib (fun ω ↦ ⟪ξ, S ω • U₂ ω⟫)
          (fun ω ↦ S ω * (U₂ ω).ofLp i₀) ℙ₂ ℙ₂ := by
        have heq : (fun ω ↦ ⟪ξ, S ω • U₂ ω⟫) = fun ω ↦ S ω * (O (U₂ ω)).ofLp i₀ := by
          ext ω; rw [inner_smul_right, hinner_eq]
        rw [heq]
        exact identDistrib_mul_coord_isometry_sphere hd1 hS_int.aemeasurable hU₂ hSU₂ O
      exact IdentDistrib.convexOrderRV_iff hid₁ hid₂
    constructor
    · intro h
      exact (hξ_iff e₁ he₁_sphere).mp (h e₁ he₁_sphere)
    · intro h ξ hξ
      exact (hξ_iff ξ hξ).mpr h
  tfae_have 2 ↔ 3 := by
    rw [symmetric_real_convexOrderRV_iff hRV₁_int
        (isSymmetricRV_mul_firstCoord_sphere hd1 hR_int hU₁ hRU₁)
      hSV₂_int (isSymmetricRV_mul_firstCoord_sphere hd1 hS_int hU₂ hSU₂)]
    exact IdentDistrib.increasingConvexOrderRV_iff
      (identDistrib_abs_mul_firstCoord_sphere hd1 hR_int hR_nn hU₁)
      (identDistrib_abs_mul_firstCoord_sphere hd1 hS_int hS_nn hU₂)
  tfae_finish

end RadialProjectedOrder

end Papers.arxiv_2610_07404
