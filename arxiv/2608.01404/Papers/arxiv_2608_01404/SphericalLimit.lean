module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, "A proof of the Szegő
   conjecture on Jacobi extrema", arXiv:2608.01404v1, https://arxiv.org/abs/2608.01404. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.HarmonicFormula
public import Papers.arxiv_2608_01404.SphericalTail

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.Analysis.MvPolynomial.SphericalZonal
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel

/-!
# Small-Distance Limit Existence for Spherical Distance Graphs (`d ≥ 4`)

Proves the existence of the left-hand limit `lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t))` for every ambient
dimension `4 ≤ d`, building on `Papers.arxiv_2608_01404.SphericalTail`:

1. **Sign change of the limit profile**: using the Liouville normal form of the zonal Bessel-type
   ODE satisfied by `sphericalMehlerLimit d` and Sturm–Picone comparison, proves
   `sphericalMehlerLimitInf d = sInf (sphericalMehlerLimit d '' Set.Ici 0) < 0`.
2. **Existence of `lim_{t ↑ 1} ϑ_μ(G(S^{d-1}, t))`**: combines the quantitative Mehler–Heine
   bound and uniform Gegenbauer tail bound to prove
   `Tendsto (sphericalLegendreInf d) (𝓝[<] 1) (𝓝 (sphericalMehlerLimitInf d))`, and hence the
   exact `Tendsto` and limit-existence theorems for `compactLovaszTheta` on
   `uniformSphereMeasure`, positive scalar multiples, and `volume.toSphere`.

## Main declarations

* `sphericalMehlerLimitInf`, `bddBelow_image_sphericalMehlerLimit_Ici`,
  `sphericalMehlerLimitInf_le`, `sphericalMehlerLimitInf_neg`.
* `tendsto_sphericalLegendreInf_nhdsLT_one_of_four_le`.
* `SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le`,
  `SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le`,
  `SimpleGraph.tendsto_compactLovaszTheta_sphericalDistanceGraph_toSphere_of_four_le`,
  `SimpleGraph.exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le`,
  `SimpleGraph.exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le`,
  `SimpleGraph.exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_toSphere_of_four_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_01404

open Filter Finset MeasureTheory Metric Set TauCeti.Probability Topology
open PaperLib PaperLib.SimpleGraph
open scoped ENNReal InnerProductSpace Nat

/-! ### 1. Sign Change of `sphericalMehlerLimit d` for `4 ≤ d` -/

section SignChange

/-- Global infimum `inf_{w ≥ 0} sphericalMehlerLimit d w` on `[0, ∞)`. -/
def sphericalMehlerLimitInf (d : ℕ) : ℝ :=
  sInf (sphericalMehlerLimit d '' Set.Ici 0)

theorem sphericalMehlerLimitInf_def (d : ℕ) :
    sphericalMehlerLimitInf d = sInf (sphericalMehlerLimit d '' Set.Ici 0) := by
  rfl

theorem bddBelow_image_sphericalMehlerLimit_Ici (d : ℕ) :
    BddBelow (sphericalMehlerLimit d '' Set.Ici 0) :=
  ⟨-1, by rintro _ ⟨w, _, rfl⟩; exact (abs_le.mp (abs_sphericalMehlerLimit_le_one d w)).1⟩

theorem sphericalMehlerLimitInf_le {d : ℕ} {w : ℝ} (hw : 0 ≤ w) :
    sphericalMehlerLimitInf d ≤ sphericalMehlerLimit d w :=
  csInf_le (bddBelow_image_sphericalMehlerLimit_Ici d) ⟨w, hw, rfl⟩

private lemma sphericalMehlerLimit_eq_zonal {d : ℕ} (hd : 4 ≤ d) (w : ℝ) :
    sphericalMehlerLimit d w = sphereZonalNormConst (d - 1) *
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * (Real.sin θ) ^ (d - 3) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 2 ≤ d - 1 := by omega
  have : NeZero (d - 1) := ⟨by omega⟩
  rw [sphericalMehlerLimit_def hd2]
  let ξ : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hinner (η : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
      ⟪(ξ : EuclideanSpace ℝ (Fin (d - 1))), (η : EuclideanSpace ℝ (Fin (d - 1)))⟫_ℝ =
        (η : EuclideanSpace ℝ (Fin (d - 1))) ⟨0, by omega⟩ := by
    simp [ξ, EuclideanSpace.inner_single_left]
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.cos (w * t)) (Set.Icc (-1 : ℝ) 1) := by fun_prop
  have hasm := _root_.MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn ξ hcont
  have hzonal := integral_zonal_uniformSphereMeasure_smul hd1 ξ hasm
  simp only [hinner, smul_eq_mul] at hzonal
  rw [hzonal]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show d - 1 - 2 = d - 3 by omega]
  ring

private def zonalCosInt (d : ℕ) (w : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * (Real.sin θ) ^ (d - 3)

private def zonalCosIntDeriv (d : ℕ) (w : ℝ) : ℝ :=
  -∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin (w * Real.cos θ) * (Real.sin θ) ^ (d - 3)

private def zonalCosIntDeriv2 (d : ℕ) (w : ℝ) : ℝ :=
  -∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.cos (w * Real.cos θ) * (Real.sin θ) ^ (d - 3)

private lemma hasDerivAt_zonalCosInt (d : ℕ) (w : ℝ) :
    HasDerivAt (zonalCosInt d) (zonalCosIntDeriv d w) w := by
  let F : ℝ → ℝ → ℝ := fun u θ ↦ Real.cos (u * Real.cos θ) * (Real.sin θ) ^ (d - 3)
  let F' : ℝ → ℝ → ℝ := fun u θ ↦ -Real.cos θ * Real.sin (u * Real.cos θ) * (Real.sin θ) ^ (d - 3)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := Real.pi) (F := F) (F' := F') (bound := fun _ ↦ (1 : ℝ))
    (Metric.ball_mem_nhds w zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · change HasDerivAt (fun u ↦ ∫ θ in (0 : ℝ)..Real.pi, F u θ)
      (-∫ θ in (0 : ℝ)..Real.pi,
        Real.cos θ * Real.sin (w * Real.cos θ) * (Real.sin θ) ^ (d - 3)) w
    exact h.congr_deriv (by
      dsimp only [F']
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring)
  · exact Filter.Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable
  · exact (by fun_prop : Continuous (F w)).intervalIntegrable 0 Real.pi
  · exact (by fun_prop : Continuous (F' w)).aestronglyMeasurable
  · refine ae_of_all _ fun θ _ u _ ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have h2 : |Real.sin (u * Real.cos θ)| ≤ 1 := Real.abs_sin_le_one _
    have h3 : |(Real.sin θ) ^ (d - 3)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    calc |-Real.cos θ * Real.sin (u * Real.cos θ) * (Real.sin θ) ^ (d - 3)|
        = |Real.cos θ| * |Real.sin (u * Real.cos θ)| * |(Real.sin θ) ^ (d - 3)| := by
          simp only [abs_mul, abs_neg]
      _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
          (abs_nonneg _) (by positivity)
      _ = 1 := by norm_num
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun θ _ u _ ↦ ?_
    have hcos := ((hasDerivAt_id' u).mul_const (Real.cos θ)).cos
    have hmul := hcos.mul_const ((Real.sin θ) ^ (d - 3))
    exact hmul.congr_deriv (by dsimp only [F']; ring)

private lemma hasDerivAt_zonalCosIntDeriv (d : ℕ) (w : ℝ) :
    HasDerivAt (zonalCosIntDeriv d) (zonalCosIntDeriv2 d w) w := by
  let F : ℝ → ℝ → ℝ := fun u θ ↦ Real.cos θ * Real.sin (u * Real.cos θ) * (Real.sin θ) ^ (d - 3)
  let F' : ℝ → ℝ → ℝ :=
    fun u θ ↦ Real.cos θ ^ 2 * Real.cos (u * Real.cos θ) * (Real.sin θ) ^ (d - 3)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := Real.pi) (F := F) (F' := F') (bound := fun _ ↦ (1 : ℝ))
    (Metric.ball_mem_nhds w zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2.neg
  · exact h
  · exact Filter.Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable
  · exact (by fun_prop : Continuous (F w)).intervalIntegrable 0 Real.pi
  · exact (by fun_prop : Continuous (F' w)).aestronglyMeasurable
  · refine ae_of_all _ fun θ _ u _ ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |Real.cos θ ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    have h2 : |Real.cos (u * Real.cos θ)| ≤ 1 := Real.abs_cos_le_one _
    have h3 : |(Real.sin θ) ^ (d - 3)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
    calc |Real.cos θ ^ 2 * Real.cos (u * Real.cos θ) * (Real.sin θ) ^ (d - 3)|
        = |Real.cos θ ^ 2| * |Real.cos (u * Real.cos θ)| * |(Real.sin θ) ^ (d - 3)| := by
          simp only [abs_mul]
      _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
          (abs_nonneg _) (by positivity)
      _ = 1 := by norm_num
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun θ _ u _ ↦ ?_
    have hsin := ((hasDerivAt_id' u).mul_const (Real.cos θ)).sin
    have hmul := (hsin.const_mul (Real.cos θ)).mul_const ((Real.sin θ) ^ (d - 3))
    exact hmul.congr_deriv (by dsimp only [F']; ring)

private lemma zonalCosInt_ode {d : ℕ} (hd : 4 ≤ d) (w : ℝ) :
    w * (zonalCosIntDeriv2 d w + zonalCosInt d w) + ((d : ℝ) - 2) * zonalCosIntDeriv d w = 0 := by
  have h1 : zonalCosIntDeriv2 d w + zonalCosInt d w =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * (Real.sin θ) ^ (d - 1) := by
    rw [zonalCosIntDeriv2, zonalCosInt, neg_add_eq_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hpow : (Real.sin θ) ^ (d - 1) = (1 - Real.cos θ ^ 2) * (Real.sin θ) ^ (d - 3) := by
      rw [show d - 1 = (d - 3) + 2 by omega, pow_add, Real.sin_sq]; ring
    rw [hpow]; ring
  let u : ℝ → ℝ := fun θ ↦ (Real.sin θ) ^ (d - 2)
  let u' : ℝ → ℝ := fun θ ↦ ((d : ℝ) - 2) * (Real.sin θ) ^ (d - 3) * Real.cos θ
  let v : ℝ → ℝ := fun θ ↦ -Real.sin (w * Real.cos θ)
  let v' : ℝ → ℝ := fun θ ↦ w * Real.sin θ * Real.cos (w * Real.cos θ)
  have hd2_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    have h : (d - 2 : ℕ) + 2 = d := by omega
    have h' : ((d - 2 : ℕ) : ℝ) + 2 = (d : ℝ) := by exact_mod_cast h
    linarith
  have hu : ∀ θ ∈ Set.uIcc 0 Real.pi, HasDerivAt u (u' θ) θ := fun θ _ ↦ by
    dsimp only [u, u']
    have hpow := (Real.hasDerivAt_sin θ).pow (d - 2)
    convert hpow using 1
    rw [show d - 2 - 1 = d - 3 by omega, hd2_cast]
  have hv : ∀ θ ∈ Set.uIcc 0 Real.pi, HasDerivAt v (v' θ) θ := fun θ _ ↦ by
    dsimp only [v, v']
    have hcos := ((Real.hasDerivAt_cos θ).const_mul w).sin.neg
    convert hcos using 1
    ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous u').intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous v').intervalIntegrable 0 Real.pi)
  have hu0 : u 0 = 0 := by
    dsimp only [u]; rw [Real.sin_zero, zero_pow (by omega)]
  have hupi : u Real.pi = 0 := by
    dsimp only [u]; rw [Real.sin_pi, zero_pow (by omega)]
  rw [hu0, hupi, zero_mul, zero_mul, sub_zero] at hibp
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ =
      w * (zonalCosIntDeriv2 d w + zonalCosInt d w) := by
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [u, v']
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    ring
  have hrhs : ∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ =
      ((d : ℝ) - 2) * zonalCosIntDeriv d w := by
    rw [zonalCosIntDeriv, mul_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [u', v]; ring
  rw [hlhs, hrhs] at hibp
  linarith

private noncomputable def zonalLiouville (d : ℕ) (w : ℝ) : ℝ :=
  w ^ (((d : ℝ) - 2) / 2) * zonalCosInt d w

private noncomputable def zonalLiouvilleDeriv (d : ℕ) (w : ℝ) : ℝ :=
  (((d : ℝ) - 2) / 2) * w ^ ((((d : ℝ) - 2) / 2) - 1) * zonalCosInt d w +
    w ^ (((d : ℝ) - 2) / 2) * zonalCosIntDeriv d w

private lemma hasDerivAt_zonalLiouville {d : ℕ} {w : ℝ} (hw : 0 < w) :
    HasDerivAt (zonalLiouville d) (zonalLiouvilleDeriv d w) w := by
  have hpow := (hasDerivAt_id' w).rpow_const (p := ((d : ℝ) - 2) / 2) (Or.inl hw.ne')
  have hm := hpow.fun_mul (hasDerivAt_zonalCosInt d w)
  change HasDerivAt (fun x ↦ x ^ (((d : ℝ) - 2) / 2) * zonalCosInt d x) _ w
  exact hm.congr_deriv (by dsimp only [zonalLiouvilleDeriv]; ring)

private lemma hasDerivAt_zonalLiouvilleDeriv {d : ℕ} (hd : 4 ≤ d) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (zonalLiouvilleDeriv d)
      (((((d : ℝ) - 2) / 2) * ((((d : ℝ) - 2) / 2) - 1) / w ^ 2 - 1) * zonalLiouville d w) w := by
  set α : ℝ := ((d : ℝ) - 2) / 2
  have h1 := ((hasDerivAt_id' w).rpow_const (p := α - 1) (Or.inl hw.ne')).const_mul α
  have h2 := h1.fun_mul (hasDerivAt_zonalCosInt d w)
  have h3 := ((hasDerivAt_id' w).rpow_const (p := α) (Or.inl hw.ne')).fun_mul
    (hasDerivAt_zonalCosIntDeriv d w)
  have hsum := h2.fun_add h3
  change HasDerivAt (fun x ↦ α * x ^ (α - 1) * zonalCosInt d x + x ^ α * zonalCosIntDeriv d x)
    _ w
  refine hsum.congr_deriv ?_
  dsimp only [zonalLiouville]
  have hode := zonalCosInt_ode hd w
  have h2α : (d : ℝ) - 2 = 2 * α := by dsimp only [α]; ring
  rw [h2α] at hode
  have hw_pow : w ^ (α - 1) = w ^ α * w⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_neg_one]
  have hw_pow2 : w ^ (α - 1 - 1) = w ^ α * (w ^ 2)⁻¹ := by
    rw [show α - 1 - 1 = α + (-2 : ℝ) by ring, Real.rpow_add hw,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw.le, Real.rpow_natCast]
  rw [hw_pow, hw_pow2]
  change α * (1 * (α - 1) * (w ^ α * (w ^ 2)⁻¹)) * zonalCosInt d w +
      α * (w ^ α * w⁻¹) * zonalCosIntDeriv d w +
      (1 * α * (w ^ α * w⁻¹) * zonalCosIntDeriv d w + w ^ α * zonalCosIntDeriv2 d w) =
    (α * (α - 1) / w ^ 2 - 1) * (w ^ α * zonalCosInt d w)
  have hode' : w * zonalCosIntDeriv2 d w = -w * zonalCosInt d w - 2 * α * zonalCosIntDeriv d w := by
    linarith
  symm
  calc (α * (α - 1) / w ^ 2 - 1) * (w ^ α * zonalCosInt d w)
      = α * (α - 1) * (w ^ α * (w ^ 2)⁻¹) * zonalCosInt d w - w ^ α * zonalCosInt d w := by
        field_simp [hw.ne']
    _ = α * (α - 1) * (w ^ α * (w ^ 2)⁻¹) * zonalCosInt d w +
          w ^ α * w⁻¹ * (w * zonalCosIntDeriv2 d w + 2 * α * zonalCosIntDeriv d w) := by
        rw [hode']; field_simp [hw.ne']; ring
    _ = α * (1 * (α - 1) * (w ^ α * (w ^ 2)⁻¹)) * zonalCosInt d w +
          α * (w ^ α * w⁻¹) * zonalCosIntDeriv d w +
          (1 * α * (w ^ α * w⁻¹) * zonalCosIntDeriv d w + w ^ α * zonalCosIntDeriv2 d w) := by
        field_simp [hw.ne']; ring

private lemma eqOn_zero_of_integral_nonneg_continuous {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint0 : ∫ x in a..b, f x = 0) : ∀ x ∈ Set.Ioo a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hx_pos : 0 < f x := lt_of_le_of_ne (hf_nn x (Ioo_subset_Icc_self hx)) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont x (Ioo_subset_Icc_self hx)
    (f x / 2) (by linarith)
  let δ' : ℝ := min δ (min (x - a) (b - x))
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  have hδ'_x1 : δ' ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_x2 : δ' ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
  let lo : ℝ := x - δ' / 2
  let hi : ℝ := x + δ' / 2
  have hlo_ge : a ≤ lo := by dsimp only [lo]; linarith
  have hhi_le : hi ≤ b := by dsimp only [hi]; linarith
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; linarith
  have hsub_int : ∫ t in lo..hi, f t ≥ (f x / 2) * (hi - lo) := by
    have hcont_sub : ContinuousOn f (Set.Icc lo hi) :=
      hf_cont.mono (Set.Icc_subset_Icc hlo_ge hhi_le)
    have hge : ∀ t ∈ Set.Icc lo hi, f x / 2 ≤ f t := fun t ht ↦ by
      have hdist : dist t x < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ' ≤ δ := min_le_left _ _
        dsimp only [lo, hi] at ht
        exact ⟨by linarith [ht.1, h1, hδ'_pos], by linarith [ht.2, h1, hδ'_pos]⟩
      have hmem := Set.Icc_subset_Icc hlo_ge hhi_le ht
      have hdiff := hδ t hmem hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have hmono := intervalIntegral.integral_mono_on hlohi (intervalIntegrable_const (μ := volume))
      (hcont_sub.intervalIntegrable_of_Icc hlohi) hge
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  have hpos_sub : 0 < ∫ t in lo..hi, f t := by
    have : 0 < (f x / 2) * (hi - lo) := mul_pos (by linarith) (by dsimp only [hi, lo]; linarith)
    linarith
  have hle_full : ∫ t in lo..hi, f t ≤ ∫ t in a..b, f t := by
    have hi1 : IntervalIntegrable f volume a lo :=
      (hf_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hlo_ge
    have hi2 : IntervalIntegrable f volume lo b :=
      (hf_cont.mono (Set.Icc_subset_Icc hlo_ge le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hi3 : IntervalIntegrable f volume lo hi :=
      (hf_cont.mono (Set.Icc_subset_Icc hlo_ge hhi_le)).intervalIntegrable_of_Icc hlohi
    have hi4 : IntervalIntegrable f volume hi b :=
      (hf_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hhi_le
    have hnn1 : 0 ≤ ∫ t in a..lo, f t :=
      intervalIntegral.integral_nonneg hlo_ge fun t ht ↦
        hf_nn t (Set.Icc_subset_Icc le_rfl (by linarith) ht)
    have hnn2 : 0 ≤ ∫ t in hi..b, f t :=
      intervalIntegral.integral_nonneg hhi_le fun t ht ↦
        hf_nn t (Set.Icc_subset_Icc (by linarith) le_rfl ht)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals hi3 hi4
    linarith
  linarith

private lemma sturm_picone_vanish_zonal {d : ℕ} (hd : 4 ≤ d)
    (hg_nn : ∀ w > 0, 0 ≤ zonalCosInt d w) :
    zonalLiouville d ((d : ℝ) + 1) = 0 ∧ zonalLiouvilleDeriv d ((d : ℝ) + 1) = 0 := by
  let α : ℝ := ((d : ℝ) - 2) / 2
  let a : ℝ := (d : ℝ)
  let b : ℝ := (d : ℝ) + Real.sqrt 2 * Real.pi
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by
    dsimp only [a, b]; linarith [mul_pos (Real.sqrt_pos.mpr two_pos) Real.pi_pos]
  let v : ℝ → ℝ := fun w ↦ Real.sin ((w - a) / Real.sqrt 2)
  let v' : ℝ → ℝ := fun w ↦ (Real.sqrt 2)⁻¹ * Real.cos ((w - a) / Real.sqrt 2)
  let v'' : ℝ → ℝ := fun w ↦ -(1 / 2 : ℝ) * v w
  have hv_deriv (w : ℝ) : HasDerivAt v (v' w) w := by
    have h := (((hasDerivAt_id' w).sub_const a).div_const (Real.sqrt 2)).sin
    exact h.congr_deriv (by dsimp only [v']; ring)
  have hv'_deriv (w : ℝ) : HasDerivAt v' (v'' w) w := by
    have h :=
      ((((hasDerivAt_id' w).sub_const a).div_const (Real.sqrt 2)).cos).const_mul (Real.sqrt 2)⁻¹
    refine h.congr_deriv ?_
    dsimp only [v'', v]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt two_pos.le]; norm_num
    calc (Real.sqrt 2)⁻¹ * (-Real.sin ((w - a) / Real.sqrt 2) * (1 / Real.sqrt 2))
        = -((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * Real.sin ((w - a) / Real.sqrt 2) := by
          rw [one_div]; ring
      _ = -(1 / 2 : ℝ) * Real.sin ((w - a) / Real.sqrt 2) := by rw [hsq]
  let W : ℝ → ℝ := fun w ↦ zonalLiouvilleDeriv d w * v w - zonalLiouville d w * v' w
  let W' : ℝ → ℝ := fun w ↦ -(1 / 2 - α * (α - 1) / w ^ 2) * (zonalLiouville d w * v w)
  have hW_deriv : ∀ w ∈ Set.uIcc a b, HasDerivAt W (W' w) w := fun w hw ↦ by
    have hw_mem : w ∈ Set.Icc a b := (Set.uIcc_of_le hab.le) ▸ hw
    have hw_pos : 0 < w := lt_of_lt_of_le ha_pos hw_mem.1
    have h := ((hasDerivAt_zonalLiouvilleDeriv hd hw_pos).fun_mul (hv_deriv w)).fun_sub
      ((hasDerivAt_zonalLiouville (d := d) hw_pos).fun_mul (hv'_deriv w))
    exact h.congr_deriv (by dsimp only [W', v'', α]; ring)
  have hg_cont : Continuous (zonalCosInt d) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_zonalCosInt d u).continuousAt
  have hW'_cont : ContinuousOn W' (Set.Icc a b) := by
    refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
    · refine ContinuousOn.neg (continuousOn_const.sub (continuousOn_const.div
        (continuousOn_pow 2) fun w hw ↦ pow_ne_zero 2 (lt_of_lt_of_le ha_pos hw.1).ne'))
    · refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun w hw ↦
        Or.inl (lt_of_lt_of_le ha_pos hw.1).ne') hg_cont.continuousOn
    · fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (hW'_cont.intervalIntegrable_of_Icc hab.le)
  have hva : v a = 0 := by dsimp only [v]; simp
  have hvb : v b = 0 := by
    dsimp only [v, b]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos), Real.sin_pi]
  have hv'a : v' a = (Real.sqrt 2)⁻¹ := by dsimp only [v']; simp
  have hv'b : v' b = -(Real.sqrt 2)⁻¹ := by
    dsimp only [v', b]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos), Real.cos_pi]
    ring
  have hWb_sub_Wa :
      W b - W a = (Real.sqrt 2)⁻¹ * (zonalLiouville d b + zonalLiouville d a) := by
    dsimp only [W]; rw [hva, hvb, hv'a, hv'b]; ring
  have hy_nn : ∀ w ∈ Set.Icc a b, 0 ≤ zonalLiouville d w := fun w hw ↦
    mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le ha_pos hw.1).le _)
      (hg_nn w (lt_of_lt_of_le ha_pos hw.1))
  have hv_nn : ∀ w ∈ Set.Icc a b, 0 ≤ v w := fun w hw ↦ by
    dsimp only [v]
    refine Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (sub_nonneg.mpr hw.1) (Real.sqrt_nonneg _)) ?_
    rw [div_le_iff₀ (Real.sqrt_pos.mpr two_pos)]
    linarith [hw.2]
  have hW_nonneg : 0 ≤ W b - W a := by
    rw [hWb_sub_Wa]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (add_nonneg (hy_nn b ⟨hab.le, le_rfl⟩) (hy_nn a ⟨le_rfl, hab.le⟩))
  have hW'_nonpos : ∀ w ∈ Set.Icc a b, W' w ≤ -(1 / 4 : ℝ) * (zonalLiouville d w * v w) :=
      fun w hw ↦ by
    have hw2 : a ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ ha_pos.le hw.1 2
    have hα_bound : α * (α - 1) ≤ a ^ 2 / 4 := by
      dsimp only [α, a]
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hdiv_le : α * (α - 1) / w ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le ha_pos hw.1))]; nlinarith
    have hle : 1 / 4 ≤ 1 / 2 - α * (α - 1) / w ^ 2 := by linarith
    dsimp only [W']
    nlinarith [mul_nonneg (hy_nn w hw) (hv_nn w hw)]
  have hcont_yv : ContinuousOn (fun w ↦ zonalLiouville d w * v w) (Set.Icc a b) :=
    ContinuousOn.mul (ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun w hw ↦
      Or.inl (lt_of_lt_of_le ha_pos hw.1).ne') hg_cont.continuousOn) (by fun_prop)
  have hint_nonpos : ∫ w in a..b, W' w ≤ -(1 / 4 : ℝ) * ∫ w in a..b, zonalLiouville d w * v w := by
    have hmono := intervalIntegral.integral_mono_on hab.le
      (hW'_cont.intervalIntegrable_of_Icc (μ := volume) hab.le)
      ((hcont_yv.const_mul (-(1 / 4 : ℝ))).intervalIntegrable_of_Icc (μ := volume) hab.le)
      hW'_nonpos
    rwa [intervalIntegral.integral_const_mul] at hmono
  have hint_yv_nonneg : 0 ≤ ∫ w in a..b, zonalLiouville d w * v w :=
    intervalIntegral.integral_nonneg hab.le fun w hw ↦ mul_nonneg (hy_nn w hw) (hv_nn w hw)
  have hint_yv_zero : ∫ w in a..b, zonalLiouville d w * v w = 0 := by linarith [hftc]
  have hy_zero_Ioo : ∀ w ∈ Set.Ioo a b, zonalLiouville d w = 0 := fun w hw ↦ by
    have hv_pos : 0 < v w := by
      dsimp only [v]
      refine Real.sin_pos_of_pos_of_lt_pi
        (div_pos (sub_pos.mpr hw.1) (Real.sqrt_pos.mpr two_pos)) ?_
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]
      linarith [hw.2]
    have hprod0 := eqOn_zero_of_integral_nonneg_continuous hcont_yv
      (fun x hx ↦ mul_nonneg (hy_nn x hx) (hv_nn x hx)) hint_yv_zero w hw
    exact (mul_eq_zero.mp hprod0).resolve_right hv_pos.ne'
  let w₁ : ℝ := a + 1
  have hw₁_mem : w₁ ∈ Set.Ioo a b := ⟨by linarith, by
    dsimp only [w₁, b]
    have : 2 < Real.sqrt 2 * Real.pi := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith [Real.two_le_pi]
    linarith⟩
  refine ⟨hy_zero_Ioo w₁ hw₁_mem, ?_⟩
  have hderiv_zero : HasDerivAt (zonalLiouville d) 0 w₁ :=
    (hasDerivAt_const w₁ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hw₁_mem) hy_zero_Ioo)
  exact (hasDerivAt_zonalLiouville (lt_trans ha_pos hw₁_mem.1)).unique hderiv_zero

private lemma backward_gronwall_vanish {d : ℕ} (hd : 4 ≤ d) {w₁ : ℝ}
    (hy1 : zonalLiouville d w₁ = 0) (hy'1 : zonalLiouvilleDeriv d w₁ = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < w₁) : zonalLiouville d ε = 0 := by
  let α : ℝ := ((d : ℝ) - 2) / 2
  let M : ℝ := 1 + |α * (α - 1)| / ε ^ 2 + 1
  let E : ℝ → ℝ := fun w ↦ zonalLiouville d w ^ 2 + zonalLiouvilleDeriv d w ^ 2
  let F : ℝ → ℝ := fun w ↦ Real.exp (M * w) * E w
  have hF_deriv : ∀ w ∈ Set.Icc ε w₁, HasDerivAt F
      (Real.exp (M * w) * (M * E w +
        2 * zonalLiouville d w * zonalLiouvilleDeriv d w * (α * (α - 1) / w ^ 2))) w := by
    intro w hw
    have hw_pos : 0 < w := lt_of_lt_of_le hε_pos hw.1
    have hE := ((hasDerivAt_zonalLiouville (d := d) hw_pos).fun_pow 2).fun_add
      ((hasDerivAt_zonalLiouvilleDeriv hd hw_pos).fun_pow 2)
    have hexp := ((hasDerivAt_id' w).const_mul M).exp
    have hm := hexp.fun_mul hE
    exact hm.congr_deriv (by dsimp only [E, α]; ring)
  have hF_mono : MonotoneOn F (Set.Icc ε w₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ε w₁) ?_ ?_ ?_
    · refine ContinuousOn.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)) ?_
      refine ContinuousOn.add (ContinuousOn.pow ?_ 2) (ContinuousOn.pow ?_ 2)
      · exact fun w hw ↦ (hasDerivAt_zonalLiouville
          (lt_of_lt_of_le hε_pos hw.1)).continuousAt.continuousWithinAt
      · exact fun w hw ↦ (hasDerivAt_zonalLiouvilleDeriv hd
          (lt_of_lt_of_le hε_pos hw.1)).continuousAt.continuousWithinAt
    · intro w hw
      exact (hF_deriv w (interior_subset hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      have hw_mem : w ∈ Set.Icc ε w₁ := interior_subset hw
      rw [(hF_deriv w hw_mem).deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hw2 : ε ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hε_pos.le hw_mem.1 2
      have hq : |α * (α - 1) / w ^ 2| ≤ |α * (α - 1)| / ε ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hε_pos hw_mem.1))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hε_pos) hw2
      have hE_nn : 0 ≤ E w := by dsimp only [E]; positivity
      have habs_mul : |2 * zonalLiouville d w * zonalLiouvilleDeriv d w| ≤ E w := by
        dsimp only [E]
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [sq_nonneg (|zonalLiouville d w| - |zonalLiouvilleDeriv d w|),
          sq_abs (zonalLiouville d w), sq_abs (zonalLiouvilleDeriv d w)]
      have h2yy' :
          |2 * zonalLiouville d w * zonalLiouvilleDeriv d w * (α * (α - 1) / w ^ 2)| ≤
          (1 + |α * (α - 1)| / ε ^ 2) * E w := by
        calc |2 * zonalLiouville d w * zonalLiouvilleDeriv d w * (α * (α - 1) / w ^ 2)|
            = |2 * zonalLiouville d w * zonalLiouvilleDeriv d w| * |α * (α - 1) / w ^ 2| :=
              abs_mul _ _
          _ ≤ E w * (|α * (α - 1)| / ε ^ 2) :=
              mul_le_mul habs_mul hq (abs_nonneg _) hE_nn
          _ ≤ (1 + |α * (α - 1)| / ε ^ 2) * E w := by nlinarith
      have hM_ge : (1 + |α * (α - 1)| / ε ^ 2) * E w ≤ M * E w := by
        dsimp only [M]; nlinarith
      linarith [(abs_le.mp h2yy').1]
  have hFw₁ : F w₁ = 0 := by dsimp only [F, E]; rw [hy1, hy'1]; ring
  have hFε_le : F ε ≤ 0 := hFw₁ ▸ hF_mono ⟨le_rfl, hε_lt.le⟩ ⟨hε_lt.le, le_rfl⟩ hε_lt.le
  have hEε_nn : 0 ≤ E ε := by dsimp only [E]; positivity
  have hEε_zero : E ε = 0 := by
    have h0 : 0 ≤ F ε := mul_nonneg (Real.exp_pos _).le hEε_nn
    have hF0 : F ε = 0 := le_antisymm hFε_le h0
    exact (mul_eq_zero.mp hF0).resolve_left (Real.exp_pos _).ne'
  dsimp only [E] at hEε_zero
  nlinarith [sq_nonneg (zonalLiouvilleDeriv d ε), sq_nonneg (zonalLiouville d ε)]

private lemma exists_neg_zonalCosInt {d : ℕ} (hd : 4 ≤ d) :
    ∃ w > 0, zonalCosInt d w < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  have hnorm_pos : 0 < sphereZonalNormConst (d - 1) := sphereZonalNormConst_pos (by omega)
  have hg0 : 0 < zonalCosInt d 0 := by
    have h0 := sphericalMehlerLimit_zero (by omega : 2 ≤ d)
    rw [sphericalMehlerLimit_eq_zonal hd 0] at h0
    change sphereZonalNormConst (d - 1) * zonalCosInt d 0 = 1 at h0
    nlinarith
  obtain ⟨hy1, hy'1⟩ := sturm_picone_vanish_zonal hd hnonneg
  let w₁ : ℝ := (d : ℝ) + 1
  have hw₁_pos : 0 < w₁ := by dsimp only [w₁]; positivity
  have hg_zero_pos : ∀ ε : ℝ, 0 < ε → ε < w₁ → zonalCosInt d ε = 0 := fun ε hε₁ hε₂ ↦ by
    have hy0 := backward_gronwall_vanish hd hy1 hy'1 hε₁ hε₂
    dsimp only [zonalLiouville] at hy0
    exact (mul_eq_zero.mp hy0).resolve_left (Real.rpow_pos_of_pos hε₁ _).ne'
  have hg_cont : Continuous (zonalCosInt d) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_zonalCosInt d u).continuousAt
  have hlim : Tendsto (zonalCosInt d) (𝓝[>] 0) (𝓝 (zonalCosInt d 0)) :=
    (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (zonalCosInt d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hw₁_pos] with ε hε
      exact (hg_zero_pos ε hε.1 hε.2).symm)
  have hg0_eq : zonalCosInt d 0 = 0 := tendsto_nhds_unique hlim hlim0
  linarith

/-- Strict negativity `sphericalMehlerLimitInf d < 0` for every `4 ≤ d`. -/
theorem sphericalMehlerLimitInf_neg {d : ℕ} (hd : 4 ≤ d) :
    sphericalMehlerLimitInf d < 0 := by
  obtain ⟨w, hw_pos, hw_neg⟩ := exists_neg_zonalCosInt hd
  have hnorm_pos : 0 < sphereZonalNormConst (d - 1) := sphereZonalNormConst_pos (by omega)
  have hPhi_neg : sphericalMehlerLimit d w < 0 := by
    rw [sphericalMehlerLimit_eq_zonal hd w]
    exact mul_neg_of_pos_of_neg hnorm_pos hw_neg
  exact (sphericalMehlerLimitInf_le hw_pos.le).trans_lt hPhi_neg

end SignChange

/-! ### 2. Existence of `lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t))` for `4 ≤ d` -/

section LimitExistence

private lemma tendsto_arccos_nhdsLT_one : Tendsto Real.arccos (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.arccos
    (by simpa using (Real.continuous_arccos.tendsto 1).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (ht : _ < 1) ↦ Real.arccos_pos.mpr ht)

private lemma tendsto_eval_cos_floor_div_nhdsGT_zero {d : ℕ} (hd : 3 ≤ d) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun θ : ℝ ↦ (MvPolynomial.sphericalLegendrePoly d ⌊z / θ⌋₊).eval (Real.cos θ))
      (𝓝[>] (0 : ℝ)) (𝓝 (sphericalMehlerLimit d z)) := by
  let w : ℝ → ℝ := fun θ ↦ (⌊z / θ⌋₊ : ℝ) * θ
  have hw_tend : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hz hε)] with θ hθ
    have hθ_pos : 0 < θ := hθ.1
    have hle : w θ ≤ z := by
      dsimp only [w]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos hz hθ_pos).le) hθ_pos.le).trans_eq
        (div_mul_cancel₀ z hθ_pos.ne')
    have hgt : z - θ < w θ := by
      have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (z / θ)) hθ_pos
      rw [div_mul_cancel₀ z hθ_pos.ne', add_mul, one_mul] at hlt
      dsimp only [w]; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hθ.2.trans_le (min_le_right z ε)],
      by linarith [hθ_pos, hθ.2.trans_le (min_le_right z ε)]⟩
  have hPhi_tend : Tendsto (fun θ : ℝ ↦ sphericalMehlerLimit d (w θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (sphericalMehlerLimit d z)) :=
    ((continuous_sphericalMehlerLimit d).tendsto z).comp hw_tend
  have herr_tend : Tendsto (fun θ : ℝ ↦
      (MvPolynomial.sphericalLegendrePoly d ⌊z / θ⌋₊).eval (Real.cos θ) -
        sphericalMehlerLimit d (w θ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlin : Tendsto (fun θ : ℝ ↦ 2 * z * θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (2 * z))
    refine squeeze_zero_norm' ?_ hlin
    filter_upwards [Ioo_mem_nhdsGT hz] with θ hθ
    have hk1 : 1 ≤ ⌊z / θ⌋₊ := Nat.floor_pos.mpr ((one_lt_div hθ.1).mpr hθ.2).le
    have hk_ne : (⌊z / θ⌋₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
    have hθ_eq : θ = w θ / (⌊z / θ⌋₊ : ℝ) := by dsimp only [w]; field_simp [hk_ne]
    have hw_le : w θ ≤ z :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos hz hθ.1).le) hθ.1.le).trans_eq
        (div_mul_cancel₀ z hθ.1.ne')
    rw [Real.norm_eq_abs]
    calc |(MvPolynomial.sphericalLegendrePoly d ⌊z / θ⌋₊).eval (Real.cos θ) -
            sphericalMehlerLimit d (w θ)|
        = |(MvPolynomial.sphericalLegendrePoly d ⌊z / θ⌋₊).eval
            (Real.cos (w θ / (⌊z / θ⌋₊ : ℝ))) - sphericalMehlerLimit d (w θ)| := by rw [← hθ_eq]
      _ ≤ 2 * (w θ) ^ 2 / (⌊z / θ⌋₊ : ℝ) :=
          abs_eval_cos_div_sphericalLegendrePoly_sub_sphericalMehlerLimit_le hd hk1 (w θ)
      _ = 2 * w θ * θ := by dsimp only [w]; field_simp [hk_ne]
      _ ≤ 2 * z * θ := by nlinarith [hθ.1]
  simpa using herr_tend.add hPhi_tend

/-- Small-distance limit `lim_{t ↑ 1} sphericalLegendreInf d t = sphericalMehlerLimitInf d` for
every `4 ≤ d`. -/
theorem tendsto_sphericalLegendreInf_nhdsLT_one_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    Tendsto (MvPolynomial.sphericalLegendreInf d) (𝓝[<] (1 : ℝ))
      (𝓝 (sphericalMehlerLimitInf d)) := by
  have hd3 : 3 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  rw [show MvPolynomial.sphericalLegendreInf d =
      fun t ↦ ⨅ k : ℕ, (MvPolynomial.sphericalLegendrePoly d (k + 1)).eval t from
    funext (MvPolynomial.sphericalLegendreInf_def d)]
  set β : ℝ := sphericalMehlerLimitInf d
  have hβ_neg : β < 0 := sphericalMehlerLimitInf_neg hd
  have hnegβ : 0 < -β := neg_pos.mpr hβ_neg
  let C : ℝ := 6 * Real.pi * Real.exp (((d : ℝ) - 4) / 2)
  have hC_pos : 0 < C := by positivity
  have hbdd_t {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      BddBelow (Set.range fun k : ℕ ↦ (MvPolynomial.sphericalLegendrePoly d (k + 1)).eval t) :=
    ⟨-1, by rintro _ ⟨k, rfl⟩; exact
      (abs_le.mp (MvPolynomial.abs_eval_sphericalLegendrePoly_le_one hd3 (k + 1) ht)).1⟩
  refine tendsto_order.mpr ⟨fun b' hb' ↦ ?_, fun b' hb' ↦ ?_⟩
  · let ε : ℝ := min ((β - b') / 2) (-β / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    let M : ℝ := 2 * C / (-β)
    have hM_pos : 0 < M := by positivity
    have hCM : C / M = -β / 2 := by dsimp only [M]; field_simp [hC_pos.ne', hnegβ.ne']
    let K₀ : ℕ := ⌈2 * M ^ 2 / ε⌉₊ + 1
    have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
    have hK₀_err : 2 * M ^ 2 / (K₀ : ℝ) ≤ ε := by
      have hK_ge : 2 * M ^ 2 / ε ≤ (K₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      exact (div_le_iff₀ (Nat.cast_pos.mpr hK₀_pos)).mpr
        ((div_le_iff₀ hε_pos).mp hK_ge |>.trans_eq (mul_comm _ _))
    have hfin_pos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.Ico 1 K₀,
        0 ≤ (MvPolynomial.sphericalLegendrePoly d k).eval (Real.cos θ) := by
      rw [Finset.eventually_all]
      intro k _
      have hcont : Continuous
          (fun θ : ℝ ↦ (MvPolynomial.sphericalLegendrePoly d k).eval (Real.cos θ)) :=
        (MvPolynomial.sphericalLegendrePoly d k).continuous.comp Real.continuous_cos
      have h0 : (MvPolynomial.sphericalLegendrePoly d k).eval (Real.cos 0) = 1 := by
        rw [Real.cos_zero, MvPolynomial.eval_sphericalLegendrePoly_one hd3 k]
      filter_upwards [(hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        |>.eventually (h0 ▸ Ioi_mem_nhds zero_lt_one)] with θ hθ using le_of_lt hθ
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
      tendsto_arccos_nhdsLT_one.eventually (Ioc_mem_nhdsGT Real.pi_div_two_pos),
      tendsto_arccos_nhdsLT_one.eventually hfin_pos] with t ht hθ_mem hθ_fin
    set θ : ℝ := Real.arccos t
    have hcosθ : Real.cos θ = t := Real.cos_arccos ht.1.le ht.2.le
    have hlb : β - ε ≤ ⨅ k : ℕ, (MvPolynomial.sphericalLegendrePoly d (k + 1)).eval t := by
      refine le_ciInf fun k ↦ ?_
      rw [← hcosθ]
      set n : ℕ := k + 1
      have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
      by_cases htail : M ≤ (n : ℝ) * θ
      · have hbern := (abs_eval_cos_sphericalLegendrePoly_le_of_four_le hd hn1 hθ_mem).trans
          ((div_le_div_of_nonneg_left hC_pos.le hM_pos htail).trans_eq hCM)
        linarith [(abs_le.mp hbern).1]
      · push Not at htail
        by_cases hlarge : K₀ ≤ n
        · set w : ℝ := (n : ℝ) * θ
          have hw_nn : 0 ≤ w := mul_nonneg (Nat.cast_nonneg n) hθ_mem.1.le
          have hθ_div : θ = w / (n : ℝ) := by
            dsimp only [w]; field_simp [(Nat.cast_pos.mpr hn1).ne']
          have hw2 : w ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hw_nn htail.le 2
          have herr : |(MvPolynomial.sphericalLegendrePoly d n).eval (Real.cos θ) -
              sphericalMehlerLimit d w| ≤ ε := by
            rw [hθ_div]
            exact
              (abs_eval_cos_div_sphericalLegendrePoly_sub_sphericalMehlerLimit_le hd3 hn1 w).trans
                ((div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hK₀_pos)
                  (Nat.cast_le.mpr hlarge)).trans
                  ((div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg K₀)).trans hK₀_err))
          have hPhi_lb : β ≤ sphericalMehlerLimit d w := sphericalMehlerLimitInf_le hw_nn
          linarith [(abs_le.mp herr).1]
        · push Not at hlarge
          have hnn := hθ_fin n (Finset.mem_Ico.mpr ⟨hn1, hlarge⟩)
          linarith
    have hε_le : ε ≤ (β - b') / 2 := min_le_left _ _
    linarith
  · have hex_pos : ∃ z > 0, sphericalMehlerLimit d z < b' := by
      obtain ⟨y, ⟨z₀, hz₀, rfl⟩, hy_lt⟩ :=
        (csInf_lt_iff (bddBelow_image_sphericalMehlerLimit_Ici d)
          ((Set.nonempty_Ici (a := (0 : ℝ))).image (sphericalMehlerLimit d))).mp hb'
      rcases eq_or_lt_of_le (show 0 ≤ z₀ from hz₀) with rfl | hz_pos
      · rw [sphericalMehlerLimit_zero hd2] at hy_lt
        obtain ⟨z₁, hz₁_pos, hz₁_lt⟩ := exists_neg_zonalCosInt hd
        have hnorm_pos : 0 < sphereZonalNormConst (d - 1) := sphereZonalNormConst_pos (by omega)
        have hPhi_neg : sphericalMehlerLimit d z₁ < 0 := by
          rw [sphericalMehlerLimit_eq_zonal hd z₁]
          exact mul_neg_of_pos_of_neg hnorm_pos hz₁_lt
        exact ⟨z₁, hz₁_pos, hPhi_neg.trans (by linarith)⟩
      · exact ⟨z₀, hz_pos, hy_lt⟩
    obtain ⟨z, hz_pos, hz_lt⟩ := hex_pos
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1),
      tendsto_arccos_nhdsLT_one.eventually (Ioo_mem_nhdsGT hz_pos),
      tendsto_arccos_nhdsLT_one.eventually
        ((tendsto_eval_cos_floor_div_nhdsGT_zero hd3 hz_pos).eventually (Iio_mem_nhds hz_lt))]
      with t ht hθ_mem hP_lt
    set θ : ℝ := Real.arccos t
    have hcosθ : Real.cos θ = t := Real.cos_arccos ht.1.le ht.2.le
    have hk1 : 1 ≤ ⌊z / θ⌋₊ := Nat.floor_pos.mpr ((one_lt_div hθ_mem.1).mpr hθ_mem.2).le
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
    calc (⨅ k : ℕ, (MvPolynomial.sphericalLegendrePoly d (k + 1)).eval t)
        ≤ (MvPolynomial.sphericalLegendrePoly d (m + 1)).eval t :=
          ciInf_le (hbdd_t ⟨ht.1.le, ht.2.le⟩) m
      _ = (MvPolynomial.sphericalLegendrePoly d ⌊z / θ⌋₊).eval (Real.cos θ) := by rw [← hm, hcosθ]
      _ < b' := hP_lt

namespace SimpleGraph

/-- **Existence of the small-distance limit `lim_{t ↑ 1} ϑ_σ(G(S^{d-1}, t))` (`4 ≤ d`)** on
`uniformSphereMeasure`. -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (-sphericalMehlerLimitInf d / (1 - sphericalMehlerLimitInf d))) := by
  have hd3 : 3 ≤ d := by omega
  have hne : 1 - sphericalMehlerLimitInf d ≠ 0 := by
    linarith [sphericalMehlerLimitInf_neg hd]
  have hlim_rat : Tendsto (fun t : ℝ ↦ -MvPolynomial.sphericalLegendreInf d t /
        (1 - MvPolynomial.sphericalLegendreInf d t)) (𝓝[<] (1 : ℝ))
      (𝓝 (-sphericalMehlerLimitInf d / (1 - sphericalMehlerLimitInf d))) :=
    (tendsto_sphericalLegendreInf_nhdsLT_one_of_four_le hd).neg.div
      (tendsto_const_nhds.sub (tendsto_sphericalLegendreInf_nhdsLT_one_of_four_le hd)) hne
  refine hlim_rat.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  exact (compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3
    ⟨ht.1.le, ht.2⟩).symm

/-- **Existence of the small-distance limit `lim_{t ↑ 1} ϑ_μ(G(S^{d-1}, t))` (`4 ≤ d`)** for
positive scalar multiples `μ = ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`). -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le {d : ℕ} (hd : 4 ≤ d)
    {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ *
        (-sphericalMehlerLimitInf d / (1 - sphericalMehlerLimitInf d)))) := by
  have hd3 : 3 ≤ d := by omega
  have hlim := (tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le hd).const_mul
    ((ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  rw [compactLovaszTheta_sphericalDistanceGraph_smul hd3 ⟨ht.1.le, ht.2⟩ hc,
    compactLovaszTheta_sphericalDistanceGraph_uniformSphereMeasure hd3 ⟨ht.1.le, ht.2⟩]

/-- **Existence of the small-distance limit `lim_{t ↑ 1} ϑ_{volume.toSphere}(G(S^{d-1}, t))`
(`4 ≤ d`)** for polar surface measure `Measure.toSphere volume`. -/
theorem tendsto_compactLovaszTheta_sphericalDistanceGraph_toSphere_of_four_le {d : ℕ}
    (hd : 4 ≤ d) :
    Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      (𝓝[<] (1 : ℝ))
      (𝓝 (MvPolynomial.sphereSurfaceArea d *
        (-sphericalMehlerLimitInf d / (1 - sphericalMehlerLimitInf d)))) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have harea_pos := _root_.MvPolynomial.sphereSurfaceArea_pos hd1
  rw [_root_.MvPolynomial.toSphere_eq_smul_uniformSphereMeasure hd1]
  have hreal : (ENNReal.ofReal (MvPolynomial.sphereSurfaceArea d) •
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real Set.univ =
      MvPolynomial.sphereSurfaceArea d := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal harea_pos.le, ← measureReal_def, probReal_univ, mul_one]
  simpa only [hreal] using
    tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le hd harea_pos

/-- Existential limit-existence statement for `compactLovaszTheta` as `t ↑ 1` (`4 ≤ d`) on
`uniformSphereMeasure`. -/
theorem exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le {d : ℕ}
    (hd : 4 ≤ d) :
    ∃ L : ℝ, Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
      (𝓝[<] (1 : ℝ)) (𝓝 L) :=
  ⟨_, tendsto_compactLovaszTheta_sphericalDistanceGraph_of_four_le hd⟩

/-- Existential limit-existence statement for `compactLovaszTheta` as `t ↑ 1` (`4 ≤ d`) on
`ENNReal.ofReal c • uniformSphereMeasure` (`0 < c`). -/
theorem exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le {d : ℕ}
    (hd : 4 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (ENNReal.ofReal c • uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))
      (𝓝[<] (1 : ℝ)) (𝓝 L) :=
  ⟨_, tendsto_compactLovaszTheta_sphericalDistanceGraph_smul_of_four_le hd hc⟩

/-- Existential limit-existence statement for `compactLovaszTheta` as `t ↑ 1` (`4 ≤ d`) on
`Measure.toSphere volume`. -/
theorem exists_tendsto_compactLovaszTheta_sphericalDistanceGraph_toSphere_of_four_le {d : ℕ}
    (hd : 4 ≤ d) :
    ∃ L : ℝ, Tendsto
      (fun t : ℝ ↦
        (sphericalDistanceGraph (EuclideanSpace ℝ (Fin d)) t).compactLovaszTheta
          (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d)))))
      (𝓝[<] (1 : ℝ)) (𝓝 L) :=
  ⟨_, tendsto_compactLovaszTheta_sphericalDistanceGraph_toSphere_of_four_le hd⟩

end SimpleGraph

end LimitExistence

end Papers.arxiv_2608_01404
