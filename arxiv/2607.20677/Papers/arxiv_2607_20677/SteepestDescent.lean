module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20677.SteepnessPL

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Steepest and Almost Steepest Descent in Uniformly Convex Metric Spaces

Section 4 and Theorem 1.3 of
`arXiv:2607.20677v1` (*First-Order Analysis of Optimization in Uniformly Convex Metric Spaces:
Directional Subderivatives and Basic Descent* by D. Russell Luke, Titus Pinta, and Qinyu Yan),
formalized under standard Lean axioms inside `namespace Papers.arxiv_2607_20677`.

## Main declarations

- **Proposition 4.1**: `prop41_sufficient_descent_of_mem_feasibleStepInterval`,
  `prop41_stepAlpha_le_stepBeta_iff`, `prop41_stepAlpha_pos_of_steepness_pos`.
- **Lemma 4.2 & counterexample**: `lemma42_radial_truncate`, `lemma42_core_property`,
  `lemma42_geodesic_extension_to_sphere`, `BroomBranch`, `broomMaxLen`, `BroomPoint`,
  `lemma42_uniform_rho_counterexample`.
- **Proposition 4.3 & counterexample**: `prop43_steepest_descent_existence`,
  `prop43_steepness_pos_iff_smoothDescentSetOn_nonempty`, `DeadEndPoint`,
  `prop43_sphere_only_counterexample`.

(Proposition 4.4, Theorem 1.3, and Section 4.2 almost steepest descent results are formalized in
`Papers/arxiv_2607_20677/AlmostSteepestDescent.lean`,
`Papers/arxiv_2607_20677/AbsoluteSteepestDescent.lean`, and
`Papers/arxiv_2607_20677/SteepestDescentCounterexamples.lean`.)

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Proposition 4.1 (Eq. (36)–(37), lines 826–853).
- Lemma 4.2 (lines 856–866).
- Proposition 4.3 (Eq. (38)–(39), lines 872–913).

## Formalization notes

Two statement-level refinements relative to `arXiv:2607.20677v1` in this module are accompanied by
compiling counterexamples and documented under `## Formalization Notes` in
`Papers/arxiv_2607_20677/README.md`:
1. Lemma 4.2 yields a `y`-dependent small radius, whereas a uniform
   `ρ > 0` across all `y` requires `closedBall x ρ ⊆ geodesicInterior U`
   (`lemma42_uniform_rho_counterexample` on `BroomPoint`).
2. Proposition 4.3 requires `closedBall x ρ ⊆ geodesicInterior U`
   (and `[Nontrivial G]`), since `geodesicSphere x ρ ⊆ geodesicInterior U` alone allows dead-end
   directions (`prop43_sphere_only_counterexample` on `DeadEndPoint`).
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

/-! ### 1. Proposition 4.1: Sufficient Descent Condition and Feasible Step Interval -/

section Prop41

private lemma dirDeriv_eq_normDirDeriv_mul_dist {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] (f : G → ℝ) {x y : G} (hyx : y ≠ x) :
    dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) =
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) * dist x y := by
  rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
    CenteredGeodesic.endpoint_ofEndpoint, div_mul_cancel₀ _ (dist_ne_zero.2 hyx.symm)]

private lemma steepnessReal_rpow_one_div_sq (f : ℝ) (hf : 0 ≤ f) (p : ℝ) :
    (f ^ (1 / (p - 1))) ^ 2 = f ^ (2 / (p - 1)) := by
  rw [← Real.rpow_natCast (f ^ (1 / (p - 1))) 2, ← Real.rpow_mul hf]
  congr 1
  push_cast
  ring

/-- **Proposition 4.1** (Eq. (36)): if `f` has local uniform
Lipschitz gradient along geodesics with constant `L > 0` on `U`, `x ∈ U`,
`y ∈ smoothDescentSetOn U f x`, `δ > 0`, and `lam ∈ (0, 1] ∩ feasibleStepInterval p L δ f x y`,
then `x⁺ := uniqueGeodesic x y lam` satisfies both the sufficient decrease bound and the iterate
step bound. -/
theorem prop41_sufficient_descent_of_mem_feasibleStepInterval
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p L δ : ℝ} {f : G → ℝ} {x y : G} {lam : ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hx : x ∈ U) (hy : y ∈ smoothDescentSetOn U f x)
    (hδ : 0 < δ) (hfeas : lam ∈ feasibleStepInterval p L δ f x y)
    (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    f (uniqueGeodesic x y lam) - f x ≤ -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) ∧
      dist x (uniqueGeodesic x y lam) ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
  obtain ⟨hyU, hyx, hnorm_neg⟩ := mem_smoothDescentSetOn_iff.1 hy
  obtain ⟨halpha, hbeta⟩ := mem_feasibleStepInterval_iff.1 hfeas
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hdir_neg : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
    rw [dirDeriv_eq_normDirDeriv_mul_dist f hyx]
    exact mul_neg_of_neg_of_pos hnorm_neg hd_pos
  have hdist_le :
      dist x (uniqueGeodesic x y lam) ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
    rw [dist_left_uniqueGeodesic x y ⟨hlam.1.le, hlam.2⟩]
    rw [stepBeta_def] at hbeta
    have hmul := mul_le_mul_of_nonneg_right hbeta hd_pos.le
    refine hmul.trans_eq ?_
    field_simp [hsqrt_pos.ne', hd_pos.ne']
  refine ⟨?_, hdist_le⟩
  have hbg := hf.basic_growth_bound hx hyU ⟨hlam.1.le, hlam.2⟩
  have hdist_sq : lam ^ 2 * dist x y ^ 2 ≤ (1 / δ) * steepnessReal f x ^ (2 / (p - 1)) := by
    have h1 : lam * dist x y ≤ (1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1)) := by
      rwa [← dist_left_uniqueGeodesic x y ⟨hlam.1.le, hlam.2⟩]
    have h2 : (lam * dist x y) ^ 2 ≤
        ((1 / Real.sqrt δ) * steepnessReal f x ^ (1 / (p - 1))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlam.1.le hd_pos.le) h1 2
    rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hδ.le,
      steepnessReal_rpow_one_div_sq _ (steepnessReal_nonneg f x) p] at h2
    simpa [one_div] using h2
  have hL : 0 ≤ L := (hasLocalUniformLipschitzGradOn_iff.1 hf).1.le
  have hlin : lam * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤
      -((2 + L) / (2 * δ)) * steepnessReal f x ^ (2 / (p - 1)) := by
    rw [stepAlpha_def] at halpha
    have hmul := mul_le_mul_of_nonpos_right halpha hdir_neg.le
    refine hmul.trans_eq ?_
    field_simp [hdir_neg.ne]
  have hL2 : L / 2 * lam ^ 2 * dist x y ^ 2 ≤
      L / 2 * ((1 / δ) * steepnessReal f x ^ (2 / (p - 1))) := by
    rw [mul_assoc (L / 2)]
    exact mul_le_mul_of_nonneg_left hdist_sq (div_nonneg hL zero_le_two)
  have hsum : -((2 + L) / (2 * δ)) * steepnessReal f x ^ (2 / (p - 1)) +
      L / 2 * ((1 / δ) * steepnessReal f x ^ (2 / (p - 1))) =
      -(1 / δ) * steepnessReal f x ^ (2 / (p - 1)) := by ring
  linarith

/-- Characterization of nonemptiness of `feasibleStepInterval` (Eq. (37)):
`stepAlpha p L δ f x y ≤ stepBeta p δ f x y` iff
`normDirDeriv (ofRealFn f) x (ofEndpoint x y) ≤ -((2 + L) / (2 * Real.sqrt δ)) * |D|f(x)^{1/(p-1)}`.
-/
theorem prop41_stepAlpha_le_stepBeta_iff
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p L δ : ℝ} {f : G → ℝ} {x y : G}
    (hy : y ∈ smoothDescentSetOn U f x) (hδ : 0 < δ) :
    stepAlpha p L δ f x y ≤ stepBeta p δ f x y ↔
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤
        -((2 + L) / (2 * Real.sqrt δ)) * steepnessReal f x ^ (1 / (p - 1)) := by
  obtain ⟨_, hyx, hnorm_neg⟩ := mem_smoothDescentSetOn_iff.1 hy
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hdir_neg : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
    rw [dirDeriv_eq_normDirDeriv_mul_dist f hyx]
    exact mul_neg_of_neg_of_pos hnorm_neg hd_pos
  set s : ℝ := steepnessReal f x
  set r : ℝ := s ^ (1 / (p - 1))
  have hs_nonneg : 0 ≤ s := steepnessReal_nonneg f x
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hs_nonneg _
  have hr_sq : s ^ (2 / (p - 1)) = r ^ 2 := (steepnessReal_rpow_one_div_sq s hs_nonneg p).symm
  rw [stepAlpha_def, stepBeta_def, hr_sq]
  change -((2 + L) / (2 * δ)) *
      (r ^ 2 / dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) ≤
      r / (Real.sqrt δ * dist x y) ↔
    normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ≤
      -((2 + L) / (2 * Real.sqrt δ)) * r
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · rw [← hr0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
      le_refl, true_iff]
    exact hnorm_neg.le
  · rw [dirDeriv_eq_normDirDeriv_mul_dist f hyx]
    set Df := normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)
    have hDf_ne : Df ≠ 0 := hnorm_neg.ne
    have hC : 0 < (-Df) * (Real.sqrt δ * dist x y) :=
      mul_pos (neg_pos.2 hnorm_neg) (mul_pos hsqrt_pos hd_pos)
    have hL_eq : (-((2 + L) / (2 * δ)) * (r ^ 2 / (Df * dist x y))) *
        ((-Df) * (Real.sqrt δ * dist x y)) =
        ((2 + L) / (2 * Real.sqrt δ)) * r * r := by
      have hδ_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
      field_simp [hDf_ne, hd_pos.ne', hsqrt_pos.ne', hδ.ne']
      conv_rhs => rw [hδ_eq]
      ring
    have hR_eq : (r / (Real.sqrt δ * dist x y)) * ((-Df) * (Real.sqrt δ * dist x y)) =
        (-Df) * r := by
      field_simp [hd_pos.ne', hsqrt_pos.ne']
    rw [← mul_le_mul_iff_left₀ hC, hL_eq, hR_eq, mul_le_mul_iff_left₀ hr_pos]
    constructor <;> intro h <;> linarith

/-- Positivity of `stepAlpha` and `stepBeta` when `0 < steepnessReal f x`, `0 < L`, `0 < δ`,
and `y ∈ smoothDescentSetOn U f x`. -/
theorem prop41_stepAlpha_pos_of_steepness_pos
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {U : Set G} {p L δ : ℝ} {f : G → ℝ} {x y : G}
    (hL : 0 < L) (hδ : 0 < δ) (hy : y ∈ smoothDescentSetOn U f x) (hs : 0 < steepnessReal f x) :
    0 < stepAlpha p L δ f x y ∧ 0 < stepBeta p δ f x y := by
  obtain ⟨_, hyx, hnorm_neg⟩ := mem_smoothDescentSetOn_iff.1 hy
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  have hdir_neg : dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by
    rw [dirDeriv_eq_normDirDeriv_mul_dist f hyx]
    exact mul_neg_of_neg_of_pos hnorm_neg hd_pos
  have h2L : 0 < (2 + L) / (2 * δ) := by positivity
  have hp1 : 0 < steepnessReal f x ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hs _
  have hp2 : 0 < steepnessReal f x ^ (2 / (p - 1)) := Real.rpow_pos_of_pos hs _
  refine ⟨?_, ?_⟩
  · rw [stepAlpha_def, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg h2L (div_neg_of_pos_of_neg hp2 hdir_neg)
  · rw [stepBeta_def]
    exact div_pos hp1 (mul_pos (Real.sqrt_pos.2 hδ) hd_pos)

end Prop41

/-! ### 2. Lemma 4.2: Geodesic Truncation and Extension to a Sphere -/

section Lemma42

private lemma nhdsGT_zero_neBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl

private lemma tendsto_diffQuotient_of_hasRadialDirDerivAt {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x}
    (h : HasRadialDirDerivAt (ofRealFn f) x γ) :
    Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) x γ)) := by
  have hsub : geodesicSubslope (ofRealFn f) x γ = (dirDeriv (ofRealFn f) x γ : EReal) :=
    h.geodesicSubslope_eq
  have hsup : geodesicSuperslope (ofRealFn f) x γ = (dirDeriv (ofRealFn f) x γ : EReal) :=
    h.geodesicSuperslope_eq
  have htend : Tendsto (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) x γ : EReal)) :=
    tendsto_order.2
      ⟨fun _ hb ↦ eventually_lt_of_lt_liminf (by rw [← geodesicSubslope_def, hsub]; exact hb),
       fun _ hb ↦ eventually_lt_of_limsup_lt (by rw [← geodesicSuperslope_def, hsup]; exact hb)⟩
  rw [funext (diffQuotient_ofRealFn f x γ)] at htend
  exact EReal.tendsto_coe.1 htend

private lemma hasRadialDirDerivAt_and_dirDeriv_of_tendsto {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x} {v : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ (f (γ t) - f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    HasRadialDirDerivAt (ofRealFn f) x γ ∧ dirDeriv (ofRealFn f) x γ = v := by
  have := nhdsGT_zero_neBot
  have hcoe : Tendsto (diffQuotient (ofRealFn f) x γ) (𝓝[>] (0 : ℝ)) (𝓝 (v : EReal)) := by
    rw [funext (diffQuotient_ofRealFn f x γ)]
    exact EReal.tendsto_coe.2 htend
  have hsub : geodesicSubslope (ofRealFn f) x γ = (v : EReal) :=
    geodesicSubslope_def (ofRealFn f) x γ ▸ hcoe.liminf_eq
  have hsup : geodesicSuperslope (ofRealFn f) x γ = (v : EReal) :=
    geodesicSuperslope_def (ofRealFn f) x γ ▸ hcoe.limsup_eq
  refine ⟨hasRadialDirDerivAt_iff.2 ⟨by simp, hsup.trans hsub.symm, ?_, ?_⟩, ?_⟩
  · exact hsub ▸ EReal.coe_ne_bot v
  · exact hsub ▸ EReal.coe_ne_top v
  · rw [dirDeriv_def, hsub, EReal.toReal_coe]

private lemma tendsto_nhdsGT_zero_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun _ hs ↦ mul_pos hc hs⟩
  have hcont : Continuous (fun s : ℝ ↦ c * s) := continuous_const.mul continuous_id
  simpa only [mul_zero] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

private lemma radial_of_trunc {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {f : G → ℝ} {x y : G} {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1)
    (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :
    HasRadialDirDerivAt (ofRealFn f) x
        (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) ∧
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam)) =
        normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
  have ht := tendsto_diffQuotient_of_hasRadialDirDerivAt hrad
  have hcomp : Tendsto (fun s : ℝ ↦ (f (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y lam) s) -
      f x) / s) (𝓝[>] (0 : ℝ))
      (𝓝 (lam * dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y))) := by
    refine ((ht.comp (tendsto_nhdsGT_zero_mul hlam.1)).const_mul lam).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    dsimp only [Function.comp_apply]
    rw [CenteredGeodesic.ofEndpoint_apply, CenteredGeodesic.ofEndpoint_apply,
      uniqueGeodesic_trunc x y ⟨hlam.1.le, hlam.2⟩ ⟨hs.1.le, hs.2.le⟩]
    field_simp [hlam.1.ne', hs.1.ne']
  obtain ⟨hrad', hdir'⟩ := hasRadialDirDerivAt_and_dirDeriv_of_tendsto hcomp
  refine ⟨hrad', ?_⟩
  rw [normDirDeriv_def, normDirDeriv_def, hdir', CenteredGeodesic.apply_zero,
    CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
    CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
    dist_left_uniqueGeodesic x y ⟨hlam.1.le, hlam.2⟩]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · field_simp [hlam.1.ne', dist_ne_zero.2 hxy]

private lemma radial_of_extend {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {f : G → ℝ} {x z : G} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hrad : HasRadialDirDerivAt (ofRealFn f) x
      (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x z t))) :
    HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) ∧
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x z) =
        normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x z t)) := by
  have hv := tendsto_diffQuotient_of_hasRadialDirDerivAt hrad
  have hcomp : Tendsto (fun s : ℝ ↦ (f (CenteredGeodesic.ofEndpoint x z s) - f x) / s)
      (𝓝[>] (0 : ℝ))
      (𝓝 (dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x z t)) / t)) := by
    refine ((hv.comp (tendsto_nhdsGT_zero_mul (inv_pos.2 ht.1))).div_const t).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    dsimp only [Function.comp_apply]
    have hst_cc : t⁻¹ * s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (inv_nonneg.2 ht.1.le) hs.1.le, ?_⟩
      rw [inv_mul_eq_div, div_le_one ht.1]
      exact hs.2.le
    rw [CenteredGeodesic.ofEndpoint_apply, CenteredGeodesic.ofEndpoint_apply,
      uniqueGeodesic_trunc x z ⟨ht.1.le, ht.2⟩ hst_cc, mul_inv_cancel_left₀ ht.1.ne']
    field_simp [ht.1.ne', hs.1.ne']
  obtain ⟨hrad', hdir'⟩ := hasRadialDirDerivAt_and_dirDeriv_of_tendsto hcomp
  refine ⟨hrad', ?_⟩
  exact (radial_of_trunc ht hrad').2.symm

/-- Radial truncation case of **Lemma 4.2**: in any uniquely
geodesic metric space, when `0 < ρ ≤ dist x y`, truncating `CenteredGeodesic.ofEndpoint x y` at
`t := ρ / dist x y` yields `η ∈ CenteredGeodesic.nontrivialSet x` of length `ρ` with the same
normalized directional derivative. -/
theorem lemma42_radial_truncate
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {f : G → ℝ} {x y : G} {ρ : ℝ}
    (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y))
    (hyx : y ≠ x) (hρ : 0 < ρ) (hρd : ρ ≤ dist x y) :
    ∃ η ∈ CenteredGeodesic.nontrivialSet x,
      η 1 = uniqueGeodesic x y (ρ / dist x y) ∧
        HasRadialDirDerivAt (ofRealFn f) x η ∧
        normDirDeriv (ofRealFn f) x η =
          normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ∧
        dist (η 0) (η 1) = ρ := by
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  set t : ℝ := ρ / dist x y
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hρ hd_pos, (div_le_one hd_pos).2 hρd⟩
  set η := CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y t)
  have hlen : dist (η 0) (η 1) = ρ := by
    rw [η.apply_zero, η.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
      dist_left_uniqueGeodesic x y ⟨ht.1.le, ht.2⟩, div_mul_cancel₀ _ hd_pos.ne']
  have hne : η ∈ CenteredGeodesic.nontrivialSet x := by
    rw [CenteredGeodesic.mem_nontrivialSet_iff]
    intro heq
    have h0 : dist (η 0) (η 1) = 0 := by
      rw [heq, (CenteredGeodesic.trivial x).apply_zero, (CenteredGeodesic.trivial x).apply_one,
        CenteredGeodesic.endpoint_trivial, dist_self]
    linarith
  obtain ⟨hrad', hnorm'⟩ := radial_of_trunc ht hrad
  exact ⟨η, hne, by rw [η.apply_one, CenteredGeodesic.endpoint_ofEndpoint], hrad', hnorm', hlen⟩

/-- Literal `y`-dependent **Lemma 4.2** (`LukPinYan_arxiv.tex` lines
856–863): for fixed `x ∈ geodesicInterior Set.univ`, `y ≠ x`, and `f` directionally differentiable
along `γ_{[x,y]}`, there exists `ρ₀ > 0` (namely `dist x y`, depending on `x` and `y`) such that
for every `ρ ∈ (0, ρ₀]` there exists `η ∈ CenteredGeodesic.geodesicSphere x ρ` satisfying
`η(t) = y` or `η(1) = γ_{[x,y]}(t)` for some `t ∈ (0, 1]`, `Df(x)[η] = Df(x)[γ_{[x,y]}]`, and
`d(η(0), η(1)) = ρ`. (A uniform `ρ` independent of `y` requires `closedBall x ρ ⊆
geodesicInterior U`; see `lemma42_geodesic_extension_to_sphere` and
`lemma42_uniform_rho_counterexample`.) -/
theorem lemma42_core_property
    {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]
    {f : G → ℝ} {x y : G} (_hx : x ∈ geodesicInterior (univ : Set G)) (hyx : y ≠ x)
    (hdiff : IsDirDiffAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
      ∃ η ∈ CenteredGeodesic.geodesicSphere x ρ,
        (∃ t ∈ Ioc (0 : ℝ) 1, η t = y ∨ η 1 = uniqueGeodesic x y t) ∧
          η ∈ CenteredGeodesic.nontrivialSet x ∧
          normDirDeriv (ofRealFn f) x η =
            normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) ∧
          dist (η 0) (η 1) = ρ := by
  refine ⟨dist x y, dist_pos.2 hyx.symm, fun ρ hρ ↦ ?_⟩
  obtain ⟨η, hne, h1, _, hnorm, hlen⟩ :=
    lemma42_radial_truncate hdiff.hasRadialDirDerivAt hyx hρ.1 hρ.2
  exact ⟨η, CenteredGeodesic.mem_geodesicSphere_iff.2 hlen,
    ⟨ρ / dist x y, ⟨div_pos hρ.1 (dist_pos.2 hyx.symm), (div_le_one (dist_pos.2 hyx.symm)).2 hρ.2⟩,
      .inr h1⟩,
    hne, hnorm, hlen⟩

/-- Uniform repaired **Lemma 4.2**: in a proper `p`-uniformly convex
metric space, whenever `ρ > 0` and `closedBall x ρ ⊆ geodesicInterior U`, every nontrivial
direction `y ≠ x` with radial directional derivative at `x` either truncates or extends to a
geodesic `η ∈ CenteredGeodesic.geodesicSphere x ρ` preserving `HasRadialDirDerivAt` and
`normDirDeriv`. -/
theorem lemma42_geodesic_extension_to_sphere
    {G : Type*} [MetricSpace G] [ProperSpace G] {p c : ℝ} [IsPUniformlyConvexMetricSpace G p c]
    {U : Set G} {f : G → ℝ} {x y : G} {ρ : ℝ}
    (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ geodesicInterior U) (hyx : y ≠ x)
    (hrad : HasRadialDirDerivAt (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) :
    ∃ η ∈ CenteredGeodesic.geodesicSphere x ρ,
      (∃ t ∈ Ioc (0 : ℝ) 1, η t = y ∨ η 1 = uniqueGeodesic x y t) ∧
        η ∈ CenteredGeodesic.nontrivialSet x ∧
        HasRadialDirDerivAt (ofRealFn f) x η ∧
        normDirDeriv (ofRealFn f) x η =
          normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
  have hd_pos : 0 < dist x y := dist_pos.2 hyx.symm
  by_cases hρd : ρ ≤ dist x y
  · obtain ⟨η, hne, h1, hrad', hnorm, hlen⟩ := lemma42_radial_truncate hrad hyx hρ hρd
    exact ⟨η, CenteredGeodesic.mem_geodesicSphere_iff.2 hlen,
      ⟨ρ / dist x y, ⟨div_pos hρ hd_pos, (div_le_one hd_pos).2 hρd⟩, .inr h1⟩,
      hne, hrad', hnorm⟩
  · have hdy_lt : dist x y < ρ := lt_of_not_ge hρd
    let P : Set (G × ℝ) := closedBall x ρ ×ˢ Icc (0 : ℝ) 1
    let S : Set (G × ℝ) := {q ∈ P | uniqueGeodesic x q.1 q.2 = y}
    let K : Set G := Prod.fst '' S
    have hP_comp : IsCompact P := (isCompact_closedBall x ρ).prod isCompact_Icc
    have hΦ_cont : ContinuousOn (fun q : G × ℝ ↦ uniqueGeodesic x q.1 q.2) P :=
      (IsPUniformlyConvexMetricSpace.continuousOn_uniqueGeodesic_uncurry (X := G) (p := p)
        (c := c)).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
        (fun _ hq ↦ ⟨mem_univ x, mem_univ _, hq.2⟩)
    have hS_closed : IsClosed S := by
      have hP_closed : IsClosed P := isClosed_closedBall.prod isClosed_Icc
      have heq : S = P ∩ (fun q : G × ℝ ↦ uniqueGeodesic x q.1 q.2) ⁻¹' {y} := by
        ext q; simp [S, P]
      rw [heq]
      exact hΦ_cont.preimage_isClosed_of_isClosed hP_closed isClosed_singleton
    have hK_comp : IsCompact K :=
      (hP_comp.of_isClosed_subset hS_closed (fun _ hq ↦ hq.1)).image continuous_fst
    have hyK : y ∈ K :=
      ⟨(y, 1), ⟨⟨⟨by rw [mem_closedBall, dist_comm]; exact hdy_lt.le,
        right_mem_Icc.2 zero_le_one⟩, uniqueGeodesic_one x y⟩, rfl⟩⟩
    obtain ⟨zStar, hzStarK, hzMax⟩ :=
      hK_comp.exists_isMaxOn ⟨y, hyK⟩ (continuous_const.dist continuous_id).continuousOn
    obtain ⟨⟨wStar, tStar⟩, ⟨⟨⟨hzStar_ball, htStar_cc⟩, hzStar_eq⟩, hfst⟩⟩ := hzStarK
    dsimp only at hfst hzStar_ball htStar_cc hzStar_eq; subst hfst
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_cc.1 with h0 | hpos
      · rw [← h0, uniqueGeodesic_zero] at hzStar_eq
        exact absurd hzStar_eq.symm hyx
      · exact hpos
    have htStar_ioc : tStar ∈ Ioc (0 : ℝ) 1 := ⟨htStar_pos, htStar_cc.2⟩
    have hzStar_dist_le : dist x wStar ≤ ρ := by
      rw [mem_closedBall, dist_comm] at hzStar_ball; exact hzStar_ball
    have hzStar_ne : wStar ≠ x := by
      intro heq
      rw [heq, uniqueGeodesic_self x htStar_cc] at hzStar_eq
      exact hyx hzStar_eq.symm
    have hzStar_dist_eq : dist x wStar = ρ := by
      refine le_antisymm hzStar_dist_le (le_of_not_gt fun hlt ↦ ?_)
      have hzStar_gi : wStar ∈ geodesicInterior U := hball hzStar_ball
      have hxU : x ∈ U := geodesicInterior_subset U (hball (mem_closedBall_self hρ.le))
      obtain ⟨w, hwU, s, hs, _, hwx, hws⟩ :=
        exists_extension_of_mem_geodesicInterior hzStar_gi hxU hzStar_ne.symm
      set u : ℝ := 1 - s
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hs.2, sub_lt_self 1 hs.1⟩
      have hxw_u : uniqueGeodesic x w u = wStar := by
        rw [uniqueGeodesic_symm w x ⟨hu.1.le, hu.2.le⟩, sub_sub_cancel]; exact hws
      have hxw_dist_gt : dist x wStar < dist x w := by
        rw [← hxw_u, dist_left_uniqueGeodesic x w ⟨hu.1.le, hu.2.le⟩]
        exact mul_lt_of_lt_one_left (dist_pos.2 hwx.symm) hu.2
      have hut_cc : u * tStar ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hu.1.le htStar_cc.1, by nlinarith [hu.1, hu.2, htStar_cc.1, htStar_cc.2]⟩
      have hxw_y : uniqueGeodesic x w (u * tStar) = y := by
        rw [← uniqueGeodesic_trunc x w ⟨hu.1.le, hu.2.le⟩ htStar_cc, hxw_u, hzStar_eq]
      by_cases hw_le : dist x w ≤ ρ
      · have hwK : w ∈ K := ⟨(w, u * tStar),
          ⟨⟨⟨by rw [mem_closedBall, dist_comm]; exact hw_le, hut_cc⟩, hxw_y⟩, rfl⟩⟩
        exact absurd (hzMax hwK) (not_le_of_gt hxw_dist_gt)
      · have hw_gt : ρ < dist x w := lt_of_not_ge hw_le
        set v : ℝ := ρ / dist x w
        have hv : v ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos hρ (dist_pos.2 hwx.symm), (div_lt_one (dist_pos.2 hwx.symm)).2 hw_gt⟩
        set w' : G := uniqueGeodesic x w v
        have hw'_dist : dist x w' = ρ := by
          rw [dist_left_uniqueGeodesic x w ⟨hv.1.le, hv.2.le⟩,
            div_mul_cancel₀ _ (dist_pos.2 hwx.symm).ne']
        have hut_lt_v : u * tStar < v := by
          have hdy_eq : dist x y = (u * tStar) * dist x w := by
            rw [← hxw_y, dist_left_uniqueGeodesic x w hut_cc]
          rw [hdy_eq] at hdy_lt
          exact (lt_div_iff₀ (dist_pos.2 hwx.symm)).2 hdy_lt
        set t' : ℝ := (u * tStar) / v
        have ht'_cc : t' ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (mul_nonneg hu.1.le htStar_cc.1) hv.1.le, (div_le_one hv.1).2 hut_lt_v.le⟩
        have hw'_y : uniqueGeodesic x w' t' = y := by
          rw [uniqueGeodesic_trunc x w ⟨hv.1.le, hv.2.le⟩ ht'_cc,
            mul_div_cancel₀ _ hv.1.ne', hxw_y]
        have hw'K : w' ∈ K := ⟨(w', t'),
          ⟨⟨⟨by rw [mem_closedBall, dist_comm]; exact hw'_dist.le, ht'_cc⟩, hw'_y⟩, rfl⟩⟩
        have hw'_max := hzMax hw'K
        change dist x w' ≤ dist x wStar at hw'_max
        rw [hw'_dist] at hw'_max
        exact absurd hw'_max (not_le_of_gt hlt)
    set η : CenteredGeodesic G x := CenteredGeodesic.ofEndpoint x wStar
    have hη_sph : η ∈ CenteredGeodesic.geodesicSphere x ρ := by
      rw [CenteredGeodesic.mem_geodesicSphere_iff, η.apply_zero, η.apply_one,
        CenteredGeodesic.endpoint_ofEndpoint, hzStar_dist_eq]
    have hη_ne : η ∈ CenteredGeodesic.nontrivialSet x := by
      rw [CenteredGeodesic.mem_nontrivialSet_iff]
      intro heq
      have h0 : dist (η 0) (η 1) = 0 := by
        rw [heq, (CenteredGeodesic.trivial x).apply_zero, (CenteredGeodesic.trivial x).apply_one,
          CenteredGeodesic.endpoint_trivial, dist_self]
      rw [CenteredGeodesic.mem_geodesicSphere_iff] at hη_sph
      linarith
    have hrad_trunc : HasRadialDirDerivAt (ofRealFn f) x
        (CenteredGeodesic.ofEndpoint x (uniqueGeodesic x wStar tStar)) := by
      rwa [hzStar_eq]
    obtain ⟨hrad_η, hnorm_η⟩ := radial_of_extend htStar_ioc hrad_trunc
    have hnorm_eq : normDirDeriv (ofRealFn f) x η =
        normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) := by
      simpa only [hzStar_eq] using hnorm_η
    exact ⟨η, hη_sph,
      ⟨tStar, htStar_ioc, .inl ((CenteredGeodesic.ofEndpoint_apply x wStar tStar).trans hzStar_eq)⟩,
      hη_ne, hrad_η, hnorm_eq⟩

end Lemma42

/-! ### 3. Broom Tree Counterexample for Uniform Radius in Lemma 4.2 -/

section BroomCounterexample

/-- Branch index of the compact broom tree `BroomPoint`: one left ray of length `1` and countably
many twigs `twig n` of length `1 / (n + 2)`. -/
inductive BroomBranch : Type
  | left
  | twig (n : ℕ)
  deriving DecidableEq

/-- Maximum radial length `broomMaxLen b` along branch `b` (`1` on `.left`, `1 / (n + 2)` on
`.twig n`). -/
@[expose] noncomputable def broomMaxLen : BroomBranch → ℝ
  | .left => 1
  | .twig n => 1 / ((n : ℝ) + 2)

@[simp] theorem broomMaxLen_left : broomMaxLen .left = 1 := rfl
@[simp] theorem broomMaxLen_twig (n : ℕ) : broomMaxLen (.twig n) = 1 / ((n : ℝ) + 2) := rfl

theorem broomMaxLen_pos (b : BroomBranch) : 0 < broomMaxLen b := by
  cases b with
  | left => norm_num
  | twig n => rw [broomMaxLen_twig]; positivity

theorem broomMaxLen_le_one (b : BroomBranch) : broomMaxLen b ≤ 1 := by
  cases b with
  | left => norm_num
  | twig n => rw [broomMaxLen_twig, div_le_one (by positivity)]; linarith

/-- Points of the compact broom tree: `center` or `arm b r` at radius `0 < r ≤ broomMaxLen b`. -/
inductive BroomPoint : Type
  | center : BroomPoint
  | arm (b : BroomBranch) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ broomMaxLen b) : BroomPoint

namespace BroomPoint

/-- Branch label attached to a point (sending `center` to `.left`). -/
@[expose] def branchOf : BroomPoint → BroomBranch
  | center => .left
  | arm b _ _ _ => b

/-- Branch label as an `Option BroomBranch` (`none` at `center`, `some b` on `arm b`). -/
@[expose] def branchOpt : BroomPoint → Option BroomBranch
  | center => none
  | arm b _ _ _ => some b

/-- Radial distance from `center`. -/
@[expose] def rad : BroomPoint → ℝ
  | center => 0
  | arm _ r _ _ => r

theorem rad_nonneg (x : BroomPoint) : 0 ≤ x.rad := by
  cases x with | center => exact le_rfl | arm _ _ hr0 _ => exact hr0.le

theorem rad_le_broomMaxLen (x : BroomPoint) : x.rad ≤ broomMaxLen x.branchOf := by
  cases x with | center => exact (broomMaxLen_pos .left).le | arm _ _ _ hr1 => exact hr1

theorem eq_center_iff_rad_eq_zero {x : BroomPoint} : x = center ↔ x.rad = 0 := by
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  cases x with
  | center => rfl
  | arm _ _ hr0 _ => exact absurd h hr0.ne'

theorem arm_ext {b₁ b₂ : BroomBranch} {r₁ r₂ : ℝ} {h10 : 0 < r₁} {h11 : r₁ ≤ broomMaxLen b₁}
    {h20 : 0 < r₂} {h21 : r₂ ≤ broomMaxLen b₂} (hb : b₁ = b₂) (hr : r₁ = r₂) :
    arm b₁ r₁ h10 h11 = arm b₂ r₂ h20 h21 := by subst hb; subst hr; rfl

/-- Tree distance on `BroomPoint`. -/
@[expose] def broomDist (x y : BroomPoint) : ℝ :=
  match x, y with
  | center, center => 0
  | center, arm _ r _ _ => r
  | arm _ r _ _, center => r
  | arm b₁ r₁ _ _, arm b₂ r₂ _ _ => if b₁ = b₂ then |r₁ - r₂| else r₁ + r₂

private lemma abs_rad_sub_le_broomDist (x y : BroomPoint) : |x.rad - y.rad| ≤ broomDist x y := by
  cases x with
  | center => cases y with
    | center => simp [rad, broomDist]
    | arm _ r hr0 _ => simp [rad, broomDist, abs_of_pos hr0]
  | arm b₁ r₁ hr10 _ => cases y with
    | center => simp [rad, broomDist, abs_of_pos hr10]
    | arm b₂ r₂ hr20 _ =>
      dsimp [rad, broomDist]; split_ifs
      · exact le_rfl
      · exact (abs_sub _ _).trans_eq (by rw [abs_of_pos hr10, abs_of_pos hr20])

noncomputable instance instMetricSpaceBroomPoint : MetricSpace BroomPoint where
  dist := broomDist
  dist_self x := by cases x <;> simp [broomDist]
  dist_comm x y := by
    cases x with
    | center => cases y <;> rfl
    | arm b₁ r₁ h10 h11 => cases y with
      | center => rfl
      | arm b₂ r₂ h20 h21 =>
        dsimp [broomDist]
        by_cases hb : b₁ = b₂
        · subst hb; simp [abs_sub_comm]
        · simp [hb, Ne.symm hb, add_comm]
  dist_triangle x y z := by
    cases x with
    | center =>
      calc broomDist center z = z.rad := by cases z <;> rfl
        _ ≤ y.rad + broomDist y z := by linarith [(abs_le.1 (abs_rad_sub_le_broomDist y z)).1]
        _ = broomDist center y + broomDist y z := by cases y <;> rfl
    | arm b₁ r₁ hr10 h11 => cases z with
      | center =>
        have h := (abs_le.1 (abs_rad_sub_le_broomDist (arm b₁ r₁ hr10 h11) y)).2
        change r₁ ≤ broomDist (arm b₁ r₁ hr10 h11) y + broomDist y center
        cases y <;> dsimp [rad, broomDist] at h ⊢ <;> linarith
      | arm b₃ r₃ hr30 _ => cases y with
        | center =>
          change (if b₁ = b₃ then |r₁ - r₃| else r₁ + r₃) ≤ r₁ + r₃
          split_ifs
          · exact (abs_sub r₁ r₃).trans_eq (by rw [abs_of_pos hr10, abs_of_pos hr30])
          · exact le_rfl
        | arm b₂ r₂ hr20 _ =>
          dsimp [broomDist]
          by_cases h12 : b₁ = b₂
          · subst h12; by_cases h13 : b₁ = b₃
            · subst h13; simp only [↓reduceIte]; exact abs_sub_le r₁ r₂ r₃
            · simp only [h13, ↓reduceIte]; linarith [le_abs_self (r₁ - r₂)]
          · by_cases h23 : b₂ = b₃
            · subst h23; simp only [h12, ↓reduceIte]; linarith [neg_le_abs (r₂ - r₃)]
            · by_cases h13 : b₁ = b₃
              · subst h13; simp only [h12, h23, ↓reduceIte]
                linarith [(abs_sub r₁ r₃).trans_eq (by rw [abs_of_pos hr10, abs_of_pos hr30])]
              · simp only [h12, h23, h13, ↓reduceIte]; linarith
  eq_of_dist_eq_zero {x y} h := by
    cases x with
    | center => cases y with
      | center => rfl
      | arm _ _ hr0 _ => exact absurd h hr0.ne'
    | arm b₁ r₁ hr10 _ => cases y with
      | center => exact absurd h hr10.ne'
      | arm b₂ r₂ hr20 _ =>
        dsimp [broomDist] at h; split_ifs at h with hb
        · exact arm_ext hb (sub_eq_zero.1 (abs_eq_zero.1 h))
        · linarith

theorem dist_eq_broomDist (x y : BroomPoint) : dist x y = broomDist x y := rfl

@[simp] theorem dist_center_arm (b : BroomBranch) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ broomMaxLen b) :
    dist center (arm b r hr0 hr1) = r := rfl

@[simp] theorem dist_arm_center (b : BroomBranch) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ broomMaxLen b) :
    dist (arm b r hr0 hr1) center = r := rfl

@[simp] theorem dist_center_eq (x : BroomPoint) : dist center x = x.rad := by
  cases x <;> rfl

@[simp] theorem dist_arm_arm (b₁ b₂ : BroomBranch) (r₁ r₂ : ℝ) (h10 : 0 < r₁)
    (h11 : r₁ ≤ broomMaxLen b₁) (h20 : 0 < r₂) (h21 : r₂ ≤ broomMaxLen b₂) :
    dist (arm b₁ r₁ h10 h11) (arm b₂ r₂ h20 h21) = if b₁ = b₂ then |r₁ - r₂| else r₁ + r₂ := rfl

/-- Ray parametrization along branch `b` at distance `r` (`center` for `r ≤ 0`). -/
noncomputable def ray (b : BroomBranch) (r : ℝ) : BroomPoint :=
  if h : 0 < r then
    arm b (min r (broomMaxLen b)) (lt_min h (broomMaxLen_pos b)) (min_le_right _ _)
  else center

theorem ray_of_nonpos (b : BroomBranch) {r : ℝ} (hr : r ≤ 0) : ray b r = center := by
  rw [ray, dite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hr)]

theorem ray_of_mem {b : BroomBranch} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ broomMaxLen b) :
    ray b r = arm b r hr0 hr1 := by
  dsimp only [ray]
  split_ifs
  exact arm_ext rfl (min_eq_left hr1)

theorem dist_ray {b₁ b₂ : BroomBranch} {r₁ r₂ : ℝ} (h10 : 0 ≤ r₁) (h11 : r₁ ≤ broomMaxLen b₁)
    (h20 : 0 ≤ r₂) (h21 : r₂ ≤ broomMaxLen b₂) :
    dist (ray b₁ r₁) (ray b₂ r₂) = if b₁ = b₂ then |r₁ - r₂| else r₁ + r₂ := by
  rcases eq_or_lt_of_le h10 with rfl | h1p <;> rcases eq_or_lt_of_le h20 with rfl | h2p
  · simp [ray_of_nonpos]
  · rw [ray_of_nonpos _ le_rfl, ray_of_mem h2p h21, dist_center_arm, zero_sub, abs_neg,
      abs_of_pos h2p, zero_add, ite_self]
  · rw [ray_of_mem h1p h11, ray_of_nonpos _ le_rfl, dist_arm_center, sub_zero, abs_of_pos h1p,
      add_zero, ite_self]
  · rw [ray_of_mem h1p h11, ray_of_mem h2p h21, dist_arm_arm]

theorem ray_branchOf_rad (x : BroomPoint) : ray x.branchOf x.rad = x := by
  cases x with
  | center => exact ray_of_nonpos .left le_rfl
  | arm b r hr0 hr1 => exact ray_of_mem hr0 hr1

private noncomputable def join (b₁ b₂ : BroomBranch) (u : ℝ) : BroomPoint :=
  if u ≤ 0 then ray b₁ (-u) else ray b₂ u

private lemma dist_join {b₁ b₂ : BroomBranch} (hb : b₁ ≠ b₂) {u v : ℝ}
    (hu0 : -broomMaxLen b₁ ≤ u) (hu1 : u ≤ broomMaxLen b₂)
    (hv0 : -broomMaxLen b₁ ≤ v) (hv1 : v ≤ broomMaxLen b₂) :
    dist (join b₁ b₂ u) (join b₁ b₂ v) = |u - v| := by
  dsimp only [join]
  split_ifs with hu hv hv'
  · rw [dist_ray (neg_nonneg.2 hu) (by linarith) (neg_nonneg.2 hv) (by linarith),
      ite_eq_left_iff.2 fun h ↦ absurd rfl h, show -u - -v = -(u - v) by ring, abs_neg]
  · rw [dist_ray (neg_nonneg.2 hu) (by linarith) (not_le.1 hv).le hv1,
      ite_eq_right_iff.2 fun h ↦ absurd h hb, abs_of_nonpos (by linarith)]; ring
  · rw [dist_ray (not_le.1 hu).le hu1 (neg_nonneg.2 hv') (by linarith),
      ite_eq_right_iff.2 fun h ↦ absurd h hb.symm, abs_of_nonneg (by linarith)]; ring
  · rw [dist_ray (not_le.1 hu).le hu1 (not_le.1 hv').le hv1,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h]

private lemma dist_join_ray {b₁ b₂ b₃ : BroomBranch} (hb : b₁ ≠ b₂) {u w : ℝ}
    (hu0 : -broomMaxLen b₁ ≤ u) (hu1 : u ≤ broomMaxLen b₂)
    (hw0 : 0 ≤ w) (hw1 : w ≤ broomMaxLen b₃) :
    dist (join b₁ b₂ u) (ray b₃ w) =
      if b₃ = b₁ then |u + w| else if b₃ = b₂ then |u - w| else |u| + w := by
  dsimp only [join]
  split_ifs with hu hb31 hb32 hb31' hb32'
  · subst hb31
    rw [dist_ray (neg_nonneg.2 hu) (by linarith) hw0 hw1,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h, show -u - w = -(u + w) by ring, abs_neg]
  · subst hb32
    rw [dist_ray (neg_nonneg.2 hu) (by linarith) hw0 hw1,
      ite_eq_right_iff.2 fun h ↦ absurd h hb, abs_of_nonpos (by linarith)]; ring
  · rw [dist_ray (neg_nonneg.2 hu) (by linarith) hw0 hw1,
      ite_eq_right_iff.2 fun h ↦ absurd h.symm hb31, abs_of_nonpos hu]
  · subst hb31'
    rw [dist_ray (not_le.1 hu).le hu1 hw0 hw1,
      ite_eq_right_iff.2 fun h ↦ absurd h.symm hb, abs_of_nonneg (by linarith)]
  · subst hb32'
    rw [dist_ray (not_le.1 hu).le hu1 hw0 hw1, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
  · rw [dist_ray (not_le.1 hu).le hu1 hw0 hw1,
      ite_eq_right_iff.2 fun h ↦ absurd h.symm hb32', abs_of_nonneg (not_le.1 hu).le]

private noncomputable def geoPath (x y : BroomPoint) (t : ℝ) : BroomPoint :=
  if x.branchOf = y.branchOf then ray x.branchOf ((1 - t) * x.rad + t * y.rad)
  else join x.branchOf y.branchOf ((1 - t) * (-x.rad) + t * y.rad)

private lemma isGeodesicSegment_geoPath (x y : BroomPoint) :
    TauCeti.IsGeodesicSegment (geoPath x y) x y := by
  have hx0 : 0 ≤ x.rad := x.rad_nonneg; have hx1 := x.rad_le_broomMaxLen
  have hy0 : 0 ≤ y.rad := y.rad_nonneg; have hy1 := y.rad_le_broomMaxLen
  refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
  · dsimp only [geoPath]; split_ifs
    · simpa [sub_zero, one_mul, zero_mul, add_zero] using ray_branchOf_rad x
    · simp only [join, sub_zero, one_mul, zero_mul, add_zero, Left.neg_nonpos_iff, hx0,
        ↓reduceIte, neg_neg]
      exact ray_branchOf_rad x
  · dsimp only [geoPath]; split_ifs with hb
    · rw [sub_self, zero_mul, zero_add, one_mul, hb]; exact ray_branchOf_rad y
    · dsimp only [join]
      rcases eq_or_lt_of_le hy0 with hyz | hyp
      · simp only [sub_self, zero_mul, one_mul, zero_add, ← hyz, le_refl, ↓reduceIte, neg_zero]
        rw [ray_of_nonpos _ le_rfl, eq_center_iff_rad_eq_zero.2 hyz.symm]
      · simp only [sub_self, zero_mul, one_mul, zero_add, not_le.2 hyp, ↓reduceIte]
        exact ray_branchOf_rad y
  · dsimp only [geoPath]; split_ifs with hb
    · have hs_m : (1 - s) * x.rad + s * y.rad ∈ Icc 0 (broomMaxLen x.branchOf) :=
        ⟨by nlinarith [hs.1, hs.2], by rw [hb] at hx1 ⊢; nlinarith [hs.1, hs.2, hx1, hy1]⟩
      have ht_m : (1 - t) * x.rad + t * y.rad ∈ Icc 0 (broomMaxLen x.branchOf) :=
        ⟨by nlinarith [ht.1, ht.2], by rw [hb] at hx1 ⊢; nlinarith [ht.1, ht.2, hx1, hy1]⟩
      rw [dist_ray hs_m.1 hs_m.2 ht_m.1 ht_m.2, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
      conv_rhs => rw [← ray_branchOf_rad x, ← ray_branchOf_rad y]
      rw [dist_ray hx0 hx1 hy0 hy1, ite_eq_left_iff.2 fun h ↦ absurd hb h]
      rw [show (1 - s) * x.rad + s * y.rad - ((1 - t) * x.rad + t * y.rad) =
        (s - t) * (y.rad - x.rad) by ring, abs_mul, abs_sub_comm x.rad y.rad]
    · have hs_m : (1 - s) * (-x.rad) + s * y.rad ∈
          Icc (-broomMaxLen x.branchOf) (broomMaxLen y.branchOf) :=
        ⟨by nlinarith [hs.1, hs.2, hx1, hy0], by nlinarith [hs.1, hs.2, hx0, hy1]⟩
      have ht_m : (1 - t) * (-x.rad) + t * y.rad ∈
          Icc (-broomMaxLen x.branchOf) (broomMaxLen y.branchOf) :=
        ⟨by nlinarith [ht.1, ht.2, hx1, hy0], by nlinarith [ht.1, ht.2, hx0, hy1]⟩
      rw [dist_join hb hs_m.1 hs_m.2 ht_m.1 ht_m.2]
      conv_rhs => rw [← ray_branchOf_rad x, ← ray_branchOf_rad y]
      rw [dist_ray hx0 hx1 hy0 hy1, ite_eq_right_iff.2 fun h ↦ absurd h hb]
      rw [show (1 - s) * (-x.rad) + s * y.rad - ((1 - t) * (-x.rad) + t * y.rad) =
        (s - t) * (x.rad + y.rad) by ring, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]

noncomputable instance instIsGeodesicSpaceBroomPoint : TauCeti.IsGeodesicSpace BroomPoint where
  exists_isGeodesicSegment x y := ⟨geoPath x y, isGeodesicSegment_geoPath x y⟩

private lemma geoPath_dist_sq_le (x y z : BroomPoint) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (geoPath x y t) z ^ 2 ≤
      (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have hx0 := x.rad_nonneg; have hx1 := x.rad_le_broomMaxLen
  have hy0 := y.rad_nonneg; have hy1 := y.rad_le_broomMaxLen
  have hz0 := z.rad_nonneg; have hz1 := z.rad_le_broomMaxLen
  dsimp only [geoPath]
  conv in dist x z => rw [← ray_branchOf_rad x, ← ray_branchOf_rad z]
  conv in dist y z => rw [← ray_branchOf_rad y, ← ray_branchOf_rad z]
  conv in dist x y => rw [← ray_branchOf_rad x, ← ray_branchOf_rad y]
  conv in dist _ z => rw [← ray_branchOf_rad z]
  split_ifs with hb
  · have hm : (1 - t) * x.rad + t * y.rad ∈ Icc 0 (broomMaxLen x.branchOf) :=
      ⟨by nlinarith [ht.1, ht.2], by rw [hb] at hx1 ⊢; nlinarith [ht.1, ht.2, hx1, hy1]⟩
    rw [dist_ray hm.1 hm.2 hz0 hz1, dist_ray hx0 hx1 hz0 hz1, dist_ray hy0 hy1 hz0 hz1,
      dist_ray hx0 hx1 hy0 hy1, ite_eq_left_iff.2 fun h ↦ absurd hb h, ← hb]
    split_ifs
    · rw [sq_abs, sq_abs, sq_abs, sq_abs]
      linarith [show ((1 - t) * x.rad + t * y.rad - z.rad) ^ 2 =
        (1 - t) * (x.rad - z.rad) ^ 2 + t * (y.rad - z.rad) ^ 2 -
          t * (1 - t) * (x.rad - y.rad) ^ 2 by ring]
    · rw [sq_abs]
      linarith [show ((1 - t) * x.rad + t * y.rad + z.rad) ^ 2 =
        (1 - t) * (x.rad + z.rad) ^ 2 + t * (y.rad + z.rad) ^ 2 -
          t * (1 - t) * (x.rad - y.rad) ^ 2 by ring]
  · have hu_m : (1 - t) * (-x.rad) + t * y.rad ∈
        Icc (-broomMaxLen x.branchOf) (broomMaxLen y.branchOf) :=
      ⟨by nlinarith [ht.1, ht.2, hx1, hy0], by nlinarith [ht.1, ht.2, hx0, hy1]⟩
    rw [dist_join_ray hb hu_m.1 hu_m.2 hz0 hz1, dist_ray hx0 hx1 hz0 hz1,
      dist_ray hy0 hy1 hz0 hz1, dist_ray hx0 hx1 hy0 hy1, ite_eq_right_iff.2 fun h ↦ absurd h hb]
    by_cases hzx : z.branchOf = x.branchOf
    · have hyz : y.branchOf ≠ z.branchOf := fun h ↦ hb (hzx.symm.trans h.symm)
      rw [ite_eq_left_iff.2 fun h ↦ absurd hzx h,
        ite_eq_left_iff.2 fun h ↦ absurd hzx.symm h,
        ite_eq_right_iff.2 fun h ↦ absurd h hyz, sq_abs, sq_abs]
      linarith [show ((1 - t) * (-x.rad) + t * y.rad + z.rad) ^ 2 =
        (1 - t) * (x.rad - z.rad) ^ 2 + t * (y.rad + z.rad) ^ 2 -
          t * (1 - t) * (x.rad + y.rad) ^ 2 by ring]
    · by_cases hzy : z.branchOf = y.branchOf
      · have hxz : x.branchOf ≠ z.branchOf := fun h ↦ hzx h.symm
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hzx,
          ite_eq_left_iff.2 fun h ↦ absurd hzy h,
          ite_eq_right_iff.2 fun h ↦ absurd h hxz,
          ite_eq_left_iff.2 fun h ↦ absurd hzy.symm h, sq_abs, sq_abs]
        linarith [show ((1 - t) * (-x.rad) + t * y.rad - z.rad) ^ 2 =
          (1 - t) * (x.rad + z.rad) ^ 2 + t * (y.rad - z.rad) ^ 2 -
            t * (1 - t) * (x.rad + y.rad) ^ 2 by ring]
      · have hxz : x.branchOf ≠ z.branchOf := fun h ↦ hzx h.symm
        have hyz : y.branchOf ≠ z.branchOf := fun h ↦ hzy h.symm
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hzx,
          ite_eq_right_iff.2 fun h ↦ absurd h hzy,
          ite_eq_right_iff.2 fun h ↦ absurd h hxz,
          ite_eq_right_iff.2 fun h ↦ absurd h hyz]
        set u : ℝ := (1 - t) * (-x.rad) + t * y.rad
        have habs_u : |u| ≤ (1 - t) * x.rad + t * y.rad :=
          abs_le.2 ⟨by dsimp [u]; nlinarith [ht.1, ht.2], by dsimp [u]; nlinarith [ht.1, ht.2]⟩
        have hsq_u : u ^ 2 = (1 - t) * x.rad ^ 2 + t * y.rad ^ 2 -
            t * (1 - t) * (x.rad + y.rad) ^ 2 := by dsimp [u]; ring
        nlinarith [sq_abs u, abs_nonneg u, hz0, habs_u, hsq_u]

noncomputable instance instIsCATZeroSpaceBroomPoint : TauCeti.IsCATZeroSpace BroomPoint where
  dist_sq_le_of_dist_eq_half {x y m} hx hy := by
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hcat := geoPath_dist_sq_le x y m hhalf
    rw [hx, dist_comm y m, hy, show (1 - 1 / 2 : ℝ) * (dist x y / 2) ^ 2 +
      1 / 2 * (dist x y / 2) ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 = 0 by ring] at hcat
    have hmid_eq : m = geoPath x y (1 / 2) :=
      (dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hcat (sq_nonneg _)))).symm
    intro z
    have hz := geoPath_dist_sq_le x y z hhalf
    rw [← hmid_eq, dist_comm m z, dist_comm x z, dist_comm y z] at hz
    linarith

instance instIsUniquelyGeodesicSpaceBroomPoint : IsUniquelyGeodesicSpace BroomPoint :=
  inferInstance

instance instIsPUniformlyConvexMetricSpaceBroomPoint :
    IsPUniformlyConvexMetricSpace BroomPoint 2 2 :=
  inferInstance

private theorem broomPoint_compact : CompactSpace BroomPoint := by
  refine ⟨isCompact_iff_isSeqCompact.2 fun x _ ↦ ?_⟩
  by_cases hzero : ∃ᶠ k in atTop, (x k).rad = 0
  · obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hzero
    exact ⟨center, mem_univ _, φ, hφ_mono, Tendsto.congr' (Eventually.of_forall fun k ↦
      (eq_center_iff_rad_eq_zero.2 (hφ_eq k)).symm) tendsto_const_nhds⟩
  · have hev_pos : ∀ᶠ k in atTop, 0 < (x k).rad := by
      filter_upwards [not_frequently.1 hzero] with k hk
      exact lt_of_le_of_ne (x k).rad_nonneg (Ne.symm hk)
    by_cases hbranch : ∃ b : BroomBranch, ∃ᶠ k in atTop, (x k).branchOpt = some b
    · obtain ⟨b, hfreq⟩ := hbranch
      obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hev_pos)
      have hrad_mem (k : ℕ) : (x (φ k)).rad ∈ Icc 0 (broomMaxLen b) := by
        obtain ⟨hopt, _⟩ := hφ k
        cases hxk : x (φ k) with
        | center => rw [hxk] at hopt; cases hopt
        | arm b' r hr0 hr1 =>
          rw [hxk] at hopt; cases hopt
          exact ⟨hr0.le, hr1⟩
      obtain ⟨r₀, hr₀_mem, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.isSeqCompact hrad_mem
      rcases eq_or_lt_of_le hr₀_mem.1 with rfl | hr₀_pos
      · refine ⟨center, mem_univ _, φ ∘ ψ, hφ_mono.comp hψ_mono,
          Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
        filter_upwards [Metric.tendsto_nhds.1 hψ_tend ε hε] with k hk
        simpa only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (x _).rad_nonneg,
          dist_comm _ center, dist_center_eq] using hk
      · refine ⟨arm b r₀ hr₀_pos hr₀_mem.2, mem_univ _, φ ∘ ψ, hφ_mono.comp hψ_mono,
          Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
        filter_upwards [Metric.tendsto_nhds.1 hψ_tend ε hε] with k hk
        have hmem_k := hφ (ψ k)
        cases hxk : x (φ (ψ k)) with
        | center =>
          have := hmem_k.2
          rw [hxk] at this; exact absurd this (by simp [rad])
        | arm b' r hr0 hr1 =>
          have hopt := hmem_k.1
          rw [hxk] at hopt; cases hopt
          simpa only [Function.comp_apply, hxk, dist_arm_arm, ↓reduceIte, Real.dist_eq, rad]
            using hk
    · have hnot (b : BroomBranch) : ∀ᶠ k in atTop, (x k).branchOpt ≠ some b :=
        not_frequently.1 fun h ↦ hbranch ⟨b, h⟩
      refine ⟨center, mem_univ _, id, strictMono_id, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hfin := (hnot .left).and ((eventually_all_finite (finite_lt_nat N)).2 fun n _ ↦
        hnot (.twig n))
      filter_upwards [hfin] with k ⟨hl, ht⟩
      cases hxk : x k with
      | center => simp only [Function.comp_apply, id_eq, hxk, dist_self, hε]
      | arm b r _ hr1 => cases b with
        | left => exact absurd (by simp [hxk, branchOpt]) hl
        | twig n =>
          have hn : N ≤ n := by_contra fun hlt ↦ ht n (not_le.1 hlt) (by simp [hxk, branchOpt])
          simp only [Function.comp_apply, id_eq, hxk]
          rw [dist_arm_center]
          have h1 : broomMaxLen (.twig n) ≤ 1 / ((N : ℝ) + 1) := by
            rw [broomMaxLen_twig]
            exact one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (by omega : N + 1 ≤ n + 2))
          exact (hr1.trans h1).trans_lt hN

instance instCompactSpaceBroomPoint : CompactSpace BroomPoint := broomPoint_compact

instance instProperSpaceBroomPoint : ProperSpace BroomPoint where
  isCompact_closedBall _ _ := isClosed_closedBall.isCompact

end BroomPoint

/-- **Lemma 4.2 Uniform-Radius Counterexample**: `BroomPoint` is a compact, proper, `2`-uniformly
convex (`c = 2`) metric space in which `BroomPoint.center ∈ geodesicInterior Set.univ`, yet for
every `ρ > 0` there exists `y ≠ BroomPoint.center` for which no geodesic in
`CenteredGeodesic.geodesicSphere BroomPoint.center ρ` contains `y` or truncates to `y`. -/
theorem lemma42_uniform_rho_counterexample :
    CompactSpace BroomPoint ∧
      ProperSpace BroomPoint ∧
      IsPUniformlyConvexMetricSpace BroomPoint 2 2 ∧
      BroomPoint.center ∈ geodesicInterior (univ : Set BroomPoint) ∧
      ∀ ρ > (0 : ℝ), ∃ y : BroomPoint, y ≠ BroomPoint.center ∧
        ∀ η ∈ CenteredGeodesic.geodesicSphere BroomPoint.center ρ,
          (∀ t ∈ Icc (0 : ℝ) 1, η t ≠ y) ∧
            (∀ t ∈ Ioc (0 : ℝ) 1, η 1 ≠ uniqueGeodesic BroomPoint.center y t) := by
  refine ⟨BroomPoint.instCompactSpaceBroomPoint, BroomPoint.instProperSpaceBroomPoint,
    BroomPoint.instIsPUniformlyConvexMetricSpaceBroomPoint, ?_, ?_⟩
  · rw [mem_geodesicInterior_iff]
    refine ⟨mem_univ _, fun y _ hyc ↦ ?_⟩
    cases y with
    | center => exact absurd rfl hyc
    | arm b r hr0 hr1 =>
      have helper {b' : BroomBranch} {z : BroomPoint} (hz_b : z.branchOf = b') (hb : b ≠ b')
          (hz_rad : 0 < z.rad) :
          ∃ t ∈ Ioo (0 : ℝ) 1, uniqueGeodesic (BroomPoint.arm b r hr0 hr1) z t =
            BroomPoint.center := by
        set t : ℝ := r / (r + z.rad)
        have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr0 (by linarith), (div_lt_one (by linarith)).2
          (by linarith)⟩
        refine ⟨t, ht, ?_⟩
        rw [← eqOn_uniqueGeodesic_of_isGeodesicSegment (BroomPoint.isGeodesicSegment_geoPath _ _)
          ⟨ht.1.le, ht.2.le⟩, BroomPoint.geoPath,
          show (BroomPoint.arm b r hr0 hr1).branchOf = b from rfl, hz_b,
          ite_eq_right_iff.2 fun h ↦ absurd h hb, BroomPoint.join,
          show (BroomPoint.arm b r hr0 hr1).rad = r from rfl]
        have hzero : (1 - t) * (-r) + t * z.rad = 0 := by
          dsimp only [t]; field_simp [show r + z.rad ≠ 0 by linarith]; ring
        rw [hzero, ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, neg_zero,
          BroomPoint.ray_of_nonpos _ le_rfl]
      cases b with
      | left =>
        obtain ⟨t, ht, h⟩ := helper (b' := .twig 0) (z := BroomPoint.arm (.twig 0) (1 / 2)
          (by norm_num) (by norm_num)) rfl (by decide) (by norm_num [BroomPoint.rad])
        exact ⟨_, mem_univ _, t, ht, h⟩
      | twig n =>
        obtain ⟨t, ht, h⟩ := helper (b' := .left) (z := BroomPoint.arm .left 1 zero_lt_one
          (by norm_num)) rfl (fun h ↦ by cases h) (by norm_num [BroomPoint.rad])
        exact ⟨_, mem_univ _, t, ht, h⟩
  · intro ρ hρ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
    refine ⟨BroomPoint.arm (.twig n) (1 / ((n : ℝ) + 2)) (by positivity) (broomMaxLen_twig n).ge,
      fun h ↦ BroomPoint.noConfusion h, fun η hη ↦ ?_⟩
    rw [CenteredGeodesic.mem_geodesicSphere_iff, η.apply_zero, η.apply_one] at hη
    have hyn_lt : 1 / ((n : ℝ) + 2) < ρ :=
      (one_div_le_one_div_of_le (by positivity) (by linarith : (n : ℝ) + 1 ≤ n + 2)).trans_lt hn
    refine ⟨fun t ht heq ↦ ?_, fun t ht heq ↦ ?_⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [η.apply_zero] at heq; exact BroomPoint.noConfusion heq
      · cases hEnd : η.endpoint with
        | center => rw [hEnd, dist_self] at hη; linarith
        | arm b' r' hr'0 hr'1 =>
          have hr'_eq : r' = ρ := by rw [← hη, hEnd, BroomPoint.dist_center_arm]
          have hηt : η t = BroomPoint.ray b' (t * r') := by
            rw [← eqOn_uniqueGeodesic_of_isGeodesicSegment
              (BroomPoint.isGeodesicSegment_geoPath _ _) ht, hEnd]
            simp only [BroomPoint.geoPath, BroomPoint.branchOf, BroomPoint.rad, zero_add,
              mul_zero, neg_zero]
            split_ifs with hb'
            · rw [← hb']
            · dsimp only [BroomPoint.join]
              rw [ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 (mul_pos ht_pos hr'0))]
          rw [hηt, BroomPoint.ray_of_mem (mul_pos ht_pos hr'0)
            ((mul_le_of_le_one_left hr'0.le ht.2).trans hr'1)] at heq
          injection heq with hb_eq hr_eq
          subst hb_eq
          rw [hr'_eq, broomMaxLen_twig] at hr'1
          linarith
    · have hdist := congrArg (dist BroomPoint.center) heq
      rw [η.apply_one, hη, dist_left_uniqueGeodesic _ _ ⟨ht.1.le, ht.2⟩,
        BroomPoint.dist_center_arm] at hdist
      have hle : t * (1 / ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) :=
        mul_le_of_le_one_left (by positivity) ht.2
      linarith

end BroomCounterexample

/-! ### 4. Proposition 4.3: Existence of the Steepest Descent Direction -/

section Prop43

private lemma nonempty_geodesicSphere_of_closedBall_subset_geodesicInterior
    {G : Type*} [MetricSpace G] [ProperSpace G] [Nontrivial G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {x : G} {ρ : ℝ}
    (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ geodesicInterior U) :
    (CenteredGeodesic.geodesicSphere x ρ).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := exists_ne x
  by_cases hρd : ρ ≤ dist x y₀
  · have hd0 : 0 < dist x y₀ := dist_pos.2 hy₀.symm
    refine ⟨CenteredGeodesic.ofEndpoint x (uniqueGeodesic x y₀ (ρ / dist x y₀)), ?_⟩
    rw [CenteredGeodesic.mem_geodesicSphere_iff, CenteredGeodesic.apply_zero,
      CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint,
      dist_left_uniqueGeodesic x y₀ ⟨(div_pos hρ hd0).le, (div_le_one hd0).2 hρd⟩,
      div_mul_cancel₀ _ hd0.ne']
  · have hy₀_ball : y₀ ∈ closedBall x ρ := by
      rw [mem_closedBall, dist_comm]; exact (lt_of_not_ge hρd).le
    obtain ⟨zStar, hzStar, hzMax⟩ := (isCompact_closedBall x ρ).exists_isMaxOn ⟨y₀, hy₀_ball⟩
      ((continuous_const.dist continuous_id : Continuous fun z ↦ dist x z).continuousOn)
    have hz_pos : 0 < dist x zStar :=
      (dist_pos.2 hy₀.symm).trans_le (hzMax hy₀_ball)
    have hz_le : dist x zStar ≤ ρ := by rw [mem_closedBall, dist_comm] at hzStar; exact hzStar
    have hz_eq : dist x zStar = ρ := by
      refine le_antisymm hz_le (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨w, _, s, hs, _, hwx, hws⟩ := exists_extension_of_mem_geodesicInterior
        (hball hzStar) (geodesicInterior_subset U (hball (mem_closedBall_self hρ.le)))
        (dist_pos.1 hz_pos)
      set u : ℝ := 1 - s
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hs.2, sub_lt_self 1 hs.1⟩
      have hxw : uniqueGeodesic x w u = zStar := by
        rw [uniqueGeodesic_symm w x ⟨hu.1.le, hu.2.le⟩, sub_sub_cancel]; exact hws
      have hgt : dist x zStar < dist x w := by
        rw [← hxw, dist_left_uniqueGeodesic x w ⟨hu.1.le, hu.2.le⟩]
        exact mul_lt_of_lt_one_left (dist_pos.2 hwx.symm) hu.2
      by_cases hw_le : dist x w ≤ ρ
      · exact absurd (hzMax (by rw [mem_closedBall, dist_comm]; exact hw_le))
          (not_le_of_gt hgt)
      · have hw_gt : ρ < dist x w := lt_of_not_ge hw_le
        have hdw : 0 < dist x w := dist_pos.2 hwx.symm
        have hv : ρ / dist x w ∈ Icc (0 : ℝ) 1 :=
          ⟨(div_pos hρ hdw).le, (div_le_one hdw).2 hw_gt.le⟩
        have hw'_dist : dist x (uniqueGeodesic x w (ρ / dist x w)) = ρ := by
          rw [dist_left_uniqueGeodesic x w hv, div_mul_cancel₀ _ hdw.ne']
        have hw'_max := hzMax (by rw [mem_closedBall, dist_comm, hw'_dist])
        change dist x (uniqueGeodesic x w (ρ / dist x w)) ≤ dist x zStar at hw'_max
        rw [hw'_dist] at hw'_max
        exact absurd hw'_max (not_le_of_gt hlt)
    refine ⟨CenteredGeodesic.ofEndpoint x zStar, ?_⟩
    rw [CenteredGeodesic.mem_geodesicSphere_iff, CenteredGeodesic.apply_zero,
      CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint, hz_eq]

private lemma geodesicSphere_subset_nontrivialSet {G : Type*} [MetricSpace G]
    [IsUniquelyGeodesicSpace G] {x : G} {ρ : ℝ} (hρ : 0 < ρ) :
    CenteredGeodesic.geodesicSphere x ρ ⊆ CenteredGeodesic.nontrivialSet x := by
  intro γ hγ
  rw [CenteredGeodesic.mem_nontrivialSet_iff]
  intro heq
  rw [CenteredGeodesic.mem_geodesicSphere_iff, heq, (CenteredGeodesic.trivial x).apply_zero,
    (CenteredGeodesic.trivial x).apply_one, CenteredGeodesic.endpoint_trivial, dist_self] at hγ
  linarith

/-- **Proposition 4.3** (Eq. (38)–(39)): under
`HasLocalUniformLipschitzGradOn U L f` on a proper `p`-uniformly convex space with `[Nontrivial G]`
and `closedBall x ρ ⊆ geodesicInterior U` (`ρ > 0`), `normDirDeriv (ofRealFn f) x` is continuous
on `CenteredGeodesic.nontrivialSet x` and attains its maximum and minimum on
`CenteredGeodesic.geodesicSphere x ρ` at `γMax, γMin` with `Df(x)[γMax] = |D|f(x) < +∞` and
`Df(x)[γMin] = -|D|f(x)`, yielding a steepest descent step `yMin := γMin.endpoint`. -/
theorem prop43_steepest_descent_existence
    {G : Type*} [MetricSpace G] [ProperSpace G] [Nontrivial G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L : ℝ} {f : G → ℝ} {x : G} {ρ : ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ geodesicInterior U) :
    (CenteredGeodesic.geodesicSphere x ρ).Nonempty ∧
      IsCompact (CenteredGeodesic.geodesicSphere x ρ) ∧
      ContinuousOn (fun γ ↦ normDirDeriv (ofRealFn f) x γ) (CenteredGeodesic.nontrivialSet x) ∧
      ∃ γMax ∈ CenteredGeodesic.geodesicSphere x ρ,
        ∃ γMin ∈ CenteredGeodesic.geodesicSphere x ρ,
          let yMax := γMax.endpoint
          let yMin := γMin.endpoint
          yMax ∈ sphere x ρ ∧ yMin ∈ sphere x ρ ∧
          (∀ γ ∈ CenteredGeodesic.geodesicSphere x ρ,
            normDirDeriv (ofRealFn f) x γ ≤ normDirDeriv (ofRealFn f) x γMax) ∧
          (∀ γ ∈ CenteredGeodesic.geodesicSphere x ρ,
            normDirDeriv (ofRealFn f) x γMin ≤ normDirDeriv (ofRealFn f) x γ) ∧
          steepness f x ≠ ⊤ ∧
          normDirDeriv (ofRealFn f) x γMax = steepnessReal f x ∧
          normDirDeriv (ofRealFn f) x γMin = -steepnessReal f x ∧
          IsSteepestDescentStep f x yMin ρ := by
  have hne := nonempty_geodesicSphere_of_closedBall_subset_geodesicInterior (p := p) (c := c) hρ
    hball
  have hcomp : IsCompact (CenteredGeodesic.geodesicSphere x ρ) :=
    CenteredGeodesic.isCompact_geodesicSphere x ρ
  have hball_U : closedBall x ρ ⊆ U := hball.trans (geodesicInterior_subset U)
  have hcont : ContinuousOn (fun γ ↦ normDirDeriv (ofRealFn f) x γ)
      (CenteredGeodesic.nontrivialSet x) :=
    hf.continuousOn_normDirDeriv_of_closedBall_subset (p := p) (c := c) hρ hball_U
  have hsub := geodesicSphere_subset_nontrivialSet (x := x) hρ
  obtain ⟨γMax, hγMax_mem, hγMax_max⟩ := hcomp.exists_isMaxOn hne (hcont.mono hsub)
  obtain ⟨γMin, hγMin_mem, hγMin_min⟩ := hcomp.exists_isMinOn hne (hcont.mono hsub)
  have hx_gi : x ∈ geodesicInterior U := hball (mem_closedBall_self hρ.le)
  have hxU : x ∈ U := geodesicInterior_subset U hx_gi
  have hc1 := (hasLocalUniformLipschitzGradOn_iff.1 hf).2.1
  have hrev (γ : CenteredGeodesic G x) (hγ : γ ∈ CenteredGeodesic.geodesicSphere x ρ) :
      ∃ η ∈ CenteredGeodesic.geodesicSphere x ρ,
        normDirDeriv (ofRealFn f) x η = -normDirDeriv (ofRealFn f) x γ := by
    have hγ_dist : dist x γ.endpoint = ρ := by
      simpa only [CenteredGeodesic.mem_geodesicSphere_iff, γ.apply_zero, γ.apply_one] using hγ
    have hγU : γ.endpoint ∈ U := hball_U (by rw [mem_closedBall, dist_comm]; exact hγ_dist.le)
    have hγne : γ.endpoint ≠ x := by
      intro heq; rw [heq, dist_self] at hγ_dist; linarith
    obtain ⟨z, hzU, hzx, hz_eq⟩ :=
      hc1.exists_normDirDeriv_neg_of_mem_geodesicInterior hx_gi hγU hγne
    obtain ⟨η, hη_sph, _, _, _, hη_eq⟩ := lemma42_geodesic_extension_to_sphere (p := p) (c := c) hρ
      hball hzx (hc1.hasRadialDirDerivAt hxU hzU)
    have hof_γ : CenteredGeodesic.ofEndpoint x γ.endpoint = γ :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x γ.endpoint)
    rw [hof_γ] at hz_eq
    exact ⟨η, hη_sph, hη_eq.trans hz_eq⟩
  obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ := hrev γMin hγMin_mem
  obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := hrev γMax hγMax_mem
  have h_min_eq : normDirDeriv (ofRealFn f) x γMin = -normDirDeriv (ofRealFn f) x γMax := by
    have h1 : normDirDeriv (ofRealFn f) x η₁ ≤ normDirDeriv (ofRealFn f) x γMax :=
      hγMax_max hη₁_mem
    have h2 : normDirDeriv (ofRealFn f) x γMin ≤ normDirDeriv (ofRealFn f) x η₂ :=
      hγMin_min hη₂_mem
    rw [hη₁_eq] at h1
    rw [hη₂_eq] at h2
    linarith
  have hMax_nonneg : 0 ≤ normDirDeriv (ofRealFn f) x γMax := by
    have hle : normDirDeriv (ofRealFn f) x γMin ≤ normDirDeriv (ofRealFn f) x γMax :=
      hγMax_max hγMin_mem
    linarith
  have hsteep_eq : steepness f x = ENNReal.ofReal (normDirDeriv (ofRealFn f) x γMax) := by
    apply le_antisymm
    · rw [steepness_def]
      refine iSup₂_le fun η hη ↦ ?_
      have hη_diff := hf.isDirDiffAt_of_closedBall_subset (p := p) (c := c) hρ hball_U η
      rw [hη_diff.normDirSuperderiv_eq, EReal.abs_def, ENNReal.ofReal_le_ofReal_iff hMax_nonneg]
      have hη_ne : η.endpoint ≠ x := fun heq ↦ (CenteredGeodesic.mem_nontrivialSet_iff.1 hη)
        (CenteredGeodesic.ext (heq.trans (CenteredGeodesic.endpoint_trivial x).symm))
      have hof_η : CenteredGeodesic.ofEndpoint x η.endpoint = η :=
        CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x η.endpoint)
      obtain ⟨η', hη'_sph, _, _, _, hη'_eq⟩ := lemma42_geodesic_extension_to_sphere (p := p)
        (c := c) hρ hball hη_ne (hof_η.symm ▸ hη_diff.hasRadialDirDerivAt)
      rw [hof_η] at hη'_eq
      rw [← hη'_eq]
      have hmin_le : normDirDeriv (ofRealFn f) x γMin ≤ normDirDeriv (ofRealFn f) x η' :=
        hγMin_min hη'_sph
      exact abs_le.2 ⟨by linarith, hγMax_max hη'_sph⟩
    · have hMax_diff := hf.isDirDiffAt_of_closedBall_subset (p := p) (c := c) hρ hball_U γMax
      have h1 : (normDirSuperderiv (ofRealFn f) x γMax).abs =
          ENNReal.ofReal (normDirDeriv (ofRealFn f) x γMax) := by
        rw [hMax_diff.normDirSuperderiv_eq, EReal.abs_def, abs_of_nonneg hMax_nonneg]
      rw [← h1, steepness_def]
      exact le_biSup (fun η ↦ (normDirSuperderiv (ofRealFn f) x η).abs) (hsub hγMax_mem)
  have hne_top : steepness f x ≠ ⊤ := by rw [hsteep_eq]; exact ENNReal.ofReal_ne_top
  have hreal_eq : steepnessReal f x = normDirDeriv (ofRealFn f) x γMax := by
    rw [steepnessReal_def, hsteep_eq, ENNReal.toReal_ofReal hMax_nonneg]
  have hMax_sph : γMax.endpoint ∈ sphere x ρ := by
    simpa only [mem_sphere_iff_norm, mem_sphere, dist_comm, CenteredGeodesic.mem_geodesicSphere_iff,
      γMax.apply_zero, γMax.apply_one] using hγMax_mem
  have hMin_sph : γMin.endpoint ∈ sphere x ρ := by
    simpa only [mem_sphere_iff_norm, mem_sphere, dist_comm, CenteredGeodesic.mem_geodesicSphere_iff,
      γMin.apply_zero, γMin.apply_one] using hγMin_mem
  have hof_min : CenteredGeodesic.ofEndpoint x γMin.endpoint = γMin :=
    CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x γMin.endpoint)
  refine ⟨hne, hcomp, hcont, γMax, hγMax_mem, γMin, hγMin_mem, hMax_sph, hMin_sph,
    fun γ hγ ↦ hγMax_max hγ, fun γ hγ ↦ hγMin_min hγ, hne_top, hreal_eq.symm, by linarith, ?_⟩
  rw [isSteepestDescentStep_iff, hof_min]
  exact ⟨by simpa only [CenteredGeodesic.mem_geodesicSphere_iff, γMin.apply_zero,
    γMin.apply_one] using hγMin_mem, hne_top, by linarith⟩

/-- Characterization of nonemptiness of `smoothDescentSetOn U f x` via strict positivity of
`steepnessReal f x`. -/
theorem prop43_steepness_pos_iff_smoothDescentSetOn_nonempty
    {G : Type*} [MetricSpace G] [ProperSpace G] [Nontrivial G] {p c : ℝ}
    [IsPUniformlyConvexMetricSpace G p c] {U : Set G} {L : ℝ} {f : G → ℝ} {x : G} {ρ : ℝ}
    (hf : HasLocalUniformLipschitzGradOn U L f)
    (hρ : 0 < ρ) (hball : closedBall x ρ ⊆ geodesicInterior U) :
    (smoothDescentSetOn U f x).Nonempty ↔ 0 < steepnessReal f x := by
  obtain ⟨_, _, _, _, _, γMin, _, _, hMin_sph, _, _, hne_top, _, hMin_eq, _⟩ :=
    prop43_steepest_descent_existence (p := p) (c := c) hf hρ hball
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hyU, hyx, hneg⟩ := mem_smoothDescentSetOn_iff.1 hy
    have hle := (hasLocalUniformLipschitzGradOn_iff.1 hf).2.1.abs_normDirDeriv_le_steepness
      (hball (mem_closedBall_self hρ.le)) hyU hyx.symm
    have hreal : |normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)| ≤
        steepnessReal f x := by
      rw [steepnessReal_def, ← ENNReal.toReal_ofReal (abs_nonneg _)]
      exact ENNReal.toReal_mono hne_top hle
    exact (abs_pos.2 hneg.ne).trans_le hreal
  · intro hs
    have hdist : dist γMin.endpoint x = ρ := mem_sphere.1 hMin_sph
    have hU : γMin.endpoint ∈ U :=
      geodesicInterior_subset U (hball (mem_closedBall.2 hdist.le))
    have hne : γMin.endpoint ≠ x := fun h ↦ by rw [h, dist_self] at hdist; linarith
    have hof : CenteredGeodesic.ofEndpoint x γMin.endpoint = γMin :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x γMin.endpoint)
    refine ⟨γMin.endpoint, mem_smoothDescentSetOn_iff.2 ⟨hU, hne, ?_⟩⟩
    rw [hof, hMin_eq]; linarith

end Prop43

section Prop43Counterexample

/-- Closed interval `[-1, 1/4] ⊆ ℝ` packaged as a dedicated type for the Proposition 4.3
sphere-only dead-end counterexample without polluting `Set.Icc` instances. -/
@[ext] structure DeadEndPoint : Type where
  /-- Underlying real coordinate in `[-1, 1/4]`. -/
  val : ℝ
  /-- Membership proof in `[-1, 1/4]`. -/
  mem : val ∈ Icc (-1 : ℝ) (1 / 4 : ℝ)

namespace DeadEndPoint

noncomputable instance instMetricSpace : MetricSpace DeadEndPoint :=
  MetricSpace.induced DeadEndPoint.val (fun _ _ h ↦ DeadEndPoint.ext h) inferInstance

@[simp] theorem dist_eq (x y : DeadEndPoint) : dist x y = |x.val - y.val| := rfl

private noncomputable def seg (x y : DeadEndPoint) (t : ℝ) : DeadEndPoint :=
  let τ := max 0 (min 1 t)
  have hτ0 : 0 ≤ τ := le_max_left 0 _
  have hτ1 : τ ≤ 1 := max_le zero_le_one (min_le_left 1 t)
  ⟨(1 - τ) * x.val + τ * y.val,
    ⟨by nlinarith [x.mem.1, y.mem.1], by nlinarith [x.mem.2, y.mem.2]⟩⟩

private lemma seg_val_of_mem {x y : DeadEndPoint} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (seg x y t).val = (1 - t) * x.val + t * y.val := by
  dsimp only [seg]
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma isGeodesicSegment_seg (x y : DeadEndPoint) :
    TauCeti.IsGeodesicSegment (seg x y) x y := by
  refine ⟨DeadEndPoint.ext ?_, DeadEndPoint.ext ?_, fun s hs t ht ↦ ?_⟩
  · rw [seg_val_of_mem (left_mem_Icc.2 zero_le_one)]; ring
  · rw [seg_val_of_mem (right_mem_Icc.2 zero_le_one)]; ring
  · rw [dist_eq, dist_eq, seg_val_of_mem hs, seg_val_of_mem ht]
    rw [show ((1 - s) * x.val + s * y.val) - ((1 - t) * x.val + t * y.val) =
      (s - t) * (y.val - x.val) by ring, abs_mul, abs_sub_comm x.val y.val]

noncomputable instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace DeadEndPoint where
  exists_isGeodesicSegment x y := ⟨seg x y, isGeodesicSegment_seg x y⟩

noncomputable instance instIsCATZeroSpace : TauCeti.IsCATZeroSpace DeadEndPoint :=
  TauCeti.IsCATZeroSpace.of_isometry (f := DeadEndPoint.val)
    (isometry_iff_dist_eq.2 fun _ _ ↦ rfl)

instance instIsUniquelyGeodesicSpace : IsUniquelyGeodesicSpace DeadEndPoint := inferInstance

instance instIsPUniformlyConvexMetricSpace : IsPUniformlyConvexMetricSpace DeadEndPoint 2 2 :=
  inferInstance

instance instNontrivial : Nontrivial DeadEndPoint :=
  ⟨⟨⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, fun h ↦ by have := congrArg val h; norm_num at this⟩⟩

instance instCompactSpace : CompactSpace DeadEndPoint := by
  refine ⟨isCompact_iff_isSeqCompact.2 fun x _ ↦ ?_⟩
  obtain ⟨r, hr, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.isSeqCompact fun k ↦ (x k).mem
  refine ⟨⟨r, hr⟩, mem_univ _, φ, hφ_mono, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hφ_tend ε hε] with k hk
  simpa only [Function.comp_apply, dist_eq, Real.dist_eq] using hk

instance instProperSpace : ProperSpace DeadEndPoint where
  isCompact_closedBall _ _ := isClosed_closedBall.isCompact

private lemma uniqueGeodesic_val (x y : DeadEndPoint) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (uniqueGeodesic x y t).val = (1 - t) * x.val + t * y.val := by
  rw [← eqOn_uniqueGeodesic_of_isGeodesicSegment (isGeodesicSegment_seg x y) ht,
    seg_val_of_mem ht]

private lemma mem_geodesicInterior_univ_iff {x : DeadEndPoint} :
    x ∈ geodesicInterior (univ : Set DeadEndPoint) ↔ x.val ∈ Ioo (-1 : ℝ) (1 / 4 : ℝ) := by
  rw [mem_geodesicInterior_iff]
  constructor
  · rintro ⟨_, h⟩
    have h1 : x.val ≠ -1 := by
      intro heq
      obtain ⟨z, _, t, ht, hxt⟩ := h ⟨1 / 4, by norm_num⟩ (mem_univ _)
        (fun h0 ↦ by have := congrArg val h0; linarith)
      have hv := congrArg val hxt
      rw [uniqueGeodesic_val _ _ ⟨ht.1.le, ht.2.le⟩, heq] at hv
      dsimp only at hv
      nlinarith [ht.1, ht.2, z.mem.1]
    have h2 : x.val ≠ 1 / 4 := by
      intro heq
      obtain ⟨z, _, t, ht, hxt⟩ := h ⟨-1, by norm_num⟩ (mem_univ _)
        (fun h0 ↦ by have := congrArg val h0; linarith)
      have hv := congrArg val hxt
      rw [uniqueGeodesic_val _ _ ⟨ht.1.le, ht.2.le⟩, heq] at hv
      dsimp only at hv
      nlinarith [ht.1, ht.2, z.mem.2]
    exact ⟨lt_of_le_of_ne x.mem.1 h1.symm, lt_of_le_of_ne x.mem.2 h2⟩
  · intro hx
    refine ⟨mem_univ _, fun y _ hyx ↦ ?_⟩
    have hne : y.val ≠ x.val := fun h ↦ hyx (DeadEndPoint.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set z : DeadEndPoint := ⟨1 / 4, by norm_num⟩
      set t : ℝ := (x.val - y.val) / (z.val - y.val)
      have ht : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by dsimp [z]; linarith [hx.2]),
          (div_lt_one (by dsimp [z]; linarith [hx.2])).2 (by dsimp [z]; linarith [hx.2])⟩
      refine ⟨z, mem_univ _, t, ht, DeadEndPoint.ext ?_⟩
      rw [uniqueGeodesic_val _ _ ⟨ht.1.le, ht.2.le⟩]
      dsimp only [t]; field_simp [show z.val - y.val ≠ 0 by dsimp [z]; linarith [hx.2]]; ring
    · set z : DeadEndPoint := ⟨-1, by norm_num⟩
      set t : ℝ := (y.val - x.val) / (y.val - z.val)
      have ht : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by dsimp [z]; linarith [hx.1]),
          (div_lt_one (by dsimp [z]; linarith [hx.1])).2 (by dsimp [z]; linarith [hx.1])⟩
      refine ⟨z, mem_univ _, t, ht, DeadEndPoint.ext ?_⟩
      rw [uniqueGeodesic_val _ _ ⟨ht.1.le, ht.2.le⟩]
      dsimp only [t]; field_simp [show y.val - z.val ≠ 0 by dsimp [z]; linarith [hx.1]]; ring

end DeadEndPoint

/-- **Proposition 4.3 Sphere-Only Counterexample**: on the compact `CAT(0)` space
`DeadEndPoint = [-1, 1/4]` with `U = univ`, `x₀ = 0 ∈ geodesicInterior U`, `ρ = 1/2`, and
`f t = t.val`, the geodesic sphere `geodesicSphere x₀ ρ` is nonempty and its endpoints lie inside
`geodesicInterior U`, yet `closedBall x₀ ρ ⊆ geodesicInterior U` fails and every geodesic on the
sphere has `Df(x₀)[γ] = -1 < 1 = |D|f(x₀)`. -/
theorem prop43_sphere_only_counterexample :
    let x₀ : DeadEndPoint := ⟨0, by norm_num⟩
    let f : DeadEndPoint → ℝ := DeadEndPoint.val
    let U : Set DeadEndPoint := univ
    let ρ : ℝ := 1 / 2
    CompactSpace DeadEndPoint ∧
      ProperSpace DeadEndPoint ∧
      Nontrivial DeadEndPoint ∧
      IsPUniformlyConvexMetricSpace DeadEndPoint 2 2 ∧
      x₀ ∈ geodesicInterior U ∧
      HasLocalUniformLipschitzGradOn U 1 f ∧
      (CenteredGeodesic.geodesicSphere x₀ ρ).Nonempty ∧
      (∀ γ ∈ CenteredGeodesic.geodesicSphere x₀ ρ, γ.endpoint ∈ geodesicInterior U) ∧
      ¬ closedBall x₀ ρ ⊆ geodesicInterior U ∧
      steepnessReal f x₀ = 1 ∧
      ∀ γ ∈ CenteredGeodesic.geodesicSphere x₀ ρ,
        normDirDeriv (ofRealFn f) x₀ γ = -1 ∧
          normDirDeriv (ofRealFn f) x₀ γ < steepnessReal f x₀ := by
  intro x₀ f U ρ
  have hx₀_gi : x₀ ∈ geodesicInterior U :=
    DeadEndPoint.mem_geodesicInterior_univ_iff.2 ⟨by norm_num, by norm_num⟩
  have hf_dir (u v : DeadEndPoint) :
      dirDeriv (ofRealFn f) u (CenteredGeodesic.ofEndpoint u v) = v.val - u.val := by
    refine (hasRadialDirDerivAt_and_dirDeriv_of_tendsto (v := v.val - u.val) ?_).2
    refine (tendsto_const_nhds (x := v.val - u.val)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    dsimp only [f]
    rw [CenteredGeodesic.ofEndpoint_apply, DeadEndPoint.uniqueGeodesic_val u v ⟨ht.1.le, ht.2.le⟩]
    field_simp [ht.1.ne']; ring
  have hf_norm {u v : DeadEndPoint} (huv : u ≠ v) :
      normDirDeriv (ofRealFn f) u (CenteredGeodesic.ofEndpoint u v) =
        (v.val - u.val) / |u.val - v.val| := by
    rw [normDirDeriv_def, CenteredGeodesic.apply_zero, CenteredGeodesic.apply_one,
      CenteredGeodesic.endpoint_ofEndpoint, hf_dir u v, DeadEndPoint.dist_eq]
  have hf_lip : HasLocalUniformLipschitzGradOn U 1 f := by
    rw [hasLocalUniformLipschitzGradOn_iff]
    have hf_cont : Continuous f :=
      continuous_iff_continuousAt.2 fun a ↦ Metric.continuousAt_iff.2 fun ε hε ↦
        ⟨ε, hε, fun {b} hb ↦ by simpa only [Real.dist_eq, DeadEndPoint.dist_eq] using hb⟩
    refine ⟨zero_lt_one, isGeodesicallyC1On_iff.2 ⟨hf_cont.continuousOn, fun u _ v _ _ ↦ ?_⟩,
      fun u _ v _ t ht s hs ↦ ?_⟩
    · rw [isGeodesicallyC1Along_iff]
      have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - t) * u.val + t * v.val) :=
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_id).mul
          (contDiff_const (c := u.val))).add (contDiff_id.mul (contDiff_const (c := v.val)))
      exact hlin.contDiffOn.congr fun t ht ↦ by
        rw [CenteredGeodesic.ofEndpoint_apply]; exact DeadEndPoint.uniqueGeodesic_val u v ht
    · rcases eq_or_ne u v with rfl | huv
      · rw [uniqueGeodesic_self u ⟨ht.1, ht.2.le⟩, uniqueGeodesic_self u ⟨hs.1, hs.2.le⟩,
          normDirDeriv_ofEndpoint_self, sub_self, abs_zero, dist_self, mul_zero]
      · have hnorm_at (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
            normDirDeriv (ofRealFn f) (uniqueGeodesic u v r)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic u v r) v) =
              (v.val - u.val) / |u.val - v.val| := by
          have hne : uniqueGeodesic u v r ≠ v := by
            intro h
            have hd := dist_uniqueGeodesic_right u v ⟨hr.1, hr.2.le⟩
            rw [h, dist_self] at hd
            exact huv (dist_eq_zero.1 ((mul_eq_zero.1 hd.symm).resolve_left (sub_pos.2 hr.2).ne'))
          rw [hf_norm hne, DeadEndPoint.uniqueGeodesic_val u v ⟨hr.1, hr.2.le⟩]
          have hne_val : u.val - v.val ≠ 0 := fun h ↦ huv (DeadEndPoint.ext (sub_eq_zero.1 h))
          have h1r : 0 < 1 - r := sub_pos.2 hr.2
          rw [show (1 - r) * u.val + r * v.val - v.val = (1 - r) * (u.val - v.val) by ring,
            show v.val - ((1 - r) * u.val + r * v.val) = (1 - r) * (v.val - u.val) by ring,
            abs_mul, abs_of_pos h1r]
          field_simp [h1r.ne', abs_ne_zero.2 hne_val]
        rw [hnorm_at t ht, hnorm_at s hs, sub_self, abs_zero, one_mul]
        exact dist_nonneg
  have hγ_end (γ : CenteredGeodesic DeadEndPoint x₀)
      (hγ : γ ∈ CenteredGeodesic.geodesicSphere x₀ ρ) : γ.endpoint.val = -1 / 2 := by
    rw [CenteredGeodesic.mem_geodesicSphere_iff, γ.apply_zero, γ.apply_one,
      DeadEndPoint.dist_eq] at hγ
    have hmem := γ.endpoint.mem.2
    dsimp only [x₀, ρ] at hγ
    rcases abs_cases (0 - γ.endpoint.val) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hsphere_ne : (CenteredGeodesic.geodesicSphere x₀ ρ).Nonempty := by
    refine ⟨CenteredGeodesic.ofEndpoint x₀ ⟨-1 / 2, by norm_num⟩, ?_⟩
    rw [CenteredGeodesic.mem_geodesicSphere_iff, CenteredGeodesic.apply_zero,
      CenteredGeodesic.apply_one, CenteredGeodesic.endpoint_ofEndpoint, DeadEndPoint.dist_eq]
    norm_num [x₀]
  have hsteep_eq : steepness f x₀ = 1 := by
    apply le_antisymm
    · rw [steepness_def]
      refine iSup₂_le fun η hη ↦ ?_
      have hdir := hf_lip.isDirDiffAt_of_closedBall_subset (p := 2) (c := 2) (ρ := 1 / 8)
        (by norm_num) (subset_univ _) η
      have hne : x₀ ≠ η.endpoint := fun h ↦ (CenteredGeodesic.mem_nontrivialSet_iff.1 hη)
        (CenteredGeodesic.ext (h.symm.trans (CenteredGeodesic.endpoint_trivial x₀).symm))
      have hof : CenteredGeodesic.ofEndpoint x₀ η.endpoint = η :=
        CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x₀ η.endpoint)
      rw [hdir.normDirSuperderiv_eq, EReal.abs_def, ← hof, hf_norm hne, abs_div, abs_abs,
        show |η.endpoint.val - x₀.val| = |x₀.val - η.endpoint.val| from abs_sub_comm _ _,
        div_self (abs_ne_zero.2 fun h ↦ hne (DeadEndPoint.ext (sub_eq_zero.1 h))),
        ENNReal.ofReal_one]
    · set y : DeadEndPoint := ⟨1 / 4, by norm_num⟩
      have hne : x₀ ≠ y := fun h ↦ by have := congrArg DeadEndPoint.val h; norm_num [x₀, y] at this
      have hy_nt : CenteredGeodesic.ofEndpoint x₀ y ∈ CenteredGeodesic.nontrivialSet x₀ := by
        rw [CenteredGeodesic.mem_nontrivialSet_iff]
        intro h
        have := congrArg (fun γ ↦ γ.endpoint.val) h
        norm_num [x₀, y] at this
      have hdir := hf_lip.isDirDiffAt_of_closedBall_subset (p := 2) (c := 2) (ρ := 1 / 8)
        (by norm_num) (subset_univ _) (CenteredGeodesic.ofEndpoint x₀ y)
      have h1 : (normDirSuperderiv (ofRealFn f) x₀ (CenteredGeodesic.ofEndpoint x₀ y)).abs = 1 := by
        rw [hdir.normDirSuperderiv_eq, EReal.abs_def, hf_norm hne]
        norm_num [x₀, y]
      rw [← h1, steepness_def]
      exact le_biSup (fun η ↦ (normDirSuperderiv (ofRealFn f) x₀ η).abs) hy_nt
  have hsreal : steepnessReal f x₀ = 1 := by
    rw [steepnessReal_def, hsteep_eq, ENNReal.toReal_one]
  refine ⟨DeadEndPoint.instCompactSpace, DeadEndPoint.instProperSpace, DeadEndPoint.instNontrivial,
    DeadEndPoint.instIsPUniformlyConvexMetricSpace, hx₀_gi, hf_lip, hsphere_ne, ?_, ?_, hsreal, ?_⟩
  · intro γ hγ
    rw [DeadEndPoint.mem_geodesicInterior_univ_iff, hγ_end γ hγ]
    norm_num
  · intro hsub
    have hmem := hsub (show (⟨1 / 4, by norm_num⟩ : DeadEndPoint) ∈ closedBall x₀ ρ by
      rw [mem_closedBall, DeadEndPoint.dist_eq]; norm_num [x₀, ρ])
    rw [DeadEndPoint.mem_geodesicInterior_univ_iff] at hmem
    norm_num at hmem
  · intro γ hγ
    have hval := hγ_end γ hγ
    have hne : x₀ ≠ γ.endpoint := fun h ↦ by
      have := congrArg DeadEndPoint.val h; norm_num [x₀, hval] at this
    have hof : CenteredGeodesic.ofEndpoint x₀ γ.endpoint = γ :=
      CenteredGeodesic.ext (CenteredGeodesic.endpoint_ofEndpoint x₀ γ.endpoint)
    have hnd : normDirDeriv (ofRealFn f) x₀ γ = -1 := by
      rw [← hof, hf_norm hne, hval]; norm_num [x₀]
    exact ⟨hnd, by linarith⟩

end Prop43Counterexample

end Papers.arxiv_2607_20677
