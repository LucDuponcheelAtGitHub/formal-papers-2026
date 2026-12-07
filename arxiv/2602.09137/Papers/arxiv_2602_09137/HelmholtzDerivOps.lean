module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09137.ParityOperatorAlgebra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Cross-Sectional Derivative and Weak `Δ⁻¹ ∂_y` Operators

Formalization of the bounded Sobolev derivative operator `h1ZeroDerivL : H₀¹ →L[ℂ] L²`, the
coercive weak variational inverse `helmholtzDerivInvH1` / `helmholtzDerivInvL` representing
`Δ_ξ⁻¹ ∂_y` (and matching `S_ξ⁻¹ ∂_y` on `H¹` inputs), and the Orr–Sommerfeld first-derivative
composition `osDeriv1L = ∂_y ∘ L_ξ⁻¹`, together with their odd wall-normal parity under
`crossReflectL`.

## Main declarations

* `h1ZeroDerivL`, `h1ZeroDerivL_coeFn`, `h1ZeroDerivL_norm`, `h1ZeroDerivL_reflect`.
* `helmholtzEnergyMap`, `helmholtzEnergyMap_coercive`, `helmholtzEnergyMap_inner`.
* `helmholtzDerivInvH1`, `helmholtzDerivInvH1_spec`, `helmholtzDerivInvH1_unique`,
  `helmholtzDerivInvH1_of_isInH1`, `helmholtzDerivInvL`, `helmholtzDerivInvL_coeFn`,
  `helmholtzDerivInvL_of_isInH1`, `helmholtzDerivInvH1_reflect`, `isOddOp_helmholtzDerivInvL`.
* `osDeriv1L`, `osDeriv1L_coeFn`, `isOddOp_osDeriv1L`.

## Source correspondence

* Appendix G (`\label{app.GalilTrEven}`, Eqs. `(G2)`–`(G4)`) and Section 3.1 of
  `arXiv:2602.09137v3`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

section BoundedDerivAndHelmholtzOps

/-- Isometric derivative map `∂_y : H₀¹(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`. -/
def h1ZeroDerivL :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
         toCrossSectionL2 (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
       map_add' := fun u v ↦ toCrossSectionL2_add_of_ae
         (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
         (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv)
         (TauCeti.isInL2Interval_iff.2 (u + v).2.isInH1Interval.memLp_deriv)
         (deriv_add_ae_of_isInH1 u.2.isInH1Interval v.2.isInH1Interval)
       map_smul' := fun c u ↦ toCrossSectionL2_smul_of_ae c
         (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)
         (TauCeti.isInL2Interval_iff.2 (c • u).2.isInH1Interval.memLp_deriv)
         (deriv_smul_ae_of_isInH1 u.2.isInH1Interval c) } :
      TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2)
    1 fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [toCrossSectionL2_norm_sq, TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]

/-- Almost-everywhere evaluation of `h1ZeroDerivL u` on `(-1, 1)`. -/
theorem h1ZeroDerivL_coeFn (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    (h1ZeroDerivL u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv u.1 :=
  toCrossSectionL2_coeFn (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv)

/-- `h1ZeroDerivL` is an isometry from `H₀¹(-1, 1; ℂ)` into `L²(-1, 1; ℂ)`. -/
theorem h1ZeroDerivL_norm (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ‖h1ZeroDerivL u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    show h1ZeroDerivL u = toCrossSectionL2
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv) from rfl,
    toCrossSectionL2_norm_sq, TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]

/-- `Π (∂_y u) = -∂_y (Π u)` for `u ∈ H₀¹(-1, 1; ℂ)`. -/
theorem h1ZeroDerivL_reflect (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    crossReflectL (h1ZeroDerivL u) = -h1ZeroDerivL (h1ZeroReflectL u) := by
  apply MeasureTheory.Lp.ext
  have hae := measurePreserving_neg_Ioo.quasiMeasurePreserving.ae (h1ZeroDerivL_coeFn u)
  filter_upwards [crossReflectL_coeFn (h1ZeroDerivL u), hae,
    MeasureTheory.Lp.coeFn_neg (h1ZeroDerivL (h1ZeroReflectL u)),
    h1ZeroDerivL_coeFn (h1ZeroReflectL u)] with y h1 h2 h3 h4
  rw [h1, reflectFun_apply, h2, h3, Pi.neg_apply, h4, h1ZeroReflectL_apply_val, deriv_reflectFun,
    neg_neg]

private lemma h1ZeroToCrossL2_norm_le (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ‖h1ZeroToCrossL2 u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have heq : ‖h1ZeroToCrossL2 u‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖u.1 y‖ ^ 2 := by
    rw [crossSectionL2_norm_sq]
    exact intervalIntegral_congr_ae_Ioo <| by
      filter_upwards [h1ZeroToCrossL2_coeFn u] with y hy; rw [hy]
  rw [heq, TauCeti.PDE.ChannelStokes.h1ZeroComplex_norm_sq_apply]
  exact TauCeti.PDE.ChannelStokes.integral_norm_sq_le_integral_deriv_sq_of_h1Zero u.2

/-- Energy embedding `u ↦ (∂_y u, ξ u)` into `L² × L²` representing `osEnergyInner ξ`. -/
def helmholtzEnergyMap (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ]
      WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2) :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ WithLp.toLp 2 (h1ZeroDerivL u, (ξ : ℂ) • h1ZeroToCrossL2 u)
       map_add' := fun u v ↦ by
         change WithLp.toLp 2 (h1ZeroDerivL (u + v), (ξ : ℂ) • h1ZeroToCrossL2 (u + v)) =
           WithLp.toLp 2 (h1ZeroDerivL u + h1ZeroDerivL v,
             (ξ : ℂ) • h1ZeroToCrossL2 u + (ξ : ℂ) • h1ZeroToCrossL2 v)
         congr 1
         refine Prod.ext (map_add h1ZeroDerivL u v) ?_
         dsimp only
         rw [map_add, smul_add]
       map_smul' := fun c u ↦ by
         change WithLp.toLp 2 (h1ZeroDerivL (c • u), (ξ : ℂ) • h1ZeroToCrossL2 (c • u)) =
           WithLp.toLp 2 (c • h1ZeroDerivL u, c • ((ξ : ℂ) • h1ZeroToCrossL2 u))
         congr 1
         refine Prod.ext (map_smul h1ZeroDerivL c u) ?_
         dsimp only
         rw [map_smul, smul_comm] } :
      TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ]
        WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
          TauCeti.PDE.ChannelStokes.CrossSectionL2))
    (Real.sqrt (1 + ξ ^ 2)) fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [h1ZeroDerivL_norm u, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hpoinc : ‖h1ZeroToCrossL2 u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h1ZeroToCrossL2_norm_le u) 2
      nlinarith [sq_nonneg ξ]

/-- Coercivity `‖u‖ ≤ ‖helmholtzEnergyMap ξ u‖` for `u ∈ H₀¹(-1, 1; ℂ)`. -/
lemma helmholtzEnergyMap_coercive (ξ : ℝ) (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ‖u‖ ≤ ‖helmholtzEnergyMap ξ u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [helmholtzEnergyMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.toLp_fst, WithLp.toLp_snd]
  rw [h1ZeroDerivL_norm u]
  exact le_add_of_le_of_nonneg le_rfl (sq_nonneg _)

/-- Inner product of `helmholtzEnergyMap ξ` equals `osEnergyInner ξ`. -/
lemma helmholtzEnergyMap_inner (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ⟪helmholtzEnergyMap ξ u, helmholtzEnergyMap ξ v⟫_ℂ = osEnergyInner ξ u v := by
  rw [WithLp.prod_inner_apply]
  dsimp only [helmholtzEnergyMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ⟪h1ZeroDerivL u, h1ZeroDerivL v⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, star (deriv u.1 y) * deriv v.1 y := by
    rw [crossSectionL2_inner_eq]
    exact intervalIntegral_congr_ae_Ioo <| by
      filter_upwards [h1ZeroDerivL_coeFn u, h1ZeroDerivL_coeFn v] with y hu hv; rw [hu, hv]
  have h2 : ⟪(ξ : ℂ) • h1ZeroToCrossL2 u, (ξ : ℂ) • h1ZeroToCrossL2 v⟫_ℂ =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 y) := by
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, crossSectionL2_inner_eq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [h1ZeroToCrossL2_coeFn u, h1ZeroToCrossL2_coeFn v] with y hu hv
    rw [hu, hv, Complex.star_def]; ring
  rw [h1, h2, osEnergyInner_def, ← intervalIntegral.integral_add]
  · exact (intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
      (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv))
  · exact (intervalIntegrable_mul_of_isInL2
      u.2.isInH1Interval.isInL2Interval.star v.2.isInH1Interval.isInL2Interval).const_mul _

/-- Bounded weak variational inverse `Δ_ξ⁻¹ ∂_y : L²(-1, 1; ℂ) →L[ℂ] H₀¹(-1, 1; ℂ)` solving
`osEnergyInner ξ u φ = ⟪f, h1ZeroDerivL φ⟫_ℂ` (`u'' - ξ² u = ∂_y f` weakly). -/
def helmholtzDerivInvH1 (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ Classical.choose (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
         (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))
       map_add' := fun f g ↦ by
         have hf := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
           (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))).1
         have hg := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
           (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ g).comp h1ZeroDerivL))).1
         have huniq := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
           (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ (f + g)).comp h1ZeroDerivL))).2
         refine (huniq _ fun v ↦ ?_).symm
         rw [map_add, inner_add_left, hf v, hg v]; simp
       map_smul' := fun c f ↦ by
         have hf := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
           (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))).1
         have huniq := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
           (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ (c • f)).comp h1ZeroDerivL))).2
         refine (huniq _ fun v ↦ ?_).symm
         rw [map_smul, inner_smul_left, hf v]; simp } :
      TauCeti.PDE.ChannelStokes.CrossSectionL2 →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex)
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set u := Classical.choose (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
        (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))
      have hu := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
        (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))).1 u
      have hu' : osEnergyInner ξ u u = ⟪f, h1ZeroDerivL u⟫_ℂ := by
        change ⟪helmholtzEnergyMap ξ u, helmholtzEnergyMap ξ u⟫_ℂ =
          ((innerSL ℂ f).comp h1ZeroDerivL) u at hu
        rw [helmholtzEnergyMap_inner] at hu
        simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hu
      have hle1 : ‖u‖ ^ 2 ≤ (⟪f, h1ZeroDerivL u⟫_ℂ).re := by
        rw [← congrArg Complex.re hu']; exact osEnergyInner_self_re_ge ξ u
      have hle2 : (⟪f, h1ZeroDerivL u⟫_ℂ).re ≤ ‖f‖ * ‖u‖ := by
        have h1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
          (norm_inner_le_norm f (h1ZeroDerivL u)))
        rwa [h1ZeroDerivL_norm] at h1
      rw [one_mul]; nlinarith [norm_nonneg u, norm_nonneg f]

/-- Variational specification of `helmholtzDerivInvH1 ξ f`. -/
theorem helmholtzDerivInvH1_spec (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (φ : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osEnergyInner ξ (helmholtzDerivInvH1 ξ f) φ = ⟪f, h1ZeroDerivL φ⟫_ℂ := by
  have hu := (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
    (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))).1 φ
  rw [helmholtzEnergyMap_inner] at hu
  exact hu

/-- Uniqueness of solutions to the weak `Δ_ξ⁻¹ ∂_y` variational problem in `H₀¹(-1, 1; ℂ)`. -/
theorem helmholtzDerivInvH1_unique (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    {u : TauCeti.PDE.ChannelStokes.H1ZeroComplex}
    (hu : ∀ φ : TauCeti.PDE.ChannelStokes.H1ZeroComplex,
      osEnergyInner ξ u φ = ⟪f, h1ZeroDerivL φ⟫_ℂ) :
    u = helmholtzDerivInvH1 ξ f :=
  (Classical.choose_spec (existsUnique_riesz_coercive (helmholtzEnergyMap ξ)
    (helmholtzEnergyMap_coercive ξ) ((innerSL ℂ f).comp h1ZeroDerivL))).2 u fun φ ↦ by
      rw [helmholtzEnergyMap_inner]; exact hu φ

/-- When `f` is represented on `(-1, 1)` by an `H¹(-1, 1; ℂ)` function `df`, the weak inverse
`helmholtzDerivInvH1 ξ f` coincides with `squireInvH1 ξ (toCrossSectionL2 (deriv df))`. -/
theorem helmholtzDerivInvH1_of_isInH1 (ξ : ℝ) {f : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    {df : ℝ → ℂ} (hdf : TauCeti.IsInH1Interval (-1) 1 df)
    (hfae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] df) :
    helmholtzDerivInvH1 ξ f =
      squireInvH1 ξ (toCrossSectionL2 (TauCeti.isInL2Interval_iff.2 hdf.memLp_deriv)) := by
  symm; refine helmholtzDerivInvH1_unique ξ f fun φ ↦ ?_
  set g := toCrossSectionL2 (TauCeti.isInL2Interval_iff.2 hdf.memLp_deriv)
  set u := squireInvH1 ξ g
  have hu2 := squireInvH1_isInH2 ξ g
  have h1 : osEnergyInner ξ u φ = -⟪g, h1ZeroToCrossL2 φ⟫_ℂ := by
    rw [crossSectionL2_inner_eq, osEnergyInner_def]
    have hae : (fun y ↦ star ((g : ℝ → ℂ) y) * (h1ZeroToCrossL2 φ : ℝ → ℂ) y) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ (star (deriv (deriv u.1) y) - (ξ : ℂ) ^ 2 * star (u.1 y)) * φ.1 y := by
      filter_upwards [squireInvH1_ae_eq ξ g, h1ZeroToCrossL2_coeFn φ] with y hy1 hy2
      rw [← hy1, hy2, star_sub, star_mul', Complex.star_def, map_pow, Complex.conj_ofReal]
    rw [intervalIntegral_congr_ae_Ioo hae]
    have hibp : ∫ y in (-1 : ℝ)..1, star (deriv (deriv u.1) y) * φ.1 y =
        -∫ y in (-1 : ℝ)..1, star (deriv u.1 y) * deriv φ.1 y := by
      have h := congrArg star (TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero hu2 φ.2)
      rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at h
      simpa [star_mul', star_star] using h
    have i1 := intervalIntegrable_mul_of_isInL2 hu2.isInL2Interval_deriv2.star
      φ.2.isInH1Interval.isInL2Interval
    have i2 := (intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval.star
      φ.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    have hsplit : (fun y ↦ (star (deriv (deriv u.1) y) - (ξ : ℂ) ^ 2 * star (u.1 y)) * φ.1 y) =
        fun y ↦ star (deriv (deriv u.1) y) * φ.1 y - (ξ : ℂ) ^ 2 * (star (u.1 y) * φ.1 y) :=
      funext fun _ ↦ by ring
    have i_d := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
      (TauCeti.isInL2Interval_iff.2 φ.2.isInH1Interval.memLp_deriv)
    rw [hsplit, intervalIntegral.integral_sub i1 i2, hibp, intervalIntegral.integral_add i_d i2]
    ring
  have h2 : -⟪g, h1ZeroToCrossL2 φ⟫_ℂ = ⟪f, h1ZeroDerivL φ⟫_ℂ := by
    have hibp := congrArg star (TauCeti.integral_deriv_mul_star_of_h1Zero
      neg_one_le_one_channel hdf φ.2)
    rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at hibp
    have hL : ⟪g, h1ZeroToCrossL2 φ⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (deriv df y) * φ.1 y := by
      rw [crossSectionL2_inner_eq]
      exact intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [toCrossSectionL2_coeFn (TauCeti.isInL2Interval_iff.2 hdf.memLp_deriv),
          h1ZeroToCrossL2_coeFn φ] with y hy1 hy2; rw [hy1, hy2]
    have hR : ⟪f, h1ZeroDerivL φ⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (df y) * deriv φ.1 y := by
      rw [crossSectionL2_inner_eq]
      exact intervalIntegral_congr_ae_Ioo <| by
        filter_upwards [hfae, h1ZeroDerivL_coeFn φ] with y hy1 hy2; rw [hy1, hy2]
    have hL' : ∫ y in (-1 : ℝ)..1, star (deriv df y * star (φ.1 y)) =
        ∫ y in (-1 : ℝ)..1, star (deriv df y) * φ.1 y :=
      intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star]
    have hR' : ∫ y in (-1 : ℝ)..1, star (df y * star (deriv φ.1 y)) =
        ∫ y in (-1 : ℝ)..1, star (df y) * deriv φ.1 y :=
      intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star]
    rw [hL', hR'] at hibp; rw [hL, hR, hibp, neg_neg]
  exact h1.trans h2

/-- Bounded `L²` operator `Δ_ξ⁻¹ ∂_y : L²(-1, 1; ℂ) →L[ℂ] L²(-1, 1; ℂ)`. -/
def helmholtzDerivInvL (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  h1ZeroToCrossL2.comp (helmholtzDerivInvH1 ξ)

@[simp, grind =]
theorem helmholtzDerivInvL_apply (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    helmholtzDerivInvL ξ f = h1ZeroToCrossL2 (helmholtzDerivInvH1 ξ f) := rfl

/-- Almost-everywhere evaluation of `helmholtzDerivInvL ξ f` on `(-1, 1)`. -/
theorem helmholtzDerivInvL_coeFn (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (helmholtzDerivInvL ξ f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      (helmholtzDerivInvH1 ξ f).1 :=
  h1ZeroToCrossL2_coeFn (helmholtzDerivInvH1 ξ f)

/-- On `H¹(-1, 1; ℂ)` inputs, `helmholtzDerivInvL ξ f` matches `squireInv ξ (∂_y f)`. -/
theorem helmholtzDerivInvL_of_isInH1 (ξ : ℝ) {f : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    {df : ℝ → ℂ} (hdf : TauCeti.IsInH1Interval (-1) 1 df)
    (hfae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] df) :
    helmholtzDerivInvL ξ f =
      squireInv ξ (toCrossSectionL2 (TauCeti.isInL2Interval_iff.2 hdf.memLp_deriv)) :=
  congrArg h1ZeroToCrossL2 (helmholtzDerivInvH1_of_isInH1 ξ hdf hfae)

private lemma osEnergyInner_neg_left (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osEnergyInner ξ (-u) v = -osEnergyInner ξ u v := by
  have h1 := helmholtzEnergyMap_inner ξ (-u) v
  have h2 := helmholtzEnergyMap_inner ξ u v
  rw [map_neg, inner_neg_left] at h1; rw [← h1, ← h2]

/-- Reflection symmetry of the Orr–Sommerfeld energy inner product `⟨Π u, v⟩_{OS} = ⟨u, Π v⟩_{OS}`.
-/
theorem osEnergyInner_reflect (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osEnergyInner ξ (h1ZeroReflectL u) v = osEnergyInner ξ u (h1ZeroReflectL v) := by
  rw [osEnergyInner_def, osEnergyInner_def]
  have hlhs : ∫ y in (-1 : ℝ)..1, (star (deriv (h1ZeroReflectL u).1 y) * deriv v.1 y +
      (ξ : ℂ) ^ 2 * (star ((h1ZeroReflectL u).1 y) * v.1 y)) =
      ∫ y in (-1 : ℝ)..1, (star (-deriv u.1 (-y)) * deriv v.1 y +
        (ξ : ℂ) ^ 2 * (star (u.1 (-y)) * v.1 y)) :=
    intervalIntegral_congr_Ioo fun y _ ↦ by
      rw [h1ZeroReflectL_apply_val, deriv_reflectFun, reflectFun_apply]
  have hrhs : ∫ y in (-1 : ℝ)..1, (star (deriv u.1 y) * deriv (h1ZeroReflectL v).1 y +
      (ξ : ℂ) ^ 2 * (star (u.1 y) * (h1ZeroReflectL v).1 y)) =
      ∫ y in (-1 : ℝ)..1, (star (deriv u.1 y) * (-deriv v.1 (-y)) +
        (ξ : ℂ) ^ 2 * (star (u.1 y) * v.1 (-y))) :=
    intervalIntegral_congr_Ioo fun y _ ↦ by
      rw [h1ZeroReflectL_apply_val, deriv_reflectFun, reflectFun_apply]
  rw [hlhs, hrhs]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun s ↦ star (-deriv u.1 (-s)) * deriv v.1 s +
      (ξ : ℂ) ^ 2 * (star (u.1 (-s)) * v.1 s)) (a := -1) (b := 1)
  simp only [neg_neg] at hcomp; rw [← hcomp]
  exact intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_neg, neg_mul, mul_neg]

/-- Anti-commutation `helmholtzDerivInvH1 ξ (Π f) = -Π (helmholtzDerivInvH1 ξ f)`. -/
theorem helmholtzDerivInvH1_reflect (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    helmholtzDerivInvH1 ξ (crossReflectL f) = -h1ZeroReflectL (helmholtzDerivInvH1 ξ f) := by
  symm; refine helmholtzDerivInvH1_unique ξ (crossReflectL f) fun φ ↦ ?_
  rw [osEnergyInner_neg_left, osEnergyInner_reflect, helmholtzDerivInvH1_spec, ← inner_neg_right,
    ← h1ZeroDerivL_reflect, crossReflectL_inner]

/-- `Δ_ξ⁻¹ ∂_y` is an odd operator with respect to `crossReflectL`. -/
theorem isOddOp_helmholtzDerivInvL (ξ : ℝ) :
    IsOddOp crossReflectL (helmholtzDerivInvL ξ) := by
  rw [isOddOp_iff_apply]; intro f
  rw [helmholtzDerivInvL_apply, helmholtzDerivInvH1_reflect, map_neg, ← h1ZeroToCrossL2_reflect]
  rfl

/-- Bounded first-derivative Orr–Sommerfeld composition `∂_y ∘ L_ξ⁻¹ : L² →L[ℂ] L²`. -/
def osDeriv1L (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  h1ZeroDerivL.comp (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL.comp (osInvH2 ξ))

@[simp, grind =]
theorem osDeriv1L_apply (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    osDeriv1L ξ f = h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (osInvH2 ξ f)) := rfl

/-- Almost-everywhere evaluation of `osDeriv1L ξ f` on `(-1, 1)`. -/
theorem osDeriv1L_coeFn (ξ : ℝ) (f : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (osDeriv1L ξ f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      deriv (osInvH2 ξ f).1 :=
  h1ZeroDerivL_coeFn (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (osInvH2 ξ f))

/-- `∂_y ∘ L_ξ⁻¹` is an odd operator with respect to `crossReflectL`. -/
theorem isOddOp_osDeriv1L (ξ : ℝ) : IsOddOp crossReflectL (osDeriv1L ξ) := by
  rw [isOddOp_iff_apply]; intro f
  rw [osDeriv1L_apply, ← osInvH2_reflect]
  have href : TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (h2ZeroReflectL (osInvH2 ξ f)) =
      h1ZeroReflectL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (osInvH2 ξ f)) := rfl
  rw [href]
  exact neg_eq_iff_eq_neg.1
    (h1ZeroDerivL_reflect (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (osInvH2 ξ f))).symm

end BoundedDerivAndHelmholtzOps

end Papers.arxiv_2602_09137

end
