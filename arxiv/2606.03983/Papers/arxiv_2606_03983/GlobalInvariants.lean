module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03983.Prerequisites.Geometry.DifferentialGeometry.GeneralizedRicciSoliton
public import Papers.arxiv_2606_03983.Asymptotics
public import Papers.arxiv_2606_03983.Completeness
public import Papers.arxiv_2606_03983.CylindricalCurvature
public import Papers.arxiv_2606_03983.GlobalSolitonBridge
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

/-!
# Manifold-Level Asymptotic Invariants (`Corollary 1.2`) and Non-Isometry (`Remark 5.3`)

This module formalizes the manifold-level asymptotic geometry and pairwise non-isometry results of
Miguel Pino Carmona, *Cylindrical generalized Ricci solitons in three dimensions*
(`arXiv:2606.03983`):

1. **Manifold-level asymptotics (`Corollary 1.2` / `\label{cor:cuspend}`)**:
   `soliton_threeFormNormSq_cylToCart` and `corollary_asymptotics_global` establish on
   `SolitonManifold hk hC` both the `C = 0` power-law regime (`orbitVol * t → 8π / k²`,
   `|H|_g² * t⁴ → 16 / k²`, `s^g * t² → -4`) and the `C > 0` exponential convergence of the
   Riemannian metric to the flat cylinder `dt² + φ_∞² dθ² + ψ_∞² dz²`, orbit volume stabilization
   to `4π √C / (C + k²)`, `O(e^{-√C t})` curvature decay, and `O(e^{-2√C t})` flux decay.
2. **Pairwise non-isometry (`Remark 5.3` / `\label{rem:nonisometric}`)**:
   `cylScalarCurvature_explicit_lt_atZero`, `zTranslationIso`, and `solitonManifold_nonisometric`
   prove that any smooth Riemannian isometry between `SolitonManifold hk₁ hC₁` and
   `SolitonManifold hk₂ hC₂` forces `(k₁, C₁) = (k₂, C₂)`.
-/

public section

open Asymptotics Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2606_03983

local notation "R3" => ℝ × ℝ × ℝ
local notation "J3" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance instT2SpaceWithMetricR3Inv
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)} :
    T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

private lemma cdInfInv {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) : ContDiff ℝ ∞ g :=
  hg.of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)

private lemma offAxis_cylRad_pos' {p : R3} (hp : (p.1, p.2.1) ≠ (0, 0)) : 0 < cylRad p :=
  lt_of_le_of_ne (cylRad_nonneg _) fun h0 ↦ hp <| by
    have hsq := (cylRad_sq p).symm; rw [← h0, zero_pow two_ne_zero] at hsq
    exact Prod.ext (by nlinarith) (by nlinarith)

private lemma eq_cylToCart_of_offAxis' {p : R3} (hp : (p.1, p.2.1) ≠ (0, 0)) :
    ∃ (t : ℝ) (_ : 0 < t) (θ : ℝ), p = cylToCart (t, θ, p.2.2) := by
  let t := cylRad p; let w : ℂ := ⟨p.1, p.2.1⟩
  have hnorm : ‖w‖ = t := by
    dsimp only [t, w]
    rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq (cylRad_nonneg _), cylRad_sq]
    simp [sq]
  refine ⟨t, offAxis_cylRad_pos' hp, Complex.arg w, ?_⟩
  rw [cylToCart_apply]
  simp only [← hnorm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]; rfl

private lemma soliton_inner_cylToCart {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (t θ z : ℝ) (u v : R3) :
    let g := solitonCartMetric hk hC
    let push := mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) (t, θ, z)
    @inner ℝ (TangentSpace J3 (TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, z)))) _
        (push u) (push v) =
      u.1 * v.1 + explicitPhi k C t ^ 2 * u.2.1 * v.2.1 +
        explicitPsi k C t ^ 2 * u.2.2 * v.2.2 := by
  intro g push
  let p := TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, z))
  have hof : ∀ w : TangentSpace J3 (t, θ, z),
      mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (push w) =
      mfderiv J3 J3 cylToCart (t, θ, z) w := fun w ↦ by
    have h := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (I := J3) (g := g)
      (cylToCart (t, θ, z))).comp (t, θ, z)
      (contMDiff_cylToCart.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply, show push = mfderiv J3 J3
      (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) (t, θ, z) from rfl, h.mfderiv]; rfl
  let u' : TangentSpace J3 (t, θ, z) := u
  let v' : TangentSpace J3 (t, θ, z) := v
  rw [TauCeti.WithMetric.inner_def]
  change g.inner p.ofWithMetric
    (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (push u'))
    (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (push v')) = _
  rw [hof u', hof v', TauCeti.WithMetric.ofWithMetric_toWithMetric]
  exact cartCylMetric_pullback_cylToCart (explicitPhi k C) (explicitPsi k C)
    (cdInfInv (contDiff_explicitPhi hC k)) (cdInfInv (contDiff_explicitPsi hC k))
    (axisMetricSmoothCond_explicit hk hC) (t, θ, z) u v

private lemma isBigO_phiPos_sq_sub_phiInf_sq {k C : ℝ} (hC : 0 < C) :
    (fun t ↦ phiPos k C t ^ 2 - phiInf k C ^ 2) =O[atTop]
      fun t ↦ Real.exp (-Real.sqrt C * t) := by
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hinf_nn : 0 ≤ phiInf k C := by rw [phiInf_def]; positivity
  have hsum_nn : 0 ≤ 2 / Real.sqrt C + phiInf k C := by positivity
  have hbd : ∀ t ≥ 0, |phiPos k C t + phiInf k C| ≤ 2 / Real.sqrt C + phiInf k C := by
    intro t ht
    have htanh_nn : 0 ≤ Real.tanh (Real.sqrt C * t / 2) := Real.tanh_nonneg (by positivity)
    have htanh_le : Real.tanh (Real.sqrt C * t / 2) ≤ 1 := (Real.tanh_lt_one _).le
    have hterm_nn : 0 ≤ (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2 := by positivity
    have hden_ge : 1 ≤ Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith)
    have hphi_nn : 0 ≤ phiPos k C t := by
      rw [phiPos_apply]; exact mul_nonneg (by positivity) (div_nonneg htanh_nn (by linarith))
    have hphi_le : phiPos k C t ≤ 2 / Real.sqrt C := by
      rw [phiPos_apply]
      calc (2 / Real.sqrt C) * (Real.tanh (Real.sqrt C * t / 2) /
            Real.sqrt (1 + (k ^ 2 / C) * Real.tanh (Real.sqrt C * t / 2) ^ 2))
          ≤ (2 / Real.sqrt C) * (Real.tanh (Real.sqrt C * t / 2) / 1) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left htanh_nn zero_lt_one hden_ge)
              (by positivity)
        _ ≤ 2 / Real.sqrt C := by
          rw [div_one]; exact mul_le_of_le_one_right (by positivity) htanh_le
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨M, hM⟩ := isBigO_iff.mp (isBigO_phiPos_sub_phiInf k hC)
  rw [isBigO_iff]
  refine ⟨(2 / Real.sqrt C + phiInf k C) * max M 0, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hM] with t ht hMt
  rw [Real.norm_eq_abs, show phiPos k C t ^ 2 - phiInf k C ^ 2 =
      (phiPos k C t + phiInf k C) * (phiPos k C t - phiInf k C) by ring, abs_mul]
  have h1 := mul_le_mul (hbd t ht) (hMt.trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
    (norm_nonneg _))) (norm_nonneg _) hsum_nn
  simpa only [Real.norm_eq_abs, mul_assoc] using h1

private lemma isBigO_psiPos_sq_sub_psiInf_sq {k C : ℝ} (hC : 0 < C) :
    (fun t ↦ psiPos k C t ^ 2 - psiInf k C ^ 2) =O[atTop]
      fun t ↦ Real.exp (-Real.sqrt C * t) := by
  have hinf_nn : 0 ≤ psiInf k C := by rw [psiInf_def]; positivity
  have hsum_nn : 0 ≤ 1 + psiInf k C := by linarith
  have hbd : ∀ t ≥ 0, |psiPos k C t + psiInf k C| ≤ 1 + psiInf k C := by
    intro t _
    have hpsi_nn : 0 ≤ psiPos k C t := by
      simpa [explicitPsi_of_ne_zero hC.ne'] using (explicitPsi_pos hC.le k t).le
    have hpsi_le : psiPos k C t ≤ 1 := by
      simpa [explicitPsi_of_ne_zero hC.ne'] using explicitPsi_le_one hC.le k t
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨M, hM⟩ := isBigO_iff.mp (isBigO_psiPos_sub_psiInf k hC)
  rw [isBigO_iff]
  refine ⟨(1 + psiInf k C) * max M 0, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hM] with t ht hMt
  rw [Real.norm_eq_abs, show psiPos k C t ^ 2 - psiInf k C ^ 2 =
      (psiPos k C t + psiInf k C) * (psiPos k C t - psiInf k C) by ring, abs_mul]
  have h1 := mul_le_mul (hbd t ht) (hMt.trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
    (norm_nonneg _))) (norm_nonneg _) hsum_nn
  simpa only [Real.norm_eq_abs, mul_assoc] using h1

/-! ### Part 1: Manifold-Level `Corollary 1.2` (`corollary_asymptotics_global`) -/

/-- Off-axis squared norm `|H|_g^2` on `SolitonManifold hk hC` equals
`fluxNormSq k (explicitF k C) t` (`Corollary 1.2`). -/
theorem soliton_threeFormNormSq_cylToCart {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    Manifold.threeFormNormSq J3 (solitonThreeForm hk hC)
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z))) =
      fluxNormSq k (explicitF k C) t := by
  have hcontH : ContDiff ℝ ∞
      (fun s ↦ k * Real.exp (explicitF k C s) * explicitPhi k C s * explicitPsi k C s) :=
    ((contDiff_const.mul (Real.contDiff_exp.comp (cdInfInv (contDiff_explicitF hk hC)))).mul
      (cdInfInv (contDiff_explicitPhi hC k))).mul (cdInfInv (contDiff_explicitPsi hC k))
  have h3 : AxisThreeFormSmoothCond
      (fun s ↦ k * Real.exp (explicitF k C s) * explicitPhi k C s * explicitPsi k C s) :=
    ⟨fun s ↦ by simp only [explicitF_neg, explicitPhi_neg, explicitPsi_neg]; ring,
      by simp [explicitPhi_at_zero]⟩
  have h_eq := cartCyl_threeFormNormSq_cylToCart (cdInfInv (contDiff_explicitPhi hC k))
    (cdInfInv (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) _ hcontH h3 ht θ z
  rw [solitonThreeForm_def hk hC hcontH h3]
  refine h_eq.trans ?_
  rw [fluxNormSq_def, two_mul, Real.exp_add]
  field_simp [(explicitPhi_pos hC ht k).ne', (explicitPsi_pos hC k t).ne']

private lemma abs_riemannianVolumeForm_eq_of_preconnected {M : Type*} [TopologicalSpace M]
    [ChartedSpace R3 M] [IsManifold J3 ∞ M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J3 x)]
    (o₁ o₂ : TauCeti.Manifold.Orientation J3 M (Fin 3)) (x : M) (v : Fin 3 → TangentSpace J3 x) :
    |riemannianVolumeForm o₁ x v| = |riemannianVolumeForm o₂ x v| := by
  rcases o₁.eq_or_eq_neg o₂ with rfl | rfl
  · rfl
  · simp [riemannianVolumeForm_apply]

/-- **Global Corollary 1.2**: manifold-level asymptotics of
metric components, `scalarCurvature`, `sectionalCurvature`, `threeFormNormSq`, and orbit-slice area
`2π |vol(∂_t, ∂_θ, ∂_z)|` along radial rays `cylToCart (t, θ, z)` on `SolitonManifold hk hC`. -/
theorem corollary_asymptotics_global {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (θ z : ℝ) :
    let pt : ℝ → SolitonManifold hk hC :=
      fun t ↦ TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z))
    let push : (t : ℝ) → R3 → TangentSpace J3 (pt t) := fun t v ↦
      mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘ cylToCart)
        (t, θ, z) v
    let orbitVol : ℝ → ℝ := fun t ↦
      2 * Real.pi * |riemannianVolumeForm (solitonOrientation hk hC) (pt t)
        (fun i ↦ push t ((![(1, 0, 0), (0, 1, 0), (0, 0, 1)] : Fin 3 → R3) i))|
    (C = 0 →
      Tendsto (fun t ↦ orbitVol t * t) atTop (𝓝 (8 * Real.pi / k ^ 2)) ∧
      Tendsto (fun t ↦ Manifold.threeFormNormSq J3 (solitonThreeForm hk hC) (pt t) * t ^ 4)
        atTop (𝓝 (16 / k ^ 2)) ∧
      Tendsto (fun t ↦ (leviCivitaConnection J3 (SolitonManifold hk hC)).scalarCurvature (pt t) *
        t ^ 2) atTop (𝓝 (-4))) ∧
    (0 < C →
      (∀ t : ℝ,
        inner ℝ (push t (1, 0, 0)) (push t (1, 0, 0)) = 1 ∧
        inner ℝ (push t (1, 0, 0)) (push t (0, 1, 0)) = 0 ∧
        inner ℝ (push t (1, 0, 0)) (push t (0, 0, 1)) = 0 ∧
        inner ℝ (push t (0, 1, 0)) (push t (0, 0, 1)) = 0) ∧
      ((fun t ↦ inner ℝ (push t (0, 1, 0)) (push t (0, 1, 0)) - phiInf k C ^ 2)
        =O[atTop] fun t ↦ Real.exp (-Real.sqrt C * t)) ∧
      ((fun t ↦ inner ℝ (push t (0, 0, 1)) (push t (0, 0, 1)) - psiInf k C ^ 2)
        =O[atTop] fun t ↦ Real.exp (-Real.sqrt C * t)) ∧
      Tendsto orbitVol atTop (𝓝 (orbitSliceAreaInf k C)) ∧
      ((fun t ↦ (leviCivitaConnection J3 (SolitonManifold hk hC)).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J3) (pt t)
          (push t (1, 0, 0)) (push t (0, 1, 0))) =O[atTop] fun t ↦ Real.exp (-Real.sqrt C * t)) ∧
      ((fun t ↦ (leviCivitaConnection J3 (SolitonManifold hk hC)).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J3) (pt t)
          (push t (1, 0, 0)) (push t (0, 0, 1))) =O[atTop] fun t ↦ Real.exp (-Real.sqrt C * t)) ∧
      ((fun t ↦ (leviCivitaConnection J3 (SolitonManifold hk hC)).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection J3) (pt t)
          (push t (0, 1, 0)) (push t (0, 0, 1))) =O[atTop] fun t ↦ Real.exp (-Real.sqrt C * t)) ∧
      ((fun t ↦ (leviCivitaConnection J3 (SolitonManifold hk hC)).scalarCurvature (pt t))
        =O[atTop] fun t ↦ Real.exp (-Real.sqrt C * t)) ∧
      ((fun t ↦ Manifold.threeFormNormSq J3 (solitonThreeForm hk hC) (pt t))
        =O[atTop] fun t ↦ Real.exp (-2 * Real.sqrt C * t))) := by
  intro pt push orbitVol
  have horb : ∀ {t : ℝ}, 0 < t →
      orbitVol t = orbitSliceArea (explicitPhi k C) (explicitPsi k C) t := fun {t} ht ↦ by
    dsimp only [orbitVol, pt, push]
    have hvol := riemannianVolumeForm_cartCyl_cylToCart_basis (cdInfInv (contDiff_explicitPhi hC k))
      (cdInfInv (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) ht θ z
    simp only [NormedSpace.fromTangentSpace_symm_apply] at hvol
    let o' : TauCeti.Manifold.Orientation J3 (SolitonManifold hk hC) (Fin 3) :=
      cartCylOrientation (cdInfInv (contDiff_explicitPhi hC k))
        (cdInfInv (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC)
    have hvol' : riemannianVolumeForm o'
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z)))
        (fun i ↦ mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) ∘
          cylToCart) (t, θ, z) ((![(1, 0, 0), (0, 1, 0), (0, 0, 1)] : Fin 3 → R3) i)) =
        explicitPhi k C t * explicitPsi k C t := hvol
    have hpre : PreconnectedSpace (SolitonManifold hk hC) :=
      ⟨by
        rw [← (TauCeti.WithMetric.homeomorph
          (I := J3) (solitonCartMetric hk hC)).symm.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image _
          (TauCeti.WithMetric.homeomorph
            (I := J3) (solitonCartMetric hk hC)).symm.continuous.continuousOn⟩
    rw [abs_riemannianVolumeForm_eq_of_preconnected (solitonOrientation hk hC) o', hvol',
      abs_of_pos (mul_pos (explicitPhi_pos hC ht k) (explicitPsi_pos hC k t)), orbitSliceArea_def]
    ring
  refine ⟨fun hC0 ↦ ?_, fun hCpos ↦ ?_⟩
  · subst hC0
    have hφ0 := funext (explicitPhi_zero_C k); have hψ0 := funext (explicitPsi_zero_C k)
    have hf0 := funext (explicitF_zero_C k)
    refine ⟨(tendsto_orbitSliceArea_phiZero_mul_atTop hk).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [horb ht, hφ0, hψ0]),
      (tendsto_fluxNormSq_fZero_mul_atTop hk).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [soliton_threeFormNormSq_cylToCart hk le_rfl ht θ z, hf0]),
      (tendsto_cylScalarCurvature_phiZero_mul_atTop hk).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [soliton_scalarCurvature_cylToCart hk le_rfl ht θ z, hφ0, hψ0])⟩
  · have hφp := funext (explicitPhi_of_ne_zero hCpos.ne' k)
    have hψp := funext (explicitPsi_of_ne_zero hCpos.ne' k)
    have hfp := funext (explicitF_of_ne_zero hCpos.ne' k)
    refine ⟨fun t ↦ ?_, ?_, ?_,
      (tendsto_orbitSliceArea_pos_C_atTop k hCpos).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [horb ht, hφp, hψp]),
      (isBigO_secCurvTTheta_phiPos k hCpos).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [← hφp, ← soliton_sectionalCurvature_t_theta hk hC ht θ z]) EventuallyEq.rfl,
      (isBigO_secCurvTZ_psiPos k hCpos).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [← hψp, ← soliton_sectionalCurvature_t_z hk hC ht θ z]) EventuallyEq.rfl,
      (isBigO_secCurvThetaZ_phiPos_psiPos k hCpos).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [← hφp, ← hψp, ← soliton_sectionalCurvature_theta_z hk hC ht θ z]) EventuallyEq.rfl,
      (isBigO_cylScalarCurvature_phiPos_psiPos k hCpos).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [← hφp, ← hψp, ← soliton_scalarCurvature_cylToCart hk hC ht θ z]) EventuallyEq.rfl,
      (isBigO_fluxNormSq_fPos hk hCpos).congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [← hfp, ← soliton_threeFormNormSq_cylToCart hk hC ht θ z]) EventuallyEq.rfl⟩
    · simp only [pt, push, soliton_inner_cylToCart hk hC t θ z]
      norm_num
    · refine (isBigO_phiPos_sq_sub_phiInf_sq (k := k) hCpos).congr'
        (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      simp only [pt, push, soliton_inner_cylToCart hk hC t θ z, explicitPhi_of_ne_zero hCpos.ne']
      ring
    · refine (isBigO_psiPos_sq_sub_psiInf_sq (k := k) hCpos).congr'
        (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      simp only [pt, push, soliton_inner_cylToCart hk hC t θ z, explicitPsi_of_ne_zero hCpos.ne']
      ring

/-! ### Part 2: Manifold-Level Pairwise Non-Isometry (`Remark 5.3`) -/

private lemma cylScalarCurvature_posC_formula {k C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    let w := Real.tanh (Real.sqrt C * t / 2); let a := k ^ 2 / C
    cylScalarCurvature (phiPos k C) (psiPos k C) t =
      (C / 2) * (1 - w ^ 2) * (2 + 5 * a - a * (5 + 2 * a) * w ^ 2) / (1 + a * w ^ 2) ^ 2 := by
  obtain ⟨e1, e2, e3⟩ := sectionalCurvatures_pos_C_exact hC k ht
  rw [cylScalarCurvature_def, e1, e2, e3]
  have hden : (1 + k ^ 2 / C * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hC.ne', hden]; ring

/-- **Strict off-axis scalar curvature bound (`Remark 5.3`)**: for every `k > 0`, `C ≥ 0`, and
`t > 0`, `cylScalarCurvature (explicitPhi k C) (explicitPsi k C) t < scalarCurvatureAtZero k C`. -/
theorem cylScalarCurvature_explicit_lt_atZero {k C t : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (ht : 0 < t) :
    cylScalarCurvature (explicitPhi k C) (explicitPsi k C) t < scalarCurvatureAtZero k C := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · rw [funext (explicitPhi_zero_C k), funext (explicitPsi_zero_C k),
      cylScalarCurvature_phiZero_psiZero k ht.ne', cylScalarCurvatureZeroExt_def,
      scalarCurvatureAtZero_def]
    set u := k * t / 2; have hu : 0 < u := by positivity
    have hden : 0 < (1 + u ^ 2) ^ 2 := by positivity
    have hdiff : (0 + (5 / 2) * k ^ 2) - (k ^ 2 / 2) * (5 - 2 * u ^ 2) / (1 + u ^ 2) ^ 2 =
        (k ^ 2 / 2) * (12 * u ^ 2 + 5 * u ^ 4) / (1 + u ^ 2) ^ 2 := by field_simp [hden.ne']; ring
    have hpos : 0 < (k ^ 2 / 2) * (12 * u ^ 2 + 5 * u ^ 4) / (1 + u ^ 2) ^ 2 := by positivity
    linarith
  · rw [funext (explicitPhi_of_ne_zero hCpos.ne' k), funext (explicitPsi_of_ne_zero hCpos.ne' k),
      cylScalarCurvature_posC_formula hCpos ht, scalarCurvatureAtZero_def]
    set w := Real.tanh (Real.sqrt C * t / 2); set a := k ^ 2 / C
    have hw_pos : 0 < w := by rw [← Real.tanh_zero]; exact Real.tanh_strictMono (by positivity)
    have hw_lt : w < 1 := Real.tanh_lt_one _
    have ha_pos : 0 < a := by positivity
    have hk2 : k ^ 2 = C * a := by dsimp only [a]; field_simp [hCpos.ne']
    have hden : 0 < (1 + a * w ^ 2) ^ 2 := by positivity
    have hdiff : (C + (5 / 2) * k ^ 2) -
        (C / 2) * (1 - w ^ 2) * (2 + 5 * a - a * (5 + 2 * a) * w ^ 2) / (1 + a * w ^ 2) ^ 2 =
        (C / 2) * (2 * w ^ 2 + 9 * a * w ^ 2 + 5 * a * w ^ 2 * (1 - w ^ 2) +
          12 * a ^ 2 * w ^ 2 + 5 * a ^ 3 * w ^ 4) / (1 + a * w ^ 2) ^ 2 := by
      rw [hk2]; field_simp [hden.ne']; ring
    have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
    have hpos : 0 < (C / 2) * (2 * w ^ 2 + 9 * a * w ^ 2 + 5 * a * w ^ 2 * (1 - w ^ 2) +
        12 * a ^ 2 * w ^ 2 + 5 * a ^ 3 * w ^ 4) / (1 + a * w ^ 2) ^ 2 := by positivity
    linarith

private lemma soliton_scalarCurvature_le_and_eq_iff {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (q : SolitonManifold hk hC) :
    (leviCivitaConnection J3 (SolitonManifold hk hC)).scalarCurvature q ≤
        scalarCurvatureAtZero k C ∧
      ((leviCivitaConnection J3 (SolitonManifold hk hC)).scalarCurvature q =
          scalarCurvatureAtZero k C ↔ q.ofWithMetric.1 = 0 ∧ q.ofWithMetric.2.1 = 0) := by
  by_cases hxy : (q.ofWithMetric.1, q.ofWithMetric.2.1) = (0, 0)
  · have hx : q.ofWithMetric.1 = 0 := (Prod.ext_iff.mp hxy).1
    have hy : q.ofWithMetric.2.1 = 0 := (Prod.ext_iff.mp hxy).2
    have hq : q = TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC)
        (0, 0, q.ofWithMetric.2.2) := TauCeti.WithMetric.ofWithMetric_injective (by
      rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]; ext <;> [exact hx; exact hy; rfl])
    have hq_sc : (leviCivitaConnection J3 (SolitonManifold hk hC)).scalarCurvature q =
        scalarCurvatureAtZero k C := by
      rw [hq, soliton_scalarCurvature_zAxis hk hC]
    rw [hq_sc]
    exact ⟨le_rfl, ⟨fun _ ↦ ⟨hx, hy⟩, fun _ ↦ rfl⟩⟩
  · have hq : q = TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC)
        (q.ofWithMetric.1, q.ofWithMetric.2.1, q.ofWithMetric.2.2) :=
      TauCeti.WithMetric.ofWithMetric_injective rfl
    have hlt : (leviCivitaConnection J3 (SolitonManifold hk hC)).scalarCurvature q <
        scalarCurvatureAtZero k C := by
      rw [hq, soliton_scalarCurvature_eq_of_ne_zero hk hC hxy]
      exact cylScalarCurvature_explicit_lt_atZero hk hC (offAxis_cylRad_pos' hxy)
    exact ⟨hlt.le, ⟨fun h ↦ absurd h hlt.ne, fun ⟨hx, hy⟩ ↦ absurd (Prod.ext hx hy) hxy⟩⟩

private lemma solitonCartMetric_zTranslation_inner {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (z₀ : ℝ)
    (p v w : R3) :
    (solitonCartMetric hk hC).inner (p.1, p.2.1, p.2.2 - z₀) v w =
      (solitonCartMetric hk hC).inner p v w := by
  let ex := exists_axisMetric_factors (cdInfInv (contDiff_explicitPhi hC k))
    (cdInfInv (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC)
  have hi (q : R3) : (solitonCartMetric hk hC).inner q v w =
      cartCylBilin ex.choose ex.choose_spec.choose q v w := by
    let v' : TangentSpace J3 q := (tangentSpaceCastModel J3 q).symm v
    let w' : TangentSpace J3 q := (tangentSpaceCastModel J3 q).symm w
    exact (TauCeti.coerciveRiemannianMetric_inner (cartCylBilin ex.choose ex.choose_spec.choose)
      _ _ _ q v' w').trans (by
        simp [v', w', cartCylBilin_apply])
  exact (hi _).trans (hi p).symm

/-- Axial translation `(x, y, z) ↦ (x, y, z - z₀)` is a global Riemannian isometry of
`SolitonManifold hk hC` (`Remark 5.3`). -/
def zTranslationIso {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (z₀ : ℝ) :
    TauCeti.RiemannianIsometry J3 J3 (SolitonManifold hk hC) (SolitonManifold hk hC) :=
  let g := solitonCartMetric hk hC
  let d : SolitonManifold hk hC ≃ₘ^∞⟮J3, J3⟯ SolitonManifold hk hC :=
    { toFun := fun q ↦ TauCeti.WithMetric.toWithMetric g (q.ofWithMetric + (0, 0, -z₀))
      invFun := fun q ↦ TauCeti.WithMetric.toWithMetric g (q.ofWithMetric + (0, 0, z₀))
      left_inv := fun q ↦ TauCeti.WithMetric.ofWithMetric_injective (by
        rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.ofWithMetric_toWithMetric]; ext <;> simp)
      right_inv := fun q ↦ TauCeti.WithMetric.ofWithMetric_injective (by
        rw [TauCeti.WithMetric.ofWithMetric_toWithMetric,
          TauCeti.WithMetric.ofWithMetric_toWithMetric]; ext <;> simp)
      contMDiff_toFun := TauCeti.WithMetric.contMDiff_toWithMetric.comp
        ((contDiff_id.add contDiff_const).contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
      contMDiff_invFun := TauCeti.WithMetric.contMDiff_toWithMetric.comp
        ((contDiff_id.add contDiff_const).contMDiff.comp
          TauCeti.WithMetric.contMDiff_ofWithMetric) }
  { toDiffeomorph := d
    inner_mfderiv' := fun x v w ↦ by
      have hf_eq : TauCeti.WithMetric.ofWithMetric ∘ d =
          (fun q : R3 ↦ q + (0, 0, -z₀)) ∘ TauCeti.WithMetric.ofWithMetric :=
        funext fun y ↦ TauCeti.WithMetric.ofWithMetric_toWithMetric g _
      have hT_diff : MDifferentiableAt J3 J3 (fun q : R3 ↦ q + (0, 0, -z₀)) x.ofWithMetric :=
        ((contDiff_id.add contDiff_const : ContDiff ℝ (∞ : ℕ∞ω) _).differentiable
          (by simp) x.ofWithMetric).mdifferentiableAt
      have hT_apply (w : TangentSpace J3 x.ofWithMetric) :
          mfderiv J3 J3 (fun q : R3 ↦ q + (0, 0, -z₀)) x.ofWithMetric w =
            (tangentSpaceCastModel J3 (x.ofWithMetric + (0, 0, -z₀))).symm
              (tangentSpaceCastModel J3 x.ofWithMetric w) := by
        rw [mfderiv_eq_fderiv]
        have hf : fderiv ℝ (fun q : R3 ↦ q + (0, 0, -z₀)) x.ofWithMetric =
            ContinuousLinearMap.id ℝ R3 :=
          ((hasFDerivAt_id x.ofWithMetric :
            HasFDerivAt _ (ContinuousLinearMap.id ℝ R3) _).add_const (0, 0, -z₀)).fderiv
        simp [hf, NormedSpace.fromTangentSpace]
      have hT_apply' (w : TangentSpace J3 x.ofWithMetric) :
          mfderiv J3 J3 (fun q : R3 ↦ q + (0, 0, -z₀)) x.ofWithMetric w =
            (w : R3) := by
        refine (hT_apply w).trans ?_
        simp [tangentSpaceCastModel]; rfl
      have hder (u : TangentSpace J3 x) :
          mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric (d x) (mfderiv J3 J3 d x u) =
            mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric x u := by
        have hc := congrArg (fun fn ↦ mfderiv J3 J3 fn x u) hf_eq
        rw [mfderiv_comp x (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (d x)).mdifferentiableAt
            (d.contMDiff.mdifferentiableAt (by simp)),
          mfderiv_comp x hT_diff
            (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hc
        exact hc.trans (hT_apply' _)
      have hof : (d x).ofWithMetric =
          (x.ofWithMetric.1, x.ofWithMetric.2.1, x.ofWithMetric.2.2 - z₀) :=
        (TauCeti.WithMetric.ofWithMetric_toWithMetric g _).trans (by ext <;> simp [sub_eq_add_neg])
      rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def, hder v, hder w, hof]
      exact solitonCartMetric_zTranslation_inner hk hC z₀ x.ofWithMetric _ _ }

@[simp]
theorem zTranslationIso_apply {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (z₀ : ℝ)
    (q : SolitonManifold hk hC) :
    (zTranslationIso hk hC z₀ q).ofWithMetric =
      (q.ofWithMetric.1, q.ofWithMetric.2.1, q.ofWithMetric.2.2 - z₀) := by
  rw [zTranslationIso.eq_def]
  exact (TauCeti.WithMetric.ofWithMetric_toWithMetric (solitonCartMetric hk hC) _).trans
    (by ext <;> simp [sub_eq_add_neg])

private lemma dist_zAxis_le_cylRad {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (q : SolitonManifold hk hC) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    dist (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC)
      (0, 0, q.ofWithMetric.2.2)) q ≤ cylRad q.ofWithMetric := by
  dsimp only
  let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  have _ : IsRiemannianManifold J3 (SolitonManifold hk hC) := isRiemannianManifold_soliton hk hC
  let g := solitonCartMetric hk hC
  let p₀ := TauCeti.WithMetric.toWithMetric g (0, 0, q.ofWithMetric.2.2)
  by_cases hxy : (q.ofWithMetric.1, q.ofWithMetric.2.1) = (0, 0)
  · have hp₀ : p₀ = q := TauCeti.WithMetric.ofWithMetric_injective (by
      rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]
      ext <;> [exact (Prod.ext_iff.mp hxy).1.symm; exact (Prod.ext_iff.mp hxy).2.symm; rfl])
    change dist p₀ q ≤ _; rw [hp₀, dist_self]; exact cylRad_nonneg _
  · obtain ⟨r, hr_pos, θ, hq_cart⟩ := eq_cylToCart_of_offAxis' hxy
    have hr_eq : r = cylRad q.ofWithMetric := by
      have hsq : r ^ 2 = cylRad q.ofWithMetric ^ 2 := by
        rw [cylRad_sq]; conv_rhs => rw [hq_cart]
        rw [cylToCart_apply]; rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq hr_pos.le, Real.sqrt_sq (cylRad_nonneg _)] at this
    let γ : ℝ → SolitonManifold hk hC :=
      (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) ∘ (fun s : ℝ ↦ (s * r, θ, q.ofWithMetric.2.2))
    have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) J3 1 γ :=
      ((TauCeti.WithMetric.contMDiff_toWithMetric.comp contMDiff_cylToCart).comp
        (((contDiff_id.mul contDiff_const).prodMk
          (contDiff_const.prodMk contDiff_const)).contMDiff)).of_le (by norm_num)
    have hγ_len : Manifold.pathELength J3 γ 0 1 ≤ ENNReal.ofReal r := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) J3 γ s 1‖ₑ = ENNReal.ofReal r := by
        intro s _
        have hlin : HasFDerivAt (fun t : ℝ ↦ (t * r, θ, q.ofWithMetric.2.2))
            (ContinuousLinearMap.toSpanSingleton ℝ (r, 0, 0)) s :=
          (((hasDerivAt_id s).mul_const r).hasFDerivAt.prodMk
            ((hasDerivAt_const s θ).hasFDerivAt.prodMk
              (hasDerivAt_const s q.ofWithMetric.2.2).hasFDerivAt)).congr_fderiv (by ext <;> simp)
        have hofγ : TauCeti.WithMetric.ofWithMetric ∘ γ =
            cylToCart ∘ (fun t : ℝ ↦ (t * r, θ, q.ofWithMetric.2.2)) :=
          funext fun t ↦ TauCeti.WithMetric.ofWithMetric_toWithMetric g _
        have hder1 : (mfderiv 𝓘(ℝ, ℝ) J3 (fun t : ℝ ↦ (t * r, θ, q.ofWithMetric.2.2)) s) 1 =
            ((r, 0, 0) : TangentSpace J3 (s * r, θ, q.ofWithMetric.2.2)) := by
          rw [mfderiv_eq_fderiv]
          change (tangentSpaceCastModel J3 (s * r, θ, q.ofWithMetric.2.2)).symm
              (fderiv ℝ (fun t : ℝ ↦ (t * r, θ, q.ofWithMetric.2.2)) s
                (tangentSpaceCastModel 𝓘(ℝ, ℝ) s 1)) = (r, 0, 0)
          rw [show tangentSpaceCastModel 𝓘(ℝ, ℝ) s 1 = (1 : ℝ) from rfl, hlin.fderiv,
            show ContinuousLinearMap.toSpanSingleton ℝ ((r, 0, 0) : R3) (1 : ℝ) =
              ((r, 0, 0) : R3) from by simp]
          rfl
        have hder : mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric (γ s)
            (mfderiv 𝓘(ℝ, ℝ) J3 γ s 1) =
            mfderiv J3 J3 cylToCart (s * r, θ, q.ofWithMetric.2.2)
              ((r, 0, 0) : TangentSpace J3 (s * r, θ, q.ofWithMetric.2.2)) := by
          rw [← ContinuousLinearMap.comp_apply,
            ← mfderiv_comp s (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ s)).mdifferentiableAt
              (hγ_smooth.mdifferentiable one_ne_zero s),
            hofγ, mfderiv_comp s (contMDiff_cylToCart.mdifferentiableAt (by simp))
              hlin.hasMFDerivAt.mdifferentiableAt,
            ContinuousLinearMap.comp_apply, hder1]
        have hnorm_v : ‖mfderiv 𝓘(ℝ, ℝ) J3 γ s 1‖ = r := by
          have hsq : ‖mfderiv 𝓘(ℝ, ℝ) J3 γ s 1‖ ^ 2 = r ^ 2 := by
            have hpb := cartCylMetric_pullback_cylToCart (explicitPhi k C) (explicitPsi k C)
              (cdInfInv (contDiff_explicitPhi hC k)) (cdInfInv (contDiff_explicitPsi hC k))
              (axisMetricSmoothCond_explicit hk hC) (s * r, θ, q.ofWithMetric.2.2)
              (r, 0, 0) (r, 0, 0)
            rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def,
              show (γ s).ofWithMetric = cylToCart (s * r, θ, q.ofWithMetric.2.2) from
                TauCeti.WithMetric.ofWithMetric_toWithMetric g _, hder]
            exact hpb.trans (by ring)
          have h1 := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_pos.le] at h1
        rw [← ofReal_norm, hnorm_v]
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hconst,
        MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    have hγ0 : γ 0 = p₀ := TauCeti.WithMetric.ofWithMetric_injective (by
      simp [γ, p₀, cylToCart_apply])
    have hγ1 : γ 1 = q := TauCeti.WithMetric.ofWithMetric_injective (by simp [γ, ← hq_cart])
    have hdist := TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (I := J3)
      hγ_smooth.contMDiffOn hγ0 hγ1 zero_le_one (lt_of_le_of_lt hγ_len ENNReal.ofReal_lt_top).ne
    rw [← hr_eq]
    exact hdist.trans ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hγ_len).trans_eq
      (ENNReal.toReal_ofReal hr_pos.le))

private lemma tendsto_tanh_and_sech_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t ↦ Real.tanh (Real.sqrt C * t / 2)) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ Real.exp (Real.sqrt C * t) *
      (1 - Real.tanh (Real.sqrt C * t / 2) ^ 2)) atTop (𝓝 4) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-Real.sqrt C * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
      (Real.sqrt_pos.mpr hC))).congr fun t ↦ by simp only [Function.comp_apply, id_eq, neg_mul]
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun t ↦ 1 - 2 * Real.exp (-Real.sqrt C * t) /
        (1 + Real.exp (-Real.sqrt C * t))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((hexp0.const_mul 2).div
        (tendsto_const_nhds.add hexp0) (by norm_num))
    refine hlim.congr fun t ↦ ?_
    set u := Real.sqrt C * t / 2
    rw [Real.tanh_eq, Real.exp_neg, show -Real.sqrt C * t = -(2 * u) by simp [u]; ring,
      Real.exp_neg, show 2 * u = u + u by ring, Real.exp_add, ← sq]
    field_simp [(Real.exp_pos u).ne', show 1 + (Real.exp u ^ 2)⁻¹ ≠ 0 by positivity,
      show Real.exp u + (Real.exp u)⁻¹ ≠ 0 by positivity]; ring
  · have hlim : Tendsto (fun t ↦ 4 / (1 + Real.exp (-Real.sqrt C * t)) ^ 2) atTop
        (𝓝 (4 / (1 + 0) ^ 2)) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).pow 2) (by norm_num)
    rw [add_zero, one_pow, div_one] at hlim
    refine hlim.congr fun t ↦ ?_
    set u := Real.sqrt C * t / 2
    have he2 : Real.exp (Real.sqrt C * t) = Real.exp u ^ 2 := by
      rw [show Real.sqrt C * t = 2 * u by simp [u]; ring, two_mul, Real.exp_add, sq]
    have he_neg : Real.exp (-Real.sqrt C * t) = (Real.exp u ^ 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg, he2]
    rw [he2, he_neg, Real.tanh_eq, Real.exp_neg]
    field_simp [(Real.exp_pos u).ne', show 1 + (Real.exp u ^ 2)⁻¹ ≠ 0 by positivity,
      show Real.exp u + (Real.exp u)⁻¹ ≠ 0 by positivity]; ring

private lemma cylScalarCurvature_posC_tendsto {k C : ℝ} (hC : 0 < C) :
    Tendsto (fun t ↦ Real.exp (Real.sqrt C * t) * cylScalarCurvature (phiPos k C) (psiPos k C) t)
      atTop (𝓝 (4 * C * (C - k ^ 2) / (C + k ^ 2))) := by
  obtain ⟨hw, hsech⟩ := tendsto_tanh_and_sech_atTop hC
  set a := k ^ 2 / C
  have hprod := hsech.mul
    ((((tendsto_const_nhds (x := 2 + 5 * a)).sub ((hw.pow 2).const_mul (a * (5 + 2 * a)))).const_mul
      (C / 2)).div (((tendsto_const_nhds (x := (1 : ℝ))).add ((hw.pow 2).const_mul a)).pow 2)
      (by positivity))
  rw [show 4 * ((C / 2) * (2 + 5 * a - a * (5 + 2 * a) * 1 ^ 2) / (1 + a * 1 ^ 2) ^ 2) =
      4 * C * (C - k ^ 2) / (C + k ^ 2) by
    dsimp only [a]; have hpos1 : 0 < C + k ^ 2 := by positivity
    field_simp [hC.ne', hpos1.ne']; ring] at hprod
  refine hprod.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    rw [cylScalarCurvature_posC_formula hC ht]
    dsimp only [a]
    have hden : (1 + k ^ 2 / C * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp [hC.ne', hden])

private lemma cylScalarCurvature_eq_k_sq_tendsto {k C : ℝ} (hC : 0 < C) (hCk : C = k ^ 2) :
    Tendsto (fun t ↦ Real.exp (2 * Real.sqrt C * t) *
        cylScalarCurvature (phiPos k C) (psiPos k C) t) atTop (𝓝 (14 * C)) := by
  obtain ⟨hw, hsech⟩ := tendsto_tanh_and_sech_atTop hC
  have hprod := ((hsech.pow 2).const_mul ((7 / 2 : ℝ) * C)).div
    (((tendsto_const_nhds (x := (1 : ℝ))).add (hw.pow 2)).pow 2) (by norm_num)
  rw [show (7 / 2 : ℝ) * C * 4 ^ 2 / (1 + 1 ^ 2) ^ 2 = 14 * C by ring] at hprod
  refine hprod.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Pi.div_apply]
    rw [cylScalarCurvature_posC_formula hC ht,
      show k ^ 2 / C = 1 from by rw [← hCk, div_self hC.ne'],
      show Real.exp (2 * Real.sqrt C * t) = Real.exp (Real.sqrt C * t) ^ 2 by
        rw [mul_assoc, two_mul, Real.exp_add, sq]]
    have hden : (1 + 1 * Real.tanh (Real.sqrt C * t / 2) ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring)

private lemma params_eq_of_scalarCurvature_eq {k₁ C₁ k₂ C₂ : ℝ}
    (hk₁ : 0 < k₁) (hC₁ : 0 ≤ C₁) (hk₂ : 0 < k₂) (hC₂ : 0 ≤ C₂)
    (hs0 : scalarCurvatureAtZero k₁ C₁ = scalarCurvatureAtZero k₂ C₂)
    (hs : ∀ t > 0, cylScalarCurvature (explicitPhi k₁ C₁) (explicitPsi k₁ C₁) t =
      cylScalarCurvature (explicitPhi k₂ C₂) (explicitPsi k₂ C₂) t) :
    k₁ = k₂ ∧ C₁ = C₂ := by
  have hC_eq : C₁ = C₂ := by
    have h0pos : ∀ {ka kb Cb : ℝ}, 0 < ka → 0 < Cb →
        (∀ t > 0, cylScalarCurvature (phiZero ka) (psiZero ka) t =
          cylScalarCurvature (phiPos kb Cb) (psiPos kb Cb) t) → False :=
      fun {ka kb Cb} hka hCb heq ↦ by
        have h := tendsto_nhds_unique ((tendsto_cylScalarCurvature_phiZero_mul_atTop hka).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [heq t ht]))
          (tendsto_cylScalarCurvature_pos_C_mul_sq_atTop kb hCb)
        norm_num at h
    rcases eq_or_lt_of_le hC₁ with rfl | hC₁p <;> rcases eq_or_lt_of_le hC₂ with rfl | hC₂p
    · rfl
    · exact absurd (fun t ht ↦ by
        have := hs t ht
        rwa [funext (explicitPhi_zero_C k₁), funext (explicitPsi_zero_C k₁),
          funext (explicitPhi_of_ne_zero hC₂p.ne' k₂),
          funext (explicitPsi_of_ne_zero hC₂p.ne' k₂)] at this) (h0pos hk₁ hC₂p)
    · exact absurd (fun t ht ↦ by
        have := (hs t ht).symm
        rwa [funext (explicitPhi_zero_C k₂), funext (explicitPsi_zero_C k₂),
          funext (explicitPhi_of_ne_zero hC₁p.ne' k₁),
          funext (explicitPsi_of_ne_zero hC₁p.ne' k₁)] at this) (h0pos hk₂ hC₁p)
    · have hno_lt : ∀ {ka Ca kb Cb : ℝ}, 0 < Ca → 0 < kb → 0 < Cb →
          scalarCurvatureAtZero ka Ca = scalarCurvatureAtZero kb Cb →
          (∀ t > 0, cylScalarCurvature (phiPos ka Ca) (psiPos ka Ca) t =
            cylScalarCurvature (phiPos kb Cb) (psiPos kb Cb) t) → ¬Ca < Cb := by
        intro ka Ca kb Cb hCa hkb hCb hs0' hs' hlt
        have hdecay : ∀ {r c L : ℝ} {f : ℝ → ℝ}, r < c →
            Tendsto (fun t ↦ Real.exp (c * t) * f t) atTop (𝓝 L) →
            Tendsto (fun t ↦ Real.exp (r * t) * f t) atTop (𝓝 0) := fun {r c L f} hrc hfL ↦ by
          have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((r - c) * t)) atTop (𝓝 0) :=
            (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
              (by linarith : 0 < c - r))).congr fun t ↦ by
              simp only [Function.comp_apply, id_eq]; congr 1; ring
          exact ((hexp.mul hfL).congr fun t ↦ by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring).trans (by simp)
        by_cases hCka : Ca = ka ^ 2
        · have hCb_ne : Cb ≠ kb ^ 2 := fun hCkb ↦ by
            simp only [scalarCurvatureAtZero_def, ← hCka, ← hCkb] at hs0'; linarith
          have hlt_sq : Cb < 4 * Ca := by
            simp only [scalarCurvatureAtZero_def, ← hCka] at hs0'; linarith [sq_pos_of_pos hkb]
          have h2a_lt : Real.sqrt Cb < 2 * Real.sqrt Ca := by
            have hsq : Real.sqrt Cb ^ 2 < (2 * Real.sqrt Ca) ^ 2 := by
              rw [Real.sq_sqrt hCb.le, mul_pow, Real.sq_sqrt hCa.le]; linarith
            nlinarith [Real.sqrt_pos.mpr hCb, Real.sqrt_pos.mpr hCa]
          have hzero := tendsto_nhds_unique ((cylScalarCurvature_posC_tendsto hCb).congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [hs' t ht]))
            (hdecay h2a_lt (cylScalarCurvature_eq_k_sq_tendsto hCa hCka))
          have hnum0 := (div_eq_zero_iff.mp hzero).resolve_right (by positivity : Cb + kb ^ 2 ≠ 0)
          exact hCb_ne (sub_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_left (by positivity)))
        · have hzero := tendsto_nhds_unique ((cylScalarCurvature_posC_tendsto hCa).congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; rw [hs' t ht]))
            (hdecay (Real.sqrt_lt_sqrt hCa.le hlt) (cylScalarCurvature_posC_tendsto hCb))
          have hnum0 := (div_eq_zero_iff.mp hzero).resolve_right (by positivity : Ca + ka ^ 2 ≠ 0)
          exact hCka (sub_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_left (by positivity)))
      have hs' : ∀ t > 0, cylScalarCurvature (phiPos k₁ C₁) (psiPos k₁ C₁) t =
          cylScalarCurvature (phiPos k₂ C₂) (psiPos k₂ C₂) t := fun t ht ↦ by
        have := hs t ht
        rwa [funext (explicitPhi_of_ne_zero hC₁p.ne' k₁),
          funext (explicitPsi_of_ne_zero hC₁p.ne' k₁),
          funext (explicitPhi_of_ne_zero hC₂p.ne' k₂),
          funext (explicitPsi_of_ne_zero hC₂p.ne' k₂)] at this
      rcases lt_trichotomy C₁ C₂ with hlt | rfl | hgt
      · exact absurd hlt (hno_lt hC₁p hk₂ hC₂p hs0 hs')
      · rfl
      · exact absurd hgt (hno_lt hC₂p hk₁ hC₁p hs0.symm fun t ht ↦ (hs' t ht).symm)
  have hk_sq : k₁ ^ 2 = k₂ ^ 2 := by
    simp only [scalarCurvatureAtZero_def, hC_eq] at hs0; linarith
  exact ⟨by nlinarith, hC_eq⟩

/-- **Manifold-level pairwise non-isometry (`Remark 5.3` / `\label{rem:nonisometric}`)**:
any smooth Riemannian isometry `Φ : SolitonManifold hk₁ hC₁ ≃ᵢ SolitonManifold hk₂ hC₂`
forces `(k₁, C₁) = (k₂, C₂)`. -/
theorem solitonManifold_nonisometric {k₁ C₁ k₂ C₂ : ℝ}
    (hk₁ : 0 < k₁) (hC₁ : 0 ≤ C₁) (hk₂ : 0 < k₂) (hC₂ : 0 ≤ C₂)
    (Φ : TauCeti.RiemannianIsometry J3 J3 (SolitonManifold hk₁ hC₁) (SolitonManifold hk₂ hC₂)) :
    k₁ = k₂ ∧ C₁ = C₂ := by
  let _ : MetricSpace (SolitonManifold hk₁ hC₁) := solitonMetricSpace hk₁ hC₁
  let _ : MetricSpace (SolitonManifold hk₂ hC₂) := solitonMetricSpace hk₂ hC₂
  have _ : IsRiemannianManifold J3 (SolitonManifold hk₁ hC₁) := isRiemannianManifold_soliton hk₁ hC₁
  have _ : IsRiemannianManifold J3 (SolitonManifold hk₂ hC₂) := isRiemannianManifold_soliton hk₂ hC₂
  have hs_le : ∀ {ka Ca kb Cb : ℝ} (hka : 0 < ka) (hCa : 0 ≤ Ca) (hkb : 0 < kb) (hCb : 0 ≤ Cb),
      TauCeti.RiemannianIsometry J3 J3 (SolitonManifold hka hCa) (SolitonManifold hkb hCb) →
      scalarCurvatureAtZero ka Ca ≤ scalarCurvatureAtZero kb Cb :=
    fun hka hCa hkb hCb Ψ ↦ by
      let q₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hka hCa) (0, 0, 0)
      have hmap := Ψ.isLocalRiemannianIsometry.scalarCurvature_map q₀
      rw [soliton_scalarCurvature_zAxis hka hCa] at hmap
      exact hmap ▸ (soliton_scalarCurvature_le_and_eq_iff hkb hCb (Ψ q₀)).1
  have hs0 : scalarCurvatureAtZero k₁ C₁ = scalarCurvatureAtZero k₂ C₂ :=
    le_antisymm (hs_le hk₁ hC₁ hk₂ hC₂ Φ) (hs_le hk₂ hC₂ hk₁ hC₁ Φ.symm)
  have hzAxis (q : SolitonManifold hk₁ hC₁) :
      (q.ofWithMetric.1 = 0 ∧ q.ofWithMetric.2.1 = 0) ↔
        ((Φ q).ofWithMetric.1 = 0 ∧ (Φ q).ofWithMetric.2.1 = 0) := by
    rw [← (soliton_scalarCurvature_le_and_eq_iff hk₁ hC₁ q).2,
      ← (soliton_scalarCurvature_le_and_eq_iff hk₂ hC₂ (Φ q)).2,
      Φ.isLocalRiemannianIsometry.scalarCurvature_map q, hs0]
  have hdist_eq (a b : SolitonManifold hk₁ hC₁) : dist (Φ a) (Φ b) = dist a b := by
    rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist J3,
      TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist J3, Φ.riemannianEDist_eq]
  have hrad_le : ∀ {ka Ca kb Cb : ℝ} (hka : 0 < ka) (hCa : 0 ≤ Ca) (hkb : 0 < kb) (hCb : 0 ≤ Cb),
      let _ : MetricSpace (SolitonManifold hka hCa) := solitonMetricSpace hka hCa
      let _ : MetricSpace (SolitonManifold hkb hCb) := solitonMetricSpace hkb hCb
      ∀ (Ψ : TauCeti.RiemannianIsometry J3 J3 (SolitonManifold hka hCa) (SolitonManifold hkb hCb)),
      (∀ a b, dist (Ψ a) (Ψ b) = dist a b) →
      (∀ q, (q.ofWithMetric.1 = 0 ∧ q.ofWithMetric.2.1 = 0) ↔
        ((Ψ q).ofWithMetric.1 = 0 ∧ (Ψ q).ofWithMetric.2.1 = 0)) →
      ∀ q : SolitonManifold hka hCa, cylRad q.ofWithMetric ≤ cylRad (Ψ q).ofWithMetric := by
    intro ka Ca kb Cb hka hCa hkb hCb _ _ Ψ hΨd hΨz q
    let p₀ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hkb hCb)
      (0, 0, (Ψ q).ofWithMetric.2.2)
    let p := Ψ.symm p₀
    have hp_z : p.ofWithMetric.1 = 0 ∧ p.ofWithMetric.2.1 = 0 := by
      apply (hΨz p).mpr
      rw [Ψ.apply_symm_apply p₀, TauCeti.WithMetric.ofWithMetric_toWithMetric]; exact ⟨rfl, rfl⟩
    let Tz := zTranslationIso hka hCa p.ofWithMetric.2.2
    have hTz_p : Tz p = TauCeti.WithMetric.toWithMetric (solitonCartMetric hka hCa) (0, 0, 0) :=
      TauCeti.WithMetric.ofWithMetric_injective (by
        rw [zTranslationIso_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
        ext <;> [exact hp_z.1; exact hp_z.2; simp])
    have hTz_dist : dist (Tz p) (Tz q) = dist p q := by
      rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist J3,
        TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist J3, Tz.riemannianEDist_eq]
    have hrad_q : cylRad q.ofWithMetric = cylRad (Tz q).ofWithMetric := by
      simp only [Tz, cylRad_def, zTranslationIso_apply]
    calc cylRad q.ofWithMetric = cylRad (Tz q).ofWithMetric := hrad_q
      _ ≤ dist (TauCeti.WithMetric.toWithMetric (solitonCartMetric hka hCa) (0, 0, 0)) (Tz q) :=
          cylRad_le_dist hka hCa (Tz q)
      _ = dist p q := by rw [← hTz_p, hTz_dist]
      _ = dist p₀ (Ψ q) := by rw [← hΨd p q, Ψ.apply_symm_apply p₀]
      _ ≤ cylRad (Ψ q).ofWithMetric := dist_zAxis_le_cylRad hkb hCb (Ψ q)
  have hrad_eq (q : SolitonManifold hk₁ hC₁) :
      cylRad (Φ q).ofWithMetric = cylRad q.ofWithMetric := by
    refine le_antisymm ?_ (hrad_le hk₁ hC₁ hk₂ hC₂ Φ hdist_eq hzAxis q)
    simpa using hrad_le hk₂ hC₂ hk₁ hC₁ Φ.symm
      (fun a b ↦ by simpa using (hdist_eq (Φ.symm a) (Φ.symm b)).symm)
      (fun y ↦ by simpa [Φ.apply_symm_apply] using (hzAxis (Φ.symm y)).symm) (Φ q)
  refine params_eq_of_scalarCurvature_eq hk₁ hC₁ hk₂ hC₂ hs0 fun t ht ↦ ?_
  let q := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk₁ hC₁) (t, 0, 0)
  have hq_ne : (q.ofWithMetric.1, q.ofWithMetric.2.1) ≠ (0, 0) := by
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]; intro h; exact ht.ne' (congrArg Prod.fst h)
  have hΦq_ne : ((Φ q).ofWithMetric.1, (Φ q).ofWithMetric.2.1) ≠ (0, 0) :=
    mt (fun h ↦ (hzAxis q).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      (fun ⟨hx, _⟩ ↦ hq_ne (Prod.ext hx (by simp [q])))
  have hrad_t : cylRad q.ofWithMetric = t := by
    rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]; simp [cylRad_def, Real.sqrt_sq ht.le]
  have h1 := soliton_scalarCurvature_eq_of_ne_zero hk₁ hC₁ hq_ne 0
  have h2 := soliton_scalarCurvature_eq_of_ne_zero hk₂ hC₂ hΦq_ne (Φ q).ofWithMetric.2.2
  have hq_eq : TauCeti.WithMetric.toWithMetric (solitonCartMetric hk₁ hC₁)
      (q.ofWithMetric.1, q.ofWithMetric.2.1, 0) = q :=
    TauCeti.WithMetric.ofWithMetric_injective (by simp [q])
  have hΦq_eq : TauCeti.WithMetric.toWithMetric (solitonCartMetric hk₂ hC₂)
      ((Φ q).ofWithMetric.1, (Φ q).ofWithMetric.2.1, (Φ q).ofWithMetric.2.2) = Φ q :=
    TauCeti.WithMetric.ofWithMetric_injective (by simp)
  rw [hq_eq, hrad_t] at h1
  rw [hΦq_eq, show cylRad ((Φ q).ofWithMetric.1, (Φ q).ofWithMetric.2.1, (Φ q).ofWithMetric.2.2) =
    cylRad (Φ q).ofWithMetric from rfl, hrad_eq q, hrad_t] at h2
  rw [← h1, ← h2, Φ.isLocalRiemannianIsometry.scalarCurvature_map q]

end Papers.arxiv_2606_03983
