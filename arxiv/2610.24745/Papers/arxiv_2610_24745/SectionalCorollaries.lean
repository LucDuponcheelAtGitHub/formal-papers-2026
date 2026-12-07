module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24745.Defs
public import Papers.arxiv_2610_24745.EuclideanWitnesses
public import Papers.arxiv_2610_24745.MainTheoremExp
public import Papers.arxiv_2610_24745.MainTheoremPoly

import Papers.arxiv_2610_24745.StructuralRemarks

/-!
# Sectional-Curvature Corollaries and Scale Asymptotics

Formalization of Corollary 1.5 (`\label{cor1}`), replacing the Ricci curvature and distance
Hessian comparison hypotheses of Theorem 1.4 (`\label{thm-main}`) with a sectional curvature lower
bound `Sec_g ≥ -ρ²` (`ρ ≥ 0`) on `B_R(p)`, together with Euclidean specializations
(`Λ(R, 0, 0, 0) = 1 / R²`), Remark 1.8 (`\label{rem3}`) Euclidean part (iv) estimates with
`max (1 / R ^ 2) (1 / R)`, and half-ball scale asymptotics for `arXiv:2610.24745v2` (*Interior
gradient estimates for mean curvature equations on Riemannian manifolds*, by Weiyang Li and
Fanheng Xu), under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2610.24745v2`)

All declarations live in `Papers.«arxiv-2610.24745»`:
- Corollary 1.5 scale identities and half-ball asymptotics (`\label{cor1}`, Section 4 L3498–3648):
  `geomAnalyticScale_sectionalCurvature_eq`, `geomAnalyticScale_half_ball_eq`,
  `geomAnalyticScale_half_ball_le`, `tendsto_geomAnalyticScale_atTop`,
  `tendsto_geomAnalyticScale_half_atTop`, `geomAnalyticScale_half_ball_le_part_v`,
  `geomAnalyticScale_half_ball_sqrt_le_part_iv`.
- Corollary 1.5 gradient estimates under `Sec_g ≥ -ρ²` (`\label{cor1}`, L588–608, L3498–3613) and
  Remark 1.8 (`\label{rem3}`, L947–975) Euclidean part (iv) specializations:
  - Part (i): `norm_mgradient_le_part_i_of_sectionalCurvature_ge`,
    `norm_mgradient_le_part_i_of_sectionalCurvature_ge_of_weak`,
    `norm_mgradient_le_part_i_euclideanSpace`,
    `norm_mgradient_le_part_i_euclideanSpace_of_weak`.
  - Part (ii): `gradNormSq_le_part_ii_of_sectionalCurvature_ge`,
    `gradNormSq_le_part_ii_of_sectionalCurvature_ge_of_weak`,
    `gradNormSq_le_part_ii_euclideanSpace`,
    `gradNormSq_le_part_ii_euclideanSpace_of_weak`.
  - Part (iii): `norm_mgradient_le_part_iii_of_sectionalCurvature_ge`,
    `norm_mgradient_le_part_iii_of_sectionalCurvature_ge_of_weak`,
    `enorm_mgradient_le_part_iii_of_sectionalCurvature_ge`,
    `enorm_mgradient_le_part_iii_of_sectionalCurvature_ge_of_weak`,
    `norm_mgradient_le_part_iii_euclideanSpace`,
    `norm_mgradient_le_part_iii_euclideanSpace_of_weak`.
  - Part (iv): `gradNormSq_le_part_iv_of_sectionalCurvature_ge`,
    `gradNormSq_le_part_iv_of_sectionalCurvature_ge_of_weak`,
    `egradNormSq_le_part_iv_of_sectionalCurvature_ge`,
    `egradNormSq_le_part_iv_of_sectionalCurvature_ge_of_weak`,
    `log_one_add_gradNormSq_le_part_iv_euclideanSpace`,
    `gradNormSq_le_part_iv_euclideanSpace`,
    `gradNormSq_le_part_iv_euclideanSpace_of_weak`,
    `log_one_add_gradNormSq_le_part_iv_euclideanSpace_of_weak`.
  - Part (v): `gradNormSq_le_part_v_minimal_of_sectionalCurvature_ge`,
    `gradNormSq_le_part_v_minimal_of_sectionalCurvature_ge_of_weak`,
    `egradNormSq_le_part_v_minimal_of_sectionalCurvature_ge`,
    `egradNormSq_le_part_v_minimal_of_sectionalCurvature_ge_of_weak`,
    `gradNormSq_le_part_v_of_sectionalCurvature_ge`,
    `gradNormSq_le_part_v_of_sectionalCurvature_ge_of_weak`,
    `egradNormSq_le_part_v_of_sectionalCurvature_ge`,
    `egradNormSq_le_part_v_of_sectionalCurvature_ge_of_weak`,
    `gradNormSq_le_part_v_minimal_euclideanSpace`,
    `gradNormSq_le_part_v_minimal_euclideanSpace_of_weak`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Scale identities and half-ball asymptotics -/

section ScaleAsymptotics

/-- Closed-form geometric-analytic scale
`Λ(R, ρ, ρ, σ_h) = (1 + ρ R) / R² + (n - 1) ρ² + n σ_h²`
obtained when `Sec_g ≥ -ρ²` supplies both `κ = ρ` and `μ = ρ`. -/
theorem geomAnalyticScale_sectionalCurvature_eq (n : ℕ) (R ρ σh : ℝ) :
    geomAnalyticScale n R ρ ρ σh =
      (1 + ρ * R) / R ^ 2 + ((n : ℝ) - 1) * ρ ^ 2 + (n : ℝ) * σh ^ 2 := by
  rw [geomAnalyticScale_def, cutoffScale_def]

/-- Half-ball scale formula `Λ(R / 2, ρ, 0, 0) = 4 / R² + 2 ρ / R` for `0 < R`. -/
theorem geomAnalyticScale_half_ball_eq (n : ℕ) {R ρ : ℝ} (hR : 0 < R) :
    geomAnalyticScale n (R / 2) ρ 0 0 = 4 / R ^ 2 + 2 * ρ / R := by
  rw [geomAnalyticScale_def, cutoffScale_def]
  field_simp [hR.ne']
  ring

/-- Asymptotic upper bound on `Λ(R / 2, ρ, 0, 0)` for `1 ≤ R` and `0 ≤ ρ`: bounded by
`(4 + 2 ρ) / R` if `0 < ρ` and by `4 / R²` if `ρ = 0`. -/
theorem geomAnalyticScale_half_ball_le (n : ℕ) {R ρ : ℝ} (hR1 : 1 ≤ R) (hρ : 0 ≤ ρ) :
    geomAnalyticScale n (R / 2) ρ 0 0 ≤ if 0 < ρ then (4 + 2 * ρ) / R else 4 / R ^ 2 := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  rw [geomAnalyticScale_half_ball_eq n hR]
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]
    have h4 : 4 / R ^ 2 ≤ 4 / R :=
      div_le_div_of_nonneg_left (by norm_num) hR (by nlinarith)
    linarith [show (4 + 2 * ρ) / R = 4 / R + 2 * ρ / R by ring]
  · have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hρ_pos) hρ
    simp only [hρ_pos, ↓reduceIte]
    rw [hρ0]
    norm_num

/-- Limit `Λ(R, ρ, 0, 0) → 0` as `R → ∞`. -/
theorem tendsto_geomAnalyticScale_atTop (n : ℕ) (ρ : ℝ) :
    Tendsto (fun R : ℝ ↦ geomAnalyticScale n R ρ 0 0) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦ 1 / R ^ 2 + ρ / R) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [geomAnalyticScale_def, cutoffScale_def]
  field_simp [hR.ne']
  ring

/-- Limit `Λ(R / 2, ρ, 0, 0) → 0` as `R → ∞`. -/
theorem tendsto_geomAnalyticScale_half_atTop (n : ℕ) (ρ : ℝ) :
    Tendsto (fun R : ℝ ↦ geomAnalyticScale n (R / 2) ρ 0 0) atTop (𝓝 0) :=
  (tendsto_geomAnalyticScale_atTop n ρ).comp (tendsto_id.atTop_div_const two_pos)

/-- Half-ball scale bound tailored to part (v) growth rates `R^{1/2}` (`0 < ρ`) and `R`
(`ρ = 0`). -/
theorem geomAnalyticScale_half_ball_le_part_v {n : ℕ} {R ρ : ℝ} (hR1 : 1 ≤ R) (hρ : 0 ≤ ρ) :
    geomAnalyticScale n (R / 2) ρ 0 0 ≤
      (if 0 < ρ then 4 + 2 * ρ else 4) / (if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) ^ 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hle := geomAnalyticScale_half_ball_le n hR1 hρ
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte] at hle ⊢
    rwa [← Real.rpow_natCast (R ^ _), Nat.cast_ofNat, ← Real.rpow_mul hR_pos.le,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one]
  · simpa only [hρ_pos, ↓reduceIte] using hle

/-- Square-root half-ball scale bound tailored to part (iv) growth rates `R^{1/4}` (`0 < ρ`) and
`R^{1/2}` (`ρ = 0`). -/
theorem geomAnalyticScale_half_ball_sqrt_le_part_iv {n : ℕ} (hn : 2 ≤ n) {R ρ : ℝ}
    (hR1 : 1 ≤ R) (hρ : 0 ≤ ρ) :
    geomAnalyticScale n (R / 2) ρ 0 0 ^ (1 / (2 : ℝ)) ≤
      (if 0 < ρ then Real.sqrt (4 + 2 * ρ) else 2) /
        (if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))) ^ 2 := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hhalf_pos : 0 < R / 2 := half_pos hR_pos
  have hΛ_nn : 0 ≤ geomAnalyticScale n (R / 2) ρ 0 0 :=
    (geomAnalyticScale_pos (κ := 0) (σh := 0) hn hhalf_pos hρ).le
  have hle := geomAnalyticScale_half_ball_le n hR1 hρ
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte] at hle ⊢
    rw [← Real.rpow_natCast (R ^ _), Nat.cast_ofNat, ← Real.rpow_mul hR_pos.le,
      show (1 / (4 : ℝ)) * 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hpow := Real.rpow_le_rpow hΛ_nn hle (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [Real.div_rpow (by positivity) hR_pos.le] at hpow
  · simp only [hρ_pos, ↓reduceIte] at hle ⊢
    rw [← Real.rpow_natCast (R ^ _), Nat.cast_ofNat, ← Real.rpow_mul hR_pos.le,
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one]
    have hpow := Real.rpow_le_rpow hΛ_nn hle (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hnum : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have hden : (R ^ 2) ^ (1 / (2 : ℝ)) = R := by
      rw [← Real.rpow_natCast R 2, Nat.cast_ofNat, ← Real.rpow_mul hR_pos.le,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    rwa [Real.div_rpow (by norm_num) (sq_nonneg R), hnum, hden] at hpow

end ScaleAsymptotics

/-! ### 2. Corollary 1.5 (`\label{cor1}`): gradient estimates under `Sec_g ≥ -ρ²` -/

section Corollary1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Corollary 1.5, part (i) (classical): polynomial coercivity interior gradient estimate under
`Sec_g ≥ -ρ²` (`ρ ≥ 0`) on `B_R(p)`. -/
theorem norm_mgradient_le_part_i_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ σh m₁ m₂ θ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2) :
    ‖mgradient I u p‖ ≤ gradConstMainI (Module.finrank ℝ E) m₁ m₂ θ *
      geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 * θ)) :=
  norm_mgradient_le_part_i hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hu1 hu3 hsol hθ hm₁ hm₂ hA1

/-- Corollary 1.5, part (i) (weak solution): weak-solution counterpart under `Sec_g ≥ -ρ²`. -/
theorem norm_mgradient_le_part_i_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R ρ σh m₁ m₂ θ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2) :
    ‖mgradient I u p‖ ≤ gradConstMainI (Module.finrank ℝ E) m₁ m₂ θ *
      geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 * θ)) :=
  norm_mgradient_le_part_i_of_weak hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hu1 hu3 hweak hθ hm₁ hm₂ hA1

/-- Corollary 1.5, part (ii) (classical): super-logarithmic (`θ > 1`) squared gradient estimate
under `Sec_g ≥ -ρ²` (`ρ ≥ 0`) on `B_R(p)`. -/
theorem gradNormSq_le_part_ii_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ σh m₁ m₂ m₃ θ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    gradNormSq I u p ≤ gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (Real.exp (gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
            geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 * (θ - 1)))) - 1)
        (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 * θ - 1))) :=
  gradNormSq_le_part_ii hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hu1 hu3 hsol hθ hm₁ hm₂ hm₃ hA2

/-- Corollary 1.5, part (ii) (weak solution): weak-solution counterpart under `Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_ii_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R ρ σh m₁ m₂ m₃ θ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    gradNormSq I u p ≤ gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (Real.exp (gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
            geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 * (θ - 1)))) - 1)
        (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 * θ - 1))) :=
  gradNormSq_le_part_ii_of_weak hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hu1 hu3 hweak hθ hm₁ hm₂ hm₃ hA2

/-- Corollary 1.5, part (iii) (bounded `ℝ` classical): log-modulus gradient estimate under
`Sec_g ≥ -ρ²` (`ρ ≥ 0`) on `B_R(p)`. -/
theorem norm_mgradient_le_part_iii_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ m₁ θ β : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ ≤
      max (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β *
            ((oscillationOn u (ball p R) + 1) *
              geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β *
          ((oscillationOn u (ball p R) + 1) *
            geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) ^ (1 / (1 - β))) :=
  norm_mgradient_le_part_iii hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hu1 hu3 hsol hbdd hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3

/-- Corollary 1.5, part (iii) (bounded `ℝ` weak solution) under `Sec_g ≥ -ρ²`. -/
theorem norm_mgradient_le_part_iii_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R ρ m₁ θ β : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hbdd : Bornology.IsBounded (u '' ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ ≤
      max (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β *
            ((oscillationOn u (ball p R) + 1) *
              geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β *
          ((oscillationOn u (ball p R) + 1) *
            geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) ^ (1 / (1 - β))) :=
  norm_mgradient_le_part_iii_of_weak hn hR hρ
    (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hu1 hu3 hweak hbdd hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3

/-- Corollary 1.5, part (iii) (unconditional `ℝ≥0∞` classical) under `Sec_g ≥ -ρ²`. -/
theorem enorm_mgradient_le_part_iii_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ m₁ θ β : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ₑ ≤
      max (ENNReal.ofReal (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β) *
            ((eoscillationOn u (ball p R) + 1) *
              ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0)) ^ (1 / (2 * θ)))
        (ENNReal.ofReal (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β) *
          ((eoscillationOn u (ball p R) + 1) *
            ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0)) ^ (1 / (1 - β))) :=
  enorm_mgradient_le_part_iii hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hu1 hu3 hsol hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3

/-- Corollary 1.5, part (iii) (unconditional `ℝ≥0∞` weak solution) under `Sec_g ≥ -ρ²`. -/
theorem enorm_mgradient_le_part_iii_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R ρ m₁ θ β : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ₑ ≤
      max (ENNReal.ofReal (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β) *
            ((eoscillationOn u (ball p R) + 1) *
              ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0)) ^ (1 / (2 * θ)))
        (ENNReal.ofReal (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β) *
          ((eoscillationOn u (ball p R) + 1) *
            ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0)) ^ (1 / (1 - β))) :=
  enorm_mgradient_le_part_iii_of_weak hn hR hρ
    (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hu1 hu3 hweak hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3

/-- Corollary 1.5, part (iv) (bounded `ℝ` classical) under `Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_iv_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ σh m₁ m₂ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ max
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh) - 1)
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 : ℝ))) - 1) :=
  gradNormSq_le_part_iv hn hR hρ hm₁ hm₂ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hA4 hu1 hu3 hsol hbdd

/-- Corollary 1.5, part (iv) (bounded `ℝ` weak solution) under `Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_iv_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R ρ σh m₁ m₂ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ max
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh) - 1)
      (Real.exp (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 : ℝ))) - 1) :=
  gradNormSq_le_part_iv_of_weak hn hR hρ hm₁ hm₂
    (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hA4 hu1 hu3 hweak hbdd

/-- Corollary 1.5, part (iv) (unconditional `ℝ≥0∞` classical) under `Sec_g ≥ -ρ²`. -/
theorem egradNormSq_le_part_iv_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ σh m₁ m₂ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x))) :
    ENNReal.ofReal (gradNormSq I u p) ≤ max
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh))) - 1)
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 : ℝ))))) - 1) :=
  egradNormSq_le_part_iv hn hR hρ hm₁ hm₂ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hA4 hu1 hu3 hsol

/-- Corollary 1.5, part (iv) (unconditional `ℝ≥0∞` weak solution) under `Sec_g ≥ -ρ²`. -/
theorem egradNormSq_le_part_iv_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R ρ σh m₁ m₂ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) :
    ENNReal.ofReal (gradNormSq I u p) ≤ max
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh))) - 1)
      (EReal.exp (ENNReal.toEReal (ENNReal.ofReal (gradConstMainIV (Module.finrank ℝ E) m₁ m₂) *
        (eoscillationOn u (ball p R) + 1) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ σh ^ (1 / (2 : ℝ))))) - 1) :=
  egradNormSq_le_part_iv_of_weak hn hR hρ hm₁ hm₂
    (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf hfh hA4 hu1 hu3 hweak

/-- Corollary 1.5, part (v) (bounded `ℝ` minimal graph) under `Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_v_minimal_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {p : M} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0)
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ Real.exp
      (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) - 1 :=
  gradNormSq_le_part_v_minimal hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hu1 hu3 hsol hbdd

/-- Corollary 1.5, part (v) (bounded `ℝ` weak minimal graph) under `Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_v_minimal_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u 0 (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ Real.exp
      (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) - 1 :=
  gradNormSq_le_part_v_minimal_of_weak hn hR hρ
    (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hu1 hu3 hweak hbdd

/-- Corollary 1.5, part (v) (unconditional `ℝ≥0∞` minimal graph) under `Sec_g ≥ -ρ²`. -/
theorem egradNormSq_le_part_v_minimal_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {p : M} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R), divergence I (meanCurvatureFlux I u) x = 0) :
    ENNReal.ofReal (gradNormSq I u p) ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) * eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0))) - 1 :=
  egradNormSq_le_part_v_minimal hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hu1 hu3 hsol

/-- Corollary 1.5, part (v) (unconditional `ℝ≥0∞` weak minimal graph) under `Sec_g ≥ -ρ²`. -/
theorem egradNormSq_le_part_v_minimal_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u 0 (ball p R)) :
    ENNReal.ofReal (gradNormSq I u p) ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) * eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0))) - 1 :=
  egradNormSq_le_part_v_minimal_of_weak hn hR hρ
    (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hu1 hu3 hweak

/-- Corollary 1.5, part (v) (bounded `ℝ` classical, `f ≡ 0` on `TB_R(p) \ 0_M`) under
`Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_v_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ Real.exp
      (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) - 1 :=
  gradNormSq_le_part_v hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf0 hu1 hu3 hsol hbdd

/-- Corollary 1.5, part (v) (bounded `ℝ` weak solution, `f ≡ 0`) under `Sec_g ≥ -ρ²`. -/
theorem gradNormSq_le_part_v_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) : gradNormSq I u p ≤ Real.exp
      (gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0) - 1 :=
  gradNormSq_le_part_v_of_weak hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf0 hu1 hu3 hweak hbdd

/-- Corollary 1.5, part (v) (unconditional `ℝ≥0∞` classical, `f ≡ 0`) under `Sec_g ≥ -ρ²`. -/
theorem egradNormSq_le_part_v_of_sectionalCurvature_ge (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x))) :
    ENNReal.ofReal (gradNormSq I u p) ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) * eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0))) - 1 :=
  egradNormSq_le_part_v hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf0 hu1 hu3 hsol

/-- Corollary 1.5, part (v) (unconditional `ℝ≥0∞` weak solution, `f ≡ 0`) under `Sec_g ≥ -ρ²`. -/
theorem egradNormSq_le_part_v_of_sectionalCurvature_ge_of_weak [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hK : ∀ x ∈ ball p R, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf0 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) :
    ENNReal.ofReal (gradNormSq I u p) ≤ EReal.exp (ENNReal.toEReal
      (ENNReal.ofReal (gradConstMainV (Module.finrank ℝ E)) * eoscillationOn u (ball p R) ^ 2 *
        ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R ρ ρ 0))) - 1 :=
  egradNormSq_le_part_v_of_weak hn hR hρ (distanceHessianComparison_of_sectionalCurvature_ge hK)
    (ricci_lower_bound_of_sectionalCurvature_ge hK) hf0 hu1 hu3 hweak

end Corollary1

section EuclideanSpecialization

/-- Corollary 1.5 Euclidean specialization (part (i), `σ_h = 0`, `Λ(R, 0, 0, 0) = 1 / R²`):
polynomial coercivity interior gradient bound on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem norm_mgradient_le_part_i_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ θ : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u) x =
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x)))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      m₂ * ‖ξ‖ ^ (2 * θ) ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
        m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p‖ ≤
      gradConstMainI n m₁ m₂ θ * (1 / R ^ 2) ^ (1 / (2 * θ)) := by
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := norm_mgradient_le_part_i_of_sectionalCurvature_ge (σh := 0) hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf (fun x hx ξ hξ ↦ by simpa using hfh x hx ξ hξ) hu1 hu3 hsol hθ hm₁ hm₂ hA1
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

/-- Corollary 1.5 Euclidean specialization (part (i), weak solution, `σ_h = 0`,
`Λ(R, 0, 0, 0) = 1 / R²`): polynomial coercivity interior gradient bound on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem norm_mgradient_le_part_i_euclideanSpace_of_weak {n : ℕ}
    (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ θ : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hweak : let _ := isContinuousRiemannianBundle_euclideanSpace n
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u f (ball p R))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      m₂ * ‖ξ‖ ^ (2 * θ) ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
        m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p‖ ≤
      gradConstMainI n m₁ m₂ θ * (1 / R ^ 2) ^ (1 / (2 * θ)) := by
  let _ := isContinuousRiemannianBundle_euclideanSpace n
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := norm_mgradient_le_part_i_of_sectionalCurvature_ge_of_weak (σh := 0) hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf (fun x hx ξ hξ ↦ by simpa using hfh x hx ξ hξ) hu1 hu3 hweak hθ hm₁ hm₂ hA1
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

/-- Corollary 1.5 Euclidean specialization (part (ii), classical, `σ_h = 0`,
`Λ(R, 0, 0, 0) = 1 / R²`): super-logarithmic (`θ > 1`) squared gradient bound on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem gradNormSq_le_part_ii_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ m₃ θ : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u) x =
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x)))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2 ∧
        |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p ≤ gradConstMainII n m₁ m₂ m₃ θ *
      max (Real.exp (gradConstMainII n m₁ m₂ m₃ θ * (1 / R ^ 2) ^ (1 / (2 * (θ - 1)))) - 1)
        ((1 / R ^ 2) ^ (1 / (2 * θ - 1))) := by
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := gradNormSq_le_part_ii_of_sectionalCurvature_ge (σh := 0) hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf (fun x hx ξ hξ ↦ by simpa using hfh x hx ξ hξ) hu1 hu3 hsol hθ hm₁ hm₂ hm₃ hA2
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

/-- Corollary 1.5 Euclidean specialization (part (ii), weak solution, `σ_h = 0`,
`Λ(R, 0, 0, 0) = 1 / R²`): super-logarithmic (`θ > 1`) squared gradient bound on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem gradNormSq_le_part_ii_euclideanSpace_of_weak {n : ℕ}
    (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ m₃ θ : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hweak : let _ := isContinuousRiemannianBundle_euclideanSpace n
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u f (ball p R))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2 ∧
        |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p ≤ gradConstMainII n m₁ m₂ m₃ θ *
      max (Real.exp (gradConstMainII n m₁ m₂ m₃ θ * (1 / R ^ 2) ^ (1 / (2 * (θ - 1)))) - 1)
        ((1 / R ^ 2) ^ (1 / (2 * θ - 1))) := by
  let _ := isContinuousRiemannianBundle_euclideanSpace n
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := gradNormSq_le_part_ii_of_sectionalCurvature_ge_of_weak (σh := 0) hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf (fun x hx ξ hξ ↦ by simpa using hfh x hx ξ hξ) hu1 hu3 hweak hθ hm₁ hm₂ hm₃ hA2
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

/-- Corollary 1.5 Euclidean specialization (part (iii), classical, `Λ(R, 0, 0, 0) = 1 / R²`):
log-modulus interior gradient bound on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem norm_mgradient_le_part_iii_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ θ β : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u) x =
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p‖ ≤
      max (gradConstMainIII₁ n m₁ θ β *
            ((oscillationOn u (ball p R) + 1) * (1 / R ^ 2)) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ n m₁ θ β *
          ((oscillationOn u (ball p R) + 1) * (1 / R ^ 2)) ^ (1 / (1 - β))) := by
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := norm_mgradient_le_part_iii_of_sectionalCurvature_ge hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf hu1 hu3 hsol hbdd hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

/-- Corollary 1.5 Euclidean specialization (part (iii), weak solution, `Λ(R, 0, 0, 0) = 1 / R²`):
log-modulus interior gradient bound on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem norm_mgradient_le_part_iii_euclideanSpace_of_weak {n : ℕ}
    (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ θ β : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hweak : let _ := isContinuousRiemannianBundle_euclideanSpace n
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u f (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p‖ ≤
      max (gradConstMainIII₁ n m₁ θ β *
            ((oscillationOn u (ball p R) + 1) * (1 / R ^ 2)) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ n m₁ θ β *
          ((oscillationOn u (ball p R) + 1) * (1 / R ^ 2)) ^ (1 / (1 - β))) := by
  let _ := isContinuousRiemannianBundle_euclideanSpace n
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := norm_mgradient_le_part_iii_of_sectionalCurvature_ge_of_weak hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf hu1 hu3 hweak hbdd hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

private lemma one_div_sq_rpow_half {R : ℝ} (hR : 0 < R) :
    (1 / R ^ 2) ^ (1 / (2 : ℝ)) = 1 / R := by
  rw [Real.div_rpow zero_le_one (sq_nonneg R), Real.one_rpow, ← Real.rpow_natCast R 2,
    Nat.cast_ofNat, ← Real.rpow_mul hR.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

private lemma max_exp_sub_one_eq {K a b : ℝ} (hK : 0 ≤ K) :
    max (Real.exp (K * a) - 1) (Real.exp (K * b) - 1) = Real.exp (K * max a b) - 1 := by
  rw [← Monotone.map_max (f := fun t : ℝ ↦ t - 1) (fun _ _ h ↦ sub_le_sub_right h 1),
    ← Real.exp_monotone.map_max, mul_max_of_nonneg a b hK]

/-- Corollary 1.5 (`\label{cor1}`) part (iv) and Remark 1.8 (`\label{rem3}`) Euclidean
specialization (classical, `μ = κ = σ_h = 0`, `Λ(R, 0, 0, 0) = 1 / R²`): explicit logarithmic
interior gradient bound with `max (1 / R²) (1 / R)` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem log_one_add_gradNormSq_le_part_iv_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ : ℝ} (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2 ∧
        |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u) x =
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) :
    Real.log (1 + gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p) ≤
      gradConstMainIV n m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        max (1 / R ^ 2) (1 / R) := by
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := log_one_add_gradNormSq_le_part_iv (κ := 0) (σh := 0) hn' hR le_rfl hm₁ hm₂
    (distanceHessianComparison_euclideanSpace n p R)
    (fun x _ X ↦ by rw [ricci_zero_euclideanSpace]; simp)
    hf (fun x hx ξ hξ ↦ by simpa using hfh x hx ξ hξ) hA4 hu1 hu3 hsol hbdd
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR,
    one_div_sq_rpow_half hR] using hbd

/-- Corollary 1.5 (`\label{cor1}`) part (iv) and Remark 1.8 (`\label{rem3}`) Euclidean
specialization (classical): explicit squared gradient norm bound with `max (1 / R²) (1 / R)` on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem gradNormSq_le_part_iv_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ : ℝ} (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2 ∧
        |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u) x =
        f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x
          (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R)) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p ≤
      Real.exp (gradConstMainIV n m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        max (1 / R ^ 2) (1 / R)) - 1 := by
  have hlog := log_one_add_gradNormSq_le_part_iv_euclideanSpace hn hR hm₁ hm₂ hf hfh hA4 hu1 hu3
    hsol hbdd
  have h1z : 0 < 1 + gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p := by
    linarith [gradNormSq_nonneg (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) u p]
  linarith [(Real.log_le_iff_le_exp h1z).mp hlog]

/-- Corollary 1.5 (`\label{cor1}`) part (iv) and Remark 1.8 (`\label{rem3}`) Euclidean
specialization (weak solution): explicit squared gradient norm bound with `max (1 / R²) (1 / R)` on
`EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem gradNormSq_le_part_iv_euclideanSpace_of_weak {n : ℕ}
    (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ : ℝ} (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2 ∧
        |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hweak : let _ := isContinuousRiemannianBundle_euclideanSpace n
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u f (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p ≤
      Real.exp (gradConstMainIV n m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        max (1 / R ^ 2) (1 / R)) - 1 := by
  let _ := isContinuousRiemannianBundle_euclideanSpace n
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := gradNormSq_le_part_iv_of_sectionalCurvature_ge_of_weak (σh := 0) hn' hR le_rfl hm₁
    hm₂ (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hf (fun x hx ξ hξ ↦ by simpa using hfh x hx ξ hξ) hA4 hu1 hu3 hweak hbdd
  have hK_nn : 0 ≤ gradConstMainIV n m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 :=
    mul_nonneg (gradConstMainIV_nonneg n hm₁.le hm₂.le) (sq_nonneg _)
  rw [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR, one_div_sq_rpow_half hR,
    max_exp_sub_one_eq hK_nn] at hbd
  exact hbd

/-- Corollary 1.5 (`\label{cor1}`) part (iv) and Remark 1.8 (`\label{rem3}`) Euclidean
specialization (weak solution): explicit logarithmic interior gradient bound with
`max (1 / R²) (1 / R)` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
theorem log_one_add_gradNormSq_le_part_iv_euclideanSpace_of_weak {n : ℕ}
    (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {R m₁ m₂ : ℝ} (hR : 0 < R) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent 𝓘(ℝ) 1 f
      (slitTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ) ξ)
    (hA4 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x, ξ ≠ 0 →
      0 ≤ f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) ^ 2 -
          m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x ξ‖ ^ 2 ∧
        |f (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ)| ≤ m₂)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hweak : let _ := isContinuousRiemannianBundle_euclideanSpace n
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u f (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) :
    Real.log (1 + gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p) ≤
      gradConstMainIV n m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
        max (1 / R ^ 2) (1 / R) := by
  have hbd := gradNormSq_le_part_iv_euclideanSpace_of_weak hn hR hm₁ hm₂ hf hfh hA4 hu1 hu3 hweak
    hbdd
  have h1z : 0 < 1 + gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p := by
    linarith [gradNormSq_nonneg (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) u p]
  exact (Real.log_le_iff_le_exp h1z).mpr (by linarith)

/-- Corollary 1.5 Euclidean specialization (part (v), minimal graph, classical,
`Λ(R, 0, 0, 0) = 1 / R²`): interior squared gradient bound on `EuclideanSpace ℝ (Fin n)`
(`n ≥ 2`). -/
theorem gradNormSq_le_part_v_minimal_euclideanSpace {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R),
      divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u) x = 0)
    (hbdd : Bornology.IsBounded (u '' ball p R)) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p ≤
      Real.exp (gradConstMainV n * oscillationOn u (ball p R) ^ 2 * (1 / R ^ 2)) - 1 := by
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := gradNormSq_le_part_v_minimal_of_sectionalCurvature_ge hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hu1 hu3 hsol hbdd
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

/-- Corollary 1.5 Euclidean specialization (part (v), minimal graph, weak solution,
`Λ(R, 0, 0, 0) = 1 / R²`): interior squared gradient bound on `EuclideanSpace ℝ (Fin n)`
(`n ≥ 2`). -/
theorem gradNormSq_le_part_v_minimal_euclideanSpace_of_weak {n : ℕ}
    (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R)
    (hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) 3 u
      (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u (ball p R)))
    (hweak : let _ := isContinuousRiemannianBundle_euclideanSpace n
      IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u 0 (ball p R))
    (hbdd : Bornology.IsBounded (u '' ball p R)) :
    gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) u p ≤
      Real.exp (gradConstMainV n * oscillationOn u (ball p R) ^ 2 * (1 / R ^ 2)) - 1 := by
  let _ := isContinuousRiemannianBundle_euclideanSpace n
  have hn' : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [finrank_euclideanSpace_fin] using hn
  have hbd := gradNormSq_le_part_v_minimal_of_sectionalCurvature_ge_of_weak hn' hR le_rfl
    (fun x _ u v _ ↦ by rw [sectionalCurvature_zero_euclideanSpace]; simp)
    hu1 hu3 hweak hbdd
  simpa only [finrank_euclideanSpace_fin, geomAnalyticScale_euclidean_zero n hR] using hbd

end EuclideanSpecialization

end Papers.arxiv_2610_24745
