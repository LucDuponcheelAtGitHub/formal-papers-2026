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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_24745.Defs
public import Papers.arxiv_2610_24745.EuclideanWitnesses
public import Papers.arxiv_2610_24745.MainTheoremExp
public import Papers.arxiv_2610_24745.MainTheoremPoly

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2610_24745.LiouvilleRigidity
import Papers.arxiv_2610_24745.SectionalCorollaries
import Papers.arxiv_2610_24745.StructuralCalculus
import Papers.arxiv_2610_24745.StructuralRemarks
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Global Gradient Bounds, Zero-Section Nonexistence, and End-to-End Witnesses

Formalization of Remark 1.10 (`\label{rem5}`) items (1) and (3) — uniform global gradient bounds
under `O(·)` oscillation growth and nonexistence of entire solutions whenever `f(x₀, 0_{x₀}) ≠ 0`
— together with end-to-end joint intended-domain instantiations on the concrete non-constant
Euclidean PDE witnesses in regimes (i)–(v) for `arXiv:2610.24745v2` (*Interior gradient estimates
for mean curvature equations on Riemannian manifolds*, by Weiyang Li and Fanheng Xu), under
standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2610.24745v2`)

All declarations live in `Papers.«arxiv-2610.24745»`:
- Remark 1.10(1) (`\label{rem5}` item (1), L1049–1081):
  `norm_mgradient_bounded_of_part_iii_isBigO`, `norm_mgradient_bounded_of_part_iv_isBigO`,
  `norm_mgradient_bounded_of_part_v_minimal_isBigO`, `norm_mgradient_bounded_of_part_v_isBigO`.
- Remark 1.10(3) (`\label{rem5}` item (3), L1101–1105) and Corollary 1.6 (`f ∈ C⁰(TM)`):
  `not_exists_classical_of_zeroSection_ne_zero_of_part_i`,
  `not_exists_weak_of_zeroSection_ne_zero_of_part_i`,
  `zeroSection_eq_zero_of_continuous_of_part_ii`,
  `zeroSection_eq_zero_of_continuous_of_part_iii`,
  `not_exists_classical_of_zeroSection_ne_zero_of_part_iv`,
  `not_exists_weak_of_zeroSection_ne_zero_of_part_iv`.
- Joint intended-domain witness instantiations:
  `euclidean_regimeA1_mainTheorem_witness`, `euclidean_regimeA2_mainTheorem_witness`,
  `euclidean_regimeA3_mainTheorem_witness`, `euclidean_regimeA4_mainTheorem_witness`,
  `euclidean_minimalGraph_part_v_and_isBigO_witness`, `euclidean_imcf_nonexistence_witness`,
  `euclidean_cmc_nonexistence_witness`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
  TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Big-`O` global gradient bounds (`\label{rem5}` item (1)) -/

section BigOHelpers

private lemma ball_half_subset_ball {M : Type*} [PseudoMetricSpace M] {p q : M} {R : ℝ}
    (hR : 2 * dist p q < R) : Metric.ball q (R / 2) ⊆ Metric.ball p R := by
  intro x hx
  rw [Metric.mem_ball, dist_comm] at hx ⊢
  linarith [dist_triangle p q x]

private lemma half_ball_oscillationOn_le {M : Type*} [MetricSpace M] [ProperSpace M]
    {u : M → ℝ} (hu : Continuous u) {p q : M} {R : ℝ} (hR : max 1 (2 * dist p q + 1) ≤ R) :
    1 ≤ R ∧ 0 < R ∧ Bornology.IsBounded (u '' Metric.ball q (R / 2)) ∧
      oscillationOn u (Metric.ball q (R / 2)) ≤ oscillationOn u (Metric.ball p R) := by
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRq : 2 * dist p q < R := by linarith [(le_max_right _ _).trans hR]
  have hbdd_p := isBounded_image_ball_of_continuous hu p R
  refine ⟨hR1, zero_lt_one.trans_le hR1, isBounded_image_ball_of_continuous hu q (R / 2),
    oscillationOn_mono (ball_half_subset_ball hRq) hbdd_p⟩

private lemma contMDiffOn_nonvanishingGradSet_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ)) (q : M) (R : ℝ) :
    ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (Metric.ball q R)) :=
  hu3.mono fun x hx ↦ mem_nonvanishingGradSet_iff.mpr
    ⟨mem_univ x, (mem_nonvanishingGradSet_iff.mp hx).2⟩

private lemma eq_of_forall_nonvanishingGradSet_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {u : M → ℝ} {f : TangentBundle I M → ℝ}
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (q : M) (R : ℝ) :
    ∀ x ∈ nonvanishingGradSet I u (Metric.ball q R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)) :=
  fun x hx ↦ hsol x (mem_nonvanishingGradSet_iff.mpr
    ⟨mem_univ x, (mem_nonvanishingGradSet_iff.mp hx).2⟩)

private lemma bigO_eventually_le {L D : ℝ → ℝ}
    (hL_nn : ∀ᶠ R in atTop, 0 ≤ L R) (hD_top : Tendsto D atTop atTop)
    (hO : L =O[atTop] D) : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ᶠ R in atTop, L R ≤ M₀ * D R := by
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, hL_nn, hD_top.eventually_gt_atTop 0] with R hCR hL hD
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg hD.le] at hCR
  exact hCR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le)

private lemma tendsto_denom_iii {ρ : ℝ} :
    Tendsto (fun R : ℝ ↦ if 0 < ρ then R else R ^ 2) atTop atTop := by
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_id
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_pow_atTop (by norm_num : 2 ≠ 0)

private lemma tendsto_denom_iv {ρ : ℝ} :
    Tendsto (fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))) atTop atTop := by
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)

private lemma tendsto_denom_v {ρ : ℝ} :
    Tendsto (fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) atTop atTop := by
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_id

end BigOHelpers

section Remark5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Remark 1.10(1), case (iii): replacing `o(·)` by `O(·)` in Corollary 1.6(iii) yields a uniform
global gradient bound `∃ C, ∀ q, ‖∇u(q)‖ ≤ C`. -/
theorem norm_mgradient_bounded_of_part_iii_isBigO (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {ρ m₁ θ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁)
    (hA3 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =O[atTop]
      fun R : ℝ ↦ if 0 < ρ then R else R ^ 2) :
    ∃ C : ℝ, ∀ q : M, ‖mgradient I u q‖ ≤ C := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := I) (M := M)
  have hosc_nn : ∀ R : ℝ, 0 ≤ oscillationOn u (ball p R) := fun R ↦
    oscillationOn_nonneg (isBounded_image_ball_of_continuous hu1.continuous p R)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    bigO_eventually_le (Eventually.of_forall hosc_nn) tendsto_denom_iii hgrowth
  set Kρ : ℝ := if 0 < ρ then 4 + 2 * ρ else 4
  set denom : ℝ → ℝ := fun R ↦ if 0 < ρ then R else R ^ 2
  set C₁ := gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ (1 / 2)
  set C₂ := gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ (1 / 2)
  refine ⟨max (C₁ * (M₀ * Kρ) ^ (1 / (2 * θ)))
    (C₂ * (M₀ * Kρ) ^ (1 / (1 - (1 / 2 : ℝ)))), fun q ↦ ?_⟩
  have hKρ_pos : 0 < Kρ := by dsimp only [Kρ]; split_ifs <;> positivity
  have hlimsup : Tendsto (fun R : ℝ ↦ (M₀ * Kρ + Kρ / denom R)) atTop (𝓝 (M₀ * Kρ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_denom_iii)
  have hcont_rpow1 : ContinuousAt (fun x : ℝ ↦ C₁ * x ^ (1 / (2 * θ))) (M₀ * Kρ) :=
    continuousAt_const.mul ((Real.continuous_rpow_const (by positivity)).continuousAt)
  have hcont_rpow2 : ContinuousAt (fun x : ℝ ↦ C₂ * x ^ (1 / (1 - (1 / 2 : ℝ)))) (M₀ * Kρ) :=
    continuousAt_const.mul ((Real.continuous_rpow_const (by norm_num)).continuousAt)
  have hrhs_tend : Tendsto (fun R : ℝ ↦
      max (C₁ * (M₀ * Kρ + Kρ / denom R) ^ (1 / (2 * θ)))
        (C₂ * (M₀ * Kρ + Kρ / denom R) ^ (1 / (1 - (1 / 2 : ℝ))))) atTop
      (𝓝 (max (C₁ * (M₀ * Kρ) ^ (1 / (2 * θ)))
        (C₂ * (M₀ * Kρ) ^ (1 / (1 - (1 / 2 : ℝ)))))) :=
    (hcont_rpow1.tendsto.comp hlimsup).max (hcont_rpow2.tendsto.comp hlimsup)
  refine ge_of_tendsto hrhs_tend ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * dist p q + 1)), hM₀] with R hR hoscR
  obtain ⟨hR1, hR_pos, hbdd_q, hosc_le⟩ := half_ball_oscillationOn_le hu1.continuous hR
  have hD_pos : 0 < denom R := by dsimp only [denom]; split_ifs <;> positivity
  have hΛ_le : geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ≤ Kρ / denom R := by
    dsimp only [Kρ, denom]
    by_cases hρ_pos : 0 < ρ <;>
      simpa only [hρ_pos, ↓reduceIte] using
        geomAnalyticScale_half_ball_le (Module.finrank ℝ E) hR1 hρ
  have hprod_le : (oscillationOn u (ball q (R / 2)) + 1) *
      geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ≤ M₀ * Kρ + Kρ / denom R := by
    have hΛ_pos := geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR_pos) hρ
    calc (oscillationOn u (ball q (R / 2)) + 1) *
          geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0
        ≤ (M₀ * denom R + 1) * (Kρ / denom R) :=
          mul_le_mul (by linarith) hΛ_le hΛ_pos.le (by positivity)
      _ = M₀ * Kρ + Kρ / denom R := by field_simp [hD_pos.ne']
  have hprod_nn : 0 ≤ (oscillationOn u (ball q (R / 2)) + 1) *
      geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 :=
    mul_nonneg (by linarith [oscillationOn_nonneg hbdd_q])
      (geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR_pos) hρ).le
  have hbd := norm_mgradient_le_part_iii (κ := 0) (β := 1 / 2) hn (half_pos hR_pos) hρ
    (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
    (fun x _ X ↦ by simpa using hric x X) hf hu1.contMDiffOn
    (contMDiffOn_nonvanishingGradSet_ball hu3 q (R / 2))
    (eq_of_forall_nonvanishingGradSet_univ hsol q (R / 2))
    hbdd_q hθ₀ hθ₁ hm₁ (by norm_num) (by norm_num) fun x _ ↦ hA3 x
  refine hbd.trans (max_le_max ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hprod_nn hprod_le (by positivity))
      (gradConstMainIII₁_pos _ hm₁ hθ₀ _).le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hprod_nn hprod_le (by norm_num))
      (gradConstMainIII₂_pos _ hm₁ hθ₀ (by norm_num)).le

/-- Remark 1.10(1), case (iv): replacing `o(·)` by `O(·)` in Corollary 1.6(iv) yields a uniform
global gradient bound `∃ C, ∀ q, ‖∇u(q)‖ ≤ C`. -/
theorem norm_mgradient_bounded_of_part_iv_isBigO (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {ρ m₁ m₂ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =O[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))) :
    ∃ C : ℝ, ∀ q : M, ‖mgradient I u q‖ ≤ C := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := I) (M := M)
  have hosc_nn : ∀ R : ℝ, 0 ≤ oscillationOn u (ball p R) := fun R ↦
    oscillationOn_nonneg (isBounded_image_ball_of_continuous hu1.continuous p R)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    bigO_eventually_le (Eventually.of_forall hosc_nn) tendsto_denom_iv hgrowth
  set K4 : ℝ := if 0 < ρ then Real.sqrt (4 + 2 * ρ) else 2
  set denom : ℝ → ℝ := fun R ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))
  set C0 : ℝ := gradConstMainIV (Module.finrank ℝ E) m₁ m₂
  refine ⟨Real.sqrt (Real.exp (C0 * K4 * M₀ ^ 2) - 1), fun q ↦ ?_⟩
  have hK4_nn : 0 ≤ K4 := by dsimp only [K4]; split_ifs <;> positivity
  have hlog_bd : Real.log (1 + gradNormSq I u q) ≤ C0 * K4 * M₀ ^ 2 := by
    have hrhs_tend : Tendsto (fun R : ℝ ↦ (C0 * K4) * (M₀ + 1 / denom R) ^ 2) atTop
        (𝓝 (C0 * K4 * M₀ ^ 2)) := by
      have ht : Tendsto (fun R : ℝ ↦ M₀ + 1 / denom R) atTop (𝓝 (M₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_denom_iv)
      rw [add_zero] at ht
      simpa only [mul_assoc] using (ht.pow 2).const_mul (C0 * K4)
    have hΛ_le1 : ∀ᶠ R in atTop, geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ≤ 1 :=
      (tendsto_geomAnalyticScale_half_atTop (Module.finrank ℝ E) ρ).eventually
        (Iic_mem_nhds one_pos)
    refine ge_of_tendsto hrhs_tend ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 * dist p q + 1)), hM₀, hΛ_le1]
      with R hR hoscR hΛ1
    obtain ⟨hR1, hR_pos, hbdd_q, hosc_le⟩ := half_ball_oscillationOn_le hu1.continuous hR
    have hD_pos : 0 < denom R := by dsimp only [denom]; split_ifs <;> positivity
    have hΛ_pos := geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR_pos) hρ
    have hlog := log_one_add_gradNormSq_le_part_iv (κ := 0) (σh := 0) hn (half_pos hR_pos) hρ
      hm₁ hm₂ (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
      (fun x _ X ↦ by simpa using hric x X) hf (fun x _ ξ hξ ↦ by simpa using hfh x ξ hξ)
      (fun x _ ↦ hA4 x) hu1.contMDiffOn
      (contMDiffOn_nonvanishingGradSet_ball hu3 q (R / 2))
      (eq_of_forall_nonvanishingGradSet_univ hsol q (R / 2))
      hbdd_q
    have hmax_eq : max (geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0)
          (geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ^ (1 / (2 : ℝ))) =
        geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ^ (1 / (2 : ℝ)) :=
      max_eq_right <| by
        have h1 := Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simpa only [Real.rpow_one] using h1
    rw [hmax_eq] at hlog
    have hosc1 : oscillationOn u (ball q (R / 2)) + 1 ≤ M₀ * denom R + 1 := by linarith
    refine hlog.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [oscillationOn_nonneg hbdd_q]) hosc1 2)
      (gradConstMainIV_nonneg _ hm₁.le hm₂.le))
      (geomAnalyticScale_half_ball_sqrt_le_part_iv hn hR1 hρ) (Real.rpow_nonneg hΛ_pos.le _)
      (mul_nonneg (gradConstMainIV_nonneg _ hm₁.le hm₂.le) (sq_nonneg _))).trans_eq ?_
    change C0 * (M₀ * denom R + 1) ^ 2 * (K4 / denom R ^ 2) = _
    field_simp [hD_pos.ne']
  have hsq : ‖mgradient I u q‖ ^ 2 ≤ Real.exp (C0 * K4 * M₀ ^ 2) - 1 := by
    have hexp := Real.exp_le_exp.mpr hlog_bd
    rw [Real.exp_log (by linarith [gradNormSq_nonneg (I := I) u q])] at hexp
    rw [← gradNormSq_def]
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Remark 1.10(1), case (v) (minimal graph): replacing `o(·)` by `O(·)` in Corollary 1.6(v) yields
a uniform global gradient bound `∃ C, ∀ q, ‖∇u(q)‖ ≤ C`. -/
theorem norm_mgradient_bounded_of_part_v_minimal_isBigO (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {p : M} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ, divergence I (meanCurvatureFlux I u) x = 0)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =O[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) :
    ∃ C : ℝ, ∀ q : M, ‖mgradient I u q‖ ≤ C := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := I) (M := M)
  have hosc_nn : ∀ R : ℝ, 0 ≤ oscillationOn u (ball p R) := fun R ↦
    oscillationOn_nonneg (isBounded_image_ball_of_continuous hu1.continuous p R)
  obtain ⟨M₀, hM₀_nn, hM₀⟩ :=
    bigO_eventually_le (Eventually.of_forall hosc_nn) tendsto_denom_v hgrowth
  set K5 : ℝ := if 0 < ρ then 4 + 2 * ρ else 4
  set denom : ℝ → ℝ := fun R ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R
  refine ⟨Real.sqrt (Real.exp (gradConstMainV (Module.finrank ℝ E) * K5 * M₀ ^ 2) - 1), fun q ↦ ?_⟩
  obtain ⟨R, hR, hoscR⟩ := (eventually_ge_atTop (max 1 (2 * dist p q + 1)) |>.and hM₀).exists
  obtain ⟨hR1, hR_pos, hbdd_q, hosc_le⟩ := half_ball_oscillationOn_le hu1.continuous hR
  have hD_pos : 0 < denom R := by dsimp only [denom]; split_ifs <;> positivity
  have hΛ_pos := geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR_pos) hρ
  have hlog := log_one_add_gradNormSq_le_part_v_minimal (κ := 0) hn (half_pos hR_pos) hρ
    (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
    (fun x _ X ↦ by simpa using hric x X) hu1.contMDiffOn
    (contMDiffOn_nonvanishingGradSet_ball hu3 q (R / 2))
    (eq_of_forall_nonvanishingGradSet_univ (f := 0) hsol q (R / 2))
    hbdd_q
  have hlog_bd : Real.log (1 + gradNormSq I u q) ≤
      gradConstMainV (Module.finrank ℝ E) * K5 * M₀ ^ 2 := by
    refine hlog.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (oscillationOn_nonneg hbdd_q) (hosc_le.trans hoscR) 2)
      (gradConstMainV_nonneg _))
      (geomAnalyticScale_half_ball_le_part_v hR1 hρ) hΛ_pos.le
      (mul_nonneg (gradConstMainV_nonneg _) (sq_nonneg _))).trans_eq ?_
    change gradConstMainV (Module.finrank ℝ E) * (M₀ * denom R) ^ 2 * (K5 / denom R ^ 2) = _
    field_simp [hD_pos.ne']
  have hsq : ‖mgradient I u q‖ ^ 2 ≤
      Real.exp (gradConstMainV (Module.finrank ℝ E) * K5 * M₀ ^ 2) - 1 := by
    have hexp := Real.exp_le_exp.mpr hlog_bd
    rw [Real.exp_log (by linarith [gradNormSq_nonneg (I := I) u q])] at hexp
    rw [← gradNormSq_def]
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Remark 1.10(1), case (v) (`f ≡ 0` on `TM \ 0_M`): uniform global gradient bound under `O(·)`
oscillation growth. -/
theorem norm_mgradient_bounded_of_part_v_isBigO (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf0 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =O[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) :
    ∃ C : ℝ, ∀ q : M, ‖mgradient I u q‖ ≤ C :=
  norm_mgradient_bounded_of_part_v_minimal_isBigO hn hρ hric hK hu1 hu3 (fun x hx ↦ by
    have hx_ne : mgradient I u x ≠ 0 := (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx).2
    rw [hsol x hx, hf0 x (mgradient I u x) hx_ne]) hgrowth

/-! ### 2. Zero-section nonexistence obstructions (`\label{rem5}` item (3)) -/

/-- Remark 1.10(3), classical case (i): if `f(x₀, 0_{x₀}) ≠ 0` at some `x₀ ∈ M`, no entire `C²`
solution exists under the remaining assumptions of Corollary 1.6(i). -/
theorem not_exists_classical_of_zeroSection_ne_zero_of_part_i [ConnectedSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ} {ρ m₁ m₂ θ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2)
    (hf0 : ∃ x₀ : M, f (TotalSpace.mk' E x₀ 0) ≠ 0) :
    ¬ ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u ∧
      ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ) ∧
      ∀ x : M, divergence I (meanCurvatureFlux I u) x =
        f (TotalSpace.mk' E x (mgradient I u x)) := by
  rintro ⟨u, hu2, hu3, hsol⟩
  obtain ⟨c, hc⟩ := isConst_of_entire_part_i hn hρ hric hK hf hfh (hu2.of_le (by norm_num))
    hu3 (fun x _ ↦ hsol x) hθ hm₁ hm₂ hA1
  have hu_eq : u = fun _ : M ↦ c := funext hc
  obtain ⟨x₀, hx₀⟩ := hf0
  exact hx₀ (apply_zeroSection_eq_zero_of_const_classical (I := I) (hu_eq ▸ hsol x₀))

/-- Remark 1.10(3), weak case (i): if `f ∈ C⁰(TM)` and `f(x₀, 0_{x₀}) ≠ 0` at some `x₀ ∈ M`, no
entire weak solution exists under the remaining assumptions of Corollary 1.6(i). -/
theorem not_exists_weak_of_zeroSection_ne_zero_of_part_i [ConnectedSpace M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ} {ρ m₁ m₂ θ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf_cont : Continuous f) (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2)
    (hf0 : ∃ x₀ : M, f (TotalSpace.mk' E x₀ 0) ≠ 0) :
    ¬ ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u ∧
      ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ) ∧
      IsWeakMeanCurvatureSol I u f univ := by
  rintro ⟨u, hu1, hu3, hweak⟩
  obtain ⟨c, hc⟩ := isConst_of_entire_part_i_of_weak hn hρ hric hK hf hfh hu1 hu3 hweak hθ hm₁ hm₂
    hA1
  have hu_eq : u = fun _ : M ↦ c := funext hc
  obtain ⟨x₀, hx₀⟩ := hf0
  exact hx₀ (apply_zeroSection_eq_zero_of_const_weak_univ hf_cont (hu_eq ▸ hweak) x₀)

end Remark5

section ZeroSectionContinuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Continuity on `TM` together with the `(A2)` upper bound `|f(x₀, ξ)| ≤ m₃ log^θ(1 + ‖ξ‖²)`
forces `f(x₀, 0_{x₀}) = 0`, explaining why Remark 1.10(3)'s premise `f(x₀, 0_{x₀}) ≠ 0` never
arises under Corollary 1.6 (`f ∈ C⁰(TM)`) in regime `(ii)`. -/
theorem zeroSection_eq_zero_of_continuous_of_part_ii
    (hn : 1 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ} (hf_cont : Continuous f)
    {x₀ : M} {m₃ θ : ℝ} (hθ : 0 < θ)
    (hA2 : ∀ ξ : TangentSpace I x₀, ξ ≠ 0 →
      |f (TotalSpace.mk' E x₀ ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    f (TotalSpace.mk' E x₀ 0) = 0 := by
  have _ : Nontrivial (TangentSpace I x₀) :=
    Module.nontrivial_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; omega)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace I x₀)
  have hγ_cont : ContinuousAt (fun t : ℝ ↦ TotalSpace.mk' E x₀ (t • ξ)) 0 := by
    simpa only [zero_add] using (hasMFDerivAt_verticalCurve (I := I) x₀ 0 ξ).continuousAt
  have hlhs : Tendsto (fun t : ℝ ↦ |f (TotalSpace.mk' E x₀ (t • ξ))|)
      (𝓝[>] (0 : ℝ)) (𝓝 |f (TotalSpace.mk' E x₀ 0)|) := by
    have h := (hf_cont.continuousAt.comp hγ_cont).abs.tendsto
    simpa only [Function.comp_apply, zero_smul] using h.mono_left nhdsWithin_le_nhds
  have hrhs_cont : Continuous (fun t : ℝ ↦ m₃ * Real.log (1 + t ^ 2 * ‖ξ‖ ^ 2) ^ θ) :=
    continuous_const.mul
      (((continuous_const.add ((continuous_pow 2).mul continuous_const)).log
        fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2 * ‖ξ‖ ^ 2).ne').rpow_const
          fun _ ↦ Or.inr hθ.le)
  have hrhs : Tendsto (fun t : ℝ ↦ m₃ * Real.log (1 + t ^ 2 * ‖ξ‖ ^ 2) ^ θ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : m₃ * Real.log (1 + (0 : ℝ) ^ 2 * ‖ξ‖ ^ 2) ^ θ = 0 := by
      simp [Real.zero_rpow hθ.ne']
    simpa only [h0] using
      (hrhs_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      |f (TotalSpace.mk' E x₀ (t • ξ))| ≤ m₃ * Real.log (1 + t ^ 2 * ‖ξ‖ ^ 2) ^ θ :=
    fun t ht ↦ by
      have hne : t • ξ ≠ 0 := smul_ne_zero (mem_Ioi.mp ht).ne' hξ
      simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hA2 (t • ξ) hne
  exact abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto hlhs hrhs (eventually_mem_nhdsWithin.mono hle))

/-- Corollary of `zeroSection_eq_zero_of_continuous_of_part_ii` in regime `(iii)`: continuity on
`TM` together with `|f(x₀, ξ)| = m₁ log^θ(1 + ‖ξ‖²)` forces `f(x₀, 0_{x₀}) = 0`, explaining why
Remark 1.10(3)'s premise `f(x₀, 0_{x₀}) ≠ 0` never arises under Corollary 1.6 (`f ∈ C⁰(TM)`). -/
theorem zeroSection_eq_zero_of_continuous_of_part_iii
    (hn : 1 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ} (hf_cont : Continuous f)
    {x₀ : M} {m₁ θ : ℝ} (hθ : 0 < θ)
    (hA3 : ∀ ξ : TangentSpace I x₀, ξ ≠ 0 →
      |f (TotalSpace.mk' E x₀ ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    f (TotalSpace.mk' E x₀ 0) = 0 :=
  zeroSection_eq_zero_of_continuous_of_part_ii hn hf_cont hθ fun ξ hξ ↦ (hA3 ξ hξ).le

end ZeroSectionContinuous

section Remark5PartIV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Remark 1.10(3), classical case (iv): nonexistence when `f(x₀, 0_{x₀}) ≠ 0` under `(A4)` and
sublinear growth `L = o(R^{1/4})` (`ρ > 0`) or `o(R^{1/2})` (`ρ = 0`). -/
theorem not_exists_classical_of_zeroSection_ne_zero_of_part_iv [ConnectedSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ} {p : M} {ρ m₁ m₂ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hf0 : ∃ x₀ : M, f (TotalSpace.mk' E x₀ 0) ≠ 0) :
    ¬ ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 2 u ∧
      ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ) ∧
      (∀ x : M, divergence I (meanCurvatureFlux I u) x =
        f (TotalSpace.mk' E x (mgradient I u x))) ∧
      (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
        fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ)) := by
  rintro ⟨u, hu2, hu3, hsol, hgrowth⟩
  obtain ⟨c, hc⟩ := isConst_of_entire_part_iv hn hρ hric hK hf hfh hA4 (hu2.of_le (by norm_num))
    hu3 (fun x _ ↦ hsol x) hm₁ hm₂ hgrowth
  have hu_eq : u = fun _ : M ↦ c := funext hc
  obtain ⟨x₀, hx₀⟩ := hf0
  exact hx₀ (apply_zeroSection_eq_zero_of_const_classical (I := I) (hu_eq ▸ hsol x₀))

/-- Remark 1.10(3), weak case (iv): nonexistence of entire weak solutions when `f(x₀, 0_{x₀}) ≠ 0`
under `(A4)` and `L = o(R^{1/4})` (`ρ > 0`) or `o(R^{1/2})` (`ρ = 0`). -/
theorem not_exists_weak_of_zeroSection_ne_zero_of_part_iv [ConnectedSpace M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {f : TangentBundle I M → ℝ} {p : M} {ρ m₁ m₂ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf_cont : Continuous f) (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hA4 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → 0 ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hf0 : ∃ x₀ : M, f (TotalSpace.mk' E x₀ 0) ≠ 0) :
    ¬ ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u ∧
      ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ) ∧
      IsWeakMeanCurvatureSol I u f univ ∧
      (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
        fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ)) := by
  rintro ⟨u, hu1, hu3, hweak, hgrowth⟩
  obtain ⟨c, hc⟩ := isConst_of_entire_part_iv_of_weak hn hρ hric hK hf hfh hA4 hu1 hu3 hweak hm₁
    hm₂ hgrowth
  have hu_eq : u = fun _ : M ↦ c := funext hc
  obtain ⟨x₀, hx₀⟩ := hf0
  exact hx₀ (apply_zeroSection_eq_zero_of_const_weak_univ hf_cont (hu_eq ▸ hweak) x₀)

end Remark5PartIV

/-! ### 3. End-to-end joint intended-domain instantiations on Euclidean witnesses -/

section EndToEndWitnesses

local instance instGlobalWitnessIsContinuousRiemannianBundleEuclidean2 :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  isContinuousRiemannianBundle_euclideanSpace 2

private lemma euclidean2_dim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp

private lemma euclidean2_ricci_zero :
    ∀ (x : EuclideanSpace ℝ (Fin 2))
      (X : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (0 : ℝ) ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).ricciTensor x X X := by
  intro x X; rw [ricci_zero_euclideanSpace]; simp

private lemma euclidean2_sec_zero :
    ∀ (x : EuclideanSpace ℝ (Fin 2))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      LinearIndependent ℝ ![u, v] →
      -((0 : ℝ) ^ 2) ≤ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x u v := by
  intro x u v _; rw [sectionalCurvature_zero_euclideanSpace]; simp

/-- Joint intended-domain instantiation of `norm_mgradient_le_part_i_of_weak` on the non-constant
cylindrical cap `euclideanCapGraph` in regime `(A1)` (`‖∇u_cap(0)‖² = 1 / 3 > 0`). -/
theorem euclidean_regimeA1_mainTheorem_witness :
    0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ∧
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0‖ ≤
        gradConstMainI 2 (1 / 2) (1 / 32) 1 *
          geomAnalyticScale 2 (1 / 2) 0 0 4 ^ (1 / (2 : ℝ)) := by
  obtain ⟨hgrad, hweak, _, hsm, hcond⟩ := euclideanCapGraph_regimeA1
  have hu := contMDiffOn_euclideanCapGraph.2
  have hbd := norm_mgradient_le_part_i_of_weak (σh := 4) euclidean2_dim
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (distanceHessianComparison_euclideanSpace 2 0 (1 / 2))
    (fun x _ X ↦ euclidean2_ricci_zero x X) hsm
    (fun x hx ξ hξ ↦ by simpa only [neg_mul] using (hcond x hx ξ hξ).1)
    (hu.of_le (by norm_num)) ((hu.of_le (by norm_num)).mono (nonvanishingGradSet_subset _ _))
    hweak one_pos (by norm_num) (by norm_num) fun x hx ξ hξ ↦ (hcond x hx ξ hξ).2
  refine ⟨hgrad, ?_⟩
  simpa only [finrank_euclideanSpace_fin, mul_one] using hbd

/-- Joint intended-domain instantiation of `gradNormSq_le_part_ii_of_weak` on the non-constant
cylindrical cap `euclideanCapGraph` in regime `(A2)` (`‖∇u_cap(0)‖² = 1 / 3 > 0`). -/
theorem euclidean_regimeA2_mainTheorem_witness :
    0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ∧
      gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ≤
        gradConstMainII 2 (1 / 32) (1 / 1000) 2048 2 *
          max (Real.exp (gradConstMainII 2 (1 / 32) (1 / 1000) 2048 2 *
                geomAnalyticScale 2 (1 / 2) 0 0 64 ^ (1 / (2 * ((2 : ℝ) - 1)))) - 1)
            (geomAnalyticScale 2 (1 / 2) 0 0 64 ^ (1 / (2 * (2 : ℝ) - 1))) := by
  obtain ⟨hgrad, hweak, _, hsm, hcond⟩ := euclideanCapGraph_regimeA2
  have hu := contMDiffOn_euclideanCapGraph.2
  have hbd := gradNormSq_le_part_ii_of_weak (σh := 64) euclidean2_dim
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (distanceHessianComparison_euclideanSpace 2 0 (1 / 2))
    (fun x _ X ↦ euclidean2_ricci_zero x X) hsm
    (fun x hx ξ hξ ↦ by simpa only [neg_mul] using (hcond x hx ξ hξ).1)
    (hu.of_le (by norm_num)) ((hu.of_le (by norm_num)).mono (nonvanishingGradSet_subset _ _))
    hweak (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num) (by norm_num)
    fun x hx ξ hξ ↦ (hcond x hx ξ hξ).2
  refine ⟨hgrad, ?_⟩
  simpa only [finrank_euclideanSpace_fin] using hbd

/-- Joint intended-domain instantiation of `norm_mgradient_le_part_iii_of_sectionalCurvature_ge`
on the non-constant local ODE solution for `euclideanLogRHS` (`‖∇u(0)‖² = 1 / 3 > 0`). -/
theorem euclidean_regimeA3_mainTheorem_witness :
    ∃ (r₀ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ), 0 < r₀ ∧
      0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u 0 ∧
      ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u 0‖ ≤
        max (gradConstMainIII₁ 2 1 1 (1 / 2) *
              ((oscillationOn u (Metric.ball 0 r₀) + 1) * geomAnalyticScale 2 r₀ 0 0 0) ^
                (1 / (2 : ℝ)))
          (gradConstMainIII₂ 2 1 1 (1 / 2) *
            ((oscillationOn u (Metric.ball 0 r₀) + 1) * geomAnalyticScale 2 r₀ 0 0 0) ^
              (1 / (1 - (1 / 2 : ℝ)))) := by
  obtain ⟨r₀, u, hr₀, hu, hgs, hbdd, hclass, _⟩ := exists_euclidean_regimeA3_solution
  obtain ⟨_, hsm, hA3⟩ := euclideanLogRHS_regularity_and_structA3
  have hbd := norm_mgradient_le_part_iii_of_sectionalCurvature_ge (θ := 1) (β := 1 / 2)
    euclidean2_dim hr₀ le_rfl (fun x _ ↦ euclidean2_sec_zero x) hsm (hu.of_le (by norm_num))
    ((hu.of_le (by norm_num)).mono (nonvanishingGradSet_subset _ _))
    (fun x hx ↦ hclass x (nonvanishingGradSet_subset _ _ hx)) hbdd
    one_pos le_rfl one_pos (by norm_num) (by norm_num) fun x _ ξ hξ ↦ (hA3 x ξ hξ).2
  refine ⟨r₀, u, hr₀, by linarith, ?_⟩
  simpa only [finrank_euclideanSpace_fin, mul_one] using hbd

/-- Joint intended-domain instantiation of `gradNormSq_le_part_iv_of_weak` on the non-constant
cylindrical cap `euclideanCapGraph` in constant-mean-curvature regime `(A4)`. -/
theorem euclidean_regimeA4_mainTheorem_witness :
    0 < gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ∧
      gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanCapGraph 0 ≤ max
        (Real.exp (gradConstMainIV 2 1 (1 / 2) *
          (oscillationOn euclideanCapGraph (Metric.ball 0 (1 / 2)) + 1) ^ 2 *
          geomAnalyticScale 2 (1 / 2) 0 0 0) - 1)
        (Real.exp (gradConstMainIV 2 1 (1 / 2) *
          (oscillationOn euclideanCapGraph (Metric.ball 0 (1 / 2)) + 1) ^ 2 *
          geomAnalyticScale 2 (1 / 2) 0 0 0 ^ (1 / (2 : ℝ))) - 1) := by
  obtain ⟨hgrad, hweak, _, hsm, hcond⟩ := euclideanCapGraph_regimeA4
  have hu := contMDiffOn_euclideanCapGraph.2
  have hbd := gradNormSq_le_part_iv_of_weak (σh := 0) euclidean2_dim (by norm_num : (0 : ℝ) < 1 / 2)
    le_rfl one_pos (by norm_num) (distanceHessianComparison_euclideanSpace 2 0 (1 / 2))
    (fun x _ X ↦ euclidean2_ricci_zero x X) hsm (fun x hx ξ hξ ↦ by
      rw [(hcond x hx ξ hξ).1, inner_zero_left]; simp)
    (fun x hx ξ hξ ↦ ⟨(hcond x hx ξ hξ).2.2, (hcond x hx ξ hξ).2.1⟩)
    (hu.of_le (by norm_num)) ((hu.of_le (by norm_num)).mono (nonvanishingGradSet_subset _ _))
    hweak isBounded_image_ball_euclideanCapGraph
  refine ⟨hgrad, ?_⟩
  simpa only [finrank_euclideanSpace_fin] using hbd

/-- Joint intended-domain instantiation of `gradNormSq_le_part_v_minimal_of_weak` and Remark 1.10(1)
`norm_mgradient_bounded_of_part_v_minimal_isBigO` on `euclideanMinimalGraph`: linear oscillation
growth `osc_{B_R(0)} u = 2 R = O(R)` yields a uniform global gradient bound while admitting the
non-constant solution `u(x) = x₀` with `‖∇u(x)‖² = 1`. -/
theorem euclidean_minimalGraph_part_v_and_isBigO_witness :
    (∀ q : EuclideanSpace ℝ (Fin 2),
      gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph q = 1) ∧
      (∀ R > 0, gradNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph 0 ≤
        Real.exp (gradConstMainV 2 * (2 * R) ^ 2 * (1 / R ^ 2)) - 1) ∧
      ∃ C : ℝ, ∀ q : EuclideanSpace ℝ (Fin 2),
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclideanMinimalGraph q‖ ≤ C := by
  have hu1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1
      euclideanMinimalGraph univ :=
    (contMDiff_euclideanMinimalGraph.of_le (by norm_num)).contMDiffOn
  have hu3 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 3
      euclideanMinimalGraph univ :=
    (contMDiff_euclideanMinimalGraph.of_le (by norm_num)).contMDiffOn
  have hO : (fun R : ℝ ↦ oscillationOn euclideanMinimalGraph (Metric.ball 0 R)) =O[atTop]
      fun R : ℝ ↦ if (0 : ℝ) < 0 then R ^ (1 / (2 : ℝ)) else R := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hosc := (oscillationOn_ball_euclideanMinimalGraph hR).2
    have hR_nn : 0 ≤ R := hR.le
    have h2R : 0 ≤ 2 * R := by linarith
    simp only [lt_self_iff_false, ↓reduceIte, hosc, Real.norm_of_nonneg h2R,
      Real.norm_of_nonneg hR_nn, le_refl]
  refine ⟨gradNormSq_euclideanMinimalGraph, fun R hR ↦ ?_,
    norm_mgradient_bounded_of_part_v_minimal_isBigO euclidean2_dim le_rfl
      (fun x X ↦ by rw [ricci_zero_euclideanSpace]) euclidean2_sec_zero
      (contMDiff_euclideanMinimalGraph.of_le (by norm_num))
      (hu3.mono (nonvanishingGradSet_subset _ _))
      (fun x _ ↦ divergence_meanCurvatureFlux_euclideanMinimalGraph x) hO⟩
  obtain ⟨hbdd, hosc⟩ := oscillationOn_ball_euclideanMinimalGraph hR
  have hbd := gradNormSq_le_part_v_minimal_of_weak euclidean2_dim hR le_rfl
    (distanceHessianComparison_euclideanSpace 2 0 R) (fun x _ X ↦ euclidean2_ricci_zero x X)
    (hu1.mono (subset_univ _)) (hu3.mono (subset_univ _))
    (isWeakMeanCurvatureSol_euclideanMinimalGraph.2 R) hbdd
  simpa only [finrank_euclideanSpace_fin, hosc, geomAnalyticScale_euclidean_zero 2 hR] using hbd

/-- Joint intended-domain instantiation of Remark 1.10(3): for the IMCF-type radial nonlinearity
`f(x, ξ) = √(1 + ‖ξ‖²)` on `ℝ²`, `f(0, 0) = 1 ≠ 0` forbids any entire classical or weak solution
of `div(∇u / W) = f(x, ∇u)` on `ℝ²`. -/
theorem euclidean_imcf_nonexistence_witness :
    let f_imcf : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      radialTangentRHS 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t ↦ 1 * Real.sqrt (1 + t ^ 2))
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 u ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 3 u
          (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u univ) ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u) x =
            f_imcf (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x
              (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u x))) ∧
      (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 u ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 3 u
          (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u univ) ∧
        IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u f_imcf univ) := by
  intro f_imcf
  obtain ⟨_, hcont, hsm, hA1⟩ := radialTangentRHS_imcf_structA1
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2))
    (c := 1) (m₁ := 1 / 2) one_pos (by norm_num) (by norm_num)
  have hf0 : ∃ x₀ : EuclideanSpace ℝ (Fin 2), f_imcf (TotalSpace.mk' _ x₀ 0) ≠ 0 :=
    ⟨0, by simp [f_imcf, radialTangentRHS_apply]⟩
  refine ⟨not_exists_classical_of_zeroSection_ne_zero_of_part_i euclidean2_dim le_rfl
    (fun x X ↦ by rw [ricci_zero_euclideanSpace]) euclidean2_sec_zero hsm
    (fun x ξ hξ ↦ by rw [(hA1 x ξ hξ).1, inner_zero_left]) one_pos (by norm_num) (by norm_num)
    (fun x ξ hξ ↦ (hA1 x ξ hξ).2) hf0, ?_⟩
  exact not_exists_weak_of_zeroSection_ne_zero_of_part_i euclidean2_dim le_rfl
    (fun x X ↦ by rw [ricci_zero_euclideanSpace]) euclidean2_sec_zero hcont hsm
    (fun x ξ hξ ↦ by rw [(hA1 x ξ hξ).1, inner_zero_left]) one_pos (by norm_num) (by norm_num)
    (fun x ξ hξ ↦ (hA1 x ξ hξ).2) hf0

/-- Joint intended-domain instantiation of Remark 1.10(3), case (iv): for the constant mean
curvature nonlinearity `f(x, ξ) = 1` on `ℝ²`, `f(0, 0) = 1 ≠ 0` forbids any entire classical or
weak solution of `div(∇u / W) = 1` with sublinear oscillation growth `osc_{B_R(0)} u = o(R^{1/2})`
on `ℝ²`. -/
theorem euclidean_cmc_nonexistence_witness :
    let f_cmc : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun _ ↦ 1
    (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 u ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 3 u
          (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u univ) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2),
          divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (meanCurvatureFlux 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u) x =
            f_cmc (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x
              (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u x))) ∧
        (fun R : ℝ ↦ oscillationOn u (ball (0 : EuclideanSpace ℝ (Fin 2)) R)) =o[atTop]
          fun R : ℝ ↦ R ^ (1 / (2 : ℝ))) ∧
      (¬ ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 u ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 3 u
          (nonvanishingGradSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u univ) ∧
        IsWeakMeanCurvatureSol 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u f_cmc univ ∧
        (fun R : ℝ ↦ oscillationOn u (ball (0 : EuclideanSpace ℝ (Fin 2)) R)) =o[atTop]
          fun R : ℝ ↦ R ^ (1 / (2 : ℝ))) := by
  intro f_cmc
  have hf_proj : f_cmc = fun v : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) ↦ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) v.proj := rfl
  have hfh : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x), ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_cmc x ξ) ξ := by
    intro x ξ _
    rw [hf_proj, Manifold.horizontalGradient_comp_proj_of_contMDiff contMDiff_const,
      mgradient_const, Pi.zero_apply, inner_zero_left]
  have hA4 : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (ξ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x), ξ ≠ 0 →
      0 ≤ f_cmc (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ) ^ 2 -
          (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ 2 * Real.log (1 + ‖ξ‖ ^ 2) *
            ‖verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_cmc x ξ‖ ^ 2 ∧
        |f_cmc (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x ξ)| ≤ 1 := by
    intro x ξ _
    have hv : verticalGradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f_cmc x ξ = 0 :=
      Manifold.verticalGradient_comp_proj (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x ξ
    rw [hv, norm_zero]
    dsimp only [f_cmc]
    norm_num
  have hf0 : ∃ x₀ : EuclideanSpace ℝ (Fin 2), f_cmc (TotalSpace.mk' _ x₀ 0) ≠ 0 :=
    ⟨0, one_ne_zero⟩
  have hcl := not_exists_classical_of_zeroSection_ne_zero_of_part_iv
    (p := (0 : EuclideanSpace ℝ (Fin 2))) euclidean2_dim le_rfl
    (fun x X ↦ by rw [ricci_zero_euclideanSpace]) euclidean2_sec_zero contMDiffOn_const
    hfh hA4 one_pos one_pos hf0
  have hwk := not_exists_weak_of_zeroSection_ne_zero_of_part_iv
    (p := (0 : EuclideanSpace ℝ (Fin 2))) euclidean2_dim le_rfl
    (fun x X ↦ by rw [ricci_zero_euclideanSpace]) euclidean2_sec_zero continuous_const
    contMDiffOn_const hfh hA4 one_pos one_pos hf0
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu2, hu3, hsol, hgrowth⟩
    refine hcl ⟨u, hu2, hu3, hsol, ?_⟩
    simpa only [lt_self_iff_false, ↓reduceIte] using hgrowth
  · rintro ⟨u, hu1, hu3, hweak, hgrowth⟩
    refine hwk ⟨u, hu1, hu3, hweak, ?_⟩
    simpa only [lt_self_iff_false, ↓reduceIte] using hgrowth

end EndToEndWitnesses

end Papers.arxiv_2610_24745
