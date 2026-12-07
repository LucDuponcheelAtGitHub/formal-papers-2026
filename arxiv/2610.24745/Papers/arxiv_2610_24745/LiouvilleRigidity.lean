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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2610_24745.EuclideanWitnesses
import Papers.arxiv_2610_24745.MainTheoremExp
import Papers.arxiv_2610_24745.MainTheoremPoly
import Papers.arxiv_2610_24745.SectionalCorollaries
import Papers.arxiv_2610_24745.StructuralCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing

/-!
# Liouville Rigidity Theorems for Entire Prescribed Mean Curvature Graphs

Formalization of Corollary 1.6 (`\label{cor2}`, Section 4 L3615–3827) for entire solutions on
complete connected Riemannian manifolds satisfying `Ric_g ≥ 0` and `Sec_g ≥ -ρ²` (`ρ ≥ 0`), under
standard Lean axioms. Both classical `C¹(M) ∩ C³({‖∇u‖ > 0})` (covering `C³(M)`) and weak
solution variants are proved for all five regimes (i)–(v); compactness is not excluded, since the
sectional-curvature comparison gives `Λ(R / 2, ρ, 0, 0) → 0` as `R → ∞` on every complete manifold.

## Main declarations and source correspondence (`arXiv:2610.24745v2`)

All declarations live in `Papers.«arxiv-2610.24745»`:
- Corollary 1.6 (`\label{cor2}`, L614–673, L3615–3827):
  - Part (i): `isConst_of_entire_part_i`, `isConst_of_entire_part_i_of_weak`.
  - Part (ii): `isConst_of_entire_part_ii`, `isConst_of_entire_part_ii_of_weak`.
  - Part (iii): `isConst_of_entire_part_iii`, `isConst_of_entire_part_iii_of_weak`.
  - Part (iv): `isConst_of_entire_part_iv`, `isConst_of_entire_part_iv_of_weak`.
  - Part (v): `isConst_of_entire_part_v_minimal`, `isConst_of_entire_part_v`,
    `isConst_of_entire_part_v_minimal_of_weak`, `isConst_of_entire_part_v_of_weak`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
  TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Asymptotic and constancy helpers -/

section AsymptoticHelpers

private lemma ball_half_subset_ball_of_lt {M : Type*} [PseudoMetricSpace M] {p q : M} {R : ℝ}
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
    oscillationOn_mono (ball_half_subset_ball_of_lt hRq) hbdd_p⟩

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

private lemma const_of_mgradient_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [ConnectedSpace M]
    {u : M → ℝ} (hu : MDifferentiable I 𝓘(ℝ) u) (hz : ∀ q : M, mgradient I u q = 0) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  refine ⟨u x₀, fun x ↦ hu.apply_eq_of_mfderiv_eq_zero (fun q ↦ ?_) x x₀⟩
  exact TauCeti.mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp (hz q))

private lemma mgradient_eq_zero_of_log_one_add_gradNormSq_nonpos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {u : M → ℝ} {q : M}
    (h : Real.log (1 + gradNormSq I u q) ≤ 0) : mgradient I u q = 0 := by
  have hz_nn : 0 ≤ gradNormSq I u q := gradNormSq_nonneg u q
  have h1z : 1 + gradNormSq I u q ≤ 1 := by
    have hexp := Real.exp_le_exp.mpr h
    rwa [Real.exp_log (by linarith), Real.exp_zero] at hexp
  exact gradNormSq_eq_zero_iff.mp (le_antisymm (by linarith) hz_nn)

private lemma tendsto_rpow_const_zero {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun R : ℝ ↦ g R ^ a) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ ↦ g R ^ a) atTop (𝓝 ((0 : ℝ) ^ a)) :=
    ((Real.continuous_rpow_const ha.le).continuousAt.tendsto.comp hg)
  rwa [Real.zero_rpow ha.ne'] at h

private lemma tendsto_div_atTop_zero_of_isLittleO {L D : ℝ → ℝ}
    (hL_nn : ∀ᶠ R in atTop, 0 ≤ L R) (hD_top : Tendsto D atTop atTop)
    (ho : L =o[atTop] D) : Tendsto (fun R : ℝ ↦ L R / D R) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ho.bound (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hL_nn.and (hD_top.eventually_gt_atTop 0))
  refine ⟨max N₁ N₂, fun R hR ↦ ?_⟩
  have hL := (hN₂ R (le_trans (le_max_right _ _) hR)).1
  have hD := (hN₂ R (le_trans (le_max_right _ _) hR)).2
  have hbd := hN₁ R (le_trans (le_max_left _ _) hR)
  rw [Real.norm_of_nonneg hL, Real.norm_of_nonneg hD.le] at hbd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hL hD.le), div_lt_iff₀ hD]
  have hhalf : ε / 2 * D R < ε * D R := mul_lt_mul_of_pos_right (half_lt_self hε) hD
  exact hbd.trans_lt hhalf

private lemma tendsto_add_one_div_of_isLittleO {L D : ℝ → ℝ}
    (hL_nn : ∀ᶠ R in atTop, 0 ≤ L R) (hD_top : Tendsto D atTop atTop)
    (ho : L =o[atTop] D) : Tendsto (fun R : ℝ ↦ (L R + 1) / D R) atTop (𝓝 0) := by
  have h1 := tendsto_div_atTop_zero_of_isLittleO hL_nn hD_top ho
  have h2 : Tendsto (fun R : ℝ ↦ 1 / D R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD_top
  have hsum : Tendsto (fun R : ℝ ↦ L R / D R + 1 / D R) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  simpa only [add_div] using hsum

private lemma tendsto_denom_part_iii {ρ : ℝ} :
    Tendsto (fun R : ℝ ↦ if 0 < ρ then R else R ^ 2) atTop atTop := by
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_id
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_pow_atTop (by norm_num : 2 ≠ 0)

private lemma tendsto_denom_part_iv {ρ : ℝ} :
    Tendsto (fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))) atTop atTop := by
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)

private lemma tendsto_denom_part_v {ρ : ℝ} :
    Tendsto (fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) atTop atTop := by
  by_cases hρ_pos : 0 < ρ
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)
  · simp only [hρ_pos, ↓reduceIte]; exact tendsto_id

end AsymptoticHelpers

/-! ### 2. Corollary 1.6 (`\label{cor2}`): Liouville rigidity for entire solutions -/

section Corollary2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]

/-- Corollary 1.6, part (i) (classical): under `Ric_g ≥ 0`, `Sec_g ≥ -ρ²`, `⟪∇^h f, ξ⟫ ≥ 0`, and
global `(A1)`, any `C¹(M) ∩ C³({‖∇u‖ > 0})` entire classical solution is constant. (Also holds
for compact manifolds, generalizing the noncompact statement.) -/
theorem isConst_of_entire_part_i (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {ρ m₁ m₂ θ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  refine const_of_mgradient_eq_zero (hu1.mdifferentiable one_ne_zero) fun q ↦ ?_
  have hle : ‖mgradient I u q‖ ≤ 0 := by
    have hlim : Tendsto (fun R : ℝ ↦ gradConstMainI (Module.finrank ℝ E) m₁ m₂ θ *
        geomAnalyticScale (Module.finrank ℝ E) R ρ 0 0 ^ (1 / (2 * θ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_const_zero (by positivity : 0 < 1 / (2 * θ))
          (tendsto_geomAnalyticScale_atTop (Module.finrank ℝ E) ρ)).const_mul
          (gradConstMainI (Module.finrank ℝ E) m₁ m₂ θ)
    refine ge_of_tendsto hlim ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact norm_mgradient_le_part_i (κ := 0) (σh := 0) hn hR hρ
        (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
        (fun x _ X ↦ by simpa using hric x X) hf (fun x _ ξ hξ ↦ by simpa using hfh x ξ hξ)
        hu1.contMDiffOn
        (contMDiffOn_nonvanishingGradSet_ball hu3 q R)
        (eq_of_forall_nonvanishingGradSet_univ hsol q R)
        hθ hm₁ hm₂ fun x _ ↦ hA1 x
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Corollary 1.6, part (i) (weak solution). -/
theorem isConst_of_entire_part_i_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {ρ m₁ m₂ θ : ℝ}
    (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hweak : IsWeakMeanCurvatureSol I u f univ)
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2) :
    ∃ c : ℝ, ∀ x : M, u x = c :=
  isConst_of_entire_part_i hn hρ hric hK hf hfh hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_univ hu1.contMDiffOn hu3 hf hweak) hθ hm₁ hm₂ hA1

/-- Corollary 1.6, part (ii) (classical): under `Ric_g ≥ 0`, `Sec_g ≥ -ρ²`, `⟪∇^h f, ξ⟫ ≥ 0`, and
global `(A2)` (`θ > 1`), any entire classical solution is constant. -/
theorem isConst_of_entire_part_ii (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {f : TangentBundle I M → ℝ} {ρ m₁ m₂ m₃ θ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  refine const_of_mgradient_eq_zero (hu1.mdifferentiable one_ne_zero) fun q ↦ ?_
  refine mgradient_eq_zero_of_log_one_add_gradNormSq_nonpos ?_
  have hlim : Tendsto (fun R : ℝ ↦ logConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (geomAnalyticScale (Module.finrank ℝ E) R ρ 0 0 ^ (1 / (2 * (θ - 1))))
        (geomAnalyticScale (Module.finrank ℝ E) R ρ 0 0 ^ (1 / (2 * θ - 1)))) atTop (𝓝 0) := by
    have ht1 := tendsto_rpow_const_zero (by positivity : 0 < 1 / (2 * (θ - 1)))
      (tendsto_geomAnalyticScale_atTop (Module.finrank ℝ E) ρ)
    have ht2 := tendsto_rpow_const_zero (one_div_pos.mpr (by linarith) : 0 < 1 / (2 * θ - 1))
      (tendsto_geomAnalyticScale_atTop (Module.finrank ℝ E) ρ)
    simpa only [max_self, mul_zero] using
      (ht1.max ht2).const_mul (logConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ)
  refine ge_of_tendsto hlim ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact log_one_add_gradNormSq_le_part_ii (κ := 0) (σh := 0) hn hR hρ
      (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
      (fun x _ X ↦ by simpa using hric x X) hf (fun x _ ξ hξ ↦ by simpa using hfh x ξ hξ)
      hu1.contMDiffOn
      (contMDiffOn_nonvanishingGradSet_ball hu3 q R)
      (eq_of_forall_nonvanishingGradSet_univ hsol q R)
      hθ hm₁ hm₂ hm₃ fun x _ ↦ hA2 x

/-- Corollary 1.6, part (ii) (weak solution). -/
theorem isConst_of_entire_part_ii_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {ρ m₁ m₂ m₃ θ : ℝ}
    (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      0 ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hweak : IsWeakMeanCurvatureSol I u f univ)
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ∃ c : ℝ, ∀ x : M, u x = c :=
  isConst_of_entire_part_ii hn hρ hric hK hf hfh hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_univ hu1.contMDiffOn hu3 hf hweak) hθ hm₁ hm₂ hm₃ hA2

/-- Corollary 1.6, part (iii) (classical): under `Ric_g ≥ 0`, `Sec_g ≥ -ρ²`, global `(A3)`, and
sublinear (`ρ > 0`) or subquadratic (`ρ = 0`) oscillation growth, any entire classical solution is
constant. -/
theorem isConst_of_entire_part_iii (hn : 2 ≤ Module.finrank ℝ E)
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
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R else R ^ 2) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := I) (M := M)
  refine const_of_mgradient_eq_zero (hu1.mdifferentiable one_ne_zero) fun q ↦ ?_
  set Kρ : ℝ := if 0 < ρ then 4 + 2 * ρ else 4
  set denom : ℝ → ℝ := fun R ↦ if 0 < ρ then R else R ^ 2
  set prod_q : ℝ → ℝ := fun R ↦ (oscillationOn u (ball q (R / 2)) + 1) *
    geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0
  have hosc_nn : ∀ R : ℝ, 0 ≤ oscillationOn u (ball p R) := fun R ↦
    oscillationOn_nonneg (isBounded_image_ball_of_continuous hu1.continuous p R)
  have hlim_prod : Tendsto prod_q atTop (𝓝 0) := by
    have htop : Tendsto (fun R : ℝ ↦ Kρ * ((oscillationOn u (ball p R) + 1) / denom R))
        atTop (𝓝 0) := by
      have hdiv := tendsto_add_one_div_of_isLittleO (Eventually.of_forall hosc_nn)
        tendsto_denom_part_iii hgrowth
      simpa only [mul_zero] using hdiv.const_mul Kρ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (f := (atTop : Filter ℝ))) htop ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hbdd_q := isBounded_image_ball_of_continuous hu1.continuous q (R / 2)
      have hΛ_pos := geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR) hρ
      exact mul_nonneg (by linarith [oscillationOn_nonneg hbdd_q]) hΛ_pos.le
    · filter_upwards [eventually_ge_atTop (max 1 (2 * dist p q + 1))] with R hR
      obtain ⟨hR1, -, -, hosc_le⟩ := half_ball_oscillationOn_le hu1.continuous hR
      have hΛ_le : geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ≤ Kρ / denom R := by
        dsimp only [Kρ, denom]
        by_cases hρ_pos : 0 < ρ <;>
          simpa only [hρ_pos, ↓reduceIte] using
            geomAnalyticScale_half_ball_le (Module.finrank ℝ E) hR1 hρ
      have hΛ_pos :=
        geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos (zero_lt_one.trans_le hR1)) hρ
      calc prod_q R ≤ (oscillationOn u (ball p R) + 1) * (Kρ / denom R) :=
            mul_le_mul (by linarith) hΛ_le hΛ_pos.le (by linarith [hosc_nn R])
        _ = Kρ * ((oscillationOn u (ball p R) + 1) / denom R) := by ring
  have hle : ‖mgradient I u q‖ ≤ 0 := by
    have hlim : Tendsto (fun R : ℝ ↦ max
        (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ (1 / 2) * prod_q R ^ (1 / (2 * θ)))
        (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ (1 / 2) *
          prod_q R ^ (1 / (1 - (1 / 2 : ℝ))))) atTop (𝓝 0) := by
      have ht1 := (tendsto_rpow_const_zero (by positivity : 0 < 1 / (2 * θ)) hlim_prod).const_mul
        (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ (1 / 2))
      have ht2 := (tendsto_rpow_const_zero (by norm_num : (0 : ℝ) < 1 / (1 - (1 / 2 : ℝ)))
        hlim_prod).const_mul (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ (1 / 2))
      simpa only [mul_zero, max_self] using ht1.max ht2
    refine ge_of_tendsto hlim ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact norm_mgradient_le_part_iii (κ := 0) (β := 1 / 2) hn (half_pos hR) hρ
        (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
        (fun x _ X ↦ by simpa using hric x X) hf hu1.contMDiffOn
        (contMDiffOn_nonvanishingGradSet_ball hu3 q (R / 2))
        (eq_of_forall_nonvanishingGradSet_univ hsol q (R / 2))
        (isBounded_image_ball_of_continuous hu1.continuous q (R / 2))
        hθ₀ hθ₁ hm₁ (by norm_num) (by norm_num) fun x _ ↦ hA3 x
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Corollary 1.6, part (iii) (weak solution). -/
theorem isConst_of_entire_part_iii_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {ρ m₁ θ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hweak : IsWeakMeanCurvatureSol I u f univ)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁)
    (hA3 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R else R ^ 2) :
    ∃ c : ℝ, ∀ x : M, u x = c :=
  isConst_of_entire_part_iii hn hρ hric hK hf hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_univ hu1.contMDiffOn hu3 hf hweak) hθ₀ hθ₁ hm₁ hA3 hgrowth

/-- Corollary 1.6, part (iv) (classical): under `Ric_g ≥ 0`, `Sec_g ≥ -ρ²`, `⟪∇^h f, ξ⟫ ≥ 0`,
global `(A4)`, and `osc_{B_R(p)} u = o(R^{1/4})` (`ρ > 0`) or `o(R^{1/2})` (`ρ = 0`), any entire
classical solution is constant. -/
theorem isConst_of_entire_part_iv (hn : 2 ≤ Module.finrank ℝ E)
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
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := I) (M := M)
  refine const_of_mgradient_eq_zero (hu1.mdifferentiable one_ne_zero) fun q ↦ ?_
  refine mgradient_eq_zero_of_log_one_add_gradNormSq_nonpos ?_
  set K4 : ℝ := if 0 < ρ then Real.sqrt (4 + 2 * ρ) else 2
  set denom : ℝ → ℝ := fun R ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))
  have hosc_nn : ∀ R : ℝ, 0 ≤ oscillationOn u (ball p R) := fun R ↦
    oscillationOn_nonneg (isBounded_image_ball_of_continuous hu1.continuous p R)
  have hlim_rhs : Tendsto (fun R : ℝ ↦ gradConstMainIV (Module.finrank ℝ E) m₁ m₂ *
      (oscillationOn u (ball q (R / 2)) + 1) ^ 2 *
        max (geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0)
          (geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ^ (1 / (2 : ℝ))))
      atTop (𝓝 0) := by
    have hq_sub : Tendsto (fun R : ℝ ↦ (oscillationOn u (ball p R) + 1) ^ 2 / denom R ^ 2)
        atTop (𝓝 0) := by
      simpa only [div_pow, zero_pow two_ne_zero] using
        (tendsto_add_one_div_of_isLittleO (Eventually.of_forall hosc_nn)
          tendsto_denom_part_iv hgrowth).pow 2
    have htop : Tendsto (fun R : ℝ ↦
        (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * K4) *
          ((oscillationOn u (ball p R) + 1) ^ 2 / denom R ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        hq_sub.const_mul (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * K4)
    have hΛ_le1 : ∀ᶠ R in atTop, geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ≤ 1 :=
      (tendsto_geomAnalyticScale_half_atTop (Module.finrank ℝ E) ρ).eventually
        (Iic_mem_nhds one_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (f := (atTop : Filter ℝ))) htop ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hΛ_pos := geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR) hρ
      exact mul_nonneg (mul_nonneg (gradConstMainIV_nonneg _ hm₁.le hm₂.le) (sq_nonneg _))
        (le_trans hΛ_pos.le (le_max_left _ _))
    · filter_upwards [eventually_ge_atTop (max 1 (2 * dist p q + 1)), hΛ_le1] with R hR hΛ1
      obtain ⟨hR1, -, hbdd_q, hosc_le⟩ := half_ball_oscillationOn_le hu1.continuous hR
      have hΛ_pos :=
        geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos (zero_lt_one.trans_le hR1)) hρ
      have hmax_eq : max (geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0)
            (geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ^ (1 / (2 : ℝ))) =
          geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ^ (1 / (2 : ℝ)) :=
        max_eq_right <| by
          have h1 := Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
          simpa only [Real.rpow_one] using h1
      rw [hmax_eq]
      have hsq_le : (oscillationOn u (ball q (R / 2)) + 1) ^ 2 ≤
          (oscillationOn u (ball p R) + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith [oscillationOn_nonneg hbdd_q]) (by linarith) 2
      have hrt_le := geomAnalyticScale_half_ball_sqrt_le_part_iv hn hR1 hρ
      calc gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball q (R / 2)) + 1) ^ 2 *
            geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0 ^ (1 / (2 : ℝ))
          ≤ gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * (oscillationOn u (ball p R) + 1) ^ 2 *
              (K4 / denom R ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (gradConstMainIV_nonneg _ hm₁.le hm₂.le))
              hrt_le (Real.rpow_nonneg hΛ_pos.le _)
              (mul_nonneg (gradConstMainIV_nonneg _ hm₁.le hm₂.le) (sq_nonneg _))
        _ = (gradConstMainIV (Module.finrank ℝ E) m₁ m₂ * K4) *
              ((oscillationOn u (ball p R) + 1) ^ 2 / denom R ^ 2) := by ring
  refine ge_of_tendsto hlim_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact log_one_add_gradNormSq_le_part_iv (κ := 0) (σh := 0) hn (half_pos hR) hρ hm₁ hm₂
    (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
    (fun x _ X ↦ by simpa using hric x X) hf (fun x _ ξ hξ ↦ by simpa using hfh x ξ hξ)
    (fun x _ ↦ hA4 x) hu1.contMDiffOn
    (contMDiffOn_nonvanishingGradSet_ball hu3 q (R / 2))
    (eq_of_forall_nonvanishingGradSet_univ hsol q (R / 2))
    (isBounded_image_ball_of_continuous hu1.continuous q (R / 2))

/-- Corollary 1.6, part (iv) (weak solution). -/
theorem isConst_of_entire_part_iv_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {ρ m₁ m₂ : ℝ} (hρ : 0 ≤ ρ)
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
    (hweak : IsWeakMeanCurvatureSol I u f univ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (4 : ℝ)) else R ^ (1 / (2 : ℝ))) :
    ∃ c : ℝ, ∀ x : M, u x = c :=
  isConst_of_entire_part_iv hn hρ hric hK hf hfh hA4 hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_univ hu1.contMDiffOn hu3 hf hweak) hm₁ hm₂ hgrowth

/-- Corollary 1.6, part (v) (minimal graph `div(∇u/W) = 0`, classical): under `Ric_g ≥ 0`,
`Sec_g ≥ -ρ²`, and `osc_{B_R(p)} u = o(R^{1/2})` (`ρ > 0`) or `o(R)` (`ρ = 0`), any entire minimal
graph is constant. -/
theorem isConst_of_entire_part_v_minimal (hn : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {p : M} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hsol : ∀ x ∈ nonvanishingGradSet I u univ, divergence I (meanCurvatureFlux I u) x = 0)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  have _ : ProperSpace M := TauCeti.Manifold.properSpace_of_completeSpace (I := I) (M := M)
  refine const_of_mgradient_eq_zero (hu1.mdifferentiable one_ne_zero) fun q ↦ ?_
  refine mgradient_eq_zero_of_log_one_add_gradNormSq_nonpos ?_
  set K5 : ℝ := if 0 < ρ then 4 + 2 * ρ else 4
  set denom : ℝ → ℝ := fun R ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R
  have hosc_nn : ∀ R : ℝ, 0 ≤ oscillationOn u (ball p R) := fun R ↦
    oscillationOn_nonneg (isBounded_image_ball_of_continuous hu1.continuous p R)
  have hlim_rhs : Tendsto (fun R : ℝ ↦ gradConstMainV (Module.finrank ℝ E) *
      oscillationOn u (ball q (R / 2)) ^ 2 *
        geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0) atTop (𝓝 0) := by
    have hq_sub : Tendsto (fun R : ℝ ↦ oscillationOn u (ball p R) ^ 2 / denom R ^ 2)
        atTop (𝓝 0) := by
      simpa only [div_pow, zero_pow two_ne_zero] using
        (tendsto_div_atTop_zero_of_isLittleO (Eventually.of_forall hosc_nn)
          tendsto_denom_part_v hgrowth).pow 2
    have htop : Tendsto (fun R : ℝ ↦
        (gradConstMainV (Module.finrank ℝ E) * K5) *
          (oscillationOn u (ball p R) ^ 2 / denom R ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hq_sub.const_mul (gradConstMainV (Module.finrank ℝ E) * K5)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (f := (atTop : Filter ℝ))) htop ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hΛ_pos := geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos hR) hρ
      exact mul_nonneg (mul_nonneg (gradConstMainV_nonneg _) (sq_nonneg _)) hΛ_pos.le
    · filter_upwards [eventually_ge_atTop (max 1 (2 * dist p q + 1))] with R hR
      obtain ⟨hR1, -, hbdd_q, hosc_le⟩ := half_ball_oscillationOn_le hu1.continuous hR
      have hsq_le : oscillationOn u (ball q (R / 2)) ^ 2 ≤ oscillationOn u (ball p R) ^ 2 :=
        pow_le_pow_left₀ (oscillationOn_nonneg hbdd_q) hosc_le 2
      have hΛ_pos :=
        geomAnalyticScale_pos (κ := 0) (σh := 0) hn (half_pos (zero_lt_one.trans_le hR1)) hρ
      calc gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball q (R / 2)) ^ 2 *
            geomAnalyticScale (Module.finrank ℝ E) (R / 2) ρ 0 0
          ≤ gradConstMainV (Module.finrank ℝ E) * oscillationOn u (ball p R) ^ 2 *
              (K5 / denom R ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (gradConstMainV_nonneg _))
              (geomAnalyticScale_half_ball_le_part_v hR1 hρ) hΛ_pos.le
              (mul_nonneg (gradConstMainV_nonneg _) (sq_nonneg _))
        _ = (gradConstMainV (Module.finrank ℝ E) * K5) *
              (oscillationOn u (ball p R) ^ 2 / denom R ^ 2) := by ring
  refine ge_of_tendsto hlim_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact log_one_add_gradNormSq_le_part_v_minimal (κ := 0) hn (half_pos hR) hρ
    (distanceHessianComparison_of_sectionalCurvature_ge fun x _ ↦ hK x)
    (fun x _ X ↦ by simpa using hric x X) hu1.contMDiffOn
    (contMDiffOn_nonvanishingGradSet_ball hu3 q (R / 2))
    (eq_of_forall_nonvanishingGradSet_univ (f := 0) hsol q (R / 2))
    (isBounded_image_ball_of_continuous hu1.continuous q (R / 2))

/-- Corollary 1.6, part (v) (`f ≡ 0` on `TM \ 0_M`, classical). -/
theorem isConst_of_entire_part_v (hn : 2 ≤ Module.finrank ℝ E)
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
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) :
    ∃ c : ℝ, ∀ x : M, u x = c :=
  isConst_of_entire_part_v_minimal hn hρ hric hK hu1 hu3 (fun x hx ↦ by
    have hx_ne : mgradient I u x ≠ 0 := (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx).2
    rw [hsol x hx, hf0 x (mgradient I u x) hx_ne]) hgrowth

/-- Corollary 1.6, part (v) (minimal graph weak solution). -/
theorem isConst_of_entire_part_v_minimal_of_weak [SigmaCompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {p : M} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hweak : IsWeakMeanCurvatureSol I u 0 univ)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  refine isConst_of_entire_part_v_minimal hn hρ hric hK hu1 hu3 (fun x hx ↦ ?_) hgrowth
  exact (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol isOpen_univ hu1.contMDiffOn
    (hu3.of_le (by norm_num)) continuousOn_const hweak x hx).trans rfl

/-- Corollary 1.6, part (v) (`f ≡ 0` on `TM \ 0_M`, weak solution). -/
theorem isConst_of_entire_part_v_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hric : ∀ x : M, ∀ X : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x X X)
    (hK : ∀ x : M, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      -(ρ ^ 2) ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hf0 : ∀ x : M, ∀ ξ : TangentSpace I x, ξ ≠ 0 → f (TotalSpace.mk' E x ξ) = 0)
    (hu1 : ContMDiff I 𝓘(ℝ) 1 u)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u univ))
    (hweak : IsWeakMeanCurvatureSol I u f univ)
    (hgrowth : (fun R ↦ oscillationOn u (ball p R)) =o[atTop]
      fun R : ℝ ↦ if 0 < ρ then R ^ (1 / (2 : ℝ)) else R) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  refine isConst_of_entire_part_v_minimal hn hρ hric hK hu1 hu3 (fun x hx ↦ ?_) hgrowth
  have hf_cont : ContinuousOn f (slitTangentBundle I M) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun v hv ↦ ?_
    obtain ⟨w, ξ, rfl⟩ : ∃ w ξ, v = TotalSpace.mk' E w ξ := ⟨v.proj, v.2, rfl⟩
    exact hf0 w ξ (mk_mem_slitTangentBundle_iff.mp hv)
  have hx_ne : mgradient I u x ≠ 0 := (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hx).2
  exact (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol isOpen_univ hu1.contMDiffOn
    (hu3.of_le (by norm_num)) hf_cont hweak x hx).trans (hf0 x (mgradient I u x) hx_ne)

end Corollary2

end Papers.arxiv_2610_24745
