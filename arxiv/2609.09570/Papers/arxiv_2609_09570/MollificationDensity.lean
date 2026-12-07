/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Piersanti, "On the feasible set of a
   membrane shell under confinement. Smooth inactive admissible displacements are dense",
   arXiv:2609.09570v1, https://arxiv.org/abs/2609.09570v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09570.ProblemSetup

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mollification Density of Smooth Inactive Displacements

Formalizes Part `(vi)` of Paolo Piersanti's *On the feasible set of a membrane shell under
confinement. Smooth inactive admissible displacements are dense* (`arXiv:2609.09570v2`):
the set $\bm{U}_M^{(3)}(\omega) := \bm{\mathcal{D}}(\omega) \cap \bm{U}_M^{(2)}(\omega)$
is dense in $\bm{U}_M^{(2)}(\omega)$ with respect to the
$H^1_0(\omega) \times H^1_0(\omega) \times L^2(\omega)$ norm.

Rather than extending $\bm{\theta}$ outside $\overline{\omega}$ via Whitney's extension
theorem, the proof works entirely inside two nested compact thickenings
$K \subseteq K_1 \subseteq K_2 \subseteq \omega$, where $K \subseteq \omega$ is a compact
support of $\bm{\eta} \in \bm{U}_M^{(2)}(\omega)$. Outside $K_1$, the mollified displacement
vanishes identically and the confinement margin reduces to $\bm{\theta}(y) \cdot \bm{q}$;
inside $K_1$, every mollification ball $B(y, r_k)$ lies inside a convex ball
$\overline{B}(y, r_k) \subseteq K_2 \subseteq \omega$, where $\bm{\theta}$ and $\bm{a}^i$
are uniformly Lipschitz. Combining an $L^2$ kernel scale bound with uniform $L^2$ ball vanishing
yields the uniform strict confinement margin for sufficiently large $k$.

## Main declarations

- `Papers.arxiv_2609_09570.tendsto_uniform_ball_l2_sq`: uniform $L^2$ ball vanishing on
  $\mathbb{R}^2$.
- `Papers.arxiv_2609_09570.exists_tendsto_smoothInactiveSet_of_mem_compactSupportAdmissibleSet`:
  every $\bm{\eta} \in \bm{U}_M^{(2)}(\omega)$ is the limit of a sequence in
  $\bm{U}_M^{(3)}(\omega)$.
- `Papers.arxiv_2609_09570.compactSupportAdmissibleSet_subset_closure_smoothInactiveSet`:
  $\bm{U}_M^{(2)}(\omega) \subseteq \overline{\bm{U}_M^{(3)}(\omega)}$ in
  `MembraneDispSpace ω`.

## Source correspondence

Corresponds to Part `(vi)`, mollification estimates and interior density (lines 303--384 of
`paper.tex`, `arXiv:2609.09570v2`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TauCeti
open scoped Convolution Distributions ENNReal InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_09570

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. L² kernel scale bound and uniform L² ball vanishing -/

section KernelAndBallEstimates

private lemma rOut_mul_sqrt_integral_normed_sq_le (ψ : ContDiffBump (0 : ℝ²))
    (hR : ψ.rOut = 2 * ψ.rIn) :
    ψ.rOut * √(∫ z, (ψ.normed volume z) ^ 2) ≤
      2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1)) := by
  have hV₁_pos : 0 < (volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0 : ℝ²) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hVol_rIn :
      (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn) =
        (ψ.rOut / 2) ^ 2 * (volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1) := by
    rw [Measure.addHaar_real_closedBall' volume (0 : ℝ²) ψ.rIn_pos.le,
      finrank_euclideanSpace_fin, show ψ.rIn = ψ.rOut / 2 by linarith]
  have hint_sq : Integrable (fun z ↦ (ψ.normed volume z) ^ 2) volume :=
    (ψ.continuous_normed.pow 2).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport_normed.comp_left (zero_pow two_ne_zero))
  have hint_mul :
      Integrable (fun z ↦
        (1 / (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn)) * ψ.normed volume z)
        volume :=
    ψ.integrable_normed.const_mul _
  have hint_le :
      ∫ z, (ψ.normed volume z) ^ 2 ≤
        1 / (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn) := by
    calc ∫ z, (ψ.normed volume z) ^ 2
        ≤ ∫ z, (1 / (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn)) *
            ψ.normed volume z :=
          integral_mono hint_sq hint_mul fun z ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_right
              (ψ.normed_le_div_measure_closedBall_rIn volume z) (ψ.nonneg_normed z)
      _ = (1 / (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn)) *
            ∫ z, ψ.normed volume z := integral_const_mul _ _
      _ = 1 / (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn) := by
          rw [ψ.integral_normed, mul_one]
  have hrOut_pos : 0 < ψ.rOut := ψ.rOut_pos
  have h_eq :
      1 / (volume : Measure ℝ²).real (closedBall (0 : ℝ²) ψ.rIn) =
        (2 / (ψ.rOut * √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1)))) ^ 2 := by
    rw [hVol_rIn]
    field_simp
    rw [Real.sq_sqrt hV₁_pos.le]
  have hsqrt :
      √(∫ z, (ψ.normed volume z) ^ 2) ≤
        2 / (ψ.rOut * √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1))) := by
    calc √(∫ z, (ψ.normed volume z) ^ 2)
        ≤ √((2 / (ψ.rOut * √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1)))) ^ 2) :=
          Real.sqrt_le_sqrt (hint_le.trans_eq h_eq)
      _ = 2 / (ψ.rOut * √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1))) :=
          Real.sqrt_sq (by positivity)
  calc ψ.rOut * √(∫ z, (ψ.normed volume z) ^ 2)
      ≤ ψ.rOut * (2 / (ψ.rOut * √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1)))) :=
        mul_le_mul_of_nonneg_left hsqrt hrOut_pos.le
    _ = 2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1)) := by field_simp

/-- Uniform $L^2$ ball vanishing on $\mathbb{R}^2$: for every $f \in L^2(\mathbb{R}^2)$ and
$\varepsilon > 0$, there exists $r > 0$ such that $\sqrt{\int_{B(y, r)} |f|^2} < \varepsilon$
uniformly in $y \in \mathbb{R}^2$. -/
theorem tendsto_uniform_ball_l2_sq (f : Lp ℝ 2 (volume : Measure ℝ²)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y : ℝ², √(∫ w in ball y r, (f w) ^ 2) < ε := by
  obtain ⟨g, hg_cpt, hfg_norm, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨M, hM⟩ := hg_cpt.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ w : ℝ², |g w| ≤ M₀ := fun w ↦ by
    by_cases hw : w ∈ tsupport g
    · have hgw : ‖g w‖ ≤ M₀ := (hM w hw).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs] at hgw
    · rw [image_eq_zero_of_notMem_tsupport hw, abs_zero]
      exact hM₀_nonneg
  let V₀ : ℝ := (volume : Measure ℝ²).real (ball (0 : ℝ²) 1)
  have hV₀_pos : 0 < V₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ²) zero_lt_one).ne' measure_ball_lt_top.ne
  let r : ℝ := ε / (4 * (M₀ + 1) * √V₀)
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, fun y ↦ ?_⟩
  let B : Set ℝ² := ball y r
  let μB : Measure ℝ² := volume.restrict B
  have hVol_B : (volume : Measure ℝ²).real B = r ^ 2 * V₀ := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume y r,
      Measure.addHaar_real_closedBall volume y hr_pos.le, finrank_euclideanSpace_fin]
  have hf_B : MemLp (f : ℝ² → ℝ) 2 μB := (Lp.memLp f).restrict B
  have hg_B : MemLp g 2 μB := hg_mem.restrict B
  have hfg_B : MemLp ((f : ℝ² → ℝ) - g) 2 μB := hf_B.sub hg_B
  have hsq_eq : ∀ {h : ℝ² → ℝ} (hh : MemLp h 2 μB),
      ‖hh.toLp h‖ ^ 2 = ∫ w in B, (h w) ^ 2 := fun {h} hh ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with w hw
    simp [hw, sq]
  have hsplit : hf_B.toLp f = hfg_B.toLp ((f : ℝ² → ℝ) - g) + hg_B.toLp g := by
    apply Lp.ext
    filter_upwards [hf_B.coeFn_toLp,
      Lp.coeFn_add (hfg_B.toLp ((f : ℝ² → ℝ) - g)) (hg_B.toLp g),
      hfg_B.coeFn_toLp, hg_B.coeFn_toLp] with w h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.sub_apply, sub_add_cancel]
  have h1 : ‖hfg_B.toLp ((f : ℝ² → ℝ) - g)‖ ≤ ε / 2 := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hfg_norm)
  have h2_sq : ‖hg_B.toLp g‖ ^ 2 ≤ (ε / 4) ^ 2 := by
    rw [hsq_eq hg_B]
    have hg_int : Integrable (fun w ↦ (g w) ^ 2) μB := hg_B.integrable_sq
    have hc_int : Integrable (fun _ : ℝ² ↦ M₀ ^ 2) μB :=
      integrableOn_const (measure_ball_lt_top (x := y) (r := r)).ne
    have hbound : M₀ * (r * √V₀) ≤ ε / 4 := by
      dsimp [r]
      rw [show M₀ * (ε / (4 * (M₀ + 1) * √V₀) * √V₀) = (M₀ / (M₀ + 1)) * (ε / 4) by
        field_simp]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one (by linarith)).mpr (by linarith))
    calc ∫ w in B, (g w) ^ 2
        ≤ ∫ _ in B, M₀ ^ 2 := integral_mono hg_int hc_int fun w ↦ by
          nlinarith [hM₀ w, sq_abs (g w), abs_nonneg (g w)]
      _ = (volume : Measure ℝ²).real B * M₀ ^ 2 := by simp [Measure.real]
      _ = (M₀ * (r * √V₀)) ^ 2 := by
          rw [hVol_B, mul_pow, mul_pow, Real.sq_sqrt hV₀_pos.le]
          ring
      _ ≤ (ε / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
  have h2 : ‖hg_B.toLp g‖ ≤ ε / 4 := by
    nlinarith [norm_nonneg (hg_B.toLp g), show (0 : ℝ) ≤ ε / 4 by positivity]
  have hf_norm : √(∫ w in B, (f w) ^ 2) = ‖hf_B.toLp f‖ := by
    rw [← hsq_eq hf_B, Real.sqrt_sq (norm_nonneg _)]
  have htri : ‖hf_B.toLp f‖ ≤ ‖hfg_B.toLp ((f : ℝ² → ℝ) - g)‖ + ‖hg_B.toLp g‖ :=
    hsplit ▸ norm_add_le _ _
  rw [hf_norm]
  linarith

end KernelAndBallEstimates

/-! ### 2. Mollification of compactly supported functions and Sobolev convergence -/

section MollificationConvergence

local instance : ((volume : Measure ℝ²).restrict
    ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)).IsAddHaarMeasure := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  infer_instance

private lemma extendByZeroLp_ae_eq_indicator {ω : TopologicalSpace.Opens ℝ²} {K : Set ℝ²}
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (hvan : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → f y = 0) :
    K.indicator
      (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f :
        ℝ² → ℝ)
      =ᵐ[volume]
      (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f :
        ℝ² → ℝ) := by
  let extf := extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f
  have h_in : ∀ᵐ y ∂volume, y ∈ (ω : Set ℝ²) → y ∉ K → extf y = 0 := by
    have hrest : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), extf y = f y :=
      coeFn_extendByZeroLpₗᵢ_restrict ℝ ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f
    rw [ae_restrict_iff' ω.isOpen.measurableSet] at hrest hvan
    filter_upwards [hrest, hvan] with y hy_eq hy_van hyω hyK
    rw [hy_eq hyω, hy_van hyω hyK]
  have h_out : ∀ᵐ y ∂volume, y ∉ (ω : Set ℝ²) → extf y = 0 := by
    have h0 := (ae_restrict_iff' MeasurableSet.univ).1
      (ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ ω.isOpen.measurableSet.nullMeasurableSet
        (subset_univ _) f)
    filter_upwards [h0] with y hy hyω
    exact hy (mem_univ y) hyω
  filter_upwards [h_in, h_out] with y hy_in hy_out
  by_cases hyK : y ∈ K
  · exact indicator_of_mem hyK _
  · rw [indicator_of_notMem hyK]
    by_cases hyω : y ∈ (ω : Set ℝ²)
    · exact (hy_in hyω hyK).symm
    · exact (hy_out hyω).symm

private def mollifyTrunc {ω : TopologicalSpace.Opens ℝ²} (K : Set ℝ²)
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) : ℝ² → ℝ :=
  K.indicator
    (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f : ℝ² → ℝ)

private lemma memLp_mollifyTrunc {ω : TopologicalSpace.Opens ℝ²} {K : Set ℝ²} (hK : IsCompact K)
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) : MemLp (mollifyTrunc K f) 2 volume := by
  have hmem : MemLp
      (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f :
        ℝ² → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using
      Lp.memLp (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
        (subset_univ _) f)
  exact hmem.indicator hK.measurableSet.nullMeasurableSet

private lemma hasCompactSupport_mollifyTrunc {ω : TopologicalSpace.Opens ℝ²} {K : Set ℝ²}
    (hK : IsCompact K) (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) :
    HasCompactSupport (mollifyTrunc K f) :=
  HasCompactSupport.intro hK fun _ hx ↦ indicator_of_notMem hx _

private def mollifyFun {ω : TopologicalSpace.Opens ℝ²} (K : Set ℝ²)
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) (φ : ContDiffBump (0 : ℝ²)) : ℝ² → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifyTrunc K f

private lemma tsupport_mollifyFun_subset {ω : TopologicalSpace.Opens ℝ²} {K : Set ℝ²}
    (hK : IsCompact K) (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (φ : ContDiffBump (0 : ℝ²)) {r₁ : ℝ} (hr : φ.rOut ≤ r₁) :
    tsupport (mollifyFun K f φ) ⊆ cthickening r₁ K := by
  refine (ContDiffBump.tsupport_normed_convolution_subset (μ := volume) φ).trans ?_
  rintro x ⟨z, hz, w, hw, rfl⟩
  have hsupp_sub : Function.support (mollifyTrunc K f) ⊆ K := fun _ hx ↦
    by_contra fun hxK ↦ hx (indicator_of_notMem hxK _)
  have hwK : w ∈ K := (closure_minimal hsupp_sub hK.isClosed) hw
  have hz' : dist (z + w) w ≤ r₁ := by
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.mp hz).trans hr
  exact mem_cthickening_of_dist_le (z + w) w r₁ K hwK hz'

private def mollifyTestFun {ω : TopologicalSpace.Opens ℝ²} {K : Set ℝ²} (hK : IsCompact K)
    {r₁ : ℝ} (hK₁ω : cthickening r₁ K ⊆ (ω : Set ℝ²))
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) (φ : ContDiffBump (0 : ℝ²))
    (hr : φ.rOut ≤ r₁) : 𝓓(ω, ℝ) :=
  ⟨mollifyFun K f φ,
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed ((memLp_mollifyTrunc hK f).locallyIntegrable (by norm_num)),
    φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hasCompactSupport_mollifyTrunc hK f),
    (tsupport_mollifyFun_subset hK f φ hr).trans hK₁ω⟩

private lemma extendByZero_testFunctionLp_eq_normedBumpLp {ω : TopologicalSpace.Opens ℝ²}
    {K : Set ℝ²} (hK : IsCompact K) {r₁ : ℝ} (hK₁ω : cthickening r₁ K ⊆ (ω : Set ℝ²))
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (hvan : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → f y = 0)
    (φ : ContDiffBump (0 : ℝ²)) (hr : φ.rOut ≤ r₁) :
    extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (testFunctionLp 2 (mollifyTestFun hK hK₁ω f φ hr)) =
      normedBumpLp (by norm_num) φ (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²))
        (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f) := by
  let Φ := mollifyTestFun hK hK₁ω f φ hr
  let extf := extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f
  have hnu : (volume : Measure ℝ²).restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²) =
      volume := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  let tΦ : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)) := testFunctionLp (mu := volume) 2 Φ
  have hLHS :
      (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) tΦ :
        ℝ² → ℝ)
      =ᵐ[volume] mollifyFun K f φ := by
    have h1 := (ae_restrict_iff' MeasurableSet.univ).1
      (coeFn_extendByZeroLpₗᵢ ℝ ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) tΦ)
    have h1' :
        (extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) tΦ :
          ℝ² → ℝ)
        =ᵐ[volume] (ω : Set ℝ²).indicator (tΦ : ℝ² → ℝ) :=
      h1.mono fun x hx ↦ hx (mem_univ x)
    have htae : (tΦ : ℝ² → ℝ) =ᵐ[volume.restrict (ω : Set ℝ²)] Φ :=
      testFunctionLp_apply_ae (mu := volume) 2 Φ
    have h2 : (ω : Set ℝ²).indicator (tΦ : ℝ² → ℝ) =ᵐ[volume]
        (ω : Set ℝ²).indicator (Φ : ℝ² → ℝ) :=
      (ae_eq_restrict_iff_indicator_ae_eq ω.isOpen.measurableSet).mp htae
    have h3 : (ω : Set ℝ²).indicator (Φ : ℝ² → ℝ) = mollifyFun K f φ :=
      indicator_eq_self.2 ((subset_tsupport _).trans Φ.tsupport_subset)
    exact h1'.trans (h2.trans (EventuallyEq.of_eq h3))
  have htrunc_mem : MemLp (mollifyTrunc K f) 2
      ((volume : Measure ℝ²).restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)) :=
    (memLp_mollifyTrunc hK f).mono_measure Measure.restrict_le_self
  have hextf_eq : htrunc_mem.toLp (mollifyTrunc K f) = extf := by
    apply Lp.ext
    have hcoe : (htrunc_mem.toLp (mollifyTrunc K f) : ℝ² → ℝ) =ᵐ[volume] mollifyTrunc K f := by
      have h' := (ae_restrict_iff' MeasurableSet.univ).1 htrunc_mem.coeFn_toLp
      exact h'.mono fun x hx ↦ hx (mem_univ x)
    exact ae_restrict_of_ae (hcoe.trans (extendByZeroLp_ae_eq_indicator f hvan))
  have hRHS :
      (normedBumpLp (by norm_num) φ
        (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)) extf : ℝ² → ℝ)
      =ᵐ[volume] mollifyFun K f φ := by
    have hconv := normedBumpLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ∞) φ htrunc_mem
    rw [hextf_eq] at hconv
    have hconv' := (ae_restrict_iff' MeasurableSet.univ).1 hconv
    have hconv_ae : (normedBumpLp (by norm_num) φ
        (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)) extf : ℝ² → ℝ) =ᵐ[volume]
        (φ.normed (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume.restrict
            ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)] mollifyTrunc K f) :=
      hconv'.mono fun x hx ↦ hx (mem_univ x)
    have hconv_eq :
        (φ.normed (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume.restrict
            ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)] mollifyTrunc K f) =
          mollifyFun K f φ := by
      rw [hnu]
      rfl
    exact hconv_ae.trans (EventuallyEq.of_eq hconv_eq)
  apply Lp.ext
  exact ae_restrict_of_ae (hLHS.trans hRHS.symm)

private lemma tendsto_testFunctionLp_norm_sub {ω : TopologicalSpace.Opens ℝ²}
    {K : Set ℝ²} (hK : IsCompact K) {r₁ : ℝ} (hK₁ω : cthickening r₁ K ⊆ (ω : Set ℝ²))
    (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)))
    (hvan : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → f y = 0)
    {φ : ℕ → ContDiffBump (0 : ℝ²)} (hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0))
    (hφ_le : ∀ k, (φ k).rOut ≤ r₁) :
    Tendsto (fun k ↦ ‖testFunctionLp 2 (mollifyTestFun hK hK₁ω f (φ k) (hφ_le k)) - f‖)
      atTop (𝓝 0) := by
  let ext : Lp ℝ 2 (volume.restrict (ω : Set ℝ²)) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)) :=
    extendByZeroLpₗᵢ ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
  have hnorm : ∀ k,
      ‖testFunctionLp 2 (mollifyTestFun hK hK₁ω f (φ k) (hφ_le k)) - f‖ =
        ‖normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (φ k)
          (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²)) (ext f) - ext f‖ := by
    intro k
    rw [← ext.norm_map, map_sub,
      extendByZero_testFunctionLp_eq_normedBumpLp hK hK₁ω f hvan (φ k) (hφ_le k)]
  simp_rw [hnorm]
  exact tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hφ_tend (ext f))

private lemma w1p0_mollify_eq {ω : TopologicalSpace.Opens ℝ²}
    {K : Set ℝ²} (hK : IsCompact K) {r₁ : ℝ} (hK₁ω : cthickening r₁ K ⊆ (ω : Set ℝ²))
    (u : W1p0 volume ω 2)
    (hvan : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → W1p0.valueL u y = 0)
    (φ : ContDiffBump (0 : ℝ²)) (hr : φ.rOut ≤ r₁) :
    (W1p0.extendByZeroL (p := 2) (le_top : ω ≤ ⊤)
      ⟨W1p.ofTestFunctionₗ volume ω 2 (mollifyTestFun hK hK₁ω (W1p0.valueL u) φ hr),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩).1 =
      W1p.normedBumpL (by norm_num : (2 : ℝ≥0∞) ≠ ∞) φ
        (W1p0.extendByZeroL (p := 2) (le_top : ω ≤ ⊤) u).1 := by
  let u_top_w1p : W1p volume ⊤ 2 := (W1p0.extendByZeroL (p := 2) (le_top : ω ≤ ⊤) u).1
  have hval_utop : W1p.value u_top_w1p =
      extendByZeroLpₗᵢ (p := 2) ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
        (subset_univ _) (W1p0.valueL u) := by
    rw [W1p0.value_extendByZeroL (u := u), W1p0.valueL_apply]
  let Φ := mollifyTestFun hK hK₁ω (W1p0.valueL u) φ hr
  let w : W1p0 volume ω 2 :=
    ⟨W1p.ofTestFunctionₗ volume ω 2 Φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ⟩
  have hval_lhs : W1p.value (W1p0.extendByZeroL (p := 2) (le_top : ω ≤ ⊤) w).1 =
      extendByZeroLpₗᵢ (p := 2) ℝ volume ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (testFunctionLp 2 Φ) := by
    rw [W1p0.value_extendByZeroL]
    change extendByZeroLpₗᵢ _ _ _ _ (W1p.value (W1p.ofTestFunctionₗ volume ω 2 Φ)) = _
    rw [W1p.value_ofTestFunctionₗ]
  have hval_rhs :
      W1p.value (W1p.normedBumpL (by norm_num : (2 : ℝ≥0∞) ≠ ∞) φ u_top_w1p) =
        normedBumpLp (by norm_num) φ
          (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²))
          (extendByZeroLpₗᵢ (p := 2) ℝ volume ω.isOpen.measurableSet.nullMeasurableSet
            (subset_univ _) (W1p0.valueL u)) :=
    (W1p.value_normedBumpL (by norm_num : (2 : ℝ≥0∞) ≠ ∞) φ u_top_w1p).trans
      (congrArg (normedBumpLp (by norm_num) φ
        (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ²) : Set ℝ²))) hval_utop)
  exact W1p.ext_value (hval_lhs.trans
    ((extendByZero_testFunctionLp_eq_normedBumpLp hK hK₁ω (W1p0.valueL u) hvan φ hr).trans
      hval_rhs.symm))

private lemma w1p0_norm_sub_coe_gen {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : TopologicalSpace.Opens E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (x y : W1p0 mu Omega p) :
    ‖x - y‖ = ‖x.1 - y.1‖ :=
  (Submodule.norm_coe (x - y)).symm

private lemma tendsto_norm_sub_of_coe_tendsto_normedBump
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : TopologicalSpace.Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : ℕ → W1p0 mu Omega p} {u : W1p0 mu Omega p}
    {φ : ℕ → ContDiffBump (0 : E)} (hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0))
    (heq : ∀ k, (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) (f k)).1 =
      W1p.normedBumpL hp (φ k)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) u).1) :
    Tendsto (fun k ↦ ‖f k - u‖) atTop (𝓝 0) := by
  have ht_w1p : Tendsto (fun k ↦ ‖W1p.normedBumpL hp (φ k)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) u).1 -
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) u).1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (W1p.tendsto_normedBumpL hp hφ_tend
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) u).1)
  refine ht_w1p.congr fun k ↦ ?_
  rw [← heq k, ← w1p0_norm_sub_coe_gen,
    ← map_sub (W1p0.extendByZeroL (le_top : Omega ≤ ⊤)) (f k) u,
    W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤) (f k - u)]

private lemma tendsto_w1p0_testFunction_norm_sub {ω : TopologicalSpace.Opens ℝ²}
    {K : Set ℝ²} (hK : IsCompact K) {r₁ : ℝ} (hK₁ω : cthickening r₁ K ⊆ (ω : Set ℝ²))
    (u : W1p0 volume ω 2)
    (hvan : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → W1p0.valueL u y = 0)
    {φ : ℕ → ContDiffBump (0 : ℝ²)} (hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0))
    (hφ_le : ∀ k, (φ k).rOut ≤ r₁) :
    Tendsto (fun k ↦ ‖(⟨W1p.ofTestFunctionₗ volume ω 2
      (mollifyTestFun hK hK₁ω (W1p0.valueL u) (φ k) (hφ_le k)),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩ : W1p0 volume ω 2) - u‖) atTop (𝓝 0) :=
  tendsto_norm_sub_of_coe_tendsto_normedBump (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hφ_tend
    fun k ↦ w1p0_mollify_eq hK hK₁ω u hvan (φ k) (hφ_le k)

end MollificationConvergence

/-! ### 3. Confinement margin estimate and Part `(vi)` density theorem -/

section ConfinementAndDensity

private lemma integrable_sum_fin3 {μ : Measure ℝ²} {f : Fin 3 → ℝ² → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) μ) : Integrable (fun z ↦ ∑ i : Fin 3, f i z) μ := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_sum_fin3 {μ : Measure ℝ²} {f : Fin 3 → ℝ² → ℝ}
    (hf : ∀ i : Fin 3, Integrable (f i) μ) :
    ∫ z, ∑ i : Fin 3, f i z ∂μ = ∑ i : Fin 3, ∫ z, f i z ∂μ := by
  have h12 : ∫ z, (f 0 + f 1) z ∂μ = ∫ z, f 0 z ∂μ + ∫ z, f 1 z ∂μ :=
    integral_add (hf 0) (hf 1)
  have h123 : ∫ z, ((f 0 + f 1) + f 2) z ∂μ =
      ∫ z, (f 0 + f 1) z ∂μ + ∫ z, f 2 z ∂μ :=
    integral_add ((hf 0).add (hf 1)) (hf 2)
  simpa only [Fin.sum_univ_three, Pi.add_apply] using
    h123.trans (congrArg (· + ∫ z, f 2 z ∂μ) h12)

private lemma setIntegral_ball_normed_mul (φ : ContDiffBump (0 : ℝ²)) (f : ℝ² → ℝ) :
    ∫ z in ball (0 : ℝ²) φ.rOut, φ.normed volume z * f z = ∫ z, φ.normed volume z * f z := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  rw [← φ.support_normed_eq (μ := volume)] at hz
  rw [Function.notMem_support.mp hz, zero_mul]

private lemma setIntegral_ball_normed_one (φ : ContDiffBump (0 : ℝ²)) :
    ∫ z in ball (0 : ℝ²) φ.rOut, φ.normed volume z = 1 := by
  have h := setIntegral_ball_normed_mul φ (fun _ ↦ 1)
  simpa only [mul_one] using h.trans (by simpa only [mul_one] using φ.integral_normed)

private lemma mollify_pairing_eq_setIntegral {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {q : ℝ³} {η : MembraneDispSpace ω} {K : Set ℝ²} (hK : IsCompact K)
    (φ : ContDiffBump (0 : ℝ²)) (y : ℝ²) :
    ⟪θ y + ∑ i : Fin 3,
        mollifyFun K (dispValueLp η i) φ y • contravariantBasis θ ω y i, q⟫_ℝ =
      ∫ z in ball (0 : ℝ²) φ.rOut, φ.normed volume z * (⟪θ y, q⟫_ℝ +
        ∑ i : Fin 3, mollifyTrunc K (dispValueLp η i) (y - z) *
          ⟪contravariantBasis θ ω y i, q⟫_ℝ) := by
  let B : Set ℝ² := ball (0 : ℝ²) φ.rOut
  let ρ : ℝ² → ℝ := φ.normed volume
  let etaTilde : Fin 3 → ℝ² → ℝ := fun i ↦ mollifyTrunc K (dispValueLp η i)
  let a : ℝ² → Fin 3 → ℝ³ := contravariantBasis θ ω
  have hρ_mem : MemLp ρ 2 (volume.restrict B) :=
    (φ.continuous_normed.memLp_of_hasCompactSupport φ.hasCompactSupport_normed).restrict B
  have hρ_int : Integrable ρ (volume.restrict B) := φ.integrable_normed.integrableOn
  have hρ_ball : ∫ z in B, ρ z = 1 := setIntegral_ball_normed_one φ
  have hη_sub_mem : ∀ i : Fin 3, MemLp (fun z ↦ etaTilde i (y - z)) 2 (volume.restrict B) :=
    fun i ↦
      ((memLp_mollifyTrunc hK (dispValueLp η i)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume y)).restrict B
  have hg_eq : ∀ i : Fin 3,
      mollifyFun K (dispValueLp η i) φ y = ∫ z in B, ρ z * etaTilde i (y - z) := fun i ↦ by
    change (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] etaTilde i) y = _
    rw [convolution_lsmul]
    exact (setIntegral_ball_normed_mul φ fun z ↦ etaTilde i (y - z)).symm
  have hint_prod : ∀ i : Fin 3,
      Integrable (fun z ↦ ρ z * (etaTilde i (y - z) * ⟪a y i, q⟫_ℝ))
        (volume.restrict B) := fun i ↦ by
    simpa [mul_assoc] using (hρ_mem.integrable_mul (hη_sub_mem i)).mul_const ⟪a y i, q⟫_ℝ
  have h1 : ⟪θ y + ∑ i : Fin 3, mollifyFun K (dispValueLp η i) φ y • a y i, q⟫_ℝ =
      ⟪θ y, q⟫_ℝ + ∑ i : Fin 3, mollifyFun K (dispValueLp η i) φ y * ⟪a y i, q⟫_ℝ := by
    simp [inner_add_left, sum_inner, real_inner_smul_left]
  have h2 : ⟪θ y, q⟫_ℝ = ∫ z in B, ρ z * ⟪θ y, q⟫_ℝ := by
    rw [integral_mul_const, hρ_ball, one_mul]
  have h3 : ∀ i : Fin 3,
      mollifyFun K (dispValueLp η i) φ y * ⟪a y i, q⟫_ℝ =
        ∫ z in B, ρ z * (etaTilde i (y - z) * ⟪a y i, q⟫_ℝ) := fun i ↦ by
    rw [hg_eq i, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  calc ⟪θ y + ∑ i : Fin 3, mollifyFun K (dispValueLp η i) φ y • a y i, q⟫_ℝ
      = ⟪θ y, q⟫_ℝ + ∑ i : Fin 3, mollifyFun K (dispValueLp η i) φ y * ⟪a y i, q⟫_ℝ := h1
    _ = (∫ z in B, ρ z * ⟪θ y, q⟫_ℝ) +
          ∑ i : Fin 3, ∫ z in B, ρ z * (etaTilde i (y - z) * ⟪a y i, q⟫_ℝ) :=
        congrArg₂ (· + ·) h2 (Finset.sum_congr rfl fun i _ ↦ h3 i)
    _ = ∫ z in B, ρ z * ⟪θ y, q⟫_ℝ + ∑ i : Fin 3, ρ z * (etaTilde i (y - z) * ⟪a y i, q⟫_ℝ) := by
        rw [← integral_sum_fin3 hint_prod,
          ← integral_add (hρ_int.mul_const _) (integrable_sum_fin3 hint_prod)]
    _ = ∫ z in B, ρ z * (⟪θ y, q⟫_ℝ + ∑ i : Fin 3, etaTilde i (y - z) * ⟪a y i, q⟫_ℝ) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [mul_add, Finset.mul_sum]

private lemma mollify_ball_cauchy_schwarz {ω : TopologicalSpace.Opens ℝ²} {K : Set ℝ²}
    (hK : IsCompact K) (f : Lp ℝ 2 (volume.restrict (ω : Set ℝ²))) (φ : ContDiffBump (0 : ℝ²))
    (y : ℝ²) :
    ∫ z in ball (0 : ℝ²) φ.rOut, φ.normed volume z * |mollifyTrunc K f (y - z)| ≤
      √(∫ z, (φ.normed volume z) ^ 2) * √(∫ w in ball y φ.rOut, (mollifyTrunc K f w) ^ 2) := by
  let B : Set ℝ² := ball (0 : ℝ²) φ.rOut
  have hρ_mem : MemLp (φ.normed volume) 2 (volume.restrict B) :=
    (φ.continuous_normed.memLp_of_hasCompactSupport φ.hasCompactSupport_normed).restrict B
  have hsub_mem : MemLp (fun z ↦ mollifyTrunc K f (y - z)) 2 (volume.restrict B) :=
    ((memLp_mollifyTrunc hK f).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume y)).restrict B
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun z ↦ φ.nonneg_normed z)
    (ae_of_all _ fun z ↦ abs_nonneg (mollifyTrunc K f (y - z)))
    (by simpa only [ENNReal.ofReal_ofNat] using hρ_mem)
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hsub_mem.norm)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hholder
  have hρ_sq_eq : ∫ z in B, (φ.normed volume z) ^ 2 = ∫ z, (φ.normed volume z) ^ 2 := by
    simpa only [sq] using setIntegral_ball_normed_mul φ (φ.normed volume)
  have hf_sq_eq :
      ∫ z in B, (mollifyTrunc K f (y - z)) ^ 2 =
        ∫ w in ball y φ.rOut, (mollifyTrunc K f w) ^ 2 := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hind :
        B.indicator (fun z ↦ (mollifyTrunc K f (y - z)) ^ 2) =
          fun z ↦ (ball y φ.rOut).indicator (fun w ↦ (mollifyTrunc K f w) ^ 2) (y - z) := by
      ext z
      by_cases hz : z ∈ B
      · have hyz : y - z ∈ ball y φ.rOut := by simpa [B, mem_ball, dist_eq_norm] using hz
        simp [hz, hyz]
      · have hyz : y - z ∉ ball y φ.rOut := by simpa [B, mem_ball, dist_eq_norm] using hz
        simp [hz, hyz]
    rw [hind, integral_sub_left_eq_self]
  rw [hρ_sq_eq, hf_sq_eq] at hholder
  exact hholder

private lemma confinement_pointwise_lower {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {q : ℝ³} {K K₂ : Set ℝ²} {η : MembraneDispSpace ω} {δ₁ Lθ L_a r : ℝ}
    (hLθ : 0 ≤ Lθ) (hLa : 0 ≤ L_a) (hr : 0 ≤ r)
    (hLip : ∀ B : Set ℝ², Convex ℝ B → B ⊆ K₂ → ∀ y ∈ B, ∀ z ∈ B,
      ‖θ y - θ z‖ ≤ Lθ * ‖y - z‖ ∧
      ∀ i : Fin 3, ‖contravariantBasis θ ω y i - contravariantBasis θ ω z i‖ ≤ L_a * ‖y - z‖)
    {y z : ℝ²} (hball : closedBall y r ⊆ K₂) (hz : z ∈ ball (0 : ℝ²) r)
    (hδz : δ₁ ≤ ⟪θ (y - z), q⟫_ℝ +
      ∑ i : Fin 3, mollifyTrunc K (dispValueLp η i) (y - z) *
        ⟪contravariantBasis θ ω (y - z) i, q⟫_ℝ) :
    δ₁ - Lθ * ‖q‖ * r -
      L_a * ‖q‖ * r * ∑ i : Fin 3, |mollifyTrunc K (dispValueLp η i) (y - z)| ≤
      ⟪θ y, q⟫_ℝ + ∑ i : Fin 3,
        mollifyTrunc K (dispValueLp η i) (y - z) * ⟪contravariantBasis θ ω y i, q⟫_ℝ := by
  let etaTilde : Fin 3 → ℝ² → ℝ := fun i ↦ mollifyTrunc K (dispValueLp η i)
  let a : ℝ² → Fin 3 → ℝ³ := contravariantBasis θ ω
  have hz_le : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
  have hyz_ball : y - z ∈ closedBall y r := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hz_le
  obtain ⟨hθ_lip, ha_lip⟩ := hLip (closedBall y r) (convex_closedBall y r) hball
    y (mem_closedBall_self hr) (y - z) hyz_ball
  have hdiff_norm : ‖y - (y - z)‖ = ‖z‖ := by rw [sub_sub_cancel]
  have hθ_bd : -⟪θ y - θ (y - z), q⟫_ℝ ≤ Lθ * ‖q‖ * r := by
    calc -⟪θ y - θ (y - z), q⟫_ℝ
        = ⟪-(θ y - θ (y - z)), q⟫_ℝ := by rw [inner_neg_left]
      _ ≤ ‖-(θ y - θ (y - z))‖ * ‖q‖ := real_inner_le_norm _ _
      _ = ‖θ y - θ (y - z)‖ * ‖q‖ := by rw [norm_neg]
      _ ≤ (Lθ * ‖y - (y - z)‖) * ‖q‖ := mul_le_mul_of_nonneg_right hθ_lip (norm_nonneg _)
      _ ≤ (Lθ * r) * ‖q‖ := by
          rw [hdiff_norm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_le hLθ) (norm_nonneg _)
      _ = Lθ * ‖q‖ * r := by ring
  have ha_bd : ∀ i : Fin 3,
      -(etaTilde i (y - z) * ⟪a y i - a (y - z) i, q⟫_ℝ) ≤
        L_a * ‖q‖ * r * |etaTilde i (y - z)| := fun i ↦ by
    calc -(etaTilde i (y - z) * ⟪a y i - a (y - z) i, q⟫_ℝ)
        ≤ |etaTilde i (y - z) * ⟪a y i - a (y - z) i, q⟫_ℝ| := neg_le_abs _
      _ = |etaTilde i (y - z)| * |⟪a y i - a (y - z) i, q⟫_ℝ| := abs_mul _ _
      _ ≤ |etaTilde i (y - z)| * (‖a y i - a (y - z) i‖ * ‖q‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |etaTilde i (y - z)| * ((L_a * ‖y - (y - z)‖) * ‖q‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (ha_lip i) (norm_nonneg _)) (abs_nonneg _)
      _ ≤ |etaTilde i (y - z)| * ((L_a * r) * ‖q‖) := by
          rw [hdiff_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le hLa) (norm_nonneg _))
            (abs_nonneg _)
      _ = L_a * ‖q‖ * r * |etaTilde i (y - z)| := by ring
  have hid :
      ⟪θ y, q⟫_ℝ + ∑ i : Fin 3, etaTilde i (y - z) * ⟪a y i, q⟫_ℝ =
        (⟪θ (y - z), q⟫_ℝ + ∑ i : Fin 3, etaTilde i (y - z) * ⟪a (y - z) i, q⟫_ℝ) +
          ⟪θ y - θ (y - z), q⟫_ℝ +
          ∑ i : Fin 3, etaTilde i (y - z) * ⟪a y i - a (y - z) i, q⟫_ℝ := by
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum_ha :
      -(∑ i : Fin 3, etaTilde i (y - z) * ⟪a y i - a (y - z) i, q⟫_ℝ) ≤
        L_a * ‖q‖ * r * ∑ i : Fin 3, |etaTilde i (y - z)| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ ha_bd i
  linarith

private lemma confinement_lower_on_cthickening {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²}
    {q : ℝ³} {η : MembraneDispSpace ω} {K K₁ K₂ : Set ℝ²}
    (hK : IsCompact K) (hK₂ω : K₂ ⊆ (ω : Set ℝ²))
    {δ₁ Lθ L_a : ℝ} (hLθ : 0 ≤ Lθ) (hLa : 0 ≤ L_a)
    (hLip : ∀ B : Set ℝ², Convex ℝ B → B ⊆ K₂ → ∀ y ∈ B, ∀ z ∈ B,
      ‖θ y - θ z‖ ≤ Lθ * ‖y - z‖ ∧
      ∀ i : Fin 3, ‖contravariantBasis θ ω y i - contravariantBasis θ ω z i‖ ≤ L_a * ‖y - z‖)
    (hδ_ae : ∀ᵐ w ∂volume.restrict (ω : Set ℝ²), δ₁ ≤ confinementPairing θ ω q η w)
    (hvan : ∀ᵐ w ∂volume.restrict (ω : Set ℝ²), w ∉ K → ∀ i : Fin 3, dispValueLp η i w = 0)
    (φ : ContDiffBump (0 : ℝ²)) (hφ_rad : φ.rOut = 2 * φ.rIn)
    (hball_sub : ∀ y ∈ K₁, closedBall y φ.rOut ⊆ K₂)
    {y : ℝ²} (hy : y ∈ K₁) :
    δ₁ - Lθ * ‖q‖ * φ.rOut -
      L_a * ‖q‖ * (2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1))) *
        ∑ i : Fin 3, √(∫ w in ball y φ.rOut,
          (mollifyTrunc K (dispValueLp η i) w) ^ 2) ≤
      ⟪θ y + ∑ i : Fin 3,
        mollifyFun K (dispValueLp η i) φ y • contravariantBasis θ ω y i, q⟫_ℝ := by
  let r : ℝ := φ.rOut
  let B : Set ℝ² := ball (0 : ℝ²) r
  let ρ : ℝ² → ℝ := φ.normed volume
  let etaTilde : Fin 3 → ℝ² → ℝ := fun i ↦ mollifyTrunc K (dispValueLp η i)
  let a : ℝ² → Fin 3 → ℝ³ := contravariantBasis θ ω
  have hη_ae_ω : ∀ i : Fin 3, etaTilde i =ᵐ[volume.restrict (ω : Set ℝ²)] dispValueLp η i :=
    fun i ↦ by
      have h := extendByZeroLp_ae_eq_indicator (dispValueLp η i)
        (hvan.mono fun _ hw hnw ↦ hw hnw i)
      exact (h.filter_mono ae_restrict_le).trans
        (coeFn_extendByZeroLpₗᵢ_restrict ℝ ω.isOpen.measurableSet.nullMeasurableSet
          (subset_univ _) _)
  have hρ_mem : MemLp ρ 2 (volume.restrict B) :=
    (φ.continuous_normed.memLp_of_hasCompactSupport φ.hasCompactSupport_normed).restrict B
  have hρ_int : Integrable ρ (volume.restrict B) := φ.integrable_normed.integrableOn
  have hρ_ball : ∫ z in B, ρ z = 1 := setIntegral_ball_normed_one φ
  have hη_sub_mem : ∀ i : Fin 3, MemLp (fun z ↦ etaTilde i (y - z)) 2 (volume.restrict B) :=
    fun i ↦
      ((memLp_mollifyTrunc hK (dispValueLp η i)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume y)).restrict B
  have hδ_sub : ∀ᵐ z ∂volume.restrict B,
      δ₁ ≤ ⟪θ (y - z), q⟫_ℝ + ∑ i : Fin 3, etaTilde i (y - z) * ⟪a (y - z) i, q⟫_ℝ := by
    have hω_sub : ∀ᵐ w ∂volume.restrict (ω : Set ℝ²),
        δ₁ ≤ ⟪θ w, q⟫_ℝ + ∑ i : Fin 3, etaTilde i w * ⟪a w i, q⟫_ℝ := by
      filter_upwards [hδ_ae, hη_ae_ω 0, hη_ae_ω 1, hη_ae_ω 2] with w hw h0 h1 h2
      rw [confinementPairing_def, Fin.sum_univ_three] at hw
      simpa only [Fin.sum_univ_three, inner_add_left, real_inner_smul_left, h0, h1, h2] using hw
    rw [ae_restrict_iff' ω.isOpen.measurableSet] at hω_sub
    have hpre := (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving.ae hω_sub
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hpre] with z hz hzB
    exact hz (hK₂ω (hball_sub y hy (by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (mem_ball_zero_iff.mp hzB).le)))
  have hint_abs : ∀ i : Fin 3,
      Integrable (fun z ↦ ρ z * |etaTilde i (y - z)|) (volume.restrict B) := fun i ↦
    hρ_mem.integrable_mul (hη_sub_mem i).norm
  have hint_prod : ∀ i : Fin 3,
      Integrable (fun z ↦ ρ z * (etaTilde i (y - z) * ⟪a y i, q⟫_ℝ))
        (volume.restrict B) := fun i ↦ by
    simpa [mul_assoc] using (hρ_mem.integrable_mul (hη_sub_mem i)).mul_const ⟪a y i, q⟫_ℝ
  have hint_F :
      Integrable (fun z ↦
        ρ z * (δ₁ - Lθ * ‖q‖ * r) -
          L_a * ‖q‖ * r * ∑ i : Fin 3, (ρ z * |etaTilde i (y - z)|)) (volume.restrict B) :=
    (hρ_int.mul_const _).sub ((integrable_sum_fin3 hint_abs).const_mul _)
  have hint_RHS :
      Integrable (fun z ↦
        ρ z * (⟪θ y, q⟫_ℝ + ∑ i : Fin 3, etaTilde i (y - z) * ⟪a y i, q⟫_ℝ))
        (volume.restrict B) :=
    ((hρ_int.mul_const _).add (integrable_sum_fin3 hint_prod)).congr
      (ae_of_all _ fun z ↦ by simp only [mul_add, Finset.mul_sum]; rfl)
  have hmono :
      ∫ z in B, (ρ z * (δ₁ - Lθ * ‖q‖ * r) -
          L_a * ‖q‖ * r * ∑ i : Fin 3, (ρ z * |etaTilde i (y - z)|)) ≤
        ⟪θ y + ∑ i : Fin 3, mollifyFun K (dispValueLp η i) φ y • a y i, q⟫_ℝ := by
    rw [mollify_pairing_eq_setIntegral hK φ y]
    refine integral_mono_ae hint_F hint_RHS ?_
    filter_upwards [hδ_sub, ae_restrict_mem measurableSet_ball] with z hδz hzB
    have hpt := confinement_pointwise_lower hLθ hLa φ.rOut_pos.le hLip (hball_sub y hy) hzB hδz
    calc ρ z * (δ₁ - Lθ * ‖q‖ * r) -
          L_a * ‖q‖ * r * ∑ i : Fin 3, (ρ z * |etaTilde i (y - z)|)
        = ρ z * (δ₁ - Lθ * ‖q‖ * r -
            L_a * ‖q‖ * r * ∑ i : Fin 3, |etaTilde i (y - z)|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ρ z * (⟪θ y, q⟫_ℝ + ∑ i : Fin 3, etaTilde i (y - z) * ⟪a y i, q⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hpt (φ.nonneg_normed z)
  have hint_F_eq :
      ∫ z in B, (ρ z * (δ₁ - Lθ * ‖q‖ * r) -
          L_a * ‖q‖ * r * ∑ i : Fin 3, (ρ z * |etaTilde i (y - z)|)) =
        (δ₁ - Lθ * ‖q‖ * r) -
          L_a * ‖q‖ * r * ∑ i : Fin 3, ∫ z in B, ρ z * |etaTilde i (y - z)| := by
    rw [integral_sub (hρ_int.mul_const _) ((integrable_sum_fin3 hint_abs).const_mul _),
      integral_mul_const, hρ_ball, one_mul, integral_const_mul, integral_sum_fin3 hint_abs]
  have hker := rOut_mul_sqrt_integral_normed_sq_le φ hφ_rad
  have hsum_CS :
      L_a * ‖q‖ * r * ∑ i : Fin 3, ∫ z in B, ρ z * |etaTilde i (y - z)| ≤
        L_a * ‖q‖ * (2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1))) *
          ∑ i : Fin 3, √(∫ w in ball y r, (etaTilde i w) ^ 2) := by
    calc L_a * ‖q‖ * r * ∑ i : Fin 3, ∫ z in B, ρ z * |etaTilde i (y - z)|
        ≤ L_a * ‖q‖ * r *
            ∑ i : Fin 3, (√(∫ z, (ρ z) ^ 2) * √(∫ w in ball y r, (etaTilde i w) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ mollify_ball_cauchy_schwarz hK (dispValueLp η i) φ y)
            (mul_nonneg (mul_nonneg hLa (norm_nonneg _)) φ.rOut_pos.le)
      _ = (L_a * ‖q‖) * (r * √(∫ z, (ρ z) ^ 2)) *
            ∑ i : Fin 3, √(∫ w in ball y r, (etaTilde i w) ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (L_a * ‖q‖) * (2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1))) *
            ∑ i : Fin 3, √(∫ w in ball y r, (etaTilde i w) ^ 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hker (mul_nonneg hLa (norm_nonneg _)))
            (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      _ = L_a * ‖q‖ * (2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1))) *
            ∑ i : Fin 3, √(∫ w in ball y r, (etaTilde i w) ^ 2) := by ring
  linarith

/-- **Part `(vi)` of the main density theorem**: when `ω` is a bounded Lipschitz domain and `θ` is
a $C^3$ immersion on `closure ω` with `0 < ⟪θ y, q⟫_ℝ` on `closure ω`, every displacement
`η ∈ compactSupportAdmissibleSet θ ω q` is the `MembraneDispSpace ω`-limit of a sequence in
`smoothInactiveSet θ ω q`. -/
theorem exists_tendsto_smoothInactiveSet_of_mem_compactSupportAdmissibleSet
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ)
    {η : MembraneDispSpace ω} (hη : η ∈ compactSupportAdmissibleSet θ ω q) :
    ∃ ηSeq : ℕ → MembraneDispSpace ω,
      (∀ k, ηSeq k ∈ smoothInactiveSet θ ω q) ∧ Tendsto ηSeq atTop (𝓝 η) := by
  have hbdd : Bornology.IsBounded (ω : Set ℝ²) := (isBoundedLipschitzDomain_iff.mp hω).1
  obtain ⟨hsp, K, hK, hKω, hvan⟩ :=
    (mem_compactSupportAdmissibleSet_iff_exists_isCompact hbdd).mp hη
  obtain ⟨δ, hδ_pos, hδ_ae⟩ := mem_strictlyPositiveSet.mp hsp
  obtain ⟨m, hm_pos, hm_le⟩ :=
    exists_pos_le_of_forall_pos_on_closure hbdd ((hθ.continuousOn).inner continuousOn_const) hpos
  let δ₁ : ℝ := min δ m
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos hm_pos
  obtain ⟨r₁, hr₁_pos, hK₁ω⟩ := hK.exists_cthickening_subset_open ω.isOpen hKω
  let K₁ : Set ℝ² := cthickening r₁ K
  have hK₁ : IsCompact K₁ := hK.cthickening
  obtain ⟨r₂, hr₂_pos, hK₂ω⟩ := hK₁.exists_cthickening_subset_open ω.isOpen hK₁ω
  let K₂ : Set ℝ² := cthickening r₂ K₁
  have hK₂ : IsCompact K₂ := hK₁.cthickening
  let r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  let φ : ℕ → ContDiffBump (0 : ℝ²) := ContDiffBump.shrinking hr₀_pos
  have hφ_tend : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hr₀_pos
  have hφ_le_r₀ : ∀ k, (φ k).rOut ≤ r₀ := fun k ↦ by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self hr₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hφ_le_r₁ : ∀ k, (φ k).rOut ≤ r₁ := fun k ↦ (hφ_le_r₀ k).trans (min_le_left _ _)
  have hφ_le_r₂ : ∀ k, (φ k).rOut ≤ r₂ := fun k ↦ (hφ_le_r₀ k).trans (min_le_right _ _)
  obtain ⟨Lθ, L_a, hLθ, hLa, hLip⟩ :=
    exists_lipschitz_bound_on_compact_subset (n := 3) (by norm_num) hω hθ himm hK₂ hK₂ω
  let Φ : Fin 3 → ℕ → 𝓓(ω, ℝ) := fun i k ↦
    mollifyTestFun hK hK₁ω (dispValueLp η i) (φ k) (hφ_le_r₁ k)
  let Φ_triple : ℕ → 𝓓(ω, ℝ) × 𝓓(ω, ℝ) × 𝓓(ω, ℝ) := fun k ↦ (Φ 0 k, Φ 1 k, Φ 2 k)
  let ηSeq : ℕ → MembraneDispSpace ω := fun k ↦ ofTestFunctionTriple ω (Φ_triple k)
  have hconv : Tendsto ηSeq atTop (𝓝 η) := by
    rw [tendsto_membraneDispSpace_iff_norms]
    have ht0 : Tendsto (fun k ↦ ‖(ηSeq k).1 - η.1‖) atTop (𝓝 0) := by
      have hvan0 : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → W1p0.valueL η.1 y = 0 :=
        hvan.mono fun _ hy hnw ↦ hy hnw 0
      simpa [ηSeq, Φ_triple, Φ, ofTestFunctionTriple_apply, dispValueLp_zero] using
        tendsto_w1p0_testFunction_norm_sub hK hK₁ω η.1 hvan0 hφ_tend hφ_le_r₁
    have ht1 : Tendsto (fun k ↦ ‖(ηSeq k).2.1 - η.2.1‖) atTop (𝓝 0) := by
      have hvan1 : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → W1p0.valueL η.2.1 y = 0 :=
        hvan.mono fun _ hy hnw ↦ hy hnw 1
      simpa [ηSeq, Φ_triple, Φ, ofTestFunctionTriple_apply, dispValueLp_one] using
        tendsto_w1p0_testFunction_norm_sub hK hK₁ω η.2.1 hvan1 hφ_tend hφ_le_r₁
    have ht2 : Tendsto (fun k ↦ ‖(ηSeq k).2.2 - η.2.2‖) atTop (𝓝 0) := by
      have hvan2 : ∀ᵐ y ∂volume.restrict (ω : Set ℝ²), y ∉ K → dispValueLp η 2 y = 0 :=
        hvan.mono fun _ hy hnw ↦ hy hnw 2
      simpa [ηSeq, Φ_triple, Φ, ofTestFunctionTriple_apply, dispValueLp_two] using
        tendsto_testFunctionLp_norm_sub hK hK₁ω (dispValueLp η 2) hvan2 hφ_tend hφ_le_r₁
    exact ⟨ht0, ht1, ht2⟩
  let C_a : ℝ := L_a * ‖q‖ * (2 / √((volume : Measure ℝ²).real (closedBall (0 : ℝ²) 1)))
  have hCa_nonneg : 0 ≤ C_a := by positivity
  let vLp : Fin 3 → Lp ℝ 2 (volume : Measure ℝ²) := fun i ↦
    (memLp_mollifyTrunc hK (dispValueLp η i)).toLp (mollifyTrunc K (dispValueLp η i))
  have hv_ball : ∀ i : Fin 3, ∃ R > 0, ∀ y : ℝ²,
      √(∫ w in ball y R, (mollifyTrunc K (dispValueLp η i) w) ^ 2) < (δ₁ / 8) / (C_a + 1) := by
    intro i
    obtain ⟨R, hR_pos, hR_bd⟩ :=
      tendsto_uniform_ball_l2_sq (vLp i) (by positivity : 0 < (δ₁ / 8) / (C_a + 1))
    refine ⟨R, hR_pos, fun y ↦ ?_⟩
    have hcongr :
        ∫ w in ball y R, (mollifyTrunc K (dispValueLp η i) w) ^ 2 =
          ∫ w in ball y R, (vLp i w) ^ 2 := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [(memLp_mollifyTrunc hK (dispValueLp η i)).coeFn_toLp] with w hw
      rw [hw]
    rw [hcongr]
    exact hR_bd y
  choose R hR_pos hR_bd using hv_ball
  let R₀ : ℝ := min (R 0) (min (R 1) (R 2))
  have hR₀_pos : 0 < R₀ := lt_min (hR_pos 0) (lt_min (hR_pos 1) (hR_pos 2))
  have hev_R : ∀ᶠ k in atTop, (φ k).rOut ≤ R₀ :=
    hφ_tend.eventually (ge_mem_nhds hR₀_pos)
  have hev_θ : ∀ᶠ k in atTop, Lθ * ‖q‖ * (φ k).rOut ≤ δ₁ / 8 := by
    have ht : Tendsto (fun k ↦ Lθ * ‖q‖ * (φ k).rOut) atTop (𝓝 0) := by
      simpa only [mul_zero] using hφ_tend.const_mul (Lθ * ‖q‖)
    exact ht.eventually (ge_mem_nhds (by positivity : 0 < δ₁ / 8))
  obtain ⟨K₀, hK₀⟩ := (hev_R.and hev_θ).exists_forall_of_atTop
  refine ⟨fun k ↦ ηSeq (k + K₀), fun k ↦ ?_, hconv.comp (tendsto_add_atTop_nat K₀)⟩
  refine mem_smoothInactiveSet_iff_exists_testFunctionTriple.mpr
    ⟨Φ_triple (k + K₀), rfl, δ₁ / 2, by positivity, ?_⟩
  obtain ⟨hk_R, hk_θ⟩ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  filter_upwards [ae_restrict_mem ω.isOpen.measurableSet] with y hyω
  by_cases hyK₁ : y ∈ K₁
  · have hball_sub : ∀ w ∈ K₁, closedBall w (φ (k + K₀)).rOut ⊆ K₂ := fun w hw ↦
      (closedBall_subset_cthickening hw _).trans (cthickening_mono (hφ_le_r₂ (k + K₀)) K₁)
    have hδ_ae' : ∀ᵐ w ∂volume.restrict (ω : Set ℝ²), δ₁ ≤ confinementPairing θ ω q η w :=
      hδ_ae.mono fun _ hw ↦ (min_le_left δ m).trans hw
    have hlow := confinement_lower_on_cthickening hK hK₂ω hLθ hLa
      hLip hδ_ae' hvan (φ (k + K₀)) (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hr₀_pos (k + K₀))
      hball_sub hyK₁
    have hball_sum : ∀ i : Fin 3,
        √(∫ w in ball y (φ (k + K₀)).rOut, (mollifyTrunc K (dispValueLp η i) w) ^ 2) ≤
          (δ₁ / 8) / (C_a + 1) := by
      intro i
      have hsub_R : (φ (k + K₀)).rOut ≤ R i := by
        refine hk_R.trans ?_
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      have hint_R :
          IntegrableOn (fun w ↦ (mollifyTrunc K (dispValueLp η i) w) ^ 2) (ball y (R i)) volume :=
        ((memLp_mollifyTrunc hK (dispValueLp η i)).restrict _).integrable_sq
      have hmono_int :
          ∫ w in ball y (φ (k + K₀)).rOut, (mollifyTrunc K (dispValueLp η i) w) ^ 2 ≤
            ∫ w in ball y (R i), (mollifyTrunc K (dispValueLp η i) w) ^ 2 :=
        setIntegral_mono_set hint_R (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ h ↦ ball_subset_ball hsub_R h)
      exact ((Real.sqrt_le_sqrt hmono_int).trans_lt (hR_bd i y)).le
    have hsum_le :
        C_a * ∑ i : Fin 3,
            √(∫ w in ball y (φ (k + K₀)).rOut, (mollifyTrunc K (dispValueLp η i) w) ^ 2) ≤
          3 * (δ₁ / 8) := by
      calc C_a * ∑ i : Fin 3,
              √(∫ w in ball y (φ (k + K₀)).rOut, (mollifyTrunc K (dispValueLp η i) w) ^ 2)
          ≤ C_a * ∑ _i : Fin 3, ((δ₁ / 8) / (C_a + 1)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hball_sum i) hCa_nonneg
        _ = 3 * ((C_a / (C_a + 1)) * (δ₁ / 8)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ 3 * (δ₁ / 8) := by
            gcongr
            exact mul_le_of_le_one_left (by positivity)
              ((div_le_one (by linarith)).mpr (by linarith))
    have hΦ_eq : ∀ i : Fin 3,
        (Φ i (k + K₀) : ℝ² → ℝ) y = mollifyFun K (dispValueLp η i) (φ (k + K₀)) y :=
      fun _ ↦ rfl
    simp only [Φ_triple, hΦ_eq]
    rw [← Fin.sum_univ_three (fun i ↦
      mollifyFun K (dispValueLp η i) (φ (k + K₀)) y • contravariantBasis θ ω y i)]
    dsimp [C_a] at hsum_le
    linarith
  · have hΦ0 : ∀ i : Fin 3, (Φ i (k + K₀) : ℝ² → ℝ) y = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun hy_supp ↦
        hyK₁ (tsupport_mollifyFun_subset hK (dispValueLp η i) (φ (k + K₀))
          (hφ_le_r₁ (k + K₀)) hy_supp)
    simp only [Φ_triple, hΦ0, zero_smul, add_zero]
    exact (half_le_self hδ₁_pos.le).trans ((min_le_right δ m).trans (hm_le y (subset_closure hyω)))

/-- **Topological density corollary of Part `(vi)`**: `compactSupportAdmissibleSet θ ω q` is
contained in the closure of `smoothInactiveSet θ ω q` in `MembraneDispSpace ω`. -/
theorem compactSupportAdmissibleSet_subset_closure_smoothInactiveSet
    {θ : ℝ² → ℝ³} {ω : TopologicalSpace.Opens ℝ²} {q : ℝ³}
    (hω : IsBoundedLipschitzDomain (ω : Set ℝ²))
    (hθ : ContDiffOn ℝ 3 θ (closure (ω : Set ℝ²)))
    (himm : IsImmersionOn θ (closure (ω : Set ℝ²)))
    (hpos : ∀ y ∈ closure (ω : Set ℝ²), 0 < ⟪θ y, q⟫_ℝ) :
    compactSupportAdmissibleSet θ ω q ⊆ closure (smoothInactiveSet θ ω q) := fun _ hη ↦
  let ⟨_, hmem, htend⟩ :=
    exists_tendsto_smoothInactiveSet_of_mem_compactSupportAdmissibleSet hω hθ himm hpos hη
  mem_closure_of_tendsto htend (Eventually.of_forall hmem)

end ConfinementAndDensity

end Papers.arxiv_2609_09570

end
