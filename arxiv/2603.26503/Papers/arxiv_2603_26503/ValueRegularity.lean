module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import Papers.arxiv_2603_26503.ConicKKT
public import Papers.arxiv_2603_26503.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Metric Error Bounds, Aubin Property, and Value-Function Regularity

Establishes Robinson local metric error bounds and the Aubin (pseudo-Lipschitz) property for the
feasible set under RCQ, sequential inner semicontinuity of `feasibleSet`, closed-graph regularity
of `primalSol`, and continuity / local Lipschitz continuity of the optimal value function for
`arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `exists_local_error_bound_of_hasRCQ`, `hasAubinPropertyAt_feasibleSet_of_hasRCQ`: Robinson
  metric error bound and Aubin regularity of `feasibleSet` under RCQ.
- `isInnerSemicontinuous_feasibleSet`, `isInnerSemicontinuous_feasibleSet_of_standingAssumptions`:
  sequential inner semicontinuity of `feasibleSet`.
- `hasClosedGraph_primalSol`, `hasClosedGraph_primalSol_of_standingAssumptions`: closed-graph
  property of `primalSol`.
- `continuous_valueFun`, `continuous_valueFun_of_standingAssumptions`,
  `locallyLipschitz_valueFun`, `locallyLipschitz_valueFun_of_standingAssumptions`: continuity and
  local Lipschitz continuity of the value function.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Lemma A.1 (`paper.tex:1036–1038`), Lemma A.2 (`paper.tex:1057–1059`), Lemma A.3
    (`paper.tex:1078–1080`).
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal

namespace Papers.arxiv_2603_26503

private abbrev Eucl (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section ErrorBoundAndRegularity

private lemma infDist_properCone_eq_norm_polar_proj {m : ℕ} (K : ProperCone ℝ (Eucl m))
    (z : Eucl m) : Metric.infDist z (K : Set (Eucl m)) = ‖K.polar.proj z‖ := by
  have hsq : (1 / 2 : ℝ) * Metric.infDist z (K : Set (Eucl m)) ^ 2 =
      (1 / 2 : ℝ) * ‖K.polar.proj z‖ ^ 2 := by
    rw [← VariationalAnalysis.halfInfDistSq_def,
      VariationalAnalysis.halfInfDistSq_properCone_eq_half_norm_polar_proj_sq]
  have hd : 0 ≤ Metric.infDist z (K : Set (Eucl m)) := Metric.infDist_nonneg
  have hn : 0 ≤ ‖K.polar.proj z‖ := norm_nonneg _
  have hprod : (Metric.infDist z (K : Set (Eucl m)) - ‖K.polar.proj z‖) *
      (Metric.infDist z (K : Set (Eucl m)) + ‖K.polar.proj z‖) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hsub | hadd <;> linarith

private lemma mem_properCone_iff_polar_proj_eq_zero {m : ℕ} (K : ProperCone ℝ (Eucl m))
    {z : Eucl m} : z ∈ K ↔ K.polar.proj z = 0 := by
  rw [K.polar.proj_eq_zero_iff, K.polar_polar]

private lemma inner_self_polar_proj {m : ℕ} (K : ProperCone ℝ (Eucl m)) (z : Eucl m) :
    ⟪z, K.polar.proj z⟫_ℝ = ‖K.polar.proj z‖ ^ 2 := by
  calc ⟪z, K.polar.proj z⟫_ℝ
      = ⟪K.proj z + K.polar.proj z, K.polar.proj z⟫_ℝ := by rw [K.add_polar_proj_eq_self z]
    _ = ‖K.polar.proj z‖ ^ 2 := by
        rw [inner_add_left, K.inner_proj_polar_proj z, zero_add, real_inner_self_eq_norm_sq]

private lemma isClosed_feasibleSet {n q m : ℕ} {P : ParamConicProgram n q m}
    (hC : Continuous P.conC) (θ : Eucl q) : IsClosed (P.feasibleSet θ) := by
  rw [P.feasibleSet_def]
  exact P.coneK.isClosed.preimage
    (hC.comp (continuous_toJoint.comp (continuous_id.prodMk continuous_const)))

private lemma exists_rcq_adjoint_lower_bound {n q m : ℕ} {P : ParamConicProgram n q m}
    {xStar : Eucl n} {θStar : Eucl q} (hC : ContDiff ℝ 1 P.conC) (hRCQ : P.HasRCQ xStar θStar) :
    ∃ R > 0, ∃ δ₀ > 0, ∃ γ > 0,
      ∀ x ∈ Metric.closedBall xStar R, ∀ θ ∈ Metric.closedBall θStar δ₀, ∀ w : Eucl m,
        w = P.coneK.polar.proj (P.conC (toJoint x θ)) → w ≠ 0 →
        γ ≤ ‖(partialFDerivX P.conC x θ).adjoint ((‖w‖)⁻¹ • w)‖ := by
  by_contra! hnot
  have hex : ∀ k : ℕ, ∃ (x : Eucl n) (θ : Eucl q),
      x ∈ Metric.closedBall xStar ((1 : ℝ) / ((k : ℝ) + 1)) ∧
      θ ∈ Metric.closedBall θStar ((1 : ℝ) / ((k : ℝ) + 1)) ∧
      P.coneK.polar.proj (P.conC (toJoint x θ)) ≠ 0 ∧
      ‖(partialFDerivX P.conC x θ).adjoint
        ((‖P.coneK.polar.proj (P.conC (toJoint x θ))‖)⁻¹ •
          P.coneK.polar.proj (P.conC (toJoint x θ)))‖ < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    have hk : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    obtain ⟨x, hx, θ, hθ, w, rfl, hw, hlt⟩ := hnot _ hk _ hk _ hk
    exact ⟨x, θ, hx, hθ, hw, hlt⟩
  choose xSeq θSeq hx_ball hθ_ball hw_ne hadj_lt using hex
  set wSeq := fun k ↦ P.coneK.polar.proj (P.conC (toJoint (xSeq k) (θSeq k)))
  set αSeq := fun k ↦ (‖wSeq k‖)⁻¹ • wSeq k
  have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_lim : Tendsto xSeq atTop (𝓝 xStar) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ Metric.mem_closedBall.mp (hx_ball k)) hinv_lim
  have hθ_lim : Tendsto θSeq atTop (𝓝 θStar) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ Metric.mem_closedBall.mp (hθ_ball k)) hinv_lim
  have hα_sphere : ∀ k : ℕ, αSeq k ∈ Metric.sphere (0 : Eucl m) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne k))]
  obtain ⟨α, hα_sp, φ, hφ_mono, hα_lim⟩ :=
    (isCompact_sphere (0 : Eucl m) 1).tendsto_subseq hα_sphere
  have hα_norm : ‖α‖ = 1 := mem_sphere_zero_iff_norm.mp hα_sp
  have hα_pol : α ∈ P.coneK.polar :=
    P.coneK.polar.isClosed.mem_of_tendsto hα_lim <| Filter.Eventually.of_forall fun _ ↦
      P.coneK.polar.smul_mem (P.coneK.polar.proj_mem _) (inv_nonneg.mpr (norm_nonneg _))
  have hz_lim : Tendsto (fun k ↦ P.conC (toJoint (xSeq k) (θSeq k))) atTop
      (𝓝 (P.conC (toJoint xStar θStar))) :=
    (hC.continuous.tendsto _).comp
      (continuous_toJoint.tendsto _ |>.comp (hx_lim.prodMk_nhds hθ_lim))
  have hw_lim : Tendsto wSeq atTop (𝓝 0) := by
    have h0 := (mem_properCone_iff_polar_proj_eq_zero P.coneK).mp (P.hasRCQ_iff.mp hRCQ).1
    exact h0 ▸ (P.coneK.polar.continuous_proj.tendsto (P.conC (toJoint xStar θStar))).comp hz_lim
  have hcomp_eq : ∀ k : ℕ, ⟪P.conC (toJoint (xSeq k) (θSeq k)), αSeq k⟫_ℝ = ‖wSeq k‖ := fun k ↦ by
    dsimp only [αSeq]; rw [inner_smul_right, inner_self_polar_proj, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (hw_ne k))]
  have hcomp0 : ⟪P.conC (toJoint xStar θStar), α⟫_ℝ = 0 :=
    tendsto_nhds_unique ((hz_lim.comp hφ_mono.tendsto_atTop).inner hα_lim)
      (by
        have hw_norm0 : Tendsto (fun k ↦ ‖wSeq k‖) atTop (𝓝 0) := by
          simpa only [norm_zero] using hw_lim.norm
        have hcomp_sub : Tendsto (fun t ↦ ‖wSeq (φ t)‖) atTop (𝓝 0) :=
          hw_norm0.comp hφ_mono.tendsto_atTop
        exact hcomp_sub.congr fun j ↦ (hcomp_eq (φ j)).symm)
  have hadj_lim1 := ((continuous_partialFDerivX_adjoint hC).tendsto (xStar, θStar, α)).comp
    ((hx_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds
      ((hθ_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hα_lim))
  have hadj_lim2 := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hadj_lt (φ j)).le) (hinv_lim.comp hφ_mono.tendsto_atTop)
  have hα0 : α = 0 :=
    (P.hasRCQ_iff.mp hRCQ).2 α hα_pol hcomp0 (tendsto_nhds_unique hadj_lim1 hadj_lim2)
  rw [hα0, norm_zero] at hα_norm; norm_num at hα_norm

/-- Local Robinson metric error bound under `HasRCQ`: around `(xStar, θStar)`, `P.feasibleSet θ`
is nonempty and the distance to `P.feasibleSet θ` is linearly bounded by the cone-constraint
violation `Metric.infDist (P.conC (toJoint x θ)) P.coneK`. -/
theorem exists_local_error_bound_of_hasRCQ {n q m : ℕ} {P : ParamConicProgram n q m}
    {xStar : EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin q)}
    (hC : ContDiff ℝ 1 P.conC) (hRCQ : P.HasRCQ xStar θStar) :
    ∃ r > 0, ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ ∈ Metric.ball θStar δ, ∀ x ∈ Metric.ball xStar r,
        (P.feasibleSet θ).Nonempty ∧
          Metric.infDist x (P.feasibleSet θ) ≤ M * Metric.infDist
            (P.conC (toJoint x θ)) (P.coneK : Set (EuclideanSpace ℝ (Fin m))) := by
  let Kset : Set (Eucl m) := P.coneK
  obtain ⟨R, hR_pos, δ₀, hδ₀_pos, γ, hγ_pos, hlb⟩ := exists_rcq_adjoint_lower_bound hC hRCQ
  let M : ℝ := 2 / γ
  have hM_pos : 0 < M := div_pos zero_lt_two hγ_pos
  let viol : Eucl n × Eucl q → ℝ := fun p ↦ M * ‖P.coneK.polar.proj (P.conC (toJoint p.1 p.2))‖
  have hviol_cont : Continuous viol :=
    continuous_const.mul (P.coneK.polar.continuous_proj.norm.comp
      (hC.continuous.comp continuous_toJoint))
  have hviol_zero : viol (xStar, θStar) = 0 := by
    simp only [viol, (mem_properCone_iff_polar_proj_eq_zero P.coneK).mp (P.hasRCQ_iff.mp hRCQ).1,
      norm_zero, mul_zero]
  have hnhds : viol ⁻¹' Metric.ball 0 (R / 2) ∈ 𝓝 (xStar, θStar) :=
    hviol_cont.continuousAt.preimage_mem_nhds
      (by rw [hviol_zero]; exact Metric.ball_mem_nhds 0 (half_pos hR_pos))
  rw [nhds_prod_eq] at hnhds
  obtain ⟨U_x, hUx, U_θ, hUθ, hprod_sub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hUx
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hUθ
  refine ⟨min (R / 2) r₁, lt_min (half_pos hR_pos) hr₁_pos, min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos,
    M, hM_pos.le, fun θ hθ x hx ↦ ?_⟩
  let φ : Eucl n → ℝ := fun y ↦ ‖P.coneK.polar.proj (P.conC (toJoint y θ))‖
  have hφ_cont : Continuous φ :=
    P.coneK.polar.continuous_proj.norm.comp
      (hC.continuous.comp (continuous_toJoint.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨y, hy_le, hy_strict⟩ :=
    hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (half_pos hγ_pos) x
  have hdyx_le : dist y x ≤ M * φ x := by
    have h0 : 0 ≤ φ y := norm_nonneg _
    have h1 : (γ / 2) * dist y x ≤ φ x := by linarith
    calc dist y x = (2 / γ) * ((γ / 2) * dist y x) := by field_simp [hγ_pos.ne']
      _ ≤ M * φ x := mul_le_mul_of_nonneg_left h1 hM_pos.le
  have hMφ_lt : M * φ x < R / 2 := by
    have hmem : (x, θ) ∈ viol ⁻¹' Metric.ball 0 (R / 2) :=
      hprod_sub ⟨hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hx),
        hδ₁_sub (Metric.ball_subset_ball (min_le_right _ _) hθ)⟩
    rwa [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      Real.norm_of_nonneg (mul_nonneg hM_pos.le (norm_nonneg _))] at hmem
  have hy_ball : y ∈ Metric.closedBall xStar R := by
    rw [Metric.mem_closedBall]
    linarith [dist_triangle y x xStar,
      Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hx)]
  have hθ_ball : θ ∈ Metric.closedBall θStar δ₀ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hθ)
  have hφy_zero : φ y = 0 := by
    by_contra hφy_ne
    set w := P.coneK.polar.proj (P.conC (toJoint y θ))
    have hw_ne : w ≠ 0 := fun hw0 ↦ hφy_ne (by simp [φ, w, hw0])
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    set g := (partialFDerivX P.conC y θ).adjoint ((‖w‖)⁻¹ • w)
    have hg_ge : γ ≤ ‖g‖ := hlb y hy_ball θ hθ_ball w rfl hw_ne
    have hg_ne : g ≠ 0 := norm_ne_zero_iff.mp (hγ_pos.trans_le hg_ge).ne'
    have hCy : HasFDerivAt (fun z ↦ P.conC (toJoint z θ)) (partialFDerivX P.conC y θ) y := by
      rw [partialFDerivX_def]
      exact ((hC.differentiable one_ne_zero (toJoint y θ)).comp y
        (hasFDerivAt_toJoint_left y θ).differentiableAt).hasFDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ y - t • g) (-g) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ y - id t • g) (-((1 : ℝ) • g)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const g).const_sub y
      rwa [one_smul] at h0
    have hy0 : y - (0 : ℝ) • g = y := by simp
    have hCy0 : HasFDerivAt (fun z ↦ P.conC (toJoint z θ)) (partialFDerivX P.conC y θ)
        (y - (0 : ℝ) • g) := by rwa [hy0]
    have hC_ray : HasDerivAt (fun t : ℝ ↦ P.conC (toJoint (y - t • g) θ))
        (partialFDerivX P.conC y θ (-g)) 0 := by
      simpa only [Function.comp_def] using hCy0.comp_hasDerivAt (0 : ℝ) hray
    have hsq_ray : HasDerivAt
        (fun t : ℝ ↦ 2 * VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint (y - t • g) θ)))
        (2 * ⟪w, partialFDerivX P.conC y θ (-g)⟫_ℝ) 0 := by
      have hz0 : P.conC (toJoint (y - (0 : ℝ) • g) θ) = P.conC (toJoint y θ) := by rw [hy0]
      have hgrad := hasGradientAt_iff_hasFDerivAt.mp
        (VariationalAnalysis.hasGradientAt_halfInfDistSq_properCone P.coneK (P.conC (toJoint y θ)))
      have hgrad' : HasFDerivAt (VariationalAnalysis.halfInfDistSq Kset)
          (InnerProductSpace.toDual ℝ (Eucl m) w) (P.conC (toJoint (y - (0 : ℝ) • g) θ)) := by
        simpa only [hz0, Kset, w] using hgrad
      have hcomp1 : HasDerivAt
          (fun t : ℝ ↦ VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint (y - t • g) θ)))
          ⟪w, partialFDerivX P.conC y θ (-g)⟫_ℝ 0 := by
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad'.comp_hasDerivAt (0 : ℝ) hC_ray
      simpa using hcomp1.const_mul 2
    have hφ_eq : ∀ z, φ z =
        Real.sqrt (2 * VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint z θ))) := fun z ↦ by
      rw [VariationalAnalysis.halfInfDistSq_properCone_eq_half_norm_polar_proj_sq,
        show (2 : ℝ) * ((1 / 2 : ℝ) * ‖P.coneK.polar.proj (P.conC (toJoint z θ))‖ ^ 2) =
          ‖P.coneK.polar.proj (P.conC (toJoint z θ))‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
    have hval0 :
        2 * VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint (y - (0 : ℝ) • g) θ)) =
          ‖w‖ ^ 2 := by
      rw [hy0, VariationalAnalysis.halfInfDistSq_properCone_eq_half_norm_polar_proj_sq]; ring
    have hsqrt_ray : HasDerivAt (fun t : ℝ ↦ φ (y - t • g)) (-‖g‖ ^ 2) 0 := by
      rw [show (fun t : ℝ ↦ φ (y - t • g)) = fun t ↦
          Real.sqrt (2 * VariationalAnalysis.halfInfDistSq Kset (P.conC (toJoint (y - t • g) θ)))
        from funext fun t ↦ hφ_eq (y - t • g)]
      convert hsq_ray.sqrt (hval0 ▸ (sq_pos_of_pos hw_pos).ne') using 1
      rw [hval0, Real.sqrt_sq hw_pos.le, map_neg, inner_neg_right]
      have h := ContinuousLinearMap.adjoint_inner_left (partialFDerivX P.conC y θ) g ((‖w‖)⁻¹ • w)
      rw [show (partialFDerivX P.conC y θ).adjoint ((‖w‖)⁻¹ • w) = g from rfl,
        real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real] at h
      have hadj_in : ⟪w, partialFDerivX P.conC y θ g⟫_ℝ = ‖w‖ * ‖g‖ ^ 2 := by
        calc ⟪w, partialFDerivX P.conC y θ g⟫_ℝ
            = ‖w‖ * ((‖w‖)⁻¹ * ⟪w, partialFDerivX P.conC y θ g⟫_ℝ) := by field_simp [hw_pos.ne']
          _ = ‖w‖ * ‖g‖ ^ 2 := by rw [← h]
      rw [hadj_in]; field_simp [hw_pos.ne']
    have hslope_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (y - t • g) - φ y))
        (𝓝[>] (0 : ℝ)) (𝓝 (-‖g‖ ^ 2)) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hsqrt_ray).mono_left
        (nhdsWithin_mono (0 : ℝ) hsub)
      simpa using h
    have hslope_lb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        -(γ / 2) * ‖g‖ ≤ t⁻¹ * (φ (y - t • g) - φ y) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hne : y - t • g ≠ y := fun heq ↦
        (smul_eq_zero.mp (sub_eq_self.mp heq)).elim ht.ne' hg_ne
      have hst := hy_strict (y - t • g) hne
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at hst
      have hmul : -(t * ((γ / 2) * ‖g‖)) ≤ φ (y - t • g) - φ y := by linarith
      calc -(γ / 2) * ‖g‖ = t⁻¹ * -(t * ((γ / 2) * ‖g‖)) := by field_simp [ht.ne']
        _ ≤ t⁻¹ * (φ (y - t • g) - φ y) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.le)
    nlinarith [ge_of_tendsto hslope_lim hslope_lb]
  have hy_feas : y ∈ P.feasibleSet θ :=
    P.mem_feasibleSet_iff.mpr ((mem_properCone_iff_polar_proj_eq_zero P.coneK).mpr
      (norm_eq_zero.mp hφy_zero))
  refine ⟨⟨y, hy_feas⟩, ?_⟩
  rw [infDist_properCone_eq_norm_polar_proj]
  exact (Metric.infDist_le_dist_of_mem hy_feas).trans ((dist_comm x y).trans_le hdyx_le)

private lemma exists_lipschitzOnWith_of_isCompact {α β : Type*} [MetricSpace α] [MetricSpace β]
    {f : α → β} {S : Set α} (hf : LocallyLipschitz f) (hS : IsCompact S) :
    ∃ K : ℝ≥0, LipschitzOnWith K f S := by
  by_contra! hnot
  have hex : ∀ k : ℕ, ∃ p ∈ S ×ˢ S, (k : ℝ) * dist p.1 p.2 < dist (f p.1) (f p.2) := fun k ↦ by
    by_contra! hk
    exact hnot (k : ℝ≥0) (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa using hk (x, y) ⟨hx, hy⟩)
  choose p hpS hp_gt using hex
  obtain ⟨⟨a, b⟩, _, φ, hφ_mono, hφ_lim⟩ := (hS.prod hS).tendsto_subseq hpS
  by_cases hab : a = b
  · subst hab
    obtain ⟨K₀, U, hU, hLip₀⟩ := hf a
    have hUU : U ×ˢ U ∈ 𝓝 (a, a) := by rw [nhds_prod_eq]; exact prod_mem_prod hU hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_lim.eventually hUU)
    let j := max N (Nat.floor (K₀ : ℝ) + 1)
    have hjU := hN j (le_max_left _ _)
    have hle := hLip₀.dist_le_mul (p (φ j)).1 hjU.1 (p (φ j)).2 hjU.2
    have hgt := hp_gt (φ j)
    have hKj : (K₀ : ℝ) < (φ j : ℝ) :=
      (by push_cast; exact Nat.lt_floor_add_one (K₀ : ℝ) :
        (K₀ : ℝ) < (Nat.floor (K₀ : ℝ) + 1 : ℕ)).trans_le
        (Nat.cast_le.mpr ((le_max_right N _).trans (hφ_mono.id_le j)))
    have hd_pos : 0 < dist (p (φ j)).1 (p (φ j)).2 := by
      by_contra hd0
      have hd_eq := le_antisymm (not_lt.mp hd0) dist_nonneg
      rw [hd_eq, mul_zero, dist_eq_zero.mp hd_eq, dist_self] at hgt; exact lt_irrefl 0 hgt
    linarith [mul_lt_mul_of_pos_right hKj hd_pos]
  · have hd_pos : 0 < dist a b := dist_pos.mpr hab
    have hdist_lim :
        Tendsto (fun j ↦ dist (p (φ j)).1 (p (φ j)).2) atTop (𝓝 (dist a b)) :=
      (continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hf_lim :
        Tendsto (fun j ↦ dist (f (p (φ j)).1) (f (p (φ j)).2)) atTop (𝓝 (dist (f a) (f b))) :=
      ((hf.continuous.comp continuous_fst).dist
        (hf.continuous.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hdist_lim.eventually (lt_mem_nhds (half_lt_self hd_pos)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hf_lim.eventually (gt_mem_nhds (lt_add_one (dist (f a) (f b)))))
    let M : ℕ := Nat.floor ((dist (f a) (f b) + 1) / (dist a b / 2)) + 1
    let j := max (max N₁ N₂) M
    have h1 := hN₁ j ((le_max_left N₁ N₂).trans (le_max_left _ M))
    have h2 := hN₂ j ((le_max_right N₁ N₂).trans (le_max_left _ M))
    have hM_gt : (dist (f a) (f b) + 1) / (dist a b / 2) < (φ j : ℝ) :=
      (by dsimp [M]; push_cast; exact Nat.lt_floor_add_one _ :
        (dist (f a) (f b) + 1) / (dist a b / 2) < (M : ℝ)).trans_le
        (Nat.cast_le.mpr ((le_max_right _ M).trans (hφ_mono.id_le j)))
    have hprod_gt : dist (f a) (f b) + 1 < (φ j : ℝ) * dist (p (φ j)).1 (p (φ j)).2 := by
      calc dist (f a) (f b) + 1
          = ((dist (f a) (f b) + 1) / (dist a b / 2)) * (dist a b / 2) := by
              field_simp [(half_pos hd_pos).ne']
        _ < (φ j : ℝ) * dist (p (φ j)).1 (p (φ j)).2 :=
              mul_lt_mul'' hM_gt h1 (by positivity) (half_pos hd_pos).le
    linarith [hp_gt (φ j)]

private lemma dist_toJoint_le {n q : ℕ} (x₁ x₂ : Eucl n) (θ₁ θ₂ : Eucl q) :
    dist (toJoint x₁ θ₁) (toJoint x₂ θ₂) ≤ dist x₁ x₂ + dist θ₁ θ₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← toJoint_sub]
  have hsq : ‖toJoint (x₁ - x₂) (θ₁ - θ₂)‖ ^ 2 ≤ (‖x₁ - x₂‖ + ‖θ₁ - θ₂‖) ^ 2 := by
    rw [norm_toJoint_sq]; nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (θ₁ - θ₂)]
  nlinarith [norm_nonneg (toJoint (x₁ - x₂) (θ₁ - θ₂)),
    norm_nonneg (x₁ - x₂), norm_nonneg (θ₁ - θ₂)]

/-- Under `HasRCQ` at `(xStar, θStar)`, the feasible-set map `P.feasibleSet` satisfies the Aubin
(pseudo-Lipschitz) property at `(θStar, xStar)`. -/
theorem hasAubinPropertyAt_feasibleSet_of_hasRCQ {n q m : ℕ} {P : ParamConicProgram n q m}
    {xStar : EuclideanSpace ℝ (Fin n)} {θStar : EuclideanSpace ℝ (Fin q)}
    (hC : ContDiff ℝ 1 P.conC) (hRCQ : P.HasRCQ xStar θStar) :
    VariationalAnalysis.HasAubinPropertyAt P.feasibleSet θStar xStar := by
  obtain ⟨r, hr_pos, δ, hδ_pos, M, hM_nn, herr⟩ := exists_local_error_bound_of_hasRCQ hC hRCQ
  have hgraph_closed : IsClosed (SetValuedMap.graph P.feasibleSet) := by
    rw [show SetValuedMap.graph P.feasibleSet =
        (fun p : Eucl q × Eucl n ↦ P.conC (toJoint p.2 p.1)) ⁻¹' (P.coneK : Set (Eucl m)) from by
      ext ⟨θ, x⟩; simp [SetValuedMap.mem_graph_iff]]
    exact P.coneK.isClosed.preimage
      (hC.continuous.comp (continuous_toJoint.comp (continuous_snd.prodMk continuous_fst)))
  let K_box : Set (JointSpace n q) := Metric.closedBall (toJoint xStar θStar) (r + δ)
  obtain ⟨L_C, hLC⟩ := exists_lipschitzOnWith_of_isCompact (S := K_box)
    hC.locallyLipschitz (isCompact_closedBall (toJoint xStar θStar) (r + δ))
  rw [VariationalAnalysis.hasAubinPropertyAt_iff]
  refine ⟨SetValuedMap.mem_graph_iff.mpr (P.mem_feasibleSet_iff.mpr (P.hasRCQ_iff.mp hRCQ).1),
    ⟨Set.univ, Filter.univ_mem, by simpa using hgraph_closed⟩,
    Metric.ball θStar δ, Metric.ball_mem_nhds θStar hδ_pos,
    Metric.ball xStar r, Metric.ball_mem_nhds xStar hr_pos,
    M * (L_C : ℝ), mul_nonneg hM_nn L_C.coe_nonneg,
    fun θ₁ hθ₁ θ₂ hθ₂ x₁ ⟨hx₁_feas, hx₁_ball⟩ ↦ ?_⟩
  obtain ⟨hne₂, hinf_le⟩ := herr θ₂ hθ₂ x₁ hx₁_ball
  obtain ⟨x₂, hx₂_feas, hdist_eq⟩ :=
    (isClosed_feasibleSet hC.continuous θ₂).exists_infDist_eq_dist hne₂ x₁
  have hz₁_mem : toJoint x₁ θ₁ ∈ K_box := Metric.mem_closedBall.mpr <|
    (dist_toJoint_le x₁ xStar θ₁ θStar).trans
      (add_le_add (Metric.mem_ball.mp hx₁_ball).le (Metric.mem_ball.mp hθ₁).le)
  have hz₂_mem : toJoint x₁ θ₂ ∈ K_box := Metric.mem_closedBall.mpr <|
    (dist_toJoint_le x₁ xStar θ₂ θStar).trans
      (add_le_add (Metric.mem_ball.mp hx₁_ball).le (Metric.mem_ball.mp hθ₂).le)
  have hC_viol : Metric.infDist (P.conC (toJoint x₁ θ₂)) (P.coneK : Set (Eucl m)) ≤
      (L_C : ℝ) * ‖θ₁ - θ₂‖ := by
    calc Metric.infDist (P.conC (toJoint x₁ θ₂)) (P.coneK : Set (Eucl m))
        ≤ dist (P.conC (toJoint x₁ θ₂)) (P.conC (toJoint x₁ θ₁)) :=
          Metric.infDist_le_dist_of_mem (P.mem_feasibleSet_iff.mp hx₁_feas)
      _ ≤ (L_C : ℝ) * dist (toJoint x₁ θ₂) (toJoint x₁ θ₁) := hLC.dist_le_mul _ hz₂_mem _ hz₁_mem
      _ ≤ (L_C : ℝ) * (dist x₁ x₁ + dist θ₂ θ₁) :=
          mul_le_mul_of_nonneg_left (dist_toJoint_le x₁ x₁ θ₂ θ₁) L_C.coe_nonneg
      _ = (L_C : ℝ) * ‖θ₁ - θ₂‖ := by rw [dist_self, zero_add, dist_comm, dist_eq_norm]
  refine ⟨x₂, hx₂_feas, ?_⟩
  rw [← dist_eq_norm, ← hdist_eq]
  exact hinf_le.trans ((mul_le_mul_of_nonneg_left hC_viol hM_nn).trans_eq (by ring))

/-- Sequential inner semicontinuity of `P.feasibleSet` when `P.conC` is `C¹`, RCQ holds at every
feasible point, and every parameter has nonempty feasible set. -/
theorem isInnerSemicontinuous_feasibleSet {n q m : ℕ} {P : ParamConicProgram n q m}
    (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.feasibleSet θ).Nonempty) :
    IsInnerSemicontinuousMap P.feasibleSet := by
  rw [isInnerSemicontinuousMap_iff]
  intro θStar xStar θSeq hxStar hθ_lim
  obtain ⟨_, _, U, hU, V, hV, L, _, hlip⟩ :=
    VariationalAnalysis.hasAubinPropertyAt_iff.mp
      (hasAubinPropertyAt_feasibleSet_of_hasRCQ hC (hRCQ θStar xStar hxStar))
  have hex : ∀ k : ℕ, ∃ y ∈ P.feasibleSet (θSeq k),
      (θSeq k ∈ U → ‖xStar - y‖ ≤ L * ‖θStar - θSeq k‖) := fun k ↦ by
    by_cases hk : θSeq k ∈ U
    · obtain ⟨y, hy, hbd⟩ :=
        hlip θStar (mem_of_mem_nhds hU) (θSeq k) hk xStar ⟨hxStar, mem_of_mem_nhds hV⟩
      exact ⟨y, hy, fun _ ↦ hbd⟩
    · obtain ⟨y, hy⟩ := hne (θSeq k); exact ⟨y, hy, fun h ↦ (hk h).elim⟩
  choose ySeq hy_mem hy_bd using hex
  refine ⟨ySeq, tendsto_iff_dist_tendsto_zero.mpr ?_, hy_mem⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (by simpa using (tendsto_iff_dist_tendsto_zero.mp hθ_lim).const_mul L)
  filter_upwards [hθ_lim.eventually hU] with k hk
  rw [dist_comm, dist_eq_norm]; exact (hy_bd k hk).trans_eq (by rw [← dist_eq_norm, dist_comm])

/-- Sequential inner semicontinuity of `P.feasibleSet` under `StandingAssumptions`. -/
theorem isInnerSemicontinuous_feasibleSet_of_standingAssumptions {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    IsInnerSemicontinuousMap P.feasibleSet := by
  rw [standingAssumptions_iff] at h
  exact isInnerSemicontinuous_feasibleSet h.2.2.2.1 h.2.2.2.2.2.2.1 fun θ ↦
    let ⟨x, hx⟩ := h.2.2.2.2.2.2.2.1 θ; ⟨x, (P.mem_primalSol_iff.mp hx).1⟩

/-- Under continuity of `P.objF`, `C¹` regularity of `P.conC`, and RCQ on the feasible set, the
primal solution multifunction `P.primalSol` has a closed graph. -/
theorem hasClosedGraph_primalSol {n q m : ℕ} {P : ParamConicProgram n q m}
    (hF : Continuous P.objF) (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ) :
    HasClosedGraphMap P.primalSol := by
  rw [hasClosedGraphMap_iff, ← isSeqClosed_iff_isClosed]
  intro pSeq pStar hp_mem hp_lim
  have hθ_lim := (continuous_fst.tendsto pStar).comp hp_lim
  have hx_lim := (continuous_snd.tendsto pStar).comp hp_lim
  have hxStar_feas : pStar.2 ∈ P.feasibleSet pStar.1 :=
    P.mem_feasibleSet_iff.mpr <| P.coneK.isClosed.mem_of_tendsto
      ((hC.continuous.tendsto _).comp (continuous_toJoint.tendsto _ |>.comp
        (hx_lim.prodMk_nhds hθ_lim)))
      (Filter.Eventually.of_forall fun k ↦
        P.mem_feasibleSet_iff.mp (P.mem_primalSol_iff.mp (hp_mem k)).1)
  rw [Set.mem_ofPred_eq, P.mem_primalSol_iff]
  refine ⟨hxStar_feas, fun y hy_feas ↦ ?_⟩
  obtain ⟨_, _, U, hU, V, hV, L, _, hlip⟩ :=
    VariationalAnalysis.hasAubinPropertyAt_iff.mp
      (hasAubinPropertyAt_feasibleSet_of_hasRCQ hC (hRCQ pStar.1 y hy_feas))
  have hex : ∀ k : ℕ, ∃ z ∈ P.feasibleSet (pSeq k).1,
      ((pSeq k).1 ∈ U → ‖y - z‖ ≤ L * ‖pStar.1 - (pSeq k).1‖) := fun k ↦ by
    by_cases hk : (pSeq k).1 ∈ U
    · obtain ⟨z, hz, hbd⟩ :=
        hlip pStar.1 (mem_of_mem_nhds hU) (pSeq k).1 hk y ⟨hy_feas, mem_of_mem_nhds hV⟩
      exact ⟨z, hz, fun _ ↦ hbd⟩
    · exact ⟨(pSeq k).2, (P.mem_primalSol_iff.mp (hp_mem k)).1, fun h ↦ (hk h).elim⟩
  choose ySeq hySeq_feas hySeq_bd using hex
  have hySeq_lim : Tendsto ySeq atTop (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (by simpa using (tendsto_iff_dist_tendsto_zero.mp hθ_lim).const_mul L)
    filter_upwards [hθ_lim.eventually hU] with k hk
    rw [dist_comm, dist_eq_norm]; exact (hySeq_bd k hk).trans_eq (by rw [← dist_eq_norm, dist_comm])
  exact le_of_tendsto_of_tendsto'
    ((hF.tendsto _).comp (continuous_toJoint.tendsto _ |>.comp (hx_lim.prodMk_nhds hθ_lim)))
    ((hF.tendsto _).comp (continuous_toJoint.tendsto _ |>.comp (hySeq_lim.prodMk_nhds hθ_lim)))
    fun k ↦ (P.mem_primalSol_iff.mp (hp_mem k)).2 (ySeq k) (hySeq_feas k)

/-- Closed-graph property of `P.primalSol` under `StandingAssumptions`. -/
theorem hasClosedGraph_primalSol_of_standingAssumptions {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    HasClosedGraphMap P.primalSol := by
  rw [standingAssumptions_iff] at h
  exact hasClosedGraph_primalSol (isPaperConservativeField_iff.mp h.1).1.continuous
    h.2.2.2.1 h.2.2.2.2.2.2.1

/-- Continuity of the optimal value function `P.valueFun` under continuity of `P.objF`, `C¹`
constraints, RCQ on the feasible set, and nonempty locally bounded primal solutions. -/
theorem continuous_valueFun {n q m : ℕ} {P : ParamConicProgram n q m}
    (hF : Continuous P.objF) (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty)
    (hbdd : IsLocallyBoundedMap P.primalSol) :
    Continuous P.valueFun := by
  have hclosed := hasClosedGraphMap_iff.mp (hasClosedGraph_primalSol hF hC hRCQ)
  rw [continuous_iff_continuousAt]
  intro θStar
  refine tendsto_iff_seq_tendsto.mpr fun θSeq hθ_lim ↦ ?_
  choose xSeq hxSeq using fun k ↦ hne (θSeq k)
  obtain ⟨U, hU, R, _, hR_bd⟩ := isLocallyBoundedMap_iff.mp hbdd θStar
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hθ_lim.eventually hU)
  by_contra hnot_lim
  obtain ⟨V, hV_nhds, hfreq⟩ :=
    Filter.not_tendsto_iff_exists_frequently_notMem.mp hnot_lim
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := exists_strictMono_of_frequently hfreq N
  have hx_cb : ∀ j, xSeq (ψ j) ∈ Metric.closedBall (0 : Eucl n) R := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_bd (θSeq (ψ j)) (hN (ψ j) (hψ_prop j).1) (xSeq (ψ j)) (hxSeq (ψ j))
  obtain ⟨xBar, _, χ, hχ_mono, hx_sub_lim⟩ :=
    (isCompact_closedBall (0 : Eucl n) R).tendsto_subseq hx_cb
  have hθ_sub_lim := hθ_lim.comp (hψ_mono.comp hχ_mono).tendsto_atTop
  have hxBar_sol : xBar ∈ P.primalSol θStar :=
    hclosed.mem_of_tendsto (hθ_sub_lim.prodMk_nhds hx_sub_lim)
      (Filter.Eventually.of_forall fun j ↦ hxSeq (ψ (χ j)))
  have hval_lim : Tendsto (fun j ↦ P.valueFun (θSeq (ψ (χ j)))) atTop (𝓝 (P.valueFun θStar)) := by
    rw [show (fun j ↦ P.valueFun (θSeq (ψ (χ j)))) =
        fun j ↦ P.objF (toJoint (xSeq (ψ (χ j))) (θSeq (ψ (χ j)))) from
      funext fun j ↦ P.valueFun_eq_of_mem_primalSol (hxSeq (ψ (χ j))),
      P.valueFun_eq_of_mem_primalSol hxBar_sol]
    exact (hF.tendsto _).comp (continuous_toJoint.tendsto _ |>.comp
      (hx_sub_lim.prodMk_nhds hθ_sub_lim))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hval_lim.eventually hV_nhds)
  exact (hψ_prop (χ J)).2 (hJ J le_rfl)

/-- Continuity of `P.valueFun` under `StandingAssumptions`. -/
theorem continuous_valueFun_of_standingAssumptions {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    Continuous P.valueFun := by
  rw [standingAssumptions_iff] at h
  exact continuous_valueFun (isPaperConservativeField_iff.mp h.1).1.continuous
    h.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

/-- Local Lipschitz continuity of the optimal value function `P.valueFun` under local Lipschitz
continuity of `P.objF`, `C¹` constraints, RCQ on the feasible set, and nonempty locally bounded
primal solutions. -/
theorem locallyLipschitz_valueFun {n q m : ℕ} {P : ParamConicProgram n q m}
    (hF : LocallyLipschitz P.objF) (hC : ContDiff ℝ 1 P.conC)
    (hRCQ : ∀ θ x, x ∈ P.feasibleSet θ → P.HasRCQ x θ)
    (hne : ∀ θ, (P.primalSol θ).Nonempty)
    (hbdd : IsLocallyBoundedMap P.primalSol) :
    LocallyLipschitz P.valueFun := by
  have hclosed := hasClosedGraphMap_iff.mp (hasClosedGraph_primalSol hF.continuous hC hRCQ)
  intro θStar
  obtain ⟨U₀, hU₀, R, _, hR_bd⟩ := isLocallyBoundedMap_iff.mp hbdd θStar
  obtain ⟨δ₀_raw, hδ₀_raw_pos, hδ₀_raw_sub⟩ := Metric.mem_nhds_iff.mp hU₀
  let δ₀ : ℝ := δ₀_raw / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hδ₀_raw_pos
  have hcb_sub : Metric.closedBall θStar δ₀ ⊆ U₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hδ₀_raw_pos)).trans hδ₀_raw_sub
  have hsol_compact : IsCompact (P.primalSol θStar) :=
    Metric.isCompact_of_isClosed_isBounded
      (hclosed.preimage (continuous_const.prodMk continuous_id))
      (isBounded_closedBall.subset fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hR_bd θStar (mem_of_mem_nhds hU₀) x hx)
  choose rFn hr_pos δFn hδ_pos MFn hM_nn herrFn using fun x : P.primalSol θStar ↦
    exists_local_error_bound_of_hasRCQ hC (hRCQ θStar x.1 (P.mem_primalSol_iff.mp x.2).1)
  obtain ⟨s, hs_cov⟩ := hsol_compact.elim_finite_subcover
    (fun x : P.primalSol θStar ↦ Metric.ball x.1 (rFn x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  set W : Set (Eucl n) := ⋃ x ∈ s, Metric.ball x.1 (rFn x)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hδ₁_ex : ∃ δ₁ > 0, δ₁ ≤ δ₀ ∧ ∀ θ ∈ Metric.ball θStar δ₁, P.primalSol θ ⊆ W := by
    by_contra! hnot
    have hex : ∀ k : ℕ, ∃ θ x, θ ∈ Metric.ball θStar (min δ₀ ((1 : ℝ) / ((k : ℝ) + 1))) ∧
        x ∈ P.primalSol θ ∧ x ∉ W := fun k ↦ by
      have hk_pos : 0 < min δ₀ ((1 : ℝ) / ((k : ℝ) + 1)) := lt_min hδ₀_pos (by positivity)
      obtain ⟨θ, hθ, hnotW⟩ := by
        simpa only [not_forall, exists_prop] using
          hnot (min δ₀ ((1 : ℝ) / ((k : ℝ) + 1))) hk_pos (min_le_left _ _)
      obtain ⟨x, hx_sol, hx_notW⟩ := Set.not_subset.mp hnotW
      exact ⟨θ, x, hθ, hx_sol, hx_notW⟩
    choose θSeq xSeq hθ_ball hx_sol hx_notW using hex
    have hθ_lim : Tendsto θSeq atTop (𝓝 θStar) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (Metric.mem_ball.mp (hθ_ball k)).le.trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hx_cb : ∀ k, xSeq k ∈ Metric.closedBall (0 : Eucl n) R := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bd (θSeq k) (hcb_sub (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (min_le_left _ _) (hθ_ball k)))) (xSeq k) (hx_sol k)
    obtain ⟨xBar, _, φ, hφ_mono, hx_lim⟩ :=
      (isCompact_closedBall (0 : Eucl n) R).tendsto_subseq hx_cb
    have hxBar_W : xBar ∈ W := hs_cov <| hclosed.mem_of_tendsto
      ((hθ_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hx_lim)
      (Filter.Eventually.of_forall fun j ↦ hx_sol (φ j))
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hx_lim.eventually (hW_open.mem_nhds hxBar_W))
    exact hx_notW (φ J) (hJ J le_rfl)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_sub⟩ := hδ₁_ex
  obtain ⟨x₀, hx₀⟩ := hne θStar
  obtain ⟨i₀, hi₀_mem, _⟩ := Set.mem_iUnion₂.mp (hs_cov hx₀)
  have hs_ne : s.Nonempty := ⟨i₀, hi₀_mem⟩
  let δ₂ : ℝ := s.inf' hs_ne δFn
  let M : ℝ := s.sup' hs_ne MFn
  have hM_nn' : 0 ≤ M := (hM_nn i₀).trans (Finset.le_sup' MFn hi₀_mem)
  let K_F : Set (JointSpace n q) := Metric.closedBall (toJoint 0 θStar) (R + 1 + δ₀)
  obtain ⟨L_C, hLC⟩ := exists_lipschitzOnWith_of_isCompact (S := K_F)
    hC.locallyLipschitz (isCompact_closedBall _ _)
  obtain ⟨L_F, hLF⟩ := exists_lipschitzOnWith_of_isCompact (S := K_F)
    hF (isCompact_closedBall _ _)
  let δ₃ : ℝ := 1 / (2 * (M * (L_C : ℝ) + 1))
  let δ : ℝ := min (min δ₁ δ₂) δ₃
  have hδ_ball_pos : 0 < δ := lt_min
    (lt_min hδ₁_pos ((Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hδ_pos i))
    (div_pos zero_lt_one (by positivity))
  let L_val : ℝ := (L_F : ℝ) * (M * (L_C : ℝ) + 1)
  have hL_val_nn : 0 ≤ L_val := by positivity
  refine ⟨⟨L_val, hL_val_nn⟩, Metric.ball θStar δ, Metric.ball_mem_nhds θStar hδ_ball_pos,
    LipschitzOnWith.of_le_add_mul ⟨L_val, hL_val_nn⟩ fun θ₂ hθ₂ θ₁ hθ₁ ↦ ?_⟩
  obtain ⟨x₁, hx₁_sol⟩ := hne θ₁
  have hθ₁_δ₁ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hθ₁
  have hθ₂_δ₁ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hθ₂
  have hθ₁_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ₁_le hθ₁_δ₁)
  have hθ₂_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hδ₁_le hθ₂_δ₁)
  have hx₁_norm : ‖x₁‖ ≤ R := hR_bd θ₁ (hcb_sub hθ₁_cb) x₁ hx₁_sol
  obtain ⟨i, hi_s, hx₁_bi⟩ := Set.mem_iUnion₂.mp (hδ₁_sub θ₁ hθ₁_δ₁ hx₁_sol)
  have hθ₂_δi : θ₂ ∈ Metric.ball θStar (δFn i) := Metric.ball_subset_ball
    (((min_le_left _ _).trans (min_le_right _ _)).trans (Finset.inf'_le δFn hi_s)) hθ₂
  obtain ⟨hne₂, hinf_le⟩ := herrFn i θ₂ hθ₂_δi x₁ hx₁_bi
  obtain ⟨x₂, hx₂_feas, hdist_eq⟩ :=
    (isClosed_feasibleSet hC.continuous θ₂).exists_infDist_eq_dist hne₂ x₁
  have hw₁_KF : toJoint x₁ θ₁ ∈ K_F := Metric.mem_closedBall.mpr <|
    (dist_toJoint_le x₁ 0 θ₁ θStar).trans
      (by rw [dist_zero_right]; linarith [Metric.mem_closedBall.mp hθ₁_cb])
  have hw₁₂_KF : toJoint x₁ θ₂ ∈ K_F := Metric.mem_closedBall.mpr <|
    (dist_toJoint_le x₁ 0 θ₂ θStar).trans
      (by rw [dist_zero_right]; linarith [Metric.mem_closedBall.mp hθ₂_cb])
  have hC_viol : Metric.infDist (P.conC (toJoint x₁ θ₂)) (P.coneK : Set (Eucl m)) ≤
      (L_C : ℝ) * dist θ₂ θ₁ := by
    have hx₁_feas : x₁ ∈ P.feasibleSet θ₁ := (P.mem_primalSol_iff.mp hx₁_sol).1
    calc Metric.infDist (P.conC (toJoint x₁ θ₂)) (P.coneK : Set (Eucl m))
        ≤ dist (P.conC (toJoint x₁ θ₂)) (P.conC (toJoint x₁ θ₁)) :=
          Metric.infDist_le_dist_of_mem (P.mem_feasibleSet_iff.mp hx₁_feas)
      _ ≤ (L_C : ℝ) * dist (toJoint x₁ θ₂) (toJoint x₁ θ₁) := hLC.dist_le_mul _ hw₁₂_KF _ hw₁_KF
      _ ≤ (L_C : ℝ) * (dist x₁ x₁ + dist θ₂ θ₁) :=
          mul_le_mul_of_nonneg_left (dist_toJoint_le x₁ x₁ θ₂ θ₁) L_C.coe_nonneg
      _ = (L_C : ℝ) * dist θ₂ θ₁ := by rw [dist_self, zero_add]
  have hdx_le : dist x₂ x₁ ≤ M * (L_C : ℝ) * dist θ₂ θ₁ := by
    rw [dist_comm, ← hdist_eq]
    exact hinf_le.trans ((mul_le_mul (Finset.le_sup' MFn hi_s) hC_viol
      Metric.infDist_nonneg hM_nn').trans_eq (by ring))
  have hdθ_lt : dist θ₂ θ₁ ≤ 2 * δ₃ := by
    linarith [dist_triangle_right θ₂ θ₁ θStar,
      Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hθ₁),
      Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hθ₂)]
  have hdx_le_one : dist x₂ x₁ ≤ 1 := by
    have hpos_den : (0 : ℝ) < 2 * (M * (L_C : ℝ) + 1) := by positivity
    calc dist x₂ x₁ ≤ M * (L_C : ℝ) * dist θ₂ θ₁ := hdx_le
      _ ≤ M * (L_C : ℝ) * (2 * δ₃) :=
          mul_le_mul_of_nonneg_left hdθ_lt (mul_nonneg hM_nn' L_C.coe_nonneg)
      _ = (M * (L_C : ℝ)) / (M * (L_C : ℝ) + 1) := by
          dsimp [δ₃]; field_simp [hpos_den.ne']
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hw₂_KF : toJoint x₂ θ₂ ∈ K_F := Metric.mem_closedBall.mpr <|
    (dist_toJoint_le x₂ 0 θ₂ θStar).trans (by
      have htri := dist_triangle x₂ x₁ 0
      rw [dist_zero_right, dist_zero_right] at htri
      rw [dist_zero_right]
      linarith [Metric.mem_closedBall.mp hθ₂_cb])
  have hF_diff : P.objF (toJoint x₂ θ₂) - P.objF (toJoint x₁ θ₁) ≤ L_val * dist θ₂ θ₁ := by
    have hlipF := hLF.dist_le_mul _ hw₂_KF _ hw₁_KF
    rw [Real.dist_eq] at hlipF
    calc P.objF (toJoint x₂ θ₂) - P.objF (toJoint x₁ θ₁)
        ≤ |P.objF (toJoint x₂ θ₂) - P.objF (toJoint x₁ θ₁)| := le_abs_self _
      _ ≤ (L_F : ℝ) * dist (toJoint x₂ θ₂) (toJoint x₁ θ₁) := hlipF
      _ ≤ (L_F : ℝ) * (dist x₂ x₁ + dist θ₂ θ₁) :=
          mul_le_mul_of_nonneg_left (dist_toJoint_le x₂ x₁ θ₂ θ₁) L_F.coe_nonneg
      _ ≤ (L_F : ℝ) * (M * (L_C : ℝ) * dist θ₂ θ₁ + dist θ₂ θ₁) :=
          mul_le_mul_of_nonneg_left (add_le_add hdx_le le_rfl) L_F.coe_nonneg
      _ = L_val * dist θ₂ θ₁ := by dsimp [L_val]; ring
  change P.valueFun θ₂ ≤ P.valueFun θ₁ + L_val * dist θ₂ θ₁
  linarith [P.valueFun_le_of_mem_feasibleSet (hne θ₂) hx₂_feas,
    P.valueFun_eq_of_mem_primalSol hx₁_sol]

/-- Local Lipschitz continuity of `P.valueFun` under `StandingAssumptions`. -/
theorem locallyLipschitz_valueFun_of_standingAssumptions {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    LocallyLipschitz P.valueFun := by
  rw [standingAssumptions_iff] at h
  exact locallyLipschitz_valueFun (isPaperConservativeField_iff.mp h.1).1
    h.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

end ErrorBoundAndRegularity

end Papers.arxiv_2603_26503
