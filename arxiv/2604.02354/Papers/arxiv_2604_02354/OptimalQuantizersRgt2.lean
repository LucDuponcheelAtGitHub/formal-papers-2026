module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boutoille, Gilles Pagès, "Zador
   Theorem for optimal quantization with respect to Bregman divergences", arXiv:2604.02354,
   https://arxiv.org/abs/2604.02354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.VectorQuantization.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.ExtendFrom
public import Papers.arxiv_2604_02354.BregmanDefs
public import Papers.arxiv_2604_02354.VoronoiHessian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Papers.arxiv_2604_02354.Firewall

/-!
# Boundary Extensions and Variational Calculus for `r > 2` Bregman Quantization

Formalizes the boundary/infinity asymptotic conditions and variational differentiability machinery
for Theorem `thm:Existence-r-bis` from Section 3.1 of Boutoille and Pagès (*Zador Theorem for
optimal quantization with respect to Bregman divergences*, `arXiv:2604.02354`):

1. **Boundary and infinity conditions** (`HasPosDefHessianLimitAt`, `HasBregmanSupAt`, and
   `bregmanDivExt`): continuous closure extension of `F`, `gradient F`, and `bregmanDiv` under
   condition `(i)` (`eq:Cond-ra-bis-chap2`), strict positivity and linear-in-`(F, ·)` growth of
   `bregmanDivExt`, strict sub-supremum bounds on interior divergences under condition `(ii)`
   (`eq:Cond-rb-bis`), and an inward barycentric perturbation lemma ruling out boundary atoms
   satisfying condition `(i)`.
2. **Integrability, differentiation, and variational identities**: `L^{r/2}` domination of
   `bregmanDivExt`, Bochner integral representations of `realBregmanQuantDistortion` and
   `realBregmanTupleDistortion`, Fréchet differentiability of `a ↦ ∫ φ_F(ξ, a)^(r/2) dμ` for
   `r > 2`, and open-convex membership of weighted barycenters (`barycenter_mem_open_convex`).

Existence, zero-mass Voronoi boundaries, cleared-denominator and quotient master equations, strict
decrease, and convergence to zero for `thm:Existence-r-bis` are completed in
`Papers.arxiv_2604_02354.OptimalQuantizersRgt2Existence`.

## Main declarations

- `Papers.arxiv_2604_02354.HasPosDefHessianLimitAt`,
  `Papers.arxiv_2604_02354.HasBregmanSupAt`,
  `Papers.arxiv_2604_02354.bregmanDivExt`
- `Papers.arxiv_2604_02354.tendsto_bregmanDiv_of_hasPosDefHessianLimitAt`,
  `Papers.arxiv_2604_02354.bregmanDivExt_pos_and_bound_of_hasPosDefHessianLimitAt`,
  `Papers.arxiv_2604_02354.bregmanDiv_lt_liminf_of_hasBregmanSupAt`,
  `Papers.arxiv_2604_02354.bregmanDivExt_le_liminf_of_hasBregmanSupAt`
- `Papers.arxiv_2604_02354.integrable_bregmanDivExt_moments`,
  `Papers.arxiv_2604_02354.integrable_finset_inf'_bregmanDiv_rpow`,
  `Papers.arxiv_2604_02354.realBregmanQuantDistortion_eq_integral_rpow`,
  `Papers.arxiv_2604_02354.realBregmanTupleDistortion_eq_integral`
- `Papers.arxiv_2604_02354.hasFDerivAt_integral_bregmanDiv_rpow`,
  `Papers.arxiv_2604_02354.barycenter_mem_open_convex`,
  `Papers.arxiv_2604_02354.boundary_perturbation_lt_of_hasPosDefHessianLimitAt`

## Source correspondence

- `HasPosDefHessianLimitAt`, `HasBregmanSupAt`: Conditions `(i)` (`eq:Cond-ra-bis-chap2`) and
  `(ii)` (`eq:Cond-rb-bis`) in Section 3.1.
- `hasFDerivAt_integral_bregmanDiv_rpow`, `boundary_perturbation_lt_of_hasPosDefHessianLimitAt`:
  variational ingredients for Theorem `thm:Existence-r-bis(a),(b)`.

## Formalization notes

None for the boundary/variational ingredients in this module; see
`Papers.arxiv_2604_02354.OptimalQuantizersRgt2Existence` for the cleared-denominator and
non-degenerate quotient forms of `eq:rMastereqbis`.
-/

public section

open Filter Function InformationTheory MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace Papers.arxiv_2604_02354

/-! ### 1. Boundary and Infinity Conditions and Extensions -/

section BoundaryConditions

variable {d : ℕ}

/-- Condition `(i)` at a boundary point `xbar`: `hessianMatrix F` admits a symmetric
positive-definite limit along `𝓝[U] xbar`. -/
def HasPosDefHessianLimitAt (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (xbar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ Sbar : Matrix (Fin d) (Fin d) ℝ,
    Sbar.PosDef ∧ Tendsto (hessianMatrix F) (𝓝[U] xbar) (𝓝 Sbar)

theorem HasPosDefHessianLimitAt_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (xbar : EuclideanSpace ℝ (Fin d)) :
    HasPosDefHessianLimitAt F U xbar =
      ∃ Sbar : Matrix (Fin d) (Fin d) ℝ,
        Sbar.PosDef ∧ Tendsto (hessianMatrix F) (𝓝[U] xbar) (𝓝 Sbar) := by rfl

@[simp]
theorem hasPosDefHessianLimitAt_iff (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (xbar : EuclideanSpace ℝ (Fin d)) :
    HasPosDefHessianLimitAt F U xbar ↔
      ∃ Sbar : Matrix (Fin d) (Fin d) ℝ,
        Sbar.PosDef ∧ Tendsto (hessianMatrix F) (𝓝[U] xbar) (𝓝 Sbar) := by exact Iff.rfl

/-- Condition `(ii)` along filter `l`: the `liminf` along `l` of
`ENNReal.ofReal (bregmanDiv F ξ x)` dominates every value `ENNReal.ofReal (bregmanDiv F ξ y)` for
`ξ, y ∈ U`. -/
def HasBregmanSupAt (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (l : Filter (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ξ ∈ U, ∀ y ∈ U,
    ENNReal.ofReal (bregmanDiv F ξ y) ≤
      Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l

theorem HasBregmanSupAt_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (l : Filter (EuclideanSpace ℝ (Fin d))) :
    HasBregmanSupAt F U l =
      (∀ ξ ∈ U, ∀ y ∈ U,
        ENNReal.ofReal (bregmanDiv F ξ y) ≤
          Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l) := by rfl

@[simp]
theorem hasBregmanSupAt_iff (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (l : Filter (EuclideanSpace ℝ (Fin d))) :
    HasBregmanSupAt F U l ↔
      ∀ ξ ∈ U, ∀ y ∈ U,
        ENNReal.ofReal (bregmanDiv F ξ y) ≤
          Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l := by exact Iff.rfl

theorem hasBregmanSupAt_iff_iSup_le_liminf (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (l : Filter (EuclideanSpace ℝ (Fin d))) :
    HasBregmanSupAt F U l ↔
      ∀ ξ ∈ U, (⨆ y ∈ U, ENNReal.ofReal (bregmanDiv F ξ y)) ≤
        Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l := by
  simp only [hasBregmanSupAt_iff, iSup₂_le_iff]

theorem hasBregmanSupAt_iff_iSup_eq_liminf (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) {l : Filter (EuclideanSpace ℝ (Fin d))}
    [l.NeBot] (hl : U ∈ l) :
    HasBregmanSupAt F U l ↔
      ∀ ξ ∈ U, (⨆ y ∈ U, ENNReal.ofReal (bregmanDiv F ξ y)) =
        Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l := by
  rw [hasBregmanSupAt_iff_iSup_le_liminf]
  refine forall₂_congr fun ξ _ ↦ ⟨fun h ↦ le_antisymm h ?_, fun h ↦ h.le⟩
  refine (Filter.liminf_le_limsup (f := l)).trans
    (Filter.limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [hl] with x hx
  exact le_biSup (fun y ↦ ENNReal.ofReal (bregmanDiv F ξ y)) hx

/-- Continuous extension `F ξ - extendFrom U F b - ⟪extendFrom U (gradient F) b, ξ - b⟫_ℝ`
of `bregmanDiv F ξ ·` to points `b ∈ closure U`. -/
def bregmanDivExt (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (b ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F ξ - extendFrom U F b - ⟪extendFrom U (gradient F) b, ξ - b⟫_ℝ

theorem bregmanDivExt_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) (b ξ : EuclideanSpace ℝ (Fin d)) :
    bregmanDivExt F U b ξ =
      F ξ - extendFrom U F b - ⟪extendFrom U (gradient F) b, ξ - b⟫_ℝ := by rfl

theorem bregmanDivExt_eq_bregmanDiv {U : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ U) (ξ : EuclideanSpace ℝ (Fin d)) :
    bregmanDivExt F U b ξ = bregmanDiv F ξ b := by
  have hGd : ContinuousOn (gradient F) U := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds hy)).gradient_right (m := 1) le_rfl).continuousAt
      |>.continuousWithinAt
  rw [bregmanDivExt_def, bregmanDiv_def, extendFrom_extends hF.continuousOn b hb,
    extendFrom_extends hGd b hb]

private lemma posDef_toEuclideanCLM_inner_pos (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S v, v⟫_ℝ := by
  have hdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2
    (fun h ↦ hv (WithLp.ofLp_injective 2 h))
  have heq : dotProduct (star v.ofLp) (S.mulVec v.ofLp) =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S v, v⟫_ℝ := by
    rw [real_inner_comm, Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma exists_pos_quadratic_lower_of_posDef (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (hd : 1 ≤ d) :
    ∃ cS : ℝ, 0 < cS ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      cS * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ := by
  let sph : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hS_ne : sph.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [sph, PiLp.norm_single]⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, S.toEuclideanLin v⟫_ℝ
  have hφ_cont : Continuous φ :=
    continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous)
  obtain ⟨v₀, hv₀, hv₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hφ_cont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [sph] using hv₀
  have hcS_pos : 0 < φ v₀ := by
    have hp := posDef_toEuclideanCLM_inner_pos S hS (v := v₀) fun h ↦ by
      rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    rwa [real_inner_comm, Matrix.toEuclideanCLM_apply] at hp
  refine ⟨φ v₀, hcS_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : (‖v‖⁻¹ • v) ∈ sph := by
      simp [sph, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
    have hle : φ v₀ ≤ φ (‖v‖⁻¹ • v) := hv₀_min hu
    have hφu : φ (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * φ v := by
      simp only [φ, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hφu, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hnv)] at hle
    exact hle

/-- Near a boundary point `xbar ∈ closure U` satisfying `HasPosDefHessianLimitAt F U xbar`,
`hessianOp F` is uniformly coercive and uniformly bounded on `U ∩ ball xbar ρ`. -/
theorem exists_ball_hessianOp_bounds_of_hasPosDefHessianLimitAt
    {U : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar : HasPosDefHessianLimitAt F U xbar) :
    ∃ (Sbar : Matrix (Fin d) (Fin d) ℝ) (ρ c₀ M : ℝ),
      Sbar.PosDef ∧ Tendsto (hessianMatrix F) (𝓝[U] xbar) (𝓝 Sbar) ∧
      0 < ρ ∧ 0 < c₀ ∧ 0 ≤ M ∧
      (∀ y ∈ U ∩ Metric.ball xbar ρ,
        (∀ v : EuclideanSpace ℝ (Fin d), c₀ * ‖v‖ ^ 2 ≤ ⟪hessianOp F y v, v⟫_ℝ) ∧
        ‖hessianOp F y‖ ≤ M) := by
  obtain ⟨Sbar, hSbar, hTend⟩ := (hasPosDefHessianLimitAt_iff _ _ _).mp hxbar
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨Sbar, 1, 1, 0, hSbar, hTend, zero_lt_one, zero_lt_one, le_rfl,
      fun _ _ ↦ ⟨fun v ↦ by simp [Subsingleton.elim v 0],
        ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by simp [Subsingleton.elim v 0]⟩⟩
  · obtain ⟨cS, hcS, hS_quad⟩ := exists_pos_quadratic_lower_of_posDef Sbar hSbar hd
    let S_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) Sbar
    have hTendOp : Tendsto (hessianOp F) (𝓝[U] xbar) (𝓝 S_clm) := by
      have heq : hessianOp F = fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix F y) :=
        funext fun y ↦ (toEuclideanCLM_hessianMatrix F y).symm
      rw [heq]; exact Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp hTend
    have hball : ∀ᶠ y in 𝓝[U] xbar, ‖hessianOp F y - S_clm‖ < cS / 2 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hTendOp (cS / 2) (half_pos hcS)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨ρ, hρ, hball'⟩ := hball
    refine ⟨Sbar, ρ, cS / 2, ‖S_clm‖ + cS / 2, hSbar, hTend, hρ, half_pos hcS,
      by positivity, fun y ⟨hyU, hyB⟩ ↦ ?_⟩
    have hnorm : ‖hessianOp F y - S_clm‖ < cS / 2 := hball' hyB hyU
    refine ⟨fun v ↦ ?_, by linarith [norm_sub_norm_le (hessianOp F y) S_clm]⟩
    have hS_v : cS * ‖v‖ ^ 2 ≤ ⟪S_clm v, v⟫_ℝ := by rw [real_inner_comm]; exact hS_quad v
    have herr : |⟪hessianOp F y v - S_clm v, v⟫_ℝ| ≤ (cS / 2) * ‖v‖ ^ 2 := by
      calc |⟪hessianOp F y v - S_clm v, v⟫_ℝ|
        _ ≤ ‖hessianOp F y v - S_clm v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖hessianOp F y - S_clm‖ * ‖v‖) * ‖v‖ := by
          gcongr; exact (hessianOp F y - S_clm).le_opNorm v
        _ ≤ (cS / 2 * ‖v‖) * ‖v‖ := by gcongr
        _ = cS / 2 * ‖v‖ ^ 2 := by ring
    have hsub : ⟪hessianOp F y v, v⟫_ℝ = ⟪S_clm v, v⟫_ℝ + ⟪hessianOp F y v - S_clm v, v⟫_ℝ := by
      rw [inner_sub_left]; ring
    linarith [(abs_le.mp herr).1]

/-- Under `HasPosDefHessianLimitAt F U xbar` at `xbar ∈ closure U`, `F` and `gradient F` extend
continuously to `extendFrom U F xbar` and `extendFrom U (gradient F) xbar` along `𝓝[U] xbar`, so
`bregmanDiv F ξ y → bregmanDivExt F U xbar ξ` along `𝓝[U] xbar`. -/
theorem tendsto_bregmanDiv_of_hasPosDefHessianLimitAt
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_cl : xbar ∈ closure U)
    (hxbar : HasPosDefHessianLimitAt F U xbar) :
    Tendsto F (𝓝[U] xbar) (𝓝 (extendFrom U F xbar)) ∧
    Tendsto (gradient F) (𝓝[U] xbar) (𝓝 (extendFrom U (gradient F) xbar)) ∧
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      Tendsto (fun y ↦ bregmanDiv F ξ y) (𝓝[U] xbar) (𝓝 (bregmanDivExt F U xbar ξ))) := by
  obtain ⟨_, ρ, _, M, _, _, hρ, _, hM_nn, hbd⟩ :=
    exists_ball_hessianOp_bounds_of_hasPosDefHessianLimitAt hxbar
  let V : Set (EuclideanSpace ℝ (Fin d)) := U ∩ Metric.ball xbar ρ
  have hFd : DifferentiableOn ℝ F V := (hF.differentiableOn two_ne_zero).mono Set.inter_subset_left
  have hLip : LipschitzOnWith M.toNNReal (gradient F) V := by
    refine (hUconv.inter (convex_ball xbar ρ)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun y hy ↦ ((hF.contDiffAt (hU.mem_nhds hy.1)).gradient_right (m := 1)
        le_rfl).differentiableAt one_ne_zero)
      (fun y hy ↦ by
        change ‖hessianOp F y‖₊ ≤ M.toNNReal
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]; exact (hbd y hy).2)
  obtain ⟨Fbar, Gbar, hFc, hGc, hFeq, hGeq⟩ :=
    exists_continuousOn_closure_extension (hU.inter Metric.isOpen_ball)
      (hUconv.inter (convex_ball xbar ρ)) hFd hLip
  have hnhds : 𝓝[V] xbar = 𝓝[U] xbar := by
    rw [show V = U ∩ Metric.ball xbar ρ from rfl, nhdsWithin_inter, inf_eq_left]
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds xbar hρ)))
  have hne : (𝓝[U] xbar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxbar_cl
  have hxbar_Vcl : xbar ∈ closure V := mem_closure_iff_nhdsWithin_neBot.mpr (hnhds.symm ▸ hne)
  have hTF : Tendsto F (𝓝[U] xbar) (𝓝 (Fbar xbar)) := by
    rw [← hnhds]
    exact (((hFc xbar hxbar_Vcl).tendsto).mono_left (nhdsWithin_mono _ subset_closure)).congr'
      (eventually_mem_nhdsWithin.mono fun _ hy ↦ hFeq hy)
  have hTG : Tendsto (gradient F) (𝓝[U] xbar) (𝓝 (Gbar xbar)) := by
    rw [← hnhds]
    exact (((hGc xbar hxbar_Vcl).tendsto).mono_left (nhdsWithin_mono _ subset_closure)).congr'
      (eventually_mem_nhdsWithin.mono fun _ hy ↦ hGeq hy)
  have hExtF : extendFrom U F xbar = Fbar xbar := hTF.limUnder_eq
  have hExtG : extendFrom U (gradient F) xbar = Gbar xbar := hTG.limUnder_eq
  rw [hExtF, hExtG]
  refine ⟨hTF, hTG, fun ξ ↦ ?_⟩
  simp_rw [bregmanDiv_def, bregmanDivExt_def, hExtF, hExtG]
  exact (tendsto_const_nhds.sub hTF).sub
    (hTG.inner (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)))

private lemma abs_sub_sub_inner_le (Fξ Fx : ℝ) (Gx x ξ : EuclideanSpace ℝ (Fin d)) :
    |Fξ - Fx - ⟪Gx, ξ - x⟫_ℝ| ≤ (1 + ‖Gx‖ + |Fx| + |⟪Gx, x⟫_ℝ|) * (1 + max |Fξ| ‖ξ‖) := by
  have heq : Fξ - Fx - ⟪Gx, ξ - x⟫_ℝ = Fξ - Fx - ⟪Gx, ξ⟫_ℝ + ⟪Gx, x⟫_ℝ := by
    rw [inner_sub_right]; ring
  have h1 := abs_add_le (Fξ - Fx - ⟪Gx, ξ⟫_ℝ) ⟪Gx, x⟫_ℝ
  have h2 := abs_sub (Fξ - Fx) ⟪Gx, ξ⟫_ℝ
  have h3 := abs_sub Fξ Fx
  have hcs := abs_real_inner_le_norm Gx ξ
  have hm1 : |Fξ| ≤ max |Fξ| ‖ξ‖ := le_max_left _ _
  have hm2 : ‖ξ‖ ≤ max |Fξ| ‖ξ‖ := le_max_right _ _
  have hm0 : 0 ≤ max |Fξ| ‖ξ‖ := le_max_of_le_right (norm_nonneg _)
  have hA : |Fξ - Fx - ⟪Gx, ξ - x⟫_ℝ| ≤ |Fξ| + ‖Gx‖ * ‖ξ‖ + (|Fx| + |⟪Gx, x⟫_ℝ|) := by
    rw [heq]; linarith
  nlinarith [norm_nonneg Gx, abs_nonneg Fx, abs_nonneg ⟪Gx, x⟫_ℝ]

private lemma hasFDerivAt_bregmanDiv {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ U) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ bregmanDiv F ξ x)
      (-((innerSL ℝ (ξ - a)).comp (hessianOp F a))) a := by
  have hF_diff : DifferentiableAt ℝ F a := (hF.differentiableOn two_ne_zero).differentiableAt
    (hU.mem_nhds ha)
  have hG_diff : DifferentiableAt ℝ (gradient F) a :=
    ((hF.contDiffAt (hU.mem_nhds ha)).gradient_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hgrad : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient F a) =
      fderiv ℝ F a := hF_diff.hasGradientAt.hasFDerivAt.unique hF_diff.hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ ⟪gradient F x, ξ - x⟫_ℝ)
      ((innerSL ℝ (ξ - a)).comp (hessianOp F a) - fderiv ℝ F a) a := by
    refine (HasFDerivAt.inner ℝ hG_diff.hasFDerivAt
      ((hasFDerivAt_const ξ a).sub (hasFDerivAt_id a))).congr_fderiv ?_
    ext v
    have hgv : ⟪gradient F a, v⟫_ℝ = fderiv ℝ F a v := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hgrad]
    simp [hessianOp_def, real_inner_comm, hgv, inner_sub_left]; ring
  have h12 : HasFDerivAt (fun x ↦ bregmanDiv F ξ x)
      (-(fderiv ℝ F a) - ((innerSL ℝ (ξ - a)).comp (hessianOp F a) - fderiv ℝ F a)) a := by
    simpa [Pi.sub_def, bregmanDiv_def] using
      ((hasFDerivAt_const (F ξ) a).sub hF_diff.hasFDerivAt).sub h2
  refine h12.congr_fderiv ?_; ext v; simp; ring

/-- For `xbar ∈ frontier U` satisfying `HasPosDefHessianLimitAt F U xbar`, the extended divergence
`bregmanDivExt F U xbar ξ` is strictly positive for every `ξ ∈ U`, and grows at most linearly in
`1 + max |F ξ| ‖ξ‖`. -/
theorem bregmanDivExt_pos_and_bound_of_hasPosDefHessianLimitAt
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_fr : xbar ∈ frontier U)
    (hxbar : HasPosDefHessianLimitAt F U xbar) :
    (∀ ξ ∈ U, 0 < bregmanDivExt F U xbar ξ) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      |bregmanDivExt F U xbar ξ| ≤ C * (1 + max |F ξ| ‖ξ‖)) := by
  have hxbar_cl : xbar ∈ closure U := hxbar_fr.1
  have hxbar_notU : xbar ∉ U := fun h ↦ hxbar_fr.2 (hU.interior_eq.symm ▸ h)
  obtain ⟨_, ρ, c₀, _, _, _, hρ, hc₀, _, hbd⟩ :=
    exists_ball_hessianOp_bounds_of_hasPosDefHessianLimitAt hxbar
  have hT := (tendsto_bregmanDiv_of_hasPosDefHessianLimitAt hU hUconv hF hxbar_cl hxbar).2.2
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  refine ⟨fun ξ hξ ↦ ?_, 1 + ‖extendFrom U (gradient F) xbar‖ + |extendFrom U F xbar| +
      |⟪extendFrom U (gradient F) xbar, xbar⟫_ℝ|, by positivity, fun ξ ↦ ?_⟩
  · have hne : xbar ≠ ξ := fun h ↦ hxbar_notU (h ▸ hξ)
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ξ + s • (xbar - ξ)
    have hγ_cont : Continuous γ := by fun_prop
    have hball_γ : Metric.ball xbar ρ ∈ 𝓝 (γ 1) :=
      (by simp [γ] : γ 1 = xbar).symm ▸ Metric.ball_mem_nhds xbar hρ
    obtain ⟨δ, _, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds hball_γ)
    let s₀ : ℝ := max (1 / 2) (1 - min δ (1 / 2) / 2)
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs₀_lt : s₀ < 1 :=
      max_lt (by norm_num) (by linarith [show 0 < min δ (1 / 2) / 2 by positivity])
    let v₀ : ℝ := (1 + s₀) / 2
    have hv₀_gt : s₀ < v₀ := by dsimp [v₀]; linarith
    have hv₀_lt : v₀ < 1 := by dsimp [v₀]; linarith
    have hv₀_pos : 0 < v₀ := hs₀_pos.trans hv₀_gt
    have hγ_mem_U : ∀ s ∈ Set.Ico (0 : ℝ) 1, γ s ∈ U := fun s hs ↦ by
      have hlin : γ s = (1 - s) • ξ + s • xbar := by simp [γ]; module
      rw [hlin, ← hU.interior_eq]
      exact hUconv.combo_interior_closure_mem_interior (hU.interior_eq.symm ▸ hξ) hxbar_cl
        (sub_pos.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    let t₀ : ℝ := s₀ / v₀
    have ht₀_lt : t₀ < 1 := (div_lt_one hv₀_pos).mpr hv₀_gt
    have ht₀_nn : 0 ≤ t₀ := by positivity
    let lb : ℝ := (1 - t₀ ^ 2) / 2 * (c₀ * (v₀ ^ 2 * ‖xbar - ξ‖ ^ 2))
    have hlb_pos : 0 < lb := by
      have hnorm : 0 < ‖xbar - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have h1t : 0 < 1 - t₀ ^ 2 := by nlinarith
      positivity
    have hlow : ∀ s ∈ Set.Ico v₀ 1, lb ≤ bregmanDiv F ξ (γ s) := fun s hs ↦ by
      have hs_U : γ s ∈ U := hγ_mem_U s ⟨hv₀_pos.le.trans hs.1, hs.2⟩
      rw [bregmanDiv_eq_integral_mul hU hUconv hF hξ hs_U]
      have hγ_seg : ∀ v, ξ + v • (γ s - ξ) = γ (v * s) := fun v ↦ by simp [γ, mul_smul]
      let H : ℝ → ℝ := fun v ↦ v * ⟪hessianOp F (ξ + v • (γ s - ξ)) (γ s - ξ), γ s - ξ⟫_ℝ
      have hcont_H : ContinuousOn (hessianOp F) U := fun y hy ↦
        ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
      have hmem_seg : ∀ v ∈ Set.Icc (0 : ℝ) 1, ξ + v • (γ s - ξ) ∈ U := fun v hv ↦ by
        rw [hγ_seg]
        exact hγ_mem_U (v * s) ⟨mul_nonneg hv.1 (hv₀_pos.le.trans hs.1),
          (mul_le_mul_of_nonneg_right hv.2 (hv₀_pos.le.trans hs.1)).trans_lt (by linarith [hs.2])⟩
      have hcont_int : ContinuousOn H (Set.Icc (0 : ℝ) 1) := continuousOn_id.mul
        (((ContinuousLinearMap.apply ℝ _ (γ s - ξ)).continuous.comp_continuousOn
          (hcont_H.comp (by fun_prop : Continuous fun v : ℝ ↦ ξ + v • (γ s - ξ)).continuousOn
            hmem_seg)).inner continuousOn_const)
      have hint1 := (hcont_int.mono
        (Set.Icc_subset_Icc_right ht₀_lt.le)).intervalIntegrable_of_Icc (μ := volume) ht₀_nn
      have hint2 := (hcont_int.mono
        (Set.Icc_subset_Icc_left ht₀_nn)).intervalIntegrable_of_Icc (μ := volume) ht₀_lt.le
      have hnonneg1 : 0 ≤ ∫ v in (0 : ℝ)..t₀, H v := by
        refine intervalIntegral.integral_nonneg ht₀_nn fun v hv ↦ ?_
        have hy := hmem_seg v ⟨hv.1, hv.2.trans ht₀_lt.le⟩
        have hpos_y := (posDef_hessianMatrix_iff hU hFd hy
          (differentiableAt_gradient_of_contDiffOn hU hF hy)).mp (hPos _ hy)
        refine mul_nonneg hv.1 (if h0 : γ s - ξ = 0 then by simp [h0] else (hpos_y _ h0).le)
      have hmono2 : lb ≤ ∫ v in t₀..1, H v := by
        have hval : (∫ v in t₀..1, v * (c₀ * (v₀ ^ 2 * ‖xbar - ξ‖ ^ 2))) = lb := by
          rw [intervalIntegral.integral_mul_const, integral_id]; dsimp [lb]; ring
        rw [← hval]
        refine intervalIntegral.integral_mono_on ht₀_lt.le
          ((continuous_id.mul continuous_const).intervalIntegrable t₀ 1) hint2 fun v hv ↦ ?_
        have hvs_ge : s₀ ≤ v * s := by
          calc s₀ = t₀ * v₀ := by dsimp [t₀]; field_simp [hv₀_pos.ne']
            _ ≤ v * s := mul_le_mul hv.1 hs.1 hv₀_pos.le (ht₀_nn.trans hv.1)
        have hvs_lt : v * s < 1 :=
          (mul_le_mul_of_nonneg_right hv.2 (hv₀_pos.le.trans hs.1)).trans_lt (by linarith [hs.2])
        have hy_ball : γ (v * s) ∈ U ∩ Metric.ball xbar ρ := by
          refine ⟨hγ_mem_U (v * s) ⟨hs₀_pos.le.trans hvs_ge, hvs_lt⟩, hδ_ball ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : 1 - min δ (1 / 2) / 2 ≤ v * s := (le_max_right _ _).trans hvs_ge
          have h2 : min δ (1 / 2) ≤ δ := min_le_left _ _
          constructor <;> linarith [hvs_lt]
        have hgs : ‖γ s - ξ‖ = s * ‖xbar - ξ‖ := by
          simp [γ, norm_smul, Real.norm_of_nonneg (hv₀_pos.le.trans hs.1)]
        have hsq : v₀ ^ 2 * ‖xbar - ξ‖ ^ 2 ≤ ‖γ s - ξ‖ ^ 2 := by
          rw [hgs, mul_pow]; gcongr; exact hs.1
        dsimp only [H]; rw [hγ_seg]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsq hc₀.le).trans
          ((hbd _ hy_ball).1 _)) (ht₀_nn.trans hv.1)
      linarith [(intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm]
    have hγ_tend : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝[U] xbar) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [γ] using (hγ_cont.tendsto 1).mono_left nhdsWithin_le_nhds,
        Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ hγ_mem_U s ⟨hs.1.le, hs.2⟩⟩
    exact hlb_pos.trans_le (ge_of_tendsto ((hT ξ).comp hγ_tend)
      (Eventually.mono (Ico_mem_nhdsLT hv₀_lt) fun s hs ↦ hlow s hs))
  · simpa [bregmanDivExt_def] using
      abs_sub_sub_inner_le (F ξ) (extendFrom U F xbar) (extendFrom U (gradient F) xbar) xbar ξ

/-- For `1 ≤ d`, `bregmanDiv F ξ ·` never attains its supremum on an open convex set `U` where `F`
is `C²` with positive-definite Hessian. -/
theorem bregmanDiv_lt_iSup_of_pos_dim (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {ξ y₀ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hy₀ : y₀ ∈ U) :
    ENNReal.ofReal (bregmanDiv F ξ y₀) < ⨆ y ∈ U, ENNReal.ofReal (bregmanDiv F ξ y) := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hstrict : StrictConvexOn ℝ U F := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  obtain ⟨y₁, hy₁U, hlt⟩ : ∃ y₁ ∈ U, bregmanDiv F ξ y₀ < bregmanDiv F ξ y₁ := by
    by_cases hyξ : y₀ = ξ
    · subst hyξ
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y₀ hξ
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (r / 2)
      have he_mem : y₀ + e ∈ U := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        simp [e, PiLp.norm_single, Real.norm_of_nonneg (half_pos hr).le, half_lt_self hr])
      have he_ne : y₀ ≠ y₀ + e := fun h ↦ by
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h
        simp [e] at h0; linarith
      refine ⟨y₀ + e, he_mem, ?_⟩
      rw [bregmanDiv_self]
      exact bregmanDiv_pos_of_strictConvexOn hstrict hU hFd hξ he_mem he_ne
    · let v : EuclideanSpace ℝ (Fin d) := y₀ - ξ
      have hγ_deriv : HasDerivAt (fun t : ℝ ↦ y₀ + t • v) v (0 : ℝ) := by
        convert ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀ <;> simp
      have hfd : HasFDerivAt (fun x ↦ bregmanDiv F ξ x)
          (-((innerSL ℝ (ξ - y₀)).comp (hessianOp F y₀))) (y₀ + (0 : ℝ) • v) := by
        simpa using hasFDerivAt_bregmanDiv hU hF hy₀ ξ
      have hg_deriv : HasDerivAt (fun t : ℝ ↦ bregmanDiv F ξ (y₀ + t • v))
          (⟪hessianOp F y₀ v, v⟫_ℝ) (0 : ℝ) := by
        refine (hfd.comp_hasDerivAt (0 : ℝ) hγ_deriv).congr_deriv ?_
        simp only [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, v]
        rw [← inner_neg_left, neg_sub, real_inner_comm]
      have hg_pos : 0 < ⟪hessianOp F y₀ v, v⟫_ℝ :=
        (posDef_hessianMatrix_iff hU hFd hy₀
          (differentiableAt_gradient_of_contDiffOn hU hF hy₀)).mp
          (hPos y₀ hy₀) v (sub_ne_zero.mpr hyξ)
      have hlt_at_0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), bregmanDiv F ξ y₀ < bregmanDiv F ξ (y₀ + t • v) := by
        have hslope : Tendsto (fun t : ℝ ↦ (bregmanDiv F ξ (y₀ + t • v) - bregmanDiv F ξ y₀) / t)
            (𝓝[>] (0 : ℝ)) (𝓝 ⟪hessianOp F y₀ v, v⟫_ℝ) := by
          have hd0 := hg_deriv.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
          rw [hasDerivWithinAt_iff_tendsto_slope,
            Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))] at hd0
          exact hd0.congr (fun t ↦ by simp [slope_def_field])
        filter_upwards [hslope.eventually (lt_mem_nhds hg_pos), self_mem_nhdsWithin] with t ht ht0
        by_contra hle; push Not at hle
        exact absurd (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Set.mem_Ioi.mp ht0).le)
          ht.not_ge
      have hev_U : ∀ᶠ t in 𝓝[>] (0 : ℝ), y₀ + t • v ∈ U :=
        ((by fun_prop : Continuous fun t : ℝ ↦ y₀ + t • v).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds |>.eventually (by simpa using hU.mem_nhds hy₀)
      obtain ⟨t, hgt, htU⟩ := (hlt_at_0.and hev_U).exists
      exact ⟨y₀ + t • v, htU, hgt⟩
  have hnn : 0 ≤ bregmanDiv F ξ y₀ := bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ hy₀
  exact ((ENNReal.ofReal_lt_ofReal_iff (hnn.trans_lt hlt)).mpr hlt).trans_le
    (le_biSup (fun y ↦ ENNReal.ofReal (bregmanDiv F ξ y)) hy₁U)

theorem bregmanDiv_lt_liminf_of_hasBregmanSupAt (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    {l : Filter (EuclideanSpace ℝ (Fin d))} (hl : HasBregmanSupAt F U l)
    {ξ y₀ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) (hy₀ : y₀ ∈ U) :
    ENNReal.ofReal (bregmanDiv F ξ y₀) <
      Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l :=
  (bregmanDiv_lt_iSup_of_pos_dim hd hU hUconv hF hPos hξ hy₀).trans_le
    ((hasBregmanSupAt_iff_iSup_le_liminf F U l).mp hl ξ hξ)

theorem bregmanDivExt_le_liminf_of_hasBregmanSupAt
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {b : EuclideanSpace ℝ (Fin d)} (hb_cl : b ∈ closure U) (hb : HasPosDefHessianLimitAt F U b)
    {l : Filter (EuclideanSpace ℝ (Fin d))} (hl : HasBregmanSupAt F U l)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ U) :
    ENNReal.ofReal (bregmanDivExt F U b ξ) ≤
      Filter.liminf (fun x ↦ ENNReal.ofReal (bregmanDiv F ξ x)) l := by
  have hT := (tendsto_bregmanDiv_of_hasPosDefHessianLimitAt hU hUconv hF hb_cl hb).2.2 ξ
  have hne : (𝓝[U] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_cl
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hl ξ hξ y hy

end BoundaryConditions

/-! ### 2. Integrability, Differentiation, and Variational Equations -/

section IntegrabilityAndVariation

variable {d : ℕ}

private lemma aeStronglyMeasurable_on_open {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFc : ContinuousOn F U)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Uᶜ = 0) :
    AEStronglyMeasurable F μ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    Function.extend (Subtype.val : U → EuclideanSpace ℝ (Fin d)) (U.domRestrict F) (fun _ ↦ 0)
  have hg_sm : StronglyMeasurable g :=
    (MeasurableEmbedding.subtype_coe hU.measurableSet).stronglyMeasurable_extend
      (continuousOn_iff_continuous_domRestrict.mp hFc).stronglyMeasurable stronglyMeasurable_const
  exact ⟨g, hg_sm, (ae_iff.mpr hμ).mono fun ξ hξ ↦
    (Subtype.val_injective.extend_apply (U.domRestrict F) (fun _ ↦ 0) ⟨ξ, hξ⟩).symm⟩

private lemma aeStronglyMeasurable_bregmanDivExt {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFc : ContinuousOn F U)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Uᶜ = 0)
    (b : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ξ ↦ bregmanDivExt F U b ξ) μ := by
  have hF_ae := aeStronglyMeasurable_on_open hU hFc μ hμ
  have hlin : AEStronglyMeasurable (fun ξ ↦ ⟪extendFrom U (gradient F) b, ξ - b⟫_ℝ) μ :=
    (innerSL ℝ (extendFrom U (gradient F) b)).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.sub aestronglyMeasurable_const)
  simpa only [bregmanDivExt_def] using (hF_ae.fun_sub aestronglyMeasurable_const).fun_sub hlin

private lemma aeStronglyMeasurable_bregmanDiv {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFc : ContinuousOn F U)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Uᶜ = 0)
    (a : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ξ ↦ bregmanDiv F ξ a) μ := by
  have hF_ae := aeStronglyMeasurable_on_open hU hFc μ hμ
  have hlin : AEStronglyMeasurable (fun ξ ↦ ⟪gradient F a, ξ - a⟫_ℝ) μ :=
    (innerSL ℝ (gradient F a)).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.sub aestronglyMeasurable_const)
  simpa only [bregmanDiv_def] using (hF_ae.fun_sub aestronglyMeasurable_const).fun_sub hlin

private lemma integrable_one_add_max_rpow {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFc : ContinuousOn F U)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (hμ : μ Uᶜ = 0)
    {r : ℝ} (hr : 0 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ < ⊤) :
    Integrable (fun ξ ↦ (1 + max |F ξ| ‖ξ‖) ^ (r / 2)) μ := by
  have hF_ae := aeStronglyMeasurable_on_open hU hFc μ hμ
  have hmax_ae : AEStronglyMeasurable (fun ξ ↦ (1 + max |F ξ| ‖ξ‖) ^ (r / 2)) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.fun_add
        ((continuous_abs.comp_aestronglyMeasurable hF_ae).sup
          measurable_norm.aestronglyMeasurable))
  refine ⟨hmax_ae, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hs : 0 ≤ r / 2 := by positivity
  have hpt : ∀ ξ, ‖(1 + max |F ξ| ‖ξ‖) ^ (r / 2)‖ₑ ≤
      2 ^ (r / 2) * (1 + ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2)) := fun ξ ↦ by
    have hnn : 0 ≤ 1 + max |F ξ| ‖ξ‖ := by positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hnn _),
      ← ENNReal.ofReal_rpow_of_nonneg hnn hs, ENNReal.ofReal_add zero_le_one
        (le_max_of_le_right (norm_nonneg ξ)), ENNReal.ofReal_one]
    calc (1 + ENNReal.ofReal (max |F ξ| ‖ξ‖)) ^ (r / 2)
      _ ≤ 2 ^ (r / 2) * ((1 : ℝ≥0∞) ^ (r / 2) + ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2)) :=
        ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs
      _ = 2 ^ (r / 2) * (1 + ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2)) := by simp
  calc ∫⁻ ξ, ‖(1 + max |F ξ| ‖ξ‖) ^ (r / 2)‖ₑ ∂μ
    _ ≤ ∫⁻ ξ, 2 ^ (r / 2) * (1 + ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2)) ∂μ :=
      lintegral_mono hpt
    _ = 2 ^ (r / 2) * (μ Set.univ + ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ) := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs (by norm_num)),
        lintegral_add_left measurable_const, lintegral_one]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ _, hmom⟩)

private lemma integrable_of_bound_one_add_max {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hFc : ContinuousOn F U)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (hμ : μ Uᶜ = 0)
    {r : ℝ} (hr : 0 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ < ⊤)
    {E : Type*} [NormedAddCommGroup E] {g : EuclideanSpace ℝ (Fin d) → E}
    (hg_ae : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ ξ ∂μ, ‖g ξ‖ ≤ C * (1 + max |F ξ| ‖ξ‖) ^ (r / 2)) :
    Integrable g μ :=
  ((integrable_one_add_max_rpow hU hFc μ hμ hr hmom).const_mul C).mono' hg_ae
    (hbd.mono fun ξ hξ ↦ by
      have hnn : 0 ≤ C * (1 + max |F ξ| ‖ξ‖) ^ (r / 2) := by positivity
      simpa only [Real.norm_of_nonneg hnn] using hξ)

/-- Integrability of `bregmanDivExt F U b ξ ^ (r / 2)` and its weighted moment integrands for
`r > 2` at interior points `b ∈ U` or boundary points satisfying `HasPosDefHessianLimitAt`. -/
theorem integrable_bregmanDivExt_moments {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hUconv : Convex ℝ U) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (hμ : μ Uᶜ = 0)
    {r : ℝ} (hr : 2 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ < ⊤)
    {b : EuclideanSpace ℝ (Fin d)}
    (hb : b ∈ U ∨ (b ∈ frontier U ∧ HasPosDefHessianLimitAt F U b)) :
    Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2)) μ ∧
    Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1)) μ ∧
    Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1) • (ξ - b)) μ ∧
    Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1) • ξ) μ := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hFc : ContinuousOn F U := hF.continuousOn
  have hstrict : StrictConvexOn ℝ U F := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hdiv_ae := aeStronglyMeasurable_bregmanDivExt hU hFc μ hμ b
  obtain ⟨C, hC_nn, hC_bd⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), |bregmanDivExt F U b ξ| ≤ C * (1 + max |F ξ| ‖ξ‖) := by
    rcases hb with hbU | ⟨hb_fr, hb_lim⟩
    · refine ⟨1 + ‖gradient F b‖ + |F b| + |⟪gradient F b, b⟫_ℝ|, by positivity, fun ξ ↦ ?_⟩
      rw [bregmanDivExt_eq_bregmanDiv hU hF hbU, bregmanDiv_def]
      exact abs_sub_sub_inner_le (F ξ) (F b) (gradient F b) b ξ
    · exact (bregmanDivExt_pos_and_bound_of_hasPosDefHessianLimitAt hU hUconv hF hPos hb_fr
        hb_lim).2
  have hnonneg : ∀ ξ ∈ U, 0 ≤ bregmanDivExt F U b ξ := fun ξ hξ ↦ by
    rcases hb with hbU | ⟨hb_fr, hb_lim⟩
    · rw [bregmanDivExt_eq_bregmanDiv hU hF hbU]
      exact bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ hbU
    · exact (bregmanDivExt_pos_and_bound_of_hasPosDefHessianLimitAt hU hUconv hF hPos hb_fr
        hb_lim).1 ξ hξ |>.le
  have hrpos : 0 < r := by linarith
  have haeU : ∀ᵐ ξ ∂μ, ξ ∈ U := ae_iff.mpr hμ
  have hpow_bd : ∀ ξ ∈ U, bregmanDivExt F U b ξ ^ (r / 2 - 1) ≤
      C ^ (r / 2 - 1) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2 - 1) := fun ξ hξ ↦ by
    rw [← Real.mul_rpow hC_nn (by positivity : 0 ≤ 1 + max |F ξ| ‖ξ‖)]
    exact Real.rpow_le_rpow (hnonneg ξ hξ) ((le_abs_self _).trans (hC_bd ξ)) (by linarith)
  have h1 : Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2)) μ :=
    integrable_of_bound_one_add_max hU hFc μ hμ hrpos hmom
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable hdiv_ae)
      (Real.rpow_nonneg hC_nn _) (haeU.mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg ξ hξ) _),
          ← Real.mul_rpow hC_nn (by positivity)]
        exact Real.rpow_le_rpow (hnonneg ξ hξ) ((le_abs_self _).trans (hC_bd ξ)) (by positivity))
  have h2 : Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1)) μ :=
    integrable_of_bound_one_add_max hU hFc μ hμ hrpos hmom
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable hdiv_ae)
      (Real.rpow_nonneg hC_nn _) (haeU.mono fun ξ hξ ↦ by
        have hM1 : 1 ≤ 1 + max |F ξ| ‖ξ‖ :=
          le_add_of_nonneg_right (le_max_of_le_right (norm_nonneg _))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg ξ hξ) _)]
        exact (hpow_bd ξ hξ).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)) (Real.rpow_nonneg hC_nn _)))
  have h4 : Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1) • ξ) μ :=
    integrable_of_bound_one_add_max hU hFc μ hμ hrpos hmom
      (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        hdiv_ae).smul aestronglyMeasurable_id)
      (Real.rpow_nonneg hC_nn _) (haeU.mono fun ξ hξ ↦ by
        have hM_pos : 0 < 1 + max |F ξ| ‖ξ‖ := by positivity
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg ξ hξ) _)]
        calc bregmanDivExt F U b ξ ^ (r / 2 - 1) * ‖ξ‖
          _ ≤ (C ^ (r / 2 - 1) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2 - 1)) * (1 + max |F ξ| ‖ξ‖) :=
            mul_le_mul (hpow_bd ξ hξ) ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
              (norm_nonneg _) (by positivity)
          _ = C ^ (r / 2 - 1) * ((1 + max |F ξ| ‖ξ‖) ^ (r / 2 - 1) *
              (1 + max |F ξ| ‖ξ‖) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = C ^ (r / 2 - 1) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2) := by
            rw [← Real.rpow_add hM_pos, sub_add_cancel])
  have h3 : Integrable (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1) • (ξ - b)) μ := by
    have heq : (fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1) • (ξ - b)) =
        fun ξ ↦ bregmanDivExt F U b ξ ^ (r / 2 - 1) • ξ -
          bregmanDivExt F U b ξ ^ (r / 2 - 1) • b := by funext ξ; rw [smul_sub]
    rw [heq]; exact h4.sub (h2.smul_const b)
  exact ⟨h1, h2, h3, h4⟩

/-- Integrability of `(Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2)` for any nonempty finite
codebook `Γ ⊆ U`. -/
theorem integrable_finset_inf'_bregmanDiv_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U) :
    Integrable (fun ξ ↦ (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2)) P := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hstrict : StrictConvexOn ℝ U F := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hmeas_s : ∀ s : Finset (EuclideanSpace ℝ (Fin d)), ∀ hs : s.Nonempty,
      AEStronglyMeasurable (fun ξ ↦ s.inf' hs fun a ↦ bregmanDiv F ξ a) P := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using aeStronglyMeasurable_bregmanDiv hU hF.continuousOn P hP a
    | cons a t ha ht ih =>
      have heq : (fun ξ ↦ (Finset.cons a t ha).inf' (Finset.cons_nonempty ha)
          fun b ↦ bregmanDiv F ξ b) =
          fun ξ ↦ min (bregmanDiv F ξ a) (t.inf' ht fun b ↦ bregmanDiv F ξ b) := by
        funext ξ; rw [Finset.inf'_cons ht]
      rw [heq]
      exact (aeStronglyMeasurable_bregmanDiv hU hF.continuousOn P hP a).inf ih
  have ⟨a₀, ha₀⟩ := hΓ
  refine (integrable_bregmanDiv_rpow hU hFd P hP hr a₀ hmom).mono
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
      (hmeas_s _ hΓ)) ?_
  filter_upwards [ae_iff.mpr hP] with ξ hξ
  have hnn : 0 ≤ Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a :=
    Finset.le_inf' hΓ _ fun a ha ↦ bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hΓU ha)
  have hle : (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ≤ |bregmanDiv F ξ a₀| :=
    (Finset.inf'_le (fun a ↦ bregmanDiv F ξ a) ha₀).trans (le_abs_self _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _),
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow hnn hle (by positivity)

/-- Bochner integral expression for `realBregmanQuantDistortion`. -/
theorem realBregmanQuantDistortion_eq_integral_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty) (hΓU : (Γ : Set _) ⊆ U) :
    realBregmanQuantDistortion F P r Γ =
      ∫ ξ, (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2) ∂P := by
  have hstrict : StrictConvexOn ℝ U F := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hint := integrable_finset_inf'_bregmanDiv_rpow hU hUconv hF hPos P hP hr hmom hΓ hΓU
  have hae_nn : ∀ᵐ ξ ∂P, 0 ≤ (Γ.inf' hΓ fun a ↦ bregmanDiv F ξ a) ^ (r / 2) :=
    (ae_iff.mpr hP).mono fun ξ hξ ↦ Real.rpow_nonneg
      (Finset.le_inf' hΓ _ fun a ha ↦
        bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ (hΓU ha)) _
  rw [realBregmanQuantDistortion_def,
    bregmanQuantDistortion_eq_lintegral_rpow_div_two hstrict.convexOn hU hFd P hP hr hΓU hΓ,
    ← ofReal_integral_eq_lintegral_ofReal hint hae_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)]

/-- Bochner integral expression for `realBregmanTupleDistortion`. -/
theorem realBregmanTupleDistortion_eq_integral
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] (hP : P Uᶜ = 0)
    {r : ℝ} (hr : 0 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ U) :
    realBregmanTupleDistortion F P r x =
      ∫ ξ, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i ↦ bregmanDiv F ξ (x i)) ^ (r / 2) ∂P := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hΓ : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
  have hΓU : ((Finset.univ.image x : Finset _) : Set _) ⊆ U := by
    intro y hy; rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, _, rfl⟩; exact hx i
  rw [realBregmanTupleDistortion_def, bregmanTupleDistortion_def, ← realBregmanQuantDistortion_def,
    realBregmanQuantDistortion_eq_integral_rpow hU hUconv hF hPos P hP hr hmom hΓ hΓU]
  simp_rw [Finset.inf'_image]; rfl

private lemma bregmanDiv_rpow_sub_one_mul_norm_le
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef) {r : ℝ} (hr : 2 < r)
    {MF MG R : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG) (hR : 0 ≤ R)
    {a ξ : EuclideanSpace ℝ (Fin d)} (ha : a ∈ U) (hξ : ξ ∈ U)
    (haR : ‖a‖ ≤ R) (haF : |F a| ≤ MF) (haG : ‖gradient F a‖ ≤ MG) :
    bregmanDiv F ξ a ^ (r / 2 - 1) * ‖ξ - a‖ ≤
      ((1 + MG + MF + MG * R) ^ (r / 2 - 1) * (1 + R)) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2) := by
  have hFd : DifferentiableOn ℝ F U := hF.differentiableOn two_ne_zero
  have hstrict : StrictConvexOn ℝ U F := strictConvexOn_of_hessianMatrix_posDef hU hUconv hF hPos
  have hnn_div : 0 ≤ bregmanDiv F ξ a :=
    bregmanDiv_nonneg_of_convexOn hstrict.convexOn hU hFd hξ ha
  have hM_pos : 0 < 1 + max |F ξ| ‖ξ‖ := by positivity
  let C₁ : ℝ := 1 + MG + MF + MG * R
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hdiv_bd : bregmanDiv F ξ a ≤ C₁ * (1 + max |F ξ| ‖ξ‖) := by
    rw [bregmanDiv_def]
    have hlin := (le_abs_self _).trans (abs_sub_sub_inner_le (F ξ) (F a) (gradient F a) a ξ)
    have hcs : |⟪gradient F a, a⟫_ℝ| ≤ MG * R :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul haG haR (norm_nonneg _) hMG)
    exact hlin.trans (mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) hM_pos.le)
  have hpow_bd : bregmanDiv F ξ a ^ (r / 2 - 1) ≤
      C₁ ^ (r / 2 - 1) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2 - 1) := by
    rw [← Real.mul_rpow hC₁_nn hM_pos.le]
    exact Real.rpow_le_rpow hnn_div hdiv_bd (by linarith)
  have hξ_sub : ‖ξ - a‖ ≤ (1 + R) * (1 + max |F ξ| ‖ξ‖) := by
    have h1 : ‖ξ - a‖ ≤ max |F ξ| ‖ξ‖ + R :=
      (norm_sub_le _ _).trans (add_le_add (le_max_right _ _) haR)
    have hM_nn : 0 ≤ max |F ξ| ‖ξ‖ := le_max_of_le_right (norm_nonneg _)
    nlinarith
  calc bregmanDiv F ξ a ^ (r / 2 - 1) * ‖ξ - a‖
    _ ≤ (C₁ ^ (r / 2 - 1) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2 - 1)) *
        ((1 + R) * (1 + max |F ξ| ‖ξ‖)) :=
      mul_le_mul hpow_bd hξ_sub (norm_nonneg _) (by positivity)
    _ = (C₁ ^ (r / 2 - 1) * (1 + R)) *
        ((1 + max |F ξ| ‖ξ‖) ^ (r / 2 - 1) * (1 + max |F ξ| ‖ξ‖) ^ (1 : ℝ)) := by
      rw [Real.rpow_one]; ring
    _ = (C₁ ^ (r / 2 - 1) * (1 + R)) * (1 + max |F ξ| ‖ξ‖) ^ (r / 2) := by
      rw [← Real.rpow_add hM_pos, sub_add_cancel]

private lemma eventually_F_grad_bounds_of_hasPosDefHessianLimitAt
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_cl : xbar ∈ closure U)
    (hxbar : HasPosDefHessianLimitAt F U xbar) :
    (∀ᶠ y in 𝓝[U] xbar, |F y| ≤ |extendFrom U F xbar| + 1) ∧
    (∀ᶠ y in 𝓝[U] xbar, ‖gradient F y‖ ≤ ‖extendFrom U (gradient F) xbar‖ + 1) := by
  have hT := tendsto_bregmanDiv_of_hasPosDefHessianLimitAt hU hUconv hF hxbar_cl hxbar
  refine ⟨(hT.1.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun y hy ↦ ?_,
      (hT.2.1.eventually (Metric.ball_mem_nhds _ zero_lt_one)).mono fun y hy ↦ ?_⟩
  · linarith [abs_sub_abs_le_abs_sub (F y) (extendFrom U F xbar),
      show |F y - extendFrom U F xbar| < 1 from hy]
  · linarith [norm_sub_norm_le (gradient F y) (extendFrom U (gradient F) xbar),
      show ‖gradient F y - extendFrom U (gradient F) xbar‖ < 1 from hy]

private lemma eventually_abs_bregmanDiv_le_of_hasPosDefHessianLimitAt
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_cl : xbar ∈ closure U)
    (hxbar : HasPosDefHessianLimitAt F U xbar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝[U] xbar, ∀ ξ : EuclideanSpace ℝ (Fin d),
      |bregmanDiv F ξ y| ≤ C * (1 + max |F ξ| ‖ξ‖) := by
  obtain ⟨hball_F, hball_G⟩ :=
    eventually_F_grad_bounds_of_hasPosDefHessianLimitAt hU hUconv hF hxbar_cl hxbar
  let MF : ℝ := |extendFrom U F xbar| + 1
  let MG : ℝ := ‖extendFrom U (gradient F) xbar‖ + 1
  let R : ℝ := ‖xbar‖ + 1
  refine ⟨1 + MG + MF + MG * R, by positivity, ?_⟩
  have hball_y : ∀ᶠ y in 𝓝[U] xbar, ‖y‖ ≤ R :=
    Eventually.mono (nhdsWithin_le_nhds (Metric.ball_mem_nhds xbar zero_lt_one)) fun y hy ↦ by
      have h1 : ‖y‖ ≤ ‖y - xbar‖ + ‖xbar‖ := by simpa using norm_add_le (y - xbar) xbar
      linarith [show ‖y - xbar‖ < 1 from hy]
  filter_upwards [hball_F, hball_G, hball_y] with y hyF hyG hyR ξ
  rw [bregmanDiv_def]
  have hlin := abs_sub_sub_inner_le (F ξ) (F y) (gradient F y) y ξ
  have hcs : |⟪gradient F y, y⟫_ℝ| ≤ MG * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hyG hyR (norm_nonneg _) (by positivity))
  exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Fréchet differentiability of `a ↦ ∫ ξ, bregmanDiv F ξ a ^ (r / 2) ∂μ` at `a₀ ∈ U` for
`r > 2` and any finite measure `μ` supported on `U` with finite `(r / 2)`-th moment of
`max |F ξ| ‖ξ‖`. -/
theorem hasFDerivAt_integral_bregmanDiv_rpow
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (hμ : μ Uᶜ = 0)
    {r : ℝ} (hr : 2 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ < ⊤)
    {a₀ : EuclideanSpace ℝ (Fin d)} (ha₀ : a₀ ∈ U) :
    HasFDerivAt (fun a ↦ ∫ ξ, bregmanDiv F ξ a ^ (r / 2) ∂μ)
      (-(r / 2) • ((innerSL ℝ
        (∫ ξ, bregmanDiv F ξ a₀ ^ (r / 2 - 1) • (ξ - a₀) ∂μ)).comp (hessianOp F a₀))) a₀ := by
  have hFc : ContinuousOn F U := hF.continuousOn
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp hU a₀ ha₀
  let ε : ℝ := r₀ / 2; have hε : 0 < ε := half_pos hr₀
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall a₀ ε
  have hK_comp : IsCompact K := isCompact_closedBall a₀ ε
  have hK_ne : K.Nonempty := ⟨a₀, Metric.mem_closedBall_self hε.le⟩
  have hK_sub : K ⊆ U := fun y hy ↦ hr₀_ball (by
    rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hy).trans_lt (by dsimp [ε]; linarith))
  have hG_cont : ContinuousOn (gradient F) U := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds hy)).gradient_right (m := 1) le_rfl).continuousAt
      |>.continuousWithinAt
  have hH_cont : ContinuousOn (hessianOp F) U := fun y hy ↦
    ((hF.contDiffAt (hU.mem_nhds hy)).continuousAt_fderiv_gradient le_rfl).continuousWithinAt
  obtain ⟨yF, _, hyF⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_abs.comp_continuousOn (hFc.mono hK_sub))
  obtain ⟨yG, _, hyG⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_norm.comp_continuousOn (hG_cont.mono hK_sub))
  obtain ⟨yH, _, hyH⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_norm.comp_continuousOn (hH_cont.mono hK_sub))
  let MF : ℝ := |F yF|; let MG : ℝ := ‖gradient F yG‖; let MH : ℝ := ‖hessianOp F yH‖
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun a ξ ↦ -((r / 2) * bregmanDiv F ξ a ^ (r / 2 - 1)) •
      ((innerSL ℝ (ξ - a)).comp (hessianOp F a))
  let C_dom : ℝ := (r / 2) * MH * ((1 + MG + MF + MG * (‖a₀‖ + ε)) ^ (r / 2 - 1) *
    (1 + ‖a₀‖ + ε))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ C_dom * (1 + max |F ξ| ‖ξ‖) ^ (r / 2)
  have hmeas : ∀ a, AEStronglyMeasurable (fun ξ ↦ bregmanDiv F ξ a ^ (r / 2)) μ := fun a ↦
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
      (aeStronglyMeasurable_bregmanDiv hU hFc μ hμ a)
  have h_int_a₀ : Integrable (fun ξ ↦ bregmanDiv F ξ a₀ ^ (r / 2)) μ :=
    (integrable_bregmanDivExt_moments hU hUconv hF hPos μ hμ hr hmom (Or.inl ha₀)).1.congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [bregmanDivExt_eq_bregmanDiv hU hF ha₀])
  have hF'_meas : AEStronglyMeasurable (F' a₀) μ :=
    (((continuous_const.mul (continuous_id.rpow_const fun _ ↦
      Or.inr (by linarith))).neg).comp_aestronglyMeasurable
      (aeStronglyMeasurable_bregmanDiv hU hFc μ hμ a₀)).smul
      (((ContinuousLinearMap.compL ℝ _ _ _).flip (hessianOp F a₀)).continuous.comp
        ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ ∂μ, ∀ a ∈ Metric.ball a₀ ε, ‖F' a ξ‖ ≤ bound ξ := by
    filter_upwards [ae_iff.mpr hμ] with ξ hξ a ha
    have haK : a ∈ K := Metric.ball_subset_closedBall ha
    have ha_norm : ‖a‖ ≤ ‖a₀‖ + ε := by
      have htri : ‖a‖ ≤ ‖a - a₀‖ + ‖a₀‖ := by simpa using norm_add_le (a - a₀) a₀
      linarith [show ‖a - a₀‖ ≤ ε from (dist_eq_norm a a₀) ▸ (Metric.mem_closedBall.mp haK)]
    have hbd := bregmanDiv_rpow_sub_one_mul_norm_le hU hUconv hF hPos hr (abs_nonneg _)
      (norm_nonneg _) (by positivity) (hK_sub haK) hξ ha_norm (hyF haK) (hyG haK)
    have hnn_div : 0 ≤ bregmanDiv F ξ a :=
      bregmanDiv_nonneg_of_convexOn (strictConvexOn_of_hessianMatrix_posDef hU hUconv hF
        hPos).convexOn hU (hF.differentiableOn two_ne_zero) hξ (hK_sub haK)
    have hclm : ‖(innerSL ℝ (ξ - a)).comp (hessianOp F a)‖ ≤ MH * ‖ξ - a‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [innerSL_apply_norm, mul_comm]; exact mul_le_mul_of_nonneg_right (hyH haK)
          (norm_nonneg _))
    calc ‖F' a ξ‖
      _ = (r / 2 * bregmanDiv F ξ a ^ (r / 2 - 1)) *
          ‖(innerSL ℝ (ξ - a)).comp (hessianOp F a)‖ := by
        simp only [F', norm_smul, Real.norm_eq_abs, abs_neg]
        rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hnn_div _))]
      _ ≤ (r / 2 * MH) * (bregmanDiv F ξ a ^ (r / 2 - 1) * ‖ξ - a‖) := by
        have := mul_le_mul_of_nonneg_left hclm
          (show 0 ≤ r / 2 * bregmanDiv F ξ a ^ (r / 2 - 1) by positivity)
        linarith
      _ ≤ bound ξ := by
        have := mul_le_mul_of_nonneg_left hbd (show 0 ≤ r / 2 * MH by positivity)
        simpa only [bound, C_dom, MF, MG, mul_assoc, add_assoc] using this
  have h_bound_int : Integrable bound μ :=
    (integrable_one_add_max_rpow hU hFc μ hμ (by linarith) hmom).const_mul C_dom
  have h_diff : ∀ᵐ ξ ∂μ, ∀ a ∈ Metric.ball a₀ ε,
      HasFDerivAt (fun x ↦ bregmanDiv F ξ x ^ (r / 2)) (F' a ξ) a := by
    refine Eventually.of_forall fun ξ a ha ↦ ?_
    have hrpow := Real.hasDerivAt_rpow_const (x := bregmanDiv F ξ a) (p := r / 2)
      (Or.inr (by linarith))
    refine (hrpow.comp_hasFDerivAt a (hasFDerivAt_bregmanDiv hU hF
      (hK_sub (Metric.ball_subset_closedBall ha)) ξ)).congr_fderiv ?_
    ext v; simp [F', smul_apply]; ring
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds a₀ hε)
    (Eventually.of_forall hmeas) h_int_a₀ hF'_meas h_bound h_bound_int h_diff
  have hint_eq : (∫ ξ, F' a₀ ξ ∂μ) = -(r / 2) •
      ((innerSL ℝ (∫ ξ, bregmanDiv F ξ a₀ ^ (r / 2 - 1) • (ξ - a₀) ∂μ)).comp
        (hessianOp F a₀)) := by
    have h_int_F' : Integrable (F' a₀) μ :=
      h_bound_int.mono' hF'_meas (h_bound.mono fun ξ hξ ↦ hξ a₀ (Metric.mem_ball_self hε))
    have h_int_mom : Integrable (fun ξ ↦ bregmanDiv F ξ a₀ ^ (r / 2 - 1) • (ξ - a₀)) μ :=
      (integrable_bregmanDivExt_moments hU hUconv hF hPos μ hμ hr hmom
        (Or.inl ha₀)).2.2.1.congr (Eventually.of_forall fun ξ ↦ by
        dsimp only; rw [bregmanDivExt_eq_bregmanDiv hU hF ha₀])
    ext v
    rw [ContinuousLinearMap.integral_apply h_int_F' v, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have h_inner_eq : (∫ ξ, F' a₀ ξ v ∂μ) =
        -(r / 2) * ∫ ξ, (innerSL ℝ (hessianOp F a₀ v))
          (bregmanDiv F ξ a₀ ^ (r / 2 - 1) • (ξ - a₀)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [F']
      rw [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_smul_right,
        real_inner_comm (ξ - a₀) (hessianOp F a₀ v)]; ring
    rw [h_inner_eq, (innerSL ℝ (hessianOp F a₀ v)).integral_comp_comm h_int_mom,
      innerSL_apply_apply, real_inner_comm (hessianOp F a₀ v)]
  rwa [hint_eq] at hmain

/-- The weighted barycenter of a finite nonzero measure supported on an open convex set `U` lies
inside `U`. -/
theorem barycenter_mem_open_convex {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUconv : Convex ℝ U)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Uᶜ = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_pos : ∀ ξ ∈ U, 0 < w ξ)
    (hw_int : Integrable w μ) (hw_tot : 0 < ∫ ξ, w ξ ∂μ)
    (hmom_int : Integrable (fun ξ ↦ w ξ • ξ) μ) :
    (∫ ξ, w ξ ∂μ)⁻¹ • ∫ ξ, w ξ • ξ ∂μ ∈ U := by
  by_contra hnot
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hUconv hU hnot
  let m : EuclideanSpace ℝ (Fin d) := (∫ ξ, w ξ ∂μ)⁻¹ • ∫ ξ, w ξ • ξ ∂μ
  have hL_eq : (fun ξ ↦ w ξ * L ξ) = fun ξ ↦ L (w ξ • ξ) := by
    funext ξ; rw [map_smul, smul_eq_mul]
  have hL_int : Integrable (fun ξ ↦ w ξ * L ξ) μ := hL_eq ▸ L.integrable_comp hmom_int
  have hR_int : Integrable (fun ξ ↦ w ξ * L m) μ := hw_int.mul_const (L m)
  have hlt_ae : ∀ᵐ ξ ∂μ, w ξ * L ξ < w ξ * L m :=
    (ae_iff.mpr hμ).mono fun ξ hξ ↦ mul_lt_mul_of_pos_left (hL ξ hξ) (hw_pos ξ hξ)
  have hμ_pos : 0 < μ U := by
    by_contra h0; push Not at h0
    have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← measure_add_measure_compl hU.measurableSet,
        nonpos_iff_eq_zero.mp h0, hμ, zero_add]
    simp [hμ0] at hw_tot
  have hsub : 0 < ∫ ξ, (w ξ * L m - w ξ * L ξ) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hlt_ae.mono fun ξ hξ ↦ sub_nonneg.mpr hξ.le)
      (hR_int.sub hL_int)]
    exact hμ_pos.trans_le (measure_mono fun ξ hξ ↦
      ne_of_gt (sub_pos.mpr (mul_lt_mul_of_pos_left (hL ξ hξ) (hw_pos ξ hξ))))
  have hLHS : (∫ ξ, w ξ * L ξ ∂μ) = L (∫ ξ, w ξ • ξ ∂μ) := by
    rw [hL_eq, L.integral_comp_comm hmom_int]
  have hRHS : (∫ ξ, w ξ * L m ∂μ) = L (∫ ξ, w ξ • ξ ∂μ) := by
    rw [integral_mul_const, show L m = (∫ ξ, w ξ ∂μ)⁻¹ * L (∫ ξ, w ξ • ξ ∂μ) by
      simp [m, map_smul, smul_eq_mul]]
    field_simp [hw_tot.ne']
  rw [integral_sub hR_int hL_int, hLHS, hRHS, sub_self] at hsub
  exact lt_irrefl _ hsub

/-- Inward barycentric perturbation at a boundary point `xbar ∈ frontier U` satisfying
`HasPosDefHessianLimitAt F U xbar`: if `C ⊆ U` has `0 < P C`, there is `y ∈ U` strictly reducing
the `(r / 2)`-th moment of the divergence over `C`. -/
theorem boundary_perturbation_lt_of_hasPosDefHessianLimitAt
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconv : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hPos : ∀ x ∈ U, (hessianMatrix F x).PosDef)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {r : ℝ} (hr : 2 < r)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂P < ⊤)
    {xbar : EuclideanSpace ℝ (Fin d)} (hxbar_fr : xbar ∈ frontier U)
    (hxbar : HasPosDefHessianLimitAt F U xbar)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hCU : C ⊆ U) (hCP : 0 < P C) :
    ∃ y ∈ U,
      ∫ ξ in C, bregmanDiv F ξ y ^ (r / 2) ∂P <
        ∫ ξ in C, bregmanDivExt F U xbar ξ ^ (r / 2) ∂P := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P.restrict C
  have hμ_null : μ Uᶜ = 0 := by
    rw [Measure.restrict_apply hU.measurableSet.compl,
      (Set.disjoint_compl_left_iff_subset.mpr hCU).inter_eq, measure_empty]
  have hmom_μ : ∫⁻ ξ, ENNReal.ofReal (max |F ξ| ‖ξ‖) ^ (r / 2) ∂μ < ⊤ :=
    (MeasureTheory.lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hmom
  have hmom_int := integrable_bregmanDivExt_moments hU hUconv hF hPos μ hμ_null hr hmom_μ
    (Or.inr ⟨hxbar_fr, hxbar⟩)
  have hpos_bound := bregmanDivExt_pos_and_bound_of_hasPosDefHessianLimitAt hU hUconv hF hPos
    hxbar_fr hxbar
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ bregmanDivExt F U xbar ξ ^ (r / 2 - 1)
  have hw_pos : ∀ ξ ∈ U, 0 < w ξ := fun ξ hξ ↦ Real.rpow_pos_of_pos (hpos_bound.1 ξ hξ) _
  have hw_tot : 0 < ∫ ξ, w ξ ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae ((ae_iff.mpr hμ_null).mono fun ξ hξ ↦
      (hw_pos ξ hξ).le) hmom_int.2.1]
    have hμU : 0 < μ U := by
      rwa [Measure.restrict_apply hU.measurableSet, Set.inter_eq_self_of_subset_right hCU]
    exact hμU.trans_le (measure_mono fun ξ hξ ↦ ne_of_gt (hw_pos ξ hξ))
  let m : EuclideanSpace ℝ (Fin d) := (∫ ξ, w ξ ∂μ)⁻¹ • ∫ ξ, w ξ • ξ ∂μ
  have hmU : m ∈ U := barycenter_mem_open_convex hU hUconv μ hμ_null hw_pos hmom_int.2.1
    hw_tot hmom_int.2.2.2
  have hxbar_notU : xbar ∉ U := fun h ↦ hxbar_fr.2 (hU.interior_eq.symm ▸ h)
  let v : EuclideanSpace ℝ (Fin d) := m - xbar
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxbar_notU (h ▸ hmU))
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ xbar + t • v
  have hγ_mem : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    have hlin : γ t = (1 - t) • xbar + t • m := by simp [γ, v]; module
    rw [hlin, ← hU.interior_eq]
    exact hUconv.combo_closure_interior_mem_interior hxbar_fr.1 (hU.interior_eq.symm ▸ hmU)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  obtain ⟨Sbar, ρ, _, M_H, hSbar, hTend_S, hρ, _, _, hbd_H⟩ :=
    exists_ball_hessianOp_bounds_of_hasPosDefHessianLimitAt hxbar
  have hT := tendsto_bregmanDiv_of_hasPosDefHessianLimitAt hU hUconv hF hxbar_fr.1 hxbar
  obtain ⟨hball_F, hball_G⟩ :=
    eventually_F_grad_bounds_of_hasPosDefHessianLimitAt hU hUconv hF hxbar_fr.1 hxbar
  have hev := (hball_F.and hball_G).and (nhdsWithin_le_nhds (Metric.ball_mem_nhds xbar hρ))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ρ₁, hρ₁, hρ₁_bd⟩ := hev
  let δ : ℝ := min (1 / 2) (ρ₁ / (3 * (‖v‖ + 1)))
  have hδ_pos : 0 < δ := by positivity
  have h2δ_le1 : 2 * δ ≤ 1 := by linarith [min_le_left (1 / 2) (ρ₁ / (3 * (‖v‖ + 1)))]
  have hγ_ball : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * δ), γ t ∈ U ∧
      |F (γ t)| ≤ |extendFrom U F xbar| + 1 ∧
      ‖gradient F (γ t)‖ ≤ ‖extendFrom U (gradient F) xbar‖ + 1 ∧
      ‖hessianOp F (γ t)‖ ≤ M_H := fun t ht ↦ by
    have htU : γ t ∈ U := hγ_mem t ⟨ht.1, ht.2.le.trans h2δ_le1⟩
    have hdist : dist (γ t) xbar < ρ₁ := by
      rw [dist_eq_norm]; simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      have h1 : t < 2 * (ρ₁ / (3 * (‖v‖ + 1))) :=
        ht.2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
      calc t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
        _ < (2 * (ρ₁ / (3 * (‖v‖ + 1)))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 2 / 3 * ρ₁ := by field_simp [(by positivity : 0 < ‖v‖ + 1).ne']
        _ < ρ₁ := by linarith
    have h3 := hρ₁_bd hdist htU
    exact ⟨htU, h3.1.1, h3.1.2, (hbd_H (γ t) ⟨htU, h3.2⟩).2⟩
  let MF : ℝ := |extendFrom U F xbar| + 1
  let MG : ℝ := ‖extendFrom U (gradient F) xbar‖ + 1
  let C_dom : ℝ := (r / 2) * (M_H * ‖v‖) * ((1 + MG + MF + MG * (‖xbar‖ + ‖v‖)) ^ (r / 2 - 1) *
    (1 + (‖xbar‖ + ‖v‖)))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ C_dom * (1 + max |F ξ| ‖ξ‖) ^ (r / 2)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun ξ t ↦ if t = 0 then bregmanDivExt F U xbar ξ else bregmanDiv F ξ (γ t)
  let g' : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun ξ t ↦ -(r / 2) * bregmanDiv F ξ (γ t) ^ (r / 2 - 1) * ⟪hessianOp F (γ t) v, ξ - γ t⟫_ℝ
  have hFc : ContinuousOn F U := hF.continuousOn
  have hγ_tend0 : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[U] xbar) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [γ] using
      ((by fun_prop : Continuous γ).tendsto 0).mono_left nhdsWithin_le_nhds,
      Eventually.mono (Ioo_mem_nhdsGT (by positivity : 0 < 2 * δ)) fun t ht ↦ (hγ_ball t ht).1⟩
  have hmvt : ∀ ξ ∈ U, ∀ t ∈ Set.Ioc 0 δ, ∃ s ∈ Set.Ioo 0 t,
      g' ξ s = (ψ ξ t ^ (r / 2) - ψ ξ 0 ^ (r / 2)) / t := fun ξ hξ t ht ↦ by
    have hcont_ψ : ContinuousOn (ψ ξ) (Set.Icc 0 t) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hT0 : Tendsto (ψ ξ) (𝓝[>] (0 : ℝ)) (𝓝 (ψ ξ 0)) := by
          simpa [ψ] using ((hT.2.2 ξ).comp hγ_tend0).congr'
            (eventually_mem_nhdsWithin.mono fun u hu ↦ by
              change bregmanDiv F ξ (γ u) = ψ ξ u; simp [ψ, (Set.mem_Ioi.mp hu).ne'])
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε; obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hT0 ε hε
        refine ⟨η, hη, fun u hu hu_dist ↦ ?_⟩
        by_cases hu0 : u = 0
        · simpa [hu0] using hε
        · exact hη_bd (lt_of_le_of_ne hu.1 (Ne.symm hu0)) hu_dist
      · have hs_oo : s ∈ Set.Ioo 0 (2 * δ) := ⟨hs_pos, hs.2.trans_lt (by linarith [ht.2])⟩
        have hG_cont : ContinuousOn (gradient F) U := fun y hy ↦
          ((hF.contDiffAt (hU.mem_nhds hy)).gradient_right (m := 1) le_rfl).continuousAt
            |>.continuousWithinAt
        have hdiv_cont : ContinuousOn (fun u ↦ bregmanDiv F ξ (γ u)) (Set.Ioo 0 (2 * δ)) := by
          have hγ_cont : ContinuousOn γ (Set.Ioo 0 (2 * δ)) :=
            (by fun_prop : Continuous γ).continuousOn
          have hmem : ∀ u ∈ Set.Ioo 0 (2 * δ), γ u ∈ U := fun u hu ↦ (hγ_ball u hu).1
          simp_rw [bregmanDiv_def]
          exact (continuousOn_const.sub (hFc.comp hγ_cont hmem)).sub
            ((hG_cont.comp hγ_cont hmem).inner (continuousOn_const.sub hγ_cont))
        exact ((hdiv_cont.continuousAt (isOpen_Ioo.mem_nhds hs_oo)).congr
          (Eventually.mono (isOpen_Ioo.mem_nhds hs_oo) fun u hu ↦ by
            simp [ψ, hu.1.ne'])).continuousWithinAt
    have hcont_rpow : ContinuousOn (fun s ↦ ψ ξ s ^ (r / 2)) (Set.Icc 0 t) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_continuousOn hcont_ψ
    have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun u ↦ ψ ξ u ^ (r / 2)) (g' ξ s) s := by
      intro s hs
      have hs_oo : s ∈ Set.Ioo 0 (2 * δ) := ⟨hs.1, hs.2.trans (by linarith [ht.2])⟩
      have hγ_d : HasDerivAt γ v s := by
        simpa [Pi.add_def, γ] using
          (hasDerivAt_const s xbar).add ((hasDerivAt_id s).smul_const v)
      have hrpow := (Real.hasDerivAt_rpow_const (x := bregmanDiv F ξ (γ s)) (p := r / 2)
        (Or.inr (by linarith))).comp s
        ((hasFDerivAt_bregmanDiv hU hF (hγ_ball s hs_oo).1 ξ).comp_hasDerivAt s hγ_d)
      have h_ev : (fun u ↦ bregmanDiv F ξ (γ u) ^ (r / 2)) =ᶠ[𝓝 s] fun u ↦ ψ ξ u ^ (r / 2) :=
        Eventually.mono (isOpen_Ioo.mem_nhds hs_oo) fun u hu ↦ by simp [ψ, hu.1.ne']
      refine (hrpow.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
      dsimp only [g']; simp only [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [inner_sub_left, inner_sub_right, real_inner_comm ξ, real_inner_comm (γ s)]; ring
    simpa only [sub_zero] using
      exists_hasDerivAt_eq_slope (fun u ↦ ψ ξ u ^ (r / 2)) (g' ξ) ht.1 hcont_rpow hderiv
  have hg'_bd : ∀ ξ ∈ U, ∀ s ∈ Set.Ioo (0 : ℝ) (2 * δ), |g' ξ s| ≤ bound ξ := fun ξ hξ s hs ↦ by
    obtain ⟨hsU, hsF, hsG, hsH⟩ := hγ_ball s hs
    have hs_norm : ‖γ s‖ ≤ ‖xbar‖ + ‖v‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      nlinarith [norm_nonneg v, hs.2.le.trans h2δ_le1])
    have hbd := bregmanDiv_rpow_sub_one_mul_norm_le hU hUconv hF hPos hr (by positivity)
      (by positivity) (by positivity) hsU hξ hs_norm hsF hsG
    have hnn_div : 0 ≤ bregmanDiv F ξ (γ s) :=
      bregmanDiv_nonneg_of_convexOn (strictConvexOn_of_hessianMatrix_posDef hU hUconv hF
        hPos).convexOn hU (hF.differentiableOn two_ne_zero) hξ hsU
    have hinner : |⟪hessianOp F (γ s) v, ξ - γ s⟫_ℝ| ≤ (M_H * ‖v‖) * ‖ξ - γ s‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((hessianOp F (γ s)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hsH (norm_nonneg _)))
        (norm_nonneg _))
    calc |g' ξ s|
      _ = (r / 2 * bregmanDiv F ξ (γ s) ^ (r / 2 - 1)) * |⟪hessianOp F (γ s) v, ξ - γ s⟫_ℝ| := by
        simp only [g', abs_mul, abs_neg]
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg hnn_div _)]
      _ ≤ (r / 2 * (M_H * ‖v‖)) * (bregmanDiv F ξ (γ s) ^ (r / 2 - 1) * ‖ξ - γ s‖) := by
        have := mul_le_mul_of_nonneg_left hinner
          (show 0 ≤ r / 2 * bregmanDiv F ξ (γ s) ^ (r / 2 - 1) by positivity)
        linarith
      _ ≤ bound ξ := by
        have := mul_le_mul_of_nonneg_left hbd (show 0 ≤ r / 2 * (M_H * ‖v‖) by positivity)
        simpa only [bound, C_dom, mul_assoc] using this
  let S_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) Sbar
  have hTend_Op : Tendsto (hessianOp F) (𝓝[U] xbar) (𝓝 S_clm) := by
    have heq : hessianOp F = fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix F y) :=
      funext fun y ↦ (toEuclideanCLM_hessianMatrix F y).symm
    rw [heq]; exact Matrix.continuous_toEuclideanCLM.continuousAt.tendsto.comp hTend_S
  let t : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 1)
  have ht_mem : ∀ k, t k ∈ Set.Ioc 0 δ := fun k ↦
    ⟨div_pos hδ_pos (by positivity), div_le_self hδ_pos.le (by linarith)⟩
  let q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ξ ↦ (bregmanDiv F ξ (γ (t k)) ^ (r / 2) - bregmanDivExt F U xbar ξ ^ (r / 2)) / t k
  have hq_meas : ∀ k, AEStronglyMeasurable (q k) μ := fun k ↦
    (continuous_id.div_const (t k)).comp_aestronglyMeasurable
      (((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
        (aeStronglyMeasurable_bregmanDiv hU hFc μ hμ_null (γ (t k)))).fun_sub
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
        (aeStronglyMeasurable_bregmanDivExt hU hFc μ hμ_null xbar)))
  have hq_bd : ∀ k, ∀ᵐ ξ ∂μ, ‖q k ξ‖ ≤ bound ξ := fun k ↦
    (ae_iff.mpr hμ_null).mono fun ξ hξ ↦ by
      obtain ⟨s, hs, hslope⟩ := hmvt ξ hξ (t k) (ht_mem k)
      rw [show q k ξ = g' ξ s by simp [q, ψ, (ht_mem k).1.ne', hslope], Real.norm_eq_abs]
      exact hg'_bd ξ hξ s ⟨hs.1, hs.2.trans_le (by linarith [(ht_mem k).2])⟩
  have hq_lim : ∀ᵐ ξ ∂μ,
      Tendsto (fun k ↦ q k ξ) atTop (𝓝 (-(r / 2) * w ξ * ⟪S_clm v, ξ - xbar⟫_ℝ)) :=
    (ae_iff.mpr hμ_null).mono fun ξ hξ ↦ by
      choose s hs hslope using fun k ↦ hmvt ξ hξ (t k) (ht_mem k)
      rw [show (fun k ↦ q k ξ) = fun k ↦ g' ξ (s k) from funext fun k ↦ by
        simp [q, ψ, (ht_mem k).1.ne', hslope k]]
      have ht_tend0 : Tendsto t atTop (𝓝 0) := by
        simpa [t, div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).const_mul δ
      have hs_tend0 : Tendsto s atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_tend0
          (fun k ↦ (hs k).1.le) (fun k ↦ (hs k).2.le)
      have hγ_s_lim : Tendsto (fun k ↦ γ (s k)) atTop (𝓝 xbar) :=
        (show γ 0 = xbar by simp [γ]) ▸ ((by fun_prop : Continuous γ).tendsto 0).comp hs_tend0
      have hγs_tend : Tendsto (fun k ↦ γ (s k)) atTop (𝓝[U] xbar) :=
        tendsto_nhdsWithin_iff.mpr ⟨hγ_s_lim, Eventually.of_forall fun k ↦
          (hγ_ball (s k) ⟨(hs k).1, (hs k).2.trans_le (by linarith [(ht_mem k).2])⟩).1⟩
      exact ((tendsto_const_nhds.mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt.tendsto.comp
          ((hT.2.2 ξ).comp hγs_tend))).mul
        (((ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.tendsto.comp
          (hTend_Op.comp hγs_tend)).inner (tendsto_const_nhds.sub hγ_s_lim)))
  have hint_lim := tendsto_integral_of_dominated_convergence bound hq_meas
    ((integrable_one_add_max_rpow hU hFc μ hμ_null (by linarith) hmom_μ).const_mul C_dom)
    hq_bd hq_lim
  have hlim_val : (∫ ξ, -(r / 2) * w ξ * ⟪S_clm v, ξ - xbar⟫_ℝ ∂μ) =
      -(r / 2) * (∫ ξ, w ξ ∂μ) * ⟪S_clm v, v⟫_ℝ := by
    have heq : (fun ξ ↦ -(r / 2) * w ξ * ⟪S_clm v, ξ - xbar⟫_ℝ) =
        fun ξ ↦ -(r / 2) * (innerSL ℝ (S_clm v)) (w ξ • (ξ - xbar)) := by
      funext ξ; rw [innerSL_apply_apply, real_inner_smul_right]; ring
    have hw_sub_int : (∫ ξ, w ξ • (ξ - xbar) ∂μ) = (∫ ξ, w ξ ∂μ) • v := by
      have h1 : (fun ξ ↦ w ξ • (ξ - xbar)) = fun ξ ↦ w ξ • ξ - w ξ • xbar := by
        funext ξ; rw [smul_sub]
      rw [h1, integral_sub hmom_int.2.2.2 (hmom_int.2.1.smul_const xbar), integral_smul_const,
        show ∫ ξ, w ξ • ξ ∂μ = (∫ ξ, w ξ ∂μ) • m by
          dsimp only [m]; rw [smul_smul, mul_inv_cancel₀ hw_tot.ne', one_smul], ← smul_sub]
    rw [heq, integral_const_mul, (innerSL ℝ (S_clm v)).integral_comp_comm hmom_int.2.2.1,
      hw_sub_int, innerSL_apply_apply, real_inner_smul_right]; ring
  have hS_pos : 0 < ⟪S_clm v, v⟫_ℝ := posDef_toEuclideanCLM_inner_pos Sbar hSbar hv_ne
  have hneg_lim : ∫ ξ, -(r / 2) * w ξ * ⟪S_clm v, ξ - xbar⟫_ℝ ∂μ < 0 := by
    rw [hlim_val]; linarith [show 0 < (r / 2) * (∫ ξ, w ξ ∂μ) * ⟪S_clm v, v⟫_ℝ by positivity]
  obtain ⟨k, hk⟩ := (hint_lim.eventually (Iio_mem_nhds hneg_lim)).exists
  have htkU : γ (t k) ∈ U := hγ_mem (t k) ⟨(ht_mem k).1, (ht_mem k).2.trans (by linarith)⟩
  have hint_tk : Integrable (fun ξ ↦ bregmanDiv F ξ (γ (t k)) ^ (r / 2)) μ :=
    (integrable_bregmanDivExt_moments hU hUconv hF hPos μ hμ_null hr hmom_μ
      (Or.inl htkU)).1.congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [bregmanDivExt_eq_bregmanDiv hU hF htkU])
  have hq_int : ∫ ξ, q k ξ ∂μ =
      (∫ ξ, bregmanDiv F ξ (γ (t k)) ^ (r / 2) ∂μ -
        ∫ ξ, bregmanDivExt F U xbar ξ ^ (r / 2) ∂μ) / t k := by
    simp only [q]; rw [integral_div, integral_sub hint_tk hmom_int.1]
  rw [hq_int, div_neg_iff] at hk
  rcases hk with ⟨_, h0⟩ | ⟨hsub_neg, _⟩
  · linarith [(ht_mem k).1]
  · exact ⟨γ (t k), htkU, sub_neg.mp hsub_neg⟩

end IntegrabilityAndVariation

end Papers.arxiv_2604_02354

end
