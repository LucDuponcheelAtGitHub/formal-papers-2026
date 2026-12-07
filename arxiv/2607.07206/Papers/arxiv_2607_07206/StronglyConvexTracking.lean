module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Causal Optimizer Interaction
   Calculus: Hidden Geometric Relaxation and Identifiable Interventions", arXiv:2607.07206 (v2),
   https://arxiv.org/abs/2607.07206v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07206.MobiusBridge
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strong-Convexity Relaxation Bridge and Finite-Response Tracking

This module formalizes the globally strongly convex regular hidden relaxation bridge, the ridge
logistic regression instantiation, and the finite-horizon gradient-descent pair-effect tracking
bounds from Sections 8.1 and 8.5 and Appendix E.1 of Zavier Li, *Causal Optimizer Interaction
Calculus: Hidden Geometric Relaxation and Identifiable Interventions* (`arXiv:2607.07206v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07206.strongConvex_coercive_lower_bound`,
  `existsUnique_isMinOn_of_strongConvexOn`, `isLocallyUniformlyInfCompactOn_of_strongConvexOn`,
  `mul_norm_sq_le_inner_hessianOperator_of_strongConvexOn`,
  `isRegularHiddenRelaxation_of_strongConvexOn`, `strongConvexMinimizer`,
  `mobius_schur_bridge_of_strongConvexOn`: smooth globally strongly convex objectives satisfy
  `IsRegularHiddenRelaxation` and the pairwise Möbius--Schur bridge.
* `Papers.arxiv_2607_07206.logisticLoss`, `meanLogisticLoss`, `ridgeLogisticEnergy`,
  `ridgeLogisticPerturbedEnergy`, `isRegularHiddenRelaxation_ridgeLogisticPerturbed`:
  joint non-vacuity via $C^\infty$ strongly convex ridge logistic regression with additive convex
  interventions on an open neighborhood of $[0, 1]^m$.
* `Papers.arxiv_2607_07206.StrongConvexOn.isPolyakLojasiewicz_of_hasFDerivAt`,
  `strongConvex_gd_gap_le`, `strongConvex_gd_gap_tendsto_zero`,
  `abs_booleanEffect_pair_gd_sub_le`, `tendsto_booleanEffect_pair_gd`,
  `abs_booleanEffect_pair_gd_sub_schur_le`, `tendsto_booleanEffect_pair_gd_schur`,
  `ridgeLogisticPerturbed_gd_tracks_schur`, `tendsto_ridgeLogisticPerturbed_gd_tracks_schur`:
  Polyak--Łojasiewicz linear convergence and finite-response Schur tracking.

## Source correspondence

* `sections/08_experiments.tex` (8.1, 8.5),
  `appendix/e_experiment_details.tex` (E.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07206

open Set Filter Topology Finset Metric
open NumberTheory.BracketingCover (closedUnitCube mem_closedUnitCube_iff)
open TauCeti (hessianOperator fderiv_gradient)
open scoped RealInnerProductSpace ContDiff Gradient

/-! ### 1. Globally strongly convex regular hidden relaxation bridge -/

section StronglyConvexBridge

/-- Tangency lower bound using `∇` for a differentiable $\mu$-strongly convex function. -/
theorem strongConvex_add_inner_add_half_le_of_gradient {E_S : Type*}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {μ : ℝ} {f : E_S → ℝ} (hf : StrongConvexOn Set.univ μ f) {σ : E_S}
    (hd : DifferentiableAt ℝ f σ) (σ' : E_S) :
    f σ + ⟪∇ f σ, σ' - σ⟫ + μ / 2 * ‖σ' - σ‖ ^ 2 ≤ f σ' := by
  have hfd : HasFDerivAt f (innerSL ℝ (∇ f σ)) σ := by
    have heq : innerSL ℝ (∇ f σ) = fderiv ℝ f σ :=
      ContinuousLinearMap.ext fun _ ↦ inner_gradient_left
    rw [heq]
    exact hd.hasFDerivAt
  exact hf.add_inner_add_half_le_of_hasFDerivAt hfd σ'

/-- Quadratic coercivity bound from $\mu$-strong convexity at the origin:
$f(\sigma) \ge f(0) + \langle \nabla f(0), \sigma \rangle + \frac{\mu}{2}\|\sigma\|^2$. -/
theorem strongConvex_coercive_lower_bound {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S] {μ : ℝ} {f : E_S → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hd0 : DifferentiableAt ℝ f 0) (σ : E_S) :
    f 0 + ⟪∇ f 0, σ⟫ + μ / 2 * ‖σ‖ ^ 2 ≤ f σ := by
  simpa only [sub_zero] using strongConvex_add_inner_add_half_le_of_gradient hf hd0 σ

private theorem norm_sq_le_of_strongConvex_sublevel {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S] {μ c : ℝ} {f : E_S → ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hd0 : DifferentiableAt ℝ f 0)
    {σ : E_S} (hsub : f σ ≤ c) :
    ‖σ‖ ^ 2 ≤ (4 / μ) * (c - f 0 + ‖∇ f 0‖ ^ 2 / μ) := by
  have hlow := strongConvex_coercive_lower_bound hf hd0 σ
  have hcs : -⟪∇ f 0, σ⟫ ≤ ‖∇ f 0‖ * ‖σ‖ := by
    simpa [inner_neg_left] using real_inner_le_norm (-∇ f 0) σ
  have hsq : 0 ≤ (μ / 2 * ‖σ‖ - ‖∇ f 0‖) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ.le
  have hμne : μ ≠ 0 := hμ.ne'
  have hquad : ‖∇ f 0‖ * ‖σ‖ ≤ μ / 4 * ‖σ‖ ^ 2 + ‖∇ f 0‖ ^ 2 / μ := by
    have hcalc : (μ / 2 * ‖σ‖ - ‖∇ f 0‖) ^ 2 / μ =
        μ / 4 * ‖σ‖ ^ 2 + ‖∇ f 0‖ ^ 2 / μ - ‖∇ f 0‖ * ‖σ‖ := by field_simp; ring
    linarith
  have hbound : μ / 4 * ‖σ‖ ^ 2 ≤ c - f 0 + ‖∇ f 0‖ ^ 2 / μ := by linarith
  have hmul : (4 / μ) * (μ / 4 * ‖σ‖ ^ 2) = ‖σ‖ ^ 2 := by field_simp
  calc
    ‖σ‖ ^ 2 = (4 / μ) * (μ / 4 * ‖σ‖ ^ 2) := hmul.symm
    _ ≤ (4 / μ) * (c - f 0 + ‖∇ f 0‖ ^ 2 / μ) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)

/-- Existence and uniqueness of the global minimizer of a continuous $\mu$-strongly convex
function ($\mu > 0$) on a finite-dimensional real inner product space. -/
theorem existsUnique_isMinOn_of_strongConvexOn {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S] {μ : ℝ} {f : E_S → ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hd0 : DifferentiableAt ℝ f 0)
    (hcont : Continuous f) :
    ∃! σStar : E_S, ∀ σ : E_S, f σStar ≤ f σ := by
  let R : ℝ := 2 * ‖∇ f 0‖ / μ + 1
  have hRpos : 0 < R := by positivity
  obtain ⟨σStar, hσStar_mem, hσStar_min⟩ := (isCompact_closedBall (0 : E_S) R).exists_isMinOn
    ⟨0, mem_closedBall_self hRpos.le⟩ hcont.continuousOn
  have hmin : ∀ σ : E_S, f σStar ≤ f σ := fun σ ↦ by
    by_cases hmem : σ ∈ closedBall (0 : E_S) R
    · exact hσStar_min hmem
    · rw [mem_closedBall_zero_iff, not_le] at hmem
      have hlow := strongConvex_coercive_lower_bound hf hd0 σ
      have hcs : -⟪∇ f 0, σ⟫ ≤ ‖∇ f 0‖ * ‖σ‖ := by
        simpa [inner_neg_left] using real_inner_le_norm (-∇ f 0) σ
      have hR1 : 2 * ‖∇ f 0‖ / μ < ‖σ‖ := by linarith
      have hR2 : ‖∇ f 0‖ < μ / 2 * ‖σ‖ := by
        have := mul_lt_mul_of_pos_left hR1 hμ
        have hcalc : μ * (2 * ‖∇ f 0‖ / μ) = 2 * ‖∇ f 0‖ := by field_simp [hμ.ne']
        linarith
      have hpos_norm : 0 < ‖σ‖ := by
        have : 0 ≤ 2 * ‖∇ f 0‖ / μ := by positivity
        linarith
      have hgt0 : f 0 < f σ := by nlinarith
      exact (hσStar_min (mem_closedBall_self hRpos.le)).trans hgt0.le
  refine ⟨σStar, hmin, fun σ' hmin' ↦ ?_⟩
  have hq := hf.half_mul_norm_sub_sq_le_of_isMin (fun σ _ ↦ hmin σ) σ'
  have hle0 : μ / 2 * ‖σ' - σStar‖ ^ 2 ≤ 0 := hq.trans (sub_nonpos.mpr (hmin' σStar))
  have hsq0 : ‖σ' - σStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 (by positivity)
  have hnorm0 : ‖σ' - σStar‖ = 0 := by nlinarith [norm_nonneg (σ' - σStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Local uniform inf-compactness of a $C^{r+1}$ family of $\mu$-strongly convex objectives
($\mu > 0$) over an open parameter domain `Y_set ×ˢ U`. -/
theorem isLocallyUniformlyInfCompactOn_of_strongConvexOn {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ}
    (hY : IsOpen Y_set) (hU : IsOpen U) (hμ : 0 < μ)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2)) :
    IsLocallyUniformlyInfCompactOn (Y_set ×ˢ U) Set.univ (fun z σ ↦ E z.1 σ z.2) := by
  rw [isLocallyUniformlyInfCompactOn_iff]
  intro K hKZ hK c
  by_cases hKne : K.Nonempty
  · have hOpenZU : IsOpen (Y_set ×ˢ U) := hY.prod hU
    have hCont0 : ContinuousOn (fun z : E_Y × (Fin m → ℝ) ↦ E z.1 0 z.2) K :=
      (hE.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hKZ hz, trivial⟩)
    have hGradCD : ∀ z ∈ Y_set ×ˢ U,
        ContDiffAt ℝ ((r : ℕ) : ℕ∞ω) (fun z' : E_Y × (Fin m → ℝ) ↦ gradHidden E z'.1 0 z'.2) z :=
      fun z hz ↦ by
        have hAt := hE.contDiffAt ((hOpenZU.prod isOpen_univ).mem_nhds
          (⟨hz, trivial⟩ : (z, (0 : E_S)) ∈ (Y_set ×ˢ U) ×ˢ Set.univ))
        have hcd := (contDiffAt_gradient_uncurry hAt).comp z
          (contDiffAt_id.prodMk contDiffAt_const)
        simpa only [Function.comp_def, id_eq, ← gradHidden_apply] using hcd
    have hContG : ContinuousOn (fun z : E_Y × (Fin m → ℝ) ↦ ‖gradHidden E z.1 0 z.2‖) K :=
      fun z hz ↦ ((hGradCD z (hKZ hz)).continuousAt.norm).continuousWithinAt
    obtain ⟨z_min, hz_minK, hz_min⟩ := hK.exists_isMinOn hKne hCont0
    obtain ⟨z_max, hz_maxK, hz_max⟩ := hK.exists_isMaxOn hKne hContG
    let E_lo : ℝ := E z_min.1 0 z_min.2
    let G_hi : ℝ := ‖gradHidden E z_max.1 0 z_max.2‖
    let R : ℝ := 1 + (4 / μ) * max 0 (c - E_lo + G_hi ^ 2 / μ)
    refine ⟨closedBall (0 : E_S) R, subset_univ _, isCompact_closedBall 0 R, fun σ hσ ↦ ?_⟩
    rcases hσ with ⟨_, z, hzK, hEz⟩
    have hzZU : z ∈ Y_set ×ˢ U := hKZ hzK
    have hd0 : DifferentiableAt ℝ (fun σ' ↦ E z.1 σ' z.2) 0 := by
      have hAt := hE.contDiffAt ((hOpenZU.prod isOpen_univ).mem_nhds
        (⟨hzZU, trivial⟩ : (z, (0 : E_S)) ∈ (Y_set ×ˢ U) ×ˢ Set.univ))
      exact (hAt.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by exact_mod_cast Nat.succ_ne_zero r)
    have hsq := norm_sq_le_of_strongConvex_sublevel hμ (hStrong z hzZU) hd0 hEz
    rw [← gradHidden_apply] at hsq
    have hE_ge : E_lo ≤ E z.1 0 z.2 := hz_min hzK
    have hG_le : ‖gradHidden E z.1 0 z.2‖ ≤ G_hi := hz_max hzK
    have hG_sq : ‖gradHidden E z.1 0 z.2‖ ^ 2 / μ ≤ G_hi ^ 2 / μ := by
      have hsq_le : ‖gradHidden E z.1 0 z.2‖ ^ 2 ≤ G_hi ^ 2 := by
        nlinarith [norm_nonneg (gradHidden E z.1 0 z.2), norm_nonneg G_hi]
      exact div_le_div_of_nonneg_right hsq_le hμ.le
    have hRHS : (4 / μ) * (c - E z.1 0 z.2 + ‖gradHidden E z.1 0 z.2‖ ^ 2 / μ) ≤
        (4 / μ) * max 0 (c - E_lo + G_hi ^ 2 / μ) :=
      mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_right 0 _)) (by positivity)
    have hnorm_le : ‖σ‖ ≤ R := by
      by_cases h1 : ‖σ‖ ≤ 1
      · have hnonneg : 0 ≤ (4 / μ) * max 0 (c - E_lo + G_hi ^ 2 / μ) :=
          mul_nonneg (by positivity) (le_max_left 0 _)
        linarith
      · push Not at h1
        have hle_sq : ‖σ‖ ≤ ‖σ‖ ^ 2 := by nlinarith
        have : ‖σ‖ ≤ (4 / μ) * max 0 (c - E_lo + G_hi ^ 2 / μ) := by
          linarith [hle_sq, hsq, hRHS]
        linarith
    simpa [mem_closedBall_zero_iff] using hnorm_le
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨∅, subset_univ _, isCompact_empty, ?_⟩; simp [hKne]

/-- Strong-convexity lower bound on the Hessian quadratic form:
$\mu \|v\|^2 \le \langle v, D^2 f(\sigma) v \rangle$. -/
theorem mul_norm_sq_le_inner_hessianOperator_of_strongConvexOn {E_S : Type*}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {μ : ℝ} {f : E_S → ℝ} (hf : StrongConvexOn Set.univ μ f)
    (hd : ∀ σ' : E_S, DifferentiableAt ℝ f σ') {σ : E_S} (hf2 : ContDiffAt ℝ 2 f σ)
    (v : E_S) :
    μ * ‖v‖ ^ 2 ≤ ⟪v, hessianOperator f σ v⟫ := by
  have hmono : ∀ x y : E_S, μ * ‖y - x‖ ^ 2 ≤ ⟪∇ f y - ∇ f x, y - x⟫ := by
    intro x y
    have h1 := strongConvex_add_inner_add_half_le_of_gradient hf (hd x) y
    have h2 := strongConvex_add_inner_add_half_le_of_gradient hf (hd y) x
    rw [norm_sub_rev x y, show x - y = -(y - x) by abel, inner_neg_right] at h2
    rw [inner_sub_left]; linarith
  have hslope_le : ∀ t ∈ Ioi (0 : ℝ),
      μ * ‖v‖ ^ 2 ≤ ⟪slope (fun τ : ℝ ↦ ∇ f (σ + τ • v)) 0 t, v⟫ := by
    intro t ht
    have htpos : 0 < t := ht
    have hm := hmono σ (σ + t • v)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow,
      real_inner_smul_right] at hm
    have hm' : t * (μ * ‖v‖ ^ 2) ≤ ⟪∇ f (σ + t • v) - ∇ f σ, v⟫ := by
      have hdiv := div_le_div_of_nonneg_right hm htpos.le
      have htne : t ≠ 0 := htpos.ne'
      have hL : μ * (t ^ 2 * ‖v‖ ^ 2) / t = t * (μ * ‖v‖ ^ 2) := by field_simp
      have hR : t * ⟪∇ f (σ + t • v) - ∇ f σ, v⟫ / t = ⟪∇ f (σ + t • v) - ∇ f σ, v⟫ := by
        field_simp
      linarith
    have hslope_eq : slope (fun τ : ℝ ↦ ∇ f (σ + τ • v)) 0 t =
        t⁻¹ • (∇ f (σ + t • v) - ∇ f σ) := by
      simp [slope_def_module, sub_zero]
    rw [hslope_eq, real_inner_smul_left]
    have hdiv := div_le_div_of_nonneg_right hm' htpos.le
    have htne : t ≠ 0 := htpos.ne'
    have hL : t * (μ * ‖v‖ ^ 2) / t = μ * ‖v‖ ^ 2 := by field_simp
    rw [hL] at hdiv
    simpa [inv_mul_eq_div] using hdiv
  have hE_u : ContDiffAt ℝ 2 (fun p : Unit × E_S ↦ f p.2) ((), σ) :=
    hf2.comp ((), σ) contDiffAt_snd
  have hd_g : DifferentiableAt ℝ (∇ f) σ :=
    ((contDiffAt_gradient_uncurry (r := 1) hE_u).comp σ
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hpath : HasDerivAt (fun τ : ℝ ↦ σ + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add σ
  have hfd_g : HasFDerivAt (∇ f) (hessianOperator f σ) (σ + (0 : ℝ) • v) := by
    rw [← fderiv_gradient]
    simpa only [zero_smul, add_zero] using hd_g.hasFDerivAt
  have hderiv : HasDerivAt (fun τ : ℝ ↦ ∇ f (σ + τ • v)) (hessianOperator f σ v) 0 := by
    simpa only [Function.comp_def] using hfd_g.comp_hasDerivAt 0 hpath
  have htend_slope :
      Tendsto (slope (fun τ : ℝ ↦ ∇ f (σ + τ • v)) 0) (𝓝[>] 0)
        (𝓝 (hessianOperator f σ v)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  have htend_inner :
      Tendsto (fun t : ℝ ↦ ⟪slope (fun τ : ℝ ↦ ∇ f (σ + τ • v)) 0 t, v⟫) (𝓝[>] 0)
        (𝓝 ⟪hessianOperator f σ v, v⟫) :=
    (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp htend_slope
  have hle : μ * ‖v‖ ^ 2 ≤ ⟪hessianOperator f σ v, v⟫ :=
    ge_of_tendsto htend_inner (Filter.eventually_of_mem self_mem_nhdsWithin hslope_le)
  rwa [real_inner_comm] at hle

/-- Packaging theorem: any $C^{r+1}$ ($r \ge 2$) family of globally $\mu$-strongly convex
objectives ($\mu > 0$) with fiberwise minimizer section `σStar` satisfies
`IsRegularHiddenRelaxation` on `Y_set ×ˢ U` with `S_set = Set.univ`. -/
theorem isRegularHiddenRelaxation_of_strongConvexOn {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}
    (hY : IsOpen Y_set) (hU : IsOpen U) (hCube : closedUnitCube m ⊆ U) (hr : 2 ≤ r) (hμ : 0 < μ)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2))
    (hMin : ∀ z ∈ Y_set ×ˢ U, ∀ σ : E_S, E z.1 (σStar z) z.2 ≤ E z.1 σ z.2) :
    IsRegularHiddenRelaxation Y_set Set.univ U r E σStar where
  isOpen_Y := hY
  isOpen_S := isOpen_univ
  isOpen_U := hU
  closedUnitCube_subset_U := hCube
  two_le_r := hr
  contDiffOn_E := hE
  infCompact := isLocallyUniformlyInfCompactOn_of_strongConvexOn hY hU hμ hE hStrong
  mapsTo_σStar := mapsTo_univ _ _
  isMinimizer z hz σ _ := hMin z hz σ
  uniqueMinimizer z hz σ _ hle := by
    have hq := (hStrong z hz).half_mul_norm_sub_sq_le_of_isMin
      (fun σ' _ ↦ hMin z hz σ') σ
    have hle0 : μ / 2 * ‖σ - σStar z‖ ^ 2 ≤ 0 := hq.trans (sub_nonpos.mpr hle)
    have hsq0 : ‖σ - σStar z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 (by positivity)
    have hnorm0 : ‖σ - σStar z‖ = 0 := by nlinarith [norm_nonneg (σ - σStar z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  posDef_hessian z hz v hv := by
    have hOpenZU : IsOpen (Y_set ×ˢ U) := hY.prod hU
    have hcd : ∀ σ' : E_S, ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) (fun s ↦ E z.1 s z.2) σ' :=
      fun σ' ↦ (hE.contDiffAt ((hOpenZU.prod isOpen_univ).mem_nhds
        (⟨hz, trivial⟩ : (z, σ') ∈ (Y_set ×ˢ U) ×ˢ Set.univ))).comp σ'
        (contDiffAt_const.prodMk contDiffAt_id)
    have hd : ∀ σ' : E_S, DifferentiableAt ℝ (fun s ↦ E z.1 s z.2) σ' :=
      fun σ' ↦ (hcd σ').differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
    have hf2 : ContDiffAt ℝ 2 (fun s ↦ E z.1 s z.2) (σStar z) :=
      (hcd (σStar z)).of_le (by exact_mod_cast (by linarith : (2 : ℕ) ≤ r + 1))
    have hbound := mul_norm_sq_le_inner_hessianOperator_of_strongConvexOn (hStrong z hz) hd hf2 v
    have hpos : 0 < μ * ‖v‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv))
    rw [hessianHidden_apply]
    exact hpos.trans_le hbound

/-- Canonical unique fiber minimizer section induced by a strongly convex energy. -/
noncomputable def strongConvexMinimizer {E_Y E_S : Type*} {m : ℕ} [Zero E_S]
    (E : E_Y → E_S → (Fin m → ℝ) → ℝ) (z : E_Y × (Fin m → ℝ)) : E_S :=
  @dite E_S (∃ σ : E_S, ∀ σ' : E_S, E z.1 σ z.2 ≤ E z.1 σ' z.2)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Global optimality of `strongConvexMinimizer` on `Y_set ×ˢ U`. -/
theorem strongConvexMinimizer_isMin {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ}
    (hY : IsOpen Y_set) (hU : IsOpen U) (hμ : 0 < μ)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2))
    {z : E_Y × (Fin m → ℝ)} (hz : z ∈ Y_set ×ˢ U) (σ : E_S) :
    E z.1 (strongConvexMinimizer E z) z.2 ≤ E z.1 σ z.2 := by
  have hOpenZU : IsOpen (Y_set ×ˢ U) := hY.prod hU
  have hcd : ∀ σ' : E_S, ContDiffAt ℝ ((r + 1 : ℕ) : ℕ∞ω) (fun s ↦ E z.1 s z.2) σ' :=
    fun σ' ↦ (hE.contDiffAt ((hOpenZU.prod isOpen_univ).mem_nhds
      (⟨hz, trivial⟩ : (z, σ') ∈ (Y_set ×ˢ U) ×ˢ Set.univ))).comp σ'
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd0 : DifferentiableAt ℝ (fun s ↦ E z.1 s z.2) 0 :=
    (hcd 0).differentiableAt (by exact_mod_cast Nat.succ_ne_zero r)
  have hcont : Continuous (fun s ↦ E z.1 s z.2) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hcd s).continuousAt
  obtain ⟨σStar, hmin, -⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hμ (hStrong z hz) hd0 hcont
  have hex : ∃ s : E_S, ∀ s' : E_S, E z.1 s z.2 ≤ E z.1 s' z.2 := ⟨σStar, hmin⟩
  rw [strongConvexMinimizer, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex σ

/-- Packaging `strongConvexMinimizer` into `IsRegularHiddenRelaxation`. -/
theorem isRegularHiddenRelaxation_strongConvexMinimizer {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ}
    (hY : IsOpen Y_set) (hU : IsOpen U) (hCube : closedUnitCube m ⊆ U) (hr : 2 ≤ r) (hμ : 0 < μ)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2)) :
    IsRegularHiddenRelaxation Y_set Set.univ U r E (strongConvexMinimizer E) :=
  isRegularHiddenRelaxation_of_strongConvexOn hY hU hCube hr hμ hE hStrong
    fun _ hz ↦ strongConvexMinimizer_isMin hY hU hμ hE hStrong hz

/-- Direct Möbius--Schur bridge for smooth globally strongly convex objectives under affine
interventions. -/
theorem mobius_schur_bridge_of_strongConvexOn {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    (hY : IsOpen Y_set) (hU : IsOpen U) (hCube : closedUnitCube m ⊆ U) (hr : 2 ≤ r) (hμ : 0 < μ)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2))
    (hMin : ∀ z ∈ Y_set ×ˢ U, ∀ σ : E_S, E z.1 (σStar z) z.2 ≤ E z.1 σ z.2)
    (hAff : ∀ y ∈ Y_set, ∀ σ : E_S, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {i j : Fin m} (hij : i ≠ j) :
    booleanEffect (fun A ↦ reducedEnergy E σStar (y, booleanVertex A)) {i, j} =
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ⟪∇ (Δ i y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)),
          (hessianHidden E y (σStar (y, s • Pi.single i 1 + t • Pi.single j 1))
            (s • Pi.single i 1 + t • Pi.single j 1)).inverse
            (∇ (Δ j y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)))⟫ :=
  let hReg := isRegularHiddenRelaxation_of_strongConvexOn hY hU hCube hr hμ hE hStrong hMin
  hReg.mobius_schur_bridge (fun y' hy' σ _ u' hu' ↦ hAff y' hy' σ u' hu') hy hij

end StronglyConvexBridge

/-! ### 2. Concrete Section 8.1 ridge logistic instantiation -/

section RidgeLogisticModel

/-- Scalar binary logistic loss $\ell(t) = \log(1 + e^{-t})$. -/
noncomputable def logisticLoss (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-t))

/-- Definitional unfolding of `logisticLoss`. -/
@[simp]
theorem logisticLoss_apply (t : ℝ) : logisticLoss t = Real.log (1 + Real.exp (-t)) := by rfl

/-- Positivity of `logisticLoss` everywhere on $\mathbb{R}$. -/
theorem logisticLoss_pos (t : ℝ) : 0 < logisticLoss t :=
  Real.log_pos (by linarith [Real.exp_pos (-t)])

/-- Infinite differentiability of `logisticLoss`. -/
theorem contDiff_logisticLoss {n : ℕ∞ω} : ContDiff ℝ n logisticLoss :=
  (contDiff_const.add contDiff_id.neg.exp).log fun t ↦ by positivity

/-- First derivative $\ell'(t) = -(1 + e^t)^{-1}$. -/
theorem hasDerivAt_logisticLoss (t : ℝ) :
    HasDerivAt logisticLoss (-(1 + Real.exp t)⁻¹) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).fun_neg.exp.const_add (1 : ℝ)
  have h2 := h1.log (by positivity : 1 + Real.exp (-t) ≠ 0)
  have hcalc : -Real.exp (-t) / (1 + Real.exp (-t)) = -(1 + Real.exp t)⁻¹ := by
    rw [Real.exp_neg]
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hden : 1 + Real.exp t ≠ 0 := by positivity
    field_simp
    ring
  rw [hcalc] at h2
  exact h2

/-- Second derivative $\ell''(t) = e^t / (1 + e^t)^2$. -/
theorem hasDerivAt_logisticLoss_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1 + Real.exp x)⁻¹) (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp t) t := by
    simpa using (hasDerivAt_id' t).exp.const_add (1 : ℝ)
  have h2 := (h1.fun_inv (by positivity : 1 + Real.exp t ≠ 0)).fun_neg
  simpa [neg_div] using h2

/-- Pointwise formula for `(deriv^[2] logisticLoss) t`. -/
theorem deriv2_logisticLoss (t : ℝ) :
    (deriv^[2] logisticLoss) t = Real.exp t / (1 + Real.exp t) ^ 2 := by
  have hd : deriv logisticLoss = fun x : ℝ ↦ -(1 + Real.exp x)⁻¹ :=
    funext fun x ↦ (hasDerivAt_logisticLoss x).deriv
  change deriv (deriv logisticLoss) t = _
  rw [hd]
  exact (hasDerivAt_logisticLoss_deriv t).deriv

/-- Global convexity of `logisticLoss` on $\mathbb{R}$. -/
theorem convexOn_logisticLoss : ConvexOn ℝ Set.univ logisticLoss := by
  have hd1 : Differentiable ℝ logisticLoss := fun t ↦ (hasDerivAt_logisticLoss t).differentiableAt
  have hd_eq : deriv logisticLoss = fun x : ℝ ↦ -(1 + Real.exp x)⁻¹ :=
    funext fun x ↦ (hasDerivAt_logisticLoss x).deriv
  have hd2 : Differentiable ℝ (deriv logisticLoss) := by
    rw [hd_eq]; exact fun t ↦ (hasDerivAt_logisticLoss_deriv t).differentiableAt
  refine convexOn_univ_of_deriv2_nonneg hd1 hd2 fun t ↦ ?_
  rw [deriv2_logisticLoss]
  positivity

/-- Curvature bound $0 \le e^t / (1 + e^t)^2 \le 1 / 4$. -/
private theorem exp_div_one_add_exp_sq_le (t : ℝ) :
    Real.exp t / (1 + Real.exp t) ^ 2 ≤ 1 / 4 := by
  have hsq : 0 ≤ (1 - Real.exp t) ^ 2 := sq_nonneg _
  have hden : 0 < (1 + Real.exp t) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  linarith

/-- Negative-curvature modulus bound: `-logisticLoss` is `(-1/4)`-strongly convex on
$\mathbb{R}$. -/
theorem strongConvexOn_neg_logisticLoss :
    StrongConvexOn Set.univ (-(1 / 4 : ℝ)) (fun t ↦ -logisticLoss t) := by
  rw [strongConvexOn_iff_convex]
  let q : ℝ → ℝ := fun t ↦ (1 / 8 : ℝ) * t ^ 2 - logisticLoss t
  have hq_eq : (fun t : ℝ ↦ -logisticLoss t - -(1 / 4 : ℝ) / 2 * ‖t‖ ^ 2) = q := by
    ext t
    simp only [q, Real.norm_eq_abs, sq_abs]
    ring
  rw [hq_eq]
  have hqd1 : ∀ t : ℝ, HasDerivAt q (t / 4 + (1 + Real.exp t)⁻¹) t := fun t ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ (1 / 8 : ℝ) * x ^ 2) (t / 4) t := by
      have hsq := (hasDerivAt_pow 2 t).const_mul (1 / 8 : ℝ)
      rwa [show (1 / 8 : ℝ) * (↑(2 : ℕ) * t ^ (2 - 1)) = t / 4 by norm_num; ring] at hsq
    simpa [q, sub_eq_add_neg] using hp.fun_sub (hasDerivAt_logisticLoss t)
  have hqd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x / 4 + (1 + Real.exp x)⁻¹)
      (1 / 4 - Real.exp t / (1 + Real.exp t) ^ 2) t := fun t ↦ by
    have hx : HasDerivAt (fun x : ℝ ↦ x / 4) (1 / 4) t :=
      (hasDerivAt_id' t).div_const 4
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp t) t := by
      simpa using (hasDerivAt_id' t).exp.const_add (1 : ℝ)
    have hinv : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹)
        (-(Real.exp t / (1 + Real.exp t) ^ 2)) t := by
      simpa [neg_div] using h1.fun_inv (by positivity : 1 + Real.exp t ≠ 0)
    simpa [sub_eq_add_neg] using hx.fun_add hinv
  have hd_eq : deriv q = fun x : ℝ ↦ x / 4 + (1 + Real.exp x)⁻¹ :=
    funext fun x ↦ (hqd1 x).deriv
  refine convexOn_univ_of_deriv2_nonneg (fun t ↦ (hqd1 t).differentiableAt) ?_ fun t ↦ ?_
  · rw [hd_eq]; exact fun t ↦ (hqd2 t).differentiableAt
  · change 0 ≤ deriv (deriv q) t
    rw [hd_eq, (hqd2 t).deriv]
    linarith [exp_div_one_add_exp_sq_le t]

/-- `(1/4)`-Lipschitz continuity of the scalar derivative $\ell'(t) = -(1 + e^t)^{-1}$. -/
theorem abs_logisticLoss_deriv_sub_le (s t : ℝ) :
    |-(1 + Real.exp s)⁻¹ - -(1 + Real.exp t)⁻¹| ≤ (1 / 4 : ℝ) * |s - t| := by
  have hb := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hasDerivAt_logisticLoss_deriv x).differentiableAt)
    (fun x _ ↦ by
      rw [(hasDerivAt_logisticLoss_deriv x).deriv, Real.norm_of_nonneg (by positivity)]
      exact exp_div_one_add_exp_sq_le x)
    (mem_univ t) (mem_univ s)
  simpa only [Real.norm_eq_abs] using hb

private theorem strongConvexOn_add_of_univ {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {μ₁ μ₂ : ℝ} {f₁ f₂ : E_S → ℝ}
    (hf₁ : StrongConvexOn Set.univ μ₁ f₁) (hf₂ : StrongConvexOn Set.univ μ₂ f₂) :
    StrongConvexOn Set.univ (μ₁ + μ₂) (fun w ↦ f₁ w + f₂ w) := by
  rw [strongConvexOn_iff_convex] at hf₁ hf₂ ⊢
  have heq : (fun x : E_S ↦ f₁ x + f₂ x - (μ₁ + μ₂) / 2 * ‖x‖ ^ 2) =
      (fun x : E_S ↦ f₁ x - μ₁ / 2 * ‖x‖ ^ 2) + (fun x : E_S ↦ f₂ x - μ₂ / 2 * ‖x‖ ^ 2) := by
    ext x; simp only [Pi.add_apply]; ring
  rw [heq]
  exact hf₁.add hf₂

private theorem strongConvexOn_const_mul_of_nonneg {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {c μ : ℝ} (hc : 0 ≤ c) {f : E_S → ℝ}
    (hf : StrongConvexOn Set.univ μ f) :
    StrongConvexOn Set.univ (c * μ) (fun w ↦ c * f w) := by
  rw [strongConvexOn_iff_convex] at hf ⊢
  have heq : (fun x : E_S ↦ c * f x - c * μ / 2 * ‖x‖ ^ 2) =
      fun x : E_S ↦ c • (f x - μ / 2 * ‖x‖ ^ 2) := by
    ext x; simp only [smul_eq_mul]; ring
  rw [heq]
  exact hf.smul hc

private theorem strongConvexOn_sum_univ {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {ι : Type*} (S : Finset ι) (μ : ι → ℝ) (f : ι → E_S → ℝ)
    (hf : ∀ i ∈ S, StrongConvexOn Set.univ (μ i) (f i)) :
    StrongConvexOn Set.univ (∑ i ∈ S, μ i) (fun w ↦ ∑ i ∈ S, f i w) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, strongConvexOn_zero]
    exact convexOn_const 0 convex_univ
  | @insert a S' ha ih =>
    simp only [Finset.sum_insert ha]
    exact strongConvexOn_add_of_univ (hf a (Finset.mem_insert_self a S'))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Mean sample logistic loss $\frac{1}{N} \sum_{n=1}^N \ell(y_n \langle x_n, w \rangle)$. -/
noncomputable def meanLogisticLoss {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) (w : E_S) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, logisticLoss (y n * ⟪x n, w⟫)

/-- Definitional unfolding of `meanLogisticLoss`. -/
@[simp]
theorem meanLogisticLoss_apply {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) (w : E_S) :
    meanLogisticLoss x y w = (N : ℝ)⁻¹ * ∑ n : Fin N, logisticLoss (y n * ⟪x n, w⟫) := by
  rfl

/-- Explicit Riesz gradient of `meanLogisticLoss`. -/
noncomputable def gradMeanLogisticLoss {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) (w : E_S) : E_S :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, (-(y n * (1 + Real.exp (y n * ⟪x n, w⟫))⁻¹)) • x n

/-- Definitional unfolding of `gradMeanLogisticLoss`. -/
@[simp]
theorem gradMeanLogisticLoss_apply {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) (w : E_S) :
    gradMeanLogisticLoss x y w =
      (N : ℝ)⁻¹ • ∑ n : Fin N, (-(y n * (1 + Real.exp (y n * ⟪x n, w⟫))⁻¹)) • x n := by
  rfl

/-- Analytic smoothness bound $\frac{1}{4N} \sum_{n=1}^N y_n^2 \|x_n\|^2$ for
`meanLogisticLoss`. -/
noncomputable def meanLogisticSmoothness {E_S : Type*} [SeminormedAddCommGroup E_S]
    {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, y n ^ 2 * ‖x n‖ ^ 2 / 4

/-- Definitional unfolding of `meanLogisticSmoothness`. -/
@[simp]
theorem meanLogisticSmoothness_apply {E_S : Type*} [SeminormedAddCommGroup E_S]
    {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) :
    meanLogisticSmoothness x y = (N : ℝ)⁻¹ * ∑ n : Fin N, y n ^ 2 * ‖x n‖ ^ 2 / 4 := by
  rfl

/-- Infinite differentiability of `meanLogisticLoss`. -/
theorem contDiff_meanLogisticLoss {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (meanLogisticLoss x y) := by
  have heq : meanLogisticLoss x y =
      fun w ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, logisticLoss (y k * ⟪x k, w⟫) := by
    ext w; exact meanLogisticLoss_apply x y w
  rw [heq]
  refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)
  exact contDiff_logisticLoss.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))

/-- Global convexity of `meanLogisticLoss`. -/
theorem convexOn_meanLogisticLoss {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (meanLogisticLoss x y) := by
  have hterm : ∀ k : Fin N, ConvexOn ℝ Set.univ (fun w : E_S ↦ logisticLoss (y k * ⟪x k, w⟫)) :=
    fun k ↦ ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ by
      have hlin : y k * ⟪x k, a • w₁ + b • w₂⟫ =
          a * (y k * ⟪x k, w₁⟫) + b * (y k * ⟪x k, w₂⟫) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
      dsimp only
      rw [hlin]
      simpa only [smul_eq_mul] using
        convexOn_logisticLoss.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hsum : ConvexOn ℝ Set.univ (fun w : E_S ↦ ∑ k : Fin N, logisticLoss (y k * ⟪x k, w⟫)) :=
    by simpa only [← strongConvexOn_zero, Finset.sum_const, nsmul_zero] using
      strongConvexOn_sum_univ Finset.univ (fun _ ↦ (0 : ℝ))
        (fun k w ↦ logisticLoss (y k * ⟪x k, w⟫))
        fun k _ ↦ strongConvexOn_zero.mpr (hterm k)
  exact hsum.smul (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)

/-- Strong-convexity lower bound for `-meanLogisticLoss` via its smoothness constant. -/
theorem strongConvexOn_neg_meanLogisticLoss {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) :
    StrongConvexOn Set.univ (-meanLogisticSmoothness x y) (fun w ↦ -meanLogisticLoss x y w) := by
  have hterm : ∀ k : Fin N, StrongConvexOn Set.univ (-(y k ^ 2 * ‖x k‖ ^ 2 / 4))
      (fun w : E_S ↦ -logisticLoss (y k * ⟪x k, w⟫)) := fun k ↦
    ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ by
      have hlin : y k * ⟪x k, a • w₁ + b • w₂⟫ =
          a * (y k * ⟪x k, w₁⟫) + b * (y k * ⟪x k, w₂⟫) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
      have hsc := strongConvexOn_neg_logisticLoss.2 (mem_univ (y k * ⟪x k, w₁⟫))
        (mem_univ (y k * ⟪x k, w₂⟫)) ha hb hab
      have hcs : |y k * ⟪x k, w₁⟫ - y k * ⟪x k, w₂⟫| ≤ |y k| * ‖x k‖ * ‖w₁ - w₂‖ := by
        rw [← mul_sub, ← inner_sub_right, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x k) (w₁ - w₂))
          (abs_nonneg (y k))
      have hsq : ‖y k * ⟪x k, w₁⟫ - y k * ⟪x k, w₂⟫‖ ^ 2 ≤
          y k ^ 2 * ‖x k‖ ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        have hsq' : |y k * ⟪x k, w₁⟫ - y k * ⟪x k, w₂⟫| ^ 2 ≤
            (|y k| * ‖x k‖ * ‖w₁ - w₂‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
        simpa [mul_pow, sq_abs] using hsq'
      have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
      dsimp only
      rw [hlin]
      simp only [smul_eq_mul] at hsc ⊢
      nlinarith⟩
  have hsum := strongConvexOn_sum_univ Finset.univ
    (fun k ↦ -(y k ^ 2 * ‖x k‖ ^ 2 / 4)) (fun k w ↦ -logisticLoss (y k * ⟪x k, w⟫))
    fun k _ ↦ hterm k
  have hmul := strongConvexOn_const_mul_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹) hsum
  have hμ : (N : ℝ)⁻¹ * ∑ k : Fin N, -(y k ^ 2 * ‖x k‖ ^ 2 / 4) =
      -meanLogisticSmoothness x y := by
    simp [meanLogisticSmoothness_apply, Finset.sum_neg_distrib, mul_neg]
  have hf_eq : (fun w : E_S ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, -logisticLoss (y k * ⟪x k, w⟫)) =
      fun w ↦ -meanLogisticLoss x y w := by
    ext w; simp [meanLogisticLoss_apply, Finset.sum_neg_distrib, mul_neg]
  rwa [hμ, hf_eq] at hmul

/-- Lipschitz-gradient smoothness of `meanLogisticLoss`. -/
theorem hasLipschitzGrad_meanLogisticLoss {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (x : Fin N → E_S) (y : Fin N → ℝ) :
    TauCeti.HasLipschitzGrad (meanLogisticSmoothness x y) (meanLogisticLoss x y)
      (gradMeanLogisticLoss x y) := by
  refine ⟨by simp only [meanLogisticSmoothness_apply]; positivity, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hterm : ∀ k : Fin N, HasFDerivAt (fun z : E_S ↦ logisticLoss (y k * ⟪x k, z⟫))
        (innerSL ℝ ((-(y k * (1 + Real.exp (y k * ⟪x k, w⟫))⁻¹)) • x k)) w := fun k ↦ by
      have hlin : HasFDerivAt (fun z : E_S ↦ y k * ⟪x k, z⟫) (y k • innerSL ℝ (x k)) w :=
        (innerSL ℝ (x k)).hasFDerivAt.const_mul (y k)
      have hc := (hasDerivAt_logisticLoss (y k * ⟪x k, w⟫)).comp_hasFDerivAt w hlin
      have heq : (-(1 + Real.exp (y k * ⟪x k, w⟫))⁻¹) • (y k • innerSL ℝ (x k)) =
          innerSL ℝ ((-(y k * (1 + Real.exp (y k * ⟪x k, w⟫))⁻¹)) • x k) := by
        ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]; ring
      rwa [heq] at hc
    have hsum : HasFDerivAt (fun z : E_S ↦ ∑ k : Fin N, logisticLoss (y k * ⟪x k, z⟫))
        (innerSL ℝ (∑ k : Fin N, (-(y k * (1 + Real.exp (y k * ⟪x k, w⟫))⁻¹)) • x k)) w := by
      simpa only [map_sum] using HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have hmul := hsum.const_mul (N : ℝ)⁻¹
    have heq : (N : ℝ)⁻¹ •
        innerSL ℝ (∑ k : Fin N, (-(y k * (1 + Real.exp (y k * ⟪x k, w⟫))⁻¹)) • x k) =
        innerSL ℝ (gradMeanLogisticLoss x y w) := by
      ext v; simp [gradMeanLogisticLoss_apply]
    rw [heq] at hmul
    exact hmul
  · rw [gradMeanLogisticLoss_apply, gradMeanLogisticLoss_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹), ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ k : Fin N,
        ((-(y k * (1 + Real.exp (y k * ⟪x k, w₁⟫))⁻¹)) • x k -
          (-(y k * (1 + Real.exp (y k * ⟪x k, w₂⟫))⁻¹)) • x k)‖ ≤
        ∑ k : Fin N, y k ^ 2 * ‖x k‖ ^ 2 / 4 * ‖w₁ - w₂‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hfac : -(y k * (1 + Real.exp (y k * ⟪x k, w₁⟫))⁻¹) -
          -(y k * (1 + Real.exp (y k * ⟪x k, w₂⟫))⁻¹) =
          y k * (-(1 + Real.exp (y k * ⟪x k, w₁⟫))⁻¹ -
            -(1 + Real.exp (y k * ⟪x k, w₂⟫))⁻¹) := by ring
      rw [hfac, abs_mul]
      have hd := abs_logisticLoss_deriv_sub_le (y k * ⟪x k, w₁⟫) (y k * ⟪x k, w₂⟫)
      have hcs : |y k * ⟪x k, w₁⟫ - y k * ⟪x k, w₂⟫| ≤ |y k| * ‖x k‖ * ‖w₁ - w₂‖ := by
        rw [← mul_sub, ← inner_sub_right, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x k) (w₁ - w₂))
          (abs_nonneg (y k))
      have hprod : |y k| * |-(1 + Real.exp (y k * ⟪x k, w₁⟫))⁻¹ -
          -(1 + Real.exp (y k * ⟪x k, w₂⟫))⁻¹| ≤
          |y k| * ((1 / 4 : ℝ) * (|y k| * ‖x k‖ * ‖w₁ - w₂‖)) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hcs (by norm_num)))
          (abs_nonneg _)
      have hfinal := mul_le_mul_of_nonneg_right hprod (norm_nonneg (x k))
      refine hfinal.trans_eq ?_
      calc
        |y k| * (1 / 4 * (|y k| * ‖x k‖ * ‖w₁ - w₂‖)) * ‖x k‖
          = (|y k| * |y k|) * (‖x k‖ * ‖x k‖) / 4 * ‖w₁ - w₂‖ := by ring
        _ = y k ^ 2 * ‖x k‖ ^ 2 / 4 * ‖w₁ - w₂‖ := by rw [← sq_abs, ← sq, ← sq]
    calc
      (N : ℝ)⁻¹ * ‖∑ k : Fin N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, y k ^ 2 * ‖x k‖ ^ 2 / 4 * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = meanLogisticSmoothness x y * ‖w₁ - w₂‖ := by
          rw [← Finset.sum_mul, meanLogisticSmoothness_apply]; ring

/-- Base ridge logistic regression energy
$E_0(w) = \frac{1}{N} \sum_{n=1}^N \ell(y_n \langle x_n, w \rangle) + \frac{\lambda}{2}\|w\|^2$.
-/
noncomputable def ridgeLogisticEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (lam : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (w : E_S) : ℝ :=
  meanLogisticLoss x y w + (lam / 2) * ‖w‖ ^ 2

/-- Definitional unfolding of `ridgeLogisticEnergy`. -/
@[simp]
theorem ridgeLogisticEnergy_apply {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (lam : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (w : E_S) :
    ridgeLogisticEnergy lam x y w = meanLogisticLoss x y w + (lam / 2) * ‖w‖ ^ 2 := by
  rfl

/-- Gradient of `ridgeLogisticEnergy`. -/
noncomputable def gradRidgeLogisticEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (lam : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (w : E_S) : E_S :=
  gradMeanLogisticLoss x y w + lam • w

/-- Definitional unfolding of `gradRidgeLogisticEnergy`. -/
@[simp]
theorem gradRidgeLogisticEnergy_apply {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (lam : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (w : E_S) :
    gradRidgeLogisticEnergy lam x y w = gradMeanLogisticLoss x y w + lam • w := by
  rfl

/-- Infinite differentiability of `ridgeLogisticEnergy`. -/
theorem contDiff_ridgeLogisticEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (lam : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    {n : ℕ∞ω} :
    ContDiff ℝ n (ridgeLogisticEnergy lam x y) := by
  have heq : ridgeLogisticEnergy lam x y =
      fun w ↦ meanLogisticLoss x y w + (lam / 2) * ‖w‖ ^ 2 := by
    ext w; exact ridgeLogisticEnergy_apply lam x y w
  rw [heq]
  exact (contDiff_meanLogisticLoss x y).add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- Global $\lambda$-strong convexity of `ridgeLogisticEnergy`. -/
theorem strongConvexOn_ridgeLogisticEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} (lam : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ) :
    StrongConvexOn Set.univ lam (ridgeLogisticEnergy lam x y) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun w : E_S ↦ ridgeLogisticEnergy lam x y w - lam / 2 * ‖w‖ ^ 2) =
      meanLogisticLoss x y := by
    ext w; simp only [ridgeLogisticEnergy_apply]; ring
  rw [heq]
  exact convexOn_meanLogisticLoss x y

/-- Lipschitz-gradient smoothness of `ridgeLogisticEnergy` for `0 ≤ lam`. -/
theorem hasLipschitzGrad_ridgeLogisticEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x : Fin N → E_S) (y : Fin N → ℝ) :
    TauCeti.HasLipschitzGrad (lam + meanLogisticSmoothness x y)
      (ridgeLogisticEnergy lam x y) (gradRidgeLogisticEnergy lam x y) := by
  have h1 := hasLipschitzGrad_meanLogisticLoss x y
  have h2 := TauCeti.hasLipschitzGrad_half_norm_sq (E := E_S)
  refine ⟨by linarith [h1.nonneg], fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hq : HasFDerivAt (fun z : E_S ↦ (lam / 2) * ‖z‖ ^ 2) (innerSL ℝ (lam • w)) w := by
      have hsc := (h2.hasFDerivAt w).const_mul lam
      have heq1 : (fun z : E_S ↦ lam * (‖z‖ ^ 2 / 2)) =
          fun z : E_S ↦ (lam / 2) * ‖z‖ ^ 2 := by ext z; ring
      have heq2 : lam • innerSL ℝ (id w) = innerSL ℝ (lam • w) := by
        ext v; simp
      simpa only [heq1, heq2] using hsc
    have hadd := (h1.hasFDerivAt w).fun_add hq
    have heq : innerSL ℝ (gradMeanLogisticLoss x y w) + innerSL ℝ (lam • w) =
        innerSL ℝ (gradRidgeLogisticEnergy lam x y w) := by
      ext v; simp [gradRidgeLogisticEnergy_apply]
    have hfun : (fun z : E_S ↦ meanLogisticLoss x y z + (lam / 2) * ‖z‖ ^ 2) =
        ridgeLogisticEnergy lam x y := by
      ext z; exact (ridgeLogisticEnergy_apply lam x y z).symm
    rw [heq, hfun] at hadd
    exact hadd
  · rw [gradRidgeLogisticEnergy_apply, gradRidgeLogisticEnergy_apply,
      show (gradMeanLogisticLoss x y w₁ + lam • w₁) -
          (gradMeanLogisticLoss x y w₂ + lam • w₂) =
        (gradMeanLogisticLoss x y w₁ - gradMeanLogisticLoss x y w₂) +
          lam • (w₁ - w₂) by rw [smul_sub]; abel]
    have hnorm : ‖lam • (w₁ - w₂)‖ = lam * ‖w₁ - w₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam]
    calc
      ‖_‖ ≤ ‖gradMeanLogisticLoss x y w₁ - gradMeanLogisticLoss x y w₂‖ + ‖lam • (w₁ - w₂)‖ :=
          norm_add_le _ _
      _ ≤ meanLogisticSmoothness x y * ‖w₁ - w₂‖ + lam * ‖w₁ - w₂‖ := by
          linarith [h1.lipschitz w₁ w₂, hnorm]
      _ = (lam + meanLogisticSmoothness x y) * ‖w₁ - w₂‖ := by ring

/-- Perturbed ridge logistic energy
$E(w, u) = E_0(w) + c \sum_{i=1}^m u_i \Delta_i(w)$ from Section 8.1 (`eq:digits-hidden-energy`),
where each $\Delta_i$ is a mean logistic loss. -/
noncomputable def ridgeLogisticPerturbedEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    (lam c : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    (w : E_S) (u : Fin m → ℝ) : ℝ :=
  ridgeLogisticEnergy lam x y w + c * ∑ i : Fin m, u i * meanLogisticLoss (xΔ i) (yΔ i) w

/-- Definitional unfolding of `ridgeLogisticPerturbedEnergy`. -/
@[simp]
theorem ridgeLogisticPerturbedEnergy_apply {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    (lam c : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    (w : E_S) (u : Fin m → ℝ) :
    ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u =
      ridgeLogisticEnergy lam x y w + c * ∑ i : Fin m, u i * meanLogisticLoss (xΔ i) (yΔ i) w := by
  rfl

/-- Gradient of `ridgeLogisticPerturbedEnergy` with respect to $w$. -/
noncomputable def gradRidgeLogisticPerturbedEnergy {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    (lam c : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    (w : E_S) (u : Fin m → ℝ) : E_S :=
  gradRidgeLogisticEnergy lam x y w + c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w

/-- Definitional unfolding of `gradRidgeLogisticPerturbedEnergy`. -/
@[simp]
theorem gradRidgeLogisticPerturbedEnergy_apply {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    (lam c : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    (w : E_S) (u : Fin m → ℝ) :
    gradRidgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u =
      gradRidgeLogisticEnergy lam x y w +
        c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w := by
  rfl

/-- Open box neighborhood `{u | ∀ i, -δ < u i}` containing `[0, 1]^m` when `0 < δ`. -/
def ridgeOpenBox (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) :=
  {u : Fin m → ℝ | ∀ i : Fin m, -δ < u i}

/-- Membership characterization for `ridgeOpenBox`. -/
@[simp]
theorem mem_ridgeOpenBox_iff {m : ℕ} {δ : ℝ} {u : Fin m → ℝ} :
    u ∈ ridgeOpenBox m δ ↔ ∀ i : Fin m, -δ < u i := by
  rfl

/-- Explicit positive margin $\delta \in (0, 1/2]$ guaranteeing $\lambda/2$-strong convexity of
`ridgeLogisticPerturbedEnergy` on `ridgeOpenBox m δ`. -/
noncomputable def ridgeOpenMargin {E_S : Type*} [SeminormedAddCommGroup E_S] {m : ℕ}
    {NΔ : Fin m → ℕ} (lam c : ℝ) (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S)
    (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ) : ℝ :=
  min (1 / 2 : ℝ) (lam / (2 * (c * (∑ i : Fin m, meanLogisticSmoothness (xΔ i) (yΔ i)) + 1)))

/-- Definitional unfolding of `ridgeOpenMargin`. -/
@[simp]
theorem ridgeOpenMargin_apply {E_S : Type*} [SeminormedAddCommGroup E_S] {m : ℕ}
    {NΔ : Fin m → ℕ} (lam c : ℝ) (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S)
    (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ) :
    ridgeOpenMargin lam c xΔ yΔ =
      min (1 / 2 : ℝ)
        (lam / (2 * (c * (∑ i : Fin m, meanLogisticSmoothness (xΔ i) (yΔ i)) + 1))) := by
  rfl

/-- Openness of `ridgeOpenBox m δ`. -/
theorem isOpen_ridgeOpenBox (m : ℕ) (δ : ℝ) : IsOpen (ridgeOpenBox m δ) := by
  have heq : ridgeOpenBox m δ = Set.pi Set.univ fun _ : Fin m ↦ Set.Ioi (-δ) := by
    ext u; simp [mem_ridgeOpenBox_iff, Set.mem_pi]
  rw [heq]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi

/-- Positivity and upper bound `≤ 1/2` of `ridgeOpenMargin` when `0 < lam` and `0 ≤ c`. -/
theorem ridgeOpenMargin_pos_and_le {E_S : Type*} [SeminormedAddCommGroup E_S] {m : ℕ}
    {NΔ : Fin m → ℕ} {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ) :
    0 < ridgeOpenMargin lam c xΔ yΔ ∧ ridgeOpenMargin lam c xΔ yΔ ≤ 1 / 2 := by
  have hsum : 0 ≤ ∑ i : Fin m, meanLogisticSmoothness (xΔ i) (yΔ i) :=
    Finset.sum_nonneg fun i _ ↦ by simp only [meanLogisticSmoothness_apply]; positivity
  have hden : 0 < 2 * (c * (∑ i : Fin m, meanLogisticSmoothness (xΔ i) (yΔ i)) + 1) := by
    nlinarith
  exact ⟨lt_min (by norm_num) (div_pos hlam hden), min_le_left _ _⟩

/-- Inclusion `[0, 1]^m ⊆ ridgeOpenBox m δ` whenever `0 < δ`. -/
theorem closedUnitCube_subset_ridgeOpenBox {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    closedUnitCube m ⊆ ridgeOpenBox m δ := fun u hu i ↦ by
  have hi := (mem_closedUnitCube_iff.mp hu i).1
  linarith

/-- Every point `u ∈ ridgeOpenBox m (ridgeOpenMargin ...)` satisfies `-1/2 < u i`. -/
theorem neg_half_lt_of_mem_ridgeOpenBox {E_S : Type*} [SeminormedAddCommGroup E_S] {m : ℕ}
    {NΔ : Fin m → ℕ} {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    {u : Fin m → ℝ} (hu : u ∈ ridgeOpenBox m (ridgeOpenMargin lam c xΔ yΔ)) (i : Fin m) :
    -(1 / 2 : ℝ) < u i := by
  have hle := (ridgeOpenMargin_pos_and_le hlam hc xΔ yΔ).2
  linarith [hu i]

/-- Joint $C^\infty$ smoothness of `ridgeLogisticPerturbedEnergy` on `(E_Y × (Fin m → ℝ)) × E_S`. -/
theorem contDiff_ridgeLogisticPerturbedEnergy {E_Y E_S : Type*} [NormedAddCommGroup E_Y]
    [NormedSpace ℝ E_Y] [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] {N m : ℕ}
    {NΔ : Fin m → ℕ} (lam c : ℝ) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦
      ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ p.2 p.1.2) := by
  simp only [ridgeLogisticPerturbedEnergy_apply]
  have h0 : ContDiff ℝ n (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦
      ridgeLogisticEnergy lam x y p.2) :=
    (contDiff_ridgeLogisticEnergy lam x y).comp contDiff_snd
  have h1 : ContDiff ℝ n (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦
      ∑ i : Fin m, p.1.2 i * meanLogisticLoss (xΔ i) (yΔ i) p.2) := by
    refine ContDiff.sum fun i _ ↦ ?_
    have hu_i : ContDiff ℝ n (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ p.1.2 i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) i).contDiff).comp
        (contDiff_snd.comp contDiff_fst)
    have hΔ_i : ContDiff ℝ n (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦
        meanLogisticLoss (xΔ i) (yΔ i) p.2) :=
      (contDiff_meanLogisticLoss (xΔ i) (yΔ i)).comp contDiff_snd
    exact hu_i.mul hΔ_i
  exact h0.add (contDiff_const.mul h1)

/-- Full $\lambda$-strong convexity on $\{u \mid \forall i, 0 \le u_i\}$ (in particular on
$[0, 1]^m$). -/
theorem strongConvexOn_ridgeLogisticPerturbedEnergy_of_nonneg {E_S : Type*}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    {lam c : ℝ} (hc : 0 ≤ c) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    {u : Fin m → ℝ} (hu : ∀ i : Fin m, 0 ≤ u i) :
    StrongConvexOn Set.univ lam
      (fun w ↦ ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u) := by
  simp only [ridgeLogisticPerturbedEnergy_apply]
  have hterm : ∀ i : Fin m, StrongConvexOn Set.univ (0 : ℝ)
      (fun w : E_S ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w) := fun i ↦
    strongConvexOn_zero.mpr ((convexOn_meanLogisticLoss (xΔ i) (yΔ i)).smul (hu i))
  have hsum : StrongConvexOn Set.univ (0 : ℝ)
      (fun w : E_S ↦ ∑ i : Fin m, u i * meanLogisticLoss (xΔ i) (yΔ i) w) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      strongConvexOn_sum_univ Finset.univ (fun _ ↦ (0 : ℝ))
        (fun i w ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w) fun i _ ↦ hterm i
  have hpert : StrongConvexOn Set.univ (0 : ℝ)
      (fun w : E_S ↦ c * ∑ i : Fin m, u i * meanLogisticLoss (xΔ i) (yΔ i) w) := by
    simpa only [mul_zero] using strongConvexOn_const_mul_of_nonneg hc hsum
  simpa only [add_zero] using
    strongConvexOn_add_of_univ (strongConvexOn_ridgeLogisticEnergy lam x y) hpert

/-- Uniform $(\lambda/2)$-strong convexity on the open box neighborhood
`ridgeOpenBox m (ridgeOpenMargin ...)`. -/
theorem strongConvexOn_ridgeLogisticPerturbedEnergy_openBox {E_S : Type*}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    {u : Fin m → ℝ} (hu : u ∈ ridgeOpenBox m (ridgeOpenMargin lam c xΔ yΔ)) :
    StrongConvexOn Set.univ (lam / 2)
      (fun w ↦ ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u) := by
  simp only [ridgeLogisticPerturbedEnergy_apply]
  let δ := ridgeOpenMargin lam c xΔ yΔ
  let L : Fin m → ℝ := fun i ↦ meanLogisticSmoothness (xΔ i) (yΔ i)
  have hL_nonneg : ∀ i, 0 ≤ L i := fun i ↦ by
    simp only [L, meanLogisticSmoothness_apply]; positivity
  have hδ : 0 < δ := (ridgeOpenMargin_pos_and_le hlam hc xΔ yΔ).1
  have hterm : ∀ i : Fin m, StrongConvexOn Set.univ (-(δ * L i))
      (fun w : E_S ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w) := fun i ↦ by
    by_cases hui : 0 ≤ u i
    · have h0 : StrongConvexOn Set.univ (0 : ℝ)
          (fun w : E_S ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w) :=
        strongConvexOn_zero.mpr ((convexOn_meanLogisticLoss (xΔ i) (yΔ i)).smul hui)
      exact h0.mono (neg_nonpos.mpr (mul_nonneg hδ.le (hL_nonneg i)))
    · push Not at hui
      have hneg : StrongConvexOn Set.univ ((-u i) * (-L i))
          (fun w : E_S ↦ (-u i) * (-meanLogisticLoss (xΔ i) (yΔ i) w)) :=
        strongConvexOn_const_mul_of_nonneg (by linarith)
          (strongConvexOn_neg_meanLogisticLoss (xΔ i) (yΔ i))
      have heq : (fun w : E_S ↦ (-u i) * (-meanLogisticLoss (xΔ i) (yΔ i) w)) =
          fun w ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w := by ext w; ring
      rw [heq] at hneg
      have hle_m : -(δ * L i) ≤ (-u i) * (-L i) := by
        have h1 : -δ < u i := hu i
        have h2 : (-u i) * (-L i) = u i * L i := by ring
        nlinarith [hL_nonneg i]
      exact hneg.mono hle_m
  have hsum := strongConvexOn_sum_univ Finset.univ (fun i ↦ -(δ * L i))
    (fun i w ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w) fun i _ ↦ hterm i
  have hpert := strongConvexOn_const_mul_of_nonneg hc hsum
  have htot := strongConvexOn_add_of_univ (strongConvexOn_ridgeLogisticEnergy lam x y) hpert
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, L i := Finset.sum_nonneg fun i _ ↦ hL_nonneg i
  have hδ_bound : δ ≤ lam / (2 * (c * (∑ i : Fin m, L i) + 1)) := min_le_right _ _
  have hden_pos : 0 < 2 * (c * (∑ i : Fin m, L i) + 1) := by nlinarith
  have hmul_bound : δ * (c * (∑ i : Fin m, L i) + 1) ≤ lam / 2 := by
    have := (le_div_iff₀ hden_pos).mp hδ_bound
    linarith
  have hmod : lam / 2 ≤ lam + c * ∑ i : Fin m, -(δ * L i) := by
    have hrewrite : ∑ i : Fin m, -(δ * L i) = -δ * ∑ i : Fin m, L i := by
      simp [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hrewrite]
    nlinarith [hδ]
  exact htot.mono hmod

/-- Instantiation of `IsRegularHiddenRelaxation` on the Section 8.1 ridge logistic model over the
open neighborhood `U = ridgeOpenBox m (ridgeOpenMargin ...)`. -/
theorem isRegularHiddenRelaxation_ridgeLogisticPerturbed {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S] {N m r : ℕ} {NΔ : Fin m → ℕ}
    {lam c : ℝ} (hr : 2 ≤ r) (hlam : 0 < lam) (hc : 0 ≤ c)
    (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ) :
    let U := ridgeOpenBox m (ridgeOpenMargin lam c xΔ yΔ)
    let E : (Fin 0 → ℝ) → E_S → (Fin m → ℝ) → ℝ :=
      fun _ w u ↦ ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u
    IsRegularHiddenRelaxation Set.univ Set.univ U r E (strongConvexMinimizer E) := by
  intro U E
  refine isRegularHiddenRelaxation_strongConvexMinimizer isOpen_univ (isOpen_ridgeOpenBox m _)
    (closedUnitCube_subset_ridgeOpenBox (ridgeOpenMargin_pos_and_le hlam hc xΔ yΔ).1) hr
    (half_pos hlam) ?_ ?_
  · exact (contDiff_ridgeLogisticPerturbedEnergy (E_Y := Fin 0 → ℝ) lam c x y xΔ yΔ).contDiffOn
  · rintro ⟨_, u⟩ ⟨_, hu⟩
    exact strongConvexOn_ridgeLogisticPerturbedEnergy_openBox hlam hc x y xΔ yΔ hu

/-- Lipschitz-gradient smoothness of `ridgeLogisticPerturbedEnergy` when `∀ i, 0 ≤ u i`. -/
theorem hasLipschitzGrad_ridgeLogisticPerturbedEnergy_of_nonneg {E_S : Type*}
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] {N m : ℕ} {NΔ : Fin m → ℕ}
    {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    {u : Fin m → ℝ} (hu : ∀ i : Fin m, 0 ≤ u i) :
    TauCeti.HasLipschitzGrad
      (lam + meanLogisticSmoothness x y +
        c * ∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i))
      (fun w ↦ ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u)
      (fun w ↦ gradRidgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u) := by
  have h0 := hasLipschitzGrad_ridgeLogisticEnergy hlam x y
  have hi : ∀ i : Fin m, TauCeti.HasLipschitzGrad (u i * meanLogisticSmoothness (xΔ i) (yΔ i))
      (fun w ↦ u i * meanLogisticLoss (xΔ i) (yΔ i) w)
      (fun w ↦ u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w) := fun i ↦ by
    have hm := hasLipschitzGrad_meanLogisticLoss (xΔ i) (yΔ i)
    refine ⟨mul_nonneg (hu i) hm.nonneg, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
    · have hf := (hm.hasFDerivAt w).const_mul (u i)
      have heq : u i • innerSL ℝ (gradMeanLogisticLoss (xΔ i) (yΔ i) w) =
          innerSL ℝ (u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w) := by
        ext v; simp
      rwa [heq] at hf
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hu i)]
      calc
        u i * ‖gradMeanLogisticLoss (xΔ i) (yΔ i) w₁ - gradMeanLogisticLoss (xΔ i) (yΔ i) w₂‖
          ≤ u i * (meanLogisticSmoothness (xΔ i) (yΔ i) * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_left (hm.lipschitz w₁ w₂) (hu i)
        _ = u i * meanLogisticSmoothness (xΔ i) (yΔ i) * ‖w₁ - w₂‖ := by ring
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i) :=
    Finset.sum_nonneg fun i _ ↦ (hi i).nonneg
  refine ⟨by linarith [h0.nonneg, mul_nonneg hc hsum_nonneg], fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hsum_fd : HasFDerivAt
        (fun z : E_S ↦ ∑ i : Fin m, u i * meanLogisticLoss (xΔ i) (yΔ i) z)
        (innerSL ℝ (∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w)) w := by
      simpa only [map_sum] using HasFDerivAt.fun_sum fun i _ ↦ (hi i).hasFDerivAt w
    have hc_fd : HasFDerivAt
        (fun z : E_S ↦ c * ∑ i : Fin m, u i * meanLogisticLoss (xΔ i) (yΔ i) z)
        (innerSL ℝ (c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w)) w := by
      have heq : c • innerSL ℝ (∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w) =
          innerSL ℝ (c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w) := by
        ext v; simp
      simpa only [heq] using hsum_fd.const_mul c
    have hadd := (h0.hasFDerivAt w).fun_add hc_fd
    have heq : innerSL ℝ (gradRidgeLogisticEnergy lam x y w) +
        innerSL ℝ (c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w) =
        innerSL ℝ (gradRidgeLogisticPerturbedEnergy lam c x y xΔ yΔ w u) := by
      ext v; simp [gradRidgeLogisticPerturbedEnergy_apply]
    rw [heq] at hadd
    exact hadd
  · dsimp only
    rw [gradRidgeLogisticPerturbedEnergy_apply, gradRidgeLogisticPerturbedEnergy_apply,
      show (gradRidgeLogisticEnergy lam x y w₁ +
            c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₁) -
          (gradRidgeLogisticEnergy lam x y w₂ +
            c • ∑ i : Fin m, u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₂) =
        (gradRidgeLogisticEnergy lam x y w₁ - gradRidgeLogisticEnergy lam x y w₂) +
          c • ∑ i : Fin m, (u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₁ -
            u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₂) by
        rw [Finset.sum_sub_distrib, smul_sub]; abel]
    have hsum_lip : ‖∑ i : Fin m, (u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₁ -
        u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₂)‖ ≤
        (∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i)) * ‖w₁ - w₂‖ := by
      calc
        ‖_‖ ≤ ∑ i : Fin m, ‖u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₁ -
            u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₂‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i) * ‖w₁ - w₂‖ :=
            Finset.sum_le_sum fun i _ ↦ (hi i).lipschitz w₁ w₂
        _ = (∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i)) * ‖w₁ - w₂‖ := by
            rw [← Finset.sum_mul]
    calc
      ‖_‖ ≤ ‖gradRidgeLogisticEnergy lam x y w₁ - gradRidgeLogisticEnergy lam x y w₂‖ +
          ‖c • ∑ i : Fin m, (u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₁ -
            u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₂)‖ := norm_add_le _ _
      _ = ‖gradRidgeLogisticEnergy lam x y w₁ - gradRidgeLogisticEnergy lam x y w₂‖ +
          c * ‖∑ i : Fin m, (u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₁ -
            u i • gradMeanLogisticLoss (xΔ i) (yΔ i) w₂)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc]
      _ ≤ (lam + meanLogisticSmoothness x y) * ‖w₁ - w₂‖ +
          c * ((∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i)) * ‖w₁ - w₂‖) :=
          add_le_add (h0.lipschitz w₁ w₂) (mul_le_mul_of_nonneg_left hsum_lip hc)
      _ = (lam + meanLogisticSmoothness x y +
            c * ∑ i : Fin m, u i * meanLogisticSmoothness (xΔ i) (yΔ i)) * ‖w₁ - w₂‖ := by ring

end RidgeLogisticModel

/-! ### 3. Finite-response gradient-descent tracking (Section 8.5, Appendix E.1) -/

section FiniteResponseTracking

/-- Any differentiable $\mu$-strongly convex function ($\mu > 0$) with a global minimizer $x_\star$
satisfies the Polyak--Łojasiewicz condition `TauCeti.IsPolyakLojasiewicz μ (f xStar) f g`. -/
theorem StrongConvexOn.isPolyakLojasiewicz_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {μ : ℝ} {xStar : E}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (hmin : IsMinOn f Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (f xStar) f g := by
  refine ⟨hμ, fun x ↦ ⟨hmin (mem_univ x), ?_⟩⟩
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar
  have hsq : 0 ≤ ‖g x - μ • (x - xStar)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
    real_inner_smul_right] at hsq
  rw [norm_sub_rev xStar x, show xStar - x = -(x - xStar) by abel, inner_neg_right] at hsc
  nlinarith

/-- Fixed-step gradient descent at step size $1 / L$ contracts the suboptimality gap
geometrically at rate $(1 - \mu / L)^k$. -/
theorem strongConvex_gd_gap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} {L μ : ℝ} {xStar : E}
    (hL : 0 < L) (hμ : 0 < μ) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hconv : StrongConvexOn Set.univ μ f) (hmin : IsMinOn f Set.univ xStar)
    (w₀ : E) (k : ℕ) :
    0 ≤ f ((fun w ↦ w - (1 / L) • g w)^[k] w₀) - f xStar ∧
      f ((fun w ↦ w - (1 / L) • g w)^[k] w₀) - f xStar ≤
        (1 - μ / L) ^ k * (f w₀ - f xStar) :=
  TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz hL
    hsmooth.apply_le_add_inner_add_div_norm_sq
    (StrongConvexOn.isPolyakLojasiewicz_of_hasFDerivAt hμ hconv hsmooth.hasFDerivAt hmin) w₀ k

/-- Exponential convergence of fixed-step gradient descent objective gaps when $0 < \mu \le L$. -/
theorem strongConvex_gd_gap_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {L μ : ℝ} {xStar : E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hconv : StrongConvexOn Set.univ μ f) (hmin : IsMinOn f Set.univ xStar) (w₀ : E) :
    Tendsto (fun k : ℕ ↦ f ((fun w ↦ w - (1 / L) • g w)^[k] w₀) - f xStar) atTop (𝓝 0) := by
  have h0 : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  have h1 : 1 - μ / L < 1 := sub_lt_self 1 (div_pos hμ hL)
  have htend_rhs : Tendsto (fun k : ℕ ↦ (1 - μ / L) ^ k * (f w₀ - f xStar)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun k ↦ (strongConvex_gd_gap_le hL hμ hsmooth hconv hmin w₀ k).1)
    (fun k ↦ (strongConvex_gd_gap_le hL hμ hsmooth hconv hmin w₀ k).2)

/-- Nontrivial-space variant where $\mu \le L$ is inferred from
`StrongConvexOn.le_of_hasLipschitzGrad`. -/
theorem strongConvex_gd_gap_tendsto_zero_nontrivial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {f : E → ℝ} {g : E → E} {L μ : ℝ} {xStar : E}
    (hL : 0 < L) (hμ : 0 < μ) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hconv : StrongConvexOn Set.univ μ f) (hmin : IsMinOn f Set.univ xStar) (w₀ : E) :
    Tendsto (fun k : ℕ ↦ f ((fun w ↦ w - (1 / L) • g w)^[k] w₀) - f xStar) atTop (𝓝 0) :=
  strongConvex_gd_gap_tendsto_zero hL hμ (hconv.le_of_hasLipschitzGrad hsmooth) hsmooth hconv
    hmin w₀

/-- Expansion of the four-corner sum over `({i, j} : Finset ι).powerset` for $i \ne j$. -/
theorem sum_powerset_pair {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (h : Finset ι → ℝ) :
    ∑ B ∈ ({i, j} : Finset ι).powerset, h B = h {i, j} + h {i} + h {j} + h ∅ := by
  have hi_not : i ∉ ({j} : Finset ι) := by simp [hij]
  rw [show ({i, j} : Finset ι) = insert i {j} by rfl, Finset.powerset_insert]
  have hdisj : Disjoint ({j} : Finset ι).powerset
      (Finset.image (insert i) ({j} : Finset ι).powerset) := by
    rw [Finset.disjoint_left]
    intro B hB hBimg
    rcases Finset.mem_image.mp hBimg with ⟨C, _, rfl⟩
    exact hi_not (Finset.mem_powerset.mp hB (Finset.mem_insert_self i C))
  rw [Finset.sum_union hdisj, Finset.sum_image (by
    intro A hA B hB hab
    have haA : i ∉ A := fun hmem ↦ hi_not (Finset.mem_powerset.mp hA hmem)
    have haB : i ∉ B := fun hmem ↦ hi_not (Finset.mem_powerset.mp hB hmem)
    have h1 := congrArg (fun S : Finset ι ↦ S.erase i) hab
    simpa [Finset.erase_insert haA, Finset.erase_insert haB] using h1)]
  have hpowj : ({j} : Finset ι).powerset = insert {j} {∅} := by
    ext B; simp [Finset.subset_singleton_iff]; tauto
  rw [hpowj, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
  have h1 : insert i ({j} : Finset ι) = {i, j} := rfl
  have h2 : insert i (∅ : Finset ι) = {i} := rfl
  rw [h1, h2]
  ring

/-- Two-stage finite-response gradient-descent tracking bound across the four Boolean corners
$\emptyset, \{i\}, \{j\}, \{i, j\}$ ($i \ne j$):
$|\zeta_{\{i,j\}}(F_k) - \zeta_{\{i,j\}}(F_\star)| \le
  \sum_{B \subseteq \{i, j\}} (F_k(B) - F_\star(B)) \le
  (1 - \mu / L)^k \sum_{B \subseteq \{i, j\}} (F_0(B) - F_\star(B))$. -/
theorem abs_booleanEffect_pair_gd_sub_le {ι E_S : Type*} [DecidableEq ι]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
    {E : Finset ι → E_S → ℝ} {g : Finset ι → E_S → E_S} {wStar w₀ : Finset ι → E_S}
    {L μ : ℝ} {i j : ι} (hij : i ≠ j) (hL : 0 < L) (hμ : 0 < μ)
    (hsmooth : ∀ B ∈ ({i, j} : Finset ι).powerset, TauCeti.HasLipschitzGrad L (E B) (g B))
    (hconv : ∀ B ∈ ({i, j} : Finset ι).powerset, StrongConvexOn Set.univ μ (E B))
    (hmin : ∀ B ∈ ({i, j} : Finset ι).powerset, IsMinOn (E B) Set.univ (wStar B))
    (k : ℕ) :
    let F_k : ℕ → Finset ι → ℝ := fun n B ↦ E B ((fun w ↦ w - (1 / L) • g B w)^[n] (w₀ B))
    let F_star : Finset ι → ℝ := fun B ↦ E B (wStar B)
    |booleanEffect (F_k k) {i, j} - booleanEffect F_star {i, j}| ≤
      ∑ B ∈ ({i, j} : Finset ι).powerset, (F_k k B - F_star B) ∧
      ∑ B ∈ ({i, j} : Finset ι).powerset, (F_k k B - F_star B) ≤
        (1 - μ / L) ^ k * ∑ B ∈ ({i, j} : Finset ι).powerset, (F_k 0 B - F_star B) := by
  intro F_k F_star
  have hgap : ∀ B ∈ ({i, j} : Finset ι).powerset,
      0 ≤ F_k k B - F_star B ∧ F_k k B - F_star B ≤ (1 - μ / L) ^ k * (F_k 0 B - F_star B) :=
    fun B hB ↦ strongConvex_gd_gap_le hL hμ (hsmooth B hB) (hconv B hB) (hmin B hB) (w₀ B) k
  have h1 := abs_booleanEffect_pair_sub_le (F_k k) F_star hij
  have hij_mem : ({i, j} : Finset ι) ∈ ({i, j} : Finset ι).powerset :=
    Finset.mem_powerset.mpr le_rfl
  have hi_mem : ({i} : Finset ι) ∈ ({i, j} : Finset ι).powerset :=
    Finset.mem_powerset.mpr (by simp)
  have hj_mem : ({j} : Finset ι) ∈ ({i, j} : Finset ι).powerset :=
    Finset.mem_powerset.mpr (by simp)
  have h0_mem : (∅ : Finset ι) ∈ ({i, j} : Finset ι).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [abs_of_nonneg (hgap _ hij_mem).1, abs_of_nonneg (hgap _ hi_mem).1,
    abs_of_nonneg (hgap _ hj_mem).1, abs_of_nonneg (hgap _ h0_mem).1,
    ← sum_powerset_pair hij (fun B ↦ F_k k B - F_star B)] at h1
  refine ⟨h1, ?_⟩
  calc
    ∑ B ∈ ({i, j} : Finset ι).powerset, (F_k k B - F_star B)
      ≤ ∑ B ∈ ({i, j} : Finset ι).powerset, ((1 - μ / L) ^ k * (F_k 0 B - F_star B)) :=
        Finset.sum_le_sum fun B hB ↦ (hgap B hB).2
    _ = (1 - μ / L) ^ k * ∑ B ∈ ({i, j} : Finset ι).powerset, (F_k 0 B - F_star B) :=
        (Finset.mul_sum _ _ _).symm

/-- Exponential convergence of finite-horizon gradient-descent Boolean pair effects to the
quasistatic pair effect when $0 < \mu \le L$. -/
theorem tendsto_booleanEffect_pair_gd {ι E_S : Type*} [DecidableEq ι]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
    {E : Finset ι → E_S → ℝ} {g : Finset ι → E_S → E_S} {wStar w₀ : Finset ι → E_S}
    {L μ : ℝ} {i j : ι} (hij : i ≠ j) (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hsmooth : ∀ B ∈ ({i, j} : Finset ι).powerset, TauCeti.HasLipschitzGrad L (E B) (g B))
    (hconv : ∀ B ∈ ({i, j} : Finset ι).powerset, StrongConvexOn Set.univ μ (E B))
    (hmin : ∀ B ∈ ({i, j} : Finset ι).powerset, IsMinOn (E B) Set.univ (wStar B)) :
    let F_k : ℕ → Finset ι → ℝ := fun n B ↦ E B ((fun w ↦ w - (1 / L) • g B w)^[n] (w₀ B))
    let F_star : Finset ι → ℝ := fun B ↦ E B (wStar B)
    Tendsto (fun k : ℕ ↦ booleanEffect (F_k k) {i, j}) atTop (𝓝 (booleanEffect F_star {i, j})) := by
  intro F_k F_star
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  have h1 : 1 - μ / L < 1 := sub_lt_self 1 (div_pos hμ hL)
  have htend_rhs : Tendsto (fun k : ℕ ↦
      (1 - μ / L) ^ k * ∑ B ∈ ({i, j} : Finset ι).powerset, (F_k 0 B - F_star B))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hbd := abs_booleanEffect_pair_gd_sub_le (w₀ := w₀) hij hL hμ hsmooth hconv hmin k
  simpa only [Real.norm_eq_abs] using hbd.1.trans hbd.2

/-- Full finite-response tracking toward the integrated Schur curvature
$-\int_0^1 \int_0^1 \langle D_\sigma \Delta_i, H^{-1} D_\sigma \Delta_j \rangle\,\mathrm{d}s\,
\mathrm{d}t$ for globally strongly convex affine-intervention models. -/
theorem abs_booleanEffect_pair_gd_sub_schur_le {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ L : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    {g : Finset (Fin m) → E_S → E_S} (w₀ : Finset (Fin m) → E_S)
    (hY : IsOpen Y_set) (hU : IsOpen U) (hCube : closedUnitCube m ⊆ U) (hr : 2 ≤ r)
    (hμ : 0 < μ) (hL : 0 < L)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2))
    (hMin : ∀ z ∈ Y_set ×ˢ U, ∀ σ : E_S, E z.1 (σStar z) z.2 ≤ E z.1 σ z.2)
    (hAff : ∀ y ∈ Y_set, ∀ σ : E_S, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {i j : Fin m} (hij : i ≠ j)
    (hsmooth : ∀ B ∈ ({i, j} : Finset (Fin m)).powerset,
      TauCeti.HasLipschitzGrad L (fun σ ↦ E y σ (booleanVertex B)) (g B))
    (k : ℕ) :
    let F_k : ℕ → Finset (Fin m) → ℝ :=
      fun n B ↦ E y ((fun w ↦ w - (1 / L) • g B w)^[n] (w₀ B)) (booleanVertex B)
    let F_star : Finset (Fin m) → ℝ := fun B ↦ reducedEnergy E σStar (y, booleanVertex B)
    let schurVal : ℝ :=
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ⟪∇ (Δ i y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)),
          (hessianHidden E y (σStar (y, s • Pi.single i 1 + t • Pi.single j 1))
            (s • Pi.single i 1 + t • Pi.single j 1)).inverse
            (∇ (Δ j y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)))⟫
    |booleanEffect (F_k k) {i, j} - schurVal| ≤
      ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k k B - F_star B) ∧
      ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k k B - F_star B) ≤
        (1 - μ / L) ^ k * ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k 0 B - F_star B) := by
  intro F_k F_star schurVal
  have hbridge := mobius_schur_bridge_of_strongConvexOn hY hU hCube hr hμ hE hStrong hMin hAff hy
    hij
  simp only [reducedEnergy_apply] at hbridge
  have hbd := abs_booleanEffect_pair_gd_sub_le (E := fun B σ ↦ E y σ (booleanVertex B)) (g := g)
    (wStar := fun B ↦ σStar (y, booleanVertex B)) (w₀ := w₀) hij hL hμ hsmooth
    (fun B _ ↦ hStrong (y, booleanVertex B) ⟨hy, hCube (booleanVertex_mem_closedUnitCube B)⟩)
    (fun B _ σ _ ↦ hMin (y, booleanVertex B) ⟨hy, hCube (booleanVertex_mem_closedUnitCube B)⟩ σ)
    k
  dsimp only at hbd
  dsimp only [F_k, F_star, schurVal]
  simp only [reducedEnergy_apply]
  rw [← hbridge]
  exact hbd

/-- Convergence of finite-horizon gradient-descent Boolean pair effects directly to the integrated
Schur curvature when $0 < \mu \le L$. -/
theorem tendsto_booleanEffect_pair_gd_schur {E_Y E_S : Type*} {m : ℕ}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {Y_set : Set E_Y} {U : Set (Fin m → ℝ)} {r : ℕ} {μ L : ℝ}
    {E : E_Y → E_S → (Fin m → ℝ) → ℝ} {σStar : E_Y × (Fin m → ℝ) → E_S}
    {E₀ : E_Y → E_S → ℝ} {Δ : Fin m → E_Y → E_S → ℝ}
    {g : Finset (Fin m) → E_S → E_S} (w₀ : Finset (Fin m) → E_S)
    (hY : IsOpen Y_set) (hU : IsOpen U) (hCube : closedUnitCube m ⊆ U) (hr : 2 ≤ r)
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hE : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (E_Y × (Fin m → ℝ)) × E_S ↦ E p.1.1 p.2 p.1.2) ((Y_set ×ˢ U) ×ˢ Set.univ))
    (hStrong : ∀ z ∈ Y_set ×ˢ U, StrongConvexOn Set.univ μ (fun σ ↦ E z.1 σ z.2))
    (hMin : ∀ z ∈ Y_set ×ˢ U, ∀ σ : E_S, E z.1 (σStar z) z.2 ≤ E z.1 σ z.2)
    (hAff : ∀ y ∈ Y_set, ∀ σ : E_S, ∀ u ∈ U, E y σ u = E₀ y σ + ∑ k : Fin m, u k * Δ k y σ)
    {y : E_Y} (hy : y ∈ Y_set) {i j : Fin m} (hij : i ≠ j)
    (hsmooth : ∀ B ∈ ({i, j} : Finset (Fin m)).powerset,
      TauCeti.HasLipschitzGrad L (fun σ ↦ E y σ (booleanVertex B)) (g B)) :
    let F_k : ℕ → Finset (Fin m) → ℝ :=
      fun n B ↦ E y ((fun w ↦ w - (1 / L) • g B w)^[n] (w₀ B)) (booleanVertex B)
    let schurVal : ℝ :=
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ⟪∇ (Δ i y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)),
          (hessianHidden E y (σStar (y, s • Pi.single i 1 + t • Pi.single j 1))
            (s • Pi.single i 1 + t • Pi.single j 1)).inverse
            (∇ (Δ j y) (σStar (y, s • Pi.single i 1 + t • Pi.single j 1)))⟫
    Tendsto (fun k : ℕ ↦ booleanEffect (F_k k) {i, j}) atTop (𝓝 schurVal) := by
  intro F_k schurVal
  have hbridge := mobius_schur_bridge_of_strongConvexOn hY hU hCube hr hμ hE hStrong hMin hAff hy
    hij
  simp only [reducedEnergy_apply] at hbridge
  change booleanEffect (fun B ↦ E y (σStar (y, booleanVertex B)) (booleanVertex B)) {i, j} =
    schurVal at hbridge
  rw [← hbridge]
  exact tendsto_booleanEffect_pair_gd (E := fun B σ ↦ E y σ (booleanVertex B)) (g := g)
    (wStar := fun B ↦ σStar (y, booleanVertex B)) (w₀ := w₀) hij hL hμ hμL hsmooth
    (fun B _ ↦ hStrong (y, booleanVertex B) ⟨hy, hCube (booleanVertex_mem_closedUnitCube B)⟩)
    (fun B _ σ _ ↦ hMin (y, booleanVertex B) ⟨hy, hCube (booleanVertex_mem_closedUnitCube B)⟩ σ)

/-- End-to-end Section 8.1 / 8.5 joint non-vacuity corollary: for the perturbed ridge logistic
model (`0 < lam`, `0 ≤ c`), fixed-step gradient descent at the analytic smoothness bound
exponentially tracks the integrated Schur curvature across all four Boolean corners. -/
theorem ridgeLogisticPerturbed_gd_tracks_schur {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {N m : ℕ} {NΔ : Fin m → ℕ} {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    (w₀ : Finset (Fin m) → E_S) {i j : Fin m} (hij : i ≠ j) (k : ℕ) :
    let E_u : E_S → (Fin m → ℝ) → ℝ := ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ
    let E : (Fin 0 → ℝ) → E_S → (Fin m → ℝ) → ℝ := fun _ w u ↦ E_u w u
    let σStar := strongConvexMinimizer E
    let L : ℝ := lam + meanLogisticSmoothness x y +
      c * ∑ l : Fin m, meanLogisticSmoothness (xΔ l) (yΔ l)
    let g : Finset (Fin m) → E_S → E_S :=
      fun B w ↦ gradRidgeLogisticPerturbedEnergy lam c x y xΔ yΔ w (booleanVertex B)
    let F_k : ℕ → Finset (Fin m) → ℝ :=
      fun n B ↦ E_u ((fun w ↦ w - (1 / L) • g B w)^[n] (w₀ B)) (booleanVertex B)
    let F_star : Finset (Fin m) → ℝ := fun B ↦ reducedEnergy E σStar (0, booleanVertex B)
    let schurVal : ℝ :=
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ⟪∇ (fun w ↦ c * meanLogisticLoss (xΔ i) (yΔ i) w)
            (σStar (0, s • Pi.single i 1 + t • Pi.single j 1)),
          (hessianHidden E 0 (σStar (0, s • Pi.single i 1 + t • Pi.single j 1))
            (s • Pi.single i 1 + t • Pi.single j 1)).inverse
            (∇ (fun w ↦ c * meanLogisticLoss (xΔ j) (yΔ j) w)
              (σStar (0, s • Pi.single i 1 + t • Pi.single j 1)))⟫
    0 < L ∧ lam ≤ L ∧
      |booleanEffect (F_k k) {i, j} - schurVal| ≤
        ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k k B - F_star B) ∧
      ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k k B - F_star B) ≤
        (1 - lam / L) ^ k * ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k 0 B - F_star B) := by
  intro E_u E σStar L g F_k F_star schurVal
  have hsum_nonneg : 0 ≤ ∑ l : Fin m, meanLogisticSmoothness (xΔ l) (yΔ l) :=
    Finset.sum_nonneg fun l _ ↦ by simp only [meanLogisticSmoothness_apply]; positivity
  have hL0 : 0 ≤ meanLogisticSmoothness x y := by
    simp only [meanLogisticSmoothness_apply]; positivity
  have hLpos : 0 < L := by dsimp [L]; nlinarith
  have hlamL : lam ≤ L := by dsimp [L]; nlinarith
  have hReg := isRegularHiddenRelaxation_ridgeLogisticPerturbed (r := 2) le_rfl hlam hc x y xΔ yΔ
  have hAff : ∀ y₀ : Fin 0 → ℝ, y₀ ∈ (Set.univ : Set (Fin 0 → ℝ)) → ∀ σ : E_S,
      ∀ u ∈ ridgeOpenBox m (ridgeOpenMargin lam c xΔ yΔ),
        E y₀ σ u = ridgeLogisticEnergy lam x y σ +
          ∑ l : Fin m, u l * (c * meanLogisticLoss (xΔ l) (yΔ l) σ) := by
    intro _ _ σ u _
    simp only [E, E_u, ridgeLogisticPerturbedEnergy_apply, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hbridge := hReg.mobius_schur_bridge
    (E₀ := fun _ w ↦ ridgeLogisticEnergy lam x y w)
    (Δ := fun l _ w ↦ c * meanLogisticLoss (xΔ l) (yΔ l) w)
    (fun y₀ hy₀ σ _ u hu ↦ hAff y₀ hy₀ σ u hu) (mem_univ 0) hij
  simp only [reducedEnergy_apply] at hbridge
  have hsmooth : ∀ B ∈ ({i, j} : Finset (Fin m)).powerset,
      TauCeti.HasLipschitzGrad L (fun w ↦ E_u w (booleanVertex B)) (g B) := by
    intro B _
    have hu_nn : ∀ l : Fin m, 0 ≤ booleanVertex B l := fun l ↦
      (mem_closedUnitCube_iff.mp (booleanVertex_mem_closedUnitCube B) l).1
    have hu_le1 : ∀ l : Fin m, booleanVertex B l ≤ 1 := fun l ↦
      (mem_closedUnitCube_iff.mp (booleanVertex_mem_closedUnitCube B) l).2
    have hB := hasLipschitzGrad_ridgeLogisticPerturbedEnergy_of_nonneg hlam.le hc x y xΔ yΔ hu_nn
    refine hB.mono ?_
    have hsum_le : ∑ l : Fin m, booleanVertex B l * meanLogisticSmoothness (xΔ l) (yΔ l) ≤
        ∑ l : Fin m, meanLogisticSmoothness (xΔ l) (yΔ l) :=
      Finset.sum_le_sum fun l _ ↦ by
        have hnn : 0 ≤ meanLogisticSmoothness (xΔ l) (yΔ l) := by
          simp only [meanLogisticSmoothness_apply]; positivity
        simpa using mul_le_mul_of_nonneg_right (hu_le1 l) hnn
    dsimp [L]
    linarith [mul_le_mul_of_nonneg_left hsum_le hc]
  have hconv : ∀ B ∈ ({i, j} : Finset (Fin m)).powerset,
      StrongConvexOn Set.univ lam (fun w ↦ E_u w (booleanVertex B)) := fun B _ ↦
    strongConvexOn_ridgeLogisticPerturbedEnergy_of_nonneg hc x y xΔ yΔ
      fun l ↦ (mem_closedUnitCube_iff.mp (booleanVertex_mem_closedUnitCube B) l).1
  have hmin : ∀ B ∈ ({i, j} : Finset (Fin m)).powerset,
      IsMinOn (fun w ↦ E_u w (booleanVertex B)) Set.univ (σStar (0, booleanVertex B)) := by
    intro B _ σ _
    exact hReg.isMinimizer (0, booleanVertex B)
      ⟨mem_univ 0, closedUnitCube_subset_ridgeOpenBox (ridgeOpenMargin_pos_and_le hlam hc xΔ yΔ).1
        (booleanVertex_mem_closedUnitCube B)⟩ σ trivial
  have hbd := abs_booleanEffect_pair_gd_sub_le (E := fun B w ↦ E_u w (booleanVertex B))
    (g := g) (wStar := fun B ↦ σStar (0, booleanVertex B)) (w₀ := w₀) hij hLpos hlam
    hsmooth hconv hmin k
  dsimp only at hbd
  dsimp only [F_k, F_star, schurVal]
  simp only [reducedEnergy_apply]
  rw [← hbridge]
  exact ⟨hLpos, hlamL, hbd.1, hbd.2⟩

/-- Asymptotic convergence of fixed-step gradient-descent Boolean pair effects for the Section 8.1
perturbed ridge logistic model (`0 < lam`, `0 ≤ c`) directly to the integrated Schur curvature. -/
theorem tendsto_ridgeLogisticPerturbed_gd_tracks_schur {E_S : Type*} [NormedAddCommGroup E_S]
    [InnerProductSpace ℝ E_S] [FiniteDimensional ℝ E_S]
    {N m : ℕ} {NΔ : Fin m → ℕ} {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (x : Fin N → E_S) (y : Fin N → ℝ)
    (xΔ : ∀ i : Fin m, Fin (NΔ i) → E_S) (yΔ : ∀ i : Fin m, Fin (NΔ i) → ℝ)
    (w₀ : Finset (Fin m) → E_S) {i j : Fin m} (hij : i ≠ j) :
    let E_u : E_S → (Fin m → ℝ) → ℝ := ridgeLogisticPerturbedEnergy lam c x y xΔ yΔ
    let E : (Fin 0 → ℝ) → E_S → (Fin m → ℝ) → ℝ := fun _ w u ↦ E_u w u
    let σStar := strongConvexMinimizer E
    let L : ℝ := lam + meanLogisticSmoothness x y +
      c * ∑ l : Fin m, meanLogisticSmoothness (xΔ l) (yΔ l)
    let g : Finset (Fin m) → E_S → E_S :=
      fun B w ↦ gradRidgeLogisticPerturbedEnergy lam c x y xΔ yΔ w (booleanVertex B)
    let F_k : ℕ → Finset (Fin m) → ℝ :=
      fun n B ↦ E_u ((fun w ↦ w - (1 / L) • g B w)^[n] (w₀ B)) (booleanVertex B)
    let schurVal : ℝ :=
      -∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        ⟪∇ (fun w ↦ c * meanLogisticLoss (xΔ i) (yΔ i) w)
            (σStar (0, s • Pi.single i 1 + t • Pi.single j 1)),
          (hessianHidden E 0 (σStar (0, s • Pi.single i 1 + t • Pi.single j 1))
            (s • Pi.single i 1 + t • Pi.single j 1)).inverse
            (∇ (fun w ↦ c * meanLogisticLoss (xΔ j) (yΔ j) w)
              (σStar (0, s • Pi.single i 1 + t • Pi.single j 1)))⟫
    Tendsto (fun k : ℕ ↦ booleanEffect (F_k k) {i, j}) atTop (𝓝 schurVal) := by
  intro E_u E σStar L g F_k schurVal
  let F_star : Finset (Fin m) → ℝ := fun B ↦ reducedEnergy E σStar (0, booleanVertex B)
  obtain ⟨hLpos, hlamL, _⟩ := ridgeLogisticPerturbed_gd_tracks_schur hlam hc x y xΔ yΔ w₀ hij 0
  have htend_rhs : Tendsto (fun k : ℕ ↦
      (1 - lam / L) ^ k * ∑ B ∈ ({i, j} : Finset (Fin m)).powerset, (F_k 0 B - F_star B))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr ((div_le_one hLpos).mpr hlamL))
      (sub_lt_self 1 (div_pos hlam hLpos))).mul_const _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hk := ridgeLogisticPerturbed_gd_tracks_schur hlam hc x y xΔ yΔ w₀ hij k
  simpa only [Real.norm_eq_abs] using hk.2.2.1.trans hk.2.2.2

end FiniteResponseTracking

end Papers.arxiv_2607_07206
