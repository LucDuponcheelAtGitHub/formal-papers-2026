module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_22459.LengthAndGeodesics
public import Papers.arxiv_2609_22459.MarkowitzAndFlow

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

/-!
# Proposition 2: Geodesic Domination, Myopic Flow Length, and Discretized Softmax Energy

This module formalizes Proposition 2 (`\label{prop:dom}`, weak and strict domination of
risk-length-minimizing geodesics over arbitrary admissible paths, direct rebalancing $p_0$, and the
myopic projected gradient-ascent flow $p_1$), local normal-ball existence of minimizing risk
geodesics, and the softmax-parametrized discretized transition-energy minimization guarantee from
Sections 3.5, 4.2, and 5 of `paper.tex` (`arXiv:2609.22459`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.22459».IsMinimizingRiskGeodesic`,
  `Papers.«arxiv-2609.22459».IsUnparametrizedGeodesicOn`,
  `Papers.«arxiv-2609.22459».exists_isMinimizingRiskGeodesic_nhds`: minimizing risk geodesics,
  monotone $C^1$-reparametrized geodesics, and normal-ball local existence around every point.
* `Papers.«arxiv-2609.22459».dist_le_transitionRisk`, `Papers.«arxiv-2609.22459».prop_dom_weak`,
  `Papers.«arxiv-2609.22459».transitionRisk_eq_dist_iff_forall_le`,
  `Papers.«arxiv-2609.22459».directChartLift`, `Papers.«arxiv-2609.22459».prop_dom_directPath`,
  `Papers.«arxiv-2609.22459».gradFlowTransitionRisk`,
  `Papers.«arxiv-2609.22459».integrableOn_gradFlowSpeed_Ici`,
  `Papers.«arxiv-2609.22459».prop_dom_gradFlow`: weak domination over $C^1$ reallocations, direct
  rebalancing ($\mathcal{R}[p_2] \le \mathcal{R}[p_0]$), and the `[0, ∞)` myopic projected gradient
  flow ($\mathcal{R}[p_2] \le \mathcal{R}[p_1]$) when $p_1([0, \infty)) \subseteq \Delta^{n-1}$.
* `Papers.«arxiv-2609.22459».prop_dom_strict_energy`,
  `Papers.«arxiv-2609.22459».prop_dom_strict_constSpeed`,
  `Papers.«arxiv-2609.22459».prop_dom_strict_regular`,
  `Papers.«arxiv-2609.22459».exists_not_isGeodesicCurveOn_transitionRisk_eq_dist`: strict energy and
  risk-length domination and sharpness counterexample for non-affine geodesic reparametrizations.
* `Papers.«arxiv-2609.22459».softmax_log_eq`,
  `Papers.«arxiv-2609.22459».discreteTransitionEnergy`, `Papers.«arxiv-2609.22459».softmaxSchedule`,
  `Papers.«arxiv-2609.22459».directDiscreteSchedule`,
  `Papers.«arxiv-2609.22459».ciInf_discreteTransitionEnergy_softmaxSchedule_le_direct`: `softmax`
  surjectivity onto $\Delta^{n-1}$, midpoint discretized energy, warm-start domination, and exact
  constant-metric evaluation.

## Source correspondence

* `paper.tex`, §3.5 (lines 296–326) & §4.2, Proposition 2
  (`\label{prop:dom}`, lines 369–388): `IsMinimizingRiskGeodesic`, `IsUnparametrizedGeodesicOn`,
  `exists_isMinimizingRiskGeodesic_nhds`, `dist_le_transitionRisk`, `prop_dom_weak`,
  `directChartLift`, `prop_dom_directPath`, `gradFlowTransitionRisk`,
  `integrableOn_gradFlowSpeed_Ici`, `prop_dom_gradFlow`, `prop_dom_strict_energy`,
  `prop_dom_strict_constSpeed`, `prop_dom_strict_regular`.
* `paper.tex`, §5 (`Geodesic solver`, lines 457–466):
  `softmax_log_eq`, `range_softmax_eq_openSimplexWeights`, `discreteTransitionEnergy`,
  `softmaxSchedule`, `directDiscreteSchedule`,
  `ciInf_discreteTransitionEnergy_softmaxSchedule_le_direct`,
  `discreteTransitionEnergy_const_directDiscreteSchedule`.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2609_22459

/-! ### 1. Minimizing Risk Geodesics, Unparametrized Geodesics, and Normal-Ball Existence -/

section MinimizingAndUnparametrizedGeodesics

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

/-- Minimizing risk geodesic from `p` to `q` on `[0, 1]` under `openMatrixRiemannianMetric`. -/
def IsMinimizingRiskGeodesic [PreconnectedSpace U]
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) : Prop :=
  TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 = dist p q

/-- Definitional unfolding of `IsMinimizingRiskGeodesic`. -/
theorem isMinimizingRiskGeodesic_def [PreconnectedSpace U]
    (p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos))
    (γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) :
    IsMinimizingRiskGeodesic p q γ =
      (TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
        transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 =
          dist p q) := by rfl

/-- Logical characterization of `IsMinimizingRiskGeodesic`. -/
@[simp, grind =]
theorem isMinimizingRiskGeodesic_iff [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)} :
    IsMinimizingRiskGeodesic p q γ ↔
      TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
        transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 =
          dist p q := by rfl

/-- Monotone `C¹` reparametrization on `[0, 1]` of a geodesic `γ₀` fixing `0` and `1`. -/
def IsUnparametrizedGeodesicOn
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) ((⊤ : ℕ∞) : ℕ∞ω) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)) (γ : ℝ → TauCeti.WithMetric gM) : Prop :=
  ∃ (γ₀ : ℝ → TauCeti.WithMetric gM) (φ : ℝ → ℝ),
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ₀ (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 φ (Set.Icc 0 1) ∧
      MonotoneOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ Set.EqOn γ (γ₀ ∘ φ) (Set.Icc 0 1)

/-- Definitional unfolding of `IsUnparametrizedGeodesicOn`. -/
theorem isUnparametrizedGeodesicOn_def
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) ((⊤ : ℕ∞) : ℕ∞ω) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)) (γ : ℝ → TauCeti.WithMetric gM) :
    IsUnparametrizedGeodesicOn gM γ =
      ∃ (γ₀ : ℝ → TauCeti.WithMetric gM) (φ : ℝ → ℝ),
        TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ₀ (Set.Icc 0 1) ∧
          ContDiffOn ℝ 1 φ (Set.Icc 0 1) ∧ MonotoneOn φ (Set.Icc 0 1) ∧
          φ 0 = 0 ∧ φ 1 = 1 ∧ Set.EqOn γ (γ₀ ∘ φ) (Set.Icc 0 1) := by rfl

/-- Logical characterization of `IsUnparametrizedGeodesicOn`. -/
@[simp, grind =]
theorem isUnparametrizedGeodesicOn_iff
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) ((⊤ : ℕ∞) : ℕ∞ω) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)} {γ : ℝ → TauCeti.WithMetric gM} :
    IsUnparametrizedGeodesicOn gM γ ↔
      ∃ (γ₀ : ℝ → TauCeti.WithMetric gM) (φ : ℝ → ℝ),
        TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ₀ (Set.Icc 0 1) ∧
          ContDiffOn ℝ 1 φ (Set.Icc 0 1) ∧ MonotoneOn φ (Set.Icc 0 1) ∧
          φ 0 = 0 ∧ φ 1 = 1 ∧ Set.EqOn γ (γ₀ ∘ φ) (Set.Icc 0 1) := by rfl

/-- Every geodesic on `[0, 1]` is an unparametrized geodesic on `[0, 1]` via `φ = id`. -/
theorem isUnparametrizedGeodesicOn_of_isGeodesicCurveOn
    {gM : Bundle.ContMDiffRiemannianMetric (𝓡 d) ((⊤ : ℕ∞) : ℕ∞ω) (EuclideanSpace ℝ (Fin d))
      (fun x : U ↦ TangentSpace (𝓡 d) x)} {γ : ℝ → TauCeti.WithMetric gM}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1)) :
    IsUnparametrizedGeodesicOn gM γ :=
  isUnparametrizedGeodesicOn_iff.mpr
    ⟨γ, id, hgeo, contDiffOn_id, monotoneOn_id, rfl, rfl, fun _ _ ↦ rfl⟩

private lemma isGeodesicCurveOn_mono_of_isOpen
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {J s : Set ℝ} (hJ : IsOpen J) (hs : UniqueDiffOn ℝ s) (hsub : s ⊆ J)
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ J) :
    TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ s := by
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  obtain ⟨huJ, hodeJ⟩ := (isGeodesicCurveOn_withMetric_open_iff γ hJ.uniqueDiffOn).mp hgeo
  rw [isGeodesicCurveOn_withMetric_open_iff γ hs]
  refine ⟨huJ.mono hsub, fun r hr ↦ ?_⟩
  have hdu_J : ∀ t ∈ J, derivWithin u J t = deriv u t :=
    fun t ht ↦ derivWithin_of_mem_nhds (hJ.mem_nhds ht)
  have hdu_s : ∀ t ∈ s, derivWithin u s t = deriv u t := fun t ht ↦
    ((huJ.contDiffAt (hJ.mem_nhds (hsub ht))).differentiableAt
      (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin (hs t ht)
  have hdu_C1 : ContDiffOn ℝ 1 (deriv u) J :=
    (huJ.derivWithin hJ.uniqueDiffOn (m := 1) (by norm_num)).congr fun t ht ↦ (hdu_J t ht).symm
  have hd2_J : derivWithin (derivWithin u J) J r = deriv (deriv u) r := by
    rw [derivWithin_of_mem_nhds (hJ.mem_nhds (hsub hr)),
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hJ.mem_nhds (hsub hr)) hdu_J)]
  have hd2_s : derivWithin (derivWithin u s) s r = deriv (deriv u) r := by
    rw [derivWithin_congr hdu_s (hdu_s r hr)]
    exact ((hdu_C1.contDiffAt (hJ.mem_nhds (hsub hr))).differentiableAt
      one_ne_zero).hasDerivAt.hasDerivWithinAt.derivWithin (hs r hr)
  change derivWithin (derivWithin u s) s r + TauCeti.Manifold.christoffelSecondKind
      (fun z ↦ TauCeti.Manifold.matrixBilinearForm (g_mat z))
      ((γ r).ofWithMetric.1) (derivWithin u s r) (derivWithin u s r) = 0
  rw [hd2_s, hdu_s r hr, ← hd2_J, ← hdu_J r (hsub hr)]
  exact hodeJ r (hsub hr)

/-- **Local normal-ball existence of minimizing risk geodesics (non-vacuity):** around every point
`p`, there exists `r > 0` such that every `q` with `dist p q < r` admits a `C^∞` minimizing risk
geodesic `γ` from `p` to `q` (with `0 < transitionRisk gM γ 0 1` when `q ≠ p`). -/
theorem exists_isMinimizingRiskGeodesic_nhds [PreconnectedSpace U]
    (p : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)) :
    ∃ r > 0, ∀ q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos),
      dist p q < r →
        ∃ γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos),
          ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω)
            (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1) ∧
          IsMinimizingRiskGeodesic p q γ ∧
          (q ≠ p → 0 < transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 ∧
            γ 0 ≠ γ 1) := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  let M := TauCeti.WithMetric gM
  obtain ⟨r, hr, hnorm⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := 𝓡 d) (M := M) p
  refine ⟨r, hr, fun q hq ↦ ?_⟩
  have hq_eball : q ∈ Metric.eball p (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_comm, edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hq
  rw [← hnorm.image_riemannianExp_ball subset_rfl] at hq_eball
  obtain ⟨v, hv, hvq⟩ := hq_eball
  let γ : ℝ → M := fun t ↦ TauCeti.Manifold.riemannianExp (𝓡 d) M p (t • v)
  have hγ_max : γ = TauCeti.Manifold.maximalGeodesic (𝓡 d) M p v :=
    funext fun t ↦ TauCeti.Manifold.riemannianExp_smul p v t
  have hgeo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1) := by
    rw [hγ_max]
    exact isGeodesicCurveOn_mono_of_isOpen TauCeti.Manifold.isOpen_geodesicInterval
      (uniqueDiffOn_Icc zero_lt_one) (fun t ht ↦ hnorm.mem_geodesicInterval hv ht.1 ht.2)
      (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
        (I := 𝓡 d) (M := M) p v).isGeodesicCurveOn
  have hγ_smoothM : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) ((⊤ : ℕ∞) : ℕ∞ω) γ (Set.Icc 0 1) := by
    let : ChartedSpace (TangentSpace (𝓡 d) p) (TangentSpace (𝓡 d) p) :=
      chartedSpaceSelf (TangentSpace (𝓡 d) p)
    have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace (𝓡 d) p) ((⊤ : ℕ∞) : ℕ∞ω)
        (fun t : ℝ ↦ t • v) := contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    exact (TauCeti.Manifold.contMDiffOn_riemannianExp (I := 𝓡 d) (M := M) p).comp
      hlin.contMDiffOn fun t ht ↦ hnorm.subset_expDomain (hnorm.smul_mem hv ht.1 ht.2)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simpa [γ] using hvq
  have hlen : transitionRisk gM γ 0 1 = dist p q := by
    rw [transitionRisk_def,
      hnorm.pathELength_riemannianExp_smul_eq_edist_of_mem_ball subset_rfl hv, hvq, ← dist_edist]
  exact ⟨γ, (contMDiffOn_withMetric_open_iff γ (Set.Icc 0 1)).mp hγ_smoothM,
    isMinimizingRiskGeodesic_iff.mpr ⟨hgeo, hγ0, hγ1, hlen⟩,
    fun hqp ↦ ⟨hlen ▸ dist_pos.mpr hqp.symm, hγ0.symm ▸ hγ1.symm ▸ hqp.symm⟩⟩

end MinimizingAndUnparametrizedGeodesics

/-! ### 2. Proposition 2: Weak Domination Over Arbitrary Paths, `p₀`, and `p₁` -/

section WeakDomination

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

/-- `dist p q` is bounded above by the `transitionRisk` of any `C¹` curve joining `p` to `q`. -/
theorem dist_le_transitionRisk [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc a b))
    (ha : γ a = p) (hb : γ b = q) :
    dist p q ≤ transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ a b := by
  have hγM := (contMDiffOn_withMetric_open_iff γ (Set.Icc a b)).mpr hγ
  have hne_top : Manifold.pathELength (𝓡 d) γ a b ≠ ⊤ := by
    rw [pathELength_withMetric_open_eq_ofReal_integral γ hab hγ]; exact ENNReal.ofReal_ne_top
  rw [transitionRisk_def]
  exact TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (𝓡 d) hγM ha hb hab hne_top

/-- **Proposition 2 (weak domination over arbitrary admissible paths):** a minimizing risk geodesic
`γ_star` weakly dominates every `C¹` curve `γ` with the same endpoints in both transition risk and
transition energy. -/
theorem prop_dom_weak [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ_star γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    (hmin : IsMinimizingRiskGeodesic p q γ_star)
    (hγ : ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 ≤
      transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 ∧
    0 ≤ transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 -
      transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 ∧
    transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 ≤
      transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  obtain ⟨hgeo, _, _, hdist⟩ := isMinimizingRiskGeodesic_iff.mp hmin
  have hle : transitionRisk gM γ_star 0 1 ≤ transitionRisk gM γ 0 1 :=
    hdist ▸ dist_le_transitionRisk zero_le_one hγ hγ0 hγ1
  have hE_star : transitionRisk gM γ_star 0 1 ^ 2 = transitionEnergy gM γ_star 0 1 := by
    simpa using sq_transitionRisk_eq_mul_transitionEnergy_of_isGeodesicCurveOn zero_le_one hgeo
  have hsq := pow_le_pow_left₀ (transitionRisk_nonneg gM γ_star 0 1) hle 2
  exact ⟨hle, sub_nonneg.mpr hle, hE_star ▸ hsq.trans (sq_transitionRisk_le_transitionEnergy γ hγ)⟩

/-- Variational characterization of `transitionRisk gM γ_star 0 1 = dist p q` over `C¹` curves. -/
theorem transitionRisk_eq_dist_iff_forall_le [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ_star : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    (hγ_star : ContDiffOn ℝ 1
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ_star) (Set.Icc 0 1))
    (h0 : γ_star 0 = p) (h1 : γ_star 1 = q) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 = dist p q ↔
      ∀ γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos),
        ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1) →
        γ 0 = p → γ 1 = q →
        transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 ≤
          transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  refine ⟨fun heq γ hγ hγ0 hγ1 ↦ heq ▸ dist_le_transitionRisk zero_le_one hγ hγ0 hγ1,
    fun hforall ↦ le_antisymm ?_ (dist_le_transitionRisk zero_le_one hγ_star h0 h1)⟩
  by_contra hnotle
  obtain ⟨γ, hγ0, hγ1, hγM, hlen⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := 𝓡 d) (lt_of_not_ge hnotle)
  have hlt' : transitionRisk gM γ 0 1 < transitionRisk gM γ_star 0 1 := by
    rw [transitionRisk_def]; exact ENNReal.toReal_lt_of_lt_ofReal hlen
  exact (not_le_of_gt hlt')
    (hforall γ ((contMDiffOn_withMetric_open_iff γ (Set.Icc 0 1)).mp hγM) hγ0 hγ1)

/-- Variational characterization of `IsMinimizingRiskGeodesic` over `C¹` competitors. -/
theorem isMinimizingRiskGeodesic_iff_forall_le [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ_star : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    (hgeo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ_star (Set.Icc 0 1))
    (h0 : γ_star 0 = p) (h1 : γ_star 1 = q) :
    IsMinimizingRiskGeodesic p q γ_star ↔
      ∀ γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos),
        ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1) →
        γ 0 = p → γ 1 = q →
        transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 ≤
          transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  have hγ1 : ContDiffOn ℝ 1
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ_star) (Set.Icc 0 1) :=
    ((contMDiffOn_withMetric_open_iff γ_star (Set.Icc 0 1)).mp hgeo.contMDiffOn).of_le
      (by norm_num)
  rw [isMinimizingRiskGeodesic_iff, ← transitionRisk_eq_dist_iff_forall_le hγ1 h0 h1]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hgeo, h0, h1, h⟩⟩

/-- Convexity of the open simplex ensures `directPath A B t ∈ openSimplexWeights n` on `[0, 1]`. -/
theorem directPath_mem_openSimplexWeights {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : directPath A B t ∈ openSimplexWeights n := by
  rw [directPath_def]
  exact convex_openSimplexWeights n hA hB (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Clamped lift of `directPath A B` into `TauCeti.WithMetric gM` over `simplexChartOpens n`. -/
def directChartLift {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) (t : ℝ) : TauCeti.WithMetric gM :=
  TauCeti.WithMetric.toWithMetric gM
    ⟨simplexProject n (directPath A B (max 0 (min 1 t))),
      simplexProject_mem_simplexChartOpens (directPath_mem_openSimplexWeights hA hB
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)⟩

/-- Definitional unfolding of `directChartLift`. -/
theorem directChartLift_def {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) (t : ℝ) :
    directChartLift gM hA hB t = TauCeti.WithMetric.toWithMetric gM
      ⟨simplexProject n (directPath A B (max 0 (min 1 t))),
        simplexProject_mem_simplexChartOpens (directPath_mem_openSimplexWeights hA hB
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)⟩ := by rfl

/-- Endpoint `t = 0` of `directChartLift`. -/
@[simp, grind =]
theorem directChartLift_zero {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    directChartLift gM hA hB 0 = TauCeti.WithMetric.toWithMetric gM
      ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩ := by
  rw [directChartLift_def]; congr 1; ext i; simp

/-- Endpoint `t = 1` of `directChartLift`. -/
@[simp, grind =]
theorem directChartLift_one {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    directChartLift gM hA hB 1 = TauCeti.WithMetric.toWithMetric gM
      ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩ := by
  rw [directChartLift_def]; congr 1; ext i; simp

/-- Embedding the chart coordinates of `directChartLift` on `[0, 1]` recovers `directPath A B t`. -/
theorem simplexEmbed_directChartLift {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    simplexEmbed n (directChartLift gM hA hB t).ofWithMetric.1 = directPath A B t := by
  rw [directChartLift_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  dsimp only; rw [min_eq_right ht.2, max_eq_right ht.1]
  exact simplexEmbed_simplexProject_of_sum_eq_one
    (sum_directPath_eq_one (mem_openSimplexWeights_iff.mp hA).2
      (mem_openSimplexWeights_iff.mp hB).2 t)

/-- Smoothness (`C^k`) of the coordinate curve of `directChartLift` on `[0, 1]`. -/
theorem contDiffOn_directChartLift {n : ℕ} [NeZero n] {m k : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) :
    ContDiffOn ℝ k
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ directChartLift gM hA hB) (Set.Icc 0 1) := by
  refine (((simplexProject n).contDiff.comp (contDiff_directPath A B)).contDiffOn).congr
    fun t ht ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, directChartLift_def,
    TauCeti.WithMetric.ofWithMetric_toWithMetric]
  dsimp only; rw [min_eq_right ht.2, max_eq_right ht.1]; rfl

/-- **Proposition 2 for direct rebalancing (`\mathcal{R}[p_2] \le \mathcal{R}[p_0]`):** a
minimizing risk geodesic `p_2` between $A, B \in \Delta^{n-1}$ dominates `directChartLift`. -/
theorem prop_dom_directPath {n : ℕ} [NeZero n]
    {g_mat : EuclideanSpace ℝ (Fin (n - 1)) → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ}
    {hg_smooth : ∀ i j,
      ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ g_mat x i j) (simplexChartOpens n)}
    {hg_pos : ∀ x ∈ simplexChartOpens n, (g_mat x).PosDef}
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n)
    {p_2 : ℝ → TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens n) g_mat hg_smooth hg_pos)}
    (hp_2 : IsMinimizingRiskGeodesic
      (TauCeti.WithMetric.toWithMetric
        (openMatrixRiemannianMetric (simplexChartOpens n) g_mat hg_smooth hg_pos)
        ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩)
      (TauCeti.WithMetric.toWithMetric
        (openMatrixRiemannianMetric (simplexChartOpens n) g_mat hg_smooth hg_pos)
        ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩) p_2) :
    transitionRisk (openMatrixRiemannianMetric (simplexChartOpens n) g_mat hg_smooth hg_pos)
        p_2 0 1 ≤
      transitionRisk (openMatrixRiemannianMetric (simplexChartOpens n) g_mat hg_smooth hg_pos)
        (directChartLift (openMatrixRiemannianMetric (simplexChartOpens n) g_mat hg_smooth hg_pos)
          hA hB) 0 1 :=
  (prop_dom_weak hp_2 (contDiffOn_directChartLift _ hA hB)
    (directChartLift_zero _ hA hB) (directChartLift_one _ hA hB)).1

/-- Specialization of `prop_dom_directPath` to `simplexMarketFisherMetric`. -/
theorem prop_dom_directPath_marketFisher {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n)
    {p_2 : ℝ → TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)}
    (hp_2 : IsMinimizingRiskGeodesic
      (TauCeti.WithMetric.toWithMetric (simplexMarketFisherMetric hSigma hkappa)
        ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩)
      (TauCeti.WithMetric.toWithMetric (simplexMarketFisherMetric hSigma hkappa)
        ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩) p_2) :
    transitionRisk (simplexMarketFisherMetric hSigma hkappa) p_2 0 1 ≤
      transitionRisk (simplexMarketFisherMetric hSigma hkappa)
        (directChartLift (simplexMarketFisherMetric hSigma hkappa) hA hB) 0 1 :=
  prop_dom_directPath hA hB hp_2

/-- Specialization of `prop_dom_directPath` to `simplexEndoMetric`. -/
theorem prop_dom_directPath_endo {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (C : Finset (Fin n × Fin n)) {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n)
    {p_2 : ℝ → TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)}
    (hp_2 : IsMinimizingRiskGeodesic
      (TauCeti.WithMetric.toWithMetric (simplexEndoMetric hSigma hkappa heta C)
        ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩)
      (TauCeti.WithMetric.toWithMetric (simplexEndoMetric hSigma hkappa heta C)
        ⟨simplexProject n B, simplexProject_mem_simplexChartOpens hB⟩) p_2) :
    transitionRisk (simplexEndoMetric hSigma hkappa heta C) p_2 0 1 ≤
      transitionRisk (simplexEndoMetric hSigma hkappa heta C)
        (directChartLift (simplexEndoMetric hSigma hkappa heta C) hA hB) 0 1 :=
  prop_dom_directPath hA hB hp_2

/-- Improper `[0, ∞)` transition-risk length of `gradFlowPath Sigma μ lbd A` under `G`. -/
def gradFlowTransitionRisk {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ)
    (A : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), √(inner ℝ (deriv (gradFlowPath Sigma μ lbd A) t)
    (Matrix.toEuclideanLin (G (gradFlowPath Sigma μ lbd A t))
      (deriv (gradFlowPath Sigma μ lbd A) t)))

/-- Definitional unfolding of `gradFlowTransitionRisk`. -/
theorem gradFlowTransitionRisk_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) :
    gradFlowTransitionRisk G Sigma μ lbd A =
      ∫ t in Set.Ici (0 : ℝ), √(inner ℝ (deriv (gradFlowPath Sigma μ lbd A) t)
        (Matrix.toEuclideanLin (G (gradFlowPath Sigma μ lbd A t))
          (deriv (gradFlowPath Sigma μ lbd A) t))) := by rfl

private lemma deriv_gradFlowPath_eq_jacobian_project {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    (A : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Matrix.toEuclideanLin (simplexJacobian n)
        (simplexProject n (deriv (gradFlowPath Sigma μ lbd A) t)) =
      deriv (gradFlowPath Sigma μ lbd A) t := by
  have hsum : ∑ i : Fin n, deriv (gradFlowPath Sigma μ lbd A) t i = 0 := by
    rw [(hasDerivAt_gradFlowPath hSigma μ hlbd A t).deriv]
    exact sum_toEuclideanLin_budgetProj_eq_zero _
  obtain ⟨u, hu⟩ := (mem_range_toEuclideanLin_simplexJacobian_iff n
    (deriv (gradFlowPath Sigma μ lbd A) t)).mpr hsum
  have hproj : simplexProject n (deriv (gradFlowPath Sigma μ lbd A) t) = u := by
    rw [← hu]; ext j
    rw [simplexProject_apply, toEuclideanLin_simplexJacobian_apply_lt u (by simp)]
    exact congrArg u (Fin.ext rfl)
  rw [hproj, hu]

private lemma gradFlowSpeedSq_eq_inducedChart {n : ℕ} [NeZero n]
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) (t : ℝ) :
    inner ℝ (deriv (gradFlowPath Sigma μ lbd A) t)
        (Matrix.toEuclideanLin (G (gradFlowPath Sigma μ lbd A t))
          (deriv (gradFlowPath Sigma μ lbd A) t)) =
      inner ℝ (simplexProject n (deriv (gradFlowPath Sigma μ lbd A) t))
        (Matrix.toEuclideanLin
          (inducedChartMatrix G (simplexProject n (gradFlowPath Sigma μ lbd A t)))
          (simplexProject n (deriv (gradFlowPath Sigma μ lbd A) t))) := by
  rw [inner_toEuclideanLin_inducedChartMatrix,
    deriv_gradFlowPath_eq_jacobian_project hSigma μ hlbd A t,
    simplexEmbed_simplexProject_of_sum_eq_one (sum_gradFlowPath_eq_one hSigma μ lbd hA t)]

private lemma exists_compact_chart_subset_gradFlow {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : markowitzTarget Sigma μ lbd ∈ openSimplexWeights n)
    (hstay : ∀ t : ℝ, 0 ≤ t → gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n) :
    ∃ K : Set (EuclideanSpace ℝ (Fin (n - 1))), IsCompact K ∧ K ⊆ simplexChartSet n ∧
      ∀ t : ℝ, 0 ≤ t → simplexProject n (gradFlowPath Sigma μ lbd A t) ∈ K := by
  let u₁ : ℝ → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun t ↦ simplexProject n (gradFlowPath Sigma μ lbd A t)
  let uB : EuclideanSpace ℝ (Fin (n - 1)) := simplexProject n (markowitzTarget Sigma μ lbd)
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_simplexChartSet n).mem_nhds (simplexProject_mem_simplexChartOpens hB))
  have hlim : Filter.Tendsto u₁ Filter.atTop (nhds uB) :=
    (simplexProject n).continuous.tendsto _ |>.comp
      (tendsto_gradFlowPath_atTop hSigma μ hlbd (mem_openSimplexWeights_iff.mp hA).2)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hlim (Metric.closedBall_mem_nhds uB hε))
  let T : ℝ := max 0 T₀
  have hu₁_cont : Continuous u₁ :=
    (simplexProject n).continuous.comp (continuous_gradFlowPath Sigma μ lbd A)
  refine ⟨u₁ '' Set.Icc 0 T ∪ Metric.closedBall uB ε,
    (isCompact_Icc.image hu₁_cont).union (isCompact_closedBall uB ε), ?_, fun t ht ↦ ?_⟩
  · rintro z (⟨t, ht, rfl⟩ | hz)
    · exact simplexProject_mem_simplexChartOpens (hstay t ht.1)
    · exact hball hz
  · by_cases htT : t ≤ T
    · exact Or.inl ⟨t, ⟨ht, htT⟩, rfl⟩
    · exact Or.inr (hT₀ t ((le_max_right 0 T₀).trans (le_of_not_ge htT)))

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_gradFlowSpeed_of_inducedChart_continuousOn {n : ℕ} [NeZero n]
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_cont : ∀ i j, ContinuousOn (fun u ↦ inducedChartMatrix G u i j) (simplexChartOpens n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : markowitzTarget Sigma μ lbd ∈ openSimplexWeights n)
    (hstay : ∀ t : ℝ, 0 ≤ t → gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n) :
    IntegrableOn
      (fun t : ℝ ↦ √(inner ℝ (deriv (gradFlowPath Sigma μ lbd A) t)
        (Matrix.toEuclideanLin (G (gradFlowPath Sigma μ lbd A t))
          (deriv (gradFlowPath Sigma μ lbd A) t)))) (Set.Ici 0) := by
  have hA_sum : ∑ i : Fin n, A i = 1 := (mem_openSimplexWeights_iff.mp hA).2
  obtain ⟨K, hK_comp, hK_sub, hK_mem⟩ :=
    exists_compact_chart_subset_gradFlow hSigma μ hlbd hA hB hstay
  let Mf : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun u ↦ ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), |inducedChartMatrix G u i j|
  have hMf_cont : ContinuousOn Mf K :=
    continuousOn_sum fun i _ ↦ continuousOn_sum fun j _ ↦ ((hG_cont i j).mono hK_sub).abs
  obtain ⟨u_max, _, hu_max⟩ := hK_comp.exists_isMaxOn ⟨_, hK_mem 0 le_rfl⟩ hMf_cont
  let C : ℝ := Mf u_max
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let p₁ := gradFlowPath Sigma μ lbd A
  let u₁ : ℝ → EuclideanSpace ℝ (Fin (n - 1)) := fun t ↦ simplexProject n (p₁ t)
  have hderiv_cont : Continuous (deriv p₁) :=
    (contDiff_gradFlowPath (m := 1) Sigma μ lbd A).continuous_deriv le_rfl
  have hspeed_cont : ContinuousOn
      (fun t : ℝ ↦ √(inner ℝ (deriv p₁ t) (Matrix.toEuclideanLin (G (p₁ t)) (deriv p₁ t))))
      (Set.Ici 0) := by
    have hrew : (fun t : ℝ ↦
        √(inner ℝ (deriv p₁ t) (Matrix.toEuclideanLin (G (p₁ t)) (deriv p₁ t)))) =
        fun t : ℝ ↦ √(∑ i : Fin (n - 1), ∑ j : Fin (n - 1), inducedChartMatrix G (u₁ t) i j *
          (simplexProject n (deriv p₁ t)) i * (simplexProject n (deriv p₁ t)) j) := by
      funext t
      rw [gradFlowSpeedSq_eq_inducedChart G hSigma μ hlbd hA_sum t,
        ← TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
        TauCeti.Manifold.matrixBilinearForm_apply]
    rw [hrew]
    refine ContinuousOn.sqrt (continuousOn_sum fun i _ ↦ continuousOn_sum fun j _ ↦ ?_)
    have hgij : ContinuousOn (fun t : ℝ ↦ inducedChartMatrix G (u₁ t) i j) (Set.Ici 0) :=
      (hG_cont i j).comp ((simplexProject n).continuous.comp
        (continuous_gradFlowPath Sigma μ lbd A)).continuousOn
        fun t ht ↦ simplexProject_mem_simplexChartOpens (hstay t ht)
    have hv_coord : ∀ k, Continuous (fun t : ℝ ↦ (simplexProject n (deriv p₁ t)) k) := fun k ↦
      (EuclideanSpace.proj k).continuous.comp ((simplexProject n).continuous.comp hderiv_cont)
    exact (hgij.mul (hv_coord i).continuousOn).mul (hv_coord j).continuousOn
  have hproj_norm : ∀ v : EuclideanSpace ℝ (Fin n), ‖simplexProject n v‖ ≤ ‖v‖ := fun v ↦ by
    have hsq : ‖simplexProject n v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let f : Fin (n - 1) ↪ Fin n :=
        ⟨Fin.castLE (Nat.sub_le n 1), Fin.castLE_injective (Nat.sub_le n 1)⟩
      calc ∑ i : Fin (n - 1), ‖simplexProject n v i‖ ^ 2
          = ∑ j ∈ Finset.univ.map f, ‖v j‖ ^ 2 :=
            (Finset.sum_map Finset.univ f (fun j ↦ ‖v j‖ ^ 2)).symm
        _ ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (simplexProject n v), norm_nonneg v]
  have hdom : IntegrableOn (fun t : ℝ ↦ √C * ‖deriv p₁ t‖) (Set.Ici 0) :=
    (integrableOn_norm_deriv_gradFlowPath_Ici hSigma μ hlbd hA_sum).const_mul √C
  refine hdom.mono' (hspeed_cont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    gradFlowSpeedSq_eq_inducedChart G hSigma μ hlbd hA_sum t,
    ← TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
    TauCeti.Manifold.matrixBilinearForm_apply, ← Real.sqrt_sq (norm_nonneg (deriv p₁ t)),
    ← Real.sqrt_mul hC_nn]
  refine Real.sqrt_le_sqrt ?_
  set v := simplexProject n (deriv p₁ t)
  have hquad : ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
      inducedChartMatrix G (u₁ t) i j * v i * v j ≤ Mf (u₁ t) * ‖v‖ ^ 2 := by
    calc ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), inducedChartMatrix G (u₁ t) i j * v i * v j
        ≤ ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), |inducedChartMatrix G (u₁ t) i j * v i * v j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), |inducedChartMatrix G (u₁ t) i j| * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, mul_assoc, sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j)
              (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = Mf (u₁ t) * ‖v‖ ^ 2 := by simp only [Mf, Finset.sum_mul]
  exact hquad.trans (mul_le_mul (hu_max (hK_mem t ht))
    (pow_le_pow_left₀ (norm_nonneg v) (hproj_norm (deriv p₁ t)) 2) (sq_nonneg _) hC_nn)

/-- Improper `[0, ∞)` integrability of the Riemannian speed along `gradFlowPath Sigma μ lbd A`
whenever `G` is entrywise continuous on `openSimplexWeights n` and `p₁([0, ∞)) ⊆ Δ^{n-1}`. -/
theorem integrableOn_gradFlowSpeed_Ici {n : ℕ} [NeZero n]
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_cont : ∀ k l, ContinuousOn (fun w ↦ G w k l) (openSimplexWeights n))
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : markowitzTarget Sigma μ lbd ∈ openSimplexWeights n)
    (hstay : ∀ t : ℝ, 0 ≤ t → gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n) :
    IntegrableOn
      (fun t : ℝ ↦ √(inner ℝ (deriv (gradFlowPath Sigma μ lbd A) t)
        (Matrix.toEuclideanLin (G (gradFlowPath Sigma μ lbd A t))
          (deriv (gradFlowPath Sigma μ lbd A) t)))) (Set.Ici 0) := by
  refine integrableOn_gradFlowSpeed_of_inducedChart_continuousOn (fun i j ↦ ?_)
    hSigma μ hlbd hA hB hstay
  simp only [inducedChartMatrix_apply]
  refine continuousOn_sum fun k _ ↦ continuousOn_sum fun l _ ↦
    (continuousOn_const.mul ((hG_cont k l).comp (continuous_simplexEmbed n).continuousOn
      fun _ hu ↦ simplexEmbed_mem_openSimplexWeights_iff.mpr hu)).mul continuousOn_const

/-- **Proposition 2 for the myopic gradient flow (`\mathcal{R}[p_2] \le \mathcal{R}[p_1]`):**
when $A, B \in \Delta^{n-1}$ (`B = markowitzTarget Sigma μ lbd`) and `gradFlowPath` remains in the
open simplex for all $t \ge 0$, `gradFlowTransitionRisk` bounds `dist u_A u_B` and dominates every
minimizing risk geodesic `p_2`. -/
theorem prop_dom_gradFlow {n : ℕ} [NeZero n]
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {hg_smooth : ∀ i j,
      ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun u ↦ inducedChartMatrix G u i j) (simplexChartOpens n)}
    {hg_pos : ∀ u ∈ simplexChartOpens n, (inducedChartMatrix G u).PosDef}
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : markowitzTarget Sigma μ lbd ∈ openSimplexWeights n)
    (hstay : ∀ t : ℝ, 0 ≤ t → gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n) :
    let gM := openMatrixRiemannianMetric (simplexChartOpens n) (inducedChartMatrix G)
      hg_smooth hg_pos
    let uA := TauCeti.WithMetric.toWithMetric gM
      ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩
    let uB := TauCeti.WithMetric.toWithMetric gM
      ⟨simplexProject n (markowitzTarget Sigma μ lbd), simplexProject_mem_simplexChartOpens hB⟩
    IntegrableOn
      (fun t : ℝ ↦ √(inner ℝ (deriv (gradFlowPath Sigma μ lbd A) t)
        (Matrix.toEuclideanLin (G (gradFlowPath Sigma μ lbd A t))
          (deriv (gradFlowPath Sigma μ lbd A) t)))) (Set.Ici 0) ∧
    dist uA uB ≤ gradFlowTransitionRisk G Sigma μ lbd A ∧
    ∀ p_2 : ℝ → TauCeti.WithMetric gM,
      IsMinimizingRiskGeodesic uA uB p_2 →
        transitionRisk gM p_2 0 1 ≤ gradFlowTransitionRisk G Sigma μ lbd A := by
  let gM := openMatrixRiemannianMetric (simplexChartOpens n) (inducedChartMatrix G)
    hg_smooth hg_pos
  let uA := TauCeti.WithMetric.toWithMetric gM
    ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩
  let uB := TauCeti.WithMetric.toWithMetric gM
    ⟨simplexProject n (markowitzTarget Sigma μ lbd), simplexProject_mem_simplexChartOpens hB⟩
  have hA_sum : ∑ i : Fin n, A i = 1 := (mem_openSimplexWeights_iff.mp hA).2
  have hint := integrableOn_gradFlowSpeed_of_inducedChart_continuousOn
    (fun i j ↦ (hg_smooth i j).continuousOn) hSigma μ hlbd hA hB hstay
  let p₁ := gradFlowPath Sigma μ lbd A
  let c₁ : ℝ → simplexChartOpens n := fun t ↦
    ⟨simplexProject n (p₁ (max 0 t)),
      simplexProject_mem_simplexChartOpens (hstay (max 0 t) (le_max_left 0 t))⟩
  let γ₁ : ℝ → TauCeti.WithMetric gM := TauCeti.WithMetric.toWithMetric gM ∘ c₁
  have hγ₁_zero : γ₁ 0 = uA := by
    dsimp only [γ₁, c₁, uA, Function.comp_apply]; congr 1; ext i; simp [p₁]
  have hdist_T : ∀ T : ℝ, 0 ≤ T → dist uA (γ₁ T) ≤ gradFlowTransitionRisk G Sigma μ lbd A := by
    intro T hT
    rcases hT.eq_or_lt with rfl | hT_pos
    · rw [hγ₁_zero, dist_self, gradFlowTransitionRisk_def]
      exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    · have hEqOn : Set.EqOn (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ₁)
          (fun t ↦ simplexProject n (p₁ t)) (Set.Icc 0 T) := fun t ht ↦ by
        simp [γ₁, c₁, max_eq_right ht.1]
      have hγ₁_C1 : ContDiffOn ℝ 1
          (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ₁) (Set.Icc 0 T) :=
        (((simplexProject n).contDiff.comp
          (contDiff_gradFlowPath (m := 1) Sigma μ lbd A)).contDiffOn).congr fun t ht ↦ hEqOn ht
      have htr_eq : transitionRisk gM γ₁ 0 T = ∫ t in (0 : ℝ)..T,
          √(inner ℝ (deriv p₁ t) (Matrix.toEuclideanLin (G (p₁ t)) (deriv p₁ t))) := by
        rw [transitionRisk_eq_integral_withMetric_open γ₁ hT hγ₁_C1]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have ht' : t ∈ Set.Icc 0 T := Set.uIcc_of_le hT ▸ ht
        have hderiv_eq : derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ₁)
            (Set.Icc 0 T) t = simplexProject n (deriv p₁ t) := by
          rw [derivWithin_congr hEqOn (hEqOn ht')]
          exact ((simplexProject n).hasFDerivAt.comp_hasDerivAt t
            (differentiable_gradFlowPath Sigma μ lbd A t).hasDerivAt).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hT_pos t ht')
        rw [hderiv_eq, show (γ₁ t).ofWithMetric.1 = simplexProject n (p₁ t) from hEqOn ht',
          TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
          ← gradFlowSpeedSq_eq_inducedChart G hSigma μ hlbd hA_sum t]
      have hle2 : (∫ t in (0 : ℝ)..T,
          √(inner ℝ (deriv p₁ t) (Matrix.toEuclideanLin (G (p₁ t)) (deriv p₁ t)))) ≤
          gradFlowTransitionRisk G Sigma μ lbd A := by
        rw [intervalIntegral.integral_of_le hT, gradFlowTransitionRisk_def]
        exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hs.1.le)
      exact (dist_le_transitionRisk hT hγ₁_C1 hγ₁_zero rfl).trans (htr_eq ▸ hle2)
  have hc₁_lim : Filter.Tendsto c₁ Filter.atTop
      (nhds ⟨simplexProject n (markowitzTarget Sigma μ lbd),
        simplexProject_mem_simplexChartOpens hB⟩) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine ((simplexProject n).continuous.tendsto _ |>.comp
      (tendsto_gradFlowPath_atTop hSigma μ hlbd hA_sum)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply, c₁]; rw [max_eq_right ht]
  have hγ₁_lim : Filter.Tendsto γ₁ Filter.atTop (nhds uB) :=
    (TauCeti.WithMetric.continuous_toWithMetric (g := gM)).tendsto _ |>.comp hc₁_lim
  have hdist_le : dist uA uB ≤ gradFlowTransitionRisk G Sigma μ lbd A :=
    le_of_tendsto (Filter.Tendsto.dist tendsto_const_nhds hγ₁_lim)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hdist_T)
  exact ⟨hint, hdist_le, fun p_2 hp_2 ↦ (isMinimizingRiskGeodesic_iff.mp hp_2).2.2.2 ▸ hdist_le⟩

/-- Specialization of `prop_dom_gradFlow` to `simplexMarketFisherMetric`. -/
theorem prop_dom_gradFlow_marketFisher {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : markowitzTarget Sigma μ lbd ∈ openSimplexWeights n)
    (hstay : ∀ t : ℝ, 0 ≤ t → gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n)
    {p_2 : ℝ → TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa)}
    (hp_2 : IsMinimizingRiskGeodesic
      (TauCeti.WithMetric.toWithMetric (simplexMarketFisherMetric hSigma hkappa)
        ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩)
      (TauCeti.WithMetric.toWithMetric (simplexMarketFisherMetric hSigma hkappa)
        ⟨simplexProject n (markowitzTarget Sigma μ lbd),
          simplexProject_mem_simplexChartOpens hB⟩) p_2) :
    transitionRisk (simplexMarketFisherMetric hSigma hkappa) p_2 0 1 ≤
      gradFlowTransitionRisk (marketFisherMatrix Sigma kappa) Sigma μ lbd A :=
  (prop_dom_gradFlow hSigma μ hlbd hA hB hstay).2.2 p_2 hp_2

/-- Specialization of `prop_dom_gradFlow` to `simplexEndoMetric`. -/
theorem prop_dom_gradFlow_endo {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) (C : Finset (Fin n × Fin n))
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : markowitzTarget Sigma μ lbd ∈ openSimplexWeights n)
    (hstay : ∀ t : ℝ, 0 ≤ t → gradFlowPath Sigma μ lbd A t ∈ openSimplexWeights n)
    {p_2 : ℝ → TauCeti.WithMetric (simplexEndoMetric hSigma hkappa heta C)}
    (hp_2 : IsMinimizingRiskGeodesic
      (TauCeti.WithMetric.toWithMetric (simplexEndoMetric hSigma hkappa heta C)
        ⟨simplexProject n A, simplexProject_mem_simplexChartOpens hA⟩)
      (TauCeti.WithMetric.toWithMetric (simplexEndoMetric hSigma hkappa heta C)
        ⟨simplexProject n (markowitzTarget Sigma μ lbd),
          simplexProject_mem_simplexChartOpens hB⟩) p_2) :
    transitionRisk (simplexEndoMetric hSigma hkappa heta C) p_2 0 1 ≤
      gradFlowTransitionRisk (endoRiskMatrix Sigma kappa eta C) Sigma μ lbd A :=
  (prop_dom_gradFlow hSigma μ hlbd hA hB hstay).2.2 p_2 hp_2

end WeakDomination

/-! ### 3. Proposition 2: Strict Domination & Reparametrization Counterexample -/

section StrictDomination

variable {d : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {g_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hg_smooth : ∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun x ↦ g_mat x i j) U}
  {hg_pos : ∀ x ∈ U, (g_mat x).PosDef}

/-- **Strict energy domination (`E[γ_star] < E[γ]`):** any `C²` curve `γ` on `[0, 1]` with the same
endpoints as a minimizing risk geodesic `γ_star` that is not itself a geodesic on `[0, 1]` has
strictly larger transition energy. -/
theorem prop_dom_strict_energy [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ_star γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    (hmin : IsMinimizingRiskGeodesic p q γ_star)
    (hγ : ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hnot : ¬ TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1)) :
    transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 <
      transitionEnergy (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  have hle := (prop_dom_weak hmin (hγ.of_le (by norm_num)) hγ0 hγ1).2.2
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  refine isGeodesicCurveOn_of_transitionEnergy_min zero_lt_one hγ fun δ hδ hδ0 hδ1 ↦ ?_
  rw [← heq]
  exact (prop_dom_weak hmin (hδ.of_le (by norm_num)) (hδ0.trans hγ0) (hδ1.trans hγ1)).2.2

/-- **Strict risk-length domination for constant-speed competitors (`\mathcal{R}[γ_star] <
\mathcal{R}[γ]`):** any constant-speed `C²` non-geodesic `γ` on `[0, 1]` with the same endpoints
has strictly larger transition risk. -/
theorem prop_dom_strict_constSpeed [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ_star γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    (hmin : IsMinimizingRiskGeodesic p q γ_star)
    (hγ : ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hconst : ∃ c : ℝ, ∀ t ∈ Set.Icc 0 1,
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) t‖ = c)
    (hnot : ¬ TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ (Set.Icc 0 1)) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 <
      transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  obtain ⟨c, hc⟩ := hconst
  have hγ1_diff := hγ.of_le (m := 1) (by norm_num)
  have hγM := (contMDiffOn_withMetric_open_iff γ (Set.Icc 0 1)).mpr hγ1_diff
  have hc_nn : 0 ≤ c := hc 0 (Set.left_mem_Icc.mpr zero_le_one) ▸ norm_nonneg _
  have hc_eq : transitionRisk gM γ 0 1 = c := by
    have hlen : Manifold.pathELength (𝓡 d) γ 0 1 =
        ENNReal.ofReal (∫ t in (0 : ℝ)..1,
          ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) t‖) :=
      hγM.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl
    rw [transitionRisk_def, hlen,
      intervalIntegral.integral_congr (fun t ht ↦ hc t (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht)),
      intervalIntegral.integral_const, sub_zero, one_smul, ENNReal.toReal_ofReal hc_nn]
  have hE_γ : transitionRisk gM γ 0 1 ^ 2 = transitionEnergy gM γ 0 1 := by
    have h := (sq_transitionRisk_eq_mul_transitionEnergy_iff γ zero_lt_one hγ1_diff).mpr
      fun t ht ↦ by rw [hc t ht, sub_zero, div_one]; exact hc_eq.symm
    linarith
  have hE_star : transitionRisk gM γ_star 0 1 ^ 2 = transitionEnergy gM γ_star 0 1 := by
    simpa using sq_transitionRisk_eq_mul_transitionEnergy_of_isGeodesicCurveOn zero_le_one
      (isMinimizingRiskGeodesic_iff.mp hmin).1
  have hE_lt := prop_dom_strict_energy hmin hγ hγ0 hγ1 hnot
  nlinarith [transitionRisk_nonneg gM γ_star 0 1, transitionRisk_nonneg gM γ 0 1]

/-- **Strict risk-length domination for regular `C²` competitors (`\mathcal{R}[γ_star] <
\mathcal{R}[γ]`):** any regular `C²` curve `γ` on `[0, 1]` with `γ 0 = p`, `γ 1 = q`, and
`¬ IsUnparametrizedGeodesicOn gM γ` has strictly larger transition risk. -/
theorem prop_dom_strict_regular [PreconnectedSpace U]
    {p q : TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    {γ_star γ : ℝ → TauCeti.WithMetric (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos)}
    (hmin : IsMinimizingRiskGeodesic p q γ_star)
    (hγ : ContDiffOn ℝ 2 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = q)
    (hreg : ∀ t ∈ Set.Icc 0 1,
      TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) t ≠ 0)
    (hnot : ¬ IsUnparametrizedGeodesicOn
      (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ) :
    transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ_star 0 1 <
      transitionRisk (openMatrixRiemannianMetric U g_mat hg_smooth hg_pos) γ 0 1 := by
  let gM := openMatrixRiemannianMetric U g_mat hg_smooth hg_pos
  let u : ℝ → EuclideanSpace ℝ (Fin d) := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ
  have hγ1_diff : ContDiffOn ℝ 1 u (Set.Icc 0 1) := hγ.of_le (by norm_num)
  have hγM := (contMDiffOn_withMetric_open_iff γ (Set.Icc 0 1)).mpr hγ1_diff
  refine lt_of_le_of_ne (prop_dom_weak hmin hγ1_diff hγ0 hγ1).1 fun heq ↦ hnot ?_
  let v : ℝ → ℝ := fun t ↦ ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ (Set.Icc 0 1) t‖
  have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t := fun t ht ↦ norm_pos_iff.mpr (hreg t ht)
  have hv_C1 : ContDiffOn ℝ 1 v (Set.Icc 0 1) := by
    have hu' := hγ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 1) (by norm_num)
    have hproj_C1 : ∀ i : Fin d,
        ContDiffOn ℝ 1 (fun t : ℝ ↦ (derivWithin u (Set.Icc 0 1) t) i) (Set.Icc 0 1) := fun i ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu'
    have hq_C1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, g_mat (u t) i j *
        (derivWithin u (Set.Icc 0 1) t) i * (derivWithin u (Set.Icc 0 1) t) j) (Set.Icc 0 1) :=
      ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
        ((((hg_smooth i j).of_le (by norm_num)).comp hγ1_diff
          fun t _ ↦ (γ t).ofWithMetric.2).mul (hproj_C1 i)).mul (hproj_C1 j)
    have hq_eq : ∀ t : ℝ, (∑ i : Fin d, ∑ j : Fin d, g_mat (u t) i j *
        (derivWithin u (Set.Icc 0 1) t) i * (derivWithin u (Set.Icc 0 1) t) j) = v t ^ 2 :=
      fun t ↦ (norm_sq_curveVelocityWithin_withMetric_open γ (Set.Icc 0 1) t).symm
    exact (hq_C1.sqrt fun t ht ↦ hq_eq t ▸ (sq_pos_of_pos (hv_pos t ht)).ne').congr fun t ht ↦ by
      rw [hq_eq t, Real.sqrt_sq (hv_pos t ht).le]
  obtain ⟨ψ, hψ_mono, hψ_C1, hψ_left, hψ_right⟩ :=
    TauCeti.exists_contDiff_inverse_intervalIntegral zero_le_one hv_C1.continuousOn hv_pos
  set L : ℝ := ∫ r in (0 : ℝ)..1, v r
  have hψ0 : ψ 0 = 0 := by simpa using hψ_left 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hψL : ψ L = 1 := hψ_left 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hL_pos : 0 < L := hψ_mono.lt_iff_lt.mp (by rw [hψ0, hψL]; exact zero_lt_one)
  have hψ_maps : Set.MapsTo ψ (Set.Icc 0 L) (Set.Icc 0 1) := fun s hs ↦ (hψ_right s hs).1
  have hψ_C2 : ContDiffOn ℝ 2 ψ (Set.Icc 0 L) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hL_pos)]
    exact ⟨(hψ_C1.differentiable one_ne_zero).differentiableOn, by simp,
      ((hv_C1.comp hψ_C1.contDiffOn hψ_maps).inv
        fun s hs ↦ (hv_pos (ψ s) (hψ_maps hs)).ne').congr fun s hs ↦
        ((hψ_right s hs).2.2.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hL_pos s hs)⟩
  let χ : ℝ → ℝ := fun τ ↦ ψ (L * τ)
  have hlin_maps : Set.MapsTo (fun τ : ℝ ↦ L * τ) (Set.Icc 0 1) (Set.Icc 0 L) :=
    fun τ hτ ↦ ⟨mul_nonneg hL_pos.le hτ.1, by nlinarith [hτ.2]⟩
  have hχ_maps : Set.MapsTo χ (Set.Icc 0 1) (Set.Icc 0 1) := hψ_maps.comp hlin_maps
  have hχ_C2 : ContDiffOn ℝ 2 χ (Set.Icc 0 1) :=
    hψ_C2.comp (contDiff_const.mul contDiff_id).contDiffOn hlin_maps
  have hχ0 : χ 0 = 0 := by simp [χ, hψ0]
  have hχ1 : χ 1 = 1 := by simp [χ, hψL]
  let γ₀ : ℝ → TauCeti.WithMetric gM := γ ∘ χ
  have hγ₀_C2 : ContDiffOn ℝ 2
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ₀) (Set.Icc 0 1) := hγ.comp hχ_C2 hχ_maps
  have hγ₀_speed : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) γ₀ (Set.Icc 0 1) τ‖ = L := fun τ hτ ↦ by
    have hcomp : HasDerivAt χ ((v (χ τ))⁻¹ * L) τ :=
      (hψ_right (L * τ) (hlin_maps hτ)).2.2.comp τ (by simpa using (hasDerivAt_id τ).const_mul L)
    rw [mul_comm] at hcomp
    have hvel := TauCeti.Manifold.curveVelocityWithin_comp hcomp.hasDerivWithinAt hχ_maps
      (hγM.mdifferentiableOn one_ne_zero (χ τ) (hχ_maps hτ)) (uniqueDiffOn_Icc zero_lt_one τ hτ)
    have hvχ : 0 < v (χ τ) := hv_pos (χ τ) (hχ_maps hτ)
    change ‖TauCeti.Manifold.curveVelocityWithin (𝓡 d) (γ ∘ χ) (Set.Icc 0 1) τ‖ = L
    rw [hvel, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hL_pos (inv_pos.mpr hvχ))]
    exact inv_mul_cancel_right₀ hvχ.ne' L
  have hχ_mono : MonotoneOn χ (Set.Icc 0 1) :=
    fun _ _ _ _ hxy ↦ hψ_mono.monotone (mul_le_mul_of_nonneg_left hxy hL_pos.le)
  have hγ₀_tr : transitionRisk gM γ₀ 0 1 = transitionRisk gM γ 0 1 := by
    simpa [γ₀, hχ0, hχ1] using transitionRisk_comp_of_monotoneOn gM γ zero_le_one hχ_mono
      ((hχ_C2.of_le (by norm_num)).differentiableOn one_ne_zero)
      (by rw [hχ0, hχ1]; exact hγM.mdifferentiableOn one_ne_zero)
  have hγ₀_geo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 d) γ₀ (Set.Icc 0 1) := by
    by_contra hnot_geo
    linarith [prop_dom_strict_constSpeed hmin hγ₀_C2 (by simp [γ₀, hχ0, hγ0])
      (by simp [γ₀, hχ1, hγ1]) ⟨L, hγ₀_speed⟩ hnot_geo, hγ₀_tr, heq]
  let w : ℝ → ℝ := fun t ↦ v (max 0 (min 1 t))
  have hw_cont : Continuous w :=
    hv_C1.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Φ : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, w r
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (w t) t :=
    fun t ↦ (hw_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΦ_C1 : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hΦ_deriv t).differentiableAt,
    by rwa [show deriv Φ = w from funext fun t ↦ (hΦ_deriv t).deriv]⟩
  have hΦ_mono : Monotone Φ := (strictMono_of_hasDerivAt_pos hΦ_deriv
    fun _ ↦ hv_pos _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).monotone
  have hΦ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ t = ∫ r in (0 : ℝ)..t, v r := fun t ht ↦
    intervalIntegral.integral_congr fun r hr ↦ by
      have hr' := Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr zero_le_one) ht hr
      simp [w, min_eq_right hr'.2, max_eq_right hr'.1]
  refine isUnparametrizedGeodesicOn_iff.mpr ⟨γ₀, fun t ↦ L⁻¹ * Φ t, hγ₀_geo,
    (contDiff_const.mul hΦ_C1).contDiffOn,
    fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (hΦ_mono hxy) (inv_nonneg.mpr hL_pos.le),
    by simp [Φ], ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [hΦ_eq 1 (Set.right_mem_Icc.mpr zero_le_one)]; exact inv_mul_cancel₀ hL_pos.ne'
  · simp only [Function.comp_apply, γ₀, χ]
    rw [mul_inv_cancel_left₀ hL_pos.ne', hΦ_eq t ht, hψ_left t ht]

private def quadChartCurve (s : ℝ) : EuclideanSpace ℝ (Fin (2 - 1)) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * s)

private lemma quadPoint_mem_simplexChartOpens (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    quadChartCurve s ∈ simplexChartOpens 2 := by
  rw [mem_simplexChartOpens_iff]
  refine ⟨fun _ ↦ by dsimp only [quadChartCurve]; linarith [hs.1], ?_⟩
  rw [Fin.sum_univ_one]; dsimp only [quadChartCurve]; linarith [hs.2]

/-- **Reparametrization sharpness counterexample:** on `simplexMarketOnlyMetric Matrix.PosDef.one`,
`t ↦ (1 - t²) A + t² B` ($A \ne B$) is `C^∞` on `[0, 1]` and attains `dist p q`
(`IsUnparametrizedGeodesicOn`), yet is not a geodesic (`¬ IsGeodesicCurveOn`). -/
theorem exists_not_isGeodesicCurveOn_transitionRisk_eq_dist :
    let gM := simplexMarketOnlyMetric (Sigma := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one
    ∃ (p q : TauCeti.WithMetric gM) (γ_star γ : ℝ → TauCeti.WithMetric gM),
      p ≠ q ∧ IsMinimizingRiskGeodesic p q γ_star ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ) (Set.Icc 0 1) ∧
      γ 0 = p ∧ γ 1 = q ∧ transitionRisk gM γ 0 1 = dist p q ∧
      IsUnparametrizedGeodesicOn gM γ ∧
      ¬ TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (2 - 1)) γ (Set.Icc 0 1) := by
  let G₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let gM := openMatrixRiemannianMetric (simplexChartOpens 2) (inducedChartMatrix G₁)
    (contDiffOn_inducedChartMatrix_marketOnly 1) (fun _ _ ↦ posDef_inducedChartMatrix .one)
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let p := TauCeti.WithMetric.toWithMetric gM
    ⟨quadChartCurve 0, quadPoint_mem_simplexChartOpens 0 ⟨le_rfl, zero_le_one⟩⟩
  let q := TauCeti.WithMetric.toWithMetric gM
    ⟨quadChartCurve 1, quadPoint_mem_simplexChartOpens 1 ⟨zero_le_one, le_rfl⟩⟩
  have hpq : p ≠ q := fun h ↦ by
    have hval := congrArg (fun x : TauCeti.WithMetric gM ↦ x.ofWithMetric.1 0) h
    norm_num [p, q, quadChartCurve] at hval
  let γ_star : ℝ → TauCeti.WithMetric gM := fun t ↦ TauCeti.WithMetric.toWithMetric gM
    ⟨quadChartCurve (clamp t), quadPoint_mem_simplexChartOpens (clamp t) (hclamp_mem t)⟩
  let γ : ℝ → TauCeti.WithMetric gM := fun t ↦ TauCeti.WithMetric.toWithMetric gM
    ⟨quadChartCurve (clamp (t ^ 2)),
      quadPoint_mem_simplexChartOpens (clamp (t ^ 2)) (hclamp_mem (t ^ 2))⟩
  have hstar_eq : Set.EqOn (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ_star)
      quadChartCurve (Set.Icc 0 1) := fun t ht ↦ by
    ext i; simp [γ_star, quadChartCurve, clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hγ_eq : Set.EqOn (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ)
      (fun t : ℝ ↦ quadChartCurve (t ^ 2)) (Set.Icc 0 1) := fun t ht ↦ by
    have ht2 : t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
    ext i; simp [γ, quadChartCurve, clamp, min_eq_right ht2.2, max_eq_right ht2.1]
  have hquad_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) quadChartCurve :=
    (EuclideanSpace.equiv (Fin (2 - 1)) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun _ ↦ contDiff_const.add (contDiff_const.mul contDiff_id))
  have hstar_smooth := hquad_smooth.contDiffOn.congr hstar_eq
  have hγ_smooth := (hquad_smooth.comp (contDiff_id.pow 2)).contDiffOn.congr hγ_eq
  have hstar0 : γ_star 0 = p := by dsimp only [γ_star, p]; congr 1; ext i; simp [clamp]
  have hstar1 : γ_star 1 = q := by dsimp only [γ_star, q]; congr 1; ext i; norm_num [clamp]
  have hγ0 : γ 0 = p := by dsimp only [γ, p]; congr 1; ext i; simp [clamp]
  have hγ1 : γ 1 = q := by dsimp only [γ, q]; congr 1; ext i; norm_num [clamp]
  have hmat_two : ∀ u v : EuclideanSpace ℝ (Fin (2 - 1)),
      TauCeti.Manifold.matrixBilinearForm (inducedChartMatrix G₁ u) v v = 2 * (v 0) ^ 2 := by
    intro u v
    rw [matrixBilinearForm_inducedChartMatrix, TauCeti.Manifold.matrixBilinearForm_apply]
    have hJ0 := toEuclideanLin_simplexJacobian_apply_lt (n := 2) v (i := 0) (by decide)
    have hJ1 : (Matrix.toEuclideanLin (simplexJacobian 2) v) (1 : Fin 2) = -v 0 := by
      rw [toEuclideanLin_simplexJacobian_apply_last (n := 2) v (i := 1) (by decide),
        Fin.sum_univ_one]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [G₁, Matrix.one_apply, hJ0, hJ1]; norm_num; ring
  have hG₁_const : inducedChartMatrix G₁ =
      fun _ ↦ (simplexJacobian 2)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * simplexJacobian 2 :=
    funext fun u ↦ inducedChartMatrix_def G₁ u
  have hΓ : ∀ (i j k : Fin (2 - 1)) (u : EuclideanSpace ℝ (Fin (2 - 1))),
      coordChristoffelSymbol (inducedChartMatrix G₁) i j k u = 0 := by
    rw [hG₁_const]; exact fun i j k u ↦ coordChristoffelSymbol_const _ i j k u
  have hstar_geo : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (2 - 1)) γ_star (Set.Icc 0 1) := by
    rw [isGeodesicCurveOn_withMetric_open_iff_coords γ_star (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨hstar_smooth.of_le (by norm_num), fun r hr k ↦ ?_⟩
    simp only [hΓ, zero_mul, Finset.sum_const_zero, add_zero]
    obtain rfl : k = 0 := Fin.ext (by omega)
    have hcoord : Set.EqOn (fun τ : ℝ ↦ (γ_star τ).ofWithMetric.1 0)
        (fun τ : ℝ ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * τ) (Set.Icc 0 1) :=
      fun τ hτ ↦ congrArg (fun w : EuclideanSpace ℝ (Fin (2 - 1)) ↦ w 0) (hstar_eq hτ)
    have hd1 : Set.EqOn
        (fun t : ℝ ↦ derivWithin (fun τ : ℝ ↦ (γ_star τ).ofWithMetric.1 0) (Set.Icc 0 1) t)
        (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc 0 1) := fun t ht ↦ by
      dsimp only; rw [derivWithin_congr hcoord (hcoord ht)]
      have hd : HasDerivAt (fun τ : ℝ ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) t := by
        simpa using ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ)
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [derivWithin_congr hd1 (hd1 hr)]
    exact (hasDerivWithinAt_const r (Set.Icc 0 1) (1 / 2 : ℝ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r hr)
  have hstar_tr : transitionRisk gM γ_star 0 1 = √2 / 2 := by
    rw [transitionRisk_eq_integral_withMetric_open γ_star zero_le_one
      (hstar_smooth.of_le (by norm_num))]
    have hint_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        √(TauCeti.Manifold.matrixBilinearForm (inducedChartMatrix G₁ (γ_star t).ofWithMetric.1)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ_star) (Set.Icc 0 1) t)
          (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ_star) (Set.Icc 0 1) t)) =
          √2 / 2 := fun t ht ↦ by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht
      have hlin : quadChartCurve =
          fun τ : ℝ ↦ quadChartCurve 0 + τ • WithLp.toLp 2 (fun _ : Fin (2 - 1) ↦ (1 / 2 : ℝ)) := by
        funext τ; ext i; simp [quadChartCurve]; ring
      have h1 : HasDerivAt quadChartCurve (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))) t := by
        rw [hlin]; simpa using ((hasDerivAt_id t).smul_const
          (WithLp.toLp 2 (fun _ : Fin (2 - 1) ↦ (1 / 2 : ℝ)))).const_add (quadChartCurve 0)
      have hd : derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ γ_star)
          (Set.Icc 0 1) t 0 = 1 / 2 := by
        rw [derivWithin_congr hstar_eq (hstar_eq ht'),
          h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht')]
      rw [hmat_two, hd, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_const, sub_zero,
      one_smul]
  have hstar_min : IsMinimizingRiskGeodesic p q γ_star := by
    rw [isMinimizingRiskGeodesic_iff_forall_le hstar_geo hstar0 hstar1]
    intro δ hδ hδ0 hδ1
    rw [hstar_tr, transitionRisk_eq_integral_withMetric_open δ zero_le_one hδ]
    let f : ℝ → ℝ := fun τ ↦ (δ τ).ofWithMetric.1 0
    have hf_C1 : ContDiffOn ℝ 1 f (Set.Icc 0 1) :=
      (EuclideanSpace.proj (0 : Fin (2 - 1)) :
        EuclideanSpace ℝ (Fin (2 - 1)) →L[ℝ] ℝ).contDiff.comp_contDiffOn hδ
    have hf_deriv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (derivWithin (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ δ) (Set.Icc 0 1) t) 0 =
          derivWithin f (Set.Icc 0 1) t := fun t ht ↦
      (((EuclideanSpace.proj (0 : Fin (2 - 1)) :
        EuclideanSpace ℝ (Fin (2 - 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
          ((hδ.differentiableOn one_ne_zero t ht).hasDerivWithinAt)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)).symm
    have hf'_cont := (hf_C1.derivWithin (uniqueDiffOn_Icc zero_lt_one) (m := 0) le_rfl).continuousOn
    have hftc : ∫ t in (0 : ℝ)..1, derivWithin f (Set.Icc 0 1) t = f 1 - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf_C1.continuousOn
        (fun t ht ↦ by
          have hnhds := mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, ht⟩
          rw [derivWithin_of_mem_nhds hnhds]
          exact ((hf_C1.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt)
        (hf'_cont.mono (by rw [Set.uIcc_of_le (zero_le_one' ℝ)])).intervalIntegrable
    rw [intervalIntegral.integral_congr fun t ht ↦ by
        rw [hmat_two, hf_deriv_eq t (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs],
      intervalIntegral.integral_const_mul]
    have h1 : f 1 - f 0 = 1 / 2 := by simp [f, hδ0, hδ1, p, q, quadChartCurve]
    have hint_le : (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..1, |derivWithin f (Set.Icc 0 1) t| :=
      (h1.symm.trans hftc.symm).trans_le (intervalIntegral.integral_mono_on zero_le_one
        (hf'_cont.mono (by rw [Set.uIcc_of_le (zero_le_one' ℝ)])).intervalIntegrable
        (hf'_cont.abs.mono (by rw [Set.uIcc_of_le (zero_le_one' ℝ)])).intervalIntegrable
        fun _ _ ↦ le_abs_self _)
    nlinarith [Real.sqrt_nonneg 2]
  have hγ_eqOn : Set.EqOn γ (γ_star ∘ fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) := fun _ _ ↦ rfl
  have hsq_mono : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) :=
    fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy 2
  have hγ_unparam := isUnparametrizedGeodesicOn_iff.mpr ⟨γ_star, fun t ↦ t ^ 2, hstar_geo,
    (contDiff_id.pow 2).contDiffOn, hsq_mono, by norm_num, by norm_num, hγ_eqOn⟩
  have hγ_tr : transitionRisk gM γ 0 1 = dist p q := by
    rw [transitionRisk_congr hγ_eqOn]
    have h := transitionRisk_comp_of_monotoneOn gM γ_star zero_le_one hsq_mono
      (differentiable_id.pow 2).differentiableOn (by norm_num; exact hstar_geo.mdifferentiableOn)
    simp only [zero_pow two_ne_zero, one_pow] at h
    exact h.trans (isMinimizingRiskGeodesic_iff.mp hstar_min).2.2.2
  have hγ_not_geo : ¬ TauCeti.Manifold.IsGeodesicCurveOn (𝓡 (2 - 1)) γ (Set.Icc 0 1) := by
    intro hgeo
    have hcoords := ((isGeodesicCurveOn_withMetric_open_iff_coords γ
      (uniqueDiffOn_Icc zero_lt_one)).mp hgeo).2 (1 / 2) (by norm_num) 0
    simp only [hΓ, zero_mul, Finset.sum_const_zero, add_zero] at hcoords
    have hcoord : Set.EqOn (fun τ : ℝ ↦ (γ τ).ofWithMetric.1 0)
        (fun τ : ℝ ↦ (1 / 4 : ℝ) + (1 / 2 : ℝ) * τ ^ 2) (Set.Icc 0 1) :=
      fun τ hτ ↦ congrArg (fun w : EuclideanSpace ℝ (Fin (2 - 1)) ↦ w 0) (hγ_eq hτ)
    have hd1 : Set.EqOn
        (fun t : ℝ ↦ derivWithin (fun τ : ℝ ↦ (γ τ).ofWithMetric.1 0) (Set.Icc 0 1) t)
        (fun t : ℝ ↦ t) (Set.Icc 0 1) := fun t ht ↦ by
      dsimp only; rw [derivWithin_congr hcoord (hcoord ht)]
      exact ((((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).const_add (1 / 4 : ℝ)).congr_deriv
        (by norm_num; ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [derivWithin_congr hd1 (hd1 (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1))] at hcoords
    have hd2 : derivWithin (fun t : ℝ ↦ t) (Set.Icc 0 1) (1 / 2) = 1 :=
      (hasDerivAt_id (1 / 2 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one (1 / 2) (by norm_num))
    linarith
  exact ⟨p, q, γ_star, γ, hpq, hstar_min, hγ_smooth, hγ0, hγ1, hγ_tr, hγ_unparam, hγ_not_geo⟩

end StrictDomination

/-! ### 4. Discretized Transition Energy & Softmax Surjectivity (§5) -/

section DiscretizedEnergyAndSoftmax

/-- Componentwise logarithm inverts `softmax` on `openSimplexWeights n`. -/
theorem softmax_log_eq {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ openSimplexWeights n) :
    softmax (WithLp.toLp 2 (fun i : Fin n ↦ Real.log (w i))) = w := by
  obtain ⟨hw_pos, hw_sum⟩ := mem_openSimplexWeights_iff.mp hw
  ext i; rw [softmax_apply]
  have hexp : ∀ j : Fin n, Real.exp ((WithLp.toLp 2 (fun k : Fin n ↦ Real.log (w k))) j) = w j :=
    fun j ↦ Real.exp_log (hw_pos j)
  simp only [hexp, hw_sum, div_one]

/-- The range of `softmax` on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) is
`openSimplexWeights n`. -/
theorem range_softmax_eq_openSimplexWeights (n : ℕ) [NeZero n] :
    Set.range (softmax (n := n)) = openSimplexWeights n := by
  ext w
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ softmax_mem_openSimplexWeights z,
    fun hw ↦ ⟨WithLp.toLp 2 (fun i ↦ Real.log (w i)), softmax_log_eq hw⟩⟩

/-- Midpoint-discretized transition energy over `K + 1` nodes:
$E_K[w] = K \sum_{k=0}^{K-1} \Delta w_k^\top\,G(\bar{w}_k)\,\Delta w_k$. -/
def discreteTransitionEnergy {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (w : Fin (K + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (K : ℝ) * ∑ k : Fin K, inner ℝ (w k.succ - w k.castSucc)
    (Matrix.toEuclideanLin (G ((2⁻¹ : ℝ) • (w k.castSucc + w k.succ))) (w k.succ - w k.castSucc))

/-- Definitional unfolding of `discreteTransitionEnergy`. -/
theorem discreteTransitionEnergy_def {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (K : ℕ)
    (w : Fin (K + 1) → EuclideanSpace ℝ (Fin n)) :
    discreteTransitionEnergy G K w = (K : ℝ) * ∑ k : Fin K, inner ℝ (w k.succ - w k.castSucc)
      (Matrix.toEuclideanLin (G ((2⁻¹ : ℝ) • (w k.castSucc + w k.succ)))
        (w k.succ - w k.castSucc)) := by rfl

/-- Nonnegativity of `discreteTransitionEnergy` when `G` is PSD on `openSimplexWeights n`. -/
theorem discreteTransitionEnergy_nonneg {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ x ∈ openSimplexWeights n, (G x).PosSemidef) (K : ℕ)
    {w : Fin (K + 1) → EuclideanSpace ℝ (Fin n)}
    (hw : ∀ k : Fin (K + 1), w k ∈ openSimplexWeights n) :
    0 ≤ discreteTransitionEnergy G K w := by
  rw [discreteTransitionEnergy_def]
  refine mul_nonneg (Nat.cast_nonneg K) (Finset.sum_nonneg fun k _ ↦ ?_)
  have hmid : (2⁻¹ : ℝ) • (w k.castSucc + w k.succ) ∈ openSimplexWeights n := by
    rw [smul_add]
    exact convex_openSimplexWeights n (hw k.castSucc) (hw k.succ)
      (by norm_num) (by norm_num) (by norm_num)
  set d := w k.succ - w k.castSucc
  have hnn := Matrix.PosSemidef.re_dotProduct_nonneg (hG _ hmid) d.ofLp
  have heq : inner ℝ d (Matrix.toEuclideanLin (G ((2⁻¹ : ℝ) • (w k.castSucc + w k.succ))) d) =
      RCLike.re (star d.ofLp ⬝ᵥ G ((2⁻¹ : ℝ) • (w k.castSucc + w k.succ)) *ᵥ d.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
  exact heq ▸ hnn

/-- Node schedule of length `K + 1` with fixed endpoints `A`, `B` and interior `softmax` nodes. -/
def softmaxSchedule {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (z : Fin (K - 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (K + 1)) : EuclideanSpace ℝ (Fin n) :=
  if hk0 : (k : ℕ) = 0 then A
  else if hkK : (k : ℕ) = K then B
  else softmax (z ⟨(k : ℕ) - 1, by omega⟩)

/-- Definitional unfolding of `softmaxSchedule`. -/
theorem softmaxSchedule_def {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (z : Fin (K - 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (K + 1)) :
    softmaxSchedule A B K z k =
      if hk0 : (k : ℕ) = 0 then A
      else if hkK : (k : ℕ) = K then B
      else softmax (z ⟨(k : ℕ) - 1, by omega⟩) := by rfl

/-- Initial node `k = 0` of `softmaxSchedule`. -/
@[simp, grind =]
theorem softmaxSchedule_zero {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (z : Fin (K - 1) → EuclideanSpace ℝ (Fin n)) : softmaxSchedule A B K z 0 = A := by
  simp [softmaxSchedule_def]

/-- Terminal node `k = Fin.last K` of `softmaxSchedule` when `0 < K`. -/
@[simp, grind =]
theorem softmaxSchedule_last {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 0 < K)
    (z : Fin (K - 1) → EuclideanSpace ℝ (Fin n)) : softmaxSchedule A B K z (Fin.last K) = B := by
  simp [softmaxSchedule_def, hK.ne']

/-- Every node of `softmaxSchedule A B K z` lies strictly inside `openSimplexWeights n`. -/
theorem softmaxSchedule_mem_openSimplexWeights {n : ℕ} [NeZero n]
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) (K : ℕ)
    (z : Fin (K - 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (K + 1)) :
    softmaxSchedule A B K z k ∈ openSimplexWeights n := by
  rw [softmaxSchedule_def]; split_ifs
  · exact hA
  · exact hB
  · exact softmax_mem_openSimplexWeights _

/-- Uniformly spaced straight-line discrete node schedule $w_k = p_0(k / K)$. -/
def directDiscreteSchedule {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (k : Fin (K + 1)) : EuclideanSpace ℝ (Fin n) := directPath A B ((k : ℝ) / (K : ℝ))

/-- Definitional unfolding of `directDiscreteSchedule`. -/
theorem directDiscreteSchedule_def {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (k : Fin (K + 1)) :
    directDiscreteSchedule A B K k = directPath A B ((k : ℝ) / (K : ℝ)) := by rfl

/-- Initial node `k = 0` of `directDiscreteSchedule`. -/
@[simp, grind =]
theorem directDiscreteSchedule_zero {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    directDiscreteSchedule A B K 0 = A := by simp [directDiscreteSchedule_def]

/-- Terminal node `k = Fin.last K` of `directDiscreteSchedule` when `0 < K`. -/
@[simp, grind =]
theorem directDiscreteSchedule_last {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 0 < K) :
    directDiscreteSchedule A B K (Fin.last K) = B := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [directDiscreteSchedule_def, div_self hK']

/-- Every node of `directDiscreteSchedule A B K` (`0 < K`) lies in `openSimplexWeights n`. -/
theorem directDiscreteSchedule_mem_openSimplexWeights {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)}
    (hA : A ∈ openSimplexWeights n) (hB : B ∈ openSimplexWeights n) {K : ℕ} (hK : 0 < K)
    (k : Fin (K + 1)) : directDiscreteSchedule A B K k ∈ openSimplexWeights n := by
  rw [directDiscreteSchedule_def]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact directPath_mem_openSimplexWeights hA hB
    ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
      (div_le_one hK_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))⟩

/-- **Warm-start feasibility of the straight-line schedule:** there exist interior `softmax`
parameters `z₀` whose `softmaxSchedule` equals `directDiscreteSchedule A B K`. -/
theorem exists_softmaxSchedule_eq_directDiscreteSchedule {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) {K : ℕ} (hK : 0 < K) :
    ∃ z₀ : Fin (K - 1) → EuclideanSpace ℝ (Fin n),
      softmaxSchedule A B K z₀ = directDiscreteSchedule A B K := by
  refine ⟨fun j ↦ WithLp.toLp 2 fun i ↦
    Real.log (directDiscreteSchedule A B K ⟨(j : ℕ) + 1, by omega⟩ i), funext fun k ↦ ?_⟩
  rw [softmaxSchedule_def]; split_ifs with hk0 hkK
  · obtain rfl : k = 0 := Fin.ext hk0; exact (directDiscreteSchedule_zero A B K).symm
  · obtain rfl : k = Fin.last K := Fin.ext hkK; exact (directDiscreteSchedule_last A B hK).symm
  · have hidx : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (K + 1)) = k := by ext; dsimp only; omega
    simpa only [hidx] using
      softmax_log_eq (directDiscreteSchedule_mem_openSimplexWeights hA hB hK k)

/-- **Discrete Proposition 2 guarantee (§5):** the infimum of `discreteTransitionEnergy` over
`softmaxSchedule` is bounded below by `0` and at most that of `directDiscreteSchedule`. -/
theorem ciInf_discreteTransitionEnergy_softmaxSchedule_le_direct {n : ℕ} [NeZero n]
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ x ∈ openSimplexWeights n, (G x).PosSemidef)
    {A B : EuclideanSpace ℝ (Fin n)} (hA : A ∈ openSimplexWeights n)
    (hB : B ∈ openSimplexWeights n) {K : ℕ} (hK : 0 < K) :
    BddBelow (Set.range fun z : Fin (K - 1) → EuclideanSpace ℝ (Fin n) ↦
      discreteTransitionEnergy G K (softmaxSchedule A B K z)) ∧
    (0 ≤ ⨅ z : Fin (K - 1) → EuclideanSpace ℝ (Fin n),
      discreteTransitionEnergy G K (softmaxSchedule A B K z)) ∧
    (⨅ z : Fin (K - 1) → EuclideanSpace ℝ (Fin n),
      discreteTransitionEnergy G K (softmaxSchedule A B K z)) ≤
      discreteTransitionEnergy G K (directDiscreteSchedule A B K) := by
  have hnn : ∀ z : Fin (K - 1) → EuclideanSpace ℝ (Fin n),
      0 ≤ discreteTransitionEnergy G K (softmaxSchedule A B K z) :=
    fun z ↦ discreteTransitionEnergy_nonneg hG K (softmaxSchedule_mem_openSimplexWeights hA hB K z)
  have hbdd : BddBelow (Set.range fun z : Fin (K - 1) → EuclideanSpace ℝ (Fin n) ↦
      discreteTransitionEnergy G K (softmaxSchedule A B K z)) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact hnn z⟩
  obtain ⟨z₀, hz₀⟩ := exists_softmaxSchedule_eq_directDiscreteSchedule hA hB hK
  exact ⟨hbdd, le_ciInf hnn, hz₀ ▸ ciInf_le hbdd z₀⟩

/-- Under a constant ambient matrix `fun _ ↦ Sigma` and `0 < K`, `discreteTransitionEnergy` of
`directDiscreteSchedule A B K` equals $(B - A)^\top \Sigma (B - A)$. -/
theorem discreteTransitionEnergy_const_directDiscreteSchedule {n : ℕ}
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (A B : EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 0 < K) :
    discreteTransitionEnergy (fun _ ↦ Sigma) K (directDiscreteSchedule A B K) =
      inner ℝ (B - A) (Matrix.toEuclideanLin Sigma (B - A)) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hstep : ∀ k : Fin K,
      directDiscreteSchedule A B K k.succ - directDiscreteSchedule A B K k.castSucc =
        (K : ℝ)⁻¹ • (B - A) := fun k ↦ by
    ext i
    simp only [directDiscreteSchedule_def, directPath_def, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    field_simp [hK']; ring
  rw [discreteTransitionEnergy_def]
  simp only [hstep, map_smul, inner_smul_left, inner_smul_right, conj_trivial, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK']

end DiscretizedEnergyAndSoftmax

end Papers.arxiv_2609_22459

end
end
