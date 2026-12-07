module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2604_22055.Defs
public import Papers.arxiv_2604_22055.TubularGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Synthetic Disconnected Manifold Examples (`arXiv:2604.22055v1`)

Formalizes the synthetic disconnected implicit manifold examples from Section 3.3 and Section
5.1 of `arXiv:2604.22055v1`:

1. **Section 3.3 (`twoPoint*`)**: The one-dimensional constraint `ξ(q) = q² - 1` on `ℝ¹`, whose
   implicit manifold `M = {-1, 1}` is nonempty, compact, disconnected, exterior-coercive, and
   satisfies `ConstraintAssumptions` and `AmbientHessianAssumptions`.
2. **Section 5.1 (`c1*`)**: The four-ellipse synthetic benchmark in `ℝ²` with exact experimental
   centers `[(2, 0), (-2, 0), (0, 2), (0, -2)]` and semi-axes `a = [8/5, 4/5, 6/5, 3/5]`,
   `b = [3/5, 7/5, 9/10, 13/10]`, proving decomposition into four nonempty compact connected
   pairwise-disjoint ellipse components, `ConstraintAssumptions`, `AmbientHessianAssumptions`,
   exterior coercivity off every tubular neighborhood, global tubular coordinates, and a smooth
   coercive potential `c1Potential` vanishing on `M` so `targetMeasure c1Potential c1Constraint`
   is the uniform Hausdorff surface probability measure on `M` while `PotentialAssumptions` holds.

## Main declarations

- `Papers.arxiv_2604_22055.twoPointConstraint`,
  `Papers.arxiv_2604_22055.twoPoint_mem_implicitManifold_iff`,
  `Papers.arxiv_2604_22055.twoPoint_constraintAssumptions`,
  `Papers.arxiv_2604_22055.twoPoint_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.twoPoint_isCompact_implicitManifold`,
  `Papers.arxiv_2604_22055.twoPoint_not_isPreconnected_implicitManifold`,
  `Papers.arxiv_2604_22055.twoPoint_exterior_coercive`.
- `Papers.arxiv_2604_22055.c1EllipseFactor`, `Papers.arxiv_2604_22055.c1Centers`,
  `Papers.arxiv_2604_22055.c1SemiA`, `Papers.arxiv_2604_22055.c1SemiB`,
  `Papers.arxiv_2604_22055.c1EllipseComponent`, `Papers.arxiv_2604_22055.c1Constraint`,
  `Papers.arxiv_2604_22055.c1Potential`.
- `Papers.arxiv_2604_22055.c1_implicitManifold_eq_iUnion`,
  `Papers.arxiv_2604_22055.c1_ellipseComponent_isConnected`,
  `Papers.arxiv_2604_22055.c1_pairwise_disjoint_components`,
  `Papers.arxiv_2604_22055.c1_constraintAssumptions`,
  `Papers.arxiv_2604_22055.c1_ambientHessianAssumptions`,
  `Papers.arxiv_2604_22055.c1_exterior_coercive`,
  `Papers.arxiv_2604_22055.c1_potentialAssumptions`,
  `Papers.arxiv_2604_22055.c1_targetMeasure_eq_uniform`,
  `Papers.arxiv_2604_22055.c1_isProbabilityMeasure_targetMeasure`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Sections 3.3 and 5.1 (Case Study C1).

## Formalization Notes

None in these synthetic examples; `c1Potential` supplies a `C^∞` ambient coercive extension of `0`
off `closedBall 0 4 ⊇ M` so `PotentialAssumptions` holds on `ℝ²` while inducing the exact uniform
surface probability measure on `M`.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Real

section PrivateHelpers

private lemma eucl1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma eucl2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

@[simp]
private lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := by
  simp [vec2]

@[simp]
private lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := by
  simp [vec2]

private lemma eucl2_eq_of_coords {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma normalGrad_fin1_norm_sq {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : DifferentiableAt ℝ ξ q)
    (v : EuclideanSpace ℝ (Fin 1)) :
    ‖normalGrad ξ q v‖ ^ 2 = ‖gradient (coordConstraint ξ 0) q‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [normalGrad_apply_eq_sum hξ v, Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, eucl1_norm_sq]
  ring

private lemma hessian_bound_of_isCompact {n m : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hM_ne : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ implicitManifold ξ, ∀ i : Fin m,
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) q‖ ≤ C := by
  have hξ2 : ContDiff ℝ 2 ξ := hsmooth.of_le (by simp)
  have hcont : ∀ i : Fin m, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ := fun i ↦ by
    have hc_eq : coordConstraint ξ i = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ξ :=
      funext fun x ↦ coordConstraint_apply ξ i x
    have hc2 : ContDiff ℝ 2 (coordConstraint ξ i) := by
      rw [hc_eq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hξ2
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hgrad_c1 : ContDiff ℝ 1 (gradient (coordConstraint ξ i)) :=
      L.contDiff.comp (hc2.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num))
    exact (hgrad_c1.continuous_fderiv one_ne_zero).norm
  have hbdd : ∀ i : Fin m, ∃ Cᵢ : ℝ, ∀ q ∈ implicitManifold ξ,
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) q‖ ≤ Cᵢ := fun i ↦ by
    obtain ⟨qᵢ, _, hqᵢ⟩ := hM_comp.exists_isMaxOn hM_ne (hcont i).continuousOn
    exact ⟨‖fderiv ℝ (gradient (coordConstraint ξ i)) qᵢ‖, fun q hq ↦ hqᵢ hq⟩
  choose C_fn hC_fn using hbdd
  let C : ℝ := 1 + ∑ i : Fin m, max (C_fn i) 0
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin m, max (C_fn i) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right _ 0
    linarith
  refine ⟨C, hC, fun q hq i ↦ ?_⟩
  have hle_sum : max (C_fn i) 0 ≤ ∑ j : Fin m, max (C_fn j) 0 :=
    Finset.single_le_sum (fun j _ ↦ le_max_right (C_fn j) 0) (Finset.mem_univ i)
  linarith [hC_fn i q hq, le_max_left (C_fn i) 0]

private lemma constraintAssumptions_fin1_of_isCompact {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)}
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hM_ne : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ))
    (hgrad_ne : ∀ q ∈ implicitManifold ξ, fderiv ℝ (coordConstraint ξ 0) q ≠ 0) :
    ConstraintAssumptions ξ := by
  have hc_eq : coordConstraint ξ 0 = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ ξ :=
    funext fun x ↦ coordConstraint_apply ξ 0 x
  have hc_smooth : ContDiff ℝ (⊤ : ℕ∞) (coordConstraint ξ 0) := by
    rw [hc_eq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp hsmooth
  have hgrad_cont : Continuous fun q : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient (coordConstraint ξ 0) q‖ ^ 2 := by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
    have hg_cont : Continuous (gradient (coordConstraint ξ 0)) :=
      L.continuous.comp (hc_smooth.continuous_fderiv (by simp))
    exact hg_cont.norm.pow 2
  obtain ⟨q₀, hq₀, hmin⟩ := hM_comp.exists_isMinOn hM_ne hgrad_cont.continuousOn
  have hg₀_ne : gradient (coordConstraint ξ 0) q₀ ≠ 0 := by
    intro h0
    apply hgrad_ne q₀ hq₀
    ext w
    rw [zero_apply, ← inner_gradient_left, h0, inner_zero_left]
  have hc_pos : 0 < ‖gradient (coordConstraint ξ 0) q₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hg₀_ne)
  refine ⟨hsmooth, ⟨‖gradient (coordConstraint ξ 0) q₀‖ ^ 2, hc_pos, fun q hq v ↦ ?_⟩,
    hessian_bound_of_isCompact hsmooth hM_ne hM_comp⟩
  rw [normalGrad_fin1_norm_sq (hsmooth.differentiable (by simp) q) v]
  exact mul_le_mul_of_nonneg_right (hmin hq) (sq_nonneg ‖v‖)

private lemma exterior_coercive_of_large_norm {n m : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hcont : Continuous ξ) {R c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlarge : ∀ x : EuclideanSpace ℝ (Fin n), R < ‖x‖ → c₀ ≤ ‖ξ x‖ ^ 2) :
    ∀ r > 0, ∃ α > 0, ∀ x ∉ tubularDomain (implicitManifold ξ) r, α ≤ ‖ξ x‖ ^ 2 := by
  intro r hr
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall 0 R ∩ (tubularDomain (implicitManifold ξ) r)ᶜ
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right (isOpen_tubularDomain _ _).isClosed_compl
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨c₀, hc₀, fun x hx ↦ hlarge x ?_⟩
    by_contra hle
    push Not at hle
    have hxK : x ∈ K := ⟨by rwa [mem_closedBall, dist_zero_right], hx⟩
    rw [hK_emp] at hxK
    exact hxK
  · have hfn_cont : Continuous (fun x ↦ ‖ξ x‖ ^ 2) := hcont.norm.pow 2
    obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hfn_cont.continuousOn
    have hx₀_ne : ξ x₀ ≠ 0 := by
      intro h0
      have hx₀M : x₀ ∈ implicitManifold ξ := mem_implicitManifold_iff.mpr h0
      have hx₀_tube : x₀ ∈ tubularDomain (implicitManifold ξ) r := by
        rw [mem_tubularDomain_iff, infDist_zero_of_mem hx₀M]
        exact hr
      exact hx₀.2 hx₀_tube
    have hm_pos : 0 < ‖ξ x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne)
    refine ⟨min c₀ (‖ξ x₀‖ ^ 2), lt_min hc₀ hm_pos, fun x hx ↦ ?_⟩
    rcases lt_or_ge R ‖x‖ with hgt | hle
    · exact (min_le_left _ _).trans (hlarge x hgt)
    · have hxK : x ∈ K := ⟨by rwa [mem_closedBall, dist_zero_right], hx⟩
      exact (min_le_right _ _).trans (hmin hxK)

private lemma surfaceMeasure_open_inter_pos {n m : ℕ} (hmn : m ≤ n)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hq₀M : q₀ ∈ implicitManifold ξ) (hq₀O : q₀ ∈ O) :
    0 < surfaceMeasure n m (implicitManifold ξ) O := by
  obtain ⟨e, hq₀_src, he_smooth, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq₀M
  let K₀ := cotangentSpace ξ q₀
  have hfinK : Module.finrank ℝ K₀ = n - m := by
    have hker : K₀ = (fderiv ℝ ξ q₀).ker := cotangentSpace_eq_ker ξ q₀
    rw [hker]
    have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ξ q₀).toLinearMap
    have hrng : (fderiv ℝ ξ q₀).toLinearMap.range = ⊤ := range_fderiv_eq_top_of_mem hξ hq₀M
    rw [hrng, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
    omega
  obtain ⟨L₀, t, ht_nhds, hL₀⟩ :=
    ((he_smooth q₀ hq₀_src).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_lipschitzOnWith
  let L : ℝ≥0 := L₀ + 1
  have hLip : LipschitzOnWith L e t := hL₀.weaken (le_add_of_nonneg_right zero_le_one)
  let u₀ : K₀ := ⟨e q₀, (hslice.mem_iff hq₀_src).mp hq₀M⟩
  let γ : K₀ → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u : EuclideanSpace ℝ (Fin n))
  have hγ_cont : ContinuousAt γ u₀ :=
    ContinuousAt.comp (f := Subtype.val)
      (he_symm (e q₀) (e.map_source hq₀_src)).continuousAt continuous_subtype_val.continuousAt
  have hγu₀ : γ u₀ = q₀ := e.left_inv hq₀_src
  have hq₀_nhds : (O ∩ e.source) ∩ t ∈ 𝓝 q₀ :=
    Filter.inter_mem ((hO.inter e.open_source).mem_nhds ⟨hq₀O, hq₀_src⟩) ht_nhds
  have hu₀_tgt : ∀ᶠ u : K₀ in 𝓝 u₀, (u : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (e.map_source hq₀_src))
  have hu₀_nhds : ∀ᶠ u : K₀ in 𝓝 u₀,
      (u : EuclideanSpace ℝ (Fin n)) ∈ e.target ∧ γ u ∈ (O ∩ e.source) ∩ t :=
    hu₀_tgt.and (hγ_cont.preimage_mem_nhds (hγu₀.symm ▸ hq₀_nhds))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu₀_nhds
  let S : Set (EuclideanSpace ℝ (Fin n)) := γ '' ball u₀ r
  have hS_sub_MO : S ⊆ O ∩ implicitManifold ξ := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_tgt, ⟨huO, hu_src⟩, _⟩ := hball hu
    refine ⟨huO, (hslice.mem_iff hu_src).mpr ?_⟩
    change e (e.symm (u : EuclideanSpace ℝ (Fin n))) ∈ (K₀ : Set _)
    rw [e.right_inv hu_tgt]
    exact u.2
  have hS_sub_t : S ⊆ t := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hball hu).2.2
  have heS : e '' S = (Subtype.val : K₀ → EuclideanSpace ℝ (Fin n)) '' ball u₀ r := by
    ext y
    simp only [S, mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (e.right_inv (hball hu).1).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨γ u, ⟨u, hu, rfl⟩, e.right_inv (hball hu).1⟩
  have hvol_pos : 0 < μHE[n - m] (e '' S) := by
    rw [heS, isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hfinK,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact Metric.measure_ball_pos volume u₀ hr
  have hle : μHE[n - m] (e '' S) ≤ (L : ℝ≥0∞) ^ (n - m) * μHE[n - m] S :=
    (hLip.mono hS_sub_t).euclideanHausdorffMeasure_image_le (n - m)
  have hS_pos : 0 < μHE[n - m] S := by
    by_contra h0
    have hS0 : μHE[n - m] S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [hS0, mul_zero] at hle
    exact (hvol_pos.trans_le hle).false
  rw [surfaceMeasure_def, Measure.restrict_apply hO.measurableSet]
  exact hS_pos.trans_le (measure_mono hS_sub_MO)

private lemma surfaceMeasure_lt_top_of_isCompact {n m : ℕ} (hmn : m ≤ n)
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM_comp : IsCompact (implicitManifold ξ)) :
    surfaceMeasure n m (implicitManifold ξ) univ < ⊤ := by
  let M := implicitManifold ξ
  have hlocal : ∀ q ∈ M, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ q ∈ U ∧ μHE[n - m] (M ∩ U) < ⊤ := by
    intro q hq
    obtain ⟨e, hq_src, _, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq
    let K := cotangentSpace ξ q
    have hfinK : Module.finrank ℝ K = n - m := by
      have hker : K = (fderiv ℝ ξ q).ker := cotangentSpace_eq_ker ξ q
      rw [hker]
      have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ ξ q).toLinearMap
      have hrng : (fderiv ℝ ξ q).toLinearMap.range = ⊤ := range_fderiv_eq_top_of_mem hξ hq
      rw [hrng, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
      omega
    obtain ⟨L₀, t, ht_nhds, hL₀⟩ := ((he_symm (e q) (e.map_source hq_src)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_lipschitzOnWith
    have ht_ball : e.target ∩ t ∈ 𝓝 (e q) :=
      Filter.inter_mem (e.open_target.mem_nhds (e.map_source hq_src)) ht_nhds
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht_ball
    let U : Set (EuclideanSpace ℝ (Fin n)) := e.source ∩ (fun z ↦ e z) ⁻¹' ball (e q) r
    have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    have hqU : q ∈ U := ⟨hq_src, Set.mem_preimage.mpr (mem_ball_self hr)⟩
    let u₀ : K := ⟨e q, (hslice.mem_iff hq_src).mp hq⟩
    let B : Set (EuclideanSpace ℝ (Fin n)) :=
      (Subtype.val : K → EuclideanSpace ℝ (Fin n)) '' ball u₀ r
    have hB_sub_t : B ⊆ t := by
      rintro _ ⟨u, hu, rfl⟩
      have hd : dist (u : EuclideanSpace ℝ (Fin n)) (e q) < r := mem_ball.mp hu
      exact (hball (mem_ball.mpr hd)).2
    have hMU_sub : M ∩ U ⊆ e.symm '' B := by
      rintro x ⟨hxM, hx_src, hx_ball⟩
      have hxK : e x ∈ (K : Set _) := (hslice.mem_iff hx_src).mp hxM
      let u : K := ⟨e x, hxK⟩
      have hu_ball : u ∈ ball u₀ r := mem_ball.mp hx_ball
      exact ⟨e x, ⟨u, hu_ball, rfl⟩, e.left_inv hx_src⟩
    have hB_fin : μHE[n - m] B < ⊤ := by
      rw [isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hfinK,
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact measure_ball_lt_top
    have himg_fin : μHE[n - m] (e.symm '' B) < ⊤ := by
      calc μHE[n - m] (e.symm '' B)
        _ ≤ (L₀ : ℝ≥0∞) ^ (n - m) * μHE[n - m] B :=
            (hL₀.mono hB_sub_t).euclideanHausdorffMeasure_image_le (n - m)
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hB_fin
    exact ⟨U, hU_open, hqU, (measure_mono hMU_sub).trans_lt himg_fin⟩
  choose U hU_open hqU hMU_fin using hlocal
  obtain ⟨s, hs_cov⟩ := hM_comp.elim_finite_subcover (fun q : M ↦ U q.1 q.2)
    (fun q ↦ hU_open q.1 q.2) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hqU x hx⟩)
  rw [surfaceMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hcov : M ⊆ ⋃ i ∈ s, (M ∩ U i.1 i.2) := by
    intro x hx
    obtain ⟨i, hi_s, hi_U⟩ := mem_iUnion₂.mp (hs_cov hx)
    exact mem_iUnion₂.mpr ⟨i, hi_s, hx, hi_U⟩
  calc μHE[n - m] M
    _ ≤ μHE[n - m] (⋃ i ∈ s, (M ∩ U i.1 i.2)) := measure_mono hcov
    _ ≤ ∑ i ∈ s, μHE[n - m] (M ∩ U i.1 i.2) := measure_biUnion_finset_le s _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ ↦ hMU_fin i.1 i.2

end PrivateHelpers

section TwoPointManifold

/-- Disconnected one-dimensional quadratic constraint `ξ(q) = q² - 1` on `ℝ¹`. -/
noncomputable def twoPointConstraint (q : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (q 0 ^ 2 - 1) • EuclideanSpace.single 0 1

lemma twoPointConstraint_def (q : EuclideanSpace ℝ (Fin 1)) :
    twoPointConstraint q = (q 0 ^ 2 - 1) • EuclideanSpace.single 0 1 := by
  rfl

@[simp]
lemma twoPointConstraint_apply_zero (q : EuclideanSpace ℝ (Fin 1)) :
    twoPointConstraint q 0 = q 0 ^ 2 - 1 := by
  simp [twoPointConstraint_def]

/-- Membership in `implicitManifold twoPointConstraint` holds iff `q 0 = 1` or `q 0 = -1`. -/
theorem twoPoint_mem_implicitManifold_iff {q : EuclideanSpace ℝ (Fin 1)} :
    q ∈ implicitManifold twoPointConstraint ↔ q 0 = 1 ∨ q 0 = -1 := by
  rw [mem_implicitManifold_iff]
  constructor
  · intro h
    have h0 : twoPointConstraint q 0 = 0 := by rw [h]; simp
    rw [twoPointConstraint_apply_zero, sub_eq_zero] at h0
    exact sq_eq_one_iff.mp h0
  · intro h
    ext i
    fin_cases i
    change twoPointConstraint q 0 = 0
    rw [twoPointConstraint_apply_zero]
    rcases h with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num

/-- The zero level set of `twoPointConstraint` consists of the two points `{+1, -1}` in `ℝ¹`. -/
theorem twoPoint_implicitManifold_eq :
    implicitManifold twoPointConstraint =
      {EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (-1 : ℝ)} := by
  ext q
  rw [twoPoint_mem_implicitManifold_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; ext i; fin_cases i; simpa using h
    · right; ext i; fin_cases i; simpa using h
  · rintro (rfl | rfl) <;> simp

/-- The two-point implicit manifold is nonempty. -/
theorem twoPoint_nonempty_implicitManifold :
    (implicitManifold twoPointConstraint).Nonempty :=
  ⟨EuclideanSpace.single 0 1, twoPoint_mem_implicitManifold_iff.mpr (Or.inl (by simp))⟩

/-- The two-point implicit manifold is compact. -/
theorem twoPoint_isCompact_implicitManifold :
    IsCompact (implicitManifold twoPointConstraint) := by
  rw [twoPoint_implicitManifold_eq]
  exact isCompact_singleton.insert _

/-- The two-point implicit manifold `{+1, -1}` is not preconnected. -/
theorem twoPoint_not_isPreconnected_implicitManifold :
    ¬ IsPreconnected (implicitManifold twoPointConstraint) := by
  intro hconn
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {q | 0 < q 0}
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {q | q 0 < 0}
  have hU : IsOpen U :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hV : IsOpen V :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
  have hcov : implicitManifold twoPointConstraint ⊆ U ∪ V := by
    intro q hq
    rcases twoPoint_mem_implicitManifold_iff.mp hq with h1 | hm1
    · left; change 0 < q 0; linarith
    · right; change q 0 < 0; linarith
  have hMU : (implicitManifold twoPointConstraint ∩ U).Nonempty :=
    ⟨EuclideanSpace.single 0 1, twoPoint_mem_implicitManifold_iff.mpr (Or.inl (by simp)),
      by change (0 : ℝ) < (EuclideanSpace.single 0 (1 : ℝ)) 0; simp⟩
  have hMV : (implicitManifold twoPointConstraint ∩ V).Nonempty :=
    ⟨EuclideanSpace.single 0 (-1), twoPoint_mem_implicitManifold_iff.mpr (Or.inr (by simp)),
      by change (EuclideanSpace.single 0 (-1 : ℝ)) 0 < 0; simp⟩
  obtain ⟨q, _, hqU, hqV⟩ := hconn U V hU hV hcov hMU hMV
  change 0 < q 0 at hqU
  change q 0 < 0 at hqV
  linarith

/-- Regularity and uniform Gram lower bound for `twoPointConstraint`. -/
theorem twoPoint_constraintAssumptions : ConstraintAssumptions twoPointConstraint := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) twoPointConstraint := by
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0 ^ 2 - 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 2).sub contDiff_const
    exact hp.smul contDiff_const
  refine constraintAssumptions_fin1_of_isCompact hsmooth twoPoint_nonempty_implicitManifold
    twoPoint_isCompact_implicitManifold fun q hq h0 ↦ ?_
  have hc : coordConstraint twoPointConstraint 0 =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2 - 1 :=
    funext fun x ↦ (coordConstraint_apply twoPointConstraint 0 x).trans
      (twoPointConstraint_apply_zero x)
  have hfd : HasFDerivAt (coordConstraint twoPointConstraint 0)
      ((2 * q 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) q := by
    rw [hc]
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := q)
    have hsq := (hasDerivAt_pow 2 (q 0)).comp_hasFDerivAt q hproj
    simpa [Nat.cast_ofNat] using hsq.sub_const (1 : ℝ)
  have heval : fderiv ℝ (coordConstraint twoPointConstraint 0) q
      (EuclideanSpace.single 0 1) = 2 * q 0 := by
    rw [hfd.fderiv]
    simp
  rw [h0, zero_apply] at heval
  rcases twoPoint_mem_implicitManifold_iff.mp hq with h1 | hm1 <;> linarith

/-- Uniform ambient Hessian bound on a tubular neighborhood of `twoPointConstraint`. -/
theorem twoPoint_ambientHessianAssumptions : AmbientHessianAssumptions twoPointConstraint :=
  ambientHessianAssumptions_of_isCompact twoPoint_constraintAssumptions
    twoPoint_nonempty_implicitManifold twoPoint_isCompact_implicitManifold

/-- Exterior coercivity of `twoPointConstraint` outside every `r`-tubular neighborhood (`r > 0`). -/
theorem twoPoint_exterior_coercive :
    ∀ r > 0, ∃ α > 0,
      ∀ x ∉ tubularDomain (implicitManifold twoPointConstraint) r,
        α ≤ ‖twoPointConstraint x‖ ^ 2 := by
  refine exterior_coercive_of_large_norm twoPoint_constraintAssumptions.smooth.continuous
    (R := 2) (c₀ := 1) one_pos fun x hx ↦ ?_
  have hx2 : 4 < x 0 ^ 2 := by
    have hsq : 2 ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg x]) hx
    rw [eucl1_norm_sq] at hsq
    linarith
  rw [eucl1_norm_sq, twoPointConstraint_apply_zero]
  nlinarith

end TwoPointManifold

section FourEllipsesC1

/-- Scalar ellipse defining factor `(q₀ - c₀)² / a² + (q₁ - c₁)² / b² - 1` on `ℝ²`. -/
noncomputable def c1EllipseFactor (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 0 - c 0) ^ 2 / a ^ 2 + (q 1 - c 1) ^ 2 / b ^ 2 - 1

lemma c1EllipseFactor_def (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    c1EllipseFactor c a b q = (q 0 - c 0) ^ 2 / a ^ 2 + (q 1 - c 1) ^ 2 / b ^ 2 - 1 := by
  rfl

/-- Centers `[(2, 0), (-2, 0), (0, 2), (0, -2)]` of the four disjoint ellipses in `ℝ²`. -/
noncomputable def c1Centers : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (2 : ℝ) • EuclideanSpace.single 0 1
  | 1 => (-2 : ℝ) • EuclideanSpace.single 0 1
  | 2 => (2 : ℝ) • EuclideanSpace.single 1 1
  | 3 => (-2 : ℝ) • EuclideanSpace.single 1 1

lemma c1Centers_def (k : Fin 4) :
    c1Centers k = match k with
      | 0 => (2 : ℝ) • EuclideanSpace.single 0 1
      | 1 => (-2 : ℝ) • EuclideanSpace.single 0 1
      | 2 => (2 : ℝ) • EuclideanSpace.single 1 1
      | 3 => (-2 : ℝ) • EuclideanSpace.single 1 1 := by
  rfl

/-- Horizontal semi-axes `a = (8/5, 4/5, 6/5, 3/5)` of the four disjoint ellipses. -/
noncomputable def c1SemiA : Fin 4 → ℝ :=
  ![8 / 5, 4 / 5, 6 / 5, 3 / 5]

lemma c1SemiA_def : c1SemiA = ![8 / 5, 4 / 5, 6 / 5, 3 / 5] := by
  rfl

/-- Vertical semi-axes `b = (3/5, 7/5, 9/10, 13/10)` of the four disjoint ellipses. -/
noncomputable def c1SemiB : Fin 4 → ℝ :=
  ![3 / 5, 7 / 5, 9 / 10, 13 / 10]

lemma c1SemiB_def : c1SemiB = ![3 / 5, 7 / 5, 9 / 10, 13 / 10] := by
  rfl

private lemma c1Factor_0 (q : EuclideanSpace ℝ (Fin 2)) :
    c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) q =
      (q 0 - 2) ^ 2 / (8 / 5) ^ 2 + q 1 ^ 2 / (3 / 5) ^ 2 - 1 := by
  have hc0 : c1Centers 0 0 = 2 := by simp [c1Centers]
  have hc1 : c1Centers 0 1 = 0 := by simp [c1Centers]
  rw [c1EllipseFactor_def, hc0, hc1, sub_zero]
  rfl

private lemma c1Factor_1 (q : EuclideanSpace ℝ (Fin 2)) :
    c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) q =
      (q 0 + 2) ^ 2 / (4 / 5) ^ 2 + q 1 ^ 2 / (7 / 5) ^ 2 - 1 := by
  have hc0 : c1Centers 1 0 = -2 := by simp [c1Centers]
  have hc1 : c1Centers 1 1 = 0 := by simp [c1Centers]
  rw [c1EllipseFactor_def, hc0, hc1, sub_neg_eq_add, sub_zero]
  rfl

private lemma c1Factor_2 (q : EuclideanSpace ℝ (Fin 2)) :
    c1EllipseFactor (c1Centers 2) (c1SemiA 2) (c1SemiB 2) q =
      q 0 ^ 2 / (6 / 5) ^ 2 + (q 1 - 2) ^ 2 / (9 / 10) ^ 2 - 1 := by
  have hc0 : c1Centers 2 0 = 0 := by simp [c1Centers]
  have hc1 : c1Centers 2 1 = 2 := by simp [c1Centers]
  rw [c1EllipseFactor_def, hc0, hc1, sub_zero]
  rfl

private lemma c1Factor_3 (q : EuclideanSpace ℝ (Fin 2)) :
    c1EllipseFactor (c1Centers 3) (c1SemiA 3) (c1SemiB 3) q =
      q 0 ^ 2 / (3 / 5) ^ 2 + (q 1 + 2) ^ 2 / (13 / 10) ^ 2 - 1 := by
  have hc0 : c1Centers 3 0 = 0 := by simp [c1Centers]
  have hc1 : c1Centers 3 1 = -2 := by simp [c1Centers]
  rw [c1EllipseFactor_def, hc0, hc1, sub_zero, sub_neg_eq_add]
  rfl

lemma c1_semiA_pos (k : Fin 4) : 0 < c1SemiA k := by
  rw [c1SemiA_def]
  fin_cases k <;> norm_num

lemma c1_semiB_pos (k : Fin 4) : 0 < c1SemiB k := by
  rw [c1SemiB_def]
  fin_cases k <;> norm_num

/-- The `k`-th ellipse component `M_k = {q ∈ ℝ² | c1EllipseFactor (c1Centers k) a_k b_k q = 0}`. -/
def c1EllipseComponent (k : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q = 0}

lemma c1EllipseComponent_def (k : Fin 4) :
    c1EllipseComponent k =
      {q | c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q = 0} := by
  rfl

@[simp]
lemma mem_c1EllipseComponent_iff {k : Fin 4} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ c1EllipseComponent k ↔
      c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q = 0 := by
  rfl

/-- Product constraint `ξ(q) = ∏_{k=1}^4 f_k(q)` in `ℝ¹` defining the four-ellipse manifold. -/
noncomputable def c1Constraint (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  (∏ k : Fin 4, c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q) •
    EuclideanSpace.single 0 1

lemma c1Constraint_def (q : EuclideanSpace ℝ (Fin 2)) :
    c1Constraint q =
      (∏ k : Fin 4, c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q) •
        EuclideanSpace.single 0 1 := by
  rfl

@[simp]
lemma c1Constraint_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    c1Constraint q 0 =
      ∏ k : Fin 4, c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q := by
  simp [c1Constraint_def]

/-- The zero level set of `c1Constraint` is the union of the four ellipse components. -/
theorem c1_implicitManifold_eq_iUnion :
    implicitManifold c1Constraint = ⋃ k : Fin 4, c1EllipseComponent k := by
  ext q
  simp only [mem_implicitManifold_iff, mem_iUnion, mem_c1EllipseComponent_iff]
  constructor
  · intro h
    have h0 : c1Constraint q 0 = 0 := by rw [h]; simp
    rw [c1Constraint_apply_zero, Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, _, hk⟩ := h0
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    ext i
    fin_cases i
    change c1Constraint q 0 = 0
    rw [c1Constraint_apply_zero]
    exact Finset.prod_eq_zero (f := fun j ↦
      c1EllipseFactor (c1Centers j) (c1SemiA j) (c1SemiB j) q) (Finset.mem_univ k) hk

private noncomputable def ellipseParam (c : EuclideanSpace ℝ (Fin 2)) (a b θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (c 0 + a * Real.cos θ) (c 1 + b * Real.sin θ)

private lemma range_ellipseParam_eq {c : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Set.range (ellipseParam c a b) = {q | c1EllipseFactor c a b q = 0} := by
  ext q
  constructor
  · rintro ⟨θ, rfl⟩
    change c1EllipseFactor c a b (ellipseParam c a b θ) = 0
    rw [c1EllipseFactor_def]
    simp only [ellipseParam, vec2_zero, vec2_one, add_sub_cancel_left]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    calc (a * Real.cos θ) ^ 2 / a ^ 2 + (b * Real.sin θ) ^ 2 / b ^ 2 - 1
      _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 - 1 := by
          field_simp [ha2, hb2]
      _ = 0 := by rw [Real.cos_sq_add_sin_sq, sub_self]
  · intro hq
    change c1EllipseFactor c a b q = 0 at hq
    rw [c1EllipseFactor_def] at hq
    set u := (q 0 - c 0) / a
    set v := (q 1 - c 1) / b
    have huv : u ^ 2 + v ^ 2 = 1 := by
      have heq : u ^ 2 + v ^ 2 - 1 =
          (q 0 - c 0) ^ 2 / a ^ 2 + (q 1 - c 1) ^ 2 / b ^ 2 - 1 := by
        simp only [u, v, div_pow]
      linarith
    have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u + 1)]
    have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg (u - 1)]
    let θ₀ := Real.arccos u
    have hcos₀ : Real.cos θ₀ = u := Real.cos_arccos hu1 hu2
    have hsin₀ : Real.sin θ₀ = |v| := by
      rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 v with hv | hv
    · refine ⟨θ₀, eucl2_eq_of_coords ?_ ?_⟩
      · simp only [ellipseParam, vec2_zero, hcos₀, u]
        field_simp [ha.ne']
        ring
      · simp only [ellipseParam, vec2_one, hsin₀, abs_of_nonneg hv, v]
        field_simp [hb.ne']
        ring
    · refine ⟨-θ₀, eucl2_eq_of_coords ?_ ?_⟩
      · simp only [ellipseParam, vec2_zero, Real.cos_neg, hcos₀, u]
        field_simp [ha.ne']
        ring
      · simp only [ellipseParam, vec2_one, Real.sin_neg, hsin₀, abs_of_neg hv, neg_neg, v]
        field_simp [hb.ne']
        ring

private lemma contDiff_c1EllipseFactor (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (c1EllipseFactor c a b) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦
      (q 0 - c 0) ^ 2 / a ^ 2) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).div_const
      (a ^ 2))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦
      (q 1 - c 1) ^ 2 / b ^ 2) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2).div_const
      (b ^ 2))
  exact (h0.add h1).sub contDiff_const

/-- Each ellipse component `c1EllipseComponent k` is closed in `ℝ²`. -/
theorem c1_ellipseComponent_isClosed (k : Fin 4) : IsClosed (c1EllipseComponent k) :=
  isClosed_singleton.preimage
    (contDiff_c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k)).continuous

/-- Each ellipse component `c1EllipseComponent k` is connected in `ℝ²`. -/
theorem c1_ellipseComponent_isConnected (k : Fin 4) : IsConnected (c1EllipseComponent k) := by
  have hcont : Continuous (ellipseParam (c1Centers k) (c1SemiA k) (c1SemiB k)) := by
    unfold ellipseParam vec2
    exact ((continuous_const.add (continuous_const.mul Real.continuous_cos)).smul
      continuous_const).add
      ((continuous_const.add (continuous_const.mul Real.continuous_sin)).smul continuous_const)
  rw [c1EllipseComponent_def, ← range_ellipseParam_eq (c1_semiA_pos k) (c1_semiB_pos k),
    ← image_univ]
  exact isConnected_univ.image _ hcont.continuousOn

/-- Each ellipse component `c1EllipseComponent k` is nonempty. -/
theorem c1_ellipseComponent_nonempty (k : Fin 4) : (c1EllipseComponent k).Nonempty :=
  (c1_ellipseComponent_isConnected k).nonempty

private lemma c1_norm_sq_le_sixteen {k : Fin 4} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ c1EllipseComponent k) : ‖q‖ ^ 2 ≤ 16 := by
  rw [eucl2_norm_sq]
  fin_cases k
  · change c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) q = 0 at hq
    rw [c1Factor_0] at hq
    norm_num at hq
    have hx : (q 0 - 2) ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1)]
    have hy : q 1 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0 - 2)]
    have hx1 : -8 / 5 ≤ q 0 - 2 := by nlinarith [sq_nonneg (q 0 - 2 + 8 / 5)]
    have hx2 : q 0 - 2 ≤ 8 / 5 := by nlinarith [sq_nonneg (q 0 - 2 - 8 / 5)]
    nlinarith
  · change c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) q = 0 at hq
    rw [c1Factor_1] at hq
    norm_num at hq
    have hx : (q 0 + 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1)]
    have hy : q 1 ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0 + 2)]
    have hx1 : -4 / 5 ≤ q 0 + 2 := by nlinarith [sq_nonneg (q 0 + 2 + 4 / 5)]
    have hx2 : q 0 + 2 ≤ 4 / 5 := by nlinarith [sq_nonneg (q 0 + 2 - 4 / 5)]
    nlinarith
  · change c1EllipseFactor (c1Centers 2) (c1SemiA 2) (c1SemiB 2) q = 0 at hq
    rw [c1Factor_2] at hq
    norm_num at hq
    have hx : q 0 ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1 - 2)]
    have hy : (q 1 - 2) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0)]
    have hy1 : -9 / 10 ≤ q 1 - 2 := by nlinarith [sq_nonneg (q 1 - 2 + 9 / 10)]
    have hy2 : q 1 - 2 ≤ 9 / 10 := by nlinarith [sq_nonneg (q 1 - 2 - 9 / 10)]
    nlinarith
  · change c1EllipseFactor (c1Centers 3) (c1SemiA 3) (c1SemiB 3) q = 0 at hq
    rw [c1Factor_3] at hq
    norm_num at hq
    have hx : q 0 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1 + 2)]
    have hy : (q 1 + 2) ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0)]
    have hy1 : -13 / 10 ≤ q 1 + 2 := by nlinarith [sq_nonneg (q 1 + 2 + 13 / 10)]
    have hy2 : q 1 + 2 ≤ 13 / 10 := by nlinarith [sq_nonneg (q 1 + 2 - 13 / 10)]
    nlinarith

/-- Each ellipse component `c1EllipseComponent k` is compact. -/
theorem c1_ellipseComponent_isCompact (k : Fin 4) : IsCompact (c1EllipseComponent k) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).of_isClosed_subset
    (c1_ellipseComponent_isClosed k) fun q hq ↦ ?_
  rw [mem_closedBall, dist_zero_right]
  have h16 := c1_norm_sq_le_sixteen hq
  nlinarith [norm_nonneg q, sq_nonneg (‖q‖ - 4)]

/-- The four-ellipse implicit manifold is compact. -/
theorem c1_isCompact_implicitManifold : IsCompact (implicitManifold c1Constraint) := by
  rw [c1_implicitManifold_eq_iUnion]
  exact isCompact_iUnion c1_ellipseComponent_isCompact

/-- The four-ellipse implicit manifold is nonempty. -/
theorem c1_nonempty_implicitManifold : (implicitManifold c1Constraint).Nonempty := by
  rw [c1_implicitManifold_eq_iUnion]
  exact nonempty_iUnion.mpr ⟨0, c1_ellipseComponent_nonempty 0⟩

/-- The four ellipse components `c1EllipseComponent k` are pairwise disjoint. -/
theorem c1_pairwise_disjoint_components :
    Pairwise fun i j ↦ Disjoint (c1EllipseComponent i) (c1EllipseComponent j) := by
  have hlt : ∀ {i j : Fin 4}, i < j → Disjoint (c1EllipseComponent i) (c1EllipseComponent j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    fin_cases i <;> fin_cases j <;> dsimp at hij hqi hqj <;> try omega
    · -- (0, 1)
      change c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) q = 0 at hqi
      change c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) q = 0 at hqj
      rw [c1Factor_0] at hqi
      rw [c1Factor_1] at hqj
      norm_num at hqi hqj
      have h1 : (q 0 - 2) ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1)]
      have h2 : (q 0 + 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1)]
      have h3 : 2 / 5 ≤ q 0 := by nlinarith [sq_nonneg (q 0 - 2 + 8 / 5)]
      have h4 : q 0 ≤ -6 / 5 := by nlinarith [sq_nonneg (q 0 + 2 - 4 / 5)]
      linarith
    · -- (0, 2)
      change c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) q = 0 at hqi
      change c1EllipseFactor (c1Centers 2) (c1SemiA 2) (c1SemiB 2) q = 0 at hqj
      rw [c1Factor_0] at hqi
      rw [c1Factor_2] at hqj
      norm_num at hqi hqj
      have h1 : q 1 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0 - 2)]
      have h2 : (q 1 - 2) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0)]
      have h3 : q 1 ≤ 3 / 5 := by nlinarith [sq_nonneg (q 1 - 3 / 5)]
      have h4 : 11 / 10 ≤ q 1 := by nlinarith [sq_nonneg (q 1 - 2 + 9 / 10)]
      linarith
    · -- (0, 3)
      change c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) q = 0 at hqi
      change c1EllipseFactor (c1Centers 3) (c1SemiA 3) (c1SemiB 3) q = 0 at hqj
      rw [c1Factor_0] at hqi
      rw [c1Factor_3] at hqj
      norm_num at hqi hqj
      have h1 : q 1 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0 - 2)]
      have h2 : (q 1 + 2) ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0)]
      have h3 : -3 / 5 ≤ q 1 := by nlinarith [sq_nonneg (q 1 + 3 / 5)]
      have h4 : q 1 ≤ -7 / 10 := by nlinarith [sq_nonneg (q 1 + 2 - 13 / 10)]
      linarith
    · -- (1, 2)
      change c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) q = 0 at hqi
      change c1EllipseFactor (c1Centers 2) (c1SemiA 2) (c1SemiB 2) q = 0 at hqj
      rw [c1Factor_1] at hqi
      rw [c1Factor_2] at hqj
      norm_num at hqi hqj
      have h1 : (q 0 + 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1)]
      have h2 : q 0 ≤ -6 / 5 := by nlinarith [sq_nonneg (q 0 + 2 - 4 / 5)]
      have h3 : (6 / 5 : ℝ) ^ 2 ≤ q 0 ^ 2 := by nlinarith
      have h4 : (q 1 - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (q 1 - 2)]
      have h5 : q 1 = 2 := by nlinarith
      rw [h5] at hqi
      nlinarith [sq_nonneg (q 0 + 2)]
    · -- (1, 3)
      change c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) q = 0 at hqi
      change c1EllipseFactor (c1Centers 3) (c1SemiA 3) (c1SemiB 3) q = 0 at hqj
      rw [c1Factor_1] at hqi
      rw [c1Factor_3] at hqj
      norm_num at hqi hqj
      have h1 : (q 0 + 2) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1)]
      have h2 : q 0 ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 1 + 2)]
      have h3 : q 0 ≤ -6 / 5 := by nlinarith [sq_nonneg (q 0 + 2 - 4 / 5)]
      have h4 : -3 / 5 ≤ q 0 := by nlinarith [sq_nonneg (q 0 + 3 / 5)]
      linarith
    · -- (2, 3)
      change c1EllipseFactor (c1Centers 2) (c1SemiA 2) (c1SemiB 2) q = 0 at hqi
      change c1EllipseFactor (c1Centers 3) (c1SemiA 3) (c1SemiB 3) q = 0 at hqj
      rw [c1Factor_2] at hqi
      rw [c1Factor_3] at hqj
      norm_num at hqi hqj
      have h1 : (q 1 - 2) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0)]
      have h2 : (q 1 + 2) ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (q 0)]
      have h3 : 11 / 10 ≤ q 1 := by nlinarith [sq_nonneg (q 1 - 2 + 9 / 10)]
      have h4 : q 1 ≤ -7 / 10 := by nlinarith [sq_nonneg (q 1 + 2 - 13 / 10)]
      linarith
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact (hij rfl).elim
  · exact (hlt h).symm

/-- The four-ellipse implicit manifold is not preconnected. -/
theorem c1_not_isPreconnected_implicitManifold :
    ¬ IsPreconnected (implicitManifold c1Constraint) := by
  intro hconn
  let A := c1EllipseComponent 0
  let B := c1EllipseComponent 1 ∪ c1EllipseComponent 2 ∪ c1EllipseComponent 3
  have hA_closed : IsClosed A := c1_ellipseComponent_isClosed 0
  have hB_closed : IsClosed B :=
    ((c1_ellipseComponent_isClosed 1).union (c1_ellipseComponent_isClosed 2)).union
      (c1_ellipseComponent_isClosed 3)
  have hA_ne : A.Nonempty := c1_ellipseComponent_nonempty 0
  have hB_ne : B.Nonempty := (c1_ellipseComponent_nonempty 1).inl.inl
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro q hqA hqB
    rcases hqB with (hq1 | hq2) | hq3
    · exact Set.disjoint_left.mp (c1_pairwise_disjoint_components (by decide)) hqA hq1
    · exact Set.disjoint_left.mp (c1_pairwise_disjoint_components (by decide)) hqA hq2
    · exact Set.disjoint_left.mp (c1_pairwise_disjoint_components (by decide)) hqA hq3
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q | infDist q A < infDist q B}
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {q | infDist q B < infDist q A}
  have hU : IsOpen U := isOpen_lt (continuous_infDist_pt A) (continuous_infDist_pt B)
  have hV : IsOpen V := isOpen_lt (continuous_infDist_pt B) (continuous_infDist_pt A)
  have hAU : A ⊆ U := fun q hqA ↦ by
    change infDist q A < infDist q B
    rw [infDist_zero_of_mem hqA]
    exact (hB_closed.notMem_iff_infDist_pos hB_ne).mp (Set.disjoint_left.mp hAB_disj hqA)
  have hBV : B ⊆ V := fun q hqB ↦ by
    change infDist q B < infDist q A
    rw [infDist_zero_of_mem hqB]
    exact (hA_closed.notMem_iff_infDist_pos hA_ne).mp (Set.disjoint_right.mp hAB_disj hqB)
  have hcov : implicitManifold c1Constraint ⊆ U ∪ V := by
    intro q hq
    rw [c1_implicitManifold_eq_iUnion, mem_iUnion] at hq
    obtain ⟨k, hqk⟩ := hq
    fin_cases k
    · exact Or.inl (hAU hqk)
    · exact Or.inr (hBV (Or.inl (Or.inl hqk)))
    · exact Or.inr (hBV (Or.inl (Or.inr hqk)))
    · exact Or.inr (hBV (Or.inr hqk))
  obtain ⟨q₀, hq₀⟩ := hA_ne
  obtain ⟨q₁, hq₁⟩ := c1_ellipseComponent_nonempty 1
  have hMU : (implicitManifold c1Constraint ∩ U).Nonempty :=
    ⟨q₀, by rw [c1_implicitManifold_eq_iUnion]; exact mem_iUnion.mpr ⟨0, hq₀⟩, hAU hq₀⟩
  have hMV : (implicitManifold c1Constraint ∩ V).Nonempty :=
    ⟨q₁, by rw [c1_implicitManifold_eq_iUnion]; exact mem_iUnion.mpr ⟨1, hq₁⟩,
      hBV (Or.inl (Or.inl hq₁))⟩
  obtain ⟨x, _, hxU, hxV⟩ := hconn U V hU hV hcov hMU hMV
  change infDist x A < infDist x B at hxU
  change infDist x B < infDist x A at hxV
  linarith

private lemma hasFDerivAt_c1EllipseFactor (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (c1EllipseFactor c a b)
      ((2 * (q 0 - c 0) / a ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * (q 1 - c 1) / b ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) q := by
  have hf_eq : c1EllipseFactor c a b = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x 0 - c 0) * (x 0 - c 0)) * (a ^ 2)⁻¹ +
        ((x 1 - c 1) * (x 1 - c 1)) * (b ^ 2)⁻¹ - 1 := by
    ext x
    rw [c1EllipseFactor_def]
    ring
  rw [hf_eq]
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - c 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)).sub_const (c 0)
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - c 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := q)).sub_const (c 1)
  have h0 := (hp0.mul hp0).mul_const ((a ^ 2)⁻¹)
  have h1 := (hp1.mul hp1).mul_const ((b ^ 2)⁻¹)
  convert (h0.add h1).sub_const (1 : ℝ) using 1
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- Smoothness, uniform Gram lower bound, and manifold Hessian bound for `c1Constraint`. -/
theorem c1_constraintAssumptions : ConstraintAssumptions c1Constraint := by
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j ↦ c1EllipseFactor (c1Centers j) (c1SemiA j) (c1SemiB j)
  have hprod_finset : ∀ s : Finset (Fin 4),
      ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 2) ↦ ∏ j ∈ s, f j q) := fun s ↦ by
    classical
    refine Finset.induction_on s contDiff_const fun j t hjt ih ↦ ?_
    have heq : (fun q ↦ ∏ i ∈ insert j t, f i q) = fun q ↦ f j q * ∏ i ∈ t, f i q :=
      funext fun q ↦ Finset.prod_insert hjt
    rw [heq]
    exact (contDiff_c1EllipseFactor _ _ _).mul ih
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) c1Constraint := (hprod_finset Finset.univ).smul contDiff_const
  refine constraintAssumptions_fin1_of_isCompact hsmooth c1_nonempty_implicitManifold
    c1_isCompact_implicitManifold fun q hq hzero ↦ ?_
  rw [c1_implicitManifold_eq_iUnion, mem_iUnion] at hq
  obtain ⟨k, hqk⟩ := hq
  have hfk0 : f k q = 0 := hqk
  have hfj_ne : ∀ j : Fin 4, j ≠ k → f j q ≠ 0 := by
    intro j hjk h0
    exact Set.disjoint_left.mp (c1_pairwise_disjoint_components hjk) h0 hqk
  have hcoord : coordConstraint c1Constraint 0 = fun x ↦ ∏ j : Fin 4, f j x :=
    funext fun x ↦ (coordConstraint_apply c1Constraint 0 x).trans (c1Constraint_apply_zero x)
  let P_rest : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∏ j ∈ Finset.univ.erase k, f j x
  have hprod_split : (fun x ↦ ∏ j : Fin 4, f j x) = f k * P_rest := by
    ext x
    exact (Finset.mul_prod_erase Finset.univ (fun j ↦ f j x) (Finset.mem_univ k)).symm
  have hP_diff : DifferentiableAt ℝ P_rest q :=
    (hprod_finset (Finset.univ.erase k)).differentiable (by simp) q
  have hfk_fd : HasFDerivAt (f k)
      ((2 * (q 0 - c1Centers k 0) / c1SemiA k ^ 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (2 * (q 1 - c1Centers k 1) / c1SemiB k ^ 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) q :=
    hasFDerivAt_c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) q
  have hmul_fd := hfk_fd.mul hP_diff.hasFDerivAt
  rw [hcoord, hprod_split] at hzero
  have hfd_eq := hmul_fd.fderiv
  rw [hzero, hfk0, zero_smul, zero_add] at hfd_eq
  have hPrest_ne : P_rest q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hfj_ne j (Finset.ne_of_mem_erase hj)
  have hfk_deriv_zero : ((2 * (q 0 - c1Centers k 0) / c1SemiA k ^ 2) •
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (2 * (q 1 - c1Centers k 1) / c1SemiB k ^ 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) = 0 :=
    (smul_eq_zero.mp hfd_eq.symm).resolve_left hPrest_ne
  have hev0 : 2 * (q 0 - c1Centers k 0) / c1SemiA k ^ 2 = 0 := by
    have := DFunLike.congr_fun hfk_deriv_zero (EuclideanSpace.single 0 1)
    simpa using this
  have hev1 : 2 * (q 1 - c1Centers k 1) / c1SemiB k ^ 2 = 0 := by
    have := DFunLike.congr_fun hfk_deriv_zero (EuclideanSpace.single 1 1)
    simpa using this
  have ha_ne : c1SemiA k ^ 2 ≠ 0 := pow_ne_zero 2 (c1_semiA_pos k).ne'
  have hb_ne : c1SemiB k ^ 2 ≠ 0 := pow_ne_zero 2 (c1_semiB_pos k).ne'
  have hq0 : q 0 - c1Centers k 0 = 0 := by
    have := (div_eq_zero_iff.mp hev0).resolve_right ha_ne
    linarith
  have hq1 : q 1 - c1Centers k 1 = 0 := by
    have := (div_eq_zero_iff.mp hev1).resolve_right hb_ne
    linarith
  have hfk_val : f k q = -1 := by
    change (q 0 - c1Centers k 0) ^ 2 / c1SemiA k ^ 2 +
      (q 1 - c1Centers k 1) ^ 2 / c1SemiB k ^ 2 - 1 = -1
    rw [hq0, hq1]
    norm_num
  linarith

/-- Uniform ambient Hessian bound on a tubular neighborhood of `c1Constraint`. -/
theorem c1_ambientHessianAssumptions : AmbientHessianAssumptions c1Constraint :=
  ambientHessianAssumptions_of_isCompact c1_constraintAssumptions c1_nonempty_implicitManifold
    c1_isCompact_implicitManifold

/-- Exterior coercivity of `c1Constraint` outside every `r`-tubular neighborhood (`r > 0`). -/
theorem c1_exterior_coercive :
    ∀ r > 0, ∃ α > 0,
      ∀ x ∉ tubularDomain (implicitManifold c1Constraint) r, α ≤ ‖c1Constraint x‖ ^ 2 := by
  refine exterior_coercive_of_large_norm c1_constraintAssumptions.smooth.continuous
    (R := 8) (c₀ := 1) one_pos fun x hx ↦ ?_
  have hfac_ge : ∀ k : Fin 4,
      1 ≤ c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) x := by
    intro k
    have hc_norm : ‖c1Centers k‖ ≤ 2 := by
      have hsq : ‖c1Centers k‖ ^ 2 = 4 := by
        rw [eucl2_norm_sq]
        fin_cases k <;> simp [c1Centers] <;> norm_num
      nlinarith [norm_nonneg (c1Centers k), sq_nonneg (‖c1Centers k‖ - 2)]
    have hdiff_norm : 6 < ‖x - c1Centers k‖ := by
      have htri : ‖x‖ ≤ ‖x - c1Centers k‖ + ‖c1Centers k‖ := by
        simpa using norm_add_le (x - c1Centers k) (c1Centers k)
      linarith
    have hdiff_sq : 36 < (x 0 - c1Centers k 0) ^ 2 + (x 1 - c1Centers k 1) ^ 2 := by
      have hsq : 6 ^ 2 < ‖x - c1Centers k‖ ^ 2 := sq_lt_sq' (by linarith) hdiff_norm
      rw [eucl2_norm_sq] at hsq
      have h0 : (x - c1Centers k) 0 = x 0 - c1Centers k 0 := rfl
      have h1 : (x - c1Centers k) 1 = x 1 - c1Centers k 1 := rfl
      rw [h0, h1] at hsq
      linarith
    have ha2 : c1SemiA k ^ 2 ≤ 4 := by
      rw [c1SemiA_def]; fin_cases k <;> norm_num
    have hb2 : c1SemiB k ^ 2 ≤ 4 := by
      rw [c1SemiB_def]; fin_cases k <;> norm_num
    have ha_pos : 0 < c1SemiA k ^ 2 := sq_pos_of_pos (c1_semiA_pos k)
    have hb_pos : 0 < c1SemiB k ^ 2 := sq_pos_of_pos (c1_semiB_pos k)
    have hdiv0 : (x 0 - c1Centers k 0) ^ 2 / 4 ≤ (x 0 - c1Centers k 0) ^ 2 / c1SemiA k ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) ha_pos ha2
    have hdiv1 : (x 1 - c1Centers k 1) ^ 2 / 4 ≤ (x 1 - c1Centers k 1) ^ 2 / c1SemiB k ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hb_pos hb2
    rw [c1EllipseFactor_def]
    linarith
  have hprod_ge : 1 ≤ ∏ k : Fin 4, c1EllipseFactor (c1Centers k) (c1SemiA k) (c1SemiB k) x := by
    rw [Fin.prod_univ_four]
    have h01 : 1 ≤ c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) x *
        c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) x := by
      nlinarith [hfac_ge 0, hfac_ge 1]
    have h012 : 1 ≤ c1EllipseFactor (c1Centers 0) (c1SemiA 0) (c1SemiB 0) x *
        c1EllipseFactor (c1Centers 1) (c1SemiA 1) (c1SemiB 1) x *
        c1EllipseFactor (c1Centers 2) (c1SemiA 2) (c1SemiB 2) x := by
      nlinarith [h01, hfac_ge 2]
    nlinarith [h012, hfac_ge 3]
  rw [eucl1_norm_sq, c1Constraint_apply_zero]
  nlinarith

/-- Existence of a uniform global tubular neighborhood with positive Federer reach and smooth
metric projection and normal coordinates on the four-ellipse manifold. -/
theorem c1_global_tubular_domain :
    ∃ τ τ_inner : ℝ, 0 < τ_inner ∧ τ_inner ≤ τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold c1Constraint) ∧
      tubularDomain (implicitManifold c1Constraint) τ ⊆ unpSet (implicitManifold c1Constraint) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularProj c1Constraint)
        (tubularDomain (implicitManifold c1Constraint) τ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (tubularNormalCoord c1Constraint)
        (tubularDomain (implicitManifold c1Constraint) τ) ∧
      Set.BijOn (normalBundleInv c1Constraint)
        {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) |
          p.1 ∈ implicitManifold c1Constraint ∧ ‖normalGrad c1Constraint p.1 p.2‖ < τ}
        (tubularDomain (implicitManifold c1Constraint) τ) := by
  obtain ⟨τ, τ_inner, hτ_in, hτ_le, hreach, _, _, hunp, _, hP, hv, hbij, _⟩ :=
    uniform_global_tubular_domain_of_isCompact c1_constraintAssumptions
      c1_nonempty_implicitManifold c1_isCompact_implicitManifold
  exact ⟨τ, τ_inner, hτ_in, hτ_le, hreach, hunp, hP, hv, hbij⟩

/-- Smooth coercive ambient potential `V(x) = smoothTransition(‖x‖² - 16) * ‖x‖²` vanishing on
`closedBall 0 4` (hence identically zero on `implicitManifold c1Constraint`). -/
noncomputable def c1Potential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (‖x‖ ^ 2 - 16) * ‖x‖ ^ 2

lemma c1Potential_def (x : EuclideanSpace ℝ (Fin 2)) :
    c1Potential x = Real.smoothTransition (‖x‖ ^ 2 - 16) * ‖x‖ ^ 2 := by
  rfl

/-- Nonnegativity of `c1Potential`. -/
theorem c1Potential_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ c1Potential x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _)

/-- `c1Potential` vanishes identically on the four-ellipse manifold. -/
theorem c1Potential_eq_zero_of_mem {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ implicitManifold c1Constraint) : c1Potential q = 0 := by
  rw [c1_implicitManifold_eq_iUnion, mem_iUnion] at hq
  obtain ⟨k, hqk⟩ := hq
  have hle : ‖q‖ ^ 2 - 16 ≤ 0 := by linarith [c1_norm_sq_le_sixteen hqk]
  rw [c1Potential_def, Real.smoothTransition.zero_of_nonpos hle, zero_mul]

private lemma c1Potential_ge_norm_sq_sub (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 - 17 ≤ c1Potential x := by
  rcases le_or_gt 17 (‖x‖ ^ 2) with hge | hlt
  · have h1 : 1 ≤ ‖x‖ ^ 2 - 16 := by linarith
    rw [c1Potential_def, Real.smoothTransition.one_of_one_le h1, one_mul]
    linarith
  · linarith [c1Potential_nonneg x]

private noncomputable def e2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2Equiv_measurePreserving : MeasurePreserving e2Equiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

/-- Smoothness, lower bound, coercivity, and ambient Boltzmann integrability of `c1Potential`. -/
theorem c1_potentialAssumptions : PotentialAssumptions c1Potential := by
  have hnorm_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ x 0 ^ 2 + x 1 ^ 2 :=
      funext eucl2_norm_sq
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) c1Potential := by
    unfold c1Potential
    exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (hnorm_smooth.sub contDiff_const)).mul hnorm_smooth
  have hcoercive : Tendsto c1Potential (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    let R := max 0 b + 18
    have hR_pos : 0 < R := by positivity
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).compl_mem_cocompact]
      with x hx
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    have hsq : R ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith) hx
    have hR1 : R ≤ R ^ 2 := by nlinarith [le_max_left 0 b]
    linarith [c1Potential_ge_norm_sq_sub x, le_max_right 0 b]
  have hint : Integrable (fun x ↦ Real.exp (-c1Potential x)) volume := by
    have hgauss1 : Integrable (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq one_pos
    have hprod : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2)) volume :=
      hgauss1.mul_prod hgauss1
    have hpull : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp 17 * (Real.exp (-1 * (e2Equiv x).1 ^ 2) *
          Real.exp (-1 * (e2Equiv x).2 ^ 2))) volume :=
      (e2Equiv_measurePreserving.integrable_comp_of_integrable hprod).const_mul (Real.exp 17)
    refine hpull.mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((Real.continuous_exp.comp hsmooth.continuous.neg).measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
      have he2 : (e2Equiv x).1 ^ 2 + (e2Equiv x).2 ^ 2 = ‖x‖ ^ 2 := by
        rw [eucl2_norm_sq]; rfl
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [c1Potential_ge_norm_sq_sub x, he2])
  exact ⟨hsmooth, ⟨0, c1Potential_nonneg⟩, hcoercive, hint⟩

/-- Total `1`-dimensional Hausdorff surface measure of the four-ellipse manifold is positive. -/
theorem c1_surfaceMeasure_pos :
    0 < surfaceMeasure 2 1 (implicitManifold c1Constraint) univ := by
  obtain ⟨q₀, hq₀⟩ := c1_nonempty_implicitManifold
  exact surfaceMeasure_open_inter_pos (by omega) c1_constraintAssumptions isOpen_univ hq₀
    (mem_univ q₀)

/-- Total `1`-dimensional Hausdorff surface measure of the four-ellipse manifold is finite. -/
theorem c1_surfaceMeasure_lt_top :
    surfaceMeasure 2 1 (implicitManifold c1Constraint) univ < ⊤ :=
  surfaceMeasure_lt_top_of_isCompact (by omega) c1_constraintAssumptions
    c1_isCompact_implicitManifold

/-- Every ellipse component `c1EllipseComponent k` has strictly positive surface measure. -/
theorem c1_surfaceMeasure_component_pos (k : Fin 4) :
    0 < surfaceMeasure 2 1 (implicitManifold c1Constraint) (c1EllipseComponent k) := by
  let O := (⋃ j ∈ Finset.univ.erase k, c1EllipseComponent j)ᶜ
  have hO_open : IsOpen O :=
    ((Finset.univ.erase k : Set (Fin 4)).toFinite.isClosed_biUnion fun j _ ↦
      c1_ellipseComponent_isClosed j).isOpen_compl
  obtain ⟨q₀, hq₀⟩ := c1_ellipseComponent_nonempty k
  have hq₀M : q₀ ∈ implicitManifold c1Constraint := by
    rw [c1_implicitManifold_eq_iUnion]; exact mem_iUnion.mpr ⟨k, hq₀⟩
  have hq₀O : q₀ ∈ O := by
    rw [mem_compl_iff, mem_iUnion₂]
    rintro ⟨j, hj, hqj⟩
    exact Set.disjoint_left.mp
      (c1_pairwise_disjoint_components (Finset.ne_of_mem_erase hj)) hqj hq₀
  have hMO_eq : implicitManifold c1Constraint ∩ O = c1EllipseComponent k := by
    ext q
    constructor
    · rintro ⟨hqM, hqO⟩
      rw [c1_implicitManifold_eq_iUnion, mem_iUnion] at hqM
      obtain ⟨j, hqj⟩ := hqM
      by_cases hjk : j = k
      · rwa [← hjk]
      · exfalso
        exact hqO (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, hqj⟩)
    · intro hqk
      refine ⟨by rw [c1_implicitManifold_eq_iUnion]; exact mem_iUnion.mpr ⟨k, hqk⟩, ?_⟩
      rw [mem_compl_iff, mem_iUnion₂]
      rintro ⟨j, hj, hqj⟩
      exact Set.disjoint_left.mp
        (c1_pairwise_disjoint_components (Finset.ne_of_mem_erase hj)) hqj hqk
  have hpos := surfaceMeasure_open_inter_pos (by omega) c1_constraintAssumptions hO_open hq₀M hq₀O
  rw [surfaceMeasure_def, Measure.restrict_apply hO_open.measurableSet, inter_comm, hMO_eq] at hpos
  rw [surfaceMeasure_def, Measure.restrict_apply (c1_ellipseComponent_isClosed k).measurableSet,
    inter_eq_self_of_subset_left (by
      rw [c1_implicitManifold_eq_iUnion]; exact subset_iUnion c1EllipseComponent k)]
  exact hpos

/-- Because `c1Potential` vanishes on `implicitManifold c1Constraint`, `targetMeasure c1Potential
c1Constraint` equals the uniform normalized Hausdorff surface measure on the manifold. -/
theorem c1_targetMeasure_eq_uniform :
    targetMeasure c1Potential c1Constraint =
      (surfaceMeasure 2 1 (implicitManifold c1Constraint) univ)⁻¹ •
        surfaceMeasure 2 1 (implicitManifold c1Constraint) := by
  let σ := surfaceMeasure 2 1 (implicitManifold c1Constraint)
  have hae : targetWeight c1Potential =ᵐ[σ] fun _ ↦ (1 : ℝ≥0∞) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {q | ¬ targetWeight c1Potential q = 1} ⊆ (implicitManifold c1Constraint)ᶜ := by
      intro q hq hqM
      apply hq
      rw [targetWeight_def, c1Potential_eq_zero_of_mem hqM, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one]
    refine measure_mono_null hsub ?_
    rw [show σ = (μHE[2 - 1]).restrict (implicitManifold c1Constraint) from
      surfaceMeasure_def 2 1 _,
      Measure.restrict_apply (isClosed_implicitManifold
        c1_constraintAssumptions.smooth.continuous).isOpen_compl.measurableSet,
      compl_inter_self, measure_empty]
  rw [targetMeasure_def, normalizedDensityMeasure_def, lintegral_congr_ae hae,
    withDensity_congr_ae hae, lintegral_const, one_mul]
  change (σ univ)⁻¹ • σ.withDensity 1 = (σ univ)⁻¹ • σ
  rw [withDensity_one]

/-- The surface target measure `targetMeasure c1Potential c1Constraint` is a probability measure. -/
theorem c1_isProbabilityMeasure_targetMeasure :
    IsProbabilityMeasure (targetMeasure c1Potential c1Constraint) := by
  rw [c1_targetMeasure_eq_uniform]
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel c1_surfaceMeasure_pos.ne' c1_surfaceMeasure_lt_top.ne

/-- Every ellipse component receives strictly positive probability under `targetMeasure`. -/
theorem c1_targetMeasure_component_pos (k : Fin 4) :
    0 < targetMeasure c1Potential c1Constraint (c1EllipseComponent k) := by
  rw [c1_targetMeasure_eq_uniform, smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr c1_surfaceMeasure_lt_top.ne)
    (c1_surfaceMeasure_component_pos k).ne'

/-- For every `ε > 0`, the ambient tubular relaxation `relaxedMeasure c1Potential c1Constraint ε`
is a probability measure on `ℝ²`. -/
theorem c1_isProbabilityMeasure_relaxedMeasure {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (relaxedMeasure c1Potential c1Constraint ε) :=
  isProbabilityMeasure_relaxedMeasure c1_potentialAssumptions
    c1_constraintAssumptions.smooth.continuous hε

end FourEllipsesC1

end Papers.arxiv_2604_22055
