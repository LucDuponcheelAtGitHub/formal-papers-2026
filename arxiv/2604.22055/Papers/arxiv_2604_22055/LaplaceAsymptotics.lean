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

public import Papers.arxiv_2604_22055.TubularIntegration

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Laplace Normal-Coordinate Asymptotics and Limit Measure (`arXiv:2604.22055v1`)

Formalizes the Gram-weighted weak limit measure `relaxedLimitMeasure`, exterior coercivity
(`ExteriorCoercive`), uniform surface domination (`TubularSurfaceAssumptions`), and Laplace
normal-coordinate asymptotics as `ε → 0⁺` used in Section 4.2 of `arXiv:2604.22055v1`:

- `Papers.arxiv_2604_22055.relaxedLimitWeight`,
  `Papers.arxiv_2604_22055.relaxedLimitMeasure`,
  `Papers.arxiv_2604_22055.isProbabilityMeasure_relaxedLimitMeasure`,
  `Papers.arxiv_2604_22055.relaxedLimitMeasure_eq_targetMeasure_of_det_const`: Gram-weighted
  weak limit measure `μ̃(dq) ∝ exp(-V(q)) (det G(q))⁻¹/² σ_M(dq)` and equality with `targetMeasure`
  when `det G(q)` is constant on `M`.
- `Papers.arxiv_2604_22055.TubularSurfaceAssumptions`,
  `Papers.arxiv_2604_22055.tubularSurfaceAssumptions_of_isCompact`: minimal gradient-bound and
  `surfaceMeasure`-integrable normal-tube Boltzmann domination hypotheses extending Theorems 4.2
  and 4.3(ii) to non-compact manifolds.
- `Papers.arxiv_2604_22055.ExteriorCoercive`,
  `Papers.arxiv_2604_22055.exteriorCoercive_of_norm_ge`: positive off-tube constraint norm lower
  bound and derivation from large-norm coercivity on manifolds.
- `Papers.arxiv_2604_22055.tendsto_integral_exp_neg_div_rpow`,
  `Papers.arxiv_2604_22055.tendsto_relaxedNormalizer_div_rpow`: Laplace normal-coordinate
  asymptotics as `ε → 0⁺` for bounded continuous test functions and the normalizing constant `Z_ε`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Theorem 4.2 proof (partitioning `Z_ε`, normal
  rescaling `v = √ε w`, dominated convergence, and Gram Gaussian normal integral).

## Formalization Notes

See `README.md#formalization-notes` for non-compact surface integrability, exterior coercivity,
and `(det G)⁻¹/²` weak limit corrections in Theorem 4.2.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Pointwise

section LimitMeasureAndCoercivity

variable {n m : ℕ}

lemma measurable_indicator_of_continuousOn {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {W : Set X} (hW : MeasurableSet W) {g : X → Y} (hg : ContinuousOn g W) :
    Measurable (W.indicator g) := by
  classical
  intro B hB
  have hg_meas : Measurable (W.domRestrict g) := hg.domRestrict.measurable
  by_cases h0 : (0 : Y) ∈ B
  · have hpre : W.indicator g ⁻¹' B =
        ((Subtype.val : W → X) '' (W.domRestrict g ⁻¹' B)) ∪ Wᶜ := by
      ext x
      by_cases hx : x ∈ W
      · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_image, Subtype.exists,
          domRestrict_apply, mem_compl_iff, hx, not_true_eq_false, or_false]
        exact ⟨fun h ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ heq ▸ h⟩
      · simp only [mem_preimage, indicator_of_notMem hx, h0, mem_union, mem_image,
          Subtype.exists, domRestrict_apply, mem_compl_iff, hx, not_false_eq_true, or_true]
    rw [hpre]
    exact ((MeasurableEmbedding.subtype_coe hW).measurableSet_image.mpr (hg_meas hB)).union
      hW.compl
  · have hpre : W.indicator g ⁻¹' B = (Subtype.val : W → X) '' (W.domRestrict g ⁻¹' B) := by
      ext x
      by_cases hx : x ∈ W
      · simp only [mem_preimage, indicator_of_mem hx, mem_image, Subtype.exists,
          domRestrict_apply]
        exact ⟨fun h ↦ ⟨x, hx, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ heq ▸ h⟩
      · simp only [mem_preimage, indicator_of_notMem hx, h0, mem_image, Subtype.exists,
          domRestrict_apply, false_iff]
        rintro ⟨_, hx', _, rfl⟩
        exact hx hx'
    rw [hpre]
    exact (MeasurableEmbedding.subtype_coe hW).measurableSet_image.mpr (hg_meas hB)

/-- Unnormalized density `q ↦ exp (-V(q)) / √(det G(q))` of the true weak limit of
`relaxedMeasure V ξ ε` as `ε → 0⁺`. -/
noncomputable def relaxedLimitWeight (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det)

lemma relaxedLimitWeight_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    relaxedLimitWeight V ξ q =
      ENNReal.ofReal (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) := by
  rfl

lemma relaxedLimitWeight_pos_of_mem {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    0 < relaxedLimitWeight V ξ q :=
  ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _)
    (Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hq)))

@[simp]
lemma relaxedLimitWeight_ne_top (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    relaxedLimitWeight V ξ q ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem measurable_relaxedLimitWeight {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : Continuous V) (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) :
    Measurable (relaxedLimitWeight V ξ) := by
  rw [show relaxedLimitWeight V ξ = fun q ↦
      ENNReal.ofReal (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) from
    funext (relaxedLimitWeight_def V ξ)]
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp hV.neg).measurable.div
    ((Real.continuous_sqrt.comp (continuous_det_gramMatrix hξ)).measurable))

/-- Weak limit probability measure of `relaxedMeasure V ξ ε` as `ε → 0⁺`:
`μ̃(dq) ∝ exp(-V(q)) (det G(q))⁻¹/² σ_M(dq)`. -/
noncomputable def relaxedLimitMeasure (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  normalizedDensityMeasure (surfaceMeasure n m (implicitManifold ξ)) (relaxedLimitWeight V ξ)

lemma relaxedLimitMeasure_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    relaxedLimitMeasure V ξ =
      normalizedDensityMeasure (surfaceMeasure n m (implicitManifold ξ))
        (relaxedLimitWeight V ξ) := by
  rfl

theorem gram_det_bounds_of_isCompact
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ c_min ≤ c_max ∧
      ∀ q ∈ implicitManifold ξ, c_min ≤ (gramMatrix ξ q).det ∧ (gramMatrix ξ q).det ≤ c_max := by
  have hcont := continuous_det_gramMatrix hξ.smooth
  obtain ⟨q_min, hq_min_mem, hq_min⟩ := hM_comp.exists_isMinOn hM hcont.continuousOn
  obtain ⟨q_max, hq_max_mem, hq_max⟩ := hM_comp.exists_isMaxOn hM hcont.continuousOn
  exact ⟨(gramMatrix ξ q_min).det, (gramMatrix ξ q_max).det,
    det_gramMatrix_pos_of_mem hξ hq_min_mem, hq_min hq_max_mem,
    fun q hq ↦ ⟨hq_min hq, hq_max hq⟩⟩

/-- Uniform positive lower bound `c ^ m ≤ det G(q)` along any regular implicit manifold `M`
(without compactness). -/
theorem gram_det_lower_bound_of_constraintAssumptions
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    ∃ c_min : ℝ, 0 < c_min ∧
      ∀ q ∈ implicitManifold ξ, c_min ≤ (gramMatrix ξ q).det := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  refine ⟨c ^ m, pow_pos hc m, fun q hq ↦ ?_⟩
  rw [det_gramMatrix_eq]
  have hsym := isSymmetric_gramOp ξ q
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  rw [hsym.det_eq_prod_eigenvalues hfin]
  have heig_ge : ∀ i : Fin m, c ≤ hsym.eigenvalues hfin i := fun i ↦ by
    let v := hsym.eigenvectorBasis hfin i
    have hv_norm : ‖v‖ = 1 := (hsym.eigenvectorBasis hfin).orthonormal.norm_eq_one i
    have hmul := inner_product_apply_eigenvector
      (hsym.hasEigenvector_eigenvectorBasis hfin i).apply_eq_smul
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hmul
    have h1 : c * ‖v‖ ^ 2 ≤ ⟪v, (gramOp ξ q).toLinearMap v⟫_ℝ := by
      rw [show (gramOp ξ q).toLinearMap v = gramOp ξ q v from rfl, inner_gramOp_self]
      exact hlb q hq v
    rw [hmul, hv_norm, one_pow, mul_one, mul_one] at h1
    exact h1
  calc c ^ m = ∏ _i : Fin m, c := by simp
    _ ≤ ∏ i : Fin m, hsym.eigenvalues hfin i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) (fun i _ ↦ heig_ge i)

/-- Two-sided uniform Gram determinant bounds along any regular implicit manifold `M` with
uniformly bounded Jacobian `‖Dξ(q)‖ ≤ B_grad` (without compactness). -/
theorem gram_det_bounds_of_fderiv_bound
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ)
    (hgrad : ∃ B_grad > 0, ∀ q ∈ implicitManifold ξ, ‖fderiv ℝ ξ q‖ ≤ B_grad) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ c_min ≤ c_max ∧
      ∀ q ∈ implicitManifold ξ, c_min ≤ (gramMatrix ξ q).det ∧ (gramMatrix ξ q).det ≤ c_max := by
  obtain ⟨c_min, hc_min, h_lo⟩ := gram_det_lower_bound_of_constraintAssumptions hξ
  obtain ⟨B_grad, hB_grad, hB_bd⟩ := hgrad
  refine ⟨c_min, max (B_grad ^ (2 * m)) c_min, hc_min, le_max_right _ _, fun q hq ↦ ?_⟩
  refine ⟨h_lo q hq, ?_⟩
  rw [det_gramMatrix_eq]
  have hsym := isSymmetric_gramOp ξ q
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  rw [hsym.det_eq_prod_eigenvalues hfin]
  have heig_bd : ∀ i : Fin m, 0 ≤ hsym.eigenvalues hfin i ∧ hsym.eigenvalues hfin i ≤ B_grad ^ 2 :=
    fun i ↦ by
      let v := hsym.eigenvectorBasis hfin i
      have hv_norm : ‖v‖ = 1 := (hsym.eigenvectorBasis hfin).orthonormal.norm_eq_one i
      have hmul := inner_product_apply_eigenvector
        (hsym.hasEigenvector_eigenvectorBasis hfin i).apply_eq_smul
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hmul
      have heq : ⟪v, (gramOp ξ q).toLinearMap v⟫_ℝ = ‖normalGrad ξ q v‖ ^ 2 := by
        rw [show (gramOp ξ q).toLinearMap v = gramOp ξ q v from rfl, inner_gramOp_self]
      rw [hmul, hv_norm, one_pow, mul_one] at heq
      have hng_norm : ‖normalGrad ξ q‖ = ‖fderiv ℝ ξ q‖ := by
        rw [normalGrad_def]
        exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (fderiv ℝ ξ q)
      refine ⟨heq ▸ sq_nonneg _, ?_⟩
      rw [heq]
      have h1 : ‖normalGrad ξ q v‖ ≤ B_grad := by
        calc ‖normalGrad ξ q v‖ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ ξ q‖ := by rw [hng_norm, hv_norm, mul_one]
          _ ≤ B_grad := hB_bd q hq
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∏ i : Fin m, hsym.eigenvalues hfin i
    _ ≤ ∏ _i : Fin m, B_grad ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ ↦ (heig_bd i).1) (fun i _ ↦ (heig_bd i).2)
    _ = B_grad ^ (2 * m) := by simp [pow_mul]
    _ ≤ max (B_grad ^ (2 * m)) c_min := le_max_left _ _

/-- Minimal non-compact surface regularity and normal-tube Boltzmann domination hypotheses
extending Theorems 4.2 and 4.3(ii) beyond compact manifolds:
1. Uniform constraint Jacobian norm bound `‖Dξ(q)‖ ≤ B_grad` on `M`.
2. A `surfaceMeasure`-integrable dominating envelope `g_dom` for `exp(-V(q + ∇ξ(q) v))` on some
   uniform normal tube `‖∇ξ(q) v‖ < τ_dom`.
Automatically satisfied whenever `M` is compact (`tubularSurfaceAssumptions_of_isCompact`). -/
structure TubularSurfaceAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Uniform operator-norm bound on `Dξ(q)` along `M = implicitManifold ξ`. -/
  gradient_bound : ∃ B_grad > 0, ∀ q ∈ implicitManifold ξ, ‖fderiv ℝ ξ q‖ ≤ B_grad
  /-- Surface-integrable domination of `q ↦ exp(-V(q + ∇ξ(q) v))` on a uniform normal tube
  `‖∇ξ(q) v‖ < τ_dom`. -/
  normal_exp_dominated : ∃ τ_dom > 0, ∃ g_dom : EuclideanSpace ℝ (Fin n) → ℝ,
    Integrable g_dom (surfaceMeasure n m (implicitManifold ξ)) ∧
    ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ_dom →
      Real.exp (-V (normalBundleInv ξ (q, v))) ≤ g_dom q

lemma TubularSurfaceAssumptions.integrable_exp
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hsurf : TubularSurfaceAssumptions V ξ)
    (hV : Continuous V) :
    Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)) := by
  obtain ⟨τ_dom, hτ_dom, g_dom, hg_int, hg_bd⟩ := hsurf.normal_exp_dominated
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  refine hg_int.mono' (Real.continuous_exp.comp hV.neg).measurable.aestronglyMeasurable ?_
  rw [surfaceMeasure_def]
  refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
  have h0 : ‖normalGrad ξ q 0‖ < τ_dom := by simpa using hτ_dom
  have hle := hg_bd q hq 0 h0
  rw [normalBundleInv_zero] at hle
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact hle

/-- Compact manifolds automatically satisfy `TubularSurfaceAssumptions V ξ` for any continuous
potential `V`. -/
theorem tubularSurfaceAssumptions_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : Continuous V) :
    TubularSurfaceAssumptions V ξ where
  gradient_bound := by
    have hcont := (hξ.smooth.continuous_fderiv (by simp)).norm
    obtain ⟨q_max, _, hq_max⟩ := hM_comp.exists_isMaxOn hM hcont.continuousOn
    exact ⟨max ‖fderiv ℝ ξ q_max‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun q hq ↦ (hq_max hq).trans (le_max_left _ _)⟩
  normal_exp_dominated := by
    obtain ⟨q_norm, _, hq_norm⟩ := hM_comp.exists_isMaxOn hM continuous_norm.continuousOn
    let R_M : ℝ := max ‖q_norm‖ 1
    let K_ball : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R_M + 1)
    have hK_ne : K_ball.Nonempty := ⟨0, by
      simp only [K_ball, mem_closedBall, dist_self]
      exact add_nonneg (zero_le_one.trans (le_max_right _ _)) zero_le_one⟩
    have hK_comp : IsCompact K_ball := isCompact_closedBall 0 (R_M + 1)
    obtain ⟨x_min, _, hx_min⟩ := hK_comp.exists_isMinOn hK_ne hV.continuousOn
    have : IsFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
      isFiniteMeasure_surfaceMeasure_of_isCompact hξ hM_comp
    refine ⟨1, zero_lt_one, fun _ ↦ Real.exp (-V x_min), integrable_const _, fun q hq v hv ↦ ?_⟩
    have hmem : normalBundleInv ξ (q, v) ∈ K_ball := by
      simp only [K_ball, mem_closedBall, dist_zero_right, normalBundleInv_def]
      calc ‖q + normalGrad ξ q v‖ ≤ ‖q‖ + ‖normalGrad ξ q v‖ := norm_add_le _ _
        _ ≤ R_M + 1 := add_le_add ((hq_norm hq).trans (le_max_left _ _)) hv.le
    exact Real.exp_le_exp.mpr (neg_le_neg (hx_min hmem))

lemma integrable_relaxedLimitWeight_real
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hsurf : TubularSurfaceAssumptions V ξ)
    (hV : Continuous V) :
    Integrable (fun q ↦ Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det)
      (surfaceMeasure n m (implicitManifold ξ)) := by
  obtain ⟨c_min, hc_min, h_lo⟩ := gram_det_lower_bound_of_constraintAssumptions hξ
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hm : Measurable fun q : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det :=
    (Real.continuous_exp.comp hV.neg).measurable.div
      (Real.continuous_sqrt.comp (continuous_det_gramMatrix hξ.smooth)).measurable
  refine ((hsurf.integrable_exp hξ hV).div_const (Real.sqrt c_min)).mono'
    hm.aestronglyMeasurable ?_
  rw [surfaceMeasure_def]
  refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr hc_min)
    (Real.sqrt_le_sqrt (h_lo q hq))

lemma relaxedLimitWeight_lintegral_bounds
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hsurf : TubularSurfaceAssumptions V ξ) (hV : Continuous V) :
    0 < ∫⁻ q, relaxedLimitWeight V ξ q ∂(surfaceMeasure n m (implicitManifold ξ)) ∧
      ∫⁻ q, relaxedLimitWeight V ξ q ∂(surfaceMeasure n m (implicitManifold ξ)) ≠ ⊤ := by
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  constructor
  · rw [lintegral_pos_iff_support (measurable_relaxedLimitWeight hV hξ.smooth)]
    have hM_sub : implicitManifold ξ ⊆ Function.support (relaxedLimitWeight V ξ) := fun q hq ↦
      (relaxedLimitWeight_pos_of_mem hξ hq).ne'
    have hsurf_pos : 0 < surfaceMeasure n m (implicitManifold ξ) (implicitManifold ξ) := by
      rw [surfaceMeasure_def, Measure.restrict_apply hM_meas, inter_self,
        ← Measure.restrict_apply_univ, ← surfaceMeasure_def]
      exact surfaceMeasure_univ_pos hξ hM
    exact lt_of_lt_of_le hsurf_pos (measure_mono hM_sub)
  · have hint := integrable_relaxedLimitWeight_real hξ hsurf hV
    have hfin := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))).mp hint.hasFiniteIntegral
    simpa only [relaxedLimitWeight_def,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))] using hfin.ne

theorem isProbabilityMeasure_relaxedLimitMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hsurf : TubularSurfaceAssumptions V ξ) (hV : Continuous V) :
    IsProbabilityMeasure (relaxedLimitMeasure V ξ) := by
  rw [relaxedLimitMeasure_def]
  obtain ⟨hpos, htop⟩ := relaxedLimitWeight_lintegral_bounds hξ hM hsurf hV
  exact isProbabilityMeasure_normalizedDensityMeasure hpos htop

theorem isProbabilityMeasure_relaxedLimitMeasure_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : Continuous V) :
    IsProbabilityMeasure (relaxedLimitMeasure V ξ) :=
  isProbabilityMeasure_relaxedLimitMeasure hξ hM
    (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV) hV

/-- When `(gramMatrix ξ q).det` is constant on `implicitManifold ξ`, `relaxedLimitMeasure V ξ`
coincides with `targetMeasure V ξ`. -/
theorem relaxedLimitMeasure_eq_targetMeasure_of_det_const
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty) (hV : Continuous V)
    {c_det : ℝ} (hconst : ∀ q ∈ implicitManifold ξ, (gramMatrix ξ q).det = c_det) :
    relaxedLimitMeasure V ξ = targetMeasure V ξ := by
  obtain ⟨q₀, hq₀⟩ := hM
  have hc_pos : 0 < c_det := by rw [← hconst q₀ hq₀]; exact det_gramMatrix_pos_of_mem hξ hq₀
  let s : ℝ≥0∞ := ENNReal.ofReal (1 / Real.sqrt c_det)
  have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr hc_pos))).ne'
  have hs_top : s ≠ ⊤ := ENNReal.ofReal_ne_top
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have htw_meas : Measurable (targetWeight V) := by
    rw [show targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) from
      funext (targetWeight_def V)]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV.neg.measurable)
  have hae_eq : relaxedLimitWeight V ξ =ᵐ[μ_S] fun q ↦ s * targetWeight V q := by
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
    dsimp only
    rw [relaxedLimitWeight_def, targetWeight_def, hconst q hq,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hw_lim : ∫⁻ q, relaxedLimitWeight V ξ q ∂μ_S = s * ∫⁻ q, targetWeight V q ∂μ_S := by
    rw [lintegral_congr_ae hae_eq, lintegral_const_mul _ htw_meas]
  have hwd : (μ_S.withDensity fun q ↦ s * targetWeight V q) =
      s • μ_S.withDensity (targetWeight V) := by
    ext B hB
    rw [withDensity_apply _ hB, smul_apply, smul_eq_mul, withDensity_apply _ hB,
      ← lintegral_const_mul _ htw_meas]
  rw [relaxedLimitMeasure_def, targetMeasure_def, normalizedDensityMeasure_def,
    normalizedDensityMeasure_def, withDensity_congr_ae hae_eq, hwd, hw_lim,
    ENNReal.mul_inv (Or.inl hs0) (Or.inl hs_top), smul_smul, mul_comm s⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hs0 hs_top, mul_one]

/-- Exterior coercivity of `ξ` off every tubular neighborhood `tubularDomain (implicitManifold ξ) r`
(`r > 0`), guaranteeing exponential decay of `relaxedMeasure V ξ ε` away from `M`. -/
def ExteriorCoercive (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ α : ℝ, 0 < α ∧
    ∀ x ∉ tubularDomain (implicitManifold ξ) r, α ≤ ‖ξ x‖ ^ 2

lemma exteriorCoercive_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ExteriorCoercive ξ ↔
      ∀ r : ℝ, 0 < r → ∃ α : ℝ, 0 < α ∧
        ∀ x ∉ tubularDomain (implicitManifold ξ) r, α ≤ ‖ξ x‖ ^ 2 := by
  rfl

/-- Any continuous constraint `ξ` satisfying a positive lower bound `α₀ ≤ ‖ξ x‖²` for `‖x‖ ≥ R`
is exterior coercive off every `r`-tube. -/
theorem exteriorCoercive_of_norm_ge
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : Continuous ξ)
    (hinf : ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → α₀ ≤ ‖ξ x‖ ^ 2) :
    ExteriorCoercive ξ := by
  obtain ⟨α₀, hα₀, R, hR, hR_bd⟩ := hinf
  intro r hr
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ (tubularDomain (implicitManifold ξ) r)ᶜ
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isOpen_tubularDomain (implicitManifold ξ) r).isClosed_compl
  by_cases hK_ne : K.Nonempty
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ‖ξ x‖ ^ 2 := hξ.norm.pow 2
    obtain ⟨x_min, hx_min_K, hx_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
    have hx_not_M : x_min ∉ implicitManifold ξ := fun hmem ↦
      hx_min_K.2 (by rw [mem_tubularDomain_iff, infDist_zero_of_mem hmem]; exact hr)
    have hx_pos : 0 < ‖ξ x_min‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦
      hx_not_M ((mem_implicitManifold_iff).mpr h0))
    refine ⟨min α₀ (‖ξ x_min‖ ^ 2), lt_min hα₀ hx_pos, fun x hx ↦ ?_⟩
    by_cases hxR : ‖x‖ ≤ R
    · have hxK : x ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hxR, hx⟩
      exact (min_le_right _ _).trans (hx_min hxK)
    · exact (min_le_left _ _).trans (hR_bd x (le_of_not_ge hxR))
  · refine ⟨α₀, hα₀, fun x hx ↦ ?_⟩
    have hxR : R < ‖x‖ := by
      by_contra hle
      exact hK_ne ⟨x, by simpa [K, mem_closedBall, dist_zero_right] using not_lt.mp hle, hx⟩
    exact hR_bd x hxR.le

end LimitMeasureAndCoercivity

section LaplaceNormalAsymptotics

variable {n m : ℕ}

lemma exists_laplace_tube_radius
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) {τ_bd : ℝ} (hτ_bd : 0 < τ_bd) :
    ∃ τ₀ c_g : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ_bd ∧
      ENNReal.ofReal τ₀ ≤ federerReachEdist (implicitManifold ξ) ∧ 0 < c_g ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖normalGrad ξ q v‖ < τ₀ →
        ‖tangentHessianOp ξ q v‖ ≤ 1 / 2 ∧ 0 < tubularJac ξ q v ∧
        tubularJac ξ q v ≤ (3 / 2 : ℝ) ^ (n - m) * Real.sqrt (gramMatrix ξ q).det ∧
        (1 / 2 : ℝ) * ‖gramOp ξ q v‖ ≤ ‖ξ (normalBundleInv ξ (q, v))‖ ∧
        c_g * ‖v‖ ^ 2 ≤ ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2) := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  obtain ⟨τ_adm, hτ_adm, hreach_adm, hadm⟩ := exists_admissible_tube_radius hξ hamb hM
  obtain ⟨R₀, hR₀, C₁, hC₁, hrem⟩ :=
    norm_constraint_normalBundleInv_sub_gramOp_le_of_ambient hξ hamb
  have hden : 0 < 2 * (C₁ * (Real.sqrt m + 1)) := by positivity
  let τ₁ : ℝ := min τ_bd (min τ_adm R₀)
  let τ₀ : ℝ := min τ₁ (Real.sqrt c / (2 * (C₁ * (Real.sqrt m + 1))))
  have hτ₀ : 0 < τ₀ := lt_min (lt_min hτ_bd (lt_min hτ_adm hR₀))
    (div_pos (Real.sqrt_pos.mpr hc) hden)
  have hτ₀_bd : τ₀ ≤ τ_bd := (min_le_left _ _).trans (min_le_left _ _)
  have hτ₀_adm : τ₀ ≤ τ_adm :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₀_R₀ : τ₀ ≤ R₀ :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ₀, c ^ 2 / 4, hτ₀, hτ₀_bd, (ENNReal.ofReal_le_ofReal hτ₀_adm).trans hreach_adm,
    by positivity, fun q hq v hv ↦ ?_⟩
  obtain ⟨hE, hjac⟩ := hadm q hq v (hv.trans_le hτ₀_adm)
  have hdet_bounds := det_tangentJacobianOp_bounds hξ hq hE
  have hjac_le : tubularJac ξ q v ≤ (3 / 2 : ℝ) ^ (n - m) * Real.sqrt (gramMatrix ξ q).det := by
    rw [tubularJac_def, abs_of_pos (lt_of_lt_of_le (by positivity) hdet_bounds.1)]
    exact mul_le_mul_of_nonneg_right hdet_bounds.2.1 (Real.sqrt_nonneg _)
  have hgram_ge : c * ‖v‖ ≤ ‖gramOp ξ q v‖ := by
    have hsq : c * ‖v‖ ^ 2 ≤ ‖v‖ * ‖gramOp ξ q v‖ :=
      calc c * ‖v‖ ^ 2 ≤ ‖normalGrad ξ q v‖ ^ 2 := hlb q hq v
        _ = ⟪v, gramOp ξ q v⟫_ℝ := (inner_gramOp_self ξ q v).symm
        _ ≤ ‖v‖ * ‖gramOp ξ q v‖ := real_inner_le_norm _ _
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact le_of_mul_le_mul_left (by nlinarith) (norm_pos_iff.mpr hv0)
  have hng_le_gram : Real.sqrt c * ‖normalGrad ξ q v‖ ≤ ‖gramOp ξ q v‖ := by
    have hng_norm : ‖normalGrad ξ q v‖ ^ 2 ≤ ‖v‖ * ‖gramOp ξ q v‖ := by
      rw [← inner_gramOp_self]; exact real_inner_le_norm _ _
    have hv_sq : c * ‖normalGrad ξ q v‖ ^ 2 ≤ ‖gramOp ξ q v‖ ^ 2 :=
      calc c * ‖normalGrad ξ q v‖ ^ 2 ≤ c * (‖v‖ * ‖gramOp ξ q v‖) :=
            mul_le_mul_of_nonneg_left hng_norm hc.le
        _ = (c * ‖v‖) * ‖gramOp ξ q v‖ := by ring
        _ ≤ ‖gramOp ξ q v‖ * ‖gramOp ξ q v‖ := mul_le_mul_of_nonneg_right hgram_ge (norm_nonneg _)
        _ = ‖gramOp ξ q v‖ ^ 2 := (sq _).symm
    have hmul_sq : (Real.sqrt c * ‖normalGrad ξ q v‖) ^ 2 ≤ ‖gramOp ξ q v‖ ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hc.le]
    nlinarith [norm_nonneg (gramOp ξ q v), norm_nonneg (normalGrad ξ q v), Real.sqrt_nonneg c]
  have htail_le : C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖gramOp ξ q v‖ := by
    have hmul1 : C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖ ≤ Real.sqrt c / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (hv.le.trans (min_le_right _ _))
        (by positivity : 0 ≤ C₁ * (Real.sqrt m + 1))
      have hne : C₁ * (Real.sqrt m + 1) ≠ 0 := by positivity
      exact h1.trans_eq (by field_simp [hne])
    calc C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖ ^ 2
      _ = (C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q v‖) * ‖normalGrad ξ q v‖ := by ring
      _ ≤ (Real.sqrt c / 2) * ‖normalGrad ξ q v‖ := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _)
      _ = (1 / 2 : ℝ) * (Real.sqrt c * ‖normalGrad ξ q v‖) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖gramOp ξ q v‖ := mul_le_mul_of_nonneg_left hng_le_gram (by positivity)
  have hnorm_ge : (1 / 2 : ℝ) * ‖gramOp ξ q v‖ ≤ ‖ξ (normalBundleInv ξ (q, v))‖ := by
    have hsub := norm_sub_norm_le (gramOp ξ q v) (ξ (normalBundleInv ξ (q, v)))
    rw [norm_sub_rev] at hsub
    linarith [(hrem q hq v (hv.trans_le hτ₀_R₀)).trans htail_le]
  have hsq_ge : (c ^ 2 / 4) * ‖v‖ ^ 2 ≤ ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 := by
    have hlin : (c / 2) * ‖v‖ ≤ ‖ξ (normalBundleInv ξ (q, v))‖ := by
      calc (c / 2) * ‖v‖ = (1 / 2 : ℝ) * (c * ‖v‖) := by ring
        _ ≤ (1 / 2 : ℝ) * ‖gramOp ξ q v‖ := mul_le_mul_of_nonneg_left hgram_ge (by positivity)
        _ ≤ ‖ξ (normalBundleInv ξ (q, v))‖ := hnorm_ge
    calc (c ^ 2 / 4) * ‖v‖ ^ 2 = ((c / 2) * ‖v‖) ^ 2 := by ring
      _ ≤ ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 := by gcongr
  exact ⟨hE, hjac, hjac_le, hnorm_ge, hsq_ge⟩

lemma integrableOn_exp_neg_div_of_potential
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) volume := by
  refine hV.integrable_exp.mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (Real.continuous_exp.comp
      (hV.smooth.continuous.neg.sub ((hξ.norm.pow 2).div_const ε))).aestronglyMeasurable
  · simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    linarith [div_nonneg (sq_nonneg ‖ξ x‖) hε.le]

lemma integrable_mul_exp_neg_div_of_bdd
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    {B : ℝ} (hg_bd : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ g x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) volume := by
  have hint := (integrableOn_exp_neg_div_of_potential hV hξ hε).const_mul (max B 0)
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (hg_meas.mul (Real.continuous_exp.comp
      (hV.smooth.continuous.neg.sub ((hξ.norm.pow 2).div_const ε))).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right ((hg_bd x).trans (le_max_left _ _)) (Real.exp_pos _).le

lemma relaxedNormalizer_lintegral_eq
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ x, relaxedWeight V ξ ε x ∂volume).toReal = relaxedNormalizer V ξ ε ∧
      ∫⁻ x, relaxedWeight V ξ ε x ∂volume = ENNReal.ofReal (relaxedNormalizer V ξ ε) := by
  have hint := integrableOn_exp_neg_div_of_potential hV hξ hε
  have hl : ∫⁻ x, relaxedWeight V ξ ε x ∂volume = ENNReal.ofReal (relaxedNormalizer V ξ ε) := by
    rw [relaxedNormalizer_def, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    simp_rw [relaxedWeight_def]
  exact ⟨by rw [hl, ENNReal.toReal_ofReal (relaxedNormalizer_pos hV hξ hε).le], hl⟩

lemma setIntegral_compl_exp_neg_div_le
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ)
    {r α : ℝ} (hα_bd : ∀ x ∉ tubularDomain (implicitManifold ξ) r, α ≤ ‖ξ x‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ,
      Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume ≤
      Real.exp (-α / ε) * ∫ x, Real.exp (-V x) ∂volume := by
  have hint_all := integrableOn_exp_neg_div_of_potential hV hξ hε
  have hT_meas := (measurableSet_tubularDomain (implicitManifold ξ) r).compl
  have hmono : ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ,
      Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume ≤
      ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ,
        Real.exp (-α / ε) * Real.exp (-V x) ∂volume := by
    refine setIntegral_mono_on hint_all.integrableOn
      ((hV.integrable_exp.const_mul _).integrableOn) hT_meas fun x hx ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have h1 := div_le_div_of_nonneg_right (hα_bd x hx) hε.le
      rw [neg_div]; linarith)
  have hnonneg : ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ, Real.exp (-V x) ∂volume ≤
      ∫ x, Real.exp (-V x) ∂volume :=
    setIntegral_le_integral hV.integrable_exp
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  calc ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume
    _ ≤ ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ,
          Real.exp (-α / ε) * Real.exp (-V x) ∂volume := hmono
    _ = Real.exp (-α / ε) *
          ∫ x in (tubularDomain (implicitManifold ξ) r)ᶜ, Real.exp (-V x) ∂volume :=
        integral_const_mul _ _
    _ ≤ Real.exp (-α / ε) * ∫ x, Real.exp (-V x) ∂volume :=
        mul_le_mul_of_nonneg_left hnonneg (Real.exp_pos _).le

lemma tendsto_exp_neg_div_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) (p : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-α / ε) / ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (t / α) ^ p * Real.exp (-t)) atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ (t / α) ^ p * Real.exp (-t)) =ᶠ[atTop]
        fun t ↦ α ^ (-p) * (t ^ p * Real.exp (-1 * t)) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (inv_nonneg.mpr hα.le),
        Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]
      ring_nf
    rw [tendsto_congr' heq]
    simpa [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 one_pos).const_mul (α ^ (-p))
  have hcomp := hlim.comp (Filter.Tendsto.const_mul_atTop hα tendsto_inv_nhdsGT_zero)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hα_ne : α ≠ 0 := hα.ne'
  rw [Function.comp_apply, show α * ε⁻¹ / α = ε⁻¹ by field_simp [hα_ne, hε.ne'],
    Real.inv_rpow hε.le, inv_mul_eq_div]
  ring_nf

lemma setIntegral_rescaled_normal {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {τ ε : ℝ} (hε : 0 < ε) :
    (∫ v in {v : EuclideanSpace ℝ (Fin m) | ‖L v‖ < τ}, f v ∂volume) / ε ^ ((m : ℝ) / 2) =
      ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖L (Real.sqrt ε • w)‖ < τ},
        f (Real.sqrt ε • w) ∂volume := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  let s : Set (EuclideanSpace ℝ (Fin m)) := {w | ‖L (Real.sqrt ε • w)‖ < τ}
  have himg : Real.sqrt ε • s = {v : EuclideanSpace ℝ (Fin m) | ‖L v‖ < τ} := by
    ext v
    simp only [s, mem_smul_set, mem_ofPred]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      refine ⟨(Real.sqrt ε)⁻¹ • v, ?_, ?_⟩
      · simpa [smul_smul, mul_inv_cancel₀ hsq_pos.ne'] using hv
      · simp [smul_smul, mul_inv_cancel₀ hsq_pos.ne']
  have hsc := Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) f s hsq_pos
  rw [himg, finrank_euclideanSpace_fin] at hsc
  have hpow : (Real.sqrt ε) ^ m = ε ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
    congr 1; ring
  rw [hsc, hpow, smul_eq_mul, inv_mul_eq_div]

private lemma measurable_rescaled_fiber_fun
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hV : Continuous V)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    {τ₀ ε : ℝ} (k : ℕ) :
    Measurable ({p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 (Real.sqrt ε • p.2)‖ < τ₀}.indicator
      fun p ↦ ‖p.2‖ ^ k * (tubularJac ξ p.1 (Real.sqrt ε • p.2) *
        (φ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) *
          Real.exp (-V (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) -
            ‖ξ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2))‖ ^ 2 / ε)))) := by
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  let S_ε : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 (Real.sqrt ε • p.2)‖ < τ₀}
  have hsc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      Real.sqrt ε • p.2 :=
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      Real.sqrt ε).smul continuous_snd
  have hng : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      normalGrad ξ p.1 (Real.sqrt ε • p.2) :=
    ((continuous_normalGrad hξ.smooth).comp continuous_fst).clm_apply hsc
  have hS_meas : MeasurableSet S_ε :=
    (hM_meas.preimage measurable_fst).inter (hng.norm.measurable measurableSet_Iio)
  have hjac_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      tubularJac ξ p.1 (Real.sqrt ε • p.2)) (implicitManifold ξ ×ˢ univ) :=
    (continuousOn_tubularJac hξ).comp (continuousOn_fst.prodMk hsc.continuousOn)
      fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hjac_meas : Measurable (S_ε.indicator fun p ↦ tubularJac ξ p.1 (Real.sqrt ε • p.2)) := by
    have hind := measurable_indicator_of_continuousOn (hM_meas.prod MeasurableSet.univ) hjac_cont
    have heq : S_ε.indicator (fun p ↦ tubularJac ξ p.1 (Real.sqrt ε • p.2)) =
        S_ε.indicator ((implicitManifold ξ ×ˢ univ).indicator fun p ↦
          tubularJac ξ p.1 (Real.sqrt ε • p.2)) := by
      ext p; by_cases hp : p ∈ S_ε
      · rw [indicator_of_mem hp, indicator_of_mem hp,
          indicator_of_mem (show p ∈ implicitManifold ξ ×ˢ univ from ⟨hp.1, mem_univ _⟩)]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    rw [heq]; exact hind.indicator hS_meas
  have hnb_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      normalBundleInv ξ (p.1, Real.sqrt ε • p.2) := by
    simp_rw [normalBundleInv_def]
    exact continuous_fst.add hng
  have hrest_meas : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖p.2‖ ^ k * (φ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) *
        Real.exp (-V (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) -
          ‖ξ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2))‖ ^ 2 / ε)) :=
    (continuous_snd.norm.pow k).measurable.mul
      ((hφ.comp hnb_cont).measurable.mul
        ((Real.continuous_exp.comp ((hV.comp hnb_cont).neg.sub
          (((hξ.smooth.continuous.comp hnb_cont).norm.pow 2).div_const ε))).measurable))
  have heq : S_ε.indicator (fun p ↦ ‖p.2‖ ^ k * (tubularJac ξ p.1 (Real.sqrt ε • p.2) *
      (φ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) *
        Real.exp (-V (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) -
          ‖ξ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2))‖ ^ 2 / ε)))) =
      fun p ↦ S_ε.indicator (fun p ↦ tubularJac ξ p.1 (Real.sqrt ε • p.2)) p *
        S_ε.indicator (fun p ↦ ‖p.2‖ ^ k * (φ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) *
          Real.exp (-V (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) -
            ‖ξ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2))‖ ^ 2 / ε))) p := by
    ext p; by_cases hp : p ∈ S_ε
    · simp only [indicator_of_mem hp]; ring
    · simp [hp]
  rw [heq]
  exact hjac_meas.mul (hrest_meas.indicator hS_meas)

lemma tendsto_norm_rescaled_fibers
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hV : PotentialAssumptions V)
    (hgrad : ∃ B_grad > 0, ∀ q ∈ implicitManifold ξ, ‖fderiv ℝ ξ q‖ ≤ B_grad)
    {τ₀ c_g : ℝ} (hτ₀ : 0 < τ₀) (hc_g : 0 < c_g)
    (hτ₀_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ₀ →
      0 < tubularJac ξ q v ∧
      tubularJac ξ q v ≤ (3 / 2 : ℝ) ^ (n - m) * Real.sqrt (gramMatrix ξ q).det ∧
      c_g * ‖v‖ ^ 2 ≤ ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2)
    {g_dom : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_int : Integrable g_dom (surfaceMeasure n m (implicitManifold ξ)))
    (hg_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ₀ → Real.exp (-V (normalBundleInv ξ (q, v))) ≤ g_dom q)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    {M_φ : ℝ} (hM_φ : ∀ x, |φ x| ≤ M_φ) (k : ℕ) (hk : k = 0 ∨ k = 2) :
    Tendsto (fun ε : ℝ ↦
      (∫ q, ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀},
        ‖Real.sqrt ε • w‖ ^ k * (tubularJac ξ q (Real.sqrt ε • w) *
          (φ (normalBundleInv ξ (q, Real.sqrt ε • w)) *
            Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
              ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)))
        ∂volume ∂(surfaceMeasure n m (implicitManifold ξ))) / ε ^ ((k : ℝ) / 2))
      (𝓝[>] 0)
      (𝓝 (∫ q, (∫ w : EuclideanSpace ℝ (Fin m),
        ‖w‖ ^ k * ((Real.sqrt (gramMatrix ξ q).det * φ q * Real.exp (-V q)) *
          Real.exp (-‖gramOp ξ q w‖ ^ 2)) ∂volume)
        ∂(surfaceMeasure n m (implicitManifold ξ)))) := by
  classical
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have : SigmaFinite μ_S := sigmaFinite_surfaceMeasure_implicitManifold hξ
  let μ_prod : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := μ_S.prod volume
  obtain ⟨_, c_max, hc_min, hc_minmax, hG_bd⟩ := gram_det_bounds_of_fderiv_bound hξ hgrad
  have hc_max_pos : 0 < c_max := hc_min.trans_le hc_minmax
  let M_Φ : ℝ := max M_φ 0
  let C_dom : ℝ := ((3 / 2 : ℝ) ^ (n - m) * Real.sqrt c_max) * M_Φ
  have hC_dom_nn : 0 ≤ C_dom := by positivity
  let bound : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ (C_dom * ‖g_dom p.1‖) * (‖p.2‖ ^ k * Real.exp (-c_g * ‖p.2‖ ^ 2))
  have hbound_int_w : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
      ‖w‖ ^ k * Real.exp (-c_g * ‖w‖ ^ 2)) volume := by
    rcases hk with rfl | rfl
    · simpa using integrable_exp_neg_const_mul_norm_sq hc_g
    · simpa using integrable_norm_sq_mul_exp_neg_const_mul_norm_sq hc_g
  have hbound_int : Integrable bound μ_prod := (hg_int.norm.const_mul C_dom).mul_prod hbound_int_w
  let S_ε (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 (Real.sqrt ε • p.2)‖ < τ₀}
  let F : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun ε p ↦
    (S_ε ε).indicator (fun p ↦ ‖p.2‖ ^ k * (tubularJac ξ p.1 (Real.sqrt ε • p.2) *
      (φ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) *
        Real.exp (-V (normalBundleInv ξ (p.1, Real.sqrt ε • p.2)) -
          ‖ξ (normalBundleInv ξ (p.1, Real.sqrt ε • p.2))‖ ^ 2 / ε)))) p
  let f₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    (implicitManifold ξ ×ˢ univ).indicator fun p ↦
      ‖p.2‖ ^ k * ((Real.sqrt (gramMatrix ξ p.1).det * φ p.1 * Real.exp (-V p.1)) *
        Real.exp (-‖gramOp ξ p.1 p.2‖ ^ 2))
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hm_ε : ∀ ε : ℝ, Measurable (F ε) := fun _ ↦
    measurable_rescaled_fiber_fun hξ hV.smooth.continuous hφ_cont k
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) μ_prod :=
    Filter.Eventually.of_forall fun ε ↦ (hm_ε ε).aestronglyMeasurable
  have hpt_bd : ∀ {ε : ℝ}, 0 < ε → ∀ q w, ‖F ε (q, w)‖ ≤ bound (q, w) := by
    intro ε hε q w
    rw [Real.norm_eq_abs]
    by_cases hqw : (q, w) ∈ S_ε ε
    · simp only [F, indicator_of_mem hqw]
      obtain ⟨hjac_pos, hjac_le, hsq_ge⟩ := hτ₀_bd q hqw.1 (Real.sqrt ε • w) hqw.2
      have hjac_bd : tubularJac ξ q (Real.sqrt ε • w) ≤
          (3 / 2 : ℝ) ^ (n - m) * Real.sqrt c_max :=
        hjac_le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hG_bd q hqw.1).2)
          (by positivity))
      have hns : ‖Real.sqrt ε • w‖ ^ 2 = ε * ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
      rw [hns] at hsq_ge
      have hexp_bd : Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
          ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε) ≤
          ‖g_dom q‖ * Real.exp (-c_g * ‖w‖ ^ 2) := by
        have hV_bd : Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w))) ≤ ‖g_dom q‖ :=
          (hg_bd q hqw.1 (Real.sqrt ε • w) hqw.2).trans (le_abs_self _)
        have hξ_bd : Real.exp (-(‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)) ≤
            Real.exp (-c_g * ‖w‖ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv : c_g * ‖w‖ ^ 2 ≤ ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε :=
            (le_div_iff₀ hε).mpr (by linarith)
          linarith
        rw [sub_eq_add_neg, Real.exp_add]
        exact mul_le_mul hV_bd hξ_bd (Real.exp_pos _).le (norm_nonneg _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg w) k),
        abs_of_pos hjac_pos, abs_of_pos (Real.exp_pos _)]
      have hφ_bd : |φ (normalBundleInv ξ (q, Real.sqrt ε • w))| ≤ M_Φ :=
        (hM_φ _).trans (le_max_left _ _)
      calc ‖w‖ ^ k * (tubularJac ξ q (Real.sqrt ε • w) *
            (|φ (normalBundleInv ξ (q, Real.sqrt ε • w))| *
              Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
                ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)))
        _ ≤ ‖w‖ ^ k * (((3 / 2 : ℝ) ^ (n - m) * Real.sqrt c_max) *
              (M_Φ * (‖g_dom q‖ * Real.exp (-c_g * ‖w‖ ^ 2)))) := by gcongr
        _ = bound (q, w) := by simp [bound, C_dom]; ring
    · rw [show F ε (q, w) = 0 from indicator_of_notMem hqw _, abs_zero]
      exact mul_nonneg (mul_nonneg hC_dom_nn (norm_nonneg _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) k) (Real.exp_pos _).le)
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ_prod, ‖F ε p‖ ≤ bound p := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact Filter.Eventually.of_forall fun p ↦ hpt_bd hε p.1 p.2
  have hF_lim : ∀ᵐ p ∂μ_prod, Tendsto (fun ε ↦ F ε p) (𝓝[>] 0) (𝓝 (f₀ p)) := by
    refine Filter.Eventually.of_forall fun ⟨q, w⟩ ↦ ?_
    by_cases hq : q ∈ implicitManifold ξ
    · have hsqrt_0 : Tendsto (fun ε : ℝ ↦ Real.sqrt ε • w) (𝓝[>] (0 : ℝ))
          (𝓝 (0 : EuclideanSpace ℝ (Fin m))) := by
        simpa using (Real.continuous_sqrt.continuousWithinAt.tendsto.smul
          (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ w) (𝓝[>] 0) (𝓝 w)))
      have hng_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀ := by
        have h0 : Tendsto (fun ε : ℝ ↦ ‖normalGrad ξ q (Real.sqrt ε • w)‖) (𝓝[>] 0) (𝓝 0) := by
          simpa using (((normalGrad ξ q).continuous.continuousAt.tendsto.comp hsqrt_0).norm)
        exact h0.eventually (gt_mem_nhds hτ₀)
      have hF_ev : (fun ε ↦ F ε (q, w)) =ᶠ[𝓝[>] 0] fun ε ↦
          ‖w‖ ^ k * (tubularJac ξ q (Real.sqrt ε • w) *
            (φ (normalBundleInv ξ (q, Real.sqrt ε • w)) *
              Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
                ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε))) :=
        hng_ev.mono fun ε hng ↦ indicator_of_mem (show (q, w) ∈ S_ε ε from ⟨hq, hng⟩) _
      rw [tendsto_congr' hF_ev]
      have hjac_lim : Tendsto (fun ε ↦ tubularJac ξ q (Real.sqrt ε • w))
          (𝓝[>] 0) (𝓝 (Real.sqrt (gramMatrix ξ q).det)) := by
        have hc : Continuous fun v ↦ tubularJac ξ q v :=
          (continuousOn_tubularJac hξ).comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨hq, mem_univ _⟩
        have hlim := (hc.continuousAt (x := 0)).tendsto.comp hsqrt_0
        rw [tubularJac_zero] at hlim
        exact hlim
      have hnb_0 : Tendsto (fun ε ↦ normalBundleInv ξ (q, Real.sqrt ε • w)) (𝓝[>] 0) (𝓝 q) := by
        have hc : Continuous fun v ↦ normalBundleInv ξ (q, v) := by
          rw [show (fun v ↦ normalBundleInv ξ (q, v)) = fun v ↦ q + normalGrad ξ q v from
            funext fun _ ↦ normalBundleInv_def ξ _]
          exact continuous_const.add (normalGrad ξ q).continuous
        have hlim := (hc.continuousAt (x := 0)).tendsto.comp hsqrt_0
        rw [normalBundleInv_zero] at hlim
        exact hlim
      have hξ_lim : Tendsto (fun ε ↦ ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)
          (𝓝[>] 0) (𝓝 (‖gramOp ξ q w‖ ^ 2)) := by
        obtain ⟨R₀, hR₀, C₁, _, hrem⟩ :=
          norm_constraint_normalBundleInv_sub_gramOp_le_of_ambient hξ hamb
        have hng_R0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖normalGrad ξ q (Real.sqrt ε • w)‖ < R₀ := by
          have h0 : Tendsto (fun ε : ℝ ↦ ‖normalGrad ξ q (Real.sqrt ε • w)‖) (𝓝[>] 0) (𝓝 0) := by
            simpa using (((normalGrad ξ q).continuous.continuousAt.tendsto.comp hsqrt_0).norm)
          exact h0.eventually (gt_mem_nhds hR₀)
        have hd_lim : Tendsto (fun ε : ℝ ↦
            (Real.sqrt ε)⁻¹ • ξ (normalBundleInv ξ (q, Real.sqrt ε • w)))
            (𝓝[>] 0) (𝓝 (gramOp ξ q w)) := by
          rw [Metric.tendsto_nhds]
          intro δ hδ
          have hε_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q w‖ ^ 2 * Real.sqrt ε < δ := by
            have hlim : Tendsto (fun ε : ℝ ↦
                (C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q w‖ ^ 2) * Real.sqrt ε)
                (𝓝[>] 0) (𝓝 0) := by
              simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
                nhdsWithin_le_nhds).const_mul (C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q w‖ ^ 2)
            exact hlim.eventually (gt_mem_nhds hδ)
          filter_upwards [self_mem_nhdsWithin, hng_R0, hε_small] with ε (hε : 0 < ε) hR hδ_bd
          have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
          have hng_sc : ‖normalGrad ξ q (Real.sqrt ε • w)‖ ^ 2 = ε * ‖normalGrad ξ q w‖ ^ 2 := by
            rw [map_smul, norm_smul, Real.norm_of_nonneg hsq.le, mul_pow, Real.sq_sqrt hε.le]
          rw [dist_eq_norm]
          calc ‖(Real.sqrt ε)⁻¹ • ξ (normalBundleInv ξ (q, Real.sqrt ε • w)) - gramOp ξ q w‖
            _ = ‖(Real.sqrt ε)⁻¹ • (ξ (normalBundleInv ξ (q, Real.sqrt ε • w)) -
                  gramOp ξ q (Real.sqrt ε • w))‖ := by
                rw [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul]
            _ = (Real.sqrt ε)⁻¹ *
                  ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w)) - gramOp ξ q (Real.sqrt ε • w)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq.le)]
            _ ≤ (Real.sqrt ε)⁻¹ * (C₁ * (Real.sqrt m + 1) * (ε * ‖normalGrad ξ q w‖ ^ 2)) := by
                gcongr; rw [← hng_sc]; exact hrem q hq (Real.sqrt ε • w) hR
            _ = C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q w‖ ^ 2 * Real.sqrt ε := by
                rw [show C₁ * (Real.sqrt m + 1) * (ε * ‖normalGrad ξ q w‖ ^ 2) =
                      Real.sqrt ε * (C₁ * (Real.sqrt m + 1) * ‖normalGrad ξ q w‖ ^ 2 *
                        Real.sqrt ε) by nlinarith [Real.sq_sqrt hε.le],
                  ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
            _ < δ := hδ_bd
        refine (hd_lim.norm.pow 2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq.le), mul_pow, inv_pow,
          Real.sq_sqrt hε.le, inv_mul_eq_div]
      have hexp_lim : Tendsto (fun ε ↦
          Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
            ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε))
          (𝓝[>] 0) (𝓝 (Real.exp (-V q) * Real.exp (-‖gramOp ξ q w‖ ^ 2))) := by
        have heq : (fun ε ↦ Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
            ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)) =
            fun ε ↦ Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w))) *
              Real.exp (-(‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)) :=
          funext fun ε ↦ by rw [← Real.exp_add, sub_eq_add_neg]
        rw [heq]
        exact (Real.continuous_exp.continuousAt.tendsto.comp
          (hV.smooth.continuous.continuousAt.neg.tendsto.comp hnb_0)).mul
          (Real.continuous_exp.continuousAt.tendsto.comp hξ_lim.neg)
      have htot := (tendsto_const_nhds (x := ‖w‖ ^ k)).mul
        (hjac_lim.mul ((hφ_cont.continuousAt.tendsto.comp hnb_0).mul hexp_lim))
      have hf₀_eq : f₀ (q, w) =
          ‖w‖ ^ k * (Real.sqrt (gramMatrix ξ q).det *
            (φ q * (Real.exp (-V q) * Real.exp (-‖gramOp ξ q w‖ ^ 2)))) := by
        have hmem : (q, w) ∈ implicitManifold ξ ×ˢ univ := ⟨hq, mem_univ _⟩
        simp only [f₀, indicator_of_mem hmem]
        ring
      rw [hf₀_eq]
      exact htot
    · have h0 : ∀ ε, F ε (q, w) = 0 := fun ε ↦
        indicator_of_notMem (show (q, w) ∉ S_ε ε from fun h ↦ hq h.1) _
      have h0' : f₀ (q, w) = 0 :=
        indicator_of_notMem (show (q, w) ∉ implicitManifold ξ ×ˢ univ from fun h ↦ hq h.1) _
      simp [h0, h0']
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ_prod)
    bound hF_meas hF_bound hbound_int hF_lim
  have hres : (fun ε : ℝ ↦
      (∫ q, ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀},
        ‖Real.sqrt ε • w‖ ^ k * (tubularJac ξ q (Real.sqrt ε • w) *
          (φ (normalBundleInv ξ (q, Real.sqrt ε • w)) *
            Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
              ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)))
        ∂volume ∂μ_S) / ε ^ ((k : ℝ) / 2)) =ᶠ[𝓝[>] 0] fun ε ↦ ∫ p, F ε p ∂μ_prod := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpow_k : ∀ w : EuclideanSpace ℝ (Fin m),
        ‖Real.sqrt ε • w‖ ^ k / ε ^ ((k : ℝ) / 2) = ‖w‖ ^ k := fun w ↦ by
      rcases hk with rfl | rfl
      · simp
      · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow,
          Real.sq_sqrt hε.le, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
        field_simp [hε.ne']
    have hbound_ε : Integrable (F ε) μ_prod := hbound_int.mono'
      (hm_ε ε).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ hpt_bd hε p.1 p.2)
    rw [MeasureTheory.integral_prod (F ε) hbound_ε, ← integral_div]
    refine integral_congr_ae ?_
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
    have hsc_w : Continuous fun w : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt ε • w :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin m) ↦ Real.sqrt ε).smul
        continuous_id
    have hW_meas : MeasurableSet {w : EuclideanSpace ℝ (Fin m) |
        ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀} :=
      (isOpen_lt ((normalGrad ξ q).continuous.comp hsc_w).norm continuous_const).measurableSet
    have heq_div : (fun w ↦ F ε (q, w)) =
        {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀}.indicator
          fun w ↦ (‖Real.sqrt ε • w‖ ^ k * (tubularJac ξ q (Real.sqrt ε • w) *
            (φ (normalBundleInv ξ (q, Real.sqrt ε • w)) *
              Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
                ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)))) / ε ^ ((k : ℝ) / 2) := by
      ext w
      by_cases hw : ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀
      · rw [show F ε (q, w) = _ from indicator_of_mem (show (q, w) ∈ S_ε ε from ⟨hq, hw⟩) _,
          indicator_of_mem (show w ∈ _ from hw), ← hpow_k w]
        ring
      · rw [show F ε (q, w) = 0 from
            indicator_of_notMem (show (q, w) ∉ S_ε ε from fun h ↦ hw h.2) _,
          indicator_of_notMem (show w ∉ _ from hw)]
    dsimp only
    rw [← integral_div, ← integral_indicator hW_meas]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ (congrFun heq_div w).symm)
  have hlim_eq : ∫ p, f₀ p ∂μ_prod =
      ∫ q, (∫ w : EuclideanSpace ℝ (Fin m),
        ‖w‖ ^ k * ((Real.sqrt (gramMatrix ξ q).det * φ q * Real.exp (-V q)) *
          Real.exp (-‖gramOp ξ q w‖ ^ 2)) ∂volume) ∂μ_S := by
    have hf₀_int : Integrable f₀ μ_prod := by
      refine hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
        (fun ε ↦ (hm_ε ε).aestronglyMeasurable) hF_lim) ?_
      filter_upwards [hF_lim] with p hp
      have hbd_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖F ε p‖ ≤ bound p := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact hpt_bd hε p.1 p.2
      exact le_of_tendsto hp.norm hbd_ev
    rw [MeasureTheory.integral_prod f₀ hf₀_int]
    refine integral_congr_ae ?_
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦
      indicator_of_mem (show (q, w) ∈ implicitManifold ξ ×ˢ univ from ⟨hq, mem_univ _⟩) _)
  rw [← hlim_eq]
  exact hdct.congr' hres.symm

/-- **Laplace Normal-Coordinate Asymptotic Theorem**: under `ConstraintAssumptions ξ`,
`AmbientHessianAssumptions ξ`, nonempty `M = implicitManifold ξ`, `PotentialAssumptions V`,
`TubularSurfaceAssumptions V ξ`, and `ExteriorCoercive ξ`, for every bounded continuous
`φ : ℝ^n → ℝ`,
`ε^(-m/2) ∫ φ(x) exp(-V(x) - ‖ξ(x)‖² / ε) dx → π^(m/2) ∫_M φ(q) exp(-V(q)) / √(det G(q)) σ_M(dq)`
as `ε → 0⁺`. -/
theorem tendsto_integral_exp_neg_div_rpow
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ)
    {M_φ : ℝ} (hM_φ : ∀ x, |φ x| ≤ M_φ) :
    Tendsto (fun ε : ℝ ↦
      (∫ x : EuclideanSpace ℝ (Fin n),
        φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2))
      (𝓝[>] 0)
      (𝓝 (Real.pi ^ ((m : ℝ) / 2) *
        ∫ q, φ q * (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det)
          ∂(surfaceMeasure n m (implicitManifold ξ)))) := by
  obtain ⟨τ_dom, hτ_dom, g_dom, hg_int, hg_bd⟩ := hsurf.normal_exp_dominated
  obtain ⟨τ₀, c_g, hτ₀, hτ₀_dom, hreach₀, hc_g, hτ₀_prop⟩ :=
    exists_laplace_tube_radius hξ hamb hM (lt_min one_pos hτ_dom)
  obtain ⟨α, hα, hα_bd⟩ := hcoer τ₀ hτ₀
  let T₀ := tubularDomain (implicitManifold ξ) τ₀
  have hT₀_meas : MeasurableSet T₀ := measurableSet_tubularDomain _ _
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hint_all : ∀ {ε : ℝ}, 0 < ε →
      Integrable (fun x ↦ φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) volume := fun {ε} hε ↦
    integrable_mul_exp_neg_div_of_bdd hV hξ.smooth.continuous hε hφ_cont.measurable hM_φ
  have hsplit : (fun ε : ℝ ↦
      (∫ x, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2)) =ᶠ[𝓝[>] 0]
      fun ε ↦ (∫ x in T₀, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2) +
        (∫ x in T₀ᶜ, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← add_div, add_comm, setIntegral_compl hT₀_meas (hint_all hε), sub_add_cancel]
  have htail_lim : Tendsto (fun ε : ℝ ↦
      (∫ x in T₀ᶜ, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2))
      (𝓝[>] 0) (𝓝 0) := by
    let C_tail : ℝ := max M_φ 0 * ∫ x, Real.exp (-V x) ∂volume
    have hbd_tail : ∀ ε ∈ Ioi (0 : ℝ),
        ‖(∫ x in T₀ᶜ, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2)‖ ≤
          C_tail * (Real.exp (-α / ε) / ε ^ ((m : ℝ) / 2)) := by
      intro ε (hε : 0 < ε)
      have hnorm_le : ‖∫ x in T₀ᶜ, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume‖ ≤
          C_tail * Real.exp (-α / ε) :=
        calc ‖∫ x in T₀ᶜ, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume‖
          _ ≤ ∫ x in T₀ᶜ, ‖φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in T₀ᶜ, max M_φ 0 * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume := by
              refine setIntegral_mono_on (hint_all hε).norm.integrableOn
                (((integrableOn_exp_neg_div_of_potential hV hξ.smooth.continuous hε).const_mul
                  (max M_φ 0)).integrableOn) hT₀_meas.compl fun x _ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right ((hM_φ x).trans (le_max_left _ _))
                (Real.exp_pos _).le
          _ = max M_φ 0 * ∫ x in T₀ᶜ, Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume :=
              integral_const_mul _ _
          _ ≤ max M_φ 0 * (Real.exp (-α / ε) * ∫ x, Real.exp (-V x) ∂volume) :=
              mul_le_mul_of_nonneg_left
                (setIntegral_compl_exp_neg_div_le hV hξ.smooth.continuous hα_bd hε)
                (le_max_right _ _)
          _ = C_tail * Real.exp (-α / ε) := by simp [C_tail]; ring
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hε _)]
      calc |∫ x in T₀ᶜ, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume| / ε ^ ((m : ℝ) / 2)
        _ ≤ (C_tail * Real.exp (-α / ε)) / ε ^ ((m : ℝ) / 2) :=
            div_le_div_of_nonneg_right hnorm_le (Real.rpow_pos_of_pos hε _).le
        _ = C_tail * (Real.exp (-α / ε) / ε ^ ((m : ℝ) / 2)) := by ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun ε : ℝ ↦
      C_tail * (Real.exp (-α / ε) / ε ^ ((m : ℝ) / 2)))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε; exact hbd_tail ε hε
    · simpa [mul_zero] using
        (tendsto_exp_neg_div_rpow_nhdsGT_zero hα ((m : ℝ) / 2)).const_mul C_tail
  have htube_lim := tendsto_norm_rescaled_fibers hξ hamb hV hsurf.gradient_bound hτ₀ hc_g
    (fun q hq v hv ↦ ⟨(hτ₀_prop q hq v hv).2.1, (hτ₀_prop q hq v hv).2.2.1,
      (hτ₀_prop q hq v hv).2.2.2.2⟩) hg_int
    (fun q hq v hv ↦ hg_bd q hq v (hv.trans_le (hτ₀_dom.trans (min_le_right _ _))))
    hφ_cont hM_φ 0 (Or.inl rfl)
  have htube_eq : (fun ε : ℝ ↦
      (∫ x in T₀, φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) ∂volume) / ε ^ ((m : ℝ) / 2)) =ᶠ[𝓝[>] 0]
      fun ε ↦ (∫ q, ∫ w in {w : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q (Real.sqrt ε • w)‖ < τ₀},
        ‖Real.sqrt ε • w‖ ^ 0 * (tubularJac ξ q (Real.sqrt ε • w) *
          (φ (normalBundleInv ξ (q, Real.sqrt ε • w)) *
            Real.exp (-V (normalBundleInv ξ (q, Real.sqrt ε • w)) -
              ‖ξ (normalBundleInv ξ (q, Real.sqrt ε • w))‖ ^ 2 / ε)))
        ∂volume ∂μ_S) / ε ^ (((0 : ℕ) : ℝ) / 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    let g_ε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ φ x * Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)
    have hdis := setIntegral_tubularDomain_eq hξ hM hτ₀ hreach₀
      (fun q hq v hv ↦ (hτ₀_prop q hq v hv).2.1) (g := g_ε)
      (hφ_cont.measurable.mul (Real.continuous_exp.comp
        (hV.smooth.continuous.neg.sub ((hξ.smooth.continuous.norm.pow 2).div_const ε))).measurable)
      (hint_all hε).integrableOn
    change (∫ x in T₀, g_ε x ∂volume) / ε ^ ((m : ℝ) / 2) = _
    rw [hdis, ← integral_div]
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, div_one, pow_zero, one_mul]
    refine integral_congr_ae ?_
    change (fun q ↦ (∫ v in {v | ‖normalGrad ξ q v‖ < τ₀},
        tubularJac ξ q v * g_ε (normalBundleInv ξ (q, v)) ∂volume) / ε ^ ((m : ℝ) / 2)) =ᵐ[μ_S] _
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    exact (ae_restrict_iff' hM_meas).mpr
      (Filter.Eventually.of_forall fun q _ ↦ setIntegral_rescaled_normal hε)
  have hlim_val : (∫ q, (∫ w : EuclideanSpace ℝ (Fin m),
        ‖w‖ ^ 0 * ((Real.sqrt (gramMatrix ξ q).det * φ q * Real.exp (-V q)) *
          Real.exp (-‖gramOp ξ q w‖ ^ 2)) ∂volume) ∂μ_S) =
      Real.pi ^ ((m : ℝ) / 2) *
        ∫ q, φ q * (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) ∂μ_S := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    refine (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun q hq ↦ ?_)
    simp only [pow_zero, one_mul, integral_const_mul, integral_exp_neg_norm_gramOp_sq hξ hq]
    have hdet_pos : 0 < (gramMatrix ξ q).det := det_gramMatrix_pos_of_mem hξ hq
    have hs : Real.sqrt (gramMatrix ξ q).det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    have hsq_eq : Real.sqrt (gramMatrix ξ q).det / (gramMatrix ξ q).det =
        1 / Real.sqrt (gramMatrix ξ q).det :=
      calc Real.sqrt (gramMatrix ξ q).det / (gramMatrix ξ q).det
        _ = Real.sqrt (gramMatrix ξ q).det /
              (Real.sqrt (gramMatrix ξ q).det * Real.sqrt (gramMatrix ξ q).det) := by
            rw [Real.mul_self_sqrt hdet_pos.le]
        _ = 1 / Real.sqrt (gramMatrix ξ q).det := by field_simp [hs]
    calc Real.sqrt (gramMatrix ξ q).det * φ q * Real.exp (-V q) *
          (Real.pi ^ ((m : ℝ) / 2) / (gramMatrix ξ q).det)
      _ = Real.pi ^ ((m : ℝ) / 2) * (φ q * (Real.exp (-V q) *
            (Real.sqrt (gramMatrix ξ q).det / (gramMatrix ξ q).det))) := by ring
      _ = Real.pi ^ ((m : ℝ) / 2) * (φ q * (Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det)) := by
          rw [hsq_eq]; ring
  rw [tendsto_congr' hsplit]
  have hsum := (htube_lim.congr' htube_eq.symm).add htail_lim
  rw [hlim_val, add_zero] at hsum
  exact hsum

/-- Normalizing constant asymptotic:
`ε^(-m/2) relaxedNormalizer V ξ ε → π^(m/2) ∫_M exp(-V(q)) / √(det G(q)) σ_M(dq) > 0`
as `ε → 0⁺` (valid for non-compact manifolds under `TubularSurfaceAssumptions V ξ`). -/
theorem tendsto_relaxedNormalizer_div_rpow
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ) :
    Tendsto (fun ε : ℝ ↦ relaxedNormalizer V ξ ε / ε ^ ((m : ℝ) / 2))
      (𝓝[>] 0)
      (𝓝 (Real.pi ^ ((m : ℝ) / 2) *
        ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det
          ∂(surfaceMeasure n m (implicitManifold ξ)))) ∧
    0 < Real.pi ^ ((m : ℝ) / 2) *
      ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det
        ∂(surfaceMeasure n m (implicitManifold ξ)) := by
  have hlim := tendsto_integral_exp_neg_div_rpow hξ hamb hM hV hsurf hcoer
    (φ := fun _ ↦ (1 : ℝ)) continuous_const (M_φ := 1) (fun _ ↦ by norm_num)
  simp only [one_mul] at hlim
  refine ⟨hlim.congr fun ε ↦ by rw [relaxedNormalizer_def], ?_⟩
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hf_int : Integrable (fun q ↦ Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) μ_S :=
    integrable_relaxedLimitWeight_real hξ hsurf hV.smooth.continuous
  have hf_pos : 0 < ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det ∂μ_S := by
    rw [integral_pos_iff_support_of_nonneg
      (fun _ ↦ div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hf_int]
    have hM_sub : implicitManifold ξ ⊆
        Function.support (fun q ↦ Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det) :=
      fun q hq ↦
        (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hq))).ne'
    have hsurf_pos : 0 < μ_S (implicitManifold ξ) := by
      rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _,
        Measure.restrict_apply hM_meas, inter_self, ← Measure.restrict_apply_univ,
        ← surfaceMeasure_def]
      exact surfaceMeasure_univ_pos hξ hM
    exact lt_of_lt_of_le hsurf_pos (measure_mono hM_sub)
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) hf_pos

lemma relaxedNormalizer_bounds
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) (hV : PotentialAssumptions V)
    (hsurf : TubularSurfaceAssumptions V ξ) (hcoer : ExteriorCoercive ξ) :
    ∃ ε₀ c₁ c₂ : ℝ, 0 < ε₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ ε ∈ Ioc 0 ε₀,
        c₁ * ε ^ ((m : ℝ) / 2) ≤ relaxedNormalizer V ξ ε ∧
        relaxedNormalizer V ξ ε ≤ c₂ * ε ^ ((m : ℝ) / 2) := by
  obtain ⟨hlim, hL_pos⟩ := tendsto_relaxedNormalizer_div_rpow hξ hamb hM hV hsurf hcoer
  set L := Real.pi ^ ((m : ℝ) / 2) *
    ∫ q, Real.exp (-V q) / Real.sqrt (gramMatrix ξ q).det
      ∂(surfaceMeasure n m (implicitManifold ξ))
  have hev := (hlim.eventually (lt_mem_nhds (half_lt_self hL_pos))).and
    (hlim.eventually (gt_mem_nhds (by linarith : L < 2 * L)))
  obtain ⟨δ, hδ, hIoo⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hev
  refine ⟨δ / 2, L / 2, 2 * L, half_pos hδ, half_pos hL_pos, by linarith, fun ε hε ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hIoo ⟨hε.1, hε.2.trans_lt (half_lt_self hδ)⟩
  have hpow : 0 < ε ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hε.1 _
  exact ⟨(le_div_iff₀ hpow).mp hlo.le, (div_le_iff₀ hpow).mp hhi.le⟩

lemma relaxedNormalizer_bounds_of_isCompact
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) :
    ∃ ε₀ c₁ c₂ : ℝ, 0 < ε₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ ε ∈ Ioc 0 ε₀,
        c₁ * ε ^ ((m : ℝ) / 2) ≤ relaxedNormalizer V ξ ε ∧
        relaxedNormalizer V ξ ε ≤ c₂ * ε ^ ((m : ℝ) / 2) :=
  relaxedNormalizer_bounds hξ (ambientHessianAssumptions_of_isCompact hξ hM hM_comp) hM hV
    (tubularSurfaceAssumptions_of_isCompact hξ hM hM_comp hV.smooth.continuous) hcoer

end LaplaceNormalAsymptotics

end Papers.arxiv_2604_22055
