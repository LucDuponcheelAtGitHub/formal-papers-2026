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

public import Papers.arxiv_2604_22055.Jacobian

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Order.Disjointed
import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Global Tubular Disintegration, Surface Measure, and Exchange Change of Variables

Formalizes the global tubular coarea/disintegration formula over
`tubularDomain (implicitManifold ξ) τ`, local finiteness and `σ`-finiteness of the surface
Hausdorff measure `surfaceMeasure`, positivity and compact finiteness of `surfaceMeasure` and
`targetMeasure`, the replica-exchange change of variables identity for `exchangeMap`, and the
`m`-dimensional Gram Gaussian normal integral used in Section 4.2 and Section 4.3 of
`arXiv:2604.22055v1`.

## Main declarations

- `Papers.arxiv_2604_22055.exists_admissible_tube_radius`: positive reach-bounded tube radius
  `τ > 0` on which `‖tangentHessianOp ξ q v‖ ≤ 1 / 2` and `0 < tubularJac ξ q v`.
- `Papers.arxiv_2604_22055.isLocallyFiniteMeasure_surfaceMeasure_implicitManifold`,
  `Papers.arxiv_2604_22055.sigmaFinite_surfaceMeasure_implicitManifold`,
  `Papers.arxiv_2604_22055.surfaceMeasure_univ_pos`,
  `Papers.arxiv_2604_22055.surfaceMeasure_univ_lt_top`,
  `Papers.arxiv_2604_22055.isProbabilityMeasure_targetMeasure`: measure-theoretic properties of
  `surfaceMeasure` and `targetMeasure`.
- `Papers.arxiv_2604_22055.lintegral_tubularDomain_eq`,
  `Papers.arxiv_2604_22055.setIntegral_tubularDomain_eq`: global tubular disintegration for
  Lebesgue and Bochner integrals via slice charts and `TauCeti`'s area formula.
- `Papers.arxiv_2604_22055.lintegral_comp_exchangeMap`: exact change of variables under the
  replica-exchange involution `exchangeMap` on `involutiveTube ξ τ`.
- `Papers.arxiv_2604_22055.integral_exp_neg_norm_gramOp_sq`: exact `m`-dimensional Gaussian
  normal integral `∫ exp(-‖G(q) w‖²) dw = π^(m/2) / det G(q)`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Theorem 4.2 proof (normal coordinate disintegration and Gaussian
  normal integral), and Section 4.2 / Theorem 4.3 (change of variables under `S`).

## Formalization Notes

See `README.md#formalization-notes` for compactness/integrability hypotheses on `targetMeasure`
and normal-ray characterization `{v | ‖normalGrad ξ q v‖ < τ}` of the global tubular domain.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

section AdmissibleRadiusAndContinuity

variable {n m : ℕ}

/-- Under `ConstraintAssumptions`, `AmbientHessianAssumptions`, and `(implicitManifold ξ).Nonempty`,
there exists an admissible tube radius `τ > 0` bounded by Federer's reach on which
`‖tangentHessianOp ξ q v‖ ≤ 1 / 2` and `0 < tubularJac ξ q v` for all `q ∈ M` and
`‖normalGrad ξ q v‖ < τ`. -/
theorem exists_admissible_tube_radius
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hamb : AmbientHessianAssumptions ξ)
    (hM : (implicitManifold ξ).Nonempty) :
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ) ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖normalGrad ξ q v‖ < τ →
        ‖tangentHessianOp ξ q v‖ ≤ 1 / 2 ∧ 0 < tubularJac ξ q v) := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  obtain ⟨C, hC, hH⟩ := hξ.exists_hessian_bound
  obtain ⟨τ₁, hτ₁, hreach₁, _⟩ := uniform_global_tubular_domain hξ hamb hM
  let τ : ℝ := min τ₁ (Real.sqrt c / (2 * (C * (Real.sqrt m + 1))))
  have hden : 0 < 2 * (C * (Real.sqrt m + 1)) := by positivity
  have hτ : 0 < τ := lt_min hτ₁ (div_pos (Real.sqrt_pos.mpr hc) hden)
  have hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ) :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hreach₁
  refine ⟨τ, hτ, hreach, fun q hq v hv ↦ ?_⟩
  have hv_norm : ‖v‖ < τ / Real.sqrt c :=
    norm_lt_div_sqrt_of_norm_normalGrad_lt hc hτ (hlb q hq v) hv
  have hE : ‖tangentHessianOp ξ q v‖ ≤ 1 / 2 := by
    have hc2 : ContDiffAt ℝ 2 ξ q := (hξ.smooth.contDiffAt (x := q)).of_le (by simp)
    have hle1 := norm_tangentHessianOp_le hC.le hc2 (hH q hq) v
    have hτ_le : τ ≤ Real.sqrt c / (2 * (C * (Real.sqrt m + 1))) := min_le_right _ _
    have hdiv_le : τ / Real.sqrt c ≤ 1 / (2 * (C * (Real.sqrt m + 1))) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hc) hden]
      have := (le_div_iff₀ hden).mp hτ_le
      linarith
    have hmul_le : C * (Real.sqrt m + 1) * ‖v‖ ≤
        C * (Real.sqrt m + 1) * (1 / (2 * (C * (Real.sqrt m + 1)))) :=
      mul_le_mul_of_nonneg_left (hv_norm.le.trans hdiv_le) (by positivity)
    have hsimp : C * (Real.sqrt m + 1) * (1 / (2 * (C * (Real.sqrt m + 1)))) = 1 / 2 := by
      have hne : C * (Real.sqrt m + 1) ≠ 0 := by positivity
      field_simp [hne]
    exact hle1.trans (hmul_le.trans_eq hsimp)
  have hdet_pos : 0 < (tangentJacobianOp ξ q v).toLinearMap.det :=
    lt_of_lt_of_le (by positivity) (det_tangentJacobianOp_bounds hξ hq hE).1
  have hjac_pos : 0 < tubularJac ξ q v := by
    rw [tubularJac_def]
    exact mul_pos (abs_pos.mpr hdet_pos.ne') (Real.sqrt_pos.mpr (det_gramMatrix_pos_of_mem hξ hq))
  exact ⟨hE, hjac_pos⟩

/-- Continuity of `exactExchangeJac ξ` on `involutiveTube ξ τ` when `tubularJac` is positive on
the `τ`-tube. -/
theorem continuousOn_exactExchangeJac
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) :
    ContinuousOn (exactExchangeJac ξ) (involutiveTube ξ τ) := by
  obtain ⟨_, hP_cont, hv_cont, _, _, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let D := involutiveTube ξ τ
  have hmaps2 : MapsTo Prod.snd D (tubularDomain (implicitManifold ξ) τ) :=
    fun _ hz ↦ (mem_involutiveTube_iff.mp hz).2.1
  have hP_D : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      tubularProj ξ z.2) D := hP_cont.comp continuousOn_snd hmaps2
  have hv_D : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      tubularNormalCoord ξ z.2) D := hv_cont.comp continuousOn_snd hmaps2
  have hnum : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      tubularJac ξ z.1 (tubularNormalCoord ξ z.2)) D :=
    (continuousOn_tubularJac hξ).comp (continuousOn_fst.prodMk hv_D)
      fun _ hz ↦ ⟨(mem_involutiveTube_iff.mp hz).1, mem_univ _⟩
  have hden : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      tubularJac ξ (tubularProj ξ z.2) (tubularNormalCoord ξ z.2)) D :=
    (continuousOn_tubularJac hξ).comp (hP_D.prodMk hv_D)
      fun z hz ↦ ⟨(hright z.2 (mem_involutiveTube_iff.mp hz).2.1).1, mem_univ _⟩
  exact (hnum.div hden fun z hz ↦
    (hjac _ (hright z.2 (mem_involutiveTube_iff.mp hz).2.1).1 _
      (hright z.2 (mem_involutiveTube_iff.mp hz).2.1).2.1).ne').congr
    fun z _ ↦ exactExchangeJac_def ξ z

/-- Continuity of `normalGrad ξ` when `ξ` is `C^∞`. -/
theorem continuous_normalGrad
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) :
    Continuous (normalGrad ξ) := by
  have hdf : Continuous (fun q ↦ fderiv ℝ ξ q) := hξ.continuous_fderiv (by simp)
  rw [show normalGrad ξ = fun q ↦ ContinuousLinearMap.adjoint (fderiv ℝ ξ q) from
    funext (normalGrad_def ξ)]
  exact ContinuousLinearMap.adjoint.continuous.comp hdf

/-- Continuity of `q ↦ (gramMatrix ξ q).det` when `ξ` is `C^∞`. -/
theorem continuous_det_gramMatrix
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) :
    Continuous fun q : EuclideanSpace ℝ (Fin n) ↦ (gramMatrix ξ q).det := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have hdf : Continuous (fun q ↦ fderiv ℝ ξ q) := hξ.continuous_fderiv (by simp)
  have hng : Continuous (normalGrad ξ) := continuous_normalGrad hξ
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have heq : (fun q ↦ gramMatrix ξ q i j) =
      fun q ↦ (fderiv ℝ ξ q ∘L normalGrad ξ q) (b j) i := by
    ext q
    rw [gramMatrix_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
      gramOp_def]
  rw [heq]
  exact (EuclideanSpace.proj i).continuous.comp ((hdf.clm_comp hng).clm_apply continuous_const)

/-- Continuity of `gramExchangeJac ξ` on `involutiveTube ξ τ`. -/
theorem continuousOn_gramExchangeJac
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ)) :
    ContinuousOn (gramExchangeJac ξ) (involutiveTube ξ τ) := by
  obtain ⟨_, hP_cont, _, _, _, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let D := involutiveTube ξ τ
  have hdet_cont := continuous_det_gramMatrix hξ.smooth
  have hP_D : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      tubularProj ξ z.2) D :=
    hP_cont.comp continuousOn_snd fun _ hz ↦ (mem_involutiveTube_iff.mp hz).2.1
  have hrat : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (gramMatrix ξ z.1).det / (gramMatrix ξ (tubularProj ξ z.2)).det) D :=
    ((hdet_cont.comp continuous_fst).continuousOn).div (hdet_cont.comp_continuousOn hP_D)
      fun z hz ↦ (det_gramMatrix_pos_of_mem hξ
        (hright z.2 (mem_involutiveTube_iff.mp hz).2.1).1).ne'
  exact (Real.continuous_sqrt.comp_continuousOn hrat).congr
    fun z _ ↦ gramExchangeJac_def ξ z

end AdmissibleRadiusAndContinuity

section SliceIntegrationAndSurfaceMeasure

variable {n m : ℕ}

private lemma measurable_indicator_of_continuousOn {X Y : Type*}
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
  · have hpre : W.indicator g ⁻¹' B =
        (Subtype.val : W → X) '' (W.domRestrict g ⁻¹' B) := by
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

/-- Local slice-ball parametrization around `q₀ ∈ implicitManifold ξ`, yielding local positivity
and finiteness of `μHE[n - m]` on `M ∩ V₀` and the tubular disintegration formula over any
measurable subset `S₀ ⊆ M ∩ V₀`. -/
private theorem exists_slice_ball_disintegration
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hq₀ : q₀ ∈ implicitManifold ξ) :
    ∃ V₀ : Set (EuclideanSpace ℝ (Fin n)), IsOpen V₀ ∧ q₀ ∈ V₀ ∧
      0 < μHE[n - m] (implicitManifold ξ ∩ V₀) ∧
      μHE[n - m] (implicitManifold ξ ∩ V₀) < ⊤ ∧
      ∀ {τ : ℝ}, (hM : (implicitManifold ξ).Nonempty) → 0 < τ →
        ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ) →
        (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
          ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v) →
        ∀ {S₀ : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet S₀ →
          S₀ ⊆ implicitManifold ξ ∩ V₀ →
          ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}, Measurable f →
          ∫⁻ x in {x ∈ tubularDomain (implicitManifold ξ) τ | tubularProj ξ x ∈ S₀}, f x ∂volume =
            ∫⁻ q in S₀, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) * f (normalBundleInv ξ (q, v))
              ∂volume ∂μHE[n - m] := by
  obtain ⟨e, hq₀_src, he_smooth, he_symm, hslice⟩ := exists_isSliceChart_implicitManifold hξ hq₀
  obtain ⟨hmn, hfinK₀⟩ := finrank_cotangentSpace_of_mem hξ hq₀
  let K₀ := cotangentSpace ξ q₀
  have hfinK₀' : Module.finrank ℝ K₀ = n - m := hfinK₀
  let u₀ : K₀ := ⟨e q₀, (hslice.mem_iff hq₀_src).mp hq₀⟩
  let W₀ : Set K₀ := Subtype.val ⁻¹' e.target
  have hW₀_open : IsOpen W₀ := e.open_target.preimage continuous_subtype_val
  have hu₀_W₀ : u₀ ∈ W₀ := e.map_source hq₀_src
  obtain ⟨ε₀, hε₀, hball_sub⟩ := Metric.isOpen_iff.mp hW₀_open u₀ hu₀_W₀
  let δ₀ : ℝ := ε₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hε₀
  have hcball_W₀ : closedBall u₀ δ₀ ⊆ W₀ :=
    (closedBall_subset_ball (half_lt_self hε₀)).trans hball_sub
  let γ₀ : K₀ → EuclideanSpace ℝ (Fin n) := fun u ↦ e.symm (u : EuclideanSpace ℝ (Fin n))
  let γ : K₀ → EuclideanSpace ℝ (Fin n) := W₀.indicator γ₀
  have hγ_eq_on : ∀ u ∈ W₀, γ u = γ₀ u := fun u hu ↦ indicator_of_mem hu γ₀
  have hγ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) γ₀ W₀ := fun u hu ↦
    ((he_symm (u : EuclideanSpace ℝ (Fin n)) hu).contDiffWithinAt).comp u
      K₀.subtypeL.contDiff.contDiffWithinAt (fun _ hz ↦ hz)
  have hγ_meas : Measurable γ :=
    measurable_indicator_of_continuousOn hW₀_open.measurableSet hγ_smooth.continuousOn
  have hγ_mem_M : ∀ u ∈ W₀, γ u ∈ implicitManifold ξ ∧ γ u ∈ e.source ∧
      e (γ u) = (u : EuclideanSpace ℝ (Fin n)) := fun u hu ↦ by
    rw [hγ_eq_on u hu]
    have hsrc : e.symm (u : EuclideanSpace ℝ (Fin n)) ∈ e.source := e.map_target hu
    have hrinv : e (e.symm (u : EuclideanSpace ℝ (Fin n))) = (u : EuclideanSpace ℝ (Fin n)) :=
      e.right_inv hu
    have hM_u : e.symm (u : EuclideanSpace ℝ (Fin n)) ∈ implicitManifold ξ := by
      rw [hslice.mem_iff hsrc, hrinv]; exact u.2
    exact ⟨hM_u, hsrc, hrinv⟩
  have hγ_inj : InjOn γ W₀ := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    apply Subtype.ext
    rw [← (hγ_mem_M u₁ hu₁).2.2, ← (hγ_mem_M u₂ hu₂).2.2, heq]
  have hγ_reg : ∀ u ∈ W₀,
      HasFDerivAt γ ((fderiv ℝ e.symm (u : EuclideanSpace ℝ (Fin n))).comp K₀.subtypeL) u ∧
      DifferentiableAt ℝ γ u ∧
      Function.Injective (fderiv ℝ γ u) ∧
      (∀ δu : K₀, fderiv ℝ γ u δu ∈ cotangentSpace ξ (γ u)) := fun u hu ↦ by
    have hev_eq : γ =ᶠ[𝓝 u] γ₀ := by
      filter_upwards [hW₀_open.mem_nhds hu] with u' hu'
      exact hγ_eq_on u' hu'
    have hfd₀ : HasFDerivAt γ₀
        ((fderiv ℝ e.symm (u : EuclideanSpace ℝ (Fin n))).comp K₀.subtypeL) u :=
      ((he_symm (u : EuclideanSpace ℝ (Fin n)) hu).differentiableAt (by simp)).hasFDerivAt.comp u
        K₀.subtypeL.hasFDerivAt
    have hfd : HasFDerivAt γ
        ((fderiv ℝ e.symm (u : EuclideanSpace ℝ (Fin n))).comp K₀.subtypeL) u :=
      hfd₀.congr_of_eventuallyEq hev_eq
    obtain ⟨huM, husrc, hurinv⟩ := hγ_mem_M u hu
    let Lψ : EuclideanSpace ℝ (Fin n) →L[ℝ] K₀ :=
      K₀.orthogonalProjectionOnto.comp (fderiv ℝ e (γ u))
    have hψ_fd : HasFDerivAt (fun y ↦ K₀.orthogonalProjectionOnto (e y)) Lψ (γ u) :=
      K₀.orthogonalProjectionOnto.hasFDerivAt.comp (γ u)
        ((he_smooth (γ u) husrc).differentiableAt (by simp)).hasFDerivAt
    have hret_ev : (fun u' : K₀ ↦ K₀.orthogonalProjectionOnto (e (γ u'))) =ᶠ[𝓝 u] id := by
      filter_upwards [hW₀_open.mem_nhds hu] with u' hu'
      rw [(hγ_mem_M u' hu').2.2]
      exact Subtype.ext (congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u'))
    have hcomp_id : Lψ.comp (fderiv ℝ γ u) = ContinuousLinearMap.id ℝ K₀ := by
      rw [hfd.fderiv]
      exact ((hψ_fd.comp u hfd).congr_of_eventuallyEq hret_ev.symm).unique (hasFDerivAt_id u)
    have hinj : Function.Injective (fderiv ℝ γ u) := fun w₁ w₂ hw ↦ by
      have := congrArg Lψ hw
      simpa [← ContinuousLinearMap.comp_apply, hcomp_id] using this
    have hξγ_ev : ξ ∘ γ =ᶠ[𝓝 u] fun _ ↦ (0 : EuclideanSpace ℝ (Fin m)) := by
      filter_upwards [hW₀_open.mem_nhds hu] with u' hu'
      exact (mem_implicitManifold_iff).mp (hγ_mem_M u' hu').1
    have hξ_fd : HasFDerivAt ξ (fderiv ℝ ξ (γ u)) (γ u) :=
      ((hξ.smooth.contDiffAt (x := γ u)).differentiableAt (by simp)).hasFDerivAt
    have hker : (fderiv ℝ ξ (γ u)).comp (fderiv ℝ γ u) = 0 := by
      rw [hfd.fderiv]
      exact ((hξ_fd.comp u hfd).congr_of_eventuallyEq hξγ_ev.symm).unique (hasFDerivAt_const _ u)
    exact ⟨hfd, hfd.differentiableAt, hinj,
      fun δu ↦ (mem_cotangentSpace_iff).mpr (DFunLike.congr_fun hker δu)⟩
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    e.source ∩ e ⁻¹' ((K₀.orthogonalProjectionOnto : EuclideanSpace ℝ (Fin n) → K₀) ⁻¹' ball u₀ δ₀)
  have hV₀_open : IsOpen V₀ :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (isOpen_ball.preimage K₀.orthogonalProjectionOnto.continuous)
  have hq₀_V₀ : q₀ ∈ V₀ := by
    refine ⟨hq₀_src, ?_⟩
    change K₀.orthogonalProjectionOnto (e q₀) ∈ ball u₀ δ₀
    have hproj_u₀ : K₀.orthogonalProjectionOnto (e q₀) = u₀ :=
      Subtype.ext (congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u₀))
    rw [hproj_u₀]
    exact mem_ball_self hδ₀
  have himg_ball : γ '' ball u₀ δ₀ = implicitManifold ξ ∩ V₀ := by
    ext y
    constructor
    · rintro ⟨u, hu_ball, rfl⟩
      have hu_W₀ : u ∈ W₀ := hcball_W₀ (ball_subset_closedBall hu_ball)
      obtain ⟨huM, husrc, hurinv⟩ := hγ_mem_M u hu_W₀
      refine ⟨huM, husrc, ?_⟩
      change K₀.orthogonalProjectionOnto (e (γ u)) ∈ ball u₀ δ₀
      rw [hurinv]
      have hproj_u : K₀.orthogonalProjectionOnto (u : EuclideanSpace ℝ (Fin n)) = u :=
        Subtype.ext (congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u))
      rwa [hproj_u]
    · rintro ⟨hyM, hysrc, hyball⟩
      have hmemK : e y ∈ (K₀ : Set (EuclideanSpace ℝ (Fin n))) := (hslice.mem_iff hysrc).mp hyM
      let u : K₀ := ⟨e y, hmemK⟩
      have hu_eq : K₀.orthogonalProjectionOnto (e y) = u :=
        Subtype.ext (congrArg Subtype.val (K₀.orthogonalProjectionOnto_mem_subspace_eq_self u))
      have hu_ball : u ∈ ball u₀ δ₀ := by
        change K₀.orthogonalProjectionOnto (e y) ∈ ball u₀ δ₀ at hyball
        rwa [hu_eq] at hyball
      have hu_W₀ : u ∈ W₀ := hcball_W₀ (ball_subset_closedBall hu_ball)
      refine ⟨u, hu_ball, ?_⟩
      rw [hγ_eq_on u hu_W₀]
      exact e.left_inv hysrc
  have hnd_cont : ContinuousOn (fun u : K₀ ↦ (fderiv ℝ γ u).toLinearMap.normDet)
      (closedBall u₀ δ₀) := by
    have hc_symm : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target :=
      fun z hz ↦ (he_symm z hz).contDiffWithinAt
    have hdf_symm : ContinuousOn (fun z ↦ fderiv ℝ e.symm z) e.target :=
      hc_symm.continuousOn_fderiv_of_isOpen e.open_target (by simp)
    have hdf_comp : ContinuousOn
        (fun u : K₀ ↦ (fderiv ℝ e.symm (u : EuclideanSpace ℝ (Fin n))).comp K₀.subtypeL) W₀ :=
      (hdf_symm.comp continuous_subtype_val.continuousOn
        (fun _ hu ↦ hu)).clm_comp continuousOn_const
    have hnd_W₀ : ContinuousOn (fun u : K₀ ↦ (fderiv ℝ γ u).toLinearMap.normDet) W₀ :=
      (ContinuousLinearMap.continuous_normDet.comp_continuousOn hdf_comp).congr fun u hu ↦
        congrArg (fun L : K₀ →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L.toLinearMap.normDet)
          (hγ_reg u hu).1.fderiv
    exact hnd_W₀.mono hcball_W₀
  have hcball_comp : IsCompact (closedBall u₀ δ₀) := isCompact_closedBall u₀ δ₀
  have hcball_ne : (closedBall u₀ δ₀).Nonempty := ⟨u₀, mem_closedBall_self hδ₀.le⟩
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := hcball_comp.exists_isMinOn hcball_ne hnd_cont
  obtain ⟨u_max, _, hu_max⟩ := hcball_comp.exists_isMaxOn hcball_ne hnd_cont
  have hmin_pos : 0 < (fderiv ℝ γ u_min).toLinearMap.normDet := by
    have hinj_min := (hγ_reg u_min (hcball_W₀ hu_min_mem)).2.2.1
    have hne0 : (fderiv ℝ γ u_min).toLinearMap.normDet ≠ 0 := by
      rwa [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm hne0)
  have harea_ball : μHE[n - m] (implicitManifold ξ ∩ V₀) =
      ∫⁻ u in ball u₀ δ₀, ENNReal.ofReal (fderiv ℝ γ u).toLinearMap.normDet ∂volume := by
    have hball_W₀ : ball u₀ δ₀ ⊆ W₀ := ball_subset_closedBall.trans hcball_W₀
    have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
      (s := ball u₀ δ₀) (f := γ) isOpen_ball.measurableSet
      (fun u hu ↦ (hγ_reg u (hball_W₀ hu)).2.1)
      (fun u hu ↦ (hγ_reg u (hball_W₀ hu)).2.2.1)
      (hγ_inj.mono hball_W₀) (fun _ ↦ (1 : ℝ≥0∞))
    rw [himg_ball, hfinK₀'] at harea
    simpa only [setLIntegral_one, mul_one] using harea
  have hvol_pos : 0 < volume (ball u₀ δ₀) := Metric.measure_ball_pos volume u₀ hδ₀
  have hvol_lt_top : volume (ball u₀ δ₀) < ⊤ := measure_ball_lt_top
  have hmeas_pos : 0 < μHE[n - m] (implicitManifold ξ ∩ V₀) := by
    rw [harea_ball]
    have hle : ∫⁻ _u in ball u₀ δ₀, ENNReal.ofReal (fderiv ℝ γ u_min).toLinearMap.normDet ∂volume ≤
        ∫⁻ u in ball u₀ δ₀, ENNReal.ofReal (fderiv ℝ γ u).toLinearMap.normDet ∂volume :=
      setLIntegral_mono' isOpen_ball.measurableSet fun u hu ↦
        ENNReal.ofReal_le_ofReal (hu_min (ball_subset_closedBall hu))
    rw [setLIntegral_const] at hle
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hmin_pos).ne' hvol_pos.ne') hle
  have hmeas_lt_top : μHE[n - m] (implicitManifold ξ ∩ V₀) < ⊤ := by
    rw [harea_ball]
    have hle : ∫⁻ u in ball u₀ δ₀, ENNReal.ofReal (fderiv ℝ γ u).toLinearMap.normDet ∂volume ≤
        ∫⁻ _u in ball u₀ δ₀, ENNReal.ofReal (fderiv ℝ γ u_max).toLinearMap.normDet ∂volume :=
      setLIntegral_mono' isOpen_ball.measurableSet fun u hu ↦
        ENNReal.ofReal_le_ofReal (hu_max (ball_subset_closedBall hu))
    rw [setLIntegral_const] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt_top)
  refine ⟨V₀, hV₀_open, hq₀_V₀, hmeas_pos, hmeas_lt_top, ?_⟩
  intro τ hM hτ hreach hjac S₀ hS₀_meas hS₀_sub f hf_meas
  obtain ⟨_, _, _, hbij, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let U₀ : Set K₀ := ball u₀ δ₀ ∩ γ ⁻¹' S₀
  have hU₀_W₀ : U₀ ⊆ W₀ := inter_subset_left.trans (ball_subset_closedBall.trans hcball_W₀)
  have hU₀_meas : MeasurableSet U₀ :=
    isOpen_ball.measurableSet.inter (hγ_meas hS₀_meas)
  have hγ_img_U₀ : γ '' U₀ = S₀ := by
    ext q
    constructor
    · rintro ⟨u, ⟨_, huS⟩, rfl⟩; exact huS
    · intro hqS
      obtain ⟨u, hu_ball, rfl⟩ : q ∈ γ '' ball u₀ δ₀ := by
        rw [himg_ball]; exact hS₀_sub hqS
      exact ⟨u, ⟨hu_ball, hqS⟩, rfl⟩
  let s_prod : Set (K₀ × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 ∈ U₀ ∧ ‖normalGrad ξ (γ p.1) p.2‖ < τ}
  have hng_cont : Continuous (normalGrad ξ) := continuous_normalGrad hξ.smooth
  have hng_meas : Measurable (fun p : K₀ × EuclideanSpace ℝ (Fin m) ↦
      normalGrad ξ (γ p.1) p.2) := by
    let evalCLM : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun p ↦ p.1 p.2
    have heval : Continuous evalCLM := continuous_fst.clm_apply continuous_snd
    exact heval.measurable.comp (((hng_cont.measurable.comp (hγ_meas.comp measurable_fst))).prodMk
      measurable_snd)
  have hs_prod_meas : MeasurableSet s_prod :=
    (hU₀_meas.preimage measurable_fst).inter ((measurable_norm.comp hng_meas) measurableSet_Iio)
  let eLp := (MeasurableEquiv.toLp 2 (K₀ × EuclideanSpace ℝ (Fin m))).symm
  let sL2 : Set (WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))) := eLp ⁻¹' s_prod
  have hsL2_meas : MeasurableSet sL2 := hs_prod_meas.preimage eLp.measurable
  let Ψ : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  have hp_eta : ∀ p : WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m)),
      WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2) = p :=
    fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  have hΨ_diff : ∀ p ∈ sL2, DifferentiableAt ℝ Ψ p := fun p hp ↦ by
    have hp' : (WithLp.ofLp p).1 ∈ U₀ := hp.1
    rw [← hp_eta p]
    exact differentiableAt_normalBundleInv_comp hξ
      (hγ_reg (WithLp.ofLp p).1 (hU₀_W₀ hp')).2.1 (WithLp.ofLp p).2
  have hΨ_inj_fd : ∀ p ∈ sL2, Function.Injective (fderiv ℝ Ψ p) := fun p hp ↦ by
    rcases hp with ⟨hpU, hp_lt⟩
    have hq_mem : γ (WithLp.ofLp p).1 ∈ implicitManifold ξ := (hγ_mem_M _ (hU₀_W₀ hpU)).1
    have hreg := hγ_reg (WithLp.ofLp p).1 (hU₀_W₀ hpU)
    have hjac_p : 0 < tubularJac ξ (γ (WithLp.ofLp p).1) (WithLp.ofLp p).2 :=
      hjac _ hq_mem _ hp_lt
    rw [← hp_eta p]
    exact injective_fderiv_normalBundleInv_comp hξ hq_mem hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfinK₀'
      hjac_p
  have hΨ_injOn : InjOn Ψ sL2 := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have h1 : (γ (WithLp.ofLp p₁).1, (WithLp.ofLp p₁).2) ∈
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
          p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ} :=
      ⟨(hγ_mem_M _ (hU₀_W₀ hp₁.1)).1, hp₁.2⟩
    have h2 : (γ (WithLp.ofLp p₂).1, (WithLp.ofLp p₂).2) ∈
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
          p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ} :=
      ⟨(hγ_mem_M _ (hU₀_W₀ hp₂.1)).1, hp₂.2⟩
    have hpair := hbij.injOn h1 h2 heq
    have hu_eq : (WithLp.ofLp p₁).1 = (WithLp.ofLp p₂).1 :=
      hγ_inj (hU₀_W₀ hp₁.1) (hU₀_W₀ hp₂.1) ((Prod.mk.injEq _ _ _ _).mp hpair).1
    have hv_eq : (WithLp.ofLp p₁).2 = (WithLp.ofLp p₂).2 :=
      ((Prod.mk.injEq _ _ _ _).mp hpair).2
    exact WithLp.ofLp_injective 2 (Prod.ext hu_eq hv_eq)
  let T₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ tubularDomain (implicitManifold ξ) τ | tubularProj ξ x ∈ S₀}
  have hΨ_img : Ψ '' sL2 = T₀ := by
    ext x
    constructor
    · rintro ⟨p, ⟨hpU, hp_lt⟩, rfl⟩
      have hq_mem : γ (WithLp.ofLp p).1 ∈ implicitManifold ξ := (hγ_mem_M _ (hU₀_W₀ hpU)).1
      obtain ⟨hnb, hproj, _⟩ := hleft (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2) hq_mem hp_lt
      exact ⟨hnb, hproj.symm ▸ hpU.2⟩
    · rintro ⟨hx_tube, hx_proj⟩
      obtain ⟨_, hv_lt, hx_inv⟩ := hright x hx_tube
      obtain ⟨u, huU, hγu⟩ : tubularProj ξ x ∈ γ '' U₀ := by rwa [hγ_img_U₀]
      refine ⟨WithLp.toLp 2 (u, tubularNormalCoord ξ x), ?_, ?_⟩
      · simp only [sL2, eLp, MeasurableEquiv.toLp_symm_apply, mem_preimage, s_prod, mem_ofPred]
        exact ⟨huU, hγu.symm ▸ hv_lt⟩
      · simpa [Ψ, hγu] using hx_inv
  have : FiniteDimensional ℝ (WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))).symm
  have hfinL2 : Module.finrank ℝ (WithLp 2 (K₀ × EuclideanSpace ℝ (Fin m))) = n := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (K₀ × EuclideanSpace ℝ (Fin m))),
      Module.finrank_prod, hfinK₀', finrank_euclideanSpace_fin]
    omega
  have hstep1 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    hsL2_meas hΨ_diff hΨ_inj_fd hΨ_injOn f
  rw [hΨ_img, hfinL2, EuclideanSpace.euclideanHausdorffMeasure_eq_volume n] at hstep1
  rw [hstep1]
  have hstep2 : ∫⁻ p in sL2, ENNReal.ofReal (fderiv ℝ Ψ p).toLinearMap.normDet * f (Ψ p) ∂volume =
      ∫⁻ p in sL2, ENNReal.ofReal
        (tubularJac ξ (γ (WithLp.ofLp p).1) (WithLp.ofLp p).2 *
          (fderiv ℝ γ (WithLp.ofLp p).1).toLinearMap.normDet) *
        f (normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2)) ∂volume := by
    refine setLIntegral_congr_fun hsL2_meas fun p hp ↦ ?_
    have hq_mem : γ (WithLp.ofLp p).1 ∈ implicitManifold ξ := (hγ_mem_M _ (hU₀_W₀ hp.1)).1
    have hreg := hγ_reg (WithLp.ofLp p).1 (hU₀_W₀ hp.1)
    have hnd := normDet_fderiv_normalBundleInv_comp hξ hq_mem hreg.2.1 hreg.2.2.2 hfinK₀'
      (WithLp.ofLp p).2
    rw [hp_eta p] at hnd
    exact congrArg (fun r ↦ ENNReal.ofReal r * f (Ψ p)) hnd
  rw [hstep2]
  let H_prod : K₀ × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun z ↦
    s_prod.indicator (fun z ↦
      ENNReal.ofReal (tubularJac ξ (γ z.1) z.2 * (fderiv ℝ γ z.1).toLinearMap.normDet) *
        f (normalBundleInv ξ (γ z.1, z.2))) z
  have hstep3 : ∫⁻ p in sL2, ENNReal.ofReal
        (tubularJac ξ (γ (WithLp.ofLp p).1) (WithLp.ofLp p).2 *
          (fderiv ℝ γ (WithLp.ofLp p).1).toLinearMap.normDet) *
        f (normalBundleInv ξ (γ (WithLp.ofLp p).1, (WithLp.ofLp p).2)) ∂volume =
      ∫⁻ z, H_prod z ∂(volume.prod volume) := by
    rw [← lintegral_indicator hsL2_meas]
    have hmp : MeasurePreserving eLp volume (volume.prod volume) :=
      WithLp.volume_preserving_symm_measurableEquiv_toLp_prod K₀ (EuclideanSpace ℝ (Fin m))
    have hemb := hmp.lintegral_comp_emb eLp.measurableEmbedding H_prod
    rw [← hemb]
    refine lintegral_congr fun p ↦ ?_
    simp only [H_prod, sL2, eLp, MeasurableEquiv.toLp_symm_apply]
    by_cases hp : WithLp.ofLp p ∈ s_prod
    · simp [hp]
    · simp [hp]
  rw [hstep3]
  have hH_meas : Measurable H_prod := by
    have hjac_U₀ : Measurable (s_prod.indicator fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦
        tubularJac ξ (γ z.1) z.2) := by
      have hcont_on : ContinuousOn (fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦
          tubularJac ξ (γ z.1) z.2) (W₀ ×ˢ univ) := by
        have hγ1 : ContinuousOn (fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦ γ z.1) (W₀ ×ˢ univ) :=
          (hγ_smooth.continuousOn.congr fun u hu ↦ hγ_eq_on u hu).comp continuousOn_fst
            fun _ hz ↦ hz.1
        exact (continuousOn_tubularJac hξ).comp (hγ1.prodMk continuousOn_snd)
          fun z hz ↦ ⟨(hγ_mem_M z.1 hz.1).1, mem_univ _⟩
      have hind := measurable_indicator_of_continuousOn
        (hW₀_open.measurableSet.prod MeasurableSet.univ) hcont_on
      have heq : s_prod.indicator (fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦
          tubularJac ξ (γ z.1) z.2) =
          s_prod.indicator ((W₀ ×ˢ univ).indicator fun z ↦ tubularJac ξ (γ z.1) z.2) := by
        ext z
        by_cases hz : z ∈ s_prod
        · have hzW : z ∈ W₀ ×ˢ univ := ⟨hU₀_W₀ hz.1, mem_univ _⟩
          rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hzW]
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      rw [heq]
      exact hind.indicator hs_prod_meas
    have hnd_meas : Measurable (fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦
        (fderiv ℝ γ z.1).toLinearMap.normDet) :=
      ContinuousLinearMap.continuous_normDet.measurable.comp
        ((measurable_fderiv ℝ γ).comp measurable_fst)
    have hnb_meas : Measurable (fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦
        normalBundleInv ξ (γ z.1, z.2)) := by
      rw [show (fun z : K₀ × EuclideanSpace ℝ (Fin m) ↦ normalBundleInv ξ (γ z.1, z.2)) =
          fun z ↦ γ z.1 + normalGrad ξ (γ z.1) z.2 from funext fun _ ↦ normalBundleInv_def ξ _]
      exact (hγ_meas.comp measurable_fst).add hng_meas
    have heq : H_prod = fun z ↦
        ENNReal.ofReal (s_prod.indicator (fun z ↦ tubularJac ξ (γ z.1) z.2) z *
          (fderiv ℝ γ z.1).toLinearMap.normDet) *
        s_prod.indicator (fun z ↦ f (normalBundleInv ξ (γ z.1, z.2))) z := by
      ext z
      by_cases hz : z ∈ s_prod
      · simp [H_prod, hz]
      · simp [H_prod, hz]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp (hjac_U₀.mul hnd_meas)).mul
      ((hf_meas.comp hnb_meas).indicator hs_prod_meas)
  rw [MeasureTheory.lintegral_prod H_prod hH_meas.aemeasurable]
  let g_M : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun q ↦
    ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
      ENNReal.ofReal (tubularJac ξ q v) * f (normalBundleInv ξ (q, v)) ∂volume
  have hstep4 : (∫⁻ u : K₀, ∫⁻ v : EuclideanSpace ℝ (Fin m), H_prod (u, v) ∂volume ∂volume) =
      ∫⁻ u in U₀, ENNReal.ofReal (fderiv ℝ γ u).toLinearMap.normDet * g_M (γ u) ∂volume := by
    rw [← lintegral_indicator hU₀_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ U₀
    · rw [indicator_of_mem hu]
      have hsec_meas : MeasurableSet {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ (γ u) v‖ < τ} :=
        isOpen_lt (continuous_norm.comp (normalGrad ξ (γ u)).continuous)
          continuous_const |>.measurableSet
      have hin : (fun v ↦ H_prod (u, v)) =
          {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ (γ u) v‖ < τ}.indicator fun v ↦
            ENNReal.ofReal (fderiv ℝ γ u).toLinearMap.normDet *
              (ENNReal.ofReal (tubularJac ξ (γ u) v) * f (normalBundleInv ξ (γ u, v))) := by
        ext v
        by_cases hv : ‖normalGrad ξ (γ u) v‖ < τ
        · have huv : (u, v) ∈ s_prod := ⟨hu, hv⟩
          have hvS : v ∈ {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ (γ u) v‖ < τ} := hv
          rw [show H_prod (u, v) = _ from indicator_of_mem huv _, indicator_of_mem hvS,
            ENNReal.ofReal_mul (tubularJac_nonneg _ _ _)]
          ring
        · have huv : (u, v) ∉ s_prod := fun h ↦ hv h.2
          have hvS : v ∉ {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ (γ u) v‖ < τ} := hv
          rw [show H_prod (u, v) = 0 from indicator_of_notMem huv _, indicator_of_notMem hvS]
      have hmeas_inner : Measurable fun v : EuclideanSpace ℝ (Fin m) ↦
          ENNReal.ofReal (tubularJac ξ (γ u) v) * f (normalBundleInv ξ (γ u, v)) := by
        have hq_mem : γ u ∈ implicitManifold ξ := (hγ_mem_M u (hU₀_W₀ hu)).1
        have hjac_v : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ tubularJac ξ (γ u) v :=
          (continuousOn_tubularJac hξ).comp_continuous (continuous_const.prodMk continuous_id)
            fun _ ↦ ⟨hq_mem, mem_univ _⟩
        have hnb_v : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ normalBundleInv ξ (γ u, v) := by
          rw [show (fun v ↦ normalBundleInv ξ (γ u, v)) = fun v ↦ γ u + normalGrad ξ (γ u) v from
            funext fun _ ↦ normalBundleInv_def ξ _]
          exact continuous_const.add (normalGrad ξ (γ u)).continuous
        exact (ENNReal.measurable_ofReal.comp hjac_v.measurable).mul (hf_meas.comp hnb_v.measurable)
      rw [hin, lintegral_indicator hsec_meas, lintegral_const_mul _ hmeas_inner]
    · rw [indicator_of_notMem hu]
      have h0 : (fun v : EuclideanSpace ℝ (Fin m) ↦ H_prod (u, v)) = 0 := by
        ext v
        have huv : (u, v) ∉ s_prod := fun h ↦ hu h.1
        simp [H_prod, huv]
      rw [h0]
      exact lintegral_zero_fun
  rw [hstep4]
  have hstep5 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    hU₀_meas (fun u hu ↦ (hγ_reg u (hU₀_W₀ hu)).2.1)
    (fun u hu ↦ (hγ_reg u (hU₀_W₀ hu)).2.2.1) (hγ_inj.mono hU₀_W₀) g_M
  rw [hγ_img_U₀, hfinK₀'] at hstep5
  exact hstep5.symm

/-- `surfaceMeasure n m (implicitManifold ξ)` is a locally finite Borel measure on `ℝ^n` under
`ConstraintAssumptions ξ`. -/
theorem isLocallyFiniteMeasure_surfaceMeasure_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    IsLocallyFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x ∈ implicitManifold ξ
  · obtain ⟨V₀, hV₀_open, hx_V₀, _, hlt_top, _⟩ := exists_slice_ball_disintegration hξ hx
    refine ⟨V₀, hV₀_open.mem_nhds hx_V₀, ?_⟩
    rw [surfaceMeasure_def, Measure.restrict_apply hV₀_open.measurableSet, inter_comm]
    exact hlt_top
  · have hclosed := isClosed_implicitManifold hξ.smooth.continuous
    refine ⟨(implicitManifold ξ)ᶜ, hclosed.isOpen_compl.mem_nhds hx, ?_⟩
    rw [surfaceMeasure_def, Measure.restrict_apply hclosed.isOpen_compl.measurableSet,
      compl_inter_self, measure_empty]
    exact ENNReal.zero_lt_top

/-- `surfaceMeasure n m (implicitManifold ξ)` is `σ`-finite under `ConstraintAssumptions ξ`
(without any compactness assumption on `implicitManifold ξ`). -/
theorem sigmaFinite_surfaceMeasure_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) :
    SigmaFinite (surfaceMeasure n m (implicitManifold ξ)) := by
  have : IsLocallyFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
    isLocallyFiniteMeasure_surfaceMeasure_implicitManifold hξ
  exact (Measure.finiteSpanningSetsInOpen' (surfaceMeasure n m (implicitManifold ξ))).sigmaFinite

/-- Positivity of the total surface measure on any nonempty regular implicit manifold `M`. -/
theorem surfaceMeasure_univ_pos
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty) :
    0 < surfaceMeasure n m (implicitManifold ξ) univ := by
  obtain ⟨q₀, hq₀⟩ := hM
  obtain ⟨V₀, hV₀_open, _, hpos, _, _⟩ := exists_slice_ball_disintegration hξ hq₀
  have hle : surfaceMeasure n m (implicitManifold ξ) V₀ ≤
      surfaceMeasure n m (implicitManifold ξ) univ := measure_mono (subset_univ _)
  have hlhs : surfaceMeasure n m (implicitManifold ξ) V₀ =
      μHE[n - m] (implicitManifold ξ ∩ V₀) := by
    rw [surfaceMeasure_def, Measure.restrict_apply hV₀_open.measurableSet, inter_comm]
  exact lt_of_lt_of_le (hlhs.symm ▸ hpos) hle

/-- Finiteness of the total surface measure on any compact regular implicit manifold `M`. -/
theorem surfaceMeasure_univ_lt_top
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM_comp : IsCompact (implicitManifold ξ)) :
    surfaceMeasure n m (implicitManifold ξ) univ < ⊤ := by
  have : IsLocallyFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
    isLocallyFiniteMeasure_surfaceMeasure_implicitManifold hξ
  have hlt := hM_comp.measure_lt_top (μ := surfaceMeasure n m (implicitManifold ξ))
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  rwa [surfaceMeasure_def, Measure.restrict_apply hM_meas, inter_self,
    ← Measure.restrict_apply_univ, ← surfaceMeasure_def] at hlt

/-- On a compact regular implicit manifold `M`, `surfaceMeasure n m M` is a finite measure. -/
theorem isFiniteMeasure_surfaceMeasure_of_isCompact
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM_comp : IsCompact (implicitManifold ξ)) :
    IsFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
  ⟨surfaceMeasure_univ_lt_top hξ hM_comp⟩

/-- On a nonempty regular implicit manifold `M` with continuous potential `V` whose Boltzmann
weight `exp (-V)` is `surfaceMeasure`-integrable, `targetMeasure V ξ` is a probability measure. -/
theorem isProbabilityMeasure_targetMeasure_of_integrable
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty) (hV : Continuous V)
    (hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ))) :
    IsProbabilityMeasure (targetMeasure V ξ) := by
  rw [targetMeasure_def]
  have hw_meas : Measurable (targetWeight V) := by
    rw [show targetWeight V = fun q ↦ ENNReal.ofReal (Real.exp (-V q)) from
      funext (targetWeight_def V)]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV.neg.measurable)
  refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · rw [lintegral_pos_iff_support hw_meas]
    have hsupp : Function.support (targetWeight V) = univ := by
      ext q; simp [(targetWeight_pos V q).ne']
    rw [hsupp]
    exact surfaceMeasure_univ_pos hξ hM
  · have hfin := (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).mp hint.hasFiniteIntegral
    simpa only [targetWeight_def, Real.norm_of_nonneg (Real.exp_pos _).le] using hfin.ne

/-- On a nonempty compact regular implicit manifold `M` with continuous potential `V`,
`targetMeasure V ξ` is a probability measure. -/
theorem isProbabilityMeasure_targetMeasure
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : Continuous V) :
    IsProbabilityMeasure (targetMeasure V ξ) := by
  have : IsFiniteMeasure (surfaceMeasure n m (implicitManifold ξ)) :=
    isFiniteMeasure_surfaceMeasure_of_isCompact hξ hM_comp
  obtain ⟨q_min, _, hq_min⟩ := hM_comp.exists_isMinOn hM hV.continuousOn
  have hexp_meas : Measurable (fun q ↦ Real.exp (-V q)) :=
    Real.measurable_exp.comp hV.neg.measurable
  have hint : Integrable (fun q ↦ Real.exp (-V q)) (surfaceMeasure n m (implicitManifold ξ)) := by
    refine (integrable_const (Real.exp (-V q_min))).mono' hexp_meas.aestronglyMeasurable ?_
    rw [surfaceMeasure_def]
    refine (ae_restrict_iff' (isClosed_implicitManifold hξ.smooth.continuous).measurableSet).mpr
      (Filter.Eventually.of_forall fun q hq ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (hq_min hq))
  exact isProbabilityMeasure_targetMeasure_of_integrable hξ hM hV hint

end SliceIntegrationAndSurfaceMeasure

section GlobalTubularDisintegration

variable {n m : ℕ}

/-- **Global Tubular Disintegration Theorem**: for any radius `0 < τ` bounded by Federer's reach on
which `tubularJac` is positive, and any measurable `f : ℝ^n → ℝ≥0∞`, the Lebesgue integral over
`tubularDomain (implicitManifold ξ) τ` disintegrates over `implicitManifold ξ` (`∂μHE[n - m]`) and
normal fibers `{v | ‖normalGrad ξ q v‖ < τ}` with Jacobian `tubularJac ξ q v`. -/
theorem lintegral_tubularDomain_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in tubularDomain (implicitManifold ξ) τ, f x ∂volume =
      ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
        ENNReal.ofReal (tubularJac ξ q v) * f (normalBundleInv ξ (q, v))
        ∂volume ∂μHE[n - m] := by
  classical
  have hslice_all : ∀ q : implicitManifold ξ,
      ∃ V₀ : Set (EuclideanSpace ℝ (Fin n)), IsOpen V₀ ∧ (q : EuclideanSpace ℝ (Fin n)) ∈ V₀ ∧
        ∀ {S₀ : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet S₀ →
          S₀ ⊆ implicitManifold ξ ∩ V₀ →
          ∫⁻ x in {x ∈ tubularDomain (implicitManifold ξ) τ | tubularProj ξ x ∈ S₀}, f x ∂volume =
            ∫⁻ q' in S₀, ∫⁻ v in {v | ‖normalGrad ξ q' v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q' v) * f (normalBundleInv ξ (q', v))
              ∂volume ∂μHE[n - m] := fun q ↦ by
    obtain ⟨V₀, hopen, hmem, _, _, hdis⟩ := exists_slice_ball_disintegration hξ q.2
    exact ⟨V₀, hopen, hmem, fun hS_m hS_sub ↦ hdis hM hτ hreach hjac hS_m hS_sub hf⟩
  choose V_chart hV_open hq_mem_V hV_dis using hslice_all
  have hLind : IsLindelof (implicitManifold ξ) :=
    HereditarilyLindelofSpace.isLindelof (implicitManifold ξ)
  obtain ⟨t, ht_cnt, ht_cov⟩ := hLind.elim_nhds_subcover'
    (fun q hq ↦ V_chart ⟨q, hq⟩) (fun q hq ↦ (hV_open ⟨q, hq⟩).mem_nhds (hq_mem_V ⟨q, hq⟩))
  have ht_ne : t.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hM
    obtain ⟨x, hx_t, _⟩ := mem_iUnion₂.mp (ht_cov hq₀)
    exact ⟨x, hx_t⟩
  obtain ⟨seq, rfl⟩ := ht_cnt.exists_eq_range ht_ne
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ V_chart (seq k)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ implicitManifold ξ ∩ disjointed U k
  have hM_meas : MeasurableSet (implicitManifold ξ) :=
    (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hU_meas : ∀ k, MeasurableSet (U k) := fun k ↦ (hV_open (seq k)).measurableSet
  have hS_meas : ∀ k, MeasurableSet (S k) :=
    fun k ↦ hM_meas.inter (MeasurableSet.disjointed hU_meas k)
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦
    (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hS_union : (⋃ k : ℕ, S k) = implicitManifold ξ := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine inter_eq_left.mpr (ht_cov.trans ?_)
    intro y hy
    obtain ⟨x, ⟨k, rfl⟩, hyx⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion.mpr ⟨k, hyx⟩
  obtain ⟨_, hP_cont, _, _, _, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let T_all := tubularDomain (implicitManifold ξ) τ
  let T : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {x ∈ T_all | tubularProj ξ x ∈ S k}
  have hP_meas : Measurable (T_all.domRestrict (tubularProj ξ)) := hP_cont.domRestrict.measurable
  have hT_meas : ∀ k, MeasurableSet (T k) := fun k ↦ by
    have heq : T k = (Subtype.val : T_all → _) ''
        (T_all.domRestrict (tubularProj ξ) ⁻¹' S k) := by
      ext x
      simp only [T, mem_ofPred, mem_image, Subtype.exists, mem_preimage, domRestrict_apply,
        exists_and_left, exists_prop, exists_eq_right_right]
      tauto
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_tubularDomain _ _)).measurableSet_image
      |>.mpr (hP_meas (hS_meas k))
  have hT_disj : Pairwise (Disjoint on T) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ Set.disjoint_left.mp (hS_disj hij) hxi.2 hxj.2
  have hT_union : (⋃ k : ℕ, T k) = T_all := by
    ext x
    simp only [mem_iUnion, T, mem_ofPred]
    refine ⟨fun ⟨_, h⟩ ↦ h.1, fun hx ↦ ?_⟩
    have hqx : tubularProj ξ x ∈ ⋃ k, S k := hS_union.symm ▸ (hright x hx).1
    obtain ⟨k, hkx⟩ := mem_iUnion.mp hqx
    exact ⟨k, hx, hkx⟩
  change ∫⁻ x in T_all, f x ∂volume = _
  rw [← hT_union, lintegral_iUnion hT_meas hT_disj, ← hS_union, lintegral_iUnion hS_meas hS_disj]
  refine tsum_congr fun k ↦ ?_
  exact hV_dis (seq k) (hS_meas k) (inter_subset_inter_right _ (disjointed_subset U k))

private lemma measurable_inner_lintegral_tubular
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (τ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : EuclideanSpace ℝ (Fin n) ↦
      (implicitManifold ξ).indicator (fun q ↦
        ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) * f (normalBundleInv ξ (q, v)) ∂volume) q := by
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  let M_prod : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    {p | p.1 ∈ implicitManifold ξ ∧ ‖normalGrad ξ p.1 p.2‖ < τ}
  have hng_cont : Continuous (normalGrad ξ) := continuous_normalGrad hξ.smooth
  have hng_app : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      normalGrad ξ p.1 p.2 := (hng_cont.comp continuous_fst).clm_apply continuous_snd
  have hM_prod_meas : MeasurableSet M_prod :=
    (hM_meas.preimage measurable_fst).inter (hng_app.norm.measurable measurableSet_Iio)
  have hjac_meas : Measurable (M_prod.indicator fun p ↦ tubularJac ξ p.1 p.2) := by
    have hind := measurable_indicator_of_continuousOn (hM_meas.prod MeasurableSet.univ)
      (continuousOn_tubularJac hξ)
    have heq : M_prod.indicator (fun p ↦ tubularJac ξ p.1 p.2) =
        M_prod.indicator ((implicitManifold ξ ×ˢ univ).indicator fun p ↦ tubularJac ξ p.1 p.2) := by
      ext p
      by_cases hp : p ∈ M_prod
      · have hpW : p ∈ implicitManifold ξ ×ˢ univ := ⟨hp.1, mem_univ _⟩
        rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hpW]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    rw [heq]
    exact hind.indicator hM_prod_meas
  have hnb_cont : Continuous (normalBundleInv ξ) :=
    (continuous_fst.add hng_app).congr fun p ↦ (normalBundleInv_def ξ p).symm
  let H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun p ↦
    M_prod.indicator (fun p ↦ ENNReal.ofReal (tubularJac ξ p.1 p.2) * f (normalBundleInv ξ p)) p
  have hH_meas : Measurable H := by
    have heq : H = fun p ↦ ENNReal.ofReal (M_prod.indicator (fun p ↦ tubularJac ξ p.1 p.2) p) *
        M_prod.indicator (fun p ↦ f (normalBundleInv ξ p)) p := by
      ext p; by_cases hp : p ∈ M_prod <;> simp [H, hp]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp hjac_meas).mul
      ((hf.comp hnb_cont.measurable).indicator hM_prod_meas)
  have hint_meas : Measurable fun q ↦ ∫⁻ v, H (q, v) ∂volume := hH_meas.lintegral_prod_right'
  have hfun_eq : (fun q : EuclideanSpace ℝ (Fin n) ↦
        (implicitManifold ξ).indicator (fun q ↦
          ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
            ENNReal.ofReal (tubularJac ξ q v) * f (normalBundleInv ξ (q, v)) ∂volume) q) =
      fun q ↦ ∫⁻ v, H (q, v) ∂volume := by
    ext q
    by_cases hq : q ∈ implicitManifold ξ
    · rw [indicator_of_mem hq]
      have hsec : MeasurableSet {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ} :=
        (isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous)
          continuous_const).measurableSet
      rw [← lintegral_indicator hsec]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : ‖normalGrad ξ q v‖ < τ
      · have hp : (q, v) ∈ M_prod := ⟨hq, hv⟩
        simp [H, hp, hv]
      · have hp : (q, v) ∉ M_prod := fun h ↦ hv h.2
        simp [H, hp, hv]
    · rw [indicator_of_notMem hq]
      have h0 : (fun v ↦ H (q, v)) = 0 := by
        ext v
        have hp : (q, v) ∉ M_prod := fun h ↦ hq h.1
        simp [H, hp]
      rw [h0]
      exact lintegral_zero_fun.symm
  rw [hfun_eq]
  exact hint_meas

private theorem setIntegral_tubularDomain_eq_of_nonneg
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ x ∈ tubularDomain (implicitManifold ξ) τ, 0 ≤ g x)
    (hg_int : IntegrableOn g (tubularDomain (implicitManifold ξ) τ) volume) :
    ∫ x in tubularDomain (implicitManifold ξ) τ, g x ∂volume =
      ∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ},
        tubularJac ξ q v * g (normalBundleInv ξ (q, v)) ∂volume)
        ∂(surfaceMeasure n m (implicitManifold ξ)) ∧
    Integrable (fun q ↦ ∫ v in {v | ‖normalGrad ξ q v‖ < τ},
      tubularJac ξ q v * g (normalBundleInv ξ (q, v)) ∂volume)
      (surfaceMeasure n m (implicitManifold ξ)) := by
  let T_τ := tubularDomain (implicitManifold ξ) τ
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  obtain ⟨_, _, _, _, hleft, _⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hg_ae_nn : 0 ≤ᵐ[volume.restrict T_τ] g :=
    (ae_restrict_iff' (measurableSet_tubularDomain _ _)).mpr
      (Filter.Eventually.of_forall hg_nonneg)
  have hlhs : ∫ x in T_τ, g x ∂volume = (∫⁻ x in T_τ, ENNReal.ofReal (g x) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae hg_ae_nn hg_meas.aestronglyMeasurable
  have hdis := lintegral_tubularDomain_eq hξ hM hτ hreach hjac
    (f := fun x ↦ ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hg_meas)
  let Φ_q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun q ↦
    (implicitManifold ξ).indicator (fun q ↦
      ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
        ENNReal.ofReal (tubularJac ξ q v) * ENNReal.ofReal (g (normalBundleInv ξ (q, v))) ∂volume) q
  have hΦ_meas : Measurable Φ_q :=
    measurable_inner_lintegral_tubular hξ τ
      (f := fun x ↦ ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hg_meas)
  have hΦ_eq : ∫⁻ q, Φ_q q ∂μ_S = ∫⁻ x in T_τ, ENNReal.ofReal (g x) ∂volume := by
    change ∫⁻ q, Φ_q q ∂surfaceMeasure n m (implicitManifold ξ) =
      ∫⁻ x in tubularDomain (implicitManifold ξ) τ, ENNReal.ofReal (g x) ∂volume
    rw [surfaceMeasure_def, hdis]
    exact setLIntegral_congr_fun hM_meas fun q hq ↦ indicator_of_mem hq _
  have hlt_top : ∫⁻ x in T_τ, ENNReal.ofReal (g x) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_ae_nn]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ q ∂μ_S, Φ_q q < ⊤ :=
    ae_lt_top hΦ_meas (hΦ_eq.trans_lt hlt_top).ne
  let I_q : EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ∫ v in {v | ‖normalGrad ξ q v‖ < τ},
      tubularJac ξ q v * g (normalBundleInv ξ (q, v)) ∂volume
  have hae_M : ∀ᵐ q ∂μ_S, q ∈ implicitManifold ξ := by
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    exact (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun _ hq ↦ hq)
  have hae_I_eq : ∀ᵐ q ∂μ_S, ENNReal.ofReal (I_q q) = Φ_q q ∧ 0 ≤ I_q q := by
    filter_upwards [hae_M, hae_fin] with q hq hfin
    let V_q := {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ}
    have hVq_meas : MeasurableSet V_q :=
      isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous) continuous_const |>.measurableSet
    let h_v : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun v ↦ tubularJac ξ q v * g (normalBundleInv ξ (q, v))
    have hhv_meas : Measurable h_v := by
      have hjac_v : Continuous fun v ↦ tubularJac ξ q v :=
        (continuousOn_tubularJac hξ).comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨hq, mem_univ _⟩
      have hnb_v : Continuous fun v ↦ normalBundleInv ξ (q, v) := by
        rw [show (fun v ↦ normalBundleInv ξ (q, v)) = fun v ↦ q + normalGrad ξ q v from
          funext fun _ ↦ normalBundleInv_def ξ _]
        exact continuous_const.add (normalGrad ξ q).continuous
      exact hjac_v.measurable.mul (hg_meas.comp hnb_v.measurable)
    have hhv_nn : ∀ v ∈ V_q, 0 ≤ h_v v := fun v hv ↦
      mul_nonneg (tubularJac_nonneg _ _ _) (hg_nonneg _ (hleft (q, v) hq hv).1)
    have hhv_ae_nn : 0 ≤ᵐ[volume.restrict V_q] h_v :=
      (ae_restrict_iff' hVq_meas).mpr (Filter.Eventually.of_forall hhv_nn)
    have hΦq_eq : Φ_q q = ∫⁻ v in V_q, ENNReal.ofReal (h_v v) ∂volume := by
      rw [show Φ_q q = _ from indicator_of_mem hq _]
      refine setLIntegral_congr_fun hVq_meas fun v _ ↦ ?_
      rw [ENNReal.ofReal_mul (tubularJac_nonneg _ _ _)]
    have hhv_int : IntegrableOn h_v V_q volume := by
      refine ⟨hhv_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hhv_ae_nn]
      exact hΦq_eq ▸ hfin
    exact ⟨(ofReal_integral_eq_lintegral_ofReal hhv_int hhv_ae_nn).trans hΦq_eq.symm,
      setIntegral_nonneg hVq_meas hhv_nn⟩
  have hI_ae_meas : AEStronglyMeasurable I_q μ_S := by
    have htoR : Measurable fun q ↦ (Φ_q q).toReal := ENNReal.measurable_toReal.comp hΦ_meas
    refine htoR.aestronglyMeasurable.congr ?_
    filter_upwards [hae_I_eq] with q ⟨heq, hnn⟩
    rw [← heq, ENNReal.toReal_ofReal hnn]
  have hI_ae_nn : 0 ≤ᵐ[μ_S] I_q := hae_I_eq.mono fun _ h ↦ h.2
  have hI_lint : ∫⁻ q, ENNReal.ofReal (I_q q) ∂μ_S = ∫⁻ q, Φ_q q ∂μ_S :=
    lintegral_congr_ae (hae_I_eq.mono fun _ h ↦ h.1)
  have hI_int : Integrable I_q μ_S :=
    ⟨hI_ae_meas, (hasFiniteIntegral_iff_ofReal hI_ae_nn).mpr (hI_lint.trans hΦ_eq ▸ hlt_top)⟩
  refine ⟨?_, hI_int⟩
  rw [hlhs, ← hΦ_eq, ← hI_lint, ← integral_eq_lintegral_of_nonneg_ae hI_ae_nn hI_ae_meas]

/-- **Bochner Tubular Disintegration Theorem**: for any measurable `g : ℝ^n → ℝ` integrable on
`tubularDomain (implicitManifold ξ) τ`, the Bochner integral over `T_τ(M)` disintegrates into an
iterated integral over `surfaceMeasure n m (implicitManifold ξ)` and normal fibers. -/
theorem setIntegral_tubularDomain_eq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    (hg_int : IntegrableOn g (tubularDomain (implicitManifold ξ) τ) volume) :
    ∫ x in tubularDomain (implicitManifold ξ) τ, g x ∂volume =
      ∫ q, (∫ v in {v | ‖normalGrad ξ q v‖ < τ},
        tubularJac ξ q v * g (normalBundleInv ξ (q, v)) ∂volume)
        ∂(surfaceMeasure n m (implicitManifold ξ)) := by
  let T_τ := tubularDomain (implicitManifold ξ) τ
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  let g_pos : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (g x) 0
  let g_neg : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (-g x) 0
  have hg_pos_meas : Measurable g_pos := hg_meas.max measurable_const
  have hg_neg_meas : Measurable g_neg := hg_meas.neg.max measurable_const
  have hg_pos_int : IntegrableOn g_pos T_τ volume :=
    hg_int.norm.mono' hg_pos_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [g_pos, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hg_neg_int : IntegrableOn g_neg T_τ volume :=
    hg_int.norm.mono' hg_neg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [g_neg, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  obtain ⟨heq_pos, hint_pos⟩ := setIntegral_tubularDomain_eq_of_nonneg hξ hM hτ hreach hjac
    hg_pos_meas (fun _ _ ↦ le_max_right _ _) hg_pos_int
  obtain ⟨heq_neg, hint_neg⟩ := setIntegral_tubularDomain_eq_of_nonneg hξ hM hτ hreach hjac
    hg_neg_meas (fun _ _ ↦ le_max_right _ _) hg_neg_int
  have hg_decomp : g = fun x ↦ g_pos x - g_neg x := by
    ext x; simp only [g_pos, g_neg]
    rcases le_total 0 (g x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]
  have hlhs : ∫ x in T_τ, g x ∂volume =
      (∫ x in T_τ, g_pos x ∂volume) - (∫ x in T_τ, g_neg x ∂volume) := by
    conv_lhs => rw [hg_decomp]
    exact integral_sub hg_pos_int hg_neg_int
  rw [hlhs, heq_pos, heq_neg, ← integral_sub hint_pos hint_neg]
  let g_abs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |g x|
  have hg_abs_meas : Measurable g_abs := continuous_abs.measurable.comp hg_meas
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hdis_abs := lintegral_tubularDomain_eq hξ hM hτ hreach hjac
    (f := fun x ↦ ENNReal.ofReal (g_abs x)) (ENNReal.measurable_ofReal.comp hg_abs_meas)
  let Φ_abs : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun q ↦
    (implicitManifold ξ).indicator (fun q ↦
      ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
        ENNReal.ofReal (tubularJac ξ q v) *
          ENNReal.ofReal (|g (normalBundleInv ξ (q, v))|) ∂volume) q
  have hΦ_abs_meas : Measurable Φ_abs :=
    measurable_inner_lintegral_tubular hξ τ
      (f := fun x ↦ ENNReal.ofReal (g_abs x)) (ENNReal.measurable_ofReal.comp hg_abs_meas)
  have hlt_abs : ∫⁻ q, Φ_abs q ∂μ_S < ⊤ := by
    have heq : ∫⁻ q, Φ_abs q ∂μ_S = ∫⁻ x in T_τ, ENNReal.ofReal (‖g x‖) ∂volume := by
      change ∫⁻ q, Φ_abs q ∂surfaceMeasure n m (implicitManifold ξ) =
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ, ENNReal.ofReal (g_abs x) ∂volume
      rw [surfaceMeasure_def, hdis_abs]
      exact setLIntegral_congr_fun hM_meas fun q hq ↦ indicator_of_mem hq _
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hg_int.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ q ∂μ_S, Φ_abs q < ⊤ := ae_lt_top hΦ_abs_meas hlt_abs.ne
  have hae_M : ∀ᵐ q ∂μ_S, q ∈ implicitManifold ξ := by
    rw [show μ_S = (μHE[n - m]).restrict (implicitManifold ξ) from surfaceMeasure_def _ _ _]
    exact (ae_restrict_iff' hM_meas).mpr (Filter.Eventually.of_forall fun _ hq ↦ hq)
  refine integral_congr_ae ?_
  filter_upwards [hae_M, hae_fin] with q hq hfin
  let V_q := {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ}
  have hjac_v : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ tubularJac ξ q v :=
    (continuousOn_tubularJac hξ).comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hq, mem_univ _⟩
  have hnb_v : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦ normalBundleInv ξ (q, v) := by
    rw [show (fun v ↦ normalBundleInv ξ (q, v)) = fun v ↦ q + normalGrad ξ q v from
      funext fun _ ↦ normalBundleInv_def ξ _]
    exact continuous_const.add (normalGrad ξ q).continuous
  let dom_v : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun v ↦ tubularJac ξ q v * |g (normalBundleInv ξ (q, v))|
  have hdom_meas : Measurable dom_v := hjac_v.measurable.mul (hg_abs_meas.comp hnb_v.measurable)
  have hdom_int : IntegrableOn dom_v V_q volume := by
    refine ⟨hdom_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun v ↦ mul_nonneg (tubularJac_nonneg _ _ _) (abs_nonneg _))]
    have hΦ_eq : Φ_abs q = ∫⁻ v in V_q, ENNReal.ofReal (dom_v v) ∂volume := by
      rw [show Φ_abs q = _ from indicator_of_mem hq _]
      refine setLIntegral_congr_fun
        (isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous)
          continuous_const).measurableSet
        fun v _ ↦ (ENNReal.ofReal_mul (tubularJac_nonneg _ _ _)).symm
    exact hΦ_eq ▸ hfin
  have hint_p : IntegrableOn (fun v ↦ tubularJac ξ q v * g_pos (normalBundleInv ξ (q, v)))
      V_q volume :=
    hdom_int.mono' (hjac_v.measurable.mul (hg_pos_meas.comp hnb_v.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        have hgp_nn : 0 ≤ g_pos (normalBundleInv ξ (q, v)) := le_max_right _ _
        have hgp_le : g_pos (normalBundleInv ξ (q, v)) ≤ |g (normalBundleInv ξ (q, v))| :=
          max_le (le_abs_self _) (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tubularJac_nonneg _ _ _),
          abs_of_nonneg hgp_nn]
        exact mul_le_mul_of_nonneg_left hgp_le (tubularJac_nonneg _ _ _))
  have hint_n : IntegrableOn (fun v ↦ tubularJac ξ q v * g_neg (normalBundleInv ξ (q, v)))
      V_q volume :=
    hdom_int.mono' (hjac_v.measurable.mul (hg_neg_meas.comp hnb_v.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        have hgn_nn : 0 ≤ g_neg (normalBundleInv ξ (q, v)) := le_max_right _ _
        have hgn_le : g_neg (normalBundleInv ξ (q, v)) ≤ |g (normalBundleInv ξ (q, v))| :=
          max_le (neg_le_abs _) (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tubularJac_nonneg _ _ _),
          abs_of_nonneg hgn_nn]
        exact mul_le_mul_of_nonneg_left hgn_le (tubularJac_nonneg _ _ _))
  have hsub : (fun v ↦ tubularJac ξ q v * g (normalBundleInv ξ (q, v))) =
      fun v ↦ tubularJac ξ q v * g_pos (normalBundleInv ξ (q, v)) -
        tubularJac ξ q v * g_neg (normalBundleInv ξ (q, v)) := by
    ext v; conv_lhs => rw [hg_decomp]
    ring
  rw [← integral_sub hint_p hint_n, ← hsub]

end GlobalTubularDisintegration

section ExchangeChangeOfVariables

variable {n m : ℕ}

/-- **Exchange Map Change-of-Variables Identity**: for any measurable `F : (ℝ^n × ℝ^n) → ℝ≥0∞` and
admissible tube radius `0 < τ` where `tubularJac > 0`, pullback by `exchangeMap ξ τ` on
`involutiveTube ξ τ` under `(surfaceMeasure n m M).prod volume` multiplies by
`exactExchangeJac ξ`. -/
theorem lintegral_comp_exchangeMap
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in involutiveTube ξ τ, F (exchangeMap ξ τ z)
      ∂((surfaceMeasure n m (implicitManifold ξ)).prod volume) =
    ∫⁻ z in involutiveTube ξ τ, ENNReal.ofReal (exactExchangeJac ξ z) * F z
      ∂((surfaceMeasure n m (implicitManifold ξ)).prod volume) := by
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have : SigmaFinite μ_S := sigmaFinite_surfaceMeasure_implicitManifold hξ
  let D := involutiveTube ξ τ
  have hD_meas : MeasurableSet D := measurableSet_involutiveTube hξ hM hτ hreach
  have hS_meas : Measurable (exchangeMap ξ τ) := measurable_exchangeMap hξ hM hτ hreach
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  obtain ⟨_, _, _, _, hleft, _⟩ := tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let G₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    D.indicator fun z ↦ F (exchangeMap ξ τ z)
  let G₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    D.indicator fun z ↦ ENNReal.ofReal (exactExchangeJac ξ z) * F z
  have hG₁_meas : Measurable G₁ := (hF.comp hS_meas).indicator hD_meas
  have hG₂_meas : Measurable G₂ := by
    have hex_meas : Measurable (D.indicator (exactExchangeJac ξ)) :=
      measurable_indicator_of_continuousOn hD_meas
        (continuousOn_exactExchangeJac hξ hM hτ hreach hjac)
    have heq : G₂ = fun z ↦ ENNReal.ofReal (D.indicator (exactExchangeJac ξ) z) *
        D.indicator F z := by
      ext z; by_cases hz : z ∈ D <;> simp [G₂, hz]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp hex_meas).mul (hF.indicator hD_meas)
  rw [← lintegral_indicator hD_meas, ← lintegral_indicator hD_meas,
    MeasureTheory.lintegral_prod G₁ hG₁_meas.aemeasurable,
    MeasureTheory.lintegral_prod G₂ hG₂_meas.aemeasurable]
  let K_fun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun q q_x ↦
    (implicitManifold ξ).indicator (fun q ↦
      (implicitManifold ξ).indicator (fun q_x ↦
        ∫⁻ v in {v | ‖normalGrad ξ q_x v‖ < τ ∧ ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q_x v) * F (q_x, normalBundleInv ξ (q, v)) ∂volume) q_x) q
  have hG₁_eval : ∫⁻ q, ∫⁻ x, G₁ (q, x) ∂volume ∂μ_S = ∫⁻ q, ∫⁻ q_x, K_fun q q_x ∂μ_S ∂μ_S := by
    change ∫⁻ q, ∫⁻ x, G₁ (q, x) ∂volume ∂surfaceMeasure n m (implicitManifold ξ) =
      ∫⁻ q, ∫⁻ q_x, K_fun q q_x ∂surfaceMeasure n m (implicitManifold ξ)
        ∂surfaceMeasure n m (implicitManifold ξ)
    simp_rw [surfaceMeasure_def]
    refine setLIntegral_congr_fun hM_meas fun q hq ↦ ?_
    have hsupp : ∫⁻ x, G₁ (q, x) ∂volume =
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ, G₁ (q, x) ∂volume := by
      rw [← lintegral_indicator (measurableSet_tubularDomain _ _)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ tubularDomain (implicitManifold ξ) τ
      · simp [hx]
      · have hnotD : (q, x) ∉ D := fun h ↦ hx (mem_involutiveTube_iff.mp h).2.1
        simp [G₁, hx, hnotD]
    rw [hsupp, lintegral_tubularDomain_eq hξ hM hτ hreach hjac
      (f := fun x ↦ G₁ (q, x)) (hG₁_meas.comp (measurable_const.prodMk measurable_id))]
    refine setLIntegral_congr_fun hM_meas fun q_x hqx ↦ ?_
    simp only [K_fun, indicator_of_mem hq, indicator_of_mem hqx]
    have hV1 : MeasurableSet {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q_x v‖ < τ} :=
      (isOpen_lt (continuous_norm.comp (normalGrad ξ q_x).continuous)
        continuous_const).measurableSet
    have hV2 : MeasurableSet {v : EuclideanSpace ℝ (Fin m) |
        ‖normalGrad ξ q_x v‖ < τ ∧ ‖normalGrad ξ q v‖ < τ} :=
      hV1.inter (isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous)
        continuous_const).measurableSet
    rw [← lintegral_indicator hV1, ← lintegral_indicator hV2]
    refine lintegral_congr fun v ↦ ?_
    by_cases hvx : ‖normalGrad ξ q_x v‖ < τ
    · obtain ⟨hnb, hproj, hv_coord⟩ := hleft (q_x, v) hqx hvx
      by_cases hvq : ‖normalGrad ξ q v‖ < τ
      · have hzD : (q, normalBundleInv ξ (q_x, v)) ∈ D := by
          rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
          exact ⟨hq, hnb, by simpa [hv_coord] using hvq⟩
        have hSz : exchangeMap ξ τ (q, normalBundleInv ξ (q_x, v)) =
            (q_x, normalBundleInv ξ (q, v)) := by
          rw [exchangeMap_of_mem hzD, hproj, hv_coord]
        simp [G₁, hvx, hvq, hzD, hSz]
      · have hzD : (q, normalBundleInv ξ (q_x, v)) ∉ D := by
          rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
          rintro ⟨_, _, h⟩; exact hvq (by simpa [hv_coord] using h)
        simp [G₁, hvx, hvq, hzD]
    · simp [hvx]
  have hG₂_eval : ∫⁻ q, ∫⁻ x, G₂ (q, x) ∂volume ∂μ_S = ∫⁻ q, ∫⁻ q_x, K_fun q_x q ∂μ_S ∂μ_S := by
    change ∫⁻ q, ∫⁻ x, G₂ (q, x) ∂volume ∂surfaceMeasure n m (implicitManifold ξ) =
      ∫⁻ q, ∫⁻ q_x, K_fun q_x q ∂surfaceMeasure n m (implicitManifold ξ)
        ∂surfaceMeasure n m (implicitManifold ξ)
    simp_rw [surfaceMeasure_def]
    refine setLIntegral_congr_fun hM_meas fun q hq ↦ ?_
    have hsupp : ∫⁻ x, G₂ (q, x) ∂volume =
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ, G₂ (q, x) ∂volume := by
      rw [← lintegral_indicator (measurableSet_tubularDomain _ _)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ tubularDomain (implicitManifold ξ) τ
      · simp [hx]
      · have hnotD : (q, x) ∉ D := fun h ↦ hx (mem_involutiveTube_iff.mp h).2.1
        simp [G₂, hx, hnotD]
    rw [hsupp, lintegral_tubularDomain_eq hξ hM hτ hreach hjac
      (f := fun x ↦ G₂ (q, x)) (hG₂_meas.comp (measurable_const.prodMk measurable_id))]
    refine setLIntegral_congr_fun hM_meas fun q_x hqx ↦ ?_
    simp only [K_fun, indicator_of_mem hq, indicator_of_mem hqx]
    have hV1 : MeasurableSet {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q_x v‖ < τ} :=
      (isOpen_lt (continuous_norm.comp (normalGrad ξ q_x).continuous)
        continuous_const).measurableSet
    have hV2 : MeasurableSet {v : EuclideanSpace ℝ (Fin m) |
        ‖normalGrad ξ q v‖ < τ ∧ ‖normalGrad ξ q_x v‖ < τ} :=
      (isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous)
        continuous_const).measurableSet.inter hV1
    rw [← lintegral_indicator hV1, ← lintegral_indicator hV2]
    refine lintegral_congr fun v ↦ ?_
    by_cases hvx : ‖normalGrad ξ q_x v‖ < τ
    · obtain ⟨hnb, hproj, hv_coord⟩ := hleft (q_x, v) hqx hvx
      by_cases hvq : ‖normalGrad ξ q v‖ < τ
      · have hzD : (q, normalBundleInv ξ (q_x, v)) ∈ D := by
          rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
          exact ⟨hq, hnb, by simpa [hv_coord] using hvq⟩
        have hjac_qx : 0 < tubularJac ξ q_x v := hjac q_x hqx v hvx
        have hex : ENNReal.ofReal (tubularJac ξ q_x v) *
            ENNReal.ofReal (exactExchangeJac ξ (q, normalBundleInv ξ (q_x, v))) =
            ENNReal.ofReal (tubularJac ξ q v) := by
          rw [← ENNReal.ofReal_mul (tubularJac_nonneg _ _ _), exactExchangeJac_def]
          dsimp only
          rw [hproj, hv_coord, mul_div_cancel₀ _ hjac_qx.ne']
        have hv1 : v ∈ {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q_x v‖ < τ} := hvx
        have hv2 : v ∈ {v : EuclideanSpace ℝ (Fin m) |
            ‖normalGrad ξ q v‖ < τ ∧ ‖normalGrad ξ q_x v‖ < τ} := ⟨hvq, hvx⟩
        rw [indicator_of_mem hv1, indicator_of_mem hv2,
          show G₂ (q, normalBundleInv ξ (q_x, v)) = _ from indicator_of_mem hzD _,
          ← mul_assoc, hex]
      · have hzD : (q, normalBundleInv ξ (q_x, v)) ∉ D := by
          rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
          rintro ⟨_, _, h⟩; exact hvq (by simpa [hv_coord] using h)
        simp [G₂, hvx, hvq, hzD]
    · simp [hvx]
  have hK_meas : Measurable (Function.uncurry K_fun) := by
    let M3 : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin m)) :=
      {t | t.1.1 ∈ implicitManifold ξ ∧ t.1.2 ∈ implicitManifold ξ ∧
        ‖normalGrad ξ t.1.2 t.2‖ < τ ∧ ‖normalGrad ξ t.1.1 t.2‖ < τ}
    have hng_cont : Continuous (normalGrad ξ) := continuous_normalGrad hξ.smooth
    have hng2 : Continuous fun t : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin m) ↦ normalGrad ξ t.1.2 t.2 :=
      (hng_cont.comp (continuous_snd.comp continuous_fst)).clm_apply continuous_snd
    have hng1 : Continuous fun t : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin m) ↦ normalGrad ξ t.1.1 t.2 :=
      (hng_cont.comp (continuous_fst.comp continuous_fst)).clm_apply continuous_snd
    have hM3_meas : MeasurableSet M3 :=
      (hM_meas.preimage (measurable_fst.comp measurable_fst)).inter <|
        (hM_meas.preimage (measurable_snd.comp measurable_fst)).inter <|
          (hng2.norm.measurable measurableSet_Iio).inter (hng1.norm.measurable measurableSet_Iio)
    have hjac_m3 : Measurable (M3.indicator fun t ↦ tubularJac ξ t.1.2 t.2) := by
      let W3 : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin m)) := (univ ×ˢ implicitManifold ξ) ×ˢ univ
      have hW3 : MeasurableSet W3 := (MeasurableSet.univ.prod hM_meas).prod MeasurableSet.univ
      have hcont3 : ContinuousOn (fun t : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin m) ↦ tubularJac ξ t.1.2 t.2) W3 :=
        (continuousOn_tubularJac hξ).comp
          (((continuous_snd.comp continuous_fst).continuousOn).prodMk continuousOn_snd)
          fun _ ht ↦ ⟨ht.1.2, mem_univ _⟩
      have hind3 := measurable_indicator_of_continuousOn hW3 hcont3
      have heq3 : M3.indicator (fun t ↦ tubularJac ξ t.1.2 t.2) =
          M3.indicator (W3.indicator fun t ↦ tubularJac ξ t.1.2 t.2) := by
        ext t
        by_cases ht : t ∈ M3
        · have htW : t ∈ W3 := ⟨⟨mem_univ _, ht.2.1⟩, mem_univ _⟩
          rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem htW]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht]
      rw [heq3]
      exact hind3.indicator hM3_meas
    have harg_cont : Continuous fun t : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin m) ↦ (t.1.2, normalBundleInv ξ (t.1.1, t.2)) :=
      (continuous_snd.comp continuous_fst).prodMk
        (((continuous_fst.comp continuous_fst).add hng1).congr
          fun t ↦ (normalBundleInv_def ξ (t.1.1, t.2)).symm)
    let H3 : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun t ↦
      M3.indicator (fun t ↦ ENNReal.ofReal (tubularJac ξ t.1.2 t.2) *
        F (t.1.2, normalBundleInv ξ (t.1.1, t.2))) t
    have hH3_meas : Measurable H3 := by
      have heq : H3 = fun t ↦ ENNReal.ofReal (M3.indicator (fun t ↦ tubularJac ξ t.1.2 t.2) t) *
          M3.indicator (fun t ↦ F (t.1.2, normalBundleInv ξ (t.1.1, t.2))) t := by
        ext t; by_cases ht : t ∈ M3 <;> simp [H3, ht]
      rw [heq]
      exact (ENNReal.measurable_ofReal.comp hjac_m3).mul
        ((hF.comp harg_cont.measurable).indicator hM3_meas)
    have hK_eq : Function.uncurry K_fun = fun p ↦ ∫⁻ v, H3 (p, v) ∂volume := by
      ext ⟨q, q_x⟩
      simp only [Function.uncurry_apply_pair, K_fun]
      by_cases hq : q ∈ implicitManifold ξ
      · by_cases hqx : q_x ∈ implicitManifold ξ
        · simp only [indicator_of_mem hq, indicator_of_mem hqx]
          have hsec : MeasurableSet {v : EuclideanSpace ℝ (Fin m) |
              ‖normalGrad ξ q_x v‖ < τ ∧ ‖normalGrad ξ q v‖ < τ} :=
            (isOpen_lt (continuous_norm.comp (normalGrad ξ q_x).continuous)
              continuous_const).measurableSet.inter
              (isOpen_lt (continuous_norm.comp (normalGrad ξ q).continuous)
                continuous_const).measurableSet
          rw [← lintegral_indicator hsec]
          refine lintegral_congr fun v ↦ ?_
          by_cases hv : ‖normalGrad ξ q_x v‖ < τ ∧ ‖normalGrad ξ q v‖ < τ
          · have ht : ((q, q_x), v) ∈ M3 := ⟨hq, hqx, hv.1, hv.2⟩
            simp [H3, ht, hv]
          · have ht : ((q, q_x), v) ∉ M3 := fun h ↦ hv ⟨h.2.2.1, h.2.2.2⟩
            simp [H3, ht, hv]
        · simp only [indicator_of_mem hq, indicator_of_notMem hqx]
          have h0 : (fun v ↦ H3 ((q, q_x), v)) = 0 := by
            ext v; have ht : ((q, q_x), v) ∉ M3 := fun h ↦ hqx h.2.1
            simp [H3, ht]
          rw [h0]
          exact lintegral_zero_fun.symm
      · simp only [indicator_of_notMem hq]
        have h0 : (fun v ↦ H3 ((q, q_x), v)) = 0 := by
          ext v; have ht : ((q, q_x), v) ∉ M3 := fun h ↦ hq h.1
          simp [H3, ht]
        rw [h0]
        exact lintegral_zero_fun.symm
    rw [hK_eq]
    exact hH3_meas.lintegral_prod_right'
  rw [hG₁_eval, hG₂_eval, MeasureTheory.lintegral_lintegral_swap hK_meas.aemeasurable]

end ExchangeChangeOfVariables

section GaussianNormalIntegral

variable {n m : ℕ}

/-- Integrability of `u ↦ exp (-a * ‖u‖²)` on `EuclideanSpace ℝ (Fin m)` for `a > 0`. -/
theorem integrable_exp_neg_const_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-a * ‖u‖ ^ 2)) volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hprod : Integrable (fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-a * (x i) ^ 2)) volume :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq ha
  have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-a * ‖u‖ ^ 2)) =
      (fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-a * (x i) ^ 2)) ∘ e := by
    ext u
    simp [Function.comp_apply, e, MeasurableEquiv.toLp_symm_apply, ← Real.exp_sum,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  rw [heq]
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod

/-- Integrability of `u ↦ ‖u‖² * exp (-a * ‖u‖²)` on `EuclideanSpace ℝ (Fin m)` for `a > 0`. -/
theorem integrable_norm_sq_mul_exp_neg_const_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦ ‖u‖ ^ 2 * Real.exp (-a * ‖u‖ ^ 2)) volume := by
  have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦
      (2 / a) * Real.exp (-(a / 2) * ‖u‖ ^ 2)) volume :=
    (integrable_exp_neg_const_mul_norm_sq (half_pos ha)).const_mul (2 / a)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact ((continuous_norm.pow 2).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hle1 : (a / 2) * ‖u‖ ^ 2 ≤ Real.exp ((a / 2) * ‖u‖ ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hle2 : ‖u‖ ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * ‖u‖ ^ 2) :=
      calc ‖u‖ ^ 2 = (2 / a) * ((a / 2) * ‖u‖ ^ 2) := by field_simp [ha.ne']
        _ ≤ (2 / a) * Real.exp ((a / 2) * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
    calc ‖u‖ ^ 2 * Real.exp (-a * ‖u‖ ^ 2)
      _ ≤ ((2 / a) * Real.exp ((a / 2) * ‖u‖ ^ 2)) * Real.exp (-a * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle2 (Real.exp_pos _).le
      _ = (2 / a) * Real.exp (-(a / 2) * ‖u‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Standard isotropic Gaussian integral on `EuclideanSpace ℝ (Fin m)`:
`∫ u, exp (-‖u‖²) = π^(m / 2)`. -/
theorem integral_exp_neg_norm_sq :
    ∫ u : EuclideanSpace ℝ (Fin m), Real.exp (-‖u‖ ^ 2) ∂volume =
      Real.pi ^ ((m : ℝ) / 2) := by
  let e := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  let g : (Fin m → ℝ) → ℝ := fun x ↦ ∏ i : Fin m, Real.exp (-1 * (x i) ^ 2)
  have heq : (fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖u‖ ^ 2)) = fun u ↦ g (e u) := by
    ext u
    simp [g, e, MeasurableEquiv.toLp_symm_apply, ← Real.exp_sum,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_neg_distrib]
  rw [heq, hmp.integral_comp e.measurableEmbedding g]
  simp only [g]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)),
    Fintype.card_fin, integral_gaussian 1, div_one, Real.sqrt_eq_rpow Real.pi,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  ring

/-- **Gram Gaussian Normal Integral** (Section 4.2, proof of Theorem 4.2): for `q ∈ M` under
`ConstraintAssumptions ξ`, `∫ w, exp (-‖G(q) w‖²) dw = π^(m / 2) / det G(q)`. -/
theorem integral_exp_neg_norm_gramOp_sq
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-‖gramOp ξ q w‖ ^ 2) ∂volume =
      Real.pi ^ ((m : ℝ) / 2) / (gramMatrix ξ q).det := by
  have hbij := gramOp_bijective_of_mem hξ hq
  have hdet_pos := det_gramMatrix_pos_of_mem hξ hq
  have himg : (gramOp ξ q) '' (univ : Set (EuclideanSpace ℝ (Fin m))) = univ :=
    image_univ_of_surjective hbij.2
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := gramOp ξ q) (f' := fun _ ↦ gramOp ξ q) MeasurableSet.univ
    (fun w _ ↦ (gramOp ξ q).hasFDerivAt.hasFDerivWithinAt) hbij.1.injOn
    (fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖u‖ ^ 2))
  rw [himg, setIntegral_univ, setIntegral_univ] at hjac
  have hdet_eq : |(gramOp ξ q).det| = (gramMatrix ξ q).det := by
    change |(gramOp ξ q).toLinearMap.det| = (gramMatrix ξ q).det
    rw [← det_gramMatrix_eq, abs_of_pos hdet_pos]
  simp_rw [hdet_eq, smul_eq_mul] at hjac
  rw [integral_const_mul, integral_exp_neg_norm_sq] at hjac
  exact eq_div_of_mul_eq hdet_pos.ne' (by linarith)

end GaussianNormalIntegral

end Papers.arxiv_2604_22055
