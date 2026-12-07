module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14037.CommonDirections
public import Papers.arxiv_2610_14037.FenchelYoung
public import Papers.arxiv_2610_14037.GnomonicChart

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Int.Interval

/-!
# Supporting-Direction Caps and the Quantitative L² Bound

Formalization of the supporting-cap operator, regularity and integrability lemmas, and the
quantitative spherical `L²` bound from Section 4 (`\label{sec:caps}`, Proposition
`\label{prop:cap-bound}`) of Samuel Korsky, "Sharp Antipode-Neighbor Bounds in Every Dimension"
(`arXiv:2610.14037`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.14037».supportingCapOp`: finite linear combination of indicator functions of
  supporting-direction caps `\Omega_K(z, \tau)` on `S^{d-1}`, with `supportingCapOp_def`,
  `supportingCapOp_apply`, `supportingCapOp_nonneg`, `abs_supportingCapOp_le`, and
  `supportingCapOp_abs_le`.
* `Papers.«arxiv-2610.14037».continuous_supportFun`,
  `Papers.«arxiv-2610.14037».isClosed_supportingCap`,
  `Papers.«arxiv-2610.14037».measurableSet_supportingCap`,
  `Papers.«arxiv-2610.14037».measurable_supportingCapOp`,
  `Papers.«arxiv-2610.14037».integrable_supportingCapOp`,
  `Papers.«arxiv-2610.14037».integrable_supportingCapOp_sq`: Lipschitz continuity of the support
  function, closedness and measurability of supporting caps, and spherical `L²` integrability of
  `supportingCapOp`.
* `Papers.«arxiv-2610.14037».supporting_cap_l2_bound_sq` and
  `Papers.«arxiv-2610.14037».supporting_cap_l2_bound`: quantitative `L²` estimate on `S^{d-1}`
  for `d \ge 2` (Proposition `\label{prop:cap-bound}`).
* `Papers.«arxiv-2610.14037».supportingCap_witness_dim_two`: concrete two-dimensional non-vacuity
  witness on `closedUnitCube 2` with three overlapping supporting caps.

## Source correspondence

* `Antipodes_3.tex`, Section 4 (`\label{sec:caps}`):
  - Definition of `C_{K, \tau}`: `supportingCapOp`, `supportingCapOp_def`, `supportingCapOp_apply`.
  - `\label{prop:cap-bound}` and `\label{eq:cap-bound}`: `supporting_cap_l2_bound_sq`,
    `supporting_cap_l2_bound`.
  - `\label{eq:homogeneous-deficit}`, `\label{eq:deficit-decomposition}`,
    `\label{eq:gap-below-deficit}`, `\label{eq:vertical-multiplicity}`,
    `\label{eq:aggregation-bound}`: chartwise reduction and vertical height multiplicity estimates
    in the proof of `supporting_cap_l2_bound_sq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2610_14037

/-! ### Section 1: Supporting-cap operator, regularity, and spherical integrability -/

section OperatorAndRegularity

/-- Supporting-cap operator $\mathcal{C}_{K,\tau} c(u) = \sum_{z \in \Gamma} c(z)\,
\mathbf{1}_{\Omega_K(z,\tau)}(u)$ on the Euclidean unit sphere $S^{d-1}$. -/
noncomputable def supportingCapOp {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  ∑ z ∈ Γ, c z * (supportingCap K z τ).indicator (fun _ ↦ (1 : ℝ)) u

/-- Definitional unfolding of `supportingCapOp`. -/
theorem supportingCapOp_def {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    supportingCapOp K Γ τ c u =
      ∑ z ∈ Γ, c z * (supportingCap K z τ).indicator (fun _ ↦ (1 : ℝ)) u :=
  rfl

/-- Evaluation formula for `supportingCapOp`. -/
@[simp, grind =]
theorem supportingCapOp_apply {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    supportingCapOp K Γ τ c u =
      ∑ z ∈ Γ, c z * (supportingCap K z τ).indicator (fun _ ↦ (1 : ℝ)) u :=
  rfl

/-- Nonnegativity of `supportingCapOp` when all coefficients on `Γ` are nonnegative. -/
theorem supportingCapOp_nonneg {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {Γ : Finset (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ z ∈ Γ, 0 ≤ c z)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ supportingCapOp K Γ τ c u := by
  rw [supportingCapOp_apply]
  refine Finset.sum_nonneg fun z hz ↦ ?_
  exact mul_nonneg (hc z hz) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- Pointwise domination of `|supportingCapOp K Γ τ c u|` by `supportingCapOp` with absolute
coefficients. -/
theorem abs_supportingCapOp_le {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |supportingCapOp K Γ τ c u| ≤ supportingCapOp K Γ τ (fun z ↦ |c z|) u := by
  rw [supportingCapOp_apply, supportingCapOp_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]

/-- Uniform `ℓ¹` bound on `|supportingCapOp K Γ τ c u|` over the unit sphere. -/
theorem supportingCapOp_abs_le {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |supportingCapOp K Γ τ c u| ≤ ∑ z ∈ Γ, |c z| := by
  refine (abs_supportingCapOp_le K Γ τ c u).trans ?_
  rw [supportingCapOp_apply]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hind : (supportingCap K z τ).indicator (fun _ ↦ (1 : ℝ)) u ≤ 1 := by
    by_cases hu : u ∈ supportingCap K z τ
    · simp [hu]
    · simp [hu]
  exact mul_le_of_le_one_right (abs_nonneg _) hind

/-- Continuity of the homogeneous support function `supportFun K` for any compact set
`K ⊆ ℝ^d`. -/
theorem continuous_supportFun {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) : Continuous (supportFun K) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have hzero : supportFun (∅ : Set (EuclideanSpace ℝ (Fin d))) = fun _ ↦ 0 := by
      ext q
      simp [supportFun_def]
    rw [hzero]
    exact continuous_const
  · obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set R : ℝ := max R₀ 0
    have hR_nn : 0 ≤ R := le_max_right R₀ 0
    have hbound : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy ↦ by
      have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ := hR₀ hy
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R₀ 0)
    have hstep : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin d),
        supportFun K q₁ ≤ supportFun K q₂ + R * ‖q₁ - q₂‖ := fun q₁ q₂ ↦ by
      rw [supportFun_def]
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ⟪y, q₁⟫ = ⟪y, q₂⟫ + ⟪y, q₁ - q₂⟫ := by
        rw [inner_sub_right]
        ring
      have h2 : ⟪y, q₁ - q₂⟫ ≤ R * ‖q₁ - q₂‖ :=
        (real_inner_le_norm y (q₁ - q₂)).trans
          (mul_le_mul_of_nonneg_right (hbound y hy) (norm_nonneg _))
      linarith [inner_le_supportFun hK_cpt hy q₂]
    have hlip : LipschitzWith ⟨R, hR_nn⟩ (supportFun K) :=
      LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        change |supportFun K q₁ - supportFun K q₂| ≤ R * ‖q₁ - q₂‖
        rw [abs_sub_le_iff]
        refine ⟨?_, ?_⟩
        · linarith [hstep q₁ q₂]
        · have h := hstep q₂ q₁
          rw [norm_sub_rev] at h
          linarith
    exact hlip.continuous

/-- Every supporting-direction cap `supportingCap K z τ` of a compact set `K` is closed in
the unit sphere. -/
theorem isClosed_supportingCap {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (z : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    IsClosed (supportingCap K z τ) := by
  have hcont : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      supportFun K (u : EuclideanSpace ℝ (Fin d)) - ⟪z, (u : EuclideanSpace ℝ (Fin d))⟫ :=
    ((continuous_supportFun hK_cpt).comp continuous_subtype_val).sub
      (continuous_const.inner continuous_subtype_val)
  rw [supportingCap_def]
  exact isClosed_le hcont continuous_const

/-- Every supporting-direction cap `supportingCap K z τ` of a compact set `K` is Borel
measurable. -/
theorem measurableSet_supportingCap {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (z : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    MeasurableSet (supportingCap K z τ) :=
  (isClosed_supportingCap hK_cpt z τ).measurableSet

/-- Measurability of `supportingCapOp K Γ τ c` on the unit sphere when `K` is compact. -/
theorem measurable_supportingCapOp {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (supportingCapOp K Γ τ c) := by
  have heq : supportingCapOp K Γ τ c = fun u ↦
      ∑ z ∈ Γ, c z * (supportingCap K z τ).indicator (fun _ ↦ (1 : ℝ)) u := by
    ext u
    exact supportingCapOp_def K Γ τ c u
  rw [heq]
  exact Finset.measurable_sum Γ fun z _ ↦
    measurable_const.mul (measurable_const.indicator (measurableSet_supportingCap hK_cpt z τ))

/-- Spherical integrability of `supportingCapOp K Γ τ c` against `volume.toSphere` when `K` is
compact. -/
theorem integrable_supportingCapOp {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable (supportingCapOp K Γ τ c)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  refine Integrable.of_bound
    (measurable_supportingCapOp hK_cpt Γ τ c).aestronglyMeasurable
    (∑ z ∈ Γ, |c z|) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  exact supportingCapOp_abs_le K Γ τ c u

/-- Spherical `L²`-integrability of `supportingCapOp K Γ τ c` against `volume.toSphere` when `K`
is compact. -/
theorem integrable_supportingCapOp_sq {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K) (Γ : Finset (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable (fun u ↦ (supportingCapOp K Γ τ c u) ^ 2)
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  refine Integrable.of_bound
    ((measurable_supportingCapOp hK_cpt Γ τ c).pow_const 2).aestronglyMeasurable
    ((∑ z ∈ Γ, |c z|) ^ 2) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (supportingCapOp_abs_le K Γ τ c u) 2

end OperatorAndRegularity

/-! ### Section 2: Gnomonic chart reduction and Proposition `prop:cap-bound` -/

section CapBoundProof

private noncomputable def chartVec (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (MeasureTheory.euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (p, (1 : ℝ)))

private lemma continuous_chartVec (m : ℕ) : Continuous (chartVec m) :=
  (MeasureTheory.euclideanSpaceSuccEquiv m).symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin m)) ℝ).comp
      (continuous_id.prodMk continuous_const))

private lemma chartVec_conv_comb (m : ℕ) (p₁ p₂ : EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (hab : a + b = 1) :
    chartVec m (a • p₁ + b • p₂) = a • chartVec m p₁ + b • chartVec m p₂ := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [chartVec, hab, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [chartVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma inner_chartVec (m : ℕ) (z' : EuclideanSpace ℝ (Fin (m + 1)))
    (p : EuclideanSpace ℝ (Fin m)) :
    ⟪z', chartVec m p⟫ = ⟪p, MeasureTheory.euclideanDropLast m z'⟫ + z' (Fin.last m) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  have hcast : ∀ i : Fin m, chartVec m p i.castSucc = p i := fun i ↦ by
    simp [chartVec]
  have hlast : chartVec m p (Fin.last m) = 1 := by
    simp [chartVec]
  simp_rw [hcast, hlast, MeasureTheory.euclideanDropLast_apply]
  change (∑ i : Fin m, p i * z' i.castSucc) + 1 * z' (Fin.last m) =
    (∑ i : Fin m, z' i.castSucc * p i) + z' (Fin.last m)
  simp only [one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private noncomputable def chartSupportFun (m : ℕ)
    (K' : Set (EuclideanSpace ℝ (Fin (m + 1)))) (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  supportFun K' (chartVec m p)

private lemma continuous_chartSupportFun (m : ℕ)
    {K' : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK'_cpt : IsCompact K') :
    Continuous (chartSupportFun m K') :=
  (continuous_supportFun hK'_cpt).comp (continuous_chartVec m)

private lemma convexOn_chartSupportFun (m : ℕ)
    {K' : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK'_cpt : IsCompact K')
    (hK'_ne : K'.Nonempty) :
    ConvexOn ℝ (closedUnitCube m) (chartSupportFun m K') := by
  refine ⟨convex_closedUnitCube m, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [chartSupportFun, chartVec_conv_comb m p₁ p₂ hab]
  rw [supportFun_def]
  refine csSup_le (hK'_ne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hlin : ⟪y, a • chartVec m p₁ + b • chartVec m p₂⟫ =
      a * ⟪y, chartVec m p₁⟫ + b * ⟪y, chartVec m p₂⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (inner_le_supportFun hK'_cpt hy (chartVec m p₁)) ha
  have h2 := mul_le_mul_of_nonneg_left (inner_le_supportFun hK'_cpt hy (chartVec m p₂)) hb
  simpa only [smul_eq_mul] using hlin.le.trans (add_le_add h1 h2)

private lemma supportFun_image_linearIsometryEquiv {d : ℕ}
    (S : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d)) :
    supportFun (S '' K) (S q) = supportFun K q := by
  simp only [supportFun_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (S.inner_map_map y q).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨S y, ⟨y, hy, rfl⟩, S.inner_map_map y q⟩

private lemma homogeneous_support_deficit_eq {m : ℕ}
    (k : Fin (m + 1)) (b : Bool)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_cpt : IsCompact K)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (p : EuclideanSpace ℝ (Fin m)) :
    let S := signedCoordPermEquiv m k b
    let u := S.symm.sphereEquiv 1 (gnomonicCoord m p)
    Real.sqrt (1 + ‖p‖ ^ 2) * (supportFun K (u : EuclideanSpace ℝ (Fin (m + 1))) -
        ⟪z, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫) =
      chartSupportFun m (S '' K) p - ⟪p, MeasureTheory.euclideanDropLast m (S z)⟫ -
        (S z) (Fin.last m) := by
  intro S u
  have hK_S_cpt : IsCompact (S '' K) := hK_cpt.image S.continuous
  have hSu : S (u : EuclideanSpace ℝ (Fin (m + 1))) =
      (gnomonicCoord m p : EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, S.apply_symm_apply]
  have hsupp_eq : supportFun K (u : EuclideanSpace ℝ (Fin (m + 1))) =
      (1 / Real.sqrt (1 + ‖p‖ ^ 2)) * chartSupportFun m (S '' K) p := by
    rw [← supportFun_image_linearIsometryEquiv S K _, hSu, coe_gnomonicCoord_apply]
    change supportFun (S '' K) ((1 / Real.sqrt (1 + ‖p‖ ^ 2)) • chartVec m p) = _
    exact supportFun_smul_of_nonneg hK_S_cpt (chartVec m p) (by positivity)
  have hinner_eq : ⟪z, (u : EuclideanSpace ℝ (Fin (m + 1)))⟫ =
      (1 / Real.sqrt (1 + ‖p‖ ^ 2)) *
        (⟪p, MeasureTheory.euclideanDropLast m (S z)⟫ + (S z) (Fin.last m)) := by
    rw [← S.inner_map_map z _, hSu, coe_gnomonicCoord_apply]
    change ⟪S z, (1 / Real.sqrt (1 + ‖p‖ ^ 2)) • chartVec m p⟫ = _
    rw [inner_smul_right, inner_chartVec]
  have hr_pos : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hsupp_eq, hinner_eq]
  field_simp [hr_pos.ne']
  ring

private lemma last_le_neg_restrictedConj {m : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK'_cpt : IsCompact K')
    {z' : EuclideanSpace ℝ (Fin (m + 1))} (hz' : z' ∈ K') :
    z' (Fin.last m) ≤
      -restrictedConj (closedUnitCube m) (chartSupportFun m K')
        (MeasureTheory.euclideanDropLast m z') := by
  have hcube_ne : (closedUnitCube m).Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hf_cont : ContinuousOn (chartSupportFun m K') (closedUnitCube m) :=
    (continuous_chartSupportFun m hK'_cpt).continuousOn
  have hconj_le :
      restrictedConj (closedUnitCube m) (chartSupportFun m K')
          (MeasureTheory.euclideanDropLast m z') ≤
        -(z' (Fin.last m)) := by
    rw [restrictedConj_le_iff (isCompact_closedUnitCube m) hcube_ne hf_cont]
    intro p _
    have hle := inner_le_supportFun hK'_cpt hz' (chartVec m p)
    rw [inner_chartVec] at hle
    change ⟪p, MeasureTheory.euclideanDropLast m z'⟫ - chartSupportFun m K' p ≤
      -(z' (Fin.last m))
    dsimp only [chartSupportFun]
    linarith
  linarith

private lemma cap_implies_gap_and_height {m : ℕ}
    (k : Fin (m + 1)) (b : Bool)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_cpt : IsCompact K)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ K)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ closedUnitCube m)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcap : (signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p) ∈
      supportingCap K z τ) :
    let S := signedCoordPermEquiv m k b
    let z' := S z
    let x := MeasureTheory.euclideanDropLast m z'
    let f := chartSupportFun m (S '' K)
    let β := -restrictedConj (closedUnitCube m) f x
    let η := Real.sqrt ((m : ℝ) + 1) * τ
    fenchelGap (closedUnitCube m) f p x ≤ η ∧ β - η ≤ z' (Fin.last m) := by
  intro S z' x f β η
  have hK_S_cpt : IsCompact (S '' K) := hK_cpt.image S.continuous
  have hz' : z' ∈ S '' K := ⟨z, hz, rfl⟩
  have hdef_le : Real.sqrt (1 + ‖p‖ ^ 2) *
      (supportFun K ((S.symm.sphereEquiv 1 (gnomonicCoord m p) :
        EuclideanSpace ℝ (Fin (m + 1)))) -
        ⟪z, (S.symm.sphereEquiv 1 (gnomonicCoord m p) :
          EuclideanSpace ℝ (Fin (m + 1)))⟫) ≤ η := by
    have hsqrt_le : Real.sqrt (1 + ‖p‖ ^ 2) ≤ Real.sqrt ((m : ℝ) + 1) :=
      Real.sqrt_le_sqrt (one_add_norm_sq_le_of_mem_closedUnitCube hp)
    have hcap_le : supportFun K ((S.symm.sphereEquiv 1 (gnomonicCoord m p) :
        EuclideanSpace ℝ (Fin (m + 1)))) -
        ⟪z, (S.symm.sphereEquiv 1 (gnomonicCoord m p) :
          EuclideanSpace ℝ (Fin (m + 1)))⟫ ≤ τ :=
      mem_supportingCap.mp hcap
    exact (mul_le_mul_of_nonneg_left hcap_le (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hsqrt_le hτ)
  have hhom : Real.sqrt (1 + ‖p‖ ^ 2) *
      (supportFun K ((S.symm.sphereEquiv 1 (gnomonicCoord m p) :
        EuclideanSpace ℝ (Fin (m + 1)))) -
        ⟪z, (S.symm.sphereEquiv 1 (gnomonicCoord m p) :
          EuclideanSpace ℝ (Fin (m + 1)))⟫) =
      f p - ⟪p, x⟫ - z' (Fin.last m) :=
    homogeneous_support_deficit_eq k b hK_cpt z p
  have hdecomp : f p - ⟪p, x⟫ - z' (Fin.last m) =
      fenchelGap (closedUnitCube m) f p x + (β - z' (Fin.last m)) := by
    simp only [fenchelGap_def, β]
    ring
  have hgap_nn : 0 ≤ fenchelGap (closedUnitCube m) f p x :=
    fenchelGap_nonneg (isCompact_closedUnitCube m)
      (continuous_chartSupportFun m hK_S_cpt).continuousOn hp x
  have hslack_nn : 0 ≤ β - z' (Fin.last m) :=
    sub_nonneg.mpr (last_le_neg_restrictedConj hK_S_cpt hz')
  have hsum_le : fenchelGap (closedUnitCube m) f p x + (β - z' (Fin.last m)) ≤ η := by
    linarith [hdef_le, hhom, hdecomp]
  exact ⟨by linarith, by linarith⟩

private lemma verticalFiber_card_le {m : ℕ} {δ η β : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (T : Finset (EuclideanSpace ℝ (Fin (m + 1)))) (x : EuclideanSpace ℝ (Fin m))
    (hT_grid : ∀ z' ∈ T, isGridPoint δ z')
    (hT_drop : ∀ z' ∈ T, MeasureTheory.euclideanDropLast m z' = x)
    (hT_lo : ∀ z' ∈ T, β - η ≤ z' (Fin.last m))
    (hT_hi : ∀ z' ∈ T, z' (Fin.last m) ≤ β) :
    (T.card : ℝ) ≤ 1 + η / δ := by
  classical
  let a : ℤ := Int.ceil ((β - η) / δ)
  let b : ℤ := Int.floor (β / δ)
  let kfun : ↥T → ℤ := fun z' ↦ Classical.choose (hT_grid z'.1 z'.2 (Fin.last m))
  have hkfun_spec : ∀ z' : ↥T, z'.1 (Fin.last m) = (kfun z' : ℝ) * δ := fun z' ↦
    Classical.choose_spec (hT_grid z'.1 z'.2 (Fin.last m))
  have hkfun_inj : Function.Injective kfun := by
    intro z₁ z₂ hkeq
    refine Subtype.ext ?_
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hkfun_spec z₁, hkfun_spec z₂, hkeq]
    · have h1 : z₁.1 i.castSucc = MeasureTheory.euclideanDropLast m z₁.1 i := rfl
      have h2 : z₂.1 i.castSucc = MeasureTheory.euclideanDropLast m z₂.1 i := rfl
      rw [h1, h2, hT_drop z₁.1 z₁.2, hT_drop z₂.1 z₂.2]
  have himg_sub : (Finset.univ : Finset ↥T).image kfun ⊆ Finset.Icc a b := by
    intro k hk
    obtain ⟨z', _, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · refine Int.ceil_le.mpr ?_
      rw [div_le_iff₀ hδ, ← hkfun_spec z']
      exact hT_lo z'.1 z'.2
    · refine Int.le_floor.mpr ?_
      rw [le_div_iff₀ hδ, ← hkfun_spec z']
      exact hT_hi z'.1 z'.2
  have hcard_le : T.card ≤ (Finset.Icc a b).card := by
    calc T.card = (Finset.univ : Finset ↥T).card := (Fintype.card_coe T).symm
      _ = ((Finset.univ : Finset ↥T).image kfun).card :=
          (Finset.card_image_of_injective _ hkfun_inj).symm
      _ ≤ (Finset.Icc a b).card := Finset.card_le_card himg_sub
  by_cases hab : a ≤ b
  · have hcard_int : ((Finset.Icc a b).card : ℤ) = b + 1 - a :=
      Int.card_Icc_of_le (a := a) (b := b) (by omega)
    have hcard_real : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      exact_mod_cast hcard_int
    have hT_real : (T.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
      have hcast : (T.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast hcard_le
      exact hcast.trans_eq hcard_real
    have hb_le : (b : ℝ) ≤ β / δ := Int.floor_le (β / δ)
    have ha_ge : (β - η) / δ ≤ (a : ℝ) := Int.le_ceil ((β - η) / δ)
    have hdiff : β / δ + 1 - (β - η) / δ = 1 + η / δ := by ring
    linarith
  · have hIcc_empty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hIcc_empty, Finset.card_empty] at hcard_le
    have hT0 : T.card = 0 := Nat.eq_zero_of_le_zero hcard_le
    rw [hT0, Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg hη hδ.le)

private lemma integrableOn_chart_supportingCapOp_sq {m : ℕ}
    (k : Fin (m + 1)) (b : Bool)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_cpt : IsCompact K)
    (Γ : Finset (EuclideanSpace ℝ (Fin (m + 1)))) (τ : ℝ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    IntegrableOn
      (fun p ↦ (supportingCapOp K Γ τ c
        ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p))) ^ 2)
      (closedUnitCube m) := by
  let S := signedCoordPermEquiv m k b
  have hS_meas : Measurable (S.symm.sphereEquiv 1) :=
    (S.symm.isometry_sphereEquiv 1).continuous.measurable
  have hg_meas : Measurable (fun p ↦ (supportingCapOp K Γ τ c
      (S.symm.sphereEquiv 1 (gnomonicCoord m p))) ^ 2) :=
    ((measurable_supportingCapOp hK_cpt Γ τ c).comp
      (hS_meas.comp (measurable_gnomonicCoord m))).pow_const 2
  refine IntegrableOn.of_bound (isCompact_closedUnitCube m).measure_lt_top
    hg_meas.aestronglyMeasurable ((∑ z ∈ Γ, |c z|) ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (supportingCapOp_abs_le K Γ τ c _) 2

private lemma integrableOn_fenchelGap_sum_sq {m : ℕ}
    {K' : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK'_cpt : IsCompact K')
    (Λ_x : Finset (EuclideanSpace ℝ (Fin m))) (η : ℝ)
    (cTilde : EuclideanSpace ℝ (Fin m) → ℝ) :
    IntegrableOn
      (fun p ↦ (∑ x ∈ Λ_x, cTilde x *
        (if fenchelGap (closedUnitCube m) (chartSupportFun m K') p x ≤ η then 1 else 0)) ^ 2)
      (closedUnitCube m) := by
  classical
  let f := chartSupportFun m K'
  have hf_cont : Continuous f := continuous_chartSupportFun m hK'_cpt
  have hmeas : Measurable (fun p ↦ (∑ x ∈ Λ_x, cTilde x *
      (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2) := by
    refine (Finset.measurable_sum Λ_x fun x _ ↦ measurable_const.mul ?_).pow_const 2
    have hgap_cont : Continuous (fun p ↦ fenchelGap (closedUnitCube m) f p x) := by
      simp only [fenchelGap_def]
      exact (hf_cont.add continuous_const).sub (continuous_id.inner continuous_const)
    exact Measurable.ite (hgap_cont.measurable measurableSet_Iic) measurable_const measurable_const
  refine IntegrableOn.of_bound (isCompact_closedUnitCube m).measure_lt_top
    hmeas.aestronglyMeasurable ((∑ x ∈ Λ_x, |cTilde x|) ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have habs : |∑ x ∈ Λ_x, cTilde x *
      (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)| ≤
      ∑ x ∈ Λ_x, |cTilde x| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul]
    split_ifs <;> simp
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma chart_supportingCapOp_sq_le {m : ℕ} (hm : 1 ≤ m)
    (k : Fin (m + 1)) (b : Bool)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (Γ : Finset (EuclideanSpace ℝ (Fin (m + 1))))
    (hΓ_grid : ∀ z ∈ Γ, isGridPoint δ z)
    (hΓ_sub : (Γ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ K)
    {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    ∫ p in closedUnitCube m,
        (supportingCapOp K Γ τ c
          ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p))) ^ 2 ≤
      ((8 : ℝ) ^ m) ^ 2 * (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) * (1 + τ / δ) ^ (m + 1) *
        ∑ z ∈ Γ, (c z) ^ 2 := by
  classical
  let S := signedCoordPermEquiv m k b
  let K_S : Set (EuclideanSpace ℝ (Fin (m + 1))) := S '' K
  let Γ_S : Finset (EuclideanSpace ℝ (Fin (m + 1))) := Γ.image S
  have hK_S_cpt : IsCompact K_S := hK_cpt.image S.continuous
  have hK_S_ne : K_S.Nonempty := hK_ne.image S
  have hΓ_S_grid : ∀ z' ∈ Γ_S, isGridPoint δ z' := fun z' hz' ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    exact (signedCoordPermEquiv_mem_lattice_iff m k b δ z).mp (hΓ_grid z hz)
  have hΓ_S_sub : (Γ_S : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ K_S := by
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz')
    exact ⟨z, hΓ_sub hz, rfl⟩
  let f : EuclideanSpace ℝ (Fin m) → ℝ := chartSupportFun m K_S
  have hf_cont : ContinuousOn f (closedUnitCube m) :=
    (continuous_chartSupportFun m hK_S_cpt).continuousOn
  have hf_conv : ConvexOn ℝ (closedUnitCube m) f := convexOn_chartSupportFun m hK_S_cpt hK_S_ne
  let η : ℝ := Real.sqrt ((m : ℝ) + 1) * τ
  have hη : 0 ≤ η := mul_nonneg (Real.sqrt_nonneg _) hτ.le
  let β : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ -restrictedConj (closedUnitCube m) f x
  let Λ_x : Finset (EuclideanSpace ℝ (Fin m)) := Γ_S.image (MeasureTheory.euclideanDropLast m)
  have hΛ_x_grid : ∀ x ∈ Λ_x, isGridPoint δ x := fun x hx ↦ by
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hx
    intro i
    simpa [MeasureTheory.euclideanDropLast_apply] using hΓ_S_grid z' hz' i.castSucc
  let T : EuclideanSpace ℝ (Fin m) → Finset (EuclideanSpace ℝ (Fin (m + 1))) := fun x ↦
    Γ_S.filter fun z' ↦ MeasureTheory.euclideanDropLast m z' = x ∧ β x - η ≤ z' (Fin.last m)
  have hT_sub : ∀ x ∈ Λ_x, T x ⊆ Γ_S := fun x _ ↦ Finset.filter_subset _ _
  have hT_disj : (Λ_x : Set (EuclideanSpace ℝ (Fin m))).PairwiseDisjoint T := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z' hz₁ hz₂
    have h1 : MeasureTheory.euclideanDropLast m z' = x₁ := (Finset.mem_filter.mp hz₁).2.1
    have h2 : MeasureTheory.euclideanDropLast m z' = x₂ := (Finset.mem_filter.mp hz₂).2.1
    exact hne (h1.symm.trans h2)
  have hT_card : ∀ x ∈ Λ_x, ((T x).card : ℝ) ≤ 1 + η / δ := fun x _ ↦ by
    refine verticalFiber_card_le hδ hη (T x) x
      (fun z' hz' ↦ hΓ_S_grid z' (Finset.mem_filter.mp hz').1)
      (fun z' hz' ↦ (Finset.mem_filter.mp hz').2.1)
      (fun z' hz' ↦ (Finset.mem_filter.mp hz').2.2)
      (fun z' hz' ↦ ?_)
    have hz'_drop : MeasureTheory.euclideanDropLast m z' = x := (Finset.mem_filter.mp hz').2.1
    have hz'_K : z' ∈ K_S := hΓ_S_sub (Finset.mem_filter.mp hz').1
    simpa only [β, hz'_drop] using last_le_neg_restrictedConj hK_S_cpt hz'_K
  let cTilde : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ ∑ z' ∈ T x, |c (S.symm z')|
  let U : Finset (EuclideanSpace ℝ (Fin (m + 1))) := Λ_x.biUnion T
  have hU_sub : U ⊆ Γ_S := Finset.biUnion_subset.mpr hT_sub
  have hpoint : ∀ p ∈ closedUnitCube m,
      (supportingCapOp K Γ τ c (S.symm.sphereEquiv 1 (gnomonicCoord m p))) ^ 2 ≤
        (∑ x ∈ Λ_x, cTilde x *
          (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2 := by
    intro p hp
    let u := S.symm.sphereEquiv 1 (gnomonicCoord m p)
    have hrhs_eq :
        ∑ x ∈ Λ_x, cTilde x * (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0) =
          ∑ z' ∈ U, |c (S.symm z')| *
            (if fenchelGap (closedUnitCube m) f p (MeasureTheory.euclideanDropLast m z') ≤ η
              then 1 else 0) := by
      have h1 :
          ∑ x ∈ Λ_x, cTilde x * (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0) =
            ∑ x ∈ Λ_x, ∑ z' ∈ T x, |c (S.symm z')| *
              (if fenchelGap (closedUnitCube m) f p (MeasureTheory.euclideanDropLast m z') ≤ η
                then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [cTilde]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z' hz' ↦ ?_
        rw [(Finset.mem_filter.mp hz').2.1]
      rw [h1, ← Finset.sum_biUnion hT_disj]
    have hlhs_eq :
        supportingCapOp K Γ τ (fun z ↦ |c z|) u =
          ∑ z' ∈ Γ_S, |c (S.symm z')| *
            (supportingCap K (S.symm z') τ).indicator (fun _ ↦ (1 : ℝ)) u := by
      rw [supportingCapOp_apply]
      symm
      dsimp only [Γ_S]
      rw [Finset.sum_image (fun x _ y _ hxy ↦ S.injective hxy)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [S.symm_apply_apply]
    have hsum_le :
        |supportingCapOp K Γ τ c u| ≤
          ∑ z' ∈ U, |c (S.symm z')| *
            (if fenchelGap (closedUnitCube m) f p (MeasureTheory.euclideanDropLast m z') ≤ η
              then 1 else 0) := by
      refine (abs_supportingCapOp_le K Γ τ c u).trans ?_
      rw [hlhs_eq]
      have hite_U :
          ∑ z' ∈ U, |c (S.symm z')| *
              (if fenchelGap (closedUnitCube m) f p (MeasureTheory.euclideanDropLast m z') ≤ η
                then 1 else 0) =
            ∑ z' ∈ Γ_S, if z' ∈ U then
              |c (S.symm z')| *
                (if fenchelGap (closedUnitCube m) f p (MeasureTheory.euclideanDropLast m z') ≤ η
                  then 1 else 0)
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext z'
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hU_sub h, h⟩, fun h ↦ h.2⟩
      rw [hite_U]
      refine Finset.sum_le_sum fun z' hz' ↦ ?_
      by_cases hu : u ∈ supportingCap K (S.symm z') τ
      · obtain ⟨z, hzΓ, rfl⟩ := Finset.mem_image.mp hz'
        have hzK : z ∈ K := hΓ_sub hzΓ
        have hcap_z : u ∈ supportingCap K z τ := by simpa [S.symm_apply_apply] using hu
        have ⟨hgap_le, hheight_le⟩ := cap_implies_gap_and_height k b hK_cpt hzK hp hτ.le hcap_z
        have hx_mem : MeasureTheory.euclideanDropLast m (S z) ∈ Λ_x :=
          Finset.mem_image_of_mem _ hz'
        have hz'_T : S z ∈ T (MeasureTheory.euclideanDropLast m (S z)) :=
          Finset.mem_filter.mpr ⟨hz', rfl, hheight_le⟩
        have hz'_U : S z ∈ U := Finset.mem_biUnion.mpr ⟨_, hx_mem, hz'_T⟩
        rw [S.symm_apply_apply, Set.indicator_of_mem hcap_z, mul_one, ite_eq_left hz'_U,
          ite_eq_left hgap_le, mul_one]
      · rw [Set.indicator_of_notMem hu, mul_zero]
        split_ifs <;> positivity
    rw [← hrhs_eq] at hsum_le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
    simpa only [sq_abs] using hsq
  have hint_lhs := integrableOn_chart_supportingCapOp_sq k b hK_cpt Γ τ c
  have hint_rhs := integrableOn_fenchelGap_sum_sq hK_S_cpt Λ_x η cTilde
  have hmono : ∫ p in closedUnitCube m,
      (supportingCapOp K Γ τ c (S.symm.sphereEquiv 1 (gnomonicCoord m p))) ^ 2 ≤
      ∫ p in closedUnitCube m,
        (∑ x ∈ Λ_x, cTilde x *
          (if fenchelGap (closedUnitCube m) f p x ≤ η then 1 else 0)) ^ 2 :=
    setIntegral_mono_on hint_lhs hint_rhs (measurableSet_closedUnitCube m) hpoint
  have hfenchel := fenchel_bound_sq hm hf_cont hf_conv hδ Λ_x hΛ_x_grid hη cTilde
  have hcTilde_sq : ∑ x ∈ Λ_x, (cTilde x) ^ 2 ≤ (1 + η / δ) * ∑ z ∈ Γ, (c z) ^ 2 := by
    have hterm : ∀ x ∈ Λ_x,
        (cTilde x) ^ 2 ≤ (1 + η / δ) * ∑ z' ∈ T x, (c (S.symm z')) ^ 2 := fun x hx ↦ by
      have hcs := sq_sum_le_card_mul_sum_sq (s := T x) (f := fun z' ↦ |c (S.symm z')|)
      simp only [sq_abs] at hcs
      have h1 : ((T x).card : ℝ) * ∑ z' ∈ T x, (c (S.symm z')) ^ 2 ≤
          (1 + η / δ) * ∑ z' ∈ T x, (c (S.symm z')) ^ 2 :=
        mul_le_mul_of_nonneg_right (hT_card x hx) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact hcs.trans h1
    calc ∑ x ∈ Λ_x, (cTilde x) ^ 2
        ≤ ∑ x ∈ Λ_x, (1 + η / δ) * ∑ z' ∈ T x, (c (S.symm z')) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (1 + η / δ) * ∑ x ∈ Λ_x, ∑ z' ∈ T x, (c (S.symm z')) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 + η / δ) * ∑ z' ∈ U, (c (S.symm z')) ^ 2 := by
          rw [← Finset.sum_biUnion hT_disj]
      _ ≤ (1 + η / δ) * ∑ z' ∈ Γ_S, (c (S.symm z')) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one (div_nonneg hη hδ.le))
          exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ ↦ sq_nonneg _)
      _ = (1 + η / δ) * ∑ z ∈ Γ, (c z) ^ 2 := by
          congr 1
          dsimp only [Γ_S]
          rw [Finset.sum_image (fun x _ y _ hxy ↦ S.injective hxy)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [S.symm_apply_apply]
  have h1_le_sqrt : 1 ≤ Real.sqrt ((m : ℝ) + 1) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hratio_le : 1 + η / δ ≤ Real.sqrt ((m : ℝ) + 1) * (1 + τ / δ) := by
    have hη_div : η / δ = Real.sqrt ((m : ℝ) + 1) * (τ / δ) := by
      dsimp only [η]
      ring
    rw [hη_div, mul_add, mul_one]
    exact add_le_add h1_le_sqrt le_rfl
  have hpow_le : (1 + η / δ) ^ (m + 1) ≤
      (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) * (1 + τ / δ) ^ (m + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hη hδ.le)) hratio_le (m + 1)
  have hbound_mid :
      ((8 : ℝ) ^ m) ^ 2 * (1 + η / δ) ^ m * ∑ x ∈ Λ_x, (cTilde x) ^ 2 ≤
        ((8 : ℝ) ^ m) ^ 2 * (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) * (1 + τ / δ) ^ (m + 1) *
          ∑ z ∈ Γ, (c z) ^ 2 := by
    calc ((8 : ℝ) ^ m) ^ 2 * (1 + η / δ) ^ m * ∑ x ∈ Λ_x, (cTilde x) ^ 2
        ≤ ((8 : ℝ) ^ m) ^ 2 * (1 + η / δ) ^ m * ((1 + η / δ) * ∑ z ∈ Γ, (c z) ^ 2) :=
          mul_le_mul_of_nonneg_left hcTilde_sq (by positivity)
      _ = ((8 : ℝ) ^ m) ^ 2 * (1 + η / δ) ^ (m + 1) * ∑ z ∈ Γ, (c z) ^ 2 := by
          rw [pow_succ']
          ring
      _ ≤ ((8 : ℝ) ^ m) ^ 2 *
            ((Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) * (1 + τ / δ) ^ (m + 1)) *
            ∑ z ∈ Γ, (c z) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ((8 : ℝ) ^ m) ^ 2 * (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) * (1 + τ / δ) ^ (m + 1) *
            ∑ z ∈ Γ, (c z) ^ 2 := by ring
  exact hmono.trans (hfenchel.trans hbound_mid)

/-- **Quantitative supporting-cap `L²` bound (squared form)**: for every `d ≥ 2`, there exists
`C > 0` depending only on `d` such that for any compact set `K ⊆ ℝ^d`, lattice spacing `δ > 0`,
finite subset `Γ ⊆ δℤ^d ∩ K`, threshold `τ > 0`, and coefficients `c : ℝ^d → ℝ`,
`∫ u, (supportingCapOp K Γ τ c u) ^ 2 ∂volume.toSphere ≤`
`C ^ 2 * (1 + τ / δ) ^ d * ∑ z ∈ Γ, (c z) ^ 2`. -/
theorem supporting_cap_l2_bound_sq {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ),
      ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K →
      ∀ {δ : ℝ}, 0 < δ →
      ∀ (Γ : Finset (EuclideanSpace ℝ (Fin d))),
        (∀ z ∈ Γ, isGridPoint δ z) →
        (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
      ∀ {τ : ℝ}, 0 < τ →
      ∀ (c : EuclideanSpace ℝ (Fin d) → ℝ),
        ∫ u, (supportingCapOp K Γ τ c u) ^ 2
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
          C ^ 2 * (1 + τ / δ) ^ d * ∑ z ∈ Γ, (c z) ^ 2 := by
  rcases d with _ | m
  · omega
  have hm : 1 ≤ m := by omega
  let A : ℝ :=
    2 * ((m : ℝ) + 1) * ((8 : ℝ) ^ m) ^ 2 * (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1)
  have hA_pos : 0 < A := by positivity
  refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hA_pos, ?_⟩
  intro K hK_cpt δ hδ Γ hΓ_grid hΓ_sub τ hτ c
  rw [Real.sq_sqrt hA_pos.le]
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have hΓ_empty : Γ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact hΓ_sub hz
    rw [hΓ_empty]
    simp [supportingCapOp_apply]
  · let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ := fun u ↦
      (supportingCapOp K Γ τ c u) ^ 2
    have hg_meas : AEStronglyMeasurable g
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
      ((measurable_supportingCapOp hK_cpt Γ τ c).pow_const 2).aestronglyMeasurable
    have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦ sq_nonneg _
    have hg_int : ∀ (k : Fin (m + 1)) (b : Bool), IntegrableOn
        (fun p ↦ g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)))
        (closedUnitCube m) := fun k b ↦
      integrableOn_chart_supportingCapOp_sq k b hK_cpt Γ τ c
    have h_sphere := (integral_toSphere_le_sum_closedUnitCube hm hg_meas hg_nonneg hg_int).2
    let B : ℝ :=
      ((8 : ℝ) ^ m) ^ 2 * (Real.sqrt ((m : ℝ) + 1)) ^ (m + 1) * (1 + τ / δ) ^ (m + 1) *
        ∑ z ∈ Γ, (c z) ^ 2
    have h_sum_charts :
        ∑ k : Fin (m + 1), ∑ b : Bool,
          ∫ p in closedUnitCube m,
            g ((signedCoordPermEquiv m k b).symm.sphereEquiv 1 (gnomonicCoord m p)) ≤
          ∑ _k : Fin (m + 1), ∑ _b : Bool, B :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun b _ ↦
        chart_supportingCapOp_sq_le hm k b hK_cpt hK_ne hδ Γ hΓ_grid hΓ_sub hτ c
    have h_const_sum : (∑ _k : Fin (m + 1), ∑ _b : Bool, B) =
        A * (1 + τ / δ) ^ (m + 1) * ∑ z ∈ Γ, (c z) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [A, B]
      push_cast
      ring
    exact h_sphere.trans (h_sum_charts.trans_eq h_const_sum)

/-- **Quantitative supporting-cap `L²` bound (`L²`-norm form)**: for every `d ≥ 2`, there exists
`C > 0` depending only on `d` such that for any compact set `K ⊆ ℝ^d`, lattice spacing `δ > 0`,
finite subset `Γ ⊆ δℤ^d ∩ K`, threshold `τ > 0`, and coefficients `c : ℝ^d → ℝ`,
`√(∫ u, (supportingCapOp K Γ τ c u) ^ 2 ∂volume.toSphere) ≤`
`C * (1 + τ / δ) ^ (d / 2) * √(∑ z ∈ Γ, (c z) ^ 2)`. -/
theorem supporting_cap_l2_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ),
      ∀ {K : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K →
      ∀ {δ : ℝ}, 0 < δ →
      ∀ (Γ : Finset (EuclideanSpace ℝ (Fin d))),
        (∀ z ∈ Γ, isGridPoint δ z) →
        (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ K →
      ∀ {τ : ℝ}, 0 < τ →
      ∀ (c : EuclideanSpace ℝ (Fin d) → ℝ),
        Real.sqrt (∫ u, (supportingCapOp K Γ τ c u) ^ 2
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) ≤
          C * (1 + τ / δ) ^ ((d : ℝ) / 2) * Real.sqrt (∑ z ∈ Γ, (c z) ^ 2) := by
  obtain ⟨C, hC_pos, hbound⟩ := supporting_cap_l2_bound_sq hd
  refine ⟨C, hC_pos, fun hK_cpt δ hδ Γ hΓ_grid hΓ_sub τ hτ c ↦ ?_⟩
  have hsq := hbound hK_cpt hδ Γ hΓ_grid hΓ_sub hτ c
  have h1 := Real.sqrt_le_sqrt hsq
  have hbase_nn : 0 ≤ 1 + τ / δ := by positivity
  have hrpow : Real.sqrt ((1 + τ / δ) ^ d) = (1 + τ / δ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + τ / δ) d, ← Real.rpow_mul hbase_nn]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hC_pos.le, hrpow] at h1
  exact h1

end CapBoundProof

/-! ### Section 3: Concrete two-dimensional non-vacuity witness -/

section Witness

/-- Concrete two-dimensional non-vacuity witness for `supporting_cap_l2_bound_sq`: on
`K = closedUnitCube 2` with mesh `δ = 1 / 2` and threshold `τ = 1 / 2`, the three distinct grid
points `(1, 0)`, `(1 / 2, 0)`, `(1, 1)` lie in `δℤ² ∩ K`, their supporting caps all contain the
unit direction `(1, 0)`, and the `L²` cap bound holds universally in `c`. -/
theorem supportingCap_witness_dim_two :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedUnitCube 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let Γ : Finset (EuclideanSpace ℝ (Fin 2)) := {z₀, z₁, z₂}
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 ![1, 0], by
        rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num⟩
    IsCompact K ∧
      Convex ℝ K ∧
      (Γ.card = 3 ∧ ∀ z ∈ Γ, isGridPoint (1 / 2) z) ∧
      ((Γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K ∧
        ∀ z ∈ Γ, u₀ ∈ supportingCap K z (1 / 2)) ∧
      ∃ C > (0 : ℝ), ∀ c : EuclideanSpace ℝ (Fin 2) → ℝ,
        ∫ u, (supportingCapOp K Γ (1 / 2) c u) ^ 2
            ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ≤
          C ^ 2 * (1 + (1 / 2 : ℝ) / (1 / 2)) ^ 2 * ∑ z ∈ Γ, (c z) ^ 2 := by
  intro K z₀ z₁ z₂ Γ u₀
  have hK_cpt : IsCompact K := isCompact_closedUnitCube 2
  have hK_conv : Convex ℝ K := convex_closedUnitCube 2
  have hne01 : z₀ ≠ z₁ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [z₀, z₁] at this
  have hne02 : z₀ ≠ z₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [z₀, z₂] at this
  have hne12 : z₁ ≠ z₂ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [z₁, z₂] at this
  have hcard : Γ.card = 3 := by
    dsimp [Γ]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hne12
    · simp [hne01, hne02]
  have hgrid : ∀ z ∈ Γ, isGridPoint (1 / 2) z := by
    intro z hz i
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · fin_cases i <;> [exact ⟨2, by norm_num [z₀]⟩; exact ⟨0, by norm_num [z₀]⟩]
    · fin_cases i <;> [exact ⟨1, by norm_num [z₁]⟩; exact ⟨0, by norm_num [z₁]⟩]
    · fin_cases i <;> [exact ⟨2, by norm_num [z₂]⟩; exact ⟨2, by norm_num [z₂]⟩]
  have hsub : (Γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
    intro z hz
    simp only [Finset.mem_coe, Γ, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      exact fun i ↦ by fin_cases i <;> norm_num [z₀, z₁, z₂]
  have hz₀_mem : z₀ ∈ K := hsub (by simp [Γ])
  have hsupp_u₀ : supportFun K (u₀ : EuclideanSpace ℝ (Fin 2)) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [supportFun_def]
      refine csSup_le (Set.Nonempty.image _ ⟨z₀, hz₀_mem⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hy0 : y 0 ∈ Set.Icc (-1 : ℝ) 1 := hy 0
      change u₀.1 0 * y 0 + u₀.1 1 * y 1 ≤ 1
      norm_num [u₀]
      exact hy0.2
    · have hle := inner_le_supportFun hK_cpt hz₀_mem (u₀ : EuclideanSpace ℝ (Fin 2))
      have hin : ⟪z₀, (u₀ : EuclideanSpace ℝ (Fin 2))⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        change u₀.1 0 * z₀ 0 + u₀.1 1 * z₀ 1 = 1
        norm_num [u₀, z₀]
      linarith
  have hoverlap : ∀ z ∈ Γ, u₀ ∈ supportingCap K z (1 / 2) := by
    intro z hz
    rw [mem_supportingCap, hsupp_u₀]
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_two]
        change 1 - (u₀.1 0 * _ + u₀.1 1 * _) ≤ 1 / 2
        norm_num [u₀, z₀, z₁, z₂]
  obtain ⟨C, hC_pos, hbound⟩ := supporting_cap_l2_bound_sq (by norm_num : 2 ≤ 2)
  exact ⟨hK_cpt, hK_conv, ⟨hcard, hgrid⟩, ⟨hsub, hoverlap⟩,
    C, hC_pos, fun c ↦ hbound hK_cpt (by norm_num) Γ hgrid hsub (by norm_num) c⟩

end Witness

end Papers.arxiv_2610_14037

end
