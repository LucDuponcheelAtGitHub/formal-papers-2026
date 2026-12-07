module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhab Ghosal, Dmitry Tsarev, "On the
   largest size of sum-free sets in symmetric regions", arXiv:2607.07991v1,
   https://arxiv.org/abs/2607.07991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07991.Defs
public import Papers.arxiv_2607_07991.DigraphMantel

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2607_07991.GaussianSphere

/-!
# Symmetric Convex Region Conjectures, $\sigma(R) \le \tau(R)$, and Extremal Constructions

This module formalizes the open conjectures, extremal questions, structural reductions, conditional
deductions, and explicit lower-bound constructions for Anubhab Ghosal and Dmitry Tsarev, *On the
largest size of sum-free sets in symmetric regions* (`arXiv:2607.07991`):

1. **Comparison $\sigma(R) \le \tau(R)$ on centrally symmetric regions and affine-span reduction**:
   for every origin-symmetric set `R ⊆ ℝ^d` (`-R = R`), half-space splitting and antipodal
   symmetrization establish `regionSumFreeDensity d R ≤ regionDeltaFreeDensity d R`
   (`regionSumFreeDensity_le_regionDeltaFreeDensity_of_neg_eq`), specializing to full-dimensional
   origin-symmetric convex bodies (`regionSumFreeDensity_le_regionDeltaFreeDensity`). For
   lower-dimensional nonempty compact convex origin-symmetric sets `R ⊆ ℝ^d`, `affineSpan ℝ R`
   equals the linear subspace `Submodule.span ℝ R`
   (`affineSpan_eq_span_of_convex_nonempty_neg_eq`), and its orthonormal coordinate image
   `spanRestriction R` is an origin-symmetric full-dimensional convex body in
   `ℝ^{finrank (span ℝ R)}` satisfying $\sigma(R_W) \le \tau(R_W)$ (`isConvexBody_spanRestriction`,
   `regionSumFreeDensity_spanRestriction_le_regionDeltaFreeDensity`).
2. **Open conjectures, half-space lower bound, and conditional implications**:
   the symmetric convex sum-free conjecture $\sigma(R) \le 1 / 2$
   (`SymmetricConvexSumFreeConjecture`, together with its specialization to the Euclidean unit ball
   `regionSumFreeDensity_ball_le_half_of_conjecture`), the stronger $\Delta$-free question
   $\tau(R) = 1 / 2$ (`SymmetricConvexDeltaFreeQuestion`), the unconditional open half-space lower
   bound $1 / 2 \le \tau(R)$ (`half_le_regionDeltaFreeDensity`), the conditional deduction of
   `SymmetricConvexSumFreeConjecture` from `SymmetricConvexDeltaFreeQuestion`
   (`symmetricConvexSumFreeConjecture_of_deltaFreeQuestion`), and the exponential upper-bound
   conjecture on $G(d)$ (`UnitDistRatioExpBoundConjecture`) together with its implied exponential
   bound on $\tau(\mathbb{S}^{d-1})$
   (`sphereDeltaFreeDensity_exp_bound_of_unitDistRatioExpBoundConjecture`).
3. **Rescaled Hamming unit-distance digraphs and Erdős's middle-thirds ball bound**:
   the rescaled binary-cube embedding `hammingUnitPoint` and unit-distance digraph
   `rescaledHammingDigraph` joining Boolean vectors at Hamming distance `k`
   (`isUnitDistanceDigraph_rescaledHammingDigraph`, `arcCount_rescaledHammingDigraph_pos`,
   `unitDistTriangleFreeRatio_le_rescaledHammingDigraph`), together with Erdős's middle-thirds
   lower bound $1 / 3 \le \sigma(\mathbb{B}^d(0, 1))$ for every `1 ≤ d`
   (`one_third_le_regionSumFreeDensity_ball`, `one_third_le_regionSumFreeDensity_closedBall`).

## Main declarations

- `regionSumFreeDensity_le_regionDeltaFreeDensity_of_neg_eq`,
  `regionSumFreeDensity_le_regionDeltaFreeDensity`
- `spanRestriction`, `zero_mem_of_convex_nonempty_neg_eq`,
  `affineSpan_eq_span_of_convex_nonempty_neg_eq`, `neg_spanRestriction`,
  `isConvexBody_spanRestriction`, `regionSumFreeDensity_spanRestriction_le_regionDeltaFreeDensity`
- `SymmetricConvexSumFreeConjecture`, `symmetricConvexSumFreeConjecture_iff_forall`,
  `regionSumFreeDensity_ball_le_half_of_conjecture`, `SymmetricConvexDeltaFreeQuestion`,
  `half_le_regionDeltaFreeDensity`, `symmetricConvexDeltaFreeQuestion_iff_le`,
  `symmetricConvexSumFreeConjecture_of_deltaFreeQuestion`, `UnitDistRatioExpBoundConjecture`,
  `unitDistRatioExpBoundConjecture_iff_exists_nat`,
  `sphereDeltaFreeDensity_exp_bound_of_unitDistRatioExpBoundConjecture`
- `hammingUnitPoint`, `norm_sub_hammingUnitPoint_eq_one_iff`, `hammingUnitFinset`,
  `card_hammingUnitFinset`, `rescaledHammingDigraph`,
  `isUnitDistanceDigraph_rescaledHammingDigraph`, `arcCount_rescaledHammingDigraph_pos`,
  `unitDistTriangleFreeRatio_le_rescaledHammingDigraph`
- `one_third_le_regionSumFreeDensity_ball`, `one_third_le_regionSumFreeDensity_closedBall`

## Source correspondence

- `main.tex` (`arXiv:2607.07991`):
  - §1, `\label{main conj}` (lines 184–188):
    `SymmetricConvexSumFreeConjecture`, `symmetricConvexSumFreeConjecture_def`,
    `symmetricConvexSumFreeConjecture_iff`, `symmetricConvexSumFreeConjecture_iff_forall`,
    `regionSumFreeDensity_ball_le_half_of_conjecture`.
  - §1, line 199 (Erdős's middle-thirds lower bound $\sigma(\mathbb{B}^d(0, 1)) \ge 1 / 3$):
    `one_third_le_regionSumFreeDensity_ball`, `one_third_le_regionSumFreeDensity_closedBall`.
  - §1, `\label{conj: bound on $G$}` (lines 230–235) & §3.1 (line 418):
    `UnitDistRatioExpBoundConjecture`, `unitDistRatioExpBoundConjecture_def`,
    `unitDistRatioExpBoundConjecture_iff`, `unitDistRatioExpBoundConjecture_iff_exists_nat`,
    `sphereDeltaFreeDensity_exp_bound_of_unitDistRatioExpBoundConjecture`.
  - §3.1, `\label{subsection: conc1}` (lines 417–419, rescaled Hamming unit-distance digraphs):
    `hammingUnitPoint`, `norm_sub_hammingUnitPoint_eq_one_iff`, `hammingUnitFinset`,
    `rescaledHammingDigraph`, `isUnitDistanceDigraph_rescaledHammingDigraph`,
    `arcCount_rescaledHammingDigraph_pos`, `unitDistTriangleFreeRatio_le_rescaledHammingDigraph`.
  - §3.2, lines 422–439 ($\tau(R) = 1 / 2$ question, half-space lower bound $1 / 2 \le \tau(R)$,
    affine-span full-dimensional reduction, and $\sigma(R) \le \tau(R)$):
    `SymmetricConvexDeltaFreeQuestion`, `half_le_regionDeltaFreeDensity`,
    `symmetricConvexDeltaFreeQuestion_iff_le`,
    `regionSumFreeDensity_le_regionDeltaFreeDensity_of_neg_eq`,
    `regionSumFreeDensity_le_regionDeltaFreeDensity`, `spanRestriction`,
    `affineSpan_eq_span_of_convex_nonempty_neg_eq`, `isConvexBody_spanRestriction`,
    `regionSumFreeDensity_spanRestriction_le_regionDeltaFreeDensity`,
    `symmetricConvexSumFreeConjecture_of_deltaFreeQuestion`.

-/

@[expose] public section

namespace Papers.arxiv_2607_07991

open Finset Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Comparison $\sigma(R) \le \tau(R)$ and Affine-Span Full-Dimensional Reduction -/

section SymmetricComparison

private lemma volume_coord_eq_zero {d : ℕ} (i : Fin d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | x i = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : ({x : E | x i = 0} : Set E) = (LinearMap.ker L : Set E) := rfl
  rw [hker]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
  let e : E := EuclideanSpace.single i (1 : ℝ)
  have he_mem : e ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  have he_one : L e = 1 := by
    change EuclideanSpace.single i (1 : ℝ) i = 1
    simp
  rw [LinearMap.mem_ker] at he_mem
  linarith

private lemma uniformRegionMeasure_coord_eq_zero {d : ℕ}
    (R : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    uniformRegionMeasure d R {x | x i = 0} = 0 := by
  rw [uniformRegionMeasure_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul]
  have hle : volume.restrict R {x : EuclideanSpace ℝ (Fin d) | x i = 0} ≤
      volume {x : EuclideanSpace ℝ (Fin d) | x i = 0} :=
    Measure.restrict_apply_le R _
  rw [volume_coord_eq_zero i, nonpos_iff_eq_zero] at hle
  rw [hle, mul_zero]

private lemma uniformRegionMeasure_real_neg_of_neg_eq {d : ℕ}
    {R S : Set (EuclideanSpace ℝ (Fin d))} (hSymm : -R = R) (hSm : MeasurableSet S) :
    (uniformRegionMeasure d R).real (-S) = (uniformRegionMeasure d R).real S := by
  have hneg_inter : (-S) ∩ R = -(S ∩ R) := by
    conv_lhs => rw [← hSymm]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_neg]
  rw [uniformRegionMeasure_def, ProbabilityTheory.cond, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_restrict_apply hSm.neg,
    measureReal_restrict_apply hSm, hneg_inter, Convex.volumeReal_neg]

private lemma two_mul_measureReal_le_maxDeltaFreeDensity_of_pos {d : ℕ}
    {R T : Set (EuclideanSpace ℝ (Fin d))} (hR₀ : volume R ≠ 0) (hR_top : volume R ≠ ∞)
    (hSymm : -R = R) (f : EuclideanSpace ℝ (Fin d) →+ ℝ)
    (hTm : MeasurableSet T) (hTsf : T.IsSumFree) (hf : ∀ x ∈ T, 0 < f x) :
    2 * (uniformRegionMeasure d R).real T ≤ maxDeltaFreeDensity (uniformRegionMeasure d R) := by
  let μ := uniformRegionMeasure d R
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformRegionMeasure hR₀ hR_top
  have hdisj : Disjoint T (-T) := by
    rw [Set.disjoint_left]
    intro x hxT hxN
    have h1 : 0 < f x := hf x hxT
    have h2 : 0 < f (-x) := hf (-x) (Set.mem_neg.mp hxN)
    rw [map_neg] at h2
    linarith
  have hdf : IsDeltaFree (T ∪ -T) := isDeltaFree_union_neg_of_isSumFree_of_pos f hTsf hf
  have hum : MeasurableSet (T ∪ -T) := hTm.union hTm.neg
  have hle : μ.real (T ∪ -T) ≤ maxDeltaFreeDensity μ := measureReal_le_maxDeltaFreeDensity hum hdf
  have hmeas : μ.real (T ∪ -T) = 2 * μ.real T := by
    rw [measureReal_union hdisj hTm.neg, uniformRegionMeasure_real_neg_of_neg_eq hSymm hTm]
    ring
  linarith

private lemma regionSumFreeDensity_le_regionDeltaFreeDensity_of_prob {d : ℕ}
    {R : Set (EuclideanSpace ℝ (Fin d))} (hR₀ : volume R ≠ 0) (hR_top : volume R ≠ ∞)
    (hSymm : -R = R) :
    regionSumFreeDensity d R ≤ regionDeltaFreeDensity d R := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [regionSumFreeDensity_def, regionDeltaFreeDensity_def,
      maxSumFreeDensity_eq_zero_of_subsingleton, maxDeltaFreeDensity_eq_zero_of_subsingleton]
  · let E := EuclideanSpace ℝ (Fin d)
    let μ := uniformRegionMeasure d R
    have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformRegionMeasure hR₀ hR_top
    rw [regionSumFreeDensity_def, regionDeltaFreeDensity_def,
      maxSumFreeDensity_le_iff (maxDeltaFreeDensity_nonneg μ)]
    intro S hSm hS
    let i₀ : Fin d := ⟨0, hd⟩
    have hcont : Continuous (fun x : E ↦ x i₀) := PiLp.continuous_apply 2 _ i₀
    let Hpos : Set E := {x | 0 < x i₀}
    let Hneg : Set E := {x | x i₀ < 0}
    let Hzero : Set E := {x | x i₀ = 0}
    have hHpos_m : MeasurableSet Hpos := (isOpen_lt continuous_const hcont).measurableSet
    have hHneg_m : MeasurableSet Hneg := (isOpen_lt hcont continuous_const).measurableSet
    have hHzero_m : MeasurableSet Hzero := (isClosed_eq hcont continuous_const).measurableSet
    let Spos : Set E := S ∩ Hpos
    let Sneg : Set E := S ∩ Hneg
    let Szero : Set E := S ∩ Hzero
    have hSpos_m : MeasurableSet Spos := hSm.inter hHpos_m
    have hSneg_m : MeasurableSet Sneg := hSm.inter hHneg_m
    have hSzero_m : MeasurableSet Szero := hSm.inter hHzero_m
    have hS_eq : S = (Spos ∪ Sneg) ∪ Szero := by
      ext x
      simp only [Spos, Sneg, Szero, Hpos, Hneg, Hzero, Set.mem_union, Set.mem_inter_iff]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rcases lt_trichotomy (x i₀) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hx, hlt⟩)
        · exact Or.inr ⟨hx, heq⟩
        · exact Or.inl (Or.inl ⟨hx, hgt⟩)
      · rintro ((⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩) <;> exact hx
    have hdisj₁ : Disjoint Spos Sneg :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        lt_asymm (show 0 < x i₀ from hx₁.2) (show x i₀ < 0 from hx₂.2)
    have hdisj₂ : Disjoint (Spos ∪ Sneg) Szero := by
      rw [Set.disjoint_left]
      rintro x (hx | hx) hx₀
      · exact hx.2.ne' hx₀.2
      · exact hx.2.ne hx₀.2
    have hSzero_zero : μ.real Szero = 0 := by
      have hle : μ Szero ≤ μ Hzero := measure_mono Set.inter_subset_right
      rw [uniformRegionMeasure_coord_eq_zero R i₀, nonpos_iff_eq_zero] at hle
      simp [measureReal_def, hle]
    have hdecomp : μ.real S = μ.real Spos + μ.real Sneg := by
      rw [hS_eq, measureReal_union hdisj₂ hSzero_m, measureReal_union hdisj₁ hSneg_m,
        hSzero_zero, add_zero]
    rcases le_total (μ.real Sneg) (μ.real Spos) with hle | hle
    · let fpos : E →+ ℝ := AddMonoidHom.mk' (fun x ↦ x i₀) fun _ _ ↦ rfl
      have hbd := two_mul_measureReal_le_maxDeltaFreeDensity_of_pos hR₀ hR_top hSymm fpos
        hSpos_m (hS.mono Set.inter_subset_left) (fun _ hx ↦ hx.2)
      linarith
    · let fneg : E →+ ℝ := AddMonoidHom.mk' (fun x ↦ -x i₀) fun x y ↦ by
        change -(x i₀ + y i₀) = -x i₀ + -y i₀
        ring
      have hbd := two_mul_measureReal_le_maxDeltaFreeDensity_of_pos hR₀ hR_top hSymm fneg
        hSneg_m (hS.mono Set.inter_subset_left) (fun x hx ↦ neg_pos.mpr hx.2)
      linarith

/-- For every origin-symmetric set `R ⊆ ℝ^d` (`-R = R`), the maximal sum-free density `σ(R)` is at
most the maximal $\Delta$-free density `τ(R)`. -/
theorem regionSumFreeDensity_le_regionDeltaFreeDensity_of_neg_eq {d : ℕ}
    {R : Set (EuclideanSpace ℝ (Fin d))} (hSymm : -R = R) :
    regionSumFreeDensity d R ≤ regionDeltaFreeDensity d R := by
  by_cases hR₀ : volume R = 0
  · have hzero : uniformRegionMeasure d R = 0 := by
      rw [uniformRegionMeasure_def, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hR₀,
        smul_zero]
    rw [regionSumFreeDensity_def, regionDeltaFreeDensity_def, hzero, maxSumFreeDensity_zero,
      maxDeltaFreeDensity_zero]
  · by_cases hR_top : volume R = ∞
    · have hzero : uniformRegionMeasure d R = 0 := by
        rw [uniformRegionMeasure_def, ProbabilityTheory.cond, hR_top, ENNReal.inv_top, zero_smul]
      rw [regionSumFreeDensity_def, regionDeltaFreeDensity_def, hzero, maxSumFreeDensity_zero,
        maxDeltaFreeDensity_zero]
    · exact regionSumFreeDensity_le_regionDeltaFreeDensity_of_prob hR₀ hR_top hSymm

/-- For every origin-symmetric full-dimensional convex body `R ⊆ ℝ^d` (`-R = R`), `σ(R) ≤ τ(R)`. -/
theorem regionSumFreeDensity_le_regionDeltaFreeDensity {d : ℕ}
    {R : Set (EuclideanSpace ℝ (Fin d))} (hR : Convex.IsConvexBody R) (hSymm : -R = R) :
    regionSumFreeDensity d R ≤ regionDeltaFreeDensity d R :=
  regionSumFreeDensity_le_regionDeltaFreeDensity_of_prob hR.volume_ne_zero hR.volume_ne_top hSymm

end SymmetricComparison

section SpanRestriction

/-- Restriction of a subset `R ⊆ ℝ^d` to its linear span `W = Submodule.span ℝ R`, identified
isometrically with `EuclideanSpace ℝ (Fin (Module.finrank ℝ W))` via `(stdOrthonormalBasis ℝ W)`. -/
noncomputable def spanRestriction {d : ℕ} (R : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Submodule.span ℝ R)))) :=
  (stdOrthonormalBasis ℝ (Submodule.span ℝ R)).repr ''
    {x : Submodule.span ℝ R | (x : EuclideanSpace ℝ (Fin d)) ∈ R}

/-- Definitional unfolding of `spanRestriction`. -/
lemma spanRestriction_def {d : ℕ} (R : Set (EuclideanSpace ℝ (Fin d))) :
    spanRestriction R =
      (stdOrthonormalBasis ℝ (Submodule.span ℝ R)).repr ''
        {x : Submodule.span ℝ R | (x : EuclideanSpace ℝ (Fin d)) ∈ R} := rfl

/-- Every nonempty origin-symmetric convex set in a real vector space contains `0`. -/
theorem zero_mem_of_convex_nonempty_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R : Set E} (hRc : Convex ℝ R) (hRne : R.Nonempty) (hSymm : -R = R) :
    (0 : E) ∈ R := by
  obtain ⟨x, hx⟩ := hRne
  have hnx : -x ∈ R := hSymm ▸ Set.neg_mem_neg.mpr hx
  have hmid := hRc hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = (0 : E) := by module
  exact hzero ▸ hmid

/-- For any nonempty origin-symmetric convex set `R`, its affine span coincides with its linear
span `Submodule.span ℝ R`. -/
theorem affineSpan_eq_span_of_convex_nonempty_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R : Set E} (hRc : Convex ℝ R) (hRne : R.Nonempty) (hSymm : -R = R) :
    affineSpan ℝ R = (Submodule.span ℝ R).toAffineSubspace :=
  affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ R
    (zero_mem_of_convex_nonempty_neg_eq hRc hRne hSymm))

/-- `spanRestriction R` inherits origin symmetry from `R`. -/
theorem neg_spanRestriction {d : ℕ} {R : Set (EuclideanSpace ℝ (Fin d))} (hSymm : -R = R) :
    -spanRestriction R = spanRestriction R := by
  let W := Submodule.span ℝ R
  let Φ := (stdOrthonormalBasis ℝ W).repr
  have hneg_mem : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ R → -z ∈ R := fun z hz ↦ by
    rw [← hSymm]
    exact Set.neg_mem_neg.mpr hz
  ext y
  simp only [spanRestriction_def, Set.mem_neg, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxR, hxy⟩
    refine ⟨-x, hneg_mem x.1 hxR, ?_⟩
    rw [map_neg, neg_eq_iff_eq_neg]
    exact hxy
  · rintro ⟨x, hxR, rfl⟩
    exact ⟨-x, hneg_mem x.1 hxR, map_neg Φ x⟩

/-- For any nonempty compact convex origin-symmetric set `R ⊆ ℝ^d`, its linear-span restriction
`spanRestriction R` is a full-dimensional convex body in
`EuclideanSpace ℝ (Fin (Module.finrank ℝ (Submodule.span ℝ R)))`. -/
theorem isConvexBody_spanRestriction {d : ℕ} {R : Set (EuclideanSpace ℝ (Fin d))}
    (hRc : Convex ℝ R) (hRcp : IsCompact R) (hRne : R.Nonempty) (hSymm : -R = R) :
    Convex.IsConvexBody (spanRestriction R) := by
  let E := EuclideanSpace ℝ (Fin d)
  let W : Submodule ℝ E := Submodule.span ℝ R
  let Φ := (stdOrthonormalBasis ℝ W).repr
  let R_sub : Set W := {x : W | (x : E) ∈ R}
  have h0_mem : (0 : E) ∈ R := zero_mem_of_convex_nonempty_neg_eq hRc hRne hSymm
  have h0_sub : (0 : W) ∈ R_sub := h0_mem
  have hR_sub_conv : Convex ℝ R_sub := hRc.linear_preimage W.subtype
  have hW_closed : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
  have hR_sub_comp : IsCompact R_sub :=
    hW_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hRcp
  have hspan_top : Submodule.span ℝ R_sub = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hxW⟩ -
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : W) ∈ Submodule.span ℝ R_sub)
      (fun y hyR ↦ Submodule.subset_span (show (⟨y, Submodule.subset_span hyR⟩ : W) ∈ R_sub
        from hyR))
      (Submodule.zero_mem _)
      (fun a b ha hb iha ihb ↦ Submodule.add_mem _ iha ihb)
      (fun r a ha iha ↦ Submodule.smul_mem _ r iha) hxW
  have haff_top : affineSpan ℝ R_sub = ⊤ := by
    have haff_eq : affineSpan ℝ R_sub = (Submodule.span ℝ R_sub).toAffineSubspace :=
      affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ R_sub h0_sub)
    rw [haff_eq, hspan_top]
    rfl
  have hint_sub : (interior R_sub).Nonempty :=
    (hR_sub_conv.interior_nonempty_iff_affineSpan_eq_top).mpr haff_top
  refine ⟨hR_sub_conv.linear_image Φ.toLinearMap, hR_sub_comp.image Φ.continuous, ?_⟩
  obtain ⟨p, hp⟩ := hint_sub
  refine ⟨Φ p, ?_⟩
  change Φ.toHomeomorph p ∈ interior (Φ.toHomeomorph '' R_sub)
  rw [← Φ.toHomeomorph.image_interior]
  exact ⟨p, hp, rfl⟩

end SpanRestriction

/-- Affine-span reduction for lower-dimensional nonempty compact convex origin-symmetric sets
`R ⊆ ℝ^d`: restricting `R` to `W = Submodule.span ℝ R` yields an origin-symmetric full-dimensional
convex body `R_W = spanRestriction R` satisfying `σ(R_W) ≤ τ(R_W)`. -/
theorem regionSumFreeDensity_spanRestriction_le_regionDeltaFreeDensity {d : ℕ}
    {R : Set (EuclideanSpace ℝ (Fin d))} (hRc : Convex ℝ R) (hRcp : IsCompact R)
    (hRne : R.Nonempty) (hSymm : -R = R) :
    Convex.IsConvexBody (spanRestriction R) ∧
      -spanRestriction R = spanRestriction R ∧
      regionSumFreeDensity (Module.finrank ℝ (Submodule.span ℝ R)) (spanRestriction R) ≤
        regionDeltaFreeDensity (Module.finrank ℝ (Submodule.span ℝ R))
          (spanRestriction R) := by
  have hbody := isConvexBody_spanRestriction hRc hRcp hRne hSymm
  have hneg := neg_spanRestriction hSymm
  exact ⟨hbody, hneg, regionSumFreeDensity_le_regionDeltaFreeDensity hbody hneg⟩

/-! ### 2. Open Conjectures, Half-Space Lower Bound, and Conditional Implications -/

section OpenConjectures

/-- **Symmetric convex sum-free conjecture** (Ghosal–Tsarev, `arXiv:2607.07991`): for every
positive dimension `1 ≤ d` and every origin-symmetric full-dimensional convex body `R ⊆ ℝ^d`,
the maximal sum-free volume density satisfies `σ(R) ≤ 1 / 2`. -/
def SymmetricConvexSumFreeConjecture : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
    Convex.IsConvexBody R → -R = R → regionSumFreeDensity d R ≤ 1 / 2

/-- Definitional unfolding of `SymmetricConvexSumFreeConjecture`. -/
lemma symmetricConvexSumFreeConjecture_def :
    SymmetricConvexSumFreeConjecture =
      ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsConvexBody R → -R = R → regionSumFreeDensity d R ≤ 1 / 2 := rfl

/-- Unfolding equivalence for `SymmetricConvexSumFreeConjecture`. -/
@[grind =]
theorem symmetricConvexSumFreeConjecture_iff :
    SymmetricConvexSumFreeConjecture ↔
      ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsConvexBody R → -R = R → regionSumFreeDensity d R ≤ 1 / 2 := Iff.rfl

/-- `SymmetricConvexSumFreeConjecture` is equivalent to the bound `σ(R) ≤ 1 / 2` over all `d : ℕ`,
since `regionSumFreeDensity 0 R = 0 ≤ 1 / 2`. -/
theorem symmetricConvexSumFreeConjecture_iff_forall :
    SymmetricConvexSumFreeConjecture ↔
      ∀ (d : ℕ) (R : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsConvexBody R → -R = R → regionSumFreeDensity d R ≤ 1 / 2 := by
  refine ⟨fun h d R hR hSymm ↦ ?_, fun h d _ R hR hSymm ↦ h d R hR hSymm⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [regionSumFreeDensity_def, maxSumFreeDensity_eq_zero_of_subsingleton]
    norm_num
  · exact h d hd R hR hSymm

/-- Under `SymmetricConvexSumFreeConjecture`, the centered Euclidean unit ball satisfies
`σ(𝔹^d(0, 1)) ≤ 1 / 2` for every `1 ≤ d`. -/
theorem regionSumFreeDensity_ball_le_half_of_conjecture
    (h : SymmetricConvexSumFreeConjecture) {d : ℕ} (hd : 1 ≤ d) :
    regionSumFreeDensity d (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ 1 / 2 := by
  rw [regionSumFreeDensity_ball_eq_closedBall hd]
  refine h d hd (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one) ?_
  ext x
  simp [Metric.mem_closedBall, dist_zero_right]

/-- **Symmetric convex $\Delta$-free question** (Ghosal–Tsarev, `arXiv:2607.07991`): whether
every origin-symmetric full-dimensional convex body `R ⊆ ℝ^d` (`1 ≤ d`) satisfies
`τ(R) = 1 / 2`. -/
def SymmetricConvexDeltaFreeQuestion : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
    Convex.IsConvexBody R → -R = R → regionDeltaFreeDensity d R = 1 / 2

/-- Definitional unfolding of `SymmetricConvexDeltaFreeQuestion`. -/
lemma symmetricConvexDeltaFreeQuestion_def :
    SymmetricConvexDeltaFreeQuestion =
      ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsConvexBody R → -R = R → regionDeltaFreeDensity d R = 1 / 2 := rfl

/-- Unfolding equivalence for `SymmetricConvexDeltaFreeQuestion`. -/
@[grind =]
theorem symmetricConvexDeltaFreeQuestion_iff :
    SymmetricConvexDeltaFreeQuestion ↔
      ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsConvexBody R → -R = R → regionDeltaFreeDensity d R = 1 / 2 := Iff.rfl

/-- Unconditional half-space lower bound: for every `1 ≤ d` and every origin-symmetric
full-dimensional convex body `R ⊆ ℝ^d`, an open half-space witnesses `1 / 2 ≤ τ(R)`. -/
theorem half_le_regionDeltaFreeDensity {d : ℕ} (hd : 1 ≤ d)
    {R : Set (EuclideanSpace ℝ (Fin d))} (hR : Convex.IsConvexBody R) (hSymm : -R = R) :
    (1 / 2 : ℝ) ≤ regionDeltaFreeDensity d R := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := uniformRegionMeasure d R
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformRegionMeasure_of_isConvexBody hR
  let i₀ : Fin d := ⟨0, hd⟩
  have hcont : Continuous (fun x : E ↦ x i₀) := PiLp.continuous_apply 2 _ i₀
  let Hpos : Set E := {x | 0 < x i₀}
  let Hneg : Set E := {x | x i₀ < 0}
  let Hzero : Set E := {x | x i₀ = 0}
  have hHpos_m : MeasurableSet Hpos := (isOpen_lt continuous_const hcont).measurableSet
  have hHneg_m : MeasurableSet Hneg := (isOpen_lt hcont continuous_const).measurableSet
  have hHzero_m : MeasurableSet Hzero := (isClosed_eq hcont continuous_const).measurableSet
  have hHpos_df : IsDeltaFree Hpos :=
    isDeltaFree_setOf_pos (AddMonoidHom.mk' (fun x : E ↦ x i₀) fun _ _ ↦ rfl)
  have hle : μ.real Hpos ≤ regionDeltaFreeDensity d R := by
    rw [regionDeltaFreeDensity_def]
    exact measureReal_le_maxDeltaFreeDensity hHpos_m hHpos_df
  have hneg_eq : Hneg = -Hpos := by
    ext x
    change x i₀ < 0 ↔ 0 < (-x) i₀
    rw [PiLp.neg_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hHneg_meas : μ.real Hneg = μ.real Hpos := by
    rw [hneg_eq, uniformRegionMeasure_real_neg_of_neg_eq hSymm hHpos_m]
  have hHzero_zero : μ.real Hzero = 0 := by
    change ((uniformRegionMeasure d R) {x : E | x i₀ = 0}).toReal = 0
    rw [uniformRegionMeasure_coord_eq_zero R i₀, ENNReal.toReal_zero]
  have huniv_eq : (Set.univ : Set E) = (Hpos ∪ Hneg) ∪ Hzero := by
    ext x
    simp only [Hpos, Hneg, Hzero, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    rcases lt_trichotomy (x i₀) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  have hdisj₁ : Disjoint Hpos Hneg :=
    Set.disjoint_left.mpr fun x h₁ h₂ ↦
      lt_asymm (show 0 < x i₀ from h₁) (show x i₀ < 0 from h₂)
  have hdisj₂ : Disjoint (Hpos ∪ Hneg) Hzero := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx₀
    · exact hx.ne' hx₀
    · exact hx.ne hx₀
  have hsum : (1 : ℝ) = 2 * μ.real Hpos := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real ((Hpos ∪ Hneg) ∪ Hzero) := by rw [huniv_eq]
      _ = μ.real (Hpos ∪ Hneg) + μ.real Hzero := measureReal_union hdisj₂ hHzero_m
      _ = μ.real Hpos + μ.real Hneg + μ.real Hzero := by rw [measureReal_union hdisj₁ hHneg_m]
      _ = 2 * μ.real Hpos := by rw [hHneg_meas, hHzero_zero]; ring
  linarith

/-- Because `1 / 2 ≤ τ(R)` holds unconditionally, `SymmetricConvexDeltaFreeQuestion` is equivalent
to the upper bound `τ(R) ≤ 1 / 2` over all origin-symmetric convex bodies `R ⊆ ℝ^d` (`1 ≤ d`). -/
theorem symmetricConvexDeltaFreeQuestion_iff_le :
    SymmetricConvexDeltaFreeQuestion ↔
      ∀ (d : ℕ), 1 ≤ d → ∀ (R : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsConvexBody R → -R = R → regionDeltaFreeDensity d R ≤ 1 / 2 :=
  ⟨fun h d hd R hR hSymm ↦ (h d hd R hR hSymm).le,
    fun h d hd R hR hSymm ↦ le_antisymm (h d hd R hR hSymm)
      (half_le_regionDeltaFreeDensity hd hR hSymm)⟩

/-- An affirmative answer to `SymmetricConvexDeltaFreeQuestion` implies
`SymmetricConvexSumFreeConjecture`. -/
theorem symmetricConvexSumFreeConjecture_of_deltaFreeQuestion
    (h : SymmetricConvexDeltaFreeQuestion) :
    SymmetricConvexSumFreeConjecture :=
  fun d hd R hR hSymm ↦
    (regionSumFreeDensity_le_regionDeltaFreeDensity hR hSymm).trans_eq (h d hd R hR hSymm)

end OpenConjectures

section UnitDistRatioConjecture

/-- **Exponential upper-bound conjecture on $G(d)$** (Ghosal–Tsarev, `arXiv:2607.07991`): there
exist absolute constants `c > 0` and `d₀ ≥ 1` such that
`unitDistTriangleFreeRatio d ≤ 1 / 2 + exp (-c * d)` for all `d ≥ d₀`. -/
def UnitDistRatioExpBoundConjecture : Prop :=
  ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    unitDistTriangleFreeRatio d ≤ 1 / 2 + Real.exp (-c * (d : ℝ))

/-- Definitional unfolding of `UnitDistRatioExpBoundConjecture`. -/
lemma unitDistRatioExpBoundConjecture_def :
    UnitDistRatioExpBoundConjecture =
      (∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        unitDistTriangleFreeRatio d ≤ 1 / 2 + Real.exp (-c * (d : ℝ))) := rfl

/-- Unfolding equivalence for `UnitDistRatioExpBoundConjecture`. -/
@[grind =]
theorem unitDistRatioExpBoundConjecture_iff :
    UnitDistRatioExpBoundConjecture ↔
      ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        unitDistTriangleFreeRatio d ≤ 1 / 2 + Real.exp (-c * (d : ℝ)) := Iff.rfl

/-- `UnitDistRatioExpBoundConjecture` is unchanged if `d₀ : ℕ` is not required to satisfy `1 ≤ d₀`
and the bound is quantified over positive dimensions `1 ≤ d` with `d₀ ≤ d`. -/
theorem unitDistRatioExpBoundConjecture_iff_exists_nat :
    UnitDistRatioExpBoundConjecture ↔
      ∃ c > 0, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 1 ≤ d →
        unitDistTriangleFreeRatio d ≤ 1 / 2 + Real.exp (-c * (d : ℝ)) := by
  constructor
  · rintro ⟨c, hc, d₀, _, h⟩
    exact ⟨c, hc, d₀, fun d hd _ ↦ h d hd⟩
  · rintro ⟨c, hc, d₀, h⟩
    exact ⟨c, hc, max 1 d₀, le_max_left 1 d₀, fun d hd ↦
      h d ((le_max_right 1 d₀).trans hd) ((le_max_left 1 d₀).trans hd)⟩

/-- Conditional exponential improvement of the spherical $\Delta$-free bound: if
`UnitDistRatioExpBoundConjecture` holds, then `sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio`
yields constants `c > 0` and `d₀ ≥ 1` such that `τ(𝕊^{d-1}) ≤ 1 / 2 + exp (-c * d)` for all
`d ≥ d₀`. -/
theorem sphereDeltaFreeDensity_exp_bound_of_unitDistRatioExpBoundConjecture
    (h : UnitDistRatioExpBoundConjecture) :
    ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      sphereDeltaFreeDensity d ≤ 1 / 2 + Real.exp (-c * (d : ℝ)) := by
  rcases h with ⟨c, hc, d₀, hd₀, hG⟩
  refine ⟨c, hc, d₀, hd₀, fun d hd ↦ ?_⟩
  exact (sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio (hd₀.trans hd)).trans (hG d hd)

end UnitDistRatioConjecture

/-! ### 3. Rescaled Hamming Unit-Distance Digraphs and Erdős's Middle-Thirds Ball Bound -/

section RescaledHammingDigraph

/-- Rescaled binary-cube embedding of `b : Fin n → Bool` into `ℝ^n`, mapping `true` coordinates to
`1 / √k` and `false` coordinates to `0` so that Hamming distance `k` becomes Euclidean distance `1`.
-/
noncomputable def hammingUnitPoint (n k : ℕ) (b : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if b i then (1 : ℝ) / Real.sqrt (k : ℝ) else 0

/-- Definitional unfolding of `hammingUnitPoint`. -/
lemma hammingUnitPoint_def (n k : ℕ) (b : Fin n → Bool) :
    hammingUnitPoint n k b =
      WithLp.toLp 2 (fun i : Fin n ↦ if b i then (1 : ℝ) / Real.sqrt (k : ℝ) else 0) := rfl

/-- Coordinate evaluation of `hammingUnitPoint`. -/
@[simp, grind =]
theorem hammingUnitPoint_apply (n k : ℕ) (b : Fin n → Bool) (i : Fin n) :
    hammingUnitPoint n k b i = if b i then (1 : ℝ) / Real.sqrt (k : ℝ) else 0 := rfl

/-- For `1 ≤ k`, `hammingUnitPoint n k` is injective on `Fin n → Bool`. -/
theorem hammingUnitPoint_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (hammingUnitPoint n k) := by
  have hk_ne : (1 : ℝ) / Real.sqrt (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  intro b₁ b₂ heq
  ext i
  have hi : hammingUnitPoint n k b₁ i = hammingUnitPoint n k b₂ i := congrArg (fun x ↦ x i) heq
  simp only [hammingUnitPoint_apply] at hi
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
  · rfl
  · rw [hb₁, hb₂] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi
    exact absurd hi.symm hk_ne
  · rw [hb₁, hb₂] at hi; simp only [Bool.false_eq_true, ↓reduceIte] at hi
    exact absurd hi hk_ne
  · rfl

/-- For `1 ≤ k`, two rescaled binary-cube points lie at Euclidean distance `1` if and only if the
underlying Boolean vectors differ in exactly `k` coordinates. -/
theorem norm_sub_hammingUnitPoint_eq_one_iff {n k : ℕ} (hk : 1 ≤ k)
    (b₁ b₂ : Fin n → Bool) :
    ‖hammingUnitPoint n k b₁ - hammingUnitPoint n k b₂‖ = 1 ↔
      #(Finset.univ.filter fun i : Fin n ↦ b₁ i ≠ b₂ i) = k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsq_iff : ‖hammingUnitPoint n k b₁ - hammingUnitPoint n k b₂‖ = 1 ↔
      ‖hammingUnitPoint n k b₁ - hammingUnitPoint n k b₂‖ ^ 2 = 1 := by
    refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
    have hnonneg : 0 ≤ ‖hammingUnitPoint n k b₁ - hammingUnitPoint n k b₂‖ := norm_nonneg _
    nlinarith
  have hterm : ∀ i : Fin n,
      ‖(hammingUnitPoint n k b₁ - hammingUnitPoint n k b₂) i‖ ^ 2 =
        if b₁ i ≠ b₂ i then (1 : ℝ) / (k : ℝ) else 0 := by
    intro i
    simp only [PiLp.sub_apply, hammingUnitPoint_apply, Real.norm_eq_abs, sq_abs]
    cases b₁ i <;> cases b₂ i <;>
      simp [Real.sq_sqrt hk_pos.le]
  have hnorm_sq :
      ‖hammingUnitPoint n k b₁ - hammingUnitPoint n k b₂‖ ^ 2 =
        (#(Finset.univ.filter fun i : Fin n ↦ b₁ i ≠ b₂ i) : ℝ) / (k : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsq_iff, hnorm_sq, div_eq_one_iff_eq hk_pos.ne']
  exact_mod_cast Iff.rfl

/-- The finite vertex set in `ℝ^n` of the rescaled Hamming digraph with step parameter `k`. -/
noncomputable def hammingUnitFinset (n k : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (Finset.univ : Finset (Fin n → Bool)).image (hammingUnitPoint n k)

/-- Definitional unfolding of `hammingUnitFinset`. -/
lemma hammingUnitFinset_def (n k : ℕ) :
    hammingUnitFinset n k =
      (Finset.univ : Finset (Fin n → Bool)).image (hammingUnitPoint n k) := rfl

/-- Membership in `hammingUnitFinset`. -/
@[simp, grind =]
theorem mem_hammingUnitFinset_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hammingUnitFinset n k ↔ ∃ b : Fin n → Bool, hammingUnitPoint n k b = x := by
  simp [hammingUnitFinset_def]

/-- For `1 ≤ k`, `hammingUnitFinset n k` has cardinality `2 ^ n`. -/
theorem card_hammingUnitFinset {n k : ℕ} (hk : 1 ≤ k) :
    #(hammingUnitFinset n k) = 2 ^ n := by
  rw [hammingUnitFinset_def, Finset.card_image_of_injective _ (hammingUnitPoint_injective hk),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- The rescaled Hamming unit-distance digraph on `hammingUnitFinset n k`, joining two rescaled
hypercube vertices by a directed arc iff their Euclidean distance equals `1`. -/
def rescaledHammingDigraph (n k : ℕ) : Digraph (hammingUnitFinset n k) where
  Adj u v := ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ = 1

/-- Definitional unfolding of `rescaledHammingDigraph`. -/
lemma rescaledHammingDigraph_def (n k : ℕ) :
    rescaledHammingDigraph n k =
      ⟨fun u v : hammingUnitFinset n k ↦
        ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ = 1⟩ := rfl

/-- Adjacency in `rescaledHammingDigraph`. -/
@[simp, grind =]
theorem rescaledHammingDigraph_adj (n k : ℕ) (u v : hammingUnitFinset n k) :
    (rescaledHammingDigraph n k).Adj u v ↔
      ‖(u : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ = 1 := .rfl

/-- `rescaledHammingDigraph n k` is a finite Euclidean unit-distance digraph on
`hammingUnitFinset n k`. -/
theorem isUnitDistanceDigraph_rescaledHammingDigraph (n k : ℕ) :
    IsUnitDistanceDigraph (hammingUnitFinset n k) (rescaledHammingDigraph n k) :=
  fun _ _ huv ↦ huv

/-- Whenever `1 ≤ k` and `k ≤ n`, `rescaledHammingDigraph n k` has at least one directed arc. -/
theorem arcCount_rescaledHammingDigraph_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < (rescaledHammingDigraph n k).arcCount := by
  let b₀ : Fin n → Bool := fun _ ↦ false
  let b₁ : Fin n → Bool := fun i ↦ decide (i.1 < k)
  let u₀ : hammingUnitFinset n k := ⟨hammingUnitPoint n k b₀, mem_hammingUnitFinset_iff.mpr
    ⟨b₀, rfl⟩⟩
  let u₁ : hammingUnitFinset n k := ⟨hammingUnitPoint n k b₁, mem_hammingUnitFinset_iff.mpr
    ⟨b₁, rfl⟩⟩
  refine Digraph.arcCount_pos_iff.mpr ⟨u₀, u₁, ?_⟩
  rw [rescaledHammingDigraph_adj, norm_sub_hammingUnitPoint_eq_one_iff hk]
  have himg : (Finset.univ.filter fun i : Fin n ↦ b₀ i ≠ b₁ i) =
      Finset.univ.image (Fin.castLE hkn) := by
    ext i
    simp only [b₀, b₁, ne_eq, Bool.false_eq, decide_eq_false_iff_not, not_not,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hkn), Finset.card_fin]

/-- Whenever `1 ≤ k` and `k ≤ n`, the extremal unit-distance triangle-free ratio $G(n)$ is bounded
above by the triangle-free arc ratio of `rescaledHammingDigraph n k`. -/
theorem unitDistTriangleFreeRatio_le_rescaledHammingDigraph {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    unitDistTriangleFreeRatio n ≤
      (maxTriangleFreeArcCount (rescaledHammingDigraph n k) : ℝ) /
        ((rescaledHammingDigraph n k).arcCount : ℝ) :=
  unitDistTriangleFreeRatio_le (isUnitDistanceDigraph_rescaledHammingDigraph n k)
    (arcCount_rescaledHammingDigraph_pos hk hkn)

end RescaledHammingDigraph

section ErdosMiddleThirds

private lemma isSumFree_fract_Ioo :
    {u : ℝ | Int.fract u ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)}.IsSumFree := by
  intro u hu v hv huv
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hu hv huv
  rcases lt_or_ge (Int.fract u + Int.fract v) 1 with hlt1 | hge1
  · have hsum : u + v = ((⌊u⌋ + ⌊v⌋ : ℤ) : ℝ) + (Int.fract u + Int.fract v) := by
      push_cast
      linarith [Int.floor_add_fract u, Int.floor_add_fract v]
    have hfr : Int.fract (u + v) = Int.fract u + Int.fract v := by
      rw [hsum, Int.fract_intCast_add,
        Int.fract_eq_self.mpr ⟨by linarith [hu.1, hv.1], hlt1⟩]
    linarith [huv.2]
  · have hsum : u + v = ((⌊u⌋ + ⌊v⌋ + 1 : ℤ) : ℝ) + (Int.fract u + Int.fract v - 1) := by
      push_cast
      linarith [Int.floor_add_fract u, Int.floor_add_fract v]
    have hfr : Int.fract (u + v) = Int.fract u + Int.fract v - 1 := by
      rw [hsum, Int.fract_intCast_add,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [hu.2, hv.2]⟩]
    linarith [huv.1]

private lemma le_volume_Ioo_fract_mem {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0) :
    ENNReal.ofReal ((⌊T * |u|⌋₊ : ℝ) / (3 * |u|)) ≤
      (volume : Measure ℝ)
        {t ∈ Set.Ioo 0 T | Int.fract (t * u) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)} := by
  let a : ℝ := |u|
  have ha : 0 < a := abs_pos.mpr hu
  let N : ℕ := ⌊T * a⌋₊
  have hN_le : (N : ℝ) ≤ T * a := Nat.floor_le (by positivity)
  let J : ℕ → Set ℝ := fun m ↦ Set.Ioo (((m : ℝ) + 1 / 3) / a) (((m : ℝ) + 2 / 3) / a)
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint J := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      have h1 : t * a < (m₁ : ℝ) + 2 / 3 := (lt_div_iff₀ ha).mp ht₁.2
      have h2 : (m₂ : ℝ) + 1 / 3 < t * a := (div_lt_iff₀ ha).mp ht₂.1
      linarith
    · have hm : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
      have h1 : t * a < (m₂ : ℝ) + 2 / 3 := (lt_div_iff₀ ha).mp ht₂.2
      have h2 : (m₁ : ℝ) + 1 / 3 < t * a := (div_lt_iff₀ ha).mp ht₁.1
      linarith
  have hsub : (⋃ m ∈ Finset.range N, J m) ⊆
      {t ∈ Set.Ioo 0 T | Int.fract (t * u) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)} := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_range] at ht
    obtain ⟨m, hmN, htJ⟩ := ht
    have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hmN
    have hlow : (m : ℝ) + 1 / 3 < t * a := (div_lt_iff₀ ha).mp htJ.1
    have hhigh : t * a < (m : ℝ) + 2 / 3 := (lt_div_iff₀ ha).mp htJ.2
    have ht_pos : 0 < t := lt_trans (by positivity) htJ.1
    have ht_lt : t < T := by
      have hta : t * a < T * a := by linarith
      exact lt_of_mul_lt_mul_right hta ha.le
    refine ⟨⟨ht_pos, ht_lt⟩, ?_⟩
    rcases lt_or_gt_of_ne hu with huneg | hupos
    · have ha_eq : a = -u := abs_of_neg huneg
      rw [ha_eq] at hlow hhigh
      have hdecomp : t * u = ((-(m : ℤ) - 1 : ℤ) : ℝ) + ((m : ℝ) + 1 + t * u) := by
        push_cast
        ring
      have hfr : Int.fract (t * u) = (m : ℝ) + 1 + t * u := by
        conv_lhs => rw [hdecomp]
        rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr]
      exact ⟨by linarith, by linarith⟩
    · have ha_eq : a = u := abs_of_pos hupos
      rw [ha_eq] at hlow hhigh
      have hdecomp : t * u = ((m : ℤ) : ℝ) + (t * u - (m : ℝ)) := by
        push_cast
        ring
      have hfr : Int.fract (t * u) = t * u - (m : ℝ) := by
        conv_lhs => rw [hdecomp]
        rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr]
      exact ⟨by linarith, by linarith⟩
  have hmeas_union :
      (∑ m ∈ Finset.range N, (volume : Measure ℝ) (J m)) ≤
        (volume : Measure ℝ)
          {t ∈ Set.Ioo 0 T | Int.fract (t * u) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)} := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
    exact measure_mono hsub
  have hJ_vol : ∀ m : ℕ, (volume : Measure ℝ) (J m) = ENNReal.ofReal (1 / (3 * a)) := by
    intro m
    rw [Real.volume_Ioo]
    congr 1
    ring
  simp_rw [hJ_vol] at hmeas_union
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_one_div]
    at hmeas_union
  exact hmeas_union

private lemma slab_step_le_regionSumFreeDensity_ball {d : ℕ} (hd : 1 ≤ d)
    {ε T : ℝ} (hε : 0 < ε) (hTε : 1 / ε < T) :
    (1 / 3 - 1 / (3 * ε * T)) *
        volume.real {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 | ε ≤ |x ⟨0, hd⟩|} ≤
      regionSumFreeDensity d (Metric.ball 0 1) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.ball 0 1
  let i₀ : Fin d := ⟨0, hd⟩
  let σ : ℝ := regionSumFreeDensity d B
  have hB_ne_zero : volume B ≠ 0 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_euclideanSpace_fin]; omega)
    exact (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
  have hB_ne_top : volume B ≠ ∞ := measure_ball_lt_top.ne
  have : IsProbabilityMeasure (uniformRegionMeasure d B) :=
    isProbabilityMeasure_uniformRegionMeasure hB_ne_zero hB_ne_top
  have hle_every := (regionSumFreeDensity_le_iff_subset measurableSet_ball hB_ne_zero hB_ne_top
    (maxSumFreeDensity_nonneg (uniformRegionMeasure d B))).mp (le_refl σ)
  have hcont_i₀ : Continuous (fun x : E ↦ x i₀) := PiLp.continuous_apply 2 _ i₀
  let B_ε : Set E := {x ∈ B | ε ≤ |x i₀|}
  have hBε_meas : MeasurableSet B_ε :=
    measurableSet_ball.inter (isClosed_le continuous_const hcont_i₀.abs).measurableSet
  have hBε_ne_top : volume B_ε ≠ ∞ :=
    (measure_lt_top_of_subset (Set.sep_subset B _) hB_ne_top).ne
  have hT : 0 < T := lt_trans (by positivity) hTε
  have hc_pos : 0 < 1 / 3 - 1 / (3 * ε * T) := by
    have hεT : 1 < T * ε := (div_lt_iff₀ hε).mp hTε
    have : 1 / (3 * ε * T) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  let M : Set ℝ := Set.Ioo (1 / 3 : ℝ) (2 / 3)
  let W : Set (ℝ × E) :=
    {p : ℝ × E | p.1 ∈ Set.Ioo 0 T ∧ p.2 ∈ B ∧ Int.fract (p.1 * p.2 i₀) ∈ M}
  have hprod_mul_meas : Measurable (fun p : ℝ × E ↦ p.1 * p.2 i₀) :=
    measurable_fst.mul (hcont_i₀.measurable.comp measurable_snd)
  have hWm : MeasurableSet W :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_ball.preimage measurable_snd).inter
        (measurableSet_Ioo.preimage hprod_mul_meas.fract))
  let g : ℝ × E → ℝ≥0∞ := W.indicator 1
  have hg : Measurable g := measurable_one.indicator hWm
  have hub_slice : ∀ t : ℝ,
      (∫⁻ x : E, g (t, x)) ≤
        (Set.Ioo (0 : ℝ) T).indicator (fun _ ↦ ENNReal.ofReal (σ * volume.real B)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
    · rw [Set.indicator_of_mem ht]
      let A_t : Set E := {x ∈ B | Int.fract (t * x i₀) ∈ M}
      have hAt_meas : MeasurableSet A_t :=
        measurableSet_ball.inter
          (measurableSet_Ioo.preimage (measurable_const.mul hcont_i₀.measurable).fract)
      have hAt_sf : A_t.IsSumFree := by
        let f_t : E →+ ℝ := AddMonoidHom.mk' (fun x ↦ t * x i₀) fun x y ↦ by
          change t * (x i₀ + y i₀) = t * x i₀ + t * y i₀; ring
        exact (isSumFree_fract_Ioo.preimage f_t).mono fun _ hx ↦ hx.2
      have hcongr_x : (fun x : E ↦ g (t, x)) = A_t.indicator 1 := by
        ext x
        by_cases hx : x ∈ A_t
        · have hmemW : (t, x) ∈ W := ⟨ht, hx.1, hx.2⟩; simp [g, hmemW, hx]
        · have hnotW : (t, x) ∉ W := fun h ↦ hx ⟨h.2.1, h.2.2⟩; simp [g, hnotW, hx]
      rw [hcongr_x, lintegral_indicator_one hAt_meas,
        ← ofReal_measureReal (measure_lt_top_of_subset (Set.sep_subset B _) hB_ne_top).ne]
      exact ENNReal.ofReal_le_ofReal (hle_every A_t (Set.sep_subset B _) hAt_meas hAt_sf)
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ x : E, g (t, x) = 0 := fun x ↦ by
        have hnotW : (t, x) ∉ W := fun h ↦ ht h.1; simp [g, hnotW]
      simp [hzero]
  have hub : (∫⁻ t : ℝ, ∫⁻ x : E, g (t, x)) ≤
      ENNReal.ofReal T * ENNReal.ofReal (σ * volume.real B) := by
    calc ∫⁻ t : ℝ, ∫⁻ x : E, g (t, x)
        ≤ ∫⁻ t : ℝ, (Set.Ioo (0 : ℝ) T).indicator
            (fun _ ↦ ENNReal.ofReal (σ * volume.real B)) t := lintegral_mono hub_slice
      _ = ENNReal.ofReal (σ * volume.real B) * (volume : Measure ℝ) (Set.Ioo 0 T) := by
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      _ = ENNReal.ofReal T * ENNReal.ofReal (σ * volume.real B) := by
          rw [Real.volume_Ioo, sub_zero, mul_comm]
  have hlb_slice : ∀ x : E,
      B_ε.indicator (fun _ ↦ ENNReal.ofReal (T * (1 / 3 - 1 / (3 * ε * T)))) x ≤
        ∫⁻ t : ℝ, g (t, x) := by
    intro x
    by_cases hx : x ∈ B_ε
    · rw [Set.indicator_of_mem hx]
      let S_x : Set ℝ := {t ∈ Set.Ioo 0 T | Int.fract (t * x i₀) ∈ M}
      have hSx_meas : MeasurableSet S_x :=
        measurableSet_Ioo.inter (measurableSet_Ioo.preimage (measurable_id.mul_const _).fract)
      have hcongr_t : (fun t : ℝ ↦ g (t, x)) = S_x.indicator 1 := by
        ext t
        by_cases ht : t ∈ S_x
        · have hmemW : (t, x) ∈ W := ⟨ht.1, hx.1, ht.2⟩; simp [g, hmemW, ht]
        · have hnotW : (t, x) ∉ W := fun h ↦ ht ⟨h.1, h.2.2⟩; simp [g, hnotW, ht]
      rw [hcongr_t, lintegral_indicator_one hSx_meas]
      have hx_ne : x i₀ ≠ 0 := fun h0 ↦ by
        have : ε ≤ |x i₀| := hx.2; rw [h0, abs_zero] at this; linarith
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_volume_Ioo_fract_mem hT hx_ne)
      have hxa_pos : 0 < |x i₀| := lt_of_lt_of_le hε hx.2
      have hdiv1 : (T * |x i₀| - 1) / (3 * |x i₀|) ≤ (⌊T * |x i₀|⌋₊ : ℝ) / (3 * |x i₀|) :=
        div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (T * |x i₀|)).le (by positivity)
      have hinv_le : 1 / (3 * |x i₀|) ≤ 1 / (3 * ε) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [hx.2])
      have halg1 : (T * |x i₀| - 1) / (3 * |x i₀|) = T / 3 - 1 / (3 * |x i₀|) := by
        field_simp [hxa_pos.ne']
      have halg2 : T * (1 / 3 - 1 / (3 * ε * T)) = T / 3 - 1 / (3 * ε) := by
        field_simp [hε.ne', hT.ne']
      linarith
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hlb : ENNReal.ofReal T *
      (ENNReal.ofReal (1 / 3 - 1 / (3 * ε * T)) * volume B_ε) ≤
      ∫⁻ x : E, ∫⁻ t : ℝ, g (t, x) := by
    calc ENNReal.ofReal T * (ENNReal.ofReal (1 / 3 - 1 / (3 * ε * T)) * volume B_ε)
        = ENNReal.ofReal (T * (1 / 3 - 1 / (3 * ε * T))) * volume B_ε := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hT.le]
      _ = ∫⁻ x : E, B_ε.indicator
            (fun _ ↦ ENNReal.ofReal (T * (1 / 3 - 1 / (3 * ε * T)))) x := by
            rw [lintegral_indicator hBε_meas, setLIntegral_const]
      _ ≤ ∫⁻ x : E, ∫⁻ t : ℝ, g (t, x) := lintegral_mono hlb_slice
  have hswap : (∫⁻ t : ℝ, ∫⁻ x : E, g (t, x)) = ∫⁻ x : E, ∫⁻ t : ℝ, g (t, x) :=
    lintegral_lintegral_swap hg.aemeasurable
  have hcomb : ENNReal.ofReal T *
      (ENNReal.ofReal (1 / 3 - 1 / (3 * ε * T)) * volume B_ε) ≤
      ENNReal.ofReal T * ENNReal.ofReal (σ * volume.real B) :=
    hlb.trans (hswap ▸ hub)
  have hcancel : ENNReal.ofReal (1 / 3 - 1 / (3 * ε * T)) * volume B_ε ≤
      ENNReal.ofReal (σ * volume.real B) :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top).mp hcomb
  rw [← ofReal_measureReal hBε_ne_top, ← ENNReal.ofReal_mul hc_pos.le] at hcancel
  have hσ_nonneg : 0 ≤ σ := maxSumFreeDensity_nonneg (uniformRegionMeasure d B)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel

private lemma one_third_mul_slab_le_regionSumFreeDensity_ball {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    (1 / 3 : ℝ) * volume.real {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ε ≤ |x ⟨0, hd⟩|} ≤
    regionSumFreeDensity d (Metric.ball 0 1) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  let B_ε : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ B | ε ≤ |x ⟨0, hd⟩|}
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let T₀ : ℝ := max (1 / ε + 1) ((volume.real B + 1) / (3 * ε * δ) + 1)
  have hT₀_gt : 1 / ε < T₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbd := slab_step_le_regionSumFreeDensity_ball hd hε hT₀_gt
  have hBε_le_B : volume.real B_ε ≤ volume.real B :=
    measureReal_mono (Set.sep_subset B _) measure_ball_lt_top.ne
  have herr : (1 / (3 * ε * T₀)) * volume.real B_ε ≤ δ := by
    have hT₀_ge : (volume.real B + 1) / (3 * ε * δ) < T₀ :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hmul : volume.real B + 1 < T₀ * (3 * ε * δ) :=
      (div_lt_iff₀ (by positivity)).mp hT₀_ge
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [measureReal_nonneg (μ := volume) (s := B_ε)]
  linarith

/-- **Erdős's middle-thirds lower bound on the Euclidean unit ball**: for every dimension `1 ≤ d`,
the maximal sum-free volume proportion of the open unit ball satisfies
`1 / 3 ≤ regionSumFreeDensity d (Metric.ball 0 1)`. -/
theorem one_third_le_regionSumFreeDensity_ball {d : ℕ} (hd : 1 ≤ d) :
    (1 / 3 : ℝ) ≤ regionSumFreeDensity d (Metric.ball 0 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.ball 0 1
  let i₀ : Fin d := ⟨0, hd⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne
  let F : ℕ → Set E := fun n ↦ {x ∈ B | 1 / ((n : ℝ) + 1) ≤ |x i₀|}
  have hmono : Monotone F := by
    intro m n hmn x hx
    refine ⟨hx.1, le_trans ?_ hx.2⟩
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hunion : (⋃ n : ℕ, F n) = {x ∈ B | x i₀ ≠ 0} := by
    ext x
    simp only [F, Set.mem_iUnion, Set.mem_sep_iff]
    refine ⟨fun ⟨n, hxB, hle⟩ ↦ ⟨hxB, fun h0 ↦ ?_⟩, fun ⟨hxB, hne⟩ ↦ ?_⟩
    · rw [h0, abs_zero] at hle
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
      exact ⟨n, hxB, hn.le⟩
  have hvol_union : volume (⋃ n : ℕ, F n) = volume B := by
    rw [hunion]
    apply le_antisymm (measure_mono (Set.sep_subset B _))
    have hcov : B ⊆ {x ∈ B | x i₀ ≠ 0} ∪ {x : E | x i₀ = 0} := fun x hx ↦
      (em (x i₀ = 0)).elim Or.inr fun hne ↦ Or.inl ⟨hx, hne⟩
    calc volume B ≤ volume ({x ∈ B | x i₀ ≠ 0} ∪ {x : E | x i₀ = 0}) := measure_mono hcov
      _ ≤ volume {x ∈ B | x i₀ ≠ 0} + volume {x : E | x i₀ = 0} := measure_union_le _ _
      _ = volume {x ∈ B | x i₀ ≠ 0} := by rw [volume_coord_eq_zero i₀, add_zero]
  have htend_enn : Tendsto (fun n : ℕ ↦ volume (F n)) atTop (𝓝 (volume B)) :=
    hvol_union ▸ tendsto_measure_iUnion_atTop hmono
  have htend_real : Tendsto (fun n : ℕ ↦ volume.real (F n)) atTop (𝓝 (volume.real B)) := by
    simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp htend_enn
  have hmul_le : (1 / 3 : ℝ) * volume.real B ≤ regionSumFreeDensity d B * volume.real B :=
    le_of_tendsto (htend_real.const_mul (1 / 3 : ℝ)) (Filter.Eventually.of_forall fun _ ↦
      one_third_mul_slab_le_regionSumFreeDensity_ball hd (by positivity))
  exact le_of_mul_le_mul_right hmul_le hB_pos

/-- Companion middle-thirds lower bound on the closed Euclidean unit ball: for every `1 ≤ d`,
`1 / 3 ≤ regionSumFreeDensity d (Metric.closedBall 0 1)`. -/
theorem one_third_le_regionSumFreeDensity_closedBall {d : ℕ} (hd : 1 ≤ d) :
    (1 / 3 : ℝ) ≤ regionSumFreeDensity d (Metric.closedBall 0 1) :=
  regionSumFreeDensity_ball_eq_closedBall hd ▸ one_third_le_regionSumFreeDensity_ball hd

end ErdosMiddleThirds

end Papers.arxiv_2607_07991
