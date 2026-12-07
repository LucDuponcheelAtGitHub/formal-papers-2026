module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Analysis.Convex.Body
public import TauCeti.Analysis.Convex.Gauge.Basic

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Core Definitions for Quantitative Stability of the Betke-Henk-Wills Conjecture

This module introduces the foundational carriers, invariants, and predicates used throughout
the formalization of Chao Wang's preprint *Quantitative Stability of the Betke-Henk-Wills
Conjecture* (`arXiv:2603.00007v2`, March 2026):

## Main declarations

* `Papers.arxiv_2603_00007.stdLattice`: the standard integer lattice `ℤ^d` inside
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2603_00007.latticePointCount`: the lattice point enumerator
  `G(K, Λ) = |K ∩ Λ|`.
* `Papers.arxiv_2603_00007.bhwProduct`: the successive-minima upper bound
  `∏ i, ⌊2 / λ_i(K, Λ) + 1⌋`.
* `Papers.arxiv_2603_00007.BetkeHenkWillsHolds` and
  `Papers.arxiv_2603_00007.BetkeHenkWillsConjecture`: the Betke-Henk-Wills inequality and
  open conjecture (Conjecture 1).
* `Papers.arxiv_2603_00007.axisBox`: the axis-aligned symmetric box
  `∏_{i=1}^d [-α_i, α_i]` as a `ConvexBody (EuclideanSpace ℝ (Fin d))`.
* `Papers.arxiv_2603_00007.bodyOpNorm`: the operator norm `‖T‖_{op_K}` induced by the
  Minkowski gauge of a convex body `K`.

## Source correspondence

* Section 1: `BetkeHenkWillsHolds`, `BetkeHenkWillsConjecture`.
* Section 2–3: `stdLattice`, `axisBox`, `bodyOpNorm`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

/-! ### Standard Integer Lattice in `ℝ^d` -/

/-- The standard integer lattice `ℤ^d` inside `EuclideanSpace ℝ (Fin d)`, defined as the
`ℤ`-span of the canonical orthonormal basis. -/
noncomputable def stdLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))

/-- A point of `EuclideanSpace ℝ (Fin d)` lies in `stdLattice d` if and only if all of its
coordinates are integers. -/
theorem mem_stdLattice_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ stdLattice d ↔ ∀ i : Fin d, ∃ z : ℤ, x i = z := by
  rw [stdLattice, ← OrthonormalBasis.coe_toBasis,
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h i
    refine ⟨z, ?_⟩
    simpa [EuclideanSpace.basisFun_repr] using hz.symm
  · intro i
    obtain ⟨z, hz⟩ := h i
    refine ⟨z, ?_⟩
    simpa [EuclideanSpace.basisFun_repr] using hz.symm

/-- Every standard basis vector belongs to `stdLattice d`. -/
theorem basisFun_mem_stdLattice {d : ℕ} (i : Fin d) :
    EuclideanSpace.basisFun (Fin d) ℝ i ∈ stdLattice d := by
  unfold stdLattice
  exact Submodule.subset_span (Set.mem_range_self i)

/-- `stdLattice d` is discrete in the Euclidean topology. -/
noncomputable instance instDiscreteTopologyStdLattice (d : ℕ) :
    DiscreteTopology (stdLattice d) := by
  have hmap : stdLattice d =
      ZLattice.comap ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))))
        (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap := by
    ext x
    rw [ZLattice.mem_comap, mem_stdLattice_iff,
      (Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨z, hz⟩ := h i
      exact ⟨z, by simpa using hz.symm⟩
    · obtain ⟨z, hz⟩ := h i
      exact ⟨z, by simpa using hz.symm⟩
  rw [hmap]
  have : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))) :=
    ZSpan.discreteTopology_pi_basisFun
  exact ZLattice.comap_discreteTopology ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))))
    (EuclideanSpace.equiv (Fin d) ℝ).continuous (EuclideanSpace.equiv (Fin d) ℝ).injective

/-- `stdLattice d` spans `EuclideanSpace ℝ (Fin d)` over `ℝ`, hence is a full-rank `ℤ`-lattice. -/
instance instIsZLatticeStdLattice (d : ℕ) : IsZLattice ℝ (stdLattice d) where
  span_top := by
    rw [stdLattice, Submodule.span_span_of_tower, ← OrthonormalBasis.coe_toBasis]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq

/-! ### Lattice Point Enumerator and Betke-Henk-Wills Functional -/

section GeneralLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lattice point enumerator `G(K, Λ) = |K ∩ Λ|` counting lattice points inside a convex
body `K`. -/
noncomputable def latticePointCount (L : Submodule ℤ E) (K : ConvexBody E) : ℕ :=
  Set.ncard ((K : Set E) ∩ (L : Set E))

/-- Unfolding lemma for `latticePointCount`. -/
theorem latticePointCount_def (L : Submodule ℤ E) (K : ConvexBody E) :
    latticePointCount L K = Set.ncard ((K : Set E) ∩ (L : Set E)) := by
  unfold latticePointCount
  rfl

private theorem finite_inter_lattice (L : Submodule ℤ E) [DiscreteTopology L] [ProperSpace E]
    (K : ConvexBody E) :
    ((K : Set E) ∩ (L : Set E)).Finite :=
  AddSubgroup.finite_inter L.toAddSubgroup K.isBounded

/-- Monotonicity of `latticePointCount` under inclusion of lattice intersections. -/
theorem latticePointCount_le_of_inter_subset {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₂]
    [ProperSpace E] {K₁ K₂ : ConvexBody E}
    (hsub : (K₁ : Set E) ∩ (L₁ : Set E) ⊆ (K₂ : Set E) ∩ (L₂ : Set E)) :
    latticePointCount L₁ K₁ ≤ latticePointCount L₂ K₂ :=
  Set.ncard_le_ncard hsub (finite_inter_lattice L₂ K₂)

/-- Strict monotonicity of `latticePointCount` under strict inclusion of lattice
intersections. -/
theorem latticePointCount_lt_of_inter_ssubset {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₂]
    [ProperSpace E] {K₁ K₂ : ConvexBody E}
    (hsub : (K₁ : Set E) ∩ (L₁ : Set E) ⊂ (K₂ : Set E) ∩ (L₂ : Set E)) :
    latticePointCount L₁ K₁ < latticePointCount L₂ K₂ :=
  Set.ncard_lt_ncard hsub (finite_inter_lattice L₂ K₂)

/-- The Betke-Henk-Wills upper bound `∏_{i=1}^d ⌊2 / λ_i(K, Λ) + 1⌋` formed from the
successive minima of `L` with respect to `K`. -/
noncomputable def bhwProduct (L : Submodule ℤ E) (K : ConvexBody E) : ℕ :=
  ∏ i : Fin (Module.finrank ℝ E), Int.toNat ⌊2 / ZLattice.successiveMin L K i + 1⌋

/-- Unfolding lemma for `bhwProduct`. -/
theorem bhwProduct_def (L : Submodule ℤ E) (K : ConvexBody E) :
    bhwProduct L K =
      ∏ i : Fin (Module.finrank ℝ E), Int.toNat ⌊2 / ZLattice.successiveMin L K i + 1⌋ := by
  unfold bhwProduct
  rfl

/-- Each factor in `bhwProduct` is at least `1` when `L` is a discrete full-rank lattice and
`0 ∈ interior K`, so `bhwProduct L K ≥ 1`. -/
theorem one_le_bhwProduct (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) :
    1 ≤ bhwProduct L K := by
  rw [bhwProduct_def]
  refine Finset.one_le_prod fun i _ ↦ ?_
  have hpos : 0 < ZLattice.successiveMin L K i := ZLattice.successiveMin_pos L hK i
  have hge : (1 : ℤ) ≤ ⌊2 / ZLattice.successiveMin L K i + 1⌋ := by
    rw [Int.le_floor, Int.cast_one]
    have : 0 < 2 / ZLattice.successiveMin L K i := div_pos zero_lt_two hpos
    linarith
  omega

/-- Antitonicity of `bhwProduct` in the successive minima: smaller positive successive minima
yield a larger or equal Betke-Henk-Wills bound. -/
theorem bhwProduct_le_of_successiveMin_le {L₁ L₂ : Submodule ℤ E}
    {K₁ K₂ : ConvexBody E}
    (hpos : ∀ i : Fin (Module.finrank ℝ E), 0 < ZLattice.successiveMin L₁ K₁ i)
    (hle : ∀ i : Fin (Module.finrank ℝ E),
      ZLattice.successiveMin L₁ K₁ i ≤ ZLattice.successiveMin L₂ K₂ i) :
    bhwProduct L₂ K₂ ≤ bhwProduct L₁ K₁ := by
  rw [bhwProduct_def, bhwProduct_def]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have h1 : 0 < ZLattice.successiveMin L₁ K₁ i := hpos i
  have h2 : 0 < ZLattice.successiveMin L₂ K₂ i := h1.trans_le (hle i)
  have hdiv : 2 / ZLattice.successiveMin L₂ K₂ i + 1 ≤
      2 / ZLattice.successiveMin L₁ K₁ i + 1 := by
    gcongr
    exact hle i
  have hfl : ⌊2 / ZLattice.successiveMin L₂ K₂ i + 1⌋ ≤
      ⌊2 / ZLattice.successiveMin L₁ K₁ i + 1⌋ :=
    Int.floor_le_floor hdiv
  exact Int.toNat_le_toNat hfl

/-- Predicate asserting that the Betke-Henk-Wills inequality
`G(K, Λ) ≤ ∏_{i=1}^d ⌊2 / λ_i(K, Λ) + 1⌋` holds for a convex body `K` and lattice `Λ`. -/
def BetkeHenkWillsHolds (L : Submodule ℤ E) (K : ConvexBody E) : Prop :=
  latticePointCount L K ≤ bhwProduct L K

/-- Characterization of `BetkeHenkWillsHolds`. -/
@[simp]
theorem betkeHenkWillsHolds_iff (L : Submodule ℤ E) (K : ConvexBody E) :
    BetkeHenkWillsHolds L K ↔ latticePointCount L K ≤ bhwProduct L K :=
  Iff.rfl

end GeneralLattice

/-- **The Betke-Henk-Wills Conjecture** (Betke-Henk-Wills 1993): for every `o`-symmetric convex
body `K` with nonempty interior in `ℝ^d` and every full-rank lattice `Λ`,
`G(K, Λ) ≤ ∏_{i=1}^d ⌊2 / λ_i(K, Λ) + 1⌋`. -/
def BetkeHenkWillsConjecture (d : ℕ) : Prop :=
  ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L],
    0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))) →
    (∀ x ∈ K, -x ∈ K) →
    BetkeHenkWillsHolds L K

/-- Unfolding lemma for `BetkeHenkWillsConjecture`. -/
theorem betkeHenkWillsConjecture_def (d : ℕ) :
    BetkeHenkWillsConjecture d ↔
      ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
        (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L],
        0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin d))) →
        (∀ x ∈ K, -x ∈ K) →
        BetkeHenkWillsHolds L K :=
  Iff.rfl

/-! ### Axis-Aligned Boxes -/

/-- The axis-aligned box `∏_{i=1}^d [-α_i, α_i]` in `EuclideanSpace ℝ (Fin d)` with positive
semi-axes `α i > 0`. -/
def axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ α i}
  convex' := by
    intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * α i + b * α i := by
        gcongr
        · exact hx i
        · exact hy i
      _ = α i := by linear_combination α i * hab
  isCompact' := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ α i} =
        (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
          (Set.univ.pi fun i ↦ Set.Icc (-α i) (α i)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left, abs_le]
      rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  nonempty' := ⟨0, fun i ↦ by simpa using (hα i).le⟩

/-- Membership criterion for `axisBox`. -/
@[simp]
theorem mem_axisBox_iff {d : ℕ} {α : Fin d → ℝ} {hα : ∀ i, 0 < α i}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ axisBox α hα ↔ ∀ i, |x i| ≤ α i :=
  Iff.rfl

/-- Every `axisBox` is centrally symmetric (`-x ∈ K` whenever `x ∈ K`). -/
theorem axisBox_symm {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ axisBox α hα) :
    -x ∈ axisBox α hα := by
  intro i
  simpa using hx i

/-- The origin lies in the interior of every `axisBox α hα`. -/
theorem zero_mem_interior_axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [mem_interior_iff_mem_nhds]
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| < α i} := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| < α i} =
        (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
          (Set.univ.pi fun i ↦ Set.Ioo (-α i) (α i)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
        forall_true_left, abs_lt]
      rfl
    rw [heq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin d) ℝ).continuous
  refine Filter.mem_of_superset (hopen.mem_nhds fun i ↦ by simpa using hα i) ?_
  intro x hx i
  exact (hx i).le

/-- For `t > 0`, the gauge of `x` with respect to `axisBox α hα` is at most `t` if and only if
`|x i| / α i ≤ t` for every coordinate `i`. -/
theorem gauge_axisBox_le_iff {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t) :
    gauge (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) x ≤ t ↔ ∀ i, |x i| / α i ≤ t := by
  rw [ConvexBody.gauge_le_iff_mem_smul (zero_mem_interior_axisBox α hα) ht,
    Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  change (∀ i, |(t⁻¹ • x) i| ≤ α i) ↔ ∀ i, |x i| / α i ≤ t
  refine forall_congr' fun i ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 ht),
    inv_mul_le_iff₀ ht, div_le_iff₀ (hα i)]

/-! ### Gauge-Induced Operator Norm -/

section GaugeOpNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator norm `‖T‖_{op_K} = sup_{x ∈ K} ‖T x‖_K` induced by the Minkowski gauge of a
convex body `K`. -/
noncomputable def bodyOpNorm (K : ConvexBody E) (T : E →L[ℝ] E) : ℝ :=
  sSup ((fun x ↦ gauge (K : Set E) (T x)) '' (K : Set E))

/-- Unfolding lemma for `bodyOpNorm`. -/
theorem bodyOpNorm_def (K : ConvexBody E) (T : E →L[ℝ] E) :
    bodyOpNorm K T = sSup ((fun x ↦ gauge (K : Set E) (T x)) '' (K : Set E)) := by
  unfold bodyOpNorm
  rfl

/-- When `0 ∈ interior K`, the image of `K` under `gauge K ∘ T` is bounded above. -/
theorem bddAbove_gauge_image_body {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (T : E →L[ℝ] E) :
    BddAbove ((fun x ↦ gauge (K : Set E) (T x)) '' (K : Set E)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hK)
  obtain ⟨B, hB_pos, hB⟩ := K.isBounded.exists_pos_norm_le
  have hr2 : 0 < r / 2 := half_pos hr
  have hM_nonneg : 0 ≤ (‖T‖ * B) / (r / 2) := by positivity
  refine ⟨(‖T‖ * B) / (r / 2), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hTx : T x = 0
  · simpa [hTx] using hM_nonneg
  · have hTx_le : ‖T x‖ ≤ ‖T‖ * B :=
      (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg T))
    have hpos_num : 0 < ‖T‖ * B := (norm_pos_iff.2 hTx).trans_le hTx_le
    have hM_pos : 0 < (‖T‖ * B) / (r / 2) := div_pos hpos_num hr2
    have hmem : ((‖T‖ * B) / (r / 2))⁻¹ • T x ∈ (K : Set E) := by
      have hnorm : ‖((‖T‖ * B) / (r / 2))⁻¹ • T x‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hM_pos.le),
          inv_div, div_mul_eq_mul_div, div_lt_iff₀ hpos_num]
        nlinarith
      exact hball (by simpa [dist_zero_right] using hnorm)
    have hle1 : gauge (K : Set E) (((‖T‖ * B) / (r / 2))⁻¹ • T x) ≤ 1 :=
      gauge_le_one_of_mem hmem
    rw [gauge_smul_of_nonneg (inv_nonneg.2 hM_pos.le), smul_eq_mul,
      inv_mul_le_one₀ hM_pos] at hle1
    exact hle1

/-- For a convex body `K` with `0 ∈ interior K`, `0 ≤ bodyOpNorm K T`. -/
theorem bodyOpNorm_nonneg {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) (T : E →L[ℝ] E) :
    0 ≤ bodyOpNorm K T := by
  have h0 : (0 : E) ∈ (K : Set E) := interior_subset hK
  have hmem : (0 : ℝ) ∈ (fun x ↦ gauge (K : Set E) (T x)) '' (K : Set E) :=
    ⟨0, h0, by simp⟩
  exact le_csSup (bddAbove_gauge_image_body hK T) hmem

/-- For any `x ∈ K`, `gauge K (T x) ≤ bodyOpNorm K T`. -/
theorem gauge_apply_le_bodyOpNorm_of_mem {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (T : E →L[ℝ] E) {x : E} (hx : x ∈ (K : Set E)) :
    gauge (K : Set E) (T x) ≤ bodyOpNorm K T :=
  le_csSup (bddAbove_gauge_image_body hK T) ⟨x, hx, rfl⟩

/-- Homogeneity bound for the gauge-induced operator norm: for any convex body `K` with
`0 ∈ interior K` and any `x : E`, `‖T x‖_K ≤ ‖T‖_{op_K} * ‖x‖_K`. -/
theorem gauge_apply_le_bodyOpNorm_mul {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (T : E →L[ℝ] E) (x : E) :
    gauge (K : Set E) (T x) ≤ bodyOpNorm K T * gauge (K : Set E) x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hg : 0 < gauge (K : Set E) x := (ConvexBody.gauge_pos_iff hK).2 hx
    set g := gauge (K : Set E) x
    have hmem : g⁻¹ • x ∈ (K : Set E) := by
      rw [← Set.mem_smul_set_iff_inv_smul_mem₀ hg.ne',
        ← ConvexBody.gauge_le_iff_mem_smul hK hg]
    have hbound := gauge_apply_le_bodyOpNorm_of_mem hK T hmem
    rw [map_smul, gauge_smul_of_nonneg (inv_nonneg.2 hg.le), smul_eq_mul,
      inv_mul_le_iff₀ hg, mul_comm] at hbound
    exact hbound

end GaugeOpNorm

end Papers.arxiv_2603_00007
