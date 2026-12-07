module

public import Papers.arxiv_2604_02925.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Main Paper-Wrapping Conjecture, Denting Lemma, and Attainment Equivalences

Formalization of the main conjecture on non-convexity of maximum-volume wrappable solids, its
convex-sheet specialization, the volume-attainment question, and the structural equivalence and
implications between them (`wrapping.tex`, Sections 2 and 5):

1. Conjecture and attainment predicates (`Papers.arxiv_2604_02925.MainConjectureFor`,
   `Papers.arxiv_2604_02925.MainConjectureExistentialFor`,
   `Papers.arxiv_2604_02925.MainConjecture`, `Papers.arxiv_2604_02925.ConstrainedMainConjecture`,
   `Papers.arxiv_2604_02925.SupremumAttainedFor`, `Papers.arxiv_2604_02925.AttainmentConjecture`),
   together with Karasev's boundary-glued counterparts
   (`Papers.arxiv_2604_02925.BoundaryGluedMainConjectureFor`,
   `Papers.arxiv_2604_02925.BoundaryGluedMainConjectureExistentialFor`,
   `Papers.arxiv_2604_02925.BoundaryGluedMainConjecture`,
   `Papers.arxiv_2604_02925.BoundaryGluedConstrainedMainConjecture`,
   `Papers.arxiv_2604_02925.BoundaryGluedSupremumAttainedFor`,
   `Papers.arxiv_2604_02925.BoundaryGluedAttainmentConjecture`).
2. A denting lemma (`Papers.arxiv_2604_02925.exists_nonConvex_dimple_of_convex`) showing that any
   convex compact connected solid in $\mathbb{R}^3$ with nonempty interior (or positive volume,
   via `Papers.arxiv_2604_02925.IsSolid.interior_nonempty_of_convex_volume_pos`) admits a non-convex
   compact connected subsolid of arbitrarily close volume obtained by scooping out a small open
   spherical cap near an extremal boundary point.
3. Equivalence of the supremum-non-attainment and strict-volume-improvement formulations for every
   planar sheet (`Papers.arxiv_2604_02925.mainConjectureFor_iff_existential`,
   `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_iff_existential`), together with the
   non-attainment implications (`Papers.arxiv_2604_02925.mainConjectureFor_of_not_supremumAttained`,
   `Papers.arxiv_2604_02925.mainConjectureExistentialFor_of_not_supremumAttained`, and their
   boundary-glued counterparts) and global consequences.

## Main declarations

- `Papers.arxiv_2604_02925.MainConjectureFor`,
  `Papers.arxiv_2604_02925.MainConjectureExistentialFor`,
  `Papers.arxiv_2604_02925.MainConjecture`, `Papers.arxiv_2604_02925.ConstrainedMainConjecture`,
  `Papers.arxiv_2604_02925.SupremumAttainedFor`, `Papers.arxiv_2604_02925.AttainmentConjecture`,
  `Papers.arxiv_2604_02925.BoundaryGluedMainConjectureFor`,
  `Papers.arxiv_2604_02925.BoundaryGluedMainConjectureExistentialFor`,
  `Papers.arxiv_2604_02925.BoundaryGluedMainConjecture`,
  `Papers.arxiv_2604_02925.BoundaryGluedConstrainedMainConjecture`,
  `Papers.arxiv_2604_02925.BoundaryGluedSupremumAttainedFor`,
  `Papers.arxiv_2604_02925.BoundaryGluedAttainmentConjecture`.
- `Papers.arxiv_2604_02925.IsSolid.interior_nonempty_of_convex_volume_pos`,
  `Papers.arxiv_2604_02925.exists_nonConvex_dimple_of_convex`.
- `Papers.arxiv_2604_02925.mainConjectureFor_iff_lt_maxWrappableVolume`,
  `Papers.arxiv_2604_02925.mainConjectureFor_iff_existential`,
  `Papers.arxiv_2604_02925.mainConjectureFor_of_not_supremumAttained`,
  `Papers.arxiv_2604_02925.mainConjectureExistentialFor_of_not_supremumAttained`,
  `Papers.arxiv_2604_02925.mainConjecture_implies_constrained`,
  `Papers.arxiv_2604_02925.mainConjectureExistential_of_mainConjecture`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_iff_lt_maxVolume`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_iff_existential`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureFor_of_not_supremumAttained`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureExistentialFor_of_not_supremumAttained`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjecture_implies_constrained`,
  `Papers.arxiv_2604_02925.boundaryGluedMainConjectureExistential_of_mainConjecture`.

## Source correspondence

- `wrapping.tex`:
  - Section 2 (`lines 57–70`): main conjecture, existential reformulation, convex-sheet variant.
  - Section 5, item 3 (`lines 130–135`): supremum attainment vs. non-convex optimality.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Convex ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_02925

/-! ### 1. Conjecture and Attainment Predicates -/

/-- No convex compact connected solid wrapped by $D$ achieves `maxWrappableVolume D`. -/
def MainConjectureFor (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ¬ ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ Convex ℝ B ∧ Wraps D B ∧ volume.real B = maxWrappableVolume D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.MainConjectureFor`. -/
theorem mainConjectureFor_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    MainConjectureFor D ↔ ¬ ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B ∧ Convex ℝ B ∧ Wraps D B ∧ volume.real B = maxWrappableVolume D :=
  Iff.rfl

/-- For a valid sheet $D$, `MainConjectureFor D` holds if and only if every wrappable convex
solid has volume strictly below `maxWrappableVolume D`. -/
theorem mainConjectureFor_iff_lt_maxWrappableVolume
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    MainConjectureFor D ↔ ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B → Convex ℝ B → Wraps D B → volume.real B < maxWrappableVolume D := by
  rw [mainConjectureFor_def]
  constructor
  · intro h B hB hconv hw
    refine lt_of_le_of_ne (Wraps.volume_real_le_maxWrappableVolume hD hB hw) ?_
    intro heq
    exact h ⟨B, hB, hconv, hw, heq⟩
  · rintro h ⟨B, hB, hconv, hw, heq⟩
    exact (h B hB hconv hw).ne heq

/-- Existential formulation for a sheet $D$: every wrappable convex solid can be strictly improved
in volume by a wrappable non-convex solid. -/
def MainConjectureExistentialFor (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B → Convex ℝ B → Wraps D B →
      ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B' ∧ ¬ Convex ℝ B' ∧ Wraps D B' ∧ volume.real B < volume.real B'

/-- Definitional unfolding of `Papers.arxiv_2604_02925.MainConjectureExistentialFor`. -/
theorem mainConjectureExistentialFor_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    MainConjectureExistentialFor D ↔
      ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B → Convex ℝ B → Wraps D B →
          ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
            IsSolid B' ∧ ¬ Convex ℝ B' ∧ Wraps D B' ∧ volume.real B < volume.real B' :=
  Iff.rfl

/-- The main wrapping conjecture: for every planar sheet $D$, no convex solid attains
`maxWrappableVolume D`. -/
def MainConjecture : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → MainConjectureFor D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.MainConjecture`. -/
theorem mainConjecture_def :
    MainConjecture ↔ ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → MainConjectureFor D :=
  Iff.rfl

/-- The convex-sheet specialization of the main wrapping conjecture. -/
def ConstrainedMainConjecture : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → Convex ℝ D → MainConjectureFor D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.ConstrainedMainConjecture`. -/
theorem constrainedMainConjecture_def :
    ConstrainedMainConjecture ↔
      ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → Convex ℝ D → MainConjectureFor D :=
  Iff.rfl

/-- The supremum `maxWrappableVolume D` is attained by some wrappable compact connected solid. -/
def SupremumAttainedFor (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ Wraps D B ∧ volume.real B = maxWrappableVolume D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.SupremumAttainedFor`. -/
theorem supremumAttainedFor_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    SupremumAttainedFor D ↔
      ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ Wraps D B ∧ volume.real B = maxWrappableVolume D :=
  Iff.rfl

/-- The attainment question: every planar sheet admits a maximum-volume wrappable solid. -/
def AttainmentConjecture : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → SupremumAttainedFor D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.AttainmentConjecture`. -/
theorem attainmentConjecture_def :
    AttainmentConjecture ↔
      ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → SupremumAttainedFor D :=
  Iff.rfl

/-- No convex compact connected solid boundary-glued wrapped by $D$ achieves
`maxBoundaryGluedWrappableVolume D`. -/
def BoundaryGluedMainConjectureFor (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ¬ ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ Convex ℝ B ∧ BoundaryGluedWraps D B ∧
      volume.real B = maxBoundaryGluedWrappableVolume D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.BoundaryGluedMainConjectureFor`. -/
theorem boundaryGluedMainConjectureFor_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    BoundaryGluedMainConjectureFor D ↔
      ¬ ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ Convex ℝ B ∧ BoundaryGluedWraps D B ∧
          volume.real B = maxBoundaryGluedWrappableVolume D :=
  Iff.rfl

/-- For a valid sheet $D$, `BoundaryGluedMainConjectureFor D` holds if and only if every
boundary-glued wrappable convex solid has volume strictly below
`maxBoundaryGluedWrappableVolume D`. -/
theorem boundaryGluedMainConjectureFor_iff_lt_maxVolume
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    BoundaryGluedMainConjectureFor D ↔ ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsSolid B → Convex ℝ B → BoundaryGluedWraps D B →
        volume.real B < maxBoundaryGluedWrappableVolume D := by
  rw [boundaryGluedMainConjectureFor_def]
  constructor
  · intro h B hB hconv hw
    refine lt_of_le_of_ne (BoundaryGluedWraps.volume_real_le_maxVolume hD hB hw) ?_
    intro heq
    exact h ⟨B, hB, hconv, hw, heq⟩
  · rintro h ⟨B, hB, hconv, hw, heq⟩
    exact (h B hB hconv hw).ne heq

/-- Existential formulation of Karasev's boundary-glued conjecture for a sheet $D$: every
boundary-glued wrappable convex solid can be strictly improved in volume by a boundary-glued
wrappable non-convex solid. -/
def BoundaryGluedMainConjectureExistentialFor (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B → Convex ℝ B → BoundaryGluedWraps D B →
      ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B' ∧ ¬ Convex ℝ B' ∧ BoundaryGluedWraps D B' ∧ volume.real B < volume.real B'

/-- Definitional unfolding of
`Papers.arxiv_2604_02925.BoundaryGluedMainConjectureExistentialFor`. -/
theorem boundaryGluedMainConjectureExistentialFor_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    BoundaryGluedMainConjectureExistentialFor D ↔
      ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B → Convex ℝ B → BoundaryGluedWraps D B →
          ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
            IsSolid B' ∧ ¬ Convex ℝ B' ∧ BoundaryGluedWraps D B' ∧ volume.real B < volume.real B' :=
  Iff.rfl

/-- Karasev's boundary-glued main wrapping conjecture (`wrapping.tex`, Section 1, lines 46–49 and
Section 2, Claim 1): for every planar sheet $D$, no convex solid attains
`maxBoundaryGluedWrappableVolume D`. -/
def BoundaryGluedMainConjecture : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → BoundaryGluedMainConjectureFor D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.BoundaryGluedMainConjecture`. -/
theorem boundaryGluedMainConjecture_def :
    BoundaryGluedMainConjecture ↔
      ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → BoundaryGluedMainConjectureFor D :=
  Iff.rfl

/-- The convex-sheet specialization of the boundary-glued main wrapping conjecture. -/
def BoundaryGluedConstrainedMainConjecture : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin 2)),
    IsSheet D → Convex ℝ D → BoundaryGluedMainConjectureFor D

/-- Definitional unfolding of
`Papers.arxiv_2604_02925.BoundaryGluedConstrainedMainConjecture`. -/
theorem boundaryGluedConstrainedMainConjecture_def :
    BoundaryGluedConstrainedMainConjecture ↔
      ∀ D : Set (EuclideanSpace ℝ (Fin 2)),
        IsSheet D → Convex ℝ D → BoundaryGluedMainConjectureFor D :=
  Iff.rfl

/-- The supremum `maxBoundaryGluedWrappableVolume D` is attained by some boundary-glued wrappable
compact connected solid. -/
def BoundaryGluedSupremumAttainedFor (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
    IsSolid B ∧ BoundaryGluedWraps D B ∧ volume.real B = maxBoundaryGluedWrappableVolume D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.BoundaryGluedSupremumAttainedFor`. -/
theorem boundaryGluedSupremumAttainedFor_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    BoundaryGluedSupremumAttainedFor D ↔
      ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
        IsSolid B ∧ BoundaryGluedWraps D B ∧ volume.real B = maxBoundaryGluedWrappableVolume D :=
  Iff.rfl

/-- The boundary-glued attainment question: every planar sheet admits a maximum-volume
boundary-glued wrappable solid. -/
def BoundaryGluedAttainmentConjecture : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → BoundaryGluedSupremumAttainedFor D

/-- Definitional unfolding of `Papers.arxiv_2604_02925.BoundaryGluedAttainmentConjecture`. -/
theorem boundaryGluedAttainmentConjecture_def :
    BoundaryGluedAttainmentConjecture ↔
      ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → BoundaryGluedSupremumAttainedFor D :=
  Iff.rfl

/-! ### 2. Denting Lemma for Convex Solids -/

/-- Any convex solid in $\mathbb{R}^3$ with strictly positive volume has nonempty interior. -/
theorem IsSolid.interior_nonempty_of_convex_volume_pos
    {B₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : IsSolid B₁) (hconv : Convex ℝ B₁) (hvol : 0 < volume.real B₁) :
    (interior B₁).Nonempty := by
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hspan
  have hvol_pos : 0 < volume B₁ := by
    rw [← ofReal_measureReal hB.volume_ne_top]
    exact ENNReal.ofReal_pos.mpr hvol
  have hle : volume B₁ ≤ volume (affineSpan ℝ B₁ : Set (EuclideanSpace ℝ (Fin 3))) :=
    measure_mono (subset_affineSpan ℝ B₁)
  rw [Measure.addHaar_affineSubspace volume _ hspan] at hle
  exact absurd (lt_of_lt_of_le hvol_pos hle) (by simp)

private lemma dimple_unit_orthogonal (u : EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({u} : Set _)
  have hK_le : Module.finrank ℝ K ≤ 1 := by
    simpa [K] using finrank_span_le_card ({u} : Set (EuclideanSpace ℝ (Fin 3)))
  have hadd : Module.finrank ℝ K + Module.finrank ℝ Kᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    K.finrank_add_finrank_orthogonal
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hKorth_ne_bot : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, hfin] at hadd
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKorth_ne_bot
  refine ⟨‖v₀‖⁻¹ • v₀, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  · have hinner : ⟪u, v₀⟫ = 0 :=
      (Submodule.mem_orthogonal K v₀).mp hv₀_mem u (Submodule.subset_span (mem_singleton u))
    rw [inner_smul_right, hinner, mul_zero]

private lemma dimple_pathConnected {B₁ : Set (EuclideanSpace ℝ (Fin 3))} (hconv : Convex ℝ B₁)
    {p u : EuclideanSpace ℝ (Fin 3)} {r R ρ δ : ℝ}
    (hr : 0 < r) (hR : 2 * r ≤ R) (hρ : 0 < ρ) (hρr : ρ < r)
    (hδpos : 0 < δ) (hδρ : δ < ρ) (hδ_bound : (2 * R + ρ) * δ ≤ r * ρ / 2)
    (hball : closedBall p r ⊆ B₁) (hmax : ∀ y ∈ B₁, ‖y - p‖ ≤ R) (hu : ‖u‖ = 1) :
    IsPathConnected (B₁ \ ball (p + (R + ρ - δ) • u) ρ) := by
  let c : EuclideanSpace ℝ (Fin 3) := p + (R + ρ - δ) • u
  let B' : Set (EuclideanSpace ℝ (Fin 3)) := B₁ \ ball c ρ
  have hR_pos : 0 < R := by linarith
  have hRρδ_pos : 0 < R + ρ - δ := by linarith
  have hRδ_nonneg : 0 ≤ R - δ := by linarith
  have hcb : closedBall p r ⊆ B' := by
    intro x hx
    refine ⟨hball hx, ?_⟩
    rw [mem_ball, not_lt]
    have hcp : dist c p = R + ρ - δ := by
      simp only [c, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hRρδ_pos.le, hu, mul_one]
    have hxp : dist x p ≤ r := mem_closedBall.mp hx
    have htri : dist c p ≤ dist c x + dist x p := dist_triangle c x p
    rw [dist_comm c x] at htri
    linarith
  have hp_mem : p ∈ B' := hcb (mem_closedBall_self hr.le)
  refine ⟨p, hp_mem, fun y hy ↦ ?_⟩
  rcases le_or_gt ⟪y - p, u⟫ (R - δ) with hle | hgt
  · refine JoinedIn.of_segment_subset ?_
    rw [segment_subset_iff]
    intro a b ha hb hab
    have hzB₁ : a • p + b • y ∈ B₁ :=
      hconv hp_mem.1 hy.1 ha hb hab
    refine ⟨hzB₁, ?_⟩
    rw [mem_ball, not_lt]
    have hb_le : b ≤ 1 := by linarith
    have hz_sub : (a • p + b • y) - p = b • (y - p) := by
      have hp_eq : p = (a + b) • p := by rw [hab, one_smul]
      conv_lhs => rhs; rw [hp_eq]
      rw [add_smul, smul_sub]
      abel
    have hzu_le : ⟪(a • p + b • y) - p, u⟫ ≤ R - δ := by
      rw [hz_sub, real_inner_smul_left]
      rcases le_total ⟪y - p, u⟫ 0 with hy0 | hy0
      · exact (mul_nonpos_of_nonneg_of_nonpos hb hy0).trans hRδ_nonneg
      · exact (mul_le_mul_of_nonneg_left hle hb).trans (mul_le_of_le_one_left hRδ_nonneg hb_le)
    have hcz_eq : c - (a • p + b • y) = (R + ρ - δ) • u - ((a • p + b • y) - p) := by
      simp only [c]
      abel
    have hu_sq : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hcz_inner : ρ ≤ ⟪c - (a • p + b • y), u⟫ := by
      rw [hcz_eq, inner_sub_left, real_inner_smul_left, hu_sq, mul_one]
      linarith
    have hcs : ⟪c - (a • p + b • y), u⟫ ≤ ‖c - (a • p + b • y)‖ * ‖u‖ :=
      real_inner_le_norm _ _
    rw [hu, mul_one, ← dist_eq_norm, dist_comm] at hcs
    linarith
  · have hy_dist : ρ ≤ ‖c - y‖ := by
      have hnot : ¬ dist y c < ρ := by simpa [B', mem_ball] using hy.2
      rwa [not_lt, dist_comm, dist_eq_norm] at hnot
    have hcy_pos : 0 < ‖c - y‖ := lt_of_lt_of_le hρ hy_dist
    let q : EuclideanSpace ℝ (Fin 3) := p - r • (‖c - y‖⁻¹ • (c - y))
    have hq_ball : q ∈ closedBall p r := by
      rw [mem_closedBall, dist_eq_norm]
      have hqp : q - p = -(r • (‖c - y‖⁻¹ • (c - y))) := by simp only [q]; abel
      rw [hqp, norm_neg, norm_smul, Real.norm_of_nonneg hr.le, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hcy_pos.ne', mul_one]
    have hq_mem : q ∈ B' := hcb hq_ball
    have h_inner_neg : ⟪q - y, c - y⟫ < 0 := by
      have hqy : q - y = (p - y) - (r * ‖c - y‖⁻¹) • (c - y) := by
        simp only [q, smul_smul]
        abel
      have hcy_inner : ⟪c - y, c - y⟫ = ‖c - y‖ ^ 2 := real_inner_self_eq_norm_sq _
      have hpy_eq : p - y = -(y - p) := by abel
      have hcy_eq : c - y = (R + ρ - δ) • u - (y - p) := by
        simp only [c]
        abel
      have hpy_cy : ⟪p - y, c - y⟫ = ‖y - p‖ ^ 2 - (R + ρ - δ) * ⟪y - p, u⟫ := by
        rw [hpy_eq, hcy_eq, inner_neg_left, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      have hyp_sq : ‖y - p‖ ^ 2 ≤ R ^ 2 := by
        have h1 : ‖y - p‖ ≤ R := hmax y hy.1
        nlinarith [norm_nonneg (y - p)]
      have hmul_lt : (R + ρ - δ) * (R - δ) < (R + ρ - δ) * ⟪y - p, u⟫ :=
        mul_lt_mul_of_pos_left hgt hRρδ_pos
      have hpy_lt : ⟪p - y, c - y⟫ < (2 * R + ρ) * δ - R * ρ - δ ^ 2 := by
        rw [hpy_cy]
        linarith
      have hr_cy : r * ρ ≤ r * ‖c - y‖ := mul_le_mul_of_nonneg_left hy_dist hr.le
      have hr_term : (r * ‖c - y‖⁻¹) * ⟪c - y, c - y⟫ = r * ‖c - y‖ := by
        rw [hcy_inner, sq, mul_assoc, ← mul_assoc ‖c - y‖⁻¹ ‖c - y‖ ‖c - y‖,
          inv_mul_cancel₀ hcy_pos.ne', one_mul]
      rw [hqy, inner_sub_left, real_inner_smul_left, hr_term]
      nlinarith [sq_nonneg δ]
    have h_pq : JoinedIn B' p q := by
      refine JoinedIn.of_segment_subset ?_
      exact ((convex_closedBall p r).segment_subset (mem_closedBall_self hr.le) hq_ball).trans hcb
    have h_yq : JoinedIn B' y q := by
      refine JoinedIn.of_segment_subset ?_
      rw [segment_subset_iff]
      intro a b ha hb hab
      refine ⟨hconv hy.1 hq_mem.1 ha hb hab, ?_⟩
      rw [mem_ball, not_lt, dist_eq_norm]
      have hz_eq : (a • y + b • q) - c = (y - c) + b • (q - y) := by
        have hy_eq : (a + b) • y = y := by rw [hab, one_smul]
        calc (a • y + b • q) - c
            = (a + b) • y + b • (q - y) - c := by module
          _ = (y - c) + b • (q - y) := by rw [hy_eq]; module
      have hsq : ‖(a • y + b • q) - c‖ ^ 2 =
          ‖y - c‖ ^ 2 + 2 * ⟪y - c, b • (q - y)⟫ + ‖b • (q - y)‖ ^ 2 := by
        rw [hz_eq, norm_add_sq_real]
      have hcross : 0 ≤ ⟪y - c, b • (q - y)⟫ := by
        have hyc_eq : y - c = -(c - y) := by abel
        rw [hyc_eq, inner_neg_left, real_inner_smul_right, real_inner_comm]
        nlinarith
      have hnorm_sq : ρ ^ 2 ≤ ‖(a • y + b • q) - c‖ ^ 2 := by
        have hyc_norm : ρ ≤ ‖y - c‖ := by simpa [norm_sub_rev] using hy_dist
        nlinarith [sq_nonneg ‖b • (q - y)‖]
      nlinarith [norm_nonneg ((a • y + b • q) - c)]
    exact h_pq.trans h_yq.symm

private lemma dimple_not_convex {B₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {z₀ u v : EuclideanSpace ℝ (Fin 3)} {ρ η : ℝ}
    (hρ : 0 < ρ) (hηpos : 0 < η) (hηρ : η < ρ) (hball_z : ball z₀ η ⊆ B₁)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ¬ Convex ℝ (B₁ \ ball (z₀ + ρ • u) ρ) := by
  let c : EuclideanSpace ℝ (Fin 3) := z₀ + ρ • u
  let B' : Set (EuclideanSpace ℝ (Fin 3)) := B₁ \ ball c ρ
  let t : ℝ := η / 2
  have ht_pos : 0 < t := half_pos hηpos
  have ht_lt : t < ρ := by dsimp [t]; linarith
  have hsq_pos : 0 < ρ ^ 2 - t ^ 2 := by nlinarith
  let s : ℝ := √(ρ ^ 2 - t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
  have hs_sq : s ^ 2 = ρ ^ 2 - t ^ 2 := Real.sq_sqrt hsq_pos.le
  have hs_lt : s < ρ := by nlinarith
  let m : EuclideanSpace ℝ (Fin 3) := c - s • u
  let w₁ : EuclideanSpace ℝ (Fin 3) := m + t • v
  let w₂ : EuclideanSpace ℝ (Fin 3) := m - t • v
  have h_ortho_sq : ∀ a b : ℝ, ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hw_dist_z : ∀ ε : ℝ, |ε| = t → dist (m + ε • v) z₀ < η := fun ε hε ↦ by
    have hsub : (m + ε • v) - z₀ = (ρ - s) • u + ε • v := by
      simp only [m, c, sub_smul]
      abel
    have hnorm_sq : ‖(m + ε • v) - z₀‖ ^ 2 = 2 * ρ * (ρ - s) := by
      rw [hsub, h_ortho_sq]
      have hε_sq : ε ^ 2 = t ^ 2 := by rw [← sq_abs ε, hε]
      linarith
    have hprod : ρ * (ρ - s) < t ^ 2 := by
      have heq : (ρ + s) * (ρ - s) = t ^ 2 := by linarith
      nlinarith
    have hlt_sq : ‖(m + ε • v) - z₀‖ ^ 2 < η ^ 2 := by
      have ht_eq : 2 * t ^ 2 = η ^ 2 / 2 := by dsimp [t]; ring
      have hη_sq : 0 < η ^ 2 := sq_pos_of_pos hηpos
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((m + ε • v) - z₀)]
  have hw_not_ball : ∀ ε : ℝ, |ε| = t → m + ε • v ∉ ball c ρ := fun ε hε hmem ↦ by
    rw [mem_ball, dist_eq_norm] at hmem
    have hsub : (m + ε • v) - c = (-s) • u + ε • v := by
      simp only [m, neg_smul]
      abel
    have hnorm_sq : ‖(m + ε • v) - c‖ ^ 2 = ρ ^ 2 := by
      rw [hsub, h_ortho_sq]
      have hε_sq : ε ^ 2 = t ^ 2 := by rw [← sq_abs ε, hε]
      linarith
    nlinarith [norm_nonneg ((m + ε • v) - c)]
  have hw₁_mem : w₁ ∈ B' := by
    refine ⟨hball_z (hw_dist_z t (abs_of_pos ht_pos)), hw_not_ball t (abs_of_pos ht_pos)⟩
  have hw₂_mem : w₂ ∈ B' := by
    have hneg : m + (-t) • v = w₂ := by simp only [w₂, neg_smul]; abel
    rw [← hneg]
    exact ⟨hball_z (hw_dist_z (-t) (by rw [abs_neg, abs_of_pos ht_pos])),
      hw_not_ball (-t) (by rw [abs_neg, abs_of_pos ht_pos])⟩
  have hm_not_mem : m ∉ B' := by
    intro hm
    apply hm.2
    rw [mem_ball, dist_eq_norm]
    have hsub : m - c = -(s • u) := by simp only [m]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one]
    exact hs_lt
  intro hconvB'
  have hm_eq : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ = m := by
    simp only [w₁, w₂, smul_add, smul_sub]
    module
  have hm_mem : m ∈ B' := by
    rw [← hm_eq]
    exact hconvB' hw₁_mem hw₂_mem (by norm_num) (by norm_num) (by norm_num)
  exact hm_not_mem hm_mem

/-- **Denting lemma**: any convex compact connected solid $B_1 \subset \mathbb{R}^3$ with nonempty
interior contains a non-convex compact connected subsolid $B' \subseteq B_1$ with nonempty interior
and volume within any prescribed $\varepsilon > 0$ of $\mathrm{Vol}(B_1)$. -/
theorem exists_nonConvex_dimple_of_convex {B₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : IsSolid B₁) (hconv : Convex ℝ B₁) (hint : (interior B₁).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B' : Set (EuclideanSpace ℝ (Fin 3)),
      B' ⊆ B₁ ∧ IsSolid B' ∧ ¬ Convex ℝ B' ∧ (interior B').Nonempty ∧
        volume.real B₁ - ε < volume.real B' := by
  obtain ⟨p, hp⟩ := hint
  obtain ⟨r₀', hr₀', hr₀'_ball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let r₀ : ℝ := r₀' / 2
  have hr₀ : 0 < r₀ := half_pos hr₀'
  have hr₀_ball : closedBall p r₀ ⊆ interior B₁ :=
    (closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hr₀'_ball
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - p‖) B₁ :=
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hB.isCompact.exists_isMaxOn hB.nonempty hcont
  let R : ℝ := ‖x₀ - p‖
  have hmax : ∀ y ∈ B₁, ‖y - p‖ ≤ R := fun y hy ↦ hx₀_max hy
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
  have hr₀_le_R : r₀ ≤ R := by
    have hmem : p + r₀ • e₀ ∈ B₁ := by
      refine interior_subset (hr₀_ball ?_)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₀.le, he₀, mul_one]
    have hle := hmax (p + r₀ • e₀) hmem
    simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₀.le, he₀] using hle
  have hR_pos : 0 < R := lt_of_lt_of_le hr₀ hr₀_le_R
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hR_ge : 2 * r ≤ R := by dsimp [r]; linarith
  have hr_ball : closedBall p r ⊆ interior B₁ :=
    (closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hr₀_ball
  let u : EuclideanSpace ℝ (Fin 3) := R⁻¹ • (x₀ - p)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR_pos.le, inv_mul_cancel₀ hR_pos.ne']
  have hx₀_eq : x₀ = p + R • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    abel
  let k : ℝ := Real.pi * 4 / 3
  have hk_pos : 0 < k := by dsimp [k]; positivity
  let ρ : ℝ := min (r / 2) (min 1 (ε / (2 * k)))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (lt_min one_pos (div_pos hε (by positivity)))
  have hρ_lt_r : ρ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hρ_le_one : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_ε : ρ ≤ ε / (2 * k) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ_vol : ρ ^ 3 * k < ε := by
    have hpow : ρ ^ 3 ≤ ρ := by nlinarith [sq_nonneg ρ]
    have hmul : ρ * k ≤ ε / 2 := by
      have hmul2 : ρ * (2 * k) ≤ ε := (le_div_iff₀ (by positivity)).mp hρ_le_ε
      linarith
    nlinarith
  let δ : ℝ := min (ρ / 2) (r * ρ / (2 * (2 * R + ρ)))
  have h2Rρ_pos : 0 < 2 * R + ρ := by linarith
  have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (div_pos (mul_pos hr hρ_pos) (by positivity))
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
  have hδ_bound : (2 * R + ρ) * δ ≤ r * ρ / 2 := by
    have hle : δ ≤ r * ρ / (2 * (2 * R + ρ)) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hle h2Rρ_pos.le
    calc (2 * R + ρ) * δ ≤ (2 * R + ρ) * (r * ρ / (2 * (2 * R + ρ))) := h1
      _ = r * ρ / 2 := by field_simp [h2Rρ_pos.ne']
  let c : EuclideanSpace ℝ (Fin 3) := p + (R + ρ - δ) • u
  let B' : Set (EuclideanSpace ℝ (Fin 3)) := B₁ \ ball c ρ
  have hsub : B' ⊆ B₁ := sdiff_subset
  have hpath : IsPathConnected B' :=
    dimple_pathConnected hconv hr hR_ge hρ_pos hρ_lt_r hδ_pos hδ_lt_ρ hδ_bound
      (hr_ball.trans interior_subset) hmax hu
  have hsolid : IsSolid B' :=
    (isSolid_iff B').mpr ⟨hB.isCompact.diff isOpen_ball, hpath.isConnected⟩
  have h_ball_disj : closedBall p r ⊆ B' := by
    intro x hx
    refine ⟨interior_subset (hr_ball hx), ?_⟩
    rw [mem_ball, not_lt]
    have hcp : dist c p = R + ρ - δ := by
      have hpos : 0 < R + ρ - δ := by linarith
      simp only [c, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hpos.le, hu, mul_one]
    have hxp : dist x p ≤ r := mem_closedBall.mp hx
    have htri : dist c p ≤ dist c x + dist x p := dist_triangle c x p
    rw [dist_comm c x] at htri
    linarith
  have hint' : (interior B').Nonempty := by
    refine ⟨p, interior_mono (ball_subset_closedBall.trans h_ball_disj) ?_⟩
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self hr
  let z₀ : EuclideanSpace ℝ (Fin 3) := p + (R - δ) • u
  have hz₀_int : z₀ ∈ interior B₁ := by
    have hz₀_eq : (δ / R) • p + (1 - δ / R) • x₀ = z₀ := by
      rw [hx₀_eq]
      have h1 : (1 - δ / R) * R = R - δ := by field_simp [hR_pos.ne']
      simp only [z₀, smul_add, smul_smul, h1]
      rw [← add_assoc, ← add_smul]
      simp
    rw [← hz₀_eq]
    refine hconv.combo_interior_self_mem_interior hp hx₀ ?_ ?_ ?_
    · exact div_pos hδ_pos hR_pos
    · have hδ_le_R : δ ≤ R := le_of_lt (by linarith)
      exact sub_nonneg.mpr ((div_le_one hR_pos).mpr hδ_le_R)
    · ring
  obtain ⟨η', hη', hη'_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int
  let η : ℝ := min η' (ρ / 2)
  have hη_pos : 0 < η := lt_min hη' (half_pos hρ_pos)
  have hη_lt_ρ : η < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
  have hη_ball : ball z₀ η ⊆ B₁ :=
    (ball_subset_ball (min_le_left _ _)).trans (hη'_ball.trans interior_subset)
  obtain ⟨v, hv, huv⟩ := dimple_unit_orthogonal u
  have hnc : ¬ Convex ℝ B' := by
    have hc_eq : z₀ + ρ • u = c := by
      simp only [z₀, c, add_assoc, ← add_smul]
      ring_nf
    simpa only [B', hc_eq] using
      dimple_not_convex hρ_pos hη_pos hη_lt_ρ hη_ball hu hv huv
  have hvol : volume.real B₁ - ε < volume.real B' := by
    have hcov : B₁ ⊆ B' ∪ ball c ρ := fun x hx ↦ by
      by_cases hxball : x ∈ ball c ρ
      · exact Or.inr hxball
      · exact Or.inl ⟨hx, hxball⟩
    have hB'ball_ne_top : volume (B' ∪ ball c ρ) ≠ ⊤ := by
      refine (measure_union_lt_top (hsolid.volume_lt_top) ?_).ne
      exact lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall c ρ).measure_lt_top
    have hle1 : volume.real B₁ ≤ volume.real (B' ∪ ball c ρ) :=
      measureReal_mono hcov hB'ball_ne_top
    have hle2 : volume.real (B' ∪ ball c ρ) ≤ volume.real B' + volume.real (ball c ρ) :=
      measureReal_union_le B' (ball c ρ)
    have hball_vol : volume.real (ball c ρ) = ρ ^ 3 * k := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ_pos.le, ENNReal.toReal_ofReal hk_pos.le]
    linarith
  exact ⟨B', hsub, hsolid, hnc, hint', hvol⟩

/-! ### 3. Equivalences and Attainment Implications -/

/-- For every valid planar sheet $D$, the supremum-non-attainment form of the main conjecture is
equivalent to the strict-improvement existential form. -/
theorem mainConjectureFor_iff_existential {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    MainConjectureFor D ↔ MainConjectureExistentialFor D := by
  constructor
  · intro hMain
    rw [mainConjectureExistentialFor_def]
    intro B hB hconv hw
    have hlt : volume.real B < maxWrappableVolume D :=
      (mainConjectureFor_iff_lt_maxWrappableVolume hD).mp hMain B hB hconv hw
    rw [maxWrappableVolume_def] at hlt
    obtain ⟨v, ⟨B₁, hB₁, hw₁, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup (Wraps.nonempty_volumeSet hD) hlt
    by_cases hconv₁ : Convex ℝ B₁
    · have hpos₁ : 0 < volume.real B₁ := lt_of_le_of_lt measureReal_nonneg hv
      have hint₁ : (interior B₁).Nonempty :=
        hB₁.interior_nonempty_of_convex_volume_pos hconv₁ hpos₁
      have hε : 0 < volume.real B₁ - volume.real B := sub_pos.mpr hv
      obtain ⟨B', hsub, hB', hnc', _, hvol'⟩ :=
        exists_nonConvex_dimple_of_convex hB₁ hconv₁ hint₁ hε
      obtain ⟨f, hwf⟩ := (wraps_def D B₁).mp hw₁
      have hw' : Wraps D B' :=
        (wraps_def D B').mpr ⟨f, hwf.of_subset_closed hB₁.isCompact hB'.isClosed hsub⟩
      exact ⟨B', hB', hnc', hw', by linarith⟩
    · exact ⟨B₁, hB₁, hconv₁, hw₁, hv⟩
  · intro hEx
    rw [mainConjectureFor_def]
    rintro ⟨B, hB, hconv, hw, heq⟩
    obtain ⟨B', hB', _, hw', hlt⟩ := hEx B hB hconv hw
    have hle : volume.real B' ≤ maxWrappableVolume D :=
      Wraps.volume_real_le_maxWrappableVolume hD hB' hw'
    linarith

/-- If the supremum `maxWrappableVolume D` is not attained for a sheet $D$, then no convex solid
can attain it (`MainConjectureFor D`). -/
theorem mainConjectureFor_of_not_supremumAttained {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsSheet D) (hnot : ¬ SupremumAttainedFor D) : MainConjectureFor D := by
  rw [mainConjectureFor_iff_lt_maxWrappableVolume hD]
  intro B hB hconv hw
  refine lt_of_le_of_ne (Wraps.volume_real_le_maxWrappableVolume hD hB hw) ?_
  intro heq
  exact hnot (supremumAttainedFor_def D |>.mpr ⟨B, hB, hw, heq⟩)

/-- If the supremum `maxWrappableVolume D` is not attained for a sheet $D$, then every wrappable
convex solid is strictly surpassed in volume by a wrappable non-convex solid. -/
theorem mainConjectureExistentialFor_of_not_supremumAttained {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsSheet D) (hnot : ¬ SupremumAttainedFor D) : MainConjectureExistentialFor D :=
  (mainConjectureFor_iff_existential hD).mp (mainConjectureFor_of_not_supremumAttained hD hnot)

/-- The general main conjecture implies its convex-sheet specialization. -/
theorem mainConjecture_implies_constrained (h : MainConjecture) :
    ConstrainedMainConjecture := by
  rw [constrainedMainConjecture_def]
  rw [mainConjecture_def] at h
  intro D hD _
  exact h D hD

/-- The general main conjecture implies the existential strict-improvement property for every
planar sheet. -/
theorem mainConjectureExistential_of_mainConjecture (h : MainConjecture) :
    ∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsSheet D → MainConjectureExistentialFor D := by
  rw [mainConjecture_def] at h
  intro D hD
  exact (mainConjectureFor_iff_existential hD).mp (h D hD)

/-- For every valid planar sheet $D$, the supremum-non-attainment form of Karasev's boundary-glued
main conjecture is equivalent to the strict-improvement existential form. -/
theorem boundaryGluedMainConjectureFor_iff_existential
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D) :
    BoundaryGluedMainConjectureFor D ↔ BoundaryGluedMainConjectureExistentialFor D := by
  constructor
  · intro hMain
    rw [boundaryGluedMainConjectureExistentialFor_def]
    intro B hB hconv hw
    have hlt : volume.real B < maxBoundaryGluedWrappableVolume D :=
      (boundaryGluedMainConjectureFor_iff_lt_maxVolume hD).mp hMain B hB hconv hw
    rw [maxBoundaryGluedWrappableVolume_def] at hlt
    obtain ⟨v, ⟨B₁, hB₁, hw₁, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup (BoundaryGluedWraps.nonempty_volumeSet hD) hlt
    by_cases hconv₁ : Convex ℝ B₁
    · have hpos₁ : 0 < volume.real B₁ := lt_of_le_of_lt measureReal_nonneg hv
      have hint₁ : (interior B₁).Nonempty :=
        hB₁.interior_nonempty_of_convex_volume_pos hconv₁ hpos₁
      have hε : 0 < volume.real B₁ - volume.real B := sub_pos.mpr hv
      obtain ⟨B', hsub, hB', hnc', _, hvol'⟩ :=
        exists_nonConvex_dimple_of_convex hB₁ hconv₁ hint₁ hε
      obtain ⟨f, hwf⟩ := (boundaryGluedWraps_def D B₁).mp hw₁
      have hw' : BoundaryGluedWraps D B' :=
        (boundaryGluedWraps_def D B').mpr
          ⟨f, hwf.of_subset_closed hB₁.isCompact hB'.isClosed hsub⟩
      exact ⟨B', hB', hnc', hw', by linarith⟩
    · exact ⟨B₁, hB₁, hconv₁, hw₁, hv⟩
  · intro hEx
    rw [boundaryGluedMainConjectureFor_def]
    rintro ⟨B, hB, hconv, hw, heq⟩
    obtain ⟨B', hB', _, hw', hlt⟩ := hEx B hB hconv hw
    have hle : volume.real B' ≤ maxBoundaryGluedWrappableVolume D :=
      BoundaryGluedWraps.volume_real_le_maxVolume hD hB' hw'
    linarith

/-- If the supremum `maxBoundaryGluedWrappableVolume D` is not attained for a sheet $D$, then no
convex solid can attain it (`BoundaryGluedMainConjectureFor D`). -/
theorem boundaryGluedMainConjectureFor_of_not_supremumAttained
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D)
    (hnot : ¬ BoundaryGluedSupremumAttainedFor D) : BoundaryGluedMainConjectureFor D := by
  rw [boundaryGluedMainConjectureFor_iff_lt_maxVolume hD]
  intro B hB hconv hw
  refine lt_of_le_of_ne (BoundaryGluedWraps.volume_real_le_maxVolume hD hB hw) ?_
  intro heq
  exact hnot ((boundaryGluedSupremumAttainedFor_def D).mpr ⟨B, hB, hw, heq⟩)

/-- If the supremum `maxBoundaryGluedWrappableVolume D` is not attained for a sheet $D$, then every
boundary-glued wrappable convex solid is strictly surpassed in volume by a boundary-glued wrappable
non-convex solid. -/
theorem boundaryGluedMainConjectureExistentialFor_of_not_supremumAttained
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsSheet D)
    (hnot : ¬ BoundaryGluedSupremumAttainedFor D) :
    BoundaryGluedMainConjectureExistentialFor D :=
  (boundaryGluedMainConjectureFor_iff_existential hD).mp
    (boundaryGluedMainConjectureFor_of_not_supremumAttained hD hnot)

/-- The general boundary-glued main conjecture implies its convex-sheet specialization. -/
theorem boundaryGluedMainConjecture_implies_constrained (h : BoundaryGluedMainConjecture) :
    BoundaryGluedConstrainedMainConjecture := by
  rw [boundaryGluedConstrainedMainConjecture_def]
  rw [boundaryGluedMainConjecture_def] at h
  intro D hD _
  exact h D hD

/-- The general boundary-glued main conjecture implies the existential strict-improvement property
for every planar sheet. -/
theorem boundaryGluedMainConjectureExistential_of_mainConjecture
    (h : BoundaryGluedMainConjecture) :
    ∀ D : Set (EuclideanSpace ℝ (Fin 2)),
      IsSheet D → BoundaryGluedMainConjectureExistentialFor D := by
  rw [boundaryGluedMainConjecture_def] at h
  intro D hD
  exact (boundaryGluedMainConjectureFor_iff_existential hD).mp (h D hD)

end Papers.arxiv_2604_02925
