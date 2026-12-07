/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and wander from
   Hardy-Littlewood integral (1918) to the $\zeta$-Platonic cube form of equivalent of the
   Fermat-Wiles theorem", arXiv:2610.37723v1, https://arxiv.org/abs/2610.37723v1. Original paper
   copyright (c) 2026 Jan Moser, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Platonic Cube Geometry and 2D Hausdorff Surface Area in $\mathbb{R}^3$

This module constructs the positive octant $O^1_{tyz} \subset \mathbb{R}^3$ (`EuclideanSpace ℝ
(Fin 3)`), the orthogonal projection `projTY` onto the $ty$-plane, the Platonic cube surface
`platonicCubeSurface` as the union of its 6 closed square faces, and proves the exact 2D Euclidean
Hausdorff surface area formula $|\mathscr{C}[a]| = 6a^2$ under `μHE[2]` (Section 5.1, eqs. (5.1),
(5.4), (5.5), (5.9), and (5.19) of Jan Moser, `arXiv:2610.37723v1`, `JL83.tex`).

## Main declarations

* `Papers.arxiv_2610_37723.positiveOctant3D` and
  `Papers.arxiv_2610_37723.mem_positiveOctant3D_iff`: positive octant $O^1_{tyz}$ (eq. (5.1)).
* `Papers.arxiv_2610_37723.projTY`: orthogonal projection $[\cdot]_\perp$ onto the $ty$-plane
  (eq. (5.9)).
* `Papers.arxiv_2610_37723.platonicCubeFace`,
  `Papers.arxiv_2610_37723.platonicCubeSurface`,
  `Papers.arxiv_2610_37723.platonicCubeSurface_coord_bounds`,
  `Papers.arxiv_2610_37723.platonicCubeSurface_subset_positiveOctant`, and
  `Papers.arxiv_2610_37723.platonicCubeSurface_nonempty`: Platonic cube faces and surface in
  $\mathbb{R}^3$ (eq. (5.4)).
* `Papers.arxiv_2610_37723.surfaceArea3D`,
  `Papers.arxiv_2610_37723.euclideanHausdorffMeasure_platonicCubeSurface`, and
  `Papers.arxiv_2610_37723.surfaceArea3D_platonicCubeSurface`: 2D Euclidean Hausdorff measure
  `μHE[2]` of `platonicCubeSurface c a` and proof of $|\mathscr{C}[a]| = 6a^2$ (eqs. (5.5) and
  (5.19)).

## Source correspondence

* Equations (5.1), (5.4), (5.5), (5.9), and (5.19): Section 1 declarations.

## Formalization notes

None in this module.
-/

open MeasureTheory Set

namespace Papers.arxiv_2610_37723

public section

/-! ### 1. Positive octant, Platonic cube surfaces, and 2D Hausdorff surface area -/

/-- The positive octant $O^1_{tyz} = \{ (t, y, z) \in \mathbb{R}^3 \mid t \ge 0,\, y \ge 0,\,
z \ge 0 \}$ (eq. (5.1)). -/
def positiveOctant3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∀ i : Fin 3, 0 ≤ v i}

/-- Defining formula for `positiveOctant3D`. -/
theorem positiveOctant3D_def :
    positiveOctant3D = {v : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ v i} := by
  rw [positiveOctant3D]

/-- Membership characterization for `positiveOctant3D`. -/
@[simp]
theorem mem_positiveOctant3D_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ positiveOctant3D ↔ ∀ i : Fin 3, 0 ≤ v i := by
  rw [positiveOctant3D_def, Set.mem_ofPred_eq]

/-- Orthogonal projection $[\cdot]_\perp : \mathbb{R}^3 \to \mathbb{R}^2$ along the $z$-axis onto
the $ty$-plane (eq. (5.9)). -/
def projTY (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (v 0, v 1)

/-- Defining formula for `projTY`. -/
theorem projTY_def (v : EuclideanSpace ℝ (Fin 3)) :
    projTY v = (v 0, v 1) := by
  rw [projTY]

/-- One of the 6 square faces of the axis-aligned cube with lower corner
$c \in \mathbb{R}^3$ and edge length $a \in \mathbb{R}$, indexed by axis $i \in \mathrm{Fin}\,3$
and face orientation $\mathrm{upper} \in \mathrm{Bool}$. -/
def platonicCubeFace (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (i : Fin 3) (upper : Bool) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (∀ j : Fin 3, c j ≤ v j ∧ v j ≤ c j + a) ∧ v i = if upper then c i + a else c i}

/-- Defining formula for `platonicCubeFace`. -/
theorem platonicCubeFace_def (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (i : Fin 3) (upper : Bool) :
    platonicCubeFace c a i upper =
      {v | (∀ j : Fin 3, c j ≤ v j ∧ v j ≤ c j + a) ∧ v i = if upper then c i + a else c i} := by
  rw [platonicCubeFace]

/-- Surface $\mathscr{C}[a] \subset \mathbb{R}^3$ of the Platonic cube with lower corner
$c \in \mathbb{R}^3$ and edge length $a$, formed as the union of its 6 square faces
(eq. (5.4)). -/
def platonicCubeSurface (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin 3, ⋃ upper : Bool, platonicCubeFace c a i upper

/-- Defining formula for `platonicCubeSurface`. -/
theorem platonicCubeSurface_def (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    platonicCubeSurface c a = ⋃ i : Fin 3, ⋃ upper : Bool, platonicCubeFace c a i upper := by
  rw [platonicCubeSurface]

/-- Coordinate bounds satisfied by every point on `platonicCubeSurface c a`. -/
theorem platonicCubeSurface_coord_bounds {c : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ platonicCubeSurface c a) (j : Fin 3) :
    c j ≤ v j ∧ v j ≤ c j + a := by
  rw [platonicCubeSurface_def, Set.mem_iUnion] at hv
  obtain ⟨i, hv⟩ := hv
  rw [Set.mem_iUnion] at hv
  obtain ⟨upper, hv⟩ := hv
  rw [platonicCubeFace_def] at hv
  exact hv.1 j

/-- If $c \in O^1_{tyz}$, then $\mathscr{C}[a] \subset O^1_{tyz}$. -/
theorem platonicCubeSurface_subset_positiveOctant {c : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hc : c ∈ positiveOctant3D) :
    platonicCubeSurface c a ⊆ positiveOctant3D := by
  intro v hv i
  exact le_trans (hc i) (platonicCubeSurface_coord_bounds hv i).1

/-- Nonemptiness of `platonicCubeSurface c a` whenever $0 \le a$: the lower corner $c$ belongs
to every lower face (`upper = false`). -/
theorem platonicCubeSurface_nonempty {c : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 ≤ a) :
    (platonicCubeSurface c a).Nonempty := by
  refine ⟨c, ?_⟩
  rw [platonicCubeSurface_def, Set.mem_iUnion]
  refine ⟨0, ?_⟩
  rw [Set.mem_iUnion]
  refine ⟨false, ?_⟩
  rw [platonicCubeFace_def]
  exact ⟨fun j ↦ ⟨le_rfl, by linarith⟩, by simp⟩

/-- Two-dimensional Euclidean Hausdorff surface area $(\mu\mathrm{HE}[2]\, S).\mathrm{toReal}$
of a surface $S \subset \mathbb{R}^3$. -/
noncomputable def surfaceArea3D (S : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (μHE[2] S).toReal

/-- Defining formula for `surfaceArea3D`. -/
theorem surfaceArea3D_def (S : Set (EuclideanSpace ℝ (Fin 3))) :
    surfaceArea3D S = (μHE[2] S).toReal := by
  rw [surfaceArea3D]

private noncomputable def faceEmbed (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (i : Fin 3)
    (upper : Bool) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Fin.insertNth i (if upper then c i + a else c i) fun j ↦ u j)

private lemma isometry_faceEmbed (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (i : Fin 3)
    (upper : Bool) : Isometry (faceEmbed c a i upper) := by
  rw [isometry_iff_dist_eq]
  intro u v
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_succAbove _ i]
  simp only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, dist_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]

private def faceBox (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (i : Fin 3) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.ofLp ⁻¹'
    Set.Icc (fun j : Fin 2 ↦ c (i.succAbove j)) (fun j : Fin 2 ↦ c (i.succAbove j) + a)

private lemma faceEmbed_image_eq_platonicCubeFace (c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 ≤ a) (i : Fin 3) (upper : Bool) :
    faceEmbed c a i upper '' faceBox c a i = platonicCubeFace c a i upper := by
  ext v
  simp only [Set.mem_image, faceBox, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
    platonicCubeFace_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.forall_iff_succAbove i]
      refine ⟨?_, fun j ↦ ⟨?_, ?_⟩⟩
      · simp only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_same]
        cases upper <;> simp <;> linarith
      · simpa only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_succAbove] using hlo j
      · simpa only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_succAbove] using hhi j
    · simp only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_same]
  · rintro ⟨hv, hvi⟩
    refine ⟨WithLp.toLp 2 fun j : Fin 2 ↦ v (i.succAbove j),
      ⟨fun j ↦ (hv (i.succAbove j)).1, fun j ↦ (hv (i.succAbove j)).2⟩, ?_⟩
    ext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_same]
      exact hvi.symm
    · simp only [faceEmbed, PiLp.toLp_apply, Fin.insertNth_apply_succAbove]

private lemma euclideanHausdorffMeasure_platonicCubeFace (c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 ≤ a) (i : Fin 3) (upper : Bool) :
    μHE[2] (platonicCubeFace c a i upper) = ENNReal.ofReal (a ^ 2) := by
  rw [← faceEmbed_image_eq_platonicCubeFace c ha i upper,
    (isometry_faceEmbed c a i upper).euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    faceBox, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [add_sub_cancel_left, ← ENNReal.ofReal_mul ha, sq]

private lemma exists_third_fin3 {i₁ i₂ : Fin 3} (hi : i₁ ≠ i₂) :
    ∃ k : Fin 3, k ≠ i₁ ∧ k ≠ i₂ := by
  have hi_val : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hi
  refine ⟨⟨3 - i₁.1 - i₂.1, by omega⟩, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp only at this
    omega

private noncomputable def edgeEmbed (x₁ x₂ : ℝ) (i₁ i₂ : Fin 3) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ if j = i₁ then x₁ else if j = i₂ then x₂ else u 0

private lemma isometry_edgeEmbed (x₁ x₂ : ℝ) {i₁ i₂ k : Fin 3}
    (hi : i₁ ≠ i₂) (hk1 : k ≠ i₁) (hk2 : k ≠ i₂) :
    Isometry (edgeEmbed x₁ x₂ i₁ i₂) := by
  rw [isometry_iff_dist_eq]
  intro u v
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  have hsingle :
      ∑ j : Fin 3, dist (edgeEmbed x₁ x₂ i₁ i₂ u j) (edgeEmbed x₁ x₂ i₁ i₂ v j) ^ 2 =
        dist (edgeEmbed x₁ x₂ i₁ i₂ u k) (edgeEmbed x₁ x₂ i₁ i₂ v k) ^ 2 := by
    refine Finset.sum_eq_single k ?_ (by simp)
    intro j _ hjk
    have hjk_v : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
    have hk1_v : k.1 ≠ i₁.1 := Fin.val_ne_of_ne hk1
    have hk2_v : k.1 ≠ i₂.1 := Fin.val_ne_of_ne hk2
    have hi_v : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hi
    have hj : j = i₁ ∨ j = i₂ := by
      rcases (by omega : j.1 = i₁.1 ∨ j.1 = i₂.1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj with rfl | rfl
    · simp [edgeEmbed, PiLp.toLp_apply]
    · simp [edgeEmbed, PiLp.toLp_apply, hi.symm]
  rw [hsingle, Fin.sum_univ_one]
  simp [edgeEmbed, PiLp.toLp_apply, hk1, hk2]

private lemma euclideanHausdorffMeasure_platonicCubeFace_inter_eq_zero
    (c : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 ≤ a)
    {p₁ p₂ : Fin 3 × Bool} (hp : p₁ ≠ p₂) :
    μHE[2] (platonicCubeFace c a p₁.1 p₁.2 ∩ platonicCubeFace c a p₂.1 p₂.2) = 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · refine measure_mono_null Set.inter_subset_left ?_
    rw [euclideanHausdorffMeasure_platonicCubeFace c le_rfl p₁.1 p₁.2]
    norm_num
  · by_cases hi : p₁.1 = p₂.1
    · have hb : p₁.2 ≠ p₂.2 := fun h ↦ hp (Prod.ext hi h)
      have hempty : platonicCubeFace c a p₁.1 p₁.2 ∩ platonicCubeFace c a p₂.1 p₂.2 = ∅ := by
        ext v
        simp only [Set.mem_inter_iff, platonicCubeFace_def, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hv1⟩, ⟨_, hv2⟩⟩
        rw [← hi] at hv2
        cases h1 : p₁.2 <;> cases h2 : p₂.2 <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hv1 hv2
        · exact hb (h1.trans h2.symm)
        · linarith
        · linarith
        · exact hb (h1.trans h2.symm)
      rw [hempty, measure_empty]
    · obtain ⟨k, hk1, hk2⟩ := exists_third_fin3 hi
      let x₁ : ℝ := if p₁.2 then c p₁.1 + a else c p₁.1
      let x₂ : ℝ := if p₂.2 then c p₂.1 + a else c p₂.1
      let edgeSeg : Set (EuclideanSpace ℝ (Fin 1)) :=
        WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 1 ↦ c k) (fun _ : Fin 1 ↦ c k + a)
      have hsub : platonicCubeFace c a p₁.1 p₁.2 ∩ platonicCubeFace c a p₂.1 p₂.2 ⊆
          edgeEmbed x₁ x₂ p₁.1 p₂.1 '' edgeSeg := by
        intro v ⟨hv1, hv2⟩
        rw [platonicCubeFace_def] at hv1 hv2
        refine ⟨WithLp.toLp 2 fun _ : Fin 1 ↦ v k, ?_, ?_⟩
        · simp only [edgeSeg, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
          exact ⟨fun _ ↦ (hv1.1 k).1, fun _ ↦ (hv1.1 k).2⟩
        · ext j
          simp only [edgeEmbed, PiLp.toLp_apply]
          by_cases hj1 : j = p₁.1
          · rw [ite_eq_left hj1, hj1]
            exact hv1.2.symm
          · rw [ite_eq_right hj1]
            by_cases hj2 : j = p₂.1
            · rw [ite_eq_left hj2, hj2]
              exact hv2.2.symm
            · rw [ite_eq_right hj2]
              have hj1_v : j.1 ≠ p₁.1.1 := Fin.val_ne_of_ne hj1
              have hj2_v : j.1 ≠ p₂.1.1 := Fin.val_ne_of_ne hj2
              have hk1_v : k.1 ≠ p₁.1.1 := Fin.val_ne_of_ne hk1
              have hk2_v : k.1 ≠ p₂.1.1 := Fin.val_ne_of_ne hk2
              have hjk : j = k := Fin.ext (by omega)
              rw [hjk]
      have h1d : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 1))) edgeSeg = ENNReal.ofReal a := by
        rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
        dsimp only [edgeSeg]
        rw [(PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
            measurableSet_Icc.nullMeasurableSet,
          Real.volume_Icc_pi, Fin.prod_univ_one]
        simp only [add_sub_cancel_left]
      have h1d_ne_top : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 1))) edgeSeg ≠ ⊤ := by
        rw [h1d]
        exact ENNReal.ofReal_ne_top
      have h2d_seg : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 1))) edgeSeg = 0 :=
        (Measure.euclideanHausdorffMeasure_zero_or_top (by norm_num : 1 < 2)
          edgeSeg).resolve_right h1d_ne_top
      have h2d_img : μHE[2] (edgeEmbed x₁ x₂ p₁.1 p₂.1 '' edgeSeg) = 0 := by
        rw [(isometry_edgeEmbed x₁ x₂ hi hk1 hk2).euclideanHausdorffMeasure_image]
        exact h2d_seg
      exact measure_mono_null hsub h2d_img

private lemma measurableSet_platonicCubeFace (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (i : Fin 3) (upper : Bool) : MeasurableSet (platonicCubeFace c a i upper) := by
  have heq : platonicCubeFace c a i upper =
      (⋂ j : Fin 3, (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) ⁻¹' Set.Icc (c j) (c j + a)) ∩
        ((fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) ⁻¹' {if upper then c i + a else c i}) := by
    ext v
    simp only [platonicCubeFace_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Icc, Set.mem_singleton_iff]
  rw [heq]
  refine (IsClosed.inter ?_ ?_).measurableSet
  · exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ j)
  · exact isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i)

private lemma measure_biUnion_eq_sum_of_inter_null {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {α : Type*} (S : Finset α) (f : α → Set X)
    (hmeas : ∀ x ∈ S, MeasurableSet (f x))
    (hnull : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ν (f x ∩ f y) = 0) :
    ν (⋃ x ∈ S, f x) = ∑ x ∈ S, ν (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hmeas_s : MeasurableSet (⋃ x ∈ s, f x) :=
      s.measurableSet_biUnion fun x hx ↦ hmeas x (Finset.mem_insert_of_mem hx)
    have hinter : ν (f a ∩ ⋃ x ∈ s, f x) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff s.countable_toSet).mpr fun x hx ↦ ?_
      refine hnull a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) ?_
      rintro rfl
      exact ha hx
    have hadd := measure_union_add_inter (μ := ν) (f a) hmeas_s
    rw [hinter, add_zero] at hadd
    rw [hadd, ih (fun x hx ↦ hmeas x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy ↦ hnull x (Finset.mem_insert_of_mem hx)
        y (Finset.mem_insert_of_mem hy) hxy)]

/-- Two-dimensional Euclidean Hausdorff measure of a Platonic cube surface:
$\mu\mathrm{HE}[2](\mathscr{C}[a]) = \mathrm{ENNReal.ofReal}(6a^2)$ for every $a \ge 0$
(eqs. (5.5) and (5.19)). -/
theorem euclideanHausdorffMeasure_platonicCubeSurface (c : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 ≤ a) :
    μHE[2] (platonicCubeSurface c a) = ENNReal.ofReal (6 * a ^ 2) := by
  have hunion : platonicCubeSurface c a =
      ⋃ x ∈ (Finset.univ : Finset (Fin 3 × Bool)), platonicCubeFace c a x.1 x.2 := by
    ext v
    simp only [platonicCubeSurface_def, Set.mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, Prod.exists]
  have hcard : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by decide
  rw [hunion, measure_biUnion_eq_sum_of_inter_null (μHE[2]) Finset.univ
    (fun x : Fin 3 × Bool ↦ platonicCubeFace c a x.1 x.2)
    (fun x _ ↦ measurableSet_platonicCubeFace c a x.1 x.2)
    (fun x _ y _ hxy ↦ euclideanHausdorffMeasure_platonicCubeFace_inter_eq_zero c ha hxy),
    Finset.sum_congr rfl fun x _ ↦ euclideanHausdorffMeasure_platonicCubeFace c ha x.1 x.2,
    Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Nat.cast_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]

/-- Total 2D Hausdorff surface area $|\mathscr{C}[a]| = 6a^2$ of any Platonic cube of edge
length $a \ge 0$ in $\mathbb{R}^3$ (eqs. (5.5) and (5.19)). -/
theorem surfaceArea3D_platonicCubeSurface {c : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 ≤ a) :
    surfaceArea3D (platonicCubeSurface c a) = 6 * a ^ 2 := by
  rw [surfaceArea3D_def, euclideanHausdorffMeasure_platonicCubeSurface c ha,
    ENNReal.toReal_ofReal (by positivity)]

end

end Papers.arxiv_2610_37723
