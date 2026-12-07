module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "A problem of intersection
   of balls in normed space", arXiv:2606.27583, https://arxiv.org/abs/2606.27583. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Closure

/-!
# Ray Entry and Exit Times in Normed Spaces

This module formalizes the ray entry and exit time functions `rayEntryTime` and `rayExitTime`
along positive rays `{ t • v | t > 0 }` in a real normed space, their interval characterizations
for convex bounded sets, continuity on sets of unit directions (Lemma 3.4 of Ilyukhin,
`arXiv:2606.27583`), and finite ball-intersection formulas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_27583

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The entry time `t_in(v) = inf { t > 0 | t • v ∈ interior A }` of the positive ray through `v`
into a set `A` in a real normed space. -/
noncomputable def rayEntryTime (A : Set X) (v : X) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ t • v ∈ interior A }

/-- The exit time `t_out(v) = sup { t > 0 | t • v ∈ interior A }` of the positive ray through `v`
from a set `A` in a real normed space. -/
noncomputable def rayExitTime (A : Set X) (v : X) : ℝ :=
  sSup { t : ℝ | 0 < t ∧ t • v ∈ interior A }

/-- Unfolding equation for `rayEntryTime`. -/
theorem rayEntryTime_def (A : Set X) (v : X) :
    rayEntryTime A v = sInf { t : ℝ | 0 < t ∧ t • v ∈ interior A } := by
  unfold rayEntryTime
  rfl

/-- Unfolding equation for `rayExitTime`. -/
theorem rayExitTime_def (A : Set X) (v : X) :
    rayExitTime A v = sSup { t : ℝ | 0 < t ∧ t • v ∈ interior A } := by
  unfold rayExitTime
  rfl

end Definitions

section RayCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma rayTimesSet_bddBelow (A : Set X) (v : X) :
    BddBelow { t : ℝ | 0 < t ∧ t • v ∈ interior A } :=
  ⟨0, fun _ ht => ht.1.le⟩

private lemma rayTimesSet_bddAbove {A : Set X} (hbdd : Bornology.IsBounded A)
    {v : X} (hv : v ∈ Metric.sphere (0 : X) 1) :
    BddAbove { t : ℝ | 0 < t ∧ t • v ∈ interior A } := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : X)
  refine ⟨R, fun t ht => ?_⟩
  have hmem : t • v ∈ Metric.closedBall (0 : X) R := hR (interior_subset ht.2)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le,
    mem_sphere_zero_iff_norm.mp hv, mul_one] at hmem
  exact hmem

private lemma exists_mem_rayTimesSet_lt_and_gt {A : Set X} {v : X} {t : ℝ}
    (ht : 0 < t) (hmem : t • v ∈ interior A) :
    ∃ t₁ t₂ : ℝ, t₁ < t ∧ t < t₂ ∧
      (0 < t₁ ∧ t₁ • v ∈ interior A) ∧ (0 < t₂ ∧ t₂ • v ∈ interior A) := by
  have hopen : IsOpen { s : ℝ | 0 < s ∧ s • v ∈ interior A } :=
    isOpen_Ioi.inter (isOpen_interior.preimage (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen t ⟨ht, hmem⟩
  refine ⟨t - δ / 2, t + δ / 2, by linarith, by linarith, ?_, ?_⟩
  · refine hδ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  · refine hδ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith

/-- The ray entry time is nonnegative whenever the positive ray meets `interior A`. -/
theorem rayEntryTime_nonneg {A : Set X} {v : X}
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) :
    0 ≤ rayEntryTime A v := by
  rw [rayEntryTime_def]
  exact le_csInf hmeet fun _ ht => ht.1.le

/-- When `A` is bounded and `v` is a unit vector whose positive ray meets `interior A`, the entry
time is strictly less than the exit time. -/
theorem rayEntryTime_lt_rayExitTime {A : Set X} (hbdd : Bornology.IsBounded A)
    {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) :
    rayEntryTime A v < rayExitTime A v := by
  obtain ⟨t₀, ht₀, hmem₀⟩ := hmeet
  obtain ⟨t₁, t₂, ht₁t₀, ht₀t₂, ht₁, ht₂⟩ := exists_mem_rayTimesSet_lt_and_gt ht₀ hmem₀
  rw [rayEntryTime_def, rayExitTime_def]
  have hle₁ : sInf { t : ℝ | 0 < t ∧ t • v ∈ interior A } ≤ t₁ :=
    csInf_le (rayTimesSet_bddBelow A v) ht₁
  have hle₂ : t₂ ≤ sSup { t : ℝ | 0 < t ∧ t • v ∈ interior A } :=
    le_csSup (rayTimesSet_bddAbove hbdd hv) ht₂
  linarith

/-- For a bounded convex set `A` and unit direction `v` whose positive ray meets `interior A`,
a point `t • v` (`t > 0`) lies in `interior A` if and only if
`rayEntryTime A v < t < rayExitTime A v`. -/
theorem ray_interior_mem_iff {A : Set X} (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) (t : ℝ) (ht : 0 < t) :
    t • v ∈ interior A ↔ rayEntryTime A v < t ∧ t < rayExitTime A v := by
  constructor
  · intro hmem
    obtain ⟨t₁, t₂, ht₁t, htt₂, ht₁, ht₂⟩ := exists_mem_rayTimesSet_lt_and_gt ht hmem
    rw [rayEntryTime_def, rayExitTime_def]
    refine ⟨lt_of_le_of_lt (csInf_le (rayTimesSet_bddBelow A v) ht₁) ht₁t, ?_⟩
    exact lt_of_lt_of_le htt₂ (le_csSup (rayTimesSet_bddAbove hbdd hv) ht₂)
  · rintro ⟨htin, htout⟩
    rw [rayEntryTime_def] at htin
    rw [rayExitTime_def] at htout
    have hne : { u : ℝ | 0 < u ∧ u • v ∈ interior A }.Nonempty := hmeet
    obtain ⟨t₁, ht₁, ht₁t⟩ := exists_lt_of_csInf_lt hne htin
    obtain ⟨t₂, ht₂, htt₂⟩ := exists_lt_of_lt_csSup hne htout
    have ht₁t₂ : t₁ < t₂ := ht₁t.trans htt₂
    have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht₁t₂.ne'
    have hθ₀ : 0 < (t - t₁) / (t₂ - t₁) := div_pos (sub_pos.mpr ht₁t) (sub_pos.mpr ht₁t₂)
    have hθ₁ : (t - t₁) / (t₂ - t₁) < 1 := by
      rw [div_lt_one (sub_pos.mpr ht₁t₂)]
      linarith
    have hcomb : (1 - (t - t₁) / (t₂ - t₁)) • (t₁ • v) +
        ((t - t₁) / (t₂ - t₁)) • (t₂ • v) = t • v := by
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    have hseg : t • v ∈ openSegment ℝ (t₁ • v) (t₂ • v) := by
      rw [openSegment_eq_image]
      exact ⟨(t - t₁) / (t₂ - t₁), ⟨hθ₀, hθ₁⟩, hcomb⟩
    exact hconv.interior.openSegment_subset ht₁.2 ht₂.2 hseg

/-- For a closed bounded convex set `A` and unit direction `v` whose positive ray meets
`interior A`, a point `t • v` (`t > 0`) lies in `A` if and only if
`rayEntryTime A v ≤ t ≤ rayExitTime A v`. -/
theorem ray_mem_iff_of_isClosed {A : Set X} (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) (t : ℝ) (ht : 0 < t) :
    t • v ∈ A ↔ rayEntryTime A v ≤ t ∧ t ≤ rayExitTime A v := by
  constructor
  · intro hmem
    obtain ⟨t₀, ht₀, hmem₀⟩ := hmeet
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hout : t ≤ rayExitTime A v := by
        rw [rayExitTime_def]
        exact le_trans hlt.le (le_csSup (rayTimesSet_bddAbove hbdd hv) ⟨ht₀, hmem₀⟩)
      have hin : rayEntryTime A v ≤ t := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set s := min (t + ε) ((t + t₀) / 2)
        have hts : t < s := lt_min (by linarith) (by linarith)
        have hst₀ : s < t₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hθ₀ : 0 < (s - t) / (t₀ - t) := div_pos (sub_pos.mpr hts) (sub_pos.mpr hlt)
        have hθ₁ : (s - t) / (t₀ - t) < 1 := by
          rw [div_lt_one (sub_pos.mpr hlt)]
          linarith
        have hcomb : (1 - (s - t) / (t₀ - t)) • (t • v) +
            ((s - t) / (t₀ - t)) • (t₀ • v) = s • v := by
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          have : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp
          ring
        have hseg : s • v ∈ openSegment ℝ (t • v) (t₀ • v) := by
          rw [openSegment_eq_image]
          exact ⟨(s - t) / (t₀ - t), ⟨hθ₀, hθ₁⟩, hcomb⟩
        have hs_int : s • v ∈ interior A :=
          hconv.openSegment_self_interior_subset_interior hmem hmem₀ hseg
        rw [rayEntryTime_def]
        exact le_trans (csInf_le (rayTimesSet_bddBelow A v) ⟨ht.trans hts, hs_int⟩)
          (min_le_left _ _)
      exact ⟨hin, hout⟩
    · rw [rayEntryTime_def, rayExitTime_def]
      exact ⟨csInf_le (rayTimesSet_bddBelow A v) ⟨ht₀, hmem₀⟩,
        le_csSup (rayTimesSet_bddAbove hbdd hv) ⟨ht₀, hmem₀⟩⟩
    · have hin : rayEntryTime A v ≤ t := by
        rw [rayEntryTime_def]
        exact le_trans (csInf_le (rayTimesSet_bddBelow A v) ⟨ht₀, hmem₀⟩) hgt.le
      have hout : t ≤ rayExitTime A v := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set s := max (t - ε) ((t₀ + t) / 2)
        have ht₀s : t₀ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hst : s < t := max_lt (by linarith) (by linarith)
        have hθ₀ : 0 < (s - t₀) / (t - t₀) := div_pos (sub_pos.mpr ht₀s) (sub_pos.mpr hgt)
        have hθ₁ : (s - t₀) / (t - t₀) < 1 := by
          rw [div_lt_one (sub_pos.mpr hgt)]
          linarith
        have hcomb : (1 - (s - t₀) / (t - t₀)) • (t₀ • v) +
            ((s - t₀) / (t - t₀)) • (t • v) = s • v := by
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          have : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
          field_simp
          ring
        have hseg : s • v ∈ openSegment ℝ (t₀ • v) (t • v) := by
          rw [openSegment_eq_image]
          exact ⟨(s - t₀) / (t - t₀), ⟨hθ₀, hθ₁⟩, hcomb⟩
        have hs_int : s • v ∈ interior A :=
          hconv.openSegment_interior_self_subset_interior hmem₀ hmem hseg
        rw [rayExitTime_def]
        have hle_s : s ≤ sSup { u : ℝ | 0 < u ∧ u • v ∈ interior A } :=
          le_csSup (rayTimesSet_bddAbove hbdd hv) ⟨ht₀.trans ht₀s, hs_int⟩
        have hle_sub : t - ε ≤ s := le_max_left _ _
        linarith
      exact ⟨hin, hout⟩
  · rintro ⟨hin, hout⟩
    have hlt := rayEntryTime_lt_rayExitTime hbdd hv hmeet
    rcases lt_or_eq_of_le hin with hlt_in | rfl
    · rcases lt_or_eq_of_le hout with hlt_out | rfl
      · exact interior_subset
          ((ray_interior_mem_iff hconv hbdd hv hmeet t ht).mpr ⟨hlt_in, hlt_out⟩)
      · have hcl : rayExitTime A v • v ∈ closure (interior A) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hne : { u : ℝ | 0 < u ∧ u • v ∈ interior A }.Nonempty := hmeet
          obtain ⟨s, hs, hlt_s⟩ := exists_lt_of_lt_csSup hne
            (sub_lt_self (rayExitTime A v) hε)
          have hs_le : s ≤ rayExitTime A v := by
            rw [rayExitTime_def]
            exact le_csSup (rayTimesSet_bddAbove hbdd hv) hs
          refine ⟨s • v, hs.2, ?_⟩
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs_le),
            mem_sphere_zero_iff_norm.mp hv, mul_one]
          linarith
        exact hclosed.closure_subset (closure_mono interior_subset hcl)
    · have hcl : rayEntryTime A v • v ∈ closure (interior A) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hne : { u : ℝ | 0 < u ∧ u • v ∈ interior A }.Nonempty := hmeet
        obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hne
          (lt_add_of_pos_right (rayEntryTime A v) hε)
        have hle_s : rayEntryTime A v ≤ s := by
          rw [rayEntryTime_def]
          exact csInf_le (rayTimesSet_bddBelow A v) hs
        refine ⟨s • v, hs.2, ?_⟩
        rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr hle_s), mem_sphere_zero_iff_norm.mp hv, mul_one]
        linarith
      exact hclosed.closure_subset (closure_mono interior_subset hcl)

end RayCharacterization

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma eventually_rayEntryTime_lt_and_lt_rayExitTime
    {A : Set X} (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    {V : Set X} (hV : V ⊆ Metric.sphere (0 : X) 1)
    (hmeet : ∀ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A)
    {v₀ : X} (hv₀ : v₀ ∈ V) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ v in nhdsWithin v₀ V,
      rayEntryTime A v < rayEntryTime A v₀ + ε ∧
      rayExitTime A v₀ - ε < rayExitTime A v) := by
  have hlt₀ := rayEntryTime_lt_rayExitTime hbdd (hV hv₀) (hmeet v₀ hv₀)
  have hnonneg₀ := rayEntryTime_nonneg (hmeet v₀ hv₀)
  set δ := min ε ((rayExitTime A v₀ - rayEntryTime A v₀) / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  set t₁ := rayEntryTime A v₀ + δ
  set t₂ := rayExitTime A v₀ - δ
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂_pos : 0 < t₂ := by
    have : δ ≤ (rayExitTime A v₀ - rayEntryTime A v₀) / 2 := min_le_right _ _
    linarith
  have ht₁_mem₀ : t₁ • v₀ ∈ interior A := by
    rw [ray_interior_mem_iff hconv hbdd (hV hv₀) (hmeet v₀ hv₀) t₁ ht₁_pos]
    have : δ ≤ (rayExitTime A v₀ - rayEntryTime A v₀) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have ht₂_mem₀ : t₂ • v₀ ∈ interior A := by
    rw [ray_interior_mem_iff hconv hbdd (hV hv₀) (hmeet v₀ hv₀) t₂ ht₂_pos]
    have : δ ≤ (rayExitTime A v₀ - rayEntryTime A v₀) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hnhds₁ : ∀ᶠ v in nhds v₀, t₁ • v ∈ interior A :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds ht₁_mem₀)
  have hnhds₂ : ∀ᶠ v in nhds v₀, t₂ • v ∈ interior A :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds ht₂_mem₀)
  filter_upwards [nhdsWithin_le_nhds hnhds₁, nhdsWithin_le_nhds hnhds₂, self_mem_nhdsWithin] with
    v hv₁ hv₂ hvV
  have h₁ := ((ray_interior_mem_iff hconv hbdd (hV hvV) (hmeet v hvV) t₁ ht₁_pos).mp hv₁).1
  have h₂ := ((ray_interior_mem_iff hconv hbdd (hV hvV) (hmeet v hvV) t₂ ht₂_pos).mp hv₂).2
  have hδ_le : δ ≤ ε := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the ray entry time `rayEntryTime A` on a set `V` of unit directions whose
positive rays meet `interior A` (first part of Lemma 3.4 in Ilyukhin, `arXiv:2606.27583`). -/
theorem continuousOn_rayEntryTime {A : Set X} (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    {V : Set X} (hV : V ⊆ Metric.sphere (0 : X) 1)
    (hmeet : ∀ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) :
    ContinuousOn (rayEntryTime A) V := by
  intro v₀ hv₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hcore := eventually_rayEntryTime_lt_and_lt_rayExitTime hconv hbdd hV hmeet hv₀ hε
  by_cases hlow : rayEntryTime A v₀ - ε < 0
  · filter_upwards [hcore, self_mem_nhdsWithin] with v hv hvV
    have hnonneg := rayEntryTime_nonneg (hmeet v hvV)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hv.1]⟩
  · push Not at hlow
    have hnotmem₀ : (rayEntryTime A v₀ - ε) • v₀ ∉ A := by
      rcases lt_or_eq_of_le hlow with hpos | heq
      · rw [ray_mem_iff_of_isClosed hclosed hconv hbdd (hV hv₀) (hmeet v₀ hv₀) _ hpos]
        intro h
        linarith [h.1]
      · rw [← heq, zero_smul]
        intro hzero
        obtain ⟨t₀, ht₀, hmem₀⟩ := hmeet v₀ hv₀
        have hlt₀ := rayEntryTime_lt_rayExitTime hbdd (hV hv₀) ⟨t₀, ht₀, hmem₀⟩
        have hsub : ∀ s : ℝ, 0 < s → s < t₀ → rayEntryTime A v₀ ≤ s := by
          intro s hs hst₀
          have hseg : s • v₀ ∈ openSegment ℝ (0 : X) (t₀ • v₀) := by
            rw [openSegment_eq_image]
            refine ⟨s / t₀, ⟨div_pos hs ht₀, (div_lt_one ht₀).mpr hst₀⟩, ?_⟩
            dsimp only
            rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht₀.ne']
          have hs_int : s • v₀ ∈ interior A :=
            hconv.openSegment_self_interior_subset_interior hzero hmem₀ hseg
          rw [rayEntryTime_def]
          exact csInf_le (rayTimesSet_bddBelow A v₀) ⟨hs, hs_int⟩
        have hle_zero : rayEntryTime A v₀ ≤ 0 := by
          refine le_of_forall_pos_le_add fun δ hδ => ?_
          have hmin_pos : 0 < min δ (t₀ / 2) := lt_min hδ (by linarith)
          have hmin_lt : min δ (t₀ / 2) < t₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          exact le_trans (hsub _ hmin_pos hmin_lt) (by linarith [min_le_left δ (t₀ / 2)])
        linarith
    have hnhds_out : ∀ᶠ v in nhds v₀, (rayEntryTime A v₀ - ε) • v ∉ A :=
      (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds hnotmem₀)
    have hlt₀ := rayEntryTime_lt_rayExitTime hbdd (hV hv₀) (hmeet v₀ hv₀)
    filter_upwards [hcore, nhdsWithin_le_nhds hnhds_out, self_mem_nhdsWithin] with
      v hv hnotmem hvV
    have hlower : rayEntryTime A v₀ - ε < rayEntryTime A v := by
      by_contra! hle
      rcases lt_or_eq_of_le hlow with hpos | heq
      · have hmem_v : (rayEntryTime A v₀ - ε) • v ∈ A := by
          rw [ray_mem_iff_of_isClosed hclosed hconv hbdd (hV hvV) (hmeet v hvV) _ hpos]
          exact ⟨hle, by linarith [hv.2, hlt₀]⟩
        exact hnotmem hmem_v
      · have hnonneg_v := rayEntryTime_nonneg (hmeet v hvV)
        have hin_zero : rayEntryTime A v = 0 := by linarith
        have hmem_v : (rayEntryTime A v₀ - ε) • v ∈ A := by
          rw [← heq, zero_smul]
          have hcl : rayEntryTime A v • v ∈ closure (interior A) := by
            rw [Metric.mem_closure_iff]
            intro δ hδ
            have hne : { u : ℝ | 0 < u ∧ u • v ∈ interior A }.Nonempty := hmeet v hvV
            obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hne
              (lt_add_of_pos_right (rayEntryTime A v) hδ)
            have hle_s : rayEntryTime A v ≤ s := by
              rw [rayEntryTime_def]
              exact csInf_le (rayTimesSet_bddBelow A v) hs
            refine ⟨s • v, hs.2, ?_⟩
            rw [dist_comm, dist_eq_norm, ← sub_smul, norm_smul,
              Real.norm_of_nonneg (sub_nonneg.mpr hle_s),
              mem_sphere_zero_iff_norm.mp (hV hvV), mul_one]
            linarith
          have hmem_in : rayEntryTime A v • v ∈ A :=
            hclosed.closure_subset (closure_mono interior_subset hcl)
          rwa [hin_zero, zero_smul] at hmem_in
        exact hnotmem hmem_v
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hv.1]⟩

/-- Continuity of the ray exit time `rayExitTime A` on a set `V` of unit directions whose
positive rays meet `interior A` (second part of Lemma 3.4 in Ilyukhin, `arXiv:2606.27583`). -/
theorem continuousOn_rayExitTime {A : Set X} (hclosed : IsClosed A)
    (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    {V : Set X} (hV : V ⊆ Metric.sphere (0 : X) 1)
    (hmeet : ∀ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) :
    ContinuousOn (rayExitTime A) V := by
  intro v₀ hv₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hcore := eventually_rayEntryTime_lt_and_lt_rayExitTime hconv hbdd hV hmeet hv₀ hε
  have hlt₀ := rayEntryTime_lt_rayExitTime hbdd (hV hv₀) (hmeet v₀ hv₀)
  have hnonneg₀ := rayEntryTime_nonneg (hmeet v₀ hv₀)
  have ht_pos : 0 < rayExitTime A v₀ + ε := by linarith
  have hnotmem₀ : (rayExitTime A v₀ + ε) • v₀ ∉ A := by
    rw [ray_mem_iff_of_isClosed hclosed hconv hbdd (hV hv₀) (hmeet v₀ hv₀) _ ht_pos]
    intro h
    linarith [h.2]
  have hnhds_out : ∀ᶠ v in nhds v₀, (rayExitTime A v₀ + ε) • v ∉ A :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      (hclosed.isOpen_compl.mem_nhds hnotmem₀)
  filter_upwards [hcore, nhdsWithin_le_nhds hnhds_out, self_mem_nhdsWithin] with
    v hv hnotmem hvV
  have hupper : rayExitTime A v < rayExitTime A v₀ + ε := by
    by_contra! hle
    have hmem_v : (rayExitTime A v₀ + ε) • v ∈ A := by
      rw [ray_mem_iff_of_isClosed hclosed hconv hbdd (hV hvV) (hmeet v hvV) _ ht_pos]
      exact ⟨by linarith [hv.1], hle⟩
    exact hnotmem hmem_v
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hv.2], by linarith⟩

end Continuity

section BallTopological

variable {X : Type*} [NormedAddCommGroup X]

private lemma radius_pos_of_mem_iInter_ball {ι : Type*} {xA : ι → X} {r : ι → ℝ} {y : X}
    (hy : y ∈ ⋂ i, Metric.ball (xA i) (r i)) (i : ι) : 0 < r i := by
  have hi : y ∈ Metric.ball (xA i) (r i) := Set.mem_iInter.mp hy i
  exact lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hi)

private lemma isBounded_closure_iInter_ball {ι : Type*} [Nonempty ι] {xA : ι → X} {r : ι → ℝ} :
    Bornology.IsBounded (closure (⋂ i, Metric.ball (xA i) (r i))) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (Metric.isBounded_ball.subset (Set.iInter_subset _ i₀)).closure

end BallTopological

section BallIntersection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed space, the topological interior of a positive-radius closed ball is the
corresponding open ball. -/
theorem interior_closedBall_eq_ball (x : X) {r : ℝ} (hr : 0 < r) :
    interior (Metric.closedBall x r) = Metric.ball x r :=
  interior_closedBall x hr.ne'

/-- In a real normed space, the topological closure of a positive-radius open ball is the
corresponding closed ball. -/
theorem closure_ball_eq_closedBall (x : X) {r : ℝ} (hr : 0 < r) :
    closure (Metric.ball x r) = Metric.closedBall x r :=
  closure_ball x hr.ne'

private lemma interior_closure_iInter_ball {ι : Type*} [Finite ι] {xA : ι → X} {r : ι → ℝ}
    (hne : (⋂ i, Metric.ball (xA i) (r i)).Nonempty) :
    interior (closure (⋂ i, Metric.ball (xA i) (r i))) = ⋂ i, Metric.ball (xA i) (r i) := by
  have hopen : IsOpen (⋂ i, Metric.ball (xA i) (r i)) :=
    isOpen_iInter_of_finite fun _ => Metric.isOpen_ball
  have hconv : Convex ℝ (⋂ i, Metric.ball (xA i) (r i)) :=
    convex_iInter fun i => convex_ball (xA i) (r i)
  have hint_ne : (interior (⋂ i, Metric.ball (xA i) (r i))).Nonempty := by
    rwa [hopen.interior_eq]
  rw [hconv.interior_closure_eq_interior_of_nonempty_interior hint_ne, hopen.interior_eq]

private lemma convex_closure_iInter_ball {ι : Type*} {xA : ι → X} {r : ι → ℝ} :
    Convex ℝ (closure (⋂ i, Metric.ball (xA i) (r i))) :=
  (convex_iInter fun i => convex_ball (xA i) (r i)).closure

private lemma exists_mem_interior_closure_iInter_ball {ι : Type*} [Finite ι]
    {xA : ι → X} {r : ι → ℝ} {v : X}
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ interior (closure (⋂ i, Metric.ball (xA i) (r i))) := by
  obtain ⟨t₀, ht₀, hmem₀⟩ := hmeet
  refine ⟨t₀, ht₀, ?_⟩
  rwa [interior_closure_iInter_ball ⟨t₀ • v, hmem₀⟩]

private lemma ray_mem_interior_closure_iInter_ball_iff {ι : Type*} [Finite ι]
    {xA : ι → X} {r : ι → ℝ} {v : X}
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) (s : ℝ) :
    s • v ∈ interior (closure (⋂ i, Metric.ball (xA i) (r i))) ↔
      s • v ∈ ⋂ i, Metric.ball (xA i) (r i) := by
  obtain ⟨t₀, _, hmem₀⟩ := hmeet
  rw [interior_closure_iInter_ball ⟨t₀ • v, hmem₀⟩]

private lemma exists_mem_interior_closedBall_of_iInter {ι : Type*}
    {xA : ι → X} {r : ι → ℝ} {v : X}
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) (i : ι) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ interior (Metric.closedBall (xA i) (r i)) := by
  obtain ⟨t₀, ht₀, hmem₀⟩ := hmeet
  refine ⟨t₀, ht₀, ?_⟩
  rw [interior_closedBall_eq_ball (xA i) (radius_pos_of_mem_iInter_ball hmem₀ i)]
  exact Set.mem_iInter.mp hmem₀ i

private lemma rayEntryTime_closedBall_le_closure_iInter_ball {ι : Type*} [Finite ι]
    (xA : ι → X) (r : ι → ℝ) {v : X}
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) (i : ι) :
    rayEntryTime (Metric.closedBall (xA i) (r i)) v ≤
      rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v := by
  have ⟨t₀, _, hmem₀⟩ := hmeet
  rw [rayEntryTime_def, rayEntryTime_def]
  refine csInf_le_csInf (rayTimesSet_bddBelow _ v)
    (exists_mem_interior_closure_iInter_ball hmeet) fun s hs => ⟨hs.1, ?_⟩
  rw [interior_closedBall_eq_ball (xA i) (radius_pos_of_mem_iInter_ball hmem₀ i)]
  exact Set.mem_iInter.mp ((ray_mem_interior_closure_iInter_ball_iff hmeet s).mp hs.2) i

private lemma rayExitTime_closure_iInter_ball_le_closedBall {ι : Type*} [Finite ι]
    (xA : ι → X) (r : ι → ℝ) {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) (i : ι) :
    rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v ≤
      rayExitTime (Metric.closedBall (xA i) (r i)) v := by
  have ⟨t₀, _, hmem₀⟩ := hmeet
  rw [rayExitTime_def, rayExitTime_def]
  refine csSup_le_csSup (rayTimesSet_bddAbove Metric.isBounded_closedBall hv)
    (exists_mem_interior_closure_iInter_ball hmeet) fun s hs => ⟨hs.1, ?_⟩
  rw [interior_closedBall_eq_ball (xA i) (radius_pos_of_mem_iInter_ball hmem₀ i)]
  exact Set.mem_iInter.mp ((ray_mem_interior_closure_iInter_ball_iff hmeet s).mp hs.2) i

private lemma ray_mem_closedBall_zero_iff {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    {t : ℝ} (ht : 0 < t) (R : ℝ) :
    t • v ∈ Metric.closedBall (0 : X) R ↔ t ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
    mem_sphere_zero_iff_norm.mp hv, mul_one]

/-- For a finite nonempty intersection `A = ⋂ i, Metric.ball (xA i) (r i)` met by the positive ray
along `v`, the entry time into `closure A` equals the maximum of the entry times into the
individual closed balls `Metric.closedBall (xA i) (r i)`. -/
theorem rayEntryTime_closure_iInter_ball {ι : Type*} [Fintype ι] [Nonempty ι]
    (xA : ι → X) (r : ι → ℝ) {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) :
    rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => rayEntryTime (Metric.closedBall (xA i) (r i)) v) := by
  have ⟨_, _, hmem₀⟩ := hmeet
  have hmeet_cl := exists_mem_interior_closure_iInter_ball hmeet
  set M := Finset.univ.sup' Finset.univ_nonempty
    (fun i => rayEntryTime (Metric.closedBall (xA i) (r i)) v)
  have hM_le : M ≤ rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v :=
    Finset.sup'_le _ _ fun i _ => rayEntryTime_closedBall_le_closure_iInter_ball xA r hmeet i
  have hle_M : rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v ≤ M := by
    by_contra! hlt
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (rayEntryTime_nonneg (exists_mem_interior_closedBall_of_iInter hmeet i₀))
        (Finset.le_sup' (fun i => rayEntryTime (Metric.closedBall (xA i) (r i)) v)
          (Finset.mem_univ i₀))
    have hlt_cl := rayEntryTime_lt_rayExitTime isBounded_closure_iInter_ball hv hmeet_cl
    let s := (M + rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v) / 2
    have hs_eq : s = (M + rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v) / 2 := rfl
    have hs_pos : 0 < s := by linarith
    have hs_int : s • v ∈ interior (closure (⋂ i, Metric.ball (xA i) (r i))) := by
      rw [ray_mem_interior_closure_iInter_ball_iff hmeet s, Set.mem_iInter]
      intro i
      rw [← interior_closedBall_eq_ball (xA i) (radius_pos_of_mem_iInter_ball hmem₀ i),
        ray_interior_mem_iff (convex_closedBall _ _) Metric.isBounded_closedBall hv
          (exists_mem_interior_closedBall_of_iInter hmeet i) s hs_pos]
      have hi_le : rayEntryTime (Metric.closedBall (xA i) (r i)) v ≤ M :=
        Finset.le_sup' (fun j => rayEntryTime (Metric.closedBall (xA j) (r j)) v)
          (Finset.mem_univ i)
      have hcl_le := rayExitTime_closure_iInter_ball_le_closedBall xA r hv hmeet i
      exact ⟨by linarith, by linarith⟩
    have hcl_lt_s := ((ray_interior_mem_iff convex_closure_iInter_ball
      isBounded_closure_iInter_ball hv hmeet_cl s hs_pos).mp hs_int).1
    linarith
  exact le_antisymm hle_M hM_le

/-- For a finite nonempty intersection `A = ⋂ i, Metric.ball (xA i) (r i)` met by the positive ray
along `v`, the exit time from `closure A` equals the minimum of the exit times from the
individual closed balls `Metric.closedBall (xA i) (r i)`. -/
theorem rayExitTime_closure_iInter_ball {ι : Type*} [Fintype ι] [Nonempty ι]
    (xA : ι → X) (r : ι → ℝ) {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) :
    rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i => rayExitTime (Metric.closedBall (xA i) (r i)) v) := by
  have ⟨_, _, hmem₀⟩ := hmeet
  have hmeet_cl := exists_mem_interior_closure_iInter_ball hmeet
  set m := Finset.univ.inf' Finset.univ_nonempty
    (fun i => rayExitTime (Metric.closedBall (xA i) (r i)) v)
  have hle_m : rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v ≤ m :=
    Finset.le_inf' _ _ fun i _ => rayExitTime_closure_iInter_ball_le_closedBall xA r hv hmeet i
  have hm_le : m ≤ rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v := by
    by_contra! hlt
    have hlt_cl := rayEntryTime_lt_rayExitTime isBounded_closure_iInter_ball hv hmeet_cl
    have hnonneg_cl := rayEntryTime_nonneg hmeet_cl
    let s := (rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v + m) / 2
    have hs_eq : s = (rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v + m) / 2 := rfl
    have hs_pos : 0 < s := by linarith
    have hs_int : s • v ∈ interior (closure (⋂ i, Metric.ball (xA i) (r i))) := by
      rw [ray_mem_interior_closure_iInter_ball_iff hmeet s, Set.mem_iInter]
      intro i
      rw [← interior_closedBall_eq_ball (xA i) (radius_pos_of_mem_iInter_ball hmem₀ i),
        ray_interior_mem_iff (convex_closedBall _ _) Metric.isBounded_closedBall hv
          (exists_mem_interior_closedBall_of_iInter hmeet i) s hs_pos]
      have hle_i : m ≤ rayExitTime (Metric.closedBall (xA i) (r i)) v :=
        Finset.inf'_le (fun j => rayExitTime (Metric.closedBall (xA j) (r j)) v)
          (Finset.mem_univ i)
      have hi_le_cl := rayEntryTime_closedBall_le_closure_iInter_ball xA r hmeet i
      exact ⟨by linarith, by linarith⟩
    have hs_lt_cl := ((ray_interior_mem_iff convex_closure_iInter_ball
      isBounded_closure_iInter_ball hv hmeet_cl s hs_pos).mp hs_int).2
    linarith
  exact le_antisymm hle_m hm_le

/-- A positive ray along a unit vector `v` meeting `A = ⋂ i, Metric.ball (xA i) (r i)` exits
`Metric.closedBall 0 R` inside `A` if and only if `R < rayExitTime (closure A) v`. -/
theorem rayExitTime_gt_iff_exists_diff_closedBall {ι : Type*} [Finite ι] [Nonempty ι]
    (xA : ι → X) (r : ι → ℝ) {v : X} (hv : v ∈ Metric.sphere (0 : X) 1)
    (hmeet : ∃ t : ℝ, 0 < t ∧ t • v ∈ ⋂ i, Metric.ball (xA i) (r i)) (R : ℝ) :
    R < rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v ↔
      ∃ t : ℝ, 0 < t ∧ t • v ∈ (⋂ i, Metric.ball (xA i) (r i)) \ Metric.closedBall (0 : X) R := by
  have hmeet_cl := exists_mem_interior_closure_iInter_ball hmeet
  constructor
  · intro hR
    have hlt_cl := rayEntryTime_lt_rayExitTime isBounded_closure_iInter_ball hv hmeet_cl
    have hnonneg_cl := rayEntryTime_nonneg hmeet_cl
    let a := max R (rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v)
    let t := (a + rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v) / 2
    have ht_eq : t = (a + rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v) / 2 := rfl
    have ha_lt : a < rayExitTime (closure (⋂ i, Metric.ball (xA i) (r i))) v := max_lt hR hlt_cl
    have ht_pos : 0 < t := by
      have : 0 ≤ a := le_trans hnonneg_cl (le_max_right _ _)
      linarith
    have ht_mem_A : t • v ∈ ⋂ i, Metric.ball (xA i) (r i) := by
      rw [← ray_mem_interior_closure_iInter_ball_iff hmeet t,
        ray_interior_mem_iff convex_closure_iInter_ball
          isBounded_closure_iInter_ball hv hmeet_cl t ht_pos]
      have : rayEntryTime (closure (⋂ i, Metric.ball (xA i) (r i))) v ≤ a := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
    have ht_not_B : t • v ∉ Metric.closedBall (0 : X) R := by
      rw [ray_mem_closedBall_zero_iff hv ht_pos R, not_le]
      have : R ≤ a := le_max_left _ _
      linarith
    exact ⟨t, ht_pos, ht_mem_A, ht_not_B⟩
  · rintro ⟨t, ht_pos, ht_mem_A, ht_not_B⟩
    rw [ray_mem_closedBall_zero_iff hv ht_pos R, not_le] at ht_not_B
    have ht_int := (ray_mem_interior_closure_iInter_ball_iff hmeet t).mpr ht_mem_A
    have ht_lt := ((ray_interior_mem_iff convex_closure_iInter_ball
      isBounded_closure_iInter_ball hv hmeet_cl t ht_pos).mp ht_int).2
    exact ht_not_B.trans ht_lt

end BallIntersection

section CounterexampleAndWitness

/-- Counterexample showing that the literal hypothesis `C ∩ interior A ≠ ∅` in Lemma 3.4
(`main.tex:208-210` of `arXiv:2606.27583v1`) is insufficient for continuity on `V`: even in the
finite-dimensional normed space `ℝ × ℝ` (with the `ℓ∞` product norm), there exist a closed,
convex, bounded set `A` with nonempty interior and a set `V ⊆ Metric.sphere (0 : ℝ × ℝ) 1` whose
positive cone `{ x : ℝ × ℝ | ∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v = x }` is convex and meets
`interior A`, yet neither `rayEntryTime A` nor `rayExitTime A` (nor the closed-set ray
entry/exit times `sInf { t : ℝ | 0 < t ∧ t • v ∈ A }` and `sSup { t : ℝ | 0 < t ∧ t • v ∈ A }`)
is continuous on `V`. -/
theorem not_continuousOn_rayTimes_of_exists_mem_interior :
    ∃ (A : Set (ℝ × ℝ)) (V : Set (ℝ × ℝ)),
      IsClosed A ∧ Convex ℝ A ∧ Bornology.IsBounded A ∧ (interior A).Nonempty ∧
      V ⊆ Metric.sphere (0 : ℝ × ℝ) 1 ∧
      Convex ℝ { x : ℝ × ℝ | ∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v = x } ∧
      (∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) ∧
      ¬ ContinuousOn (rayEntryTime A) V ∧
      ¬ ContinuousOn (rayExitTime A) V ∧
      ¬ ContinuousOn (fun v : ℝ × ℝ ↦ sInf { t : ℝ | 0 < t ∧ t • v ∈ A }) V ∧
      ¬ ContinuousOn (fun v : ℝ × ℝ ↦ sSup { t : ℝ | 0 < t ∧ t • v ∈ A }) V := by
  let A : Set (ℝ × ℝ) := Metric.closedBall ((2, 0) : ℝ × ℝ) 1
  let V : Set (ℝ × ℝ) := { v ∈ Metric.sphere (0 : ℝ × ℝ) 1 | 0 < v.1 }
  refine ⟨A, V, Metric.isClosed_closedBall, convex_closedBall _ _, Metric.isBounded_closedBall,
    ?_, fun _ hv ↦ hv.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [interior_closedBall_eq_ball _ zero_lt_one]
    exact ⟨(2, 0), Metric.mem_ball_self zero_lt_one⟩
  · have hcone :
        { x : ℝ × ℝ | ∃ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v = x } = { x : ℝ × ℝ | 0 < x.1 } := by
      ext x
      constructor
      · rintro ⟨v, hv, t, ht, rfl⟩
        exact mul_pos ht hv.2
      · intro hx
        have hx_ne : x ≠ 0 := by
          intro h0
          rw [h0] at hx
          exact lt_irrefl (0 : ℝ) hx
        have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        refine ⟨‖x‖⁻¹ • x, ⟨?_, ?_⟩, ‖x‖, hnx_pos, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
            inv_mul_cancel₀ hnx_pos.ne']
        · exact mul_pos (inv_pos.mpr hnx_pos) hx
        · rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    rw [hcone]
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hx₂
    · have hb_nonneg : 0 ≤ b * x₂.1 := mul_nonneg hb (le_of_lt hx₂)
      have ha_pos' : 0 < a * x₁.1 := mul_pos ha_pos hx₁
      change 0 < a * x₁.1 + b * x₂.1
      linarith
  · refine ⟨(1, 0), ⟨?_, zero_lt_one⟩, 2, two_pos, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      norm_num
    · rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq]
      norm_num
  · have hv₀ : ((1 : ℝ), (1 : ℝ)) ∈ V := by
      refine ⟨?_, zero_lt_one⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      norm_num
    have hint_v₀ : { t : ℝ | 0 < t ∧ t • ((1 : ℝ), (1 : ℝ)) ∈ interior A } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ht
      rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, max_lt_iff, Real.dist_eq,
        Real.dist_eq, sub_zero, abs_lt, abs_lt] at ht
      linarith
    have h_entry_v₀ : rayEntryTime A ((1 : ℝ), (1 : ℝ)) = 0 := by
      rw [rayEntryTime_def, hint_v₀, Real.sInf_empty]
    intro hcont
    obtain ⟨η, hη, hη_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont ((1 : ℝ), (1 : ℝ)) hv₀) (1 / 2 : ℝ) (by norm_num)
    set δ : ℝ := min (η / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let v : ℝ × ℝ := (1, 1 - δ)
    have hv : v ∈ V := by
      refine ⟨?_, zero_lt_one⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_of_nonneg zero_le_one,
        Real.norm_of_nonneg (by linarith), max_eq_left (by linarith)]
    have hv_dist : dist v ((1 : ℝ), (1 : ℝ)) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hmax : max (0 : ℝ) |(1 - δ) - 1| = δ := by
        rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact max_eq_right hδ_pos.le
      rw [hmax]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist_entry := hη_sub hv hv_dist
    have hset_ne : { t : ℝ | 0 < t ∧ t • v ∈ interior A }.Nonempty := by
      refine ⟨1 + δ / 2, by linarith, ?_⟩
      rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_one, Real.dist_eq,
        Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
      have hprod_lt : (1 + δ / 2) * (1 - δ) < 1 := by
        nlinarith [sq_nonneg δ]
      have hprod_pos : 0 < (1 + δ / 2) * (1 - δ) := mul_pos (by linarith) (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hprod_lt⟩⟩
    have h_entry_ge : 1 ≤ rayEntryTime A v := by
      rw [rayEntryTime_def]
      refine le_csInf hset_ne fun t ht ↦ ?_
      have ht_mem := ht.2
      rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq,
        Prod.smul_fst, smul_eq_mul, mul_one, max_lt_iff, Real.dist_eq, abs_lt] at ht_mem
      linarith
    rw [h_entry_v₀, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hdist_entry
    linarith
  · have hv₀ : ((1 : ℝ), (1 : ℝ)) ∈ V := by
      refine ⟨?_, zero_lt_one⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      norm_num
    have hint_v₀ : { t : ℝ | 0 < t ∧ t • ((1 : ℝ), (1 : ℝ)) ∈ interior A } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ht
      rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, max_lt_iff, Real.dist_eq,
        Real.dist_eq, sub_zero, abs_lt, abs_lt] at ht
      linarith
    have h_exit_v₀ : rayExitTime A ((1 : ℝ), (1 : ℝ)) = 0 := by
      rw [rayExitTime_def, hint_v₀, Real.sSup_empty]
    intro hcont
    obtain ⟨η, hη, hη_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont ((1 : ℝ), (1 : ℝ)) hv₀) (1 / 2 : ℝ) (by norm_num)
    set δ : ℝ := min (η / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let v : ℝ × ℝ := (1, 1 - δ)
    have hv : v ∈ V := by
      refine ⟨?_, zero_lt_one⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_of_nonneg zero_le_one,
        Real.norm_of_nonneg (by linarith), max_eq_left (by linarith)]
    have hv_dist : dist v ((1 : ℝ), (1 : ℝ)) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hmax : max (0 : ℝ) |(1 - δ) - 1| = δ := by
        rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact max_eq_right hδ_pos.le
      rw [hmax]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist_exit := hη_sub hv hv_dist
    have ht_mem : 1 + δ / 2 ∈ { t : ℝ | 0 < t ∧ t • v ∈ interior A } := by
      refine ⟨by linarith, ?_⟩
      rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_one, Real.dist_eq,
        Real.dist_eq, sub_zero, max_lt_iff, abs_lt, abs_lt]
      have hprod_lt : (1 + δ / 2) * (1 - δ) < 1 := by
        nlinarith [sq_nonneg δ]
      have hprod_pos : 0 < (1 + δ / 2) * (1 - δ) := mul_pos (by linarith) (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hprod_lt⟩⟩
    have h_exit_ge : 1 + δ / 2 ≤ rayExitTime A v := by
      rw [rayExitTime_def]
      exact le_csSup (rayTimesSet_bddAbove Metric.isBounded_closedBall hv.1) ht_mem
    rw [h_exit_v₀, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hdist_exit
    linarith
  · have hv₀ : ((1 : ℝ), (1 : ℝ)) ∈ V := by
      refine ⟨?_, zero_lt_one⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      norm_num
    have hset_v₀ : { t : ℝ | 0 < t ∧ t • ((1 : ℝ), (1 : ℝ)) ∈ A } = {1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, A, Metric.mem_closedBall, Prod.dist_eq,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, max_le_iff, Real.dist_eq, sub_zero,
        abs_le]
      constructor
      · rintro ⟨_, ⟨h1, _⟩, ⟨_, h2⟩⟩
        linarith
      · rintro rfl
        norm_num
    have h_in_v₀ : sInf { t : ℝ | 0 < t ∧ t • ((1 : ℝ), (1 : ℝ)) ∈ A } = 1 := by
      rw [hset_v₀, csInf_singleton]
    intro hcont
    obtain ⟨η, hη, hη_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont ((1 : ℝ), (1 : ℝ)) hv₀) (1 / 2 : ℝ) (by norm_num)
    set δ : ℝ := min (η / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    let w : ℝ × ℝ := ((1 + δ)⁻¹, 1)
    have hw : w ∈ V := by
      refine ⟨?_, inv_pos.mpr (by linarith)⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), Real.norm_of_nonneg zero_le_one]
      have hle : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact max_eq_right hle
    have hw_dist : dist w ((1 : ℝ), (1 : ℝ)) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hsub : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by
        field_simp [show (1 + δ) ≠ 0 by linarith]
        ring
      rw [hsub, abs_neg, abs_of_pos (div_pos hδ_pos (by linarith)),
        max_eq_left (div_pos hδ_pos (by linarith)).le]
      have hdiv_le : δ / (1 + δ) ≤ δ := div_le_self hδ_pos.le (by linarith)
      exact lt_of_le_of_lt hdiv_le (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hdist_in := hη_sub hw hw_dist
    have hset_w : { t : ℝ | 0 < t ∧ t • w ∈ A } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ht
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        smul_eq_mul, mul_one, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_le, abs_le]
        at ht
      have h1 : 1 ≤ t * (1 + δ)⁻¹ := by linarith [ht.1.1]
      have h2 : 1 + δ ≤ t := by
        have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + δ)
        rw [one_mul, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one] at hmul
        exact hmul
      linarith [ht.2.2]
    rw [hset_w, Real.sInf_empty, h_in_v₀, Real.dist_eq] at hdist_in
    norm_num at hdist_in
  · have hv₀ : ((1 : ℝ), (1 : ℝ)) ∈ V := by
      refine ⟨?_, zero_lt_one⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def]
      norm_num
    have hset_v₀ : { t : ℝ | 0 < t ∧ t • ((1 : ℝ), (1 : ℝ)) ∈ A } = {1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, A, Metric.mem_closedBall, Prod.dist_eq,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, max_le_iff, Real.dist_eq, sub_zero,
        abs_le]
      constructor
      · rintro ⟨_, ⟨h1, _⟩, ⟨_, h2⟩⟩
        linarith
      · rintro rfl
        norm_num
    have h_out_v₀ : sSup { t : ℝ | 0 < t ∧ t • ((1 : ℝ), (1 : ℝ)) ∈ A } = 1 := by
      rw [hset_v₀, csSup_singleton]
    intro hcont
    obtain ⟨η, hη, hη_sub⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont ((1 : ℝ), (1 : ℝ)) hv₀) (1 / 2 : ℝ) (by norm_num)
    set δ : ℝ := min (η / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    let w : ℝ × ℝ := ((1 + δ)⁻¹, 1)
    have hw : w ∈ V := by
      refine ⟨?_, inv_pos.mpr (by linarith)⟩
      rw [mem_sphere_zero_iff_norm, Prod.norm_def,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), Real.norm_of_nonneg zero_le_one]
      have hle : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact max_eq_right hle
    have hw_dist : dist w ((1 : ℝ), (1 : ℝ)) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      have hsub : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by
        field_simp [show (1 + δ) ≠ 0 by linarith]
        ring
      rw [hsub, abs_neg, abs_of_pos (div_pos hδ_pos (by linarith)),
        max_eq_left (div_pos hδ_pos (by linarith)).le]
      have hdiv_le : δ / (1 + δ) ≤ δ := div_le_self hδ_pos.le (by linarith)
      exact lt_of_le_of_lt hdiv_le (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hdist_out := hη_sub hw hw_dist
    have hset_w : { t : ℝ | 0 < t ∧ t • w ∈ A } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ ht
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        smul_eq_mul, mul_one, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_le, abs_le]
        at ht
      have h1 : 1 ≤ t * (1 + δ)⁻¹ := by linarith [ht.1.1]
      have h2 : 1 + δ ≤ t := by
        have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + δ)
        rw [one_mul, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one] at hmul
        exact hmul
      linarith [ht.2.2]
    rw [hset_w, Real.sSup_empty, h_out_v₀, Real.dist_eq] at hdist_out
    norm_num at hdist_out

/-- Non-vacuity witness for Lemma 3.4 (`continuousOn_rayEntryTime` and
`continuousOn_rayExitTime`) on `ℝ × ℝ`. -/
theorem continuousOn_rayTimes_nonempty_witness :
    ∃ (A : Set (ℝ × ℝ)) (V : Set (ℝ × ℝ)),
      V.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ Bornology.IsBounded A ∧
      V ⊆ Metric.sphere (0 : ℝ × ℝ) 1 ∧
      (∀ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A) ∧
      ContinuousOn (rayEntryTime A) V ∧
      ContinuousOn (rayExitTime A) V := by
  let A : Set (ℝ × ℝ) := Metric.closedBall ((2, 0) : ℝ × ℝ) 1
  let V : Set (ℝ × ℝ) := { v ∈ Metric.sphere (0 : ℝ × ℝ) 1 | |v.2| < v.1 / 2 }
  have hV_sph : V ⊆ Metric.sphere (0 : ℝ × ℝ) 1 := fun _ hv ↦ hv.1
  have hmeet : ∀ v ∈ V, ∃ t : ℝ, 0 < t ∧ t • v ∈ interior A := by
    rintro v ⟨hv_sph, hv_ang⟩
    have hv_norm : max |v.1| |v.2| = 1 := by
      simpa [mem_sphere_zero_iff_norm, Prod.norm_def] using hv_sph
    have hv1_pos : 0 < v.1 := by
      have h0 : 0 ≤ |v.2| := abs_nonneg _
      linarith
    have hv1_eq : v.1 = 1 := by
      have hle1 : v.1 ≤ 1 := by
        have := le_max_left |v.1| |v.2|
        rw [hv_norm, abs_of_pos hv1_pos] at this
        exact this
      have h2 : |v.2| < 1 := by linarith
      have hmax : max |v.1| |v.2| = |v.1| := by
        by_contra hne
        have hlt : |v.1| < |v.2| := lt_of_not_ge fun hge ↦ hne (max_eq_left hge)
        rw [max_eq_right hlt.le] at hv_norm
        linarith
      rw [hmax, abs_of_pos hv1_pos] at hv_norm
      exact hv_norm
    refine ⟨2, two_pos, ?_⟩
    rw [interior_closedBall_eq_ball _ zero_lt_one, Metric.mem_ball, Prod.dist_eq,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, hv1_eq]
    rw [hv1_eq] at hv_ang
    rw [Real.dist_eq, Real.dist_eq, max_lt_iff, sub_zero]
    constructor
    · norm_num
    · rw [abs_mul, abs_of_pos two_pos]
      linarith
  refine ⟨A, V, ⟨(1, 0), ?_, by norm_num⟩, Metric.isClosed_closedBall, convex_closedBall _ _,
    Metric.isBounded_closedBall, hV_sph, hmeet,
    continuousOn_rayEntryTime Metric.isClosed_closedBall (convex_closedBall _ _)
      Metric.isBounded_closedBall hV_sph hmeet,
    continuousOn_rayExitTime Metric.isClosed_closedBall (convex_closedBall _ _)
      Metric.isBounded_closedBall hV_sph hmeet⟩
  rw [mem_sphere_zero_iff_norm, Prod.norm_def]
  norm_num

end CounterexampleAndWitness

end Papers.arxiv_2606_27583
