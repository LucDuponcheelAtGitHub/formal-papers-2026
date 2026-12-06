module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Leproult, Maria Eulália Vares,
   "Critical oriented percolation enhanced along random supercritical horizontal lines",
   arXiv:2610.18312, https://arxiv.org/abs/2610.18312. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.OrientedPercolation.Pillars
public import Papers.arxiv_2610_18312.EdgeSpeeds
public import Papers.arxiv_2610_18312.RenormLattice

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Supercritical Tilted Box Crossings, Critical Bad-Time Crossings, and Ladder Cost Bounds

Annealed supercritical tilted box-crossing estimates, quenched critical box-crossing lower bounds
across runs of bad lines, and Harris–FKG corridor ladder-climbing probability bounds on the rotated
even space-time lattice $\widetilde{\mathbb{Z}}^2_+$:

1. **Geometric box-crossing criteria, symmetries, and renormalization event regularity**:
   - Height-slice vertical crossing criteria `mem_vertCrossEvent_of_isOpenPathInOn` and nested
     height-preserving monotonicity `vertCrossEvent_mono_of_same_heights`;
   - Monotonicity (`IsUpperSet`), cylinder measurability (`MeasurableSet`), and horizontal shift
     invariance for `doubleTransportEvent`, `ladderEvent`, `renormVertexOpen`, and
     `renormEdgeOpen`, proved in Lean with standard axioms.
2. **Exponential upper-tail bound and supercritical tilted box crossing**:
   - Uniform exponential upper-tail bound `exists_maxReachInt_upper_tail_exp` for reachable maxima
     $\max \zeta_{k, m}(H_k^b) - b$ above speed $\alpha(\delta)$, proved in Lean with standard
     axioms via space-time shift stationarity, block subadditivity, and i.i.d. Chernoff bounds;
   - Uniform-in-position supercritical tilted box-crossing theorem
     `exists_tilted_box_vertCrossEvent_gt_uniform`, origin specialization
     `exists_tilted_box_vertCrossEvent_gt_origin`, and double-transport specialization
     `exists_doubleTransportEvent_gt`, proved in Lean with standard axioms.
3. **Crossing bad times and corridor ladder cost bounds**:
   - Homogeneous critical oriented box-crossing theorem `exists_crit_box_crossing` (from
     `ProbabilityTheory.duminilCopin_tassion_teixeira_critical_box_crossing`) and quenched lower
     bound `exists_quenched_box_crossing_ge` uniform in $\xi$ and $z \in \mathbb{R} \times
     [0, \infty)$;
   - Corridor ladder-climbing lower bounds `quenchedMeasure_real_ladderEvent_ge`,
     `quenchedMeasure_real_ladderEvent_odd_ge`, `quenchedMeasure_real_renormVertexOpen_ge` (proved
     in Lean with standard axioms from critical box-crossing inputs via monotone domination and
     iterated Harris–FKG), together with the standalone consequence
     `exists_quenched_ladderEvent_ge`.

## Main declarations

- `Papers.arxiv_2610_18312.mem_vertCrossEvent_of_isOpenPathInOn`,
  `Papers.arxiv_2610_18312.vertCrossEvent_mono_of_same_heights`,
  `Papers.arxiv_2610_18312.isUpperSet_doubleTransportEvent`,
  `Papers.arxiv_2610_18312.measurableSet_doubleTransportEvent`,
  `Papers.arxiv_2610_18312.quenchedMeasure_real_doubleTransportEvent_horizShift`,
  `Papers.arxiv_2610_18312.isUpperSet_ladderEvent`,
  `Papers.arxiv_2610_18312.measurableSet_ladderEvent`,
  `Papers.arxiv_2610_18312.isUpperSet_renormVertexOpen`,
  `Papers.arxiv_2610_18312.measurableSet_renormVertexOpen`,
  `Papers.arxiv_2610_18312.isUpperSet_renormEdgeOpen`,
  `Papers.arxiv_2610_18312.measurableSet_renormEdgeOpen`.
- `Papers.arxiv_2610_18312.exists_maxReachInt_upper_tail_exp`,
  `Papers.arxiv_2610_18312.exists_crit_maxReachInt_upper_tail_exp`,
  `Papers.arxiv_2610_18312.exists_tilted_box_vertCrossEvent_gt_uniform`,
  `Papers.arxiv_2610_18312.exists_tilted_box_vertCrossEvent_gt_origin`,
  `Papers.arxiv_2610_18312.exists_crit_tilted_box_vertCrossEvent_gt_uniform`,
  `Papers.arxiv_2610_18312.exists_doubleTransportEvent_gt`.
- `Papers.arxiv_2610_18312.exists_crit_box_crossing`,
  `Papers.arxiv_2610_18312.exists_crit_box_crossing_origin`,
  `Papers.arxiv_2610_18312.bernoulliHomMeasure_crit_real_le_quenchedMeasure_real`,
  `Papers.arxiv_2610_18312.exists_quenched_box_crossing_ge`,
  `Papers.arxiv_2610_18312.exists_quenched_box_crossing_ge_origin`.
- `Papers.arxiv_2610_18312.quenchedMeasure_real_ladderEvent_ge`,
  `Papers.arxiv_2610_18312.quenchedMeasure_real_ladderEvent_odd_ge`,
  `Papers.arxiv_2610_18312.quenchedMeasure_real_renormVertexOpen_ge`,
  `Papers.arxiv_2610_18312.exists_quenched_ladderEvent_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.18312`):
- `\label{sec:geometry}` (lines 551–598): `mem_vertCrossEvent_of_isOpenPathInOn`,
  `vertCrossEvent_mono_of_same_heights`, `isUpperSet_doubleTransportEvent`,
  `measurableSet_doubleTransportEvent`, `quenchedMeasure_real_doubleTransportEvent_horizShift`,
  `isUpperSet_ladderEvent`, `measurableSet_ladderEvent`, `isUpperSet_renormVertexOpen`,
  `measurableSet_renormVertexOpen`, `isUpperSet_renormEdgeOpen`, `measurableSet_renormEdgeOpen`.
- `\label{sec:boxes}`, `\label{lem:tail}`, `\label{eq:tailk}` (lines 634–697):
  `exists_maxReachInt_upper_tail_exp`, `exists_crit_maxReachInt_upper_tail_exp`.
- `\label{prop:boxsuper}` (lines 612–630, 699–742) and transport box specialization (lines
  1757–1764): `exists_tilted_box_vertCrossEvent_gt_uniform`,
  `exists_tilted_box_vertCrossEvent_gt_origin`,
  `exists_crit_tilted_box_vertCrossEvent_gt_uniform`, `exists_doubleTransportEvent_gt`.
- `\label{sec:badtimes}`, `\label{thm:DuminilCopinTassionTeixeira2018}`,
  `\label{cor:DuminilCopinTassionTeixeira2018quenched}` (lines 745–805):
  `exists_crit_box_crossing`, `exists_crit_box_crossing_origin`,
  `bernoulliHomMeasure_crit_real_le_quenchedMeasure_real`, `exists_quenched_box_crossing_ge`,
  `exists_quenched_box_crossing_ge_origin`.
- `\label{lem:laddercost}`, `\label{eq:ladcost}` (lines 1631–1680):
  `quenchedMeasure_real_ladderEvent_ge`, `quenchedMeasure_real_ladderEvent_odd_ge`,
  `quenchedMeasure_real_renormVertexOpen_ge`, `exists_quenched_ladderEvent_ge`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18312

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

/-! ### Section 1: Geometric Box-Crossing Criteria, Symmetries, and Event Regularity -/

section BoxGeometryAndRegularity

/-- Any height-parameterized open path `IsOpenPathInOn η R h₀ h₁ γ` inside a region $R$ whose
heights all lie in $[h_0, h_1]$ witnesses `η ∈ vertCrossEvent R`. -/
theorem mem_vertCrossEvent_of_isOpenPathInOn {η : EvenLatticeSite → Bool}
    {R : Set EvenLatticeSite} {h₀ h₁ : ℕ} {γ : ℕ → ℤ}
    (hR : ∀ w ∈ R, h₀ ≤ w.1.2 ∧ w.1.2 ≤ h₁) (hγ : IsOpenPathInOn η R h₀ h₁ γ) :
    η ∈ vertCrossEvent R := by
  have hh : h₀ ≤ h₁ := hγ.1.1
  have hev₀ : Even (γ h₀ + (h₀ : ℤ)) := hγ.1.2.1 h₀ ⟨le_rfl, hh⟩
  have hev₁ : Even (γ h₁ + (h₁ : ℤ)) := hγ.1.2.1 h₁ ⟨hh, le_rfl⟩
  exact mem_vertCrossEvent_iff.mpr
    ⟨⟨(γ h₀, h₀), hev₀⟩, ⟨hγ.2 h₀ ⟨le_rfl, hh⟩ hev₀, fun w hw ↦ (hR w hw).1⟩,
      ⟨(γ h₁, h₁), hev₁⟩, ⟨hγ.2 h₁ ⟨hh, le_rfl⟩ hev₁, fun w hw ↦ (hR w hw).2⟩,
      hasOrientedSitePathIn_iff_exists_isOpenPathInOn.mpr ⟨γ, hγ, rfl, rfl⟩⟩

/-- Vertical crossing monotonicity between nested regions $R_1 \subseteq R_2$ when $R_1$ attains
both extreme heights $h_0$ and $h_1$ bounding $R_2$. -/
theorem vertCrossEvent_mono_of_same_heights {R₁ R₂ : Set EvenLatticeSite} {h₀ h₁ : ℕ}
    (hsub : R₁ ⊆ R₂) (hw₀ : ∃ w ∈ R₁, w.1.2 = h₀) (hw₁ : ∃ w ∈ R₁, w.1.2 = h₁)
    (hR₂ : ∀ w ∈ R₂, h₀ ≤ w.1.2 ∧ w.1.2 ≤ h₁) :
    vertCrossEvent R₁ ⊆ vertCrossEvent R₂ := by
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hw₀
  obtain ⟨w₁, hw₁_mem, hw₁_eq⟩ := hw₁
  intro η hη
  rw [mem_vertCrossEvent_iff] at hη ⊢
  obtain ⟨a, ⟨ha_mem, ha_min⟩, c, ⟨hc_mem, hc_max⟩, hp⟩ := hη
  have ha_eq : a.1.2 = h₀ :=
    le_antisymm ((ha_min w₀ hw₀_mem).trans_eq hw₀_eq) (hR₂ a (hsub ha_mem)).1
  have hc_eq : c.1.2 = h₁ :=
    le_antisymm (hR₂ c (hsub hc_mem)).2 (hw₁_eq.symm.trans_le (hc_max w₁ hw₁_mem))
  exact ⟨a, ⟨hsub ha_mem, fun w hw ↦ ha_eq ▸ (hR₂ w hw).1⟩,
    c, ⟨hsub hc_mem, fun w hw ↦ hc_eq ▸ (hR₂ w hw).2⟩, hp.mono_set hsub⟩

private lemma hasOrientedSitePathIn_image_iff {f : EvenLatticeSite → EvenLatticeSite}
    (hf : Function.Injective f) (hstep : ∀ z w, EvenOrientedStep (f z) (f w) ↔ EvenOrientedStep z w)
    (η : EvenLatticeSite → Bool) (R : Set EvenLatticeSite) {a c : EvenLatticeSite} :
    HasOrientedSitePathIn η (f '' R) (f a) (f c) ↔ HasOrientedSitePathIn (η ∘ f) R a c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · generalize hfa : f a = fa, hfc : f c = fc at h
    induction h generalizing a c with
    | refl hz =>
      obtain ⟨r, hrR, hfr⟩ := hz
      rw [← hf (hfa.trans hfc.symm), ← hf (hfr.trans hfa.symm)]
      exact .refl hrR
    | @step _ _ _ hz hs hu hr ih =>
      obtain ⟨r, hrR, hfr⟩ := hz
      obtain ⟨u₀, _, rfl⟩ := hr.start_mem
      rw [← hfr] at hs
      rw [← hf (hfr.trans hfa.symm)]
      exact .step hrR ((hstep r u₀).mp hs) hu (ih rfl hfc)
  · induction h with
    | refl hz => exact .refl ⟨_, hz, rfl⟩
    | step hz hs hu _ ih => exact .step ⟨_, hz, rfl⟩ ((hstep _ _).mpr hs) hu ih

private lemma preimage_comp_boxCrossEvent_image {f : EvenLatticeSite → EvenLatticeSite}
    (hf : Function.Injective f) (hstep : ∀ z w, EvenOrientedStep (f z) (f w) ↔ EvenOrientedStep z w)
    (A B C : Set EvenLatticeSite) :
    (fun η : EvenLatticeSite → Bool ↦ η ∘ f) ⁻¹' boxCrossEvent A B C =
      boxCrossEvent (f '' A) (f '' B) (f '' C) := by
  ext η
  simp only [Set.mem_preimage, mem_boxCrossEvent_iff, Set.mem_image]
  exact ⟨fun ⟨a, ha, c, hc, hp⟩ ↦ ⟨f a, ⟨a, ha, rfl⟩, f c, ⟨c, hc, rfl⟩,
      (hasOrientedSitePathIn_image_iff hf hstep η B).mpr hp⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, hp⟩ ↦
      ⟨a, ha, c, hc, (hasOrientedSitePathIn_image_iff hf hstep η B).mp hp⟩⟩

private lemma preimage_reflectEvenSite_vertCrossEvent (R : Set EvenLatticeSite) :
    (fun η : EvenLatticeSite → Bool ↦ η ∘ reflectEvenSite) ⁻¹' vertCrossEvent R =
      vertCrossEvent (reflectEvenSite '' R) := by
  rw [vertCrossEvent_def, vertCrossEvent_def,
    preimage_comp_boxCrossEvent_image reflectEvenSite_involutive.injective
      (fun _ _ ↦ evenOrientedStep_reflectEvenSite_iff),
    image_reflectEvenSite_bottomBoundary, image_reflectEvenSite_topBoundary]

private lemma preimage_shiftEvenSite_vertCrossEvent (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ)))
    (R : Set EvenLatticeSite) :
    (fun η : EvenLatticeSite → Bool ↦ η ∘ shiftEvenSite b m hb) ⁻¹' vertCrossEvent R =
      vertCrossEvent (shiftEvenSite b m hb '' R) := by
  have hbot : shiftEvenSite b m hb '' bottomBoundary R =
      bottomBoundary (shiftEvenSite b m hb '' R) := by
    ext w; simp only [Set.mem_image, mem_bottomBoundary_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨huR, hmin⟩, rfl⟩
      exact ⟨⟨u, huR, rfl⟩, by rintro _ ⟨u', hu'R, rfl⟩; simp [hmin u' hu'R]⟩
    · rintro ⟨⟨u, huR, rfl⟩, hmin⟩
      exact ⟨u, ⟨huR, fun u' hu'R ↦
        by simpa using hmin (shiftEvenSite b m hb u') ⟨u', hu'R, rfl⟩⟩, rfl⟩
  have htop : shiftEvenSite b m hb '' topBoundary R =
      topBoundary (shiftEvenSite b m hb '' R) := by
    ext w; simp only [Set.mem_image, mem_topBoundary_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨huR, hmax⟩, rfl⟩
      exact ⟨⟨u, huR, rfl⟩, by rintro _ ⟨u', hu'R, rfl⟩; simp [hmax u' hu'R]⟩
    · rintro ⟨⟨u, huR, rfl⟩, hmax⟩
      exact ⟨u, ⟨huR, fun u' hu'R ↦
        by simpa using hmax (shiftEvenSite b m hb u') ⟨u', hu'R, rfl⟩⟩, rfl⟩
  rw [vertCrossEvent_def, vertCrossEvent_def,
    preimage_comp_boxCrossEvent_image (shiftEvenSite_injective b m hb)
      (fun _ _ ↦ evenOrientedStep_shiftEvenSite_iff b m hb), hbot, htop]

/-- `doubleTransportEvent β L z` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_doubleTransportEvent (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    IsUpperSet (doubleTransportEvent β L z) := by
  rw [doubleTransportEvent_def]
  exact (isUpperSet_vertCrossEvent _).inter (isUpperSet_vertCrossEvent _)

/-- Cylinder measurability of `doubleTransportEvent β L z`. -/
theorem measurableSet_doubleTransportEvent (β : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    MeasurableSet (doubleTransportEvent β L z) := by
  rw [doubleTransportEvent_def, transportBoxPos_def, transportBoxNeg_def]
  exact (measurableSet_vertCrossEvent_parallelogramBox _ _ _).inter
    (measurableSet_vertCrossEvent_parallelogramBox _ _ _)

/-- Horizontal shift invariance of `(quenchedMeasure pG pB ξ).real (doubleTransportEvent β L z)`
for any even spatial shift $b \in \mathbb{Z}$ when $0 \le z_2$. -/
theorem quenchedMeasure_real_doubleTransportEvent_horizShift (pG pB : unitInterval)
    (ξ : EnvConfig) (β : ℝ) (L : ℕ) {z : ℝ × ℝ} (hz : 0 ≤ z.2) {b : ℤ} (hb : Even b) :
    (quenchedMeasure pG pB ξ).real (doubleTransportEvent β L (z.1 + (b : ℝ), z.2)) =
      (quenchedMeasure pG pB ξ).real (doubleTransportEvent β L z) := by
  have hb0 : Even (b + ((0 : ℕ) : ℤ)) := by simpa using hb
  let sh : EvenLatticeSite → EvenLatticeSite := shiftEvenSite b 0 hb0
  have hm_sh : Measurable (fun η : EvenLatticeSite → Bool ↦ η ∘ sh) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (sh u)
  have hpos_img : sh '' transportBoxPos β L z = transportBoxPos β L (z.1 + (b : ℝ), z.2) := by
    rw [transportBoxPos_def, transportBoxPos_def]
    have himg := image_shiftEvenSite_parallelogramBox b 0 hb0
      (z := (z.1 - 5 * β, z.2)) hz (2 * β, 0)
      (v := (18 * β, ((18 * L : ℕ) : ℝ))) (Nat.cast_nonneg _)
    convert himg using 2
    exact Prod.ext (by simp; ring) (by simp)
  have hneg_img : sh '' transportBoxNeg β L z = transportBoxNeg β L (z.1 + (b : ℝ), z.2) := by
    rw [transportBoxNeg_def, transportBoxNeg_def]
    have himg := image_shiftEvenSite_parallelogramBox b 0 hb0
      (z := (z.1 + 3 * β, z.2)) hz (2 * β, 0)
      (v := (-(18 * β), ((18 * L : ℕ) : ℝ))) (Nat.cast_nonneg _)
    convert himg using 2
    exact Prod.ext (by simp; ring) (by simp)
  have hpre : (fun η : EvenLatticeSite → Bool ↦ η ∘ sh) ⁻¹' doubleTransportEvent β L z =
      doubleTransportEvent β L (z.1 + (b : ℝ), z.2) := by
    rw [doubleTransportEvent_def, doubleTransportEvent_def, Set.preimage_inter,
      preimage_shiftEvenSite_vertCrossEvent, preimage_shiftEvenSite_vertCrossEvent,
      hpos_img, hneg_img]
  rw [← hpre, ← map_measureReal_apply hm_sh (measurableSet_doubleTransportEvent β L z)]
  have hmap := map_horizShift_quenchedMeasure pG pB ξ b hb
  simpa [sh] using congrArg (fun μ : Measure (EvenLatticeSite → Bool) ↦
    μ.real (doubleTransportEvent β L z)) hmap

/-- `ladderEvent L w k z` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_ladderEvent (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) :
    IsUpperSet (ladderEvent L w k z) := by
  rw [ladderEvent_def]
  refine (isUpperSet_iInter₂ fun j _ ↦ isUpperSet_vertCrossEvent _).inter
    (isUpperSet_iInter₂ fun j _ ↦ ?_)
  split_ifs
  · exact isUpperSet_rightCrossEvent _
  · exact isUpperSet_leftCrossEvent _

/-- Cylinder measurability of `ladderEvent L w k z`. -/
theorem measurableSet_ladderEvent (L : ℕ) (w : ℤ) (k : ℕ) (z : ℝ × ℝ) :
    MeasurableSet (ladderEvent L w k z) := by
  rw [ladderEvent_def]
  refine (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ ?_)
  · rw [ladderRail_def]; exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
  · split_ifs
    · rw [ladderRung_def]; exact measurableSet_rightCrossEvent_parallelogramBox _ _ _
    · rw [ladderRung_def]; exact measurableSet_leftCrossEvent_parallelogramBox _ _ _

/-- `renormVertexOpen β L w X v` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_renormVertexOpen (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    IsUpperSet (renormVertexOpen β L w X v) := by
  rw [renormVertexOpen_def]; split_ifs
  · exact isUpperSet_univ
  · exact isUpperSet_ladderEvent L w _ _

/-- Cylinder measurability of `renormVertexOpen β L w X v`. -/
theorem measurableSet_renormVertexOpen (β : ℝ) (L : ℕ) (w : ℤ) (X : ℕ → Bool)
    (v : EvenLatticeSite) :
    MeasurableSet (renormVertexOpen β L w X v) := by
  rw [renormVertexOpen_def]; split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_ladderEvent L w _ _

/-- `renormEdgeOpen β L X v d` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_renormEdgeOpen (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite)
    (d : Bool) :
    IsUpperSet (renormEdgeOpen β L X v d) := by
  rw [renormEdgeOpen_def]
  exact (isUpperSet_vertCrossEvent _).inter (isUpperSet_vertCrossEvent _)

/-- Cylinder measurability of `renormEdgeOpen β L X v d`. -/
theorem measurableSet_renormEdgeOpen (β : ℝ) (L : ℕ) (X : ℕ → Bool) (v : EvenLatticeSite)
    (d : Bool) :
    MeasurableSet (renormEdgeOpen β L X v d) := by
  rw [renormEdgeOpen_def]
  refine MeasurableSet.inter ?_ ?_
  · cases d
    · rw [vertexTransportBox_def, transportBox_false, transportBoxNeg_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
    · rw [vertexTransportBox_def, transportBox_true, transportBoxPos_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
  · cases d
    · rw [Bool.not_false, vertexTruncTransportBox_def, truncTransportBox_true,
        truncTransportBoxPos_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
    · rw [Bool.not_true, vertexTruncTransportBox_def, truncTransportBox_false,
        truncTransportBoxNeg_def]
      exact measurableSet_vertCrossEvent_parallelogramBox _ _ _

end BoxGeometryAndRegularity

/-! ### Section 2: Exponential Upper Tail of Reachable Maxima -/

section UpperTailBound

private lemma exp_sub_one_bounds (x : ℝ) :
    x ≤ Real.exp x - 1 ∧ Real.exp x - 1 ≤ x * Real.exp x := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma abs_div_exp_sub_one_le {t z B : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hz : z ≤ B) (hB : 0 ≤ B) :
    |(Real.exp (t * z) - 1) / t| ≤ Real.exp B * |z| := by
  have htz_le : t * z ≤ B := by
    rcases le_or_gt z 0 with hz0 | hz0
    · exact (mul_nonpos_of_nonneg_of_nonpos ht0.le hz0).trans hB
    · nlinarith
  obtain ⟨hlo, hhi⟩ := exp_sub_one_bounds (t * z)
  have hdiv_lo : z ≤ (Real.exp (t * z) - 1) / t := (le_div_iff₀ ht0).mpr (by linarith)
  have hdiv_hi : (Real.exp (t * z) - 1) / t ≤ z * Real.exp (t * z) :=
    (div_le_iff₀ ht0).mpr (by linarith)
  have hexp_ge_one : 1 ≤ Real.exp B := Real.one_le_exp hB
  have hexp_le : Real.exp (t * z) ≤ Real.exp B := Real.exp_le_exp.mpr htz_le
  rw [abs_le]
  refine ⟨by nlinarith [neg_abs_le z, abs_nonneg z], ?_⟩
  rcases le_or_gt z 0 with hz0 | hz0
  · have hprod_nonpos : z * Real.exp (t * z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hz0 (Real.exp_pos _).le
    nlinarith [abs_nonneg z, Real.exp_pos B]
  · rw [abs_of_pos hz0]; nlinarith

private lemma exists_mgf_lt_one_of_bddAbove_neg_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    {B : ℝ} (hB : 0 ≤ B) (hZ_bdd : ∀ ω, Z ω ≤ B) (hmean : ∫ ω, Z ω ∂μ < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∫ ω, Real.exp (lam * Z ω) ∂μ < 1 := by
  let lamSeq : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
  have hlam_pos : ∀ r, 0 < lamSeq r := fun r ↦ by dsimp [lamSeq]; positivity
  have hlam_le : ∀ r, lamSeq r ≤ 1 := fun r ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
  have hlam_tend : Tendsto lamSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → Ω → ℝ := fun r ω ↦ (Real.exp (lamSeq r * Z ω) - 1) / lamSeq r
  have hg_meas : ∀ r, AEStronglyMeasurable (g r) μ := fun r ↦
    (((Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).sub
      measurable_const).div_const _).aestronglyMeasurable
  have hg_bound : ∀ r, ∀ᵐ ω ∂μ, ‖g r ω‖ ≤ Real.exp B * |Z ω| := fun r ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_div_exp_sub_one_le (hlam_pos r) (hlam_le r) (hZ_bdd ω) hB
  have hg_pt : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ g r ω) atTop (𝓝 (Z ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hup_tend : Tendsto (fun r ↦ Z ω * Real.exp (lamSeq r * Z ω)) atTop (𝓝 (Z ω)) := by
      have h := (tendsto_const_nhds (x := Z ω)).mul
        (Real.continuous_exp.continuousAt.tendsto.comp (hlam_tend.mul_const (Z ω)))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_tend
      (fun r ↦ (le_div_iff₀ (hlam_pos r)).mpr
        (by linarith [(exp_sub_one_bounds (lamSeq r * Z ω)).1]))
      (fun r ↦ (div_le_iff₀ (hlam_pos r)).mpr
        (by linarith [(exp_sub_one_bounds (lamSeq r * Z ω)).2]))
  have hint_tend := tendsto_integral_of_dominated_convergence _ hg_meas
    (hZ_int.norm.const_mul (Real.exp B)) hg_bound hg_pt
  obtain ⟨r, hr⟩ := (hint_tend.eventually (gt_mem_nhds hmean)).exists
  have hexp_int : Integrable (fun ω ↦ Real.exp (lamSeq r * Z ω)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
      (Real.exp B) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt (Z ω) 0 with hz0 | hz0
    · exact (mul_nonpos_of_nonneg_of_nonpos (hlam_pos r).le hz0).trans hB
    · nlinarith [hlam_le r, hZ_bdd ω]
  have hident : ∫ ω, g r ω ∂μ = ((∫ ω, Real.exp (lamSeq r * Z ω) ∂μ) - 1) / lamSeq r := by
    dsimp [g]
    rw [integral_div, integral_sub hexp_int (integrable_const 1), integral_const,
      probReal_univ, one_smul]
  rw [hident, div_lt_iff₀ (hlam_pos r), zero_mul] at hr
  exact ⟨lamSeq r, hlam_pos r, by linarith⟩

private lemma ae_rightEdgeInt_mul_le_sum_blocks {pG pB : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (δ : unitInterval) (M : ℕ) :
    ∀ l : ℕ, ∀ᵐ ω ∂couplingMeasure δ,
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) (l * M) : ℝ) ≤
        ∑ i ∈ Finset.range l, edgeIncrementArray pG pB (i * M) ((i + 1) * M) ω
  | 0 => Eventually.of_forall fun _ ↦ by simp
  | l + 1 => by
    filter_upwards [ae_rightEdgeInt_mul_le_sum_blocks hpB hle δ M l,
      ae_edgeIncrementArray_subadditive hpB hle δ
        (Nat.mul_le_mul_right M (Nat.le_succ l))] with ω hih hsub
    rw [edgeIncrementArray_zero_left, edgeIncrementArray_zero_left] at hsub
    rw [Finset.sum_range_succ]; linarith

/-- Uniform exponential upper-tail bound for reachable maxima: when $0 < p_B \le p_G$ and
$\alpha(\delta) \ne -\infty$, for every $\rho > 0$ there exist $c > 0$ and $n_0 \in \mathbb{N}$
such that for all $n \ge n_0$, all $k \le m \le n$, and all $b \in H_k$,
$\mathbb{P}(\max \zeta_{k, m}(H_k^b) > b + \alpha(\delta)(m - k) + \rho n) < e^{-c n}$. -/
theorem exists_maxReachInt_upper_tail_exp {pG pB δ : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (hbot : edgeSpeedEReal pG pB δ ≠ ⊥)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ k m : ℕ, k ≤ m → m ≤ n → ∀ b : ℤ, b ∈ lineCoords k →
        (couplingMeasure δ).real
          {ω | (b : ℝ) + edgeSpeed pG pB δ * ((m : ℝ) - (k : ℝ)) + ρ * (n : ℝ) <
            (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) k m b : ℝ)} <
          Real.exp (-c * (n : ℝ)) := by
  let α : ℝ := edgeSpeed pG pB δ
  have hα_le_one : α ≤ 1 := edgeSpeed_le_one pG pB δ
  have htend_a := tendsto_expectedRightEdge_div hpB hle hbot
  obtain ⟨M, hM1, hM_div⟩ := ((eventually_ge_atTop 1).and
    (htend_a.eventually (gt_mem_nhds (by dsimp [α]; linarith : α < α + ρ / 4)))).exists
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_lt : expectedRightEdge pG pB δ M < (α + ρ / 4) * (M : ℝ) :=
    (div_lt_iff₀ hM_pos).mp hM_div
  let Xblk : ℕ → CouplingSpace → ℝ := fun i ω ↦
    edgeIncrementArray pG pB (i * M) ((i + 1) * M) ω
  let Z : ℕ → CouplingSpace → ℝ := fun i ω ↦ Xblk i ω - (α + ρ / 4) * (M : ℝ)
  let B : ℝ := max ((M : ℝ) - (α + ρ / 4) * (M : ℝ)) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hZ_bdd : ∀ i ω, Z i ω ≤ B := fun i ω ↦ by
    refine le_trans ?_ (le_max_left _ _)
    have hle_inc := edgeIncrementArray_le pG pB (Nat.mul_le_mul_right M (Nat.le_succ i)) ω
    have hdiff : (((i + 1) * M : ℕ) : ℝ) - ((i * M : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
    dsimp [Z, Xblk]; linarith
  have hZ0_eq : Z 0 = fun ω ↦ edgeIncrementArray pG pB 0 M ω - (α + ρ / 4) * (M : ℝ) := by
    ext ω; dsimp [Z, Xblk]; rw [zero_mul, one_mul]
  have hZ0_meas : Measurable (Z 0) := by
    rw [hZ0_eq]
    exact (measurable_edgeIncrementArray pG pB 0 M).sub measurable_const
  have hZ0_int : Integrable (Z 0) (couplingMeasure δ) := by
    rw [hZ0_eq]
    exact (integrable_edgeIncrementArray_zero_left hpB hle δ M).sub (integrable_const _)
  have hZ0_mean : ∫ ω, Z 0 ω ∂couplingMeasure δ < 0 := by
    have hsub : ∫ ω, Z 0 ω ∂couplingMeasure δ =
        expectedRightEdge pG pB δ M - (α + ρ / 4) * (M : ℝ) := by
      rw [hZ0_eq, integral_sub (integrable_edgeIncrementArray_zero_left hpB hle δ M)
        (integrable_const _), integral_edgeIncrementArray_zero_left, integral_const,
        probReal_univ, one_smul]
    linarith
  obtain ⟨lam, hlam_pos, hmgf_lt⟩ :=
    exists_mgf_lt_one_of_bddAbove_neg_mean hZ0_meas hZ0_int hB_nn (hZ_bdd 0) hZ0_mean
  let m₀ : ℝ := ∫ ω, Real.exp (lam * Z 0 ω) ∂couplingMeasure δ
  have hm₀_nn : 0 ≤ m₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let c : ℝ := lam * (ρ / 4)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let n₀ : ℕ := Nat.ceil (((1 - α) * (M : ℝ)) / (ρ / 2)) + 1
  refine ⟨c, hc_pos, n₀, fun n hn k m hkm hmn b hb ↦ ?_⟩
  have hb_ev : Even (b + (k : ℤ)) := mem_lineCoords_iff.mp hb
  have hn1 : 1 ≤ n := by dsimp [n₀] at hn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrem_bound : (1 - α) * (M : ℝ) ≤ (ρ / 2) * (n : ℝ) := by
    have hceil : ((1 - α) * (M : ℝ)) / (ρ / 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        have hcast : (⌈((1 - α) * (M : ℝ)) / (ρ / 2)⌉₊ : ℝ) ≤ (n₀ : ℝ) := by
          dsimp [n₀]; push_cast; linarith
        exact hcast.trans (Nat.cast_le.mpr hn))
    linarith [(div_le_iff₀ (by positivity : 0 < ρ / 2)).mp hceil]
  let j : ℕ := m - k
  have hmj : m = k + j := (Nat.add_sub_of_le hkm).symm
  have hjn : j ≤ n := by omega
  let Ej : Set CouplingSpace :=
    {ω | α * (j : ℝ) + ρ * (n : ℝ) < (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j : ℝ)}
  have hEj_meas : MeasurableSet Ej :=
    measurableSet_Ioi.preimage ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_rightEdgeInt j).comp (measurable_coupledConfig_coupling pG pB)))
  have hshift_eq :
      {ω : CouplingSpace | (b : ℝ) + α * ((m : ℝ) - (k : ℝ)) + ρ * (n : ℝ) <
        (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) k m b : ℝ)} =
      shiftCoupling b k hb_ev ⁻¹' Ej := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Ej, hmj]
    have hsh := maxReachInt_sub_eq_rightEdgeInt_shift
      (coupledConfig pG pB ω.1 ω.2.1) b k hb_ev j
    rw [← coupledConfig_shiftCoupling] at hsh
    have hsh_r : (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) k (k + j) b : ℝ) - (b : ℝ) =
        (rightEdgeInt (coupledConfig pG pB (shiftCoupling b k hb_ev ω).1
          (shiftCoupling b k hb_ev ω).2.1) j : ℝ) := by exact_mod_cast hsh
    have hjk : (((k + j : ℕ) : ℝ) - (k : ℝ)) = (j : ℝ) := by push_cast; ring
    rw [hjk]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  change (couplingMeasure δ).real
    {ω | (b : ℝ) + α * ((m : ℝ) - (k : ℝ)) + ρ * (n : ℝ) <
      (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) k m b : ℝ)} < Real.exp (-c * (n : ℝ))
  rw [hshift_eq, ← map_measureReal_apply (measurable_shiftCoupling b k hb_ev) hEj_meas,
    map_shiftCoupling_couplingMeasure]
  let l : ℕ := j / M
  let t : ℕ := j % M
  have hjt : l * M + t = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j M
  have htM : t < M := Nat.mod_lt j (by omega)
  have hlM_le_j : l * M ≤ j := by omega
  let Sl : CouplingSpace → ℝ := fun ω ↦ ∑ i ∈ Finset.range l, Z i ω
  have hae_dom : ∀ᵐ ω ∂couplingMeasure δ, ω ∈ Ej → (ρ / 4) * (n : ℝ) < Sl ω := by
    filter_upwards [ae_rightEdgeInt_mul_le_sum_blocks hpB hle δ M l,
      ae_edgeIncrementArray_subadditive hpB hle δ hlM_le_j] with ω hsum hsub hωEj
    rw [edgeIncrementArray_zero_left, edgeIncrementArray_zero_left] at hsub
    have hinc_t : edgeIncrementArray pG pB (l * M) j ω ≤ (t : ℝ) := by
      have hle_t := edgeIncrementArray_le pG pB hlM_le_j ω
      have hdiff : (j : ℝ) - ((l * M : ℕ) : ℝ) = (t : ℝ) := by rw [← hjt]; push_cast; ring
      linarith
    have hsum_id : ∑ i ∈ Finset.range l, Xblk i ω =
        Sl ω + (l : ℝ) * ((α + ρ / 4) * (M : ℝ)) := by
      dsimp [Sl, Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hrem_t : (1 - α) * (t : ℝ) ≤ (ρ / 2) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr htM.le) (by linarith)).trans hrem_bound
    have hj_cast : (j : ℝ) = (l : ℝ) * (M : ℝ) + (t : ℝ) := by rw [← hjt]; push_cast; ring
    have hlM_cast : (l : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
      have : ((l * M : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hlM_le_j.trans hjn)
      simpa using this
    change α * (j : ℝ) + ρ * (n : ℝ) <
      (rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) j : ℝ) at hωEj
    nlinarith
  have hmono_Sl : (couplingMeasure δ).real Ej ≤
      (couplingMeasure δ).real {ω | (ρ / 4) * (n : ℝ) < Sl ω} := by
    let Nbad : Set CouplingSpace := {ω | ¬ (ω ∈ Ej → (ρ / 4) * (n : ℝ) < Sl ω)}
    have hN0 : couplingMeasure δ Nbad = 0 := ae_iff.mp hae_dom
    have hsub : Ej ⊆ {ω | (ρ / 4) * (n : ℝ) < Sl ω} ∪ Nbad := fun ω hω ↦ by
      by_cases h : (ρ / 4) * (n : ℝ) < Sl ω
      · exact .inl h
      · exact .inr fun himp ↦ h (himp hω)
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hN0, add_zero])))
  rcases eq_or_ne l 0 with hl0 | hl_ne
  · have hempty : {ω : CouplingSpace | (ρ / 4) * (n : ℝ) < Sl ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Sl, hl0,
        Finset.range_zero, Finset.sum_empty]
      positivity
    rw [hempty, measureReal_empty] at hmono_Sl
    exact lt_of_le_of_lt hmono_Sl (Real.exp_pos _)
  · let φ : ℝ → ℝ := fun x ↦ Real.exp (lam * (x - (α + ρ / 4) * (M : ℝ)))
    have hφ_meas : Measurable φ :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.sub measurable_const))
    let F : CouplingSpace → ℝ := fun ω ↦ ∏ i : Fin l, φ (Xblk i.1 ω)
    have hF_eq : ∀ ω, F ω = Real.exp (lam * Sl ω) := fun ω ↦ by
      dsimp [F, φ, Sl, Z]
      rw [Fin.prod_univ_eq_prod_range
        (fun i ↦ Real.exp (lam * (Xblk i ω - (α + ρ / 4) * (M : ℝ)))) l,
        ← Real.exp_sum, Finset.mul_sum]
    have hF_meas : Measurable F :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        hφ_meas.comp (measurable_edgeIncrementArray pG pB (i.1 * M) ((i.1 + 1) * M))
    have hF_int : Integrable F (couplingMeasure δ) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable ((Real.exp (lam * B)) ^ l)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hF_eq ω ▸ Real.exp_pos _)]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ_bdd i.1 ω) hlam_pos.le)).trans_eq
        (by simp)
    have hind_fin : iIndepFun (fun i : Fin l ↦ Xblk i.1) (couplingMeasure δ) :=
      (iIndepFun_blocks_edgeIncrementArray pG pB δ hM1).precomp Fin.val_injective
    have hblock_law : ∀ i : Fin l, ∫ ω, φ (Xblk i.1 ω) ∂couplingMeasure δ = m₀ := fun i ↦ by
      let evM : (ℕ → ℝ) → ℝ := fun u ↦ φ (u M)
      have hevM_meas : Measurable evM := hφ_meas.comp (measurable_pi_apply M)
      have hrow := congrArg (fun ν : Measure (ℕ → ℝ) ↦ ∫ u, evM u ∂ν)
        (map_edgeIncrementArray_row_eq_zero pG pB δ (i.1 * M))
      have hm_row1 : Measurable (fun ω (q : ℕ) ↦
          edgeIncrementArray pG pB (i.1 * M) (i.1 * M + q) ω) :=
        Measurable.of_eval fun q ↦ measurable_edgeIncrementArray pG pB (i.1 * M) (i.1 * M + q)
      have hm_row0 : Measurable (fun ω (q : ℕ) ↦ edgeIncrementArray pG pB 0 q ω) :=
        Measurable.of_eval fun q ↦ measurable_edgeIncrementArray pG pB 0 q
      rw [integral_map hm_row1.aemeasurable hevM_meas.aestronglyMeasurable,
        integral_map hm_row0.aemeasurable hevM_meas.aestronglyMeasurable] at hrow
      have hadd1 : i.1 * M + M = (i.1 + 1) * M := by ring
      simpa [evM, φ, m₀, Z, Xblk, hadd1] using hrow
    have hint_F : ∫ ω, F ω ∂couplingMeasure δ = m₀ ^ l := by
      dsimp [F]
      rw [hind_fin.integral_fun_prod_comp
        (fun i ↦ (measurable_edgeIncrementArray pG pB (i.1 * M) ((i.1 + 1) * M)).aemeasurable)
        (fun _ ↦ hφ_meas.aestronglyMeasurable)]
      simp_rw [hblock_law]; simp
    let S_ev : Set CouplingSpace := {ω | Real.exp (c * (n : ℝ)) ≤ F ω}
    have hSev_meas : MeasurableSet S_ev := measurableSet_Ici.preimage hF_meas
    have hsub_ev : {ω | (ρ / 4) * (n : ℝ) < Sl ω} ⊆ S_ev := fun ω hω ↦ by
      change (ρ / 4) * (n : ℝ) < Sl ω at hω
      change Real.exp (c * (n : ℝ)) ≤ F ω
      rw [hF_eq ω]; exact Real.exp_le_exp.mpr (by dsimp [c]; nlinarith)
    have hmarkov : Real.exp (c * (n : ℝ)) * (couplingMeasure δ).real S_ev ≤ m₀ ^ l := by
      have hind_le : ∀ ω, S_ev.indicator (fun _ ↦ Real.exp (c * (n : ℝ))) ω ≤ F ω := fun ω ↦ by
        by_cases hω : ω ∈ S_ev
        · simp only [Set.indicator_of_mem hω]; exact hω
        · simp only [Set.indicator_of_notMem hω, hF_eq ω]; exact (Real.exp_pos _).le
      have hint_ind := integral_mono ((integrable_const _).indicator hSev_meas) hF_int hind_le
      rwa [integral_indicator_const _ hSev_meas, smul_eq_mul, mul_comm, hint_F] at hint_ind
    have hprob_Sev : (couplingMeasure δ).real S_ev ≤ Real.exp (-c * (n : ℝ)) * m₀ ^ l := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-c * (n : ℝ))).le
      have hexp_cancel : Real.exp (-c * (n : ℝ)) * (Real.exp (c * (n : ℝ)) *
          (couplingMeasure δ).real S_ev) = (couplingMeasure δ).real S_ev := by
        rw [← mul_assoc, ← Real.exp_add, show -c * (n : ℝ) + c * (n : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
      rwa [hexp_cancel] at hmul
    calc
      (couplingMeasure δ).real Ej
        ≤ (couplingMeasure δ).real {ω | (ρ / 4) * (n : ℝ) < Sl ω} := hmono_Sl
      _ ≤ (couplingMeasure δ).real S_ev := measureReal_mono hsub_ev (measure_ne_top _ _)
      _ ≤ Real.exp (-c * (n : ℝ)) * m₀ ^ l := hprob_Sev
      _ < Real.exp (-c * (n : ℝ)) * 1 :=
          mul_lt_mul_of_pos_left (pow_lt_one₀ hm₀_nn hmgf_lt hl_ne) (Real.exp_pos _)
      _ = Real.exp (-c * (n : ℝ)) := mul_one _

/-- Critical-bad-line specialization of `exists_maxReachInt_upper_tail_exp` for
$p_B = \widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem exists_crit_maxReachInt_upper_tail_exp {pG δ : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (hbot : critEdgeSpeedEReal pG δ ≠ ⊥)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ k m : ℕ, k ≤ m → m ≤ n → ∀ b : ℤ, b ∈ lineCoords k →
        (couplingMeasure δ).real
          {ω | (b : ℝ) + critEdgeSpeed pG δ * ((m : ℝ) - (k : ℝ)) + ρ * (n : ℝ) <
            (maxReachInt (coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1) k m b : ℝ)} <
          Real.exp (-c * (n : ℝ)) := by
  rw [critEdgeSpeed_def]
  exact exists_maxReachInt_upper_tail_exp orientedSiteCritProb_pos hle hbot hρ

end UpperTailBound

/-! ### Section 3: Supercritical Tilted Box Crossing -/

section SupercriticalBoxCrossing

private lemma eventually_sup_abs_sub_le_of_tendsto_div {u : ℕ → ℝ} {α δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (htend : Tendsto (fun m : ℕ ↦ u m / (m : ℝ)) atTop (𝓝 α)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n - 1 → |u m - α * (m : ℝ)| ≤ δ₀ * (n : ℝ) := by
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ |u m / (m : ℝ) - α| < δ₀ / 2 :=
    (eventually_ge_atTop 1).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp htend).eventually (gt_mem_nhds (by positivity)))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
  let C : ℝ := ∑ j ∈ Finset.range M₁, |u j - α * (j : ℝ)|
  let N₁ : ℕ := max (max M₁ 1) (Nat.ceil (C / δ₀) + 1)
  refine eventually_atTop.mpr ⟨N₁, fun n hn m hm ↦ ?_⟩
  have hn_C : C / δ₀ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by
      have h1 : (⌈C / δ₀⌉₊ : ℝ) ≤ (N₁ : ℝ) := by
        exact_mod_cast Nat.le_of_succ_le (le_max_right _ _)
      exact h1.trans (Nat.cast_le.mpr hn))
  have hC_le : C ≤ δ₀ * (n : ℝ) := by linarith [(div_le_iff₀ hδ₀).mp hn_C]
  by_cases hmM : m < M₁
  · exact (Finset.single_le_sum (f := fun j ↦ |u j - α * (j : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hmM)).trans hC_le
  · push Not at hmM
    obtain ⟨hm1, hdiv⟩ := hM₁ m hmM
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have habs : |u m - α * (m : ℝ)| < (δ₀ / 2) * (m : ℝ) := by
      have hid : u m - α * (m : ℝ) = (u m / (m : ℝ) - α) * (m : ℝ) := by field_simp [hm_pos.ne']
      rw [hid, abs_mul, abs_of_pos hm_pos]
      exact mul_lt_mul_of_pos_right hdiv hm_pos
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hm.trans (Nat.sub_le n 1))
    nlinarith

private noncomputable def leftFloorCoord (y : ℝ) (i : ℕ) : ℤ :=
  if Even (⌊y⌋ + (i : ℤ)) then ⌊y⌋ else ⌊y⌋ - 1

private lemma leftFloorCoord_mem_lineCoords (y : ℝ) (i : ℕ) :
    leftFloorCoord y i ∈ lineCoords i := by
  dsimp [leftFloorCoord]; split_ifs with h
  · exact h
  · rw [Int.not_even_iff_odd] at h; obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩

private lemma leftFloorCoord_le (y : ℝ) (i : ℕ) : (leftFloorCoord y i : ℝ) ≤ y := by
  dsimp [leftFloorCoord]
  have hf : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  split_ifs <;> push_cast <;> linarith

private lemma le_leftFloorCoord_of_lt {y : ℝ} {i : ℕ} {x : ℤ} (hx : x ∈ lineCoords i)
    (hlt : (x : ℝ) < y) : x ≤ leftFloorCoord y i := by
  have hx_fl : x ≤ ⌊y⌋ := Int.le_floor.mpr hlt.le
  dsimp [leftFloorCoord]; split_ifs with h
  · exact hx_fl
  · have hne : x ≠ ⌊y⌋ := fun heq ↦ h (heq ▸ hx)
    omega

private lemma exists_shift_coord_near (y : ℝ) (h₀ : ℕ) :
    ∃ x : ℤ, x ∈ lineCoords h₀ ∧ y - 1 ≤ (x : ℝ) ∧ (x : ℝ) < y + 1 := by
  let m₀ : ℤ := ⌈y - 1⌉
  let x : ℤ := if Even (m₀ + (h₀ : ℤ)) then m₀ else m₀ + 1
  have hx_mem : x ∈ lineCoords h₀ := by
    dsimp [x]; split_ifs with hm
    · exact hm
    · rw [Int.not_even_iff_odd] at hm; obtain ⟨k, hk⟩ := hm; exact ⟨k + 1, by omega⟩
  have hm_lo : y - 1 ≤ (m₀ : ℝ) := Int.le_ceil (y - 1)
  have hm_hi : (m₀ : ℝ) < y := by linarith [Int.ceil_lt_add_one (y - 1)]
  refine ⟨x, hx_mem, ?_, ?_⟩ <;> (dsimp [x]; split_ifs <;> push_cast <;> linarith)

private lemma nat_mul_exp_neg_lt {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.exp (-c * (n : ℝ)) < 4 / (c ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := Real.add_one_le_exp (c * (n : ℝ) / 2)
  have hsq : c ^ 2 * (n : ℝ) ^ 2 / 4 < Real.exp (c * (n : ℝ)) := by
    have hmul := mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, show c * (n : ℝ) / 2 + c * (n : ℝ) / 2 = c * (n : ℝ) by ring] at hmul
    nlinarith [mul_pos hc hn_pos]
  have hprod : c ^ 2 * (n : ℝ) ^ 2 / 4 * Real.exp (-c * (n : ℝ)) < 1 := by
    have h := mul_lt_mul_of_pos_right hsq (Real.exp_pos (-c * (n : ℝ)))
    rwa [← Real.exp_add, show c * (n : ℝ) + -c * (n : ℝ) = 0 by ring, Real.exp_zero] at h
  rw [lt_div_iff₀ (by positivity : 0 < c ^ 2 * (n : ℝ))]; nlinarith

private lemma exists_tilted_box_vertCrossEvent_pos_uniform {pG pB δ : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (hbot : edgeSpeedEReal pG pB δ ≠ ⊥)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ z : ℝ × ℝ, 0 ≤ z.2 →
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG pB ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox z (ρ * (n : ℝ), 0) (edgeSpeed pG pB δ * (n : ℝ), (n : ℝ)))} := by
  let α : ℝ := edgeSpeed pG pB δ
  let An : ℕ → Set CouplingSpace := fun n ↦
    {ω | ∀ m ≤ n - 1,
      |(rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m : ℝ) - α * (m : ℝ)| ≤ (ρ / 4) * (n : ℝ)}
  have hAn_meas : ∀ n, MeasurableSet (An n) := fun n ↦ by
    have heq : An n = ⋂ m ∈ Finset.range (n - 1 + 1),
        {ω | |(rightEdgeInt (coupledConfig pG pB ω.1 ω.2.1) m : ℝ) - α * (m : ℝ)| ≤
          (ρ / 4) * (n : ℝ)} := by
      ext ω; simp only [An, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [heq]
    exact (Finset.range (n - 1 + 1)).measurableSet_biInter fun m _ ↦
      measurableSet_Iic.preimage ((continuous_abs.measurable.comp
        (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_rightEdgeInt m)).sub
          measurable_const)).comp (measurable_coupledConfig_coupling pG pB))
  have hae_An : ∀ᵐ ω ∂couplingMeasure δ,
      Tendsto (fun n ↦ (An n).indicator (1 : CouplingSpace → ℝ) ω) atTop (𝓝 1) := by
    filter_upwards [ae_tendsto_rightEdgeInt_div hpB hle hbot] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_sup_abs_sub_le_of_tendsto_div (by positivity : 0 < ρ / 4) hω]
      with n hn
    exact (Set.indicator_of_mem hn 1).symm
  have htend_An : Tendsto (fun n ↦ (couplingMeasure δ).real (An n)) atTop (𝓝 1) := by
    have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_one.indicator (hAn_meas n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ An n <;> simp [h]) hae_An
    simpa only [integral_indicator_one (hAn_meas _), integral_const, probReal_univ,
      one_smul] using hint
  obtain ⟨c, hc_pos, n_tail, htail⟩ :=
    exists_maxReachInt_upper_tail_exp hpB hle hbot (by positivity : 0 < ρ / 16)
  obtain ⟨n_A, hn_A⟩ := eventually_atTop.mp
    (htend_An.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < 1)))
  let n₀ : ℕ := max (max (max n_tail n_A) 2)
    (max (Nat.ceil (8 / ρ) + 1) (Nat.ceil (8 / (c ^ 2 * ε)) + 1))
  refine ⟨n₀, fun n hn z hz ↦ ?_⟩
  have hn_tail : n_tail ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_A_le : n_A ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn2 : 2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hρn8 : 8 ≤ ρ * (n : ℝ) := by
    have hceil : 8 / ρ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    linarith [(div_le_iff₀ hρ).mp hceil]
  have hexp_small : (n : ℝ) * Real.exp (-c * (n : ℝ)) < ε / 2 := by
    have h4 := nat_mul_exp_neg_lt hc_pos (by omega : 1 ≤ n)
    have hceil : 8 / (c ^ 2 * ε) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have hfrac : 4 / (c ^ 2 * (n : ℝ)) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < c ^ 2 * (n : ℝ))]
      nlinarith [(div_le_iff₀ (by positivity : 0 < c ^ 2 * ε)).mp hceil]
    exact h4.trans_le hfrac
  let Nn : Set CouplingSpace :=
    {ω | (reachSetFromZero (coupledConfig pG pB ω.1 ω.2.1) (n - 1) (halfLineNeg 0)).Nonempty}
  have hNn_meas : MeasurableSet Nn := by
    have heq : Nn = (fun ω : CouplingSpace ↦ coupledConfig pG pB ω.1 ω.2.1) ⁻¹'
        {η | reachSet η 0 (n - 1) (halfLineNeg 0) = ∅}ᶜ := by
      ext ω; simp [Nn, reachSetFromZero_def, Set.nonempty_iff_ne_empty]
    rw [heq]
    exact (measurableSet_reachSet_eq_empty 0 (n - 1) (halfLineNeg 0)).compl.preimage
      (measurable_coupledConfig_coupling pG pB)
  have hNn_compl0 : couplingMeasure δ Nnᶜ = 0 :=
    ae_iff.mp (ae_reachSet_nonempty_couplingMeasure hpB hle δ (Nat.zero_le (n - 1))
      (halfLineLe_subset_lineCoords 0 0) (infinite_halfLineLe 0 0) (not_bddBelow_halfLineLe 0 0))
  let bi : ℕ → ℤ := fun i ↦ leftFloorCoord (α * (i : ℝ) - (3 * ρ / 8) * (n : ℝ)) i
  let Bi : ℕ → Set CouplingSpace := fun i ↦
    {ω | (bi i : ℝ) + α * (((n - 1 : ℕ) : ℝ) - (i : ℝ)) + (ρ / 16) * (n : ℝ) <
      (maxReachInt (coupledConfig pG pB ω.1 ω.2.1) i (n - 1) (bi i) : ℝ)}
  have hBi_meas : ∀ i, MeasurableSet (Bi i) := fun i ↦
    measurableSet_Ioi.preimage ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      ((measurable_maxReachInt i (n - 1) (bi i)).comp (measurable_coupledConfig_coupling pG pB)))
  let Egood : Set CouplingSpace := (An n ∩ Nn) \ (⋃ i ∈ Finset.range (n - 1), Bi i)
  have hEgood_meas : MeasurableSet Egood :=
    ((hAn_meas n).inter hNn_meas).diff
      ((Finset.range (n - 1)).measurableSet_biUnion fun i _ ↦ hBi_meas i)
  let Kn : Set EvenLatticeSite :=
    {w | w.1.2 ≤ n - 1 ∧
      α * (w.1.2 : ℝ) - (3 * ρ / 8) * (n : ℝ) ≤ (w.1.1 : ℝ) ∧
      (w.1.1 : ℝ) ≤ α * (w.1.2 : ℝ) + (3 * ρ / 8) * (n : ℝ)}
  have hEgood_path : ∀ ω ∈ Egood, ∃ γ : ℕ → ℤ,
      IsOpenPathInOn (coupledConfig pG pB ω.1 ω.2.1) Kn 0 (n - 1) γ := by
    rintro ω ⟨⟨hωA, hωN⟩, hωB⟩
    let η := coupledConfig pG pB ω.1 ω.2.1
    have hr_mem : rightEdgeInt η (n - 1) ∈ reachSetFromZero η (n - 1) (halfLineNeg 0) := by
      rw [rightEdgeInt_def, maxReachInt_of_nonempty hωN]
      exact Int.csSup_mem hωN (bddAbove_reachSet_halfLineLe η 0 (n - 1) 0)
    rw [reachSetFromZero_def, mem_reachSet_iff] at hr_mem
    obtain ⟨hr_ev, a, ha_neg, ha_ev, hp⟩ := hr_mem
    obtain ⟨γ, hγ, hγ0, hγ_end⟩ := hasOrientedSitePath_iff_exists_isOpenPathOn.mp hp
    refine ⟨γ, hγ, fun i ⟨_, hi_hi⟩ hev_i ↦ ?_⟩
    have hγi_reach : γ i ∈ reachSetFromZero η i (halfLineNeg 0) := by
      rw [reachSetFromZero_def, mem_reachSet_iff]
      exact ⟨hev_i, a, ha_neg, ha_ev, hasOrientedSitePath_iff_exists_isOpenPathOn.mpr
        ⟨γ, hγ.restrict le_rfl (Nat.zero_le i) hi_hi, hγ0, rfl⟩⟩
    have hγi_le_ri : γ i ≤ rightEdgeInt η i := by
      rw [rightEdgeInt_def, maxReachInt_of_nonempty ⟨γ i, hγi_reach⟩]
      exact le_csSup (bddAbove_reachSet_halfLineLe η 0 i 0) hγi_reach
    have hri_abs := abs_le.mp (hωA i hi_hi)
    have hγi_upper : (γ i : ℝ) ≤ α * (i : ℝ) + (3 * ρ / 8) * (n : ℝ) := by
      linarith [Int.cast_le (R := ℝ).mpr hγi_le_ri, Nat.cast_nonneg (α := ℝ) n]
    refine ⟨hi_hi, ?_, hγi_upper⟩
    rcases eq_or_lt_of_le hi_hi with rfl | hi_lt
    · have hr_end_abs := abs_le.mp (hωA (n - 1) le_rfl)
      change α * ((n - 1 : ℕ) : ℝ) - (3 * ρ / 8) * (n : ℝ) ≤ (γ (n - 1) : ℝ)
      rw [hγ_end]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · by_contra hlt_left; push Not at hlt_left
      have hγi_le_bi : γ i ≤ bi i := le_leftFloorCoord_of_lt hev_i hlt_left
      have hr_reach_i : rightEdgeInt η (n - 1) ∈ reachSet η i (n - 1) (halfLineLe i (bi i)) :=
        mem_reachSet_iff.mpr ⟨hr_ev, γ i, ⟨hev_i, hγi_le_bi⟩, hev_i,
          hasOrientedSitePath_iff_exists_isOpenPathOn.mpr
            ⟨γ, hγ.restrict (Nat.zero_le i) hi_lt.le le_rfl, rfl, hγ_end⟩⟩
      have hr_le_max : rightEdgeInt η (n - 1) ≤ maxReachInt η i (n - 1) (bi i) := by
        rw [maxReachInt_of_nonempty ⟨_, hr_reach_i⟩]
        exact le_csSup (bddAbove_reachSet_halfLineLe η i (n - 1) (bi i)) hr_reach_i
      have hr_le_max_r : (rightEdgeInt η (n - 1) : ℝ) ≤ (maxReachInt η i (n - 1) (bi i) : ℝ) :=
        Int.cast_le.mpr hr_le_max
      have hr_lo := (abs_le.mp (hωA (n - 1) le_rfl)).1
      have hbi_hi : (bi i : ℝ) ≤ α * (i : ℝ) - (3 * ρ / 8) * (n : ℝ) := leftFloorCoord_le _ i
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmem_Bi : ω ∈ Bi i := by
        change (bi i : ℝ) + α * (((n - 1 : ℕ) : ℝ) - (i : ℝ)) + (ρ / 16) * (n : ℝ) <
          (maxReachInt η i (n - 1) (bi i) : ℝ)
        linarith
      exact hωB (Set.mem_biUnion (Finset.mem_range.mpr hi_lt) hmem_Bi)
  have hEgood_prob : 1 - ε < (couplingMeasure δ).real Egood := by
    have hAn_eq : (couplingMeasure δ).real (An n ∩ Nn) = (couplingMeasure δ).real (An n) := by
      have hsub : An n ⊆ (An n ∩ Nn) ∪ Nnᶜ := fun ω hω ↦ by
        by_cases h : ω ∈ Nn
        · exact .inl ⟨hω, h⟩
        · exact .inr h
      refine le_antisymm (measureReal_mono Set.inter_subset_left (measure_ne_top _ _))
        (ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans
          ((measure_union_le _ _).trans_eq (by rw [hNn_compl0, add_zero]))))
    let Ubad : Set CouplingSpace := ⋃ i ∈ Finset.range (n - 1), Bi i
    have hUbad_le : (couplingMeasure δ).real Ubad ≤ (n : ℝ) * Real.exp (-c * (n : ℝ)) := by
      calc
        (couplingMeasure δ).real Ubad
          ≤ ∑ i ∈ Finset.range (n - 1), (couplingMeasure δ).real (Bi i) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ Finset.range (n - 1), Real.exp (-c * (n : ℝ)) :=
            Finset.sum_le_sum fun i hi ↦
              (htail n hn_tail i (n - 1) (Finset.mem_range.mp hi).le (Nat.sub_le n 1) (bi i)
                (leftFloorCoord_mem_lineCoords _ i)).le
        _ = ((n - 1 : ℕ) : ℝ) * Real.exp (-c * (n : ℝ)) := by simp
        _ ≤ (n : ℝ) * Real.exp (-c * (n : ℝ)) := by gcongr; exact Nat.cast_le.mpr (Nat.sub_le n 1)
    have hsub : An n ∩ Nn ⊆ Egood ∪ Ubad := fun ω hω ↦ by
      by_cases h : ω ∈ Ubad
      · exact .inr h
      · exact .inl ⟨hω, h⟩
    have hdiff_ge : (couplingMeasure δ).real (An n ∩ Nn) ≤
        (couplingMeasure δ).real Egood + (couplingMeasure δ).real Ubad :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith [hn_A n hn_A_le]
  let h₀ : ℕ := ⌈z.2⌉₊
  let θ : ℝ := (h₀ : ℝ) - z.2
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.le_ceil z.2)
  have hθ1 : θ < 1 := by dsimp [θ, h₀]; linarith [Nat.ceil_lt_add_one hz]
  obtain ⟨xstar, hxstar_mem, hx_lo, hx_hi⟩ :=
    exists_shift_coord_near (z.1 + α * θ + (ρ / 2) * (n : ℝ)) h₀
  have hxstar_ev : Even (xstar + (h₀ : ℤ)) := mem_lineCoords_iff.mp hxstar_mem
  let Rpos : Set EvenLatticeSite := parallelogramBox z (ρ * (n : ℝ), 0) (α * (n : ℝ), (n : ℝ))
  have hKn_shift : ∀ w ∈ Kn, shiftEvenSite xstar h₀ hxstar_ev w ∈ Rpos := by
    rintro w ⟨hw2_le, hw1_lo, hw1_hi⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ hn_pos
    let t : ℝ := ((w.1.2 : ℝ) + θ) / (n : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hn_pos.le
    have ht1 : t < 1 := by
      rw [div_lt_one hn_pos]
      have hw2_r : (w.1.2 : ℝ) ≤ (n : ℝ) - 1 := by
        have h1 : (w.1.2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hw2_le
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
      linarith
    let num : ℝ := ((w.1.1 : ℝ) - α * (w.1.2 : ℝ)) + ((xstar : ℝ) - (z.1 + α * θ))
    let s : ℝ := num / (ρ * (n : ℝ))
    refine ⟨s, ⟨div_nonneg (by dsimp [num]; linarith) hρn_pos.le,
      (div_lt_one hρn_pos).mpr (by dsimp [num]; linarith)⟩, t, ⟨ht0, ht1⟩, ?_, ?_⟩
    · simp only [shiftEvenSite_fst, Int.cast_add]
      dsimp [s, num, t]; field_simp [hρn_pos.ne', hn_pos.ne']; ring
    · simp only [shiftEvenSite_snd, Nat.cast_add]
      dsimp [t, θ]; field_simp [hn_pos.ne']; ring
  have hpre_sub : shiftCoupling xstar h₀ hxstar_ev ⁻¹' Egood ⊆
      {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ vertCrossEvent Rpos} := by
    intro ω hω
    obtain ⟨γ, hγ⟩ := hEgood_path (shiftCoupling xstar h₀ hxstar_ev ω) hω
    rw [coupledConfig_shiftCoupling] at hγ
    let γ' : ℕ → ℤ := fun h ↦ γ (h - h₀) + xstar
    have hγ'_in : IsOpenPathInOn (coupledConfig pG pB ω.1 ω.2.1) Rpos h₀ (h₀ + (n - 1)) γ' := by
      refine ⟨⟨Nat.le_add_right _ _, fun h ⟨hh1, hh2⟩ ↦ ?_, fun h hh1 hh2 ↦ ?_,
        fun h hh1 hh2 hev ↦ ?_⟩, fun h ⟨hh1, hh2⟩ hev ↦ ?_⟩
      · obtain ⟨k₁, hk₁⟩ := hγ.1.2.1 (h - h₀) ⟨Nat.zero_le _, by omega⟩
        obtain ⟨k₂, hk₂⟩ := hxstar_ev
        dsimp [γ']; exact ⟨k₁ + k₂, by omega⟩
      · have hsucc : h + 1 - h₀ = (h - h₀) + 1 := by omega
        dsimp [γ']; rw [hsucc]
        rcases hγ.1.2.2.1 (h - h₀) (Nat.zero_le _) (by omega) with hs | hs <;> omega
      · have hev_sub : Even (γ (h - h₀) + ((h - h₀ : ℕ) : ℤ)) :=
          hγ.1.2.1 (h - h₀) ⟨Nat.zero_le _, by omega⟩
        have hopen := hγ.1.2.2.2 (h - h₀) (by omega) (by omega) hev_sub
        have hsite_eq : shiftEvenSite xstar h₀ hxstar_ev ⟨(γ (h - h₀), h - h₀), hev_sub⟩ =
            (⟨(γ' h, h), hev⟩ : EvenLatticeSite) :=
          EvenLatticeSite.ext rfl (by change (h - h₀) + h₀ = h; omega)
        exact hsite_eq ▸ hopen
      · have hi : h - h₀ ∈ Set.Icc 0 (n - 1) := ⟨Nat.zero_le _, by omega⟩
        have hev_sub : Even (γ (h - h₀) + ((h - h₀ : ℕ) : ℤ)) := hγ.1.2.1 (h - h₀) hi
        have hsite_eq : shiftEvenSite xstar h₀ hxstar_ev ⟨(γ (h - h₀), h - h₀), hev_sub⟩ =
            (⟨(γ' h, h), hev⟩ : EvenLatticeSite) :=
          EvenLatticeSite.ext rfl (by change (h - h₀) + h₀ = h; omega)
        exact hsite_eq ▸ hKn_shift _ (hγ.2 (h - h₀) hi hev_sub)
    exact mem_vertCrossEvent_of_isOpenPathInOn (fun w hw ↦ by
      have hbds := snd_mem_Icc_of_mem_parallelogramBox_int_height hz (by omega : 1 ≤ n) hw
      exact ⟨hbds.1, by dsimp [h₀] at hbds ⊢; omega⟩) hγ'_in
  have hshift_prob :
      (couplingMeasure δ).real (shiftCoupling xstar h₀ hxstar_ev ⁻¹' Egood) =
        (couplingMeasure δ).real Egood := by
    rw [← map_measureReal_apply (measurable_shiftCoupling xstar h₀ hxstar_ev) hEgood_meas,
      map_shiftCoupling_couplingMeasure]
  exact lt_of_lt_of_le (hshift_prob ▸ hEgood_prob)
    (measureReal_mono hpre_sub (measure_ne_top _ _))

/-- Uniform supercritical tilted box-crossing theorem: when $0 < p_B \le p_G$ and
$\alpha(\delta) \ne -\infty$, for every $\rho > 0$ and $\varepsilon > 0$ there exists
$n_0 \in \mathbb{N}$ such that for all $n \ge n_0$ and all $z \in \mathbb{R} \times [0, \infty)$,
both $z + R((\rho n, 0), (\alpha(\delta) n, n))$ and $z + R((\rho n, 0), (-\alpha(\delta) n, n))$
are crossed vertically with probability strictly greater than $1 - \varepsilon$. -/
theorem exists_tilted_box_vertCrossEvent_gt_uniform {pG pB δ : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (hbot : edgeSpeedEReal pG pB δ ≠ ⊥)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ z : ℝ × ℝ, 0 ≤ z.2 →
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG pB ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox z (ρ * (n : ℝ), 0) (edgeSpeed pG pB δ * (n : ℝ), (n : ℝ)))} ∧
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG pB ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox z (ρ * (n : ℝ), 0) (-edgeSpeed pG pB δ * (n : ℝ), (n : ℝ)))} := by
  obtain ⟨n₁, hn₁⟩ := exists_tilted_box_vertCrossEvent_pos_uniform hpB hle hbot hρ hε
  obtain ⟨n₂, hn₂⟩ := exists_tilted_box_vertCrossEvent_pos_uniform hpB hle hbot
    (by positivity : 0 < (3 / 4 : ℝ) * ρ) hε
  let n₀ : ℕ := max (max n₁ n₂) (Nat.ceil (8 / (3 * ρ)) + 1)
  refine ⟨n₀, fun n hn z hz ↦ ⟨hn₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) z hz,
    ?_⟩⟩
  have hn₂_le : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn1_pos : 1 ≤ n :=
    (Nat.le_add_left 1 _).trans ((le_max_right _ _).trans hn)
  have hwidth : 2 ≤ (3 / 4 : ℝ) * ρ * (n : ℝ) := by
    have hceil : 8 / (3 * ρ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
    linarith [(div_le_iff₀ (by positivity : 0 < 3 * ρ)).mp hceil]
  let α : ℝ := edgeSpeed pG pB δ
  let z' : ℝ × ℝ := (-z.1 - (7 / 8 : ℝ) * ρ * (n : ℝ), z.2)
  let R₀ : Set EvenLatticeSite :=
    parallelogramBox z' ((3 / 4 : ℝ) * ρ * (n : ℝ), 0) (α * (n : ℝ), (n : ℝ))
  let Rneg : Set EvenLatticeSite :=
    parallelogramBox z (ρ * (n : ℝ), 0) (-α * (n : ℝ), (n : ℝ))
  have hsub_ref : reflectEvenSite '' R₀ ⊆ Rneg := by
    rw [image_reflectEvenSite_parallelogramBox]
    rintro w ⟨s, ⟨hs0, hs1⟩, t, ht, hw1, hw2⟩
    dsimp [z'] at hw1 hw2
    exact ⟨(7 / 8 : ℝ) - (3 / 4 : ℝ) * s, ⟨by linarith, by linarith⟩, t, ht, by linarith, hw2⟩
  have himg_snd := image_snd_parallelogramBox_int_height (z := z')
    (a := (3 / 4 : ℝ) * ρ * (n : ℝ)) (b := α * (n : ℝ)) (c := n) hz hwidth hn1_pos
  have hw₀_ref : ∃ w ∈ reflectEvenSite '' R₀, w.1.2 = ⌈z.2⌉₊ := by
    have hmem : ⌈z.2⌉₊ ∈ {h : ℕ | ⌈z'.2⌉₊ ≤ h ∧ h ≤ ⌈z'.2⌉₊ + n - 1} :=
      ⟨by dsimp [z']; exact le_rfl, by dsimp [z']; omega⟩
    rw [← himg_snd] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    exact ⟨reflectEvenSite w, ⟨w, hw, rfl⟩, hweq⟩
  have hw₁_ref : ∃ w ∈ reflectEvenSite '' R₀, w.1.2 = ⌈z.2⌉₊ + n - 1 := by
    have hmem : ⌈z.2⌉₊ + n - 1 ∈ {h : ℕ | ⌈z'.2⌉₊ ≤ h ∧ h ≤ ⌈z'.2⌉₊ + n - 1} :=
      ⟨by dsimp [z']; omega, le_rfl⟩
    rw [← himg_snd] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    exact ⟨reflectEvenSite w, ⟨w, hw, rfl⟩, hweq⟩
  have hcross_mono : vertCrossEvent (reflectEvenSite '' R₀) ⊆ vertCrossEvent Rneg :=
    vertCrossEvent_mono_of_same_heights hsub_ref hw₀_ref hw₁_ref
      fun _ hw ↦ snd_mem_Icc_of_mem_parallelogramBox_int_height hz hn1_pos hw
  have hm_ref : Measurable reflectCoupling :=
    measurable_fst.prodMk (((Measurable.of_eval fun u ↦ measurable_pi_apply
      (reflectEvenSite u)).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  let E₀ : Set CouplingSpace := {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ vertCrossEvent R₀}
  have hE₀_meas : MeasurableSet E₀ :=
    (measurableSet_vertCrossEvent_parallelogramBox _ _ _).preimage
      (measurable_coupledConfig_coupling pG pB)
  have hpre_eq : reflectCoupling ⁻¹' E₀ =
      {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ vertCrossEvent (reflectEvenSite '' R₀)} := by
    ext ω
    simp only [Set.mem_preimage, E₀, Set.mem_ofPred_eq, coupledConfig_reflectCoupling,
      ← preimage_reflectEvenSite_vertCrossEvent]
  have href_prob : (couplingMeasure δ).real
      {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ vertCrossEvent (reflectEvenSite '' R₀)} =
      (couplingMeasure δ).real E₀ := by
    rw [← hpre_eq, ← map_measureReal_apply hm_ref hE₀_meas, map_reflectCoupling_couplingMeasure]
  exact lt_of_lt_of_le (href_prob ▸ hn₂ n hn₂_le z' hz)
    (measureReal_mono (fun _ hω ↦ hcross_mono hω) (measure_ne_top _ _))

/-- Origin-anchored supercritical tilted box-crossing theorem: for $0 < p_B \le p_G$,
$\alpha(\delta) \ne -\infty$, $\rho > 0$, and $\varepsilon > 0$, there exists $n_0 \in \mathbb{N}$
such that for all $n \ge n_0$, both $R((\rho n, 0), (\alpha(\delta) n, n))$ and
$R((\rho n, 0), (-\alpha(\delta) n, n))$ anchored at $(0, 0)$ are crossed vertically with
probability strictly greater than $1 - \varepsilon$. -/
theorem exists_tilted_box_vertCrossEvent_gt_origin {pG pB δ : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (hbot : edgeSpeedEReal pG pB δ ≠ ⊥)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG pB ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox (0, 0) (ρ * (n : ℝ), 0)
              (edgeSpeed pG pB δ * (n : ℝ), (n : ℝ)))} ∧
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG pB ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox (0, 0) (ρ * (n : ℝ), 0)
              (-edgeSpeed pG pB δ * (n : ℝ), (n : ℝ)))} := by
  obtain ⟨n₀, hn₀⟩ := exists_tilted_box_vertCrossEvent_gt_uniform hpB hle hbot hρ hε
  exact ⟨n₀, fun n hn ↦ hn₀ n hn (0, 0) le_rfl⟩

/-- Critical-bad-line specialization of `exists_tilted_box_vertCrossEvent_gt_uniform` for
$p_B = \widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem exists_crit_tilted_box_vertCrossEvent_gt_uniform {pG δ : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (hbot : critEdgeSpeedEReal pG δ ≠ ⊥)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ z : ℝ × ℝ, 0 ≤ z.2 →
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox z (ρ * (n : ℝ), 0) (critEdgeSpeed pG δ * (n : ℝ), (n : ℝ)))} ∧
      1 - ε < (couplingMeasure δ).real
        {ω | coupledConfig pG orientedSiteCritUnit ω.1 ω.2.1 ∈
          vertCrossEvent
            (parallelogramBox z (ρ * (n : ℝ), 0) (-critEdgeSpeed pG δ * (n : ℝ), (n : ℝ)))} := by
  rw [critEdgeSpeed_def]
  exact exists_tilted_box_vertCrossEvent_gt_uniform orientedSiteCritProb_pos hle hbot hρ hε

/-- Annealed double-transport high-probability bound: whenever $0 < p_B \le p_G$,
$\alpha(\delta) \ne -\infty$, and $0 < \alpha(\delta)$, for every $\varepsilon_0 > 0$ there exists
$L_0 \ge 1$ such that for all $L \ge L_0$ and all $z \in \mathbb{R} \times [0, \infty)$,
$\mathbb{P}(C^{\upuparrows}(z)) > 1 - \varepsilon_0$ at horizontal scale
$\beta = \alpha(\delta) L$. -/
theorem exists_doubleTransportEvent_gt {pG pB δ : unitInterval}
    (hpB : 0 < (pB : ℝ)) (hle : pB ≤ pG) (hbot : edgeSpeedEReal pG pB δ ≠ ⊥)
    (hpos : 0 < edgeSpeed pG pB δ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ z : ℝ × ℝ, 0 ≤ z.2 →
      1 - ε₀ < (couplingMeasure δ).real
        {ω | coupledConfig pG pB ω.1 ω.2.1 ∈
          doubleTransportEvent (edgeSpeed pG pB δ * (L : ℝ)) L z} := by
  let α : ℝ := edgeSpeed pG pB δ
  obtain ⟨n₀, hn₀⟩ := exists_tilted_box_vertCrossEvent_gt_uniform hpB hle hbot
    (by dsimp [α]; positivity : 0 < α / 9) (by positivity : 0 < ε₀ / 2)
  refine ⟨max 1 n₀, le_max_left 1 n₀, fun L hL z hz ↦ ?_⟩
  have hn₀_le : n₀ ≤ 18 * L := (le_max_right 1 n₀).trans (by omega)
  let β : ℝ := α * (L : ℝ)
  have h1 := (hn₀ (18 * L) hn₀_le (z.1 - 5 * β, z.2) hz).1
  have h2 := (hn₀ (18 * L) hn₀_le (z.1 + 3 * β, z.2) hz).2
  have hbox_pos : parallelogramBox (z.1 - 5 * β, z.2) (α / 9 * ((18 * L : ℕ) : ℝ), 0)
      (α * ((18 * L : ℕ) : ℝ), ((18 * L : ℕ) : ℝ)) = transportBoxPos β L z := by
    rw [transportBoxPos_def]
    congr 1 <;> exact Prod.ext (by push_cast; dsimp [β]; ring) (by push_cast; ring)
  have hbox_neg : parallelogramBox (z.1 + 3 * β, z.2) (α / 9 * ((18 * L : ℕ) : ℝ), 0)
      (-α * ((18 * L : ℕ) : ℝ), ((18 * L : ℕ) : ℝ)) = transportBoxNeg β L z := by
    rw [transportBoxNeg_def]
    congr 1 <;> exact Prod.ext (by push_cast; dsimp [β]; ring) (by push_cast; ring)
  rw [hbox_pos] at h1; rw [hbox_neg] at h2
  let E₁ : Set CouplingSpace :=
    {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ vertCrossEvent (transportBoxPos β L z)}
  let E₂ : Set CouplingSpace :=
    {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ vertCrossEvent (transportBoxNeg β L z)}
  have hE₁_meas : MeasurableSet E₁ :=
    (transportBoxPos_def β L z ▸ measurableSet_vertCrossEvent_parallelogramBox _ _ _).preimage
      (measurable_coupledConfig_coupling pG pB)
  have hE₂_meas : MeasurableSet E₂ :=
    (transportBoxNeg_def β L z ▸ measurableSet_vertCrossEvent_parallelogramBox _ _ _).preimage
      (measurable_coupledConfig_coupling pG pB)
  have hinter_eq :
      {ω : CouplingSpace | coupledConfig pG pB ω.1 ω.2.1 ∈ doubleTransportEvent β L z} =
        E₁ ∩ E₂ := by ext ω; simp [E₁, E₂]
  change 1 - ε₀ < (couplingMeasure δ).real
    {ω | coupledConfig pG pB ω.1 ω.2.1 ∈ doubleTransportEvent β L z}
  rw [hinter_eq]
  have hcompl : (couplingMeasure δ).real (E₁ ∩ E₂)ᶜ ≤
      (couplingMeasure δ).real E₁ᶜ + (couplingMeasure δ).real E₂ᶜ := by
    rw [Set.compl_inter]; exact measureReal_union_le E₁ᶜ E₂ᶜ
  rw [probReal_compl_eq_one_sub (hE₁_meas.inter hE₂_meas), probReal_compl_eq_one_sub hE₁_meas,
    probReal_compl_eq_one_sub hE₂_meas] at hcompl
  change 1 - ε₀ / 2 < (couplingMeasure δ).real E₁ at h1
  change 1 - ε₀ / 2 < (couplingMeasure δ).real E₂ at h2
  linarith

end SupercriticalBoxCrossing

/-! ### Section 4: Critical Box Crossings Across Bad Times -/

section BadTimeCrossings

/-- Critical oriented site percolation box-crossing property on $\widetilde{\mathbb{Z}}^2_+$
(Duminil-Copin, Tassion & Teixeira 2018), uniform in $z \in \mathbb{R} \times [0, \infty)$. -/
theorem exists_crit_box_crossing :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ∀ z : ℝ × ℝ, 0 ≤ z.2 →
            ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
              (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
            ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
              (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
            ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
              (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
  obtain ⟨ε, hε0, hε1, N₀, hN₀⟩ :=
    ProbabilityTheory.duminilCopin_tassion_teixeira_critical_box_crossing
  refine ⟨ε, hε0, by linarith, N₀, fun n hn ↦ ?_⟩
  obtain ⟨w, hw_lo, hw_hi, hz⟩ := hN₀ n hn
  rw [← div_eq_mul_inv] at hw_lo
  exact ⟨w, hw_lo, hw_hi, hz⟩

/-- Critical oriented site percolation box-crossing property specialized to boxes anchored at the
origin $(0, 0)$. -/
theorem exists_crit_box_crossing_origin :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
            (rightCrossEvent (parallelogramBox (0, 0) (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
          ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
            (vertCrossEvent (parallelogramBox (0, 0) ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
          ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
            (leftCrossEvent (parallelogramBox (0, 0) (3 * (w : ℝ), 0) (0, (n : ℝ)))) :=
  ProbabilityTheory.duminilCopin_tassion_teixeira_origin

/-- Monotone sandwich comparison between the homogeneous critical site measure and the quenched
measure `quenchedMeasure pG orientedSiteCritUnit ξ` for any increasing measurable event $E$ when
$\widetilde{p}_c^{\mathrm{site}} \le p_G$. -/
theorem bernoulliHomMeasure_crit_real_le_quenchedMeasure_real {pG : unitInterval}
    (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig)
    {E : Set (EvenLatticeSite → Bool)} (hE_up : IsUpperSet E) (hE_meas : MeasurableSet E) :
    (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real E ≤
      (quenchedMeasure pG orientedSiteCritUnit ξ).real E := by
  rw [bernoulliHomMeasure_def, quenchedMeasure_def]
  exact bernoulliProdMeasure_real_mono_of_isUpperSet (fun z ↦ le_lineProb_of_le hle ξ z)
    hE_up hE_meas

/-- Quenched box-crossing lower bounds across arbitrary environments: there exist
$\varepsilon \in (0, 1 / 2]$ and $N_0 \in \mathbb{N}$ such that for every $n \ge N_0$, there is
$w \in [\varepsilon n^{2/5}, n^{1 - \varepsilon}] \cap \mathbb{Z}$ for which every
$p_G \ge \widetilde{p}_c^{\mathrm{site}}$, every environment $\xi$, and every base point
$z \in \mathbb{R} \times [0, \infty)$ satisfy $\mathbb{P}^\xi$-crossing probabilities at least
$\varepsilon$ for rightward $3w \times n$, vertical $w \times 3n$, and leftward $3w \times n$
rectangular boxes. -/
theorem exists_quenched_box_crossing_ge :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ∀ {pG : unitInterval}, orientedSiteCritUnit ≤ pG →
            ∀ (ξ : EnvConfig) (z : ℝ × ℝ), 0 ≤ z.2 →
              ε ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
                (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
              ε ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
                (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
              ε ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
                (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
  obtain ⟨ε, hε0, hε1, N₀, hN₀⟩ :=
    ProbabilityTheory.duminilCopin_tassion_teixeira_inhomogeneous_ge
  refine ⟨ε, hε0, hε1, N₀, fun n hn ↦ ?_⟩
  obtain ⟨w, hw_lo, hw_hi, hq⟩ := hN₀ n hn
  refine ⟨w, hw_lo, hw_hi, fun {pG} hle ξ z hz ↦ ?_⟩
  rw [quenchedMeasure_def]
  exact hq (lineProb pG orientedSiteCritUnit ξ) (fun u ↦ le_lineProb_of_le hle ξ u) z hz

/-- Origin-anchored specialization of `exists_quenched_box_crossing_ge` at $z = (0, 0)$. -/
theorem exists_quenched_box_crossing_ge_origin :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ∀ {pG : unitInterval}, orientedSiteCritUnit ≤ pG →
            ∀ ξ : EnvConfig,
              ε ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
                (rightCrossEvent (parallelogramBox (0, 0) (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
              ε ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
                (vertCrossEvent (parallelogramBox (0, 0) ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
              ε ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real
                (leftCrossEvent (parallelogramBox (0, 0) (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
  obtain ⟨ε, hε0, hε1, N₀, hN₀⟩ := exists_quenched_box_crossing_ge
  refine ⟨ε, hε0, hε1, N₀, fun n hn ↦ ?_⟩
  obtain ⟨w, hw_lo, hw_hi, hq⟩ := hN₀ n hn
  exact ⟨w, hw_lo, hw_hi, fun hle ξ ↦ hq hle ξ (0, 0) le_rfl⟩

end BadTimeCrossings

/-! ### Section 5: Corridor Ladder-Climbing Cost Bounds -/

section LadderCost

private lemma prod_bernoulliProdMeasure_real_le_biInter_of_isUpperSet {ι α : Type*}
    [Countable ι] (p : ι → unitInterval) (s : Finset α) {A : α → Set (ι → Bool)}
    (hA : ∀ j ∈ s, IsUpperSet (A j)) (hmA : ∀ j ∈ s, MeasurableSet (A j)) :
    ∏ j ∈ s, (bernoulliProdMeasure p).real (A j) ≤
      (bernoulliProdMeasure p).real (⋂ j ∈ s, A j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a t hat ih =>
    have hA_a : IsUpperSet (A a) := hA a (Finset.mem_insert_self a t)
    have hmA_a : MeasurableSet (A a) := hmA a (Finset.mem_insert_self a t)
    have hA_t : ∀ j ∈ t, IsUpperSet (A j) := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hmA_t : ∀ j ∈ t, MeasurableSet (A j) := fun j hj ↦ hmA j (Finset.mem_insert_of_mem hj)
    let U : Set (ι → Bool) := ⋂ j ∈ t, A j
    rw [Finset.prod_insert hat, Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hA_t hmA_t) measureReal_nonneg).trans
      (bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet p hA_a
        (isUpperSet_iInter₂ fun j hj ↦ hA_t j hj) hmA_a (t.measurableSet_biInter hmA_t))

/-- Quenched corridor ladder-climbing lower bound: whenever $\varepsilon \in (0, 1]$, $L \in
\mathbb{N}$, and $w \in \mathbb{Z}$ satisfy the three critical box-crossing bounds at height scale
$6L$, for every $p_G \ge \widetilde{p}_c^{\mathrm{site}}$, every environment $\xi$, every
$z \in \mathbb{R} \times [0, \infty)$, and every $k \ge 1$,
$\varepsilon^{2k} \le \mathbb{P}^\xi(\mathrm{Lad}(\Lambda_{2k+1}(z)))$. -/
theorem quenchedMeasure_real_ladderEvent_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {L : ℕ} {w : ℤ}
    (hcrit : ∀ z' : ℝ × ℝ, 0 ≤ z'.2 →
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (rightCrossEvent (parallelogramBox z' (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)))) ∧
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (vertCrossEvent (parallelogramBox z' ((w : ℝ), 0) (0, 3 * ((6 * L : ℕ) : ℝ)))) ∧
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (leftCrossEvent (parallelogramBox z' (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)))))
    {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig)
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) {k : ℕ} (hk : 1 ≤ k) :
    ε ^ (2 * k) ≤ (quenchedMeasure pG orientedSiteCritUnit ξ).real (ladderEvent L w k z) := by
  let p₀ : EvenLatticeSite → unitInterval := fun _ ↦ orientedSiteCritUnit
  let railEv : ℕ → Set (EvenLatticeSite → Bool) := fun j ↦ vertCrossEvent (ladderRail L w z j)
  let rungEv : ℕ → Set (EvenLatticeSite → Bool) := fun j ↦
    if Even j then rightCrossEvent (ladderRung L w z j) else leftCrossEvent (ladderRung L w z j)
  have hrail_up : ∀ j, IsUpperSet (railEv j) := fun _ ↦ isUpperSet_vertCrossEvent _
  have hrail_meas : ∀ j, MeasurableSet (railEv j) := fun j ↦ by
    dsimp [railEv]; rw [ladderRail_def]; exact measurableSet_vertCrossEvent_parallelogramBox _ _ _
  have hrung_up : ∀ j, IsUpperSet (rungEv j) := fun j ↦ by
    dsimp [rungEv]; split_ifs
    · exact isUpperSet_rightCrossEvent _
    · exact isUpperSet_leftCrossEvent _
  have hrung_meas : ∀ j, MeasurableSet (rungEv j) := fun j ↦ by
    dsimp [rungEv]; split_ifs
    · rw [ladderRung_def]; exact measurableSet_rightCrossEvent_parallelogramBox _ _ _
    · rw [ladderRung_def]; exact measurableSet_leftCrossEvent_parallelogramBox _ _ _
  have hrail_ge : ∀ j, ε ≤ (bernoulliProdMeasure p₀).real (railEv j) := fun j ↦ by
    rw [← bernoulliHomMeasure_def]; dsimp [railEv]; rw [ladderRail_def]
    rw [show ((18 * L : ℕ) : ℝ) = 3 * ((6 * L : ℕ) : ℝ) by push_cast; ring]
    exact (hcrit _ (add_nonneg hz (Nat.cast_nonneg _))).2.1
  have hrung_ge : ∀ j, ε ≤ (bernoulliProdMeasure p₀).real (rungEv j) := fun j ↦ by
    rw [← bernoulliHomMeasure_def]; dsimp [rungEv]
    have hbds := hcrit (z.1, z.2 + ((12 * L * (j + 1) : ℕ) : ℝ))
      (add_nonneg hz (Nat.cast_nonneg _))
    split_ifs
    · rw [ladderRung_def]; exact hbds.1
    · rw [ladderRung_def]; exact hbds.2.2
  let R_all : Set (EvenLatticeSite → Bool) := ⋂ j ∈ Finset.range k, railEv j
  let W_all : Set (EvenLatticeSite → Bool) := ⋂ j ∈ Finset.range (k - 1), rungEv j
  have hR_ge : ε ^ k ≤ (bernoulliProdMeasure p₀).real R_all := by
    have hconst : ε ^ k = ∏ _j ∈ Finset.range k, ε := by simp
    rw [hconst]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ hε0.le) fun j _ ↦ hrail_ge j).trans
      (prod_bernoulliProdMeasure_real_le_biInter_of_isUpperSet p₀ (Finset.range k)
        (fun j _ ↦ hrail_up j) (fun j _ ↦ hrail_meas j))
  have hW_ge : ε ^ (k - 1) ≤ (bernoulliProdMeasure p₀).real W_all := by
    have hconst : ε ^ (k - 1) = ∏ _j ∈ Finset.range (k - 1), ε := by simp
    rw [hconst]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ hε0.le) fun j _ ↦ hrung_ge j).trans
      (prod_bernoulliProdMeasure_real_le_biInter_of_isUpperSet p₀ (Finset.range (k - 1))
        (fun j _ ↦ hrung_up j) (fun j _ ↦ hrung_meas j))
  have hlad_eq : ladderEvent L w k z = R_all ∩ W_all := by
    rw [ladderEvent_def]; congr 1 <;> ext η <;> simp [R_all, W_all, railEv, rungEv]
  have hhom : ε ^ (2 * k - 1) ≤
      (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real (ladderEvent L w k z) := by
    rw [bernoulliHomMeasure_def, hlad_eq, show 2 * k - 1 = k + (k - 1) by omega, pow_add]
    exact (mul_le_mul hR_ge hW_ge (pow_nonneg hε0.le _) measureReal_nonneg).trans
      (bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet p₀
        (isUpperSet_iInter₂ fun j _ ↦ hrail_up j) (isUpperSet_iInter₂ fun j _ ↦ hrung_up j)
        ((Finset.range k).measurableSet_biInter fun j _ ↦ hrail_meas j)
        ((Finset.range (k - 1)).measurableSet_biInter fun j _ ↦ hrung_meas j))
  exact ((pow_le_pow_of_le_one hε0.le hε1 (by omega : 2 * k - 1 ≤ 2 * k)).trans hhom).trans
    (bernoulliHomMeasure_crit_real_le_quenchedMeasure_real hle ξ
      (isUpperSet_ladderEvent L w k z) (measurableSet_ladderEvent L w k z))

/-- Odd-$N$ formulation of `quenchedMeasure_real_ladderEvent_ge`: for every odd $N \ge 3$,
$\varepsilon^{N - 1} \le \mathbb{P}^\xi(\mathrm{Lad}(\Lambda_N(z)))$. -/
theorem quenchedMeasure_real_ladderEvent_odd_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {L : ℕ} {w : ℤ}
    (hcrit : ∀ z' : ℝ × ℝ, 0 ≤ z'.2 →
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (rightCrossEvent (parallelogramBox z' (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)))) ∧
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (vertCrossEvent (parallelogramBox z' ((w : ℝ), 0) (0, 3 * ((6 * L : ℕ) : ℝ)))) ∧
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (leftCrossEvent (parallelogramBox z' (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)))))
    {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig)
    {z : ℝ × ℝ} (hz : 0 ≤ z.2) {N : ℕ} (hodd : Odd N) (hN : 3 ≤ N) :
    ε ^ (N - 1) ≤
      (quenchedMeasure pG orientedSiteCritUnit ξ).real (ladderEvent L w (N / 2) z) := by
  obtain ⟨k, rfl⟩ := hodd
  rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega]
  exact quenchedMeasure_real_ladderEvent_ge hε0 hε1 hcrit hle ξ hz (by omega)

/-- Quenched renormalized vertex-open probability lower bound across all run lengths
$\kappa_n \ge 0$: under the hypotheses of `quenchedMeasure_real_ladderEvent_ge`, every vertex
$v \in \mathbb{V}$ satisfies $\varepsilon^{2 \kappa_{v_2}} \le \mathbb{P}^\xi(Y_v = 1)$. -/
theorem quenchedMeasure_real_renormVertexOpen_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {L : ℕ} {w : ℤ}
    (hcrit : ∀ z' : ℝ × ℝ, 0 ≤ z'.2 →
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (rightCrossEvent (parallelogramBox z' (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)))) ∧
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (vertCrossEvent (parallelogramBox z' ((w : ℝ), 0) (0, 3 * ((6 * L : ℕ) : ℝ)))) ∧
      ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (leftCrossEvent (parallelogramBox z' (3 * (w : ℝ), 0) (0, ((6 * L : ℕ) : ℝ)))))
    {pG : unitInterval} (hle : orientedSiteCritUnit ≤ pG) (ξ : EnvConfig)
    (β : ℝ) (X : ℕ → Bool) (v : EvenLatticeSite) :
    ε ^ (2 * discardedRun X v.1.2) ≤
      (quenchedMeasure pG orientedSiteCritUnit ξ).real (renormVertexOpen β L w X v) := by
  rcases eq_or_ne (discardedRun X v.1.2) 0 with hk0 | hkne
  · rw [renormVertexOpen_of_discardedRun_eq_zero β L w X hk0, hk0, mul_zero, pow_zero,
      probReal_univ]
  · rw [renormVertexOpen_of_discardedRun_pos β L w X (Nat.pos_of_ne_zero hkne)]
    exact quenchedMeasure_real_ladderEvent_ge hε0 hε1 hcrit hle ξ
      (Nat.cast_nonneg _) (Nat.pos_of_ne_zero hkne)

/-- Unconditional corridor ladder-climbing lower bound combining critical box crossings with
Harris–FKG: there exist $\varepsilon \in (0, 1 / 2]$ and $L_0 \ge 1$ such that for all $L \ge L_0$,
there exists $w \ge 2$ with $\varepsilon (6L)^{2/5} \le w \le (6L)^{1 - \varepsilon}$ such that for
every $p_G \ge \widetilde{p}_c^{\mathrm{site}}$ and every environment $\xi$,
$\mathbb{P}^\xi(\mathrm{Lad}(\Lambda_{2k+1}(z))) \ge \varepsilon^{2k}$ ($k \ge 1$),
$\mathbb{P}^\xi(\mathrm{Lad}(\Lambda_N(z))) \ge \varepsilon^{N - 1}$ (odd $N \ge 3$), and
$\mathbb{P}^\xi(Y_v = 1) \ge \varepsilon^{2\kappa_{v_2}}$ ($v \in \mathbb{V}$). -/
theorem exists_quenched_ladderEvent_ge :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∃ w : ℤ, 2 ≤ w ∧
          ε * ((6 * L : ℕ) : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ ((6 * L : ℕ) : ℝ) ^ (1 - ε) ∧
          ∀ {pG : unitInterval}, orientedSiteCritUnit ≤ pG →
            ∀ ξ : EnvConfig,
              (∀ z : ℝ × ℝ, 0 ≤ z.2 →
                (∀ k : ℕ, 1 ≤ k →
                  ε ^ (2 * k) ≤
                    (quenchedMeasure pG orientedSiteCritUnit ξ).real (ladderEvent L w k z)) ∧
                (∀ N : ℕ, Odd N → 3 ≤ N →
                  ε ^ (N - 1) ≤
                    (quenchedMeasure pG orientedSiteCritUnit ξ).real
                      (ladderEvent L w (N / 2) z))) ∧
              (∀ (β : ℝ) (X : ℕ → Bool) (v : EvenLatticeSite),
                ε ^ (2 * discardedRun X v.1.2) ≤
                  (quenchedMeasure pG orientedSiteCritUnit ξ).real
                    (renormVertexOpen β L w X v)) := by
  obtain ⟨ε, hε0, hε_half, N₀, hN₀⟩ := exists_crit_box_crossing
  have hε1 : ε ≤ 1 := hε_half.trans (by norm_num)
  let M : ℕ := Nat.ceil (2 / ε) + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hεM : 2 ≤ ε * (M : ℝ) := by
    have hceil : 2 / ε ≤ (M : ℝ) := (Nat.le_ceil _).trans (by dsimp [M]; push_cast; linarith)
    linarith [(div_le_iff₀ hε0).mp hceil]
  let L₀ : ℕ := max 1 (max N₀ (M ^ 5))
  refine ⟨ε, hε0, hε_half, L₀, le_max_left 1 _, fun L hL ↦ ?_⟩
  have hN₀_le : N₀ ≤ 6 * L := by
    have : N₀ ≤ L := (le_max_left N₀ _).trans ((le_max_right 1 _).trans hL)
    omega
  have hM5_le : M ^ 5 ≤ 6 * L := by
    have : M ^ 5 ≤ L := (le_max_right N₀ _).trans ((le_max_right 1 _).trans hL)
    omega
  obtain ⟨w, hw_lo, hw_hi, hcrit⟩ := hN₀ (6 * L) hN₀_le
  have hw2 : 2 ≤ w := by
    have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hpow_le : ((M : ℝ) ^ (5 : ℝ)) ≤ ((6 * L : ℕ) : ℝ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hM5_le
    have hrpow : (M : ℝ) ^ (2 : ℝ) ≤ ((6 * L : ℕ) : ℝ) ^ ((2 : ℝ) / 5) := by
      have h := Real.rpow_le_rpow (by positivity) hpow_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)
      rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ)),
        show (5 : ℝ) * ((2 : ℝ) / 5) = 2 by ring] at h
    have hM_sq : (M : ℝ) ≤ (M : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    have hw_r : (2 : ℝ) ≤ (w : ℝ) :=
      hεM.trans ((mul_le_mul_of_nonneg_left (hM_sq.trans hrpow) hε0.le).trans hw_lo)
    exact_mod_cast hw_r
  refine ⟨w, hw2, hw_lo, hw_hi, fun {pG} hle ξ ↦
    ⟨fun z hz ↦ ⟨fun k hk ↦ quenchedMeasure_real_ladderEvent_ge hε0 hε1 hcrit hle ξ hz hk,
      fun N hodd hN ↦ quenchedMeasure_real_ladderEvent_odd_ge hε0 hε1 hcrit hle ξ hz hodd hN⟩,
    fun β X v ↦ quenchedMeasure_real_renormVertexOpen_ge hε0 hε1 hcrit hle ξ β X v⟩⟩

end LadderCost

end Papers.arxiv_2610_18312
