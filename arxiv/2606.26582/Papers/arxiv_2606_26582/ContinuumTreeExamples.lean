module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.ContinuumTree

/-!
# Section 7 Piecewise-Linear Continuum Tree Examples

Formalization of Examples 1–3 of Section 7 of Shravan Luckraz,
"Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`):
- Example 1 (`zeroExcursion`): degenerate single-point tree isometric to `PUnit`.
- Example 2 (`singlePeakExcursion`): single-peak excursion isometric to `[0, 1]` via
  `singlePeakIso`.
- Example 3 (`literalTwoPeak_inconsistent`, `twoPeakExcursion`, `three_components_of_interior_dip`,
  `twoPeak_dip_separates`, `twoPeakZeroDipExcursion`, `twoPeakZeroDipIso`,
  `twoPeakZeroDip_separates_two`): two-peak excursion showing inconsistency of the literal middle
  branch at `1/4, 3/4`, degree `≥ 3` at a positive interior dip, and degree `2` at a zero dip.

Example 4 (`threeArmExcursion`) is in `Papers/arxiv_2606_26582/ThreeArmStarExample.lean`.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

section PiecewiseLinearExamples

private lemma mem_uIcc_val {s t u : Icc (0 : ℝ) 1} (hu : u ∈ uIcc s t) :
    min s.1 t.1 ≤ u.1 ∧ u.1 ≤ max s.1 t.1 := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at hu; exact ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_right _ _)⟩
  · rw [uIcc_of_ge h] at hu; exact ⟨(min_le_right _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩

private lemma excursionMin_eq_min_of_tent (g : ExcursionFn) {a b α₁ β₁ α₂ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : α₂ ≤ 0) {s t : Icc (0 : ℝ) 1}
    (hs : s.1 ∈ Icc a b) (ht : t.1 ∈ Icc a b)
    (hform : ∀ u : Icc (0 : ℝ) 1, u.1 ∈ Icc a b →
      g u = min (α₁ * u.1 + β₁) (α₂ * u.1 + β₂)) :
    excursionMin g s t = min (g s) (g t) := by
  refine le_antisymm (le_min (excursionMin_le_left g s t) (excursionMin_le_right g s t))
    (le_excursionMin g fun u hu ↦ ?_)
  obtain ⟨hu1, hu2⟩ := mem_uIcc_val hu
  have hu_ab : u.1 ∈ Icc a b := ⟨(le_min hs.1 ht.1).trans hu1, hu2.trans (max_le hs.2 ht.2)⟩
  have hmin1 : min (g s) (g t) ≤ α₁ * min s.1 t.1 + β₁ := by
    rcases le_total s.1 t.1 with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans ((hform s hs).symm ▸ min_le_left _ _)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans ((hform t ht).symm ▸ min_le_left _ _)
  have hmin2 : min (g s) (g t) ≤ α₂ * max s.1 t.1 + β₂ := by
    rcases le_total s.1 t.1 with h | h
    · rw [max_eq_right h]; exact (min_le_right _ _).trans ((hform t ht).symm ▸ min_le_right _ _)
    · rw [max_eq_left h]; exact (min_le_left _ _).trans ((hform s hs).symm ▸ min_le_right _ _)
  rw [hform u hu_ab]
  exact le_min (hmin1.trans (by nlinarith)) (hmin2.trans (by nlinarith))

/-! ### Example 1: Zero excursion (degenerate one-point tree) -/

/-- Constant zero excursion function $g(t) = 0$. -/
def zeroExcursion : ExcursionFn where
  toFun _ := 0
  continuous_toFun := continuous_const
  nonneg _ := le_rfl
  map_zero := rfl
  map_one := rfl

/-- Evaluation of `zeroExcursion`. -/
@[simp, grind =] theorem zeroExcursion_apply (t : Icc (0 : ℝ) 1) : zeroExcursion t = 0 := by
  unfold zeroExcursion; rfl

/-- The zero excursion tree `ExcursionTree zeroExcursion` is a singleton (`Subsingleton`). -/
theorem subsingleton_excursionTree_zeroExcursion :
    Subsingleton (ExcursionTree zeroExcursion) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨s, rfl⟩ := surjective_excursionProj zeroExcursion x
  obtain ⟨t, rfl⟩ := surjective_excursionProj zeroExcursion y
  rw [excursionProj_eq_iff, excursionDist_def]
  have hmin : excursionMin zeroExcursion s t = 0 := le_antisymm
    (by simpa using excursionMin_le_left zeroExcursion s t)
    (excursionMin_nonneg zeroExcursion s t)
  simp [hmin]

/-- `ExcursionTree zeroExcursion` is isometric to `PUnit`. -/
theorem nonempty_excursionTree_zeroExcursion_isometryEquiv_punit :
    Nonempty (ExcursionTree zeroExcursion ≃ᵢ PUnit) := by
  have := subsingleton_excursionTree_zeroExcursion
  exact ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ excursionRoot zeroExcursion,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
    Isometry.of_dist_eq fun x y ↦ by rw [Subsingleton.elim x y, dist_self, dist_self]⟩⟩

/-! ### Example 2: Single-peak excursion (isometric to `[0, 1]`) -/

/-- Piecewise-linear single-peak excursion $g(t) = 2 \min(t, 1 - t)$ with peak $1$ at
$t = 1/2$. -/
def singlePeakExcursion : ExcursionFn where
  toFun t := 2 * min t.1 (1 - t.1)
  continuous_toFun := continuous_const.mul
    (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val))
  nonneg t := mul_nonneg (by norm_num) (le_min t.2.1 (sub_nonneg.mpr t.2.2))
  map_zero := by norm_num
  map_one := by norm_num

/-- Evaluation of `singlePeakExcursion`. -/
@[simp, grind =] theorem singlePeakExcursion_apply (t : Icc (0 : ℝ) 1) :
    singlePeakExcursion t = 2 * min t.1 (1 - t.1) := by unfold singlePeakExcursion; rfl

/-- Left branch formula $g(t) = 2t$ for $t \le 1/2$. -/
theorem singlePeakExcursion_eq_left {t : Icc (0 : ℝ) 1} (ht : t.1 ≤ 1 / 2) :
    singlePeakExcursion t = 2 * t.1 := by
  rw [singlePeakExcursion_apply, min_eq_left (by linarith)]

/-- Right branch formula $g(t) = 2(1 - t)$ for $1/2 \le t$. -/
theorem singlePeakExcursion_eq_right {t : Icc (0 : ℝ) 1} (ht : 1 / 2 ≤ t.1) :
    singlePeakExcursion t = 2 * (1 - t.1) := by
  rw [singlePeakExcursion_apply, min_eq_right (by linarith)]

/-- Upper bound `singlePeakExcursion t ≤ 1`. -/
theorem singlePeakExcursion_le_one (t : Icc (0 : ℝ) 1) : singlePeakExcursion t ≤ 1 := by
  rw [singlePeakExcursion_apply]; linarith [min_le_left t.1 (1 - t.1), min_le_right t.1 (1 - t.1)]

/-- Unique maximum at $t = 1/2$: `singlePeakExcursion t = 1 ↔ t.1 = 1 / 2`. -/
theorem singlePeakExcursion_eq_one_iff (t : Icc (0 : ℝ) 1) :
    singlePeakExcursion t = 1 ↔ t.1 = 1 / 2 := by
  rw [singlePeakExcursion_apply]
  exact ⟨fun h ↦ by linarith [min_le_left t.1 (1 - t.1), min_le_right t.1 (1 - t.1)],
    fun h ↦ by rw [h]; norm_num⟩

private lemma excursionDist_singlePeak (s t : Icc (0 : ℝ) 1) :
    excursionDist singlePeakExcursion s t = |singlePeakExcursion s - singlePeakExcursion t| := by
  have hmin : excursionMin singlePeakExcursion s t =
      min (singlePeakExcursion s) (singlePeakExcursion t) :=
    excursionMin_eq_min_of_tent singlePeakExcursion (a := 0) (b := 1)
      (α₁ := 2) (β₁ := 0) (α₂ := -2) (β₂ := 2) (by norm_num) (by norm_num) s.2 t.2
      fun u _ ↦ by rw [singlePeakExcursion_apply]; rcases le_total u.1 (1 - u.1) with h | h <;>
        [rw [min_eq_left h, min_eq_left (by linarith)];
         rw [min_eq_right h, min_eq_right (by linarith)]] <;> ring
  rw [excursionDist_def, hmin]
  rcases le_total (singlePeakExcursion s) (singlePeakExcursion t) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Explicit isometric equivalence `ExcursionTree singlePeakExcursion ≃ᵢ Set.Icc (0 : ℝ) 1`. -/
noncomputable def singlePeakIso : ExcursionTree singlePeakExcursion ≃ᵢ Icc (0 : ℝ) 1 := by
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦
    ⟨singlePeakExcursion t, singlePeakExcursion.apply_nonneg _, singlePeakExcursion_le_one _⟩
  have hf_eq : ∀ s t : Icc (0 : ℝ) 1,
      dist (f s) (f t) = excursionDist singlePeakExcursion s t := fun s t ↦ by
    change dist (singlePeakExcursion s) (singlePeakExcursion t) =
      excursionDist singlePeakExcursion s t
    rw [Real.dist_eq, excursionDist_singlePeak]
  let toFun : ExcursionTree singlePeakExcursion → Icc (0 : ℝ) 1 :=
    ExcursionTree.lift f fun s t h ↦ dist_eq_zero.mp ((hf_eq s t).trans h)
  let invFun : Icc (0 : ℝ) 1 → ExcursionTree singlePeakExcursion := fun y ↦
    excursionProj singlePeakExcursion ⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
  have hiso : Isometry toFun := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨s, rfl⟩ := surjective_excursionProj singlePeakExcursion x
    obtain ⟨t, rfl⟩ := surjective_excursionProj singlePeakExcursion y
    dsimp [toFun]
    rw [ExcursionTree.lift_excursionProj, ExcursionTree.lift_excursionProj, dist_excursionProj]
    exact hf_eq s t
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    dsimp [invFun, toFun]
    rw [ExcursionTree.lift_excursionProj]
    ext; change singlePeakExcursion ⟨y.1 / 2, _⟩ = y.1
    rw [singlePeakExcursion_eq_left (by linarith [y.2.2])]; ring
  exact ⟨⟨toFun, invFun, fun x ↦ hiso.injective (hright (toFun x)), hright⟩, hiso⟩

/-- `ExcursionTree singlePeakExcursion` is isometric to the unit interval `[0, 1]`. -/
theorem nonempty_excursionTree_singlePeak_isometryEquiv_Icc :
    Nonempty (ExcursionTree singlePeakExcursion ≃ᵢ Icc (0 : ℝ) 1) := ⟨singlePeakIso⟩

/-- Every interior point of `ExcursionTree singlePeakExcursion` separates the complement into
two nonempty disjoint open intervals. -/
theorem singlePeak_interior_separates {x : ExcursionTree singlePeakExcursion}
    (hx0 : x ≠ excursionRoot singlePeakExcursion)
    (hx1 : x ≠ excursionProj singlePeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩) :
    ∃ U V : Set (ExcursionTree singlePeakExcursion),
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U ∪ V = {x}ᶜ := by
  have hproj : ∀ t : Icc (0 : ℝ) 1,
      (singlePeakIso (excursionProj singlePeakExcursion t)).1 = singlePeakExcursion t := fun t ↦ by
    change (ExcursionTree.lift (β := Icc (0 : ℝ) 1) _ _
      (excursionProj singlePeakExcursion t)).1 = _
    rw [ExcursionTree.lift_excursionProj]
  have h0 : (singlePeakIso (excursionRoot singlePeakExcursion)).1 = 0 := by
    rw [excursionRoot_def, hproj]; simp
  have h1 : (singlePeakIso
      (excursionProj singlePeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩)).1 = 1 := by
    rw [hproj]; simp; norm_num
  have ha0 : 0 < (singlePeakIso x).1 := lt_of_le_of_ne (singlePeakIso x).2.1
    (fun h ↦ hx0 (singlePeakIso.injective (Subtype.ext (h.symm.trans h0.symm))))
  have ha1 : (singlePeakIso x).1 < 1 := lt_of_le_of_ne (singlePeakIso x).2.2
    (fun h ↦ hx1 (singlePeakIso.injective (Subtype.ext (h.trans h1.symm))))
  have hcont : Continuous (fun y ↦ (singlePeakIso y).1) :=
    continuous_subtype_val.comp singlePeakIso.continuous
  refine ⟨{y | (singlePeakIso y).1 < (singlePeakIso x).1},
    {y | (singlePeakIso x).1 < (singlePeakIso y).1},
    isOpen_Iio.preimage hcont, isOpen_Ioi.preimage hcont,
    ⟨excursionRoot singlePeakExcursion, by change _ < _; linarith⟩,
    ⟨excursionProj singlePeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩,
      by change _ < _; linarith⟩,
    Set.disjoint_left.mpr (fun y (hyU : _ < _) (hyV : _ < _) ↦ by linarith), ?_⟩
  ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨by rintro (hy | hy) rfl <;> exact lt_irrefl _ hy,
    fun hne ↦ lt_or_gt_of_ne fun h ↦ hne (singlePeakIso.injective (Subtype.ext h))⟩

/-! ### Example 3: Two-peak excursion with interior dip -/

/-- The literal piecewise specification in Example 3 of Section 7 (`4t` on `[0, 1/4]`,
`1 - 2|t - 1/2|` on `[1/4, 3/4]`, `4(1 - t)` on `[3/4, 1]`) is inconsistent at `t = 1/4`
and `t = 3/4`. -/
theorem literalTwoPeak_inconsistent :
    ¬ ∃ g : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), g t = 4 * t) ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), g t = 1 - 2 * |t - 1 / 2|) ∧
      (∀ t ∈ Icc (3 / 4 : ℝ) 1, g t = 4 * (1 - t)) := by
  rintro ⟨g, h1, h2, -⟩
  have ha := h1 (1 / 4) ⟨by norm_num, le_rfl⟩; have hb := h2 (1 / 4) ⟨le_rfl, by norm_num⟩
  norm_num at ha hb; linarith

private noncomputable def veeRaw (d t : ℝ) : ℝ :=
  min (4 * t) (min (d + (4 - 4 * d) * |t - 1 / 2|) (4 * (1 - t)))

private lemma veeRaw_eq_left {d t : ℝ} (hd1 : d ≤ 1) (ht : t ≤ 1 / 4) :
    veeRaw d t = 4 * t := by
  rw [veeRaw, abs_of_nonpos (by linarith)]
  exact min_eq_left (le_min (by nlinarith) (by linarith))

private lemma veeRaw_eq_mid {d t : ℝ} (hd1 : d ≤ 1) (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    veeRaw d t = d + (4 - 4 * d) * |t - 1 / 2| := by
  have habs : |t - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [veeRaw, min_eq_right (min_le_of_left_le (by nlinarith)), min_eq_left (by nlinarith)]

private lemma veeRaw_eq_right {d t : ℝ} (hd1 : d ≤ 1) (ht : 3 / 4 ≤ t) :
    veeRaw d t = 4 * (1 - t) := by
  rw [veeRaw, abs_of_nonneg (by linarith)]
  exact (min_eq_right (min_le_of_right_le (by linarith))).trans (min_eq_right (by nlinarith))

private noncomputable def veeExcursion (d : ℝ) (_hd0 : 0 ≤ d) (hd1 : d ≤ 1) : ExcursionFn where
  toFun t := veeRaw d t.1
  continuous_toFun := ((continuous_const.mul continuous_id).min
    ((continuous_const.add (continuous_const.mul
      (continuous_abs.comp (continuous_id.sub continuous_const)))).min
      (continuous_const.mul (continuous_const.sub continuous_id)))).comp continuous_subtype_val
  nonneg t := by
    rcases le_total t.1 (1 / 4) with h1 | h1
    · rw [veeRaw_eq_left hd1 h1]; linarith [t.2.1]
    · rcases le_total t.1 (3 / 4) with h2 | h2
      · rw [veeRaw_eq_mid hd1 h1 h2]; nlinarith [abs_nonneg (t.1 - 1 / 2)]
      · rw [veeRaw_eq_right hd1 h2]; linarith [t.2.2]
  map_zero := by change veeRaw d 0 = 0; rw [veeRaw_eq_left hd1 (by norm_num)]; norm_num
  map_one := by change veeRaw d 1 = 0; rw [veeRaw_eq_right hd1 (by norm_num)]; norm_num

private lemma veeExcursion_le_one {d : ℝ} (_hd0 : 0 ≤ d) (hd1 : d ≤ 1) (t : Icc (0 : ℝ) 1) :
    veeExcursion d _hd0 hd1 t ≤ 1 := by
  change veeRaw d t.1 ≤ 1
  rcases le_total t.1 (1 / 4) with h1 | h1
  · rw [veeRaw_eq_left hd1 h1]; linarith
  · rcases le_total t.1 (3 / 4) with h2 | h2
    · rw [veeRaw_eq_mid hd1 h1 h2]
      have habs : |t.1 - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    · rw [veeRaw_eq_right hd1 h2]; linarith

private lemma veeExcursion_min_left {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {s t : Icc (0 : ℝ) 1} (hs : s.1 ≤ 1 / 2) (ht : t.1 ≤ 1 / 2) :
    excursionMin (veeExcursion d hd0 hd1) s t =
      min (veeExcursion d hd0 hd1 s) (veeExcursion d hd0 hd1 t) :=
  excursionMin_eq_min_of_tent (veeExcursion d hd0 hd1) (a := 0) (b := 1 / 2)
    (α₁ := 4) (β₁ := 0) (α₂ := 4 * d - 4) (β₂ := 2 - d) (by norm_num) (by linarith)
    ⟨s.2.1, hs⟩ ⟨t.2.1, ht⟩ fun u hu ↦ by
      change veeRaw d u.1 = _
      rcases le_total u.1 (1 / 4) with h | h
      · rw [veeRaw_eq_left hd1 h, min_eq_left (by nlinarith)]; ring
      · rw [veeRaw_eq_mid hd1 h (hu.2.trans (by norm_num)),
          abs_of_nonpos (by linarith [hu.2]), min_eq_right (by nlinarith)]; ring

private lemma veeExcursion_min_right {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {s t : Icc (0 : ℝ) 1} (hs : 1 / 2 ≤ s.1) (ht : 1 / 2 ≤ t.1) :
    excursionMin (veeExcursion d hd0 hd1) s t =
      min (veeExcursion d hd0 hd1 s) (veeExcursion d hd0 hd1 t) :=
  excursionMin_eq_min_of_tent (veeExcursion d hd0 hd1) (a := 1 / 2) (b := 1)
    (α₁ := 4 - 4 * d) (β₁ := 3 * d - 2) (α₂ := -4) (β₂ := 4) (by linarith) (by norm_num)
    ⟨hs, s.2.2⟩ ⟨ht, t.2.2⟩ fun u hu ↦ by
      change veeRaw d u.1 = _
      rcases le_total u.1 (3 / 4) with h | h
      · rw [veeRaw_eq_mid hd1 ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hu.1) h,
          abs_of_nonneg (by linarith [hu.1]), min_eq_left (by nlinarith)]; ring
      · rw [veeRaw_eq_right hd1 h, min_eq_right (by nlinarith)]; ring

/-- Continuous repaired two-peak excursion matching the graphical description in Example 3:
rises linearly from `0` to peak `1` at `1/4`, dips linearly to interior local minimum `1/2` at
`1/2`, rises to peak `1` at `3/4`, and falls to `0` at `1`. -/
noncomputable def twoPeakExcursion : ExcursionFn :=
  veeExcursion (1 / 2) (by norm_num) (by norm_num)

/-- Evaluation of `twoPeakExcursion`. -/
@[simp, grind =] theorem twoPeakExcursion_apply (t : Icc (0 : ℝ) 1) :
    twoPeakExcursion t =
      min (4 * t.1) (min (1 / 2 + 2 * |t.1 - 1 / 2|) (4 * (1 - t.1))) := by
  unfold twoPeakExcursion veeExcursion veeRaw; norm_num

private noncomputable def twoPeakQuarter : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def twoPeakHalf : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def twoPeakThreeQuarter : Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩

private lemma twoPeakExcursion_ge_half {t : Icc (0 : ℝ) 1}
    (ht1 : 1 / 8 ≤ t.1) (ht2 : t.1 ≤ 7 / 8) : 1 / 2 ≤ twoPeakExcursion t := by
  change 1 / 2 ≤ veeRaw (1 / 2) t.1
  rcases le_total t.1 (1 / 4) with h1 | h1
  · rw [veeRaw_eq_left (by norm_num) h1]; linarith
  · rcases le_total t.1 (3 / 4) with h2 | h2
    · rw [veeRaw_eq_mid (by norm_num) h1 h2]; linarith [abs_nonneg (t.1 - 1 / 2)]
    · rw [veeRaw_eq_right (by norm_num) h2]; linarith

private lemma twoPeakExcursion_quarter : twoPeakExcursion twoPeakQuarter = 1 := by
  change veeRaw (1 / 2) (1 / 4) = 1; rw [veeRaw_eq_left (by norm_num) le_rfl]; norm_num

private lemma twoPeakExcursion_half : twoPeakExcursion twoPeakHalf = 1 / 2 := by
  change veeRaw (1 / 2) (1 / 2) = 1 / 2
  rw [veeRaw_eq_mid (by norm_num) (by norm_num) (by norm_num)]; norm_num

private lemma twoPeakExcursion_threeQuarter : twoPeakExcursion twoPeakThreeQuarter = 1 := by
  change veeRaw (1 / 2) (3 / 4) = 1; rw [veeRaw_eq_right (by norm_num) le_rfl]; norm_num

private lemma excursionMin_twoPeak_ge_half {s t : Icc (0 : ℝ) 1}
    (hs1 : 1 / 8 ≤ s.1) (hs2 : s.1 ≤ 7 / 8) (ht1 : 1 / 8 ≤ t.1) (ht2 : t.1 ≤ 7 / 8)
    (hmem : twoPeakHalf ∈ uIcc s t) : excursionMin twoPeakExcursion s t = 1 / 2 := by
  refine le_antisymm (twoPeakExcursion_half ▸ excursionMin_le_of_mem_uIcc _ hmem)
    (le_excursionMin _ fun u hu ↦ ?_)
  obtain ⟨hu1, hu2⟩ := mem_uIcc_val hu
  exact twoPeakExcursion_ge_half ((le_min hs1 ht1).trans hu1) (hu2.trans (max_le hs2 ht2))

private lemma mem_uIcc_quarter_threeQuarter :
    twoPeakHalf ∈ uIcc twoPeakQuarter twoPeakThreeQuarter :=
  uIcc_of_le (show twoPeakQuarter ≤ twoPeakThreeQuarter by change (1 / 4 : ℝ) ≤ 3 / 4; norm_num) ▸
    ⟨by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num, by change (1 / 2 : ℝ) ≤ 3 / 4; norm_num⟩

/-- Every geodesic in `ExcursionTree twoPeakExcursion` between the left peak `[1/4]` and the
right peak `[3/4]` passes through the interior dip `[1/2]`. -/
theorem twoPeak_geodesic_passes_through_half {γ : ℝ → ExcursionTree twoPeakExcursion}
    (hγ : TauCeti.IsGeodesicSegment γ
      (excursionProj twoPeakExcursion ⟨1 / 4, by norm_num, by norm_num⟩)
      (excursionProj twoPeakExcursion ⟨3 / 4, by norm_num, by norm_num⟩)) :
    excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩ ∈ γ '' Icc (0 : ℝ) 1 := by
  rw [IsRealTree.image_Icc_eq_metricSegment hγ, Metric.mem_metricSegment_iff]
  change dist (excursionProj twoPeakExcursion twoPeakQuarter)
        (excursionProj twoPeakExcursion twoPeakHalf) +
      dist (excursionProj twoPeakExcursion twoPeakHalf)
        (excursionProj twoPeakExcursion twoPeakThreeQuarter) =
    dist (excursionProj twoPeakExcursion twoPeakQuarter)
      (excursionProj twoPeakExcursion twoPeakThreeQuarter)
  have hm1 : excursionMin twoPeakExcursion twoPeakQuarter twoPeakHalf = 1 / 2 :=
    excursionMin_twoPeak_ge_half (by norm_num [twoPeakQuarter]) (by norm_num [twoPeakQuarter])
      (by norm_num [twoPeakHalf]) (by norm_num [twoPeakHalf]) right_mem_uIcc
  have hm2 : excursionMin twoPeakExcursion twoPeakHalf twoPeakThreeQuarter = 1 / 2 :=
    excursionMin_twoPeak_ge_half (by norm_num [twoPeakHalf]) (by norm_num [twoPeakHalf])
      (by norm_num [twoPeakThreeQuarter]) (by norm_num [twoPeakThreeQuarter]) left_mem_uIcc
  have hm3 : excursionMin twoPeakExcursion twoPeakQuarter twoPeakThreeQuarter = 1 / 2 :=
    excursionMin_twoPeak_ge_half (by norm_num [twoPeakQuarter]) (by norm_num [twoPeakQuarter])
      (by norm_num [twoPeakThreeQuarter]) (by norm_num [twoPeakThreeQuarter])
      mem_uIcc_quarter_threeQuarter
  simp only [dist_excursionProj, excursionDist_def, twoPeakExcursion_quarter,
    twoPeakExcursion_half, twoPeakExcursion_threeQuarter, hm1, hm2, hm3]
  norm_num

private lemma gromovProduct_excursionProj (g : ExcursionFn) (c a t : Icc (0 : ℝ) 1) :
    gromovProduct (excursionProj g c) (excursionProj g a) (excursionProj g t) =
      g c + excursionMin g a t - excursionMin g c a - excursionMin g c t := by
  rw [gromovProduct_eq, dist_excursionProj, dist_excursionProj, dist_excursionProj,
    excursionDist_def, excursionDist_def, excursionDist_def]; ring

private lemma gromovProduct_root_proj (g : ExcursionFn) (c t : Icc (0 : ℝ) 1) :
    gromovProduct (excursionProj g c) (excursionRoot g) (excursionProj g t) =
      g c - excursionMin g c t := by
  rw [excursionRoot_def, gromovProduct_excursionProj, excursionMin_comm g c 0,
    excursionMin_zero_left, excursionMin_zero_left]; ring

private lemma gromovProduct_root_self (g : ExcursionFn) (c : Icc (0 : ℝ) 1) :
    gromovProduct (excursionProj g c) (excursionRoot g) (excursionRoot g) = g c := by
  rw [excursionRoot_def, gromovProduct_excursionProj, excursionMin_self, g.apply_zero,
    excursionMin_comm g c 0, excursionMin_zero_left]; ring

private lemma gromovProduct_excursion_branch_disjoint {g : ExcursionFn}
    {p z₁ z₂ : ExcursionTree g} (hz : gromovProduct p z₁ z₂ = 0) :
    Disjoint {y | 0 < gromovProduct p z₁ y} {y | 0 < gromovProduct p z₂ y} := by
  rw [Set.disjoint_left]; intro y (hy₁ : 0 < _) (hy₂ : 0 < _)
  have hmin := IsRealTree.min_le_gromovProduct p z₁ y z₂
  rw [gromovProduct_comm p y z₂, hz] at hmin; linarith [lt_min hy₁ hy₂]

private lemma continuous_gromovProduct_left {X : Type*} [PseudoMetricSpace X] (p z : X) :
    Continuous (fun y ↦ gromovProduct p z y) := by
  have hfun : (fun y ↦ gromovProduct p z y) = fun y ↦ (dist p z + dist p y - dist z y) / 2 := by
    ext y; exact gromovProduct_eq p z y
  rw [hfun]
  exact ((continuous_const.add (continuous_const.dist continuous_id)).sub
    (continuous_const.dist continuous_id)).div_const 2

/-- General branching theorem for positive interior valleys: if `0 < g c`, $a < c < b$,
$m_g(a, c) = g(c) < g(a)$, and $m_g(c, b) = g(c) < g(b)$, then `[c]` separates `T_g \ {[c]}`
into at least three nonempty, open, pairwise disjoint components (containing `[0]`, `[a]`, and
`[b]`), so a positive interior local minimum always has degree $\ge 3$ rather than degree $2$. -/
theorem three_components_of_interior_dip (g : ExcursionFn) {a c b : Icc (0 : ℝ) 1}
    (hac : a < c) (hcb : c < b) (hc : 0 < g c)
    (hmac : excursionMin g a c = g c) (hmcb : excursionMin g c b = g c)
    (hga : g c < g a) (hgb : g c < g b) :
    ∃ U₀ U₁ U₂ : Set (ExcursionTree g),
      IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      excursionRoot g ∈ U₀ ∧ excursionProj g a ∈ U₁ ∧ excursionProj g b ∈ U₂ ∧
      Disjoint U₀ U₁ ∧ Disjoint U₀ U₂ ∧ Disjoint U₁ U₂ ∧
      excursionProj g c ∉ U₀ ∧ excursionProj g c ∉ U₁ ∧ excursionProj g c ∉ U₂ := by
  let p := excursionProj g c; let r := excursionRoot g
  let xa := excursionProj g a; let xb := excursionProj g b
  have hmca : excursionMin g c a = g c := (excursionMin_comm g c a).trans hmac
  have hmab : excursionMin g a b = g c := le_antisymm
    (excursionMin_le_of_mem_uIcc g (uIcc_of_le (hac.trans hcb).le ▸ ⟨hac.le, hcb.le⟩))
    (by simpa [hmac, hmcb] using min_excursionMin_le g a c b)
  have hgp_ra : gromovProduct p r xa = 0 := by
    dsimp [p, r, xa]; rw [gromovProduct_root_proj, hmca, sub_self]
  have hgp_rb : gromovProduct p r xb = 0 := by
    dsimp [p, r, xb]; rw [gromovProduct_root_proj, hmcb, sub_self]
  have hgp_ab : gromovProduct p xa xb = 0 := by
    dsimp [p, xa, xb]; rw [gromovProduct_excursionProj, hmca, hmcb, hmab]; ring
  refine ⟨{y | 0 < gromovProduct p r y}, {y | 0 < gromovProduct p xa y},
    {y | 0 < gromovProduct p xb y},
    isOpen_Ioi.preimage (continuous_gromovProduct_left p r),
    isOpen_Ioi.preimage (continuous_gromovProduct_left p xa),
    isOpen_Ioi.preimage (continuous_gromovProduct_left p xb),
    by change 0 < gromovProduct p r r; dsimp [p, r]; rw [gromovProduct_root_self]; exact hc,
    by change 0 < gromovProduct p xa xa
       dsimp [p, xa]; rw [gromovProduct_excursionProj, excursionMin_self, hmca]; linarith,
    by change 0 < gromovProduct p xb xb
       dsimp [p, xb]; rw [gromovProduct_excursionProj, excursionMin_self, hmcb]; linarith,
    gromovProduct_excursion_branch_disjoint hgp_ra,
    gromovProduct_excursion_branch_disjoint hgp_rb,
    gromovProduct_excursion_branch_disjoint hgp_ab,
    by change ¬ 0 < gromovProduct p r p; simp,
    by change ¬ 0 < gromovProduct p xa p; simp,
    by change ¬ 0 < gromovProduct p xb p; simp⟩

private lemma excursionMin_twoPeak_root {t : Icc (0 : ℝ) 1} (ht : t.1 < 1 / 8 ∨ 7 / 8 < t.1) :
    excursionMin twoPeakExcursion t twoPeakHalf = twoPeakExcursion t := by
  refine le_antisymm (excursionMin_le_left _ _ _) (le_excursionMin _ fun u hu ↦ ?_)
  rcases ht with htL | htR
  · rw [uIcc_of_le (show t ≤ twoPeakHalf by change t.1 ≤ 1 / 2; linarith)] at hu
    have htw : twoPeakExcursion t = 4 * t.1 := veeRaw_eq_left (by norm_num) (by linarith)
    rcases le_total u.1 (1 / 4) with hu1 | hu1
    · have huw : twoPeakExcursion u = 4 * u.1 := veeRaw_eq_left (by norm_num) hu1
      have htu : t.1 ≤ u.1 := hu.1; linarith
    · exact (by linarith : twoPeakExcursion t ≤ 1 / 2).trans
        (twoPeakExcursion_ge_half (by linarith) (by have : u.1 ≤ 1 / 2 := hu.2; linarith))
  · rw [uIcc_of_ge (show twoPeakHalf ≤ t by change 1 / 2 ≤ t.1; linarith)] at hu
    have htw : twoPeakExcursion t = 4 * (1 - t.1) := veeRaw_eq_right (by norm_num) (by linarith)
    rcases le_total u.1 (3 / 4) with hu1 | hu1
    · exact (by linarith : twoPeakExcursion t ≤ 1 / 2).trans
        (twoPeakExcursion_ge_half (by have : 1 / 2 ≤ u.1 := hu.1; linarith) (by linarith))
    · have huw : twoPeakExcursion u = 4 * (1 - u.1) := veeRaw_eq_right (by norm_num) hu1
      have hut : u.1 ≤ t.1 := hu.2; linarith

/-- In `ExcursionTree twoPeakExcursion`, removing the interior dip `[1/2]` separates the space
into three nonempty pairwise disjoint open subsets (root stem `[0]`, left peak `[1/4]`, right
peak `[3/4]`) covering `{[1/2]}ᶜ`, and in particular yields a two-set open separation between
`[1/4]` and `[3/4]`. -/
theorem twoPeak_dip_separates :
    ∃ U₀ U₁ U₂ : Set (ExcursionTree twoPeakExcursion),
      IsOpen U₀ ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      excursionRoot twoPeakExcursion ∈ U₀ ∧
      excursionProj twoPeakExcursion ⟨1 / 4, by norm_num, by norm_num⟩ ∈ U₁ ∧
      excursionProj twoPeakExcursion ⟨3 / 4, by norm_num, by norm_num⟩ ∈ U₂ ∧
      Disjoint U₀ U₁ ∧ Disjoint U₀ U₂ ∧ Disjoint U₁ U₂ ∧
      U₀ ∪ U₁ ∪ U₂ =
        ({excursionProj twoPeakExcursion ⟨1 / 2, by norm_num, by norm_num⟩}ᶜ) := by
  let p := excursionProj twoPeakExcursion twoPeakHalf
  let r := excursionRoot twoPeakExcursion
  let xa := excursionProj twoPeakExcursion twoPeakQuarter
  let xb := excursionProj twoPeakExcursion twoPeakThreeQuarter
  let U₀ : Set (ExcursionTree twoPeakExcursion) := {y | 0 < gromovProduct p r y}
  let U₁ : Set (ExcursionTree twoPeakExcursion) := {y | 0 < gromovProduct p xa y}
  let U₂ : Set (ExcursionTree twoPeakExcursion) := {y | 0 < gromovProduct p xb y}
  have hm_qh : excursionMin twoPeakExcursion twoPeakHalf twoPeakQuarter = 1 / 2 :=
    (excursionMin_comm _ _ _).trans <|
      excursionMin_twoPeak_ge_half (by norm_num [twoPeakQuarter]) (by norm_num [twoPeakQuarter])
        (by norm_num [twoPeakHalf]) (by norm_num [twoPeakHalf]) right_mem_uIcc
  have hm_ht : excursionMin twoPeakExcursion twoPeakHalf twoPeakThreeQuarter = 1 / 2 :=
    excursionMin_twoPeak_ge_half (by norm_num [twoPeakHalf]) (by norm_num [twoPeakHalf])
      (by norm_num [twoPeakThreeQuarter]) (by norm_num [twoPeakThreeQuarter]) left_mem_uIcc
  have hm_qt : excursionMin twoPeakExcursion twoPeakQuarter twoPeakThreeQuarter = 1 / 2 :=
    excursionMin_twoPeak_ge_half (by norm_num [twoPeakQuarter]) (by norm_num [twoPeakQuarter])
      (by norm_num [twoPeakThreeQuarter]) (by norm_num [twoPeakThreeQuarter])
      mem_uIcc_quarter_threeQuarter
  have hgp_ra : gromovProduct p r xa = 0 := by
    dsimp [p, r, xa]; rw [gromovProduct_root_proj, hm_qh, twoPeakExcursion_half]; ring
  have hgp_rb : gromovProduct p r xb = 0 := by
    dsimp [p, r, xb]; rw [gromovProduct_root_proj, hm_ht, twoPeakExcursion_half]; ring
  have hgp_ab : gromovProduct p xa xb = 0 := by
    dsimp [p, xa, xb]
    rw [gromovProduct_excursionProj, hm_qh, hm_ht, hm_qt, twoPeakExcursion_half]; ring
  refine ⟨U₀, U₁, U₂,
    isOpen_Ioi.preimage (continuous_gromovProduct_left p r),
    isOpen_Ioi.preimage (continuous_gromovProduct_left p xa),
    isOpen_Ioi.preimage (continuous_gromovProduct_left p xb),
    by change 0 < gromovProduct p r r
       dsimp [p, r]; rw [gromovProduct_root_self, twoPeakExcursion_half]; norm_num,
    by change 0 < gromovProduct p xa xa; dsimp [p, xa]
       rw [gromovProduct_excursionProj, excursionMin_self, hm_qh,
         twoPeakExcursion_quarter, twoPeakExcursion_half]; norm_num,
    by change 0 < gromovProduct p xb xb; dsimp [p, xb]
       rw [gromovProduct_excursionProj, excursionMin_self, hm_ht,
         twoPeakExcursion_threeQuarter, twoPeakExcursion_half]; norm_num,
    gromovProduct_excursion_branch_disjoint hgp_ra,
    gromovProduct_excursion_branch_disjoint hgp_rb,
    gromovProduct_excursion_branch_disjoint hgp_ab, ?_⟩
  ext y; change y ∈ U₀ ∪ U₁ ∪ U₂ ↔ y ≠ p
  refine ⟨by rintro ((hy | hy) | hy) rfl <;> simp_all [U₀, U₁, U₂], fun hne ↦ ?_⟩
  obtain ⟨t, rfl⟩ := surjective_excursionProj twoPeakExcursion y
  by_cases htail : t.1 < 1 / 8 ∨ 7 / 8 < t.1
  · left; left; change 0 < gromovProduct p r (excursionProj twoPeakExcursion t); dsimp [p, r]
    rw [gromovProduct_root_proj, excursionMin_comm, excursionMin_twoPeak_root htail,
      twoPeakExcursion_half]
    rcases htail with hL | hR
    · have : twoPeakExcursion t = 4 * t.1 := veeRaw_eq_left (by norm_num) (by linarith); linarith
    · have : twoPeakExcursion t = 4 * (1 - t.1) := veeRaw_eq_right (by norm_num) (by linarith)
      linarith
  · rw [not_or, not_lt, not_lt] at htail; obtain ⟨htL, htR⟩ := htail
    have hmin_half : excursionMin twoPeakExcursion twoPeakHalf t = 1 / 2 :=
      (excursionMin_comm _ _ _).trans <| excursionMin_twoPeak_ge_half htL htR
        (by norm_num [twoPeakHalf]) (by norm_num [twoPeakHalf]) right_mem_uIcc
    have hgt : 1 / 2 < twoPeakExcursion t := lt_of_le_of_ne (twoPeakExcursion_ge_half htL htR)
      fun heq ↦ hne (by
        rw [show p = excursionProj twoPeakExcursion twoPeakHalf from rfl, excursionProj_eq_iff,
          excursionDist_def, ← heq, twoPeakExcursion_half, excursionMin_comm, hmin_half]; ring)
    have hle1 : twoPeakExcursion t ≤ 1 := veeExcursion_le_one (by norm_num) (by norm_num) t
    rcases le_total t.1 (1 / 2) with htM | htM
    · left; right
      have hmin_q : excursionMin twoPeakExcursion twoPeakQuarter t =
          min (twoPeakExcursion twoPeakQuarter) (twoPeakExcursion t) :=
        veeExcursion_min_left (d := 1 / 2) (by norm_num) (by norm_num)
          (s := twoPeakQuarter) (t := t) (by norm_num [twoPeakQuarter]) htM
      change 0 < gromovProduct p xa (excursionProj twoPeakExcursion t); dsimp [p, xa]
      rw [gromovProduct_excursionProj, hm_qh, hmin_half, hmin_q,
        twoPeakExcursion_quarter, twoPeakExcursion_half, min_eq_right hle1]; linarith
    · right
      have hmin_t : excursionMin twoPeakExcursion twoPeakThreeQuarter t =
          min (twoPeakExcursion twoPeakThreeQuarter) (twoPeakExcursion t) :=
        veeExcursion_min_right (d := 1 / 2) (by norm_num) (by norm_num)
          (s := twoPeakThreeQuarter) (t := t) (by norm_num [twoPeakThreeQuarter]) htM
      change 0 < gromovProduct p xb (excursionProj twoPeakExcursion t); dsimp [p, xb]
      rw [gromovProduct_excursionProj, hm_ht, hmin_half, hmin_t,
        twoPeakExcursion_threeQuarter, twoPeakExcursion_half, min_eq_right hle1]; linarith

/-! ### Example 3b: Zero-dip two-peak excursion (genuine degree-2 cutpoint) -/

/-- Zero-dip variant of Example 3 where the interior valley reaches height `0` at `t = 1/2`,
so two excursions meet at `[1/2] = [0]` with genuine degree `2`. -/
noncomputable def twoPeakZeroDipExcursion : ExcursionFn :=
  veeExcursion 0 (by norm_num) (by norm_num)

/-- Evaluation of `twoPeakZeroDipExcursion`. -/
@[simp, grind =] theorem twoPeakZeroDipExcursion_apply (t : Icc (0 : ℝ) 1) :
    twoPeakZeroDipExcursion t =
      min (4 * t.1) (min (4 * |t.1 - 1 / 2|) (4 * (1 - t.1))) := by
  unfold twoPeakZeroDipExcursion veeExcursion veeRaw; norm_num

private lemma twoPeakZeroDip_half :
    twoPeakZeroDipExcursion ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  change veeRaw 0 (1 / 2) = 0
  rw [veeRaw_eq_mid (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Isometric equivalence `ExcursionTree twoPeakZeroDipExcursion ≃ᵢ Set.Icc (-1 : ℝ) 1`. -/
noncomputable def twoPeakZeroDipIso :
    ExcursionTree twoPeakZeroDipExcursion ≃ᵢ Icc (-1 : ℝ) 1 := by
  let valOf : Icc (0 : ℝ) 1 → ℝ := fun t ↦
    if t.1 ≤ 1 / 2 then -twoPeakZeroDipExcursion t else twoPeakZeroDipExcursion t
  have hval_mem : ∀ t : Icc (0 : ℝ) 1, valOf t ∈ Icc (-1 : ℝ) 1 := fun t ↦ by
    have h0 := twoPeakZeroDipExcursion.apply_nonneg t
    have h1 : twoPeakZeroDipExcursion t ≤ 1 := veeExcursion_le_one (by norm_num) (by norm_num) t
    dsimp [valOf]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hdist : ∀ s t : Icc (0 : ℝ) 1,
      |valOf s - valOf t| = excursionDist twoPeakZeroDipExcursion s t := by
    intro s t
    wlog hst : s ≤ t generalizing s t
    · rw [abs_sub_comm, excursionDist_comm]; exact this t s (le_of_not_ge hst)
    have hst1 : s.1 ≤ t.1 := hst; dsimp [valOf]
    by_cases hs : s.1 ≤ 1 / 2 <;> by_cases ht : t.1 ≤ 1 / 2 <;> simp only [hs, ht, ↓reduceIte]
    · have hmin_st : excursionMin twoPeakZeroDipExcursion s t =
          min (twoPeakZeroDipExcursion s) (twoPeakZeroDipExcursion t) :=
        veeExcursion_min_left (d := 0) (by norm_num) (by norm_num) hs ht
      rw [excursionDist_def, hmin_st]
      rcases le_total (twoPeakZeroDipExcursion s) (twoPeakZeroDipExcursion t) with h | h
      · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring
    · have hmem : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈ uIcc s t :=
        uIcc_of_le hst ▸ ⟨hs, le_of_not_ge ht⟩
      have hmin0 : excursionMin twoPeakZeroDipExcursion s t = 0 :=
        le_antisymm (twoPeakZeroDip_half ▸ excursionMin_le_of_mem_uIcc _ hmem)
          (excursionMin_nonneg _ _ _)
      rw [excursionDist_def, hmin0, abs_of_nonpos (by
        linarith [twoPeakZeroDipExcursion.apply_nonneg s, twoPeakZeroDipExcursion.apply_nonneg t])]
      ring
    · exact absurd (hst1.trans ht) hs
    · have hmin_st : excursionMin twoPeakZeroDipExcursion s t =
          min (twoPeakZeroDipExcursion s) (twoPeakZeroDipExcursion t) :=
        veeExcursion_min_right (d := 0) (by norm_num) (by norm_num)
          (le_of_not_ge hs) (le_of_not_ge ht)
      rw [excursionDist_def, hmin_st]
      rcases le_total (twoPeakZeroDipExcursion s) (twoPeakZeroDipExcursion t) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  let f : Icc (0 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t ↦ ⟨valOf t, hval_mem t⟩
  let toFun : ExcursionTree twoPeakZeroDipExcursion → Icc (-1 : ℝ) 1 :=
    ExcursionTree.lift f fun s t h ↦ dist_eq_zero.mp <| by
      change dist (valOf s) (valOf t) = 0
      rw [Real.dist_eq, hdist]; exact h
  let invFun : Icc (-1 : ℝ) 1 → ExcursionTree twoPeakZeroDipExcursion := fun y ↦
    if hy : y.1 ≤ 0 then
      excursionProj twoPeakZeroDipExcursion ⟨-y.1 / 4, by linarith [y.2.1], by linarith [y.2.1]⟩
    else
      excursionProj twoPeakZeroDipExcursion
        ⟨1 - y.1 / 4, by linarith [y.2.2], by linarith [y.2.2]⟩
  have hiso : Isometry toFun := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨s, rfl⟩ := surjective_excursionProj twoPeakZeroDipExcursion x
    obtain ⟨t, rfl⟩ := surjective_excursionProj twoPeakZeroDipExcursion y
    dsimp [toFun]
    rw [ExcursionTree.lift_excursionProj, ExcursionTree.lift_excursionProj, dist_excursionProj]
    change dist (valOf s) (valOf t) = excursionDist twoPeakZeroDipExcursion s t
    rw [Real.dist_eq, hdist]
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    dsimp [invFun, toFun]
    split_ifs with hy <;> rw [ExcursionTree.lift_excursionProj]
    · ext; dsimp [f, valOf]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [y.2.1] : -y.1 / 4 ≤ 1 / 2) h)]
      change -veeRaw 0 (-y.1 / 4) = y.1
      rw [veeRaw_eq_left (by norm_num) (by linarith [y.2.1])]; ring
    · ext; dsimp [f, valOf]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith [y.2.2]))]
      change veeRaw 0 (1 - y.1 / 4) = y.1
      rw [veeRaw_eq_right (by norm_num) (by linarith [y.2.2])]; ring
  exact ⟨⟨toFun, invFun, fun x ↦ hiso.injective (hright (toFun x)), hright⟩, hiso⟩

/-- In the zero-dip variant `ExcursionTree twoPeakZeroDipExcursion`, `[1/2]` separates
`T_g \ {[1/2]}` into exactly two nonempty, connected, disjoint open subsets containing `[1/4]`
and `[3/4]`. -/
theorem twoPeakZeroDip_separates_two :
    ∃ U V : Set (ExcursionTree twoPeakZeroDipExcursion),
      IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      excursionProj twoPeakZeroDipExcursion ⟨1 / 4, by norm_num, by norm_num⟩ ∈ U ∧
      excursionProj twoPeakZeroDipExcursion ⟨3 / 4, by norm_num, by norm_num⟩ ∈ V ∧
      U ∪ V = ({excursionProj twoPeakZeroDipExcursion ⟨1 / 2, by norm_num, by norm_num⟩}ᶜ) := by
  let p := excursionProj twoPeakZeroDipExcursion ⟨1 / 2, by norm_num, by norm_num⟩
  let q1 := excursionProj twoPeakZeroDipExcursion ⟨1 / 4, by norm_num, by norm_num⟩
  let q3 := excursionProj twoPeakZeroDipExcursion ⟨3 / 4, by norm_num, by norm_num⟩
  have hproj : ∀ t : Icc (0 : ℝ) 1,
      (twoPeakZeroDipIso (excursionProj twoPeakZeroDipExcursion t)).1 =
        if t.1 ≤ 1 / 2 then -twoPeakZeroDipExcursion t else twoPeakZeroDipExcursion t := fun t ↦ by
    change (ExcursionTree.lift (β := Icc (-1 : ℝ) 1) _ _
      (excursionProj twoPeakZeroDipExcursion t)).1 = _
    rw [ExcursionTree.lift_excursionProj]
  have hp0 : (twoPeakZeroDipIso p).1 = 0 := by
    rw [hproj, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), twoPeakZeroDip_half, neg_zero]
  let U : Set (ExcursionTree twoPeakZeroDipExcursion) := {y | (twoPeakZeroDipIso y).1 < 0}
  let V : Set (ExcursionTree twoPeakZeroDipExcursion) := {y | 0 < (twoPeakZeroDipIso y).1}
  have hcont : Continuous (fun y ↦ (twoPeakZeroDipIso y).1) :=
    continuous_subtype_val.comp twoPeakZeroDipIso.continuous
  have hq1 : q1 ∈ U := by
    change (twoPeakZeroDipIso (excursionProj twoPeakZeroDipExcursion _)).1 < 0
    rw [hproj]
    change (if (1 / 4 : ℝ) ≤ 1 / 2 then -veeRaw 0 (1 / 4) else veeRaw 0 (1 / 4)) < 0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h),
      veeRaw_eq_left (by norm_num) le_rfl]; norm_num
  have hq3 : q3 ∈ V := by
    change 0 < (twoPeakZeroDipIso (excursionProj twoPeakZeroDipExcursion _)).1
    rw [hproj]
    change 0 < (if (3 / 4 : ℝ) ≤ 1 / 2 then -veeRaw 0 (3 / 4) else veeRaw 0 (3 / 4))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
      veeRaw_eq_right (by norm_num) le_rfl]; norm_num
  let U' : Set (Icc (-1 : ℝ) 1) := {z | z.1 < 0}
  let V' : Set (Icc (-1 : ℝ) 1) := {z | 0 < z.1}
  have hU'_img : Subtype.val '' U' = Ico (-1 : ℝ) 0 := by
    ext x; simp only [U', Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc,
      Set.mem_Ico, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨⟨hx1, _⟩, hx0⟩ ↦ ⟨hx1, hx0⟩,
      fun ⟨hx1, hx0⟩ ↦ ⟨⟨hx1, hx0.le.trans zero_le_one⟩, hx0⟩⟩
  have hV'_img : Subtype.val '' V' = Ioc (0 : ℝ) 1 := by
    ext x; simp only [V', Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Icc,
      Set.mem_Ioc, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨⟨_, hx1⟩, hx0⟩ ↦ ⟨hx0, hx1⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx0.le, hx1⟩, hx0⟩⟩
  have hU_eq : twoPeakZeroDipIso.symm '' U' = U := by
    ext y; simp only [U, U', Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [← hy, twoPeakZeroDipIso.apply_symm_apply]; exact hz,
      fun hy ↦ ⟨twoPeakZeroDipIso y, hy, twoPeakZeroDipIso.symm_apply_apply y⟩⟩
  have hV_eq : twoPeakZeroDipIso.symm '' V' = V := by
    ext y; simp only [V, V', Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by rw [← hy, twoPeakZeroDipIso.apply_symm_apply]; exact hz,
      fun hy ↦ ⟨twoPeakZeroDipIso y, hy, twoPeakZeroDipIso.symm_apply_apply y⟩⟩
  refine ⟨U, V, isOpen_Iio.preimage hcont, isOpen_Ioi.preimage hcont,
    ⟨⟨q1, hq1⟩, hU_eq ▸ (IsInducing.subtypeVal.isPreconnected_image.mp
      (hU'_img ▸ isPreconnected_Ico)).image _ twoPeakZeroDipIso.symm.continuous.continuousOn⟩,
    ⟨⟨q3, hq3⟩, hV_eq ▸ (IsInducing.subtypeVal.isPreconnected_image.mp
      (hV'_img ▸ isPreconnected_Ioc)).image _ twoPeakZeroDipIso.symm.continuous.continuousOn⟩,
    Set.disjoint_left.mpr (fun y (hy1 : _ < 0) (hy2 : 0 < _) ↦ by linarith), hq1, hq3, ?_⟩
  ext y; simp only [U, V, Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro (hy | hy) rfl <;> linarith [hp0], fun hne ↦ lt_or_gt_of_ne fun h ↦
    hne (twoPeakZeroDipIso.injective (Subtype.ext (h.trans hp0.symm)))⟩

end PiecewiseLinearExamples

end Papers.arxiv_2606_26582
