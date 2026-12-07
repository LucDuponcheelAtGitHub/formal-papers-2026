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
# Section 7 Three-Arm Star Continuum Tree Example

Formalization of Example 4 of Section 7 of Shravan Luckraz,
"Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`):
- `threeArmExcursion`: three-arm triangular excursion function supported on `[0, 1/3]`,
  `[1/3, 2/3]`, and `[2/3, 1]`.
- `threeArmIso`, `nonempty_excursionTree_threeArm_isometryEquiv_starTree`: isometric equivalence
  between `ExcursionTree threeArmExcursion` and `Metric.StarTree (Fin 3)`.
- `threeArm_root_separates`: removing `excursionRoot threeArmExcursion` separates the tree into
  three nonempty, pairwise disjoint open arms.
-/

public section

namespace Papers.arxiv_2606_26582

open Filter Metric Set Topology

section ThreeArmStarExample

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

private noncomputable def threeArmRaw (t : ℝ) : ℝ :=
  max 0 (6 * min t (1 / 3 - t)) + max 0 (6 * min (t - 1 / 3) (2 / 3 - t)) +
    max 0 (6 * min (t - 2 / 3) (1 - t))

private lemma threeArmRaw_eq_arm0 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    threeArmRaw t = 6 * min t (1 / 3 - t) := by
  have h1 : 0 ≤ 6 * min t (1 / 3 - t) := by linarith [le_min ht0 (by linarith : 0 ≤ 1 / 3 - t)]
  have h2 : 6 * min (t - 1 / 3) (2 / 3 - t) ≤ 0 := by linarith [min_le_left (t - 1 / 3) (2 / 3 - t)]
  have h3 : 6 * min (t - 2 / 3) (1 - t) ≤ 0 := by linarith [min_le_left (t - 2 / 3) (1 - t)]
  rw [threeArmRaw, max_eq_right h1, max_eq_left h2, max_eq_left h3, add_zero, add_zero]

private lemma threeArmRaw_eq_arm1 {t : ℝ} (ht1 : 1 / 3 ≤ t) (ht2 : t ≤ 2 / 3) :
    threeArmRaw t = 6 * min (t - 1 / 3) (2 / 3 - t) := by
  have h1 : 6 * min t (1 / 3 - t) ≤ 0 := by linarith [min_le_right t (1 / 3 - t)]
  have h2 : 0 ≤ 6 * min (t - 1 / 3) (2 / 3 - t) := by
    linarith [le_min (by linarith : 0 ≤ t - 1 / 3) (by linarith : 0 ≤ 2 / 3 - t)]
  have h3 : 6 * min (t - 2 / 3) (1 - t) ≤ 0 := by linarith [min_le_left (t - 2 / 3) (1 - t)]
  rw [threeArmRaw, max_eq_left h1, max_eq_right h2, max_eq_left h3, zero_add, add_zero]

private lemma threeArmRaw_eq_arm2 {t : ℝ} (ht2 : 2 / 3 ≤ t) (ht3 : t ≤ 1) :
    threeArmRaw t = 6 * min (t - 2 / 3) (1 - t) := by
  have h1 : 6 * min t (1 / 3 - t) ≤ 0 := by linarith [min_le_right t (1 / 3 - t)]
  have h2 : 6 * min (t - 1 / 3) (2 / 3 - t) ≤ 0 := by
    linarith [min_le_right (t - 1 / 3) (2 / 3 - t)]
  have h3 : 0 ≤ 6 * min (t - 2 / 3) (1 - t) := by
    linarith [le_min (by linarith : 0 ≤ t - 2 / 3) (by linarith : 0 ≤ 1 - t)]
  rw [threeArmRaw, max_eq_left h1, max_eq_left h2, max_eq_right h3, zero_add, zero_add]

/-- Three-arm triangular excursion function of height `1` supported on `[0, 1/3]`, `[1/3, 2/3]`,
and `[2/3, 1]`. -/
noncomputable def threeArmExcursion : ExcursionFn where
  toFun t := threeArmRaw t.1
  continuous_toFun :=
    (((continuous_const.max (continuous_const.mul
        (continuous_id.min (continuous_const.sub continuous_id)))).add
      (continuous_const.max (continuous_const.mul
        ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))))).add
      (continuous_const.max (continuous_const.mul
        ((continuous_id.sub continuous_const).min
          (continuous_const.sub continuous_id))))).comp continuous_subtype_val
  nonneg t := by
    dsimp [threeArmRaw]
    linarith [le_max_left 0 (6 * min t.1 (1 / 3 - t.1)),
      le_max_left 0 (6 * min (t.1 - 1 / 3) (2 / 3 - t.1)),
      le_max_left 0 (6 * min (t.1 - 2 / 3) (1 - t.1))]
  map_zero := by change threeArmRaw 0 = 0; rw [threeArmRaw_eq_arm0 le_rfl (by norm_num)]; norm_num
  map_one := by change threeArmRaw 1 = 0; rw [threeArmRaw_eq_arm2 (by norm_num) le_rfl]; norm_num

/-- Evaluation of `threeArmExcursion`. -/
@[simp, grind =] theorem threeArmExcursion_apply (t : Icc (0 : ℝ) 1) :
    threeArmExcursion t =
      max 0 (6 * min t.1 (1 / 3 - t.1)) +
        max 0 (6 * min (t.1 - 1 / 3) (2 / 3 - t.1)) +
        max 0 (6 * min (t.1 - 2 / 3) (1 - t.1)) := by
  unfold threeArmExcursion threeArmRaw; rfl

private lemma threeArmExcursion_le_one (t : Icc (0 : ℝ) 1) : threeArmExcursion t ≤ 1 := by
  change threeArmRaw t.1 ≤ 1
  rcases le_total t.1 (1 / 3) with h1 | h1
  · rw [threeArmRaw_eq_arm0 t.2.1 h1]
    linarith [min_le_left t.1 (1 / 3 - t.1), min_le_right t.1 (1 / 3 - t.1)]
  · rcases le_total t.1 (2 / 3) with h2 | h2
    · rw [threeArmRaw_eq_arm1 h1 h2]
      linarith [min_le_left (t.1 - 1 / 3) (2 / 3 - t.1), min_le_right (t.1 - 1 / 3) (2 / 3 - t.1)]
    · rw [threeArmRaw_eq_arm2 h2 t.2.2]
      linarith [min_le_left (t.1 - 2 / 3) (1 - t.1), min_le_right (t.1 - 2 / 3) (1 - t.1)]

private lemma threeArmExcursion_one_third :
    threeArmExcursion ⟨1 / 3, by norm_num, by norm_num⟩ = 0 := by
  change threeArmRaw (1 / 3) = 0; rw [threeArmRaw_eq_arm0 (by norm_num) le_rfl]; norm_num

private lemma threeArmExcursion_two_thirds :
    threeArmExcursion ⟨2 / 3, by norm_num, by norm_num⟩ = 0 := by
  change threeArmRaw (2 / 3) = 0; rw [threeArmRaw_eq_arm1 (by norm_num) le_rfl]; norm_num

private noncomputable def threeArmArm (t : Icc (0 : ℝ) 1) : Fin 3 :=
  if t.1 < 1 / 3 then 0 else if t.1 < 2 / 3 then 1 else 2

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

private lemma threeArmArm_bounds {t : Icc (0 : ℝ) 1} :
    (threeArmArm t = 0 → t.1 < 1 / 3) ∧
    (threeArmArm t = 1 → 1 / 3 ≤ t.1 ∧ t.1 < 2 / 3) ∧
    (threeArmArm t = 2 → 2 / 3 ≤ t.1) := by
  dsimp [threeArmArm]; split_ifs with h1 h2 <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    first | exact h1 | exact ⟨not_lt.mp h1, h2⟩ | exact not_lt.mp h2 | exact absurd h (by decide)

private lemma threeArmArm_mono {s t : Icc (0 : ℝ) 1} (hst : s ≤ t) :
    threeArmArm s ≤ threeArmArm t := by
  have hs : s.1 ≤ t.1 := hst; dsimp [threeArmArm]
  split_ifs <;> first | exact le_rfl | decide | linarith

private noncomputable def threeArmToStar (t : Icc (0 : ℝ) 1) : Metric.StarTree (Fin 3) :=
  if h : 0 < threeArmExcursion t then
    Metric.StarTree.spoke (threeArmArm t) ⟨threeArmExcursion t, h, threeArmExcursion_le_one t⟩
  else Metric.StarTree.center

private lemma excursionMin_threeArm_ne {s t : Icc (0 : ℝ) 1}
    (hne : threeArmArm s ≠ threeArmArm t) : excursionMin threeArmExcursion s t = 0 := by
  wlog hst : s ≤ t generalizing s t
  · rw [excursionMin_comm]; exact this hne.symm (le_of_not_ge hst)
  have hlt : threeArmArm s < threeArmArm t := lt_of_le_of_ne (threeArmArm_mono hst) hne
  have hcross : ∃ c : Icc (0 : ℝ) 1, c ∈ uIcc s t ∧ threeArmExcursion c = 0 := by
    have hbs := threeArmArm_bounds (t := s); have hbt := threeArmArm_bounds (t := t)
    rcases fin3_cases (threeArmArm s) with hsA | hsA | hsA <;>
      rcases fin3_cases (threeArmArm t) with htA | htA | htA
    all_goals try exact absurd (hsA ▸ htA ▸ hlt) (by decide)
    · exact ⟨⟨1 / 3, by norm_num, by norm_num⟩,
        by rw [uIcc_of_le hst]; exact ⟨(hbs.1 hsA).le, (hbt.2.1 htA).1⟩,
        threeArmExcursion_one_third⟩
    · exact ⟨⟨1 / 3, by norm_num, by norm_num⟩, by
        rw [uIcc_of_le hst]
        exact ⟨(hbs.1 hsA).le, (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3).trans (hbt.2.2 htA)⟩,
        threeArmExcursion_one_third⟩
    · exact ⟨⟨2 / 3, by norm_num, by norm_num⟩,
        by rw [uIcc_of_le hst]; exact ⟨(hbs.2.1 hsA).2.le, hbt.2.2 htA⟩,
        threeArmExcursion_two_thirds⟩
  obtain ⟨c, hc, hgc⟩ := hcross
  exact le_antisymm (hgc ▸ excursionMin_le_of_mem_uIcc _ hc) (excursionMin_nonneg _ _ _)

private lemma dist_threeArmToStar (s t : Icc (0 : ℝ) 1) :
    dist (threeArmToStar s) (threeArmToStar t) = excursionDist threeArmExcursion s t := by
  classical
  have hzero_min : ∀ a b : Icc (0 : ℝ) 1, threeArmExcursion a = 0 ∨ threeArmExcursion b = 0 →
      excursionMin threeArmExcursion a b = 0 := fun a b hab ↦
    le_antisymm (hab.elim (fun h ↦ h ▸ excursionMin_le_left _ _ _)
      (fun h ↦ h ▸ excursionMin_le_right _ _ _)) (excursionMin_nonneg _ _ _)
  by_cases hs : 0 < threeArmExcursion s <;> by_cases ht : 0 < threeArmExcursion t
  · simp only [threeArmToStar, hs, ht, ↓reduceDIte]
    by_cases harm : threeArmArm s = threeArmArm t
    · rw [harm, StarTree.dist_spoke_spoke_same, excursionDist_def]
      have hbs := threeArmArm_bounds (t := s); have hbt := threeArmArm_bounds (t := t)
      have hmin : excursionMin threeArmExcursion s t =
          min (threeArmExcursion s) (threeArmExcursion t) := by
        rcases fin3_cases (threeArmArm s) with hk | hk | hk
        · exact excursionMin_eq_min_of_tent threeArmExcursion (a := 0) (b := 1 / 3)
            (α₁ := 6) (β₁ := 0) (α₂ := -6) (β₂ := 2) (by norm_num) (by norm_num)
            ⟨s.2.1, (hbs.1 hk).le⟩ ⟨t.2.1, (hbt.1 (harm ▸ hk)).le⟩ fun u hu ↦ by
              change threeArmRaw u.1 = _; rw [threeArmRaw_eq_arm0 hu.1 hu.2]
              rcases le_total u.1 (1 / 3 - u.1) with h | h <;>
                [rw [min_eq_left h, min_eq_left (by linarith)];
                 rw [min_eq_right h, min_eq_right (by linarith)]] <;> ring
        · exact excursionMin_eq_min_of_tent threeArmExcursion (a := 1 / 3) (b := 2 / 3)
            (α₁ := 6) (β₁ := -2) (α₂ := -6) (β₂ := 4) (by norm_num) (by norm_num)
            ⟨(hbs.2.1 hk).1, (hbs.2.1 hk).2.le⟩
            ⟨(hbt.2.1 (harm ▸ hk)).1, (hbt.2.1 (harm ▸ hk)).2.le⟩ fun u hu ↦ by
              change threeArmRaw u.1 = _; rw [threeArmRaw_eq_arm1 hu.1 hu.2]
              rcases le_total (u.1 - 1 / 3) (2 / 3 - u.1) with h | h <;>
                [rw [min_eq_left h, min_eq_left (by linarith)];
                 rw [min_eq_right h, min_eq_right (by linarith)]] <;> ring
        · exact excursionMin_eq_min_of_tent threeArmExcursion (a := 2 / 3) (b := 1)
            (α₁ := 6) (β₁ := -4) (α₂ := -6) (β₂ := 6) (by norm_num) (by norm_num)
            ⟨hbs.2.2 hk, s.2.2⟩ ⟨hbt.2.2 (harm ▸ hk), t.2.2⟩ fun u hu ↦ by
              change threeArmRaw u.1 = _; rw [threeArmRaw_eq_arm2 hu.1 hu.2]
              rcases le_total (u.1 - 2 / 3) (1 - u.1) with h | h <;>
                [rw [min_eq_left h, min_eq_left (by linarith)];
                 rw [min_eq_right h, min_eq_right (by linarith)]] <;> ring
      rw [hmin]; rcases le_total (threeArmExcursion s) (threeArmExcursion t) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [StarTree.dist_spoke_spoke_ne harm, excursionDist_def, excursionMin_threeArm_ne harm]; ring
  · have ht0 : threeArmExcursion t = 0 :=
      le_antisymm (not_lt.mp ht) (threeArmExcursion.apply_nonneg t)
    simp only [threeArmToStar, hs, ht, ↓reduceDIte, StarTree.dist_spoke_center]
    rw [excursionDist_def, ht0, hzero_min s t (Or.inr ht0)]; ring
  · have hs0 : threeArmExcursion s = 0 :=
      le_antisymm (not_lt.mp hs) (threeArmExcursion.apply_nonneg s)
    simp only [threeArmToStar, hs, ht, ↓reduceDIte, StarTree.dist_center_spoke]
    rw [excursionDist_def, hs0, hzero_min s t (Or.inl hs0)]; ring
  · have hs0 : threeArmExcursion s = 0 :=
      le_antisymm (not_lt.mp hs) (threeArmExcursion.apply_nonneg s)
    have ht0 : threeArmExcursion t = 0 :=
      le_antisymm (not_lt.mp ht) (threeArmExcursion.apply_nonneg t)
    simp only [threeArmToStar, hs, ht, ↓reduceDIte, dist_self]
    rw [excursionDist_def, hs0, ht0, hzero_min s t (Or.inl hs0)]; ring

private lemma threeArmExcursion_spoke (k : Fin 3) (r : Ioc (0 : ℝ) 1) :
    ∃ t : Icc (0 : ℝ) 1,
      t.1 = (if k = 0 then 0 else if k = 1 then 1 / 3 else 2 / 3) + r.1 / 6 ∧
      threeArmToStar t = Metric.StarTree.spoke k r := by
  let base : ℝ := if k = 0 then 0 else if k = 1 then 1 / 3 else 2 / 3
  have hk_le : base + r.1 / 6 ≤ 1 := by
    rcases fin3_cases k with rfl | rfl | rfl <;> dsimp [base] <;> linarith [r.2.2]
  have hk_ge : 0 ≤ base + r.1 / 6 := by
    rcases fin3_cases k with rfl | rfl | rfl <;> dsimp [base] <;> linarith [r.2.1]
  let t : Icc (0 : ℝ) 1 := ⟨base + r.1 / 6, hk_ge, hk_le⟩
  refine ⟨t, rfl, ?_⟩
  have hval : threeArmExcursion t = r.1 := by
    change threeArmRaw (base + r.1 / 6) = r.1
    rcases fin3_cases k with rfl | rfl | rfl <;> dsimp [base]
    · rw [threeArmRaw_eq_arm0 (by linarith [r.2.1]) (by linarith [r.2.2]),
        min_eq_left (by linarith [r.2.2])]; ring
    · rw [threeArmRaw_eq_arm1 (by linarith [r.2.1]) (by linarith [r.2.2]),
        min_eq_left (by linarith [r.2.2])]; ring
    · rw [threeArmRaw_eq_arm2 (by linarith [r.2.1]) (by linarith [r.2.2]),
        min_eq_left (by linarith [r.2.2])]; ring
  have harm : threeArmArm t = k := by
    dsimp [threeArmArm]; rcases fin3_cases k with rfl | rfl | rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ by dsimp [t, base] at h; linarith [r.2.2])]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by dsimp [t, base] at h; linarith [r.2.1]),
        ite_eq_left_iff.mpr (fun h ↦ by dsimp [t, base] at h; linarith [r.2.2])]
    · rw [ite_eq_right_iff.mpr (fun h ↦ by dsimp [t, base] at h; linarith [r.2.1]),
        ite_eq_right_iff.mpr (fun h ↦ by dsimp [t, base] at h; linarith [r.2.1])]
  simp only [threeArmToStar, hval, r.2.1, ↓reduceDIte, harm]

/-- Isometric equivalence `ExcursionTree threeArmExcursion ≃ᵢ Metric.StarTree (Fin 3)`. -/
noncomputable def threeArmIso : ExcursionTree threeArmExcursion ≃ᵢ Metric.StarTree (Fin 3) := by
  let toFun : ExcursionTree threeArmExcursion → Metric.StarTree (Fin 3) :=
    ExcursionTree.lift threeArmToStar fun s t h ↦
      dist_eq_zero.mp ((dist_threeArmToStar s t).trans h)
  let invFun : Metric.StarTree (Fin 3) → ExcursionTree threeArmExcursion := fun z ↦
    match z with
    | none => excursionRoot threeArmExcursion
    | some (k, r) => excursionProj threeArmExcursion (threeArmExcursion_spoke k r).choose
  have hiso : Isometry toFun := Isometry.of_dist_eq fun x y ↦ by
    obtain ⟨s, rfl⟩ := surjective_excursionProj threeArmExcursion x
    obtain ⟨t, rfl⟩ := surjective_excursionProj threeArmExcursion y
    dsimp [toFun]
    rw [ExcursionTree.lift_excursionProj, ExcursionTree.lift_excursionProj, dist_excursionProj]
    exact dist_threeArmToStar s t
  have hright : Function.RightInverse invFun toFun := fun z ↦ by
    rcases z with _ | ⟨k, r⟩
    · dsimp [invFun, toFun]
      rw [excursionRoot_def, ExcursionTree.lift_excursionProj]
      simp [threeArmToStar]; rfl
    · dsimp [invFun, toFun]
      rw [ExcursionTree.lift_excursionProj]
      exact (threeArmExcursion_spoke k r).choose_spec.2
  exact ⟨⟨toFun, invFun, fun x ↦ hiso.injective (hright (toFun x)), hright⟩, hiso⟩

/-- `ExcursionTree threeArmExcursion` is isometric to `Metric.StarTree (Fin 3)`. -/
theorem nonempty_excursionTree_threeArm_isometryEquiv_starTree :
    Nonempty (ExcursionTree threeArmExcursion ≃ᵢ Metric.StarTree (Fin 3)) := ⟨threeArmIso⟩

/-- Removing `excursionRoot threeArmExcursion` separates `ExcursionTree threeArmExcursion` into
three nonempty, pairwise disjoint open arms containing `[1/6]`, `[1/2]`, and `[5/6]`. -/
theorem threeArm_root_separates :
    ∃ U : Fin 3 → Set (ExcursionTree threeArmExcursion),
      (∀ k, IsOpen (U k)) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      excursionProj threeArmExcursion ⟨1 / 6, by norm_num, by norm_num⟩ ∈ U 0 ∧
      excursionProj threeArmExcursion ⟨1 / 2, by norm_num, by norm_num⟩ ∈ U 1 ∧
      excursionProj threeArmExcursion ⟨5 / 6, by norm_num, by norm_num⟩ ∈ U 2 ∧
      (⋃ k : Fin 3, U k) = ({excursionRoot threeArmExcursion}ᶜ) := by
  let U : Fin 3 → Set (ExcursionTree threeArmExcursion) := fun k ↦
    {x | ∃ r : Ioc (0 : ℝ) 1, threeArmIso x = Metric.StarTree.spoke k r}
  have hproj : ∀ t : Icc (0 : ℝ) 1,
      threeArmIso (excursionProj threeArmExcursion t) = threeArmToStar t := fun t ↦ by
    change ExcursionTree.lift threeArmToStar _ (excursionProj threeArmExcursion t) = _
    rw [ExcursionTree.lift_excursionProj]
  have hroot : threeArmIso (excursionRoot threeArmExcursion) = Metric.StarTree.center := by
    rw [excursionRoot_def, hproj]; simp [threeArmToStar]
  have hmem : ∀ k : Fin 3, ∀ c : Icc (0 : ℝ) 1,
      c.1 = (if k = 0 then 0 else if k = 1 then 1 / 3 else 2 / 3) + 1 / 6 →
      excursionProj threeArmExcursion c ∈ U k := fun k c hc ↦ by
    obtain ⟨t, ht1, ht2⟩ := threeArmExcursion_spoke k ⟨1, zero_lt_one, le_rfl⟩
    exact ⟨⟨1, zero_lt_one, le_rfl⟩,
      (hproj c).trans ((Subtype.ext (hc.trans (by linarith [ht1])) : c = t) ▸ ht2)⟩
  refine ⟨U, fun k ↦ ?_, fun i j hij ↦ ?_,
    hmem 0 ⟨1 / 6, by norm_num, by norm_num⟩ (by norm_num),
    hmem 1 ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num),
    hmem 2 ⟨5 / 6, by norm_num, by norm_num⟩ (by norm_num), ?_⟩
  · rw [Metric.isOpen_iff]; rintro x ⟨r, hxr⟩; refine ⟨r.1, r.2.1, fun y hy ↦ ?_⟩
    have hy' : dist (threeArmIso y) (Metric.StarTree.spoke k r) < r.1 := by
      simpa [← hxr, threeArmIso.dist_eq] using hy
    rcases Metric.StarTree.eq_center_or_spoke (threeArmIso y) with hc | ⟨j, s, hs⟩
    · rw [hc, Metric.StarTree.dist_center_spoke] at hy'; exact absurd hy' (lt_irrefl r.1)
    · by_cases hjk : j = k
      · subst hjk; exact ⟨s, hs⟩
      · rw [hs, Metric.StarTree.dist_spoke_spoke_ne hjk] at hy'; linarith [s.2.1]
  · rw [Set.disjoint_left]; rintro x ⟨r, hxr⟩ ⟨s, hxs⟩
    exact hij (Metric.StarTree.spoke_inj.mp (hxr.symm.trans hxs)).1
  · ext x; simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    refine ⟨by rintro ⟨k, r, hxr⟩ rfl; rw [hroot] at hxr
               exact Metric.StarTree.center_ne_spoke k r hxr, fun hx ↦ ?_⟩
    rcases Metric.StarTree.eq_center_or_spoke (threeArmIso x) with h | ⟨k, r, hxr⟩
    · exact absurd (threeArmIso.injective (h.trans hroot.symm)) hx
    · exact ⟨k, r, hxr⟩

end ThreeArmStarExample

end Papers.arxiv_2606_26582
