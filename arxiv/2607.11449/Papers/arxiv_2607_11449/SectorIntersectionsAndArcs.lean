module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanshika Datta, C. Nahak, "Robust sensor
   coverage in the presence of spatial obstacles and exclusion zones", arXiv:2607.11449v3,
   https://arxiv.org/abs/2607.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Polygon.Quadrilateral

/-!
# Annular-Sector Horizontal Intersections, Heron Area, and Coordinate Bridges

Formalization of Sections 4.1 and 4.2 of Vanshika Datta and C. Nahak,
*Robust sensor coverage in the presence of spatial obstacles and exclusion zones*
(`main.tex`, `arXiv:2607.11449v3`), in namespace `Papers.arxiv_2607_11449`.

## Main declarations

* **Section 4.1**: `paperInterP1`–`paperInterP6`, `repairedInterP2`, `repairedInterP3`,
  `paperInterP1_P4_mem_annularSector`, `planarPoint_repairedInterP2_eq_ray`,
  `repairedInterP2_mem_sidelines_iff`, `repairedInterP2_mem_sidelines_of_case2`,
  `repairedInterP3_mem_sidelines_iff`, `repairedInterP3_mem_sidelines_of_case3`,
  `paperInterP5_mem_sidelines_iff`, `paperInterP5_mem_sidelines_of_case5`,
  `paperInterP6_mem_sidelines_iff`, `paperInterP6_mem_sidelines_of_case6`,
  `erratum_P2_P3_sign_counterexample`, `erratum_P2_P3_notMem_annularSector`.
* **Section 4.2**: `triangleArea_eq_heron`, `triangleArea_eq_heron_sides`,
  `mem_sideline_coord_iff_rays`, `mem_innerArc_iff_coords_of_first_quadrant`,
  `mem_outerArc_iff_coords_of_first_quadrant`, `erratum_arc_coord_interval_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2607.11449v3`): Sections 4.1–4.2 (Cases 1–6 and Eqs. (4.1)–(4.4)).
-/

public section

open EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2607_11449

/-! ### Sections 4.1 & 4.2: Sector-Grid Intersections, Sign Erratum, Heron Area, and Bridges -/

/-- Horizontal-line left outer-arc intersection coordinate `P₁`. -/
@[expose] noncomputable def paperInterP1 (x_s R_s h : ℝ) : ℝ := outerArcInterLeft x_s R_s h
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP1`. -/
theorem paperInterP1_def (x_s R_s h : ℝ) :
    paperInterP1 x_s R_s h = outerArcInterLeft x_s R_s h := rfl
/-- Unrepaired horizontal-line intersection formula `P₂ = x_s - h / tan (β_s + θ_s / 2)`. -/
@[expose] noncomputable def paperInterP2 (x_s h β_s θ_s : ℝ) : ℝ :=
  x_s - h / Real.tan (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP2`. -/
theorem paperInterP2_def (x_s h β_s θ_s : ℝ) :
    paperInterP2 x_s h β_s θ_s = x_s - h / Real.tan (β_s + θ_s / 2) := rfl
/-- Unrepaired horizontal-line intersection formula `P₃ = x_s - h / tan (β_s + θ_s / 2)`. -/
@[expose] noncomputable def paperInterP3 (x_s h β_s θ_s : ℝ) : ℝ :=
  x_s - h / Real.tan (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP3`. -/
theorem paperInterP3_def (x_s h β_s θ_s : ℝ) :
    paperInterP3 x_s h β_s θ_s = x_s - h / Real.tan (β_s + θ_s / 2) := rfl
/-- Horizontal-line right outer-arc intersection coordinate `P₄`. -/
@[expose] noncomputable def paperInterP4 (x_s R_s h : ℝ) : ℝ := outerArcInterRight x_s R_s h
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP4`. -/
theorem paperInterP4_def (x_s R_s h : ℝ) :
    paperInterP4 x_s R_s h = outerArcInterRight x_s R_s h := rfl
/-- Horizontal-line right-sideline intersection coordinate `P₅`. -/
@[expose] noncomputable def paperInterP5 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s - θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP5`. -/
theorem paperInterP5_def (x_s h β_s θ_s : ℝ) :
    paperInterP5 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s - θ_s / 2) := rfl
/-- Horizontal-line right-sideline intersection coordinate `P₆`. -/
@[expose] noncomputable def paperInterP6 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s - θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.paperInterP6`. -/
theorem paperInterP6_def (x_s h β_s θ_s : ℝ) :
    paperInterP6 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s - θ_s / 2) := rfl
/-- Repaired left-sideline horizontal intersection coordinate `x_s + h / tan (β_s + θ_s / 2)`. -/
@[expose] noncomputable def repairedInterP2 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.repairedInterP2`. -/
theorem repairedInterP2_def (x_s h β_s θ_s : ℝ) :
    repairedInterP2 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s + θ_s / 2) := rfl
/-- Repaired left-sideline horizontal intersection coordinate `x_s + h / tan (β_s + θ_s / 2)`. -/
@[expose] noncomputable def repairedInterP3 (x_s h β_s θ_s : ℝ) : ℝ :=
  sidelineHorizInter x_s h (β_s + θ_s / 2)
/-- Definitional unfolding of `Papers.arxiv_2607_11449.repairedInterP3`. -/
theorem repairedInterP3_def (x_s h β_s θ_s : ℝ) :
    repairedInterP3 x_s h β_s θ_s = sidelineHorizInter x_s h (β_s + θ_s / 2) := rfl
/-- Outer-arc membership in `annularSector` for `paperInterP1` and `paperInterP4`. -/
theorem paperInterP1_P4_mem_annularSector {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhR : h ≤ R_s) (hrR : r_s ≤ R_s) (hθ2 : θ_s ≤ 2 * Real.pi)
    (hα₁ : Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hα₂ : Real.pi - Real.arcsin (h / R_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (paperInterP1 x_s R_s h) h ∈ annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (paperInterP4 x_s R_s h) h ∈ annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      Real.pi - 2 * Real.arcsin (h / R_s) ≤ θ_s :=
  outerArcInter_mem_annularSector hh hhR hrR hθ2 hα₁ hα₂
/-- Ray parameterization of `planarPoint (repairedInterP2 x_s h β_s θ_s) h`. -/
theorem planarPoint_repairedInterP2_eq_ray (x_s h : ℝ) {β_s θ_s : ℝ}
    (hlo : 0 < β_s + θ_s / 2) (hhi : β_s + θ_s / 2 < Real.pi) :
    planarPoint (repairedInterP2 x_s h β_s θ_s) h =
      planarPoint x_s 0 + (h / Real.sin (β_s + θ_s / 2)) • unitDir (β_s + θ_s / 2) :=
  planarPoint_sidelineHorizInter_eq_add_smul_unitDir x_s h hlo hhi
/-- Exact sideline membership characterization for `repairedInterP2`. -/
theorem repairedInterP2_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s + θ_s / 2) (hhi : β_s + θ_s / 2 < Real.pi) :
    planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s + θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s + θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inr rfl)
/-- Exact sideline membership characterization for `repairedInterP3`. -/
theorem repairedInterP3_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s + θ_s / 2) (hhi : β_s + θ_s / 2 < Real.pi) :
    planarPoint (repairedInterP3 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s + θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s + θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inr rfl)
/-- Exact sideline membership characterization for `paperInterP5`. -/
theorem paperInterP5_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s - θ_s / 2) (hhi : β_s - θ_s / 2 < Real.pi) :
    planarPoint (paperInterP5 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s - θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s - θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inl rfl)
/-- Exact sideline membership characterization for `paperInterP6`. -/
theorem paperInterP6_mem_sidelines_iff {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hlo : 0 < β_s - θ_s / 2) (hhi : β_s - θ_s / 2 < Real.pi) :
    planarPoint (paperInterP6 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s ↔
      r_s * Real.sin (β_s - θ_s / 2) ≤ h ∧ h ≤ R_s * Real.sin (β_s - θ_s / 2) :=
  mem_annularSectorSidelines_planarPoint_sidelineHorizInter_iff hh hlo hhi (Or.inl rfl)
private lemma sin_le_sin_of_mem_Icc_arcsin {x φ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlo : Real.arcsin x ≤ φ) (hhi : φ ≤ Real.pi - Real.arcsin x) : x ≤ Real.sin φ := by
  have ha_nn := Real.arcsin_nonneg.mpr hx0; have ha_le := Real.arcsin_le_pi_div_two x
  have hpi := Real.pi_pos; have hsin_a := Real.sin_arcsin (by linarith) hx1
  by_cases hmid : φ ≤ Real.pi / 2
  · exact hsin_a ▸ Real.strictMonoOn_sin.monotoneOn ⟨by linarith, ha_le⟩ ⟨by linarith, hmid⟩ hlo
  · push Not at hmid; rw [← Real.sin_pi_sub φ, ← hsin_a]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, ha_le⟩ ⟨by linarith, by linarith⟩
      (by linarith)
/-- When `β_s ∈ (arcsin (h / R_s), π - arcsin (h / R_s))`, `π - arcsin (h / R_s) ∉ [β_s - θ_s / 2,
β_s + θ_s / 2]`, `0 ≤ θ_s`, `β_s + θ_s / 2 < π`, and `r_s * sin (β_s + θ_s / 2) ≤ h`,
`planarPoint (repairedInterP2 ...) h` lies on `annularSectorSidelines`. -/
theorem repairedInterP2_mem_sidelines_of_case2 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhR : h ≤ R_s) (hθ0 : 0 ≤ θ_s) (hhi : β_s + θ_s / 2 < Real.pi)
    (hnot₂ : Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hβ_lo : Real.arcsin (h / R_s) < β_s) (hβ_hi : β_s < Real.pi - Real.arcsin (h / R_s))
    (hr_le : r_s * Real.sin (β_s + θ_s / 2) ≤ h) :
    planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hR_pos := hh.trans_le hhR
  have hα_nn := Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
  have hsin := sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
    ((div_le_one hR_pos).mpr hhR) (by linarith) (lt_of_not_ge fun hge ↦ hnot₂ ⟨by linarith, hge⟩).le
  rw [repairedInterP2_mem_sidelines_iff hh (by linarith) hhi]
  exact ⟨hr_le, by rwa [div_le_iff₀ hR_pos, mul_comm] at hsin⟩
/-- Under Case 3 conditions (`0 < h ≤ r_s ≤ R_s`, `β_s + θ_s / 2 < π`,
`π - arcsin (h / r_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`, and
`π - arcsin (h / R_s) ∉ [β_s - θ_s / 2, β_s + θ_s / 2]`), `planarPoint (repairedInterP3 ...) h`
lies on `annularSectorSidelines`. -/
theorem repairedInterP3_mem_sidelines_of_case3 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhr : h ≤ r_s) (hrR : r_s ≤ R_s) (hhi : β_s + θ_s / 2 < Real.pi)
    (hmem_r : Real.pi - Real.arcsin (h / r_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hnot_R : Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (repairedInterP3 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hr_pos := hh.trans_le hhr
  have hR_pos := hr_pos.trans_le hrR
  have ha_le : Real.arcsin (h / r_s) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hlo : 0 < β_s + θ_s / 2 := by linarith [hmem_r.2, Real.pi_pos]
  have ha_mono : Real.arcsin (h / R_s) ≤ Real.arcsin (h / r_s) :=
    Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hh.le hr_pos hrR)
  have hlt_R : β_s + θ_s / 2 < Real.pi - Real.arcsin (h / R_s) :=
    lt_of_not_ge fun hge ↦ hnot_R ⟨hmem_r.1.trans (by linarith), hge⟩
  have hle_R : h / R_s ≤ Real.sin (β_s + θ_s / 2) :=
    sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
      ((div_le_one hR_pos).mpr (hhr.trans hrR))
      (by
        have haR_nn := Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
        linarith [hmem_r.2, ha_le, Real.pi_pos])
      hlt_R.le
  have hle_r : Real.sin (β_s + θ_s / 2) ≤ h / r_s := by
    rw [← Real.sin_pi_sub (β_s + θ_s / 2),
      ← Real.sin_arcsin (by linarith [div_nonneg hh.le hr_pos.le]) ((div_le_one hr_pos).mpr hhr)]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hhi], by linarith [Real.pi_pos, hmem_r.2, ha_le]⟩
      ⟨by linarith [Real.arcsin_nonneg.mpr (div_nonneg hh.le hr_pos.le), Real.pi_pos], ha_le⟩
      (by linarith [hmem_r.2])
  rw [repairedInterP3_mem_sidelines_iff hh hlo hhi]
  exact ⟨by rwa [le_div_iff₀ hr_pos, mul_comm] at hle_r,
    by rwa [div_le_iff₀ hR_pos, mul_comm] at hle_R⟩
/-- Under Case 5 conditions (`0 < h ≤ R_s`, `0 ≤ θ_s`, `0 < β_s - θ_s / 2`,
`arcsin (h / R_s) ∉ [β_s - θ_s / 2, β_s + θ_s / 2]`,
`arcsin (h / R_s) < β_s < π - arcsin (h / R_s)`, and `r_s * sin (β_s - θ_s / 2) ≤ h`),
`planarPoint (paperInterP5 ...) h` lies on `annularSectorSidelines`. -/
theorem paperInterP5_mem_sidelines_of_case5 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhR : h ≤ R_s) (hθ0 : 0 ≤ θ_s) (hlo : 0 < β_s - θ_s / 2)
    (hnot₁ : Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hβ_lo : Real.arcsin (h / R_s) < β_s) (hβ_hi : β_s < Real.pi - Real.arcsin (h / R_s))
    (hr_le : r_s * Real.sin (β_s - θ_s / 2) ≤ h) :
    planarPoint (paperInterP5 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hR_pos := hh.trans_le hhR
  have ha_nn := Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le)
  have hhi : β_s - θ_s / 2 < Real.pi := by linarith
  have hsin := sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
    ((div_le_one hR_pos).mpr hhR) (lt_of_not_ge fun hle ↦ hnot₁ ⟨hle, by linarith⟩).le (by linarith)
  rw [paperInterP5_mem_sidelines_iff hh hlo hhi]
  exact ⟨hr_le, by rwa [div_le_iff₀ hR_pos, mul_comm] at hsin⟩
/-- Under Case 6 conditions (`0 < h ≤ r_s ≤ R_s`, `0 < β_s - θ_s / 2`,
`arcsin (h / r_s) ∈ [β_s - θ_s / 2, β_s + θ_s / 2]`, and
`arcsin (h / R_s) ∉ [β_s - θ_s / 2, β_s + θ_s / 2]`), `planarPoint (paperInterP6 ...) h` lies on
`annularSectorSidelines`. -/
theorem paperInterP6_mem_sidelines_of_case6 {x_s r_s R_s β_s θ_s h : ℝ} (hh : 0 < h)
    (hhr : h ≤ r_s) (hrR : r_s ≤ R_s) (hlo : 0 < β_s - θ_s / 2)
    (hmem_r : Real.arcsin (h / r_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2))
    (hnot_R : Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2)) :
    planarPoint (paperInterP6 x_s h β_s θ_s) h ∈
      annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  have hr_pos := hh.trans_le hhr
  have hR_pos := hr_pos.trans_le hrR
  have ha_mono : Real.arcsin (h / R_s) ≤ Real.arcsin (h / r_s) :=
    Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hh.le hr_pos hrR)
  have hlt_R : Real.arcsin (h / R_s) < β_s - θ_s / 2 :=
    lt_of_not_ge fun hge ↦ hnot_R ⟨hge, ha_mono.trans hmem_r.2⟩
  have ha_le : Real.arcsin (h / r_s) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hhi : β_s - θ_s / 2 < Real.pi := by linarith [hmem_r.1, ha_le, Real.pi_pos]
  have hle_R : h / R_s ≤ Real.sin (β_s - θ_s / 2) :=
    sin_le_sin_of_mem_Icc_arcsin (div_nonneg hh.le hR_pos.le)
      ((div_le_one hR_pos).mpr (hhr.trans hrR)) hlt_R.le
      (by linarith [hmem_r.1, ha_le, Real.arcsin_nonneg.mpr (div_nonneg hh.le hR_pos.le),
        Real.pi_pos])
  have hle_r : Real.sin (β_s - θ_s / 2) ≤ h / r_s := by
    rw [← Real.sin_arcsin (by linarith [div_nonneg hh.le hr_pos.le]) ((div_le_one hr_pos).mpr hhr)]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hlo, hmem_r.1, Real.pi_pos], by linarith [hmem_r.1, ha_le]⟩
      ⟨by linarith [Real.arcsin_nonneg.mpr (div_nonneg hh.le hr_pos.le), Real.pi_pos], ha_le⟩
      hmem_r.1
  rw [paperInterP6_mem_sidelines_iff hh hlo hhi]
  exact ⟨by rwa [le_div_iff₀ hr_pos, mul_comm] at hle_r,
    by rwa [div_le_iff₀ hR_pos, mul_comm] at hle_R⟩
private lemma arcsin_one_tenth_lt_pi_div_six : Real.arcsin (1 / 10 : ℝ) < Real.pi / 6 := by
  rw [← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 6)
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2), Real.sin_pi_div_six]
  exact Real.strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
/-- **Sign-flip counterexample for `P₂` and `P₃`**: at `x_s = 0`, `h = 1`, `R_s = 10`,
`β_s = π / 2`, `θ_s = π / 3`, the left-sideline intersection hypotheses hold, yet `paperInterP2`
and `paperInterP3` equal `1 / √3 > 0` (off the `β_s + θ_s / 2` ray), while
`repairedInterP2 = -(1 / √3) < 0` lies on `annularSectorSidelines`. -/
theorem erratum_P2_P3_sign_counterexample :
    let x_s : ℝ := 0; let h : ℝ := 1; let R_s : ℝ := 10
    let β_s : ℝ := Real.pi / 2; let θ_s : ℝ := Real.pi / 3
    (Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      θ_s < Real.pi - 2 * Real.arcsin (h / R_s) ∧
      Real.arcsin (h / R_s) < β_s ∧ β_s < Real.pi - Real.arcsin (h / R_s)) ∧
      paperInterP2 x_s h β_s θ_s = 1 / Real.sqrt 3 ∧
      paperInterP3 x_s h β_s θ_s = 1 / Real.sqrt 3 ∧
      repairedInterP2 x_s h β_s θ_s = -(1 / Real.sqrt 3) ∧
      0 < paperInterP2 x_s h β_s θ_s ∧ repairedInterP2 x_s h β_s θ_s < 0 ∧
      (¬ ∃ ρ : ℝ, planarPoint (paperInterP2 x_s h β_s θ_s) h =
        planarPoint x_s 0 + ρ • unitDir (β_s + θ_s / 2)) ∧
      planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) 1 R_s β_s θ_s := by
  dsimp only; have ha_nn := Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have ha_lt := arcsin_one_tenth_lt_pi_div_six; have hpi := Real.pi_pos
  have hang : Real.pi / 2 + Real.pi / 3 / 2 = 2 * Real.pi / 3 := by ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have htan : Real.tan (2 * Real.pi / 3) = -Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]; ring
  have hP2 : paperInterP2 0 1 (Real.pi / 2) (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [paperInterP2_def, hang, htan]; ring
  have hP3 : paperInterP3 0 1 (Real.pi / 2) (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [paperInterP3_def, hang, htan]; ring
  have hrep : repairedInterP2 0 1 (Real.pi / 2) (Real.pi / 3) = -(1 / Real.sqrt 3) := by
    rw [repairedInterP2_def, sidelineHorizInter_def, hang, htan]; ring
  have hinv := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  refine ⟨⟨fun hm ↦ by linarith [hm.1], fun hm ↦ by linarith [hm.2], by linarith, by linarith,
    by linarith⟩, hP2, hP3, hrep, by rw [hP2]; exact hinv, by rw [hrep]; linarith, ?_, ?_⟩
  · rintro ⟨ρ, hρ⟩
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hρ
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hρ
    simp only [planarPoint_apply_zero, planarPoint_apply_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitDir_apply_zero, unitDir_apply_one, hang, hsin, hcos, hP2, zero_add] at h0 h1
    have hρ_neg : ρ < 0 := by linarith
    nlinarith [Real.sqrt_nonneg 3]
  · rw [repairedInterP2_mem_sidelines_iff zero_lt_one (by linarith) (by linarith), hang, hsin]
    exact ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)],
      by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]⟩
/-- Strong sector-exclusion witness for the sign flip in `P₂` and `P₃`: at `x_s = 0`, `h = 1`,
`r_s = √2`, `R_s = 10`, `β_s = 3π / 4`, `θ_s = π / 6`, the inner-arc/outer-arc separation
conditions hold, yet `paperInterP2` and `paperInterP3` fall outside `annularSector`. -/
theorem erratum_P2_P3_notMem_annularSector :
    let x_s : ℝ := 0; let h : ℝ := 1; let r_s : ℝ := Real.sqrt 2; let R_s : ℝ := 10
    let β_s : ℝ := 3 * Real.pi / 4; let θ_s : ℝ := Real.pi / 6
    (Real.pi - Real.arcsin (h / r_s) ∈ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      Real.pi - Real.arcsin (h / R_s) ∉ Set.Icc (β_s - θ_s / 2) (β_s + θ_s / 2) ∧
      θ_s < Real.pi - 2 * Real.arcsin (h / r_s)) ∧
      planarPoint (paperInterP2 x_s h β_s θ_s) h ∉
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (paperInterP3 x_s h β_s θ_s) h ∉
        annularSector (planarPoint x_s 0) r_s R_s β_s θ_s ∧
      planarPoint (repairedInterP2 x_s h β_s θ_s) h ∈
        annularSectorSidelines (planarPoint x_s 0) r_s R_s β_s θ_s := by
  dsimp only; have ha_R := arcsin_one_tenth_lt_pi_div_six; have hpi := Real.pi_pos
  have ha_r : Real.arcsin (1 / Real.sqrt 2 : ℝ) = Real.pi / 4 := by
    rw [show (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 by
      rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero]
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith) (by linarith)]
  have h56 : 3 * Real.pi / 4 + Real.pi / 6 / 2 = Real.pi - Real.pi / 6 := by ring
  have htan56 : Real.tan (3 * Real.pi / 4 + Real.pi / 6 / 2) = -(1 / Real.sqrt 3) := by
    rw [h56, Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six,
      Real.cos_pi_div_six]; field_simp
  have hsin56 : Real.sin (3 * Real.pi / 4 + Real.pi / 6 / 2) = 1 / 2 := by
    rw [h56, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hP2 : paperInterP2 0 1 (3 * Real.pi / 4) (Real.pi / 6) = Real.sqrt 3 := by
    rw [paperInterP2_def, htan56]; field_simp; ring
  have hP3 : paperInterP3 0 1 (3 * Real.pi / 4) (Real.pi / 6) = Real.sqrt 3 := by
    rw [paperInterP3_def, htan56]; field_simp; ring
  have hnot : planarPoint (Real.sqrt 3) 1 ∉
      annularSector (planarPoint 0 0) (Real.sqrt 2) 10 (3 * Real.pi / 4) (Real.pi / 6) := by
    rintro hmem; rcases (mem_annularSector_iff.mp hmem) with ⟨_, _, hang⟩
    have hnorm : ‖planarPoint (Real.sqrt 3) 1 - planarPoint 0 0‖ = 2 := by
      have hsq : ‖planarPoint (Real.sqrt 3) 1 - planarPoint 0 0‖ ^ 2 = 4 := by
        rw [← dist_eq_norm, dist_sq_eq]; simp only [planarPoint_apply_zero, planarPoint_apply_one,
          sub_zero]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [norm_nonneg (planarPoint (Real.sqrt 3) 1 - planarPoint 0 0)]
    have hcos_12 := Real.cos_nonneg_of_mem_Icc (⟨by linarith, by linarith⟩ :
      Real.pi / 6 / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    have hinner_neg : ⟪unitDir (3 * Real.pi / 4), planarPoint (Real.sqrt 3) 1 - planarPoint 0 0⟫_ℝ <
        0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, unitDir_apply_zero, unitDir_apply_one, planarPoint_apply_zero,
        planarPoint_apply_one, sub_zero, star_trivial,
        show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hnorm] at hang; linarith
  refine ⟨⟨⟨by linarith, by linarith⟩, fun hm ↦ by linarith [hm.2], by linarith⟩,
    by rwa [hP2], by rwa [hP3], ?_⟩
  rw [repairedInterP2_mem_sidelines_iff zero_lt_one (by linarith) (by linarith), hsin56]
  exact ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2], by norm_num⟩
/-- **Heron's formula for planar triangles**: `volume.real (convexHull ℝ (Set.range t.points))`
equals `√(s * ∏ i : Fin 3, (s - t.toPolygon.edgeLength i))`. -/
theorem triangleArea_eq_heron (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    volume.real (convexHull ℝ (Set.range t.points)) =
      Real.sqrt (t.toPolygon.semiperimeter *
        ∏ i : Fin 3, (t.toPolygon.semiperimeter - t.toPolygon.edgeLength i)) := by
  have hvol : t.volume = volume.real (convexHull ℝ (Set.range t.points)) := by
    rw [t.measureReal_convexHull_eq_abs_signedArea,
      t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]
  rw [← hvol, ← t.volume_sq_eq_heron, Real.sqrt_sq (hvol ▸ measureReal_nonneg)]
/-- Explicit three-side-length form of Heron's formula for a planar triangle. -/
theorem triangleArea_eq_heron_sides (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    let e₁ := dist (t.points 0) (t.points 1); let e₂ := dist (t.points 1) (t.points 2)
    let e₃ := dist (t.points 2) (t.points 0); let d := (e₁ + e₂ + e₃) / 2
    volume.real (convexHull ℝ (Set.range t.points)) =
      Real.sqrt (d * (d - e₁) * (d - e₂) * (d - e₃)) := by
  rw [triangleArea_eq_heron t]
  have he0 : t.toPolygon.edgeLength 0 = dist (t.points 0) (t.points 1) := rfl
  have he1 : t.toPolygon.edgeLength 1 = dist (t.points 1) (t.points 2) := rfl
  have he2 : t.toPolygon.edgeLength 2 = dist (t.points 2) (t.points 0) := rfl
  have hs : t.toPolygon.semiperimeter = (dist (t.points 0) (t.points 1) +
      dist (t.points 1) (t.points 2) + dist (t.points 2) (t.points 0)) / 2 := by
    rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_three, he0, he1, he2]; ring
  rw [Fin.prod_univ_three, hs, he0, he1, he2]; congr 1; ring
/-- **Sideline coordinate bridge**: the coordinate sideline equation together with
`r_s ≤ dist p s ≤ R_s` characterizes the two boundary rays of `annularSector`. -/
theorem mem_sideline_coord_iff_rays {x_s y_s a₀ b₀ r_s R_s β_s θ_H : ℝ}
    (hr : 0 ≤ r_s) (hθ0 : 0 ≤ θ_H) (hθ2 : θ_H ≤ 2 * Real.pi) :
    ((a₀ - x_s) * Real.cos β_s + (b₀ - y_s) * Real.sin β_s =
          Real.sqrt ((a₀ - x_s) ^ 2 + (b₀ - y_s) ^ 2) * Real.cos (θ_H / 2) ∧
        r_s ≤ dist (planarPoint a₀ b₀) (planarPoint x_s y_s) ∧
        dist (planarPoint a₀ b₀) (planarPoint x_s y_s) ≤ R_s) ↔
      ∃ ρ ∈ Set.Icc r_s R_s,
        planarPoint a₀ b₀ = planarPoint x_s y_s + ρ • unitDir (β_s - θ_H / 2) ∨
        planarPoint a₀ b₀ = planarPoint x_s y_s + ρ • unitDir (β_s + θ_H / 2) := by
  rw [← mem_annularSectorSidelines_iff_rays hr hθ0 hθ2, mem_annularSectorSidelines_iff,
    show ⟪unitDir β_s, planarPoint a₀ b₀ - planarPoint x_s y_s⟫_ℝ =
        (a₀ - x_s) * Real.cos β_s + (b₀ - y_s) * Real.sin β_s from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [planarPoint_apply_zero, planarPoint_apply_one, unitDir_apply_zero, unitDir_apply_one],
    show ‖planarPoint a₀ b₀ - planarPoint x_s y_s‖ =
        Real.sqrt ((a₀ - x_s) ^ 2 + (b₀ - y_s) ^ 2) from by
      rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
      simp [planarPoint_apply_zero, planarPoint_apply_one]]
  tauto
/-- **First-quadrant inner circular-arc coordinate bridge** for
`[β_s - θ_H / 2, β_s + θ_H / 2] ⊆ [0, π / 2]`. -/
theorem mem_innerArc_iff_coords_of_first_quadrant {x_s y_s a₀ b₀ r_s β_s θ_H : ℝ}
    (hr : 0 ≤ r_s) (hθ : 0 ≤ θ_H) (hlo : 0 ≤ β_s - θ_H / 2) (hhi : β_s + θ_H / 2 ≤ Real.pi / 2) :
    planarPoint a₀ b₀ ∈ annularSector (planarPoint x_s y_s) r_s r_s β_s θ_H ↔
      dist (planarPoint a₀ b₀) (planarPoint x_s y_s) = r_s ∧
      a₀ ∈ Set.Icc (r_s * Real.cos (β_s + θ_H / 2) + x_s)
        (r_s * Real.cos (β_s - θ_H / 2) + x_s) ∧
      b₀ ∈ Set.Icc (r_s * Real.sin (β_s - θ_H / 2) + y_s)
        (r_s * Real.sin (β_s + θ_H / 2) + y_s) := by
  rw [mem_arc_iff_coords_of_first_quadrant hr hθ hlo hhi]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, add_comm x_s, add_comm y_s]
/-- **First-quadrant outer circular-arc coordinate bridge** for
`[β_s - θ_H / 2, β_s + θ_H / 2] ⊆ [0, π / 2]`. -/
theorem mem_outerArc_iff_coords_of_first_quadrant {x_s y_s a₀ b₀ R_s β_s θ_H : ℝ}
    (hR : 0 ≤ R_s) (hθ : 0 ≤ θ_H) (hlo : 0 ≤ β_s - θ_H / 2) (hhi : β_s + θ_H / 2 ≤ Real.pi / 2) :
    planarPoint a₀ b₀ ∈ annularSector (planarPoint x_s y_s) R_s R_s β_s θ_H ↔
      dist (planarPoint a₀ b₀) (planarPoint x_s y_s) = R_s ∧
      a₀ ∈ Set.Icc (R_s * Real.cos (β_s + θ_H / 2) + x_s)
        (R_s * Real.cos (β_s - θ_H / 2) + x_s) ∧
      b₀ ∈ Set.Icc (R_s * Real.sin (β_s - θ_H / 2) + y_s)
        (R_s * Real.sin (β_s + θ_H / 2) + y_s) := by
  rw [mem_arc_iff_coords_of_first_quadrant hR hθ hlo hhi]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, add_comm x_s, add_comm y_s]
/-- **Arc coordinate-interval counterexample**: outside the first quadrant, at
`s = planarPoint 0 0`, `ρ = 1`, `β_s = π / 2`, `θ_H = π / 2`, `planarPoint 0 1` lies on the unit
arc yet fails the Cartesian coordinate bounding-box characterization. -/
theorem erratum_arc_coord_interval_counterexample :
    let s := planarPoint 0 0; let p := planarPoint 0 1
    let ρ : ℝ := 1; let β_s : ℝ := Real.pi / 2; let θ_H : ℝ := Real.pi / 2
    p ∈ annularSector s ρ ρ β_s θ_H ∧ dist p s = ρ ∧
      ¬ (p 0 ∈ Set.Icc (ρ * Real.cos (β_s + θ_H / 2) + s 0)
                 (ρ * Real.cos (β_s - θ_H / 2) + s 0) ∧
         p 1 ∈ Set.Icc (ρ * Real.sin (β_s - θ_H / 2) + s 1)
                 (ρ * Real.sin (β_s + θ_H / 2) + s 1)) := by
  dsimp only; have h := unitDir_pi_div_two_mem_arc_not_coords_bounds
  rw [show planarPoint 0 1 = unitDir (Real.pi / 2) from by
      ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one],
    show planarPoint 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) from by
      ext i; fin_cases i <;> simp [planarPoint_apply_zero, planarPoint_apply_one]]
  refine ⟨h.1, by simp, ?_⟩
  simpa only [PiLp.zero_apply, add_zero] using h.2
end Papers.arxiv_2607_11449
