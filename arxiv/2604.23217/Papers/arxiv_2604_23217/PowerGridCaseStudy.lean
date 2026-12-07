module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_23217.StabilityProof

/-!
# Power Distribution Network Case Study (Section 5)

This module formalizes the low-voltage radial distribution network model and simulation parameters
of Section 5 (`main-v1.tex:428-575`) of Gootzen and Chong (2026), *"Secure
estimator design for Lur'e-type systems with nonuniformly and synchronously sampled measurements
under attacks [extended version]"* (`arXiv:2604.23217v1`):

- **Saturated dead-zone droop controller** (`Papers.«arxiv-2604.23217».droopSatDeadzone`,
  `Papers.«arxiv-2604.23217».droopNonlinearity`): exact characterization
  `Papers.«arxiv-2604.23217».droopNonlinearity_sector_one_iff` of when the incremental sector
  condition holds with `ζ = 1`, together with the steepness counterexample
  `Papers.«arxiv-2604.23217».not_droopSatDeadzone_sector_one_of_steep`.
- **Linearized DistFlow system and coordinate transformation** (`Eqs. (15)–(18)`):
  `Papers.«arxiv-2604.23217».distFlowAMatrix`,
  `Papers.«arxiv-2604.23217».distFlowBMatrix`, `Papers.«arxiv-2604.23217».distFlowCMatrix`,
  downstream disturbance functions `betaPrime`, `downstreamDisturbanceOBar`,
  `downstreamDisturbanceO`, `droopAuxiliaryInput`, squared voltage `distFlowVoltageSq`,
  plant equivalence `Papers.«arxiv-2604.23217».distFlow_droop_isLurePlantTrajectory`, and
  squared-voltage estimation ISS bound `Papers.«arxiv-2604.23217».distFlowVoltageSq_estimate_iss`.
- **Table 1 (`Nc = 5`) and 8-step periodic schedule**:
  `Papers.«arxiv-2604.23217».lvTable_droop_sector_one`,
  `Papers.«arxiv-2604.23217».isBoundedSamplingSchedule_periodic8`.
- **Section 5 discrepancy witnesses**:
  `Papers.«arxiv-2604.23217».not_eq_lureMeasuredInput_of_eq17_posSign` (printed `+(C x)_i` sign
  in Eq. `(17)` vs `m_i = vBar^2 - v_i^2`) and
  `Papers.«arxiv-2604.23217».lvTableQBar_five_ne_1900` (`√(3600^2 - 3000^2) = 600√11 ≠ 1900`).

## Main declarations

- `Papers.«arxiv-2604.23217».droopSatDeadzone`,
  `Papers.«arxiv-2604.23217».droopNonlinearity`,
  `Papers.«arxiv-2604.23217».droopNonlinearity_sector_one_iff`.
- `Papers.«arxiv-2604.23217».distFlowAMatrix`, `Papers.«arxiv-2604.23217».distFlowBMatrix`,
  `Papers.«arxiv-2604.23217».distFlowCMatrix`,
  `Papers.«arxiv-2604.23217».distFlow_droop_isLurePlantTrajectory`,
  `Papers.«arxiv-2604.23217».distFlowVoltageSq_estimate_iss`.
- `Papers.«arxiv-2604.23217».lvTable_droop_sector_one`,
  `Papers.«arxiv-2604.23217».lvTableQBar_five_ne_1900`,
  `Papers.«arxiv-2604.23217».periodic8Schedule`,
  `Papers.«arxiv-2604.23217».isBoundedSamplingSchedule_periodic8`.

## Source correspondence

- `main-v1.tex`, Section 5 (`main-v1.tex:428-575`, Eqs. `(14)`–`(18)`, Table 1).
- Eq. `(17)` (`main-v1.tex:510`) and Eq. `(18)` (`main-v1.tex:517`) print
  `v_i^2(t) = C_i x(t) - o_i + v_0'^2(t)` instead of `-C_i x(t) - o_i + v_0'^2(t)`
  (`not_eq_lureMeasuredInput_of_eq17_posSign`).
- Customer 5 saturation limit `\bar{q}_5 = √(3600^2 - 3000^2)` equals `600√11 ≈ 1989.97` rather
  than the printed `1900.0` (`lvTableQBar_five_ne_1900`).
-/

public section

namespace Papers.arxiv_2604_23217

open Filter Matrix Set WithLp PaperLib
open scoped Matrix.Norms.L2Operator

/-! ### 1. Saturated Dead-Zone Droop Nonlinearity -/

section DroopNonlinearity

/-- Five-branch piecewise-affine saturated dead-zone droop function `φ_i(w)` of Section 5.1. -/
@[expose] noncomputable def droopSatDeadzone (qBar wMin wm wn wMax w : ℝ) : ℝ :=
  if w ≤ wMin then -qBar
  else if w ≤ wm then -(1 - (w - wMin) / (wm - wMin)) * qBar
  else if w ≤ wn then 0
  else if w ≤ wMax then ((w - wn) / (wMax - wn)) * qBar
  else qBar

lemma droopSatDeadzone_def (qBar wMin wm wn wMax w : ℝ) :
    droopSatDeadzone qBar wMin wm wn wMax w =
      if w ≤ wMin then -qBar
      else if w ≤ wm then -(1 - (w - wMin) / (wm - wMin)) * qBar
      else if w ≤ wn then 0
      else if w ≤ wMax then ((w - wn) / (wMax - wn)) * qBar
      else qBar := rfl

lemma droopSatDeadzone_eq_clamp_sum {qBar wMin wm wn wMax : ℝ}
    (hw1 : wMin < wm) (hw2 : wm ≤ wn) (hw3 : wn < wMax) (w : ℝ) :
    droopSatDeadzone qBar wMin wm wn wMax w =
      -qBar * max 0 (min 1 ((wm - w) / (wm - wMin))) +
        qBar * max 0 (min 1 ((w - wn) / (wMax - wn))) := by
  have hdm : 0 < wm - wMin := sub_pos.mpr hw1
  have hdn : 0 < wMax - wn := sub_pos.mpr hw3
  rw [droopSatDeadzone_def]
  split_ifs with h1 h2 h3 h4
  · have hm1 : 1 ≤ (wm - w) / (wm - wMin) := (one_le_div hdm).mpr (by linarith)
    have hn0 : (w - wn) / (wMax - wn) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdn.le
    rw [min_eq_left hm1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      min_eq_right (hn0.trans (by norm_num)), max_eq_left hn0]
    ring
  · have hm0 : 0 ≤ (wm - w) / (wm - wMin) := div_nonneg (by linarith) hdm.le
    have hm1 : (wm - w) / (wm - wMin) ≤ 1 := (div_le_one hdm).mpr (by linarith)
    have hn0 : (w - wn) / (wMax - wn) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdn.le
    rw [min_eq_right hm1, max_eq_right hm0, min_eq_right (hn0.trans (by norm_num)),
      max_eq_left hn0]
    field_simp [hdm.ne']
    ring
  · have hm0 : (wm - w) / (wm - wMin) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdm.le
    have hn0 : (w - wn) / (wMax - wn) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdn.le
    rw [min_eq_right (hm0.trans (by norm_num)), max_eq_left hm0,
      min_eq_right (hn0.trans (by norm_num)), max_eq_left hn0]
    ring
  · have hm0 : (wm - w) / (wm - wMin) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdm.le
    have hn0 : 0 ≤ (w - wn) / (wMax - wn) := div_nonneg (by linarith) hdn.le
    have hn1 : (w - wn) / (wMax - wn) ≤ 1 := (div_le_one hdn).mpr (by linarith)
    rw [min_eq_right (hm0.trans (by norm_num)), max_eq_left hm0, min_eq_right hn1,
      max_eq_right hn0]
    ring
  · have hm0 : (wm - w) / (wm - wMin) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hdm.le
    have hn1 : 1 ≤ (w - wn) / (wMax - wn) := (one_le_div hdn).mpr (by linarith)
    rw [min_eq_right (hm0.trans (by norm_num)), max_eq_left hm0, min_eq_left hn1,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    ring

private lemma glue_lip01 {f : ℝ → ℝ} (c : ℝ)
    (hL : ∀ x y, x ≤ y → y ≤ c → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    (hR : ∀ x y, c ≤ x → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x) :
    ∀ x y, x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x := by
  intro x y hxy
  rcases le_total y c with hyc | hcy
  · exact hL x y hxy hyc
  · rcases le_total x c with hxc | hcx
    · have h1 := hL x c hxc le_rfl
      have h2 := hR c y le_rfl hcy
      exact ⟨by linarith, by linarith⟩
    · exact hR x y hcx hxy

private lemma glue_lip01_Ici {f : ℝ → ℝ} (a c : ℝ)
    (hL : ∀ x y, a ≤ x → x ≤ y → y ≤ c → 0 ≤ f y - f x ∧ f y - f x ≤ y - x)
    (hR : ∀ x y, c ≤ x → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x) :
    ∀ x y, a ≤ x → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x := by
  intro x y hax hxy
  rcases le_total y c with hyc | hcy
  · exact hL x y hax hxy hyc
  · rcases le_total x c with hxc | hcx
    · have h1 := hL x c hax hxc le_rfl
      have h2 := hR c y le_rfl hcy
      exact ⟨by linarith, by linarith⟩
    · exact hR x y hcx hxy

private lemma droopSatDeadzone_lip01 {qBar wMin wm wn wMax : ℝ}
    (hq : 0 < qBar) (hw1 : wMin < wm) (hw2 : wm ≤ wn) (hw3 : wn < wMax)
    (hs1 : qBar ≤ wm - wMin) (hs2 : qBar ≤ wMax - wn) :
    ∀ x y : ℝ, x ≤ y →
      0 ≤ droopSatDeadzone qBar wMin wm wn wMax y - droopSatDeadzone qBar wMin wm wn wMax x ∧
      droopSatDeadzone qBar wMin wm wn wMax y - droopSatDeadzone qBar wMin wm wn wMax x ≤
        y - x := by
  let f := droopSatDeadzone qBar wMin wm wn wMax
  have h1 : ∀ x y, x ≤ y → y ≤ wMin → 0 ≤ f y - f x ∧ f y - f x ≤ y - x := fun x y hxy hy ↦ by
    have hx : x ≤ wMin := hxy.trans hy
    simp [f, droopSatDeadzone_def, hx, hy, hxy]
  have hf_mid1 : ∀ x, wMin ≤ x → x ≤ wm →
      f x = -(1 - (x - wMin) / (wm - wMin)) * qBar := fun x hx1 hx2 ↦ by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simp only [f, droopSatDeadzone_def, le_rfl, ↓reduceIte, sub_self, zero_div, sub_zero,
        one_mul, neg_mul]
    · simp [f, droopSatDeadzone_def, not_le.mpr hlt, hx2]
  have h2 : ∀ x y, wMin ≤ x → x ≤ y → y ≤ wm → 0 ≤ f y - f x ∧ f y - f x ≤ y - x :=
      fun x y hx hxy hy ↦ by
    rw [hf_mid1 x hx (hxy.trans hy), hf_mid1 y (hx.trans hxy) hy]
    have hdm : 0 < wm - wMin := sub_pos.mpr hw1
    have hdiff : -(1 - (y - wMin) / (wm - wMin)) * qBar -
        (-(1 - (x - wMin) / (wm - wMin)) * qBar) = (qBar / (wm - wMin)) * (y - x) := by
      field_simp [hdm.ne']
      ring
    rw [hdiff]
    have hsl0 : 0 ≤ qBar / (wm - wMin) := div_nonneg hq.le hdm.le
    have hsl1 : qBar / (wm - wMin) ≤ 1 := (div_le_one hdm).mpr hs1
    exact ⟨mul_nonneg hsl0 (sub_nonneg.mpr hxy),
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsl1 (sub_nonneg.mpr hxy)⟩
  have hf_zero : ∀ x, wm ≤ x → x ≤ wn → f x = 0 := fun x hx1 hx2 ↦ by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hdm : 0 < wm - wMin := sub_pos.mpr hw1
      simp [f, droopSatDeadzone_def, not_le.mpr hw1, div_self hdm.ne']
    · simp [f, droopSatDeadzone_def, not_le.mpr (hw1.trans hlt), not_le.mpr hlt, hx2]
  have h3 : ∀ x y, wm ≤ x → x ≤ y → y ≤ wn → 0 ≤ f y - f x ∧ f y - f x ≤ y - x :=
      fun x y hx hxy hy ↦ by
    rw [hf_zero x hx (hxy.trans hy), hf_zero y (hx.trans hxy) hy, sub_self]
    exact ⟨le_rfl, sub_nonneg.mpr hxy⟩
  have hf_mid2 : ∀ x, wn ≤ x → x ≤ wMax →
      f x = ((x - wn) / (wMax - wn)) * qBar := fun x hx1 hx2 ↦ by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · rw [hf_zero wn hw2 le_rfl]
      simp
    · simp [f, droopSatDeadzone_def, not_le.mpr (hw1.trans (hw2.trans_lt hlt)),
        not_le.mpr (hw2.trans_lt hlt), not_le.mpr hlt, hx2]
  have h4 : ∀ x y, wn ≤ x → x ≤ y → y ≤ wMax → 0 ≤ f y - f x ∧ f y - f x ≤ y - x :=
      fun x y hx hxy hy ↦ by
    rw [hf_mid2 x hx (hxy.trans hy), hf_mid2 y (hx.trans hxy) hy]
    have hdn : 0 < wMax - wn := sub_pos.mpr hw3
    have hdiff : ((y - wn) / (wMax - wn)) * qBar - ((x - wn) / (wMax - wn)) * qBar =
        (qBar / (wMax - wn)) * (y - x) := by
      field_simp [hdn.ne']
      ring
    rw [hdiff]
    have hsl0 : 0 ≤ qBar / (wMax - wn) := div_nonneg hq.le hdn.le
    have hsl1 : qBar / (wMax - wn) ≤ 1 := (div_le_one hdn).mpr hs2
    exact ⟨mul_nonneg hsl0 (sub_nonneg.mpr hxy),
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsl1 (sub_nonneg.mpr hxy)⟩
  have hf_top : ∀ x, wMax ≤ x → f x = qBar := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · rw [hf_mid2 wMax hw3.le le_rfl, div_self (sub_pos.mpr hw3).ne', one_mul]
    · simp [f, droopSatDeadzone_def, not_le.mpr (hw1.trans (hw2.trans_lt (hw3.trans hlt))),
        not_le.mpr (hw2.trans_lt (hw3.trans hlt)), not_le.mpr (hw3.trans hlt), not_le.mpr hlt]
  have h5 : ∀ x y, wMax ≤ x → x ≤ y → 0 ≤ f y - f x ∧ f y - f x ≤ y - x := fun x y hx hxy ↦ by
    rw [hf_top x hx, hf_top y (hx.trans hxy), sub_self]
    exact ⟨le_rfl, sub_nonneg.mpr hxy⟩
  have hwn_inf := glue_lip01_Ici wn wMax h4 h5
  have hwm_inf := glue_lip01_Ici wm wn h3 hwn_inf
  have hwMin_inf := glue_lip01_Ici wMin wm h2 hwm_inf
  exact glue_lip01 wMin h1 hwMin_inf

lemma droopSatDeadzone_slope_bounds {qBar wMin wm wn wMax : ℝ}
    (hq : 0 < qBar) (hw1 : wMin < wm) (hw2 : wm ≤ wn) (hw3 : wn < wMax)
    (hs1 : qBar ≤ wm - wMin) (hs2 : qBar ≤ wMax - wn) {a b : ℝ} (hab : a ≠ b) :
    0 ≤ (droopSatDeadzone qBar wMin wm wn wMax a - droopSatDeadzone qBar wMin wm wn wMax b) /
        (a - b) ∧
      (droopSatDeadzone qBar wMin wm wn wMax a - droopSatDeadzone qBar wMin wm wn wMax b) /
        (a - b) ≤ 1 := by
  have hlip := droopSatDeadzone_lip01 hq hw1 hw2 hw3 hs1 hs2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h := hlip a b hlt.le
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have heq : (droopSatDeadzone qBar wMin wm wn wMax a - droopSatDeadzone qBar wMin wm wn wMax b) /
          (a - b) =
        (droopSatDeadzone qBar wMin wm wn wMax b - droopSatDeadzone qBar wMin wm wn wMax a) /
          (b - a) := by
      have : a - b = -(b - a) := by ring
      rw [this, div_neg]
      ring
    rw [heq]
    exact ⟨div_nonneg h.1 hpos.le, (div_le_one hpos).mpr h.2⟩
  · have h := hlip b a hgt.le
    have hpos : 0 < a - b := sub_pos.mpr hgt
    exact ⟨div_nonneg h.1 hpos.le, (div_le_one hpos).mpr h.2⟩

/-- Componentwise saturated dead-zone nonlinearity on `EuclideanSpace ℝ (Fin Nc)`. -/
@[expose] noncomputable def droopNonlinearity {Nc : ℕ} (qBar wMin wm wn wMax : Fin Nc → ℝ)
    (m : EuclideanSpace ℝ (Fin Nc)) : EuclideanSpace ℝ (Fin Nc) :=
  toLp 2 fun i ↦ droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) (m i)

lemma droopNonlinearity_apply {Nc : ℕ} (qBar wMin wm wn wMax : Fin Nc → ℝ)
    (m : EuclideanSpace ℝ (Fin Nc)) (i : Fin Nc) :
    droopNonlinearity qBar wMin wm wn wMax m i =
      droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) (m i) := rfl

/-- Exact characterization of the `ζ = 1` incremental sector condition for the droop saturated
dead-zone nonlinearity: `0 ≤ (φ_i(a) - φ_i(b))/(a - b) ≤ 1` holds iff both linear ramp slopes
`qBar_i / (wm_i - wMin_i)` and `qBar_i / (wMax_i - wn_i)` are at most `1`. -/
theorem droopNonlinearity_sector_one_iff {Nc : ℕ} {qBar wMin wm wn wMax : Fin Nc → ℝ}
    (hq : ∀ i, 0 < qBar i) (hw1 : ∀ i, wMin i < wm i) (hw2 : ∀ i, wm i ≤ wn i)
    (hw3 : ∀ i, wn i < wMax i) :
    IsIncrementalSectorBounded (droopNonlinearity qBar wMin wm wn wMax) (fun _ ↦ 1) ↔
      ∀ i, qBar i ≤ wm i - wMin i ∧ qBar i ≤ wMax i - wn i := by
  constructor
  · intro hsec i
    obtain ⟨φi, hcomp, hbound⟩ := hsec
    have hfeq : ∀ w : ℝ, φi i w =
        droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) w := fun w ↦ by
      have h := hcomp (toLp 2 fun _ : Fin Nc ↦ w) i
      simpa only [droopNonlinearity_apply] using h.symm
    have h1 := (hbound i).2 (wm i) (wMin i) (hw1 i).ne'
    have h2 := (hbound i).2 (wMax i) (wn i) (hw3 i).ne'
    rw [hfeq (wm i), hfeq (wMin i)] at h1
    rw [hfeq (wMax i), hfeq (wn i)] at h2
    have hdm : 0 < wm i - wMin i := sub_pos.mpr (hw1 i)
    have hdn : 0 < wMax i - wn i := sub_pos.mpr (hw3 i)
    have hfm : droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) (wm i) = 0 := by
      simp [droopSatDeadzone_def, not_le.mpr (hw1 i), div_self hdm.ne']
    have hfmin : droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) (wMin i) = -qBar i := by
      simp [droopSatDeadzone_def]
    have hfn : droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) (wn i) = 0 := by
      rcases eq_or_lt_of_le (hw2 i) with heq | hlt
      · simpa only [← heq] using hfm
      · simp [droopSatDeadzone_def, not_le.mpr ((hw1 i).trans hlt), not_le.mpr hlt]
    have hfmax : droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) (wMax i) = qBar i := by
      simp [droopSatDeadzone_def, not_le.mpr ((hw1 i).trans ((hw2 i).trans_lt (hw3 i))),
        not_le.mpr ((hw2 i).trans_lt (hw3 i)), not_le.mpr (hw3 i), div_self hdn.ne']
    rw [hfm, hfmin, zero_sub, neg_neg] at h1
    rw [hfmax, hfn, sub_zero] at h2
    exact ⟨(div_le_one hdm).mp h1.2, (div_le_one hdn).mp h2.2⟩
  · intro hslopes
    refine ⟨fun i w ↦ droopSatDeadzone (qBar i) (wMin i) (wm i) (wn i) (wMax i) w,
      fun _ _ ↦ rfl, fun i ↦ ⟨one_pos, fun a b hab ↦ ?_⟩⟩
    exact droopSatDeadzone_slope_bounds (hq i) (hw1 i) (hw2 i) (hw3 i) (hslopes i).1
      (hslopes i).2 hab

/-- Sharpness witness: when `qBar = 2 > wm - wMin = 1`, the saturated dead-zone droop function
violates `ζ = 1` incremental sector boundedness. -/
theorem not_droopSatDeadzone_sector_one_of_steep :
    ¬ IsIncrementalSectorBounded
        (droopNonlinearity (fun _ : Fin 1 ↦ 2) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ 1)) (fun _ ↦ 1) := by
  intro hsec
  have h := (droopNonlinearity_sector_one_iff (Nc := 1)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num)).mp hsec 0
  norm_num at h

end DroopNonlinearity

/-! ### 2. Linearized DistFlow Matrices, Coordinate Transformation, and Voltage ISS -/

section DistFlowModel

/-- State matrix `A = diag(-a_{g,1}, ..., -a_{g,Nc})` of Eq. (15) (`main-v1.tex:490`). -/
@[expose] def distFlowAMatrix {Nc : ℕ} (ag : Fin Nc → ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.diagonal (-ag)

lemma distFlowAMatrix_def {Nc : ℕ} (ag : Fin Nc → ℝ) :
    distFlowAMatrix ag = Matrix.diagonal (-ag) := rfl

/-- Input matrix `B = -A = diag(a_{g,1}, ..., a_{g,Nc})` of Eq. (15) (`main-v1.tex:490`). -/
@[expose] def distFlowBMatrix {Nc : ℕ} (ag : Fin Nc → ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.diagonal ag

lemma distFlowBMatrix_def {Nc : ℕ} (ag : Fin Nc → ℝ) :
    distFlowBMatrix ag = Matrix.diagonal ag := rfl

lemma distFlowBMatrix_eq_neg_distFlowAMatrix {Nc : ℕ} (ag : Fin Nc → ℝ) :
    distFlowBMatrix ag = -distFlowAMatrix ag := by
  ext i j
  by_cases h : i = j <;> simp [distFlowBMatrix_def, distFlowAMatrix_def, Matrix.diagonal, h]

/-- Output matrix `C` of Eq. (16) (`main-v1.tex:495`) for radial reactances `X, X'`. -/
@[expose] def distFlowCMatrix {Nc : ℕ} (X Xp : Fin Nc → ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.of fun i j ↦
    -2 * ((Finset.univ.filter fun k : Fin Nc ↦ k.1 ≤ min i.1 j.1).sum X +
      if i = j then Xp i else 0)

lemma distFlowCMatrix_apply {Nc : ℕ} (X Xp : Fin Nc → ℝ) (i j : Fin Nc) :
    distFlowCMatrix X Xp i j =
      -2 * ((Finset.univ.filter fun k : Fin Nc ↦ k.1 ≤ min i.1 j.1).sum X +
        if i = j then Xp i else 0) := rfl

lemma distFlowCMatrix_isHermitian {Nc : ℕ} (X Xp : Fin Nc → ℝ) :
    (distFlowCMatrix X Xp).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, distFlowCMatrix_apply, min_comm j.1 i.1]
  by_cases h : j = i
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Branch-connection voltage drop function `β'_j(ρ, q_c)` in Section 5.1. -/
@[expose] def betaPrime {Nc : ℕ} (Rp Xp : Fin Nc → ℝ) (j : ℤ) (rho qc : ℝ) : ℝ :=
  if _h0 : 0 ≤ j then
    if hj : j.toNat < Nc then Rp ⟨j.toNat, hj⟩ * rho + Xp ⟨j.toNat, hj⟩ * qc else 0
  else 0

/-- Downstream active/reactive load term `\bar{o}_j(ρ, q_c)` in Section 5.1. -/
@[expose] def downstreamDisturbanceOBar {Nc : ℕ} (R X Rp Xp : Fin Nc → ℝ)
    (j : Fin Nc) (rho qc : Fin Nc → ℝ) : ℝ :=
  2 * ((Finset.univ.filter fun k : Fin Nc ↦ j.1 < k.1).sum fun k ↦ X j * qc k - R j * rho k) -
    2 * (if h : j.1 + 1 < Nc then
      betaPrime Rp Xp (j.1 + 1 : ℕ) (rho ⟨j.1 + 1, h⟩) (qc ⟨j.1 + 1, h⟩) else 0)

/-- Cumulative line-load disturbance injection `o_i(ρ, q_c)` in Section 5.1. -/
@[expose] def downstreamDisturbanceO {Nc : ℕ} (R X Rp Xp : Fin Nc → ℝ)
    (rho qc : Fin Nc → ℝ) (i : Fin Nc) : ℝ :=
  (Finset.univ.filter fun j : Fin Nc ↦ j.1 ≤ i.1).sum
      (fun j ↦ downstreamDisturbanceOBar R X Rp Xp j rho qc) +
    (Finset.univ.filter fun j : Fin Nc ↦ j.1 < i.1).sum
      fun j ↦ betaPrime Rp Xp j.1 (rho j) (qc j)

/-- Measured auxiliary input `u_i(t) = \bar{v}^2 - v_0'^2(t) + o_i(t)` of Section 5.1. -/
@[expose] def droopAuxiliaryInput {Nc : ℕ} (vBar : ℝ) (v0Sq : ℝ → ℝ)
    (o : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) : EuclideanSpace ℝ (Fin Nc) :=
  toLp 2 fun i ↦ vBar ^ 2 - v0Sq r + o r i

lemma droopAuxiliaryInput_apply {Nc : ℕ} (vBar : ℝ) (v0Sq : ℝ → ℝ)
    (o : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) (i : Fin Nc) :
    droopAuxiliaryInput vBar v0Sq o r i = vBar ^ 2 - v0Sq r + o r i := rfl

/-- Repaired squared customer voltage `v_i^2(t) = -C_i x(t) - o_i(t) + v_0'^2(t)` matching
`m_i = C_i x + u_i = \bar{v}^2 - v_i^2` (fixing the sign on `C_i x` in
Eq. (17), `main-v1.tex:509`). -/
@[expose] noncomputable def distFlowVoltageSq {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (v0Sq : ℝ → ℝ) (o x : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) : EuclideanSpace ℝ (Fin Nc) :=
  toLp 2 fun i ↦ -(Matrix.toEuclideanLin C (x r) i) - o r i + v0Sq r

lemma distFlowVoltageSq_apply {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (v0Sq : ℝ → ℝ) (o x : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) (i : Fin Nc) :
    distFlowVoltageSq C v0Sq o x r i = -(Matrix.toEuclideanLin C (x r) i) - o r i + v0Sq r := rfl

/-- Literally printed Eq. (17) (`main-v1.tex:509`, `+ C_i x(t)` sign), retained as a witness
against `m_i = \bar{v}^2 - v_i^2`. -/
@[expose] noncomputable def distFlowVoltageSqRaw {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (v0Sq : ℝ → ℝ) (o x : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) : EuclideanSpace ℝ (Fin Nc) :=
  toLp 2 fun i ↦ Matrix.toEuclideanLin C (x r) i - o r i + v0Sq r

lemma distFlowVoltageSqRaw_apply {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (v0Sq : ℝ → ℝ) (o x : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) (i : Fin Nc) :
    distFlowVoltageSqRaw C v0Sq o x r i = Matrix.toEuclideanLin C (x r) i - o r i + v0Sq r := rfl

/-- Equivalence between the droop reactive-power ODE `\dot{q}_{g,i} = -a_{g,i} q_{g,i} +
a_{g,i} φ_i(\bar{v}^2 - v_i^2)` and `IsLurePlantTrajectory` on `(distFlowAMatrix ag,
distFlowBMatrix ag, C)` with `u = droopAuxiliaryInput vBar v0Sq o` and `d = 0`. -/
theorem distFlow_droop_isLurePlantTrajectory {Nc : ℕ} (ag : Fin Nc → ℝ)
    (C : Matrix (Fin Nc) (Fin Nc) ℝ) (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (vBar : ℝ) (v0Sq : ℝ → ℝ) (o qg : ℝ → EuclideanSpace ℝ (Fin Nc))
    (hcont : ContinuousOn qg (Ici 0))
    (hdyn : ∀ r : ℝ, 0 ≤ r →
      HasDerivWithinAt qg
        (toLp 2 fun i ↦ -ag i * qg r i +
          ag i * φ (toLp 2 fun j ↦ vBar ^ 2 - distFlowVoltageSq C v0Sq o qg r j) i)
        (Ici r) r) :
    (∀ r i, vBar ^ 2 - distFlowVoltageSq C v0Sq o qg r i =
      lureMeasuredInput C (droopAuxiliaryInput vBar v0Sq o) (fun _ ↦ 0) qg r i) ∧
    IsLurePlantTrajectory (distFlowAMatrix ag) (distFlowBMatrix ag) C φ
      (droopAuxiliaryInput vBar v0Sq o) (fun _ ↦ 0) qg := by
  have hm_eq : ∀ r : ℝ, (toLp 2 fun j ↦ vBar ^ 2 - distFlowVoltageSq C v0Sq o qg r j) =
      lureMeasuredInput C (droopAuxiliaryInput vBar v0Sq o) (fun _ ↦ 0) qg r := by
    intro r
    ext i
    rw [PiLp.toLp_apply, distFlowVoltageSq_apply, lureMeasuredInput_def, PiLp.add_apply,
      PiLp.add_apply, droopAuxiliaryInput_apply, PiLp.zero_apply, add_zero]
    ring
  refine ⟨fun r i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin Nc) ↦ v i) (hm_eq r), hcont, ?_⟩
  intro r hr
  refine (hdyn r hr).congr_deriv ?_
  ext i
  rw [hm_eq r]
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, distFlowAMatrix_def,
    distFlowBMatrix_def, Matrix.mulVec_diagonal, Pi.neg_apply, neg_mul]

/-- Counterexample witness for Eq. (17) (`main-v1.tex:509`): the literally printed sign `+ C_i x(t)`
contradicts the Section 5.1 coordinate-change identity `m_i = \bar{v}^2 - v_i^2 = C_i x + u_i`
whenever `(C x(r))_i ≠ 0`. -/
theorem not_eq_lureMeasuredInput_of_eq17_posSign {Nc : ℕ}
    (C : Matrix (Fin Nc) (Fin Nc) ℝ) (vBar : ℝ) (v0Sq : ℝ → ℝ)
    (o x : ℝ → EuclideanSpace ℝ (Fin Nc)) (r : ℝ) (i : Fin Nc)
    (h : vBar ^ 2 - distFlowVoltageSqRaw C v0Sq o x r i =
      lureMeasuredInput C (droopAuxiliaryInput vBar v0Sq o) (fun _ ↦ 0) x r i) :
    Matrix.toEuclideanLin C (x r) i = 0 := by
  rw [distFlowVoltageSqRaw_apply, lureMeasuredInput_def, PiLp.add_apply, PiLp.add_apply,
    droopAuxiliaryInput_apply, PiLp.zero_apply, add_zero] at h
  linarith

lemma distFlowVoltageSq_sub_norm_le {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (v0Sq : ℝ → ℝ) (o x xhat : ℝ → EuclideanSpace ℝ (Fin Nc)) (s : ℝ) :
    ‖distFlowVoltageSq C v0Sq o x s - distFlowVoltageSq C v0Sq o xhat s‖ ≤
      ‖C‖ * ‖x s - xhat s‖ := by
  have heq : distFlowVoltageSq C v0Sq o x s - distFlowVoltageSq C v0Sq o xhat s =
      -Matrix.toEuclideanLin C (x s - xhat s) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.neg_apply, distFlowVoltageSq_apply, Matrix.toLpLin_apply,
      show ofLp (x s - xhat s) = ofLp (x s) - ofLp (xhat s) from rfl, Matrix.mulVec_sub,
      Pi.sub_apply]
    ring
  rw [heq, norm_neg]
  exact Matrix.l2_opNorm_mulVec C (x s - xhat s)

/-- Attack-independent ISS bound on the reconstructed customer squared voltages `v^2(s)` from
Theorem 2 (`thm_multi_observer`) and `‖v^2(s) - \hat{v}^2(s)‖ ≤ ‖C‖ * ‖x(s) - \hat{x}(s)‖`. -/
theorem distFlowVoltageSq_estimate_iss {Nc Na : ℕ} (h2Na : 2 * Na < Nc)
    {A B C : Matrix (Fin Nc) (Fin Nc) ℝ} (hC : C ≠ 0) {ζ : Fin Nc → ℝ}
    {K L : ∀ o : ObserverIdx Nc Na, Matrix (Fin Nc) (observerSensorIdx o) ℝ}
    {Tmax ν μd μw : ℝ} (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (hμw : 0 < μw)
    {P1 P2 P3 : Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ}
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (N : Fin 6 → Matrix (ObserverIdx Nc Na × Fin Nc) (ObserverIdx Nc Na × Fin Nc) ℝ)
    {u : ObserverIdx Nc Na × Fin Nc → ℝ} (hu : ∀ i, 0 < u i)
    (hζ : ∀ i, 0 < ζ i)
    (hlmi1 : (-lmiCombined1 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef)
    (hlmi2 : (-lmiCombined2 (stackedMat A) (stackedMat B) (stackedMat C)
      (stackedEBar (ObserverIdx Nc Na) ζ) P1 P2 P3 (Matrix.diagonal u)
      (stackedCStar C) (stackedGain K) (stackedGain L) N ν μd μw Tmax).PosDef) :
    ∃ (βv : ℝ → ℝ → ℝ) (γv : ℝ → ℝ),
      ODE.IsClassKL βv ∧ ODE.IsClassKInf γv ∧
      ∀ {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)},
        IsIncrementalSectorBounded φ ζ →
        ∀ {Tmin : ℝ} {t : ℕ → ℝ}, IsBoundedSamplingSchedule t Tmin Tmax →
          ∀ (v0Sq : ℝ → ℝ) (o : ℝ → EuclideanSpace ℝ (Fin Nc))
            {u_in d a η x : ℝ → EuclideanSpace ℝ (Fin Nc)}
            {xhat : ObserverIdx Nc Na → ℝ → EuclideanSpace ℝ (Fin Nc)}
            {xhat₀ : EuclideanSpace ℝ (Fin Nc)},
            (∀ obs, xhat obs 0 = xhat₀) →
            IsAttackBounded Nc Na a →
            ContinuousOn u_in (Ici 0) → ContinuousOn d (Ici 0) →
            IsLurePlantTrajectory A B C φ u_in d x →
            IsMultiObserverTrajectory A B C φ K L u_in (lureOutput C u_in d a η x) t xhat →
            let tilde_z : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
              fun r ↦ stackVec (fun obs ↦ x r - xhat obs r)
            let δ : ℝ → EuclideanSpace ℝ (ObserverIdx Nc Na × Fin Nc) :=
              fun r ↦ tilde_z r - tilde_z (sampleTime t r)
            ∀ s : ℝ, 0 ≤ s →
              ‖distFlowVoltageSq C v0Sq o x s -
                  distFlowVoltageSq C v0Sq o (selectedEstimate h2Na xhat) s‖ ≤
                max (βv ‖x 0 - selectedEstimate h2Na xhat 0‖ s)
                  (γv (disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s)) := by
  obtain ⟨βx, γx, hβx, hγx, hx_bound⟩ := thm_multi_observer h2Na hT hν hμd hμw hP1 hP2 hP3
    N hu hζ hlmi1 hlmi2
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  refine ⟨fun r s ↦ ‖C‖ * βx r s, fun r ↦ ‖C‖ * γx r,
    hβx.const_mul hC_pos, hγx.const_mul hC_pos, ?_⟩
  intro φ hφ Tmin t ht v0Sq o u_in d a η x xhat xhat₀ hinit ha hu_cont hd_cont hx_traj
    hxhat_traj tilde_z δ s hs_nn
  have hvolt := distFlowVoltageSq_sub_norm_le C v0Sq o x (selectedEstimate h2Na xhat) s
  have hmain := hx_bound hφ ht hinit ha hu_cont hd_cont hx_traj hxhat_traj s hs_nn
  calc ‖distFlowVoltageSq C v0Sq o x s -
          distFlowVoltageSq C v0Sq o (selectedEstimate h2Na xhat) s‖
      ≤ ‖C‖ * ‖x s - selectedEstimate h2Na xhat s‖ := hvolt
    _ ≤ ‖C‖ * max (βx ‖x 0 - selectedEstimate h2Na xhat 0‖ s)
          (γx (disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s)) :=
        mul_le_mul_of_nonneg_left hmain hC_pos.le
    _ = max (‖C‖ * βx ‖x 0 - selectedEstimate h2Na xhat 0‖ s)
          (‖C‖ * γx (disturbanceSupNorm δ d (fun r ↦ η (sampleTime t r)) s)) :=
        mul_max_of_nonneg _ _ hC_pos.le

end DistFlowModel

/-! ### 3. Table 1 Simulation Parameters (`Nc = 5`) and Periodic Sampling Schedule -/

section SimulationScenario

/-- Line resistances `R_i (Ω)` from Table 1 (`main-v1.tex:547`). -/
@[expose] def lvTableR : Fin 5 → ℝ := ![0.00343, 0.00172, 0.00343, 0.00515, 0.00172]

/-- Line reactances `X_i (Ω)` from Table 1 (`main-v1.tex:547`). -/
@[expose] def lvTableX : Fin 5 → ℝ := ![0.04711, 0.02356, 0.04711, 0.07067, 0.02356]

/-- Drop resistances `R'_i (Ω)` from Table 1 (`main-v1.tex:547`). -/
@[expose] def lvTableRp : Fin 5 → ℝ := ![0.00147, 0.00662, 0.00147, 0.00147, 0.00147]

/-- Drop reactances `X'_i (Ω)` from Table 1 (`main-v1.tex:547`). -/
@[expose] def lvTableXp : Fin 5 → ℝ := ![0.02157, 0.09707, 0.02157, 0.02157, 0.02157]

/-- Inverter active power generation `ρ_{g,i} (W)` from Table 1. -/
@[expose] def lvTablePg : Fin 5 → ℝ := ![3500, 5500, 4000, 4500, 3000]

/-- Customer active power consumption `ρ_{c,i} (W)` from Table 1. -/
@[expose] def lvTablePc : Fin 5 → ℝ := ![2295, 5440, 5440, 2295, 2720]

/-- Customer reactive power consumption `q_{c,i} (VAr)` from Table 1. -/
@[expose] def lvTableQc : Fin 5 → ℝ := ![300, 960, 480, 600, 400]

/-- Maximum inverter apparent power `\bar{s}_i (VA)` from Table 1. -/
@[expose] def lvTableSBar : Fin 5 → ℝ := ![4200, 6500, 4700, 5300, 3600]

/-- Exact reactive-power saturation limits `\bar{q}_i = √(\bar{s}_i^2 - ρ_{g,i}^2)`. -/
@[expose] noncomputable def lvTableQBar (i : Fin 5) : ℝ :=
  Real.sqrt (lvTableSBar i ^ 2 - lvTablePg i ^ 2)

/-- Lower droop saturation threshold `w_{min,i} = -14899.4 (V^2)`. -/
@[expose] def lvDroopWMin : Fin 5 → ℝ := fun _ ↦ -14899.4

/-- Upper droop saturation threshold `w_{max,i} = 14899.4 (V^2)`. -/
@[expose] def lvDroopWMax : Fin 5 → ℝ := fun _ ↦ 14899.4

/-- All five customers in Table 1 satisfy `IsIncrementalSectorBounded` with `ζ = 1`. -/
theorem lvTable_droop_sector_one :
    IsIncrementalSectorBounded
      (droopNonlinearity lvTableQBar lvDroopWMin 0 0 lvDroopWMax) (fun _ ↦ 1) := by
  rw [droopNonlinearity_sector_one_iff]
  · intro i
    have hle : lvTableQBar i ≤ 14899.4 := by
      have hsq : lvTableSBar i ^ 2 - lvTablePg i ^ 2 ≤ (14899.4 : ℝ) ^ 2 := by
        fin_cases i <;> norm_num [lvTableSBar, lvTablePg]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
    simp only [lvDroopWMin, lvDroopWMax, Pi.zero_apply]
    constructor <;> linarith
  · intro i
    fin_cases i <;> exact Real.sqrt_pos.mpr (by norm_num [lvTableSBar, lvTablePg])
  · intro _; norm_num [lvDroopWMin]
  · intro _; exact le_rfl
  · intro _; norm_num [lvDroopWMax]

/-- Arithmetic counterexample witness for Table 1 (`main-v1.tex:552`): for customer 5
(`i = 4`, `\bar{s}_5 = 3600`, `ρ_{g,5} = 3000`), `\bar{q}_5 = √3960000 = 600√11 ∈ (1989, 1990)`,
not `1900.0`. -/
theorem lvTableQBar_five_ne_1900 :
    lvTableQBar 4 = Real.sqrt 3960000 ∧
      1989 < lvTableQBar 4 ∧ lvTableQBar 4 < 1990 ∧ lvTableQBar 4 ≠ 1900 := by
  have heq : lvTableQBar 4 = Real.sqrt 3960000 := by
    simp only [lvTableQBar, lvTableSBar, lvTablePg]
    norm_num
  have hlo : 1989 < Real.sqrt 3960000 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3960000 < 1990 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨heq, heq ▸ hlo, heq ▸ hhi, ?_⟩
  linarith [heq ▸ hlo]

/-- Periodic 8-step inter-sample interval sequence
`{T̄, 0.7T̄, 0.2T̄, 0.6T̄, 0.4T̄, T̄, 0.9T̄, 0.5T̄}` from Section 5.2 (`line 567`). -/
@[expose] noncomputable def periodic8Step (Tmax : ℝ) (k : ℕ) : ℝ :=
  Tmax * (![1, 7 / 10, 1 / 5, 3 / 5, 2 / 5, 1, 9 / 10, 1 / 2]
    ⟨k % 8, Nat.mod_lt k (by decide)⟩)

/-- Sampling instants `t_k = ∑_{i=0}^{k-1} periodic8Step Tmax i` from Section 5.2. -/
@[expose] noncomputable def periodic8Schedule (Tmax : ℝ) (k : ℕ) : ℝ :=
  (Finset.range k).sum (periodic8Step Tmax)

lemma periodic8Schedule_zero (Tmax : ℝ) : periodic8Schedule Tmax 0 = 0 := by
  simp [periodic8Schedule]

lemma periodic8Schedule_step (Tmax : ℝ) (k : ℕ) :
    periodic8Schedule Tmax (k + 1) - periodic8Schedule Tmax k = periodic8Step Tmax k := by
  simp [periodic8Schedule, Finset.sum_range_succ]

lemma periodic8Step_mem_Icc {Tmax : ℝ} (hT : 0 < Tmax) (k : ℕ) :
    Tmax / 5 ≤ periodic8Step Tmax k ∧ periodic8Step Tmax k ≤ Tmax := by
  have hratio : ∀ j : Fin 8,
      (1 / 5 : ℝ) ≤ ![1, 7 / 10, 1 / 5, 3 / 5, 2 / 5, 1, 9 / 10, 1 / 2] j ∧
      (![1, 7 / 10, 1 / 5, 3 / 5, 2 / 5, 1, 9 / 10, 1 / 2] j : ℝ) ≤ 1 := by
    intro j
    fin_cases j <;> norm_num
  obtain ⟨hlo, hhi⟩ := hratio ⟨k % 8, Nat.mod_lt k (by decide)⟩
  simp only [periodic8Step]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Section 5.2's 8-step periodic schedule satisfies `IsBoundedSamplingSchedule` with
`\underline{T} = T̄ / 5` and `\bar{T} = T̄` whenever `0 < T̄`. -/
theorem isBoundedSamplingSchedule_periodic8 {Tmax : ℝ} (hT : 0 < Tmax) :
    IsBoundedSamplingSchedule (periodic8Schedule Tmax) (Tmax / 5) Tmax := by
  have hstep := periodic8Step_mem_Icc hT
  have hstrict : StrictMono (periodic8Schedule Tmax) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hdiff := periodic8Schedule_step Tmax k
    have hpos : 0 < periodic8Step Tmax k := lt_of_lt_of_le (by positivity) (hstep k).1
    linarith
  have hevent : Dynamics.IsEventSchedule (periodic8Schedule Tmax) :=
    ⟨periodic8Schedule_zero Tmax, hstrict.monotone⟩
  have hlin : ∀ k : ℕ, (k : ℝ) * (Tmax / 5) ≤ periodic8Schedule Tmax k := by
    intro k
    induction k with
    | zero => simp [periodic8Schedule_zero]
    | succ m ih =>
      have h1 := periodic8Schedule_step Tmax m
      have h2 := (hstep m).1
      push_cast
      linarith
  have htend : Tendsto (periodic8Schedule Tmax) atTop atTop :=
    tendsto_atTop_mono hlin (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine ⟨hevent, hstrict, htend, by positivity, by linarith, fun k ↦ ?_⟩
  rw [periodic8Schedule_step]
  exact hstep k

end SimulationScenario

end Papers.arxiv_2604_23217
