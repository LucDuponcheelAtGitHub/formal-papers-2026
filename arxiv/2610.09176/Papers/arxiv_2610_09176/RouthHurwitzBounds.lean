module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "A family of Hurwitz polynomial vector fields in $\mathbb{R}^3$ having non-constant periodic
   orbits", arXiv:2610.09176, https://arxiv.org/abs/2610.09176. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda and Salomón Rebollo-Perdomo,
"A family of Hurwitz polynomial vector fields in R^3 having non-constant periodic orbits",
arXiv:2610.09176 (v2, 2026), https://arxiv.org/abs/2610.09176.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09176.FamilySymmetry
public import Papers.arxiv_2610_09176.PeriodicOrbit

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Constructions

/-!
# Routh–Hurwitz Coefficient Bounds, Slice Positivity, and Open Parameter Region

This module formalizes Steps 1–3 of Section 2 and Lemma 3 of Castañeda and Rebollo-Perdomo
(`arXiv:2610.09176v1`):

1. **Step 1 (`charCoeff2_pos`)**: global positivity of the quadratic characteristic coefficient
   `c₂(μ, x, z) > 0` for `0 < μ < 1323 / 18650`.
2. **Step 2 (`charCoeff0_pos`)**: rectangle localization and global positivity of the constant
   characteristic coefficient `c₀(μ, e, x, z) > 0` for `0 < μ < 1 / 500` and `0 < e ≤ 1 / 6`.
3. **Slice Hurwitz stability (`hurwitz_en_plano_xz`)**: exact sum-of-squares positivity of the
   Routh–Hurwitz determinant `d(1/1000, 1/10, x, z) > 0` across all `(x, z) ∈ ℝ²`, establishing that
   `hurwitzFamilyField (1/1000) (1/10)` is Hurwitz on `ℝ³`.
4. **Step 3 (`exists_open_region_hurwitz`)**: weighted-degree asymptotic dominance `d = D₁₂ + R`
   outside a compact sublevel set `{x⁴ + z² ≤ s₀}` and compactness extension from `(1/1000, 1/10)`
   to a nonempty open subset `U ⊆ (0, 1/500) × (0, 1/6)` on which `hurwitzFamilyField μ e` is
   Hurwitz everywhere on `ℝ³`.

## Main declarations

* `Papers.arxiv_2610_09176.charCoeff2_pos`: Step 1 positivity of `charCoeff2`.
* `Papers.arxiv_2610_09176.auxPolyF3_ge`, `Papers.arxiv_2610_09176.auxPolyF3_pos_of_not_mem`,
  `Papers.arxiv_2610_09176.auxPolyF4_ge`, `Papers.arxiv_2610_09176.auxPolyF4_pos_of_not_mem`,
  `Papers.arxiv_2610_09176.auxPolyF3_mul_auxPolyF4_ge`,
  `Papers.arxiv_2610_09176.auxPolyG_ge_nine_of_mem_rect`,
  `Papers.arxiv_2610_09176.charCoeff0_pos`: Step 2 bounds and global positivity of `charCoeff0`.
* `Papers.arxiv_2610_09176.routhHurd_base_pos`,
  `Papers.arxiv_2610_09176.isHurwitzStable_fderiv_hurwitzFamilyField_base_xz`,
  `Papers.arxiv_2610_09176.isHurwitzVectorField_hurwitzFamilyField_base`: Lemma 3.
* `Papers.arxiv_2610_09176.routhD12`, `Papers.arxiv_2610_09176.routhRem`,
  `Papers.arxiv_2610_09176.routhHurd_eq_routhD12_add_routhRem`,
  `Papers.arxiv_2610_09176.routhD12_ge`, `Papers.arxiv_2610_09176.exists_routhRem_bound`,
  `Papers.arxiv_2610_09176.exists_open_region_hurwitz`: Step 3 weighted-degree asymptotics and
  open parameter neighborhood `U ⊆ (0, 1/500) × (0, 1/6)`.

## Source correspondence

- Source file: `version-final-v2.tex` (`arXiv:2610.09176v1`).
- Step 1 (, line 432): `charCoeff2_pos`.
- Step 2 (, lines 435–496): `auxPolyF3_ge`, `auxPolyF3_pos_of_not_mem`,
  `auxPolyF4_ge`, `auxPolyF4_pos_of_not_mem`, `auxPolyF3_mul_auxPolyF4_ge`,
  `auxPolyG_ge_nine_of_mem_rect`, `charCoeff0_pos`.
- Lemma 3 (, lines 351–354 & 712–854): `routhHurd_base_pos`,
  `isHurwitzStable_fderiv_hurwitzFamilyField_base_xz`,
  `isHurwitzVectorField_hurwitzFamilyField_base`.
- Step 3 (, lines 500–559): `routhD12`, `routhRem`,
  `routhHurd_eq_routhD12_add_routhRem`, `routhD12_ge`, `exists_routhRem_bound`,
  `exists_open_region_hurwitz`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_09176

/-! ### 1. Step 1: Positivity of `charCoeff2` -/

section Step1

/-- **Step 1**: for `0 < μ < 1323 / 18650`, the quadratic characteristic coefficient
`charCoeff2 μ x z` is strictly positive for every `(x, z) ∈ ℝ²`. -/
theorem charCoeff2_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1323 / 18650) (x z : ℝ) :
    0 < charCoeff2 μ x z := by
  rw [charCoeff2_def]
  have hsq1 : 0 ≤ 6 * (x ^ 2 - 125 / 63) ^ 2 := by positivity
  have hsq2 : 0 ≤ 800 * z ^ 2 / 21 := by positivity
  nlinarith

end Step1

/-! ### 2. Step 2: Rectangle Localization and Positivity of `charCoeff0` -/

section Step2

/-- Global minimum bound `auxPolyF3 x z ≥ -7225 / 84` for all `(x, z) ∈ ℝ²`. -/
theorem auxPolyF3_ge (x z : ℝ) : -7225 / 84 ≤ auxPolyF3 x z := by
  have hid : auxPolyF3 x z =
      21 * (x ^ 2 - 125 / 42) ^ 2 + 400 * z ^ 2 - 7225 / 84 := by
    rw [auxPolyF3_def]; ring
  rw [hid]
  nlinarith [sq_nonneg (x ^ 2 - 125 / 42), sq_nonneg z]

/-- Outside the rectangle `[-5/2, 5/2] × [-1/2, 1/2]`, `auxPolyF3 x z > 0`. -/
theorem auxPolyF3_pos_of_not_mem {x z : ℝ} (hx : 5 / 2 < |x| ∨ 1 / 2 < |z|) :
    0 < auxPolyF3 x z := by
  rcases hx with hx5 | hz1
  · have hid : auxPolyF3 x z = (21 * x ^ 2 - 20) * (x ^ 2 - 5) + 400 * z ^ 2 := by
      rw [auxPolyF3_def]; ring
    have hx2 : 25 / 4 < x ^ 2 := by
      have h : (5 / 2 : ℝ) ^ 2 < |x| ^ 2 := by nlinarith [abs_nonneg x]
      rw [sq_abs] at h
      linarith
    rw [hid]
    nlinarith [sq_nonneg z]
  · have hid : auxPolyF3 x z =
        21 * (x ^ 2 - 125 / 42) ^ 2 + (1344 * z ^ 2 - 289) * (25 / 84) := by
      rw [auxPolyF3_def]; ring
    have hz2 : 1 / 4 < z ^ 2 := by
      have h : (1 / 2 : ℝ) ^ 2 < |z| ^ 2 := by nlinarith [abs_nonneg z]
      rw [sq_abs] at h
      linarith
    rw [hid]
    nlinarith [sq_nonneg (x ^ 2 - 125 / 42)]

/-- Upper bound `auxPolyF3 x z ≤ 16625 / 16` on the rectangle `[-5/2, 5/2] × [-3/5, 3/2]`. -/
theorem auxPolyF3_le_on_rect {x z : ℝ} (hx : |x| ≤ 5 / 2) (hz1 : -3 / 5 ≤ z) (hz2 : z ≤ 3 / 2) :
    auxPolyF3 x z ≤ 16625 / 16 := by
  have hx2 : x ^ 2 ≤ 25 / 4 := by
    have h : |x| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h
    linarith
  have hz_sq : z ^ 2 ≤ 9 / 4 := by nlinarith
  have hid : 16625 / 16 - auxPolyF3 x z =
      (25 / 4 - x ^ 2) * (21 * x ^ 2 + 25 / 4) + 400 * (9 / 4 - z ^ 2) := by
    rw [auxPolyF3_def]; ring
  have h1 : 0 ≤ (25 / 4 - x ^ 2) * (21 * x ^ 2 + 25 / 4) := by
    have ha : 0 ≤ 25 / 4 - x ^ 2 := by linarith
    have hb : 0 ≤ 21 * x ^ 2 + 25 / 4 := by positivity
    exact mul_nonneg ha hb
  linarith

/-- Global minimum bound `auxPolyF4 x z ≥ -21005 / 356` for all `(x, z) ∈ ℝ²`. -/
theorem auxPolyF4_ge (x z : ℝ) : -21005 / 356 ≤ auxPolyF4 x z := by
  have hid : auxPolyF4 x z =
      21 * (x ^ 2 - 16 * z / 21 - 25 / 14) ^ 2 +
        (1424 / 21) * (z - 75 / 178) ^ 2 - 21005 / 356 := by
    rw [auxPolyF4_def]; ring
  rw [hid]
  nlinarith [sq_nonneg (x ^ 2 - 16 * z / 21 - 25 / 14), sq_nonneg (z - 75 / 178)]

/-- Outside the rectangle `[-2, 2] × [-3/5, 3/2]`, `auxPolyF4 x z > 0`. -/
theorem auxPolyF4_pos_of_not_mem {x z : ℝ} (h : 2 < |x| ∨ z < -3 / 5 ∨ 3 / 2 < z) :
    0 < auxPolyF4 x z := by
  rcases h with hx2 | hz_low | hz_high
  · have hid : auxPolyF4 x z =
        80 * (z - x ^ 2 / 5) ^ 2 + (x ^ 2 - 4) * ((89 / 5) * x ^ 2 - 19 / 5) + 24 / 5 := by
      rw [auxPolyF4_def]; ring
    have hxq : 4 < x ^ 2 := by
      have hsq : (2 : ℝ) ^ 2 < |x| ^ 2 := by nlinarith [abs_nonneg x]
      rw [sq_abs] at hsq
      linarith
    rw [hid]
    nlinarith [sq_nonneg (z - x ^ 2 / 5)]
  · have hid : auxPolyF4 x z =
        21 * (x ^ 2 - 93 / 70) ^ 2 + 8213 / 700 +
          (z + 3 / 5) * (80 * z - 48 - 32 * x ^ 2) := by
      rw [auxPolyF4_def]; ring
    have hfac : 0 < (z + 3 / 5) * (80 * z - 48 - 32 * x ^ 2) :=
      mul_pos_of_neg_of_neg (by linarith) (by nlinarith [sq_nonneg x])
    have hsq : 0 ≤ 21 * (x ^ 2 - 93 / 70) ^ 2 := by positivity
    linarith
  · have hid : auxPolyF4 x z =
        21 * (x ^ 2 - (32 * z + 75) / 42) ^ 2 +
          (1424 / 21) * (z - 3 / 2) ^ 2 + (1024 / 7) * (z - 3 / 2) + 557 / 28 := by
      rw [auxPolyF4_def]; ring
    have hsq1 : 0 ≤ 21 * (x ^ 2 - (32 * z + 75) / 42) ^ 2 := by positivity
    have hsq2 : 0 ≤ (1424 / 21) * (z - 3 / 2) ^ 2 := by positivity
    linarith

/-- Upper bound `auxPolyF4 x z ≤ 41629 / 80` on the rectangle `[-5/2, 5/2] × [-3/5, 3/2]`. -/
theorem auxPolyF4_le_on_rect {x z : ℝ} (hx : |x| ≤ 5 / 2) (hz1 : -3 / 5 ≤ z) (hz2 : z ≤ 3 / 2) :
    auxPolyF4 x z ≤ 41629 / 80 := by
  have hx2 : x ^ 2 ≤ 25 / 4 := by
    have h : |x| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h
    linarith
  have h1 : 0 ≤ x ^ 2 * (25 / 4 - x ^ 2) := mul_nonneg (sq_nonneg x) (by linarith)
  have h2 : 0 ≤ (z + 3 / 5) * (3 / 2 - z) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (25 / 4 - x ^ 2) * (z + 3 / 5) := mul_nonneg (by linarith) (by linarith)
  rw [auxPolyF4_def]
  nlinarith

/-- Global lower bound `auxPolyF3 x z * auxPolyF4 x z ≥ -349208125 / 5696` on `ℝ²`. -/
theorem auxPolyF3_mul_auxPolyF4_ge (x z : ℝ) :
    -349208125 / 5696 ≤ auxPolyF3 x z * auxPolyF4 x z := by
  by_cases hrect : |x| ≤ 5 / 2 ∧ -3 / 5 ≤ z ∧ z ≤ 3 / 2
  · obtain ⟨hx, hz1, hz2⟩ := hrect
    have hf3_low := auxPolyF3_ge x z
    have hf3_up := auxPolyF3_le_on_rect hx hz1 hz2
    have hf4_low := auxPolyF4_ge x z
    have hf4_up := auxPolyF4_le_on_rect hx hz1 hz2
    rcases le_total 0 (auxPolyF3 x z) with hf3_nn | hf3_neg
    · rcases le_total 0 (auxPolyF4 x z) with hf4_nn | hf4_neg
      · have hprod : 0 ≤ auxPolyF3 x z * auxPolyF4 x z := mul_nonneg hf3_nn hf4_nn
        linarith
      · have hprod : (16625 / 16) * (-21005 / 356) ≤ auxPolyF3 x z * auxPolyF4 x z := by
          nlinarith
        linarith
    · rcases le_total 0 (auxPolyF4 x z) with hf4_nn | hf4_neg
      · have hprod : (-7225 / 84) * (41629 / 80) ≤ auxPolyF3 x z * auxPolyF4 x z := by
          nlinarith
        linarith
      · have hprod : 0 ≤ auxPolyF3 x z * auxPolyF4 x z :=
          mul_nonneg_of_nonpos_of_nonpos hf3_neg hf4_neg
        linarith
  · have hout : (5 / 2 < |x| ∨ 1 / 2 < |z|) ∧ (2 < |x| ∨ z < -3 / 5 ∨ 3 / 2 < z) := by
      by_cases hx : 5 / 2 < |x|
      · exact ⟨Or.inl hx, Or.inl (by linarith)⟩
      · push Not at hx
        have hz_not : ¬ (-3 / 5 ≤ z ∧ z ≤ 3 / 2) := fun hz ↦ hrect ⟨hx, hz⟩
        rcases lt_or_ge z (-3 / 5) with hzl | hzg
        · have habs : 1 / 2 < |z| := by
            rw [abs_of_neg (by linarith)]; linarith
          exact ⟨Or.inr habs, Or.inr (Or.inl hzl)⟩
        · have hzh : 3 / 2 < z := by
            by_contra hle
            exact hz_not ⟨hzg, not_lt.mp hle⟩
          have habs : 1 / 2 < |z| := by
            rw [abs_of_pos (by linarith)]; linarith
          exact ⟨Or.inr habs, Or.inr (Or.inr hzh)⟩
    have hf3_pos := auxPolyF3_pos_of_not_mem hout.1
    have hf4_pos := auxPolyF4_pos_of_not_mem hout.2
    have hprod : 0 < auxPolyF3 x z * auxPolyF4 x z := mul_pos hf3_pos hf4_pos
    linarith

/-- On the rectangle `[-5/2, 5/2] × [-3/5, 3/2]`, `auxPolyG e x z ≥ 9` whenever `0 < e ≤ 1 / 6`. -/
theorem auxPolyG_ge_nine_of_mem_rect {e x z : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 6)
    (hz1 : -3 / 5 ≤ z) : 9 ≤ auxPolyG e x z := by
  rw [auxPolyG_def]
  have hx2 : 0 ≤ e * x ^ 2 := by positivity
  nlinarith

/-- **Step 2**: for `0 < μ < 1 / 500` and `0 < e ≤ 1 / 6`, the constant characteristic coefficient
`charCoeff0 μ e x z` is strictly positive for every `(x, z) ∈ ℝ²`. -/
theorem charCoeff0_pos {μ e : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 500)
    (he0 : 0 < e) (he1 : e ≤ 1 / 6) (x z : ℝ) :
    0 < charCoeff0 μ e x z := by
  have hprod_low := auxPolyF3_mul_auxPolyF4_ge x z
  have hμ2 : μ ^ 2 < (1 / 500 : ℝ) ^ 2 := by nlinarith
  have hterm2 : -(2 / 3 : ℝ) < (5 * μ ^ 2 / 441) * (auxPolyF3 x z * auxPolyF4 x z) := by
    have h1 : (5 * (1 / 500 : ℝ) ^ 2 / 441) * (-349208125 / 5696) ≤
        (5 * μ ^ 2 / 441) * (auxPolyF3 x z * auxPolyF4 x z) := by
      nlinarith
    linarith
  rw [charCoeff0_def]
  by_cases hz1 : -3 / 5 ≤ z
  · have hg9 : 9 ≤ auxPolyG e x z := auxPolyG_ge_nine_of_mem_rect he0 he1 hz1
    have hg_sq : 81 ≤ (auxPolyG e x z) ^ 2 := by nlinarith
    linarith
  · push Not at hz1
    have hout : (5 / 2 < |x| ∨ 1 / 2 < |z|) ∧ (2 < |x| ∨ z < -3 / 5 ∨ 3 / 2 < z) := by
      have habs : 1 / 2 < |z| := by rw [abs_of_neg (by linarith)]; linarith
      exact ⟨Or.inr habs, Or.inr (Or.inl hz1)⟩
    have hf3_pos := auxPolyF3_pos_of_not_mem hout.1
    have hf4_pos := auxPolyF4_pos_of_not_mem hout.2
    have hpos2 : 0 < (5 * μ ^ 2 / 441) * auxPolyF3 x z * auxPolyF4 x z := by positivity
    have hnn1 : 0 ≤ (1 / 100 : ℝ) * (auxPolyG e x z) ^ 2 := by positivity
    linarith

end Step2

/-! ### 3. Lemma 3: Slice Positivity at `(1/1000, 1/10)` -/

section Lemma3BaseSlice

private lemma quad_pos_of_disc_neg (a b c : ℝ) (ha : 0 < a) (hdisc : b ^ 2 < 4 * a * c) (t : ℝ) :
    0 < a * t ^ 2 - b * t + c := by
  have hsq : 0 ≤ (2 * a * t - b) ^ 2 := sq_nonneg _
  have hid : 4 * a * (a * t ^ 2 - b * t + c) = (2 * a * t - b) ^ 2 + (4 * a * c - b ^ 2) := by
    ring
  nlinarith

private lemma base_A4_pos (u : ℝ) :
    0 < 6048000 * u ^ 2 - 24000000 * u + 1706400000 :=
  quad_pos_of_disc_neg 6048000 24000000 1706400000 (by norm_num) (by norm_num) u

private lemma base_C2_pos (u : ℝ) :
    0 < 9815178240000 * u ^ 6 - 120234240000000 * u ^ 5 + 9215853696000000 * u ^ 4 -
      53299372800000000 * u ^ 3 + 2614581446400000000 * u ^ 2 -
      5229154080000000000 * u + 193622633280000000000 := by
  have h1 : 0 < 9815178240000 * u ^ 2 - 120234240000000 * u + 4607926848000000 :=
    quad_pos_of_disc_neg 9815178240000 120234240000000 4607926848000000
      (by norm_num) (by norm_num) u
  have h2 : 0 < 4607926848000000 * u ^ 2 - 53299372800000000 * u + 1307290723200000000 :=
    quad_pos_of_disc_neg 4607926848000000 53299372800000000 1307290723200000000
      (by norm_num) (by norm_num) u
  have h3 : 0 < 1307290723200000000 * u ^ 2 - 5229154080000000000 * u +
      193622633280000000000 :=
    quad_pos_of_disc_neg 1307290723200000000 5229154080000000000 193622633280000000000
      (by norm_num) (by norm_num) u
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hsum : 0 <
      (9815178240000 * u ^ 2 - 120234240000000 * u + 4607926848000000) * u ^ 4 +
      (4607926848000000 * u ^ 2 - 53299372800000000 * u + 1307290723200000000) * u ^ 2 +
      (1307290723200000000 * u ^ 2 - 5229154080000000000 * u + 193622633280000000000) := by
    nlinarith
  convert hsum using 1
  ring

private lemma base_Disc_pos (u : ℝ) :
    0 < 545390194083840000 * u ^ 12 - 14039374906368000000 * u ^ 11 +
      1325607648461107200000 * u ^ 10 - 19771950810286080000000 * u ^ 9 +
      1093146681113061120000000 * u ^ 8 - 10131294788395200000000000 * u ^ 7 +
      412760548028917440000000000 * u ^ 6 - 2240057943831249600000000000 * u ^ 5 +
      71890268666506387200000000000 * u ^ 4 - 231823175691293760000000000000 * u ^ 3 +
      4475995383528584640000000000000 * u ^ 2 - 10058986957777920000000000000000 * u +
      6858302755508352000000000000000 := by
  have q1 : 0 < 545390194083840000 * u ^ 2 - 14039374906368000000 * u +
      662803824230553600000 :=
    quad_pos_of_disc_neg 545390194083840000 14039374906368000000 662803824230553600000
      (by norm_num) (by norm_num) u
  have q2 : 0 < 662803824230553600000 * u ^ 2 - 19771950810286080000000 * u +
      546573340556530560000000 :=
    quad_pos_of_disc_neg 662803824230553600000 19771950810286080000000 546573340556530560000000
      (by norm_num) (by norm_num) u
  have q3 : 0 < 546573340556530560000000 * u ^ 2 - 10131294788395200000000000 * u +
      51595068503614680000000000 :=
    quad_pos_of_disc_neg 546573340556530560000000 10131294788395200000000000
      51595068503614680000000000 (by norm_num) (by norm_num) u
  have q4 : 0 < 361165479525302760000000000 * u ^ 2 - 2240057943831249600000000000 * u +
      3594513433325319360000000000 :=
    quad_pos_of_disc_neg 361165479525302760000000000 2240057943831249600000000000
      3594513433325319360000000000 (by norm_num) (by norm_num) u
  have q5 : 0 ≤ (59950000000000 * u ^ 2 - 1933471000000000 * u + 2100000000000000) ^ 2 :=
    sq_nonneg _
  have q6 : 0 < 64701752733181067840000000000 * u ^ 2 - 2791293760000000000000 * u +
      1000000000000000000000000000 :=
    quad_pos_of_disc_neg 64701752733181067840000000000 2791293760000000000000
      1000000000000000000000000000 (by norm_num) (by norm_num) u
  have q7 : 0 < 484895275687584640000000000000 * u ^ 2 -
      1938408757777920000000000000000 * u + 2448302755508352000000000000000 :=
    quad_pos_of_disc_neg 484895275687584640000000000000 1938408757777920000000000000000
      2448302755508352000000000000000 (by norm_num) (by norm_num) u
  have hu10 : 0 ≤ u ^ 10 := by positivity
  have hu8 : 0 ≤ u ^ 8 := by positivity
  have hu6 : 0 ≤ u ^ 6 := by positivity
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hsum : 0 <
      (545390194083840000 * u ^ 2 - 14039374906368000000 * u +
        662803824230553600000) * u ^ 10 +
      (662803824230553600000 * u ^ 2 - 19771950810286080000000 * u +
        546573340556530560000000) * u ^ 8 +
      (546573340556530560000000 * u ^ 2 - 10131294788395200000000000 * u +
        51595068503614680000000000) * u ^ 6 +
      (361165479525302760000000000 * u ^ 2 - 2240057943831249600000000000 * u +
        3594513433325319360000000000) * u ^ 4 +
      (59950000000000 * u ^ 2 - 1933471000000000 * u + 2100000000000000) ^ 2 +
      (64701752733181067840000000000 * u ^ 2 - 2791293760000000000000 * u +
        1000000000000000000000000000) * u ^ 2 +
      (484895275687584640000000000000 * u ^ 2 -
        1938408757777920000000000000000 * u + 2448302755508352000000000000000) := by
    nlinarith
  convert hsum using 1
  ring

/-- **Positivity of the base Routh–Hurwitz determinant `routhHurd (1/1000) (1/10) x z > 0`**:
for every `(x, z) ∈ ℝ²`, the Routh–Hurwitz quantity `c₂ c₁ - c₀` at `(μ₀, e₀) = (1/1000, 1/10)`
is strictly positive. -/
theorem routhHurd_base_pos (x z : ℝ) : 0 < routhHurd (1 / 1000) (1 / 10) x z := by
  let u : ℝ := x ^ 2
  let a4 : ℝ := 6048000 * u ^ 2 - 24000000 * u + 1706400000
  let a3 : ℝ := 6720000 * u + 7056000000
  let a1 : ℝ := -13053600 * u ^ 3 + 1149120000 * u ^ 2 - 9612120000 * u + 1764000000
  let c2 : ℝ := 9815178240000 * u ^ 6 - 120234240000000 * u ^ 5 + 9215853696000000 * u ^ 4 -
      53299372800000000 * u ^ 3 + 2614581446400000000 * u ^ 2 -
      5229154080000000000 * u + 193622633280000000000
  let disc : ℝ := 545390194083840000 * u ^ 12 - 14039374906368000000 * u ^ 11 +
      1325607648461107200000 * u ^ 10 - 19771950810286080000000 * u ^ 9 +
      1093146681113061120000000 * u ^ 8 - 10131294788395200000000000 * u ^ 7 +
      412760548028917440000000000 * u ^ 6 - 2240057943831249600000000000 * u ^ 5 +
      71890268666506387200000000000 * u ^ 4 - 231823175691293760000000000000 * u ^ 3 +
      4475995383528584640000000000000 * u ^ 2 - 10058986957777920000000000000000 * u +
      6858302755508352000000000000000
  have ha4 : 0 < a4 := base_A4_pos u
  have hc2 : 0 < c2 := base_C2_pos u
  have hdisc : 0 < disc := base_Disc_pos u
  have hid :
      2 * a4 ^ 2 * c2 * (926100000000 * routhHurd (1 / 1000) (1 / 10) x z) =
        2 * a4 ^ 2 * c2 * 12800000 * z ^ 6 +
        a4 ^ 3 * c2 * z ^ 4 +
        a4 * c2 * z ^ 2 * (a4 * z + a3) ^ 2 +
        a4 * (c2 * z + a4 * a1) ^ 2 +
        a4 ^ 2 * disc := by
    dsimp only [a4, a3, a1, c2, disc, u]
    rw [routhHurd_def, charCoeff2_def, charCoeff1_def, charCoeff0_def,
      auxPolyG_def, auxPolyF1_def, auxPolyF2_def, auxPolyF3_def, auxPolyF4_def]
    ring
  have ht1 : 0 ≤ 2 * a4 ^ 2 * c2 * 12800000 * z ^ 6 := by positivity
  have ht2 : 0 ≤ a4 ^ 3 * c2 * z ^ 4 := by positivity
  have ht3 : 0 ≤ a4 * c2 * z ^ 2 * (a4 * z + a3) ^ 2 := by positivity
  have ht4 : 0 ≤ a4 * (c2 * z + a4 * a1) ^ 2 := by positivity
  have ht5 : 0 < a4 ^ 2 * disc := by positivity
  have hprod_pos : 0 < 2 * a4 ^ 2 * c2 * (926100000000 * routhHurd (1 / 1000) (1 / 10) x z) := by
    linarith
  have hfac_pos : 0 < 2 * a4 ^ 2 * c2 := by positivity
  have hscaled : 0 < 926100000000 * routhHurd (1 / 1000) (1 / 10) x z :=
    pos_of_mul_pos_right hprod_pos hfac_pos.le
  linarith

/-- **Lemma 3 (, slice form)**: at `(μ₀, e₀) = (1/1000, 1/10)`,
the Fréchet derivative of `hurwitzFamilyField (1/1000) (1/10)` is Hurwitz stable at every point
`(x, 0, z)` in the `{y = 0}` plane. -/
theorem isHurwitzStable_fderiv_hurwitzFamilyField_base_xz (x z : ℝ) :
    (fderiv ℝ (hurwitzFamilyField (1 / 1000) (1 / 10))
      (WithLp.toLp 2 ![x, 0, z])).IsHurwitzStable :=
  (isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff (1 / 1000) (1 / 10) x z).mpr
    ⟨charCoeff2_pos (by norm_num) (by norm_num) x z,
      charCoeff0_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) x z,
      routhHurd_base_pos x z⟩

/-- **Global Hurwitz property at `(μ₀, e₀) = (1/1000, 1/10)`**:
`hurwitzFamilyField (1/1000) (1/10)` is a Hurwitz vector field on the entire space `ℝ³`. -/
theorem isHurwitzVectorField_hurwitzFamilyField_base :
    IsHurwitzVectorField (hurwitzFamilyField (1 / 1000) (1 / 10)) :=
  isHurwitzVectorField_iff.mpr
    ((forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz (1 / 1000) (1 / 10)).mpr
      isHurwitzStable_fderiv_hurwitzFamilyField_base_xz)

end Lemma3BaseSlice

/-! ### 4. Step 3: Weighted-Degree Asymptotics and Open Parameter Region -/

section Step3OpenRegion

/-- Highest weighted-degree component `D₁₂(μ, x, z)` (weighted degree `12` under `w(x) = 1`,
`w(z) = 2`) of the Routh–Hurwitz determinant `routhHurd μ e x z`. -/
noncomputable def routhD12 (μ x z : ℝ) : ℝ :=
  (10 * μ ^ 3 / 9261) * (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) *
    (21 * x ^ 4 + 400 * z ^ 2)

/-- Defining equation for `routhD12`. -/
theorem routhD12_def (μ x z : ℝ) :
    routhD12 μ x z =
      (10 * μ ^ 3 / 9261) * (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) *
        (21 * x ^ 4 + 400 * z ^ 2) := rfl

/-- Remainder `R(μ, e, x, z) = routhHurd μ e x z - routhD12 μ x z` of weighted degree at most
`10`. -/
noncomputable def routhRem (μ e x z : ℝ) : ℝ :=
  routhHurd μ e x z - routhD12 μ x z

/-- Defining equation for `routhRem`. -/
theorem routhRem_def (μ e x z : ℝ) :
    routhRem μ e x z = routhHurd μ e x z - routhD12 μ x z := rfl

/-- Decomposition `routhHurd μ e x z = routhD12 μ x z + routhRem μ e x z`. -/
theorem routhHurd_eq_routhD12_add_routhRem (μ e x z : ℝ) :
    routhHurd μ e x z = routhD12 μ x z + routhRem μ e x z := by
  rw [routhRem_def]; ring

/-- Lower bound `routhD12 μ x z ≥ (30 / 2000 ^ 3) * (x ^ 4 + z ^ 2) ^ 3` for `μ ≥ 1 / 2000`. -/
theorem routhD12_ge {μ : ℝ} (hμ : 1 / 2000 ≤ μ) (x z : ℝ) :
    (30 / 2000 ^ 3 : ℝ) * (x ^ 4 + z ^ 2) ^ 3 ≤ routhD12 μ x z := by
  set s : ℝ := x ^ 4 + z ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hf1 : 63 * s ≤ 63 * x ^ 4 + 400 * z ^ 2 := by dsimp [s]; nlinarith [sq_nonneg z]
  have hf2 : 21 * s ≤ 21 * x ^ 4 + 80 * z ^ 2 := by dsimp [s]; nlinarith [sq_nonneg z]
  have hf3 : 21 * s ≤ 21 * x ^ 4 + 400 * z ^ 2 := by dsimp [s]; nlinarith [sq_nonneg z]
  have hμ3 : (1 / 2000 : ℝ) ^ 3 ≤ μ ^ 3 := by gcongr
  have hprod : 27783 * s ^ 3 ≤
      (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) * (21 * x ^ 4 + 400 * z ^ 2) := by
    have h12 : (63 * s) * (21 * s) ≤ (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) :=
      mul_le_mul hf1 hf2 (by positivity) (by positivity)
    have h123 : ((63 * s) * (21 * s)) * (21 * s) ≤
        ((63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2)) * (21 * x ^ 4 + 400 * z ^ 2) :=
      mul_le_mul h12 hf3 (by positivity) (by positivity)
    linarith
  rw [routhD12_def]
  calc (30 / 2000 ^ 3 : ℝ) * (x ^ 4 + z ^ 2) ^ 3
      = (10 * (1 / 2000 : ℝ) ^ 3 / 9261) * (27783 * s ^ 3) := by dsimp [s]; ring
    _ ≤ (10 * μ ^ 3 / 9261) *
          ((63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) * (21 * x ^ 4 + 400 * z ^ 2)) :=
        mul_le_mul (by gcongr) hprod (by positivity) (by positivity)
    _ = (10 * μ ^ 3 / 9261) * (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) *
          (21 * x ^ 4 + 400 * z ^ 2) := by ring

private lemma abs_monomial_le_s5_of_s_ge_one {x z : ℝ} (hs1 : 1 ≤ x ^ 4 + z ^ 2) {i j : ℕ}
    (hw : i + 2 * j ≤ 10) :
    |x ^ i * z ^ j| ≤ (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2) := by
  set s : ℝ := x ^ 4 + z ^ 2
  have hs0 : 0 ≤ s := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hsqrt_ge : 1 ≤ Real.sqrt s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
  have hz_abs : |z| ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [s]; nlinarith [sq_nonneg (x ^ 2)])
  have hx2 : x ^ 2 ≤ Real.sqrt s := by
    have hsq : (x ^ 2) ^ 2 ≤ (Real.sqrt s) ^ 2 := by
      rw [Real.sq_sqrt hs0]; dsimp [s]; nlinarith [sq_nonneg z]
    exact le_of_sq_le_sq hsq hsqrt_nn
  have hx_abs : |x| ≤ Real.sqrt (Real.sqrt s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hx2
  have hss : 0 ≤ Real.sqrt (Real.sqrt s) := Real.sqrt_nonneg _
  have hss_ge : 1 ≤ Real.sqrt (Real.sqrt s) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsqrt_ge
  have hpow_le : (Real.sqrt (Real.sqrt s)) ^ (i + 2 * j) ≤ (Real.sqrt (Real.sqrt s)) ^ 10 :=
    pow_le_pow_right₀ hss_ge hw
  have hten : (Real.sqrt (Real.sqrt s)) ^ 10 = s ^ 2 * Real.sqrt s := by
    have h2 : (Real.sqrt (Real.sqrt s)) ^ 2 = Real.sqrt s := Real.sq_sqrt hsqrt_nn
    have h4 : (Real.sqrt (Real.sqrt s)) ^ 4 = s := by
      calc (Real.sqrt (Real.sqrt s)) ^ 4 = ((Real.sqrt (Real.sqrt s)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt s) ^ 2 := by rw [h2]
        _ = s := Real.sq_sqrt hs0
    calc (Real.sqrt (Real.sqrt s)) ^ 10
        = ((Real.sqrt (Real.sqrt s)) ^ 4) ^ 2 * (Real.sqrt (Real.sqrt s)) ^ 2 := by ring
      _ = s ^ 2 * Real.sqrt s := by rw [h4, h2]
  have hxi : |x| ^ i ≤ (Real.sqrt (Real.sqrt s)) ^ i := pow_le_pow_left₀ (abs_nonneg x) hx_abs i
  have hzj : |z| ^ j ≤ (Real.sqrt (Real.sqrt s)) ^ (2 * j) := by
    calc |z| ^ j ≤ (Real.sqrt s) ^ j := pow_le_pow_left₀ (abs_nonneg z) hz_abs j
      _ = ((Real.sqrt (Real.sqrt s)) ^ 2) ^ j := by rw [Real.sq_sqrt hsqrt_nn]
      _ = (Real.sqrt (Real.sqrt s)) ^ (2 * j) := by rw [← pow_mul]
  rw [abs_mul, abs_pow, abs_pow]
  calc |x| ^ i * |z| ^ j
      ≤ (Real.sqrt (Real.sqrt s)) ^ i * (Real.sqrt (Real.sqrt s)) ^ (2 * j) :=
        mul_le_mul hxi hzj (by positivity) (by positivity)
    _ = (Real.sqrt (Real.sqrt s)) ^ (i + 2 * j) := by rw [← pow_add]
    _ ≤ (Real.sqrt (Real.sqrt s)) ^ 10 := hpow_le
    _ = s ^ 2 * Real.sqrt s := hten

private lemma abs_add_le_of_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

private lemma abs_routhDelta0_le {e x z : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hs1 : 1 ≤ x ^ 4 + z ^ 2) :
    |routhDelta0 e x z| ≤ 10 * ((x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)) := by
  set B : ℝ := (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)
  have hm := fun i j hw ↦ abs_monomial_le_s5_of_s_ge_one hs1 (i := i) (j := j) hw
  have h1 : |x ^ 2 * z ^ 0| ≤ B := hm 2 0 (by norm_num)
  have h2 : |x ^ 4 * z ^ 0| ≤ B := hm 4 0 (by norm_num)
  have h3 : |x ^ 2 * z ^ 1| ≤ B := hm 2 1 (by norm_num)
  have he2 : 0 ≤ e ^ 2 ∧ e ^ 2 ≤ 1 := ⟨sq_nonneg e, by nlinarith⟩
  have heq : routhDelta0 e x z =
      (e / 5) * (x ^ 2 * z ^ 0) + (e ^ 2 / 50) * (x ^ 4 * z ^ 0) +
      (e ^ 2 / 5) * (x ^ 2 * z ^ 1) := by
    rw [routhDelta0_def, auxPolyG_def]; ring
  rw [heq]
  have b1 : |(e / 5) * (x ^ 2 * z ^ 0)| ≤ B := by
    rw [abs_mul, abs_div, abs_of_nonneg he0, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    nlinarith [abs_nonneg (x ^ 2 * z ^ 0)]
  have b2 : |(e ^ 2 / 50) * (x ^ 4 * z ^ 0)| ≤ B := by
    rw [abs_mul, abs_div, abs_of_nonneg he2.1, abs_of_pos (by norm_num : (0 : ℝ) < 50)]
    nlinarith [abs_nonneg (x ^ 4 * z ^ 0)]
  have b3 : |(e ^ 2 / 5) * (x ^ 2 * z ^ 1)| ≤ B := by
    rw [abs_mul, abs_div, abs_of_nonneg he2.1, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    nlinarith [abs_nonneg (x ^ 2 * z ^ 1)]
  exact (abs_add_le_of_le (abs_add_le_of_le b1 b2) b3).trans
    (by linarith [abs_nonneg (x ^ 2 * z ^ 0)])

private lemma abs_routhDelta1_le {e x z : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hs1 : 1 ≤ x ^ 4 + z ^ 2) :
    |routhDelta1 e x z| ≤ 2000 * ((x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)) := by
  set B : ℝ := (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)
  have hm := fun i j hw ↦ abs_monomial_le_s5_of_s_ge_one hs1 (i := i) (j := j) hw
  have he2 : 0 ≤ e ^ 2 ∧ e ^ 2 ≤ 1 := ⟨sq_nonneg e, by nlinarith⟩
  have hb : ∀ (c m : ℝ), |c| ≤ 100 → |m| ≤ B → |c * m| ≤ 100 * B := fun c m hc hmv ↦ by
    rw [abs_mul]; exact mul_le_mul hc hmv (abs_nonneg m) (by norm_num)
  have heq : routhDelta1 e x z =
      (400 / 21) * (x ^ 0 * z ^ 0) + (400 / 21 * e) * (x ^ 0 * z ^ 1) +
      ((200 * e ^ 2 + 1600) / 21) * (x ^ 0 * z ^ 2) + (1600 / 21 * e) * (x ^ 0 * z ^ 3) +
      (800 / 21 * e ^ 2) * (x ^ 0 * z ^ 4) + ((80 * e - 1000) / 21) * (x ^ 2 * z ^ 0) +
      (-20 * e * (25 * e - 16) / 21) * (x ^ 2 * z ^ 2) +
      ((80 * e ^ 2 - 1000 * e - 160) / 21) * (x ^ 2 * z ^ 1) +
      ((6 * e ^ 2 - 200 * e + 252) / 21) * (x ^ 4 * z ^ 0) +
      (320 / 21 * e ^ 2) * (x ^ 2 * z ^ 3) + (-4 * e * (50 * e - 63) / 21) * (x ^ 4 * z ^ 1) +
      (150 / 21 * e ^ 2) * (x ^ 4 * z ^ 2) + (12 / 5 * e ^ 2) * (x ^ 6 * z ^ 1) +
      (-e * (25 * e - 84) / 35) * (x ^ 6 * z ^ 0) + (9 / 50 * e ^ 2) * (x ^ 8 * z ^ 0) := by
    rw [routhDelta1_def]; ring
  rw [heq]
  have h00 := hm 0 0 (by norm_num); have h01 := hm 0 1 (by norm_num)
  have h02 := hm 0 2 (by norm_num); have h03 := hm 0 3 (by norm_num)
  have h04 := hm 0 4 (by norm_num); have h20 := hm 2 0 (by norm_num)
  have h22 := hm 2 2 (by norm_num); have h21 := hm 2 1 (by norm_num)
  have h40 := hm 4 0 (by norm_num); have h23 := hm 2 3 (by norm_num)
  have h41 := hm 4 1 (by norm_num); have h42 := hm 4 2 (by norm_num)
  have h61 := hm 6 1 (by norm_num); have h60 := hm 6 0 (by norm_num)
  have h80 := hm 8 0 (by norm_num)
  have b00 := hb (400 / 21) _ (by norm_num) h00
  have b01 := hb (400 / 21 * e) _ (by rw [abs_le]; constructor <;> linarith only [he0, he1]) h01
  have b02 := hb ((200 * e ^ 2 + 1600) / 21) _
    (by rw [abs_le]; constructor <;> linarith only [he2.1, he2.2]) h02
  have b03 := hb (1600 / 21 * e) _ (by rw [abs_le]; constructor <;> linarith only [he0, he1]) h03
  have b04 := hb (800 / 21 * e ^ 2) _
    (by rw [abs_le]; constructor <;> linarith only [he2.1, he2.2]) h04
  have b20 := hb ((80 * e - 1000) / 21) _
    (by rw [abs_le]; constructor <;> linarith only [he0, he1]) h20
  have b22 := hb (-20 * e * (25 * e - 16) / 21) _
    (by rw [show -20 * e * (25 * e - 16) / 21 = (-500 * e ^ 2 + 320 * e) / 21 by ring, abs_le]
        constructor <;> linarith only [he0, he1, he2.1, he2.2]) h22
  have b21 := hb ((80 * e ^ 2 - 1000 * e - 160) / 21) _
    (by rw [abs_le]; constructor <;> linarith only [he0, he1, he2.1, he2.2]) h21
  have b40 := hb ((6 * e ^ 2 - 200 * e + 252) / 21) _
    (by rw [abs_le]; constructor <;> linarith only [he0, he1, he2.1, he2.2]) h40
  have b23 := hb (320 / 21 * e ^ 2) _
    (by rw [abs_le]; constructor <;> linarith only [he2.1, he2.2]) h23
  have b41 := hb (-4 * e * (50 * e - 63) / 21) _
    (by rw [show -4 * e * (50 * e - 63) / 21 = (-200 * e ^ 2 + 252 * e) / 21 by ring, abs_le]
        constructor <;> linarith only [he0, he1, he2.1, he2.2]) h41
  have b42 := hb (150 / 21 * e ^ 2) _
    (by rw [abs_le]; constructor <;> linarith only [he2.1, he2.2]) h42
  have b61 := hb (12 / 5 * e ^ 2) _
    (by rw [abs_le]; constructor <;> linarith only [he2.1, he2.2]) h61
  have b60 := hb (-e * (25 * e - 84) / 35) _
    (by rw [show -e * (25 * e - 84) / 35 = (-25 * e ^ 2 + 84 * e) / 35 by ring, abs_le]
        constructor <;> linarith only [he0, he1, he2.1, he2.2]) h60
  have b80 := hb (9 / 50 * e ^ 2) _
    (by rw [abs_le]; constructor <;> linarith only [he2.1, he2.2]) h80
  have ball :
      |(400 / 21) * (x ^ 0 * z ^ 0) + (400 / 21 * e) * (x ^ 0 * z ^ 1) +
        ((200 * e ^ 2 + 1600) / 21) * (x ^ 0 * z ^ 2) + (1600 / 21 * e) * (x ^ 0 * z ^ 3) +
        (800 / 21 * e ^ 2) * (x ^ 0 * z ^ 4) + ((80 * e - 1000) / 21) * (x ^ 2 * z ^ 0) +
        (-20 * e * (25 * e - 16) / 21) * (x ^ 2 * z ^ 2) +
        ((80 * e ^ 2 - 1000 * e - 160) / 21) * (x ^ 2 * z ^ 1) +
        ((6 * e ^ 2 - 200 * e + 252) / 21) * (x ^ 4 * z ^ 0) +
        (320 / 21 * e ^ 2) * (x ^ 2 * z ^ 3) + (-4 * e * (50 * e - 63) / 21) * (x ^ 4 * z ^ 1) +
        (150 / 21 * e ^ 2) * (x ^ 4 * z ^ 2) + (12 / 5 * e ^ 2) * (x ^ 6 * z ^ 1) +
        (-e * (25 * e - 84) / 35) * (x ^ 6 * z ^ 0) + (9 / 50 * e ^ 2) * (x ^ 8 * z ^ 0)| ≤
      15 * (100 * B) := by
    have s14 := abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le b00 b01) b02) b03) b04) b20) b22) b21)
      b40) b23) b41) b42) b61) b60) b80
    exact s14.trans_eq (by ring)
  have hB_nn : 0 ≤ B := by positivity
  exact ball.trans (by linarith only [hB_nn])

private lemma abs_routhDelta2_le {x z : ℝ} (hs1 : 1 ≤ x ^ 4 + z ^ 2) :
    |routhDelta2 x z| ≤ 30000 * ((x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)) := by
  set B : ℝ := (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)
  have hm := fun i j hw ↦ abs_monomial_le_s5_of_s_ge_one hs1 (i := i) (j := j) hw
  have hb : ∀ (c m : ℝ), |c| ≤ 2000 → |m| ≤ B → |c * m| ≤ 2000 * B := fun c m hc hmv ↦ by
    rw [abs_mul]; exact mul_le_mul hc hmv (abs_nonneg m) (by norm_num)
  have heq : routhDelta2 x z =
      (40000 / 441) * (x ^ 0 * z ^ 0) + (320000 / 441) * (x ^ 0 * z ^ 2) +
      (640000 / 441) * (x ^ 0 * z ^ 4) + (-64000 / 441) * (x ^ 2 * z ^ 3) +
      (-800000 / 441) * (x ^ 2 * z ^ 2) + (-16000 / 441) * (x ^ 2 * z ^ 1) +
      (-200000 / 441) * (x ^ 2 * z ^ 0) + (201600 / 441) * (x ^ 4 * z ^ 2) +
      (60000 / 441) * (x ^ 4 * z ^ 1) + (300400 / 441) * (x ^ 4 * z ^ 0) +
      (-16800 / 441) * (x ^ 6 * z ^ 1) + (-126000 / 441) * (x ^ 6 * z ^ 0) +
      (15876 / 441) * (x ^ 8 * z ^ 0) := by
    rw [routhDelta2_def]; ring
  rw [heq]
  have h00 := hm 0 0 (by norm_num); have h02 := hm 0 2 (by norm_num)
  have h04 := hm 0 4 (by norm_num); have h23 := hm 2 3 (by norm_num)
  have h22 := hm 2 2 (by norm_num); have h21 := hm 2 1 (by norm_num)
  have h20 := hm 2 0 (by norm_num); have h42 := hm 4 2 (by norm_num)
  have h41 := hm 4 1 (by norm_num); have h40 := hm 4 0 (by norm_num)
  have h61 := hm 6 1 (by norm_num); have h60 := hm 6 0 (by norm_num)
  have h80 := hm 8 0 (by norm_num)
  have b00 := hb (40000 / 441) _ (by norm_num) h00
  have b02 := hb (320000 / 441) _ (by norm_num) h02
  have b04 := hb (640000 / 441) _ (by norm_num) h04
  have b23 := hb (-64000 / 441) _ (by norm_num) h23
  have b22 := hb (-800000 / 441) _ (by norm_num) h22
  have b21 := hb (-16000 / 441) _ (by norm_num) h21
  have b20 := hb (-200000 / 441) _ (by norm_num) h20
  have b42 := hb (201600 / 441) _ (by norm_num) h42
  have b41 := hb (60000 / 441) _ (by norm_num) h41
  have b40 := hb (300400 / 441) _ (by norm_num) h40
  have b61 := hb (-16800 / 441) _ (by norm_num) h61
  have b60 := hb (-126000 / 441) _ (by norm_num) h60
  have b80 := hb (15876 / 441) _ (by norm_num) h80
  have ball :
      |(40000 / 441) * (x ^ 0 * z ^ 0) + (320000 / 441) * (x ^ 0 * z ^ 2) +
        (640000 / 441) * (x ^ 0 * z ^ 4) + (-64000 / 441) * (x ^ 2 * z ^ 3) +
        (-800000 / 441) * (x ^ 2 * z ^ 2) + (-16000 / 441) * (x ^ 2 * z ^ 1) +
        (-200000 / 441) * (x ^ 2 * z ^ 0) + (201600 / 441) * (x ^ 4 * z ^ 2) +
        (60000 / 441) * (x ^ 4 * z ^ 1) + (300400 / 441) * (x ^ 4 * z ^ 0) +
        (-16800 / 441) * (x ^ 6 * z ^ 1) + (-126000 / 441) * (x ^ 6 * z ^ 0) +
        (15876 / 441) * (x ^ 8 * z ^ 0)| ≤
      13 * (2000 * B) := by
    have s12 := abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      b00 b02) b04) b23) b22) b21) b20) b42) b41) b40) b61) b60) b80
    exact s12.trans_eq (by ring)
  have hB_nn : 0 ≤ B := by positivity
  exact ball.trans (by linarith only [hB_nn])

private lemma abs_routhDelta3_sub_le {x z : ℝ} (hs1 : 1 ≤ x ^ 4 + z ^ 2) :
    |routhDelta3 x z -
        (10 / 9261) * (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) *
          (21 * x ^ 4 + 400 * z ^ 2)| ≤
      320000 * ((x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)) := by
  set B : ℝ := (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)
  have hm := fun i j hw ↦ abs_monomial_le_s5_of_s_ge_one hs1 (i := i) (j := j) hw
  have hb : ∀ (c m : ℝ), |c| ≤ 26000 → |m| ≤ B → |c * m| ≤ 26000 * B := fun c m hc hmv ↦ by
    rw [abs_mul]; exact mul_le_mul hc hmv (abs_nonneg m) (by norm_num)
  have heq : routhDelta3 x z -
      (10 / 9261) * (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) *
        (21 * x ^ 4 + 400 * z ^ 2) =
      (2000000 / 9261) * (x ^ 0 * z ^ 0) + (24000000 / 9261) * (x ^ 0 * z ^ 2) +
      (96000000 / 9261) * (x ^ 0 * z ^ 4) + (-15000000 / 9261) * (x ^ 2 * z ^ 0) +
      (-120000000 / 9261) * (x ^ 2 * z ^ 2) + (-240000000 / 9261) * (x ^ 2 * z ^ 4) +
      (38155000 / 9261) * (x ^ 4 * z ^ 0) + (167740000 / 9261) * (x ^ 4 * z ^ 2) +
      (-40237500 / 9261) * (x ^ 6 * z ^ 0) + (-67200000 / 9261) * (x ^ 6 * z ^ 2) +
      (18434850 / 9261) * (x ^ 8 * z ^ 0) + (-3748500 / 9261) * (x ^ 10 * z ^ 0) := by
    rw [routhDelta3_def, auxPolyF2_def, auxPolyF3_def]; ring
  rw [heq]
  have h00 := hm 0 0 (by norm_num); have h02 := hm 0 2 (by norm_num)
  have h04 := hm 0 4 (by norm_num); have h20 := hm 2 0 (by norm_num)
  have h22 := hm 2 2 (by norm_num); have h24 := hm 2 4 (by norm_num)
  have h40 := hm 4 0 (by norm_num); have h42 := hm 4 2 (by norm_num)
  have h60 := hm 6 0 (by norm_num); have h62 := hm 6 2 (by norm_num)
  have h80 := hm 8 0 (by norm_num); have h100 := hm 10 0 (by norm_num)
  have b00 := hb (2000000 / 9261) _ (by norm_num) h00
  have b02 := hb (24000000 / 9261) _ (by norm_num) h02
  have b04 := hb (96000000 / 9261) _ (by norm_num) h04
  have b20 := hb (-15000000 / 9261) _ (by norm_num) h20
  have b22 := hb (-120000000 / 9261) _ (by norm_num) h22
  have b24 := hb (-240000000 / 9261) _ (by norm_num) h24
  have b40 := hb (38155000 / 9261) _ (by norm_num) h40
  have b42 := hb (167740000 / 9261) _ (by norm_num) h42
  have b60 := hb (-40237500 / 9261) _ (by norm_num) h60
  have b62 := hb (-67200000 / 9261) _ (by norm_num) h62
  have b80 := hb (18434850 / 9261) _ (by norm_num) h80
  have b100 := hb (-3748500 / 9261) _ (by norm_num) h100
  have ball :
      |(2000000 / 9261) * (x ^ 0 * z ^ 0) + (24000000 / 9261) * (x ^ 0 * z ^ 2) +
        (96000000 / 9261) * (x ^ 0 * z ^ 4) + (-15000000 / 9261) * (x ^ 2 * z ^ 0) +
        (-120000000 / 9261) * (x ^ 2 * z ^ 2) + (-240000000 / 9261) * (x ^ 2 * z ^ 4) +
        (38155000 / 9261) * (x ^ 4 * z ^ 0) + (167740000 / 9261) * (x ^ 4 * z ^ 2) +
        (-40237500 / 9261) * (x ^ 6 * z ^ 0) + (-67200000 / 9261) * (x ^ 6 * z ^ 2) +
        (18434850 / 9261) * (x ^ 8 * z ^ 0) + (-3748500 / 9261) * (x ^ 10 * z ^ 0)| ≤
      12 * (26000 * B) := by
    have s11 := abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le
      (abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le b00 b02) b04) b20)
      b22) b24) b40) b42) b60) b62) b80) b100
    exact s11.trans_eq (by ring)
  have hB_nn : 0 ≤ B := by positivity
  exact ball.trans (by linarith only [hB_nn])

/-- Uniform weighted-degree upper bound on `|routhRem μ e x z|` over the compact parameter
rectangle `[1/2000, 3/2000] × [1/20, 3/20]` whenever `x ^ 4 + z ^ 2 ≥ 1`. -/
theorem exists_routhRem_bound :
    ∃ C > (0 : ℝ), ∀ μ ∈ Icc (1 / 2000 : ℝ) (3 / 2000), ∀ e ∈ Icc (1 / 20 : ℝ) (3 / 20),
      ∀ x z : ℝ, 1 ≤ x ^ 4 + z ^ 2 →
        |routhRem μ e x z| ≤ C * (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2) := by
  refine ⟨400000, by norm_num, fun μ hμ e he x z hs1 ↦ ?_⟩
  set B : ℝ := (x ^ 4 + z ^ 2) ^ 2 * Real.sqrt (x ^ 4 + z ^ 2)
  have hμ0 : 0 ≤ μ := by linarith [hμ.1]
  have hμ1 : μ ≤ 1 := by linarith [hμ.2]
  have he0 : 0 ≤ e := by linarith [he.1]
  have he1 : e ≤ 1 := by linarith [he.2]
  have hμ_le : |μ| ≤ 1 := by rw [abs_of_nonneg hμ0]; exact hμ1
  have hμ2_le : |μ ^ 2| ≤ 1 := by rw [abs_pow, abs_of_nonneg hμ0]; exact pow_le_one₀ hμ0 hμ1
  have hμ3_le : |μ ^ 3| ≤ 1 := by rw [abs_pow, abs_of_nonneg hμ0]; exact pow_le_one₀ hμ0 hμ1
  set D3_low : ℝ := routhDelta3 x z -
      (10 / 9261) * (63 * x ^ 4 + 400 * z ^ 2) * (21 * x ^ 4 + 80 * z ^ 2) *
        (21 * x ^ 4 + 400 * z ^ 2)
  have hsplit : routhRem μ e x z =
      routhDelta0 e x z + μ * routhDelta1 e x z + μ ^ 2 * routhDelta2 x z + μ ^ 3 * D3_low := by
    dsimp only [D3_low]
    rw [routhRem_def, routhHurd_eq_delta_poly, routhD12_def]
    ring
  have hd0 := abs_routhDelta0_le he0 he1 hs1
  have hd1 : |μ * routhDelta1 e x z| ≤ 2000 * B := by
    rw [abs_mul]
    calc |μ| * |routhDelta1 e x z| ≤ 1 * (2000 * B) :=
          mul_le_mul hμ_le (abs_routhDelta1_le he0 he1 hs1) (abs_nonneg _) zero_le_one
      _ = 2000 * B := one_mul _
  have hd2 : |μ ^ 2 * routhDelta2 x z| ≤ 30000 * B := by
    rw [abs_mul]
    calc |μ ^ 2| * |routhDelta2 x z| ≤ 1 * (30000 * B) :=
          mul_le_mul hμ2_le (abs_routhDelta2_le hs1) (abs_nonneg _) zero_le_one
      _ = 30000 * B := one_mul _
  have hd3 : |μ ^ 3 * D3_low| ≤ 320000 * B := by
    rw [abs_mul]
    calc |μ ^ 3| * |D3_low| ≤ 1 * (320000 * B) :=
          mul_le_mul hμ3_le (abs_routhDelta3_sub_le hs1) (abs_nonneg _) zero_le_one
      _ = 320000 * B := one_mul _
  have hB_nn : 0 ≤ B := by positivity
  rw [hsplit]
  have hall := abs_add_le_of_le (abs_add_le_of_le (abs_add_le_of_le hd0 hd1) hd2) hd3
  dsimp only [B] at hall hB_nn
  linarith

/-- **Step 3 and Global Hurwitz Region**: there exists an open neighborhood `U` of `(1/1000, 1/10)`
contained in `(0, 1/500) × (0, 1/6)` such that for every `(μ, e) ∈ U`, `hurwitzFamilyField μ e` is
a Hurwitz vector field on the entire space `ℝ³`. -/
theorem exists_open_region_hurwitz :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ((1 / 1000 : ℝ), (1 / 10 : ℝ)) ∈ U ∧
      U ⊆ Ioo (0 : ℝ) (1 / 500) ×ˢ Ioo (0 : ℝ) (1 / 6) ∧
      ∀ p ∈ U, IsHurwitzVectorField (hurwitzFamilyField p.1 p.2) := by
  obtain ⟨C, _, hrem_bd⟩ := exists_routhRem_bound
  let s₀ : ℝ := max 1 ((2000 ^ 3 * C / 30 + 1) ^ 2)
  have hs₀_ge_one : 1 ≤ s₀ := le_max_left _ _
  have hs₀_gt : (2000 ^ 3 * C / 30) ^ 2 < s₀ := by
    have h1 : 0 < 2000 ^ 3 * C / 30 := by positivity
    have h2 : (2000 ^ 3 * C / 30) ^ 2 < (2000 ^ 3 * C / 30 + 1) ^ 2 := by nlinarith
    exact h2.trans_le (le_max_right _ _)
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 4 + q.2 ^ 2 ≤ s₀}
  have hK_closed : IsClosed K := by
    refine isClosed_le ?_ continuous_const
    fun_prop
  have hK_sub : K ⊆ Icc (-(s₀ + 1)) (s₀ + 1) ×ˢ Icc (-(s₀ + 1)) (s₀ + 1) := by
    intro q hq
    change q.1 ^ 4 + q.2 ^ 2 ≤ s₀ at hq
    have hq1_4 : q.1 ^ 4 ≤ s₀ := by nlinarith [sq_nonneg q.2]
    have hq2_2 : q.2 ^ 2 ≤ s₀ := by nlinarith [sq_nonneg (q.1 ^ 2)]
    have hq1_abs : |q.1| ≤ s₀ + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg q.1, sq_nonneg (q.1 + 1), sq_nonneg (q.1 - 1)]
    have hq2_abs : |q.2| ≤ s₀ + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (q.2 + 1), sq_nonneg (q.2 - 1)]
    exact ⟨abs_le.mp hq1_abs, abs_le.mp hq2_abs⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {pq | 0 < routhHurd pq.1.1 pq.1.2 pq.2.1 pq.2.2}
  have hW_open : IsOpen W := by
    refine isOpen_lt continuous_const ?_
    simp only [routhHurd_def, charCoeff2_def, charCoeff1_def, charCoeff0_def,
      auxPolyG_def, auxPolyF1_def, auxPolyF2_def, auxPolyF3_def, auxPolyF4_def]
    fun_prop
  have hslice : ({((1 / 1000 : ℝ), (1 / 10 : ℝ))} : Set (ℝ × ℝ)) ×ˢ K ⊆ W := by
    rintro ⟨p, q⟩ ⟨hp, _⟩
    rw [mem_singleton_iff] at hp
    dsimp only at hp
    change 0 < routhHurd p.1 p.2 q.1 q.2
    rw [hp]
    exact routhHurd_base_pos q.1 q.2
  obtain ⟨U₁, V₁, hU₁_open, _, hp_mem, hK_sub_V₁, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_compact hW_open hslice
  let R₂ : Set (ℝ × ℝ) := Ioo (1 / 2000 : ℝ) (3 / 2000) ×ˢ Ioo (1 / 20 : ℝ) (3 / 20)
  refine ⟨U₁ ∩ R₂, hU₁_open.inter (isOpen_Ioo.prod isOpen_Ioo),
    ⟨singleton_subset_iff.mp hp_mem, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    fun p hp ↦ ⟨⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
      ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩,
    fun p hp ↦ ?_⟩
  rw [isHurwitzVectorField_iff, forall_isHurwitzStable_fderiv_hurwitzFamilyField_iff_xz]
  intro x z
  rw [isHurwitzStable_fderiv_hurwitzFamilyField_xz_iff]
  refine ⟨charCoeff2_pos (by linarith [hp.2.1.1]) (by linarith [hp.2.1.2]) x z,
    charCoeff0_pos (by linarith [hp.2.1.1]) (by linarith [hp.2.1.2])
      (by linarith [hp.2.2.1]) (by linarith [hp.2.2.2]) x z, ?_⟩
  by_cases hxz : x ^ 4 + z ^ 2 ≤ s₀
  · have hmemK : (x, z) ∈ K := hxz
    have hV : (x, z) ∈ V₁ := hK_sub_V₁ hmemK
    exact hUV_sub (mk_mem_prod hp.1 hV)
  · push Not at hxz
    set s : ℝ := x ^ 4 + z ^ 2
    have hs1 : 1 ≤ s := hs₀_ge_one.trans hxz.le
    have hs_pos : 0 < s := by linarith
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hsqrt_gt : 2000 ^ 3 * C / 30 < Real.sqrt s := by
      have hsq : (2000 ^ 3 * C / 30) ^ 2 < (Real.sqrt s) ^ 2 := by
        rw [Real.sq_sqrt hs_pos.le]
        exact hs₀_gt.trans hxz
      nlinarith
    have hdom : C * s ^ 2 * Real.sqrt s < (30 / 2000 ^ 3 : ℝ) * s ^ 3 := by
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have hmul : (2000 ^ 3 * C / 30) * (s ^ 2 * Real.sqrt s) <
          Real.sqrt s * (s ^ 2 * Real.sqrt s) :=
        mul_lt_mul_of_pos_right hsqrt_gt (mul_pos hs2_pos hsqrt_pos)
      have hrhs : Real.sqrt s * (s ^ 2 * Real.sqrt s) = s ^ 3 := by
        calc Real.sqrt s * (s ^ 2 * Real.sqrt s)
            = s ^ 2 * (Real.sqrt s * Real.sqrt s) := by ring
          _ = s ^ 2 * s := by rw [Real.mul_self_sqrt hs_pos.le]
          _ = s ^ 3 := by ring
      rw [hrhs] at hmul
      linarith
    have hD12 := routhD12_ge (by linarith [hp.2.1.1] : 1 / 2000 ≤ p.1) x z
    have hR := hrem_bd p.1 ⟨hp.2.1.1.le, hp.2.1.2.le⟩ p.2 ⟨hp.2.2.1.le, hp.2.2.2.le⟩ x z hs1
    have hR_low : -(C * s ^ 2 * Real.sqrt s) ≤ routhRem p.1 p.2 x z := (abs_le.mp hR).1
    rw [routhHurd_eq_routhD12_add_routhRem]
    linarith

end Step3OpenRegion

end Papers.arxiv_2610_09176

end
