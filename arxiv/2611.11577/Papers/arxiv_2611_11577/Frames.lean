module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Chart Frames and Algebraic Reductions for Separation

Formalizes the quaternion chart frames `Q(u, v)`, signed permutation matrices `P_0, ..., P_5`,
chart frames `Fr_c(u, v) = P_c Q(u, v)`, the six-chart covering lemma, and the algebraic
reductions of `T ∈ SO(3, ℂ)` in both the real (`im T = 0`) and non-real (`im T ≠ 0`) cases.

## Main declarations

- `Papers.arxiv_2611_11577.mu`, `qMat`: normalization `1 + u^2 + v^2` and quaternion matrix.
- `Papers.arxiv_2611_11577.chartP`, `chartFrame`: chart permutations `P_c` and frames `Fr_c`.
- `Papers.arxiv_2611_11577.exists_chartFrame_mul_e3`: six-chart covering lemma.
- `Papers.arxiv_2611_11577.mrMat`, `mcMat`: separating family matrices `M_r` and `M_c`.
- `Papers.arxiv_2611_11577.parts_re`, `parts_im`: real and imaginary parts of `Tᵀ T = I`.
- `Papers.arxiv_2611_11577.frame_decomposition`: block-diagonal frame decomposition.
- `Papers.arxiv_2611_11577.real_case_decomposition`: real-case reduction to `Fr_c M_r(σ, t)`.
- `Papers.arxiv_2611_11577.exists_unit_ker_im`: unit vector in `ker(im T)` with unit image.
- `Papers.arxiv_2611_11577.nonreal_case_span`: non-real case span over `Fr_{c₁} M_c`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Section 3
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-- Normalization factor `μ(u, v) = 1 + u^2 + v^2`. -/
def mu (u v : ℝ) : ℝ := 1 + u ^ 2 + v ^ 2

theorem mu_def : mu = fun u v ↦ 1 + u ^ 2 + v ^ 2 := by unfold mu; rfl

@[simp]
theorem mu_apply (u v : ℝ) : mu u v = 1 + u ^ 2 + v ^ 2 := by unfold mu; rfl

theorem mu_pos (u v : ℝ) : 0 < mu u v := by
  rw [mu_apply]
  positivity

/-- Unnormalized rotation matrix `Q(u, v)` of the quaternion `1 + u i + v j`. -/
def qMat (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![ ![1 + u ^ 2 - v ^ 2, 2 * u * v, 2 * v],
       ![2 * u * v, 1 - u ^ 2 + v ^ 2, -2 * u],
       ![-2 * v, 2 * u, 1 - u ^ 2 - v ^ 2] ]

theorem qMat_def (u v : ℝ) :
    qMat u v = Matrix.of
      ![ ![1 + u ^ 2 - v ^ 2, 2 * u * v, 2 * v],
         ![2 * u * v, 1 - u ^ 2 + v ^ 2, -2 * u],
         ![-2 * v, 2 * u, 1 - u ^ 2 - v ^ 2] ] := by
  unfold qMat; rfl

@[simp]
theorem qMat_apply (u v : ℝ) (i j : Fin 3) :
    qMat u v i j =
      ![ ![1 + u ^ 2 - v ^ 2, 2 * u * v, 2 * v],
         ![2 * u * v, 1 - u ^ 2 + v ^ 2, -2 * u],
         ![-2 * v, 2 * u, 1 - u ^ 2 - v ^ 2] ] i j := by
  unfold qMat; rfl

theorem qMat_transpose_mul (u v : ℝ) :
    (qMat u v)ᵀ * qMat u v = (mu u v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, qMat_apply, mu_apply] <;> ring

theorem qMat_mul_transpose (u v : ℝ) :
    qMat u v * (qMat u v)ᵀ = (mu u v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, qMat_apply, mu_apply] <;> ring

theorem qMat_det (u v : ℝ) : (qMat u v).det = mu u v ^ 3 := by
  simp [Matrix.det_fin_three, qMat_apply, mu_apply]
  ring

/-- Signed permutation matrix `P_c` for chart `c ∈ {0, ..., 5}`. -/
def chartP (c : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  match c with
  | 0 => Matrix.of ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
  | 1 => Matrix.of ![ ![1, 0, 0], ![0, -1, 0], ![0, 0, -1] ]
  | 2 => Matrix.of ![ ![0, 0, 1], ![1, 0, 0], ![0, 1, 0] ]
  | 3 => Matrix.of ![ ![0, 0, -1], ![1, 0, 0], ![0, -1, 0] ]
  | 4 => Matrix.of ![ ![0, 1, 0], ![0, 0, 1], ![1, 0, 0] ]
  | 5 => Matrix.of ![ ![0, -1, 0], ![0, 0, -1], ![1, 0, 0] ]

theorem chartP_def (c : Fin 6) :
    chartP c = match c with
      | 0 => Matrix.of ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
      | 1 => Matrix.of ![ ![1, 0, 0], ![0, -1, 0], ![0, 0, -1] ]
      | 2 => Matrix.of ![ ![0, 0, 1], ![1, 0, 0], ![0, 1, 0] ]
      | 3 => Matrix.of ![ ![0, 0, -1], ![1, 0, 0], ![0, -1, 0] ]
      | 4 => Matrix.of ![ ![0, 1, 0], ![0, 0, 1], ![1, 0, 0] ]
      | 5 => Matrix.of ![ ![0, -1, 0], ![0, 0, -1], ![1, 0, 0] ] := by
  unfold chartP; rfl

theorem chartP_zero : chartP 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chartP]

theorem chartP_transpose_mul (c : Fin 6) : (chartP c)ᵀ * chartP c = 1 := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chartP, Matrix.mul_apply, Fin.sum_univ_three]

theorem chartP_mul_transpose (c : Fin 6) : chartP c * (chartP c)ᵀ = 1 := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chartP, Matrix.mul_apply, Fin.sum_univ_three]

theorem chartP_det (c : Fin 6) : (chartP c).det = 1 := by
  fin_cases c <;> simp [chartP, Matrix.det_fin_three]

/-- Chart frame `Fr_c(u, v) = P_c Q(u, v)`. -/
def chartFrame (c : Fin 6) (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := chartP c * qMat u v

theorem chartFrame_def (c : Fin 6) (u v : ℝ) : chartFrame c u v = chartP c * qMat u v := by
  unfold chartFrame; rfl

theorem chartFrame_zero_zero : chartFrame 0 0 0 = 1 := by
  rw [chartFrame_def, chartP_zero, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMat_apply]

theorem chartFrame_mul_transpose (c : Fin 6) (u v : ℝ) :
    chartFrame c u v * (chartFrame c u v)ᵀ =
      (mu u v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [chartFrame_def, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (qMat u v),
    qMat_mul_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    chartP_mul_transpose]

theorem chartFrame_transpose_mul (c : Fin 6) (u v : ℝ) :
    (chartFrame c u v)ᵀ * chartFrame c u v =
      (mu u v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [chartFrame_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (chartP c)ᵀ, chartP_transpose_mul, Matrix.one_mul, qMat_transpose_mul]

theorem chartFrame_det (c : Fin 6) (u v : ℝ) : (chartFrame c u v).det = mu u v ^ 3 := by
  rw [chartFrame_def, Matrix.det_mul, chartP_det, qMat_det, one_mul]

/-- Third standard basis vector `e_3 = (0, 0, 1)ᵀ`. -/
def e3 : Fin 3 → ℝ := ![0, 0, 1]

theorem e3_def : e3 = ![0, 0, 1] := by unfold e3; rfl

@[simp]
theorem e3_apply (i : Fin 3) : e3 i = (![0, 0, 1] : Fin 3 → ℝ) i := by unfold e3; rfl

private lemma dotProduct_mulVec_self (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    dotProduct (A *ᵥ v) (A *ᵥ v) = dotProduct v ((Aᵀ * A) *ᵥ v) := by
  calc
    dotProduct (A *ᵥ v) (A *ᵥ v) = dotProduct (v ᵥ* Aᵀ) (A *ᵥ v) := by
      rw [Matrix.vecMul_transpose]
    _ = dotProduct v (Aᵀ *ᵥ (A *ᵥ v)) := by
      rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct v ((Aᵀ * A) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec]

private lemma exists_chartP_dom {d : Fin 3 → ℝ} (hd : dotProduct d d = 1) :
    ∃ c : Fin 6,
      let a := (chartP c)ᵀ *ᵥ d
      |a 0| ≤ a 2 ∧ |a 1| ≤ a 2 ∧ a 2 ≤ 1 ∧ dotProduct a a = 1 := by
  have hnorm : ∀ c : Fin 6, dotProduct ((chartP c)ᵀ *ᵥ d) ((chartP c)ᵀ *ᵥ d) = 1 := by
    intro c
    rw [dotProduct_mulVec_self, Matrix.transpose_transpose, chartP_mul_transpose,
      Matrix.one_mulVec, hd]
  have hle1 : ∀ c : Fin 6, ((chartP c)ᵀ *ᵥ d) 2 ≤ 1 := by
    intro c
    have ha := hnorm c
    simp only [dotProduct, Fin.sum_univ_three] at ha
    nlinarith [mul_self_nonneg (((chartP c)ᵀ *ᵥ d) 0),
      mul_self_nonneg (((chartP c)ᵀ *ᵥ d) 1),
      mul_self_nonneg (((chartP c)ᵀ *ᵥ d) 2)]
  by_cases h20 : |d 0| ≤ |d 2|
  · by_cases h21 : |d 1| ≤ |d 2|
    · by_cases hs : 0 ≤ d 2
      · refine ⟨0, ?_⟩
        have ha : ((chartP 0)ᵀ *ᵥ d) = d := by
          ext i; fin_cases i <;> simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [ha]
        refine ⟨?_, ?_, ?_, hd⟩ <;> [linarith [abs_of_nonneg hs]; linarith [abs_of_nonneg hs];
          exact (ha ▸ hle1 0)]
      · refine ⟨1, ?_⟩
        have hlt : d 2 < 0 := lt_of_not_ge hs
        have h10 : ((chartP 1)ᵀ *ᵥ d) 0 = d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h11 : ((chartP 1)ᵀ *ᵥ d) 1 = -d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h12 : ((chartP 1)ᵀ *ᵥ d) 2 = -d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 1, hnorm 1⟩
        · rw [h10, h12]; linarith [abs_of_neg hlt]
        · rw [h11, h12, abs_neg]; linarith [abs_of_neg hlt]
    · have h12 : |d 2| ≤ |d 1| := le_of_not_ge h21
      have h10 : |d 0| ≤ |d 1| := h20.trans h12
      by_cases hs : 0 ≤ d 1
      · refine ⟨4, ?_⟩
        have h40 : ((chartP 4)ᵀ *ᵥ d) 0 = d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h41 : ((chartP 4)ᵀ *ᵥ d) 1 = d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h42 : ((chartP 4)ᵀ *ᵥ d) 2 = d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 4, hnorm 4⟩
        · rw [h40, h42]; linarith [abs_of_nonneg hs]
        · rw [h41, h42]; linarith [abs_of_nonneg hs]
      · refine ⟨5, ?_⟩
        have hlt : d 1 < 0 := lt_of_not_ge hs
        have h50 : ((chartP 5)ᵀ *ᵥ d) 0 = d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h51 : ((chartP 5)ᵀ *ᵥ d) 1 = -d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h52 : ((chartP 5)ᵀ *ᵥ d) 2 = -d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 5, hnorm 5⟩
        · rw [h50, h52]; linarith [abs_of_neg hlt]
        · rw [h51, h52, abs_neg]; linarith [abs_of_neg hlt]
  · have h02 : |d 2| ≤ |d 0| := le_of_not_ge h20
    by_cases h01 : |d 1| ≤ |d 0|
    · by_cases hs : 0 ≤ d 0
      · refine ⟨2, ?_⟩
        have h20' : ((chartP 2)ᵀ *ᵥ d) 0 = d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h21' : ((chartP 2)ᵀ *ᵥ d) 1 = d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h22' : ((chartP 2)ᵀ *ᵥ d) 2 = d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 2, hnorm 2⟩
        · rw [h20', h22']; linarith [abs_of_nonneg hs]
        · rw [h21', h22']; linarith [abs_of_nonneg hs]
      · refine ⟨3, ?_⟩
        have hlt : d 0 < 0 := lt_of_not_ge hs
        have h30 : ((chartP 3)ᵀ *ᵥ d) 0 = d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h31 : ((chartP 3)ᵀ *ᵥ d) 1 = -d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h32 : ((chartP 3)ᵀ *ᵥ d) 2 = -d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 3, hnorm 3⟩
        · rw [h30, h32]; linarith [abs_of_neg hlt]
        · rw [h31, h32, abs_neg]; linarith [abs_of_neg hlt]
    · have h10 : |d 0| ≤ |d 1| := le_of_not_ge h01
      have h12 : |d 2| ≤ |d 1| := h02.trans h10
      by_cases hs : 0 ≤ d 1
      · refine ⟨4, ?_⟩
        have h40 : ((chartP 4)ᵀ *ᵥ d) 0 = d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h41 : ((chartP 4)ᵀ *ᵥ d) 1 = d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h42 : ((chartP 4)ᵀ *ᵥ d) 2 = d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 4, hnorm 4⟩
        · rw [h40, h42]; linarith [abs_of_nonneg hs]
        · rw [h41, h42]; linarith [abs_of_nonneg hs]
      · refine ⟨5, ?_⟩
        have hlt : d 1 < 0 := lt_of_not_ge hs
        have h50 : ((chartP 5)ᵀ *ᵥ d) 0 = d 2 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h51 : ((chartP 5)ᵀ *ᵥ d) 1 = -d 0 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h52 : ((chartP 5)ᵀ *ᵥ d) 2 = -d 1 := by
          simp [chartP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        refine ⟨?_, ?_, hle1 5, hnorm 5⟩
        · rw [h50, h52]; linarith [abs_of_neg hlt]
        · rw [h51, h52, abs_neg]; linarith [abs_of_neg hlt]

/-- Six-chart covering lemma: every unit vector `d ∈ ℝ^3` is mapped onto `e_3` up to `μ(u, v)`
by some chart frame `Fr_c(u, v)` with `|u|, |v| ≤ 1/2`. -/
theorem exists_chartFrame_mul_e3 {d : Fin 3 → ℝ} (hd : dotProduct d d = 1) :
    ∃ c : Fin 6, ∃ u v : ℝ, |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧
      chartFrame c u v *ᵥ e3 = mu u v • d := by
  obtain ⟨c, ha0, ha1, ha2, hnorm⟩ := exists_chartP_dom hd
  set a := (chartP c)ᵀ *ᵥ d
  have ha2_nonneg : 0 ≤ a 2 := le_trans (abs_nonneg (a 0)) ha0
  have h1a2_pos : 0 < 1 + a 2 := by linarith
  have hsum : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hnorm
  set u := -a 1 / (1 + a 2)
  set v := a 0 / (1 + a 2)
  have hu : |u| ≤ 1 / 2 := by
    rw [show u = -(a 1 / (1 + a 2)) by ring, abs_neg, abs_div, abs_of_pos h1a2_pos,
      div_le_iff₀ h1a2_pos]
    linarith
  have hv : |v| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h1a2_pos, div_le_iff₀ h1a2_pos]
    linarith
  refine ⟨c, u, v, hu, hv, ?_⟩
  have hmu_eq : mu u v = 2 / (1 + a 2) := by
    rw [mu_apply]
    dsimp [u, v]
    field_simp [h1a2_pos.ne']
    linear_combination hsum
  have hq : qMat u v *ᵥ e3 = mu u v • a := by
    have ha0_sq : a 0 ^ 2 = 1 - a 1 ^ 2 - a 2 ^ 2 := by linarith [hsum]
    ext i
    fin_cases i
    · have h0 : 2 * v = (2 / (1 + a 2)) * a 0 := by dsimp [v]; ring
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qMat_apply, e3_apply,
        -mu_apply, hmu_eq] using h0
    · have h1 : -(2 * u) = (2 / (1 + a 2)) * a 1 := by dsimp [u]; ring
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qMat_apply, e3_apply,
        -mu_apply, hmu_eq] using h1
    · have h2 : 1 - u ^ 2 - v ^ 2 = (2 / (1 + a 2)) * a 2 := by
        dsimp [u, v]
        field_simp [h1a2_pos.ne']
        rw [ha0_sq]; ring
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qMat_apply, e3_apply,
        -mu_apply, hmu_eq] using h2
  calc
    chartFrame c u v *ᵥ e3 = chartP c *ᵥ (qMat u v *ᵥ e3) := by
      rw [chartFrame_def, Matrix.mulVec_mulVec]
    _ = chartP c *ᵥ (mu u v • a) := by rw [hq]
    _ = mu u v • (chartP c *ᵥ ((chartP c)ᵀ *ᵥ d)) := by rw [Matrix.mulVec_smul]
    _ = mu u v • d := by rw [Matrix.mulVec_mulVec, chartP_mul_transpose, Matrix.one_mulVec]

/-- Real-case separating family matrix `M_r(σ, t)`. -/
def mrMat (σ : Bool) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s : ℝ := if σ then 1 else -1
  Matrix.of
    ![ ![s * (1 - t ^ 2), -(s * (2 * t)), 0],
       ![s * (2 * t), s * (1 - t ^ 2), 0],
       ![0, 0, 1 + t ^ 2] ]

theorem mrMat_def (σ : Bool) (t : ℝ) :
    mrMat σ t =
      let s : ℝ := if σ then 1 else -1
      Matrix.of
        ![ ![s * (1 - t ^ 2), -(s * (2 * t)), 0],
           ![s * (2 * t), s * (1 - t ^ 2), 0],
           ![0, 0, 1 + t ^ 2] ] := by
  unfold mrMat; rfl

@[simp]
theorem mrMat_apply (σ : Bool) (t : ℝ) (i j : Fin 3) :
    mrMat σ t i j =
      (let s : ℝ := if σ then 1 else -1
      ![ ![s * (1 - t ^ 2), -(s * (2 * t)), 0],
         ![s * (2 * t), s * (1 - t ^ 2), 0],
         ![0, 0, 1 + t ^ 2] ]) i j := by
  unfold mrMat; rfl

/-- Complex-case separating family matrix `M_c(x, y, z)`. -/
def mcMat (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![ ![x, -y, 0],
       ![y, x, 0],
       ![0, 0, z] ]

theorem mcMat_def (x y z : ℝ) :
    mcMat x y z = Matrix.of ![ ![x, -y, 0], ![y, x, 0], ![0, 0, z] ] := by
  unfold mcMat; rfl

@[simp]
theorem mcMat_apply (x y z : ℝ) (i j : Fin 3) :
    mcMat x y z i j = ![ ![x, -y, 0], ![y, x, 0], ![0, 0, z] ] i j := by
  unfold mcMat; rfl

/-- Real part of `Tᵀ * T = 1`: `Xᵀ X = I + Yᵀ Y`. -/
theorem parts_re {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : Tᵀ * T = 1) :
    (T.map Complex.re)ᵀ * T.map Complex.re = 1 + (T.map Complex.im)ᵀ * T.map Complex.im := by
  ext i j
  have hij := congrArg Complex.re (congr_fun (congr_fun hT i) j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply,
    Fin.sum_univ_three, Complex.add_re, Complex.mul_re] at hij ⊢
  have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j).re = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  linarith

/-- Imaginary part of `Tᵀ * T = 1`: `Xᵀ Y + Yᵀ X = 0`. -/
theorem parts_im {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : Tᵀ * T = 1) :
    (T.map Complex.re)ᵀ * T.map Complex.im + (T.map Complex.im)ᵀ * T.map Complex.re = 0 := by
  ext i j
  have hij := congrArg Complex.im (congr_fun (congr_fun hT i) j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.zero_apply, Fin.sum_univ_three, Complex.add_im, Complex.mul_im] at hij ⊢
  have h0 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j).im = 0 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  linarith

private lemma mulVec_ofReal_eq {T : Matrix (Fin 3) (Fin 3) ℂ} {b : Fin 3 → ℝ}
    (hb : T.map Complex.im *ᵥ b = 0) :
    T *ᵥ (fun i ↦ (b i : ℂ)) = fun i ↦ ((T.map Complex.re *ᵥ b) i : ℂ) := by
  ext i
  have him : (T.map Complex.im *ᵥ b) i = 0 := congr_fun hb i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply] at him ⊢
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re]
  · simp [Complex.add_im, Complex.mul_im, him]

/-- Block-diagonal frame decomposition for `T ∈ SO(3, ℂ)` with `b ∈ ker(im T)`. -/
theorem frame_decomposition {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : Tᵀ * T = 1) (hdet : T.det = 1)
    {b : Fin 3 → ℝ} (hb : T.map Complex.im *ᵥ b = 0)
    (c₁ c₂ : Fin 6) (u v u' v' : ℝ)
    (h1 : chartFrame c₁ u v *ᵥ e3 = mu u v • (T.map Complex.re *ᵥ b))
    (h2 : chartFrame c₂ u' v' *ᵥ e3 = mu u' v' • b) :
    ∃ p r : ℂ, p ^ 2 + r ^ 2 = 1 ∧
      ((chartFrame c₁ u v).map Complex.ofReal)ᵀ * T *
          (chartFrame c₂ u' v').map Complex.ofReal =
        ((mu u v * mu u' v' : ℝ) : ℂ) • Matrix.of ![![p, -r, 0], ![r, p, 0], ![0, 0, 1]] := by
  set F₁ := (chartFrame c₁ u v).map Complex.ofReal
  set F₂ := (chartFrame c₂ u' v').map Complex.ofReal
  set M := F₁ᵀ * T * F₂
  set μ₁ : ℂ := (mu u v : ℂ)
  set μ₂ : ℂ := (mu u' v' : ℂ)
  set k : ℂ := ((mu u v * mu u' v' : ℝ) : ℂ)
  have hμ₁_ne : μ₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (mu_pos u v).ne'
  have hμ₂_ne : μ₂ ≠ 0 := Complex.ofReal_ne_zero.mpr (mu_pos u' v').ne'
  have hk_eq : k = μ₁ * μ₂ := by simp [k, μ₁, μ₂]
  have hk_ne : k ≠ 0 := by rw [hk_eq]; exact mul_ne_zero hμ₁_ne hμ₂_ne
  have hmap_mul : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B
    exact Matrix.map_mul (f := Complex.ofRealHom)
  have hmap_smul : ∀ (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      (s • A).map Complex.ofReal = (s : ℂ) • A.map Complex.ofReal := by
    intro s A
    ext i j
    simp
  have hmap_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hF₁_mul_T : F₁ * F₁ᵀ = (μ₁ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h := congrArg (Matrix.map · Complex.ofReal) (chartFrame_mul_transpose c₁ u v)
    rw [hmap_mul, Matrix.transpose_map, hmap_smul, hmap_one, Complex.ofReal_pow] at h
    exact h
  have hF₁_T_mul : F₁ᵀ * F₁ = (μ₁ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h := congrArg (Matrix.map · Complex.ofReal) (chartFrame_transpose_mul c₁ u v)
    rw [hmap_mul, Matrix.transpose_map, hmap_smul, hmap_one, Complex.ofReal_pow] at h
    exact h
  have hF₂_T_mul : F₂ᵀ * F₂ = (μ₂ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have h := congrArg (Matrix.map · Complex.ofReal) (chartFrame_transpose_mul c₂ u' v')
    rw [hmap_mul, Matrix.transpose_map, hmap_smul, hmap_one, Complex.ofReal_pow] at h
    exact h
  have hMM : Mᵀ * M = (k ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    calc
      Mᵀ * M = F₂ᵀ * Tᵀ * (F₁ * F₁ᵀ) * T * F₂ := by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (μ₁ ^ 2) • (F₂ᵀ * (Tᵀ * T) * F₂) := by
        rw [hF₁_mul_T, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (μ₁ ^ 2) • (F₂ᵀ * F₂) := by rw [hT, Matrix.mul_one]
      _ = (μ₁ ^ 2) • ((μ₂ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by rw [hF₂_T_mul]
      _ = (k ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [smul_smul, hk_eq]; ring_nf
  have hF₁_det : F₁.det = μ₁ ^ 3 := by
    have h := (RingHom.map_det Complex.ofRealHom (chartFrame c₁ u v)).symm
    change F₁.det = Complex.ofReal (chartFrame c₁ u v).det at h
    rw [chartFrame_det, Complex.ofReal_pow] at h
    exact h
  have hF₂_det : F₂.det = μ₂ ^ 3 := by
    have h := (RingHom.map_det Complex.ofRealHom (chartFrame c₂ u' v')).symm
    change F₂.det = Complex.ofReal (chartFrame c₂ u' v').det at h
    rw [chartFrame_det, Complex.ofReal_pow] at h
    exact h
  have hM_det : M.det = k ^ 3 := by
    rw [show M = F₁ᵀ * T * F₂ from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hF₁_det, hdet, hF₂_det, mul_one, hk_eq]
    ring
  set e3C : Fin 3 → ℂ := fun i ↦ (e3 i : ℂ)
  have hF₁_e3 : F₁ *ᵥ e3C = μ₁ • (fun i ↦ ((T.map Complex.re *ᵥ b) i : ℂ)) := by
    ext i
    have hi := congr_fun h1 i
    simp only [F₁, e3C, μ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  have hF₂_e3 : F₂ *ᵥ e3C = μ₂ • (fun i ↦ (b i : ℂ)) := by
    ext i
    have hi := congr_fun h2 i
    simp only [F₂, e3C, μ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  have hMe3 : M *ᵥ e3C = k • e3C := by
    have hstep : μ₁ • (M *ᵥ e3C) = μ₁ • (k • e3C) := by
      calc
        μ₁ • (M *ᵥ e3C) = μ₁ • (F₁ᵀ *ᵥ (T *ᵥ (F₂ *ᵥ e3C))) := by
          simp only [M, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = μ₁ • (F₁ᵀ *ᵥ (T *ᵥ (μ₂ • (fun i ↦ (b i : ℂ))))) := by
          rw [hF₂_e3]
        _ = μ₁ • (μ₂ • (F₁ᵀ *ᵥ (T *ᵥ (fun i ↦ (b i : ℂ))))) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        _ = μ₂ • (F₁ᵀ *ᵥ
              (μ₁ • (fun i ↦ ((T.map Complex.re *ᵥ b) i : ℂ)))) := by
          rw [mulVec_ofReal_eq hb, Matrix.mulVec_smul, smul_comm]
        _ = μ₂ • (F₁ᵀ *ᵥ (F₁ *ᵥ e3C)) := by rw [← hF₁_e3]
        _ = μ₂ • ((μ₁ ^ 2) • e3C) := by
          rw [Matrix.mulVec_mulVec, hF₁_T_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = μ₁ • (k • e3C) := by rw [smul_smul, smul_smul, hk_eq]; ring_nf
    exact smul_right_injective (Fin 3 → ℂ) hμ₁_ne hstep
  have hMTe3 : Mᵀ *ᵥ e3C = k • e3C := by
    have hstep : k • (Mᵀ *ᵥ e3C) = k • (k • e3C) := by
      calc
        k • (Mᵀ *ᵥ e3C) = Mᵀ *ᵥ (k • e3C) := (Matrix.mulVec_smul _ _ _).symm
        _ = Mᵀ *ᵥ (M *ᵥ e3C) := by rw [hMe3]
        _ = (Mᵀ * M) *ᵥ e3C := Matrix.mulVec_mulVec _ _ _
        _ = k • (k • e3C) := by
          rw [hMM, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]; ring_nf
    exact smul_right_injective (Fin 3 → ℂ) hk_ne hstep
  have hM02 : M 0 2 = 0 := by
    have := congr_fun hMe3 0
    simpa [e3C, e3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hM12 : M 1 2 = 0 := by
    have := congr_fun hMe3 1
    simpa [e3C, e3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hM22 : M 2 2 = k := by
    have := congr_fun hMe3 2
    simpa [e3C, e3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hM20 : M 2 0 = 0 := by
    have := congr_fun hMTe3 0
    simpa [e3C, e3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hM21 : M 2 1 = 0 := by
    have := congr_fun hMTe3 1
    simpa [e3C, e3_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hm00 : M 0 0 ^ 2 + M 1 0 ^ 2 = k ^ 2 := by
    have := congr_fun (congr_fun hMM 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hM20,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    linear_combination this
  have hm01 : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
    have := congr_fun (congr_fun hMM 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hM20, hM21,
      Matrix.smul_apply, smul_eq_mul] at this
    have h01 : (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 1 = 0 := by simp
    rw [h01, mul_zero] at this
    linear_combination this
  have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = k ^ 2 := by
    have hd := hM_det
    rw [Matrix.det_fin_three, hM02, hM12, hM20, hM21, hM22] at hd
    have hk3 : k * (M 0 0 * M 1 1 - M 0 1 * M 1 0) = k * k ^ 2 := by
      linear_combination hd
    exact mul_left_cancel₀ hk_ne hk3
  have hk2_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
  have hd_eq : M 1 1 = M 0 0 := by
    have h : k ^ 2 * M 1 1 = k ^ 2 * M 0 0 := by
      linear_combination -M 1 1 * hm00 + M 0 0 * hdet2 + M 1 0 * hm01
    exact mul_left_cancel₀ hk2_ne h
  have hb'_eq : M 0 1 = -M 1 0 := by
    have h : k ^ 2 * M 0 1 = k ^ 2 * (-M 1 0) := by
      linear_combination -M 0 1 * hm00 - M 1 0 * hdet2 + M 0 0 * hm01
    exact mul_left_cancel₀ hk2_ne h
  refine ⟨M 0 0 / k, M 1 0 / k, ?_, ?_⟩
  · field_simp [hk_ne]
    exact hm00
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul, hM02, hM12, hM20, hM21, hM22, hd_eq, hb'_eq] <;>
      field_simp [hk_ne]

/-- Real-case reduction: if `im T = 0`, then `re T = γ • (Fr_c(u, v) * M_r(σ, t))`. -/
theorem real_case_decomposition {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : Tᵀ * T = 1)
    (hdet : T.det = 1) (him : T.map Complex.im = 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ c : Fin 6, ∃ σ : Bool, ∃ u v t : ℝ,
      |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧ |t| ≤ 1 ∧
        T.map Complex.re = γ • (chartFrame c u v * mrMat σ t) := by
  set X := T.map Complex.re
  have hX : Xᵀ * X = 1 := by
    simpa [X, him] using parts_re hT
  have hXe3 : dotProduct (X *ᵥ e3) (X *ᵥ e3) = 1 := by
    calc
      dotProduct (X *ᵥ e3) (X *ᵥ e3) = dotProduct e3 ((Xᵀ * X) *ᵥ e3) :=
        dotProduct_mulVec_self X e3
      _ = dotProduct e3 e3 := by rw [hX, Matrix.one_mulVec]
      _ = 1 := by simp [dotProduct, e3_apply, Fin.sum_univ_three]
  obtain ⟨c, u, v, hu, hv, hF1⟩ := exists_chartFrame_mul_e3 hXe3
  have hF2 : chartFrame 0 0 0 *ᵥ e3 = mu 0 0 • e3 := by
    rw [chartFrame_zero_zero, Matrix.one_mulVec, mu_apply]
    simp
  have hb : T.map Complex.im *ᵥ e3 = 0 := by rw [him, Matrix.zero_mulVec]
  obtain ⟨p, r, hpr, hdecomp⟩ := frame_decomposition hT hdet hb c 0 u v 0 0 hF1 hF2
  have hF2_one : (chartFrame 0 0 0).map Complex.ofReal = 1 := by
    rw [chartFrame_zero_zero, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
  have hT_eq : T = X.map Complex.ofReal := by
    ext i j
    have hij : (T i j).im = 0 := congr_fun (congr_fun him i) j
    exact Complex.ext rfl hij
  rw [hF2_one, Matrix.mul_one] at hdecomp
  have hmu0 : mu 0 0 = 1 := by simp [mu_apply]
  rw [hmu0, mul_one] at hdecomp
  have hμ_pos : 0 < mu u v := mu_pos u v
  have hp_im : p.im = 0 := by
    have h00 := congrArg Complex.im (congr_fun (congr_fun hdecomp 0) 0)
    rw [hT_eq] at h00
    have hre : (((chartFrame c u v).map Complex.ofReal)ᵀ * X.map Complex.ofReal) 0 0 =
        ((((chartFrame c u v)ᵀ * X) 0 0 : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [hre, Complex.ofReal_im] at h00
    have hrhs : ((((mu u v : ℝ) : ℂ) •
        Matrix.of ![![p, -r, 0], ![r, p, 0], ![0, 0, 1]]) 0 0).im = mu u v * p.im := by
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
        Complex.im_ofReal_mul]
    rw [hrhs] at h00
    exact (mul_eq_zero.mp h00.symm).resolve_left hμ_pos.ne'
  have hr_im : r.im = 0 := by
    have h10 := congrArg Complex.im (congr_fun (congr_fun hdecomp 1) 0)
    rw [hT_eq] at h10
    have hre : (((chartFrame c u v).map Complex.ofReal)ᵀ * X.map Complex.ofReal) 1 0 =
        ((((chartFrame c u v)ᵀ * X) 1 0 : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [hre, Complex.ofReal_im] at h10
    have hrhs : ((((mu u v : ℝ) : ℂ) •
        Matrix.of ![![p, -r, 0], ![r, p, 0], ![0, 0, 1]]) 1 0).im = mu u v * r.im := by
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        smul_eq_mul, Complex.im_ofReal_mul]
    rw [hrhs] at h10
    exact (mul_eq_zero.mp h10.symm).resolve_left hμ_pos.ne'
  set p₀ := p.re
  set r₀ := r.re
  have hpr₀ : p₀ ^ 2 + r₀ ^ 2 = 1 := by
    have hre := congrArg Complex.re hpr
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.one_re, hp_im, hr_im, mul_zero,
      sub_zero] at hre
    linarith
  have hFX : (chartFrame c u v)ᵀ * X =
      mu u v • Matrix.of ![![p₀, -r₀, 0], ![r₀, p₀, 0], ![0, 0, 1]] := by
    ext i j
    have hij := congrArg Complex.re (congr_fun (congr_fun hdecomp i) j)
    rw [hT_eq] at hij
    have hre : (((chartFrame c u v).map Complex.ofReal)ᵀ * X.map Complex.ofReal) i j =
        ((((chartFrame c u v)ᵀ * X) i j : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    rw [hre, Complex.ofReal_re] at hij
    rw [hij]
    fin_cases i <;> fin_cases j <;> simp [-mu_apply, p₀, r₀]
  have hhalf : ∃ σ : Bool, ∃ t : ℝ, |t| ≤ 1 ∧
      mrMat σ t =
        (1 + t ^ 2) • Matrix.of ![![p₀, -r₀, 0], ![r₀, p₀, 0], ![0, 0, 1]] := by
    have hr0_sq : r₀ ^ 2 = 1 - p₀ ^ 2 := by linarith [hpr₀]
    by_cases hp : 0 ≤ p₀
    · refine ⟨true, r₀ / (1 + p₀), ?_, ?_⟩
      · have hden : 0 < 1 + p₀ := by linarith
        rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
        constructor <;> nlinarith [sq_nonneg (1 + p₀)]
      · have hden : 1 + p₀ ≠ 0 := by linarith
        set t := r₀ / (1 + p₀)
        have ht2 : 1 + t ^ 2 = 2 / (1 + p₀) := by
          dsimp [t]; field_simp [hden]; rw [hr0_sq]; ring
        have h1t2 : 1 - t ^ 2 = 2 * p₀ / (1 + p₀) := by
          dsimp [t]; field_simp [hden]; rw [hr0_sq]; ring
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mrMat_apply, ht2, h1t2] <;> ring
    · refine ⟨false, -r₀ / (1 - p₀), ?_, ?_⟩
      · have hp_lt : p₀ < 0 := lt_of_not_ge hp
        have hden : 0 < 1 - p₀ := by linarith
        rw [neg_div, abs_neg, abs_div, abs_of_pos hden, div_le_one hden, abs_le]
        constructor <;> nlinarith [sq_nonneg (1 - p₀)]
      · have hp_lt : p₀ < 0 := lt_of_not_ge hp
        have hden : 1 - p₀ ≠ 0 := by linarith
        set t := -r₀ / (1 - p₀)
        have ht2 : 1 + t ^ 2 = 2 / (1 - p₀) := by
          dsimp [t]; field_simp [hden]; rw [hr0_sq]; ring
        have h1t2 : -(1 - t ^ 2) = 2 * p₀ / (1 - p₀) := by
          dsimp [t]; field_simp [hden]; rw [hr0_sq]; ring
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mrMat_apply, ht2, h1t2] <;> ring
  obtain ⟨σ, t, ht, hmr⟩ := hhalf
  have ht2_pos : 0 < 1 + t ^ 2 := by positivity
  set γ := (mu u v * (1 + t ^ 2))⁻¹
  refine ⟨γ, by positivity, c, σ, u, v, t, hu, hv, ht, ?_⟩
  have h1 : (mu u v * (1 + t ^ 2)) • X = chartFrame c u v * mrMat σ t := by
    calc
      (mu u v * (1 + t ^ 2)) • X
          = (1 + t ^ 2) •
              ((mu u v)⁻¹ • ((chartFrame c u v * (chartFrame c u v)ᵀ) * X)) := by
            rw [chartFrame_mul_transpose, Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul]
            have hne : mu u v ≠ 0 := hμ_pos.ne'
            congr 1
            field_simp [hne]
      _ = ((mu u v)⁻¹ * (1 + t ^ 2)) • (chartFrame c u v * ((chartFrame c u v)ᵀ * X)) := by
            rw [smul_smul, mul_comm (1 + t ^ 2) (mu u v)⁻¹, Matrix.mul_assoc]
      _ = ((mu u v)⁻¹ * (1 + t ^ 2)) •
            (chartFrame c u v *
              (mu u v • Matrix.of ![![p₀, -r₀, 0], ![r₀, p₀, 0], ![0, 0, 1]])) := by
            rw [hFX]
      _ = chartFrame c u v *
            ((1 + t ^ 2) • Matrix.of ![![p₀, -r₀, 0], ![r₀, p₀, 0], ![0, 0, 1]]) := by
            rw [Matrix.mul_smul, smul_smul]
            have hne : mu u v ≠ 0 := hμ_pos.ne'
            rw [show (mu u v)⁻¹ * (1 + t ^ 2) * mu u v = 1 + t ^ 2 by field_simp [hne],
              ← Matrix.mul_smul]
      _ = chartFrame c u v * mrMat σ t := by rw [hmr]
  calc
    X = γ • ((mu u v * (1 + t ^ 2)) • X) := by
      rw [smul_smul, inv_mul_cancel₀ (mul_pos hμ_pos ht2_pos).ne', one_smul]
    _ = γ • (chartFrame c u v * mrMat σ t) := by rw [h1]

/-- Existence of a unit vector `b ∈ ker(im T)` such that `‖re T · b‖ = 1`. -/
theorem exists_unit_ker_im {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : Tᵀ * T = 1) :
    ∃ b : Fin 3 → ℝ, dotProduct b b = 1 ∧ T.map Complex.im *ᵥ b = 0 ∧
      dotProduct (T.map Complex.re *ᵥ b) (T.map Complex.re *ᵥ b) = 1 := by
  set X := T.map Complex.re
  set Y := T.map Complex.im
  have hre : Xᵀ * X = 1 + Yᵀ * Y := parts_re hT
  have him : Xᵀ * Y + Yᵀ * X = 0 := parts_im hT
  have hnorm_ineq : ∀ w : Fin 3 → ℝ,
      dotProduct (X *ᵥ w) (X *ᵥ w) = dotProduct w w + dotProduct (Y *ᵥ w) (Y *ᵥ w) := by
    intro w
    calc
      dotProduct (X *ᵥ w) (X *ᵥ w) = dotProduct w ((Xᵀ * X) *ᵥ w) :=
        dotProduct_mulVec_self X w
      _ = dotProduct w ((1 + Yᵀ * Y) *ᵥ w) := by rw [hre]
      _ = dotProduct w w + dotProduct w ((Yᵀ * Y) *ᵥ w) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      _ = dotProduct w w + dotProduct (Y *ᵥ w) (Y *ᵥ w) := by
        rw [← dotProduct_mulVec_self Y w]
  have hX_inj : ∀ w : Fin 3 → ℝ, X *ᵥ w = 0 → w = 0 := by
    intro w hw
    have h1 := hnorm_ineq w
    rw [hw, dotProduct_zero] at h1
    have hY_nn : 0 ≤ dotProduct (Y *ᵥ w) (Y *ᵥ w) := by
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      positivity
    have hw_nn : 0 ≤ dotProduct w w := by
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      positivity
    have hw0 : dotProduct w w = 0 := by linarith
    simp only [dotProduct, Fin.sum_univ_three, ← sq] at hw0
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have hX_det : X.det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hw_ne (hX_inj w hw0)
  have hXY_det : X.det * Y.det = -(X.det * Y.det) := by
    have h1 : (Xᵀ * Y).det = (-(Yᵀ * X)).det := by
      congr 1
      exact eq_neg_of_add_eq_zero_left him
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_transpose] at h1
    linarith
  have hY_det : Y.det = 0 := by
    have hmul : X.det * Y.det = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hX_det
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hY_det
  have hw_pos : 0 < dotProduct w w := by
    have hnn : 0 ≤ dotProduct w w := by
      simp only [dotProduct, Fin.sum_univ_three, ← sq]
      positivity
    refine lt_of_le_of_ne hnn fun heq ↦ hw_ne ?_
    simp only [dotProduct, Fin.sum_univ_three, ← sq] at heq
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  set n := Real.sqrt (dotProduct w w)
  have hn_pos : 0 < n := Real.sqrt_pos.mpr hw_pos
  set b := n⁻¹ • w
  refine ⟨b, ?_, ?_, ?_⟩
  · calc
      dotProduct b b = n⁻¹ * (n⁻¹ * dotProduct w w) := by
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      _ = (n * n)⁻¹ * dotProduct w w := by ring
      _ = (dotProduct w w)⁻¹ * dotProduct w w := by rw [Real.mul_self_sqrt hw_pos.le]
      _ = 1 := inv_mul_cancel₀ hw_pos.ne'
  · rw [Matrix.mulVec_smul, hw0, smul_zero]
  · have hXb := hnorm_ineq b
    have hYb : Y *ᵥ b = 0 := by rw [Matrix.mulVec_smul, hw0, smul_zero]
    rw [hYb, dotProduct_zero, add_zero] at hXb
    rw [hXb]
    calc
      dotProduct b b = n⁻¹ * (n⁻¹ * dotProduct w w) := by
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      _ = (n * n)⁻¹ * dotProduct w w := by ring
      _ = (dotProduct w w)⁻¹ * dotProduct w w := by rw [Real.mul_self_sqrt hw_pos.le]
      _ = 1 := inv_mul_cancel₀ hw_pos.ne'

/-- Non-real case span: when `im T ≠ 0`, there exist fixed charts `(c₁, c₂)` and parameters
`u, v, u', v' ∈ [-1/2, 1/2]` such that every phase `(X₀, Y₀, D)` with `D > 0` and
`X₀^2 + Y₀^2 = D^2` is attained by some real linear combination `α re T + β im T`. -/
theorem nonreal_case_span {T : Matrix (Fin 3) (Fin 3) ℂ} (hT : Tᵀ * T = 1) (hdet : T.det = 1)
    (him : T.map Complex.im ≠ 0) :
    ∃ c₁ c₂ : Fin 6, ∃ u v u' v' : ℝ,
      |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧ |u'| ≤ 1 / 2 ∧ |v'| ≤ 1 / 2 ∧
      ∀ X₀ Y₀ D : ℝ, 0 < D → X₀ ^ 2 + Y₀ ^ 2 = D ^ 2 →
        ∃ α β γ z : ℝ, 0 < γ ∧ |z| ≤ 1 ∧
          α • T.map Complex.re + β • T.map Complex.im =
            γ • (chartFrame c₁ u v * mcMat X₀ Y₀ (D * z) *
              (chartFrame c₂ u' v')ᵀ) := by
  set X := T.map Complex.re
  set Y := T.map Complex.im
  obtain ⟨b, hb_norm, hb_ker, hXb_norm⟩ := exists_unit_ker_im hT
  obtain ⟨c₁, u, v, hu, hv, h1⟩ := exists_chartFrame_mul_e3 hXb_norm
  obtain ⟨c₂, u', v', hu', hv', h2⟩ := exists_chartFrame_mul_e3 hb_norm
  obtain ⟨p, r, hpr, hdecomp⟩ := frame_decomposition hT hdet hb_ker c₁ c₂ u v u' v' h1 h2
  refine ⟨c₁, c₂, u, v, u', v', hu, hv, hu', hv', ?_⟩
  set F₁ := chartFrame c₁ u v
  set F₂ := chartFrame c₂ u' v'
  set p₁ := p.re
  set p₂ := p.im
  set r₁ := r.re
  set r₂ := r.im
  have hre_part : F₁ᵀ * X * F₂ = (mu u v * mu u' v') • mcMat p₁ r₁ 1 := by
    ext i j
    have hij := congrArg Complex.re (congr_fun (congr_fun hdecomp i) j)
    have hreM : (((F₁.map Complex.ofReal)ᵀ * T * F₂.map Complex.ofReal) i j).re =
        (F₁ᵀ * X * F₂) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, zero_mul, X]
    rw [hreM] at hij
    rw [hij]
    fin_cases i <;> fin_cases j <;> simp [-mu_apply, p₁, r₁]
  have him_part : F₁ᵀ * Y * F₂ = (mu u v * mu u' v') • mcMat p₂ r₂ 0 := by
    ext i j
    have hij := congrArg Complex.im (congr_fun (congr_fun hdecomp i) j)
    have himM : (((F₁.map Complex.ofReal)ᵀ * T * F₂.map Complex.ofReal) i j).im =
        (F₁ᵀ * Y * F₂) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero, zero_add, Y]
    rw [himM] at hij
    rw [hij]
    fin_cases i <;> fin_cases j <;> simp [-mu_apply, p₂, r₂]
  have hpr_re : p₁ ^ 2 + r₁ ^ 2 = 1 + (p₂ ^ 2 + r₂ ^ 2) := by
    have hre := congrArg Complex.re hpr
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.one_re] at hre
    linarith
  have hpr_im : p₁ * p₂ + r₁ * r₂ = 0 := by
    have him' := congrArg Complex.im hpr
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.one_im] at him'
    linarith
  set b'' := p₂ ^ 2 + r₂ ^ 2
  set a := p₁ ^ 2 + r₁ ^ 2
  have ha_eq : a = 1 + b'' := hpr_re
  have hμ₁_pos : 0 < mu u v := mu_pos u v
  have hμ₂_pos : 0 < mu u' v' := mu_pos u' v'
  have hb''_pos : 0 < b'' := by
    have hnn : 0 ≤ b'' := by positivity
    refine lt_of_le_of_ne hnn fun heq ↦ him ?_
    have hp2 : p₂ = 0 := by nlinarith [sq_nonneg p₂, sq_nonneg r₂]
    have hr2 : r₂ = 0 := by nlinarith [sq_nonneg p₂, sq_nonneg r₂]
    have hmc0 : mcMat p₂ r₂ 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mcMat_apply, hp2, hr2]
    have hFYF : F₁ᵀ * Y * F₂ = 0 := by rw [him_part, hmc0, smul_zero]
    have hmul : (mu u v ^ 2 * mu u' v' ^ 2) • Y = 0 := by
      calc
        (mu u v ^ 2 * mu u' v' ^ 2) • Y
            = ((mu u v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Y *
                ((mu u' v' ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
              rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
                mul_comm]
        _ = (F₁ * F₁ᵀ) * Y * (F₂ * F₂ᵀ) := by
              rw [chartFrame_mul_transpose, chartFrame_mul_transpose]
        _ = F₁ * (F₁ᵀ * Y * F₂) * F₂ᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hFYF, Matrix.mul_zero, Matrix.zero_mul]
    have hscale_ne : mu u v ^ 2 * mu u' v' ^ 2 ≠ 0 := by positivity
    exact smul_eq_zero.mp hmul |>.resolve_left hscale_ne
  have ha_ge : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  intro X₀ Y₀ D hD hXYD
  set α := (X₀ * p₁ + Y₀ * r₁) * b''
  set β := (X₀ * p₂ + Y₀ * r₂) * a
  set lam := a * b''
  set z := α / (lam * D)
  set γ := lam / (mu u v * mu u' v')
  have hlam_pos : 0 < lam := mul_pos ha_pos hb''_pos
  have hγ_pos : 0 < γ := div_pos hlam_pos (mul_pos hμ₁_pos hμ₂_pos)
  have hz_abs : |z| ≤ 1 := by
    have hz_eq : z = (X₀ * p₁ + Y₀ * r₁) / (a * D) := by
      dsimp [z, α, lam]
      field_simp [hb''_pos.ne']
    have haD_pos : 0 < a * D := mul_pos ha_pos hD
    rw [hz_eq, abs_div, abs_of_pos haD_pos, div_le_one haD_pos]
    have hsq : (X₀ * p₁ + Y₀ * r₁) ^ 2 ≤ (a * D) ^ 2 := by
      have hlag : (X₀ * p₁ + Y₀ * r₁) ^ 2 + (X₀ * r₁ - Y₀ * p₁) ^ 2 =
          (X₀ ^ 2 + Y₀ ^ 2) * (p₁ ^ 2 + r₁ ^ 2) := by ring
      have hcs : (X₀ * p₁ + Y₀ * r₁) ^ 2 ≤ D ^ 2 * a := by
        rw [hXYD] at hlag
        nlinarith [sq_nonneg (X₀ * r₁ - Y₀ * p₁)]
      have ha_sq : a ≤ a ^ 2 := by nlinarith
      nlinarith [sq_nonneg D]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq haD_pos.le)
  refine ⟨α, β, γ, z, hγ_pos, hz_abs, ?_⟩
  have hlin1 : α * p₁ + β * p₂ = lam * X₀ := by
    dsimp [α, β, lam]
    linear_combination
      (X₀ * (p₁ * p₂ - r₁ * r₂) + Y₀ * (r₁ * p₂ + p₁ * r₂)) * hpr_im
  have hlin2 : α * r₁ + β * r₂ = lam * Y₀ := by
    dsimp [α, β, lam]
    linear_combination
      (Y₀ * (r₁ * r₂ - p₁ * p₂) + X₀ * (r₁ * p₂ + p₁ * r₂)) * hpr_im
  have hlin3 : α = lam * (D * z) := by
    dsimp [z]
    field_simp [hlam_pos.ne', hD.ne']
  have hmc :
      α • mcMat p₁ r₁ 1 + β • mcMat p₂ r₂ 0 = lam • mcMat X₀ Y₀ (D * z) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [mcMat_apply] using hlin1
    · have h01 : α * (-r₁) + β * (-r₂) = lam * (-Y₀) := by linear_combination -hlin2
      simpa [mcMat_apply] using h01
    · simp [mcMat_apply]
    · simpa [mcMat_apply] using hlin2
    · simpa [mcMat_apply] using hlin1
    · simp [mcMat_apply]
    · simp [mcMat_apply]
    · simp [mcMat_apply]
    · simpa [mcMat_apply] using hlin3
  have hF_lin : F₁ᵀ * (α • X + β • Y) * F₂ =
      (mu u v * mu u' v' * lam) • mcMat X₀ Y₀ (D * z) := by
    calc
      F₁ᵀ * (α • X + β • Y) * F₂
          = α • (F₁ᵀ * X * F₂) + β • (F₁ᵀ * Y * F₂) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.smul_mul]
      _ = (mu u v * mu u' v') • (α • mcMat p₁ r₁ 1 + β • mcMat p₂ r₂ 0) := by
        rw [hre_part, him_part, smul_add, smul_comm α, smul_comm β]
      _ = (mu u v * mu u' v' * lam) • mcMat X₀ Y₀ (D * z) := by
        rw [hmc, smul_smul]
  have hF_outer : (mu u v ^ 2 * mu u' v' ^ 2) • (α • X + β • Y) =
      (mu u v * mu u' v' * lam) • (F₁ * mcMat X₀ Y₀ (D * z) * F₂ᵀ) := by
    calc
      (mu u v ^ 2 * mu u' v' ^ 2) • (α • X + β • Y)
          = ((mu u v ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (α • X + β • Y) *
              ((mu u' v' ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
              mul_comm]
      _ = (F₁ * F₁ᵀ) * (α • X + β • Y) * (F₂ * F₂ᵀ) := by
            rw [chartFrame_mul_transpose, chartFrame_mul_transpose]
      _ = F₁ * (F₁ᵀ * (α • X + β • Y) * F₂) * F₂ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (mu u v * mu u' v' * lam) • (F₁ * mcMat X₀ Y₀ (D * z) * F₂ᵀ) := by
            rw [hF_lin, Matrix.mul_smul, Matrix.smul_mul]
  have hscale_ne : mu u v ^ 2 * mu u' v' ^ 2 ≠ 0 := by positivity
  calc
    α • X + β • Y = (mu u v ^ 2 * mu u' v' ^ 2)⁻¹ •
        ((mu u v ^ 2 * mu u' v' ^ 2) • (α • X + β • Y)) := by
          rw [smul_smul, inv_mul_cancel₀ hscale_ne, one_smul]
    _ = (mu u v ^ 2 * mu u' v' ^ 2)⁻¹ •
          ((mu u v * mu u' v' * lam) • (F₁ * mcMat X₀ Y₀ (D * z) * F₂ᵀ)) := by
          rw [hF_outer]
    _ = γ • (F₁ * mcMat X₀ Y₀ (D * z) * F₂ᵀ) := by
          rw [smul_smul]
          congr 1
          dsimp [γ]
          field_simp [hμ₁_pos.ne', hμ₂_pos.ne']

end Papers.arxiv_2611_11577
