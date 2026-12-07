module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_15802.TransferFunction

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Static Solution and Boundary Determinant at `s = 0`

Formalization of the static case `s = 0` in Subsection 2.2 (`Preprint.tex:327-346`) of
Alexander Zuyev and Julia Kalosha, *Analytical and Reduced-Order Modeling of a Timoshenko Beam
with Point Actuation* (`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `staticTransitionMatrix`, `smul_systemMatrix_zero_pow_four`, `stateTransition_zero_freq`:
  nilpotency `(x \mathcal{A}(0))^4 = 0` (`Preprint.tex:327`) and exact cubic polynomial matrix
  exponential `\mathcal{E}^x` at `s = 0` (`Preprint.tex:329-335`).
- `det_boundaryMatrix_zero_freq`, `det_boundaryMatrix_zero_freq_re_pos`,
  `rank_boundaryMatrix_zero_freq`, `zero_mem_regularFreqSet`: closed-form determinant
  `\det(\mathcal{M}(0))` (`Preprint.tex:346`), positivity `\det(\mathcal{M}(0)) > 0`,
  `\mathrm{rank}(\mathcal{M}(0)) = 4`, and `0 ∈ S` (`Preprint.tex:345`).

## Source correspondence

- `Preprint.tex:327-346`: `staticTransitionMatrix`, `smul_systemMatrix_zero_pow_four`,
  `stateTransition_zero_freq`, `det_boundaryMatrix_zero_freq`,
  `det_boundaryMatrix_zero_freq_re_pos`, `rank_boundaryMatrix_zero_freq`,
  `zero_mem_regularFreqSet`.

## Formalization Notes

None for the items formalized in this file.
-/

public section

namespace Papers.arxiv_2607_15802

open Matrix NormedSpace
open scoped Nat

section StaticCase

/-- Closed-form polynomial propagator `\mathcal{E}^x` at `s = 0` (`Preprint.tex:329-335`). -/
noncomputable def staticTransitionMatrix (P : TimoshenkoBeamParams) (x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let b := coeffB P
  let xc : ℂ := x
  ![![1, xc + b * xc ^ 3 / 6, -(b * xc ^ 3 / 6), xc ^ 2 / 2],
    ![0, 1 + b * xc ^ 2 / 2, -(b * xc ^ 2 / 2), xc],
    ![0, b * xc ^ 2 / 2, 1 - b * xc ^ 2 / 2, xc],
    ![0, b * xc, -(b * xc), 1]]

theorem staticTransitionMatrix_def (P : TimoshenkoBeamParams) (x : ℝ) :
    staticTransitionMatrix P x =
      ![![1, (x : ℂ) + coeffB P * (x : ℂ) ^ 3 / 6,
          -(coeffB P * (x : ℂ) ^ 3 / 6), (x : ℂ) ^ 2 / 2],
        ![0, 1 + coeffB P * (x : ℂ) ^ 2 / 2, -(coeffB P * (x : ℂ) ^ 2 / 2), (x : ℂ)],
        ![0, coeffB P * (x : ℂ) ^ 2 / 2, 1 - coeffB P * (x : ℂ) ^ 2 / 2, (x : ℂ)],
        ![0, coeffB P * (x : ℂ), -(coeffB P * (x : ℂ)), 1]] :=
  (by unfold staticTransitionMatrix; rfl : staticTransitionMatrix P x = _)

/-- At `s = 0`, the matrix `x \mathcal{A}(0)` is nilpotent of index `4` (`Preprint.tex:327`). -/
theorem smul_systemMatrix_zero_pow_four (P : TimoshenkoBeamParams) (x : ℝ) :
    ((x : ℂ) • systemMatrix P 0) ^ 4 = 0 := by
  rw [smul_pow]
  suffices h : (systemMatrix P 0) ^ 4 = 0 by rw [h, smul_zero]
  have hA2 : (systemMatrix P 0) ^ 2 =
      (Matrix.of ![![0, 0, 0, 1],
        ![0, coeffB P, -(coeffB P), 0],
        ![0, coeffB P, -(coeffB P), 0],
        ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [systemMatrix_def, coeffA_def, coeffC_def]
  have h4 : (systemMatrix P 0) ^ 4 = ((systemMatrix P 0) ^ 2) * ((systemMatrix P 0) ^ 2) := by
    rw [← pow_add]
  rw [h4, hA2]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp

/-- Exact matrix exponential `\mathcal{E}^x` at `s = 0` (`Preprint.tex:329-335`). -/
theorem stateTransition_zero_freq (P : TimoshenkoBeamParams) (x : ℝ) :
    stateTransition P 0 x = staticTransitionMatrix P x := by
  rw [stateTransition_def, exp_eq_tsum ℚ]
  change (∑' n : ℕ, (n !⁻¹ : ℚ) • ((x : ℂ) • systemMatrix P 0) ^ n) =
    staticTransitionMatrix P x
  have hvanish : ∀ n ∉ Finset.range 4,
      (n !⁻¹ : ℚ) • ((x : ℂ) • systemMatrix P 0) ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, smul_systemMatrix_zero_pow_four, zero_mul, smul_zero]
  rw [tsum_eq_sum hvanish]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hA2 : (systemMatrix P 0) ^ 2 =
      (Matrix.of ![![0, 0, 0, 1],
        ![0, coeffB P, -(coeffB P), 0],
        ![0, coeffB P, -(coeffB P), 0],
        ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [systemMatrix_def, coeffA_def, coeffC_def]
  have hA3 : (systemMatrix P 0) ^ 3 =
      (Matrix.of ![![0, coeffB P, -(coeffB P), 0],
        ![0, 0, 0, 0],
        ![0, 0, 0, 0],
        ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hpow : (systemMatrix P 0) ^ 3 = (systemMatrix P 0) ^ 2 * systemMatrix P 0 := by
      rw [← pow_succ]
    rw [hpow, hA2]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [systemMatrix_def, coeffA_def, coeffC_def]
  rw [pow_zero, pow_one, smul_pow, smul_pow, hA2, hA3]
  ext i j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Rat.smul_def,
    Nat.factorial, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [staticTransitionMatrix, systemMatrix_def, coeffA_def, coeffC_def,
      Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- Exact determinant of the boundary matrix `\mathcal{M}(0)` (`Preprint.tex:346`):
`\det(\mathcal{M}(0)) =`
`-\frac{b \ell}{3}(3 K \ell - \varkappa \ell_0(\ell_0 - \ell)(b \ell_0(\ell_0 - \ell) + 3))`. -/
theorem det_boundaryMatrix_zero_freq (P : TimoshenkoBeamParams) :
    (boundaryMatrix P 0).det =
      -(coeffB P * (P.length : ℂ) / 3) *
        (3 * (P.shearStiffness : ℂ) * (P.length : ℂ) -
          (P.springStiffness : ℂ) * (P.shakerPos : ℂ) * ((P.shakerPos : ℂ) - (P.length : ℂ)) *
            (coeffB P * (P.shakerPos : ℂ) * ((P.shakerPos : ℂ) - (P.length : ℂ)) + 3)) := by
  have hEL : stateTransition P 0 P.shakerPos = staticTransitionMatrix P P.shakerPos :=
    stateTransition_zero_freq P P.shakerPos
  have hER : stateTransition P 0 (P.shakerPos - P.length) =
      staticTransitionMatrix P (P.shakerPos - P.length) :=
    stateTransition_zero_freq P (P.shakerPos - P.length)
  let b := coeffB P
  let x₀ : ℂ := P.shakerPos
  let d₀ : ℂ := P.shakerPos - P.length
  let K : ℂ := P.shearStiffness
  let kap : ℂ := P.springStiffness
  let L : ℂ := P.length
  have hd : d₀ = x₀ - L := by simp [d₀, x₀, L]
  let M1 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![x₀ + b * x₀ ^ 3 / 6, -(b * x₀ ^ 3 / 6),
        -(d₀ + b * d₀ ^ 3 / 6), b * d₀ ^ 3 / 6],
      ![b * x₀ ^ 2 / 2, 1 - b * x₀ ^ 2 / 2,
        -(b * d₀ ^ 2 / 2), -(1 - b * d₀ ^ 2 / 2)],
      ![b * x₀, -(b * x₀), -(b * d₀), b * d₀],
      ![K * (1 + b * x₀ ^ 2 / 2) + kap * (x₀ + b * x₀ ^ 3 / 6),
        K * (-(b * x₀ ^ 2 / 2)) + kap * (-(b * x₀ ^ 3 / 6)),
        -(K * (1 + b * d₀ ^ 2 / 2)), -(K * (-(b * d₀ ^ 2 / 2)))]]
  have hmat : boundaryMatrix P 0 = M1 := by
    rw [boundaryMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M1, hEL, hER, staticTransitionMatrix, b, x₀, d₀, K, kap, Fin.isValue,
        cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_sub]
  let M2 : Matrix (Fin 4) (Fin 4) ℂ :=
    M1.updateCol 0 (fun k ↦ M1 k 0 + (1 : ℂ) • M1 k 1)
  have hdet12 : M2.det = M1.det := Matrix.det_updateCol_add_smul_self M1 (by decide) 1
  let M3 : Matrix (Fin 4) (Fin 4) ℂ :=
    M2.updateCol 2 (fun k ↦ M2 k 2 + (1 : ℂ) • M2 k 3)
  have hdet23 : M3.det = M2.det := Matrix.det_updateCol_add_smul_self M2 (by decide) 1
  let M4 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![![x₀, -(b * x₀ ^ 3 / 6), -d₀, b * d₀ ^ 3 / 6],
      ![1, 1 - b * x₀ ^ 2 / 2, -1, -(1 - b * d₀ ^ 2 / 2)],
      ![0, -(b * x₀), 0, b * d₀],
      ![K + kap * x₀,
        K * (-(b * x₀ ^ 2 / 2)) + kap * (-(b * x₀ ^ 3 / 6)),
        -K, -(K * (-(b * d₀ ^ 2 / 2)))]]
  have hM34 : M3 = M4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M3, M2, M1, M4, Fin.isValue, cons_val_zero, cons_val_one,
        cons_val_two, cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  rw [hmat, ← hdet12, ← hdet23, hM34, Matrix.det_succ_row M4 2, Fin.sum_univ_four]
  have hz0 : M4 2 0 = 0 := rfl
  have hz2 : M4 2 2 = 0 := rfl
  rw [hz0, hz2]
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  have hM41 : M4 2 1 = -(b * x₀) := rfl
  have hM43 : M4 2 3 = b * d₀ := rfl
  have hsub1 : (M4.submatrix (Fin.succAbove 2) (Fin.succAbove 1)).det =
      (Matrix.of ![![x₀, -d₀, b * d₀ ^ 3 / 6],
        ![1, -1, -(1 - b * d₀ ^ 2 / 2)],
        ![K + kap * x₀, -K, -(K * (-(b * d₀ ^ 2 / 2)))]] :
        Matrix (Fin 3) (Fin 3) ℂ).det := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsub3 : (M4.submatrix (Fin.succAbove 2) (Fin.succAbove 3)).det =
      (Matrix.of ![![x₀, -(b * x₀ ^ 3 / 6), -d₀],
        ![1, 1 - b * x₀ ^ 2 / 2, -1],
        ![K + kap * x₀, K * (-(b * x₀ ^ 2 / 2)) + kap * (-(b * x₀ ^ 3 / 6)), -K]] :
        Matrix (Fin 3) (Fin 3) ℂ).det := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hM41, hM43, hsub1, hsub3, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hd]
  change (-1 : ℂ) ^ (2 + 1) * -(b * x₀) * _ + (-1 : ℂ) ^ (2 + 3) * (b * (x₀ - L)) * _ =
    -(b * L / 3) * (3 * K * L - kap * x₀ * (x₀ - L) * (b * x₀ * (x₀ - L) + 3))
  ring

/-- Positivity of `\det(\mathcal{M}(0))` for all physical beam-shaker parameters
(`Preprint.tex:345-346`). -/
theorem det_boundaryMatrix_zero_freq_re_pos (P : TimoshenkoBeamParams) :
    0 < ((boundaryMatrix P 0).det).re := by
  let bR : ℝ := -P.shearStiffness / P.bendingStiffness
  have hb : coeffB P = (bR : ℂ) := by
    simp [coeffB_def, bR]
  have hb_neg : bR < 0 := by
    unfold bR
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr P.shearStiffness_pos) P.bendingStiffness_pos
  have hdet_real :
      ((boundaryMatrix P 0).det).re =
        -(bR * P.length / 3) *
          (3 * P.shearStiffness * P.length -
            P.springStiffness * P.shakerPos * (P.shakerPos - P.length) *
              (bR * P.shakerPos * (P.shakerPos - P.length) + 3)) := by
    rw [det_boundaryMatrix_zero_freq, hb]
    norm_cast
  rw [hdet_real]
  have h1 : 0 < -(bR * P.length / 3) := by
    have : bR * P.length < 0 := mul_neg_of_neg_of_pos hb_neg P.length_pos
    linarith
  have hdiff : P.shakerPos - P.length < 0 := sub_neg.mpr P.shakerPos_lt_length
  have hprod_neg : P.shakerPos * (P.shakerPos - P.length) < 0 :=
    mul_neg_of_pos_of_neg P.shakerPos_pos hdiff
  have hbprod_pos : 0 < bR * P.shakerPos * (P.shakerPos - P.length) := by
    have : bR * P.shakerPos < 0 := mul_neg_of_neg_of_pos hb_neg P.shakerPos_pos
    exact mul_pos_of_neg_of_neg this hdiff
  have hterm2 :
      0 < -(P.springStiffness * P.shakerPos * (P.shakerPos - P.length) *
        (bR * P.shakerPos * (P.shakerPos - P.length) + 3)) := by
    have ha : P.springStiffness * P.shakerPos * (P.shakerPos - P.length) < 0 := by
      have : 0 < P.springStiffness * P.shakerPos := mul_pos P.springStiffness_pos P.shakerPos_pos
      exact mul_neg_of_pos_of_neg this hdiff
    have hb3 : 0 < bR * P.shakerPos * (P.shakerPos - P.length) + 3 := by linarith
    have hmul :
        P.springStiffness * P.shakerPos * (P.shakerPos - P.length) *
          (bR * P.shakerPos * (P.shakerPos - P.length) + 3) < 0 :=
      mul_neg_of_neg_of_pos ha hb3
    linarith
  have hterm1 : 0 < 3 * P.shearStiffness * P.length := by
    have hK := P.shearStiffness_pos
    have hl := P.length_pos
    positivity
  exact mul_pos h1 (by linarith)

/-- The static frequency `s = 0` belongs to the regular set `S = {s | \det(\mathcal{M}(s)) ≠ 0}`
(`Preprint.tex:345`). -/
theorem zero_mem_regularFreqSet (P : TimoshenkoBeamParams) :
    (0 : ℂ) ∈ regularFreqSet P := by
  rw [mem_regularFreqSet_iff]
  intro h0
  have hpos := det_boundaryMatrix_zero_freq_re_pos P
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- At `s = 0`, `\mathrm{rank}(\mathcal{M}(0)) = 4` (`Preprint.tex:345`). -/
theorem rank_boundaryMatrix_zero_freq (P : TimoshenkoBeamParams) :
    Matrix.rank (boundaryMatrix P 0) = 4 := by
  have hdet : (boundaryMatrix P 0).det ≠ 0 :=
    (mem_regularFreqSet_iff P 0).mp (zero_mem_regularFreqSet P)
  simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet

end StaticCase

end Papers.arxiv_2607_15802

end
