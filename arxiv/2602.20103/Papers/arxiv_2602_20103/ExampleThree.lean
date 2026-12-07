module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.ExampleThreeData

/-!
# Section 10.3: Example III Second-Order Operators (`calEP`, `calE`, `mdvX`, `mdvS`)

Formalizes the second-order operators $\mathcal{E}_{\mathsf{P}}$, $\mathcal{E}$, `mdvX`, and
$-\sigma\,\mathrm{mdvS}$ of Section 10.3 (`sections/toy_3.tex:116-403`) of Kang & Yang
(`arXiv:2602.20103v3`) under standard Lean axioms (`ExampleThreeProps.lean` continues with
`mdvZ`, Errata 3 & 4 summary theorems, $\sigma$-updating laws, Proposition 7, and
Proposition 9):

1. Explicit closed-form `calEP`, `calE`, and `mdvX` (`exampleThree_calEP`,
   `exampleThree_calE`, `exampleThreeSdp_mdvX`).
2. Explicit closed-form $-\sigma\,\mathrm{mdvS}$ across Case I ($\epsilon = 0$ with
   $|h| \le \sqrt{2}$, and $0 < \epsilon$) and Case II ($\epsilon = 0$ with $\sqrt{2} < |h|$).

Note: 1-based paper subscripts `(1, 2, 3, 4, 5, 6)` correspond to `Fin 6` indices
`(0, 1, 2, 3, 4, 5)`.

## Formalization Notes

1. **Erratum 3** (`sections/toy_3.tex:127,228,384,398,425` and `sections/mdvZ_continuity.tex:38`):
   the `(4, 6)` entry (0-based `(3, 5)`) of $\mathcal{E}_{\mathsf{P}}$, $\mathcal{E}$,
   $-\sigma \mathrm{mdvS}$, and $\mathrm{mdvZ}$ is `0`, not $\pm \frac{2\epsilon}{3\sigma}$.
2. **Erratum 4** (`sections/toy_3.tex:337,394,421` and `sections/mdvZ_continuity.tex:34,53`):
   when `0 < ε`, the `(2, 3)` entry (1-based `(3, 4)`) of $\mathcal{K}^\circ_{\mathsf{D}}$ is
   unconstrained, so projecting $-\mathcal{E}$ yields `√2 / 12` in
   `exampleThreeSdp_neg_sigma_mdvS_case1_pos`, whereas `0` holds only at $\epsilon = 0$.
-/

public section

namespace Papers.arxiv_2602_20103

open Filter Matrix Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 5. Second-order operators, Erratum 3, `mdvX`, `mdvS`,
  `mdvZ` (`sections/toy_3.tex:116-458`) -/

section SecondOrderAnalysis

private lemma exampleThreeH_offZero_sigma {σ h ε : ℝ} (hσ : 0 < σ) :
    let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
    ∀ i j : Fin 6, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) →
      (exampleThreeH h ε).toMatrix i j = 0 := by
  intro d i j hij
  fin_cases i <;> fin_cases j <;> simp_all [d, exampleThreeH_def] <;> linarith

private lemma exampleThreeH_zeroSub {σ h ε : ℝ} (hσ : 0 < σ) :
    let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
    principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε) =
      diagSymm (fun a : {m : Fin 6 // d m = 0} ↦
        if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1) := by
  intro d; ext ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : d a = 0 := ha
  have hb' : d b = 0 := hb
  have h5 : -3 * σ ≠ 0 := by linarith
  fin_cases a <;> fin_cases b <;> simp_all [d, exampleThreeH_def]

private lemma sq_sqrt_two_so : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_three_so : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt_two_mul_three_so : √2 * √3 = √6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma exampleThree_d_pos {σ : ℝ} : 0 < (![6, 0, 0, 0, 0, -3 * σ] : Fin 6 → ℝ) 0 := by
  simp

private lemma exampleThree_d_neg {σ : ℝ} (hσ : 0 < σ) :
    (![6, 0, 0, 0, 0, -3 * σ] : Fin 6 → ℝ) 5 < 0 := by
  simp; linarith

private lemma exampleThree_d_zero {σ : ℝ} {i : Fin 6}
    (hi0 : i ≠ 0) (hi5 : i ≠ 5) :
    (![6, 0, 0, 0, 0, -3 * σ] : Fin 6 → ℝ) i = 0 := by
  fin_cases i <;> simp_all

private lemma exampleThree_filter_zero {σ : ℝ} (hσ : 0 < σ) :
    Finset.univ.filter (fun k : Fin 6 ↦ (![6, 0, 0, 0, 0, -3 * σ] : Fin 6 → ℝ) k = 0) =
      {1, 2, 3, 4} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases k <;> simp; linarith

private lemma exampleThree_filter_pos {σ : ℝ} (hσ : 0 < σ) :
    Finset.univ.filter (fun k : Fin 6 ↦ (0 : ℝ) < ![6, 0, 0, 0, 0, -3 * σ] k) = {0} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases k <;> simp; linarith

private lemma exampleThree_filter_neg {σ : ℝ} (hσ : 0 < σ) :
    Finset.univ.filter (fun k : Fin 6 ↦ ![6, 0, 0, 0, 0, -3 * σ] k < 0) = {5} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases k <;> simp; linarith

private lemma exampleThree_calEP_zero_zero_eq {σ h ε : ℝ} (hσ : 0 < σ) {i j : Fin 6}
    (hi0 : i ≠ 0) (hi5 : i ≠ 5) (hj0 : j ≠ 0) (hj5 : j ≠ 5) :
    (calEP (diagSymm ![6, 0, 0, 0, 0, -3 * σ]) (exampleThreeH h ε)).toMatrix i j =
      -(2 / (3 * σ)) := by
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  have hi : d i = 0 := exampleThree_d_zero hi0 hi5
  have hj : d j = 0 := exampleThree_d_zero hj0 hj5
  rw [toMatrix_calEP_diag_zero_zero d _ hi hj, exampleThree_filter_neg hσ, Finset.sum_singleton]
  have h5i : (exampleThreeH h ε).toMatrix i 5 = 1 := by
    fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi5 | simp [exampleThreeH_def]
  have h5j : (exampleThreeH h ε).toMatrix 5 j = 1 := by
    fin_cases j <;> first | exact absurd rfl hj0 | exact absurd rfl hj5 | simp [exampleThreeH_def]
  rw [h5i, h5j]
  have hd5 : d 5 = -3 * σ := by simp [d]
  rw [hd5]
  ring

private lemma exampleThree_calE_zero_zero_eq {σ h ε : ℝ} (hσ : 0 < σ) {i j : Fin 6}
    (hi0 : i ≠ 0) (hi5 : i ≠ 5) (hj0 : j ≠ 0) (hj5 : j ≠ 5) :
    (calE (diagSymm ![6, 0, 0, 0, 0, -3 * σ]) (exampleThreeH h ε)).toMatrix i j =
      (1 / 3 : ℝ) * (exampleThreeH h ε).toMatrix i 0 * (exampleThreeH h ε).toMatrix 0 j := by
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  have hi : d i = 0 := exampleThree_d_zero hi0 hi5
  have hj : d j = 0 := exampleThree_d_zero hj0 hj5
  rw [toMatrix_calE_diag_zero_zero d _ hi hj, exampleThree_filter_pos hσ, Finset.sum_singleton]
  have hd0 : d 0 = 6 := by simp [d]
  rw [hd0]
  ring

private lemma sum_subtype_diag_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (g : α → ℝ) (k : α) :
    (∑ b : α, f b * (diagSymm g).toMatrix b k) = f k * g k := by
  rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

private lemma sum_subtype_diag_eq'' {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → ℝ) (f : α → ℝ) (k : α) :
    (∑ b : α, (diagSymm g).toMatrix k b * f b) = g k * f k := by
  rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

private lemma symm6_eq_of_entries (A B : SymmFrobenius (Fin 6))
    (h00 : A.toMatrix 0 0 = B.toMatrix 0 0) (h01 : A.toMatrix 0 1 = B.toMatrix 0 1)
    (h02 : A.toMatrix 0 2 = B.toMatrix 0 2) (h03 : A.toMatrix 0 3 = B.toMatrix 0 3)
    (h04 : A.toMatrix 0 4 = B.toMatrix 0 4) (h05 : A.toMatrix 0 5 = B.toMatrix 0 5)
    (h11 : A.toMatrix 1 1 = B.toMatrix 1 1) (h12 : A.toMatrix 1 2 = B.toMatrix 1 2)
    (h13 : A.toMatrix 1 3 = B.toMatrix 1 3) (h14 : A.toMatrix 1 4 = B.toMatrix 1 4)
    (h15 : A.toMatrix 1 5 = B.toMatrix 1 5)
    (h22 : A.toMatrix 2 2 = B.toMatrix 2 2) (h23 : A.toMatrix 2 3 = B.toMatrix 2 3)
    (h24 : A.toMatrix 2 4 = B.toMatrix 2 4) (h25 : A.toMatrix 2 5 = B.toMatrix 2 5)
    (h33 : A.toMatrix 3 3 = B.toMatrix 3 3) (h34 : A.toMatrix 3 4 = B.toMatrix 3 4)
    (h35 : A.toMatrix 3 5 = B.toMatrix 3 5)
    (h44 : A.toMatrix 4 4 = B.toMatrix 4 4) (h45 : A.toMatrix 4 5 = B.toMatrix 4 5)
    (h55 : A.toMatrix 5 5 = B.toMatrix 5 5) : A = B := by
  ext i j
  have h10 : A.toMatrix 1 0 = B.toMatrix 1 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h01]
  have h20 : A.toMatrix 2 0 = B.toMatrix 2 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h02]
  have h30 : A.toMatrix 3 0 = B.toMatrix 3 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h03]
  have h40 : A.toMatrix 4 0 = B.toMatrix 4 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h04]
  have h50 : A.toMatrix 5 0 = B.toMatrix 5 0 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h05]
  have h21 : A.toMatrix 2 1 = B.toMatrix 2 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h12]
  have h31 : A.toMatrix 3 1 = B.toMatrix 3 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h13]
  have h41 : A.toMatrix 4 1 = B.toMatrix 4 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h14]
  have h51 : A.toMatrix 5 1 = B.toMatrix 5 1 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h15]
  have h32 : A.toMatrix 3 2 = B.toMatrix 3 2 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h23]
  have h42 : A.toMatrix 4 2 = B.toMatrix 4 2 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h24]
  have h52 : A.toMatrix 5 2 = B.toMatrix 5 2 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h25]
  have h43 : A.toMatrix 4 3 = B.toMatrix 4 3 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h34]
  have h53 : A.toMatrix 5 3 = B.toMatrix 5 3 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h35]
  have h54 : A.toMatrix 5 4 = B.toMatrix 5 4 := by
    rw [A.toMatrix_apply_comm, B.toMatrix_apply_comm, h45]
  fin_cases i <;> fin_cases j <;>
    first
    | exact h00 | exact h01 | exact h02 | exact h03 | exact h04 | exact h05
    | exact h10 | exact h11 | exact h12 | exact h13 | exact h14 | exact h15
    | exact h20 | exact h21 | exact h22 | exact h23 | exact h24 | exact h25
    | exact h30 | exact h31 | exact h32 | exact h33 | exact h34 | exact h35
    | exact h40 | exact h41 | exact h42 | exact h43 | exact h44 | exact h45
    | exact h50 | exact h51 | exact h52 | exact h53 | exact h54 | exact h55

private lemma symm6_eq_of_upper (M : SymmFrobenius (Fin 6))
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ)
    (h00 : M.toMatrix 0 0 = a₀₀) (h01 : M.toMatrix 0 1 = a₀₁) (h02 : M.toMatrix 0 2 = a₀₂)
    (h03 : M.toMatrix 0 3 = a₀₃) (h04 : M.toMatrix 0 4 = a₀₄) (h05 : M.toMatrix 0 5 = a₀₅)
    (h11 : M.toMatrix 1 1 = a₁₁) (h12 : M.toMatrix 1 2 = a₁₂) (h13 : M.toMatrix 1 3 = a₁₃)
    (h14 : M.toMatrix 1 4 = a₁₄) (h15 : M.toMatrix 1 5 = a₁₅)
    (h22 : M.toMatrix 2 2 = a₂₂) (h23 : M.toMatrix 2 3 = a₂₃) (h24 : M.toMatrix 2 4 = a₂₄)
    (h25 : M.toMatrix 2 5 = a₂₅)
    (h33 : M.toMatrix 3 3 = a₃₃) (h34 : M.toMatrix 3 4 = a₃₄) (h35 : M.toMatrix 3 5 = a₃₅)
    (h44 : M.toMatrix 4 4 = a₄₄) (h45 : M.toMatrix 4 5 = a₄₅)
    (h55 : M.toMatrix 5 5 = a₅₅) :
    M = symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
              a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ :=
  symm6_eq_of_entries M _
    (h00.trans (symm6_00 ..).symm) (h01.trans (symm6_01 ..).symm)
    (h02.trans (symm6_02 ..).symm) (h03.trans (symm6_03 ..).symm)
    (h04.trans (symm6_04 ..).symm) (h05.trans (symm6_05 ..).symm)
    (h11.trans (symm6_11 ..).symm) (h12.trans (symm6_12 ..).symm)
    (h13.trans (symm6_13 ..).symm) (h14.trans (symm6_14 ..).symm)
    (h15.trans (symm6_15 ..).symm)
    (h22.trans (symm6_22 ..).symm) (h23.trans (symm6_23 ..).symm)
    (h24.trans (symm6_24 ..).symm) (h25.trans (symm6_25 ..).symm)
    (h33.trans (symm6_33 ..).symm) (h34.trans (symm6_34 ..).symm)
    (h35.trans (symm6_35 ..).symm)
    (h44.trans (symm6_44 ..).symm) (h45.trans (symm6_45 ..).symm)
    (h55.trans (symm6_55 ..).symm)

private lemma symm6_neg_local
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ : ℝ) :
    -symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
           a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ =
      symm6 (-a₀₀) (-a₀₁) (-a₀₂) (-a₀₃) (-a₀₄) (-a₀₅)
            (-a₁₁) (-a₁₂) (-a₁₃) (-a₁₄) (-a₁₅)
            (-a₂₂) (-a₂₃) (-a₂₄) (-a₂₅)
            (-a₃₃) (-a₃₄) (-a₃₅)
            (-a₄₄) (-a₄₅)
            (-a₅₅) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma symm6_sub_local
    (a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
     a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅
     b₀₀ b₀₁ b₀₂ b₀₃ b₀₄ b₀₅ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅
     b₂₂ b₂₃ b₂₄ b₂₅ b₃₃ b₃₄ b₃₅ b₄₄ b₄₅ b₅₅ : ℝ) :
    symm6 a₀₀ a₀₁ a₀₂ a₀₃ a₀₄ a₀₅ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅
          a₂₂ a₂₃ a₂₄ a₂₅ a₃₃ a₃₄ a₃₅ a₄₄ a₄₅ a₅₅ -
      symm6 b₀₀ b₀₁ b₀₂ b₀₃ b₀₄ b₀₅ b₁₁ b₁₂ b₁₃ b₁₄ b₁₅
            b₂₂ b₂₃ b₂₄ b₂₅ b₃₃ b₃₄ b₃₅ b₄₄ b₄₅ b₅₅ =
      symm6 (a₀₀ - b₀₀) (a₀₁ - b₀₁) (a₀₂ - b₀₂) (a₀₃ - b₀₃) (a₀₄ - b₀₄) (a₀₅ - b₀₅)
            (a₁₁ - b₁₁) (a₁₂ - b₁₂) (a₁₃ - b₁₃) (a₁₄ - b₁₄) (a₁₅ - b₁₅)
            (a₂₂ - b₂₂) (a₂₃ - b₂₃) (a₂₄ - b₂₄) (a₂₅ - b₂₅)
            (a₃₃ - b₃₃) (a₃₄ - b₃₄) (a₃₅ - b₃₅)
            (a₄₄ - b₄₄) (a₄₅ - b₄₅)
            (a₅₅ - b₅₅) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit formula for $\mathcal{E}_{\mathsf{P}}(\bar{Z}(\sigma); \bar{H}(h, \epsilon))$
(`sections/toy_3.tex:120-129`). Note the `(3, 5)` entry is `0` (Erratum 3). -/
theorem exampleThree_calEP {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    calEP (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 0 0 0 (ε / 3) (h / 3) (-(4 * h - √2 + 4) / (6 * (σ + 2)))
            (-(2 / (3 * σ))) (-(2 / (3 * σ))) (-(2 / (3 * σ))) (-(2 / (3 * σ))) (-(2 / (3 * σ)))
            (-(2 / (3 * σ))) (-(2 / (3 * σ))) (-(2 / (3 * σ))) 0
            (-(2 / (3 * σ))) (-(2 / (3 * σ))) 0
            (-(2 / (3 * σ))) 0
            0 := by
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  have h14 := exampleThreeH_offZero_sigma (h := h) (ε := ε) hσ
  have hsub := exampleThreeH_zeroSub (h := h) (ε := ε) hσ
  have hd0 : 0 < d 0 := exampleThree_d_pos
  have hd1 : d 1 = 0 := by simp [d]
  have hd2 : d 2 = 0 := by simp [d]
  have hd3 : d 3 = 0 := by simp [d]
  have hd4 : d 4 = 0 := by simp [d]
  have hd5 : d 5 < 0 := exampleThree_d_neg hσ
  have hd0_eq : d 0 = 6 := by simp [d]
  have hd5_eq : d 5 = -3 * σ := by simp [d]
  have hnegPart : (principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε)).negPart =
      diagSymm (fun a : {m : Fin 6 // d m = 0} ↦
        if a.1 = 3 then -ε else if a.1 = 4 then -1 else 0) := by
    rw [hsub, negPart_diagSymm]; congr 1; ext ⟨a, ha⟩
    have ha' : d a = 0 := ha
    fin_cases a <;> simp_all [d, neg_nonpos.mpr hε]
  have hnegPosPart : (-principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε)).negPart =
      diagSymm (fun a : {m : Fin 6 // d m = 0} ↦ if a.1 = 1 then -1 else 0) := by
    have hneg_sub : -principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε) =
        diagSymm (fun a : {m : Fin 6 // d m = 0} ↦
          -(if a.1 = 1 then (1 : ℝ) else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1)) := by
      rw [hsub]
      ext ⟨a, ha⟩ ⟨b, hb⟩
      by_cases hab : (⟨a, ha⟩ : {m : Fin 6 // d m = 0}) = ⟨b, hb⟩
      · cases hab; simp
      · simp [hab]
    rw [hneg_sub, negPart_diagSymm]; congr 1; ext ⟨a, ha⟩
    have ha' : d a = 0 := ha
    fin_cases a <;> simp_all [d]
  rw [exampleThreeZbar_def]
  change calEP (diagSymm d) (exampleThreeH h ε) = _
  refine symm6_eq_of_upper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (toMatrix_calEP_diag_pos_pos d h14 hd0 hd0)
    (by rw [toMatrix_calEP_diag_pos_zero d h14 hd0 hd1, hnegPart, sum_subtype_diag_eq]; simp)
    (by rw [toMatrix_calEP_diag_pos_zero d h14 hd0 hd2, hnegPart, sum_subtype_diag_eq]; simp)
    (by rw [toMatrix_calEP_diag_pos_zero d h14 hd0 hd3, hnegPart, sum_subtype_diag_eq]
        simp [hd0_eq, exampleThreeH_def]; ring)
    (by rw [toMatrix_calEP_diag_pos_zero d h14 hd0 hd4, hnegPart, sum_subtype_diag_eq]
        simp [hd0_eq, exampleThreeH_def]; ring)
    (by rw [toMatrix_calEP_diag_pos_neg d h14 hd0 hd5, exampleThree_filter_zero hσ]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hd0_eq, hd5_eq,
          exampleThreeH_def, symm6_01, symm6_15, symm6_02, symm6_25, symm6_03, symm6_35,
          symm6_04, symm6_45]
        have hne1 : (-3 * σ - 6 : ℝ) ≠ 0 := by linarith
        have hpos : σ + 2 ≠ 0 := by linarith
        have hinv : (-3 * σ - 6 : ℝ)⁻¹ = -(3 * (σ + 2))⁻¹ := by
          rw [← inv_neg]; congr 1; ring
        simp only [one_div]
        rw [hinv, ← sub_eq_zero]; field_simp; ring)
    (exampleThree_calEP_zero_zero_eq hσ (i := 1) (j := 1)
      (by decide) (by decide) (by decide) (by decide))
    (exampleThree_calEP_zero_zero_eq hσ (i := 1) (j := 2)
      (by decide) (by decide) (by decide) (by decide))
    (exampleThree_calEP_zero_zero_eq hσ (i := 1) (j := 3)
      (by decide) (by decide) (by decide) (by decide))
    (exampleThree_calEP_zero_zero_eq hσ (i := 1) (j := 4)
      (by decide) (by decide) (by decide) (by decide))
    (by rw [toMatrix_calEP_diag_zero_neg d h14 hd1 hd5, hnegPosPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then -1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨1, hd1⟩]
        simp [hd5_eq, exampleThreeH_def]; ring)
    (exampleThree_calEP_zero_zero_eq hσ (i := 2) (j := 2)
      (by decide) (by decide) (by decide) (by decide))
    (exampleThree_calEP_zero_zero_eq hσ (i := 2) (j := 3)
      (by decide) (by decide) (by decide) (by decide))
    (exampleThree_calEP_zero_zero_eq hσ (i := 2) (j := 4)
      (by decide) (by decide) (by decide) (by decide))
    (by rw [toMatrix_calEP_diag_zero_neg d h14 hd2 hd5, hnegPosPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then -1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨2, hd2⟩]
        simp)
    (exampleThree_calEP_zero_zero_eq hσ (i := 3) (j := 3)
      (by decide) (by decide) (by decide) (by decide))
    (exampleThree_calEP_zero_zero_eq hσ (i := 3) (j := 4)
      (by decide) (by decide) (by decide) (by decide))
    (by rw [toMatrix_calEP_diag_zero_neg d h14 hd3 hd5, hnegPosPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then -1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨3, hd3⟩]
        simp)
    (exampleThree_calEP_zero_zero_eq hσ (i := 4) (j := 4)
      (by decide) (by decide) (by decide) (by decide))
    (by rw [toMatrix_calEP_diag_zero_neg d h14 hd4 hd5, hnegPosPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then -1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨4, hd4⟩]
        simp)
    (toMatrix_calEP_diag_neg_neg d h14 hd5 hd5)

/-- Explicit formula for $\mathcal{E}(\bar{Z}(\sigma); \bar{H}(h, \epsilon))$
(`sections/toy_3.tex:221-230`). Note the `(3, 5)` entry is `0` (Erratum 3). -/
theorem exampleThree_calE {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    calE (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 0 0 0 (-(ε / 3)) (-(h / 3)) ((4 * h - √2 + 4) / (6 * (σ + 2)))
            0 0 0 0 (2 / (3 * σ))
            (1 / 24) (-(√2 / 12)) (-(√2 * h / 12)) 0
            (1 / 3) (h / 3) 0
            (h ^ 2 / 3) 0
            0 := by
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  have hs2 : √2 ^ 2 = 2 := sq_sqrt_two_so
  have h14 := exampleThreeH_offZero_sigma (h := h) (ε := ε) hσ
  have hsub := exampleThreeH_zeroSub (h := h) (ε := ε) hσ
  have hd0 : 0 < d 0 := exampleThree_d_pos
  have hd1 : d 1 = 0 := by simp [d]
  have hd2 : d 2 = 0 := by simp [d]
  have hd3 : d 3 = 0 := by simp [d]
  have hd4 : d 4 = 0 := by simp [d]
  have hd5 : d 5 < 0 := exampleThree_d_neg hσ
  have hd0_eq : d 0 = 6 := by simp [d]
  have hd5_eq : d 5 = -3 * σ := by simp [d]
  have hposPart : (principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε)).posPart =
      diagSymm (fun a : {m : Fin 6 // d m = 0} ↦ if a.1 = 1 then 1 else 0) := by
    rw [hsub, posPart_diagSymm]; congr 1; ext ⟨a, ha⟩
    have ha' : d a = 0 := ha
    fin_cases a <;> simp_all [d, neg_nonpos.mpr hε]
  have hnegPosPart : (-principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε)).posPart =
      diagSymm (fun a : {m : Fin 6 // d m = 0} ↦
        if a.1 = 3 then ε else if a.1 = 4 then 1 else 0) := by
    have hneg_sub : -principalSubmatrix (fun m ↦ d m = 0) (exampleThreeH h ε) =
        diagSymm (fun a : {m : Fin 6 // d m = 0} ↦
          -(if a.1 = 1 then (1 : ℝ) else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1)) := by
      rw [hsub]
      ext ⟨a, ha⟩ ⟨b, hb⟩
      by_cases hab : (⟨a, ha⟩ : {m : Fin 6 // d m = 0}) = ⟨b, hb⟩
      · cases hab; simp
      · simp [hab]
    rw [hneg_sub, posPart_diagSymm]; congr 1; ext ⟨a, ha⟩
    have ha' : d a = 0 := ha
    fin_cases a <;> simp_all [d]
  rw [exampleThreeZbar_def]
  change calE (diagSymm d) (exampleThreeH h ε) = _
  refine symm6_eq_of_upper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (toMatrix_calE_diag_pos_pos d h14 hd0 hd0)
    (by rw [toMatrix_calE_diag_pos_zero d h14 hd0 hd1, hnegPosPart, sum_subtype_diag_eq]; simp)
    (by rw [toMatrix_calE_diag_pos_zero d h14 hd0 hd2, hnegPosPart, sum_subtype_diag_eq]; simp)
    (by rw [toMatrix_calE_diag_pos_zero d h14 hd0 hd3, hnegPosPart, sum_subtype_diag_eq]
        simp [hd0_eq, exampleThreeH_def]; ring)
    (by rw [toMatrix_calE_diag_pos_zero d h14 hd0 hd4, hnegPosPart, sum_subtype_diag_eq]
        simp [hd0_eq, exampleThreeH_def]; ring)
    (by rw [toMatrix_calE_diag_pos_neg d h14 hd0 hd5, exampleThree_filter_zero hσ]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hd0_eq, hd5_eq,
          exampleThreeH_def, symm6_01, symm6_15, symm6_02, symm6_25, symm6_03, symm6_35,
          symm6_04, symm6_45]
        have hinv : (6 - -3 * σ : ℝ)⁻¹ = (3 * (σ + 2))⁻¹ := by
          congr 1; ring
        have hpos : σ + 2 ≠ 0 := by linarith
        simp only [one_div]
        rw [hinv, ← sub_eq_zero]; field_simp; ring)
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 1) (j := 1)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def])
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 1) (j := 2)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def])
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 1) (j := 3)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def])
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 1) (j := 4)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def])
    (by rw [toMatrix_calE_diag_zero_neg d h14 hd1 hd5, hposPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then 1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨1, hd1⟩]
        simp [hd5_eq, exampleThreeH_def])
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 2) (j := 2)
          (by decide) (by decide) (by decide) (by decide)]
        simp only [exampleThreeH_def, symm6_20, symm6_02]
        rw [show (1 / 3 : ℝ) * -(√2 / 4) * -(√2 / 4) = √2 ^ 2 / 48 by ring, hs2]; norm_num)
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 2) (j := 3)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def]; ring)
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 2) (j := 4)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def]; ring)
    (by rw [toMatrix_calE_diag_zero_neg d h14 hd2 hd5, hposPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then 1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨2, hd2⟩]
        simp)
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 3) (j := 3)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def])
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 3) (j := 4)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def]; ring)
    (by rw [toMatrix_calE_diag_zero_neg d h14 hd3 hd5, hposPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then 1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨3, hd3⟩]
        simp)
    (by rw [exampleThree_calE_zero_zero_eq hσ (i := 4) (j := 4)
          (by decide) (by decide) (by decide) (by decide)]
        simp [exampleThreeH_def]; ring)
    (by rw [toMatrix_calE_diag_zero_neg d h14 hd4 hd5, hposPart]
        erw [sum_subtype_diag_eq'' (fun a ↦ if a.1 = 1 then 1 else 0)
          (fun k : {m : Fin 6 // d m = 0} ↦ (exampleThreeH h ε).toMatrix k.1 5) ⟨4, hd4⟩]
        simp)
    (toMatrix_calE_diag_neg_neg d h14 hd5 hd5)

private lemma exampleThree_aligned_H00 {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
    let e0 : {i : Fin 6 // d i = 0} → ℝ := fun a ↦
      if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1
    (∀ a b : {i : Fin 6 // d i = 0}, (a.1 ≤ 2) ≠ (b.1 ≤ 2) → (1 : orthogonalGroup _ ℝ).1 a b = 0) ∧
      principalSubmatrix (fun i ↦ d i = 0) (exampleThreeH h ε) =
        conjOrth (1 : orthogonalGroup _ ℝ) (diagSymm e0) ∧
      (∀ a : {i : Fin 6 // d i = 0}, a.1 ≤ 2 → 0 ≤ e0 a) ∧
      (∀ a : {i : Fin 6 // d i = 0}, ¬ (a.1 ≤ 2) → e0 a ≤ 0) := by
  intro d e0
  have h5 : -3 * σ ≠ 0 := by linarith
  refine ⟨fun a b hab ↦ ?_, ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · have hne : a ≠ b := fun h ↦ hab (by rw [h])
    simp [hne]
  · rw [conjOrth_one]; exact exampleThreeH_zeroSub hσ
  · obtain ⟨a1, ha1⟩ := a
    have ha' : d a1 = 0 := ha1
    fin_cases a1 <;> simp_all [d, e0]
  · obtain ⟨a1, ha1⟩ := a
    have ha' : d a1 = 0 := ha1
    fin_cases a1 <;> simp_all [d, e0]

/-- Explicit formula for $\mathrm{mdvX}[\bar{Z}(\sigma); \bar{H}(h, \epsilon)]$
(`sections/toy_3.tex:198-216`). -/
theorem exampleThreeSdp_mdvX {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) :
    exampleThreeSdp.mdvX (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 (-(4 / (9 * σ))) (-(2 * √2 / (9 * σ))) 0 (-(ε / 3)) (-(h / 3)) 0
            (2 / (9 * σ)) (4 / (9 * σ)) 0 0 0
            (2 / (9 * σ)) 0 0 0
            0 0 0
            0 0
            0 := by
  have hs2 : √2 ^ 2 = 2 := sq_sqrt_two_so
  have hs3 : √3 ^ 2 = 3 := sq_sqrt_three_so
  have hAlign := exampleThreeSdp_isAlignedDiag hσ
  obtain ⟨hQ0, hH00, he0P, he0D⟩ := exampleThree_aligned_H00 (h := h) (ε := ε) hσ hε
  rw [exampleThreeSdp.mdvX_eq_proj_coneKPX hAlign hQ0 hH00 he0P he0D]
  symm
  rw [ProperCone.eq_proj_iff_inner_le_zero]
  let targetX : SymmFrobenius (Fin 6) :=
    symm6 (-(4 / (9 * σ))) (-(2 * √2 / (9 * σ))) 0 (-(ε / 3)) (-(h / 3)) 0
          (2 / (9 * σ)) (4 / (9 * σ)) 0 0 0
          (2 / (9 * σ)) 0 0 0
          0 0 0
          0 0
          0
  let yStar : EuclideanSpace ℝ (Fin 15) := WithLp.toLp 2
    ![4 / (9 * σ), 2 * √3 / (9 * σ), 0, 2 / (9 * σ), 4 / (9 * σ),
      2 / (3 * σ), 2 / (3 * σ), 2 / (3 * σ),
      2 / (3 * σ), 2 / (3 * σ), 0,
      2 / (3 * σ), 0, 0, (4 * h - √2 + 4) / (6 * (σ + 2))]
  have hy0 : yStar.ofLp 0 = 4 / (9 * σ) := rfl
  have hy1 : yStar.ofLp 1 = 2 * √3 / (9 * σ) := rfl
  have hy2 : yStar.ofLp 2 = 0 := rfl
  have hy3 : yStar.ofLp 3 = 2 / (9 * σ) := rfl
  have hy4 : yStar.ofLp 4 = 4 / (9 * σ) := rfl
  have hy5 : yStar.ofLp 5 = 2 / (3 * σ) := rfl
  have hy6 : yStar.ofLp 6 = 2 / (3 * σ) := rfl
  have hy7 : yStar.ofLp 7 = 2 / (3 * σ) := rfl
  have hy8 : yStar.ofLp 8 = 2 / (3 * σ) := rfl
  have hy9 : yStar.ofLp 9 = 2 / (3 * σ) := rfl
  have hy10 : yStar.ofLp 10 = 0 := rfl
  have hy11 : yStar.ofLp 11 = 2 / (3 * σ) := rfl
  have hy12 : yStar.ofLp 12 = 0 := rfl
  have hy13 : yStar.ofLp 13 = 0 := rfl
  have hy14 : yStar.ofLp 14 = (4 * h - √2 + 4) / (6 * (σ + 2)) := rfl
  have hRes : -calEP (exampleThreeZbar σ) (exampleThreeH h ε) - targetX =
      exampleThreeSdp.A.adjoint yStar := by
    rw [exampleThree_calEP hσ hε, exampleThreeSdp_adjoint_apply,
      hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14,
      symm6_neg_local]
    dsimp only [targetX]
    rw [symm6_sub_local]
    have hnz3 : √3 ≠ 0 := by positivity
    refine symm6_eq_of_entries _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ <;>
      (simp only [symm6_00, symm6_01, symm6_02, symm6_03, symm6_04, symm6_05, symm6_11, symm6_12,
        symm6_13, symm6_14, symm6_15, symm6_22, symm6_23, symm6_24, symm6_25, symm6_33, symm6_34,
        symm6_35, symm6_44, symm6_45, symm6_55]
       field_simp; ring)
  let e0 : {i : Fin 6 // (![6, 0, 0, 0, 0, -3 * σ] : Fin 6 → ℝ) i = 0} → ℝ := fun a ↦
    if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1
  have horth : ∀ W ∈ exampleThreeSdp.coneKPX (fun i : Fin 6 ↦ i ≤ 2) ![6, 0, 0, 0, 0, -3 * σ]
      1 e0, inner ℝ (-calEP (exampleThreeZbar σ) (exampleThreeH h ε) - targetX) W = 0 := by
    intro W hW
    have hAW : exampleThreeSdp.A W = 0 :=
      (exampleThreeSdp.projA_eq_zero_iff W).mp (exampleThreeSdp.projA_eq_zero_of_mem_coneKPX hW)
    rw [hRes, LinearMap.adjoint_inner_left, hAW, inner_zero_right]
  have hmem : targetX ∈ exampleThreeSdp.coneKPX (fun i : Fin 6 ↦ i ≤ 2) ![6, 0, 0, 0, 0, -3 * σ]
      1 e0 := by
    have h236 : √2 * √3 = √6 := sqrt_two_mul_three_so
    have hnz2 : √2 ≠ 0 := by positivity
    have hnz3 : √3 ≠ 0 := by positivity
    have h5 : -3 * σ ≠ 0 := by linarith
    rw [exampleThreeSdp.mem_coneKPX_iff, exampleThreeSdp.projA_eq_zero_iff]
    refine ⟨?_, fun i j hij ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · apply fin15_lp_ext; intro k
      rw [exampleThreeSdp_A_apply_eq]
      fin_cases k
      · change inner ℝ (exampleThreeA 0) targetX = 0
        rw [exampleThreeA_zero_symm6, inner_symm6]; simp [targetX]; ring
      · change inner ℝ (exampleThreeA 1) targetX = 0
        rw [exampleThreeA_one_symm6, inner_symm6]
        simp only [targetX, symm6_00, symm6_01, symm6_02, symm6_03, symm6_04, symm6_05,
          symm6_11, symm6_12, symm6_13, symm6_14, symm6_15, symm6_22, symm6_23, symm6_24,
          symm6_25, symm6_33, symm6_34, symm6_35, symm6_44, symm6_45, symm6_55]
        field_simp [hnz2, hnz3]; rw [hs2]; ring
      · change inner ℝ (exampleThreeA 2) targetX = 0
        rw [exampleThreeA_two_symm6, inner_symm6]
        simp only [targetX, symm6_00, symm6_01, symm6_02, symm6_03, symm6_04, symm6_05,
          symm6_11, symm6_12, symm6_13, symm6_14, symm6_15, symm6_22, symm6_23, symm6_24,
          symm6_25, symm6_33, symm6_34, symm6_35, symm6_44, symm6_45, symm6_55]
        rw [← h236]; field_simp [hnz2, hnz3]; ring
      · change inner ℝ (exampleThreeA 3) targetX = 0
        rw [exampleThreeA_three_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 4) targetX = 0
        rw [exampleThreeA_four_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 5) targetX = 0
        rw [exampleThreeA_five_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 6) targetX = 0
        rw [exampleThreeA_six_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 7) targetX = 0
        rw [exampleThreeA_seven_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 8) targetX = 0
        rw [exampleThreeA_eight_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 9) targetX = 0
        rw [exampleThreeA_nine_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 10) targetX = 0
        rw [exampleThreeA_ten_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 11) targetX = 0
        rw [exampleThreeA_eleven_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 12) targetX = 0
        rw [exampleThreeA_twelve_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 13) targetX = 0
        rw [exampleThreeA_thirteen_symm6, inner_symm6]; simp [targetX]
      · change inner ℝ (exampleThreeA 14) targetX = 0
        rw [exampleThreeA_fourteen_symm6, inner_symm6]; simp [targetX]
    · have hij5 : i = 5 ∨ j = 5 := by
        rcases hij with hi | hj
        · left; fin_cases i <;> simp at hi <;> first | rfl | linarith
        · right; fin_cases j <;> simp at hj <;> first | rfl | linarith
      rcases hij5 with rfl | rfl
      · fin_cases j <;> simp [targetX]
      · fin_cases i <;> simp [targetX]
    · obtain ⟨a1, ha1⟩ := a
      obtain ⟨b1, hb1⟩ := b
      rw [inv_one, conjOrth_one, toMatrix_principalSubmatrix_apply]
      have ha0 : a1 ≠ 0 := by rintro rfl; simp at ha1
      have ha5 : a1 ≠ 5 := by rintro rfl; simp at ha1; linarith
      have hb0 : b1 ≠ 0 := by rintro rfl; simp at hb1
      have hb5 : b1 ≠ 5 := by rintro rfl; simp at hb1; linarith
      rcases hab with ha | hb | ⟨ha, hb, hab'⟩
      · have ha1_ge : a1 = 3 ∨ a1 = 4 := by
          fin_cases a1
          · exact absurd rfl ha0
          · simp [e0] at ha; linarith
          · simp [e0] at ha
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl ha5
        rcases ha1_ge with rfl | rfl <;> fin_cases b1 <;> first
          | exact absurd rfl hb0 | exact absurd rfl hb5 | simp [targetX]
      · have hb1_ge : b1 = 3 ∨ b1 = 4 := by
          fin_cases b1
          · exact absurd rfl hb0
          · simp [e0] at hb; linarith
          · simp [e0] at hb
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hb5
        rcases hb1_ge with rfl | rfl <;> fin_cases a1 <;> first
          | exact absurd rfl ha0 | exact absurd rfl ha5 | simp [targetX]
      · have hnot : a1 = 3 ∨ a1 = 4 ∨ b1 = 3 ∨ b1 = 4 := by
          rcases hab' with hna | hnb
          · fin_cases a1
            · exact absurd rfl ha0
            · exact absurd (by decide : (1 : Fin 6) ≤ 2) hna
            · exact absurd (by decide : (2 : Fin 6) ≤ 2) hna
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl ha5
          · fin_cases b1
            · exact absurd rfl hb0
            · exact absurd (by decide : (1 : Fin 6) ≤ 2) hnb
            · exact absurd (by decide : (2 : Fin 6) ≤ 2) hnb
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact absurd rfl hb5
        rcases hnot with rfl | rfl | rfl | rfl
        · fin_cases b1 <;> first | exact absurd rfl hb0 | exact absurd rfl hb5 | simp [targetX]
        · fin_cases b1 <;> first | exact absurd rfl hb0 | exact absurd rfl hb5 | simp [targetX]
        · fin_cases a1 <;> first | exact absurd rfl ha0 | exact absurd rfl ha5 | simp [targetX]
        · fin_cases a1 <;> first | exact absurd rfl ha0 | exact absurd rfl ha5 | simp [targetX]
    · rw [inv_one, conjOrth_one, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(principalSubmatrix _ _).isHermitian_toMatrix, fun x ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply,
        Finset.mul_sum]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hi2 : i.1.1 = 2 := by
        obtain ⟨⟨i1, hi1⟩, hi2, hi3⟩ := i
        have hi10 : i1 ≠ 0 := by rintro rfl; simp at hi1
        have hi15 : i1 ≠ 5 := by rintro rfl; simp at hi1; linarith
        have hi3le : i1 ≤ 2 := hi3
        fin_cases i1
        · exact absurd rfl hi10
        · exfalso; simp [e0] at hi2
        · rfl
        · exact absurd hi3le (by decide)
        · exact absurd hi3le (by decide)
        · exact absurd rfl hi15
      have hj2 : j.1.1 = 2 := by
        obtain ⟨⟨j1, hj1⟩, hj2, hj3⟩ := j
        have hj10 : j1 ≠ 0 := by rintro rfl; simp at hj1
        have hj15 : j1 ≠ 5 := by rintro rfl; simp at hj1; linarith
        have hj3le : j1 ≤ 2 := hj3
        fin_cases j1
        · exact absurd rfl hj10
        · exfalso; simp [e0] at hj2
        · rfl
        · exact absurd hj3le (by decide)
        · exact absurd hj3le (by decide)
        · exact absurd rfl hj15
      have hij_eq : j = i := Subtype.ext (Subtype.ext (hj2.trans hi2.symm))
      have h22 : targetX.toMatrix i.1.1 i.1.1 = 2 / (9 * σ) := by
        rw [hi2]; simp [targetX]
      rw [hij_eq, h22]
      nlinarith [mul_self_nonneg (x i), show (0 : ℝ) ≤ 2 / (9 * σ) by positivity]
  refine ⟨hmem, fun W hW ↦ ?_⟩
  rw [inner_sub_right, horth W hW, horth targetX hmem, sub_self]

private lemma targetV_mem_coneKPS_common {σ ε c3 c4 c7 c8 c9 c11 : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hc3 : ε = 0 → c3 ≤ 0) (hc8 : ε = 0 → c8 = 0) :
    let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
    let e0 : {i : Fin 6 // d i = 0} → ℝ := fun a ↦
      if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1
    let targetV : SymmFrobenius (Fin 6) :=
      symm6 0 0 0 0 0 0
            0 0 0 0 c7
            0 c8 c9 0
            c3 c11 0
            (-c3 + c4) 0
            (-c4)
    targetV ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0 := by
  intro d e0 targetV
  have hVP : exampleThreeSdp.projAPerp targetV = 0 := by
    rw [exampleThreeSdp.projAPerp_eq_zero_iff]
    refine ⟨WithLp.toLp 2 ![0, 0, 0, c3, c4, 0, 0, c7, c8, c9, 0, c11, 0, 0, 0], ?_⟩
    rw [exampleThreeSdp_adjoint_apply]
    refine symm6_eq_of_entries _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ <;> simp [targetV]
  rw [exampleThreeSdp.mem_coneKPS_iff]
  refine ⟨hVP, fun i j hij ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · have hi0 : i = 0 ∨ j = 0 := by
      rcases hij with hi | hj
      · left; fin_cases i <;> simp_all [d]; linarith
      · right; fin_cases j <;> simp_all [d]; linarith
    rcases hi0 with rfl | rfl
    · fin_cases j <;> simp [targetV]
    · fin_cases i <;> simp [targetV]
  · obtain ⟨a1, ha1⟩ := a
    obtain ⟨b1, hb1⟩ := b
    rw [inv_one, conjOrth_one, toMatrix_principalSubmatrix_apply]
    have ha0 : a1 ≠ 0 := by rintro rfl; simp [d] at ha1
    have ha5 : a1 ≠ 5 := by rintro rfl; simp [d] at ha1; linarith
    have hb0 : b1 ≠ 0 := by rintro rfl; simp [d] at hb1
    have hb5 : b1 ≠ 5 := by rintro rfl; simp [d] at hb1; linarith
    rcases hab with ha | hb | ⟨ha, hb, hab'⟩
    · have ha1_eq : a1 = 1 := by
        fin_cases a1 <;> simp [e0] at ha
        · exact absurd rfl ha0
        · rfl
        · linarith
        · linarith
        · exact absurd rfl ha5
      subst ha1_eq
      fin_cases b1 <;> first | exact absurd rfl hb0 | exact absurd rfl hb5 | simp [targetV]
    · have hb1_eq : b1 = 1 := by
        fin_cases b1 <;> simp [e0] at hb
        · exact absurd rfl hb0
        · rfl
        · linarith
        · linarith
        · exact absurd rfl hb5
      subst hb1_eq
      fin_cases a1 <;> first | exact absurd rfl ha0 | exact absurd rfl ha5 | simp [targetV]
    · rcases eq_or_lt_of_le hε with rfl | hε_pos
      · have ha1_eq : a1 = 2 ∨ a1 = 3 := by
          fin_cases a1
          · exact absurd rfl ha0
          · simp [e0] at ha
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [e0] at ha
          · exact absurd rfl ha5
        have hb1_eq : b1 = 2 ∨ b1 = 3 := by
          fin_cases b1
          · exact absurd rfl hb0
          · simp [e0] at hb
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp [e0] at hb
          · exact absurd rfl hb5
        rcases ha1_eq with rfl | rfl <;> rcases hb1_eq with rfl | rfl
        · simp [targetV]
        · simp [targetV, hc8 rfl]
        · simp [targetV, hc8 rfl]
        · have h3nle : ¬ ((3 : Fin 6) ≤ 2) := by decide
          exact absurd (hab'.elim id id) h3nle
      · have ha1_eq : a1 = 2 := by
          fin_cases a1
          · exact absurd rfl ha0
          · simp [e0] at ha
          · rfl
          · simp [e0] at ha; linarith
          · simp [e0] at ha
          · exact absurd rfl ha5
        have hb1_eq : b1 = 2 := by
          fin_cases b1
          · exact absurd rfl hb0
          · simp [e0] at hb
          · rfl
          · simp [e0] at hb; linarith
          · simp [e0] at hb
          · exact absurd rfl hb5
        subst ha1_eq; subst hb1_eq; simp [targetV]
  · rw [inv_one, conjOrth_one, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(principalSubmatrix _ _).isHermitian_toMatrix.neg, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply,
      toMatrix_principalSubmatrix_apply, Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    obtain ⟨⟨i1, hi1⟩, hi2, hi3⟩ := i
    have hi10 : i1 ≠ 0 := by rintro rfl; simp [d] at hi1
    have hi15 : i1 ≠ 5 := by rintro rfl; simp [d] at hi1; linarith
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · obtain ⟨⟨j1, hj1⟩, hj2, hj3⟩ := j
      have hj10 : j1 ≠ 0 := by rintro rfl; simp [d] at hj1
      have hj15 : j1 ≠ 5 := by rintro rfl; simp [d] at hj1; linarith
      have hi3' : i1 = 3 := by
        have hi3not : ¬ (i1 ≤ 2) := hi3
        fin_cases i1
        · exact absurd rfl hi10
        · exact absurd (by decide : (1 : Fin 6) ≤ 2) hi3not
        · exact absurd (by decide : (2 : Fin 6) ≤ 2) hi3not
        · rfl
        · exfalso; simp [e0] at hi2
        · exact absurd rfl hi15
      have hj3' : j1 = 3 := by
        have hj3not : ¬ (j1 ≤ 2) := hj3
        fin_cases j1
        · exact absurd rfl hj10
        · exact absurd (by decide : (1 : Fin 6) ≤ 2) hj3not
        · exact absurd (by decide : (2 : Fin 6) ≤ 2) hj3not
        · rfl
        · exfalso; simp [e0] at hj2
        · exact absurd rfl hj15
      subst hi3'; subst hj3'
      simp only [targetV, symm6_33]
      have hneg : 0 ≤ -c3 := neg_nonneg.mpr (hc3 rfl)
      have hsq : 0 ≤ x ⟨⟨3, hi1⟩, hi2, hi3⟩ * x ⟨⟨3, hj1⟩, hj2, hj3⟩ := by
        rw [show (⟨⟨3, hj1⟩, hj2, hj3⟩ : {a : {i : Fin 6 // d i = 0} // e0 a = 0 ∧ ¬ (a.1 ≤ 2)}) =
            ⟨⟨3, hi1⟩, hi2, hi3⟩ from rfl]
        exact mul_self_nonneg _
      nlinarith
    · exfalso
      have hi3not : ¬ (i1 ≤ 2) := hi3
      fin_cases i1
      · exact hi10 rfl
      · exact hi3not (by decide)
      · exact hi3not (by decide)
      · simp [e0] at hi2; linarith
      · simp [e0] at hi2
      · exact hi15 rfl

private lemma coneKPS_orth_entries {σ ε : ℝ}
    (V : SymmFrobenius (Fin 6))
    (hV : V ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) ![6, 0, 0, 0, 0, -3 * σ] 1
      (fun a ↦ if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1)) :
    V.toMatrix 0 0 = 0 ∧ V.toMatrix 0 1 = 0 ∧ V.toMatrix 0 2 = 0 ∧
      V.toMatrix 0 3 = 0 ∧ V.toMatrix 0 4 = 0 ∧ V.toMatrix 0 5 = 0 ∧
      V.toMatrix 1 1 = 0 ∧ V.toMatrix 1 2 = 0 ∧ V.toMatrix 1 3 = 0 ∧ V.toMatrix 1 4 = 0 ∧
      V.toMatrix 2 2 = 0 ∧ V.toMatrix 3 3 + V.toMatrix 4 4 + V.toMatrix 5 5 = 0 ∧
      (ε = 0 → V.toMatrix 2 3 = 0 ∧ V.toMatrix 3 3 ≤ 0) := by
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  let e0 : {i : Fin 6 // d i = 0} → ℝ := fun a ↦
    if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1
  change V ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0 at hV
  obtain ⟨hVP, hVpos, hVz, hVnsd⟩ := (exampleThreeSdp.mem_coneKPS_iff _ _ _ _ V).mp hV
  obtain ⟨y, hy⟩ := (exampleThreeSdp.projAPerp_eq_zero_iff V).mp hVP
  have hd1 : d 1 = 0 := by simp [d]
  have hd2 : d 2 = 0 := by simp [d]
  have hd3 : d 3 = 0 := by simp [d]
  have hd4 : d 4 = 0 := by simp [d]
  have hV00 : V.toMatrix 0 0 = 0 := hVpos 0 0 (Or.inl (by simp [d]))
  have hy0 : y.ofLp 0 = 0 := by
    have h := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 0) hy
    rw [exampleThreeSdp_adjoint_apply, symm6_00] at h
    exact h.trans hV00
  have hVdiag : V.toMatrix 3 3 + V.toMatrix 4 4 + V.toMatrix 5 5 = 0 := by
    have h3 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 3 3) hy
    have h4 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 4 4) hy
    have h5 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 5 5) hy
    rw [exampleThreeSdp_adjoint_apply, symm6_33] at h3
    rw [exampleThreeSdp_adjoint_apply, symm6_44] at h4
    rw [exampleThreeSdp_adjoint_apply, symm6_55] at h5
    rw [hy0, zero_add] at h3
    rw [hy0, zero_sub] at h4 h5
    linarith
  have he2 : e0 ⟨2, hd2⟩ = 0 := by simp [e0]
  have h2le : (2 : Fin 6) ≤ 2 := by decide
  refine ⟨hV00, hVpos 0 1 (Or.inl (by simp [d])), hVpos 0 2 (Or.inl (by simp [d])),
    hVpos 0 3 (Or.inl (by simp [d])), hVpos 0 4 (Or.inl (by simp [d])),
    hVpos 0 5 (Or.inl (by simp [d])),
    by simpa using hVz ⟨1, hd1⟩ ⟨1, hd1⟩ (Or.inl (by simp [e0])),
    by simpa using hVz ⟨1, hd1⟩ ⟨2, hd2⟩ (Or.inl (by simp [e0])),
    by simpa using hVz ⟨1, hd1⟩ ⟨3, hd3⟩ (Or.inl (by simp [e0])),
    by simpa using hVz ⟨1, hd1⟩ ⟨4, hd4⟩ (Or.inl (by simp [e0])),
    by simpa using hVz ⟨2, hd2⟩ ⟨2, hd2⟩ (Or.inr (Or.inr ⟨he2, he2, Or.inl h2le⟩)),
    hVdiag, fun hε0 ↦ ?_⟩
  subst hε0
  have he3 : e0 ⟨3, hd3⟩ = 0 := by simp [e0]
  have h3nle : ¬ ((3 : Fin 6) ≤ 2) := by decide
  have hV23 : V.toMatrix 2 3 = 0 := by
    simpa using hVz ⟨2, hd2⟩ ⟨3, hd3⟩ (Or.inr (Or.inr ⟨he2, he3, Or.inl h2le⟩))
  have hV33_le : V.toMatrix 3 3 ≤ 0 := by
    let idx : {a : {i : Fin 6 // d i = 0} // e0 a = 0 ∧ ¬ (a.1 ≤ 2)} :=
      ⟨⟨3, hd3⟩, he3, h3nle⟩
    have h3neg := Matrix.PosSemidef.diag_nonneg hVnsd (i := idx)
    simp only [Matrix.neg_apply, inv_one, conjOrth_one,
      toMatrix_principalSubmatrix_apply] at h3neg
    linarith
  exact ⟨hV23, hV33_le⟩

private lemma inner_neg_calE_sub_targetV_eq {σ h ε c3 c4 c8 : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hc4 : 2 * c4 = c3 - h ^ 2 / 3)
    (V : SymmFrobenius (Fin 6))
    (h00 : V.toMatrix 0 0 = 0) (h01 : V.toMatrix 0 1 = 0) (h02 : V.toMatrix 0 2 = 0)
    (h03 : V.toMatrix 0 3 = 0) (h04 : V.toMatrix 0 4 = 0) (h05 : V.toMatrix 0 5 = 0)
    (h11 : V.toMatrix 1 1 = 0) (h12 : V.toMatrix 1 2 = 0) (h13 : V.toMatrix 1 3 = 0)
    (h14 : V.toMatrix 1 4 = 0) (h22 : V.toMatrix 2 2 = 0)
    (hdiag : V.toMatrix 3 3 + V.toMatrix 4 4 + V.toMatrix 5 5 = 0)
    (hc8 : c8 = -(√2 / 12) ∨ V.toMatrix 2 3 = 0) :
    inner ℝ (-calE (exampleThreeZbar σ) (exampleThreeH h ε) -
      symm6 0 0 0 0 0 0  0 0 0 0 (-(2 / (3 * σ)))  0 (-c8) (√2 * h / 12) 0
        c3 (-(h / 3)) 0  (-c3 + c4) 0  (-c4)) V =
      (-(1 / 3) - c3 - c4) * V.toMatrix 3 3 := by
  rw [exampleThree_calE hσ hε, symm6_neg_local, symm6_sub_local, inner_symm6]
  simp only [h00, h01, h02, h03, h04, h05, h11, h12, h13, h14, h22]
  have h44 : -(h ^ 2 / 3) - (-c3 + c4) = c4 := by linarith
  rcases hc8 with rfl | h23
  · calc (-0 + -0) * 0 + 2 * (-0 + -0) * 0 + 2 * (-0 + -0) * 0 +
          2 * (-( -(ε / 3)) - 0) * 0 + 2 * (-( -(h / 3)) - 0) * 0 +
          2 * (-((4 * h - √2 + 4) / (6 * (σ + 2))) - 0) * 0 +
          (-0 + -0) * 0 + 2 * (-0 + -0) * 0 + 2 * (-0 + -0) * 0 +
          2 * (-0 + -0) * 0 + 2 * (-(2 / (3 * σ)) + - -(2 / (3 * σ))) * V.toMatrix 1 5 +
          (-(1 / 24) - 0) * 0 +
          2 * (-( -(√2 / 12)) - - -(√2 / 12)) * V.toMatrix 2 3 +
          2 * (-( -(√2 * h / 12)) - √2 * h / 12) * V.toMatrix 2 4 +
          2 * (-0 + -0) * V.toMatrix 2 5 +
          (-(1 / 3) - c3) * V.toMatrix 3 3 +
          2 * (-(h / 3) - -(h / 3)) * V.toMatrix 3 4 +
          2 * (-0 + -0) * V.toMatrix 3 5 +
          (-(h ^ 2 / 3) - (-c3 + c4)) * V.toMatrix 4 4 +
          2 * (-0 + -0) * V.toMatrix 4 5 +
          (-0 - -c4) * V.toMatrix 5 5
        = (-(1 / 3) - c3 - c4) * V.toMatrix 3 3 +
            c4 * (V.toMatrix 3 3 + V.toMatrix 4 4 + V.toMatrix 5 5) +
            ((-(h ^ 2 / 3) - (-c3 + c4)) - c4) * V.toMatrix 4 4 := by ring
      _ = (-(1 / 3) - c3 - c4) * V.toMatrix 3 3 := by rw [hdiag, h44]; ring
  · rw [h23]
    calc (-0 + -0) * 0 + 2 * (-0 + -0) * 0 + 2 * (-0 + -0) * 0 +
          2 * (-( -(ε / 3)) - 0) * 0 + 2 * (-( -(h / 3)) - 0) * 0 +
          2 * (-((4 * h - √2 + 4) / (6 * (σ + 2))) - 0) * 0 +
          (-0 + -0) * 0 + 2 * (-0 + -0) * 0 + 2 * (-0 + -0) * 0 +
          2 * (-0 + -0) * 0 + 2 * (-(2 / (3 * σ)) + - -(2 / (3 * σ))) * V.toMatrix 1 5 +
          (-(1 / 24) - 0) * 0 +
          2 * (-( -(√2 / 12)) - -c8) * 0 +
          2 * (-( -(√2 * h / 12)) - √2 * h / 12) * V.toMatrix 2 4 +
          2 * (-0 + -0) * V.toMatrix 2 5 +
          (-(1 / 3) - c3) * V.toMatrix 3 3 +
          2 * (-(h / 3) - -(h / 3)) * V.toMatrix 3 4 +
          2 * (-0 + -0) * V.toMatrix 3 5 +
          (-(h ^ 2 / 3) - (-c3 + c4)) * V.toMatrix 4 4 +
          2 * (-0 + -0) * V.toMatrix 4 5 +
          (-0 - -c4) * V.toMatrix 5 5
        = (-(1 / 3) - c3 - c4) * V.toMatrix 3 3 +
            c4 * (V.toMatrix 3 3 + V.toMatrix 4 4 + V.toMatrix 5 5) +
            ((-(h ^ 2 / 3) - (-c3 + c4)) - c4) * V.toMatrix 4 4 := by ring
      _ = (-(1 / 3) - c3 - c4) * V.toMatrix 3 3 := by rw [hdiag, h44]; ring

/-- Explicit formula for $-\sigma \mathrm{mdvS}[\bar{Z}(\sigma); \bar{H}(h, 0)]$
in Case I with $\epsilon = 0$ and $|h| \le \sqrt{2}$ (`sections/toy_3.tex:303-323`). -/
theorem exampleThreeSdp_neg_sigma_mdvS_case1_zero {σ h : ℝ} (hσ : 0 < σ) (hh : |h| ≤ √2) :
    -σ • exampleThreeSdp.mdvS σ (exampleThreeZbar σ) (exampleThreeH h 0) =
      symm6 0 0 0 0 0 0
            0 0 0 0 (-(2 / (3 * σ)))
            0 0 (√2 * h / 12) 0
            ((h ^ 2 - 2) / 9) (-(h / 3)) 0
            (-((2 * h ^ 2 - 1) / 9)) 0
            ((h ^ 2 + 1) / 9) := by
  have hAlign := exampleThreeSdp_isAlignedDiag hσ
  obtain ⟨hQ0, hH00, he0P, he0D⟩ := exampleThree_aligned_H00 (h := h) (ε := 0) hσ le_rfl
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  let e0 : {i : Fin 6 // d i = 0} → ℝ := fun a ↦
    if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -(0 : ℝ) else -1
  let targetV : SymmFrobenius (Fin 6) :=
    symm6 0 0 0 0 0 0
          0 0 0 0 (-(2 / (3 * σ)))
          0 0 (√2 * h / 12) 0
          ((h ^ 2 - 2) / 9) (-(h / 3)) 0
          (-((2 * h ^ 2 - 1) / 9)) 0
          ((h ^ 2 + 1) / 9)
  have hsq_le : h ^ 2 ≤ 2 := by
    calc h ^ 2 = |h| ^ 2 := (sq_abs h).symm
      _ ≤ (√2) ^ 2 := by nlinarith [abs_nonneg h, Real.sqrt_nonneg 2]
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hproj : (exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0).proj
      (-calE (exampleThreeZbar σ) (exampleThreeH h 0)) = targetV := by
    symm
    rw [ProperCone.eq_proj_iff_inner_le_zero]
    have hmem : targetV ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0 := by
      convert targetV_mem_coneKPS_common (σ := σ) (ε := 0) (c3 := (h ^ 2 - 2) / 9)
        (c4 := -((h ^ 2 + 1) / 9)) (c7 := -(2 / (3 * σ))) (c8 := 0) (c9 := √2 * h / 12)
        (c11 := -(h / 3)) hσ le_rfl (fun _ ↦ by linarith) (fun _ ↦ rfl) using 2 <;> ring
    have horth : ∀ V ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0,
        inner ℝ (-calE (exampleThreeZbar σ) (exampleThreeH h 0) - targetV) V = 0 := by
      intro V hV
      obtain ⟨h00, h01, h02, h03, h04, h05, h11, h12, h13, h14, h22, hdiag, h0⟩ :=
        coneKPS_orth_entries (ε := 0) V (by simpa [d, e0] using hV)
      have hsub := inner_neg_calE_sub_targetV_eq (σ := σ) (h := h) (ε := 0)
        (c3 := (h ^ 2 - 2) / 9) (c4 := -((h ^ 2 + 1) / 9)) (c8 := 0) hσ le_rfl (by ring) V
        h00 h01 h02 h03 h04 h05 h11 h12 h13 h14 h22 hdiag (Or.inr (h0 rfl).1)
      have hV_eq : symm6 0 0 0 0 0 0  0 0 0 0 (-(2 / (3 * σ)))  0 (-0) (√2 * h / 12) 0
          ((h ^ 2 - 2) / 9) (-(h / 3)) 0  (-((h ^ 2 - 2) / 9) + -((h ^ 2 + 1) / 9)) 0
          (-(-((h ^ 2 + 1) / 9))) = targetV := by
        dsimp only [targetV]; congr 1 <;> ring
      rw [hV_eq] at hsub; rw [hsub]; ring
    refine ⟨hmem, fun V hV ↦ ?_⟩
    rw [inner_sub_right, horth V hV, horth targetV hmem, sub_self]
  rw [exampleThreeSdp.mdvS_eq_smul_proj_coneKPS hAlign hQ0 hH00 he0P he0D, hproj,
    smul_smul, neg_mul_neg, mul_inv_cancel₀ hσ.ne', one_smul]

/-- Explicit formula for $-\sigma \mathrm{mdvS}[\bar{Z}(\sigma); \bar{H}(h, \epsilon)]$
in Case I with `0 < ε` (`sections/toy_3.tex:392-403`). Note the `(2, 3)` entry (1-based `(3, 4)`)
is `√2 / 12` (Erratum 4) and the `(3, 5)` entry is `0` (Erratum 3). -/
theorem exampleThreeSdp_neg_sigma_mdvS_case1_pos {σ h ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    -σ • exampleThreeSdp.mdvS σ (exampleThreeZbar σ) (exampleThreeH h ε) =
      symm6 0 0 0 0 0 0
            0 0 0 0 (-(2 / (3 * σ)))
            0 (√2 / 12) (√2 * h / 12) 0
            ((h ^ 2 - 2) / 9) (-(h / 3)) 0
            (-((2 * h ^ 2 - 1) / 9)) 0
            ((h ^ 2 + 1) / 9) := by
  have hAlign := exampleThreeSdp_isAlignedDiag hσ
  obtain ⟨hQ0, hH00, he0P, he0D⟩ := exampleThree_aligned_H00 (h := h) (ε := ε) hσ hε.le
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  let e0 : {i : Fin 6 // d i = 0} → ℝ := fun a ↦
    if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -ε else -1
  let targetV : SymmFrobenius (Fin 6) :=
    symm6 0 0 0 0 0 0
          0 0 0 0 (-(2 / (3 * σ)))
          0 (√2 / 12) (√2 * h / 12) 0
          ((h ^ 2 - 2) / 9) (-(h / 3)) 0
          (-((2 * h ^ 2 - 1) / 9)) 0
          ((h ^ 2 + 1) / 9)
  have hproj : (exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0).proj
      (-calE (exampleThreeZbar σ) (exampleThreeH h ε)) = targetV := by
    symm
    rw [ProperCone.eq_proj_iff_inner_le_zero]
    have hmem : targetV ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0 := by
      convert targetV_mem_coneKPS_common (σ := σ) (ε := ε) (c3 := (h ^ 2 - 2) / 9)
        (c4 := -((h ^ 2 + 1) / 9)) (c7 := -(2 / (3 * σ))) (c8 := √2 / 12)
        (c9 := √2 * h / 12) (c11 := -(h / 3)) hσ hε.le (fun h0 ↦ absurd h0 hε.ne')
        (fun h0 ↦ absurd h0 hε.ne') using 2 <;> ring
    have horth : ∀ V ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0,
        inner ℝ (-calE (exampleThreeZbar σ) (exampleThreeH h ε) - targetV) V = 0 := by
      intro V hV
      obtain ⟨h00, h01, h02, h03, h04, h05, h11, h12, h13, h14, h22, hdiag, _⟩ :=
        coneKPS_orth_entries (ε := ε) V hV
      have hsub := inner_neg_calE_sub_targetV_eq (σ := σ) (h := h) (ε := ε)
        (c3 := (h ^ 2 - 2) / 9) (c4 := -((h ^ 2 + 1) / 9)) (c8 := -(√2 / 12))
        hσ hε.le (by ring) V h00 h01 h02 h03 h04 h05 h11 h12 h13 h14 h22 hdiag (Or.inl rfl)
      have hV_eq : symm6 0 0 0 0 0 0  0 0 0 0 (-(2 / (3 * σ)))
          0 (- -(√2 / 12)) (√2 * h / 12) 0
          ((h ^ 2 - 2) / 9) (-(h / 3)) 0  (-((h ^ 2 - 2) / 9) + -((h ^ 2 + 1) / 9)) 0
          (-(-((h ^ 2 + 1) / 9))) = targetV := by
        dsimp only [targetV]; congr 1 <;> ring
      rw [hV_eq] at hsub; rw [hsub]; ring
    refine ⟨hmem, fun V hV ↦ ?_⟩
    rw [inner_sub_right, horth V hV, horth targetV hmem, sub_self]
  rw [exampleThreeSdp.mdvS_eq_smul_proj_coneKPS hAlign hQ0 hH00 he0P he0D, hproj,
    smul_smul, neg_mul_neg, mul_inv_cancel₀ hσ.ne', one_smul]

/-- Explicit formula for $-\sigma \mathrm{mdvS}[\bar{Z}(\sigma); \bar{H}(h, 0)]$
in Case II (`√2 < |h|` and `ε = 0`, `sections/toy_3.tex:303-323`). -/
theorem exampleThreeSdp_neg_sigma_mdvS_case2 {σ h : ℝ} (hσ : 0 < σ) (hh : √2 < |h|) :
    -σ • exampleThreeSdp.mdvS σ (exampleThreeZbar σ) (exampleThreeH h 0) =
      symm6 0 0 0 0 0 0
            0 0 0 0 (-(2 / (3 * σ)))
            0 0 (√2 * h / 12) 0
            0 (-(h / 3)) 0
            (-(h ^ 2 / 6)) 0
            (h ^ 2 / 6) := by
  have hAlign := exampleThreeSdp_isAlignedDiag hσ
  obtain ⟨hQ0, hH00, he0P, he0D⟩ := exampleThree_aligned_H00 (h := h) (ε := 0) hσ le_rfl
  let d : Fin 6 → ℝ := ![6, 0, 0, 0, 0, -3 * σ]
  let e0 : {i : Fin 6 // d i = 0} → ℝ := fun a ↦
    if a.1 = 1 then 1 else if a.1 = 2 then 0 else if a.1 = 3 then -0 else -1
  let targetV : SymmFrobenius (Fin 6) :=
    symm6 0 0 0 0 0 0
          0 0 0 0 (-(2 / (3 * σ)))
          0 0 (√2 * h / 12) 0
          0 (-(h / 3)) 0
          (-(h ^ 2 / 6)) 0
          (h ^ 2 / 6)
  have hproj : (exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0).proj
      (-calE (exampleThreeZbar σ) (exampleThreeH h 0)) = targetV := by
    symm
    rw [ProperCone.eq_proj_iff_inner_le_zero]
    have hmem : targetV ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0 := by
      convert targetV_mem_coneKPS_common (σ := σ) (ε := 0) (c3 := 0) (c4 := -(h ^ 2 / 6))
        (c7 := -(2 / (3 * σ))) (c8 := 0) (c9 := √2 * h / 12) (c11 := -(h / 3))
        hσ le_rfl (fun _ ↦ le_rfl) (fun _ ↦ rfl) using 2 <;> simp
    have hinner : ∀ V ∈ exampleThreeSdp.coneKPS (fun i : Fin 6 ↦ i ≤ 2) d 1 e0,
        inner ℝ (-calE (exampleThreeZbar σ) (exampleThreeH h 0) - targetV) V =
          ((h ^ 2 - 2) / 6) * V.toMatrix 3 3 ∧ V.toMatrix 3 3 ≤ 0 := by
      intro V hV
      obtain ⟨h00, h01, h02, h03, h04, h05, h11, h12, h13, h14, h22, hdiag, h0⟩ :=
        coneKPS_orth_entries (ε := 0) V (by simpa [d, e0] using hV)
      obtain ⟨h23, h33_le⟩ := h0 rfl
      have hsub := inner_neg_calE_sub_targetV_eq (σ := σ) (h := h) (ε := 0)
        (c3 := 0) (c4 := -(h ^ 2 / 6)) (c8 := 0) hσ le_rfl (by ring) V
        h00 h01 h02 h03 h04 h05 h11 h12 h13 h14 h22 hdiag (Or.inr h23)
      have hV_eq : symm6 0 0 0 0 0 0  0 0 0 0 (-(2 / (3 * σ)))  0 (-0) (√2 * h / 12) 0
          0 (-(h / 3)) 0  (-0 + -(h ^ 2 / 6)) 0  (-(-(h ^ 2 / 6))) = targetV := by
        dsimp only [targetV]; congr 1 <;> ring
      rw [hV_eq] at hsub
      refine ⟨?_, h33_le⟩
      rw [hsub]; ring
    refine ⟨hmem, fun V hV ↦ ?_⟩
    obtain ⟨heq, hle⟩ := hinner V hV
    rw [inner_sub_right, heq, (hinner targetV hmem).1]
    simp only [targetV, symm6_33, mul_zero, sub_zero]
    have hh2 : 0 ≤ (h ^ 2 - 2) / 6 := by
      have hsq : 2 < h ^ 2 := by
        nlinarith [sq_abs h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_nonneg 2, abs_nonneg h]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hh2 hle
  rw [exampleThreeSdp.mdvS_eq_smul_proj_coneKPS hAlign hQ0 hH00 he0P he0D, hproj,
    smul_smul, neg_mul_neg, mul_inv_cancel₀ hσ.ne', one_smul]

end SecondOrderAnalysis

end Papers.arxiv_2602_20103
