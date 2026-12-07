module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.EigenvalueBounds
public import PaperLib.Combinatorics.SpectralGraph.WeightedHoffman

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Linear Programming Weighting and Hoffman Ratio Bound for $\mathrm{GL}_2(q)$

This module formalizes Section 4.4 of the paper:

1. **LP constraint matrix $\mathcal{L}$ and weight vector $w$**: `lpMatrix`, `weight1`, `weight2`,
   `weight3`, `weight4`, `rawWeightTuple`, `lpWeightVec`, verification of the exact product
   $\mathcal{L} \cdot w$ (`lpMatrix_mulVec_lpWeightVec`), and the strict eigenvalue inequality
   $(q - \ell)(\ell - 1) / ((q + 1)\ell) < 1$ (`lp_principalSeries_eigenvalue_bound`).
2. **Weighted derangement Cayley operator $A_G$**: `normalizedCayleyWeight`,
   `normalizedWeightedAdjMatrix`, `unnormalizedWeightedAdjMatrix`, membership in
   `(SimpleGraph.mulCayley (derangementSet ...)).weightedAdjSet`, and complete determination of
   the eigenvalues across all irreducible representations of $\mathrm{GL}_2(q)$ (showing
   $\theta_1 = \ell - 1$ has multiplicity $1$ while every other eigenvalue has modulus $\le 1$,
   attained at $\theta_2 = -1$).
3. **Hoffman upper bound**: `sqrt_ncard_mul_le_div_of_crossIntersecting` proving
   $\sqrt{|S_1| \cdot |S_2|} \le |\mathrm{GL}_2(q)| / \ell$ for any cross-$1$-intersecting subsets
   $S_1, S_2 \subseteq \mathrm{GL}_2(q)$.

## Main declarations

- `lpMatrixEntry`, `lpMatrix`, `weight1`, `weight2`, `weight3`, `weight4`, `rawWeightTuple`,
  `lpWeightVec`, `lpMatrix_mulVec_lpWeightVec`, `lp_principalSeries_eigenvalue_bound`.
- `normalizedCayleyWeight`, `normalizedWeightedAdjMatrix`, `unnormalizedWeightedAdjMatrix`,
  `unnormalizedWeightedAdjMatrix_eq_smul_normalized`,
  `mulVec_normalizedWeightedAdjMatrix_const`,
  `mulVec_unnormalizedWeightedAdjMatrix_const_and_ne`.
- `normalizedCayleyEigenvalue_eq_ell_sub_one`, `abs_re_normalizedCayleyEigenvalue_le_one`,
  `normalizedCayleyEigenvalue_mu_m`,
  `count_ell_sub_one_roots_normalizedWeightedAdjMatrix`,
  `neg_one_mem_roots_normalizedWeightedAdjMatrix`.
- `sqrt_ncard_mul_le_div_of_crossIntersecting`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 3, Theorem `\label{Hoffman}` (lines 287–292).
  - Section 4.4, matrix $\mathcal{L}$, weights $w_1, w_2, w_3, w_4$, product $\mathcal{L} \cdot w$,
    and Hoffman ratio bound (lines 732–770).
  - See `README.md#formalization-notes` for formalization notes on the normalization scalar in
    $A_G$ and the $\theta_1 = r$ hypothesis in Theorem 3.2.
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

open scoped BigOperators

section LinearProgrammingMatrix

/-- Entry `(i, j)` of the `7 × 4` linear programming constraint matrix `L`. -/
noncomputable def lpMatrixEntry (q m : ℝ) (i : Fin 7) (j : Fin 4) : ℝ :=
  Matrix.of ![![(1 : ℝ), q ^ 2 - 1, (q * (q + 1) / 2) * (m - 1), (q * (q - 1) / 2) * q],
    ![1, q ^ 2 - 1, -(q * (q + 1) / 2), -(q * (q - 1) / 2)],
    ![1, 0, ((q + 1) / 2) * (m - 1), -(q * (q - 1) / 2)],
    ![1, 0, -((q + 1) / 2), (q - 1) / 2],
    ![1, q - 1, q * (m - 1), 0],
    ![1, q - 1, -q, 0],
    ![1, -(q + 1), 0, q]] i j

/-- The `7 × 4` linear programming constraint matrix `L ∈ ℝ^{7 × 4}`. -/
noncomputable def lpMatrix (q m : ℝ) : Matrix (Fin 7) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), q ^ 2 - 1, (q * (q + 1) / 2) * (m - 1), (q * (q - 1) / 2) * q],
    ![1, q ^ 2 - 1, -(q * (q + 1) / 2), -(q * (q - 1) / 2)],
    ![1, 0, ((q + 1) / 2) * (m - 1), -(q * (q - 1) / 2)],
    ![1, 0, -((q + 1) / 2), (q - 1) / 2],
    ![1, q - 1, q * (m - 1), 0],
    ![1, q - 1, -q, 0],
    ![1, -(q + 1), 0, q]]

theorem lpMatrix_apply (q m : ℝ) (i : Fin 7) (j : Fin 4) :
    lpMatrix q m i j = lpMatrixEntry q m i j :=
  rfl

/-- First raw LP weight `w₁ = -(q - 1) * (m² * (2q² + 2q + 1) - 2m - q² + 1)`. -/
def weight1 (q m : ℝ) : ℝ :=
  -(q - 1) * (m ^ 2 * (2 * q ^ 2 + 2 * q + 1) - 2 * m - q ^ 2 + 1)

/-- Second raw LP weight `w₂ = (m + q - 1)²`. -/
def weight2 (q m : ℝ) : ℝ :=
  (m + q - 1) ^ 2

/-- Third raw LP weight `w₃ = 2 * (q - 1) * (m + q - 1)`. -/
def weight3 (q m : ℝ) : ℝ :=
  2 * (q - 1) * (m + q - 1)

/-- Fourth raw LP weight `w₄ = 2 * m * (m + q - 1)`. -/
def weight4 (q m : ℝ) : ℝ :=
  2 * m * (m + q - 1)

/-- Raw four-component weight vector `(w₁, w₂, w₃, w₄)ᵀ`. -/
def rawWeightTuple (q m : ℝ) : Fin 4 → ℝ :=
  ![weight1 q m, weight2 q m, weight3 q m, weight4 q m]

/-- Normalized LP weight vector `w = (2 * m * |GL₂(q)|)⁻¹ • (w₁, w₂, w₃, w₄)ᵀ`. -/
noncomputable def lpWeightVec (q m : ℝ) : Fin 4 → ℝ :=
  ((2 * m * (q * (q - 1) ^ 2 * (q + 1)))⁻¹) • rawWeightTuple q m

/-- Exact unnormalized row dot products `(L *ᵥ (w₁, w₂, w₃, w₄)ᵀ)_i` when `q - 1 = ℓ * m`. -/
theorem lpMatrix_mulVec_rawWeightTuple {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m) (i : Fin 7) :
    Matrix.mulVec (lpMatrix q m) (rawWeightTuple q m) i =
      match i.1 with
      | 0 => 2 * m * (q * (q - 1) ^ 2 * (q + 1))
      | 1 => -2 * m ^ 2 * q * (q - 1) * (q + 1)
      | 2 => -2 * m ^ 2 * q * (q - 1) * (q + 1)
      | 3 => -2 * m ^ 2 * q * (q - 1) * (q + 1)
      | 4 => -2 * m ^ 2 * q * (q - 1) * (q - ℓ)
      | 5 => -2 * m ^ 2 * q * (q - 1) * (q + 1)
      | _ => -2 * m ^ 2 * q * (q - 1) * (q + 1) := by
  have hq : q = ℓ * m + 1 := by linear_combination hfactor
  fin_cases i <;>
    (norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lpMatrix, rawWeightTuple,
      weight1, weight2, weight3, weight4]
     rw [hq]; ring)

/-- Exact evaluation of `L *ᵥ w` when `q - 1 = ℓ * m`:
`(1, -1 / ℓ, -1 / ℓ, -1 / ℓ, -(q - ℓ) / ((q + 1) * ℓ), -1 / ℓ, -1 / ℓ)ᵀ`. -/
theorem lpMatrix_mulVec_lpWeightVec {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) (i : Fin 7) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) i =
      match i.1 with
      | 0 => 1
      | 1 => -1 / ℓ
      | 2 => -1 / ℓ
      | 3 => -1 / ℓ
      | 4 => -(q - ℓ) / ((q + 1) * ℓ)
      | 5 => -1 / ℓ
      | _ => -1 / ℓ := by
  have hqsub : q - 1 ≠ 0 := by rw [hfactor]; exact mul_ne_zero hℓ hm
  have hdenom : 2 * m * (q * (q - 1) ^ 2 * (q + 1)) ≠ 0 := by positivity
  have hden4 : (q + 1) * ℓ ≠ 0 := mul_ne_zero hq1 hℓ
  have hq_eq : q = ℓ * m + 1 := by linear_combination hfactor
  rw [lpWeightVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    lpMatrix_mulVec_rawWeightTuple hfactor i]
  fin_cases i <;> simp only
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom]; ring
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom, mul_div_assoc', eq_div_iff hℓ, hq_eq]; ring
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom, mul_div_assoc', eq_div_iff hℓ, hq_eq]; ring
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom, mul_div_assoc', eq_div_iff hℓ, hq_eq]; ring
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom, mul_div_assoc', eq_div_iff hden4, hq_eq]; ring
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom, mul_div_assoc', eq_div_iff hℓ, hq_eq]; ring
  · rw [inv_mul_eq_iff_eq_mul₀ hdenom, mul_div_assoc', eq_div_iff hℓ, hq_eq]; ring

theorem lpMatrix_mulVec_lpWeightVec_zero {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 0 = 1 :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 0

theorem lpMatrix_mulVec_lpWeightVec_one {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 1 = -1 / ℓ :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 1

theorem lpMatrix_mulVec_lpWeightVec_two {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 2 = -1 / ℓ :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 2

theorem lpMatrix_mulVec_lpWeightVec_three {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 3 = -1 / ℓ :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 3

theorem lpMatrix_mulVec_lpWeightVec_four {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 4 = -(q - ℓ) / ((q + 1) * ℓ) :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 4

theorem lpMatrix_mulVec_lpWeightVec_five {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 5 = -1 / ℓ :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 5

theorem lpMatrix_mulVec_lpWeightVec_six {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hq : q ≠ 0) (hq1 : q + 1 ≠ 0) (hℓ : ℓ ≠ 0) (hm : m ≠ 0) :
    Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) 6 = -1 / ℓ :=
  lpMatrix_mulVec_lpWeightVec hfactor hq hq1 hℓ hm 6

/-- Strict bounds `0 < (q - ℓ) * (ℓ - 1) / ((q + 1) * ℓ) < 1` for `q - 1 = ℓ * m` with `3 ≤ ℓ`
and `2 ≤ m`. -/
theorem lp_principalSeries_eigenvalue_bound {q ℓ m : ℝ} (hfactor : q - 1 = ℓ * m)
    (hℓ : 3 ≤ ℓ) (hm : 2 ≤ m) :
    0 < ((q - ℓ) * (ℓ - 1)) / ((q + 1) * ℓ) ∧
      ((q - ℓ) * (ℓ - 1)) / ((q + 1) * ℓ) < 1 := by
  have hq : q = ℓ * m + 1 := by linear_combination hfactor
  have hℓm_pos : 0 < ℓ * m := by positivity
  have hq_pos : 0 < q := by linarith
  have hdenom : 0 < (q + 1) * ℓ := by positivity
  have hnum_pos : 0 < (q - ℓ) * (ℓ - 1) := by
    have h2 : (q - ℓ) * (ℓ - 1) = (ℓ * (m - 1) + 1) * (ℓ - 1) := by
      subst hq; ring
    rw [h2]
    have hm1 : 0 < m - 1 := by linarith
    have hℓ1 : 0 < ℓ - 1 := by linarith
    positivity
  refine ⟨div_pos hnum_pos hdenom, (div_lt_one hdenom).mpr ?_⟩
  have hdiff : (q + 1) * ℓ - (q - ℓ) * (ℓ - 1) = ℓ * m + ℓ ^ 2 + 1 := by
    subst hq; ring
  have hdiff_pos : 0 < ℓ * m + ℓ ^ 2 + 1 := by positivity
  linarith

end LinearProgrammingMatrix

section WeightedCayleyDefs

variable (F : Type) [Field F] [Fintype F] {ε : Fˣ}
  (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
  {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)

/-- Normalized real Cayley weight function
`w̃(g) = ∑_{i=1}^4 lpWeightVec(q, m)_i * m⁻¹ * 1_{C_i}(g)` on `GL (Fin 2) F`. -/
noncomputable def normalizedCayleyWeight (ℓ m : ℕ) (g : GL (Fin 2) F) : ℝ :=
  by
    classical
    let q : ℝ := Fintype.card F
    let w := lpWeightVec q m
    exact (w 0 * (m : ℝ)⁻¹) * (if g ∈ derangementClass1 F hε ℓ then 1 else 0) +
      (w 1 * (m : ℝ)⁻¹) * (if g ∈ derangementClass2 F hε ℓ then 1 else 0) +
      (w 2 * (m : ℝ)⁻¹) * (if g ∈ derangementClass3 F hε ℓ then 1 else 0) +
      (w 3 * (m : ℝ)⁻¹) * (if g ∈ derangementClass4 F ε hω ℓ then 1 else 0)

/-- Normalized weighted adjacency matrix `Ã_G = SimpleGraph.cayleyWeightMatrix w̃` whose top
eigenvalue is `ℓ - 1` (with multiplicity `1`) and whose second-largest modulus is `1`. -/
noncomputable def normalizedWeightedAdjMatrix (ℓ m : ℕ) :
    Matrix (GL (Fin 2) F) (GL (Fin 2) F) ℝ :=
  SimpleGraph.cayleyWeightMatrix (normalizedCayleyWeight F hε hω ℓ m)

/-- Unnormalized weighted adjacency matrix
`A_G = m⁻¹ * ∑_{i=1}^4 w_i * Cay(GL₂(q), C_i) = (2 * m * |GL₂(q)|) • Ã_G`. -/
noncomputable def unnormalizedWeightedAdjMatrix (ℓ m : ℕ) :
    Matrix (GL (Fin 2) F) (GL (Fin 2) F) ℝ :=
  (2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ)) • normalizedWeightedAdjMatrix F hε hω ℓ m

theorem unnormalizedWeightedAdjMatrix_eq_smul_normalized (ℓ m : ℕ) :
    unnormalizedWeightedAdjMatrix F hε hω ℓ m =
      (2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ)) •
        normalizedWeightedAdjMatrix F hε hω ℓ m :=
  rfl

private lemma normalCayleyEigenvalue_normalizedWeight_eq_dot [DecidableEq F] (ℓ m : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin 2) F) V) :
    SimpleGraph.normalCayleyEigenvalue
        (fun g ↦ (normalizedCayleyWeight F hε hω ℓ m g : ℂ)) ρ =
      let w := lpWeightVec (Fintype.card F) m
      let γ := gammaEigenvalueTuple F hε hω ℓ m ρ
      (w 0 : ℂ) * γ.1 + (w 1 : ℂ) * γ.2.1 + (w 2 : ℂ) * γ.2.2.1 + (w 3 : ℂ) * γ.2.2.2 := by
  set w := lpWeightVec (Fintype.card F) m
  have hwC : (fun g ↦ (normalizedCayleyWeight F hε hω ℓ m g : ℂ)) =
      ((w 0 : ℂ) * (m : ℂ)⁻¹) • (derangementClass1 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) +
        (((w 1 : ℂ) * (m : ℂ)⁻¹) • (derangementClass2 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) +
          (((w 2 : ℂ) * (m : ℂ)⁻¹) • (derangementClass3 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) +
            ((w 3 : ℂ) * (m : ℂ)⁻¹) •
              (derangementClass4 F ε hω ℓ).indicator (1 : GL (Fin 2) F → ℂ))) := by
    ext g
    classical
    by_cases h1 : g ∈ derangementClass1 F hε ℓ <;>
      by_cases h2 : g ∈ derangementClass2 F hε ℓ <;>
      by_cases h3 : g ∈ derangementClass3 F hε ℓ <;>
      by_cases h4 : g ∈ derangementClass4 F ε hω ℓ <;>
      simp [normalizedCayleyWeight, w, h1, h2, h3, h4, add_assoc]
  rw [hwC, SimpleGraph.normalCayleyEigenvalue_add, SimpleGraph.normalCayleyEigenvalue_add,
    SimpleGraph.normalCayleyEigenvalue_add, SimpleGraph.normalCayleyEigenvalue_smul,
    SimpleGraph.normalCayleyEigenvalue_smul, SimpleGraph.normalCayleyEigenvalue_smul,
    SimpleGraph.normalCayleyEigenvalue_smul]
  dsimp only [gammaEigenvalueTuple_def, scaledCayleyEigenvalue_def,
    SimpleGraph.normalCayleySetEigenvalue_def]
  ring

private lemma normalizedCayleyWeight_conj (ℓ m : ℕ) (g x : GL (Fin 2) F) :
    normalizedCayleyWeight F hε hω ℓ m (g * x * g⁻¹) =
      normalizedCayleyWeight F hε hω ℓ m x := by
  classical
  have h1 : g * x * g⁻¹ ∈ derangementClass1 F hε ℓ ↔ x ∈ derangementClass1 F hε ℓ :=
    ⟨fun h ↦ by simpa [mul_assoc] using conj_mem_derangementClass1 F hε ℓ g⁻¹ _ h,
      conj_mem_derangementClass1 F hε ℓ g x⟩
  have h2 : g * x * g⁻¹ ∈ derangementClass2 F hε ℓ ↔ x ∈ derangementClass2 F hε ℓ :=
    ⟨fun h ↦ by simpa [mul_assoc] using conj_mem_derangementClass2 F hε ℓ g⁻¹ _ h,
      conj_mem_derangementClass2 F hε ℓ g x⟩
  have h3 : g * x * g⁻¹ ∈ derangementClass3 F hε ℓ ↔ x ∈ derangementClass3 F hε ℓ :=
    ⟨fun h ↦ by simpa [mul_assoc] using conj_mem_derangementClass3 F hε ℓ g⁻¹ _ h,
      conj_mem_derangementClass3 F hε ℓ g x⟩
  have h4 : g * x * g⁻¹ ∈ derangementClass4 F ε hω ℓ ↔ x ∈ derangementClass4 F ε hω ℓ :=
    ⟨fun h ↦ by simpa [mul_assoc] using conj_mem_derangementClass4 F ε hω ℓ g⁻¹ _ h,
      conj_mem_derangementClass4 F ε hω ℓ g x⟩
  simp only [normalizedCayleyWeight, h1, h2, h3, h4]

end WeightedCayleyDefs

section ArithmeticHelpers

private lemma factor_bounds_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    3 ≤ ℓ ∧ 2 ≤ m ∧ 7 ≤ Fintype.card F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hℓ2 := hℓ_prime.two_le
  have hℓ3 : 3 ≤ ℓ := by
    obtain ⟨t, ht⟩ := hℓ_odd
    omega
  obtain ⟨k, hk⟩ := hF
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfactor
    omega
  have hm_even : Even m := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hprod_odd : Odd (ℓ * m) := hℓ_odd.mul hodd
    rw [← hfactor] at hprod_odd
    obtain ⟨s, hs⟩ := hprod_odd
    omega
  obtain ⟨r, hr⟩ := hm_even
  have hm2 : 2 ≤ m := by omega
  have hprod6 : 6 ≤ ℓ * m := Nat.mul_le_mul hℓ3 hm2
  have hq7 : 7 ≤ Fintype.card F := by omega
  exact ⟨hℓ3, hm2, hq7⟩

private lemma real_factor_nonzero_and_bounds (F : Type*) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    3 ≤ ℓ ∧ 2 ≤ m ∧ 7 ≤ Fintype.card F ∧
      (Fintype.card F : ℝ) - 1 = (ℓ : ℝ) * (m : ℝ) ∧
      (Fintype.card F : ℝ) ≠ 0 ∧ (Fintype.card F : ℝ) + 1 ≠ 0 ∧
      (ℓ : ℝ) ≠ 0 ∧ (m : ℝ) ≠ 0 := by
  obtain ⟨hℓ3, hm2, hq7⟩ := factor_bounds_of_odd_card F hF hℓ_prime hℓ_odd hfactor
  have hfactorR : (Fintype.card F : ℝ) - 1 = (ℓ : ℝ) * (m : ℝ) := by
    zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor
    exact_mod_cast hfactor
  exact ⟨hℓ3, hm2, hq7, hfactorR, by positivity, by positivity, by positivity, by positivity⟩

private lemma two_dvd_of_card_sub_one_eq_mul_local (F : Type*) [Fintype F]
    (hF : Odd (Fintype.card F)) {ℓ m : ℕ} (hℓ_odd : Odd ℓ)
    (hfactor : Fintype.card F - 1 = ℓ * m) : 2 ∣ m := by
  obtain ⟨k, hk⟩ := hF
  have h2q : 2 ∣ Fintype.card F - 1 := ⟨k, by omega⟩
  rw [hfactor] at h2q
  have hcop : Nat.Coprime 2 ℓ := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    obtain ⟨t, ht⟩ := hℓ_odd
    omega
  exact hcop.dvd_of_dvd_mul_left h2q

private lemma dot_lpWeightVec_of_eq_neg_row {q m : ℝ}
    (k : Fin 7) {γ₁ γ₂ γ₃ γ₄ : ℂ}
    (h1 : γ₁ = -(lpMatrixEntry q m k 0 : ℂ)) (h2 : γ₂ = -(lpMatrixEntry q m k 1 : ℂ))
    (h3 : γ₃ = -(lpMatrixEntry q m k 2 : ℂ)) (h4 : γ₄ = -(lpMatrixEntry q m k 3 : ℂ)) :
    let w := lpWeightVec q m
    (w 0 : ℂ) * γ₁ + (w 1 : ℂ) * γ₂ + (w 2 : ℂ) * γ₃ + (w 3 : ℂ) * γ₄ =
      -((Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) k : ℝ) : ℂ) := by
  dsimp only
  rw [h1, h2, h3, h4]
  have hmv : ((Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) k : ℝ) : ℂ) =
      (lpMatrixEntry q m k 0 : ℂ) * (lpWeightVec q m 0 : ℂ) +
        (lpMatrixEntry q m k 1 : ℂ) * (lpWeightVec q m 1 : ℂ) +
        (lpMatrixEntry q m k 2 : ℂ) * (lpWeightVec q m 2 : ℂ) +
        (lpMatrixEntry q m k 3 : ℂ) * (lpWeightVec q m 3 : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lpMatrix_apply, Fin.isValue]
    push_cast
    rfl
  rw [hmv]
  ring

private lemma dot_lpWeightVec_of_eq_odd_row {q ℓ m : ℝ}
    (k : Fin 7) {γ₁ γ₂ γ₃ γ₄ : ℂ}
    (h1 : γ₁ = ((ℓ : ℂ) - 1) * (lpMatrixEntry q m k 0 : ℂ))
    (h2 : γ₂ = ((ℓ : ℂ) - 1) * (lpMatrixEntry q m k 1 : ℂ))
    (h3 : γ₃ = ((ℓ : ℂ) - 1) * (lpMatrixEntry q m k 2 : ℂ))
    (h4 : γ₄ = ((ℓ : ℂ) - 1) * (lpMatrixEntry q m k 3 : ℂ)) :
    let w := lpWeightVec q m
    (w 0 : ℂ) * γ₁ + (w 1 : ℂ) * γ₂ + (w 2 : ℂ) * γ₃ + (w 3 : ℂ) * γ₄ =
      ((ℓ : ℂ) - 1) * ((Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) k : ℝ) : ℂ) := by
  dsimp only
  rw [h1, h2, h3, h4]
  have hmv : ((Matrix.mulVec (lpMatrix q m) (lpWeightVec q m) k : ℝ) : ℂ) =
      (lpMatrixEntry q m k 0 : ℂ) * (lpWeightVec q m 0 : ℂ) +
        (lpMatrixEntry q m k 1 : ℂ) * (lpWeightVec q m 1 : ℂ) +
        (lpMatrixEntry q m k 2 : ℂ) * (lpWeightVec q m 2 : ℂ) +
        (lpMatrixEntry q m k 3 : ℂ) * (lpWeightVec q m 3 : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, lpMatrix_apply, Fin.isValue]
    push_cast
    rfl
  rw [hmv]
  ring

end ArithmeticHelpers

section WeightedCayleySpectrum

variable (F : Type) [Field F] [Fintype F] {ε : Fˣ}
  (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
  {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
  [Fact (¬ IsSquare (ε : F))]

private lemma normalizedCayleyWeight_one (ℓ m : ℕ) :
    normalizedCayleyWeight F hε hω ℓ m 1 = 0 := by
  classical
  simp [normalizedCayleyWeight, one_notMem_derangementClass1, one_notMem_derangementClass2,
    one_notMem_derangementClass3, one_notMem_derangementClass4]

private lemma normalizedCayleyWeight_inv {ℓ m : ℕ} (hℓ : ℓ ∣ Fintype.card F - 1)
    (g : GL (Fin 2) F) :
    normalizedCayleyWeight F hε hω ℓ m g⁻¹ = normalizedCayleyWeight F hε hω ℓ m g := by
  classical
  have h1 : g⁻¹ ∈ derangementClass1 F hε ℓ ↔ g ∈ derangementClass1 F hε ℓ :=
    ⟨fun h ↦ inv_inv g ▸ inv_mem_derangementClass1 F hε hℓ h, inv_mem_derangementClass1 F hε hℓ⟩
  have h2 : g⁻¹ ∈ derangementClass2 F hε ℓ ↔ g ∈ derangementClass2 F hε ℓ :=
    ⟨fun h ↦ inv_inv g ▸ inv_mem_derangementClass2 F hε hℓ h, inv_mem_derangementClass2 F hε hℓ⟩
  have h3 : g⁻¹ ∈ derangementClass3 F hε ℓ ↔ g ∈ derangementClass3 F hε ℓ :=
    ⟨fun h ↦ inv_inv g ▸ inv_mem_derangementClass3 F hε hℓ h, inv_mem_derangementClass3 F hε hℓ⟩
  have h4 : g⁻¹ ∈ derangementClass4 F ε hω ℓ ↔ g ∈ derangementClass4 F ε hω ℓ :=
    ⟨fun h ↦ inv_inv g ▸ inv_mem_derangementClass4 F ε hω hℓ h,
      inv_mem_derangementClass4 F ε hω hℓ⟩
  simp only [normalizedCayleyWeight, h1, h2, h3, h4]

private lemma normalizedCayleyWeight_eq_zero_of_notMem_derangementSet
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) {g : GL (Fin 2) F}
    (hg : g ∉ derangementSet (principalSeriesRep F hε (m : ℤ) 0) 1) :
    normalizedCayleyWeight F hε hω ℓ m g = 0 := by
  classical
  rw [← derangementClass_union_eq_derangementSet F hε hω hωε hℓ_prime hℓ_odd hℓm_not hfactor]
    at hg
  simp only [Set.mem_union, not_or] at hg
  rcases hg with ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩
  simp [normalizedCayleyWeight, hg1, hg2, hg3, hg4]

/-- `normalizedWeightedAdjMatrix` is a valid weighted adjacency matrix for the derangement
Cayley graph `SimpleGraph.mulCayley (derangementSet (principalSeriesRep F hε m 0) 1)`. -/
theorem normalizedWeightedAdjMatrix_mem_weightedAdjSet
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    normalizedWeightedAdjMatrix F hε hω ℓ m ∈
      (SimpleGraph.mulCayley
        (derangementSet (principalSeriesRep F hε (m : ℤ) 0) 1)).weightedAdjSet :=
  SimpleGraph.cayleyWeightMatrix_mem_weightedAdjSet
    (fun h g hg ↦ (conj_mem_derangementSet_iff _ 1 h g).mpr hg)
    (normalizedCayleyWeight_one F hε hω ℓ m)
    (normalizedCayleyWeight_inv F hε hω ⟨m, hfactor⟩)
    (fun _ _ hg ↦ normalizedCayleyWeight_eq_zero_of_notMem_derangementSet F hε hω hωε hℓ_prime
      hℓ_odd hℓm_not hfactor hg)

/-- On the trivial representation `TauCeti.GL2CharacterParam.linear 1`, the eigenvalue of
`normalizedWeightedAdjMatrix` is `ℓ - 1`. -/
theorem normalizedCayleyEigenvalue_eq_ell_sub_one [DecidableEq F] (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (F := F) (E := Kq F ε) 1).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleyEigenvalue
        (fun g ↦ (normalizedCayleyWeight F hε hω ℓ m g : ℂ)) ρ = (ℓ : ℂ) - 1 := by
  obtain ⟨_, _, _, hfactorR, hqR, hq1R, hℓR, hmR⟩ :=
    real_factor_nonzero_and_bounds F hF hℓ_prime hℓ_odd hfactor
  have hmu1 : (1 : Fˣ →* ℂˣ) = muChar F hε ((Fintype.card F : ℤ) - 1) := by
    rw [← muChar_zero F hε, muChar_eq_iff]
    exact ⟨-1, by ring⟩
  rw [hmu1] at hchar
  have hγ := gammaEigenvalues_linear_case1 F hF hε hω hωε hℓ_prime hℓ_odd hℓm_not hfactor
    ((Fintype.card F : ℤ) - 1) dvd_rfl hchar
  rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
  have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 0
    (γ₁ := (ℓ : ℂ) - 1)
    (γ₂ := ((Fintype.card F : ℂ) ^ 2 - 1) * ((ℓ : ℂ) - 1))
    (γ₃ := ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) *
      ((ℓ : ℂ) - 1) * ((m : ℂ) - 1))
    (γ₄ := ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) *
      (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1))
    (by simp [lpMatrixEntry])
    (by simp [lpMatrixEntry]; ring)
    (by simp [lpMatrixEntry]; ring)
    (by simp [lpMatrixEntry]; ring)
  rw [hdot, lpMatrix_mulVec_lpWeightVec hfactorR hqR hq1R hℓR hmR 0]
  dsimp only [Fin.val_zero]
  push_cast
  ring

/-- On `TauCeti.GL2CharacterParam.linear (muChar F hε m)`, the eigenvalue of
`normalizedWeightedAdjMatrix` is `-1`. -/
theorem normalizedCayleyEigenvalue_mu_m [DecidableEq F] (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε (m : ℤ))).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleyEigenvalue
        (fun g ↦ (normalizedCayleyWeight F hε hω ℓ m g : ℂ)) ρ = -1 := by
  obtain ⟨_, _, _, hfactorR, hqR, hq1R, hℓR, hmR⟩ :=
    real_factor_nonzero_and_bounds F hF hℓ_prime hℓ_odd hfactor
  have hnot_ell : ¬ (ℓ : ℤ) ∣ (m : ℤ) := fun h ↦ hℓm_not (Int.natCast_dvd_natCast.mp h)
  have hγ := gammaEigenvalues_linear_case2 F hF hε hω hωε hℓ_prime hℓ_odd hfactor
    (m : ℤ) dvd_rfl hnot_ell hchar
  rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
  have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 0
    (γ₁ := -1)
    (γ₂ := -((Fintype.card F : ℂ) ^ 2 - 1))
    (γ₃ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) * ((m : ℂ) - 1))
    (γ₄ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * (Fintype.card F : ℂ))
    (by simp [lpMatrixEntry])
    (by simp [lpMatrixEntry])
    (by simp [lpMatrixEntry])
    (by simp [lpMatrixEntry])
  rw [hdot, lpMatrix_mulVec_lpWeightVec hfactorR hqR hq1R hℓR hmR 0]
  dsimp only [Fin.val_zero]
  push_cast
  ring

/-- Every non-trivial irreducible representation `p ≠ TauCeti.GL2CharacterParam.linear 1` has
eigenvalue of real part in `[-1, 1]` under `normalizedWeightedAdjMatrix`. -/
theorem abs_re_normalizedCayleyEigenvalue_le_one [DecidableEq F] (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m)
    (p : TauCeti.GL2CharacterParam F (Kq F ε))
    (hp : p ≠ TauCeti.GL2CharacterParam.linear 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (p.classFunction : GL (Fin 2) F → ℂ)) :
    |(SimpleGraph.normalCayleyEigenvalue
      (fun g ↦ (normalizedCayleyWeight F hε hω ℓ m g : ℂ)) ρ).re| ≤ 1 := by
  obtain ⟨hℓ3, hm2, hq7, hfactorR, hqR, hq1R, hℓR, hmR⟩ :=
    real_factor_nonzero_and_bounds F hF hℓ_prime hℓ_odd hfactor
  have hℓ3R : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hinv_le : |(-1 / (ℓ : ℝ))| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < ℓ)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hodd_le : |(((ℓ : ℝ) - 1) * (-1 / (ℓ : ℝ)))| ≤ 1 := by
    have heq : ((ℓ : ℝ) - 1) * (-1 / (ℓ : ℝ)) = -(((ℓ : ℝ) - 1) / (ℓ : ℝ)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hp_bound := lp_principalSeries_eigenvalue_bound hfactorR hℓ3R hm2R
  have hp4_even_le :
      |(-((Fintype.card F : ℝ) - (ℓ : ℝ)) / (((Fintype.card F : ℝ) + 1) * (ℓ : ℝ)))| ≤ 1 := by
    have heq : -((Fintype.card F : ℝ) - (ℓ : ℝ)) / (((Fintype.card F : ℝ) + 1) * (ℓ : ℝ)) =
        -(((Fintype.card F : ℝ) - (ℓ : ℝ)) / (((Fintype.card F : ℝ) + 1) * (ℓ : ℝ))) := by ring
    rw [heq, abs_neg, abs_of_pos (div_pos (by nlinarith) (by positivity))]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hp4_odd_le : |(((ℓ : ℝ) - 1) *
      (-((Fintype.card F : ℝ) - (ℓ : ℝ)) / (((Fintype.card F : ℝ) + 1) * (ℓ : ℝ))))| ≤ 1 := by
    have heq : ((ℓ : ℝ) - 1) *
        (-((Fintype.card F : ℝ) - (ℓ : ℝ)) / (((Fintype.card F : ℝ) + 1) * (ℓ : ℝ))) =
        -((((Fintype.card F : ℝ) - (ℓ : ℝ)) * ((ℓ : ℝ) - 1)) /
          (((Fintype.card F : ℝ) + 1) * (ℓ : ℝ))) := by ring
    rw [heq, abs_neg, abs_of_pos hp_bound.1]
    exact hp_bound.2.le
  rcases exists_gl2CharacterParam_eq F hε hω p with
    ⟨r, hr1, hr2, rfl⟩ | ⟨r, hr1, hr2, rfl⟩ | ⟨r, s, hrs, hr1, hrs_lt, hs2, rfl⟩ |
    ⟨r, hr_cusp, hr1, hr2, _, rfl⟩
  · have hnot_q1 : ¬ ((Fintype.card F : ℤ) - 1 ∣ (r : ℤ)) := by
      intro hdvd
      have hdvd' : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (r : ℤ) := by
        rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      have hnat : Fintype.card F - 1 ∣ r := Int.natCast_dvd_natCast.mp hdvd'
      have hle := Nat.le_of_dvd (by omega) hnat
      have hreq : r = Fintype.card F - 1 := by omega
      subst hreq
      apply hp
      congr 1
      rw [← muChar_zero F hε, muChar_eq_iff]
      simp [Nat.cast_sub Fintype.card_pos]
    by_cases hm : (m : ℤ) ∣ (r : ℤ)
    · have hℓ : ¬ (ℓ : ℤ) ∣ (r : ℤ) := by
        intro hℓr
        apply hnot_q1
        have hq1 : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
          zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
        have hcop : IsCoprime (ℓ : ℤ) (m : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not)
        exact hq1 ▸ hcop.mul_dvd hℓr hm
      have hγ := gammaEigenvalues_linear_case2 F hF hε hω hωε hℓ_prime hℓ_odd hfactor
        (r : ℤ) hm hℓ hchar
      rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
      have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 0
        (γ₁ := -1) (γ₂ := -((Fintype.card F : ℂ) ^ 2 - 1))
        (γ₃ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) * ((m : ℂ) - 1))
        (γ₄ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * (Fintype.card F : ℂ))
        (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
        (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
      rw [hdot, lpMatrix_mulVec_lpWeightVec hfactorR hqR hq1R hℓR hmR 0]
      simp
    · by_cases hhq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ (r : ℤ)
      · have hγ := gammaEigenvalues_linear_case3 F hF hε hω hωε hℓ_prime hℓ_odd hfactor
          (r : ℤ) hhq hm hchar
        rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
        have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 1
          (γ₁ := (ℓ : ℂ) - 1)
          (γ₂ := ((Fintype.card F : ℂ) ^ 2 - 1) * ((ℓ : ℂ) - 1))
          (γ₃ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) * ((ℓ : ℂ) - 1))
          (γ₄ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * ((ℓ : ℂ) - 1))
          (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry]; ring)
          (by simp [lpMatrixEntry]; ring) (by simp [lpMatrixEntry]; ring)
        rw [hdot, lpMatrix_mulVec_lpWeightVec_one hfactorR hqR hq1R hℓR hmR]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact hodd_le
      · by_cases hhm : ((m / 2 : ℕ) : ℤ) ∣ (r : ℤ)
        · have hℓ : ¬ (ℓ : ℤ) ∣ (r : ℤ) := by
            intro hℓr
            apply hhq
            have h2m := two_dvd_of_card_sub_one_eq_mul_local F hF hℓ_odd hfactor
            have hdiv_eq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) =
                (ℓ : ℤ) * ((m / 2 : ℕ) : ℤ) := by
              have hnat : (Fintype.card F - 1) / 2 = ℓ * (m / 2) := by
                rw [hfactor, Nat.mul_div_assoc ℓ h2m]
              exact_mod_cast hnat
            have hcop : IsCoprime (ℓ : ℤ) ((m / 2 : ℕ) : ℤ) :=
              Int.isCoprime_iff_nat_coprime.mpr
                ((hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not).coprime_dvd_right
                  (Nat.div_dvd_of_dvd h2m))
            exact hdiv_eq ▸ hcop.mul_dvd hℓr hhm
          have hγ := gammaEigenvalues_linear_case4 F hF hε hω hωε hℓ_prime hℓ_odd hfactor
            (r : ℤ) hhm hm hℓ hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 1
            (γ₁ := -1) (γ₂ := -((Fintype.card F : ℂ) ^ 2 - 1))
            (γ₃ := (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2)
            (γ₄ := (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2)
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
          rw [hdot, lpMatrix_mulVec_lpWeightVec_one hfactorR hqR hq1R hℓR hmR]
          simp only [← Complex.ofReal_neg, Complex.ofReal_re, abs_neg]; exact hinv_le
        · have hγ := gammaEigenvalues_linear_zero F hF hε hω hωε hℓ_prime hℓ_odd hfactor
            (r : ℤ) hhm hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          simp
  · by_cases hq1 : (Fintype.card F - 1 : ℤ) ∣ (r : ℤ)
    · have hγ := gammaEigenvalues_steinbergTwist_case1 F hF hε hω hωε hℓ_prime hℓ_odd hℓm_not
        hfactor (r : ℤ) hq1 hchar
      rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
      have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 2
        (γ₁ := (ℓ : ℂ) - 1) (γ₂ := 0)
        (γ₃ := (((Fintype.card F : ℂ) + 1) / 2) * ((ℓ : ℂ) - 1) * ((m : ℂ) - 1))
        (γ₄ := -((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * ((ℓ : ℂ) - 1))
        (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
        (by simp [lpMatrixEntry]; ring) (by simp [lpMatrixEntry]; ring)
      rw [hdot, lpMatrix_mulVec_lpWeightVec_two hfactorR hqR hq1R hℓR hmR]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact hodd_le
    · by_cases hm : (m : ℤ) ∣ (r : ℤ)
      · have hℓ : ¬ (ℓ : ℤ) ∣ (r : ℤ) := by
          intro hℓr
          apply hq1
          have hq1' : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
            zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
          have hcop : IsCoprime (ℓ : ℤ) (m : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not)
          exact hq1' ▸ hcop.mul_dvd hℓr hm
        have hγ := gammaEigenvalues_steinbergTwist_case2 F hF hε hω hωε hℓ_prime hℓ_odd
          hfactor (r : ℤ) hm hℓ hchar
        rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
        have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 2
          (γ₁ := -1) (γ₂ := 0)
          (γ₃ := -(((Fintype.card F : ℂ) + 1) / 2) * ((m : ℂ) - 1))
          (γ₄ := (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2)
          (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
          (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
        rw [hdot, lpMatrix_mulVec_lpWeightVec_two hfactorR hqR hq1R hℓR hmR]
        simp only [← Complex.ofReal_neg, Complex.ofReal_re, abs_neg]; exact hinv_le
      · by_cases hhq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) ∣ (r : ℤ)
        · have hγ := gammaEigenvalues_steinbergTwist_case3 F hF hε hω hωε hℓ_prime hℓ_odd
            hfactor (r : ℤ) hhq hm hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 3
            (γ₁ := (ℓ : ℂ) - 1) (γ₂ := 0)
            (γ₃ := -(((Fintype.card F : ℂ) + 1) / 2) * ((ℓ : ℂ) - 1))
            (γ₄ := (((Fintype.card F : ℂ) - 1) / 2) * ((ℓ : ℂ) - 1))
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
            (by simp [lpMatrixEntry]; ring) (by simp [lpMatrixEntry]; ring)
          rw [hdot, lpMatrix_mulVec_lpWeightVec_three hfactorR hqR hq1R hℓR hmR]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact hodd_le
        · by_cases hhm : ((m / 2 : ℕ) : ℤ) ∣ (r : ℤ)
          · have hℓ : ¬ (ℓ : ℤ) ∣ (r : ℤ) := by
              intro hℓr
              apply hhq
              have h2m := two_dvd_of_card_sub_one_eq_mul_local F hF hℓ_odd hfactor
              have hdiv_eq : (((Fintype.card F - 1) / 2 : ℕ) : ℤ) =
                  (ℓ : ℤ) * ((m / 2 : ℕ) : ℤ) := by
                have hnat : (Fintype.card F - 1) / 2 = ℓ * (m / 2) := by
                  rw [hfactor, Nat.mul_div_assoc ℓ h2m]
                exact_mod_cast hnat
              have hcop : IsCoprime (ℓ : ℤ) ((m / 2 : ℕ) : ℤ) :=
                Int.isCoprime_iff_nat_coprime.mpr
                  ((hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not).coprime_dvd_right
                    (Nat.div_dvd_of_dvd h2m))
              exact hdiv_eq ▸ hcop.mul_dvd hℓr hhm
            have hγ := gammaEigenvalues_steinbergTwist_case4 F hF hε hω hωε hℓ_prime hℓ_odd
              hfactor (r : ℤ) hhm hm hℓ hchar
            rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
            have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 3
              (γ₁ := -1) (γ₂ := 0)
              (γ₃ := ((Fintype.card F : ℂ) + 1) / 2)
              (γ₄ := -(((Fintype.card F : ℂ) - 1) / 2))
              (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
              (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
            rw [hdot, lpMatrix_mulVec_lpWeightVec_three hfactorR hqR hq1R hℓR hmR]
            simp only [← Complex.ofReal_neg, Complex.ofReal_re, abs_neg]; exact hinv_le
          · have hγ := gammaEigenvalues_steinbergTwist_zero F hF hε hω hωε hℓ_prime hℓ_odd
              hfactor (r : ℤ) hhm hchar
            rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
            simp
  · by_cases hmu : (m : ℤ) ∣ (r : ℤ) + (s : ℤ)
    · by_cases hms : (m : ℤ) ∣ (s : ℤ)
      · have hmr : (m : ℤ) ∣ (r : ℤ) := (dvd_add_left hms).mp hmu
        by_cases hℓu : (ℓ : ℤ) ∣ (r : ℤ) + (s : ℤ)
        · have hγ := gammaEigenvalues_principalSeries_case1 F hε hω hℓ_prime hℓm_not hfactor
            (r : ℤ) (s : ℤ) hrs hmr hms hℓu hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 4
            (γ₁ := (ℓ : ℂ) - 1)
            (γ₂ := ((Fintype.card F : ℂ) - 1) * ((ℓ : ℂ) - 1))
            (γ₃ := (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1) * ((m : ℂ) - 1))
            (γ₄ := 0)
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry]; ring)
            (by simp [lpMatrixEntry]; ring) (by simp [lpMatrixEntry])
          rw [hdot, lpMatrix_mulVec_lpWeightVec_four hfactorR hqR hq1R hℓR hmR]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact hp4_odd_le
        · have hγ := gammaEigenvalues_principalSeries_case2 F hε hω hfactor
            (r : ℤ) (s : ℤ) hrs hmr hms hℓu hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 4
            (γ₁ := -1) (γ₂ := -((Fintype.card F : ℂ) - 1))
            (γ₃ := -(Fintype.card F : ℂ) * ((m : ℂ) - 1)) (γ₄ := 0)
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
          rw [hdot, lpMatrix_mulVec_lpWeightVec_four hfactorR hqR hq1R hℓR hmR]
          simp only [← Complex.ofReal_neg, Complex.ofReal_re, abs_neg]; exact hp4_even_le
      · by_cases hqu : (Fintype.card F - 1 : ℤ) ∣ (r : ℤ) + (s : ℤ)
        · have hγ := gammaEigenvalues_principalSeries_case3 F hε hω hfactor
            (r : ℤ) (s : ℤ) hrs hms hqu hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 5
            (γ₁ := (ℓ : ℂ) - 1)
            (γ₂ := ((Fintype.card F : ℂ) - 1) * ((ℓ : ℂ) - 1))
            (γ₃ := -(Fintype.card F : ℂ) * ((ℓ : ℂ) - 1))
            (γ₄ := 0)
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry]; ring)
            (by simp [lpMatrixEntry]; ring) (by simp [lpMatrixEntry])
          rw [hdot, lpMatrix_mulVec_lpWeightVec_five hfactorR hqR hq1R hℓR hmR]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact hodd_le
        · have hℓu : ¬ (ℓ : ℤ) ∣ (r : ℤ) + (s : ℤ) := by
            intro hℓu
            apply hqu
            have hq1' : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
              zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
            have hcop : IsCoprime (ℓ : ℤ) (m : ℤ) :=
              Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not)
            exact hq1' ▸ hcop.mul_dvd hℓu hmu
          have hγ := gammaEigenvalues_principalSeries_case4 F hε hω hfactor
            (r : ℤ) (s : ℤ) hrs hms hmu hℓu hchar
          rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
          have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 5
            (γ₁ := -1) (γ₂ := -((Fintype.card F : ℂ) - 1))
            (γ₃ := (Fintype.card F : ℂ)) (γ₄ := 0)
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
            (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
          rw [hdot, lpMatrix_mulVec_lpWeightVec_five hfactorR hqR hq1R hℓR hmR]
          simp only [← Complex.ofReal_neg, Complex.ofReal_re, abs_neg]; exact hinv_le
    · have hγ := gammaEigenvalues_principalSeries_zero F hε hω hfactor
        (r : ℤ) (s : ℤ) hrs hmu hchar
      rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
      simp
  · by_cases hq1 : (Fintype.card F - 1 : ℤ) ∣ (r : ℤ)
    · have hγ := gammaEigenvalues_cuspidal_case1 F hε hω hωε hℓ_prime hℓ_odd hfactor
        (r : ℤ) hr_cusp hq1 hchar
      rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
      have hdot := dot_lpWeightVec_of_eq_odd_row (q := Fintype.card F) (ℓ := ℓ) (m := m) 6
        (γ₁ := (ℓ : ℂ) - 1)
        (γ₂ := -((Fintype.card F : ℂ) + 1) * ((ℓ : ℂ) - 1))
        (γ₃ := 0)
        (γ₄ := (Fintype.card F : ℂ) * ((ℓ : ℂ) - 1))
        (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry]; ring)
        (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry]; ring)
      rw [hdot, lpMatrix_mulVec_lpWeightVec_six hfactorR hqR hq1R hℓR hmR]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact hodd_le
    · by_cases hm : (m : ℤ) ∣ (r : ℤ)
      · have hℓ : ¬ (ℓ : ℤ) ∣ (r : ℤ) := by
          intro hℓr
          apply hq1
          have hq1' : (Fintype.card F : ℤ) - 1 = (ℓ : ℤ) * (m : ℤ) := by
            zify [show 1 ≤ Fintype.card F from Fintype.card_pos] at hfactor; exact hfactor
          have hcop : IsCoprime (ℓ : ℤ) (m : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (hℓ_prime.coprime_iff_not_dvd.mpr hℓm_not)
          exact hq1' ▸ hcop.mul_dvd hℓr hm
        have hγ := gammaEigenvalues_cuspidal_case2 F hε hω hωε hℓ_prime hℓ_odd hfactor
          (r : ℤ) hr_cusp hm hℓ hchar
        rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
        have hdot := dot_lpWeightVec_of_eq_neg_row (q := Fintype.card F) (m := m) 6
          (γ₁ := -1) (γ₂ := (Fintype.card F : ℂ) + 1)
          (γ₃ := 0) (γ₄ := -(Fintype.card F : ℂ))
          (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
          (by simp [lpMatrixEntry]) (by simp [lpMatrixEntry])
        rw [hdot, lpMatrix_mulVec_lpWeightVec_six hfactorR hqR hq1R hℓR hmR]
        simp only [← Complex.ofReal_neg, Complex.ofReal_re, abs_neg]; exact hinv_le
      · have hγ := gammaEigenvalues_cuspidal_zero F hε hω hωε hℓ_prime hℓ_odd hfactor
          (r : ℤ) hr_cusp hm hchar
        rw [normalCayleyEigenvalue_normalizedWeight_eq_dot, hγ]
        simp

/-- `normalizedWeightedAdjMatrix` has constant row sum `ℓ - 1` (`Ã_G *ᵥ 1 = (ℓ - 1) • 1`). -/
theorem mulVec_normalizedWeightedAdjMatrix_const [DecidableEq F] (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    Matrix.mulVec (normalizedWeightedAdjMatrix F hε hω ℓ m) (fun _ ↦ (1 : ℝ)) =
      ((ℓ : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) := by
  have htriv_char : (Representation.trivial ℂ (GL (Fin 2) F) ℂ).character =
      ((TauCeti.GL2CharacterParam.linear (F := F) (E := Kq F ε) 1).classFunction :
        GL (Fin 2) F → ℂ) := by
    ext g
    simp [Representation.char_trivial, TauCeti.GL2CharacterParam.coe_classFunction_linear,
      TauCeti.character_GL2Linear]
  have heig := normalizedCayleyEigenvalue_eq_ell_sub_one F hε hω hF hωε hℓ_prime hℓ_odd
    hℓm_not hfactor htriv_char
  rw [SimpleGraph.normalCayleyEigenvalue_trivial] at heig
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_sub] at heig
  have hrow_sum : (∑ g : GL (Fin 2) F, normalizedCayleyWeight F hε hω ℓ m g) = (ℓ : ℝ) - 1 :=
    Complex.ofReal_injective heig
  dsimp only [normalizedWeightedAdjMatrix]
  rw [SimpleGraph.cayleyWeightMatrix_mulVec_const, hrow_sum]

/-- The unnormalized operator `unnormalizedWeightedAdjMatrix` acts on the all-ones vector with
eigenvalue `2 * m * |GL₂(F)| * (ℓ - 1)`, which is strictly larger than `ℓ - 1` (hence
`A_G *ᵥ 1 ≠ (ℓ - 1) • 1`). -/
theorem mulVec_unnormalizedWeightedAdjMatrix_const_and_ne [DecidableEq F]
    (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    Matrix.mulVec (unnormalizedWeightedAdjMatrix F hε hω ℓ m) (fun _ ↦ (1 : ℝ)) =
        (2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ) * ((ℓ : ℝ) - 1)) • (fun _ ↦ (1 : ℝ)) ∧
      2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ) * ((ℓ : ℝ) - 1) ≠ (ℓ : ℝ) - 1 ∧
      Matrix.mulVec (unnormalizedWeightedAdjMatrix F hε hω ℓ m) (fun _ ↦ (1 : ℝ)) ≠
        ((ℓ : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨hℓ3, hm2, _⟩ := factor_bounds_of_odd_card F hF hℓ_prime hℓ_odd hfactor
  have hmv : Matrix.mulVec (unnormalizedWeightedAdjMatrix F hε hω ℓ m) (fun _ ↦ (1 : ℝ)) =
      (2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ) * ((ℓ : ℝ) - 1)) • (fun _ ↦ (1 : ℝ)) := by
    rw [unnormalizedWeightedAdjMatrix_eq_smul_normalized, Matrix.smul_mulVec,
      mulVec_normalizedWeightedAdjMatrix_const F hε hω hF hωε hℓ_prime hℓ_odd hℓm_not hfactor,
      smul_smul]
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    linarith
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hcardR : (1 : ℝ) ≤ Nat.card (GL (Fin 2) F) := by exact_mod_cast Nat.card_pos
  have hscale_gt : (1 : ℝ) < 2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ) := by nlinarith
  have hval_ne : 2 * (m : ℝ) * (Nat.card (GL (Fin 2) F) : ℝ) * ((ℓ : ℝ) - 1) ≠ (ℓ : ℝ) - 1 := by
    nlinarith
  refine ⟨hmv, hval_ne, fun heq ↦ hval_ne ?_⟩
  have h1 := congrFun (hmv.symm.trans heq) 1
  simpa using h1

private lemma roots_normalizedWeightedAdjMatrix_cons_and_bound [DecidableEq F]
    (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    ∃ S : Multiset ℝ,
      (normalizedWeightedAdjMatrix F hε hω ℓ m).charpoly.roots = ((ℓ : ℝ) - 1) ::ₘ S ∧
      (∀ μ ∈ S, |μ| ≤ 1) ∧ (-1 : ℝ) ∈ S := by
  let _ : Invertible (Nat.card (GL (Fin 2) F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let e : Fin (Nat.card (ConjClasses (GL (Fin 2) F))) ≃
      TauCeti.GL2CharacterParam F (Kq F ε) :=
    (TauCeti.finEquivIrreducibleCharacters ℂ (GL (Fin 2) F)).trans
      (TauCeti.GL2CharacterParam.equivIrreducibleCharacters F (Kq F ε)).symm
  let i₀ : Fin (Nat.card (ConjClasses (GL (Fin 2) F))) :=
    e.symm (TauCeti.GL2CharacterParam.linear 1)
  let i₁ : Fin (Nat.card (ConjClasses (GL (Fin 2) F))) :=
    e.symm (TauCeti.GL2CharacterParam.linear (muChar F hε (m : ℤ)))
  have he_char : ∀ i,
      ((e i).classFunction : GL (Fin 2) F → ℂ) = TauCeti.irreducibleCharacter ℂ i := fun i ↦ by
    have h1 := TauCeti.GL2CharacterParam.coe_equivIrreducibleCharacters_apply (e i)
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (TauCeti.coe_finEquivIrreducibleCharacters_apply ℂ i)
  have he_deg : ∀ i, (e i).degree = TauCeti.characterDegree ℂ i := fun i ↦ by
    have h1 := congrFun (he_char i) 1
    rw [TauCeti.GL2CharacterParam.classFunction_apply_one, TauCeti.irreducibleCharacter_one] at h1
    exact Nat.cast_injective h1
  let wC : GL (Fin 2) F → ℂ := fun g ↦ (normalizedCayleyWeight F hε hω ℓ m g : ℂ)
  let S : Multiset ℝ :=
    ∑ i ∈ Finset.univ.erase i₀,
      Multiset.replicate (Module.finrank ℂ (Fin (TauCeti.characterDegree ℂ i) → ℂ) ^ 2)
        (SimpleGraph.normalCayleyEigenvalue wC (TauCeti.irreducibleRepresentation ℂ i)).re
  refine ⟨S, ?_, ?_, ?_⟩
  · dsimp only [normalizedWeightedAdjMatrix]
    rw [SimpleGraph.roots_charpoly_cayleyWeightMatrix_real (TauCeti.irreducibleRepresentation ℂ)
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
      (normalizedCayleyWeight_conj F hε hω ℓ m)
      (normalizedCayleyWeight_inv F hε hω ⟨m, hfactor⟩)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hdeg0 : TauCeti.characterDegree ℂ i₀ = 1 := by
      rw [← he_deg i₀]; simp [i₀, TauCeti.GL2CharacterParam.degree_linear]
    have hmul1 : TauCeti.characterDegree ℂ i₀ ^ 2 = 1 := by rw [hdeg0, one_pow]
    have heig0 : SimpleGraph.normalCayleyEigenvalue wC (TauCeti.irreducibleRepresentation ℂ i₀) =
        (ℓ : ℂ) - 1 := by
      refine normalizedCayleyEigenvalue_eq_ell_sub_one F hε hω hF hωε hℓ_prime hℓ_odd hℓm_not
        hfactor ?_
      rw [TauCeti.character_irreducibleRepresentation, ← he_char i₀]; simp [i₀]
    rw [Module.finrank_fin_fun, hmul1, heig0]
    simp [S, wC]
  · intro μ hμ
    rw [Multiset.mem_sum] at hμ
    obtain ⟨i, hi_mem, hi_rep⟩ := hμ
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi_mem).1
    have hp_ne : e i ≠ TauCeti.GL2CharacterParam.linear 1 := fun h ↦
      hi_ne (e.injective (h.trans (e.apply_symm_apply _).symm))
    rw [Multiset.eq_of_mem_replicate hi_rep]
    refine abs_re_normalizedCayleyEigenvalue_le_one F hε hω hF hωε hℓ_prime hℓ_odd hℓm_not
      hfactor (e i) hp_ne ?_
    rw [TauCeti.character_irreducibleRepresentation, he_char]
  · obtain ⟨hℓ3, _, _⟩ := factor_bounds_of_odd_card F hF hℓ_prime hℓ_odd hfactor
    have hi₁_ne : i₁ ≠ i₀ := by
      intro heq
      have hparam := congrArg e heq
      simp only [i₁, i₀, Equiv.apply_symm_apply, TauCeti.GL2CharacterParam.linear.injEq] at hparam
      have hne : muChar F hε (m : ℤ) ≠ 1 := by
        rw [← muChar_zero F hε]
        exact (isIrreducible_principalSeriesRep_iff F hε (m : ℤ) 0).mp
          (isIrreducible_principalSeriesRep_zero_of_factor F hε (by omega) hfactor)
      exact hne hparam
    have hdeg1 : TauCeti.characterDegree ℂ i₁ = 1 := by
      rw [← he_deg i₁]; simp [i₁, TauCeti.GL2CharacterParam.degree_linear]
    have hmul1' : TauCeti.characterDegree ℂ i₁ ^ 2 = 1 := by rw [hdeg1, one_pow]
    have heig1 : SimpleGraph.normalCayleyEigenvalue wC (TauCeti.irreducibleRepresentation ℂ i₁) =
        -1 := by
      refine normalizedCayleyEigenvalue_mu_m F hε hω hF hωε hℓ_prime hℓ_odd hℓm_not hfactor ?_
      rw [TauCeti.character_irreducibleRepresentation, ← he_char i₁]; simp [i₁]
    rw [Multiset.mem_sum]
    refine ⟨i₁, Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ i₁⟩, ?_⟩
    rw [Module.finrank_fin_fun, hmul1', heig1]
    simp

/-- The top eigenvalue `ℓ - 1` of `normalizedWeightedAdjMatrix` has algebraic multiplicity `1` in
its characteristic polynomial. -/
theorem count_ell_sub_one_roots_normalizedWeightedAdjMatrix [DecidableEq F]
    (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    Multiset.count ((ℓ : ℝ) - 1) (normalizedWeightedAdjMatrix F hε hω ℓ m).charpoly.roots = 1 := by
  classical
  obtain ⟨hℓ3, _, _⟩ := factor_bounds_of_odd_card F hF hℓ_prime hℓ_odd hfactor
  obtain ⟨S, hroots, hbound, _⟩ := roots_normalizedWeightedAdjMatrix_cons_and_bound F hε hω hF hωε
    hℓ_prime hℓ_odd hℓm_not hfactor
  have hnot_mem : ((ℓ : ℝ) - 1) ∉ S := by
    intro hmem
    have habs := hbound _ hmem
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    have hgt : (1 : ℝ) < |((ℓ : ℝ) - 1)| := by
      rw [abs_of_pos (by linarith)]
      linarith
    linarith
  rw [hroots, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot_mem, zero_add]

/-- `-1` is a root of the characteristic polynomial of `normalizedWeightedAdjMatrix`. -/
theorem neg_one_mem_roots_normalizedWeightedAdjMatrix [DecidableEq F]
    (hF : Odd (Fintype.card F))
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m) :
    (-1 : ℝ) ∈ (normalizedWeightedAdjMatrix F hε hω ℓ m).charpoly.roots := by
  obtain ⟨S, hroots, _, hmem⟩ := roots_normalizedWeightedAdjMatrix_cons_and_bound F hε hω hF hωε
    hℓ_prime hℓ_odd hℓm_not hfactor
  rw [hroots]
  exact Multiset.mem_cons_of_mem hmem

end WeightedCayleySpectrum

section HoffmanUpperBound

/-- For any finite field `F` of odd cardinality `q` with `q - 1 = ℓ * m` (`ℓ` an odd prime,
`¬ ℓ ∣ m`) and any two cross-`1`-intersecting subsets `S₁, S₂ ⊆ GL (Fin 2) F` with respect to
`principalSeriesRep F hε m 0`, `√(|S₁| * |S₂|) ≤ |GL₂(F)| / ℓ`. -/
theorem sqrt_ncard_mul_le_div_of_crossIntersecting (F : Type) [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) {ε : Fˣ} (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε)
    {ℓ m : ℕ} (hℓ_prime : Nat.Prime ℓ) (hℓ_odd : Odd ℓ) (hℓm_not : ¬ ℓ ∣ m)
    (hfactor : Fintype.card F - 1 = ℓ * m)
    {S₁ S₂ : Set (GL (Fin 2) F)}
    (hcross : CrossIntersecting (principalSeriesRep F hε (m : ℤ) 0) 1 S₁ S₂) :
    Real.sqrt ((S₁.ncard : ℝ) * (S₂.ncard : ℝ)) ≤
      (Nat.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ) := by
  classical
  have : Fact (¬ IsSquare (ε : F)) := fact_not_isSquare_generator hF hε
  obtain ⟨ω, hω, hωε⟩ := exists_generator_norm_eq hε
  obtain ⟨hℓ3, _, _⟩ := factor_bounds_of_odd_card F hF hℓ_prime hℓ_odd hfactor
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hr_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    linarith
  let W := normalizedWeightedAdjMatrix F hε hω ℓ m
  have hW_mem := normalizedWeightedAdjMatrix_mem_weightedAdjSet F hε hω hωε hℓ_prime hℓ_odd
    hℓm_not hfactor
  have hrow : Matrix.mulVec W (fun _ ↦ (1 : ℝ)) = ((ℓ : ℝ) - 1) • (fun _ ↦ (1 : ℝ)) :=
    mulVec_normalizedWeightedAdjMatrix_const F hε hω hF hωε hℓ_prime hℓ_odd hℓm_not hfactor
  obtain ⟨S, hroots_eq, hS_bound, _⟩ := roots_normalizedWeightedAdjMatrix_cons_and_bound F hε hω
    hF hωε hℓ_prime hℓ_odd hℓm_not hfactor
  have hroots : ∀ μ ∈ W.charpoly.roots.erase ((ℓ : ℝ) - 1), |μ| ≤ 1 := by
    dsimp only [W]
    rw [hroots_eq, Multiset.erase_cons_head]
    exact hS_bound
  have hfin : 1 ≤ Module.finrank ℂ (principalSeriesSubspace F hε (m : ℤ) 0) := by
    rw [finrank_principalSeriesSubspace]
    omega
  have hnot_adj : ∀ g₁ ∈ S₁.toFinset, ∀ g₂ ∈ S₂.toFinset,
      ¬ (SimpleGraph.mulCayley
        (derangementSet (principalSeriesRep F hε (m : ℤ) 0) 1)).Adj g₁ g₂ := by
    intro g₁ hg₁ g₂ hg₂
    exact (crossIntersecting_iff_not_adj_mulCayley hfin S₁ S₂).mp hcross
      g₁ (Set.mem_toFinset.mp hg₁) g₂ (Set.mem_toFinset.mp hg₂)
  have hhoff := SimpleGraph.weighted_hoffman_cross_le_of_roots_charpoly_erase
    hW_mem hrow hr_pos zero_le_one hroots hnot_adj
  have hn_pos : (0 : ℝ) < Fintype.card (GL (Fin 2) F) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : Real.sqrt (((S₁.toFinset.card : ℝ) / Fintype.card (GL (Fin 2) F)) *
        ((S₂.toFinset.card : ℝ) / Fintype.card (GL (Fin 2) F))) =
      Real.sqrt ((S₁.toFinset.card : ℝ) * (S₂.toFinset.card : ℝ)) /
        Fintype.card (GL (Fin 2) F) := by
    rw [div_mul_div_comm, ← sq,
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), Real.sqrt_sq hn_pos.le]
  rw [hsqrt, div_le_iff₀ hn_pos] at hhoff
  have hsub_add : ((ℓ : ℝ) - 1) + 1 = (ℓ : ℝ) := by ring
  rw [hsub_add] at hhoff
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
  calc
    Real.sqrt ((S₁.toFinset.card : ℝ) * (S₂.toFinset.card : ℝ))
        ≤ 1 / (ℓ : ℝ) * (Fintype.card (GL (Fin 2) F) : ℝ) := hhoff
    _ = (Fintype.card (GL (Fin 2) F) : ℝ) / (ℓ : ℝ) := by ring

end HoffmanUpperBound

end Papers.arxiv_2604_01953
