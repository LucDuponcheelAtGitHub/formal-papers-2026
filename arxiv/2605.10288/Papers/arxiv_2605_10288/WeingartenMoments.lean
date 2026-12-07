module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.SubspaceOperators

/-!
# Fourth-Moment Weingarten Projection Identity and Bias-Correction Coefficients

This module formalizes the fourth-moment Weingarten expectation identity for lifted scaled Haar
projectors on orthogonal groups, its multilayer product-Haar slice corollary, and the self-layer
Rademacher-probe bias-correction coefficients (`corrCoeffA`, `corrCoeffB`, `corrCoeffC`), their
closed rational forms, exact linear-system inversion identity, and universal rank-independent bounds
from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel
Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `Papers.arxiv_2605_10288.weingartenA`, `Papers.arxiv_2605_10288.weingartenB`: the fourth-order
  Weingarten projection moment constants $a_\ell$ and $b_\ell$.
* `Papers.arxiv_2605_10288.weingartenA_sub_two_weingartenB`,
  `Papers.arxiv_2605_10288.weingartenA_sub_two_weingartenB_pos`: closed form and positivity of
  $a_\ell - 2 b_\ell = \frac{m_\ell(r_\ell - 1)}{r_\ell(m_\ell - 1)}$ for $2 \le r_\ell \le m_\ell$.
* `Papers.arxiv_2605_10288.planeReflectionMatrix`,
  `Papers.arxiv_2605_10288.orthogonalPlaneReflection`: $45^\circ$ coordinate-plane reflections in
  $O(m)$ used to solve the fourth-moment symmetry system.
* `Papers.arxiv_2605_10288.integral_liftedHaarProj_entry_mul_entry`,
  `Papers.arxiv_2605_10288.integral_liftedHaarProj_mul_liftedHaarProj`,
  `Papers.arxiv_2605_10288.integral_haarLayerMeasure_diag_mul`: entrywise, single-layer matrix,
  and multilayer slice forms of the Weingarten fourth-moment identity
  $\mathbb{E}[Q_\ell A Q_\ell] = (a_\ell - b_\ell) A + b_\ell A^\top + (b_\ell \mathrm{tr}(A)) I$.
* `Papers.arxiv_2605_10288.corrCoeffA`, `Papers.arxiv_2605_10288.corrCoeffB`,
  `Papers.arxiv_2605_10288.corrCoeffC`: self-layer bias-correction coefficients $c_A, c_B, c_C$.
* `Papers.arxiv_2605_10288.corrCoeffC_eq`, `Papers.arxiv_2605_10288.corrCoeffB_eq`,
  `Papers.arxiv_2605_10288.corrCoeffA_sub_corrCoeffB`,
  `Papers.arxiv_2605_10288.one_div_weingartenA`,
  `Papers.arxiv_2605_10288.corrHVP_linear_comb_eq`: closed rational forms and equivalence with the
  three-term `CorrHVP` estimator formula.
* `Papers.arxiv_2605_10288.corrCoeff_linear_inversion`: exact algebraic inversion recovering $X$
  from $((a - b) X + b X^\sharp + b C, b X + (a - b) X^\sharp + b C, C)$.
* `Papers.arxiv_2605_10288.corrCoeffA_pos`, `Papers.arxiv_2605_10288.corrCoeffA_le_three`,
  `Papers.arxiv_2605_10288.corrCoeffB_nonneg`, `Papers.arxiv_2605_10288.corrCoeffB_le_one`,
  `Papers.arxiv_2605_10288.corrCoeffC_nonneg`, `Papers.arxiv_2605_10288.corrCoeffC_le_half`:
  universal rank-independent bounds $0 < c_A \le 3$, $0 \le c_B \le 1$, and $0 \le c_C \le 1/2$ for
  all $2 \le r \le m$.

## Source correspondence

* Lemma 2(ii) `\label{lem:projection_moments_matrix}`, `\label{eq:a_minus_2b}` (lines 1091–1097,
  1138–1182) ↔ `weingartenA`,
  `weingartenB`, `weingartenA_sub_two_weingartenB`, `weingartenA_sub_two_weingartenB_pos`,
  `integral_liftedHaarProj_entry_mul_entry`, `integral_liftedHaarProj_mul_liftedHaarProj`,
  `integral_haarLayerMeasure_diag_mul`.
* Single-layer and multilayer bias-corrected HVP coefficients `\label{eq:single_unbiased_estimator}`
  (line 415), self-layer linear inversion `\label{eq:self_corrected_unbiased_active}` (lines
  1439–1453), and variance-bound coefficients (lines 1633–1648) ↔ `corrCoeffA`, `corrCoeffB`,
  `corrCoeffC`, `corrCoeffC_eq`, `corrCoeffB_eq`, `corrCoeffA_sub_corrCoeffB`,
  `corrHVP_linear_comb_eq`, `corrCoeff_linear_inversion`, `corrCoeffA_le_three`,
  `corrCoeffB_le_one`, `corrCoeffC_le_half`.

## Formalization Notes

* None in this module. Consistent with `\label{as:A3}`, the rank condition $2 \le r_\ell \le m_\ell$
  is stated explicitly whenever dividing by $r_\ell - 1$, $m_\ell - 1$, or $a_\ell - 2 b_\ell$.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10288

open MeasureTheory Metric Module Set InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Part 1: Fourth-Moment Weingarten Identity -/

/-- The first Weingarten projection moment constant
$a_\ell = \frac{m_\ell(m_\ell r_\ell + m_\ell - 2)}{r_\ell(m_\ell - 1)(m_\ell + 2)}$. -/
@[expose]
def weingartenA (m r : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2) / ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2))

theorem weingartenA_def (m r : ℕ) :
    weingartenA m r =
      (m : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2) /
        ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2)) := (rfl)

/-- The second Weingarten projection moment constant
$b_\ell = \frac{m_\ell(m_\ell - r_\ell)}{r_\ell(m_\ell - 1)(m_\ell + 2)}$. -/
@[expose]
def weingartenB (m r : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - (r : ℝ)) / ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2))

theorem weingartenB_def (m r : ℕ) :
    weingartenB m r =
      (m : ℝ) * ((m : ℝ) - (r : ℝ)) / ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2)) := (rfl)

/-- Algebraic expression for $a_\ell - b_\ell$. -/
theorem weingartenA_sub_weingartenB (m r : ℕ) :
    weingartenA m r - weingartenB m r =
      (m : ℝ) * ((m : ℝ) * (r : ℝ) + (r : ℝ) - 2) /
        ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2)) := by
  unfold weingartenA weingartenB; ring

private theorem weingarten_denoms_pos {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    0 < (r : ℝ) ∧ 0 < (m : ℝ) ∧ 0 < (r : ℝ) - 1 ∧ 0 < (m : ℝ) - 1 ∧
      0 < (m : ℝ) + 2 ∧ 0 < (m : ℝ) * (r : ℝ) + (m : ℝ) - 2 := by
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hr2 hr
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  nlinarith

/-- For $2 \le r \le m$, $a_\ell - 2 b_\ell = \frac{m_\ell(r_\ell - 1)}{r_\ell(m_\ell - 1)}$. -/
theorem weingartenA_sub_two_weingartenB {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    weingartenA m r - 2 * weingartenB m r =
      (m : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((m : ℝ) - 1)) := by
  obtain ⟨hr0, _, _, hm1, hm2, _⟩ := weingarten_denoms_pos hr2 hr
  have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := hm2.ne'
  unfold weingartenA weingartenB; field_simp; ring

/-- For $2 \le r \le m$, $0 < a_\ell - 2 b_\ell$. -/
theorem weingartenA_sub_two_weingartenB_pos {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    0 < weingartenA m r - 2 * weingartenB m r := by
  rw [weingartenA_sub_two_weingartenB hr2 hr]
  obtain ⟨hr0, hm0, hr1, hm1, _, _⟩ := weingarten_denoms_pos hr2 hr
  positivity

/-- For $2 \le r \le m$, the second Weingarten constant satisfies $0 \le b_\ell$. -/
theorem weingartenB_nonneg {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : 0 ≤ weingartenB m r := by
  unfold weingartenB
  obtain ⟨hr0, hm0, _, hm1, hm2, _⟩ := weingarten_denoms_pos hr2 hr
  have hrm_cast : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
  have hm_sub : (0 : ℝ) ≤ (m : ℝ) - (r : ℝ) := by linarith
  positivity

/-- For $2 \le r \le m$, the first Weingarten constant satisfies $0 < a_\ell$. -/
theorem weingartenA_pos {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : 0 < weingartenA m r := by
  linarith [weingartenA_sub_two_weingartenB_pos hr2 hr, weingartenB_nonneg hr2 hr]

private theorem integral_liftedHaarProj_mul_eq_smul {m r : ℕ} (hr : r ≤ m) (i a b j : Fin m) :
    ∫ O, liftedHaarProj hr O i a * liftedHaarProj hr O b j ∂Matrix.orthogonalHaarProb m =
      ((m : ℝ) / (r : ℝ)) ^ 2 *
        ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j
          ∂Matrix.orthogonalHaarProb m := by
  have hs : ∀ O, liftedHaarProj hr O i a * liftedHaarProj hr O b j =
      ((m : ℝ) / (r : ℝ)) ^ 2 *
        (unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j) := fun O ↦ by
    rw [liftedHaarProj_eq_smul_unscaledLiftedHaarProj, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hs]; exact integral_const_mul _ _

private theorem integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign {m r : ℕ} (hr : r ≤ m)
    {k i a b j : Fin m} (h : diagSign k i * diagSign k a * diagSign k b * diagSign k j = -1) :
    ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j
      ∂Matrix.orthogonalHaarProb m = 0 := by
  have hinv := integral_conj_unscaledLiftedHaarProj hr
    (TauCeti.orthogonalDiagonalReflection ℝ k) (fun M ↦ M i a * M b j)
  have hpoint : ∀ O,
      ((TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin m) (Fin m) ℝ) *
          unscaledLiftedHaarProj hr O *
          (TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin m) (Fin m) ℝ)ᵀ) i a *
        ((TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin m) (Fin m) ℝ) *
          unscaledLiftedHaarProj hr O *
          (TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin m) (Fin m) ℝ)ᵀ) b j =
      -(unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j) := fun O ↦ by
    rw [conj_orthogonalDiagonalReflection_apply, conj_orthogonalDiagonalReflection_apply]
    linear_combination unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j * h
  simp_rw [hpoint] at hinv; rw [integral_neg] at hinv; linarith

private theorem integral_unscaledLiftedHaarProj_mul_perm {m r : ℕ} (hr : r ≤ m)
    (σ : Equiv.Perm (Fin m)) (i a b j : Fin m) :
    ∫ O, unscaledLiftedHaarProj hr O (σ i) (σ a) * unscaledLiftedHaarProj hr O (σ b) (σ j)
      ∂Matrix.orthogonalHaarProb m =
    ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j
      ∂Matrix.orthogonalHaarProb m := by
  let V : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨Equiv.Perm.permMatrix ℝ σ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  have hinv := integral_conj_unscaledLiftedHaarProj hr V (fun M ↦ M i a * M b j)
  have hpoint : ∀ O,
      ((V : Matrix (Fin m) (Fin m) ℝ) * unscaledLiftedHaarProj hr O *
          (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) i a *
        ((V : Matrix (Fin m) (Fin m) ℝ) * unscaledLiftedHaarProj hr O *
          (V : Matrix (Fin m) (Fin m) ℝ)ᵀ) b j =
      unscaledLiftedHaarProj hr O (σ i) (σ a) *
        unscaledLiftedHaarProj hr O (σ b) (σ j) := fun O ↦ by
    change (Equiv.Perm.permMatrix ℝ σ * unscaledLiftedHaarProj hr O *
        (Equiv.Perm.permMatrix ℝ σ)ᵀ) i a *
      (Equiv.Perm.permMatrix ℝ σ * unscaledLiftedHaarProj hr O *
        (Equiv.Perm.permMatrix ℝ σ)ᵀ) b j = _
    rw [conj_permMatrix_apply, conj_permMatrix_apply]
  simp_rw [hpoint] at hinv; exact hinv

private theorem sum_pair_of_eq_zero {m : ℕ} {i b : Fin m} (hib : i ≠ b) (f : Fin m → ℝ)
    (hf : ∀ k, k ≠ i → k ≠ b → f k = 0) : ∑ k : Fin m, f k = f i + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, b} : Finset (Fin m))), Finset.sum_pair hib]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hf k hk.1 hk.2

/-- Symmetric $45^\circ$ plane reflection matrix in the $(i, b)$ coordinate plane ($i \ne b$). -/
def planeReflectionMatrix {m : ℕ} (i b : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  fun k l ↦
    if (k = i ∧ l = i) ∨ (k = i ∧ l = b) ∨ (k = b ∧ l = i) then √(1 / 2)
    else if k = b ∧ l = b then -√(1 / 2)
    else if k = l then 1
    else 0

@[simp]
private theorem transpose_planeReflectionMatrix {m : ℕ} (i b : Fin m) :
    (planeReflectionMatrix i b)ᵀ = planeReflectionMatrix i b := by
  ext k l; simp only [Matrix.transpose_apply, planeReflectionMatrix]; grind

private theorem planeReflectionMatrix_row_first {m : ℕ} {i b : Fin m} (hib : i ≠ b) (l : Fin m) :
    planeReflectionMatrix i b i l =
      if l = i then √(1 / 2) else if l = b then √(1 / 2) else 0 := by
  simp only [planeReflectionMatrix]; grind

private theorem planeReflectionMatrix_row_second {m : ℕ} {i b : Fin m} (hib : i ≠ b) (l : Fin m) :
    planeReflectionMatrix i b b l =
      if l = i then √(1 / 2) else if l = b then -√(1 / 2) else 0 := by
  simp only [planeReflectionMatrix]; grind

private theorem planeReflectionMatrix_row_other {m : ℕ} {i b k : Fin m}
    (hki : k ≠ i) (hkb : k ≠ b) (l : Fin m) :
    planeReflectionMatrix i b k l = if k = l then 1 else 0 := by
  simp only [planeReflectionMatrix]; grind

private theorem planeReflectionMatrix_mul_apply_first {m : ℕ} {i b : Fin m} (hib : i ≠ b)
    (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) :
    (planeReflectionMatrix i b * M) i l = √(1 / 2) * M i l + √(1 / 2) * M b l := by
  rw [Matrix.mul_apply, sum_pair_of_eq_zero hib]
  · simp [planeReflectionMatrix_row_first hib, hib.symm]
  · intro k hki hkb; simp [planeReflectionMatrix_row_first hib, hki, hkb]

private theorem planeReflectionMatrix_mul_apply_second {m : ℕ} {i b : Fin m} (hib : i ≠ b)
    (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) :
    (planeReflectionMatrix i b * M) b l = √(1 / 2) * M i l - √(1 / 2) * M b l := by
  rw [Matrix.mul_apply, sum_pair_of_eq_zero hib]
  · simp [planeReflectionMatrix_row_second hib, hib.symm]; ring
  · intro k hki hkb; simp [planeReflectionMatrix_row_second hib, hki, hkb]

private theorem planeReflectionMatrix_mul_apply_other {m : ℕ} {i b k : Fin m}
    (hki : k ≠ i) (hkb : k ≠ b) (M : Matrix (Fin m) (Fin m) ℝ) (l : Fin m) :
    (planeReflectionMatrix i b * M) k l = M k l := by
  rw [Matrix.mul_apply]; simp [planeReflectionMatrix_row_other hki hkb]

private theorem planeReflectionMatrix_mul_self {m : ℕ} {i b : Fin m} (hib : i ≠ b) :
    planeReflectionMatrix i b * planeReflectionMatrix i b = 1 := by
  have hsqrt : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by positivity)
  ext k l
  by_cases hki : k = i
  · subst hki
    rw [planeReflectionMatrix_mul_apply_first hib, planeReflectionMatrix_row_first hib,
      planeReflectionMatrix_row_second hib, Matrix.one_apply]
    by_cases hli : l = k
    · subst hli; simp only [↓reduceIte]; linarith
    · by_cases hlb : l = b
      · subst hlb; simp only [hib, hib.symm, ↓reduceIte]; ring
      · have hkl : ¬(k = l) := fun h ↦ hli h.symm
        simp only [hli, hlb, hkl, ↓reduceIte]; ring
  · by_cases hkb : k = b
    · subst hkb
      rw [planeReflectionMatrix_mul_apply_second hib, planeReflectionMatrix_row_first hib,
        planeReflectionMatrix_row_second hib, Matrix.one_apply]
      by_cases hli : l = i
      · subst hli; simp only [hib.symm, ↓reduceIte]; ring
      · by_cases hlb : l = k
        · subst hlb; simp only [hki, ↓reduceIte]; linarith
        · have hkl : ¬(k = l) := fun h ↦ hlb h.symm
          simp only [hli, hlb, hkl, ↓reduceIte]; ring
    · rw [planeReflectionMatrix_mul_apply_other hki hkb,
        planeReflectionMatrix_row_other hki hkb, Matrix.one_apply]

/-- Bundled element of `Matrix.orthogonalGroup (Fin m) ℝ` corresponding to
`planeReflectionMatrix i b` for $i \ne b$. -/
def orthogonalPlaneReflection {m : ℕ} {i b : Fin m} (hib : i ≠ b) :
    Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨planeReflectionMatrix i b, by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_planeReflectionMatrix]
    exact planeReflectionMatrix_mul_self hib⟩

@[simp]
theorem coe_orthogonalPlaneReflection {m : ℕ} {i b : Fin m} (hib : i ≠ b) :
    (orthogonalPlaneReflection hib : Matrix (Fin m) (Fin m) ℝ) = planeReflectionMatrix i b := (rfl)

private theorem conj_orthogonalPlaneReflection_diag_apply {m : ℕ} {i b : Fin m} (hib : i ≠ b)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ x y, M x y = M y x) :
    ((orthogonalPlaneReflection hib : Matrix (Fin m) (Fin m) ℝ) * M *
        (orthogonalPlaneReflection hib : Matrix (Fin m) (Fin m) ℝ)ᵀ) i i =
      (M i i + M b b + 2 * M i b) / 2 := by
  have hsqrt : √(1 / 2 : ℝ) * √(1 / 2 : ℝ) = 1 / 2 := Real.mul_self_sqrt (by positivity)
  have hcol : ∀ x, (M * planeReflectionMatrix i b) x i =
      √(1 / 2) * M x i + √(1 / 2) * M x b := fun x ↦ by
    rw [Matrix.mul_apply, sum_pair_of_eq_zero hib]
    · have h1 : planeReflectionMatrix i b i i = √(1 / 2) := by
        simpa using planeReflectionMatrix_row_first hib i
      have h2 : planeReflectionMatrix i b b i = √(1 / 2) := by
        simpa [hib.symm] using planeReflectionMatrix_row_second hib i
      rw [h1, h2]; ring
    · intro k hki hkb
      have h0 : planeReflectionMatrix i b k i = 0 := by
        simpa [hki] using planeReflectionMatrix_row_other hki hkb i
      rw [h0, mul_zero]
  rw [coe_orthogonalPlaneReflection, transpose_planeReflectionMatrix, Matrix.mul_assoc,
    planeReflectionMatrix_mul_apply_first hib, hcol i, hcol b, hM b i]
  calc
    √(1 / 2) * (√(1 / 2) * M i i + √(1 / 2) * M i b) +
        √(1 / 2) * (√(1 / 2) * M i b + √(1 / 2) * M b b) =
      (√(1 / 2) * √(1 / 2)) * (M i i + M b b + 2 * M i b) := by ring
    _ = (M i i + M b b + 2 * M i b) / 2 := by rw [hsqrt]; ring

private theorem unscaledLiftedHaarProj_moment_trace_rel {m r : ℕ} (hr : r ≤ m)
    {i b : Fin m} (hib : i ≠ b) :
    (∫ O, unscaledLiftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m) +
      ((m : ℝ) - 1) *
        (∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b b
          ∂Matrix.orthogonalHaarProb m) = (r : ℝ) ^ 2 / (m : ℝ) := by
  have hm1 : 1 ≤ m := Fin.pos i
  have hsum : ∑ a : Fin m,
      (∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O a a
        ∂Matrix.orthogonalHaarProb m) = (r : ℝ) ^ 2 / (m : ℝ) := by
    rw [← integral_finsetSum Finset.univ (fun a _ ↦
      integrable_of_continuous_on_compact (by fun_prop))]
    have hpoint : ∀ O,
        (∑ a : Fin m, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O a a) =
          (r : ℝ) * unscaledLiftedHaarProj hr O i i := fun O ↦ by
      rw [← Finset.mul_sum, sum_diag_unscaledLiftedHaarProj hr, mul_comm]
    simp_rw [hpoint]; rw [integral_const_mul, integral_unscaledLiftedHaarProj_diag hr i]; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum
  have herase : ∑ a ∈ Finset.univ.erase i,
      (∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O a a
        ∂Matrix.orthogonalHaarProb m) =
      ((m : ℝ) - 1) *
        (∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b b
          ∂Matrix.orthogonalHaarProb m) := by
    rw [Finset.sum_congr rfl fun a ha ↦ by
      have h := integral_unscaledLiftedHaarProj_mul_perm hr (Equiv.swap b a) i i b b
      have hi : Equiv.swap b a i = i :=
        Equiv.swap_apply_of_ne_of_ne hib (Finset.ne_of_mem_erase ha).symm
      simpa [hi] using h]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
  rw [herase] at hsum; simp_rw [← sq] at hsum; exact hsum

private theorem unscaledLiftedHaarProj_moment_idem_rel {m r : ℕ} (hr : r ≤ m)
    {i b : Fin m} (hib : i ≠ b) :
    (∫ O, unscaledLiftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m) +
      ((m : ℝ) - 1) *
        (∫ O, unscaledLiftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m) =
      (r : ℝ) / (m : ℝ) := by
  have hm1 : 1 ≤ m := Fin.pos i
  have hsum : ∑ a : Fin m,
      (∫ O, unscaledLiftedHaarProj hr O i a ^ 2 ∂Matrix.orthogonalHaarProb m) =
      (r : ℝ) / (m : ℝ) := by
    rw [← integral_finsetSum Finset.univ (fun a _ ↦
      integrable_of_continuous_on_compact (by fun_prop))]
    simp_rw [sum_sq_unscaledLiftedHaarProj hr]; exact integral_unscaledLiftedHaarProj_diag hr i
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum
  have herase : ∑ a ∈ Finset.univ.erase i,
      (∫ O, unscaledLiftedHaarProj hr O i a ^ 2 ∂Matrix.orthogonalHaarProb m) =
      ((m : ℝ) - 1) *
        (∫ O, unscaledLiftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m) := by
    have hcongr : ∀ a ∈ Finset.univ.erase i,
        ∫ O, unscaledLiftedHaarProj hr O i a ^ 2 ∂Matrix.orthogonalHaarProb m =
          ∫ O, unscaledLiftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m := fun a ha ↦ by
      have h := integral_unscaledLiftedHaarProj_mul_perm hr (Equiv.swap b a) i b i b
      have hi : Equiv.swap b a i = i :=
        Equiv.swap_apply_of_ne_of_ne hib (Finset.ne_of_mem_erase ha).symm
      simp_rw [sq]; simpa [hi] using h
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
  rw [herase] at hsum; exact hsum

private theorem unscaledLiftedHaarProj_moment_plane_rel {m r : ℕ} (hr : r ≤ m)
    {i b : Fin m} (hib : i ≠ b) :
    ∫ O, unscaledLiftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m =
      (∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b b
        ∂Matrix.orthogonalHaarProb m) +
      2 * (∫ O, unscaledLiftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m) := by
  have hinv := integral_conj_unscaledLiftedHaarProj hr
    (orthogonalPlaneReflection hib) (fun M ↦ M i i ^ 2)
  have hpoint : ∀ O,
      (((orthogonalPlaneReflection hib : Matrix (Fin m) (Fin m) ℝ) *
          unscaledLiftedHaarProj hr O *
          (orthogonalPlaneReflection hib : Matrix (Fin m) (Fin m) ℝ)ᵀ) i i) ^ 2 =
      ((1 / 4 : ℝ) * unscaledLiftedHaarProj hr O i i ^ 2 +
        (1 / 4 : ℝ) * unscaledLiftedHaarProj hr O b b ^ 2) +
      ((1 / 2 : ℝ) * (unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b b) +
        unscaledLiftedHaarProj hr O i b ^ 2) +
      (unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O i b +
        unscaledLiftedHaarProj hr O b b * unscaledLiftedHaarProj hr O i b) := fun O ↦ by
    rw [conj_orthogonalPlaneReflection_diag_apply hib _ (unscaledLiftedHaarProj_symm hr O)]; ring
  simp_rw [hpoint] at hinv
  have hdiag : ∫ O, unscaledLiftedHaarProj hr O b b ^ 2 ∂Matrix.orthogonalHaarProb m =
      ∫ O, unscaledLiftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m := by
    simpa [sq] using integral_unscaledLiftedHaarProj_mul_perm hr (Equiv.swap i b) i i i i
  have hoff1 : ∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O i b
      ∂Matrix.orthogonalHaarProb m = 0 := by
    refine integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign hr (k := b) ?_
    rw [diagSign_of_ne hib, diagSign_self]; ring
  have hoff2 : ∫ O, unscaledLiftedHaarProj hr O b b * unscaledLiftedHaarProj hr O i b
      ∂Matrix.orthogonalHaarProb m = 0 := by
    refine integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign hr (k := i) ?_
    rw [diagSign_of_ne hib.symm, diagSign_self]; ring
  repeat rw [integral_add
    (integrable_of_continuous_on_compact (by fun_prop))
    (integrable_of_continuous_on_compact (by fun_prop))] at hinv
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hdiag, hoff1, hoff2] at hinv
  linarith

/-- Closed-form fourth moment $\mathbb{E}[(P_\ell P_\ell^\top)_{i b}^2] = b_\ell$ for $i \ne b$. -/
theorem integral_liftedHaarProj_sq_offDiag {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m)
    {i b : Fin m} (hib : i ≠ b) :
    ∫ O, liftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m = weingartenB m r := by
  have h1 := unscaledLiftedHaarProj_moment_trace_rel hr hib
  have h2 := unscaledLiftedHaarProj_moment_idem_rel hr hib
  have h3 := unscaledLiftedHaarProj_moment_plane_rel hr hib
  obtain ⟨hr0, hm0, _, hm1, hm2, _⟩ := weingarten_denoms_pos hr2 hr
  have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hm_add_ne : (m : ℝ) + 2 ≠ 0 := hm2.ne'
  set α := ∫ O, unscaledLiftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m
  set β := ∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b b
    ∂Matrix.orthogonalHaarProb m
  set γ := ∫ O, unscaledLiftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m
  have hγ : ((m : ℝ) - 1) * ((m : ℝ) + 2) * γ =
      (r : ℝ) * ((m : ℝ) - (r : ℝ)) / (m : ℝ) := by
    have h_elim : ((m : ℝ) - 1) * ((m : ℝ) + 2) * γ =
        (m : ℝ) * (α + ((m : ℝ) - 1) * γ) - (α + ((m : ℝ) - 1) * β) -
          ((m : ℝ) - 1) * (α - (β + 2 * γ)) := by ring
    have h3' : α - (β + 2 * γ) = 0 := by linarith
    rw [h_elim, h1, h2, h3']; field_simp; ring
  simp_rw [sq, integral_liftedHaarProj_mul_eq_smul hr i b i b, ← sq]
  change ((m : ℝ) / (r : ℝ)) ^ 2 * γ = weingartenB m r
  rw [weingartenB_def]
  apply mul_left_cancel₀ (mul_ne_zero hm1_ne hm_add_ne)
  calc
    ((m : ℝ) - 1) * ((m : ℝ) + 2) * (((m : ℝ) / (r : ℝ)) ^ 2 * γ) =
        ((m : ℝ) / (r : ℝ)) ^ 2 * (((m : ℝ) - 1) * ((m : ℝ) + 2) * γ) := by ring
    _ = ((m : ℝ) / (r : ℝ)) ^ 2 * ((r : ℝ) * ((m : ℝ) - (r : ℝ)) / (m : ℝ)) := by rw [hγ]
    _ = ((m : ℝ) - 1) * ((m : ℝ) + 2) *
        ((m : ℝ) * ((m : ℝ) - (r : ℝ)) /
          ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2))) := by field_simp

/-- Closed-form fourth moment $\mathbb{E}[(P_\ell P_\ell^\top)_{i i} (P_\ell P_\ell^\top)_{b b}] =
a_\ell - b_\ell$ for $i \ne b$. -/
theorem integral_liftedHaarProj_diag_mul_diag_of_ne {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m)
    {i b : Fin m} (hib : i ≠ b) :
    ∫ O, liftedHaarProj hr O i i * liftedHaarProj hr O b b ∂Matrix.orthogonalHaarProb m =
      weingartenA m r - weingartenB m r := by
  have h1 := unscaledLiftedHaarProj_moment_trace_rel hr hib
  have h2 := unscaledLiftedHaarProj_moment_idem_rel hr hib
  have h3 := unscaledLiftedHaarProj_moment_plane_rel hr hib
  obtain ⟨hr0, hm0, _, hm1, hm2, _⟩ := weingarten_denoms_pos hr2 hr
  have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hm_add_ne : (m : ℝ) + 2 ≠ 0 := hm2.ne'
  set α := ∫ O, unscaledLiftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m
  set β := ∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b b
    ∂Matrix.orthogonalHaarProb m
  set γ := ∫ O, unscaledLiftedHaarProj hr O i b ^ 2 ∂Matrix.orthogonalHaarProb m
  have hβ : ((m : ℝ) - 1) * ((m : ℝ) + 2) * β =
      (r : ℝ) * ((m : ℝ) * (r : ℝ) + (r : ℝ) - 2) / (m : ℝ) := by
    have h_elim : ((m : ℝ) - 1) * ((m : ℝ) + 2) * β =
        ((m : ℝ) + 1) * (α + ((m : ℝ) - 1) * β) - 2 * (α + ((m : ℝ) - 1) * γ) -
          ((m : ℝ) - 1) * (α - (β + 2 * γ)) := by ring
    have h3' : α - (β + 2 * γ) = 0 := by linarith
    rw [h_elim, h1, h2, h3']; field_simp; ring
  rw [integral_liftedHaarProj_mul_eq_smul hr i i b b]
  change ((m : ℝ) / (r : ℝ)) ^ 2 * β = weingartenA m r - weingartenB m r
  rw [weingartenA_sub_weingartenB]
  apply mul_left_cancel₀ (mul_ne_zero hm1_ne hm_add_ne)
  calc
    ((m : ℝ) - 1) * ((m : ℝ) + 2) * (((m : ℝ) / (r : ℝ)) ^ 2 * β) =
        ((m : ℝ) / (r : ℝ)) ^ 2 * (((m : ℝ) - 1) * ((m : ℝ) + 2) * β) := by ring
    _ = ((m : ℝ) / (r : ℝ)) ^ 2 *
        ((r : ℝ) * ((m : ℝ) * (r : ℝ) + (r : ℝ) - 2) / (m : ℝ)) := by rw [hβ]
    _ = ((m : ℝ) - 1) * ((m : ℝ) + 2) *
        ((m : ℝ) * ((m : ℝ) * (r : ℝ) + (r : ℝ) - 2) /
          ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2))) := by field_simp

/-- Closed-form fourth moment $\mathbb{E}[(P_\ell P_\ell^\top)_{i i}^2] = a_\ell + b_\ell$. -/
theorem integral_liftedHaarProj_sq_diag {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) (i : Fin m) :
    ∫ O, liftedHaarProj hr O i i ^ 2 ∂Matrix.orthogonalHaarProb m =
      weingartenA m r + weingartenB m r := by
  have hm2 : 2 ≤ m := le_trans hr2 hr
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm2
  obtain ⟨b, hb⟩ := exists_ne i
  have hib : i ≠ b := hb.symm
  have hrel := unscaledLiftedHaarProj_moment_plane_rel hr hib
  have hcross := integral_liftedHaarProj_diag_mul_diag_of_ne hr2 hr hib
  have hoff := integral_liftedHaarProj_sq_offDiag hr2 hr hib
  simp_rw [sq, integral_liftedHaarProj_mul_eq_smul hr, ← sq] at hcross hoff ⊢
  rw [hrel]; linarith

/-- Full fourth-order Weingarten tensor identity for `liftedHaarProj`:
$\mathbb{E}[Q_{i a} Q_{b j}] = (a_\ell - b_\ell) \delta_{i a} \delta_{b j} +
b_\ell \delta_{i b} \delta_{a j} + b_\ell \delta_{i j} \delta_{a b}$. -/
theorem integral_liftedHaarProj_entry_mul_entry {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m)
    (i a b j : Fin m) :
    ∫ O, liftedHaarProj hr O i a * liftedHaarProj hr O b j ∂Matrix.orthogonalHaarProb m =
    (if i = a ∧ b = j then weingartenA m r - weingartenB m r else 0) +
      (if i = b ∧ a = j then weingartenB m r else 0) +
      (if i = j ∧ a = b then weingartenB m r else 0) := by
  have hzero :
      ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j
        ∂Matrix.orthogonalHaarProb m = 0 →
      ∫ O, liftedHaarProj hr O i a * liftedHaarProj hr O b j
        ∂Matrix.orthogonalHaarProb m = 0 := fun hz ↦ by
    rw [integral_liftedHaarProj_mul_eq_smul hr i a b j, hz, mul_zero]
  by_cases hia : i = a
  · subst hia
    by_cases hbj : b = j
    · subst hbj
      by_cases hib : i = b
      · subst hib
        simp only [and_self, ↓reduceIte, ← sq]
        rw [integral_liftedHaarProj_sq_diag hr2 hr i]; ring
      · simp only [and_self, ↓reduceIte, hib]
        rw [integral_liftedHaarProj_diag_mul_diag_of_ne hr2 hr hib]; ring
    · have hz : ∫ O, unscaledLiftedHaarProj hr O i i * unscaledLiftedHaarProj hr O b j
          ∂Matrix.orthogonalHaarProb m = 0 := by
        refine integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign hr (k := b) ?_
        have h1 : diagSign b i * diagSign b i = 1 := diagSign_mul_self b i
        have h2 : diagSign b j = 1 := diagSign_of_ne (Ne.symm hbj)
        rw [mul_assoc (diagSign b i * diagSign b i), h1, diagSign_self, h2]; ring
      rw [hzero hz]; grind
  · by_cases hib : i = b
    · subst hib
      by_cases haj : a = j
      · subst haj
        have hai : ¬(a = i) := Ne.symm hia
        simp only [hia, hai, and_self, ↓reduceIte, ← sq]
        rw [integral_liftedHaarProj_sq_offDiag hr2 hr hia]; ring
      · have hz : ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O i j
            ∂Matrix.orthogonalHaarProb m = 0 := by
          refine integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign hr (k := a) ?_
          rw [diagSign_of_ne hia, diagSign_self, diagSign_of_ne (Ne.symm haj)]; ring
        rw [hzero hz]; grind
    · by_cases hij : i = j
      · subst hij
        by_cases hab : a = b
        · subst hab
          have hsymm : ∀ O, liftedHaarProj hr O i a * liftedHaarProj hr O a i =
              liftedHaarProj hr O i a ^ 2 := fun O ↦ by
            have hs := congrFun (congrFun (transpose_liftedHaarProj hr O) i) a
            rw [Matrix.transpose_apply] at hs; rw [hs, sq]
          simp_rw [hsymm]
          have hai : ¬(a = i) := Ne.symm hia
          simp only [hia, hai, and_self, ↓reduceIte]
          rw [integral_liftedHaarProj_sq_offDiag hr2 hr hia]; ring
        · have hz : ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b i
              ∂Matrix.orthogonalHaarProb m = 0 := by
            refine integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign hr (k := a) ?_
            rw [diagSign_of_ne hia, diagSign_self, diagSign_of_ne (Ne.symm hab)]; ring
          rw [hzero hz]; grind
      · have hz : ∫ O, unscaledLiftedHaarProj hr O i a * unscaledLiftedHaarProj hr O b j
            ∂Matrix.orthogonalHaarProb m = 0 := by
          refine integral_unscaledLiftedHaarProj_mul_eq_zero_of_diagSign hr (k := i) ?_
          rw [diagSign_self, diagSign_of_ne (Ne.symm hia),
            diagSign_of_ne (Ne.symm hib), diagSign_of_ne (Ne.symm hij)]; ring
        rw [hzero hz]; grind

/-- Entrywise fourth-moment Weingarten identity: for $2 \le r \le m$ and deterministic
$A \in \mathbb{R}^{m \times m}$,
$\mathbb{E}[(Q_\ell A Q_\ell)_{i j}] =
((a_\ell - b_\ell) A + b_\ell A^\top + b_\ell \mathrm{tr}(A) I_{m_\ell})_{i j}$. -/
theorem integral_liftedHaarProj_mul_liftedHaarProj_apply
    {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    ∫ O, (liftedHaarProj hr O * A * liftedHaarProj hr O) i j ∂Matrix.orthogonalHaarProb m =
    ((weingartenA m r - weingartenB m r) • A + weingartenB m r • Aᵀ +
      (weingartenB m r * A.trace) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j := by
  have hexpand : ∀ O,
      (liftedHaarProj hr O * A * liftedHaarProj hr O) i j =
        ∑ a : Fin m, ∑ b : Fin m,
          A a b * (liftedHaarProj hr O i a * liftedHaarProj hr O b j) := fun O ↦ by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ (fun a _ ↦
    integrable_of_continuous_on_compact (by fun_prop))]
  have hinner : ∀ a : Fin m,
      ∫ O, (∑ b : Fin m, A a b * (liftedHaarProj hr O i a * liftedHaarProj hr O b j))
        ∂Matrix.orthogonalHaarProb m =
      (∑ b : Fin m,
        if i = a ∧ b = j then A a b * (weingartenA m r - weingartenB m r) else 0) +
      (∑ b : Fin m, if i = b ∧ a = j then A a b * weingartenB m r else 0) +
      (∑ b : Fin m, if i = j ∧ a = b then A a b * weingartenB m r else 0) := by
    intro a
    rw [integral_finsetSum Finset.univ (fun b _ ↦
      integrable_of_continuous_on_compact (by fun_prop)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_liftedHaarProj_entry_mul_entry hr2 hr i a b j,
      mul_add, mul_add, mul_ite, mul_ite, mul_ite, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin m, ∑ b : Fin m,
      if i = a ∧ b = j then A a b * (weingartenA m r - weingartenB m r) else 0) =
      (weingartenA m r - weingartenB m r) * A i j := by simp [ite_and, mul_comm]
  have h2 : (∑ a : Fin m, ∑ b : Fin m,
      if i = b ∧ a = j then A a b * weingartenB m r else 0) =
      weingartenB m r * A j i := by simp [ite_and, mul_comm]
  have h3 : (∑ a : Fin m, ∑ b : Fin m,
      if i = j ∧ a = b then A a b * weingartenB m r else 0) =
      (weingartenB m r * A.trace) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    by_cases hij : i = j
    · subst hij; simp [Matrix.trace, Finset.mul_sum, mul_comm]
    · simp [hij, Matrix.one_apply_ne]
  rw [h1, h2, h3]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]

/-- Matrix fourth-moment Weingarten identity: for $2 \le r \le m$ and deterministic
$A \in \mathbb{R}^{m \times m}$,
$\mathbb{E}[Q_\ell A Q_\ell] =
(a_\ell - b_\ell) A + b_\ell A^\top + (b_\ell \mathrm{tr}(A)) I_{m_\ell}$. -/
theorem integral_liftedHaarProj_mul_liftedHaarProj
    {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) (A : Matrix (Fin m) (Fin m) ℝ) :
    ∫ O, liftedHaarProj hr O * A * liftedHaarProj hr O ∂Matrix.orthogonalHaarProb m =
    (weingartenA m r - weingartenB m r) • A + weingartenB m r • Aᵀ +
      (weingartenB m r * A.trace) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [eval_integral_matrix (integrable_of_continuous_on_compact (by fun_prop)),
    integral_liftedHaarProj_mul_liftedHaarProj_apply hr2 hr A i j]

/-- Multilayer self-block fourth-moment Weingarten expectation under `haarLayerMeasure`: for
$2 \le r_\ell \le m_\ell$ and deterministic $A \in \mathbb{R}^{m_\ell \times m_\ell}$,
$\mathbb{E}[Q_\ell A Q_\ell] = (a_\ell - b_\ell) A + b_\ell A^\top +
(b_\ell \mathrm{tr}(A)) I_{m_\ell}$. -/
theorem integral_haarLayerMeasure_diag_mul {L : ℕ} {m r : Fin L → ℕ}
    (ℓ : Fin L) (hr2 : 2 ≤ r ℓ) (hr : r ℓ ≤ m ℓ)
    (A : Matrix (Fin (m ℓ)) (Fin (m ℓ)) ℝ) :
    ∫ O, liftedHaarProj hr (O ℓ) * A * liftedHaarProj hr (O ℓ) ∂haarLayerMeasure m =
    (weingartenA (m ℓ) (r ℓ) - weingartenB (m ℓ) (r ℓ)) • A +
      weingartenB (m ℓ) (r ℓ) • Aᵀ +
      (weingartenB (m ℓ) (r ℓ) * A.trace) • (1 : Matrix (Fin (m ℓ)) (Fin (m ℓ)) ℝ) := by
  rw [integral_haarLayerMeasure_eval ℓ
    (F := fun O_ℓ ↦ liftedHaarProj hr O_ℓ * A * liftedHaarProj hr O_ℓ) (by fun_prop)]
  exact integral_liftedHaarProj_mul_liftedHaarProj hr2 hr A

/-! ### Part 2: Self-Layer Bias-Correction Coefficients -/

/-- Primary self-layer bias-correction coefficient
$c_A = \frac{a - b}{a(a - 2b)}$ weighting the lifted subspace HVP term. -/
@[expose]
def corrCoeffA (m r : ℕ) : ℝ :=
  (weingartenA m r - weingartenB m r) /
    (weingartenA m r * (weingartenA m r - 2 * weingartenB m r))

theorem corrCoeffA_def (m r : ℕ) :
    corrCoeffA m r =
      (weingartenA m r - weingartenB m r) /
        (weingartenA m r * (weingartenA m r - 2 * weingartenB m r)) := (rfl)

/-- Transpose-nuisance self-layer bias-correction coefficient
$c_B = \frac{b}{a(a - 2b)}$ weighting the Rademacher bi-probe transpose estimator. -/
@[expose]
def corrCoeffB (m r : ℕ) : ℝ :=
  weingartenB m r / (weingartenA m r * (weingartenA m r - 2 * weingartenB m r))

theorem corrCoeffB_def (m r : ℕ) :
    corrCoeffB m r =
      weingartenB m r / (weingartenA m r * (weingartenA m r - 2 * weingartenB m r)) := (rfl)

/-- Trace-nuisance self-layer bias-correction coefficient
$c_C = \frac{b}{a}$ weighting the Rademacher bi-probe trace estimator. -/
@[expose]
def corrCoeffC (m r : ℕ) : ℝ :=
  weingartenB m r / weingartenA m r

theorem corrCoeffC_def (m r : ℕ) :
    corrCoeffC m r = weingartenB m r / weingartenA m r := (rfl)

/-- Closed rational form of $1 / a$ for $2 \le r \le m$:
$\frac{1}{a} = \frac{r(m - 1)(m + 2)}{m(mr + m - 2)}$. -/
theorem one_div_weingartenA {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    1 / weingartenA m r =
      ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2)) /
        ((m : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2)) := by
  obtain ⟨hr0, hm0, _, hm1, hm2, hmrm⟩ := weingarten_denoms_pos hr2 hr
  have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := hm2.ne'
  have hmrm_ne : (m : ℝ) * (r : ℝ) + (m : ℝ) - 2 ≠ 0 := hmrm.ne'
  unfold weingartenA; field_simp

/-- Closed rational form of `corrCoeffC` for $2 \le r \le m$:
$c_C = \frac{m - r}{mr + m - 2}$. -/
theorem corrCoeffC_eq {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    corrCoeffC m r = ((m : ℝ) - (r : ℝ)) / ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2) := by
  obtain ⟨hr0, hm0, _, hm1, hm2, hmrm⟩ := weingarten_denoms_pos hr2 hr
  have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := hm2.ne'
  have hmrm_ne : (m : ℝ) * (r : ℝ) + (m : ℝ) - 2 ≠ 0 := hmrm.ne'
  unfold corrCoeffC weingartenA weingartenB; field_simp

/-- Closed rational form of `corrCoeffB` for $2 \le r \le m$:
$c_B = \frac{r(m - 1)(m - r)}{m(r - 1)(mr + m - 2)}$. -/
theorem corrCoeffB_eq {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    corrCoeffB m r =
      ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - (r : ℝ))) /
        ((m : ℝ) * ((r : ℝ) - 1) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2)) := by
  obtain ⟨hr0, hm0, hr1, hm1, _, hmrm⟩ := weingarten_denoms_pos hr2 hr
  have hr_ne : (r : ℝ) ≠ 0 := hr0.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := hr1.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hmrm_ne : (m : ℝ) * (r : ℝ) + (m : ℝ) - 2 ≠ 0 := hmrm.ne'
  rw [corrCoeffB_def, ← div_div, ← corrCoeffC_def, corrCoeffC_eq hr2 hr,
    weingartenA_sub_two_weingartenB hr2 hr]
  field_simp

/-- For $2 \le r \le m$, the difference $c_A - c_B$ equals $1 / a$. -/
theorem corrCoeffA_sub_corrCoeffB {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    corrCoeffA m r - corrCoeffB m r = 1 / weingartenA m r := by
  have ha2b_ne : weingartenA m r - 2 * weingartenB m r ≠ 0 :=
    (weingartenA_sub_two_weingartenB_pos hr2 hr).ne'
  unfold corrCoeffA corrCoeffB
  rw [← sub_div, show weingartenA m r - weingartenB m r - weingartenB m r =
    (weingartenA m r - 2 * weingartenB m r) * 1 by ring,
    mul_comm (weingartenA m r), mul_div_mul_left _ _ ha2b_ne]

/-- Equivalence between the $(c_A, c_B, c_C)$ linear combination and the three-term rational
formula in any real module $E$ for $2 \le r \le m$. -/
theorem corrHVP_linear_comb_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) (A B_sharp C_hat : E) :
    corrCoeffA m r • A - corrCoeffB m r • B_sharp - corrCoeffC m r • C_hat =
      ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2) /
          ((m : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2))) • A -
        (((m : ℝ) - (r : ℝ)) / ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2)) • C_hat +
        ((r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - (r : ℝ)) /
          ((m : ℝ) * ((r : ℝ) - 1) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2))) •
          (A - B_sharp) := by
  rw [← one_div_weingartenA hr2 hr, ← corrCoeffC_eq hr2 hr, ← corrCoeffB_eq hr2 hr,
    ← corrCoeffA_sub_corrCoeffB hr2 hr, sub_smul, smul_sub]
  abel

/-- Exact self-layer linear-system inversion: for $2 \le r \le m$ and any $X, X^\sharp, C$ in a
real module $E$, combining $(a - b) X + b X^\sharp + b C$, $b X + (a - b) X^\sharp + b C$, and $C$
with weights $(c_A, -c_B, -c_C)$ recovers $X$ identically. -/
theorem corrCoeff_linear_inversion {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) (X X_sharp C : E) :
    corrCoeffA m r •
        ((weingartenA m r - weingartenB m r) • X +
          weingartenB m r • X_sharp + weingartenB m r • C) -
      corrCoeffB m r •
        (weingartenB m r • X +
          (weingartenA m r - weingartenB m r) • X_sharp + weingartenB m r • C) -
      corrCoeffC m r • C = X := by
  have hd_ne : weingartenA m r * (weingartenA m r - 2 * weingartenB m r) ≠ 0 :=
    mul_ne_zero (weingartenA_pos hr2 hr).ne' (weingartenA_sub_two_weingartenB_pos hr2 hr).ne'
  have hrearr :
      corrCoeffA m r •
          ((weingartenA m r - weingartenB m r) • X +
            weingartenB m r • X_sharp + weingartenB m r • C) -
        corrCoeffB m r •
          (weingartenB m r • X +
            (weingartenA m r - weingartenB m r) • X_sharp + weingartenB m r • C) -
        corrCoeffC m r • C =
      (corrCoeffA m r * (weingartenA m r - weingartenB m r) -
          corrCoeffB m r * weingartenB m r) • X +
        (corrCoeffA m r * weingartenB m r -
          corrCoeffB m r * (weingartenA m r - weingartenB m r)) • X_sharp +
        (corrCoeffA m r * weingartenB m r -
          corrCoeffB m r * weingartenB m r - corrCoeffC m r) • C := by
    simp only [smul_add, smul_sub, sub_smul, smul_smul, mul_sub]; abel
  have hX : corrCoeffA m r * (weingartenA m r - weingartenB m r) -
      corrCoeffB m r * weingartenB m r = 1 := by
    unfold corrCoeffA corrCoeffB
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_one_iff_eq hd_ne]; ring
  have hXs : corrCoeffA m r * weingartenB m r -
      corrCoeffB m r * (weingartenA m r - weingartenB m r) = 0 := by
    unfold corrCoeffA corrCoeffB; ring
  have hC : corrCoeffA m r * weingartenB m r -
      corrCoeffB m r * weingartenB m r - corrCoeffC m r = 0 := by
    rw [← sub_mul, corrCoeffA_sub_corrCoeffB hr2 hr, corrCoeffC_def, one_div_mul_eq_div, sub_self]
  rw [hrearr, hX, hXs, hC, one_smul, zero_smul, zero_smul, add_zero, add_zero]

/-! ### Part 3: Universal Rank-Independent Bounds on Correction Coefficients -/

/-- Nonnegativity of `corrCoeffC` for $2 \le r \le m$. -/
theorem corrCoeffC_nonneg {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : 0 ≤ corrCoeffC m r :=
  div_nonneg (weingartenB_nonneg hr2 hr) (weingartenA_pos hr2 hr).le

/-- Universal upper bound $c_C \le 1 / 2$ for all $2 \le r \le m$. -/
theorem corrCoeffC_le_half {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : corrCoeffC m r ≤ 1 / 2 := by
  obtain ⟨_, _, hr1, _, hm2, hmrm⟩ := weingarten_denoms_pos hr2 hr
  rw [corrCoeffC_eq hr2 hr, div_le_iff₀ hmrm]
  have hdiff : (1 / 2 : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2) - ((m : ℝ) - (r : ℝ)) =
      ((m : ℝ) + 2) * ((r : ℝ) - 1) / 2 := by ring
  nlinarith

/-- Nonnegativity of `corrCoeffB` for $2 \le r \le m$. -/
theorem corrCoeffB_nonneg {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : 0 ≤ corrCoeffB m r :=
  div_nonneg (weingartenB_nonneg hr2 hr)
    (mul_pos (weingartenA_pos hr2 hr) (weingartenA_sub_two_weingartenB_pos hr2 hr)).le

/-- Universal upper bound $c_B \le 1$ for all $2 \le r \le m$. -/
theorem corrCoeffB_le_one {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : corrCoeffB m r ≤ 1 := by
  obtain ⟨_, hm0, hr1, hm1, _, hmrm⟩ := weingarten_denoms_pos hr2 hr
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hrm_cast : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr
  rw [corrCoeffB_eq hr2 hr, div_le_one (mul_pos (mul_pos hm0 hr1) hmrm)]
  have h_r : (r : ℝ) ≤ 2 * ((r : ℝ) - 1) := by linarith
  have h_mr : 2 * ((m : ℝ) - (r : ℝ)) ≤ (m : ℝ) * (r : ℝ) + (m : ℝ) - 2 := by nlinarith
  have h_sub_nonneg : 0 ≤ (m : ℝ) - (r : ℝ) := by linarith
  have h_prod1 : (r : ℝ) * ((m : ℝ) - 1) ≤ 2 * ((r : ℝ) - 1) * (m : ℝ) := by nlinarith
  nlinarith

private theorem one_div_weingartenA_le_two {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) :
    1 / weingartenA m r ≤ 2 := by
  obtain ⟨hr0, hm0, _, hm1, _, hmrm⟩ := weingarten_denoms_pos hr2 hr
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hr2 hr
  rw [one_div_weingartenA hr2 hr, div_le_iff₀ (mul_pos hm0 hmrm)]
  have hident : 2 * ((m : ℝ) * ((m : ℝ) * (r : ℝ) + (m : ℝ) - 2)) -
      (r : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 2) =
      (m : ℝ) * (r : ℝ) * ((m : ℝ) - 1) + 2 * (m : ℝ) * ((m : ℝ) - 2) + 2 * (r : ℝ) := by ring
  nlinarith

/-- Strict positivity $0 < c_A$ for all $2 \le r \le m$. -/
theorem corrCoeffA_pos {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : 0 < corrCoeffA m r := by
  have h1 : 0 < 1 / weingartenA m r := one_div_pos.mpr (weingartenA_pos hr2 hr)
  linarith [corrCoeffA_sub_corrCoeffB hr2 hr, corrCoeffB_nonneg hr2 hr]

/-- Universal upper bound $c_A \le 3$ for all $2 \le r \le m$. -/
theorem corrCoeffA_le_three {m r : ℕ} (hr2 : 2 ≤ r) (hr : r ≤ m) : corrCoeffA m r ≤ 3 := by
  linarith [corrCoeffA_sub_corrCoeffB hr2 hr, one_div_weingartenA_le_two hr2 hr,
    corrCoeffB_le_one hr2 hr]


end Papers.arxiv_2605_10288
