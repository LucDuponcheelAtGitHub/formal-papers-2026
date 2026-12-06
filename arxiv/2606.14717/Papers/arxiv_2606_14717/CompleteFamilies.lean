module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_14717.RecoverableComplete

/-!
# Families of Recoverable Complete Networks Satisfying the M-Property

Formalization of Section 5 of Carmona, Encinas, Patra, and Sivakumar,
*The $M$-matrix group inverse problem for recoverable complete networks* (`arXiv:2606.14717v1`):

1. **Diagonal parameterization and order statistics**: `recoverableCDMatrix`
   (`α D_d - c cᵀ` with `d_k = c_k / w_k` and `α = ∑ k, c_k^2 / d_k`), minimum `dMin` (`d_*`),
   maximum `dMax` (`d^*`), second maximum `dSecondMax` (`d^{**}`), and Theorem 5.1
   (`isMMatrix_drazinInverse_recoverableCDMatrix_iff`,
   `isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax`), together with Corollaries
   5.2 and 5.3.
2. **Two-value diagonal classification via Cardano's cubic root**: Lemma 5.4 (`cardanoRoot`,
   `cardanoRoot_spec`) solving `x^3 + b(2x - 1) = 0` on `(0, 1/2)` for `b > 0`, Corollary 5.5
   (`isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff`), Corollary 5.6
   (`isMMatrix_drazinInverse_recoverableCDMatrix_of_dMax_le_cbrt_two_mul_dMin`), and Corollary 5.7
   (`isMMatrix_drazinInverse_recoverableCDMatrix_of_le_two_div_dMax`).
3. **Recursive construction and Laplacian specializations**: Proposition 5.8
   (`isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound` and `exists_recursive_d_of_c`),
   Example 5.9 (`example_5_9_isMMatrix`), Remark 5.10 (`remark_5_10_not_necessary`), Corollary 5.11
   (`isMMatrix_drazinInverse_recoverableLaplacian_of_recursive_bound`), and Corollary 5.12
   (`isMMatrix_drazinInverse_constantConductance_of_recursive_bound`).

## Main declarations

* `Papers.arxiv_2606_14717.recoverableCDMatrix`
* `Papers.arxiv_2606_14717.dMin`, `Papers.arxiv_2606_14717.dMax`,
  `Papers.arxiv_2606_14717.dSecondMax`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableCDMatrix_iff`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax`
* `Papers.arxiv_2606_14717.cardanoRoot`, `Papers.arxiv_2606_14717.cardanoRoot_spec`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_recoverableLaplacian_of_recursive_bound`
* `Papers.arxiv_2606_14717.isMMatrix_drazinInverse_constantConductance_of_recursive_bound`

## Source correspondence

Corresponds to `complete.tex` (`arXiv:2606.14717v1`), Section 5:
* Lines 533–547: `recoverableCDMatrix`, `dMin`, `dMax`, `dSecondMax`.
* `\label{complete:c}` (Theorem 5.1): `isMMatrix_drazinInverse_recoverableCDMatrix_iff`,
  `isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax`.
* `\label{equald}` (Corollary 5.2) & Corollary 5.3:
  `isMMatrix_drazinInverse_recoverableCDMatrix_const`,
  `isMMatrix_drazinInverse_recoverableCDMatrix_smul_iff`.
* `\label{polynomial}` (Lemma 5.4): `cardanoRoot`, `cardanoRoot_spec`.
* `\label{weight:c}` (Corollary 5.5):
  `isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff`,
  `isMMatrix_drazinInverse_recoverableCDMatrix_two_values_of_half_le_le_two`.
* Corollary 5.6 & `\label{sufficient}` (Corollary 5.7):
  `isMMatrix_drazinInverse_recoverableCDMatrix_of_dMax_le_cbrt_two_mul_dMin`,
  `isMMatrix_drazinInverse_recoverableCDMatrix_of_le_two_div_dMax`.
* `\label{complete-c-d}` (Proposition 5.8), Example 5.9, Remark 5.10, `\label{star-M-constant}`
  (Corollary 5.11), and `\label{star-M}` (Corollary 5.12).

## Formalization Notes

* `Corollary \ref{weight:c}` (`complete.tex`, lines 595–614): the three-case disjunction
  `(i) ∨ (ii) ∨ (iii)` omits the boundary regimes `|I| = n - 1` with `d < s` and `|I| = 1` with
  `s < d` where the `cardanoRoot` bound still holds. Formalized in sharp equivalence form in
  `isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff`; see
  `README.md#formalization-notes` and `corollary_5_5_literal_counterexample`.
-/

@[expose] public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2606_14717

/-! ### 1. Diagonal parameterization and order statistics -/

section DiagonalParam

variable {ι : Type*} [Fintype ι]

/-- Matrix `α D_d - c cᵀ` with `α = ∑ k, c_k^2 / d_k` obtained via `d_k = c_k / w_k` (Section 5,
lines 533–540). -/
noncomputable def recoverableCDMatrix [DecidableEq ι] (c d : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (∑ k : ι, c k ^ 2 / d k) * d i) - Matrix.vecMulVec c c

/-- Definitional expansion of `recoverableCDMatrix`. -/
theorem recoverableCDMatrix_def [DecidableEq ι] (c d : ι → ℝ) :
    recoverableCDMatrix c d =
      Matrix.diagonal (fun i ↦ (∑ k : ι, c k ^ 2 / d k) * d i) - Matrix.vecMulVec c c := rfl

/-- Entrywise evaluation of `recoverableCDMatrix c d`. -/
@[simp, grind =]
theorem recoverableCDMatrix_apply [DecidableEq ι] (c d : ι → ℝ) (i j : ι) :
    recoverableCDMatrix c d i j =
      (if i = j then (∑ k : ι, c k ^ 2 / d k) * d i else 0) - c i * c j := by
  simp [recoverableCDMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- `recoverableCDMatrix c d` is symmetric. -/
theorem recoverableCDMatrix_isSymm [DecidableEq ι] (c d : ι → ℝ) :
    (recoverableCDMatrix c d).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, mul_comm]

/-- Identification
`recoverableCDMatrix c d = recoverableSchrodingerMatrix c (fun k ↦ c k / d k)`. -/
theorem recoverableCDMatrix_eq_recoverableSchrodingerMatrix [DecidableEq ι] {c d : ι → ℝ}
    (hc : IsPosFn c) (hd : IsPosFn d) :
    recoverableCDMatrix c d = recoverableSchrodingerMatrix c (fun k ↦ c k / d k) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [recoverableCDMatrix_apply, recoverableSchrodingerMatrix_apply,
      ↓reduceIte, dotProduct]
    have hdot : ∑ k : ι, c k * (c k / d k) = ∑ k : ι, c k ^ 2 / d k := by
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot]
    have hci : c i ≠ 0 := (hc i).ne'
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp [hci, hdi]
  · simp [hij]

/-- When `d = c`, `recoverableCDMatrix c c` equals `recoverableSchrodingerMatrix c e`. -/
theorem recoverableCDMatrix_self_eq_laplacian [DecidableEq ι] {c : ι → ℝ} (hc : IsPosFn c) :
    recoverableCDMatrix c c = recoverableSchrodingerMatrix c (fun _ ↦ 1) := by
  rw [recoverableCDMatrix_eq_recoverableSchrodingerMatrix hc hc]
  congr 1; ext k; exact div_self (hc k).ne'

/-- Minimum entry `d_* = min_k d_k` of `d : ι → ℝ` on a nonempty finite index set. -/
def dMin (d : ι → ℝ) (hne : Nonempty ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty d

/-- Maximum entry `d^* = max_k d_k` of `d : ι → ℝ` on a nonempty finite index set. -/
def dMax (d : ι → ℝ) (hne : Nonempty ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

/-- Second-largest entry `d^{**}` of `d : ι → ℝ` on an index set of cardinality `≥ 2`: equal to
`d^*` when `d^*` is attained at least twice, and `max {d_k | d_k < d^*}` otherwise. -/
noncomputable def dSecondMax (d : ι → ℝ) (hcard : 2 ≤ Fintype.card ι) : ℝ :=
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let dStar := dMax d hne
  if h2 : 2 ≤ (Finset.univ.filter fun k : ι ↦ d k = dStar).card then dStar
  else
    have hlt_ne : (Finset.univ.filter fun k : ι ↦ d k < dStar).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ k : ι, d k = dStar := by
        intro k
        have hle : d k ≤ dStar := Finset.le_sup' d (Finset.mem_univ k)
        refine le_antisymm hle ?_
        by_contra hlt; push Not at hlt
        have hm : k ∈ Finset.univ.filter fun j : ι ↦ d j < dStar :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
        rw [hempty] at hm; simp at hm
      have hfilt : (Finset.univ.filter fun k : ι ↦ d k = dStar) = Finset.univ := by
        ext k; simp [hall k]
      rw [hfilt, Finset.card_univ] at h2
      omega
    (Finset.univ.filter fun k : ι ↦ d k < dStar).sup' hlt_ne d

/-- Definitional expansion of `dMax`. -/
theorem dMax_def (d : ι → ℝ) (hne : Nonempty ι) :
    dMax d hne = Finset.univ.sup' Finset.univ_nonempty d := rfl

/-- Definitional expansion of `dSecondMax`. -/
theorem dSecondMax_def (d : ι → ℝ) (hcard : 2 ≤ Fintype.card ι) :
    dSecondMax d hcard =
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      let dStar := dMax d hne
      if h2 : 2 ≤ (Finset.univ.filter fun k : ι ↦ d k = dStar).card then dStar
      else
        have hlt_ne : (Finset.univ.filter fun k : ι ↦ d k < dStar).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : ∀ k : ι, d k = dStar := by
            intro k
            have hle : d k ≤ dStar := Finset.le_sup' d (Finset.mem_univ k)
            refine le_antisymm hle ?_
            by_contra hlt; push Not at hlt
            have hm : k ∈ Finset.univ.filter fun j : ι ↦ d j < dStar :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
            rw [hempty] at hm; simp at hm
          have hfilt : (Finset.univ.filter fun k : ι ↦ d k = dStar) = Finset.univ := by
            ext k; simp [hall k]
          rw [hfilt, Finset.card_univ] at h2
          omega
        (Finset.univ.filter fun k : ι ↦ d k < dStar).sup' hlt_ne d := rfl

/-- `0 < dMin d hne` when `IsPosFn d`. -/
theorem IsPosFn.dMin_pos {d : ι → ℝ} (hd : IsPosFn d) (hne : Nonempty ι) :
    0 < dMin d hne := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  rw [dMin, hk]; exact hd k

/-- `dMin d hne ≤ d i` for all `i`. -/
theorem dMin_le (d : ι → ℝ) (hne : Nonempty ι) (i : ι) : dMin d hne ≤ d i :=
  Finset.inf'_le d (Finset.mem_univ i)

/-- `d i ≤ dMax d hne` for all `i`. -/
theorem le_dMax (d : ι → ℝ) (hne : Nonempty ι) (i : ι) : d i ≤ dMax d hne :=
  Finset.le_sup' d (Finset.mem_univ i)

/-- `0 < dMax d hne` when `IsPosFn d`. -/
theorem IsPosFn.dMax_pos {d : ι → ℝ} (hd : IsPosFn d) (hne : Nonempty ι) :
    0 < dMax d hne := by
  obtain ⟨i₀⟩ := hne
  exact lt_of_lt_of_le (hd i₀) (le_dMax d ⟨i₀⟩ i₀)

/-- `dSecondMax d hcard ≤ dMax d hne`. -/
theorem dSecondMax_le_dMax (d : ι → ℝ) (hcard : 2 ≤ Fintype.card ι) :
    dSecondMax d hcard ≤ dMax d (Fintype.card_pos_iff.mp (by omega)) := by
  simp only [dSecondMax]
  split_ifs with h2
  · exact le_rfl
  · rw [Finset.sup'_le_iff]
    intro k hk
    exact (Finset.mem_filter.mp hk).2.le

/-- `0 < dSecondMax d hcard` when `IsPosFn d`. -/
theorem IsPosFn.dSecondMax_pos {d : ι → ℝ} (hd : IsPosFn d) (hcard : 2 ≤ Fintype.card ι) :
    0 < dSecondMax d hcard := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  simp only [dSecondMax]
  split_ifs with h2
  · exact hd.dMax_pos hne
  · obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup' _ d
    rw [heq]; exact hd k

/-- There exist distinct indices `i ≠ j` attaining `{d i, d j} = {d^*, d^{**}}`. -/
theorem exists_ne_pair_dMax_dSecondMax (d : ι → ℝ) (hcard : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧
      d i = dMax d (Fintype.card_pos_iff.mp (by omega)) ∧
      d j = dSecondMax d hcard := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let dStar := dMax d hne
  by_cases h2 : 2 ≤ (Finset.univ.filter fun k : ι ↦ d k = dStar).card
  · obtain ⟨i, hi, j, hj, hij⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun k : ι ↦ d k = dStar).card)
    refine ⟨i, j, hij, (Finset.mem_filter.mp hi).2, ?_⟩
    simp only [dSecondMax, dStar, h2, ↓reduceDIte]
    exact (Finset.mem_filter.mp hj).2
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    have hi_eq : d i = dStar := hi.symm
    have hlt_ne : (Finset.univ.filter fun k : ι ↦ d k < dStar).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ k : ι, d k = dStar := fun k ↦ by
        refine le_antisymm (le_dMax d hne k) ?_
        by_contra hlt; push Not at hlt
        have hm : k ∈ Finset.univ.filter fun j : ι ↦ d j < dStar :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
        rw [hempty] at hm; simp at hm
      have hfilt : (Finset.univ.filter fun k : ι ↦ d k = dStar) = Finset.univ := by
        ext k; simp [hall k]
      rw [hfilt, Finset.card_univ] at h2; omega
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hlt_ne d
    have hij : i ≠ j := by
      intro h; subst h; have hlt := (Finset.mem_filter.mp hj).2; linarith
    refine ⟨i, j, hij, hi_eq, ?_⟩
    simp only [dSecondMax, dStar, h2, ↓reduceDIte, hj_eq]

/-- For every pair of distinct indices `i ≠ j`, `1 / d^* + 1 / d^{**} ≤ 1 / d i + 1 / d j`. -/
theorem inv_dMax_add_inv_dSecondMax_le {d : ι → ℝ} (hd : IsPosFn d)
    (hcard : 2 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    1 / dMax d (Fintype.card_pos_iff.mp (by omega)) + 1 / dSecondMax d hcard ≤
      1 / d i + 1 / d j := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let dStar := dMax d hne
  let d2 := dSecondMax d hcard
  have hpair : ∀ a b : ι, a ≠ b → (d a ≤ dStar ∧ d b ≤ d2) ∨ (d b ≤ dStar ∧ d a ≤ d2) := by
    intro a b hab
    by_cases hb_lt : d b < dStar
    · refine Or.inl ⟨le_dMax d hne a, ?_⟩
      simp only [d2, dSecondMax]
      split_ifs with h2
      · exact le_dMax d hne b
      · exact Finset.le_sup' d (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_lt⟩)
    · have hb_eq : d b = dStar := le_antisymm (le_dMax d hne b) (le_of_not_gt hb_lt)
      by_cases ha_lt : d a < dStar
      · refine Or.inr ⟨le_dMax d hne b, ?_⟩
        simp only [d2, dSecondMax]
        split_ifs with h2
        · exact le_dMax d hne a
        · exact Finset.le_sup' d (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_lt⟩)
      · have ha_eq : d a = dStar := le_antisymm (le_dMax d hne a) (le_of_not_gt ha_lt)
        have hsub : ({a, b} : Finset ι) ⊆ Finset.univ.filter fun z : ι ↦ d z = dStar := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz_a | hz_b
          · subst hz_a; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq⟩
          · subst hz_b; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_eq⟩
        have h2 : 2 ≤ (Finset.univ.filter fun z : ι ↦ d z = dStar).card := by
          calc 2 = ({a, b} : Finset ι).card := (Finset.card_pair hab).symm
            _ ≤ (Finset.univ.filter fun z : ι ↦ d z = dStar).card := Finset.card_le_card hsub
        refine Or.inl ⟨le_dMax d hne a, ?_⟩
        simp only [d2, dSecondMax]
        split_ifs with h2'
        · exact le_dMax d hne b
        · exact absurd h2 h2'
  rcases hpair i j hij with ⟨hi_le, hj_le⟩ | ⟨hj_le, hi_le⟩
  · have h1 : 1 / dStar ≤ 1 / d i := one_div_le_one_div_of_le (hd i) hi_le
    have h2 : 1 / d2 ≤ 1 / d j := one_div_le_one_div_of_le (hd j) hj_le
    linarith
  · have h1 : 1 / dStar ≤ 1 / d j := one_div_le_one_div_of_le (hd j) hj_le
    have h2 : 1 / d2 ≤ 1 / d i := one_div_le_one_div_of_le (hd i) hi_le
    linarith

/-- **Theorem 5.1** (`\label{complete:c}`, part 1): `(α D_d - c cᵀ)^\#` is an M-matrix iff
`∑ k, c_k^2 / d_k^3 ≤ (1 / d_i + 1 / d_j) ∑ k, c_k^2 / d_k^2` for all `i ≠ j`. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_iff [DecidableEq ι] [Nonempty ι]
    {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) :
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix ↔
      ∀ i j : ι, i ≠ j →
        ∑ k : ι, c k ^ 2 / d k ^ 3 ≤ (1 / d i + 1 / d j) * ∑ k : ι, c k ^ 2 / d k ^ 2 := by
  let w : ι → ℝ := fun k ↦ c k / d k
  have hw : IsPosFn w := fun k ↦ div_pos (hc k) (hd k)
  rw [recoverableCDMatrix_eq_recoverableSchrodingerMatrix hc hd,
    isMMatrix_drazinInverse_recoverableSchrodingerMatrix_iff hc hw]
  have hsum3 : ∑ k : ι, w k ^ 3 / c k = ∑ k : ι, c k ^ 2 / d k ^ 3 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : c k ≠ 0 := (hc k).ne'
    have hdk : d k ≠ 0 := (hd k).ne'
    simp only [w]; field_simp [hck, hdk]
  have hsum2 : vecNormSq w = ∑ k : ι, c k ^ 2 / d k ^ 2 := by
    simp only [vecNormSq_def, w]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum3, hsum2]
  refine forall₃_congr fun i j _ ↦ ?_
  have hwi : w i / c i = 1 / d i := by
    simp only [w]; field_simp [(hc i).ne', (hd i).ne']
  have hwj : w j / c j = 1 / d j := by
    simp only [w]; field_simp [(hc j).ne', (hd j).ne']
  rw [hwi, hwj, mul_comm]

/-- **Theorem 5.1** (`\label{complete:c}`, part 2): `(α D_d - c cᵀ)^\#` is an M-matrix iff
`∑ k, c_k^2 / d_k^3 ≤ (1 / d^* + 1 / d^{**}) ∑ k, c_k^2 / d_k^2`. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) :
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix ↔
      ∑ k : ι, c k ^ 2 / d k ^ 3 ≤
        (1 / dMax d (Fintype.card_pos_iff.mp (by omega)) + 1 / dSecondMax d hcard) *
          ∑ k : ι, c k ^ 2 / d k ^ 2 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff hc hd]
  have hS2_nonneg : 0 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · intro hall
    obtain ⟨i, j, hij, hi, hj⟩ := exists_ne_pair_dMax_dSecondMax d hcard
    have h := hall i j hij
    rwa [hi, hj] at h
  · intro hbound i j hij
    have hinv := inv_dMax_add_inv_dSecondMax_le hd hcard hij
    exact hbound.trans (mul_le_mul_of_nonneg_right hinv hS2_nonneg)

/-- **Corollary 5.2**: if all `d_k` are equal (`d = fun _ ↦ a`, `0 < a`), then
`(α D_d - c cᵀ)^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_const [DecidableEq ι] [Nonempty ι]
    {c : ι → ℝ} (hc : IsPosFn c) {a : ℝ} (ha : 0 < a) :
    (drazinInverse (recoverableCDMatrix c (fun _ ↦ a))).IsMMatrix := by
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff hc (fun _ ↦ ha)]
  intro i j _
  have hsum3 : ∑ k : ι, c k ^ 2 / a ^ 3 = a⁻¹ * ∑ k : ι, c k ^ 2 / a ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum3]
  have hS2_nn : 0 ≤ ∑ k : ι, c k ^ 2 / a ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hinv : a⁻¹ ≤ (1 / a + 1 / a) := by
    have hpos : 0 < a⁻¹ := inv_pos.mpr ha
    have h1 : 1 / a = a⁻¹ := one_div a
    linarith
  exact mul_le_mul_of_nonneg_right hinv hS2_nn

/-- **Corollary 5.3**: for any `t, s > 0`, `(α̂ D_{t d} - (s c)(s c)ᵀ)^\#` is an M-matrix if and
only if `(α D_d - c cᵀ)^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_smul_iff [DecidableEq ι] [Nonempty ι]
    {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (drazinInverse (recoverableCDMatrix (s • c) (t • d))).IsMMatrix ↔
      (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  have hsc : IsPosFn (s • c) := fun i ↦ by simpa [Pi.smul_apply] using mul_pos hs (hc i)
  have htd : IsPosFn (t • d) := fun i ↦ by simpa [Pi.smul_apply] using mul_pos ht (hd i)
  rw [recoverableCDMatrix_eq_recoverableSchrodingerMatrix hsc htd,
    recoverableCDMatrix_eq_recoverableSchrodingerMatrix hc hd]
  have hvec : (fun k : ι ↦ (s • c) k / (t • d) k) = (s / t) • fun k : ι ↦ c k / d k := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hvec]
  exact isMMatrix_drazinInverse_recoverableSchrodingerMatrix_smul_iff hc
    (fun k ↦ div_pos (hc k) (hd k)) hs (div_pos hs ht)

/-! ### 2. Two-value diagonal classification and Cardano's cubic root -/

/-- Explicit Cardano root `r(b)` of `p(x) = x^3 + b(2x - 1)` for `b > 0` (Lemma 5.4, line 590). -/
noncomputable def cardanoRoot (b : ℝ) : ℝ :=
  let A := Real.rpow (12 * b) (1 / 3 : ℝ)
  let B := Real.rpow (9 + Real.sqrt (96 * b + 81)) (1 / 3 : ℝ)
  (A / (6 * B)) * (B ^ 2 - 2 * A)

/-- **Lemma 5.4**: for `b > 0`, `cardanoRoot b` lies in `(0, 1 / 2)` and is
the unique real root of `p(x) = x^3 + b(2x - 1)`. -/
theorem cardanoRoot_spec {b : ℝ} (hb : 0 < b) :
    (cardanoRoot b) ^ 3 + b * (2 * cardanoRoot b - 1) = 0 ∧
      0 < cardanoRoot b ∧ cardanoRoot b < 1 / 2 ∧
      (∀ x : ℝ, x ^ 3 + b * (2 * x - 1) = 0 ↔ x = cardanoRoot b) ∧
      (∀ x : ℝ, 0 ≤ x ^ 3 + b * (2 * x - 1) ↔ cardanoRoot b ≤ x) := by
  let S := Real.sqrt (96 * b + 81)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS_sq : S ^ 2 = 96 * b + 81 := Real.sq_sqrt (by linarith)
  let A := Real.rpow (12 * b) (1 / 3 : ℝ)
  let B := Real.rpow (9 + S) (1 / 3 : ℝ)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have h3_cast : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hA3 : A ^ 3 = 12 * b := by
    have h1 : A ^ (3 : ℝ) = (12 * b) ^ ((1 / 3 : ℝ) * 3) :=
      (Real.rpow_mul (by linarith : (0 : ℝ) ≤ 12 * b) (1 / 3) 3).symm
    rw [h3_cast, Real.rpow_natCast] at h1
    norm_num at h1
    exact h1
  have hB3 : B ^ 3 = 9 + S := by
    have h1 : B ^ (3 : ℝ) = (9 + S) ^ ((1 / 3 : ℝ) * 3) :=
      (Real.rpow_mul (by linarith : (0 : ℝ) ≤ 9 + S) (1 / 3) 3).symm
    rw [h3_cast, Real.rpow_natCast] at h1
    norm_num at h1
    exact h1
  let u := A * B / 6
  let v := A ^ 2 / (3 * B)
  have hr_eq : cardanoRoot b = u - v := by
    simp only [cardanoRoot, u, v, A, B, S]
    field_simp [hB_pos.ne']
    ring
  have huv : u * v = 2 * b / 3 := by
    simp only [u, v]
    have h1 : (A * B / 6) * (A ^ 2 / (3 * B)) = A ^ 3 / 18 := by
      field_simp [hB_pos.ne']; ring
    rw [h1, hA3]; ring
  have hu3_sub_v3 : u ^ 3 - v ^ 3 = b := by
    have h1 : u ^ 3 - v ^ 3 = (A ^ 3 * B ^ 6 - 8 * A ^ 6) / (216 * B ^ 3) := by
      simp only [u, v]; field_simp [hB_pos.ne']; ring
    rw [h1, show B ^ 6 = (B ^ 3) ^ 2 by ring, show A ^ 6 = (A ^ 3) ^ 2 by ring, hA3, hB3]
    have hnum : 12 * b * (9 + S) ^ 2 - 8 * (12 * b) ^ 2 = 216 * b * (9 + S) := by
      nlinarith [hS_sq]
    rw [hnum]
    have h9S : 9 + S ≠ 0 := by linarith
    field_simp [h9S]
  have hroot : (cardanoRoot b) ^ 3 + b * (2 * cardanoRoot b - 1) = 0 := by
    rw [hr_eq]
    have hid : (u - v) ^ 3 + b * (2 * (u - v) - 1) =
        (u ^ 3 - v ^ 3 - b) - 3 * (u * v - 2 * b / 3) * (u - v) := by ring
    rw [hid, hu3_sub_v3, huv]
    ring
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3 + b * (2 * x - 1)) := by
    intro x y hxy
    have hcube : x ^ 3 < y ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hxy
    nlinarith
  have hp0 : (0 : ℝ) ^ 3 + b * (2 * 0 - 1) < (cardanoRoot b) ^ 3 + b * (2 * cardanoRoot b - 1) := by
    rw [hroot]; linarith
  have hp_half : (cardanoRoot b) ^ 3 + b * (2 * cardanoRoot b - 1) <
      (1 / 2 : ℝ) ^ 3 + b * (2 * (1 / 2 : ℝ) - 1) := by
    rw [hroot]; norm_num
  have hr_pos : 0 < cardanoRoot b := hmono.lt_iff_lt.mp hp0
  have hr_lt : cardanoRoot b < 1 / 2 := hmono.lt_iff_lt.mp hp_half
  refine ⟨hroot, hr_pos, hr_lt, fun x ↦ ?_, fun x ↦ ?_⟩
  · constructor
    · intro hx; exact hmono.injective (hx.trans hroot.symm)
    · rintro rfl; exact hroot
  · constructor
    · intro hle
      by_contra hlt; push Not at hlt
      have h1 := hmono hlt
      dsimp only at h1
      linarith
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hroot.ge
      · have h1 := hmono hlt
        dsimp only at h1
        exact (hroot.symm.trans_lt h1).le

/-- **Corollary 5.5** (`\label{weight:c}`, repaired sharp form; see
`README.md#formalization-notes`): two-value
diagonal classification on `n ≥ 3` vertices where `d_k = s` on a proper nonempty subset `I` and
`d_k = d` on `Iᶜ`. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    {I : Finset ι} (hI_ne : I.Nonempty) (hI_ne_univ : I ≠ Finset.univ)
    {c : ι → ℝ} (hc : IsPosFn c) :
    let dVec : ι → ℝ := fun k ↦ if k ∈ I then s else d
    let ks := ∑ k ∈ I, c k ^ 2
    let kd := vecNormSq c - ks
    (drazinInverse (recoverableCDMatrix c dVec)).IsMMatrix ↔
      (d ≤ s ∧ (I.card = 1 ∨ cardanoRoot (kd / ks) ≤ d / s)) ∨
        (s ≤ d ∧ (I.card = Fintype.card ι - 1 ∨ d / s ≤ (cardanoRoot (ks / kd))⁻¹)) := by
  intro dVec ks kd
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdVec : IsPosFn dVec := fun k ↦ by by_cases hk : k ∈ I <;> simp [dVec, hk, hs, hd]
  have hI_card_pos : 1 ≤ I.card := Finset.one_le_card.mpr hI_ne
  have hI_card_lt : I.card < Fintype.card ι :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI_ne_univ)
  have hIc_ne : Iᶜ.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.compl_eq_empty_iff] using hI_ne_univ)
  have hks_pos : 0 < ks := by
    obtain ⟨k₀, hk₀⟩ := hI_ne
    exact Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hc k)) ⟨k₀, hk₀⟩
  have hkd_eq : kd = ∑ k ∈ Iᶜ, c k ^ 2 := by
    simp only [kd, ks, vecNormSq_def]
    rw [← Finset.sum_add_sum_compl I (fun k : ι ↦ c k ^ 2)]
    ring
  have hkd_pos : 0 < kd := by
    rw [hkd_eq]
    obtain ⟨k₁, hk₁⟩ := hIc_ne
    exact Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hc k)) ⟨k₁, hk₁⟩
  have hsum3 : ∑ k : ι, c k ^ 2 / dVec k ^ 3 = ks / s ^ 3 + kd / d ^ 3 := by
    rw [← Finset.sum_add_sum_compl I (fun k : ι ↦ c k ^ 2 / dVec k ^ 3)]
    have h1 : ∑ k ∈ I, c k ^ 2 / dVec k ^ 3 = ks / s ^ 3 := by
      simp only [ks, Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ by simp [dVec, hk]
    have h2 : ∑ k ∈ Iᶜ, c k ^ 2 / dVec k ^ 3 = kd / d ^ 3 := by
      rw [hkd_eq]; simp only [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ by
        have hnot : k ∉ I := Finset.mem_compl.mp hk
        simp [dVec, hnot]
    rw [h1, h2]
  have hsum2 : ∑ k : ι, c k ^ 2 / dVec k ^ 2 = ks / s ^ 2 + kd / d ^ 2 := by
    rw [← Finset.sum_add_sum_compl I (fun k : ι ↦ c k ^ 2 / dVec k ^ 2)]
    have h1 : ∑ k ∈ I, c k ^ 2 / dVec k ^ 2 = ks / s ^ 2 := by
      simp only [ks, Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ by simp [dVec, hk]
    have h2 : ∑ k ∈ Iᶜ, c k ^ 2 / dVec k ^ 2 = kd / d ^ 2 := by
      rw [hkd_eq]; simp only [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ by
        have hnot : k ∉ I := Finset.mem_compl.mp hk
        simp [dVec, hnot]
    rw [h1, h2]
  have hIc_card : Iᶜ.card = Fintype.card ι - I.card := Finset.card_compl I
  have hbound_val : 1 / dMax dVec hne + 1 / dSecondMax dVec (by omega) =
      if d ≤ s ∧ 2 ≤ I.card then 2 / s
      else if s ≤ d ∧ I.card ≤ Fintype.card ι - 2 then 2 / d
      else 1 / s + 1 / d := by
    rcases lt_trichotomy d s with hds | rfl | hsd
    · have hdMax_eq : dMax dVec hne = s := by
        refine le_antisymm ?_ ?_
        · rw [dMax, Finset.sup'_le_iff]; intro k _; by_cases hk : k ∈ I <;> simp [dVec, hk, hds.le]
        · obtain ⟨k₀, hk₀⟩ := hI_ne
          have h := le_dMax dVec hne k₀; simpa [dVec, hk₀] using h
      have hfilt : (Finset.univ.filter fun k : ι ↦ dVec k = s) = I := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dVec]
        by_cases hk : k ∈ I <;> simp [hk, hds.ne]
      by_cases hI2 : 2 ≤ I.card
      · have hd2_eq : dSecondMax dVec (by omega) = s := by
          simp only [dSecondMax, hdMax_eq, hfilt, hI2, ↓reduceDIte]
        simp [hds.le, hI2, hdMax_eq, hd2_eq]; ring
      · have hd2_eq : dSecondMax dVec (by omega) = d := by
          simp only [dSecondMax, hdMax_eq, hfilt, hI2, ↓reduceDIte]
          have hfilt_lt : (Finset.univ.filter fun k : ι ↦ dVec k < s) = Iᶜ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, dVec]
            by_cases hk : k ∈ I <;> simp [hk, hds]
          refine le_antisymm ?_ ?_
          · rw [Finset.sup'_le_iff]; intro k hk; rw [hfilt_lt] at hk
            have hnot : k ∉ I := Finset.mem_compl.mp hk; simp [dVec, hnot]
          · obtain ⟨k₁, hk₁⟩ := hIc_ne
            have h := Finset.le_sup' dVec
              (hfilt_lt.symm ▸ hk₁ : k₁ ∈ Finset.univ.filter fun k : ι ↦ dVec k < s)
            have hnot : k₁ ∉ I := Finset.mem_compl.mp hk₁
            simpa [dVec, hnot] using h
        have hnot2 : ¬ (s ≤ d ∧ I.card ≤ Fintype.card ι - 2) := fun h ↦ by linarith
        simp [hds.le, hI2, hnot2, hdMax_eq, hd2_eq]
    · have hdMax_eq : dMax dVec hne = d := by
        refine le_antisymm ?_ ?_
        · rw [dMax, Finset.sup'_le_iff]; intro k _; by_cases hk : k ∈ I <;> simp [dVec]
        · obtain ⟨k₀⟩ := hne
          have h := le_dMax dVec ⟨k₀⟩ k₀
          simpa [dVec] using h
      have hfilt : (Finset.univ.filter fun k : ι ↦ dVec k = d) = Finset.univ := by
        ext k; simp [dVec]
      have hd2_eq : dSecondMax dVec (by omega) = d := by
        have hcard2 : 2 ≤ (Finset.univ.filter fun k : ι ↦ dVec k = d).card := by
          rw [hfilt, Finset.card_univ]; omega
        simp only [dSecondMax, hdMax_eq, hcard2, ↓reduceDIte]
      by_cases hI2 : 2 ≤ I.card
      · simp [hI2, hdMax_eq, hd2_eq]; ring
      · have hI_le : I.card ≤ Fintype.card ι - 2 := by omega
        simp [hI2, hI_le, hdMax_eq, hd2_eq]; ring
    · have hdMax_eq : dMax dVec hne = d := by
        refine le_antisymm ?_ ?_
        · rw [dMax, Finset.sup'_le_iff]; intro k _; by_cases hk : k ∈ I <;> simp [dVec, hk, hsd.le]
        · obtain ⟨k₁, hk₁⟩ := hIc_ne
          have h := le_dMax dVec hne k₁
          have hnot : k₁ ∉ I := Finset.mem_compl.mp hk₁
          simpa [dVec, hnot] using h
      have hfilt : (Finset.univ.filter fun k : ι ↦ dVec k = d) = Iᶜ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, dVec]
        by_cases hk : k ∈ I <;> simp [hk, hsd.ne]
      have hnot_ds : ¬ (d ≤ s ∧ 2 ≤ I.card) := fun h ↦ by linarith
      by_cases hIc2 : 2 ≤ Iᶜ.card
      · have hI_le : I.card ≤ Fintype.card ι - 2 := by omega
        have hd2_eq : dSecondMax dVec (by omega) = d := by
          have h2 : 2 ≤ (Finset.univ.filter fun k : ι ↦ dVec k = d).card := by rwa [hfilt]
          simp only [dSecondMax, hdMax_eq, h2, ↓reduceDIte]
        simp [hnot_ds, hsd.le, hI_le, hdMax_eq, hd2_eq]; ring
      · have hnot_le : ¬ (s ≤ d ∧ I.card ≤ Fintype.card ι - 2) := fun h ↦ by omega
        have hnot2 : ¬ 2 ≤ (Finset.univ.filter fun k : ι ↦ dVec k = d).card := by rwa [hfilt]
        have hd2_eq : dSecondMax dVec (by omega) = s := by
          simp only [dSecondMax, hdMax_eq, hnot2, ↓reduceDIte]
          have hfilt_lt : (Finset.univ.filter fun k : ι ↦ dVec k < d) = I := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, dVec]
            by_cases hk : k ∈ I <;> simp [hk, hsd]
          refine le_antisymm ?_ ?_
          · rw [Finset.sup'_le_iff]; intro k hk; rw [hfilt_lt] at hk; simp [dVec, hk]
          · obtain ⟨k₀, hk₀⟩ := hI_ne
            have h := Finset.le_sup' dVec
              (hfilt_lt.symm ▸ hk₀ : k₀ ∈ Finset.univ.filter fun k : ι ↦ dVec k < d)
            simpa [dVec, hk₀] using h
        simp [hnot_ds, hnot_le, hdMax_eq, hd2_eq]
        ring
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax (by omega) hc hdVec,
    hsum3, hsum2, hbound_val]
  have hcase1_iff : ks / s ^ 3 + kd / d ^ 3 ≤ (2 / s) * (ks / s ^ 2 + kd / d ^ 2) ↔
      cardanoRoot (kd / ks) ≤ d / s := by
    have hpoly_iff : ks / s ^ 3 + kd / d ^ 3 ≤ (2 / s) * (ks / s ^ 2 + kd / d ^ 2) ↔
        0 ≤ (d / s) ^ 3 + (kd / ks) * (2 * (d / s) - 1) := by
      have hdiff : (2 / s) * (ks / s ^ 2 + kd / d ^ 2) - (ks / s ^ 3 + kd / d ^ 3) =
          (ks / d ^ 3) * ((d / s) ^ 3 + (kd / ks) * (2 * (d / s) - 1)) := by
        field_simp [hd.ne', hs.ne', hks_pos.ne']
        ring
      have hpos_fac : 0 < ks / d ^ 3 := div_pos hks_pos (pow_pos hd 3)
      constructor
      · intro hle
        have hnn : 0 ≤ (ks / d ^ 3) * ((d / s) ^ 3 + (kd / ks) * (2 * (d / s) - 1)) := by linarith
        exact nonneg_of_mul_nonneg_right hnn hpos_fac
      · intro hnn
        have h1 : 0 ≤ (ks / d ^ 3) * ((d / s) ^ 3 + (kd / ks) * (2 * (d / s) - 1)) :=
          mul_nonneg hpos_fac.le hnn
        linarith
    rw [hpoly_iff, (cardanoRoot_spec (div_pos hkd_pos hks_pos)).2.2.2.2]
  have hcase2_iff : ks / s ^ 3 + kd / d ^ 3 ≤ (2 / d) * (ks / s ^ 2 + kd / d ^ 2) ↔
      d / s ≤ (cardanoRoot (ks / kd))⁻¹ := by
    have hpoly_iff : ks / s ^ 3 + kd / d ^ 3 ≤ (2 / d) * (ks / s ^ 2 + kd / d ^ 2) ↔
        0 ≤ (s / d) ^ 3 + (ks / kd) * (2 * (s / d) - 1) := by
      have hdiff : (2 / d) * (ks / s ^ 2 + kd / d ^ 2) - (ks / s ^ 3 + kd / d ^ 3) =
          (kd / s ^ 3) * ((s / d) ^ 3 + (ks / kd) * (2 * (s / d) - 1)) := by
        field_simp [hd.ne', hs.ne', hkd_pos.ne']
        ring
      have hpos_fac : 0 < kd / s ^ 3 := div_pos hkd_pos (pow_pos hs 3)
      constructor
      · intro hle
        have hnn : 0 ≤ (kd / s ^ 3) * ((s / d) ^ 3 + (ks / kd) * (2 * (s / d) - 1)) := by linarith
        exact nonneg_of_mul_nonneg_right hnn hpos_fac
      · intro hnn
        have h1 : 0 ≤ (kd / s ^ 3) * ((s / d) ^ 3 + (ks / kd) * (2 * (s / d) - 1)) :=
          mul_nonneg hpos_fac.le hnn
        linarith
    rw [hpoly_iff, (cardanoRoot_spec (div_pos hks_pos hkd_pos)).2.2.2.2]
    have hr_pos := (cardanoRoot_spec (div_pos hks_pos hkd_pos)).2.1
    have hinv_eq : (d / s)⁻¹ = s / d := inv_div d s
    rw [← hinv_eq]
    exact le_inv_comm₀ hr_pos (div_pos hd hs)
  have hcase3_true : ks / s ^ 3 + kd / d ^ 3 ≤ (1 / s + 1 / d) * (ks / s ^ 2 + kd / d ^ 2) := by
    have hdiff : (1 / s + 1 / d) * (ks / s ^ 2 + kd / d ^ 2) - (ks / s ^ 3 + kd / d ^ 3) =
        ks / (s ^ 2 * d) + kd / (s * d ^ 2) := by
      field_simp [hd.ne', hs.ne']; ring
    have hpos : 0 ≤ ks / (s ^ 2 * d) + kd / (s * d ^ 2) :=
      add_nonneg (div_nonneg hks_pos.le (mul_nonneg (sq_nonneg _) hd.le))
        (div_nonneg hkd_pos.le (mul_nonneg hs.le (sq_nonneg _)))
    linarith
  split_ifs with h1 h2
  · rw [hcase1_iff]
    constructor
    · intro hr; exact Or.inl ⟨h1.1, Or.inr hr⟩
    · rintro (⟨_, hI1 | hr⟩ | ⟨hsd, _⟩)
      · exact absurd hI1 (by omega)
      · exact hr
      · have hdeq : d = s := le_antisymm h1.1 hsd
        have hr_lt := (cardanoRoot_spec (div_pos hkd_pos hks_pos)).2.2.1
        rw [hdeq, div_self hs.ne']
        linarith
  · rw [hcase2_iff]
    constructor
    · intro hr; exact Or.inr ⟨h2.1, Or.inr hr⟩
    · rintro (⟨hds, _⟩ | ⟨_, hItop | hr⟩)
      · have hdeq : d = s := le_antisymm hds h2.1
        have hr_pos := (cardanoRoot_spec (div_pos hks_pos hkd_pos)).2.1
        have hr_lt := (cardanoRoot_spec (div_pos hks_pos hkd_pos)).2.2.1
        have h2_le : (2 : ℝ) ≤ (cardanoRoot (ks / kd))⁻¹ := by
          rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ hr_pos hr_lt.le
        rw [hdeq, div_self hs.ne']
        linarith
      · omega
      · exact hr
  · simp only [hcase3_true, true_iff]
    by_cases hds : d ≤ s
    · have hnot2 : ¬ 2 ≤ I.card := fun h2' ↦ h1 ⟨hds, h2'⟩
      exact Or.inl ⟨hds, Or.inl (by omega)⟩
    · push Not at hds
      have hnot_le : ¬ I.card ≤ Fintype.card ι - 2 := fun hle' ↦ h2 ⟨hds.le, hle'⟩
      exact Or.inr ⟨hds.le, Or.inl (by omega)⟩

/-- Particular sufficient condition in Corollary 5.5: if `1 / 2 ≤ d / s ≤ 2`,
then `(α D_d - c cᵀ)^\#` is an M-matrix for any proper nonempty subset `I`. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_two_values_of_half_le_le_two [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    {I : Finset ι} (hI_ne : I.Nonempty) (hI_ne_univ : I ≠ Finset.univ)
    {c : ι → ℝ} (hc : IsPosFn c) (hlo : 1 / 2 ≤ d / s) (hhi : d / s ≤ 2) :
    let dVec : ι → ℝ := fun k ↦ if k ∈ I then s else d
    (drazinInverse (recoverableCDMatrix c dVec)).IsMMatrix := by
  intro dVec
  have hiff :=
    isMMatrix_drazinInverse_recoverableCDMatrix_two_values_iff hcard hd hs hI_ne hI_ne_univ hc
  dsimp only at hiff
  rw [hiff]
  have hIc_ne : Iᶜ.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.compl_eq_empty_iff] using hI_ne_univ)
  have hks_pos : 0 < ∑ k ∈ I, c k ^ 2 := by
    obtain ⟨k₀, hk₀⟩ := hI_ne
    exact Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hc k)) ⟨k₀, hk₀⟩
  have hkd_eq : vecNormSq c - ∑ k ∈ I, c k ^ 2 = ∑ k ∈ Iᶜ, c k ^ 2 := by
    simp only [vecNormSq_def]
    rw [← Finset.sum_add_sum_compl I (fun k : ι ↦ c k ^ 2)]
    ring
  have hkd_pos : 0 < vecNormSq c - ∑ k ∈ I, c k ^ 2 := by
    rw [hkd_eq]
    obtain ⟨k₁, hk₁⟩ := hIc_ne
    exact Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hc k)) ⟨k₁, hk₁⟩
  by_cases hds : d ≤ s
  · refine Or.inl ⟨hds, Or.inr ?_⟩
    have hr_lt := (cardanoRoot_spec (div_pos hkd_pos hks_pos)).2.2.1
    linarith
  · push Not at hds
    refine Or.inr ⟨hds.le, Or.inr ?_⟩
    have hr_pos := (cardanoRoot_spec (div_pos hks_pos hkd_pos)).2.1
    have hr_lt := (cardanoRoot_spec (div_pos hks_pos hkd_pos)).2.2.1
    have h2_le : (2 : ℝ) ≤ (cardanoRoot ((∑ k ∈ I, c k ^ 2) /
        (vecNormSq c - ∑ k ∈ I, c k ^ 2)))⁻¹ := by
      rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hr_pos hr_lt.le
    linarith

/-- Counterexample showing the unamended three-case disjunction (i) ∨ (ii) ∨ (iii) of
Corollary 5.5 (`\label{weight:c}`, `complete.tex` lines 604–611) omits the boundary regime
`|I| = n - 1` with `d < s` (`README.md#formalization-notes`). -/
theorem corollary_5_5_literal_counterexample :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let I : Finset (Fin 3) := {0, 1}
    let s : ℝ := 2
    let d : ℝ := 1
    let dVec : Fin 3 → ℝ := fun k ↦ if k ∈ I then s else d
    let ks := ∑ k ∈ I, c k ^ 2
    let kd := vecNormSq c - ks
    (drazinInverse (recoverableCDMatrix c dVec)).IsMMatrix ∧
      ¬ ((I.card = 1 ∧ d ≤ s) ∨
          (I.card = Fintype.card (Fin 3) - 1 ∧ s ≤ d) ∨
          (2 ≤ I.card ∧ I.card ≤ Fintype.card (Fin 3) - 2 ∧
            cardanoRoot (kd / ks) ≤ d / s ∧ d / s ≤ (cardanoRoot (ks / kd))⁻¹)) := by
  intro c I s d dVec ks kd
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hI_ne : I.Nonempty := ⟨0, by simp [I]⟩
  have hI_ne_univ : I ≠ Finset.univ := by
    intro h
    have hmem : (2 : Fin 3) ∈ I := h ▸ Finset.mem_univ 2
    simp [I] at hmem
  refine ⟨?_, ?_⟩
  · exact isMMatrix_drazinInverse_recoverableCDMatrix_two_values_of_half_le_le_two
      (by decide) zero_lt_one zero_lt_two hI_ne hI_ne_univ hc
      (by norm_num [d, s]) (by norm_num [d, s])
  · have hIcard : I.card = 2 := by decide
    have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    simp only [hIcard, hcard3]
    norm_num [d, s]

/-- **Corollary 5.6** (`\label{weight:c}`, line 654): if `d^* ≤ 2^{1/3} d_*`, then
`(α D_d - c cᵀ)^\#` is an M-matrix for every `c > 0`. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_of_dMax_le_cbrt_two_mul_dMin [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d)
    (hpinch : dMax d (Fintype.card_pos_iff.mp (by omega)) ≤
      Real.rpow 2 (1 / 3 : ℝ) * dMin d (Fintype.card_pos_iff.mp (by omega))) :
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax hcard hc hd]
  let dMinVal := dMin d hne
  let dMaxVal := dMax d hne
  have hdMin_pos : 0 < dMinVal := hd.dMin_pos hne
  have hdMax_pos : 0 < dMaxVal := hd.dMax_pos hne
  have hd2_pos : 0 < dSecondMax d hcard := hd.dSecondMax_pos hcard
  have h3_cast : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hcube : dMaxVal ^ 3 ≤ 2 * dMinVal ^ 3 := by
    have hpow : dMaxVal ^ 3 ≤ (Real.rpow 2 (1 / 3 : ℝ) * dMinVal) ^ 3 :=
      pow_le_pow_left₀ hdMax_pos.le hpinch 3
    have h2 : (Real.rpow 2 (1 / 3 : ℝ)) ^ 3 = 2 := by
      have h1 : (Real.rpow 2 (1 / 3 : ℝ)) ^ (3 : ℝ) = (2 : ℝ) ^ ((1 / 3 : ℝ) * 3) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (1 / 3) 3).symm
      rw [h3_cast, Real.rpow_natCast] at h1
      norm_num at h1
      exact h1
    calc dMaxVal ^ 3 ≤ (Real.rpow 2 (1 / 3 : ℝ) * dMinVal) ^ 3 := hpow
      _ = (Real.rpow 2 (1 / 3 : ℝ)) ^ 3 * dMinVal ^ 3 := by ring
      _ = 2 * dMinVal ^ 3 := by rw [h2]
  have hsum3_le : ∑ k : ι, c k ^ 2 / d k ^ 3 ≤ vecNormSq c / dMinVal ^ 3 := by
    rw [vecNormSq_def, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hdMin_pos 3)
      (pow_le_pow_left₀ hdMin_pos.le (dMin_le d hne k) 3)
  have hsum2_ge : vecNormSq c / dMaxVal ^ 2 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 := by
    rw [vecNormSq_def, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hd k) 2)
      (pow_le_pow_left₀ (hd k).le (le_dMax d hne k) 2)
  have hmid : vecNormSq c / dMinVal ^ 3 ≤ (2 / dMaxVal) * (vecNormSq c / dMaxVal ^ 2) := by
    have hW_nn : 0 ≤ vecNormSq c := hc.vecNormSq_pos.le
    have hinv : 1 / dMinVal ^ 3 ≤ 2 / dMaxVal ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hdMin_pos 3) (pow_pos hdMax_pos 3)]
      linarith
    calc vecNormSq c / dMinVal ^ 3
        = vecNormSq c * (1 / dMinVal ^ 3) := by ring
      _ ≤ vecNormSq c * (2 / dMaxVal ^ 3) := mul_le_mul_of_nonneg_left hinv hW_nn
      _ = (2 / dMaxVal) * (vecNormSq c / dMaxVal ^ 2) := by field_simp [hdMax_pos.ne']
  have h2d : 2 / dMaxVal ≤ 1 / dMaxVal + 1 / dSecondMax d hcard := by
    have h1 : 1 / dMaxVal ≤ 1 / dSecondMax d hcard :=
      one_div_le_one_div_of_le hd2_pos (dSecondMax_le_dMax d hcard)
    have h2eq : 2 / dMaxVal = 1 / dMaxVal + 1 / dMaxVal := by ring
    linarith
  have hS2_nn : 0 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∑ k : ι, c k ^ 2 / d k ^ 3
      ≤ vecNormSq c / dMinVal ^ 3 := hsum3_le
    _ ≤ (2 / dMaxVal) * (vecNormSq c / dMaxVal ^ 2) := hmid
    _ ≤ (2 / dMaxVal) * ∑ k : ι, c k ^ 2 / d k ^ 2 :=
          mul_le_mul_of_nonneg_left hsum2_ge (div_nonneg (by norm_num) hdMax_pos.le)
    _ ≤ (1 / dMaxVal + 1 / dSecondMax d hcard) * ∑ k : ι, c k ^ 2 / d k ^ 2 :=
          mul_le_mul_of_nonneg_right h2d hS2_nn

/-- **Corollary 5.7** (`\label{sufficient}`, line 667): if
`∑ k, c_k^2 / d_k^3 ≤ (2 / d^*) ∑ k, c_k^2 / d_k^2`, then `(α D_d - c cᵀ)^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_of_le_two_div_dMax [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {c d : ι → ℝ} (hc : IsPosFn c) (hd : IsPosFn d)
    (hsuff : ∑ k : ι, c k ^ 2 / d k ^ 3 ≤
      (2 / dMax d (Fintype.card_pos_iff.mp (by omega))) * ∑ k : ι, c k ^ 2 / d k ^ 2) :
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax hcard hc hd]
  have hd2_pos : 0 < dSecondMax d hcard := hd.dSecondMax_pos hcard
  have h2d : 2 / dMax d hne ≤ 1 / dMax d hne + 1 / dSecondMax d hcard := by
    have h1 : 1 / dMax d hne ≤ 1 / dSecondMax d hcard :=
      one_div_le_one_div_of_le hd2_pos (dSecondMax_le_dMax d hcard)
    have h2eq : 2 / dMax d hne = 1 / dMax d hne + 1 / dMax d hne := by ring
    linarith
  have hS2_nn : 0 ≤ ∑ k : ι, c k ^ 2 / d k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact hsuff.trans (mul_le_mul_of_nonneg_right h2d hS2_nn)

end DiagonalParam

/-! ### 3. Recursive construction and Laplacian specializations -/

section RecursiveConstruction

/-- **Proposition 5.8** (`\label{complete-c-d}`, sufficiency): if `0 < d_0 ≤ ... ≤ d_{n-1}` satisfy
the recursive upper bounds `d_k ≤ 2 (∑_{j < k} c_j^2 / d_j^2) / (∑_{j < k} c_j^2 / d_j^3)`,
then `(α D_d - c cᵀ)^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound
    {n : ℕ} (hn : 2 ≤ n) {c d : Fin n → ℝ} (hc : IsPosFn c) (hd : IsPosFn d)
    (hmono : Monotone d)
    (hrec : ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      d ⟨k, hk⟩ ≤
        2 * (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, c j ^ 2 / d j ^ 2) /
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, c j ^ 2 / d j ^ 3)) :
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hind : ∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m →
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 3 ≤
        (2 / d ⟨m - 1, by omega⟩) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 2 := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < 1) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
        have hd0 : 0 < d ⟨0, by omega⟩ := hd ⟨0, by omega⟩
        have hc0 : 0 ≤ c ⟨0, by omega⟩ ^ 2 := sq_nonneg _
        have h1 : c ⟨0, by omega⟩ ^ 2 / d ⟨0, by omega⟩ ^ 3 ≤
            (2 / d ⟨0, by omega⟩) * (c ⟨0, by omega⟩ ^ 2 / d ⟨0, by omega⟩ ^ 2) := by
          have heq : (2 / d ⟨0, by omega⟩) * (c ⟨0, by omega⟩ ^ 2 / d ⟨0, by omega⟩ ^ 2) =
              2 * (c ⟨0, by omega⟩ ^ 2 / d ⟨0, by omega⟩ ^ 3) := by field_simp [hd0.ne']
          rw [heq]
          linarith [div_nonneg hc0 (pow_pos hd0 3).le]
        exact h1
      · have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.univ.filter fun j : Fin n ↦ j.1 < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter fun j : Fin n ↦ j.1 < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnotmem : ⟨m, by omega⟩ ∉ (Finset.univ.filter fun j : Fin n ↦ j.1 < m) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hS3_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
            c j ^ 2 / d j ^ 3 := by
          refine Finset.sum_pos (fun j _ ↦ div_pos (sq_pos_of_pos (hc j)) (pow_pos (hd j) 3)) ?_
          exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
        have hrec_m := hrec m (by omega) hm1
        have hdm_pos : 0 < d ⟨m, by omega⟩ := hd ⟨m, by omega⟩
        have hprev : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 3 ≤
            (2 / d ⟨m, by omega⟩) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 2 := by
          have hmul : d ⟨m, by omega⟩ *
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 3) ≤
              2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 2 :=
            (le_div_iff₀ hS3_pos).mp hrec_m
          have hdiv : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 3) ≤
              (2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 2) /
                d ⟨m, by omega⟩ :=
            (le_div_iff₀' hdm_pos).mpr hmul
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 3
              ≤ (2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 2) /
                  d ⟨m, by omega⟩ := hdiv
            _ = (2 / d ⟨m, by omega⟩) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), c j ^ 2 / d j ^ 2 := by ring
        have hcurr : c ⟨m, by omega⟩ ^ 2 / d ⟨m, by omega⟩ ^ 3 ≤
            (2 / d ⟨m, by omega⟩) * (c ⟨m, by omega⟩ ^ 2 / d ⟨m, by omega⟩ ^ 2) := by
          have heq : (2 / d ⟨m, by omega⟩) * (c ⟨m, by omega⟩ ^ 2 / d ⟨m, by omega⟩ ^ 2) =
              2 * (c ⟨m, by omega⟩ ^ 2 / d ⟨m, by omega⟩ ^ 3) := by field_simp [hdm_pos.ne']
          rw [heq]
          linarith [div_nonneg (sq_nonneg (c ⟨m, by omega⟩)) (pow_pos hdm_pos 3).le]
        simp only [Nat.add_sub_cancel]
        linarith
  have hfull := hind n le_rfl (by omega)
  have huniv : (Finset.univ.filter fun j : Fin n ↦ j.1 < n) = Finset.univ := by
    ext j; simp
  rw [huniv] at hfull
  have hdMax_eq : dMax d hne = d ⟨n - 1, by omega⟩ := by
    refine le_antisymm ?_ ?_
    · rw [dMax, Finset.sup'_le_iff]
      intro j _
      exact hmono (Nat.le_sub_one_of_lt j.2)
    · exact le_dMax d hne ⟨n - 1, by omega⟩
  apply isMMatrix_drazinInverse_recoverableCDMatrix_of_le_two_div_dMax hcard hc hd
  rwa [hdMax_eq]

/-- **Proposition 5.8** (`\label{complete-c-d}`, existence): for any `c > 0` and `d_0 > 0`, a
monotone sequence `0 < d_0 ≤ ... ≤ d_{n-1}` satisfying the recursive interval bounds always
exists (for example `d_k = d_0`). -/
theorem exists_recursive_d_of_c {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : IsPosFn c)
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ d : Fin n → ℝ, IsPosFn d ∧ d ⟨0, by omega⟩ = d₀ ∧ Monotone d ∧
      ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
        d ⟨k - 1, by omega⟩ ≤ d ⟨k, hk⟩ ∧
          d ⟨k, hk⟩ ≤
            2 * (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, c j ^ 2 / d j ^ 2) /
              (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, c j ^ 2 / d j ^ 3) := by
  refine ⟨fun _ ↦ d₀, fun _ ↦ hd₀, rfl, fun _ _ _ ↦ le_rfl, fun k hk hk1 ↦ ⟨le_rfl, ?_⟩⟩
  have hS3_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / d₀ ^ 3 := by
    refine Finset.sum_pos (fun j _ ↦ div_pos (sq_pos_of_pos (hc j)) (pow_pos hd₀ 3)) ?_
    exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
  rw [le_div_iff₀ hS3_pos]
  have hsum_eq :
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / d₀ ^ 2) =
        2 * (d₀ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / d₀ ^ 3) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hd₀.ne']
  rw [hsum_eq]
  have hpos : 0 < d₀ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / d₀ ^ 3 :=
    mul_pos hd₀ hS3_pos
  linarith

/-- **Example 5.9**: for `c = (1, 1, 2)ᵀ` and `d = (2, 3, 4)ᵀ`, the recursive bounds of
Proposition 5.8 hold and `(α D_d - c cᵀ)^\#` is an M-matrix. -/
theorem example_5_9_isMMatrix :
    let c : Fin 3 → ℝ := ![1, 1, 2]
    let d : Fin 3 → ℝ := ![2, 3, 4]
    (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  intro c d
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hd : IsPosFn d := fun i ↦ by fin_cases i <;> norm_num [d]
  have hmono : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [d]
  refine isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound (by decide) hc hd hmono ?_
  intro k hk hk1
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j.1 < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [c, d]
  · have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ j.1 < 2) = {0, 1} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [c, d]

/-- **Remark 5.10**: the recursive inequalities of Proposition 5.8 are not necessary; for
`c = (1, 1, 1)ᵀ` and `d = (2, 2, 5)ᵀ`, `d_2 = 5 > 4` violates the recursive bound at `k = 2`,
yet `(α D_d - c cᵀ)^\#` is still an M-matrix. -/
theorem remark_5_10_not_necessary :
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let d : Fin 3 → ℝ := ![2, 2, 5]
    ¬ (d 2 ≤ 2 * (c 0 ^ 2 / d 0 ^ 2 + c 1 ^ 2 / d 1 ^ 2) /
          (c 0 ^ 2 / d 0 ^ 3 + c 1 ^ 2 / d 1 ^ 3)) ∧
      (drazinInverse (recoverableCDMatrix c d)).IsMMatrix := by
  intro c d
  have hc : IsPosFn c := fun i ↦ by fin_cases i <;> norm_num [c]
  have hd : IsPosFn d := fun i ↦ by fin_cases i <;> norm_num [d]
  refine ⟨by norm_num [c, d], ?_⟩
  rw [isMMatrix_drazinInverse_recoverableCDMatrix_iff_dMax_dSecondMax (by decide) hc hd]
  have hdMax_eq : dMax d ⟨0⟩ = 5 := by
    refine le_antisymm ?_ ?_
    · rw [dMax, Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [d]
    · have h := le_dMax d ⟨0⟩ 2; simpa [d] using h
  have hd2_eq : dSecondMax d (by decide) = 2 := by
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ d k = dMax d ⟨0⟩) = {2} := by
      rw [hdMax_eq]; ext i; fin_cases i <;> simp [d]
    have hnot2 : ¬ 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ d k = dMax d ⟨0⟩).card := by
      rw [hfilt]; simp
    simp only [dSecondMax, hnot2, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdMax_eq] at hi
      fin_cases i <;> simp [d] at hi ⊢
    · have hmem : (0 : Fin 3) ∈ Finset.univ.filter fun k : Fin 3 ↦ d k < dMax d ⟨0⟩ := by
        rw [hdMax_eq]; simp [d]; norm_num
      have h := Finset.le_sup' d hmem; simpa [d] using h
  rw [hdMax_eq, hd2_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [c, d]

/-- **Corollary 5.11**: for `0 < c_0 ≤ ... ≤ c_{n-1}` satisfying
`c_k ≤ 2 k (∑_{j < k} c_j⁻¹)⁻¹`, the group inverse `(𝐋̂(c, e))^\#` of the Laplacian of the
recoverable complete network is an M-matrix (in particular when `c` is constant). -/
theorem isMMatrix_drazinInverse_recoverableLaplacian_of_recursive_bound
    {n : ℕ} (hn : 2 ≤ n) {c : Fin n → ℝ} (hc : IsPosFn c) (hmono : Monotone c)
    (hrec : ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      c ⟨k, hk⟩ ≤
        2 * (k : ℝ) * (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, (c j)⁻¹)⁻¹) :
    (drazinInverse (recoverableSchrodingerMatrix c (fun _ ↦ 1))).IsMMatrix := by
  rw [← recoverableCDMatrix_self_eq_laplacian hc]
  refine isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound hn hc hc hmono ?_
  intro k hk hk1
  have hfilt_card : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 < k) =
        Finset.image (fun m : Fin k ↦ ⟨m.1, by omega⟩) Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun hlt ↦ ⟨⟨j.1, hlt⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hnum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / c j ^ 2 = (k : ℝ) := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / c j ^ 2
        = ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), (1 : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ div_self (sq_pos_of_pos (hc j)).ne'
      _ = (k : ℝ) := by simp [hfilt_card]
  have hden : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), c j ^ 2 / c j ^ 3 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), (c j)⁻¹ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : c j ≠ 0 := (hc j).ne'
    field_simp [hcj]
  rw [hnum, hden, div_eq_mul_inv]
  exact hrec k hk hk1

/-- **Corollary 5.12**: for `β > 0` and `0 < d_0 ≤ ... ≤ d_{n-1}` satisfying
`d_k ≤ 2 (∑_{j < k} d_j⁻²) / (∑_{j < k} d_j⁻³)`, `(α D_d - β^2 J)^\#` is an M-matrix. -/
theorem isMMatrix_drazinInverse_constantConductance_of_recursive_bound
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) {d : Fin n → ℝ} (hd : IsPosFn d)
    (hmono : Monotone d)
    (hrec : ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      d ⟨k, hk⟩ ≤
        2 * (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 2) /
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 3)) :
    (drazinInverse (recoverableCDMatrix (fun _ ↦ β) d)).IsMMatrix := by
  refine isMMatrix_drazinInverse_recoverableCDMatrix_of_recursive_bound hn (fun _ ↦ hβ) hd hmono ?_
  intro k hk hk1
  have hnum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), β ^ 2 / d j ^ 2 =
      β ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / d j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hden : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), β ^ 2 / d j ^ 3 =
      β ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / d j ^ 3 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnum, hden]
  have hdiv :
      (β ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / d j ^ 2) /
        (β ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / d j ^ 3) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / d j ^ 2) /
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / d j ^ 3) :=
    mul_div_mul_left _ _ (pow_ne_zero 2 hβ.ne')
  calc d ⟨k, hk⟩
      ≤ 2 * (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 2) /
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 3) := hrec k hk hk1
    _ = 2 * ((∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 2) /
          (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 3)) := by ring
    _ = 2 * ((β ^ 2 * ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 2) /
          (β ^ 2 * ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 3)) := by
        rw [hdiv]
    _ = 2 * (β ^ 2 * ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 2) /
          (β ^ 2 * ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ j.1 < k, 1 / d j ^ 3) := by ring

/-- Specialization of Corollary 5.12 to `d_j = β`: the weighted Laplacian of a complete graph
with constant positive conductance `β > 0` has an M-matrix group inverse (i.e., every unweighted
complete graph has the M-property). -/
theorem isMMatrix_drazinInverse_constantConductance_const
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    (drazinInverse (recoverableSchrodingerMatrix (fun _ : Fin n ↦ β) (fun _ ↦ 1))).IsMMatrix := by
  have hc : IsPosFn (fun _ : Fin n ↦ β) := fun _ ↦ hβ
  rw [← recoverableCDMatrix_self_eq_laplacian hc]
  refine isMMatrix_drazinInverse_constantConductance_of_recursive_bound hn hβ hc
    (fun _ _ _ ↦ le_rfl) ?_
  intro k hk hk1
  have hS3_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / β ^ 3 := by
    refine Finset.sum_pos (fun _ _ ↦ div_pos zero_lt_one (pow_pos hβ 3)) ?_
    exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
  rw [le_div_iff₀ hS3_pos]
  have hsum_eq :
      2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / β ^ 2) =
        2 * (β * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / β ^ 3) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    field_simp [hβ.ne']
  rw [hsum_eq]
  have hpos : 0 < β * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), 1 / β ^ 3 :=
    mul_pos hβ hS3_pos
  linarith

end RecursiveConstruction

end Papers.arxiv_2606_14717
