module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James L. Borg, Irene Sciriha, Zoia Sherman,
   "A Note on the Laplacian Eigenvectors of Threshold Graphs", arXiv:2605.03645,
   https://arxiv.org/abs/2605.03645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03645.ConjugateSpectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-Way Ferrers and Laplacian Spectral Characterization of Threshold Graphs

Formalization of the second spectral moment identity, Abel summation converse from
`HasConjugateLaplacianSpectrum` to `HasThresholdDurfeeCond`, the five-way equivalence
`tfae_threshold_ferrers_spectrum`, and the concrete 14-vertex witness $C(2, 3, 4, 5)$ from
Borg, Sciriha, and Sherman (`arXiv:2605.03645v2`).

## Main declarations

* `Papers.arxiv_2605_03645.sum_colLen_sq_sub_sum_rowLen_sq_add_eq`,
  `Papers.arxiv_2605_03645.sum_range_rowLen_add_le_sum_range_colLen`,
  `Papers.arxiv_2605_03645.hasThresholdDurfeeCond_of_hasConjugateLaplacianSpectrum`
* `Papers.arxiv_2605_03645.tfae_threshold_ferrers_spectrum`,
  `Papers.arxiv_2605_03645.isThresholdGraph_iff_hasThresholdDurfeeCond`,
  `Papers.arxiv_2605_03645.isThresholdGraph_iff_hasThresholdFYDShape`,
  `Papers.arxiv_2605_03645.isThresholdGraph_iff_hasConjugateLaplacianSpectrum`
* `Papers.arxiv_2605_03645.c2345Size`, `Papers.arxiv_2605_03645.c2345Graph`,
  `Papers.arxiv_2605_03645.degreeDiagram_c2345Graph`,
  `Papers.arxiv_2605_03645.durfee_degreeDiagram_c2345Graph`,
  `Papers.arxiv_2605_03645.c2345Graph_threshold_and_spectrum_witness`

## Source correspondence

* Section 2.1, Theorem 2.6 (`SpectralTechnqsNSGVertxLab.tex`, lines 301–311):
  `tfae_threshold_ferrers_spectrum`, `hasThresholdDurfeeCond_of_hasConjugateLaplacianSpectrum`,
  `isThresholdGraph_iff_hasThresholdDurfeeCond`, `isThresholdGraph_iff_hasThresholdFYDShape`,
  `isThresholdGraph_iff_hasConjugateLaplacianSpectrum`
* Section 2.1, Figure 3(b) (`SpectralTechnqsNSGVertxLab.tex`, lines 285–300): `c2345Graph`,
  `degreeDiagram_c2345Graph`, `durfee_degreeDiagram_c2345Graph`,
  `c2345Graph_threshold_and_spectrum_witness`

## Formalization Notes

* None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_03645

/-! ### 5. Second Spectral Moment, $P \sqcup R \sqcup B$ Identity, and Abel Summation -/

section SpectrumToDurfee

variable {V : Type*} [Fintype V]

private lemma sum_range_two_mul_add_one (m : ℕ) : ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
  induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_cells_eq_sum_range_rowLen {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ × ℕ → M) : ∑ c ∈ μ.cells, f c =
      ∑ r ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen r), f (r, j) := by
  rw [Finset.sum_sigma']; refine Finset.sum_nbij' (fun c : ℕ × ℕ ↦ (⟨c.1, c.2⟩ : Σ _ : ℕ, ℕ))
    (fun p : Σ _ : ℕ, ℕ ↦ (p.1, p.2))
    (fun c hc ↦ by
      rw [YoungDiagram.mem_cells] at hc; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      exact ⟨YoungDiagram.lt_colLen_zero_of_mem hc, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]; exact hp.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma sum_range_rowLen_sq_eq_sum_cells (μ : YoungDiagram) :
    ∑ r ∈ Finset.range (μ.colLen 0), μ.rowLen r ^ 2 = ∑ c ∈ μ.cells, (2 * c.2 + 1) := by
  rw [sum_cells_eq_sum_range_rowLen]
  exact Finset.sum_congr rfl fun r _ ↦ (sum_range_two_mul_add_one (μ.rowLen r)).symm

private lemma sum_range_colLen_sq_eq_sum_cells (μ : YoungDiagram) :
    ∑ c ∈ Finset.range (μ.rowLen 0), μ.colLen c ^ 2 = ∑ p ∈ μ.cells, (2 * p.1 + 1) := by
  have h := sum_range_rowLen_sq_eq_sum_cells μ.transpose
  rw [YoungDiagram.colLen_transpose] at h; simp_rw [YoungDiagram.rowLen_transpose] at h; rw [h]
  refine Finset.sum_nbij' Prod.swap Prod.swap
    (fun p hp ↦ by rw [YoungDiagram.mem_cells] at hp ⊢; exact YoungDiagram.mem_transpose.mp hp)
    (fun p hp ↦ by rw [YoungDiagram.mem_cells] at hp ⊢; exact YoungDiagram.mem_transpose.mpr hp)
    (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ rfl)

private lemma sum_cells_durfee_decomp {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ × ℕ → M) : ∑ c ∈ μ.cells, f c =
      (∑ i ∈ Finset.range μ.durfee, ∑ j ∈ Finset.range μ.durfee, f (i, j)) +
      (∑ i ∈ Finset.range μ.durfee, ∑ k ∈ Finset.range (μ.rowLen i - μ.durfee),
        f (i, μ.durfee + k)) +
      (∑ j ∈ Finset.range μ.durfee, ∑ k ∈ Finset.range (μ.colLen j - μ.durfee),
        f (μ.durfee + k, j)) := by
  let s := μ.durfee; rw [sum_cells_eq_sum_range_rowLen,
    show μ.colLen 0 = s + (μ.colLen 0 - s) from (Nat.add_sub_of_le (durfee_le_colLen_zero μ)).symm,
    Finset.sum_range_add]
  have htop : ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range (μ.rowLen i), f (i, j) =
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, f (i, j)) +
      (∑ i ∈ Finset.range s, ∑ k ∈ Finset.range (μ.rowLen i - s), f (i, s + k)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsplit : μ.rowLen i = s + (μ.rowLen i - s) :=
      (Nat.add_sub_of_le (durfee_le_rowLen_of_lt (Finset.mem_range.mp hi))).symm
    conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hbot : ∑ k ∈ Finset.range (μ.colLen 0 - s), ∑ j ∈ Finset.range (μ.rowLen (s + k)),
      f (s + k, j) = ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range (μ.colLen j - s), f (s + k, j) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        have hmem := YoungDiagram.mem_iff_lt_rowLen.mpr hp.2; have hj : p.2 < s := by
          by_contra! hj_ge
          exact lt_irrefl s (YoungDiagram.lt_durfee_iff.mpr (μ.up_left_mem (by omega) hj_ge hmem))
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem; exact ⟨hj, by omega⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; have := durfee_le_colLen_of_lt hp.1
        have hmem := YoungDiagram.mem_iff_lt_colLen.mpr (by omega : s + p.2 < μ.colLen p.1)
        have := YoungDiagram.lt_colLen_zero_of_mem hmem
        exact ⟨by omega, YoungDiagram.mem_iff_lt_rowLen.mp hmem⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [htop, hbot]

private lemma sum_square_diff_int (s : ℕ) :
    ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, (2 * (i : ℤ) - 2 * (j : ℤ) - 1) =
      ∑ j ∈ Finset.range s, (-2 * ((s : ℤ) - (j : ℤ)) + 1) := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]; conv_lhs => arg 1; arg 2; ext i; rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, Finset.sum_range_succ]
    have hpair : (∑ x ∈ Finset.range k, (2 * (x : ℤ) - 2 * (k : ℤ) - 1)) +
        (∑ x ∈ Finset.range k, (2 * (k : ℤ) - 2 * (x : ℤ) - 1)) =
        ∑ _x ∈ Finset.range k, (-2 : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ∑ j ∈ Finset.range (k + 1), (-2 * (((k + 1 : ℕ) : ℤ) - (j : ℤ)) + 1) =
        (∑ j ∈ Finset.range k, (-2 * ((k : ℤ) - (j : ℤ)) + 1)) +
          (∑ _j ∈ Finset.range k, (-2 : ℤ)) + (-1 : ℤ) := by
      rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      · push_cast; ring
    rw [hrhs]; linear_combination hpair

private lemma sum_rightArm_weight_int (s i a : ℕ) :
    ∑ k ∈ Finset.range a, (2 * (i : ℤ) - 2 * ((s + k : ℕ) : ℤ) - 1) =
      -(2 * ((s : ℤ) - (i : ℤ)) * (a : ℤ) + (a : ℤ) ^ 2) := by
  induction a with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_bottomLeg_weight_int (s j b : ℕ) :
    ∑ k ∈ Finset.range b, (2 * ((s + k : ℕ) : ℤ) - 2 * (j : ℤ) - 1) =
      2 * ((s : ℤ) - (j : ℤ)) * (b : ℤ) + (b : ℤ) ^ 2 - 2 * (b : ℤ) := by
  induction b with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Key algebraic identity for any Young diagram `μ` of Durfee size `s = μ.durfee`:
`∑ c < μ.rowLen 0, (μ.colLen c)^2 - ∑ r < μ.colLen 0, ((μ.rowLen r)^2 + μ.rowLen r)` equals
`∑ j < s, (μ.colLen j - (μ.rowLen j + 1)) * (μ.colLen j + μ.rowLen j - 2 * j - 1)`. -/
theorem sum_colLen_sq_sub_sum_rowLen_sq_add_eq (μ : YoungDiagram) :
    (∑ c ∈ Finset.range (μ.rowLen 0), (μ.colLen c : ℤ) ^ 2) -
        (∑ r ∈ Finset.range (μ.colLen 0), ((μ.rowLen r : ℤ) ^ 2 + (μ.rowLen r : ℤ))) =
      ∑ j ∈ Finset.range μ.durfee, ((μ.colLen j : ℤ) - ((μ.rowLen j : ℤ) + 1)) *
          ((μ.colLen j : ℤ) + (μ.rowLen j : ℤ) - 2 * (j : ℤ) - 1) := by
  let s := μ.durfee; have hcol_sq : (∑ c ∈ Finset.range (μ.rowLen 0), (μ.colLen c : ℤ) ^ 2) =
      ∑ p ∈ μ.cells, (2 * (p.1 : ℤ) + 1) := by exact_mod_cast sum_range_colLen_sq_eq_sum_cells μ
  have hrow_sq : (∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℤ) ^ 2) =
      ∑ p ∈ μ.cells, (2 * (p.2 : ℤ) + 1) := by exact_mod_cast sum_range_rowLen_sq_eq_sum_cells μ
  have hrow_sum : (∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℤ)) =
      ∑ _p ∈ μ.cells, (1 : ℤ) := by
    have hcard_int : (μ.card : ℤ) = ∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r : ℤ) := by
      exact_mod_cast YoungDiagram.card_eq_sum_range_rowLen μ le_rfl
    rw [← hcard_int, YoungDiagram.card, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, hcol_sq, hrow_sq, hrow_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,
    show ∑ p ∈ μ.cells, ((2 * (p.1 : ℤ) + 1) - ((2 * (p.2 : ℤ) + 1) + 1)) =
      ∑ p ∈ μ.cells, (2 * (p.1 : ℤ) - 2 * (p.2 : ℤ) - 1) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_cells_durfee_decomp μ (fun p ↦ 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ) - 1), sum_square_diff_int s]
  dsimp only; have hR : ∑ i ∈ Finset.range s, ∑ k ∈ Finset.range (μ.rowLen i - s),
      (2 * (i : ℤ) - 2 * ((s + k : ℕ) : ℤ) - 1) =
      ∑ j ∈ Finset.range s, -(2 * ((s : ℤ) - (j : ℤ)) * ((μ.rowLen j : ℤ) - (s : ℤ)) +
        ((μ.rowLen j : ℤ) - (s : ℤ)) ^ 2) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [sum_rightArm_weight_int, Int.ofNat_sub (durfee_le_rowLen_of_lt (Finset.mem_range.mp hj))]
  have hB : ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range (μ.colLen j - s),
      (2 * ((s + k : ℕ) : ℤ) - 2 * (j : ℤ) - 1) =
      ∑ j ∈ Finset.range s, (2 * ((s : ℤ) - (j : ℤ)) * ((μ.colLen j : ℤ) - (s : ℤ)) +
        ((μ.colLen j : ℤ) - (s : ℤ)) ^ 2 - 2 * ((μ.colLen j : ℤ) - (s : ℤ))) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [sum_bottomLeg_weight_int, Int.ofNat_sub (durfee_le_colLen_of_lt (Finset.mem_range.mp hj))]
  rw [hR, hB, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_range_colLen_eq_sum_min (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ j ∈ Finset.range k, (degreeDiagram G).colLen j = ∑ w : V, min k (G.degree w) := by
  simp_rw [← conjDegSeq_eq_colLen_degreeDiagram, conjDegSeq_def, Finset.card_filter]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfilt : (Finset.range k).filter (fun j ↦ j + 1 ≤ G.degree w) =
      Finset.range (min k (G.degree w)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega
  rw [← Finset.card_filter, hfilt, Finset.card_range]

/-- For every `k ≤ (degreeDiagram G).durfee`, the partial sum of conjugate degrees dominates
`∑ j < k, rowLen j + k`. -/
theorem sum_range_rowLen_add_le_sum_range_colLen (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ (degreeDiagram G).durfee) : (∑ j ∈ Finset.range k, (degreeDiagram G).rowLen j) + k ≤
      ∑ j ∈ Finset.range k, (degreeDiagram G).colLen j := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  have hk_card : k ≤ Fintype.card V := hk.trans (durfee_degreeDiagram_le G)
  let f : ℕ → V := fun j ↦ if h : j < Fintype.card V then degOrderEquiv G ⟨j, h⟩
    else degOrderEquiv G ⟨0, lt_of_lt_of_le hk_pos hk_card⟩
  have hf_inj : Set.InjOn f (Finset.range k) := fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_range.mp ha).trans_le hk_card
    have hb' := (Finset.mem_range.mp hb).trans_le hk_card
    dsimp only [f] at hab; rw [dite_eq_left ha', dite_eq_left hb'] at hab
    exact congrArg Fin.val ((degOrderEquiv G).injective hab)
  let Sk : Finset V := (Finset.range k).image f
  have hSk_card : Sk.card = k := by rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have hrow_Sk : ∑ j ∈ Finset.range k, (degreeDiagram G).rowLen j = ∑ v ∈ Sk, G.degree v := by
    rw [Finset.sum_image hf_inj]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_range.mp hj).trans_le hk_card
    have hrow := rowLen_degreeDiagram G ⟨j, hj'⟩; rw [Fin.val_mk] at hrow
    have hfj : f j = degOrderEquiv G ⟨j, hj'⟩ := dite_eq_left hj'
    rw [hfj, hrow, degSeq_apply]
  have hSk_min : ∑ w ∈ Sk, min k (G.degree w) = k * k := by
    have hconst : ∀ w ∈ Sk, min k (G.degree w) = k := fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hj_k := Finset.mem_range.mp hj; have hj_c := hj_k.trans_le hk_card
      have hdur_le := durfee_le_rowLen_of_lt (hj_k.trans_le hk)
      have hrow := rowLen_degreeDiagram G ⟨j, hj_c⟩; rw [Fin.val_mk] at hrow
      refine min_eq_left ?_
      have hfj : f j = degOrderEquiv G ⟨j, hj_c⟩ := dite_eq_left hj_c
      have hdeg_fj : G.degree (f j) = degSeq G ⟨j, hj_c⟩ := by rw [hfj]; rfl
      rw [hdeg_fj, ← hrow]; exact hk.trans hdur_le
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hSk_card, smul_eq_mul]
  have hout_min : ∑ w ∈ Finset.univ \ Sk, (G.neighborFinset w ∩ Sk).card ≤
      ∑ w ∈ Finset.univ \ Sk, min k (G.degree w) :=
    Finset.sum_le_sum fun w _ ↦ le_min
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq hSk_card)
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree w))
  have hdouble : ∑ v ∈ Sk, (G.neighborFinset v \ Sk).card =
      ∑ w ∈ Finset.univ \ Sk, (G.neighborFinset w ∩ Sk).card := by
    have h1 (v : V) : (G.neighborFinset v \ Sk).card =
        ∑ w ∈ Finset.univ \ Sk, if G.Adj v w then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext w
      simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]; tauto
    have h2 (w : V) : (G.neighborFinset w ∩ Sk).card =
        ∑ v ∈ Sk, if G.Adj v w then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm v w]; tauto
    simp_rw [h1, h2]; exact Finset.sum_comm
  have hin_le : ∑ v ∈ Sk, ((G.neighborFinset v ∩ Sk).card + 1) ≤ k * k := by
    calc ∑ v ∈ Sk, ((G.neighborFinset v ∩ Sk).card + 1)
        ≤ ∑ _v ∈ Sk, k := Finset.sum_le_sum fun v hv ↦ by
          have hcard := Finset.card_le_card (show G.neighborFinset v ∩ Sk ⊆ Sk.erase v from
            fun u hu ↦ by
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
              exact Finset.mem_erase.mpr ⟨hu.1.ne', hu.2⟩)
          rw [Finset.card_erase_of_mem hv, hSk_card] at hcard
          have : 1 ≤ Sk.card := Finset.card_pos.mpr ⟨v, hv⟩; omega
      _ = k * k := by rw [Finset.sum_const, hSk_card, smul_eq_mul]
  have hdeg_split : (∑ j ∈ Finset.range k, (degreeDiagram G).rowLen j) + k =
      (∑ v ∈ Sk, ((G.neighborFinset v ∩ Sk).card + 1)) +
        ∑ v ∈ Sk, (G.neighborFinset v \ Sk).card := by
    rw [hrow_Sk, show k = ∑ _v ∈ Sk, 1 by simp [hSk_card],
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [← G.card_neighborFinset_eq_degree,
      ← Finset.card_inter_add_card_sdiff (G.neighborFinset v) Sk]; ring
  rw [sum_range_colLen_eq_sum_min, ← Finset.sum_sdiff (Finset.subset_univ Sk), hSk_min]; omega

private lemma abel_sum_range_succ (D w : ℕ → ℤ) (hD0 : D 0 = 0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (D (j + 1) - D j) * w j =
      D (m + 1) * w m + ∑ j ∈ Finset.range m, D (j + 1) * (w j - w (j + 1)) := by
  induction m with
  | zero => simp [hD0]
  | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- Characterization (iv) (`HasConjugateLaplacianSpectrum G`) implies characterization (i)
(`HasThresholdDurfeeCond G`). -/
theorem hasThresholdDurfeeCond_of_hasConjugateLaplacianSpectrum
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : HasConjugateLaplacianSpectrum G) :
    HasThresholdDurfeeCond G := by
  classical
  let μ := degreeDiagram G; let s := μ.durfee
  have hlhs_sq : ((laplacianSpectrumMultiset G).map (· ^ 2)).sum =
      ∑ r ∈ Finset.range (μ.colLen 0), ((μ.rowLen r : ℝ) ^ 2 + (μ.rowLen r : ℝ)) := by
    rw [laplacianSpectrumMultiset_eq, Multiset.map_map, Finset.sum_map_val]
    change ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 = _
    rw [show ∑ i : V, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : V ↦ 0 < (G.isHermitian_lapMatrix ℝ).eigenvalues i),
          ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2 from
        (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          simp [le_antisymm hi (G.lapMatrix_eigenvalues_nonneg i)]).symm,
      G.sum_posEigenvalues_sq_eq_sum_degree_sq_add_degree, ← Finset.sum_add_distrib,
      ← (Fintype.sum_equiv (degOrderEquiv G)
        (fun i ↦ (degSeq G i : ℝ) ^ 2 + (degSeq G i : ℝ))
        (fun v ↦ (G.degree v : ℝ) ^ 2 + (G.degree v : ℝ))
        fun i ↦ by simp [degSeq_apply]),
      (Finset.sum_congr rfl fun i _ ↦
        show (degSeq G i : ℝ) ^ 2 + (degSeq G i : ℝ) =
          (μ.rowLen i.val : ℝ) ^ 2 + (μ.rowLen i.val : ℝ) by
        rw [← rowLen_degreeDiagram G i]),
      Fin.sum_univ_eq_sum_range (fun r ↦ (μ.rowLen r : ℝ) ^ 2 + (μ.rowLen r : ℝ))]
    exact (Finset.sum_subset (Finset.range_mono (colLen_zero_degreeDiagram_le G)) fun r _ hr ↦ by
      rw [Finset.mem_range, not_lt] at hr
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hr]; simp).symm
  have hrhs_sq : ((conjDegSpectrumMultiset G).map (· ^ 2)).sum =
      ∑ c ∈ Finset.range (μ.rowLen 0), (μ.colLen c : ℝ) ^ 2 := by
    rw [conjDegSpectrumMultiset_def, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, zero_pow (by norm_num), mul_zero, zero_add,
      Multiset.map_map]
    have hsum := YoungDiagram.sum_map_coe_rowLens μ.transpose (fun c : ℕ ↦ (c : ℝ) ^ 2)
    rw [YoungDiagram.colLen_transpose] at hsum; simp_rw [YoungDiagram.rowLen_transpose] at hsum
    exact hsum
  have hnat_sq : ∑ c ∈ Finset.range (μ.rowLen 0), μ.colLen c ^ 2 =
      ∑ r ∈ Finset.range (μ.colLen 0), (μ.rowLen r ^ 2 + μ.rowLen r) :=
    Nat.cast_injective (R := ℝ) (by
      push_cast; rw [← hrhs_sq, ← hlhs_sq, (hasConjugateLaplacianSpectrum_iff G).mp hG])
  have hint_zero : ∑ j ∈ Finset.range s, ((μ.colLen j : ℤ) - ((μ.rowLen j : ℤ) + 1)) *
        ((μ.colLen j : ℤ) + (μ.rowLen j : ℤ) - 2 * (j : ℤ) - 1) = 0 := by
    rw [← sum_colLen_sq_sub_sum_rowLen_sq_add_eq μ,
      show (∑ c ∈ Finset.range (μ.rowLen 0), (μ.colLen c : ℤ) ^ 2) =
        ∑ r ∈ Finset.range (μ.colLen 0), ((μ.rowLen r : ℤ) ^ 2 + (μ.rowLen r : ℤ)) from by
        exact_mod_cast hnat_sq, sub_self]
  rw [hasThresholdDurfeeCond_iff]; intro i hi; rw [conjDegSeq_eq_colLen_degreeDiagram]
  change μ.colLen i = μ.rowLen i + 1; have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le i) hi
  obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  let D : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range k, ((μ.colLen j : ℤ) - ((μ.rowLen j : ℤ) + 1))
  let w : ℕ → ℤ := fun j ↦ (μ.colLen j : ℤ) + (μ.rowLen j : ℤ) - 2 * (j : ℤ) - 1
  have hD_diff (j : ℕ) : D (j + 1) - D j = (μ.colLen j : ℤ) - ((μ.rowLen j : ℤ) + 1) := by
    dsimp only [D]; rw [Finset.sum_range_succ]; ring
  have hD_nn (k : ℕ) (hk : k ≤ s) : 0 ≤ D k := by
    have hle : (∑ j ∈ Finset.range k, (μ.rowLen j : ℤ)) + (k : ℤ) ≤
        ∑ j ∈ Finset.range k, (μ.colLen j : ℤ) := by
      exact_mod_cast sum_range_rowLen_add_le_sum_range_colLen G hk
    simp only [D, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]; linarith
  have hw_pos (j : ℕ) (hj : j < s) : 0 < w j := by
    have := durfee_le_rowLen_of_lt hj; have := durfee_le_colLen_of_lt hj; dsimp [w]; omega
  have hw_step (j : ℕ) : 0 < w j - w (j + 1) := by
    have := μ.rowLen_anti j (j + 1) (Nat.le_succ j)
    have := μ.colLen_anti j (j + 1) (Nat.le_succ j); dsimp [w]; omega
  have hsum_abel : D (m + 1) * w m + ∑ j ∈ Finset.range m, D (j + 1) * (w j - w (j + 1)) = 0 :=
    (abel_sum_range_succ D w (by simp [D]) m).symm.trans
      ((Finset.sum_congr rfl fun j _ ↦ by rw [hD_diff j]).trans (hm ▸ hint_zero))
  have hterm_nn : ∀ j ∈ Finset.range m, 0 ≤ D (j + 1) * (w j - w (j + 1)) := fun j hj ↦
    mul_nonneg (hD_nn (j + 1) (by have := Finset.mem_range.mp hj; omega)) (le_of_lt (hw_step j))
  have h1_nn : 0 ≤ D (m + 1) * w m :=
    mul_nonneg (hD_nn (m + 1) (by omega)) (le_of_lt (hw_pos m (by omega)))
  have h2_nn : 0 ≤ ∑ j ∈ Finset.range m, D (j + 1) * (w j - w (j + 1)) :=
    Finset.sum_nonneg hterm_nn
  have hD_all : ∀ k ≤ s, D k = 0 := fun k hk ↦ by
    rcases k with _ | k'
    · simp [D]
    · by_cases hk'm : k' = m
      · subst hk'm
        exact (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt (hw_pos k' (by omega)))
      · exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp (by linarith) k'
          (Finset.mem_range.mpr (by have : k' + 1 ≤ m + 1 := hm ▸ hk; omega)))).resolve_right
          (ne_of_gt (hw_step k'))
  have : (μ.colLen i : ℤ) - ((μ.rowLen i : ℤ) + 1) = 0 := by
    rw [← hD_diff i, hD_all (i + 1) hi, hD_all i (Nat.le_of_lt hi), sub_zero]
  omega

end SpectrumToDurfee

/-! ### 6. Five-Way Threshold Characterization (Theorem 2.6) and $C(2, 3, 4, 5)$ Witness -/

section MainTheoremAndWitness

variable {V : Type*} [Fintype V]

/-- **Main five-way threshold characterization (`List.TFAE`)**: for any finite simple graph
`G : SimpleGraph V`, the following are equivalent:
1. Over the Durfee square of `degreeDiagram G`, `conjDegSeq G i = (degreeDiagram G).rowLen i + 1`;
2. `degreeDiagram G` has the $P$-$Q$-$R^t$ Ferrers–Young diagram shape
   (`HasThresholdFYDShape G`);
3. `G` contains no induced `P₄`, `C₄`, or `2K₂`;
4. The Laplacian spectrum multiset of `G` equals `conjDegSpectrumMultiset G`;
5. `G` is a threshold graph (`G.IsThresholdGraph`). -/
theorem tfae_threshold_ferrers_spectrum (G : SimpleGraph V) [DecidableRel G.Adj] : List.TFAE [
      HasThresholdDurfeeCond G, HasThresholdFYDShape G, IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
        IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G),
      HasConjugateLaplacianSpectrum G, G.IsThresholdGraph] := by
  tfae_have 1 ↔ 2 := hasThresholdDurfeeCond_iff_hasThresholdFYDShape G
  tfae_have 1 → 5 := isThresholdGraph_of_hasThresholdDurfeeCond G
  tfae_have 5 ↔ 3 := SimpleGraph.isThresholdGraph_iff_forbidden
  tfae_have 5 → 4 := hasConjugateLaplacianSpectrum_of_isThresholdGraph G
  tfae_have 4 → 1 := hasThresholdDurfeeCond_of_hasConjugateLaplacianSpectrum G
  tfae_finish

/-- Equivalence of `G.IsThresholdGraph` and the Durfee conjugate-degree condition (i). -/
theorem isThresholdGraph_iff_hasThresholdDurfeeCond (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsThresholdGraph ↔ HasThresholdDurfeeCond G := (tfae_threshold_ferrers_spectrum G).out 5 1

/-- Equivalence of `G.IsThresholdGraph` and the $P$-$Q$-$R^t$ Ferrers–Young diagram shape (ii). -/
theorem isThresholdGraph_iff_hasThresholdFYDShape (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsThresholdGraph ↔ HasThresholdFYDShape G := (tfae_threshold_ferrers_spectrum G).out 5 2

/-- Equivalence of `G.IsThresholdGraph` and the conjugate-degree Laplacian spectrum condition
(iv). -/
theorem isThresholdGraph_iff_hasConjugateLaplacianSpectrum
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsThresholdGraph ↔ HasConjugateLaplacianSpectrum G :=
  (tfae_threshold_ferrers_spectrum G).out 5 4

/-- Equivalence of the Durfee condition (i) and `{P₄, C₄, 2K₂}`-freeness (iii). -/
theorem hasThresholdDurfeeCond_iff_forbidden (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdDurfeeCond G ↔ IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G) :=
  (tfae_threshold_ferrers_spectrum G).out 1 3

/-- Equivalence of the $P$-$Q$-$R^t$ Ferrers–Young diagram shape (ii) and
`{P₄, C₄, 2K₂}`-freeness (iii). -/
theorem hasThresholdFYDShape_iff_forbidden (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdFYDShape G ↔ IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G) :=
  (tfae_threshold_ferrers_spectrum G).out 2 3

/-- Equivalence of the conjugate-degree Laplacian spectrum condition (iv) and
`{P₄, C₄, 2K₂}`-freeness (iii). -/
theorem hasConjugateLaplacianSpectrum_iff_forbidden (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasConjugateLaplacianSpectrum G ↔ IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G) :=
  (tfae_threshold_ferrers_spectrum G).out 4 3

/-- Equivalence of the Durfee condition (i) and the conjugate-degree Laplacian spectrum
condition (iv). -/
theorem hasThresholdDurfeeCond_iff_hasConjugateLaplacianSpectrum
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdDurfeeCond G ↔ HasConjugateLaplacianSpectrum G :=
  (tfae_threshold_ferrers_spectrum G).out 1 4

/-- Equivalence of the $P$-$Q$-$R^t$ Ferrers–Young diagram shape (ii) and the conjugate-degree
Laplacian spectrum condition (iv). -/
theorem hasThresholdFYDShape_iff_hasConjugateLaplacianSpectrum
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasThresholdFYDShape G ↔ HasConjugateLaplacianSpectrum G :=
  (tfae_threshold_ferrers_spectrum G).out 2 4

/-- Bag sizes `(2, 3, 4, 5)` for the 14-vertex threshold graph $C(2, 3, 4, 5)$. -/
@[nolint defsWithUnderscore]
abbrev c2345Size : Fin 4 → ℕ | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5

/-- Definitional expansion of `c2345Size`. -/
theorem c2345Size_def : c2345Size = ![2, 3, 4, 5] := by ext i; fin_cases i <;> rfl

/-- The 14-vertex connected threshold graph $C(2, 3, 4, 5)$ with alternating creation bags of
sizes `2` (coclique), `3` (clique), `4` (coclique), and `5` (clique). -/
@[expose, nolint defsWithUnderscore]
def c2345Graph : SimpleGraph (Σ i : Fin 4, Fin (c2345Size i)) :=
  SimpleGraph.thresholdBagGraph false c2345Size

/-- Definitional expansion of `c2345Graph`. -/
theorem c2345Graph_def : c2345Graph = SimpleGraph.thresholdBagGraph false c2345Size := rfl

/-- Decidable adjacency instance for `c2345Graph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelC2345GraphAdj : DecidableRel c2345Graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.thresholdBagGraph false c2345Size).Adj)

/-- `c2345Graph` is a threshold graph. -/
theorem c2345Graph_isThreshold : c2345Graph.IsThresholdGraph :=
  SimpleGraph.isThresholdGraph_thresholdBagGraph false c2345Size

/-- `c2345Graph` is connected. -/
theorem c2345Graph_connected : c2345Graph.Connected :=
  (SimpleGraph.connected_thresholdBagGraph_false_iff (by decide)
    (fun i ↦ by fin_cases i <;> decide)).mpr (Or.inl ⟨2, rfl⟩)

private def c2345DegOrder : Fin 14 ≃ (Σ i : Fin 4, Fin (c2345Size i)) where
  toFun := ![⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩,
    ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩]
  invFun := fun ⟨i, x⟩ ↦
    match i.val, x.val with
    | 0, 0 => 8 | 0, 1 => 9 | 1, 0 => 5 | 1, 1 => 6 | 1, 2 => 7
    | 2, 0 => 10 | 2, 1 => 11 | 2, 2 => 12 | 2, 3 => 13
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 3 | _, _ => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> fin_cases x <;> rfl

private def c2345AdjBool (u v : Σ i : Fin 4, Fin (c2345Size i)) : Bool :=
  decide (u ≠ v) && ((max u.1 v.1).val % 2 == 1)

private lemma c2345Graph_adj_iff (u v : Σ i : Fin 4, Fin (c2345Size i)) :
    c2345Graph.Adj u v ↔ c2345AdjBool u v = true := by
  rw [c2345Graph_def, SimpleGraph.thresholdBagGraph_adj, SimpleGraph.thresholdBagType_def]
  simp only [c2345AdjBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine and_congr Iff.rfl ?_
  rcases Nat.mod_two_eq_zero_or_one (max u.1 v.1).val with h | h <;> simp

/-- Explicit Ferrers–Young diagram of $C(2, 3, 4, 5)$, with row lengths
`[13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5]`. -/
theorem degreeDiagram_c2345Graph : degreeDiagram c2345Graph =
      YoungDiagram.ofRowLensFin ![13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5]
        (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  have hcard : Fintype.card (Σ i : Fin 4, Fin (c2345Size i)) = 14 := by decide
  let σ := (finCongr hcard).trans c2345DegOrder
  have hdeg : ∀ i : Fin 14, c2345Graph.degree (c2345DegOrder i) =
      (![13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5] : Fin 14 → ℕ) i := by
    simp_rw [fun v ↦ show c2345Graph.degree v =
      (Finset.univ.filter fun u ↦ c2345AdjBool v u = true).card by
      rw [← c2345Graph.card_neighborFinset_eq_degree]; congr 1; ext u
      simp [SimpleGraph.mem_neighborFinset, c2345Graph_adj_iff]]
    decide
  have hσ : Antitone (fun i ↦ c2345Graph.degree (σ i)) := fun i j hij ↦ by
    change c2345Graph.degree (c2345DegOrder (finCongr hcard i)) ≥
      c2345Graph.degree (c2345DegOrder (finCongr hcard j))
    rw [hdeg, hdeg]; exact Fin.antitone_iff_succ_le.mpr (by decide) (Fin.val_le_of_le hij)
  rw [← degreeDiagram_unique c2345Graph σ hσ]
  refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_); by_cases hk : k < 14
  · have h1 := YoungDiagram.rowLen_ofRowLensFin (fun i ↦ c2345Graph.degree (σ i)) hσ
      ⟨k, hcard.symm ▸ hk⟩
    have h2 := YoungDiagram.rowLen_ofRowLensFin ![13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5]
      (Fin.antitone_iff_succ_le.mpr (by decide)) ⟨k, hk⟩
    rw [Fin.val_mk] at h1 h2; rw [h1, h2]; exact hdeg ⟨k, hk⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hk)]

/-- The Durfee square side length of $C(2, 3, 4, 5)$ is `8`. -/
theorem durfee_degreeDiagram_c2345Graph : (degreeDiagram c2345Graph).durfee = 8 := by
  rw [degreeDiagram_c2345Graph]; apply le_antisymm
  · rw [← not_lt, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_ofRowLensFin_iff]
    rintro ⟨h8, hlt⟩; have : (⟨8, h8⟩ : Fin 14) = 8 := rfl
    rw [this] at hlt; exact absurd hlt (by decide)
  · rw [← Nat.lt_iff_add_one_le, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_ofRowLensFin_iff]
    exact ⟨by decide, by decide⟩

/-- Concrete non-degenerate witness on $C(2, 3, 4, 5)$: it satisfies all five equivalent
characterizations (`HasThresholdDurfeeCond`, `HasThresholdFYDShape`, `{P₄, C₄, 2K₂}`-freeness,
`HasConjugateLaplacianSpectrum`, `IsThresholdGraph`), and its Laplacian spectrum multiset equals
`{0, 14, 14, 14, 14, 14, 10, 10, 10, 8, 5, 5, 5, 5}`. -/
theorem c2345Graph_threshold_and_spectrum_witness : HasThresholdDurfeeCond c2345Graph ∧
      HasThresholdFYDShape c2345Graph ∧ (IsEmpty (SimpleGraph.pathGraph 4 ↪g c2345Graph) ∧
        IsEmpty (SimpleGraph.cycleGraph 4 ↪g c2345Graph) ∧
        IsEmpty (SimpleGraph.twoK2Graph ↪g c2345Graph)) ∧
      HasConjugateLaplacianSpectrum c2345Graph ∧ laplacianSpectrumMultiset c2345Graph =
        ([0, 14, 14, 14, 14, 14, 10, 10, 10, 8, 5, 5, 5, 5] : List ℝ) := by
  have _ : Nonempty (Σ i : Fin 4, Fin (c2345Size i)) := ⟨⟨0, 0⟩⟩
  have h1 := (isThresholdGraph_iff_hasThresholdDurfeeCond c2345Graph).mp c2345Graph_isThreshold
  have h2 := (isThresholdGraph_iff_hasThresholdFYDShape c2345Graph).mp c2345Graph_isThreshold
  have h3 := SimpleGraph.isThresholdGraph_iff_forbidden.mp c2345Graph_isThreshold
  have h4 :=
    (isThresholdGraph_iff_hasConjugateLaplacianSpectrum c2345Graph).mp c2345Graph_isThreshold
  have hnat : (List.range 13).map (fun j ↦ (Finset.univ.filter fun i : Fin 14 ↦
      j < (![13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5] : Fin 14 → ℕ) i).card) =
      [14, 14, 14, 14, 14, 10, 10, 10, 8, 5, 5, 5, 5] := by decide
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [(hasConjugateLaplacianSpectrum_iff c2345Graph).mp h4,
    conjDegSpectrumMultiset_eq_cons_range_colLen,
    show Fintype.card (Σ i : Fin 4, Fin (c2345Size i)) = 14 by decide, degreeDiagram_c2345Graph]
  simp_rw [YoungDiagram.colLen_ofRowLensFin]
  have hrange : (Finset.range (14 - 1)).val = (List.range 13 : Multiset ℕ) := rfl
  rw [hrange]
  have hcast : Multiset.map (fun x ↦ ((Finset.univ.filter fun i : Fin 14 ↦
      x < (![13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5] : Fin 14 → ℕ) i).card : ℝ))
      (List.range 13 : Multiset ℕ) =
      ([14, 14, 14, 14, 14, 10, 10, 10, 8, 5, 5, 5, 5] : List ℝ) := by
    change (((List.range 13).map ((Nat.cast : ℕ → ℝ) ∘ fun x ↦ (Finset.univ.filter fun i : Fin 14 ↦
      x < (![13, 13, 13, 13, 13, 9, 9, 9, 8, 8, 5, 5, 5, 5] : Fin 14 → ℕ) i).card)) :
      Multiset ℝ) = _
    rw [← List.map_map, hnat]; rfl
  exact congrArg (0 ::ₘ ·) hcast

end MainTheoremAndWitness


end Papers.arxiv_2605_03645
