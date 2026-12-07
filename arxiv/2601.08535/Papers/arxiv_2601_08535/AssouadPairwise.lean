module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.AssouadUniformBound

/-!
# Section VI-C & Section III-A: Literal Pairwise Assouad's Lemma and Uniform Lower Bound

Direct formalization of literal Lemma VI.3 (eqs. (36)–(37), lines
417–429) of Haricharan Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side
Information"* (`arXiv:2601.08535v2`), using only the literal pairwise Hamming separation condition
`∀ u v, ∀ a ∈ A, lam * (hammingDist u v : ℝ) ≤ L (θ u) a + L (θ v) a` for an arbitrary
nonnegative loss `L` (without any coordinatewise loss decomposition `Lcoord`), together with its
direct deduction of Theorem III.3 (eq. (16), lines 177–181). All
theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08535.sum_le_of_add_ge_hammingDist`,
  `Papers.arxiv_2601_08535.sum_min_le_sum_mul_of_add_ge_hammingDist`: hypercube edge-vs-LP and
  finite layer-cake overlap inequalities on `{0, 1}^l`.
* `Papers.arxiv_2601_08535.worstCaseRisk_ge_assouad_pairwise`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_ge_assouad_pairwise`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_assouad_pairwise`: literal pairwise Assouad's Lemma.
* `Papers.arxiv_2601_08535.minimaxL2Risk_open_simplexBarycenter_ge_of_tau_pairwise`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_simplexBarycenter_ge_of_tau_pairwise`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_open_simplexBarycenter_ge_pairwise`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_simplexBarycenter_ge_pairwise`: Theorem III.3 uniform
  lower bounds deduced directly from literal pairwise Assouad's Lemma.

## Source correspondence

* `main.tex`: Section VI-C (lines 417–429)
  and Section III-A (lines 177–181).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_08535

open scoped BigOperators
open Convex ProbabilityTheory InformationTheory

/-! ### 1. Hypercube Subset Edge-vs-LP and Layer-Cake Overlap Lemmas -/

section HypercubeOverlap

private lemma hypercubeFlip_cons_zero {l : ℕ} (b : Bool) (w : Fin l → Bool) :
    hypercubeFlip (Fin.cons b w : Fin (l + 1) → Bool) 0 = Fin.cons (!b) w := by
  ext r; cases r using Fin.cases with
  | zero => simp
  | succ j => simp [hypercubeFlip_of_ne _ (Fin.succ_ne_zero j)]

private lemma hypercubeFlip_cons_succ {l : ℕ} (b : Bool) (w : Fin l → Bool) (j : Fin l) :
    hypercubeFlip (Fin.cons b w : Fin (l + 1) → Bool) j.succ = Fin.cons b (hypercubeFlip w j) := by
  ext r; cases r using Fin.cases with
  | zero => simp [hypercubeFlip_of_ne _ (Fin.succ_ne_zero j).symm]
  | succ k =>
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hypercubeFlip_of_ne _ (Fin.succ_inj.ne.mpr hkj), hypercubeFlip_of_ne _ hkj]

private lemma cast_hammingDist_cons {l : ℕ} (b₁ b₂ : Bool) (u v : Fin l → Bool) :
    (hammingDist (Fin.cons b₁ u : Fin (l + 1) → Bool)
        (Fin.cons b₂ v : Fin (l + 1) → Bool) : ℝ) =
      (if b₁ ≠ b₂ then (1 : ℝ) else 0) + (hammingDist u v : ℝ) := by
  rw [cast_hammingDist_eq_sum, cast_hammingDist_eq_sum, Fin.sum_univ_succ]; simp

private lemma sum_hypercube_succ {l : ℕ} (f : (Fin (l + 1) → Bool) → ℝ) :
    (∑ v : Fin (l + 1) → Bool, f v) =
      ∑ w : Fin l → Bool, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (l + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]; rfl

private lemma sum_finset_eq_sum_univ_ite {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (g : α → ℝ) : (∑ v ∈ S, g v) = ∑ v : α, if v ∈ S then g v else 0 := by
  simp [Finset.sum_ite_mem]

private lemma sum_finset_flip_eq_sum_univ {m : ℕ} (S : Finset (Fin m → Bool)) (r : Fin m) :
    (∑ v ∈ S, if hypercubeFlip v r ∈ S then (1 : ℝ) else 0) =
      ∑ v : Fin m → Bool, if v ∈ S ∧ hypercubeFlip v r ∈ S then (1 : ℝ) else 0 := by
  rw [sum_finset_eq_sum_univ_ite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ S <;> by_cases hvr : hypercubeFlip v r ∈ S <;> simp [hv, hvr]

/-- Hypercube subset edge-vs-LP inequality: if `x` is nonnegative on `S ⊆ {0, 1}^l` and
`(hammingDist u v : ℝ) ≤ x u + x v` for all `u, v ∈ S`, then the number of oriented edges of the
`l`-cube with both endpoints in `S` is at most `2 * ∑ v ∈ S, x v`. -/
theorem sum_le_of_add_ge_hammingDist (l : ℕ) (S : Finset (Fin l → Bool))
    (x : (Fin l → Bool) → ℝ) (hx_nonneg : ∀ v ∈ S, 0 ≤ x v)
    (hx_pair : ∀ u ∈ S, ∀ v ∈ S, (hammingDist u v : ℝ) ≤ x u + x v) :
    (∑ r : Fin l, ∑ v ∈ S, if hypercubeFlip v r ∈ S then (1 : ℝ) else 0) ≤
      2 * ∑ v ∈ S, x v := by
  induction l with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg hx_nonneg)
  | succ l ih =>
      let S₀ := Finset.univ.filter (fun w : Fin l → Bool ↦ Fin.cons false w ∈ S)
      let S₁ := Finset.univ.filter (fun w : Fin l → Bool ↦ Fin.cons true w ∈ S)
      have hw₀ (w : Fin l → Bool) : w ∈ S₀ ↔ Fin.cons false w ∈ S := by simp [S₀]
      have hw₁ (w : Fin l → Bool) : w ∈ S₁ ↔ Fin.cons true w ∈ S := by simp [S₁]
      let y : (Fin l → Bool) → ℝ := fun w ↦
        if w ∈ S₀ ∧ w ∈ S₁ then (x (Fin.cons false w) + x (Fin.cons true w) - 1) / 2
        else if w ∈ S₀ then x (Fin.cons false w) else x (Fin.cons true w)
      have hy_nonneg_union : ∀ w ∈ S₀ ∪ S₁, 0 ≤ y w := by
        intro w hw
        rw [Finset.mem_union] at hw
        by_cases h0 : w ∈ S₀ <;> by_cases h1 : w ∈ S₁
        · have hpair := hx_pair _ ((hw₀ w).mp h0) _ ((hw₁ w).mp h1)
          have hdist : (hammingDist (Fin.cons false w : Fin (l + 1) → Bool)
              (Fin.cons true w : Fin (l + 1) → Bool) : ℝ) = 1 := by
            rw [cast_hammingDist_cons, hammingDist_self]; simp
          simp only [y, h0, h1, and_self, ↓reduceIte]; linarith
        · simp only [y, h0, h1, and_false, ↓reduceIte]; exact hx_nonneg _ ((hw₀ w).mp h0)
        · simp only [y, h0, h1, false_and, ↓reduceIte]; exact hx_nonneg _ ((hw₁ w).mp h1)
        · exact absurd hw (by simp [h0, h1])
      have hy_pair_union :
          ∀ u ∈ S₀ ∪ S₁, ∀ v ∈ S₀ ∪ S₁, (hammingDist u v : ℝ) ≤ y u + y v := by
        intro u hu v hv
        rw [Finset.mem_union] at hu hv
        have h00 (hu0 : u ∈ S₀) (hv0 : v ∈ S₀) :
            (hammingDist u v : ℝ) ≤ x (Fin.cons false u) + x (Fin.cons false v) := by
          simpa [cast_hammingDist_cons] using hx_pair _ ((hw₀ u).mp hu0) _ ((hw₀ v).mp hv0)
        have h11 (hu1 : u ∈ S₁) (hv1 : v ∈ S₁) :
            (hammingDist u v : ℝ) ≤ x (Fin.cons true u) + x (Fin.cons true v) := by
          simpa [cast_hammingDist_cons] using hx_pair _ ((hw₁ u).mp hu1) _ ((hw₁ v).mp hv1)
        have h01 (hu0 : u ∈ S₀) (hv1 : v ∈ S₁) :
            1 + (hammingDist u v : ℝ) ≤ x (Fin.cons false u) + x (Fin.cons true v) := by
          simpa [cast_hammingDist_cons] using hx_pair _ ((hw₀ u).mp hu0) _ ((hw₁ v).mp hv1)
        have h10 (hu1 : u ∈ S₁) (hv0 : v ∈ S₀) :
            1 + (hammingDist u v : ℝ) ≤ x (Fin.cons true u) + x (Fin.cons false v) := by
          simpa [cast_hammingDist_cons] using hx_pair _ ((hw₁ u).mp hu1) _ ((hw₀ v).mp hv0)
        by_cases hu0 : u ∈ S₀ <;> by_cases hu1 : u ∈ S₁ <;>
          by_cases hv0 : v ∈ S₀ <;> by_cases hv1 : v ∈ S₁
        all_goals
          simp only [y, hu0, hu1, hv0, hv1, and_true, and_false, ↓reduceIte]
          try exact Or.elim hu (absurd · hu0) (absurd · hu1)
          try exact Or.elim hv (absurd · hv0) (absurd · hv1)
        · linarith [h01 hu0 hv1, h10 hu1 hv0]
        · linarith [h00 hu0 hv0, h10 hu1 hv0]
        · linarith [h01 hu0 hv1, h11 hu1 hv1]
        · linarith [h00 hu0 hv0, h01 hu0 hv1]
        · exact h00 hu0 hv0
        · linarith [h01 hu0 hv1]
        · linarith [h10 hu1 hv0, h11 hu1 hv1]
        · linarith [h10 hu1 hv0]
        · exact h11 hu1 hv1
      have ih_union := ih (S₀ ∪ S₁) y hy_nonneg_union hy_pair_union
      have ih_inter := ih (S₀ ∩ S₁) y
        (fun w hw ↦ hy_nonneg_union w (Finset.inter_subset_union hw))
        (fun u hu v hv ↦
          hy_pair_union u (Finset.inter_subset_union hu) v (Finset.inter_subset_union hv))
      have h_x_sum :
          (∑ w ∈ S₀ ∪ S₁, y w) + (∑ w ∈ S₀ ∩ S₁, y w) + ((S₀ ∩ S₁).card : ℝ) =
            ∑ v ∈ S, x v := by
        rw [sum_finset_eq_sum_univ_ite (S₀ ∪ S₁) y, sum_finset_eq_sum_univ_ite (S₀ ∩ S₁) y,
          Finset.card_eq_sum_ones, Nat.cast_sum]
        simp only [Nat.cast_one]
        rw [sum_finset_eq_sum_univ_ite (S₀ ∩ S₁) (fun _ ↦ (1 : ℝ)), ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, sum_finset_eq_sum_univ_ite S x, sum_hypercube_succ]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [Finset.mem_union, Finset.mem_inter, hw₀, hw₁]
        by_cases h0 : Fin.cons false w ∈ S <;> by_cases h1 : Fin.cons true w ∈ S <;>
          simp [y, S₀, S₁, h0, h1]
      have h_r0 :
          (∑ v ∈ S, if hypercubeFlip v 0 ∈ S then (1 : ℝ) else 0) =
            2 * ((S₀ ∩ S₁).card : ℝ) := by
        rw [sum_finset_flip_eq_sum_univ, sum_hypercube_succ,
          Finset.card_eq_sum_ones, Nat.cast_sum]
        simp only [Nat.cast_one]
        rw [sum_finset_eq_sum_univ_ite (S₀ ∩ S₁) (fun _ ↦ (1 : ℝ)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hypercubeFlip_cons_zero, hypercubeFlip_cons_zero]
        simp only [Bool.not_false, Bool.not_true, Finset.mem_inter, hw₀, hw₁]
        by_cases h0 : Fin.cons false w ∈ S <;> by_cases h1 : Fin.cons true w ∈ S <;>
          simp [h0, h1]
        norm_num
      have h_rsucc :
          (∑ j : Fin l, ∑ v ∈ S, if hypercubeFlip v j.succ ∈ S then (1 : ℝ) else 0) ≤
            (∑ j : Fin l, ∑ w ∈ S₀ ∪ S₁, if hypercubeFlip w j ∈ S₀ ∪ S₁ then (1 : ℝ) else 0) +
              (∑ j : Fin l, ∑ w ∈ S₀ ∩ S₁, if hypercubeFlip w j ∈ S₀ ∩ S₁ then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [sum_finset_flip_eq_sum_univ S j.succ, sum_hypercube_succ,
          sum_finset_flip_eq_sum_univ (S₀ ∪ S₁) j, sum_finset_flip_eq_sum_univ (S₀ ∩ S₁) j,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [hypercubeFlip_cons_succ, hypercubeFlip_cons_succ]
        simp only [Finset.mem_union, Finset.mem_inter, hw₀, hw₁]
        by_cases h1 : Fin.cons false w ∈ S <;> by_cases h2 : Fin.cons true w ∈ S <;>
          by_cases h3 : Fin.cons false (hypercubeFlip w j) ∈ S <;>
          by_cases h4 : Fin.cons true (hypercubeFlip w j) ∈ S <;>
          simp [h1, h2, h3, h4]
      rw [Fin.sum_univ_succ]; linarith

/-- Finite layer-cake weighted overlap inequality on `{0, 1}^l`: if `p, x : (Fin l → Bool) → ℝ`
are nonnegative and `(hammingDist u v : ℝ) ≤ x u + x v` for all `u, v`, then
`∑ r, ∑ v, min (p v) (p (hypercubeFlip v r)) ≤ 2 * ∑ v, p v * x v`. -/
theorem sum_min_le_sum_mul_of_add_ge_hammingDist (l : ℕ) (p x : (Fin l → Bool) → ℝ)
    (hp_nonneg : ∀ v, 0 ≤ p v) (hx_nonneg : ∀ v, 0 ≤ x v)
    (hx_pair : ∀ u v, (hammingDist u v : ℝ) ≤ x u + x v) :
    (∑ r : Fin l, ∑ v : Fin l → Bool, min (p v) (p (hypercubeFlip v r))) ≤
      2 * ∑ v : Fin l → Bool, p v * x v := by
  suffices h : ∀ (k : ℕ) (q : (Fin l → Bool) → ℝ),
      (∀ v, 0 ≤ q v) → (Finset.univ.filter (fun v : Fin l → Bool ↦ 0 < q v)).card ≤ k →
      (∑ r : Fin l, ∑ v : Fin l → Bool, min (q v) (q (hypercubeFlip v r))) ≤
        2 * ∑ v : Fin l → Bool, q v * x v from
    h (Finset.univ.filter (fun v : Fin l → Bool ↦ 0 < p v)).card p hp_nonneg le_rfl
  intro k
  induction k with
  | zero =>
      intro q hq_nonneg hk
      have hq0 (v : Fin l → Bool) : q v = 0 := le_antisymm
        (le_of_not_gt fun hpos ↦ by
          have hmem : v ∈ Finset.univ.filter (fun v : Fin l → Bool ↦ 0 < q v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩
          have := Finset.card_pos.mpr ⟨v, hmem⟩
          omega)
        (hq_nonneg v)
      simp [hq0]
  | succ m ih =>
      intro q hq_nonneg hk
      set S : Finset (Fin l → Bool) := Finset.univ.filter (fun v : Fin l → Bool ↦ 0 < q v)
      by_cases hS : S.Nonempty
      · obtain ⟨v₀, hv₀S, hv₀_min⟩ := Finset.exists_min_image S q hS
        set mval : ℝ := q v₀
        have hmval_pos : 0 < mval := (Finset.mem_filter.mp hv₀S).2
        let q' : (Fin l → Bool) → ℝ := fun v ↦ if v ∈ S then q v - mval else 0
        have hq'_nonneg (v : Fin l → Bool) : 0 ≤ q' v := by
          dsimp [q']; split_ifs with hv
          · exact sub_nonneg.mpr (hv₀_min v hv)
          · exact le_rfl
        have hS'_card : (Finset.univ.filter (fun v : Fin l → Bool ↦ 0 < q' v)).card ≤ m := by
          have hsub : Finset.univ.filter (fun v : Fin l → Bool ↦ 0 < q' v) ⊆ S.erase v₀ := by
            intro v hv; rw [Finset.mem_filter] at hv; dsimp [q'] at hv; split_ifs at hv with hvS
            · exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; linarith, hvS⟩
            · linarith
          have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hv₀S] at h1; omega
        have hq0_not (w : Fin l → Bool) (hw : w ∉ S) : q w = 0 := le_antisymm
          (le_of_not_gt fun hpos ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpos⟩))
          (hq_nonneg w)
        have hq_eq (v : Fin l → Bool) : q v = q' v + if v ∈ S then mval else 0 := by
          dsimp [q']; split_ifs with hv
          · ring
          · simp [hq0_not v hv]
        have hmin_eq (u v : Fin l → Bool) :
            min (q u) (q v) = min (q' u) (q' v) + if u ∈ S ∧ v ∈ S then mval else 0 := by
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · simp only [q', hu, hv, and_self, ↓reduceIte]
            rcases le_total (q u) (q v) with huv | huv
            · rw [min_eq_left huv, min_eq_left (sub_le_sub_right huv mval)]; ring
            · rw [min_eq_right huv, min_eq_right (sub_le_sub_right huv mval)]; ring
          · simp [q', hu, hv, hq0_not v hv, min_eq_right (hq_nonneg u),
              min_eq_right (sub_nonneg.mpr (hv₀_min u hu))]
          · simp [q', hu, hv, hq0_not u hu, min_eq_left (hq_nonneg v),
              min_eq_left (sub_nonneg.mpr (hv₀_min v hv))]
          · simp [q', hu, hv, hq0_not u hu, hq0_not v hv]
        have h_ih := ih q' hq'_nonneg hS'_card
        have h_edge := mul_le_mul_of_nonneg_left
          (sum_le_of_add_ge_hammingDist l S x (fun v _ ↦ hx_nonneg v) (fun u _ v _ ↦ hx_pair u v))
          hmval_pos.le
        have h_lhs :
            (∑ r : Fin l, ∑ v : Fin l → Bool, min (q v) (q (hypercubeFlip v r))) =
              (∑ r : Fin l, ∑ v : Fin l → Bool, min (q' v) (q' (hypercubeFlip v r))) +
                mval * ∑ r : Fin l, ∑ v ∈ S, if hypercubeFlip v r ∈ S then (1 : ℝ) else 0 := by
          simp_rw [hmin_eq, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sum_finset_eq_sum_univ_ite S
            (fun v ↦ mval * if hypercubeFlip v r ∈ S then (1 : ℝ) else 0)]
          exact Finset.sum_congr rfl fun v _ ↦ by
            by_cases hv : v ∈ S <;> by_cases hvr : hypercubeFlip v r ∈ S <;> simp [hv, hvr]
        have h_rhs :
            2 * ∑ v : Fin l → Bool, q v * x v =
              (2 * ∑ v : Fin l → Bool, q' v * x v) + mval * (2 * ∑ v ∈ S, x v) := by
          have hpt (v : Fin l → Bool) :
              q v * x v = q' v * x v + if v ∈ S then mval * x v else 0 := by
            rw [hq_eq v]; split_ifs <;> ring
          have h_sum_ite :
              (∑ v : Fin l → Bool, if v ∈ S then mval * x v else 0) = mval * ∑ v ∈ S, x v := by
            rw [← sum_finset_eq_sum_univ_ite, ← Finset.mul_sum]
          simp_rw [hpt, Finset.sum_add_distrib, h_sum_ite]; ring
        linarith
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        exact ih q hq_nonneg (by change S.card ≤ m; rw [hS0]; simp)

end HypercubeOverlap

/-! ### 2. Literal Pairwise Assouad's Lemma (Lemma VI.3) and Uniform Lower Bound (Theorem III.3) -/

section PairwiseAssouad

/-- Literal pairwise Assouad's Lemma: for any nonnegative loss `L` on action set `A` satisfying
`∀ u v, ∀ a ∈ A, lam * (hammingDist u v : ℝ) ≤ L (θ u) a + L (θ v) a` and adjacent KL
divergence bound `B`, every `A`-valued estimator incurs expected loss at least
`(l * lam / 4) * exp (-n * B)` at some vertex `v : Fin l → Bool`. -/
theorem worstCaseRisk_ge_assouad_pairwise {d n l : ℕ} {Action : Type*} (A : Set Action)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ probSimplex (Fin d))
    (θ : (Fin l → Bool) → EuclideanSpace ℝ (Fin d))
    (hθ_mem : ∀ v, θ v ∈ S) (hθ_pos : ∀ v i, 0 < θ v i)
    (L : EuclideanSpace ℝ (Fin d) → Action → ℝ) (hL_nonneg : ∀ π a, 0 ≤ L π a)
    {lam B : ℝ}
    (hL_sep : ∀ u v, ∀ a ∈ A, lam * (hammingDist u v : ℝ) ≤ L (θ u) a + L (θ v) a)
    (hkl : ∀ v (r : Fin l), discreteKLDiv (θ v).ofLp (θ (hypercubeFlip v r)).ofLp ≤ B)
    (πhat : (Fin n → Fin d) → Action) (hπhat : ∀ x, πhat x ∈ A) :
    ∃ v : Fin l → Bool,
      ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B) ≤
        iidExpect (n := n) (θ v) (fun x ↦ L (θ v) (πhat x)) := by
  have hθ_prob : ∀ v, θ v ∈ probSimplex (Fin d) := fun v ↦ hS (hθ_mem v)
  rcases le_or_gt ((l : ℝ) * lam) 0 with hllam | hllam
  · refine ⟨fun _ ↦ false, ?_⟩
    have hnonpos : ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hllam (by norm_num))
        (Real.exp_nonneg _)
    exact hnonpos.trans (iidExpect_nonneg (hθ_prob _) fun x ↦ hL_nonneg _ (πhat x))
  have hl : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hllam
  have hlam : 0 < lam := pos_of_mul_pos_right hllam (Nat.cast_nonneg l)
  have hsum_x :
      (∑ x : Fin n → Fin d, ∑ r : Fin l, ∑ v : Fin l → Bool,
        min (sampleProb (θ v) x) (sampleProb (θ (hypercubeFlip v r)) x)) ≤
      ∑ x : Fin n → Fin d, 2 * ∑ v : Fin l → Bool,
        sampleProb (θ v) x * (L (θ v) (πhat x) / lam) :=
    Finset.sum_le_sum fun x _ ↦ sum_min_le_sum_mul_of_add_ge_hammingDist l
      (fun v ↦ sampleProb (θ v) x) (fun v ↦ L (θ v) (πhat x) / lam)
      (fun v ↦ sampleProb_nonneg (hθ_prob v) x)
      (fun v ↦ div_nonneg (hL_nonneg (θ v) (πhat x)) hlam.le)
      (fun u v ↦ by
        rw [← add_div, le_div_iff₀ hlam, mul_comm]; exact hL_sep u v (πhat x) (hπhat x))
  have hlhs_ge :
      ((l : ℝ) * (2 : ℝ) ^ l) * ((1 / 2 : ℝ) * Real.exp (-(n : ℝ) * B)) ≤
        ∑ x : Fin n → Fin d, ∑ r : Fin l, ∑ v : Fin l → Bool,
          min (sampleProb (θ v) x) (sampleProb (θ (hypercubeFlip v r)) x) := by
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin d)))]
    have hsum_vr := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin l))) ↦
      Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin l → Bool))) ↦
        half_exp_neg_mul_discreteKLDiv_le_sum_min_sampleProb (n := n)
          (hθ_prob v) (hθ_prob (hypercubeFlip v r))
          (hθ_pos v) (hθ_pos (hypercubeFlip v r)) (hkl v r)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
      using hsum_vr
  have hrhs_eq :
      (∑ x : Fin n → Fin d, 2 * ∑ v : Fin l → Bool,
          sampleProb (θ v) x * (L (θ v) (πhat x) / lam)) =
        (2 / lam) * ∑ v : Fin l → Bool, iidExpect (n := n) (θ v) (fun x ↦ L (θ v) (πhat x)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [iidExpect_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hcomb :
      (∑ _v : Fin l → Bool, ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B)) ≤
        ∑ v : Fin l → Bool, iidExpect (n := n) (θ v) (fun x ↦ L (θ v) (πhat x)) := by
    have hmul := mul_le_mul_of_nonneg_left (hlhs_ge.trans (hsum_x.trans_eq hrhs_eq))
      (by positivity : 0 ≤ lam / 2)
    have hlam0 : lam ≠ 0 := hlam.ne'
    rw [show (lam / 2) * ((2 / lam) *
        ∑ v : Fin l → Bool, iidExpect (n := n) (θ v) (fun x ↦ L (θ v) (πhat x))) =
      ∑ v : Fin l → Bool, iidExpect (n := n) (θ v) (fun x ↦ L (θ v) (πhat x)) by field_simp] at hmul
    refine le_trans (le_of_eq ?_) hmul
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hcomb
  exact ⟨v, hv⟩

/-- Literal pairwise Assouad lower bound on worst-case squared $\ell_2$-risk
`worstCaseL2Risk S πhat`. -/
theorem worstCaseL2Risk_ge_assouad_pairwise {d n l : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (θ : (Fin l → Bool) → EuclideanSpace ℝ (Fin d))
    (hθ_mem : ∀ v, θ v ∈ S) (hθ_pos : ∀ v i, 0 < θ v i) {lam B : ℝ}
    (hL_sep : ∀ u v a, lam * (hammingDist u v : ℝ) ≤ dist (θ u) a ^ 2 + dist (θ v) a ^ 2)
    (hkl : ∀ v (r : Fin l), discreteKLDiv (θ v).ofLp (θ (hypercubeFlip v r)).ofLp ≤ B)
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B) ≤ worstCaseL2Risk (n := n) S πhat := by
  obtain ⟨v, hv⟩ := worstCaseRisk_ge_assouad_pairwise (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
    hS θ hθ_mem hθ_pos (fun π a ↦ dist π a ^ 2) (fun _ _ ↦ sq_nonneg _)
    (fun u v a _ ↦ hL_sep u v a) hkl πhat (fun _ ↦ Set.mem_univ _)
  rw [← estimatorL2Risk_def] at hv
  exact hv.trans (estimatorL2Risk_le_worstCaseL2Risk hS (hθ_mem v) πhat)

/-- Literal pairwise Assouad lower bound on the minimax squared $\ell_2$-risk
`minimaxL2Risk S`. -/
theorem minimaxL2Risk_ge_assouad_pairwise {d n l : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (θ : (Fin l → Bool) → EuclideanSpace ℝ (Fin d))
    (hθ_mem : ∀ v, θ v ∈ S) (hθ_pos : ∀ v i, 0 < θ v i) {lam B : ℝ}
    (hL_sep : ∀ u v a, lam * (hammingDist u v : ℝ) ≤ dist (θ u) a ^ 2 + dist (θ v) a ^ 2)
    (hkl : ∀ v (r : Fin l), discreteKLDiv (θ v).ofLp (θ (hypercubeFlip v r)).ofLp ≤ B) :
    ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B) ≤ minimaxL2Risk (n := n) S :=
  le_minimaxL2Risk fun πhat ↦
    worstCaseL2Risk_ge_assouad_pairwise hS θ hθ_mem hθ_pos hL_sep hkl πhat

/-- Parametric Assouad minimax lower bound around `simplexBarycenter (Fin d)` on the open
simplex via literal pairwise Assouad's Lemma. -/
theorem minimaxL2Risk_open_simplexBarycenter_ge_of_tau_pairwise {l d n : ℕ}
    (hld : 2 * l ≤ d) (hl : 0 < l) {τ Δ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτΔ : τ ≤ Δ / √(2 * (l : ℝ))) (hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16) :
    (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) ≤
      minimaxL2Risk (n := n)
        (probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdτ_lt : (d : ℝ) * τ < 1 := by nlinarith [mul_nonneg hdR_pos.le hτ₀]
  have hτ_abs : |τ| < (d : ℝ)⁻¹ := by
    rw [abs_of_nonneg hτ₀, ← one_div, lt_div_iff₀ hdR_pos, mul_comm]; exact hdτ_lt
  have hS : probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ ⊆
      probSimplex (Fin d) := fun _ h ↦ probSimplexInt_subset_probSimplex _ h.1
  have hθ_mem : ∀ v : Fin l → Bool, uniformAssouadFamily (d := d) τ v ∈
      probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ := fun v ↦
    ⟨uniformAssouadFamily_mem_probSimplexInt hld hl hτ_abs v,
      Metric.mem_closedBall.mpr (dist_uniformAssouadFamily_barycenter_le hld hl hτ₀ hτΔ v)⟩
  rw [show (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) =
      ((l : ℝ) * (4 * τ ^ 2) / 4) * Real.exp (-(n : ℝ) * ((16 / 3 : ℝ) * (d : ℝ) * τ ^ 2)) by
    ring_nf]
  exact minimaxL2Risk_ge_assouad_pairwise (n := n) hS (uniformAssouadFamily (d := d) τ) hθ_mem
    (fun v i ↦ coord_pos_of_mem_probSimplexInt (hθ_mem v).1 i)
    (fun u v a ↦ by rw [mul_comm]; exact dist_sq_add_dist_sq_uniformAssouadFamily_ge hld τ u v a)
    (discreteKLDiv_uniformAssouadFamily_hypercubeFlip_le hld hl hτ₀ hτd)

/-- Parametric Assouad minimax lower bound around `simplexBarycenter (Fin d)` on the closed
simplex via literal pairwise Assouad's Lemma. -/
theorem minimaxL2Risk_simplexBarycenter_ge_of_tau_pairwise {l d n : ℕ}
    (hld : 2 * l ≤ d) (hl : 0 < l) {τ Δ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτΔ : τ ≤ Δ / √(2 * (l : ℝ))) (hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16) :
    (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) ≤
      minimaxL2Risk (n := n)
        (probSimplex (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hs : 0 < √(2 * (l : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hΔ₀ : 0 ≤ Δ := (mul_nonneg hs.le hτ₀).trans
    ((mul_le_mul_of_nonneg_left hτΔ hs.le).trans_eq (mul_div_cancel₀ _ hs.ne'))
  rw [← minimaxL2Risk_probSimplexInt_eq_probSimplex simplexBarycenter_mem_probSimplex hΔ₀]
  exact minimaxL2Risk_open_simplexBarycenter_ge_of_tau_pairwise hld hl hτ₀ hτΔ hτd

/-- Uniform-center Assouad minimax lower bound on the open simplex, deduced directly via
literal pairwise Assouad's Lemma. -/
theorem minimaxL2Risk_open_simplexBarycenter_ge_pairwise {d n : ℕ}
    (hd : 2 ≤ d) (hnd : d ≤ n) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) :
    min (Δ ^ 2) (1 / (n : ℝ)) * (Real.exp (-2) / 8) ≤
      minimaxL2Risk (n := n)
        (probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  let l : ℕ := d / 2
  have hld : 2 * l ≤ d := by omega
  have hl : 0 < l := by omega
  have hd3l : (d : ℝ) ≤ 3 * (l : ℝ) := by exact_mod_cast (show d ≤ 3 * l by omega)
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℝ := min (Δ ^ 2) (1 / (n : ℝ))
  have hM_nn : 0 ≤ M := le_min (sq_nonneg Δ) (by positivity)
  have hnM : (n : ℝ) * M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hnR.le).trans_eq (mul_one_div_cancel hnR.ne')
  have hdM : (d : ℝ) * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hnd) hM_nn).trans hnM
  let τ : ℝ := √(M / (8 * (l : ℝ)))
  have hτ_sq : τ ^ 2 = M / (8 * (l : ℝ)) := Real.sq_sqrt (by positivity)
  have hτΔ : τ ≤ Δ / √(2 * (l : ℝ)) := by
    have h1 : M / (8 * (l : ℝ)) ≤ Δ ^ 2 / (2 * (l : ℝ)) :=
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg Δ])
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (by rw [Real.sqrt_div (sq_nonneg Δ), Real.sqrt_sq hΔ₀])
  have hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16 := by
    rw [mul_pow, hτ_sq]
    have hdl : (d : ℝ) / (8 * (l : ℝ)) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have heq : (d : ℝ) ^ 2 * (M / (8 * (l : ℝ))) = ((d : ℝ) / (8 * (l : ℝ))) * ((d : ℝ) * M) := by
      ring
    rw [heq]; nlinarith [mul_nonneg (Nat.cast_nonneg d) hM_nn]
  have hexp : Real.exp (-2) ≤ Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hτ_sq, show -(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * (M / (8 * (l : ℝ))) =
        -((2 / 3 : ℝ) * ((d : ℝ) / (l : ℝ))) * ((n : ℝ) * M) by have := hlR.ne'; field_simp; ring]
    have h23 : (2 / 3 : ℝ) * ((d : ℝ) / (l : ℝ)) ≤ 2 := by linarith [(div_le_iff₀ hlR).mpr hd3l]
    nlinarith [mul_nonneg hnR.le hM_nn]
  calc M * (Real.exp (-2) / 8) = (M / 8) * Real.exp (-2) := by ring
    _ ≤ (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) := by
        rw [show (l : ℝ) * τ ^ 2 = M / 8 by rw [hτ_sq]; have := hlR.ne'; field_simp]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ _ := minimaxL2Risk_open_simplexBarycenter_ge_of_tau_pairwise
        hld hl (Real.sqrt_nonneg _) hτΔ hτd

/-- Uniform-center Assouad minimax lower bound on the closed simplex, deduced directly via
literal pairwise Assouad's Lemma. -/
theorem minimaxL2Risk_simplexBarycenter_ge_pairwise {d n : ℕ}
    (hd : 2 ≤ d) (hnd : d ≤ n) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) :
    min (Δ ^ 2) (1 / (n : ℝ)) * (Real.exp (-2) / 8) ≤
      minimaxL2Risk (n := n)
        (probSimplex (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [← minimaxL2Risk_probSimplexInt_eq_probSimplex simplexBarycenter_mem_probSimplex hΔ₀]
  exact minimaxL2Risk_open_simplexBarycenter_ge_pairwise hd hnd hΔ₀

end PairwiseAssouad

end Papers.arxiv_2601_08535
