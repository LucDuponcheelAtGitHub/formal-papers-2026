module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.BufferedPercolation

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Sym.Card
import Papers.arxiv_2610_25391.RandomGraphLocality

/-!
# Buffered Percolation Lemma (`lem:buffered-percolation`)

Formalizes Lemma `lem:buffered-percolation` from `arXiv:2610.25391v2`
(`section/rapid-mixing.tex`, lines 236--368) under standard Lean axioms: for fixed `η > 0` and
sufficiently large `d`, there exists a vertex-marking probability `p ∈ (0, 1)` such that:
1. For every `J > 0`, there is `K_J > 0` such that under `(G, Z) ~ bufferedJointMeasure n d p`,
   every component of `G[N_G[V^{HD} ∪ Z]]` has size at most `K_J * log n` with failure
   probability at most `n ^ (-J)` for all sufficiently large `n`.
2. With failure probability at most `C / n` over `G ~ G(n, d/n)`, every component of `G[bufS G D]`
   is tree-or-unicyclic and has at most `K_1 * log n` vertices.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.buffered_percolation_joint_tail_of_bound`
- `Papers.arxiv_2610_25391.buffered_percolation_treeOrUnicyclic_of_bound`
- `Papers.arxiv_2610_25391.buffered_percolation_of_markProb`
- `Papers.arxiv_2610_25391.buffered_percolation_of_bound`
- `Papers.arxiv_2610_25391.buffered_percolation_exists_d0_cutoff`
- `Papers.arxiv_2610_25391.buffered_percolation`
- `Papers.arxiv_2610_25391.buffered_percolation_good_prob_ge`

## Source correspondence

`section/rapid-mixing.tex`, lines 236--368 (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Combinatorial, Analytical, and Decidability Helpers -/

section Helpers

private lemma decidableRel_eq {V : Type*} {r : V → V → Prop}
    (d₁ d₂ : DecidableRel r) : d₁ = d₂ :=
  funext fun a ↦ funext fun b ↦ Subsingleton.elim (d₁ a b) (d₂ a b)

private lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hexp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (Real.exp 1) ^ k := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  calc (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (Nat.factorial k : ℝ) :=
        eq_div_of_mul_eq hfac (by
          exact_mod_cast
            (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm)
    _ ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.descFactorial_le_pow n k) (by positivity)
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        rw [div_pow, div_mul_div_comm, mul_comm ((n : ℝ) ^ k),
          mul_div_mul_left _ _ (pow_ne_zero k hk0.ne')]
    _ ≤ (Real.exp 1 * n / k) ^ k := (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
        (by rw [← mul_pow, mul_comm ((n : ℝ) / k), mul_div_assoc'])

private lemma geom_Icc_le {r : ℝ} (hr : 1 < r) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, r ^ k ≤ r ^ (m + 1) / (r - 1) := by
  induction m with
  | zero => simp [div_nonneg, (by linarith : (0 : ℝ) ≤ r), (sub_pos.mpr hr).le]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; refine (add_le_add ih le_rfl).trans_eq ?_
    have hden : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
    rw [pow_succ' r (m + 1)]; field_simp [hden]; ring

private lemma geom_three_fourths_range_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (3 / 4 : ℝ) ^ k ≤ 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    linarith

private lemma sq_le_four_mul_three_halves_pow :
    ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 4 * (3 / 2 : ℝ) ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | 5 => by norm_num
  | k + 6 => by
    have ih := sq_le_four_mul_three_halves_pow (k + 5)
    have hstep : (((k + 6 : ℕ) : ℝ) ^ 2) ≤ (3 / 2 : ℝ) * (((k + 5 : ℕ) : ℝ) ^ 2) := by
      have hk5 : (5 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + 5)
      have hcast : ((k + 6 : ℕ) : ℝ) = ((k + 5 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      nlinarith
    calc ((k + 6 : ℕ) : ℝ) ^ 2
        ≤ (3 / 2 : ℝ) * ((k + 5 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ (3 / 2 : ℝ) * (4 * (3 / 2 : ℝ) ^ (k + 5)) := by gcongr
      _ = 4 * (3 / 2 : ℝ) ^ (k + 6) := by rw [pow_succ']; ring

private lemma card_edgeFinset_eq_ncard {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  rw [H.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma isTree_edgeSet_ncard_coe {V : Type*} (S : Finset V)
    {T : SimpleGraph (S : Set V)} (hT : T.IsTree) : T.edgeSet.ncard = S.card - 1 := by
  classical
  have hTc := hT.card_edgeFinset
  have hS : Fintype.card (S : Set V) = S.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [card_edgeFinset_eq_ncard, hS] at hTc; omega

private lemma ncard_edgeSet_map_of_injective {α β : Type*} (f : α ↪ β) (H : SimpleGraph α) :
    (H.map f).edgeSet.ncard = H.edgeSet.ncard := by
  have heq : (H.map f).edgeSet = Sym2.map f '' H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [mem_edgeSet, map_adj, Set.mem_image]
      refine ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ ⟨s(a, b), hab, by simp [hax, hby]⟩, ?_⟩
      rintro ⟨e', he', hm⟩; induction e' using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (by simpa using hm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a, b, he', rfl, rfl⟩
        · exact ⟨b, a, he'.symm, rfl, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]

private noncomputable def treeFinset {n : ℕ} (W : Finset (Fin n)) :
    Finset (SimpleGraph (W : Set (Fin n))) :=
  (Set.toFinite {T : SimpleGraph (W : Set (Fin n)) | T.IsTree}).toFinset

private lemma card_treeFinset {n : ℕ} (W : Finset (Fin n)) (hW : 1 ≤ W.card) :
    (treeFinset W).card = W.card ^ (W.card - 2) := by
  have _ : Nonempty (W : Set (Fin n)) := Finset.Nonempty.to_subtype (Finset.card_pos.mp hW)
  rw [treeFinset, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    SimpleGraph.ncard_setOf_isTree, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma choose_mul_tree_mul_dn_le {n k : ℕ} {d : ℝ} (hk : 1 ≤ k) (hd : 0 < d)
    (hdn : d ≤ n) :
    (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1) ≤
      ((n : ℝ) / d) * (Real.exp 1 * d) ^ k := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd hdn
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.choose_one_right, Nat.cast_one, Nat.reduceSub, pow_zero, mul_one, pow_one]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc (n : ℝ) ≤ (n : ℝ) * Real.exp 1 := le_mul_of_one_le_right hn0.le he1
      _ = ((n : ℝ) / d) * (Real.exp 1 * d) := by field_simp [hd.ne']
  · have hk_pow : (k : ℝ) ^ (k - 2) = (k : ℝ) ^ k / (k : ℝ) ^ 2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 hk0.ne') (by rw [← pow_add, show k - 2 + 2 = k by omega])
    have hdn_pow : (d / n) ^ (k - 1) = (d / n) ^ k * (n / d) := by
      conv_rhs => lhs; rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [(div_pos hd hn0).ne', hd.ne', hn0.ne']
    have h1 : (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1) ≤
        (Real.exp 1 * n / k) ^ k * ((k : ℝ) ^ k / (k : ℝ) ^ 2) * ((d / n) ^ k * (n / d)) := by
      rw [← hk_pow, ← hdn_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (choose_le_exp_pow n k hk) (by positivity)) (by positivity)
    have h2 : (Real.exp 1 * n / k) ^ k * ((k : ℝ) ^ k / (k : ℝ) ^ 2) * ((d / n) ^ k * (n / d)) =
        ((n : ℝ) / (d * (k : ℝ) ^ 2)) * (Real.exp 1 * d) ^ k := by
      rw [div_pow, mul_pow, mul_pow, div_pow]
      field_simp [hk0.ne', hd.ne', hn0.ne']
    have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ k ^ 2)
    have hcoeff : (n : ℝ) / (d * (k : ℝ) ^ 2) ≤ (n : ℝ) / d :=
      div_le_div_of_nonneg_left hn0.le hd (le_mul_of_one_le_right hd.le hk2_ge1)
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

private lemma percolationPsi_pos {x : ℝ} (hx : 1 < x) :
    0 < x * Real.log x - x + 1 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : Real.log x⁻¹ < x⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0) (inv_ne_one.mpr hx.ne')
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hx0
  rw [mul_sub, mul_inv_cancel₀ hx0.ne', mul_one] at hmul
  linarith

private lemma percolationPsi_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a + 1 ≤ b * Real.log b - b + 1 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have h1 : Real.log a - Real.log b ≤ a / b - 1 := by
    simpa [Real.log_div ha0.ne' hb0.ne'] using Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have hm := mul_le_mul_of_nonneg_left (by linarith : 1 - a / b ≤ Real.log b - Real.log a) hb0.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hb0.ne'] at hm
  have h3 : 0 ≤ (b - a) * Real.log a := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  linarith

private lemma exp_six_t_mul_a0_eq {D : ℕ} {d : ℝ} (hd : 0 < d) (hD : d + 6 < (D : ℝ)) :
    let x := ((D : ℝ) - 6) / d
    let t := (1 / 2 : ℝ) * Real.log x
    Real.exp (6 * t) * Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) =
      Real.exp (-(d / 2) * (x * Real.log x - x + 1)) := by
  intro x t
  have hx1 : 1 < x := (one_lt_div hd).mpr (by linarith)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hexp2t : Real.exp (2 * t) = x := by
    dsimp [t]; rw [show 2 * ((1 / 2 : ℝ) * Real.log x) = Real.log x by ring, Real.exp_log hx0]
  have hdx : (D : ℝ) - 6 = d * x := by dsimp [x]; field_simp [hd.ne']
  rw [← Real.exp_add, hexp2t]
  congr 1
  have h6D : 6 * t - t * (D : ℝ) = -t * ((D : ℝ) - 6) := by ring
  rw [show 6 * t + (-t * (D : ℝ) + d / 2 * (x - 1)) = 6 * t - t * (D : ℝ) + d / 2 * (x - 1) by
    ring, h6D, hdx]
  dsimp [t]; ring

private lemma exp_six_t_eq_cube {D : ℕ} {d : ℝ} (hd : 0 < d) (hD : d + 6 < (D : ℝ)) :
    let x := ((D : ℝ) - 6) / d
    let t := (1 / 2 : ℝ) * Real.log x
    Real.exp (6 * t) = x ^ 3 := by
  intro x t
  have hx0 : 0 < x := div_pos (by linarith) hd
  rw [show 6 * t = ((3 : ℕ) : ℝ) * Real.log x by dsimp [t]; ring, Real.exp_nat_mul,
    Real.exp_log hx0]

private lemma tendsto_log_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  have h := (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  exact (h.comp tendsto_natCast_atTop_atTop).congr (fun n ↦ by simp)

private lemma rpow_neg_two_le_half {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ (-2 : ℝ) ≤ 1 / 2 := by
  have hle : (n : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  exact hle.trans (h2.trans_le (by norm_num))

end Helpers

/-! ### 2. Part 1: Joint `(G, Z)` Component-Size Tail Bound -/

section JointPercolation

private lemma prob_seed_count_ge_le {n D j : ℕ} {d : ℝ} (hd : 1 < d) (hdn : d ≤ n)
    (hD : d + 6 < (D : ℝ)) (p : unitInterval) (hj : 1 ≤ j) :
    let x := ((D : ℝ) - 6) / d
    let ρ := Real.exp (-(d / 2) * (x * Real.log x - x + 1)) + (p : ℝ) * x ^ 3
    let θ₀ := (2 * Real.exp 1 * d) ^ 3 * ρ
    (bufferedJointMeasure n d p).real
        {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
          ∃ R : Finset (Fin n),
            IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
            j ≤ (bufSeeds q.1 D q.2 ∩ R).card} ≤
      (2 * (j : ℝ) + 1) * ((n : ℝ) / d) * θ₀ ^ j := by
  classical
  intro x ρ θ₀
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hx1 : 1 < x := (one_lt_div hd0).mpr (by linarith)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  let t : ℝ := (1 / 2 : ℝ) * Real.log x
  have ht : 0 < t := mul_pos (by norm_num) (Real.log_pos hx1)
  have h6t : Real.exp (6 * t) = x ^ 3 := exp_six_t_eq_cube hd0 hD
  have hβ : Real.exp (6 * t) * Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) =
      Real.exp (-(d / 2) * (x * Real.log x - x + 1)) := exp_six_t_mul_a0_eq hd0 hD
  have hρ_eq : Real.exp (6 * t) *
      (Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) + (p : ℝ)) = ρ := by
    rw [mul_add, hβ, h6t]; ring
  have hρ_pos : 0 < ρ := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg p.2.1 (pow_nonneg hx0.le 3))
  have hed2 : 1 < 2 * Real.exp 1 * d := by nlinarith [Real.one_le_exp zero_le_one]
  let E : Set (SimpleGraph (Fin n) × (Fin n → Bool)) :=
    {q | ∀ [DecidableRel q.1.Adj], ∃ R : Finset (Fin n),
      IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
      j ≤ (bufSeeds q.1 D q.2 ∩ R).card}
  let Wit (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n))) (B : Finset (Fin n)) :
      Set (SimpleGraph (Fin n) × (Fin n → Bool)) :=
    {q | B ⊆ bufSeeds q.1 D q.2 ∧ F.map (Function.Embedding.subtype (· ∈ W)) ≤ q.1}
  have hsub : E ⊆ ⋃ k ∈ Finset.Icc j (3 * j),
      ⋃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ⋃ F ∈ treeFinset W, ⋃ B ∈ W.powersetCard j, Wit W F B := by
    intro q hq
    obtain ⟨R, hR, hjR⟩ := @hq (Classical.decRel q.1.Adj)
    obtain ⟨k, W, F, B, hjk, hk3j, hWk, hFT, hFG, hBW, hBj, hBA⟩ :=
      (star_contraction_certificates q.1 (bufSeeds q.1 D q.2) R hR).1 hj hjR
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨k, ⟨hjk, hk3j⟩, W, hWk, F, (Set.Finite.mem_toFinset _).mpr hFT, B, ⟨hBW, hBj⟩,
      hBA, hFG⟩
  have h1 : (bufferedJointMeasure n d p).real E ≤ ∑ k ∈ Finset.Icc j (3 * j),
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ F ∈ treeFinset W, ∑ B ∈ W.powersetCard j,
          (bufferedJointMeasure n d p).real (Wit W F B) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            measureReal_biUnion_finset_le _ _))))
  have hterm : ∀ k ∈ Finset.Icc j (3 * j),
      (∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ F ∈ treeFinset W, ∑ B ∈ W.powersetCard j,
          (bufferedJointMeasure n d p).real (Wit W F B)) ≤
      ((n : ℝ) / d) * θ₀ ^ j := fun k hk ↦ by
    obtain ⟨hjk, hk3j⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := hj.trans hjk
    have hW_sum : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ F ∈ treeFinset W, ∑ B ∈ W.powersetCard j,
          (bufferedJointMeasure n d p).real (Wit W F B)) ≤
        (k : ℝ) ^ (k - 2) * (2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j := fun W hW ↦ by
      have hWk : W.card = k := (Finset.mem_powersetCard.mp hW).2
      have hF_sum : ∀ F ∈ treeFinset W,
          (∑ B ∈ W.powersetCard j, (bufferedJointMeasure n d p).real (Wit W F B)) ≤
          (2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j := fun F hF ↦ by
        have hFT : F.IsTree := (Set.Finite.mem_toFinset _).mp hF
        let J := F.map (Function.Embedding.subtype (· ∈ W))
        have hJcard : J.edgeFinset.card = k - 1 :=
          (card_edgeFinset_eq_ncard J).trans ((ncard_edgeSet_map_of_injective _ F).trans
            ((isTree_edgeSet_ncard_coe W hFT).trans (by rw [hWk])))
        have hB_bound : ∀ B ∈ W.powersetCard j,
            (bufferedJointMeasure n d p).real (Wit W F B) ≤
              (d / n) ^ (k - 1) * ρ ^ j := fun B hB ↦ by
          have hBj : B.card = j := (Finset.mem_powersetCard.mp hB).2
          have hjb := joint_bufSeeds_bound (D := D) hd0 hdn ht p J B
          rw [hJcard, hBj] at hjb
          refine hjb.trans ?_
          have hexp_le : Real.exp (2 * t * ((k - 1 : ℕ) : ℝ)) ≤ (Real.exp (6 * t)) ^ j := by
            rw [← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ 3 * (j : ℝ) := by
              exact_mod_cast (by omega : k - 1 ≤ 3 * j)
            nlinarith
          have hu_nn : 0 ≤ Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) + (p : ℝ) :=
            add_nonneg (Real.exp_pos _).le p.2.1
          have hmul : (d / n) ^ (k - 1) * Real.exp (2 * t * ((k - 1 : ℕ) : ℝ)) *
              (Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) + (p : ℝ)) ^ j ≤
              (d / n) ^ (k - 1) * ((Real.exp (6 * t)) ^ j *
                (Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) + (p : ℝ)) ^ j) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hu_nn _)
          refine hmul.trans_eq ?_
          rw [← mul_pow, hρ_eq]
        have hch_le : ((W.powersetCard j).card : ℝ) ≤ (2 : ℝ) ^ k := by
          have hsubW : W.powersetCard j ⊆ W.powerset := fun s hs ↦
            Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
          exact_mod_cast (Finset.card_le_card hsubW).trans_eq (by rw [Finset.card_powerset, hWk])
        calc ∑ B ∈ W.powersetCard j, (bufferedJointMeasure n d p).real (Wit W F B)
            ≤ ∑ _B ∈ W.powersetCard j, (d / n) ^ (k - 1) * ρ ^ j := Finset.sum_le_sum hB_bound
          _ = ((W.powersetCard j).card : ℝ) * ((d / n) ^ (k - 1) * ρ ^ j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ k * ((d / n) ^ (k - 1) * ρ ^ j) :=
              mul_le_mul_of_nonneg_right hch_le (by positivity)
          _ = (2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j := by ring
      calc ∑ F ∈ treeFinset W, ∑ B ∈ W.powersetCard j,
            (bufferedJointMeasure n d p).real (Wit W F B)
          ≤ ∑ _F ∈ treeFinset W, (2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j :=
            Finset.sum_le_sum hF_sum
        _ = ((treeFinset W).card : ℝ) * ((2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (k : ℝ) ^ (k - 2) * (2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j := by
            rw [card_treeFinset W (hWk.symm ▸ hk1), hWk]; push_cast; ring
    calc ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ F ∈ treeFinset W, ∑ B ∈ W.powersetCard j,
            (bufferedJointMeasure n d p).real (Wit W F B)
        ≤ (n.choose k : ℝ) * ((k : ℝ) ^ (k - 2) * (2 : ℝ) ^ k * (d / n) ^ (k - 1) * ρ ^ j) :=
          (Finset.sum_le_sum hW_sum).trans_eq (by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul])
      _ = ((n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1)) * (2 : ℝ) ^ k * ρ ^ j := by
          ring
      _ ≤ (((n : ℝ) / d) * (Real.exp 1 * d) ^ k) * (2 : ℝ) ^ k * ρ ^ j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (choose_mul_tree_mul_dn_le hk1 hd0 hdn) (by positivity))
            (by positivity)
      _ = ((n : ℝ) / d) * (2 * Real.exp 1 * d) ^ k * ρ ^ j := by
          rw [show (2 * Real.exp 1 * d) ^ k = (Real.exp 1 * d) ^ k * (2 : ℝ) ^ k by
            rw [← mul_pow]; ring]; ring
      _ ≤ ((n : ℝ) / d) * (2 * Real.exp 1 * d) ^ (3 * j) * ρ ^ j := by
          gcongr; exact hed2.le
      _ = ((n : ℝ) / d) * θ₀ ^ j := by
          dsimp [θ₀]; rw [pow_mul, mul_assoc, ← mul_pow]
  refine h1.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show 3 * j + 1 - j = 2 * j + 1 by omega]
  push_cast; ring

private lemma prob_small_tree_deg_sum_gt_le {n m : ℕ} {d M : ℝ} (hd : 1 < d) (hdn : d ≤ n) :
    let Bd := Real.exp 1 * d * Real.exp (2 + (d / 2) * (Real.exp 2 - 1))
    (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) |
          ∃ k ∈ Finset.Icc 1 m, ∃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∃ F ∈ treeFinset W,
              F.map (Function.Embedding.subtype (· ∈ W)) ≤ G ∧
              M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)} ≤
      (Bd / (d * (Bd - 1))) * (n : ℝ) ^ (1 - M) * Bd ^ m := by
  classical
  intro Bd
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd0 hdn
  have hexp2 : 0 < Real.exp 2 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hBd1 : 1 < Bd := by
    have h1 : 1 < Real.exp 1 * d := by nlinarith [Real.one_le_exp zero_le_one]
    have h2 : 1 ≤ Real.exp (2 + (d / 2) * (Real.exp 2 - 1)) :=
      Real.one_le_exp (by positivity)
    nlinarith
  let E : Set (SimpleGraph (Fin n)) :=
    {G | ∃ k ∈ Finset.Icc 1 m, ∃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∃ F ∈ treeFinset W, F.map (Function.Embedding.subtype (· ∈ W)) ≤ G ∧
        M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)}
  let Wit (W : Finset (Fin n)) (F : SimpleGraph (W : Set (Fin n))) : Set (SimpleGraph (Fin n)) :=
    {G | M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)} ∩
      {G | F.map (Function.Embedding.subtype (· ∈ W)) ≤ G}
  have hsub : E ⊆ ⋃ k ∈ Finset.Icc 1 m,
      ⋃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ⋃ F ∈ treeFinset W, Wit W F := by
    intro G ⟨k, hk, W, hW, F, hF, hFG, hsum⟩
    simp only [Set.mem_iUnion]
    exact ⟨k, hk, W, hW, F, hF, hsum, hFG⟩
  have h1 : (G(Fin n, erEdgeProb d n)).real E ≤ ∑ k ∈ Finset.Icc 1 m,
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ F ∈ treeFinset W, (G(Fin n, erEdgeProb d n)).real (Wit W F) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          measureReal_biUnion_finset_le _ _)))
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      (∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ F ∈ treeFinset W, (G(Fin n, erEdgeProb d n)).real (Wit W F)) ≤
      ((n : ℝ) / d) * (n : ℝ) ^ (-M) * Bd ^ k := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hW_sum : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ F ∈ treeFinset W, (G(Fin n, erEdgeProb d n)).real (Wit W F)) ≤
        (k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1) * (n : ℝ) ^ (-M) *
          Real.exp (2 * k + (k * d / 2) * (Real.exp 2 - 1)) := fun W hW ↦ by
      have hWk : W.card = k := (Finset.mem_powersetCard.mp hW).2
      have hF_bound : ∀ F ∈ treeFinset W, (G(Fin n, erEdgeProb d n)).real (Wit W F) ≤
          (d / n) ^ (k - 1) * (n : ℝ) ^ (-M) *
            Real.exp (2 * k + (k * d / 2) * (Real.exp 2 - 1)) := fun F hF ↦ by
        have hFT : F.IsTree := (Set.Finite.mem_toFinset _).mp hF
        have hp := prob_tree_sum_degree_gt_le (s := 1) (M := M) hd0 hdn zero_le_one W F hFT
        rw [hWk] at hp
        refine hp.trans ?_
        have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        simp only [one_mul, neg_mul, mul_one]
        gcongr
      calc ∑ F ∈ treeFinset W, (G(Fin n, erEdgeProb d n)).real (Wit W F)
          ≤ ∑ _F ∈ treeFinset W, (d / n) ^ (k - 1) * (n : ℝ) ^ (-M) *
              Real.exp (2 * k + (k * d / 2) * (Real.exp 2 - 1)) := Finset.sum_le_sum hF_bound
        _ = ((treeFinset W).card : ℝ) * ((d / n) ^ (k - 1) * (n : ℝ) ^ (-M) *
              Real.exp (2 * k + (k * d / 2) * (Real.exp 2 - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1) * (n : ℝ) ^ (-M) *
              Real.exp (2 * k + (k * d / 2) * (Real.exp 2 - 1)) := by
            rw [card_treeFinset W (hWk.symm ▸ hk1), hWk]; push_cast; ring
    have hexp_k : Real.exp (2 * (k : ℝ) + ((k : ℝ) * d / 2) * (Real.exp 2 - 1)) =
        (Real.exp (2 + (d / 2) * (Real.exp 2 - 1))) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ F ∈ treeFinset W, (G(Fin n, erEdgeProb d n)).real (Wit W F)
        ≤ (n.choose k : ℝ) * ((k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1) * (n : ℝ) ^ (-M) *
            Real.exp (2 * k + (k * d / 2) * (Real.exp 2 - 1))) :=
          (Finset.sum_le_sum hW_sum).trans_eq (by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul])
      _ = ((n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * (d / n) ^ (k - 1)) * (n : ℝ) ^ (-M) *
            (Real.exp (2 + (d / 2) * (Real.exp 2 - 1))) ^ k := by rw [hexp_k]; ring
      _ ≤ (((n : ℝ) / d) * (Real.exp 1 * d) ^ k) * (n : ℝ) ^ (-M) *
            (Real.exp (2 + (d / 2) * (Real.exp 2 - 1))) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (choose_mul_tree_mul_dn_le hk1 hd0 hdn) (by positivity))
            (by positivity)
      _ = ((n : ℝ) / d) * (n : ℝ) ^ (-M) * Bd ^ k := by
          dsimp [Bd]; rw [mul_pow]; ring
  calc (G(Fin n, erEdgeProb d n)).real E
      ≤ ((n : ℝ) / d) * (n : ℝ) ^ (-M) * ∑ k ∈ Finset.Icc 1 m, Bd ^ k :=
        (h1.trans (Finset.sum_le_sum hterm)).trans_eq (by rw [Finset.mul_sum])
    _ ≤ ((n : ℝ) / d) * (n : ℝ) ^ (-M) * (Bd ^ (m + 1) / (Bd - 1)) := by
        gcongr; exact geom_Icc_le hBd1 m
    _ = (Bd / (d * (Bd - 1))) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-M)) * Bd ^ m := by
        rw [Real.rpow_one, pow_succ']; field_simp [(sub_pos.mpr hBd1).ne', hd0.ne']
    _ = (Bd / (d * (Bd - 1))) * (n : ℝ) ^ (1 - M) * Bd ^ m := by
        rw [← Real.rpow_add hn0, show (1 : ℝ) + -M = 1 - M by ring]

/-- **Buffered percolation, Part 1 (explicit bound)** (`arXiv:2610.25391v2`,
`lem:buffered-percolation`): given `d > 1`, `d + 6 < D`, and `p ∈ (0, 1)` such that
`θ₀ = (2 e d) ^ 3 * (exp (-(d / 2) * ψ((D - 6) / d)) + p * ((D - 6) / d) ^ 3) < 1 / 16`,
for every `J > 0` there is `K > 0` such that under `bufferedJointMeasure n d p`, every component
of `G[N_G[bufSeeds G D Z]]` has size at most `K * log n` with failure probability at most
`n ^ (-J)` for all sufficiently large `n`. -/
theorem buffered_percolation_joint_tail_of_bound {D : ℕ} {d : ℝ} (hd : 1 < d)
    (hD : d + 6 < (D : ℝ)) (p : unitInterval)
    (hthresh : let x := ((D : ℝ) - 6) / d
      (2 * Real.exp 1 * d) ^ 3 *
        (Real.exp (-(d / 2) * (x * Real.log x - x + 1)) + (p : ℝ) * x ^ 3) < 1 / 16) :
    ∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        (bufferedJointMeasure n d p).real
          {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
            ∃ R : Finset (Fin n),
              IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
              K * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-J) := by
  intro J hJ
  have hd0 : 0 < d := zero_lt_one.trans hd
  let x : ℝ := ((D : ℝ) - 6) / d
  let ρ : ℝ := Real.exp (-(d / 2) * (x * Real.log x - x + 1)) + (p : ℝ) * x ^ 3
  let θ₀ : ℝ := (2 * Real.exp 1 * d) ^ 3 * ρ
  have hx1 : 1 < x := (one_lt_div hd0).mpr (by linarith)
  have hρ_pos : 0 < ρ := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg p.2.1 (pow_nonneg (zero_lt_one.trans hx1).le 3))
  have hed2 : 1 < 2 * Real.exp 1 * d := by nlinarith [Real.one_le_exp zero_le_one]
  have hθ0_pos : 0 < θ₀ := mul_pos (pow_pos (zero_lt_one.trans hed2) 3) hρ_pos
  have hθ0_lt1 : θ₀ < 1 := lt_trans hthresh (by norm_num)
  have hinv_gt1 : 1 < 1 / θ₀ := (one_lt_div hθ0_pos).mpr hθ0_lt1
  have hlog_inv_pos : 0 < Real.log (1 / θ₀) := Real.log_pos hinv_gt1
  let LJ : ℝ := (J + 4) / Real.log (1 / θ₀)
  have hLJ_pos : 0 < LJ := div_pos (by linarith) hlog_inv_pos
  have hexp2 : 0 < Real.exp 2 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  let Bd : ℝ := Real.exp 1 * d * Real.exp (2 + (d / 2) * (Real.exp 2 - 1))
  have hBd1 : 1 < Bd := by
    have h1 : 1 < Real.exp 1 * d := by nlinarith [Real.one_le_exp zero_le_one]
    have h2 : 1 ≤ Real.exp (2 + (d / 2) * (Real.exp 2 - 1)) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hlog_Bd_pos : 0 < Real.log Bd := Real.log_pos hBd1
  let M : ℝ := 3 * LJ * Real.log Bd + J + 4
  have hM_pos : 0 < M := by positivity
  refine ⟨LJ + M, add_pos hLJ_pos hM_pos, ?_⟩
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      Real.log n / (n : ℝ) ≤ 1 / (6 * LJ) :=
    tendsto_log_add_one_div_atTop (Iic_mem_nhds (by positivity : 0 < 1 / (6 * LJ)))
  let N₀ : ℕ := max 6 (max (Nat.ceil d) (Nat.ceil (Bd / (d * (Bd - 1)))))
  filter_upwards [eventually_ge_atTop N₀, hlog_ev] with n hn hlog_ratio
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hdn : d ≤ n := (Nat.le_ceil d).trans
    (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hBd_le_n : Bd / (d * (Bd - 1)) ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos hn1
  let j : ℕ := Nat.ceil (LJ * Real.log n)
  have hj1 : 1 ≤ j := Nat.one_le_ceil_iff.mpr (mul_pos hLJ_pos hlogn_pos)
  let m : ℕ := Nat.floor (3 * LJ * Real.log n)
  let E₁ : Set (SimpleGraph (Fin n) × (Fin n → Bool)) :=
    {q | ∀ [DecidableRel q.1.Adj], ∃ R : Finset (Fin n),
      IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
      j ≤ (bufSeeds q.1 D q.2 ∩ R).card}
  let E₂ : Set (SimpleGraph (Fin n)) :=
    {G | ∃ k ∈ Finset.Icc 1 m, ∃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∃ F ∈ treeFinset W, F.map (Function.Embedding.subtype (· ∈ W)) ≤ G ∧
        M * Real.log n < ∑ v ∈ W, ((G.neighborSet v).ncard : ℝ)}
  have hE₁_bound : (bufferedJointMeasure n d p).real E₁ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-J) := by
    have hraw := prob_seed_count_ge_le hd hdn hD p hj1
    have hj_lt : (j : ℝ) < LJ * Real.log n + 1 :=
      Nat.ceil_lt_add_one (mul_pos hLJ_pos hlogn_pos).le
    have h2j1_le : (2 * (j : ℝ) + 1) ≤ (n : ℝ) := by
      have hLJ_log : 6 * LJ * Real.log n ≤ n := by
        have h1 := (div_le_iff₀ hn0).mp hlog_ratio
        calc 6 * LJ * Real.log n ≤ 6 * LJ * (1 / (6 * LJ) * n) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = n := by field_simp [hLJ_pos.ne']
      have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
      linarith
    have hθ_pow : θ₀ ^ j ≤ (n : ℝ) ^ (-(J + 4)) := by
      rw [← Real.rpow_natCast θ₀ j]
      have h1 : θ₀ ^ (j : ℝ) ≤ θ₀ ^ (LJ * Real.log n) :=
        Real.rpow_le_rpow_of_exponent_ge hθ0_pos hθ0_lt1.le (Nat.le_ceil (LJ * Real.log n))
      refine h1.trans_eq ?_
      rw [Real.rpow_def_of_pos hθ0_pos, Real.rpow_def_of_pos hn0]
      congr 1
      have hlog_neg : Real.log θ₀ = -Real.log (1 / θ₀) := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [hlog_neg]
      dsimp [LJ]; field_simp [hlog_inv_pos.ne']
    have hnd_le : (n : ℝ) / d ≤ n := div_le_self hn0.le hd.le
    have hnrpow : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(J + 4)) =
        (n : ℝ) ^ (-J) * (n : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
    have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
      rw [← sq]; exact (Real.rpow_natCast (n : ℝ) 2).symm
    calc (bufferedJointMeasure n d p).real E₁
        ≤ (2 * (j : ℝ) + 1) * ((n : ℝ) / d) * θ₀ ^ j := hraw
      _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(J + 4)) := by gcongr
      _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(J + 4)) := by rw [hsq]
      _ = (n : ℝ) ^ (-J) * (n : ℝ) ^ (-2 : ℝ) := hnrpow
      _ ≤ (n : ℝ) ^ (-J) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_two_le_half hn2) (Real.rpow_nonneg hn0.le _)
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-J) := mul_comm _ _
  have hE₂_bound : (G(Fin n, erEdgeProb d n)).real E₂ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-J) := by
    have hraw := prob_small_tree_deg_sum_gt_le (m := m) (M := M) hd hdn
    have hBd_pow : Bd ^ m ≤ (n : ℝ) ^ (3 * LJ * Real.log Bd) := by
      rw [← Real.rpow_natCast Bd m]
      have h1 : Bd ^ (m : ℝ) ≤ Bd ^ (3 * LJ * Real.log n) :=
        Real.rpow_le_rpow_of_exponent_le hBd1.le (Nat.floor_le (by positivity))
      refine h1.trans_eq ?_
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hBd1), Real.rpow_def_of_pos hn0]
      congr 1; ring
    have hnrpow : (n : ℝ) * ((n : ℝ) ^ (1 - M) * (n : ℝ) ^ (3 * LJ * Real.log Bd)) =
        (n : ℝ) ^ (-J) * (n : ℝ) ^ (-2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      conv_lhs => rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      rw [← Real.rpow_add hn0]; congr 1; dsimp [M]; ring
    calc (G(Fin n, erEdgeProb d n)).real E₂
        ≤ (Bd / (d * (Bd - 1))) * (n : ℝ) ^ (1 - M) * Bd ^ m := hraw
      _ ≤ (n : ℝ) * (n : ℝ) ^ (1 - M) * (n : ℝ) ^ (3 * LJ * Real.log Bd) := by gcongr
      _ = (n : ℝ) * ((n : ℝ) ^ (1 - M) * (n : ℝ) ^ (3 * LJ * Real.log Bd)) := by ring
      _ = (n : ℝ) ^ (-J) * (n : ℝ) ^ (-2 : ℝ) := hnrpow
      _ ≤ (n : ℝ) ^ (-J) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_neg_two_le_half hn2) (Real.rpow_nonneg hn0.le _)
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-J) := mul_comm _ _
  have hsub_union :
      {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
        ∃ R : Finset (Fin n),
          IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
          (LJ + M) * Real.log n < (R.card : ℝ)} ⊆
        E₁ ∪ E₂ ×ˢ Set.univ := by
    intro q hq
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, not_or] at hnot
    rcases hnot with ⟨hq1, hq2⟩
    classical
    obtain ⟨R, hR, hRgt⟩ := @hq (Classical.decRel q.1.Adj)
    have hlt_j : (bufSeeds q.1 D q.2 ∩ R).card < j := by
      by_contra! hge
      exact hq1 fun {inst} ↦ ⟨R, (decidableRel_eq inst (Classical.decRel q.1.Adj)) ▸ hR, hge⟩
    have hseed_lt : ((bufSeeds q.1 D q.2 ∩ R).card : ℝ) < LJ * Real.log n :=
      Nat.lt_ceil.mp hlt_j
    obtain ⟨W, F, hWne, hWcard, hFT, hFG, hRle⟩ :=
      (star_contraction_certificates q.1 (bufSeeds q.1 D q.2) R hR).2.1
    have hW_mem_Icc : W.card ∈ Finset.Icc 1 m := by
      refine Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hWne, Nat.le_floor ?_⟩
      have h1 : (W.card : ℝ) ≤ 3 * ((bufSeeds q.1 D q.2 ∩ R).card : ℝ) := by exact_mod_cast hWcard
      linarith
    have hdeg_le : ∑ v ∈ W, ((q.1.neighborSet v).ncard : ℝ) ≤ M * Real.log n := by
      by_contra! hgt
      exact hq2 ⟨W.card, hW_mem_Icc, W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, rfl⟩,
        F, (Set.Finite.mem_toFinset _).mpr hFT, hFG, hgt⟩
    have hdeg_eq : (∑ v ∈ W, (q.1.degree v : ℝ)) =
        ∑ v ∈ W, ((q.1.neighborSet v).ncard : ℝ) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [q.1.ncard_neighborSet v]
    have hRle_real : (R.card : ℝ) ≤ ((bufSeeds q.1 D q.2 ∩ R).card : ℝ) +
        ∑ v ∈ W, (q.1.degree v : ℝ) := by exact_mod_cast hRle
    linarith
  have hprod_eq : (bufferedJointMeasure n d p).real (E₂ ×ˢ Set.univ) =
      (G(Fin n, erEdgeProb d n)).real E₂ := by
    rw [bufferedJointMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      measure_univ, ENNReal.toReal_one, mul_one, ← measureReal_def]
  calc (bufferedJointMeasure n d p).real
        {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
          ∃ R : Finset (Fin n),
            IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
            (LJ + M) * Real.log n < (R.card : ℝ)}
      ≤ (bufferedJointMeasure n d p).real (E₁ ∪ E₂ ×ˢ Set.univ) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ (bufferedJointMeasure n d p).real E₁ +
          (bufferedJointMeasure n d p).real (E₂ ×ˢ Set.univ) :=
        measureReal_union_le E₁ (E₂ ×ˢ Set.univ)
    _ = (bufferedJointMeasure n d p).real E₁ + (G(Fin n, erEdgeProb d n)).real E₂ := by
        rw [hprod_eq]
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-J) + (1 / 2 : ℝ) * (n : ℝ) ^ (-J) :=
        add_le_add hE₁_bound hE₂_bound
    _ = (n : ℝ) ^ (-J) := by ring

end JointPercolation

/-! ### 3. Part 2: Tree-or-Unicyclic and `O(n^{-1})` Bound on `G[bufS G D]` -/

section TreeOrUnicyclicBufS

private noncomputable def twoSurplusTriples {n : ℕ} (W : Finset (Fin n)) :
    Finset (SimpleGraph (W : Set (Fin n)) × Sym2 (W : Set (Fin n)) × Sym2 (W : Set (Fin n))) :=
  (Set.toFinite {p | p.1.IsTree ∧ ¬ p.2.1.IsDiag ∧ ¬ p.2.2.IsDiag ∧
    p.2.1 ≠ p.2.2 ∧ p.2.1 ∉ p.1.edgeSet ∧ p.2.2 ∉ p.1.edgeSet}).toFinset

private lemma card_twoSurplusTriples_le {n : ℕ} (W : Finset (Fin n)) (hW : 1 ≤ W.card) :
    (twoSurplusTriples W).card ≤ W.card ^ (W.card - 2) * (W.card.choose 2) ^ 2 := by
  classical
  have _ : Nonempty (W : Set (Fin n)) := Finset.Nonempty.to_subtype (Finset.card_pos.mp hW)
  let nonDiagW : Set (Sym2 (W : Set (Fin n))) := Sym2.diagSetᶜ
  have hnonDiag : nonDiagW.ncard = W.card.choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hsub : (twoSurplusTriples W : Set _) ⊆
      {T : SimpleGraph (W : Set (Fin n)) | T.IsTree} ×ˢ (nonDiagW ×ˢ nonDiagW) := by
    rintro ⟨F, e₁, e₂⟩ hmem
    rw [Finset.mem_coe, twoSurplusTriples, Set.Finite.mem_toFinset] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2.1⟩
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  rw [Set.ncard_prod, Set.ncard_prod, SimpleGraph.ncard_setOf_isTree,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, hnonDiag, sq]

private lemma edgeSet_ncard_twoSurplus_map {n : ℕ} {W : Finset (Fin n)} (hW : 1 ≤ W.card)
    {F : SimpleGraph (W : Set (Fin n))} {e₁ e₂ : Sym2 (W : Set (Fin n))}
    (hmem : (F, e₁, e₂) ∈ twoSurplusTriples W) :
    ((F ⊔ SimpleGraph.fromEdgeSet ({e₁, e₂} : Set (Sym2 (W : Set (Fin n))))).map
      (Function.Embedding.subtype (· ∈ W))).edgeSet.ncard = W.card + 1 := by
  rw [twoSurplusTriples, Set.Finite.mem_toFinset] at hmem
  rcases hmem with ⟨hF, hd₁, hd₂, hne, he₁, he₂⟩
  dsimp only at hF hd₁ hd₂ hne he₁ he₂
  rw [ncard_edgeSet_map_of_injective, edgeSet_sup, edgeSet_fromEdgeSet]
  have hsdiff : ({e₁, e₂} : Set (Sym2 (W : Set (Fin n)))) \ Sym2.diagSet = {e₁, e₂} := by
    ext e; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    exact ⟨(·.1), fun h ↦
      h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hd₁⟩) (fun h2 ↦ ⟨Or.inr h2, h2 ▸ hd₂⟩)⟩
  have hFc : (@SimpleGraph.edgeSet {x : Fin n // x ∈ W} F).ncard = W.card - 1 :=
    isTree_edgeSet_ncard_coe W hF
  rw [hsdiff, Set.ncard_union_eq (Set.disjoint_right.mpr fun e he ↦ by
    rcases he with rfl | rfl <;> assumption) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_pair hne, hFc]
  omega

/-- **Tree-or-unicyclic component bound on `G[bufS G D]` (explicit bound)** (`arXiv:2610.25391v2`,
`lem:buffered-percolation`, second part): given `d > 1` and `d + 6 < D` with
`(2 e d) ^ 3 * exp (-(d / 2) * ψ((D - 6) / d)) < 1 / 16`, the probability that `G[bufS G D]` has
a component that is neither a tree nor unicyclic is at most `C / n` for all `n ≥ d`. -/
theorem buffered_percolation_treeOrUnicyclic_of_bound {D : ℕ} {d : ℝ} (hd : 1 < d)
    (hD : d + 6 < (D : ℝ))
    (hthresh : let x := ((D : ℝ) - 6) / d
      (2 * Real.exp 1 * d) ^ 3 * Real.exp (-(d / 2) * (x * Real.log x - x + 1)) < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, d ≤ n →
        (G(Fin n, erEdgeProb d n)).real
          {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
            ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
              ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
                ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))} ≤ C / (n : ℝ) := by
  classical
  have hd0 : 0 < d := zero_lt_one.trans hd
  let x : ℝ := ((D : ℝ) - 6) / d
  let t : ℝ := (1 / 2 : ℝ) * Real.log x
  let β : ℝ := Real.exp (-(d / 2) * (x * Real.log x - x + 1))
  have hx1 : 1 < x := (one_lt_div hd0).mpr (by linarith)
  have ht : 0 < t := mul_pos (by norm_num) (Real.log_pos hx1)
  have hβ_pos : 0 < β := Real.exp_pos _
  have h6t : Real.exp (6 * t) = x ^ 3 := exp_six_t_eq_cube hd0 hD
  have hβ_eq : Real.exp (6 * t) * Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1)) =
      β := exp_six_t_mul_a0_eq hd0 hD
  have hed2 : 1 < 2 * Real.exp 1 * d := by nlinarith [Real.one_le_exp zero_le_one]
  have hβ_lt1 : β < 1 := by
    have h1 : 1 < (2 * Real.exp 1 * d) ^ 3 := one_lt_pow₀ hed2 (by norm_num)
    nlinarith
  let r : ℝ := ((2 * Real.exp 1 * d) ^ 3 * β) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r :=
    Real.rpow_pos_of_pos (mul_pos (pow_pos (zero_lt_one.trans hed2) 3) hβ_pos) _
  have hr_lt_half : r < 1 / 2 := by
    have hr3 : r ^ 3 = (2 * Real.exp 1 * d) ^ 3 * β := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    dsimp only at hthresh
    rw [← hr3] at hthresh
    have hpow : r ^ 3 < (1 / 2 : ℝ) ^ 3 := lt_trans hthresh (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
  let C : ℝ := 16 * d * Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hdn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd0 hdn
  let E : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj],
      ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
        ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
          ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))}
  let Wit (W : Finset (Fin n))
      (tr : SimpleGraph (W : Set (Fin n)) × Sym2 (W : Set (Fin n)) × Sym2 (W : Set (Fin n)))
      (B : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
    {G | B ⊆ highDegVerts G D ∧
      ((tr.1 ⊔ SimpleGraph.fromEdgeSet ({tr.2.1, tr.2.2} : Set (Sym2 (W : Set (Fin n))))).map
        (Function.Embedding.subtype (· ∈ W))) ≤ G}
  have hsub : E ⊆ ⋃ k ∈ Finset.Icc 3 n,
      ⋃ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ⋃ tr ∈ twoSurplusTriples W,
          ⋃ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2), Wit W tr B := by
    intro G hG
    classical
    obtain ⟨R, hR, hnotTU⟩ := @hG (Classical.decRel G.Adj)
    have hR_edges : R.card < (G.induce (R : Set (Fin n))).edgeFinset.card := by
      refine Nat.lt_of_not_le fun hle ↦ @hnotTU (Classical.decRel _) ?_
      rw [isTreeOrUnicyclic_iff, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        Set.ncard_coe_finset]
      exact ⟨hR.2.2.1, hle⟩
    have hbufS_eq : bufS G D = closedNeighborFinset G (highDegVerts G D) := bufS_def G D
    obtain ⟨j, k, W, F, e₁, e₂, B, hj1, hmax_k, hk3j, hWk, hFT, hd₁, hd₂, hne, he₁, he₂,
        hsup, hBW, hBj, hBHD⟩ :=
      (star_contraction_certificates G (highDegVerts G D) R (hbufS_eq ▸ hR)).2.2 hR_edges
    have hk_le_n : k ≤ n := by
      rw [← hWk]
      exact (Finset.card_le_univ W).trans_eq (Fintype.card_fin n)
    have hk3 : 3 ≤ k := le_trans (le_max_left 3 j) hmax_k
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨k, ⟨hk3, hk_le_n⟩, W, hWk, (F, e₁, e₂),
      (Set.Finite.mem_toFinset _).mpr ⟨hFT, hd₁, hd₂, hne, he₁, he₂⟩,
      B, ⟨hBW, hBj.symm ▸ hj1, hBj.symm ▸ hk3j⟩, hBHD, hsup⟩
  have h1 : (G(Fin n, erEdgeProb d n)).real E ≤ ∑ k ∈ Finset.Icc 3 n,
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ tr ∈ twoSurplusTriples W,
          ∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
            (G(Fin n, erEdgeProb d n)).real (Wit W tr B) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            measureReal_biUnion_finset_le _ _))))
  have hterm : ∀ k ∈ Finset.Icc 3 n,
      (∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ tr ∈ twoSurplusTriples W,
          ∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
            (G(Fin n, erEdgeProb d n)).real (Wit W tr B)) ≤
      (d * Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) / (n : ℝ)) *
        ((k : ℝ) ^ 2 * r ^ k) := fun k hk ↦ by
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hW_sum : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ tr ∈ twoSurplusTriples W,
          ∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
            (G(Fin n, erEdgeProb d n)).real (Wit W tr B)) ≤
        (k : ℝ) ^ (k + 2) * (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
          (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) := fun W hW ↦ by
      have hWk : W.card = k := (Finset.mem_powersetCard.mp hW).2
      have htr_sum : ∀ tr ∈ twoSurplusTriples W,
          (∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
            (G(Fin n, erEdgeProb d n)).real (Wit W tr B)) ≤
          (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
            (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) := fun tr htr ↦ by
        rcases tr with ⟨F, e₁, e₂⟩
        let H₀ := (F ⊔ SimpleGraph.fromEdgeSet ({e₁, e₂} : Set (Sym2 (W : Set (Fin n))))).map
          (Function.Embedding.subtype (· ∈ W))
        have hH₀_ncard : H₀.edgeSet.ncard = k + 1 :=
          hWk ▸ edgeSet_ncard_twoSurplus_map (hWk.symm ▸ hk1) htr
        have hH₀_card : H₀.edgeFinset.card = k + 1 :=
          (card_edgeFinset_eq_ncard H₀).trans hH₀_ncard
        have hmH₀ : MeasurableSet {G : SimpleGraph (Fin n) | H₀ ≤ G} :=
          (Set.toFinite _).measurableSet
        have hH₀_prob : (G(Fin n, erEdgeProb d n) {G | H₀ ≤ G}).toReal = (d / n) ^ (k + 1) := by
          rw [← measureReal_def, binomialRandom_real_le (erEdgeProb d n) (Set.toFinite _),
            erEdgeProb_coe_eq_div hd0.le hdn, hH₀_ncard]
        have hB_bound : ∀ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
            (G(Fin n, erEdgeProb d n)).real (Wit W (F, e₁, e₂) B) ≤
              (d / n) ^ (k + 1) *
                (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) := by
          intro B hB
          obtain ⟨_, _, hkB⟩ := Finset.mem_filter.mp hB
          have hcond_eq : (G(Fin n, erEdgeProb d n)).real (Wit W (F, e₁, e₂) B) =
              (d / n) ^ (k + 1) * ((G(Fin n, erEdgeProb d n))[|{G | H₀ ≤ G}]).real
                {G | B ⊆ highDegVerts G D} := by
            have hWit_eq : Wit W (F, e₁, e₂) B = {G | H₀ ≤ G} ∩ {G | B ⊆ highDegVerts G D} := by
              ext G; simp [Wit, H₀, and_comm]
            simp_rw [measureReal_def, hWit_eq, ProbabilityTheory.cond_apply hmH₀,
              ENNReal.toReal_mul, ENNReal.toReal_inv, hH₀_prob]
            field_simp [pow_ne_zero _ (div_pos hd0 hn0).ne']
          rw [hcond_eq]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg hd0.le hn0.le) _)
          have hc := cond_joint_highDegVerts_bound (n := n) (D := D) hd0 hdn ht H₀ B
          rw [hH₀_card] at hc
          refine hc.trans ?_
          have hrewrite : Real.exp (-t * (D : ℝ) * (B.card : ℝ) +
              2 * t * ((k + 1 : ℕ) : ℝ) + ((B.card : ℝ) * d / 2) * (Real.exp (2 * t) - 1)) =
              Real.exp (2 * t * ((k + 1 : ℕ) : ℝ)) *
                (Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1))) ^ B.card := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          have hexp_k1 : Real.exp (2 * t * ((k + 1 : ℕ) : ℝ)) ≤
              Real.exp (6 * t) * (Real.exp (6 * t)) ^ B.card := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 3 + 3 * (B.card : ℝ) := by
              exact_mod_cast (by omega : k + 1 ≤ 3 + 3 * B.card)
            nlinarith
          have hβ_pow : β ^ B.card ≤ β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k := by
            rw [← Real.rpow_natCast β B.card, ← Real.rpow_natCast (β ^ ((1 : ℝ) / 3)) k,
              ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos]
            refine Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_lt1.le ?_
            have hk_le : (k : ℝ) ≤ 3 * (B.card : ℝ) + 2 := by exact_mod_cast hkB
            linarith
          calc Real.exp (-t * (D : ℝ) * (B.card : ℝ) + 2 * t * ((k + 1 : ℕ) : ℝ) +
                ((B.card : ℝ) * d / 2) * (Real.exp (2 * t) - 1))
              = Real.exp (2 * t * ((k + 1 : ℕ) : ℝ)) *
                  (Real.exp (-t * (D : ℝ) +
                    (d / 2) * (Real.exp (2 * t) - 1))) ^ B.card := hrewrite
            _ ≤ (Real.exp (6 * t) * (Real.exp (6 * t)) ^ B.card) *
                  (Real.exp (-t * (D : ℝ) + (d / 2) * (Real.exp (2 * t) - 1))) ^ B.card :=
                mul_le_mul_of_nonneg_right hexp_k1 (pow_nonneg (Real.exp_pos _).le _)
            _ = Real.exp (6 * t) * β ^ B.card := by rw [mul_assoc, ← mul_pow, hβ_eq]
            _ ≤ Real.exp (6 * t) * (β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) :=
                mul_le_mul_of_nonneg_left hβ_pow (Real.exp_pos _).le
            _ = Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k := by ring
        have hBcard : ((W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2)).card : ℝ) ≤
            (2 : ℝ) ^ k := by
          have h1 := (Finset.card_filter_le W.powerset
            (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2)).trans_eq (Finset.card_powerset W)
          rw [hWk] at h1; exact_mod_cast h1
        calc ∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
              (G(Fin n, erEdgeProb d n)).real (Wit W (F, e₁, e₂) B)
            ≤ ∑ _B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
                (d / n) ^ (k + 1) *
                  (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) :=
              Finset.sum_le_sum hB_bound
          _ = ((W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2)).card : ℝ) *
                ((d / n) ^ (k + 1) *
                  (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ k * ((d / n) ^ (k + 1) *
                (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k)) :=
              mul_le_mul_of_nonneg_right hBcard (by positivity)
          _ = (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
                (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) := by ring
      have htr_card : ((twoSurplusTriples W).card : ℝ) ≤ (k : ℝ) ^ (k + 2) := by
        have hch : k.choose 2 ≤ k ^ 2 := by
          rw [Nat.choose_two_right, sq]; exact (Nat.div_le_self _ 2).trans (by gcongr; omega)
        norm_cast
        refine (card_twoSurplusTriples_le W (hWk.symm ▸ hk1)).trans ?_
        rw [hWk]
        refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hch 2)).trans_eq ?_
        rw [show (k ^ 2) ^ 2 = k ^ 4 by ring, ← pow_add, show k - 2 + 4 = k + 2 by omega]
      calc ∑ tr ∈ twoSurplusTriples W,
            ∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
              (G(Fin n, erEdgeProb d n)).real (Wit W tr B)
          ≤ ∑ _tr ∈ twoSurplusTriples W, (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
              (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) :=
            Finset.sum_le_sum htr_sum
        _ = ((twoSurplusTriples W).card : ℝ) * ((2 : ℝ) ^ k * (d / n) ^ (k + 1) *
              (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) ^ (k + 2) * ((2 : ℝ) ^ k * (d / n) ^ (k + 1) *
              (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k)) :=
            mul_le_mul_of_nonneg_right htr_card (by positivity)
        _ = (k : ℝ) ^ (k + 2) * (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
              (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k) := by ring
    have hr_pow : (2 * Real.exp 1 * d) ^ k * (β ^ ((1 : ℝ) / 3)) ^ k = r ^ k := by
      rw [← mul_pow]
      congr 1
      dsimp [r]
      rw [Real.mul_rpow (by positivity) hβ_pos.le, ← Real.rpow_natCast (2 * Real.exp 1 * d) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
    calc ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ tr ∈ twoSurplusTriples W,
            ∑ B ∈ W.powerset.filter (fun B ↦ 1 ≤ B.card ∧ k ≤ 3 * B.card + 2),
              (G(Fin n, erEdgeProb d n)).real (Wit W tr B)
        ≤ (n.choose k : ℝ) * ((k : ℝ) ^ (k + 2) * (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
            (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k)) :=
          (Finset.sum_le_sum hW_sum).trans_eq (by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul])
      _ ≤ (Real.exp 1 * n / k) ^ k * ((k : ℝ) ^ (k + 2) * (2 : ℝ) ^ k * (d / n) ^ (k + 1) *
            (Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) * (β ^ ((1 : ℝ) / 3)) ^ k)) :=
          mul_le_mul_of_nonneg_right (choose_le_exp_pow n k hk1) (by positivity)
      _ = (d * Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) / (n : ℝ)) *
            ((k : ℝ) ^ 2 * ((2 * Real.exp 1 * d) ^ k * (β ^ ((1 : ℝ) / 3)) ^ k)) := by
          rw [div_pow, mul_pow, div_pow, pow_succ d k, pow_succ (n : ℝ) k,
            show (k : ℝ) ^ (k + 2) = (k : ℝ) ^ k * (k : ℝ) ^ 2 by ring,
            show (2 * Real.exp 1 * d) ^ k = (Real.exp 1) ^ k * (2 : ℝ) ^ k * d ^ k by
              rw [mul_pow, mul_pow]; ring]
          field_simp [hk0.ne', hn0.ne']
      _ = (d * Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) / (n : ℝ)) * ((k : ℝ) ^ 2 * r ^ k) := by
          rw [hr_pow]
  have hsum_k : ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ 2 * r ^ k ≤ 16 := by
    have hpt : ∀ k ∈ Finset.Icc 3 n, (k : ℝ) ^ 2 * r ^ k ≤ 4 * (3 / 4 : ℝ) ^ k := fun k _ ↦ by
      have hk_sq := sq_le_four_mul_three_halves_pow k
      have hr34 : (3 / 2 : ℝ) * r ≤ 3 / 4 := by linarith
      calc (k : ℝ) ^ 2 * r ^ k ≤ (4 * (3 / 2 : ℝ) ^ k) * r ^ k :=
            mul_le_mul_of_nonneg_right hk_sq (pow_nonneg hr_pos.le _)
        _ = 4 * ((3 / 2 : ℝ) * r) ^ k := by rw [mul_pow]; ring
        _ ≤ 4 * (3 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr34 k) (by norm_num)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hsub_rng : Finset.Icc 3 n ⊆ Finset.range (n + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have hgeom : ∑ k ∈ Finset.Icc 3 n, (3 / 4 : ℝ) ^ k ≤ 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ by positivity).trans
        (geom_three_fourths_range_le (n + 1))
    linarith
  calc (G(Fin n, erEdgeProb d n)).real E
      ≤ (d * Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) / (n : ℝ)) *
          ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ 2 * r ^ k :=
        (h1.trans (Finset.sum_le_sum hterm)).trans_eq (by rw [Finset.mul_sum])
    _ ≤ (d * Real.exp (6 * t) * β ^ (-(2 : ℝ) / 3) / (n : ℝ)) * 16 :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ = C / (n : ℝ) := by dsimp [C]; ring

/-- **Buffered percolation (explicit marking probability `p`)** (`arXiv:2610.25391v2`,
`lem:buffered-percolation`): given `d > 1`, `d + 6 < D`, and `p ∈ (0, 1)` satisfying
`(2 e d) ^ 3 * (exp (-(d / 2) * ψ((D - 6) / d)) + p * ((D - 6) / d) ^ 3) < 1 / 16`, both the
all-`J` joint `(G, Z)` size bound and the `O(1/n)` tree-or-unicyclic + `K₁ log n` bound on
`G[bufS G D]` hold. -/
theorem buffered_percolation_of_markProb {D : ℕ} {d : ℝ} (hd : 1 < d) (hD : d + 6 < (D : ℝ))
    (p : unitInterval)
    (hthresh : let x := ((D : ℝ) - 6) / d
      (2 * Real.exp 1 * d) ^ 3 *
        (Real.exp (-(d / 2) * (x * Real.log x - x + 1)) + (p : ℝ) * x ^ 3) < 1 / 16) :
    (∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        (bufferedJointMeasure n d p).real
          {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
            ∃ R : Finset (Fin n),
              IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
              K * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-J)) ∧
    ∃ K₁ C : ℝ, 0 < K₁ ∧ 0 < C ∧
      (∀ᶠ n : ℕ in atTop,
        (bufferedJointMeasure n d p).real
          {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
            ∃ R : Finset (Fin n),
              IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
              K₁ * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop,
        (G(Fin n, erEdgeProb d n)).real
          {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
            ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
              ((∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
                  ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∨
                K₁ * Real.log n < (R.card : ℝ))} ≤ C / (n : ℝ)) := by
  have hpart1 := buffered_percolation_joint_tail_of_bound hd hD p hthresh
  obtain ⟨K₁, hK₁_pos, hK₁_ev⟩ := hpart1 1 zero_lt_one
  have hthresh_β : let x := ((D : ℝ) - 6) / d
      (2 * Real.exp 1 * d) ^ 3 * Real.exp (-(d / 2) * (x * Real.log x - x + 1)) < 1 / 16 := by
    refine lt_of_le_of_lt ?_ hthresh
    have hx0 : 0 ≤ (((D : ℝ) - 6) / d) := div_nonneg (by linarith) (zero_lt_one.trans hd).le
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg p.2.1 (pow_nonneg hx0 3))
  obtain ⟨C₀, hC₀_pos, hC₀_bound⟩ := buffered_percolation_treeOrUnicyclic_of_bound hd hD hthresh_β
  refine ⟨hpart1, K₁, C₀ + 1, hK₁_pos, by linarith, hK₁_ev, ?_⟩
  filter_upwards [hK₁_ev, eventually_ge_atTop (max 1 (Nat.ceil d))] with n hn_K₁ hn_d
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_d
  have hdn : d ≤ n := (Nat.le_ceil d).trans (by exact_mod_cast le_trans (le_max_right _ _) hn_d)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let B₁ : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj],
      ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
        ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
          ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))}
  let B₂ : Set (SimpleGraph (Fin n)) :=
    {G | ∀ [DecidableRel G.Adj],
      ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧ K₁ * Real.log n < (R.card : ℝ)}
  have hB₂_prod : B₂ ×ˢ Set.univ ⊆
      {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
        ∃ R : Finset (Fin n),
          IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
          K₁ * Real.log n < (R.card : ℝ)} := by
    rintro ⟨G, Z⟩ ⟨hG, _⟩ inst
    obtain ⟨R, hR, hRgt⟩ := @hG inst
    obtain ⟨R', hR', hRR'⟩ := exists_isInducedComponent_superset_of_connected G
      (@closedNeighborFinset _ _ _ G inst (bufSeeds G D Z)) R
      (hR.1.trans (@bufS_subset_closedNeighborFinset_bufSeeds n G inst D Z)) hR.2.1 hR.2.2.1
    have hcard_le : (R.card : ℝ) ≤ (R'.card : ℝ) := by exact_mod_cast Finset.card_le_card hRR'
    exact ⟨R', hR', lt_of_lt_of_le hRgt hcard_le⟩
  have hB₂_bound : (G(Fin n, erEdgeProb d n)).real B₂ ≤ 1 / (n : ℝ) := by
    have hprod_eq : (G(Fin n, erEdgeProb d n)).real B₂ =
        (bufferedJointMeasure n d p).real (B₂ ×ˢ Set.univ) := by
      rw [bufferedJointMeasure_def, measureReal_def, measureReal_def, Measure.prod_prod,
        ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one, mul_one]
    rw [hprod_eq]
    refine (measureReal_mono hB₂_prod (measure_ne_top _ _)).trans (hn_K₁.trans_eq ?_)
    rw [Real.rpow_neg_one, one_div]
  have hsub_full : {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
      ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
        ((∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
            ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∨
          K₁ * Real.log n < (R.card : ℝ))} ⊆ B₁ ∪ B₂ := by
    intro G hG
    classical
    obtain ⟨R, hR, hcase⟩ := @hG (Classical.decRel G.Adj)
    rcases hcase with hnotTU | hgt
    · exact Or.inl fun {inst} ↦
        ⟨R, (decidableRel_eq inst (Classical.decRel G.Adj)) ▸ hR, hnotTU⟩
    · exact Or.inr fun {inst} ↦
        ⟨R, (decidableRel_eq inst (Classical.decRel G.Adj)) ▸ hR, hgt⟩
  calc (G(Fin n, erEdgeProb d n)).real _
      ≤ (G(Fin n, erEdgeProb d n)).real (B₁ ∪ B₂) :=
        measureReal_mono hsub_full (measure_ne_top _ _)
    _ ≤ (G(Fin n, erEdgeProb d n)).real B₁ + (G(Fin n, erEdgeProb d n)).real B₂ :=
        measureReal_union_le B₁ B₂
    _ ≤ C₀ / (n : ℝ) + 1 / (n : ℝ) := add_le_add (hC₀_bound n hdn) hB₂_bound
    _ = (C₀ + 1) / (n : ℝ) := by ring

end TreeOrUnicyclicBufS

/-! ### 4. Parameter Existence and Main Buffered Percolation Theorems -/

section MainTheorems

/-- **Buffered percolation from explicit cutoff threshold** (`arXiv:2610.25391v2`,
`lem:buffered-percolation`): given `d > 1` and `D : ℕ` with `d + 6 < D` and
`(2 e d) ^ 3 * exp (-(d / 2) * ψ((D - 6) / d)) < 1 / 16`, there exists `p ∈ (0, 1)` satisfying
both parts of `lem:buffered-percolation`. -/
theorem buffered_percolation_of_bound {D : ℕ} {d : ℝ} (hd : 1 < d) (hD : d + 6 < (D : ℝ))
    (hthresh : let x := ((D : ℝ) - 6) / d
      (2 * Real.exp 1 * d) ^ 3 * Real.exp (-(d / 2) * (x * Real.log x - x + 1)) < 1 / 16) :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      (∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n : ℕ in atTop,
          (bufferedJointMeasure n d p).real
            {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
              ∃ R : Finset (Fin n),
                IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
                K * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-J)) ∧
      ∃ K₁ C : ℝ, 0 < K₁ ∧ 0 < C ∧
        (∀ᶠ n : ℕ in atTop,
          (bufferedJointMeasure n d p).real
            {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
              ∃ R : Finset (Fin n),
                IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
                K₁ * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ᶠ n : ℕ in atTop,
          (G(Fin n, erEdgeProb d n)).real
            {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
              ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
                ((∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
                    ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∨
                  K₁ * Real.log n < (R.card : ℝ))} ≤ C / (n : ℝ)) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  let x : ℝ := ((D : ℝ) - 6) / d
  let β : ℝ := Real.exp (-(d / 2) * (x * Real.log x - x + 1))
  let gap : ℝ := 1 / 16 - (2 * Real.exp 1 * d) ^ 3 * β
  let coeff : ℝ := (2 * Real.exp 1 * d) ^ 3 * x ^ 3
  have hx1 : 1 < x := (one_lt_div hd0).mpr (by linarith)
  have hgap : 0 < gap := sub_pos.mpr hthresh
  have hcoeff : 0 < coeff := mul_pos (pow_pos (by positivity) 3)
    (pow_pos (zero_lt_one.trans hx1) 3)
  let pVal : ℝ := min (1 / 2 : ℝ) (gap / (2 * coeff))
  have hp0 : 0 < pVal := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hp1 : pVal < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let p : unitInterval := ⟨pVal, hp0.le, hp1.le⟩
  have hthresh_p : (2 * Real.exp 1 * d) ^ 3 * (β + (p : ℝ) * x ^ 3) < 1 / 16 := by
    have hp_le : (p : ℝ) ≤ gap / (2 * coeff) := min_le_right _ _
    have hmul : coeff * (p : ℝ) ≤ gap / 2 := by
      calc coeff * (p : ℝ) ≤ coeff * (gap / (2 * coeff)) :=
            mul_le_mul_of_nonneg_left hp_le hcoeff.le
        _ = gap / 2 := by field_simp [hcoeff.ne']
    calc (2 * Real.exp 1 * d) ^ 3 * (β + (p : ℝ) * x ^ 3)
        = (2 * Real.exp 1 * d) ^ 3 * β + coeff * (p : ℝ) := by dsimp [coeff]; ring
      _ ≤ (2 * Real.exp 1 * d) ^ 3 * β + gap / 2 := by gcongr
      _ < (2 * Real.exp 1 * d) ^ 3 * β + gap := by linarith
      _ = 1 / 16 := by dsimp [gap]; ring
  exact ⟨p, hp0, hp1, buffered_percolation_of_markProb hd hD p hthresh_p⟩

/-- **Threshold existence for cutoff `D = ⌊(1 + η / 3) d⌋`**: for any `η > 0`, there exists
`d₀ > 1` such that every `d ≥ d₀` satisfies `d + 6 < erCutoffD η d` and the buffered percolation
exponential threshold condition `< 1 / 16`. -/
theorem buffered_percolation_exists_d0_cutoff {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀,
      let D := erCutoffD η d
      let x := ((D : ℝ) - 6) / d
      d + 6 < (D : ℝ) ∧
        (2 * Real.exp 1 * d) ^ 3 * Real.exp (-(d / 2) * (x * Real.log x - x + 1)) < 1 / 16 := by
  let a : ℝ := 1 + η / 4
  have ha1 : 1 < a := by dsimp [a]; linarith
  let ψa : ℝ := a * Real.log a - a + 1
  have hψa_pos : 0 < ψa := percolationPsi_pos ha1
  let c : ℝ := ψa / 2
  have hc_pos : 0 < c := by positivity
  let K : ℝ := 16 * 24 * (2 * Real.exp 1) ^ 3 / c ^ 4 + 1
  let d₀ : ℝ := max 2 (max (84 / η) K)
  have hd₀1 : 1 < d₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨d₀, hd₀1, fun d hd ↦ ?_⟩
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 < d := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hd2
  have hd0 : 0 < d := zero_lt_one.trans hd1
  have hd84 : 84 / η ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd)
  have hdK : K ≤ d := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd)
  have hD_lb : (1 + η / 3) * d - 1 < (erCutoffD η d : ℝ) := by
    rw [erCutoffD_def]; exact Nat.sub_one_lt_floor _
  have hηd : 7 ≤ (η / 12) * d := by
    have : 84 ≤ η * d := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hd84
    linarith
  have had_le : a * d < (erCutoffD η d : ℝ) - 6 := by
    dsimp [a]; linarith
  have hD_gt : d + 6 < (erCutoffD η d : ℝ) := by
    have : d ≤ a * d := le_mul_of_one_le_left hd0.le ha1.le
    linarith
  let D := erCutoffD η d
  let x : ℝ := ((D : ℝ) - 6) / d
  have hax : a ≤ x := (le_div_iff₀ hd0).mpr had_le.le
  have hψ_le : ψa ≤ x * Real.log x - x + 1 := percolationPsi_mono ha1.le hax
  have hexp_le : Real.exp (-(d / 2) * (x * Real.log x - x + 1)) ≤ Real.exp (-c * d) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (d / 2) * ψa ≤ (d / 2) * (x * Real.log x - x + 1) :=
      mul_le_mul_of_nonneg_left hψ_le (by positivity)
    dsimp [c]; linarith
  have hexp_cd : (c * d) ^ 4 / 24 ≤ Real.exp (c * d) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c * d) (by positivity) 4
  have hinv_exp : Real.exp (-c * d) ≤ 24 / (c ^ 4 * d ^ 4) := by
    rw [show -c * d = -(c * d) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by simpa [mul_pow, inv_div] using hexp_cd)
  have hprod_lt : (2 * Real.exp 1 * d) ^ 3 * Real.exp (-c * d) < 1 / 16 := by
    have h1 : (2 * Real.exp 1 * d) ^ 3 * Real.exp (-c * d) ≤
        ((2 * Real.exp 1) ^ 3 * 24 / c ^ 4) / d := by
      calc (2 * Real.exp 1 * d) ^ 3 * Real.exp (-c * d)
          ≤ (2 * Real.exp 1 * d) ^ 3 * (24 / (c ^ 4 * d ^ 4)) :=
            mul_le_mul_of_nonneg_left hinv_exp (by positivity)
        _ = ((2 * Real.exp 1) ^ 3 * 24 / c ^ 4) / d := by
            rw [mul_pow]; field_simp [hd0.ne', hc_pos.ne']
    have h2 : ((2 * Real.exp 1) ^ 3 * 24 / c ^ 4) / d < 1 / 16 := by
      rw [div_lt_iff₀ hd0]
      dsimp [K] at hdK
      have hK_strict : 16 * 24 * (2 * Real.exp 1) ^ 3 / c ^ 4 < d := by linarith
      have hmul := mul_lt_mul_of_pos_right hK_strict (by norm_num : (0 : ℝ) < 1 / 16)
      calc (2 * Real.exp 1) ^ 3 * 24 / c ^ 4
          = (16 * 24 * (2 * Real.exp 1) ^ 3 / c ^ 4) * (1 / 16) := by ring
        _ < d * (1 / 16) := hmul
        _ = 1 / 16 * d := by ring
    exact lt_of_le_of_lt h1 h2
  refine ⟨hD_gt, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hprod_lt⟩

/-- **Buffered percolation lemma** (`arXiv:2610.25391v2`, `lem:buffered-percolation`):
for fixed `η > 0` and all sufficiently large `d`, with high-degree cutoff `D = erCutoffD η d`,
there exists a vertex-marking probability `p ∈ (0, 1)` (depending on `η, d`) such that:
1. For every `J > 0`, there exists `K_J > 0` such that under `bufferedJointMeasure n d p`, every
   component of `G[N_G[V^{HD} ∪ Z]]` has size at most `K_J * log n` with failure probability at
   most `n ^ (-J)` for all sufficiently large `n`.
2. There exist `K₁ > 0` (witnessing Part 1 at `J = 1`) and `C > 0` such that with failure
   probability at most `C / n` over `G ~ G(n, d/n)`, every component of `G[bufS G D]` is
   tree-or-unicyclic and has at most `K₁ * log n` vertices. -/
theorem buffered_percolation {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℝ, 1 < d₀ ∧ ∀ d ≥ d₀,
      let D := erCutoffD η d
      ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
        (∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧
          ∀ᶠ n : ℕ in atTop,
            (bufferedJointMeasure n d p).real
              {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
                ∃ R : Finset (Fin n),
                  IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
                  K * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-J)) ∧
        ∃ K₁ C : ℝ, 0 < K₁ ∧ 0 < C ∧
          (∀ᶠ n : ℕ in atTop,
            (bufferedJointMeasure n d p).real
              {q : SimpleGraph (Fin n) × (Fin n → Bool) | ∀ [DecidableRel q.1.Adj],
                ∃ R : Finset (Fin n),
                  IsInducedComponent q.1 (closedNeighborFinset q.1 (bufSeeds q.1 D q.2)) R ∧
                  K₁ * Real.log n < (R.card : ℝ)} ≤ (n : ℝ) ^ (-(1 : ℝ))) ∧
          (∀ᶠ n : ℕ in atTop,
            (G(Fin n, erEdgeProb d n)).real
              {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
                ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
                  ((∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
                      ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∨
                    K₁ * Real.log n < (R.card : ℝ))} ≤ C / (n : ℝ)) := by
  obtain ⟨d₀, hd₀1, hd₀⟩ := buffered_percolation_exists_d0_cutoff hη
  refine ⟨d₀, hd₀1, fun d hd ↦ ?_⟩
  obtain ⟨hD, hthresh⟩ := hd₀ d hd
  exact buffered_percolation_of_bound (lt_of_lt_of_le hd₀1 hd) hD hthresh

/-- **Good buffered-component probability lower bound**: from the `O(1/n)` failure bound on
`G[bufS G D]`, the event that every component `R` of `G[bufS G D]` is tree-or-unicyclic and
satisfies `|R| ≤ K₁ * log n` holds with probability at least `1 - C / n` (hence `→ 1`). -/
theorem buffered_percolation_good_prob_ge {D : ℕ} {d K₁ C : ℝ}
    (hfail : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, erEdgeProb d n)).real
        {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
          ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
            ((∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
                ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∨
              K₁ * Real.log n < (R.card : ℝ))} ≤ C / (n : ℝ)) :
    let Good := fun n : ℕ ↦ {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
      ∀ R : Finset (Fin n), IsInducedComponent G (bufS G D) R →
        (∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
          IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∧
        (R.card : ℝ) ≤ K₁ * Real.log n}
    (∀ᶠ n : ℕ in atTop, 1 - C / (n : ℝ) ≤ (G(Fin n, erEdgeProb d n)).real (Good n)) ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (Good n)) atTop (𝓝 1) := by
  intro Good
  have hsub : ∀ n : ℕ, (Good n)ᶜ ⊆ {G : SimpleGraph (Fin n) | ∀ [DecidableRel G.Adj],
      ∃ R : Finset (Fin n), IsInducedComponent G (bufS G D) R ∧
        ((∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
            ¬ IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))) ∨
          K₁ * Real.log n < (R.card : ℝ))} := by
    intro n G hG inst
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hG
    push Not at hG
    obtain ⟨inst', R, hR, hnot⟩ := hG
    refine ⟨R, (decidableRel_eq inst inst') ▸ hR, ?_⟩
    by_cases hTU :
        ∀ [DecidableRel (G.induce (R : Set (Fin n))).Adj],
          IsTreeOrUnicyclic (G.induce (R : Set (Fin n)))
    · exact Or.inr (hnot hTU)
    · push Not at hTU
      obtain ⟨instR, hnotR⟩ := hTU
      exact Or.inl fun {instR'} ↦ (decidableRel_eq instR' instR) ▸ hnotR
  have hcompl_le : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, erEdgeProb d n)).real (Good n)ᶜ ≤ C / (n : ℝ) := by
    filter_upwards [hfail] with n hn
    exact (measureReal_mono (hsub n) (measure_ne_top _ _)).trans hn
  have hge : ∀ᶠ n : ℕ in atTop,
      1 - C / (n : ℝ) ≤ (G(Fin n, erEdgeProb d n)).real (Good n) := by
    filter_upwards [hcompl_le] with n hn
    have heq := probReal_compl_eq_one_sub (μ := G(Fin n, erEdgeProb d n))
      ((Set.toFinite (Good n)).measurableSet)
    linarith
  have ht_zero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_compl : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (Good n)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hcompl_le
  have ht_good : Tendsto (fun n : ℕ ↦ (G(Fin n, erEdgeProb d n)).real (Good n)) atTop (𝓝 1) := by
    refine (by simpa using tendsto_const_nhds.sub ht_compl :
      Tendsto (fun n : ℕ ↦ 1 - (G(Fin n, erEdgeProb d n)).real (Good n)ᶜ) atTop (𝓝 1)).congr
        fun n ↦ ?_
    rw [probReal_compl_eq_one_sub ((Set.toFinite (Good n)).measurableSet)]; ring
  exact ⟨hge, ht_good⟩

end MainTheorems

end Papers.arxiv_2610_25391
