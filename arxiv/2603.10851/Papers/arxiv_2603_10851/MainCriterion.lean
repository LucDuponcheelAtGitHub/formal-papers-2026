module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Boza, "New Upper Bounds for the
   Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and $R(3,3,6)$", arXiv:2603.10851,
   https://arxiv.org/abs/2603.10851v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10851.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.ModEq

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Monochromatic Triangle Counting and the Modulo-Three Ramsey Upper Bound Criterion

This module formalizes the main general criterion of Section 2 of Luis Boza's paper on upper
bounds for classical multicolor Ramsey numbers (`arXiv:2603.10851v1`), proved under standard Lean
axioms on top of `SimpleGraph.multicolorCliqueRamsey`, `SimpleGraph.TopEdgeLabeling`, and
`Papers.arxiv_2603_10851.ramseySumBound`:

1. **Monochromatic neighborhood edges and triangles**: establishes that in any simple graph `H`
   (and in the color-`i₀` graph of any complete-graph edge labeling `C`), the edges induced on
   the neighborhood of a vertex `v` are in bijection with the `3`-cliques containing `v`, and
   summing these counts over all vertices counts every `3`-clique exactly three times.
2. **Critical coloring triangle identity**: combines color-neighborhood regularity on
   `ramseySumBound k - 1` vertices with monochromatic triangle double counting to express six
   times the number of color-`i₀` triangles as the product of three shifted Ramsey quantities.
3. **Modulo-three strict improvement criterion**: proves that when none of `ramseySumBound k`,
   `ramseySumBound k' = multicolorCliqueRamsey k'`, and `multicolorCliqueRamsey k''` is congruent
   to `1` modulo `3` (for a color `i₀` with `4 ≤ k i₀`), the general upper bound improves strictly
   to `multicolorCliqueRamsey k ≤ ramseySumBound k - 1`.
4. **Unconditional intended-domain non-vacuity**: verifies unconditionally on the concrete tuples
   `![3, 6]` and `![2, 3, 6]` that all hypotheses of the modulo-three criterion hold
   simultaneously and yield `multicolorCliqueRamsey ![2, 3, 6] ≤ 19`.

## Main declarations

- `Papers.arxiv_2603_10851.card_edgeFinset_pullback_neighborSet_eq_triangles`: bijection
  identifying color-`i₀` edges in the `i₀`-neighborhood of `v` with color-`i₀` triangles
  containing `v`.
- `Papers.arxiv_2603_10851.sum_card_cliqueFinset_three_filter_mem`: vertex-triangle double
  counting `∑ v, #{T ∈ H.cliqueFinset 3 | v ∈ T} = 3 * #(H.cliqueFinset 3)`.
- `Papers.arxiv_2603_10851.six_mul_card_cliqueFinset_three_labelGraph_eq`: exact sixfold
  monochromatic triangle identity on critical colorings of order `ramseySumBound k - 1`.
- `Papers.arxiv_2603_10851.multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three_at`,
  `Papers.arxiv_2603_10851.multicolorCliqueRamsey_lt_ramseySumBound_of_mod_three`: modulo-three
  strict upper-bound criterion in `Nat.ModEq`, explicit-index, and strict-inequality forms.
- `Papers.arxiv_2603_10851.exists_nonvacuous_mod_three_criterion`: unconditional concrete
  intended-domain non-vacuity verification on `![3, 6]` and `![2, 3, 6]`.

## Source correspondence

Corresponds to the general criterion of Section 2 of
`UpperBoundsClassicalRamsey.tex` (`arXiv:2603.10851v1`):
- `\label{lem}` (Theorem 2.1, lines 160–192):
  `card_edgeFinset_pullback_neighborSet_eq_triangles`,
  `sum_card_cliqueFinset_three_filter_mem`,
  `six_mul_card_cliqueFinset_three_labelGraph_eq`,
  `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three`,
  `multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three_at`,
  `multicolorCliqueRamsey_lt_ramseySumBound_of_mod_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_10851

open SimpleGraph

/-! ### 1. Monochromatic Neighborhood Edges and Triangle Double Counting -/

section TriangleCounting

/-- If `G` is a simple graph on the neighborhood `H.neighborSet v` whose adjacency relation agrees
with `H.Adj` on ambient vertices, then the edges of `G` have the same cardinality as the `3`-cliques
of `H` containing `v`. -/
theorem card_edgeFinset_on_neighborSet_eq_card_triangles
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V)
    (G : SimpleGraph (H.neighborSet v)) [DecidableRel G.Adj]
    (hG : ∀ x y : H.neighborSet v, G.Adj x y ↔ H.Adj x.1 y.1) :
    G.edgeFinset.card = ((H.cliqueFinset 3).filter (fun T ↦ v ∈ T)).card := by
  let emb : H.neighborSet v ↪ V := Function.Embedding.subtype (fun x : V ↦ x ∈ H.neighborSet v)
  refine Finset.card_bij (fun e _ ↦ insert v (e.toFinset.map emb)) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hHxy : H.Adj x.1 y.1 := (hG x y).mp (by simpa [mem_edgeFinset] using he)
      have hset : insert v ((s(x, y) : Sym2 (H.neighborSet v)).toFinset.map emb) =
          ({v, x.1, y.1} : Finset V) := by
        rw [Sym2.toFinset_mk_eq]; ext u; simp [emb]
      rw [hset, Finset.mem_filter, mem_cliqueFinset_iff, is3Clique_triple_iff]
      exact ⟨⟨x.2, y.2, hHxy⟩, Finset.mem_insert_self v _⟩
  · intro e₁ he₁ e₂ _ heq
    have hv_notMem : ∀ e : Sym2 (H.neighborSet v), v ∉ e.toFinset.map emb := fun e ↦ by
      simp only [Finset.mem_map, Subtype.exists, mem_neighborSet]
      rintro ⟨u, huv, _, hvu⟩
      exact H.ne_of_adj huv (by simpa [emb] using hvu.symm)
    have htoFinset_eq : e₁.toFinset = e₂.toFinset := Finset.map_injective emb <| by
      simpa [Finset.erase_insert (hv_notMem e₁), Finset.erase_insert (hv_notMem e₂)] using
        congrArg (fun S : Finset V ↦ S.erase v) heq
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hne₁ : x₁ ≠ y₁ := G.ne_of_adj (by simpa [mem_edgeFinset] using he₁)
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at htoFinset_eq
        have hx₁ : x₁ ∈ ({x₂, y₂} : Finset (H.neighborSet v)) := by rw [← htoFinset_eq]; simp
        have hy₁ : y₁ ∈ ({x₂, y₂} : Finset (H.neighborSet v)) := by rw [← htoFinset_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
        rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
        · exact (hne₁ rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne₁ rfl).elim
  · intro T hT
    rw [Finset.mem_filter, mem_cliqueFinset_iff, is3Clique_iff] at hT
    rcases hT with ⟨⟨a, b, c, hab, hac, hbc, rfl⟩, hv⟩
    have hex : ∃ x y : V, H.Adj v x ∧ H.Adj v y ∧ H.Adj x y ∧
        ({a, b, c} : Finset V) = {v, x, y} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨b, c, hab, hac, hbc, rfl⟩
      · exact ⟨a, c, hab.symm, hbc, hac, by ext u; simp [or_left_comm]⟩
      · exact ⟨a, b, hac.symm, hbc.symm, hab, by ext u; simp [or_comm, or_left_comm]⟩
    rcases hex with ⟨x, y, hvx, hvy, hxy, hTeq⟩
    refine ⟨s(⟨x, hvx⟩, ⟨y, hvy⟩), (mem_edgeFinset).mpr ((hG _ _).mpr hxy), ?_⟩
    rw [Sym2.toFinset_mk_eq, hTeq]; ext u; simp [emb]

/-- For any edge labeling `C` of the complete graph on `V`, vertex `v`, and color `i₀`, the number
of color-`i₀` edges in the pullback labeling on the `i₀`-neighborhood of `v` equals the number of
monochromatic color-`i₀` triangles containing `v`. -/
theorem card_edgeFinset_pullback_neighborSet_eq_triangles
    {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (v : V) (i₀ : κ) :
    ((C.pullback (Function.Embedding.subtype
      (fun x : V ↦ x ∈ (C.labelGraph i₀).neighborSet v))).labelGraph i₀).edgeFinset.card =
      (((C.labelGraph i₀).cliqueFinset 3).filter (fun T ↦ v ∈ T)).card :=
  card_edgeFinset_on_neighborSet_eq_card_triangles (C.labelGraph i₀) v
    ((C.pullback (Function.Embedding.subtype
      (fun x : V ↦ x ∈ (C.labelGraph i₀).neighborSet v))).labelGraph i₀)
    (fun x y ↦ labelGraph_pullback_adj C _ i₀ x y)

/-- Summing the number of `3`-cliques containing `v` over all vertices `v` of a finite simple graph
`H` equals three times the total number of `3`-cliques of `H`. -/
theorem sum_card_cliqueFinset_three_filter_mem
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ v : V, ((H.cliqueFinset 3).filter (fun T ↦ v ∈ T)).card =
      3 * (H.cliqueFinset 3).card := by
  calc
    ∑ v : V, ((H.cliqueFinset 3).filter (fun T ↦ v ∈ T)).card
        = ∑ v : V, ∑ T ∈ H.cliqueFinset 3, if v ∈ T then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ T ∈ H.cliqueFinset 3, ∑ v : V, if v ∈ T then 1 else 0 := Finset.sum_comm
    _ = ∑ T ∈ H.cliqueFinset 3, T.card := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1; ext v; simp
    _ = ∑ _T ∈ H.cliqueFinset 3, 3 :=
          Finset.sum_congr rfl fun _ hT ↦ (mem_cliqueFinset_iff.mp hT).card_eq
    _ = 3 * (H.cliqueFinset 3).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end TriangleCounting

/-! ### 2. Critical-Coloring Triangle Identity and Modulo-Three Criterion -/

section ModThreeCriterion

private lemma update_twice_sub_two {κ : Type*} [DecidableEq κ] (k : κ → ℕ) (i₀ : κ) :
    Function.update (Function.update k i₀ (k i₀ - 1)) i₀
      (Function.update k i₀ (k i₀ - 1) i₀ - 1) =
      Function.update k i₀ (k i₀ - 2) := by
  rw [Function.update_self, Function.update_idem]
  congr 1

private lemma two_le_update_sub_one_of_four_le {κ : Type*} [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) {i₀ : κ} (hki₀ : 4 ≤ k i₀) :
    ∀ j, 2 ≤ Function.update k i₀ (k i₀ - 1) j := fun j ↦ by
  by_cases hji : j = i₀
  · subst hji; rw [Function.update_self]; omega
  · rw [Function.update_of_ne hji]; exact hk j

private lemma one_le_update_sub_two_of_four_le {κ : Type*} [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) {i₀ : κ} (hki₀ : 4 ≤ k i₀) :
    ∀ j, 1 ≤ Function.update k i₀ (k i₀ - 2) j := fun j ↦ by
  by_cases hji : j = i₀
  · subst hji; rw [Function.update_self]; omega
  · rw [Function.update_of_ne hji]; have := hk j; omega

/-- In a `K_{k i}`-free `κ`-edge-labeling `C` on `ramseySumBound k - 1` vertices, suppose `i₀`
satisfies `4 ≤ k i₀` and `multicolorCliqueRamsey k' = ramseySumBound k'` for
`k' := Function.update k i₀ (k i₀ - 1)`. Then six times the number of monochromatic color-`i₀`
triangles equals
`(ramseySumBound k - 1) * ((ramseySumBound k' - 1) * (multicolorCliqueRamsey k'' - 1))`, where
`k'' := Function.update k i₀ (k i₀ - 2)`. -/
theorem six_mul_card_cliqueFinset_three_labelGraph_eq
    {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (hV : Fintype.card V = ramseySumBound k - 1)
    (C : TopEdgeLabeling V κ) (hfree : ∀ i, (C.labelGraph i).CliqueFree (k i))
    (i₀ : κ) (hki₀ : 4 ≤ k i₀)
    (hRP' : multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) =
      ramseySumBound (Function.update k i₀ (k i₀ - 1))) :
    6 * ((C.labelGraph i₀).cliqueFinset 3).card =
      (ramseySumBound k - 1) *
        ((ramseySumBound (Function.update k i₀ (k i₀ - 1)) - 1) *
          (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 2)) - 1)) := by
  let k' : κ → ℕ := Function.update k i₀ (k i₀ - 1)
  let k'' : κ → ℕ := Function.update k i₀ (k i₀ - 2)
  have hk' : ∀ j, 2 ≤ k' j := two_le_update_sub_one_of_four_le hk hki₀
  have hvertex : ∀ v : V,
      2 * (((C.labelGraph i₀).cliqueFinset 3).filter (fun T ↦ v ∈ T)).card =
        (ramseySumBound k' - 1) * (multicolorCliqueRamsey k'' - 1) := by
    intro v
    let emb : (C.labelGraph i₀).neighborSet v ↪ V :=
      Function.Embedding.subtype (fun x : V ↦ x ∈ (C.labelGraph i₀).neighborSet v)
    have hcard_nbhd : Fintype.card ((C.labelGraph i₀).neighborSet v) = ramseySumBound k' - 1 := by
      rw [card_neighborSet_eq_degree,
        degree_labelGraph_eq_of_card_eq_ramseySumBound_sub_one hk hV C hfree v i₀]
      change multicolorCliqueRamsey k' - 1 = ramseySumBound k' - 1
      rw [hRP']
    have htwo_edges := two_mul_card_edgeFinset_labelGraph_eq_of_card_eq hk' hcard_nbhd
      (C.pullback emb) (cliqueFree_pullback_neighborSet hk C hfree v i₀) i₀
    rw [update_twice_sub_two] at htwo_edges
    rw [← card_edgeFinset_pullback_neighborSet_eq_triangles C v i₀]
    exact htwo_edges
  calc
    6 * ((C.labelGraph i₀).cliqueFinset 3).card
        = 2 * (3 * ((C.labelGraph i₀).cliqueFinset 3).card) := by ring
    _ = 2 * ∑ v : V, (((C.labelGraph i₀).cliqueFinset 3).filter (fun T ↦ v ∈ T)).card := by
          rw [← sum_card_cliqueFinset_three_filter_mem (C.labelGraph i₀)]
    _ = ∑ v : V, 2 * (((C.labelGraph i₀).cliqueFinset 3).filter (fun T ↦ v ∈ T)).card := by
          rw [Finset.mul_sum]
    _ = ∑ _v : V, (ramseySumBound k' - 1) * (multicolorCliqueRamsey k'' - 1) :=
          Finset.sum_congr rfl fun v _ ↦ hvertex v
    _ = (ramseySumBound k - 1) *
          ((ramseySumBound k' - 1) * (multicolorCliqueRamsey k'' - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul]

private lemma sub_one_mod_three_ne_zero {n : ℕ} (hn1 : 1 ≤ n) (hmod : n % 3 ≠ 1) :
    (n - 1) % 3 ≠ 0 := by omega

private lemma not_three_dvd_mul_three {a b c : ℕ}
    (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (hc : c % 3 ≠ 0) :
    ¬ 3 ∣ a * (b * c) := by
  intro hdvd
  have hzero : (a * (b * c)) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.mul_mod, Nat.mul_mod b c] at hzero
  have ha_lt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb_lt : b % 3 < 3 := Nat.mod_lt b (by decide)
  have hc_lt : c % 3 < 3 := Nat.mod_lt c (by decide)
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha' | ha' <;>
    rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb' | hb' <;>
    rcases (by omega : c % 3 = 1 ∨ c % 3 = 2) with hc' | hc' <;>
    rw [ha', hb', hc'] at hzero <;> omega

/-- Explicit-index form of the modulo-three Ramsey upper bound criterion: if `2 ≤ k i` for all `i`,
`ramseySumBound k % 3 ≠ 1`, and for some color `i₀` with `4 ≤ k i₀` the decremented tuple
`k' := Function.update k i₀ (k i₀ - 1)` satisfies `multicolorCliqueRamsey k' = ramseySumBound k'`,
`ramseySumBound k' % 3 ≠ 1`, and `multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 2)) % 3 ≠ 1`,
then `multicolorCliqueRamsey k ≤ ramseySumBound k - 1`. -/
theorem multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three_at
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i) (i₀ : κ) (hki₀ : 4 ≤ k i₀)
    (hP : ramseySumBound k % 3 ≠ 1)
    (hRP' : multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) =
      ramseySumBound (Function.update k i₀ (k i₀ - 1)))
    (hP' : ramseySumBound (Function.update k i₀ (k i₀ - 1)) % 3 ≠ 1)
    (hR'' : multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 2)) % 3 ≠ 1) :
    multicolorCliqueRamsey k ≤ ramseySumBound k - 1 := by
  by_contra hnot
  have hlt : ramseySumBound k - 1 < multicolorCliqueRamsey k := by omega
  rw [lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff] at hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := hlt
  have hfree : ∀ i : κ, (C.labelGraph i).CliqueFree (k i) := fun i ↦ by
    by_contra hnot_free
    rw [not_cliqueFree_iff_top_isContained] at hnot_free
    obtain ⟨f⟩ := hnot_free
    exact (hC i).false f
  have hsix := six_mul_card_cliqueFinset_three_labelGraph_eq hk (Fintype.card_fin _) C hfree i₀
    hki₀ hRP'
  have hdvd : 3 ∣ (ramseySumBound k - 1) *
      ((ramseySumBound (Function.update k i₀ (k i₀ - 1)) - 1) *
        (multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 2)) - 1)) :=
    ⟨2 * ((C.labelGraph i₀).cliqueFinset 3).card, by linarith⟩
  have h1 := sub_one_mod_three_ne_zero (by have := two_le_ramseySumBound hk; omega) hP
  have h2 := sub_one_mod_three_ne_zero
    (by have := two_le_ramseySumBound (two_le_update_sub_one_of_four_le hk hki₀); omega) hP'
  have h3 := sub_one_mod_three_ne_zero
    (one_le_multicolorCliqueRamsey (one_le_update_sub_two_of_four_le hk hki₀)) hR''
  exact not_three_dvd_mul_three h1 h2 h3 hdvd

/-- Modulo-three strict improvement of the multicolor Greenwood–Gleason sum bound: if
`∀ i, 2 ≤ k i`, `ramseySumBound k` is not congruent to `1` modulo `3`, and there exists a color
`i₀` with `4 ≤ k i₀` such that the single-step decremented Ramsey number equals its sum bound
(which is not congruent to `1` modulo `3`) and the two-step decremented Ramsey number is not
congruent to `1` modulo `3`, then `multicolorCliqueRamsey k ≤ ramseySumBound k - 1`. -/
theorem multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i)
    (hP : ¬ ramseySumBound k ≡ 1 [MOD 3])
    (hi₀ : ∃ i₀ : κ, 4 ≤ k i₀ ∧
      multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) =
        ramseySumBound (Function.update k i₀ (k i₀ - 1)) ∧
      ¬ ramseySumBound (Function.update k i₀ (k i₀ - 1)) ≡ 1 [MOD 3] ∧
      ¬ multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 2)) ≡ 1 [MOD 3]) :
    multicolorCliqueRamsey k ≤ ramseySumBound k - 1 := by
  obtain ⟨i₀, hki₀, hRP', hP', hR''⟩ := hi₀
  exact multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three_at hk i₀ hki₀
    (by simpa [Nat.ModEq] using hP) hRP'
    (by simpa [Nat.ModEq] using hP') (by simpa [Nat.ModEq] using hR'')

/-- Strict-inequality corollary of the modulo-three Ramsey upper bound criterion. -/
theorem multicolorCliqueRamsey_lt_ramseySumBound_of_mod_three
    {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ}
    (hk : ∀ i, 2 ≤ k i)
    (hP : ¬ ramseySumBound k ≡ 1 [MOD 3])
    (hi₀ : ∃ i₀ : κ, 4 ≤ k i₀ ∧
      multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)) =
        ramseySumBound (Function.update k i₀ (k i₀ - 1)) ∧
      ¬ ramseySumBound (Function.update k i₀ (k i₀ - 1)) ≡ 1 [MOD 3] ∧
      ¬ multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 2)) ≡ 1 [MOD 3]) :
    multicolorCliqueRamsey k < ramseySumBound k := by
  have hle := multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three hk hP hi₀
  have h2 := two_le_ramseySumBound hk
  omega

end ModThreeCriterion

/-! ### 3. Unconditional Concrete Intended-Domain Non-Vacuity Verification -/

section NonVacuity

private lemma ramseySumBound_three_five : ramseySumBound ![3, 5] = 14 := by
  rw [ramseySumBound_fin_two, show (3 - 1 : ℕ) = 2 by rfl, show (5 - 1 : ℕ) = 4 by rfl,
    cliqueRamsey_two_left (by omega), cliqueRamsey_three_four]

private lemma ramseySumBound_three_six : ramseySumBound ![3, 6] = 20 := by
  rw [ramseySumBound_fin_two, show (3 - 1 : ℕ) = 2 by rfl, show (6 - 1 : ℕ) = 5 by rfl,
    cliqueRamsey_two_left (by omega), cliqueRamsey_three_five]

private lemma multicolorCliqueRamsey_one_three_n {n : ℕ} (hn : 1 ≤ n) :
    multicolorCliqueRamsey ![1, 3, n] = 1 := by
  refine multicolorCliqueRamsey_eq_one_of_exists_eq_one ?_ ⟨0, rfl⟩
  intro i
  fin_cases i <;> simp [hn]

private lemma ramseySumBound_two_three_five : ramseySumBound ![2, 3, 5] = 14 := by
  rw [ramseySumBound_fin_three]
  change multicolorCliqueRamsey ![1, 3, 5] + multicolorCliqueRamsey ![2, 2, 5] +
      multicolorCliqueRamsey ![2, 3, 4] - 1 = 14
  rw [multicolorCliqueRamsey_one_three_n (by omega),
    multicolorCliqueRamsey_fin_three_two_left 2 5, cliqueRamsey_two_left (by omega),
    multicolorCliqueRamsey_fin_three_two_left 3 4, cliqueRamsey_three_four]

private lemma ramseySumBound_two_three_six : ramseySumBound ![2, 3, 6] = 20 := by
  rw [ramseySumBound_fin_three]
  change multicolorCliqueRamsey ![1, 3, 6] + multicolorCliqueRamsey ![2, 2, 6] +
      multicolorCliqueRamsey ![2, 3, 5] - 1 = 20
  rw [multicolorCliqueRamsey_one_three_n (by omega),
    multicolorCliqueRamsey_fin_three_two_left 2 6, cliqueRamsey_two_left (by omega),
    multicolorCliqueRamsey_fin_three_two_left 3 5, cliqueRamsey_three_five]

/-- Unconditional concrete non-vacuity verification showing that all hypotheses of
`multicolorCliqueRamsey_le_ramseySumBound_sub_one_of_mod_three` hold simultaneously on both the
two-color tuple `![3, 6]` and the three-color tuple `![2, 3, 6]`, yielding strict improvements over
`ramseySumBound`. -/
theorem exists_nonvacuous_mod_three_criterion :
    ((∀ i : Fin 3, 2 ≤ ![2, 3, 6] i) ∧
      ¬ ramseySumBound ![2, 3, 6] ≡ 1 [MOD 3] ∧
      (∃ i₀ : Fin 3, 4 ≤ ![2, 3, 6] i₀ ∧
        multicolorCliqueRamsey (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 1)) =
          ramseySumBound (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 1)) ∧
        ¬ ramseySumBound (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 1)) ≡ 1 [MOD 3] ∧
        ¬ multicolorCliqueRamsey
            (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 2)) ≡ 1 [MOD 3]) ∧
      multicolorCliqueRamsey ![2, 3, 6] < ramseySumBound ![2, 3, 6]) ∧
    ((∀ i : Fin 2, 2 ≤ ![3, 6] i) ∧
      ¬ ramseySumBound ![3, 6] ≡ 1 [MOD 3] ∧
      (∃ i₀ : Fin 2, 4 ≤ ![3, 6] i₀ ∧
        multicolorCliqueRamsey (Function.update ![3, 6] i₀ (![3, 6] i₀ - 1)) =
          ramseySumBound (Function.update ![3, 6] i₀ (![3, 6] i₀ - 1)) ∧
        ¬ ramseySumBound (Function.update ![3, 6] i₀ (![3, 6] i₀ - 1)) ≡ 1 [MOD 3] ∧
        ¬ multicolorCliqueRamsey
            (Function.update ![3, 6] i₀ (![3, 6] i₀ - 2)) ≡ 1 [MOD 3]) ∧
      multicolorCliqueRamsey ![3, 6] < ramseySumBound ![3, 6]) := by
  have hk₃ : ∀ i : Fin 3, 2 ≤ ![2, 3, 6] i := fun i ↦ by fin_cases i <;> decide
  have hP₃ : ¬ ramseySumBound ![2, 3, 6] ≡ 1 [MOD 3] := by rw [ramseySumBound_two_three_six]; decide
  have hu₃₁ : Function.update (![2, 3, 6] : Fin 3 → ℕ) 2 (![2, 3, 6] 2 - 1) = ![2, 3, 5] := by
    ext i; fin_cases i <;> rfl
  have hu₃₂ : Function.update (![2, 3, 6] : Fin 3 → ℕ) 2 (![2, 3, 6] 2 - 2) = ![2, 3, 4] := by
    ext i; fin_cases i <;> rfl
  have hi₃ : ∃ i₀ : Fin 3, 4 ≤ ![2, 3, 6] i₀ ∧
      multicolorCliqueRamsey (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 1)) =
        ramseySumBound (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 1)) ∧
      ¬ ramseySumBound (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 1)) ≡ 1 [MOD 3] ∧
      ¬ multicolorCliqueRamsey (Function.update ![2, 3, 6] i₀ (![2, 3, 6] i₀ - 2)) ≡ 1 [MOD 3] :=
    ⟨2, by decide,
      by rw [hu₃₁, multicolorCliqueRamsey_fin_three_two_left, cliqueRamsey_three_five,
          ramseySumBound_two_three_five],
      by rw [hu₃₁, ramseySumBound_two_three_five]; decide,
      by rw [hu₃₂, multicolorCliqueRamsey_fin_three_two_left, cliqueRamsey_three_four]; decide⟩
  have hk₂ : ∀ i : Fin 2, 2 ≤ ![3, 6] i := fun i ↦ by fin_cases i <;> decide
  have hP₂ : ¬ ramseySumBound ![3, 6] ≡ 1 [MOD 3] := by rw [ramseySumBound_three_six]; decide
  have hu₂₁ : Function.update (![3, 6] : Fin 2 → ℕ) 1 (![3, 6] 1 - 1) = ![3, 5] := by
    ext i; fin_cases i <;> rfl
  have hu₂₂ : Function.update (![3, 6] : Fin 2 → ℕ) 1 (![3, 6] 1 - 2) = ![3, 4] := by
    ext i; fin_cases i <;> rfl
  have hi₂ : ∃ i₀ : Fin 2, 4 ≤ ![3, 6] i₀ ∧
      multicolorCliqueRamsey (Function.update ![3, 6] i₀ (![3, 6] i₀ - 1)) =
        ramseySumBound (Function.update ![3, 6] i₀ (![3, 6] i₀ - 1)) ∧
      ¬ ramseySumBound (Function.update ![3, 6] i₀ (![3, 6] i₀ - 1)) ≡ 1 [MOD 3] ∧
      ¬ multicolorCliqueRamsey (Function.update ![3, 6] i₀ (![3, 6] i₀ - 2)) ≡ 1 [MOD 3] :=
    ⟨1, by decide,
      by rw [hu₂₁, multicolorCliqueRamsey_fin_two_vec, cliqueRamsey_three_five,
          ramseySumBound_three_five],
      by rw [hu₂₁, ramseySumBound_three_five]; decide,
      by rw [hu₂₂, multicolorCliqueRamsey_fin_two_vec, cliqueRamsey_three_four]; decide⟩
  exact ⟨⟨hk₃, hP₃, hi₃, multicolorCliqueRamsey_lt_ramseySumBound_of_mod_three hk₃ hP₃ hi₃⟩,
    ⟨hk₂, hP₂, hi₂, multicolorCliqueRamsey_lt_ramseySumBound_of_mod_three hk₂ hP₂ hi₂⟩⟩

/-- Direct application of the modulo-three criterion to the two-color tuple `![3, 6]`, improving
`ramseySumBound ![3, 6] = 20` strictly to `multicolorCliqueRamsey ![3, 6] ≤ 19` under standard
Lean axioms. -/
theorem multicolorCliqueRamsey_three_six_le_nineteen : multicolorCliqueRamsey ![3, 6] ≤ 19 := by
  have hlt := exists_nonvacuous_mod_three_criterion.2.2.2.2
  rw [ramseySumBound_three_six] at hlt; omega

/-- Direct application of the modulo-three criterion to the three-color tuple `![2, 3, 6]`,
improving `ramseySumBound ![2, 3, 6] = 20` strictly to `multicolorCliqueRamsey ![2, 3, 6] ≤ 19`
under standard Lean axioms. -/
theorem multicolorCliqueRamsey_two_three_six_le_nineteen :
    multicolorCliqueRamsey ![2, 3, 6] ≤ 19 := by
  have hlt := exists_nonvacuous_mod_three_criterion.1.2.2.2
  rw [ramseySumBound_two_three_six] at hlt; omega

end NonVacuity

end Papers.arxiv_2603_10851
