module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Chung and Mike Krebs, "Dimensions
   of Mycielskians of cycles", arXiv:2605.27778v1 (2026-05-26), https://arxiv.org/abs/2605.27778v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleWithDiagonals
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Papers.arxiv_2605_27778.Dimension

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The Auxiliary Graph `VecNeg(G)`, Theorem 3.1, and Möbius Ladders

Formalizes the planar unit-rhombus vector-negation lemma, the auxiliary graph `VecNeg(G)` on the
oriented edges (`G.Dart`) of a simple graph `G`, the dimension lower-bound criterion of Section 3,
and the Möbius ladder family `M_k` ($k \ge 3$):

- **Planar 4-cycle rhombus lemma**: in any two-dimensional real inner product space `E`
  (`Module.rank ℝ E = 2`), four points `a, b, c, d` with `a ≠ c`, `b ≠ d`, and cyclic unit
  distances satisfy `b - a = -(d - c)` (`SimpleGraph.sub_eq_neg_sub_of_unit_four_cycle`).
- **Auxiliary graph `VecNeg(G)`**: `SimpleGraph.vecNegGraph`, with decidable adjacency,
  definitional and `@[simp]` characterizations, and vector sign-flip propagation along walks in
  two-dimensional real inner product spaces (`SimpleGraph.vecNegGraph_walk_sub_eq`).
- **Theorem 3.1 (`thm:generalization`)**: for a finite simple graph `G`, `3 ≤ G.unitDim` whenever
  either `(vecNegGraph G)` is nonbipartite or there exist distinct vertices `F, A, B` with
  `G.Adj F A`, `G.Adj F B`, and an even-length walk in `vecNegGraph G` from `⟨(F, A), _⟩` to
  `⟨(F, B), _⟩` (`SimpleGraph.three_le_unitDim_of_vecNegGraph`).
- **Example 3.2 (Möbius ladders)**: `SimpleGraph.mobiusLadder`, its isomorphism with
  `SimpleGraph.cycleWithDiagonals`, the odd closed walk of length `2 * k - 1` in
  `vecNegGraph (mobiusLadder k)`, and the resulting lower bound `3 ≤ (mobiusLadder k).unitDim` for
  every `k ≥ 3` (`SimpleGraph.three_le_unitDim_mobiusLadder`), together with concrete witnesses on
  `M_3` and `M_5`.

## Main declarations

- `SimpleGraph.sub_eq_neg_sub_of_unit_four_cycle`,
  `SimpleGraph.sub_eq_sub_of_unit_four_cycle`
- `SimpleGraph.vecNegGraph`, `SimpleGraph.instDecidableRelVecNegGraphAdj`,
  `SimpleGraph.vecNegGraph_def`, `SimpleGraph.vecNegGraph_adj`,
  `SimpleGraph.vecNegGraph_adj_symm`, `SimpleGraph.vecNegGraph_adj_of_four_cycle`
- `SimpleGraph.vecNegGraph_walk_sub_eq`,
  `SimpleGraph.three_le_unitDim_of_not_isBipartite_vecNegGraph`,
  `SimpleGraph.three_le_unitDim_of_even_walk_vecNegGraph`,
  `SimpleGraph.three_le_unitDim_of_vecNegGraph`
- `SimpleGraph.mobiusLadder`, `SimpleGraph.instDecidableRelMobiusLadderAdj`,
  `SimpleGraph.mobiusLadder_def`, `SimpleGraph.mobiusLadder_adj_inl_inl`,
  `SimpleGraph.mobiusLadder_adj_inr_inr`, `SimpleGraph.mobiusLadder_adj_inl_inr`,
  `SimpleGraph.mobiusLadder_adj_inr_inl`,
  `SimpleGraph.mobiusLadderIsoCycleWithDiagonals`,
  `SimpleGraph.mobiusLadderIsoCycleWithDiagonals_apply`,
  `SimpleGraph.mobiusLadderIsoCycleWithDiagonals_symm_apply`,
  `SimpleGraph.not_isBipartite_vecNegGraph_mobiusLadder`,
  `SimpleGraph.three_le_unitDim_mobiusLadder`,
  `SimpleGraph.three_le_unitDim_cycleWithDiagonals`
- Concrete witnesses: `SimpleGraph.three_le_unitDim_mobiusLadder_three`,
  `SimpleGraph.three_le_unitDim_mobiusLadder_five`

## Source correspondence

- `main.tex` (Section 3, lines 382–452):
  - Auxiliary graph `VecNeg(G)` (line 384): `SimpleGraph.vecNegGraph`.
  - Theorem 3.1 (`\label{thm:generalization}`, lines 386–394):
    `SimpleGraph.three_le_unitDim_of_vecNegGraph`.
  - Example 3.2 (`\label{fig:Mobius}`, lines 409–451): `Papers.arxiv_2605_27778.mobiusLadder`,
    `Papers.arxiv_2605_27778.not_isBipartite_vecNegGraph_mobiusLadder`,
    `Papers.arxiv_2605_27778.three_le_unitDim_mobiusLadder`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27778

open SimpleGraph

/-! ### Planar unit-rhombus parallel opposite sides -/

section PlanarRhombus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`), four points
`a, b, c, d` with `a ≠ c`, `b ≠ d`, and `dist a b = dist b c = dist c d = dist d a = 1` form a
unit rhombus with opposite sides satisfying `b - a = -(d - c)`. -/
theorem sub_eq_neg_sub_of_unit_four_cycle (hdim : Module.rank ℝ E = 2) {a b c d : E}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : Dist.dist a b = 1) (hbc : Dist.dist b c = 1)
    (hcd : Dist.dist c d = 1) (hda : Dist.dist d a = 1) :
    b - a = -(d - c) := by
  have : Fact (Module.finrank ℝ E = 2) := ⟨Module.finrank_eq_of_rank_eq (n := 2) hdim⟩
  have hnorm_sq : ∀ x y : E, Dist.dist x y = 1 → inner ℝ (x - y) (x - y) = (1 : ℝ) := by
    intro x y hxy
    rw [real_inner_self_eq_norm_sq, ← _root_.dist_eq_norm, hxy, one_pow]
  have h1 := hnorm_sq b a (by rwa [_root_.dist_comm])
  have h2 := hnorm_sq b c hbc
  have h3 := hnorm_sq d a hda
  have h4 := hnorm_sq d c (by rwa [_root_.dist_comm])
  have hdiff_sub : ∀ p q r : E,
      inner ℝ (p - q) (p - q) - inner ℝ (p - r) (p - r) =
        inner ℝ (r - q) ((p - q) + (p - r)) := by
    intro p q r
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_comm q p,
      real_inner_comm r p, real_inner_comm q r]
    ring
  have hca_b : inner ℝ (c - a) ((b - a) + (b - c)) = 0 := by
    rw [← hdiff_sub b a c, h1, h2, sub_self]
  have hca_d : inner ℝ (c - a) ((d - a) + (d - c)) = 0 := by
    rw [← hdiff_sub d a c, h3, h4, sub_self]
  have hca_bd : inner ℝ (c - a) (b - d) = 0 := by
    have hvec : ((b - a) + (b - c)) - ((d - a) + (d - c)) = (2 : ℝ) • (b - d) := by
      rw [two_smul]; abel
    have hin : inner ℝ (c - a) ((2 : ℝ) • (b - d)) = 0 := by
      rw [← hvec, inner_sub_right, hca_b, hca_d, sub_zero]
    rw [real_inner_smul_right] at hin
    linarith
  let u : E := (b - a) + (d - c)
  have hca_u : inner ℝ (c - a) u = 0 := by
    have hvec : ((b - a) + (b - c)) + ((d - a) + (d - c)) = (2 : ℝ) • u := by
      dsimp only [u]; rw [two_smul]; abel
    have hin : inner ℝ (c - a) ((2 : ℝ) • u) = 0 := by
      rw [← hvec, inner_add_right, hca_b, hca_d, add_zero]
    rw [real_inner_smul_right] at hin
    linarith
  have hbd_a : inner ℝ (b - d) ((b - a) + (d - a)) = 0 := by
    have heq : inner ℝ (b - d) ((b - a) + (d - a)) =
        inner ℝ (b - a) (b - a) - inner ℝ (d - a) (d - a) := by
      rw [show b - d = (b - a) - (d - a) by abel, inner_sub_left, inner_add_right,
        inner_add_right, real_inner_comm (d - a) (b - a)]
      ring
    rw [heq, h1, h3, sub_self]
  have hbd_c : inner ℝ (b - d) ((b - c) + (d - c)) = 0 := by
    have heq : inner ℝ (b - d) ((b - c) + (d - c)) =
        inner ℝ (b - c) (b - c) - inner ℝ (d - c) (d - c) := by
      rw [show b - d = (b - c) - (d - c) by abel, inner_sub_left, inner_add_right,
        inner_add_right, real_inner_comm (d - c) (b - c)]
      ring
    rw [heq, h2, h4, sub_self]
  have hbd_u : inner ℝ (b - d) u = 0 := by
    have hvec : ((b - a) + (d - a)) + ((b - c) + (d - c)) = (2 : ℝ) • u := by
      dsimp only [u]; rw [two_smul]; abel
    have hin : inner ℝ (b - d) ((2 : ℝ) • u) = 0 := by
      rw [← hvec, inner_add_right, hbd_a, hbd_c, add_zero]
    rw [real_inner_smul_right] at hin
    linarith
  have hmem : u ∈ ℝ ∙ (b - d) :=
    Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbd) hca_u hca_bd
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq] at hbd_u
  have hnorm_pos : 0 < ‖b - d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hbd))
  have ht0 : t = 0 := (mul_eq_zero.mp hbd_u).resolve_right hnorm_pos.ne'
  have hu0 : u = 0 := by rw [← ht, ht0, zero_smul]
  exact eq_neg_of_add_eq_zero_left hu0

/-- Opposite-side parallel identity for a planar unit rhombus: `b - a = c - d`. -/
theorem sub_eq_sub_of_unit_four_cycle (hdim : Module.rank ℝ E = 2) {a b c d : E}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : Dist.dist a b = 1) (hbc : Dist.dist b c = 1)
    (hcd : Dist.dist c d = 1) (hda : Dist.dist d a = 1) :
    b - a = c - d := by
  rw [sub_eq_neg_sub_of_unit_four_cycle hdim hac hbd hab hbc hcd hda, neg_sub]

end PlanarRhombus

/-! ### Auxiliary graph `VecNeg(G)` and Theorem 3.1 -/

section VecNeg

/-- The auxiliary graph `VecNeg(G)` on the oriented edges `G.Dart` of a simple graph `G`:
two darts `e₁ = (A, B)` and `e₂ = (C, D)` are adjacent iff either `e₂ = e₁.symm` (`C = B` and
`D = A`), or `A, B, C, D` are pairwise distinct and `A B C D A` is a closed `4`-walk in `G`. -/
def vecNegGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph G.Dart where
  Adj e₁ e₂ :=
    e₂ = e₁.symm ∨
      (e₁.fst ≠ e₂.fst ∧ e₁.fst ≠ e₂.snd ∧ e₁.snd ≠ e₂.fst ∧ e₁.snd ≠ e₂.snd ∧
        G.Adj e₁.snd e₂.fst ∧ G.Adj e₂.snd e₁.fst)
  symm := ⟨by
    rintro e₁ e₂ (h | ⟨h13, h14, h23, h24, h23adj, h41adj⟩)
    · exact Or.inl (by rw [h, Dart.symm_symm])
    · exact Or.inr ⟨h13.symm, h23.symm, h14.symm, h24.symm, h41adj, h23adj⟩⟩
  loopless := ⟨fun e h ↦ by
    rcases h with h | ⟨h11, _⟩
    · exact e.symm_ne h.symm
    · exact h11 rfl⟩

/-- Decidability of adjacency in `SimpleGraph.vecNegGraph G`. -/
instance instDecidableRelVecNegGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (vecNegGraph G).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)))

/-- Definitional expansion of `SimpleGraph.vecNegGraph`. -/
theorem vecNegGraph_def {V : Type*} (G : SimpleGraph V) :
    vecNegGraph G =
      { Adj := fun e₁ e₂ ↦
          e₂ = e₁.symm ∨
            (e₁.fst ≠ e₂.fst ∧ e₁.fst ≠ e₂.snd ∧ e₁.snd ≠ e₂.fst ∧ e₁.snd ≠ e₂.snd ∧
              G.Adj e₁.snd e₂.fst ∧ G.Adj e₂.snd e₁.fst)
        symm := ⟨by
          rintro e₁ e₂ (h | ⟨h13, h14, h23, h24, h23adj, h41adj⟩)
          · exact Or.inl (by rw [h, Dart.symm_symm])
          · exact Or.inr ⟨h13.symm, h23.symm, h14.symm, h24.symm, h41adj, h23adj⟩⟩
        loopless := ⟨fun e h ↦ by
          rcases h with h | ⟨h11, _⟩
          · exact e.symm_ne h.symm
          · exact h11 rfl⟩ } := rfl

variable {V : Type*} {G : SimpleGraph V}

/-- Adjacency characterization for `SimpleGraph.vecNegGraph G`. -/
@[simp, grind =]
theorem vecNegGraph_adj {e₁ e₂ : G.Dart} :
    (vecNegGraph G).Adj e₁ e₂ ↔
      e₂ = e₁.symm ∨
        (e₁.fst ≠ e₂.fst ∧ e₁.fst ≠ e₂.snd ∧ e₁.snd ≠ e₂.fst ∧ e₁.snd ≠ e₂.snd ∧
          G.Adj e₁.snd e₂.fst ∧ G.Adj e₂.snd e₁.fst) := Iff.rfl

/-- Every dart `e : G.Dart` is adjacent in `vecNegGraph G` to its reversal `e.symm`. -/
theorem vecNegGraph_adj_symm (e : G.Dart) : (vecNegGraph G).Adj e e.symm :=
  Or.inl rfl

/-- Constructing an adjacency in `vecNegGraph G` from a `4`-cycle of distinct vertices. -/
theorem vecNegGraph_adj_of_four_cycle {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (had : a ≠ d) (hbc_ne : b ≠ c) (hbd : b ≠ d) :
    (vecNegGraph G).Adj ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ :=
  Or.inr ⟨hac, had, hbc_ne, hbd, hbc, hda⟩

/-- Transporting edge vectors along any walk in `vecNegGraph G` flips sign by `(-1) ^ w.length` in
any two-dimensional real inner product space `E`. -/
theorem vecNegGraph_walk_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.rank ℝ E = 2) (U : G.UnitDistEmbedding E) {e₁ e₂ : G.Dart}
    (w : (vecNegGraph G).Walk e₁ e₂) :
    U.p e₂.snd - U.p e₂.fst = (-1 : ℝ) ^ w.length • (U.p e₁.snd - U.p e₁.fst) := by
  induction w with
  | nil => simp
  | @cons x y z hxy _ ih =>
    have hstep : U.p y.snd - U.p y.fst = -(U.p x.snd - U.p x.fst) := by
      rcases vecNegGraph_adj.mp hxy with rfl | ⟨h13, h14, h23, h24, hbc, hda⟩
      · simp [Dart.symm]
      · have hdist1 : Dist.dist (U.p x.fst) (U.p x.snd) = 1 := U.unit_dist x.adj
        have hdist2 : Dist.dist (U.p x.snd) (U.p y.fst) = 1 := U.unit_dist hbc
        have hdist3 : Dist.dist (U.p y.fst) (U.p y.snd) = 1 := U.unit_dist y.adj
        have hdist4 : Dist.dist (U.p y.snd) (U.p x.fst) = 1 := U.unit_dist hda
        have hrhom := sub_eq_neg_sub_of_unit_four_cycle hdim
          (U.p.injective.ne h13) (U.p.injective.ne h24) hdist1 hdist2 hdist3 hdist4
        have hneg := congrArg Neg.neg hrhom
        rw [neg_neg] at hneg
        exact hneg.symm
    rw [ih, hstep, Walk.length_cons, pow_succ', mul_smul, neg_one_smul, smul_neg]

private lemma rank_euclideanSpace_fin_two :
    Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]
  rfl

/-- If `vecNegGraph G` is nonbipartite for a finite simple graph `G`, then `3 ≤ unitDim G`. -/
theorem three_le_unitDim_of_not_isBipartite_vecNegGraph [Finite V]
    (hnb : ¬ (vecNegGraph G).IsBipartite) :
    3 ≤ unitDim G := by
  rw [three_le_unitDim_iff_not_isUnitDistRealizable_plane]
  rintro ⟨U⟩
  have hnot_even : ¬ ∀ e : G.Dart, ∀ w : (vecNegGraph G).Walk e e, Even w.length := by
    intro heven
    exact hnb (isBipartite_iff_forall_walk_even_length.mpr heven)
  push Not at hnot_even
  obtain ⟨e, w, hodd⟩ := hnot_even
  have heq := vecNegGraph_walk_sub_eq rank_euclideanSpace_fin_two U w
  rw [hodd.neg_one_pow, neg_one_smul] at heq
  have hsub0 : U.p e.snd - U.p e.fst = 0 := by
    have h2 : (2 : ℝ) • (U.p e.snd - U.p e.fst) = 0 := by
      calc
        (2 : ℝ) • (U.p e.snd - U.p e.fst) =
            (U.p e.snd - U.p e.fst) + (U.p e.snd - U.p e.fst) := two_smul ℝ _
        _ = (U.p e.snd - U.p e.fst) - -(U.p e.snd - U.p e.fst) := by abel
        _ = 0 := by rw [← heq, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  exact e.snd_ne_fst (U.p.injective (sub_eq_zero.mp hsub0))

/-- If there exist distinct vertices `F, A, B` in a finite simple graph `G` with `A, B` adjacent
to `F` and an even-length walk in `vecNegGraph G` from `(F, A)` to `(F, B)`, then
`3 ≤ unitDim G`. -/
theorem three_le_unitDim_of_even_walk_vecNegGraph [Finite V] {F A B : V}
    (hFA : G.Adj F A) (hFB : G.Adj F B) (hAB : A ≠ B)
    (w : (vecNegGraph G).Walk ⟨(F, A), hFA⟩ ⟨(F, B), hFB⟩) (heven : Even w.length) :
    3 ≤ unitDim G := by
  rw [three_le_unitDim_iff_not_isUnitDistRealizable_plane]
  rintro ⟨U⟩
  have heq : U.p B - U.p F = U.p A - U.p F := by
    simpa [heven.neg_one_pow] using vecNegGraph_walk_sub_eq rank_euclideanSpace_fin_two U w
  exact hAB (U.p.injective (sub_left_inj.mp heq)).symm

/-- For a finite simple graph `G`, `3 ≤ unitDim G` whenever either `vecNegGraph G` is
nonbipartite or there exist distinct vertices `F, A, B` with `G.Adj F A`, `G.Adj F B`, and an
even-length walk in `vecNegGraph G` from `(F, A)` to `(F, B)`. -/
theorem three_le_unitDim_of_vecNegGraph [Finite V]
    (h : ¬ (vecNegGraph G).IsBipartite ∨
      ∃ (F A B : V) (hFA : G.Adj F A) (hFB : G.Adj F B),
        F ≠ A ∧ F ≠ B ∧ A ≠ B ∧
          ∃ w : (vecNegGraph G).Walk ⟨(F, A), hFA⟩ ⟨(F, B), hFB⟩, Even w.length) :
    3 ≤ unitDim G := by
  rcases h with hnb | ⟨F, A, B, hFA, hFB, _, _, hAB, w, heven⟩
  · exact three_le_unitDim_of_not_isBipartite_vecNegGraph hnb
  · exact three_le_unitDim_of_even_walk_vecNegGraph hFA hFB hAB w heven

end VecNeg

/-! ### Example 3.2: Möbius ladders `M_k` ($k \ge 3$) -/

section MobiusLadder

/-- The Möbius ladder graph `M_k` on `2 * k` vertices `A_0, ..., A_{k-1}` (`Sum.inl j`) and
`B_0, ..., B_{k-1}` (`Sum.inr j`), with rungs `A_j ~ B_j`, path edges `A_j ~ A_{j+1}` and
`B_j ~ B_{j+1}` for `j + 1 < k`, and twisted edges `A_0 ~ B_{k-1}` and `A_{k-1} ~ B_0`. -/
def mobiusLadder (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj
    | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inl i, Sum.inr j =>
        i = j ∨ (i.val = 0 ∧ j.val + 1 = k) ∨ (i.val + 1 = k ∧ j.val = 0)
    | Sum.inr i, Sum.inl j =>
        j = i ∨ (j.val = 0 ∧ i.val + 1 = k) ∨ (j.val + 1 = k ∧ i.val = 0)
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases v with i | i
    · rcases h with h | h <;> omega
    · rcases h with h | h <;> omega⟩

/-- Decidability of adjacency in `SimpleGraph.mobiusLadder k`. -/
instance instDecidableRelMobiusLadderAdj (k : ℕ) : DecidableRel (mobiusLadder k).Adj
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable (_ ∨ _))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable (_ ∨ _))
  | Sum.inl _, Sum.inr _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _) ∨ (_ ∧ _)))
  | Sum.inr _, Sum.inl _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _) ∨ (_ ∧ _)))

/-- Definitional expansion of `SimpleGraph.mobiusLadder`. -/
theorem mobiusLadder_def (k : ℕ) :
    mobiusLadder k =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
          | Sum.inr i, Sum.inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
          | Sum.inl i, Sum.inr j =>
              i = j ∨ (i.val = 0 ∧ j.val + 1 = k) ∨ (i.val + 1 = k ∧ j.val = 0)
          | Sum.inr i, Sum.inl j =>
              j = i ∨ (j.val = 0 ∧ i.val + 1 = k) ∨ (j.val + 1 = k ∧ i.val = 0)
        symm := ⟨by
          rintro (i | i) (j | j) h
          · exact h.symm
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨fun v h ↦ by
          rcases v with i | i
          · rcases h with h | h <;> omega
          · rcases h with h | h <;> omega⟩ } := rfl

/-- Adjacency between two upper vertices `Sum.inl i` and `Sum.inl j` in `mobiusLadder k`. -/
@[simp, grind =]
theorem mobiusLadder_adj_inl_inl {k : ℕ} (i j : Fin k) :
    (mobiusLadder k).Adj (Sum.inl i) (Sum.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

/-- Adjacency between two lower vertices `Sum.inr i` and `Sum.inr j` in `mobiusLadder k`. -/
@[simp, grind =]
theorem mobiusLadder_adj_inr_inr {k : ℕ} (i j : Fin k) :
    (mobiusLadder k).Adj (Sum.inr i) (Sum.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

/-- Adjacency between an upper vertex `Sum.inl i` and a lower vertex `Sum.inr j` in
`mobiusLadder k`. -/
@[simp, grind =]
theorem mobiusLadder_adj_inl_inr {k : ℕ} (i j : Fin k) :
    (mobiusLadder k).Adj (Sum.inl i) (Sum.inr j) ↔
      i = j ∨ (i.val = 0 ∧ j.val + 1 = k) ∨ (i.val + 1 = k ∧ j.val = 0) :=
  Iff.rfl

/-- Adjacency between a lower vertex `Sum.inr i` and an upper vertex `Sum.inl j` in
`mobiusLadder k`. -/
@[simp, grind =]
theorem mobiusLadder_adj_inr_inl {k : ℕ} (i j : Fin k) :
    (mobiusLadder k).Adj (Sum.inr i) (Sum.inl j) ↔
      j = i ∨ (j.val = 0 ∧ i.val + 1 = k) ∨ (j.val + 1 = k ∧ i.val = 0) :=
  Iff.rfl

/-- Graph isomorphism between `mobiusLadder k` and `cycleWithDiagonals k` for every `k ≥ 2`. -/
def mobiusLadderIsoCycleWithDiagonals {k : ℕ} (hk : 2 ≤ k) :
    mobiusLadder k ≃g cycleWithDiagonals k where
  toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨k + j.val, by omega⟩)
  invFun v := if hv : v.val < k then Sum.inl ⟨v.val, hv⟩ else Sum.inr ⟨v.val - k, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.isLt]
    · simp [show ¬ k + j.val < k by omega]
  right_inv v := by
    by_cases hv : v.val < k
    · simp [hv]
    · simp [hv, Nat.add_sub_cancel' (not_lt.mp hv)]
  map_rel_iff' {x y} := by
    rw [cycleWithDiagonals_adj hk]
    have hsub_le : ∀ (a b : ℕ) (ha : a < 2 * k) (hb : b < 2 * k),
        a ≤ b → ((⟨b, hb⟩ : Fin (2 * k)) - ⟨a, ha⟩).val = b - a :=
      fun _ _ _ _ hab ↦ Fin.sub_val_of_le (Fin.mk_le_mk.mpr hab)
    have hsub_lt : ∀ (a b : ℕ) (ha : a < 2 * k) (hb : b < 2 * k),
        a < b → ((⟨a, ha⟩ : Fin (2 * k)) - ⟨b, hb⟩).val = 2 * k + a - b := by
      intro a b ha hb hab
      exact Fin.coe_sub_iff_lt.mpr (Fin.mk_lt_mk.mpr hab)
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        mobiusLadder_adj_inl_inl, mobiusLadder_adj_inr_inr,
        mobiusLadder_adj_inl_inr, mobiusLadder_adj_inr_inl]
    · have hi : i.val < k := i.isLt
      have hj : j.val < k := j.isLt
      rcases lt_trichotomy i.val j.val with hij | heq | hji
      · rw [hsub_lt _ _ _ _ hij, hsub_le _ _ _ _ hij.le]
        omega
      · rw [hsub_le _ _ _ _ heq.le, hsub_le _ _ _ _ heq.symm.le, heq]
        omega
      · rw [hsub_le _ _ _ _ hji.le, hsub_lt _ _ _ _ hji]
        omega
    · have hi : i.val < k := i.isLt
      have hj : j.val < k := j.isLt
      have hlt : i.val < k + j.val := by omega
      rw [hsub_lt _ _ _ _ hlt, hsub_le _ _ _ _ hlt.le]
      simp only [Fin.ext_iff]
      omega
    · have hi : i.val < k := i.isLt
      have hj : j.val < k := j.isLt
      have hlt : j.val < k + i.val := by omega
      rw [hsub_le _ _ _ _ hlt.le, hsub_lt _ _ _ _ hlt]
      simp only [Fin.ext_iff]
      omega
    · have hi : i.val < k := i.isLt
      have hj : j.val < k := j.isLt
      rcases lt_trichotomy i.val j.val with hij | heq | hji
      · have hlt : k + i.val < k + j.val := by omega
        rw [hsub_lt _ _ _ _ hlt, hsub_le _ _ _ _ hlt.le]
        omega
      · have heqk : k + i.val = k + j.val := congrArg (k + ·) heq
        rw [hsub_le _ _ _ _ heqk.le, hsub_le _ _ _ _ heqk.symm.le, heqk]
        omega
      · have hlt : k + j.val < k + i.val := by omega
        rw [hsub_le _ _ _ _ hlt.le, hsub_lt _ _ _ _ hlt]
        omega

/-- Evaluation formula for `SimpleGraph.mobiusLadderIsoCycleWithDiagonals`. -/
@[simp]
theorem mobiusLadderIsoCycleWithDiagonals_apply {k : ℕ} (hk : 2 ≤ k) (x : Fin k ⊕ Fin k) :
    mobiusLadderIsoCycleWithDiagonals hk x =
      Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨k + j.val, by omega⟩) x := rfl

/-- Inverse evaluation formula for `SimpleGraph.mobiusLadderIsoCycleWithDiagonals`. -/
@[simp]
theorem mobiusLadderIsoCycleWithDiagonals_symm_apply {k : ℕ} (hk : 2 ≤ k) (v : Fin (2 * k)) :
    (mobiusLadderIsoCycleWithDiagonals hk).symm v =
      if hv : v.val < k then Sum.inl ⟨v.val, hv⟩ else Sum.inr ⟨v.val - k, by omega⟩ := rfl

private def mobiusRungDart (k : ℕ) (j : Fin k) : (mobiusLadder k).Dart :=
  ⟨(Sum.inl j, Sum.inr j), (mobiusLadder_adj_inl_inr j j).mpr (Or.inl rfl)⟩

private def mobiusDoubleStep (k m : ℕ) (hm : m + 1 < k) :
    (vecNegGraph (mobiusLadder k)).Walk (mobiusRungDart k ⟨m, by omega⟩)
      (mobiusRungDart k ⟨m + 1, hm⟩) :=
  let prev := mobiusRungDart k ⟨m, by omega⟩
  let cur := mobiusRungDart k ⟨m + 1, hm⟩
  let hadj1 : (vecNegGraph (mobiusLadder k)).Adj prev cur.symm :=
    vecNegGraph_adj_of_four_cycle
      prev.adj
      ((mobiusLadder_adj_inr_inr ⟨m, by omega⟩ ⟨m + 1, hm⟩).mpr (Or.inl rfl))
      cur.symm.adj
      ((mobiusLadder_adj_inl_inl ⟨m + 1, hm⟩ ⟨m, by omega⟩).mpr (Or.inr rfl))
      (by dsimp [prev, cur, mobiusRungDart]; simp)
      (by
        dsimp [prev, cur, mobiusRungDart]
        intro h
        injection h with h'
        exact absurd (congrArg Fin.val h') (by dsimp; omega))
      (by
        dsimp [prev, cur, mobiusRungDart]
        intro h
        injection h with h'
        exact absurd (congrArg Fin.val h') (by dsimp; omega))
      (by dsimp [prev, cur, mobiusRungDart]; simp)
  let hadj2 : (vecNegGraph (mobiusLadder k)).Adj cur.symm cur :=
    vecNegGraph_adj_symm cur.symm
  Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)

private lemma length_mobiusDoubleStep (k m : ℕ) (hm : m + 1 < k) :
    (mobiusDoubleStep k m hm).length = 2 := rfl

private def mobiusStepWalk {k : ℕ} (hk : 3 ≤ k) :
    ∀ (m : ℕ) (hm : m < k),
      (vecNegGraph (mobiusLadder k)).Walk (mobiusRungDart k ⟨0, by omega⟩)
        (mobiusRungDart k ⟨m, hm⟩)
  | 0, _ => Walk.nil
  | m + 1, hm => (mobiusStepWalk hk m (by omega)).append (mobiusDoubleStep k m hm)

private lemma length_mobiusStepWalk {k : ℕ} (hk : 3 ≤ k) :
    ∀ (m : ℕ) (hm : m < k), (mobiusStepWalk hk m hm).length = 2 * m
  | 0, _ => rfl
  | m + 1, hm => by
      rw [mobiusStepWalk, Walk.length_append, length_mobiusDoubleStep,
        length_mobiusStepWalk hk m (by omega)]
      omega

/-- For every integer `k ≥ 3`, `vecNegGraph (mobiusLadder k)` contains a closed walk of odd
length `2 * k - 1`, hence is not bipartite. -/
theorem not_isBipartite_vecNegGraph_mobiusLadder {k : ℕ} (hk : 3 ≤ k) :
    ¬ (vecNegGraph (mobiusLadder k)).IsBipartite := by
  intro hbip
  let last := mobiusRungDart k ⟨k - 1, by omega⟩
  let first := mobiusRungDart k ⟨0, by omega⟩
  have hadj_close : (vecNegGraph (mobiusLadder k)).Adj last first :=
    vecNegGraph_adj_of_four_cycle
      last.adj
      ((mobiusLadder_adj_inr_inl ⟨k - 1, by omega⟩ ⟨0, by omega⟩).mpr
        (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))
      first.adj
      ((mobiusLadder_adj_inr_inl ⟨0, by omega⟩ ⟨k - 1, by omega⟩).mpr
        (Or.inr (Or.inr ⟨by dsimp; omega, rfl⟩)))
      (by
        dsimp [last, first, mobiusRungDart]
        intro h
        injection h with h'
        exact absurd (congrArg Fin.val h') (by dsimp; omega))
      (by dsimp [last, first, mobiusRungDart]; simp)
      (by dsimp [last, first, mobiusRungDart]; simp)
      (by
        dsimp [last, first, mobiusRungDart]
        intro h
        injection h with h'
        exact absurd (congrArg Fin.val h') (by dsimp; omega))
  let loop : (vecNegGraph (mobiusLadder k)).Walk first first :=
    (mobiusStepWalk hk (k - 1) (by omega)).append (Walk.cons hadj_close Walk.nil)
  have hlen : loop.length = 2 * (k - 1) + 1 := by
    simp only [loop, Walk.length_append, Walk.length_cons, Walk.length_nil,
      length_mobiusStepWalk hk (k - 1) (by omega)]
  have hodd : Odd loop.length := by
    rw [hlen]
    exact ⟨k - 1, rfl⟩
  have heven : Even loop.length := isBipartite_iff_forall_walk_even_length.mp hbip first loop
  exact Nat.not_odd_iff_even.mpr heven hodd

/-- For every integer `k ≥ 3`, the Möbius ladder `mobiusLadder k` has unit-distance dimension at
least `3`. -/
theorem three_le_unitDim_mobiusLadder {k : ℕ} (hk : 3 ≤ k) :
    3 ≤ unitDim (mobiusLadder k) :=
  three_le_unitDim_of_not_isBipartite_vecNegGraph
    (not_isBipartite_vecNegGraph_mobiusLadder hk)

/-- Unit-distance dimension lower bound `3 ≤ unitDim (cycleWithDiagonals k)` for `k ≥ 3`. -/
theorem three_le_unitDim_cycleWithDiagonals {k : ℕ} (hk : 3 ≤ k) :
    3 ≤ unitDim (cycleWithDiagonals k) := by
  rw [← Iso.unitDim_eq (mobiusLadderIsoCycleWithDiagonals (by omega : 2 ≤ k))]
  exact three_le_unitDim_mobiusLadder hk

/-! ### Concrete Example 3.2 witnesses -/

/-- Concrete Möbius ladder witness: `3 ≤ unitDim (mobiusLadder 3)` (where `M_3 ≅ K_{3, 3}`). -/
theorem three_le_unitDim_mobiusLadder_three : 3 ≤ unitDim (mobiusLadder 3) :=
  three_le_unitDim_mobiusLadder (by decide)

/-- Concrete Möbius ladder witness: `3 ≤ unitDim (mobiusLadder 5)`. -/
theorem three_le_unitDim_mobiusLadder_five : 3 ≤ unitDim (mobiusLadder 5) :=
  three_le_unitDim_mobiusLadder (by decide)

end MobiusLadder

end Papers.arxiv_2605_27778
