module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Guillaume and Tyriana Williams, "A
   Structural Approach to Burning Number", arXiv:2606.04178 (v3), https://arxiv.org/abs/2606.04178.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BurningBounds
public import PaperLib.Combinatorics.SimpleGraph.BurningSequence

import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Graph Burning, Threshold Graphs, and Threshold-Covered Graphs

Formalizes the Section 1–2 definitions, motivating examples, constructive threshold-graph
operations, and `{K₂ + 2K₁, P₄, C₄}`-free (threshold-covered) graph foundation from Jean
Guillaume and Tyriana Williams, *A Structural Approach to Burning Number* (`arXiv:2606.04178v3`),
building on `PaperLib.Combinatorics.SimpleGraph.BurningBounds` and
`PaperLib.Combinatorics.SimpleGraph.BurningSequence` (which already provide exact path and
cycle burning numbers, radius/diameter bounds, the Tree Reduction Theorem, round-by-round burning
sequences `IsRoundBurningSeq`, `IsWellBurnable`, `BurningNumberConjecture`, Hamiltonian
well-burnability, and threshold-to-split bridges).

## Main declarations

- **Strict unburned-choice burning sequences**:
  `Papers.arxiv_2606_04178.IsStrictBurningSeq`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_def`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_iff`,
  `Papers.arxiv_2606_04178.IsStrictBurningSeq.isBurningSeq`,
  `Papers.arxiv_2606_04178.IsStrictBurningSeq.injective`,
  `Papers.arxiv_2606_04178.exists_isStrictBurningSeq_burningNumber`,
  `Papers.arxiv_2606_04178.burningNumber_eq_sInf_isStrictBurningSeq`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_iff_isRoundBurningSeq`.
- **Spider graph benchmark**: `Papers.arxiv_2606_04178.spiderSixGraph`,
  `Papers.arxiv_2606_04178.spiderSixGraph_def`,
  `Papers.arxiv_2606_04178.spiderSixGraph_adj`,
  `Papers.arxiv_2606_04178.connected_spiderSixGraph`,
  `Papers.arxiv_2606_04178.isBurningSeq_spiderSixGraph_three`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_spiderSixGraph_three`,
  `Papers.arxiv_2606_04178.isBurningSeq_spiderSixGraph_two`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_spiderSixGraph_two`,
  `Papers.arxiv_2606_04178.burningNumber_spiderSixGraph`,
  `Papers.arxiv_2606_04178.isWellBurnable_spiderSixGraph`.
- **Section 2 recalls (paths, cycles, metric bounds, tree reduction, conjecture, graph classes)**:
  `Papers.arxiv_2606_04178.pathGraph_burningNumber_eq`,
  `Papers.arxiv_2606_04178.cycleGraph_burningNumber_eq`,
  `Papers.arxiv_2606_04178.connected_burningNumber_bounds`,
  `Papers.arxiv_2606_04178.tree_reduction_exists_spanningTree`,
  `Papers.arxiv_2606_04178.tree_reduction_isLeast`,
  `Papers.arxiv_2606_04178.BurningNumberConjecture`,
  `Papers.arxiv_2606_04178.burningNumberConjecture_reduces_to_trees`,
  `Papers.arxiv_2606_04178.burningNumber_le_pathGraph_of_conjecture`,
  `Papers.arxiv_2606_04178.isWellBurnable_of_isHamiltonian`,
  `Papers.arxiv_2606_04178.isWellBurnable_of_walk_isHamiltonian`,
  `Papers.arxiv_2606_04178.isWellBurnable_of_exists_walk_isHamiltonian`,
  `Papers.arxiv_2606_04178.pathGraph_three_hamiltonian_walk_and_not_isHamiltonian`,
  `Papers.arxiv_2606_04178.isThresholdGraph_iff_forbidden_subgraphs`,
  `Papers.arxiv_2606_04178.isSplit_iff_forbidden_subgraphs`.
- **Constructive threshold-graph steps**: `Papers.arxiv_2606_04178.IsThresholdGraph.coneGraph`,
  `Papers.arxiv_2606_04178.IsThresholdGraph.exists_isUniversal_or_isIsolated`
  (with `SimpleGraph.IsThresholdGraph.sum_bot` reused from
  `PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition`).
- **Threshold-covered (`{K₂ + 2K₁, C₄, P₄}`-free) graphs**:
  `Papers.arxiv_2606_04178.k2PlusTwoK1Graph`,
  `Papers.arxiv_2606_04178.k2PlusTwoK1Graph_def`,
  `Papers.arxiv_2606_04178.k2PlusTwoK1Graph_adj`,
  `Papers.arxiv_2606_04178.IsThresholdCovered`,
  `Papers.arxiv_2606_04178.isThresholdCovered_def`,
  `Papers.arxiv_2606_04178.isThresholdCovered_iff`,
  `Papers.arxiv_2606_04178.Embedding.isThresholdCovered`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.induce`,
  `Papers.arxiv_2606_04178.Iso.isThresholdCovered_iff`,
  `Papers.arxiv_2606_04178.isThresholdCovered_bot`,
  `Papers.arxiv_2606_04178.isThresholdCovered_top`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.coneGraph`,
  `Papers.arxiv_2606_04178.isThresholdCovered_twoK2Graph`,
  `Papers.arxiv_2606_04178.twoK2Graph_isThresholdCovered_and_not_isSplit`,
  `Papers.arxiv_2606_04178.not_isThresholdCovered_k2PlusTwoK1Graph`,
  `Papers.arxiv_2606_04178.not_isThresholdCovered_cycleGraph_four`,
  `Papers.arxiv_2606_04178.not_isThresholdCovered_pathGraph_four`.

## Source correspondence

- Section 1 (`arXiv:2606.04178v3`, line 65): `Papers.arxiv_2606_04178.IsStrictBurningSeq`,
  `Papers.arxiv_2606_04178.exists_isStrictBurningSeq_burningNumber`,
  `Papers.arxiv_2606_04178.burningNumber_eq_sInf_isStrictBurningSeq`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_iff_isRoundBurningSeq`.
- Section 1 (`\label{Spider}`, `arXiv:2606.04178v3`):
  `Papers.arxiv_2606_04178.spiderSixGraph`,
  `Papers.arxiv_2606_04178.isBurningSeq_spiderSixGraph_three`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_spiderSixGraph_three`,
  `Papers.arxiv_2606_04178.isBurningSeq_spiderSixGraph_two`,
  `Papers.arxiv_2606_04178.isStrictBurningSeq_spiderSixGraph_two`,
  `Papers.arxiv_2606_04178.burningNumber_spiderSixGraph`.
- Section 2 (`\label{Pathresult}`,
  well-burnable & Hamiltonian path/cycle, forbidden subgraphs, `arXiv:2606.04178v3`):
  `Papers.arxiv_2606_04178.pathGraph_burningNumber_eq`,
  `Papers.arxiv_2606_04178.cycleGraph_burningNumber_eq`,
  `Papers.arxiv_2606_04178.connected_burningNumber_bounds`,
  `Papers.arxiv_2606_04178.tree_reduction_exists_spanningTree`,
  `Papers.arxiv_2606_04178.tree_reduction_isLeast`,
  `Papers.arxiv_2606_04178.BurningNumberConjecture`,
  `Papers.arxiv_2606_04178.burningNumberConjecture_reduces_to_trees`,
  `Papers.arxiv_2606_04178.burningNumber_le_pathGraph_of_conjecture`,
  `Papers.arxiv_2606_04178.isWellBurnable_of_isHamiltonian`,
  `Papers.arxiv_2606_04178.isWellBurnable_of_walk_isHamiltonian`,
  `Papers.arxiv_2606_04178.isWellBurnable_of_exists_walk_isHamiltonian`,
  `Papers.arxiv_2606_04178.pathGraph_three_hamiltonian_walk_and_not_isHamiltonian`,
  `Papers.arxiv_2606_04178.isThresholdGraph_iff_forbidden_subgraphs`,
  `Papers.arxiv_2606_04178.isSplit_iff_forbidden_subgraphs`.
- Section 2 (`\label{Threshold}`, threshold graph constructive characterization,
  `arXiv:2606.04178v3`): `SimpleGraph.IsThresholdGraph.sum_bot` (`ThresholdDecomposition`),
  `Papers.arxiv_2606_04178.IsThresholdGraph.coneGraph`,
  `Papers.arxiv_2606_04178.IsThresholdGraph.exists_isUniversal_or_isIsolated`.
- Section 2 (`\label{Jean}` and threshold-covered graphs, `arXiv:2606.04178v3`):
  `Papers.arxiv_2606_04178.k2PlusTwoK1Graph`, `Papers.arxiv_2606_04178.IsThresholdCovered`,
  `Papers.arxiv_2606_04178.IsThresholdCovered.coneGraph`,
  `Papers.arxiv_2606_04178.twoK2Graph_isThresholdCovered_and_not_isSplit`. (Note that Figure 4
  depicts four vertices with one edge, i.e., $K_2 + 2K_1$, while its sublabel text writes
  $K_2 + K_1$.)

## Formalization Notes

See `README.md#formalization-notes` (the sequential construction remark from $2K_2$ and the
split/non-split characterization of threshold-covered graphs in Section 2 are formalized in
`Papers.arxiv_2606_04178.ThresholdCovered`).
-/

@[expose] public section

namespace Papers.arxiv_2606_04178

open SimpleGraph

/-! ### Strict Unburned-Choice Burning Sequences -/

section StrictBurning

variable {V : Type*} [Fintype V]

/-- A burning sequence `x : Fin m → V` is strict when it burns `G` in `m` rounds and each new
fire source `x k` is unburned before round `k`, lying strictly outside every closed ball
`G.closedBallFinset (x j) (k - 1 - j)` from earlier rounds `j < k`. -/
def IsStrictBurningSeq (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) : Prop :=
  G.IsBurningSeq m x ∧
    ∀ j k : Fin m, j < k → ((k.val - 1 - j.val : ℕ) : ℕ∞) < G.edist (x j) (x k)

/-- Definitional expansion of `Papers.arxiv_2606_04178.IsStrictBurningSeq`. -/
lemma isStrictBurningSeq_def (G : SimpleGraph V) (m : ℕ) (x : Fin m → V) :
    IsStrictBurningSeq G m x =
      (G.IsBurningSeq m x ∧
        ∀ j k : Fin m, j < k → ((k.val - 1 - j.val : ℕ) : ℕ∞) < G.edist (x j) (x k)) := rfl

/-- Logical characterization of `Papers.arxiv_2606_04178.IsStrictBurningSeq`. -/
@[grind =]
theorem isStrictBurningSeq_iff {G : SimpleGraph V} {m : ℕ} {x : Fin m → V} :
    IsStrictBurningSeq G m x ↔
      G.IsBurningSeq m x ∧
        ∀ j k : Fin m, j < k → ((k.val - 1 - j.val : ℕ) : ℕ∞) < G.edist (x j) (x k) := Iff.rfl

/-- Every strict burning sequence is in particular a burning sequence. -/
theorem IsStrictBurningSeq.isBurningSeq {G : SimpleGraph V} {m : ℕ} {x : Fin m → V}
    (hx : IsStrictBurningSeq G m x) : G.IsBurningSeq m x := hx.1

/-- Choosing only unburned fire sources forces the burning sequence `x` to be injective. -/
theorem IsStrictBurningSeq.injective {G : SimpleGraph V} {m : ℕ} {x : Fin m → V}
    (hx : IsStrictBurningSeq G m x) : Function.Injective x := by
  intro j k heq
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hpos := hx.2 j k hlt
    rw [heq, edist_self] at hpos
    exact False.elim (not_lt_of_ge (Nat.cast_nonneg _) hpos)
  · rfl
  · have hpos := hx.2 k j hgt
    rw [heq, edist_self] at hpos
    exact False.elim (not_lt_of_ge (Nat.cast_nonneg _) hpos)

/-- Equivalence of optimal length: every finite simple graph `G` admits an optimal burning sequence
of length `G.burningNumber` in which each round selects a previously unburned vertex. -/
theorem exists_isStrictBurningSeq_burningNumber (G : SimpleGraph V) :
    ∃ x : Fin G.burningNumber → V, IsStrictBurningSeq G G.burningNumber x := by
  let m := G.burningNumber
  suffices h : ∀ r ≤ m, ∃ x : Fin m → V,
      G.IsBurningSeq m x ∧
        ∀ j k : Fin m, j < k → k.val < r →
          ((k.val - 1 - j.val : ℕ) : ℕ∞) < G.edist (x j) (x k) by
    obtain ⟨x, hx1, hx2⟩ := h m le_rfl
    exact ⟨x, hx1, fun j k hjk ↦ hx2 j k hjk k.isLt⟩
  intro r hr
  induction r with
  | zero =>
    obtain ⟨x, hx⟩ := G.exists_isBurningSeq_burningNumber
    exact ⟨x, hx, fun _ _ _ h0 ↦ absurd h0 (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨x, hx_burn, hx_strict⟩ := ih (Nat.le_of_succ_le hr)
    let k₀ : Fin m := ⟨r, hr⟩
    by_cases hok : ∀ j : Fin m, j < k₀ →
        ((k₀.val - 1 - j.val : ℕ) : ℕ∞) < G.edist (x j) (x k₀)
    · refine ⟨x, hx_burn, fun j k hjk hkr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkr with hlt | heq
      · exact hx_strict j k hjk hlt
      · have hkeq : k = k₀ := Fin.ext heq
        subst hkeq
        exact hok j hjk
    · push Not at hok
      obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := hok
      have hex_unburned : ∃ v : V, ∀ j : Fin m, j < k₀ →
          ((k₀.val - 1 - j.val : ℕ) : ℕ∞) < G.edist (x j) v := by
        by_contra! hcov
        let xPre : Fin r → V := fun j ↦ x ⟨j.val, by omega⟩
        have hPre_burn : G.IsBurningSeq r xPre := by
          rw [isBurningSeq_iff]
          intro v
          obtain ⟨j, hj_lt, hj_le⟩ := hcov v
          refine ⟨⟨j.val, hj_lt⟩, ?_⟩
          simpa [xPre, k₀] using hj_le
        have hle_r : G.burningNumber ≤ r := burningNumber_le_of_isBurningSeq hPre_burn
        change m ≤ r at hle_r
        omega
      obtain ⟨v, hv⟩ := hex_unburned
      let x' : Fin m → V := fun i ↦ if i = k₀ then v else x i
      refine ⟨x', ?_, ?_⟩
      · rw [isBurningSeq_iff]
        intro y
        obtain ⟨i, hi⟩ := isBurningSeq_iff.mp hx_burn y
        by_cases hik : i = k₀
        · subst hik
          refine ⟨j₀, ?_⟩
          have hj₀_ne : j₀ ≠ k₀ := hj₀_lt.ne
          have htri := @SimpleGraph.edist_triangle _ G (x j₀) (x k₀) y
          have hsum : G.edist (x j₀) (x k₀) + G.edist (x k₀) y ≤
              ((m - 1 - j₀.val : ℕ) : ℕ∞) := by
            refine (add_le_add hj₀_le hi).trans ?_
            rw [← Nat.cast_add, Nat.cast_le]
            have h1 : j₀.val < r := hj₀_lt
            have h2 : r < m := hr
            dsimp [k₀]
            omega
          simpa [x', hj₀_ne] using htri.trans hsum
        · refine ⟨i, ?_⟩
          simpa [x', hik] using hi
      · intro j k hjk hkr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkr with hlt | heq
        · have hk_ne : k ≠ k₀ := fun h ↦ by simp [h, k₀] at hlt
          have hj_ne : j ≠ k₀ := fun h ↦ by
            have hj_lt : j.val < k.val := hjk
            simp only [h, k₀] at hj_lt
            omega
          simpa [x', hj_ne, hk_ne] using hx_strict j k hjk hlt
        · have hkeq : k = k₀ := Fin.ext heq
          subst hkeq
          have hj_ne : j ≠ k₀ := hjk.ne
          simpa [x', hj_ne] using hv j hjk

/-- `G.burningNumber` equals the least length of a strict unburned-choice burning sequence. -/
theorem burningNumber_eq_sInf_isStrictBurningSeq (G : SimpleGraph V) :
    G.burningNumber = sInf {m : ℕ | ∃ x : Fin m → V, IsStrictBurningSeq G m x} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_, hx⟩ := exists_isStrictBurningSeq_burningNumber G
    exact le_csInf ⟨G.burningNumber, _, hx⟩ fun _ ⟨_, hx'⟩ ↦
      burningNumber_le_of_isBurningSeq hx'.isBurningSeq
  · obtain ⟨x, hx⟩ := exists_isStrictBurningSeq_burningNumber G
    exact Nat.sInf_le ⟨x, hx⟩

/-- `IsStrictBurningSeq` coincides with `SimpleGraph.IsRoundBurningSeq` from
`PaperLib.Combinatorics.SimpleGraph.BurningSequence`. -/
theorem isStrictBurningSeq_iff_isRoundBurningSeq {G : SimpleGraph V} {m : ℕ} {x : Fin m → V} :
    IsStrictBurningSeq G m x ↔ G.IsRoundBurningSeq m x := by
  rw [isStrictBurningSeq_iff, isRoundBurningSeq_iff_edist_and_isBurningSeq, and_comm]
  have hstep : ∀ a b : Fin m, a.val < b.val →
      ((b.val - 1 - a.val : ℕ) : ℕ∞) < G.edist (x a) (x b) →
      ((b.val - 1 - a.val + 1 : ℕ) : ℕ∞) ≤ G.edist (x a) (x b) := by
    intro a b hab hlt
    by_cases htop : G.edist (x a) (x b) = ⊤
    · simp [htop]
    · have hd : G.edist (x a) (x b) = ((G.edist (x a) (x b)).toNat : ℕ∞) :=
        (ENat.natCast_toNat htop).symm
      rw [hd, Nat.cast_lt] at hlt
      rw [hd, Nat.cast_le]
      omega
  refine and_congr_left fun _ ↦ ⟨fun h i j ↦ ?_, fun h j k hjk ↦ ?_⟩
  · rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hgap : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = (j.val - 1 - i.val) + 1 := by omega
      rw [hgap]
      exact hstep i j hij (h i j hij)
    · have hgap : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = 0 := by omega
      simp [hgap]
    · have hgap : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = (i.val - 1 - j.val) + 1 := by omega
      rw [hgap, G.edist_comm]
      exact hstep j i hij (h j i hij)
  · have hle := h j k
    have hgap : Int.natAbs ((j.val : ℤ) - (k.val : ℤ)) = (k.val - 1 - j.val) + 1 := by
      change j.val < k.val at hjk
      omega
    rw [hgap] at hle
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hle

end StrictBurning

/-! ### Spider Graph Benchmark -/

section SpiderExample

/-- The `6`-vertex spider graph on `Fin 6` with center `0` adjacent to `1, 2, 3, 4` and leaf `5`
adjacent to `2`. -/
def spiderSixGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩

/-- Definitional expansion of `spiderSixGraph`. -/
lemma spiderSixGraph_def (u v : Fin 6) :
    spiderSixGraph.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
       (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
       (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5)) := rfl

/-- Adjacency characterization of `spiderSixGraph`. -/
@[simp, grind =]
theorem spiderSixGraph_adj {u v : Fin 6} :
    spiderSixGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
      (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5) := Iff.rfl

/-- Decidable adjacency instance for `spiderSixGraph`. -/
instance instDecidableRelSpiderSixGraphAdj : DecidableRel spiderSixGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)) ∨
    (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5)))

/-- `spiderSixGraph` is connected. -/
theorem connected_spiderSixGraph : spiderSixGraph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact Reachable.rfl
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : spiderSixGraph.Adj 0 2)).trans
      (Adj.reachable (by decide : spiderSixGraph.Adj 2 5))

/-- The sequence `![5, 0, 1]` burns `spiderSixGraph` in `3` rounds. -/
theorem isBurningSeq_spiderSixGraph_three :
    spiderSixGraph.IsBurningSeq 3 ![5, 0, 1] := by
  rw [isBurningSeq_iff]
  intro y
  fin_cases y
  · refine ⟨1, ?_⟩; simp
  · refine ⟨1, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 1))).trans (by decide)
  · refine ⟨1, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 2))).trans (by decide)
  · refine ⟨1, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 3))).trans (by decide)
  · refine ⟨1, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 4))).trans (by decide)
  · refine ⟨0, ?_⟩; simp

/-- The `3`-round burning sequence `![5, 0, 1]` on `spiderSixGraph` selects an unburned vertex in
every round. -/
theorem isStrictBurningSeq_spiderSixGraph_three :
    IsStrictBurningSeq spiderSixGraph 3 ![5, 0, 1] := by
  refine ⟨isBurningSeq_spiderSixGraph_three, fun j k hjk ↦ ?_⟩
  change j.val < k.val at hjk
  fin_cases j <;> fin_cases k
  · exact absurd hjk (by decide)
  · change (0 : ℕ∞) < spiderSixGraph.edist 5 0
    exact pos_iff_ne_zero.mpr fun h ↦ absurd (edist_eq_zero_iff.mp h) (by decide)
  · change (1 : ℕ∞) < spiderSixGraph.edist 5 1
    by_contra! hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with h | h <;> exact absurd h (by decide)
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)
  · change (0 : ℕ∞) < spiderSixGraph.edist 0 1
    exact pos_iff_ne_zero.mpr fun h ↦ absurd (edist_eq_zero_iff.mp h) (by decide)
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)

/-- The sequence `![0, 5]` burns `spiderSixGraph` in `2` rounds. -/
theorem isBurningSeq_spiderSixGraph_two :
    spiderSixGraph.IsBurningSeq 2 ![0, 5] := by
  rw [isBurningSeq_iff]
  intro y
  fin_cases y
  · refine ⟨0, ?_⟩; simp
  · refine ⟨0, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 1))).trans (by decide)
  · refine ⟨0, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 2))).trans (by decide)
  · refine ⟨0, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 3))).trans (by decide)
  · refine ⟨0, ?_⟩
    exact (edist_le (Adj.toWalk (by decide : spiderSixGraph.Adj 0 4))).trans (by decide)
  · refine ⟨1, ?_⟩; simp

/-- The optimal `2`-round burning sequence `![0, 5]` on `spiderSixGraph` selects an unburned vertex
in every round. -/
theorem isStrictBurningSeq_spiderSixGraph_two :
    IsStrictBurningSeq spiderSixGraph 2 ![0, 5] := by
  refine ⟨isBurningSeq_spiderSixGraph_two, fun j k hjk ↦ ?_⟩
  change j.val < k.val at hjk
  fin_cases j <;> fin_cases k
  · exact absurd hjk (by decide)
  · change (0 : ℕ∞) < spiderSixGraph.edist 0 5
    exact pos_iff_ne_zero.mpr fun h ↦ absurd (edist_eq_zero_iff.mp h) (by decide)
  · exact absurd hjk (by decide)
  · exact absurd hjk (by decide)

/-- The exact burning number of `spiderSixGraph` is `2`. -/
theorem burningNumber_spiderSixGraph : spiderSixGraph.burningNumber = 2 :=
  le_antisymm (burningNumber_le_of_isBurningSeq isBurningSeq_spiderSixGraph_two)
    (two_le_burningNumber spiderSixGraph)

/-- `spiderSixGraph` is well-burnable (`2 ≤ ⌈√6⌉₊ = 3`). -/
theorem isWellBurnable_spiderSixGraph : spiderSixGraph.IsWellBurnable := by
  rw [isWellBurnable_iff, burningNumber_spiderSixGraph, Fintype.card_fin]
  have h1 : 1 < ⌈Real.sqrt ((6 : ℕ) : ℝ)⌉₊ := by
    rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]
    norm_num
  exact Nat.succ_le_of_lt h1

end SpiderExample

/-! ### Background Graph-Burning Bounds and Graph Class Recalls -/

section SectionTwoRecalls

/-- Exact burning number of finite path graphs: `b(P_n) = ⌈√n⌉₊`. -/
theorem pathGraph_burningNumber_eq (n : ℕ) :
    (pathGraph n).burningNumber = ⌈Real.sqrt (n : ℝ)⌉₊ :=
  burningNumber_pathGraph n

/-- Exact burning number of finite cycle graphs: `b(C_n) = ⌈√n⌉₊`. -/
theorem cycleGraph_burningNumber_eq (n : ℕ) :
    (cycleGraph n).burningNumber = ⌈Real.sqrt (n : ℝ)⌉₊ :=
  burningNumber_cycleGraph n

/-- Diameter and radius bounds: for any finite connected simple graph `G`,
`⌈√(diam(G) + 1)⌉₊ ≤ b(G) ≤ rad(G) + 1`. -/
theorem connected_burningNumber_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ⌈Real.sqrt ((G.diam + 1 : ℕ) : ℝ)⌉₊ ≤ G.burningNumber ∧
      G.burningNumber ≤ G.radius.toNat + 1 :=
  hG.ceil_sqrt_diam_add_one_le_and_burningNumber_le_radius_add_one

/-- Tree reduction (existential form): every connected finite simple graph `G` admits a spanning
tree `T` with `T.toSimpleGraph.burningNumber = G.burningNumber`. -/
theorem tree_reduction_exists_spanningTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : ∃ T : G.SpanningTree, T.toSimpleGraph.burningNumber = G.burningNumber :=
  hG.exists_spanningTree_burningNumber_eq

/-- Tree reduction (minimum form): `G.burningNumber` equals the least burning number among all
spanning trees `T : G.SpanningTree`. -/
theorem tree_reduction_isLeast {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    IsLeast {k : ℕ | ∃ T : G.SpanningTree, T.toSimpleGraph.burningNumber = k} G.burningNumber :=
  hG.isLeast_spanningTree_burningNumber

/-- Burning Number Conjecture: every finite connected simple graph is well-burnable
(`b(G) ≤ ⌈√|V|⌉₊`). -/
abbrev BurningNumberConjecture : Prop := SimpleGraph.BurningNumberConjecture

/-- By tree reduction, the Burning Number Conjecture holds across all connected graphs if and only
if it holds for all finite trees. -/
theorem burningNumberConjecture_reduces_to_trees :
    BurningNumberConjecture ↔ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → T.IsWellBurnable :=
  burningNumberConjecture_iff_forall_isTree

/-- Under the Burning Number Conjecture, paths maximize the burning number among connected graphs
of the same order. -/
theorem burningNumber_le_pathGraph_of_conjecture (h : BurningNumberConjecture)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.burningNumber ≤ (pathGraph (Fintype.card V)).burningNumber :=
  SimpleGraph.BurningNumberConjecture.burningNumber_le_burningNumber_pathGraph h hG

/-- Any finite simple graph admitting a Hamiltonian cycle is well-burnable. -/
theorem isWellBurnable_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) : G.IsWellBurnable :=
  hG.isWellBurnable

/-- Any finite simple graph admitting a Hamiltonian walk (path visiting every vertex once) is
well-burnable. -/
theorem isWellBurnable_of_walk_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) :
    G.IsWellBurnable :=
  hp.isWellBurnable

/-- Any finite simple graph possessing a Hamiltonian path (`∃ u v p, p.IsHamiltonian`) is
well-burnable. -/
theorem isWellBurnable_of_exists_walk_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian) :
    G.IsWellBurnable := by
  obtain ⟨_, _, _, hp⟩ := hG
  exact hp.isWellBurnable

/-- Non-cyclic Hamiltonian-path witness: `pathGraph 3` admits a Hamiltonian walk (and is therefore
well-burnable), yet is not Hamiltonian (`¬ (pathGraph 3).IsHamiltonian`). -/
theorem pathGraph_three_hamiltonian_walk_and_not_isHamiltonian :
    (∃ u v : Fin 3, ∃ p : (pathGraph 3).Walk u v, p.IsHamiltonian) ∧
      ¬ (pathGraph 3).IsHamiltonian := by
  let p : (pathGraph 3).Walk (0 : Fin 3) (2 : Fin 3) :=
    Walk.cons (pathGraph_adj.mpr (by decide) : (pathGraph 3).Adj 0 1)
      (Walk.cons (pathGraph_adj.mpr (by decide) : (pathGraph 3).Adj 1 2) Walk.nil)
  refine ⟨⟨0, 2, p, fun a ↦ by fin_cases a <;> rfl⟩, ?_⟩
  have hbridge : (pathGraph 3).IsBridge s((0 : Fin 3), 1) := by
    rw [isBridge_iff]
    rintro ⟨w⟩
    cases w with
    | @cons _ u _ hadj _ =>
      rw [deleteEdges_adj, pathGraph_adj] at hadj
      fin_cases u <;> simp at hadj
  exact hbridge.not_isHamiltonian

/-- Forbidden induced-subgraph characterization of threshold graphs (`{2K₂, C₄, P₄}`-free). -/
theorem isThresholdGraph_iff_forbidden_subgraphs {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) :=
  isThresholdGraph_iff_forbidden

/-- Forbidden induced-subgraph characterization of split graphs (`{2K₂, C₄, C₅}`-free). -/
theorem isSplit_iff_forbidden_subgraphs {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsSplit ↔
      IsEmpty (twoK2Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G) :=
  isSplit_iff_isEmpty_twoK2_c4_c5

end SectionTwoRecalls

/-! ### Constructive Operations on Threshold Graphs -/

section ThresholdConstruction

variable {V : Type*}

/-- Adjoining a dominating vertex (`SimpleGraph.coneGraph`) to a finite threshold graph produces a
threshold graph. -/
theorem IsThresholdGraph.coneGraph [Finite V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    (coneGraph G).IsThresholdGraph := by
  cases nonempty_fintype V
  rcases hG with ⟨w, t, rfl⟩
  let B : ℝ := 1 + ∑ v : V, |w v|
  have hB : ∀ v : V, |w v| < B := fun v ↦ by
    have hle : |w v| ≤ ∑ u : V, |w u| :=
      Finset.single_le_sum (fun u _ ↦ abs_nonneg (w u)) (Finset.mem_univ v)
    linarith
  refine ⟨fun | none => t + B | some v => w v, t, ?_⟩
  ext x y
  rcases x with _ | u <;> rcases y with _ | v
  · simp
  · simp only [coneGraph_adj_none_some, weightedThresholdGraph_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, true_iff]
    linarith [neg_abs_le (w v), hB v]
  · simp only [coneGraph_adj_some_none, weightedThresholdGraph_adj, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, true_iff]
    linarith [neg_abs_le (w u), hB u]
  · simp [weightedThresholdGraph_adj]

/-- Every nonempty finite threshold graph possesses either a universal vertex or an isolated vertex
(underlying the iterative construction of threshold graphs). -/
theorem IsThresholdGraph.exists_isUniversal_or_isIsolated [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    (∃ v : V, G.IsUniversal v) ∨ (∃ v : V, G.IsIsolated v) := by
  cases nonempty_fintype V
  rcases hG with ⟨w, t, rfl⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) w Finset.univ_nonempty
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image (Finset.univ : Finset V) w Finset.univ_nonempty
  by_cases hsum : t < w u + w v
  · refine Or.inl ⟨v, fun z hne ↦ weightedThresholdGraph_adj.mpr ⟨hne, ?_⟩⟩
    have huz : w u ≤ w z := hu z (Finset.mem_univ z)
    linarith
  · refine Or.inr ⟨u, fun z hadj ↦ ?_⟩
    rw [weightedThresholdGraph_adj] at hadj
    have hzv : w z ≤ w v := hv z (Finset.mem_univ z)
    linarith

end ThresholdConstruction

/-! ### Threshold-Covered (`{K₂ + 2K₁, C₄, P₄}`-Free) Graphs -/

section ThresholdCovered

/-- The `4`-vertex graph `K₂ + 2K₁` consisting of one edge `(.inl 0, .inl 1)` and two isolated
vertices `.inr 0`, `.inr 1`. -/
def k2PlusTwoK1Graph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))

/-- Decidable adjacency instance for `k2PlusTwoK1Graph`. -/
instance instDecidableRelK2PlusTwoK1GraphAdj : DecidableRel k2PlusTwoK1Graph.Adj
  | .inl u, .inl v => inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 2)).Adj u v))
  | .inr _, .inr _ => isFalse id
  | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm

/-- Definitional expansion of `k2PlusTwoK1Graph`. -/
lemma k2PlusTwoK1Graph_def :
    k2PlusTwoK1Graph = ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))) := rfl

/-- Adjacency characterization of `k2PlusTwoK1Graph`. -/
@[grind =]
theorem k2PlusTwoK1Graph_adj {x y : Fin 2 ⊕ Fin 2} :
    k2PlusTwoK1Graph.Adj x y ↔ ∃ u v : Fin 2, u ≠ v ∧ x = .inl u ∧ y = .inl v := by
  cases x <;> cases y <;> simp [k2PlusTwoK1Graph_def]

@[simp]
theorem k2PlusTwoK1Graph_adj_inl {u v : Fin 2} :
    k2PlusTwoK1Graph.Adj (.inl u) (.inl v) ↔ u ≠ v := by simp [k2PlusTwoK1Graph_def]

@[simp]
theorem not_k2PlusTwoK1Graph_adj_inr (u v : Fin 2) :
    ¬ k2PlusTwoK1Graph.Adj (.inr u) (.inr v) := id

@[simp]
theorem not_k2PlusTwoK1Graph_adj_inl_inr (u v : Fin 2) :
    ¬ k2PlusTwoK1Graph.Adj (.inl u) (.inr v) := not_adj_sum_inl_inr u v

@[simp]
theorem not_k2PlusTwoK1Graph_adj_inr_inl (u v : Fin 2) :
    ¬ k2PlusTwoK1Graph.Adj (.inr u) (.inl v) := fun h ↦ not_adj_sum_inl_inr v u h.symm

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **threshold covered** if it contains none of `K₂ + 2K₁`, `C₄`, or
`P₄` as an induced subgraph (`{K₂ + 2K₁, C₄, P₄}`-free). -/
def IsThresholdCovered (G : SimpleGraph V) : Prop :=
  IsEmpty (k2PlusTwoK1Graph ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G)

/-- Definitional expansion of `IsThresholdCovered`. -/
lemma isThresholdCovered_def (G : SimpleGraph V) :
    IsThresholdCovered G =
      (IsEmpty (k2PlusTwoK1Graph ↪g G) ∧
        IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G)) := rfl

-- `@[simp]` omitted on `isThresholdCovered_iff` so `isThresholdCovered_bot` and
-- `isThresholdCovered_top` remain in `simpNF`.
/-- Logical characterization of `IsThresholdCovered`. -/
@[grind =]
theorem isThresholdCovered_iff :
    IsThresholdCovered G ↔
      IsEmpty (k2PlusTwoK1Graph ↪g G) ∧
        IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G) := Iff.rfl

/-- A threshold-covered graph forbids induced copies of `K₂ + 2K₁`. -/
theorem IsThresholdCovered.isEmpty_k2PlusTwoK1Graph_embedding (hG : IsThresholdCovered G) :
    IsEmpty (k2PlusTwoK1Graph ↪g G) := hG.1

/-- A threshold-covered graph forbids induced copies of `C₄`. -/
theorem IsThresholdCovered.isEmpty_cycleGraph_four_embedding (hG : IsThresholdCovered G) :
    IsEmpty (cycleGraph 4 ↪g G) := hG.2.1

/-- A threshold-covered graph forbids induced copies of `P₄`. -/
theorem IsThresholdCovered.isEmpty_pathGraph_four_embedding (hG : IsThresholdCovered G) :
    IsEmpty (pathGraph 4 ↪g G) := hG.2.2

/-- Pulling back along an induced graph embedding preserves `IsThresholdCovered`. -/
theorem Embedding.isThresholdCovered (f : G ↪g H) (hH : IsThresholdCovered H) :
    IsThresholdCovered G :=
  ⟨⟨fun e ↦ hH.1.false (f.comp e)⟩, ⟨fun e ↦ hH.2.1.false (f.comp e)⟩,
    ⟨fun e ↦ hH.2.2.false (f.comp e)⟩⟩

/-- Being threshold covered is hereditary under induced subgraphs. -/
theorem IsThresholdCovered.induce (hG : IsThresholdCovered G) (S : Set V) :
    IsThresholdCovered (G.induce S) :=
  Embedding.isThresholdCovered (Embedding.induce S) hG

/-- Being threshold covered is invariant under graph isomorphism. -/
theorem Iso.isThresholdCovered_iff (e : G ≃g H) :
    IsThresholdCovered G ↔ IsThresholdCovered H :=
  ⟨Embedding.isThresholdCovered e.symm.toEmbedding, Embedding.isThresholdCovered e.toEmbedding⟩

/-- Every edgeless simple graph `⊥` is threshold covered (as `K₂ + 2K₁`, `C₄`, and `P₄` each
contain at least one edge). -/
@[simp]
theorem isThresholdCovered_bot : IsThresholdCovered (⊥ : SimpleGraph V) :=
  ⟨⟨fun f ↦ f.map_adj_iff.mpr (by decide : k2PlusTwoK1Graph.Adj (.inl 0) (.inl 1))⟩,
    ⟨fun f ↦ f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1)⟩,
    ⟨fun f ↦ f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)⟩⟩

/-- Every complete simple graph `⊤` is threshold covered (as `K₂ + 2K₁`, `C₄`, and `P₄` each
contain at least one non-edge). -/
@[simp]
theorem isThresholdCovered_top : IsThresholdCovered (⊤ : SimpleGraph V) :=
  ⟨⟨fun f ↦ (mt f.map_adj_iff.mp (by decide : ¬ k2PlusTwoK1Graph.Adj (.inl 0) (.inr 0)))
      (f.injective.ne (by decide))⟩,
    ⟨fun f ↦ (mt f.map_adj_iff.mp (by decide : ¬ (cycleGraph 4).Adj 0 2))
      (f.injective.ne (by decide))⟩,
    ⟨fun f ↦ (mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 4).Adj 0 2))
      (f.injective.ne (by decide))⟩⟩

private theorem isEmpty_coneGraph_embedding_of_exists_nonAdj {α : Type*} {P : SimpleGraph α}
    (hnonAdj : ∀ i : α, ∃ j : α, i ≠ j ∧ ¬ P.Adj i j)
    (hP : IsEmpty (P ↪g G)) : IsEmpty (P ↪g coneGraph G) := by
  refine ⟨fun f ↦ ?_⟩
  have hnot : ∀ i : α, f i ≠ none := fun i hi ↦ by
    obtain ⟨j, hij, hnadj⟩ := hnonAdj i
    have hnone_ne : none ≠ f j := hi ▸ f.injective.ne hij
    rcases hx : f j with _ | w
    · exact hnone_ne hx.symm
    · exact hnadj (f.map_adj_iff.mp (by rw [hi, hx]; exact coneGraph_adj_none_some G w))
  let toV (i : α) : V := Option.get (f i) (Option.isSome_iff_ne_none.mpr (hnot i))
  have htoV : ∀ i : α, some (toV i) = f i := fun i ↦ Option.some_get _
  refine hP.false
    { toFun := toV
      inj' := fun i j heq ↦ f.injective ((htoV i).symm.trans
        ((congrArg some heq).trans (htoV j)))
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (toV i) (toV j) ↔ P.Adj i j
        rw [← coneGraph_adj_some_some G, htoV i, htoV j, f.map_adj_iff] }

/-- Adjoining a dominating vertex (`SimpleGraph.coneGraph`) preserves `IsThresholdCovered`
(none of `K₂ + 2K₁`, `C₄`, or `P₄` has a universal vertex). -/
theorem IsThresholdCovered.coneGraph (hG : IsThresholdCovered G) :
    IsThresholdCovered (coneGraph G) := by
  refine ⟨?_, ?_, ?_⟩
  · refine isEmpty_coneGraph_embedding_of_exists_nonAdj (fun i ↦ ?_) hG.1
    rcases i with u | u <;> fin_cases u
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
    · exact ⟨.inr 1, by decide, by decide⟩
    · exact ⟨.inr 0, by decide, by decide⟩
  · refine isEmpty_coneGraph_embedding_of_exists_nonAdj (fun i ↦ ?_) hG.2.1
    fin_cases i
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · refine isEmpty_coneGraph_embedding_of_exists_nonAdj (fun i ↦ ?_) hG.2.2
    fin_cases i
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

/-- `2K₂` (`SimpleGraph.twoK2Graph`) is `{K₂ + 2K₁, C₄, P₄}`-free (threshold covered). -/
theorem isThresholdCovered_twoK2Graph : IsThresholdCovered twoK2Graph := by
  refine ⟨⟨fun f ↦ ?_⟩, isEmpty_cycleGraph_four_embedding_twoK2Graph, ⟨fun f ↦ ?_⟩⟩
  · have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
    have hiso0 : twoK2Graph.IsIsolated (f (.inr 0)) := fun w hw ↦ by
      obtain ⟨z, rfl⟩ := hbij.2 w
      have hadj : k2PlusTwoK1Graph.Adj (.inr 0) z := f.map_adj_iff.mp hw
      rcases z with u | u <;> simp at hadj
    rcases hx : f (.inr 0) with u | u
    · rw [hx] at hiso0
      fin_cases u
      · exact hiso0 (.inl 1) (by decide)
      · exact hiso0 (.inl 0) (by decide)
    · rw [hx] at hiso0
      fin_cases u
      · exact hiso0 (.inr 1) (by decide)
      · exact hiso0 (.inr 0) (by decide)
  · have h01 : twoK2Graph.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
    have h12 : twoK2Graph.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
    have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    rcases hx : f 1 with u | u <;> rcases hy : f 0 with v | v <;> rcases hz : f 2 with w | w <;>
      rw [hx, hy] at h01 <;> rw [hx, hz] at h12 <;> simp only [twoK2Graph_adj_inl,
      twoK2Graph_adj_inr, not_twoK2Graph_adj_inl_inr, not_twoK2Graph_adj_inr_inl] at h01 h12
    · fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
    · fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- `2K₂` (`SimpleGraph.twoK2Graph`) is threshold covered (`{K₂ + 2K₁, C₄, P₄}`-free) yet not
split. -/
theorem twoK2Graph_isThresholdCovered_and_not_isSplit :
    IsThresholdCovered twoK2Graph ∧ ¬ twoK2Graph.IsSplit :=
  ⟨isThresholdCovered_twoK2Graph, not_isSplit_twoK2Graph⟩

/-- Negative witness: `k2PlusTwoK1Graph` is not threshold covered. -/
theorem not_isThresholdCovered_k2PlusTwoK1Graph : ¬ IsThresholdCovered k2PlusTwoK1Graph :=
  fun h ↦ h.1.false Embedding.refl

/-- Negative witness: `cycleGraph 4` is not threshold covered. -/
theorem not_isThresholdCovered_cycleGraph_four : ¬ IsThresholdCovered (cycleGraph 4) :=
  fun h ↦ h.2.1.false Embedding.refl

/-- Negative witness: `pathGraph 4` is not threshold covered. -/
theorem not_isThresholdCovered_pathGraph_four : ¬ IsThresholdCovered (pathGraph 4) :=
  fun h ↦ h.2.2.false Embedding.refl

end ThresholdCovered

end Papers.arxiv_2606_04178
