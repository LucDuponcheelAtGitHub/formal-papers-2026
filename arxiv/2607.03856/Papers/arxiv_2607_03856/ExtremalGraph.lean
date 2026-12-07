module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Extremal Host Graph and Benchmark Count for `C_6` in `C_8`-free Graphs

This module formalizes the extremal construction $H_n = K_3 \vee (K_2 \cup I_{n-5})$, the
benchmark six-cycle count $R(n) = 6\binom{n-3}{3} + 12(n-5)$, and the basic structural properties
of $H_n$ from Section 1 of Zian Chen and Jinghua Deng, "The exact generalized Turán number for
$C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`).

## Main declarations

* `Papers.arxiv_2607_03856.extremalC6Graph`: the $n$-vertex graph
  $H_n = K_3 \vee (K_2 \cup I_{n-5})$ on `Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))`, with adjacency
  characterization lemmas.
* `Papers.arxiv_2607_03856.extremalC6VertEquiv`,
  `Papers.arxiv_2607_03856.extremalC6FinGraph`,
  `Papers.arxiv_2607_03856.extremalC6GraphIsoFin`: transfer of $H_n$ to `Fin n` for `5 ≤ n`.
* `Papers.arxiv_2607_03856.benchmarkC6Count`,
  `Papers.arxiv_2607_03856.benchmarkC6Count_eq_poly`: the benchmark function
  $R(n) = 6\binom{n-3}{3} + 12(n-5)$ and its cubic polynomial expansion for `5 ≤ n`.
* `Papers.arxiv_2607_03856.card_edgeFinset_extremalC6Graph`,
  `Papers.arxiv_2607_03856.card_edgeFinset_extremalC6FinGraph`: exact edge count $3(n - 3) + 4$
  for `5 ≤ n` (together with `3 * (n - 5) + 10` for all `n`).
* `Papers.arxiv_2607_03856.free_cycleGraph_eight_extremalC6Graph`,
  `Papers.arxiv_2607_03856.free_cycleGraph_eight_extremalC6FinGraph`: proof that $H_n$ is
  $C_8$-free.

## Source correspondence

Corresponds to Section 1 (Introduction) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`), introducing
$H_n = K_3 \vee (K_2 \cup I_{n-5})$ for $n \ge 5$, verifying that $H_n$ is $C_8$-free, and
defining $R(n) = 6\binom{n-3}{3} + 12(n-5)$. Verified under the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### The extremal host graph $H_n = K_3 \vee (K_2 \cup I_{n-5})$ -/

section ExtremalGraph

/-- The extremal host graph $H_n = K_3 \vee (K_2 \cup I_{n-5})$ on
`Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))`. -/
@[expose] def extremalC6Graph (n : ℕ) : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))) :=
  (⊤ : SimpleGraph (Fin 3)).join
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5))))

/-- Definitional unfolding of `extremalC6Graph`. -/
theorem extremalC6Graph_def (n : ℕ) :
    extremalC6Graph n =
      (⊤ : SimpleGraph (Fin 3)).join
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))) := rfl

/-- Decidability of adjacency in `extremalC6Graph n`. -/
instance instDecidableRelExtremalC6GraphAdj (n : ℕ) :
    DecidableRel (extremalC6Graph n).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin 3))
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5))))

/-- Two vertices in the $K_3$ part of `extremalC6Graph n` are adjacent iff they are distinct. -/
@[simp, grind =]
theorem extremalC6Graph_adj_inl {n : ℕ} {u v : Fin 3} :
    (extremalC6Graph n).Adj (.inl u) (.inl v) ↔ u ≠ v := Iff.rfl

/-- Every vertex in $K_3$ is adjacent to every vertex in $K_2 \cup I_{n-5}$. -/
@[simp, grind .]
theorem extremalC6Graph_adj_inl_inr {n : ℕ} (u : Fin 3) (v : Fin 2 ⊕ Fin (n - 5)) :
    (extremalC6Graph n).Adj (.inl u) (.inr v) := trivial

/-- Every vertex in $K_2 \cup I_{n-5}$ is adjacent to every vertex in $K_3$. -/
@[simp, grind .]
theorem extremalC6Graph_adj_inr_inl {n : ℕ} (v : Fin 2 ⊕ Fin (n - 5)) (u : Fin 3) :
    (extremalC6Graph n).Adj (.inr v) (.inl u) := trivial

/-- Two vertices in the $K_2$ component of `extremalC6Graph n` are adjacent iff they are
distinct. -/
@[simp, grind =]
theorem extremalC6Graph_adj_inr_inl_inr_inl {n : ℕ} {u v : Fin 2} :
    (extremalC6Graph n).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ u ≠ v := by
  simp [extremalC6Graph_def]

/-- No two vertices in the independent set $I_{n-5}$ of `extremalC6Graph n` are adjacent. -/
@[simp]
theorem not_extremalC6Graph_adj_inr_inr {n : ℕ} (u v : Fin (n - 5)) :
    ¬ (extremalC6Graph n).Adj (.inr (.inr u)) (.inr (.inr v)) := by
  simp [extremalC6Graph_def]

/-- No vertex of $K_2$ is adjacent to any vertex of $I_{n-5}$ in `extremalC6Graph n`. -/
@[simp]
theorem not_extremalC6Graph_adj_inr_inl_inr_inr {n : ℕ} (u : Fin 2) (v : Fin (n - 5)) :
    ¬ (extremalC6Graph n).Adj (.inr (.inl u)) (.inr (.inr v)) := by
  simp [extremalC6Graph_def]

/-- No vertex of $I_{n-5}$ is adjacent to any vertex of $K_2$ in `extremalC6Graph n`. -/
@[simp]
theorem not_extremalC6Graph_adj_inr_inr_inr_inl {n : ℕ} (u : Fin (n - 5)) (v : Fin 2) :
    ¬ (extremalC6Graph n).Adj (.inr (.inr u)) (.inr (.inl v)) := by
  simp [extremalC6Graph_def]

/-- Canonical equivalence identifying `Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))` with `Fin n` when
`5 ≤ n`. -/
@[expose] def extremalC6VertEquiv (n : ℕ) (hn : 5 ≤ n) :
    Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5)) ≃ Fin n :=
  (Equiv.refl (Fin 3) |>.sumCongr (finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- For `5 ≤ n`, `extremalC6Graph n` has `n` vertices. -/
theorem card_extremalC6Graph_verts {n : ℕ} (hn : 5 ≤ n) :
    Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))) = n :=
  (Fintype.card_congr (extremalC6VertEquiv n hn)).trans (Fintype.card_fin n)

/-- The `Fin n` realization of $H_n$ for `5 ≤ n` (defaulting to `⊥` when `n < 5`). -/
@[expose] def extremalC6FinGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if hn : 5 ≤ n then (extremalC6Graph n).map (extremalC6VertEquiv n hn).toEmbedding else ⊥

/-- Definitional unfolding of `extremalC6FinGraph`. -/
theorem extremalC6FinGraph_def (n : ℕ) :
    extremalC6FinGraph n =
      if hn : 5 ≤ n then (extremalC6Graph n).map (extremalC6VertEquiv n hn).toEmbedding
      else ⊥ := rfl

/-- For `5 ≤ n`, `extremalC6FinGraph n` equals the mapped graph of `extremalC6Graph n`. -/
theorem extremalC6FinGraph_eq_map {n : ℕ} (hn : 5 ≤ n) :
    extremalC6FinGraph n = (extremalC6Graph n).map (extremalC6VertEquiv n hn).toEmbedding := by
  rw [extremalC6FinGraph_def, dite_eq_left hn]

/-- For `n < 5`, `extremalC6FinGraph n` defaults to the edgeless graph `⊥`. -/
theorem extremalC6FinGraph_eq_bot {n : ℕ} (hn : ¬ 5 ≤ n) :
    extremalC6FinGraph n = ⊥ := by
  rw [extremalC6FinGraph_def, dite_eq_right hn]

/-- Characterization of adjacency in `extremalC6FinGraph n` for `5 ≤ n`. -/
theorem extremalC6FinGraph_adj_iff {n : ℕ} (hn : 5 ≤ n) (u v : Fin n) :
    (extremalC6FinGraph n).Adj u v ↔
      (extremalC6Graph n).Adj ((extremalC6VertEquiv n hn).symm u)
        ((extremalC6VertEquiv n hn).symm v) := by
  rw [extremalC6FinGraph_eq_map hn, SimpleGraph.map_adj]
  constructor
  · rintro ⟨u', v', hadj, rfl, rfl⟩
    simpa using hadj
  · intro hadj
    exact ⟨_, _, hadj, Equiv.apply_symm_apply _ u, Equiv.apply_symm_apply _ v⟩

/-- Decidability of adjacency in `extremalC6FinGraph n`. -/
instance instDecidableRelExtremalC6FinGraphAdj (n : ℕ) :
    DecidableRel (extremalC6FinGraph n).Adj := fun u v ↦
  if hn : 5 ≤ n then
    decidable_of_iff
      ((extremalC6Graph n).Adj ((extremalC6VertEquiv n hn).symm u)
        ((extremalC6VertEquiv n hn).symm v))
      (extremalC6FinGraph_adj_iff hn u v).symm
  else
    decidable_of_iff False (by simp [extremalC6FinGraph_eq_bot hn])

/-- Canonical graph isomorphism `extremalC6Graph n ≃g extremalC6FinGraph n` for `5 ≤ n`. -/
@[expose] def extremalC6GraphIsoFin (n : ℕ) (hn : 5 ≤ n) :
    extremalC6Graph n ≃g extremalC6FinGraph n where
  toEquiv := extremalC6VertEquiv n hn
  map_rel_iff' {u v} := by
    rw [extremalC6FinGraph_adj_iff hn]
    simp

@[simp]
theorem extremalC6GraphIsoFin_apply (n : ℕ) (hn : 5 ≤ n)
    (v : Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5))) :
    extremalC6GraphIsoFin n hn v = extremalC6VertEquiv n hn v := rfl

@[simp]
theorem extremalC6GraphIsoFin_symm_apply (n : ℕ) (hn : 5 ≤ n) (v : Fin n) :
    (extremalC6GraphIsoFin n hn).symm v = (extremalC6VertEquiv n hn).symm v := rfl

end ExtremalGraph

/-! ### The benchmark six-cycle count $R(n) = 6\binom{n-3}{3} + 12(n-5)$ -/

section BenchmarkCount

/-- The benchmark six-cycle count $R(n) = 6\binom{n-3}{3} + 12(n-5)$. -/
@[expose] def benchmarkC6Count (n : ℕ) : ℕ := 6 * (n - 3).choose 3 + 12 * (n - 5)

/-- Definitional unfolding of `benchmarkC6Count`. -/
theorem benchmarkC6Count_def (n : ℕ) :
    benchmarkC6Count n = 6 * (n - 3).choose 3 + 12 * (n - 5) := rfl

private lemma six_mul_choose_three (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  rw [show (6 : ℕ) = Nat.factorial 3 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  ring

/-- Product-form identity for `benchmarkC6Count n` when `5 ≤ n`. -/
theorem benchmarkC6Count_eq_mul_add {n : ℕ} (hn : 5 ≤ n) :
    benchmarkC6Count n = (n - 3) * (n - 4) * (n - 5) + 12 * (n - 5) := by
  rw [benchmarkC6Count_def, six_mul_choose_three]
  have h1 : n - 3 - 1 = n - 4 := by omega
  have h2 : n - 3 - 2 = n - 5 := by omega
  rw [h1, h2]

/-- Cubic polynomial expansion of `benchmarkC6Count n` over `ℤ` for `5 ≤ n`:
$R(n) = n^3 - 12n^2 + 59n - 120$. -/
theorem benchmarkC6Count_eq_poly {n : ℕ} (hn : 5 ≤ n) :
    (benchmarkC6Count n : ℤ) =
      (n : ℤ) ^ 3 - 12 * (n : ℤ) ^ 2 + 59 * (n : ℤ) - 120 := by
  rw [benchmarkC6Count_eq_mul_add hn]
  have h3 : 3 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  push_cast [h3, h4, hn]
  ring

/-- Concrete evaluation at $n = 5$: $R(5) = 0$. -/
theorem benchmarkC6Count_five : benchmarkC6Count 5 = 0 := by decide

/-- Concrete evaluation at $n = 6$: $R(6) = 18$. -/
theorem benchmarkC6Count_six : benchmarkC6Count 6 = 18 := by decide

/-- For `6 ≤ n`, `benchmarkC6Count n` is strictly positive. -/
theorem benchmarkC6Count_pos {n : ℕ} (hn : 6 ≤ n) : 0 < benchmarkC6Count n := by
  rw [benchmarkC6Count_def]
  omega

end BenchmarkCount

/-! ### Degrees, connectivity, and edge count of $H_n$ -/

section DegreesAndEdges

/-- Every vertex in the $K_3$ part of `extremalC6Graph n` has degree `4 + (n - 5)`. -/
theorem degree_extremalC6Graph_inl_eq (n : ℕ) (u : Fin 3) :
    (extremalC6Graph n).degree (.inl u) = 4 + (n - 5) := by
  have hdeg : (extremalC6Graph n).degree (.inl u) =
      (⊤ : SimpleGraph (Fin 3)).degree u + Fintype.card (Fin 2 ⊕ Fin (n - 5)) :=
    degree_join_inl (G := (⊤ : SimpleGraph (Fin 3)))
      (H := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))) u
  rw [hdeg, complete_graph_degree, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- For `5 ≤ n`, every vertex in the $K_3$ part of `extremalC6Graph n` has degree `n - 1`. -/
theorem degree_extremalC6Graph_inl {n : ℕ} (hn : 5 ≤ n) (u : Fin 3) :
    (extremalC6Graph n).degree (.inl u) = n - 1 := by
  rw [degree_extremalC6Graph_inl_eq]
  omega

/-- Every vertex in the $K_2$ component of `extremalC6Graph n` has degree `4`. -/
theorem degree_extremalC6Graph_inr_inl (n : ℕ) (u : Fin 2) :
    (extremalC6Graph n).degree (.inr (.inl u)) = 4 := by
  have hdeg : (extremalC6Graph n).degree (.inr (.inl u)) =
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))).degree (.inl u) +
        Fintype.card (Fin 3) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin 3)))
      (H := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))) (.inl u)
  rw [hdeg, degree_sum_inl, complete_graph_degree, Fintype.card_fin, Fintype.card_fin]

/-- Every vertex in the independent set $I_{n-5}$ of `extremalC6Graph n` has degree `3`. -/
theorem degree_extremalC6Graph_inr_inr (n : ℕ) (u : Fin (n - 5)) :
    (extremalC6Graph n).degree (.inr (.inr u)) = 3 := by
  have hdeg : (extremalC6Graph n).degree (.inr (.inr u)) =
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))).degree (.inr u) +
        Fintype.card (Fin 3) :=
    degree_join_inr (G := (⊤ : SimpleGraph (Fin 3)))
      (H := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))) (.inr u)
  rw [hdeg, degree_sum_inr, bot_degree, zero_add, Fintype.card_fin]

/-- `extremalC6Graph n` is connected for all `n`. -/
theorem connected_extremalC6Graph (n : ℕ) : (extremalC6Graph n).Connected :=
  connected_join_of_left connected_top

/-- `extremalC6FinGraph n` is connected whenever `5 ≤ n`. -/
theorem connected_extremalC6FinGraph {n : ℕ} (hn : 5 ≤ n) :
    (extremalC6FinGraph n).Connected :=
  (extremalC6GraphIsoFin n hn).connected_iff.mp (connected_extremalC6Graph n)

/-- For `6 ≤ n`, the minimum degree of `extremalC6Graph n` is `3`. -/
theorem minDegree_extremalC6Graph {n : ℕ} (hn : 6 ≤ n) :
    (extremalC6Graph n).minDegree = 3 := by
  have h0 : 0 < n - 5 := by omega
  refine le_antisymm ?_ ?_
  · calc (extremalC6Graph n).minDegree
        ≤ (extremalC6Graph n).degree (.inr (.inr ⟨0, h0⟩)) := minDegree_le_degree _ _
      _ = 3 := degree_extremalC6Graph_inr_inr n ⟨0, h0⟩
  · refine le_minDegree_of_forall_le_degree (extremalC6Graph n) 3 ?_
    rintro (u | u | u)
    · rw [degree_extremalC6Graph_inl (by omega)]
      omega
    · rw [degree_extremalC6Graph_inr_inl]
      omega
    · rw [degree_extremalC6Graph_inr_inr]

/-- Exact edge count of `extremalC6Graph n` for all `n`: $3(n - 5) + 10$. -/
theorem card_edgeFinset_extremalC6Graph_eq (n : ℕ) :
    #(extremalC6Graph n).edgeFinset = 3 * (n - 5) + 10 := by
  have hcard : #(extremalC6Graph n).edgeFinset =
      #(⊤ : SimpleGraph (Fin 3)).edgeFinset +
        #((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))).edgeFinset +
        Fintype.card (Fin 3) * Fintype.card (Fin 2 ⊕ Fin (n - 5)) :=
    card_edgeFinset_join (G := (⊤ : SimpleGraph (Fin 3)))
      (H := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5))))
  rw [hcard, card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  have hbot : ∀ inst : Fintype (⊥ : SimpleGraph (Fin (n - 5))).edgeSet,
      (@SimpleGraph.edgeFinset _ (⊥ : SimpleGraph (Fin (n - 5))) inst).card = 0 := by
    intro inst
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e
    induction e using Sym2.ind
    simp
  rw [hbot _]
  have h3 : Nat.choose 3 2 = 3 := by decide
  have h2 : Nat.choose 2 2 = 1 := by decide
  rw [h3, h2]
  omega

/-- Exact edge count of `extremalC6Graph n` for `5 ≤ n`: $3(n - 3) + 4$. -/
theorem card_edgeFinset_extremalC6Graph {n : ℕ} (hn : 5 ≤ n) :
    #(extremalC6Graph n).edgeFinset = 3 * (n - 3) + 4 := by
  rw [card_edgeFinset_extremalC6Graph_eq]
  omega

/-- Exact edge count of `extremalC6FinGraph n` for `5 ≤ n`: $3(n - 3) + 4$. -/
theorem card_edgeFinset_extremalC6FinGraph {n : ℕ} (hn : 5 ≤ n) :
    #(extremalC6FinGraph n).edgeFinset = 3 * (n - 3) + 4 := by
  rw [← (extremalC6GraphIsoFin n hn).card_edgeFinset_eq, card_edgeFinset_extremalC6Graph hn]

end DegreesAndEdges

/-! ### $C_8$-freeness of $H_n$ -/

section C8Freeness

/-- The 8-cycle `cycleGraph 8` has exactly 8 edges. -/
theorem card_edgeFinset_cycleGraph_eight : #(cycleGraph 8).edgeFinset = 8 := by
  have hsum : ∑ v : Fin 8, (cycleGraph 8).degree v = 2 * #(cycleGraph 8).edgeFinset :=
    sum_degrees_eq_twice_card_edges (cycleGraph 8)
  have hdeg : ∑ v : Fin 8, (cycleGraph 8).degree v = 16 := by
    calc ∑ v : Fin 8, (cycleGraph 8).degree v
        = ∑ _v : Fin 8, 2 := sum_congr rfl fun v _ ↦ cycleGraph_degree_three_le (n := 5) (v := v)
      _ = 16 := by decide
  omega

/-- The extremal host graph `extremalC6Graph n` contains no copy of `cycleGraph 8`. -/
theorem free_cycleGraph_eight_extremalC6Graph (n : ℕ) :
    (cycleGraph 8).Free (extremalC6Graph n) := by
  classical
  rintro ⟨f⟩
  let H : SimpleGraph (Fin 2 ⊕ Fin (n - 5)) :=
    (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (n - 5)))
  let A : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ (f i).isLeft
  have hA_card : #A ≤ 3 := by
    have himg : A.image f ⊆ (Finset.univ : Finset (Fin 3)).image Sum.inl := by
      intro v hv
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      rcases hfi : f i with x | y
      · exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
      · have hleft : (f i).isLeft = true := (mem_filter.mp hi).2
        rw [hfi] at hleft
        simp at hleft
    calc #A = #(A.image f) := (card_image_of_injective A f.injective).symm
      _ ≤ #((Finset.univ : Finset (Fin 3)).image Sum.inl) := card_le_card himg
      _ ≤ #(Finset.univ : Finset (Fin 3)) := card_image_le
      _ = 3 := card_fin 3
  let E_A : Finset (Sym2 (Fin 8)) :=
    (cycleGraph 8).edgeFinset.filter fun e ↦ ∃ i ∈ A, i ∈ e
  have hE_A_sub : E_A ⊆ A.biUnion fun i ↦ (cycleGraph 8).incidenceFinset i := by
    intro e he
    rcases mem_filter.mp he with ⟨he_edge, i, hiA, hie⟩
    exact mem_biUnion.mpr ⟨i, hiA, mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he_edge, hie⟩⟩
  have hE_A_card : #E_A ≤ 6 := by
    calc #E_A ≤ #(A.biUnion fun i ↦ (cycleGraph 8).incidenceFinset i) := card_le_card hE_A_sub
      _ ≤ ∑ i ∈ A, #((cycleGraph 8).incidenceFinset i) := card_biUnion_le
      _ = ∑ i ∈ A, (cycleGraph 8).degree i := by
        refine sum_congr rfl fun i _ ↦ card_incidenceFinset_eq_degree _ i
      _ = ∑ _i ∈ A, 2 := by
        refine sum_congr rfl fun i _ ↦ cycleGraph_degree_three_le (n := 5) (v := i)
      _ = 2 * #A := by simp [mul_comm]
      _ ≤ 6 := by omega
  let E_B : Finset (Sym2 (Fin 8)) := (cycleGraph 8).edgeFinset \ E_A
  have hE_B_card : 2 ≤ #E_B := by
    have hsub : E_A ⊆ (cycleGraph 8).edgeFinset := filter_subset _ _
    have hsum : #E_B + #E_A = #(cycleGraph 8).edgeFinset :=
      card_sdiff_add_card_eq_card hsub
    rw [card_edgeFinset_cycleGraph_eight] at hsum
    omega
  let inrEmb : Fin 2 ⊕ Fin (n - 5) ↪ Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5)) :=
    ⟨Sum.inr, Sum.inr_injective⟩
  let target : Finset (Sym2 (Fin 3 ⊕ (Fin 2 ⊕ Fin (n - 5)))) :=
    H.edgeFinset.map inrEmb.sym2Map
  have htarget_card : #target = 1 := by
    rw [card_map, card_edgeFinset_sum, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    have hbot : ∀ inst : Fintype (⊥ : SimpleGraph (Fin (n - 5))).edgeSet,
        (@SimpleGraph.edgeFinset _ (⊥ : SimpleGraph (Fin (n - 5))) inst).card = 0 := by
      intro inst
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e using Sym2.ind
      simp
    rw [hbot _]
    decide
  have hE_B_img : E_B.image (Sym2.map f) ⊆ target := by
    intro e' he'
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases mem_sdiff.mp he with ⟨he_edge, he_not_EA⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hadjC : (cycleGraph 8).Adj i j := mem_edgeFinset.mp he_edge
      have hadjH : (extremalC6Graph n).Adj (f i) (f j) := f.toHom.map_adj hadjC
      have hi_not_A : i ∉ A := fun hiA ↦
        he_not_EA (mem_filter.mpr ⟨he_edge, i, hiA, Sym2.mem_mk_left i j⟩)
      have hj_not_A : j ∉ A := fun hjA ↦
        he_not_EA (mem_filter.mpr ⟨he_edge, j, hjA, Sym2.mem_mk_right i j⟩)
      rcases hfi : f i with x | u
      · exact False.elim (hi_not_A (mem_filter.mpr ⟨mem_univ i, by simp [hfi]⟩))
      · rcases hfj : f j with y | v
        · exact False.elim (hj_not_A (mem_filter.mpr ⟨mem_univ j, by simp [hfj]⟩))
        · have hadj_uv : H.Adj u v := by
            rw [hfi, hfj] at hadjH
            exact hadjH
          refine mem_map.mpr ⟨s(u, v), mem_edgeFinset.mpr hadj_uv, ?_⟩
          simp [inrEmb, hfi, hfj]
  have hE_B_le : #E_B ≤ 1 := by
    calc #E_B = #(E_B.image (Sym2.map f)) :=
          (card_image_of_injective E_B (Sym2.map.injective f.injective)).symm
      _ ≤ #target := card_le_card hE_B_img
      _ = 1 := htarget_card
  omega

/-- The `Fin n` extremal graph `extremalC6FinGraph n` contains no copy of `cycleGraph 8`
whenever `5 ≤ n`. -/
theorem free_cycleGraph_eight_extremalC6FinGraph {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph 8).Free (extremalC6FinGraph n) :=
  (free_congr_right (extremalC6GraphIsoFin n hn)).mp
    (free_cycleGraph_eight_extremalC6Graph n)

end C8Freeness

/-! ### Concrete benchmark witnesses -/

section Witnesses

/-- Concrete benchmark witness at $n = 6$: `extremalC6Graph 6` has 6 vertices, is connected,
has minimum degree 3, has 13 edges, and is $C_8$-free, while $R(6) = 18$. -/
theorem extremalC6Graph_six_witness :
    Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ Fin (6 - 5))) = 6 ∧
    (extremalC6Graph 6).Connected ∧
    (extremalC6Graph 6).minDegree = 3 ∧
    #(extremalC6Graph 6).edgeFinset = 13 ∧
    (cycleGraph 8).Free (extremalC6Graph 6) ∧
    benchmarkC6Count 6 = 18 :=
  ⟨card_extremalC6Graph_verts (by omega), connected_extremalC6Graph 6,
    minDegree_extremalC6Graph (by omega), card_edgeFinset_extremalC6Graph (by omega),
    free_cycleGraph_eight_extremalC6Graph 6, benchmarkC6Count_six⟩

/-- Concrete benchmark witness for `extremalC6FinGraph 6`: connected, 13 edges, $C_8$-free, and
satisfying the cubic polynomial expansion for $R(6) = 18$. -/
theorem extremalC6FinGraph_six_witness :
    (extremalC6FinGraph 6).Connected ∧
    #(extremalC6FinGraph 6).edgeFinset = 13 ∧
    (cycleGraph 8).Free (extremalC6FinGraph 6) ∧
    (benchmarkC6Count 6 : ℤ) = (6 : ℤ) ^ 3 - 12 * 6 ^ 2 + 59 * 6 - 120 :=
  ⟨connected_extremalC6FinGraph (by omega), card_edgeFinset_extremalC6FinGraph (by omega),
    free_cycleGraph_eight_extremalC6FinGraph (by omega), benchmarkC6Count_eq_poly (by omega)⟩

end Witnesses

end Papers.arxiv_2607_03856
