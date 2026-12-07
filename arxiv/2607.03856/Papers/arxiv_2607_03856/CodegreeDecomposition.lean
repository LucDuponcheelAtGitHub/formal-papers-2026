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

public import PaperLib.Combinatorics.ExtremalGraphTheory.CodegreeGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finset.Sort

import PaperLib.Combinatorics.ExtremalGraphTheory.OctagonFourCycle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Codegree Decomposition and Alternating-Triple Charging for `C_6` in `C_8`-Free Graphs

This module formalizes Section 2.0 of Zian Chen and Jinghua Deng, "The exact generalized Turán
number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`), establishing the basic codegree
bounds (Lemma 2.3), the canonical charging of six-cycles to alternating triples, Equation (2),
and the classification of triples into $i$-fat triples ($i \in \{0, 1, 2, 3\}$) with respect
to the linear-codegree threshold graph.

## Main declarations

* `Papers.arxiv_2607_03856.pairCodegree`: pair codegree $d(u, v) = |N(u) \cap N(v)|$ in a
  finite simple graph, with symmetry and cardinality bounds.
* `Papers.arxiv_2607_03856.fatGraph`: the real-threshold codegree graph
  $\tilde{G}_L = G.\mathrm{codegreeGraph}\lceil L \rceil$.
* `Papers.arxiv_2607_03856.card_edgeFinset_le_of_free_cycleGraph_eight`,
  `Papers.arxiv_2607_03856.exists_sum_sq_pairCodegree_le_of_free_cycleGraph_eight`,
  `Papers.arxiv_2607_03856.exists_sum_lt_sq_pairCodegree_le_of_free_cycleGraph_eight`,
  `Papers.arxiv_2607_03856.twelve_mul_copyCount_cycleGraph_six_eq_labelledCopyCount`,
  `Papers.arxiv_2607_03856.twelve_mul_copyCount_cycleGraph_six_le_sum_codegree`,
  `Papers.arxiv_2607_03856.copyCount_cycleGraph_six_le_of_sum_sq_codegree`,
  `Papers.arxiv_2607_03856.exists_copyCount_cycleGraph_six_le_of_free_cycleGraph_eight`,
  `Papers.arxiv_2607_03856.free_cycleGraph_four_fatGraph_of_eight_le`,
  `Papers.arxiv_2607_03856.exists_free_cycleGraph_four_fatGraph_linear`,
  `Papers.arxiv_2607_03856.card_edgeFinset_fatGraph_le_of_sum_sq_codegree`,
  `Papers.arxiv_2607_03856.exists_card_edgeFinset_fatGraph_linear_le`,
  `Papers.arxiv_2607_03856.card_commonNeighbors_four_le_three`: Lemma 2.3 (`lem:basic`),
  including the $O(n^{5/4})$ edge bound, the $O(n^2)$ quadratic codegree sum, the $O(n^3)$
  upper bound on $C_6$ copies via Cauchy--Schwarz, $C_4$-freeness of $\tilde{G}_K$ ($K \ge 8$)
  and $\tilde{G}_{\rho n}$ (large $n$), the $O_\rho(1)$ edge bound on $\tilde{G}_{\rho n}$, and
  the four-vertex common-neighbor bound.
* `Papers.arxiv_2607_03856.tripleAvgCodegree`,
  `Papers.arxiv_2607_03856.tripleProdCodegree`,
  `Papers.arxiv_2607_03856.altTriplePair`,
  `Papers.arxiv_2607_03856.chargedTriple`,
  `Papers.arxiv_2607_03856.chargedCount`,
  `Papers.arxiv_2607_03856.sum_chargedCount_eq_copyCount`,
  `Papers.arxiv_2607_03856.chargedCount_le_tripleProdCodegree`,
  `Papers.arxiv_2607_03856.chargedCount_le_tripleAvgCodegree_cube`: canonical charging of
  six-cycles to alternating triples and Equation (2) (`eq:charge`).
* `Papers.arxiv_2607_03856.fatEdgeCountIn`, `Papers.arxiv_2607_03856.IsIFat`: $i$-fat
  triples ($i = 0, 1, 2, 3$) with respect to $\tilde{G}_L$.

## Source correspondence

Corresponds to Section 2.0 (before Subsection 2.1) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`):
Lemma 2.3, alternating triples, the charging function $F^\#(S)$,
Equation (2), and $i$-fat triples. Verified under the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### 1. Pair Codegree and Threshold Fat Graph -/

section PairCodegreeAndFatGraph

/-- The pair codegree $d_G(u, v) = |N_G(u) \cap N_G(v)|$ of two vertices in a finite graph. -/
@[expose] def pairCodegree {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : ℕ :=
  #(G.neighborFinset u ∩ G.neighborFinset v)

/-- Definitional unfolding of `pairCodegree`. -/
theorem pairCodegree_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    pairCodegree G u v = #(G.neighborFinset u ∩ G.neighborFinset v) := rfl

/-- Pair codegree is symmetric in its two vertex arguments. -/
theorem pairCodegree_comm {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    pairCodegree G u v = pairCodegree G v u := by
  simp only [pairCodegree_def, Finset.inter_comm]

/-- On finite graphs, `#(G.neighborFinset u ∩ G.neighborFinset v)` simplifies to
`pairCodegree G u v`. -/
@[simp]
theorem card_neighborFinset_inter_eq_pairCodegree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    #(G.neighborFinset u ∩ G.neighborFinset v) = pairCodegree G u v := rfl

/-- On finite graphs, `(G.commonNeighbors u v).ncard` equals `pairCodegree G u v`. -/
theorem ncard_commonNeighbors_eq_pairCodegree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    (G.commonNeighbors u v).ncard = pairCodegree G u v :=
  ncard_commonNeighbors_eq_card_neighborFinset_inter G u v

/-- Any two vertices have at most `Fintype.card V` common neighbors. -/
theorem pairCodegree_le_card {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    pairCodegree G u v ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- The real-threshold codegree graph $\tilde{G}_L$ joining distinct vertices $u \ne v$ whenever
their common neighborhood has size at least $L$. -/
@[expose] noncomputable def fatGraph {V : Type*} (G : SimpleGraph V) (L : ℝ) : SimpleGraph V :=
  G.codegreeGraph (Nat.ceil L)

/-- Definitional unfolding of `fatGraph`. -/
theorem fatGraph_def {V : Type*} (G : SimpleGraph V) (L : ℝ) :
    fatGraph G L = G.codegreeGraph (Nat.ceil L) := rfl

/-- Adjacency characterization for `fatGraph G L`. -/
@[simp, grind =]
theorem fatGraph_adj {V : Type*} {G : SimpleGraph V} {L : ℝ} {u v : V} :
    (fatGraph G L).Adj u v ↔ u ≠ v ∧ L ≤ ((G.commonNeighbors u v).ncard : ℝ) := by
  rw [fatGraph_def, codegreeGraph_adj, Nat.ceil_le]

/-- Adjacency characterization for `fatGraph G L` on finite graphs in terms of `pairCodegree`. -/
theorem fatGraph_adj_iff_pairCodegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℝ} {u v : V} :
    (fatGraph G L).Adj u v ↔ u ≠ v ∧ L ≤ (pairCodegree G u v : ℝ) := by
  rw [fatGraph_adj, ncard_commonNeighbors_eq_pairCodegree]

/-- Decidable adjacency instance for `fatGraph G L` on finite decidable graphs. -/
noncomputable instance instDecidableRelFatGraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℝ) :
    DecidableRel (fatGraph G L).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ L ≤ (pairCodegree G u v : ℝ))
    (fatGraph_adj_iff_pairCodegree).symm

end PairCodegreeAndFatGraph

/-! ### 2. Lemma 2.3 (`lem:basic`): Edge, Copy-Count, and Codegree Estimates -/

section LemmaBasic

/-- Edge bound in Lemma 2.3: every finite $C_8$-free graph on $n$ vertices has at most
$72 n^{5/4}$ edges. -/
theorem card_edgeFinset_le_of_free_cycleGraph_eight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hfree : (cycleGraph 8).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 72 * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 4) := by
  have h := SimpleGraph.card_edgeFinset_le_of_free_cycleGraph_two_mul (k := 4) (by omega) hfree
  norm_num at h
  exact h

private def cycleSixRot (k : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toFun i := k + i
  invFun i := i - k
  left_inv i := add_sub_cancel_left k i
  right_inv i := add_sub_cancel k i
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, cycleGraph_adj, add_sub_add_left_eq_sub]

private def cycleSixRefl (k : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toFun i := k - i
  invFun i := k - i
  left_inv i := sub_sub_cancel k i
  right_inv i := sub_sub_cancel k i
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, cycleGraph_adj, sub_sub_sub_cancel_left, or_comm]

private lemma cycleSix_iso_eq_of_zero_one (e₁ e₂ : cycleGraph 6 ≃g cycleGraph 6)
    (h0 : e₁ 0 = e₂ 0) (h1 : e₁ 1 = e₂ 1) : e₁ = e₂ := by
  have step : ∀ a b c : Fin 6, (cycleGraph 6).Adj a b → (cycleGraph 6).Adj b c → a ≠ c →
      e₁ a = e₂ a → e₁ b = e₂ b → e₁ c = e₂ c := by
    intro a b c hab hbc hac ha hb
    have h1c : (cycleGraph 6).Adj (e₂ b) (e₁ c) := hb ▸ e₁.map_rel_iff.mpr hbc
    have h2c : (cycleGraph 6).Adj (e₂ b) (e₂ c) := e₂.map_rel_iff.mpr hbc
    have hne1 : e₁ c ≠ e₂ a := ha ▸ e₁.injective.ne hac.symm
    have hne2 : e₂ c ≠ e₂ a := e₂.injective.ne hac.symm
    have hmem1 : e₁ c ∈ ({e₂ b - 1, e₂ b + 1} : Set (Fin 6)) := by
      rw [← cycleGraph_neighborSet]; exact h1c
    have hmem2 : e₂ c ∈ ({e₂ b - 1, e₂ b + 1} : Set (Fin 6)) := by
      rw [← cycleGraph_neighborSet]; exact h2c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
    rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2'
    · exact h1'.trans h2'.symm
    · exfalso
      have h2a : e₂ a ∈ ({e₂ b - 1, e₂ b + 1} : Set (Fin 6)) := by
        rw [← cycleGraph_neighborSet]; exact (e₂.map_rel_iff.mpr hab).symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
      rcases h2a with ha' | ha'
      · exact hne1 (h1'.trans ha'.symm)
      · exact hne2 (h2'.trans ha'.symm)
    · exfalso
      have h2a : e₂ a ∈ ({e₂ b - 1, e₂ b + 1} : Set (Fin 6)) := by
        rw [← cycleGraph_neighborSet]; exact (e₂.map_rel_iff.mpr hab).symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2a
      rcases h2a with ha' | ha'
      · exact hne2 (h2'.trans ha'.symm)
      · exact hne1 (h1'.trans ha'.symm)
    · exact h1'.trans h2'.symm
  have h2 : e₁ 2 = e₂ 2 := step 0 1 2 (by decide) (by decide) (by decide) h0 h1
  have h3 : e₁ 3 = e₂ 3 := step 1 2 3 (by decide) (by decide) (by decide) h1 h2
  have h4 : e₁ 4 = e₂ 4 := step 2 3 4 (by decide) (by decide) (by decide) h2 h3
  have h5 : e₁ 5 = e₂ 5 := step 3 4 5 (by decide) (by decide) (by decide) h3 h4
  refine RelIso.ext fun i ↦ ?_
  fin_cases i <;> assumption

private lemma cycleSix_iso_classification (e : cycleGraph 6 ≃g cycleGraph 6) :
    (∃ k : Fin 6, e = cycleSixRot k) ∨ (∃ k : Fin 6, e = cycleSixRefl k) := by
  have hadj : (cycleGraph 6).Adj (e 0) (e 1) :=
    e.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr rfl))
  rcases cycleGraph_adj.mp hadj with h | h
  · right
    refine ⟨e 0, cycleSix_iso_eq_of_zero_one e (cycleSixRefl (e 0)) ?_ ?_⟩
    · simp [cycleSixRefl]
    · change e 1 = e 0 - 1
      calc e 1 = e 0 - (e 0 - e 1) := (sub_sub_self (e 0) (e 1)).symm
        _ = e 0 - 1 := by rw [h]
  · left
    refine ⟨e 0, cycleSix_iso_eq_of_zero_one e (cycleSixRot (e 0)) ?_ ?_⟩
    · simp [cycleSixRot]
    · change e 1 = e 0 + 1
      calc e 1 = (e 1 - e 0) + e 0 := (sub_add_cancel (e 1) (e 0)).symm
        _ = e 0 + 1 := by rw [h, add_comm]

private lemma subgraph_map_iso_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (G' : G.Subgraph) (e : H ≃g G'.coe) :
    Subgraph.map (G'.hom.comp e.toHom) ⊤ = G' := by
  ext u v
  · simp only [Subgraph.map_verts, Set.mem_image]
    constructor
    · rintro ⟨w, _, rfl⟩
      exact (e w).2
    · intro hu
      exact ⟨e.symm ⟨u, hu⟩, trivial, by simp⟩
  · simp only [Subgraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact (e.map_rel_iff.mpr hab).coe
    · intro huv
      have hu : u ∈ G'.verts := G'.edge_vert huv
      have hv : v ∈ G'.verts := G'.edge_vert huv.symm
      refine ⟨e.symm ⟨u, hu⟩, e.symm ⟨v, hv⟩, e.symm.map_rel_iff.mpr huv, ?_, ?_⟩
      · simp
      · simp

private def homInjToCopyEquiv {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W} :
    {φ : F →g G // Function.Injective φ} ≃ Copy F G where
  toFun φ := ⟨φ.1, φ.2⟩
  invFun f := ⟨f.toHom, f.injective'⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_homInj_eq_labelledCopyCount {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    Nat.card {φ : F →g G // Function.Injective φ} = G.labelledCopyCount F := by
  classical
  rw [labelledCopyCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr homInjToCopyEquiv

/-- Double-counting relation between unoriented and labelled copies of $C_6$ in a finite graph:
$12 \cdot \mathrm{N}(C_6, G)$ equals the number of injective homomorphisms $C_6 \to G$. -/
theorem twelve_mul_copyCount_cycleGraph_six_eq_labelledCopyCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    12 * G.copyCount (cycleGraph 6) = G.labelledCopyCount (cycleGraph 6) :=
  (G.labelledCopyCount_cycleGraph_eq (by decide : 3 ≤ 6)).symm

private lemma fin6_ne_02 : (0 : Fin 6) ≠ 2 := by decide
private lemma fin6_ne_24 : (2 : Fin 6) ≠ 4 := by decide
private lemma fin6_ne_40 : (4 : Fin 6) ≠ 0 := by decide

private lemma ite_and_one_zero (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℕ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma sum_ite_ne_mem_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    (∑ x : V, if a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b then 1 else 0) =
      if a ≠ b then pairCodegree G a b else 0 := by
  by_cases hab : a ≠ b
  · rw [← Finset.card_filter, ite_eq_left hab, pairCodegree_def]
    congr 1
    ext x
    simp [hab]
  · simp [hab]

/-- Upper bound on $12 \cdot \mathrm{N}(C_6, G)$ in Lemma 2.3 by the trace of the cubed
off-diagonal codegree matrix $\sum_{a,b,c} B_{ab} B_{bc} B_{ca}$. -/
theorem twelve_mul_copyCount_cycleGraph_six_le_sum_codegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    12 * G.copyCount (cycleGraph 6) ≤
      ∑ a : V, ∑ b : V, ∑ c : V,
        (if a ≠ b then pairCodegree G a b else 0) *
        (if b ≠ c then pairCodegree G b c else 0) *
        (if c ≠ a then pairCodegree G c a else 0) := by
  rw [twelve_mul_copyCount_cycleGraph_six_eq_labelledCopyCount,
    ← card_homInj_eq_labelledCopyCount]
  let P : (V × V × V) × (V × V × V) → Prop := fun t ↦
    (t.1.1 ≠ t.1.2.1 ∧ t.2.1 ∈ G.neighborFinset t.1.1 ∩ G.neighborFinset t.1.2.1) ∧
    (t.1.2.1 ≠ t.1.2.2 ∧ t.2.2.1 ∈ G.neighborFinset t.1.2.1 ∩ G.neighborFinset t.1.2.2) ∧
    (t.1.2.2 ≠ t.1.1 ∧ t.2.2.2 ∈ G.neighborFinset t.1.2.2 ∩ G.neighborFinset t.1.1)
  let emb : {φ : cycleGraph 6 →g G // Function.Injective φ} →
      {t : (V × V × V) × (V × V × V) // P t} := fun φ ↦
    ⟨((φ.1 0, φ.1 2, φ.1 4), (φ.1 1, φ.1 3, φ.1 5)), by
      simp only [P, Finset.mem_inter, G.mem_neighborFinset]
      exact ⟨⟨φ.2.ne fin6_ne_02,
          φ.1.map_rel (cycleGraph_adj.mpr (Or.inr rfl)),
          φ.1.map_rel (cycleGraph_adj.mpr (Or.inl rfl))⟩,
        ⟨φ.2.ne fin6_ne_24,
          φ.1.map_rel (cycleGraph_adj.mpr (Or.inr rfl)),
          φ.1.map_rel (cycleGraph_adj.mpr (Or.inl rfl))⟩,
        ⟨φ.2.ne fin6_ne_40,
          φ.1.map_rel (cycleGraph_adj.mpr (Or.inr rfl)),
          φ.1.map_rel (cycleGraph_adj.mpr (Or.inl rfl))⟩⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro φ₁ φ₂ h
    have hval := congrArg Subtype.val h
    simp only [emb, Prod.mk.injEq] at hval
    rcases hval with ⟨⟨h0, h2, h4⟩, ⟨h1, h3, h5⟩⟩
    refine Subtype.ext (RelHom.ext fun i ↦ ?_)
    fin_cases i <;> assumption
  have hcard_le : Nat.card {φ : cycleGraph 6 →g G // Function.Injective φ} ≤
      #(Finset.univ.filter P) := by
    calc Nat.card {φ : cycleGraph 6 →g G // Function.Injective φ}
        ≤ Nat.card {t : (V × V × V) × (V × V × V) // P t} :=
          Nat.card_le_card_of_injective emb hemb_inj
      _ = Fintype.card {t : (V × V × V) × (V × V × V) // P t} := Nat.card_eq_fintype_card
      _ = #(Finset.univ.filter P) := Fintype.card_subtype P
  have hsum_eq : #(Finset.univ.filter P) =
      ∑ a : V, ∑ b : V, ∑ c : V,
        (if a ≠ b then pairCodegree G a b else 0) *
        (if b ≠ c then pairCodegree G b c else 0) *
        (if c ≠ a then pairCodegree G c a else 0) := by
    rw [Finset.card_filter]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    have hfactor : ∀ x y z : V,
        (if P ((a, (b, c)), (x, (y, z))) then (1 : ℕ) else 0) =
          (if a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b then 1 else 0) *
          (if b ≠ c ∧ y ∈ G.neighborFinset b ∩ G.neighborFinset c then 1 else 0) *
          (if c ≠ a ∧ z ∈ G.neighborFinset c ∩ G.neighborFinset a then 1 else 0) := by
      intro x y z
      dsimp only [P]
      rw [ite_and_one_zero (a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b),
        ite_and_one_zero (b ≠ c ∧ y ∈ G.neighborFinset b ∩ G.neighborFinset c), mul_assoc]
    calc ∑ x : V, ∑ y : V, ∑ z : V, (if P ((a, (b, c)), (x, (y, z))) then (1 : ℕ) else 0)
        = ∑ x : V, ∑ y : V, ∑ z : V,
            (if a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b then 1 else 0) *
            (if b ≠ c ∧ y ∈ G.neighborFinset b ∩ G.neighborFinset c then 1 else 0) *
            (if c ≠ a ∧ z ∈ G.neighborFinset c ∩ G.neighborFinset a then 1 else 0) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
            Finset.sum_congr rfl fun z _ ↦ hfactor x y z
      _ = ∑ x : V, ∑ y : V,
            ((if a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b then 1 else 0) *
              (if b ≠ c ∧ y ∈ G.neighborFinset b ∩ G.neighborFinset c then 1 else 0)) *
            (∑ z : V, if c ≠ a ∧ z ∈ G.neighborFinset c ∩ G.neighborFinset a then 1 else 0) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
            (Finset.mul_sum _ _ _).symm
      _ = (∑ x : V, ∑ y : V,
            (if a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b then 1 else 0) *
              (if b ≠ c ∧ y ∈ G.neighborFinset b ∩ G.neighborFinset c then 1 else 0)) *
            (∑ z : V, if c ≠ a ∧ z ∈ G.neighborFinset c ∩ G.neighborFinset a then 1 else 0) :=
          (Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm).trans
            (Finset.sum_mul _ _ _).symm
      _ = ((∑ x : V, if a ≠ b ∧ x ∈ G.neighborFinset a ∩ G.neighborFinset b then 1 else 0) *
            (∑ y : V, if b ≠ c ∧ y ∈ G.neighborFinset b ∩ G.neighborFinset c then 1 else 0)) *
            (∑ z : V, if c ≠ a ∧ z ∈ G.neighborFinset c ∩ G.neighborFinset a then 1 else 0) :=
          congrArg (· * _) (Finset.sum_mul_sum _ _ _ _).symm
      _ = (if a ≠ b then pairCodegree G a b else 0) *
            (if b ≠ c then pairCodegree G b c else 0) *
            (if c ≠ a then pairCodegree G c a else 0) := by
          rw [sum_ite_ne_mem_inter, sum_ite_ne_mem_inter, sum_ite_ne_mem_inter]
  exact hcard_le.trans_eq hsum_eq

/-- Copy bound in Lemma 2.3 via Cauchy--Schwarz: if the squared off-diagonal codegrees sum to at
most $C_2 n^2$, then $\mathrm{N}(C_6, G) \le (C_2^{3/2} / 12) n^3$. -/
theorem copyCount_cycleGraph_six_le_of_sum_sq_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hsq : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 ≤
      C₂ * (Fintype.card V : ℝ) ^ 2) :
    (G.copyCount (cycleGraph 6) : ℝ) ≤
      (C₂ ^ ((3 : ℝ) / 2) / 12) * (Fintype.card V : ℝ) ^ 3 := by
  let B : V → V → ℝ := fun u v ↦ if u ≠ v then (pairCodegree G u v : ℝ) else 0
  have hB_nonneg : ∀ u v, 0 ≤ B u v := by
    intro u v
    dsimp only [B]
    split_ifs <;> positivity
  have hB_symm : ∀ u v, B u v = B v u := by
    intro u v
    dsimp only [B]
    by_cases huv : u ≠ v
    · simp [huv, huv.symm, pairCodegree_comm]
    · simp [huv, show ¬ v ≠ u from fun h ↦ huv h.symm]
  let S : ℝ := ∑ u : V, ∑ v : V, B u v ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_eq : S = ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hdiag : B u u ^ 2 = 0 := by simp [B]
    rw [hdiag, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    simp [B, huv]
  have hS_le : S ≤ C₂ * (Fintype.card V : ℝ) ^ 2 := hS_eq ▸ hsq
  let T : ℝ := ∑ a : V, ∑ b : V, ∑ c : V, B a b * B b c * B c a
  have hT_nonneg : 0 ≤ T :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by
        have := hB_nonneg ‹_› ‹_›
        positivity
  have hT_rewrite : T =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)),
        B p.2 p.1 * (∑ b : V, B p.1 b * B b p.2) := by
    rw [Finset.sum_product]
    dsimp only [T]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hcs1 : T ^ 2 ≤
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)), B p.2 p.1 ^ 2) *
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)),
        (∑ b : V, B p.1 b * B b p.2) ^ 2) := by
    rw [hT_rewrite]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfac1 : (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)), B p.2 p.1 ^ 2) = S := by
    rw [Finset.sum_product, Finset.sum_comm]
  have hfac2 :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)),
        (∑ b : V, B p.1 b * B b p.2) ^ 2) ≤ S ^ 2 := by
    rw [Finset.sum_product]
    calc ∑ a : V, ∑ c : V, (∑ b : V, B a b * B b c) ^ 2
        ≤ ∑ a : V, ∑ c : V, (∑ b : V, B a b ^ 2) * (∑ b : V, B b c ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ B a b) (fun b ↦ B b c)
      _ = S * S := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
      _ = S ^ 2 := (sq S).symm
  have hT_sq : T ^ 2 ≤ S ^ 3 := by
    calc T ^ 2 ≤ S * S ^ 2 := by
          rw [hfac1] at hcs1
          exact hcs1.trans (mul_le_mul_of_nonneg_left hfac2 hS_nonneg)
      _ = S ^ 3 := by ring
  let n : ℝ := Fintype.card V
  have hS_cube : S ^ 3 ≤ (C₂ * n ^ 2) ^ 3 :=
    pow_le_pow_left₀ hS_nonneg hS_le 3
  let R : ℝ := C₂ ^ ((3 : ℝ) / 2) * n ^ 3
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (C₂ * n ^ 2) ^ 3 := by
    dsimp only [R]
    have hC_pow : (C₂ ^ ((3 : ℝ) / 2)) ^ 2 = C₂ ^ 3 := by
      rw [← Real.rpow_natCast (C₂ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hC₂]
      norm_num
    calc (C₂ ^ ((3 : ℝ) / 2) * n ^ 3) ^ 2
        = (C₂ ^ ((3 : ℝ) / 2)) ^ 2 * (n ^ 3) ^ 2 := by ring
      _ = C₂ ^ 3 * (n ^ 3) ^ 2 := by rw [hC_pow]
      _ = (C₂ * n ^ 2) ^ 3 := by ring
  have hT_le_R : T ≤ R := by
    nlinarith [sq_nonneg (R - T)]
  have hcopy_le_T : 12 * (G.copyCount (cycleGraph 6) : ℝ) ≤ T := by
    have hnat := twelve_mul_copyCount_cycleGraph_six_le_sum_codegree G
    have hcast : ((12 * G.copyCount (cycleGraph 6) : ℕ) : ℝ) ≤
        ((∑ a : V, ∑ b : V, ∑ c : V,
          (if a ≠ b then pairCodegree G a b else 0) *
          (if b ≠ c then pairCodegree G b c else 0) *
          (if c ≠ a then pairCodegree G c a else 0) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    exact hcast
  dsimp only [R, n] at hT_le_R
  linarith

/-- In Lemma 2.3, $\tilde{G}_L$ is $C_4$-free whenever $G$ is $C_8$-free and $L \ge 8$. -/
theorem free_cycleGraph_four_fatGraph_of_eight_le {V : Type*} {G : SimpleGraph V}
    (hfree : (cycleGraph 8).Free G) {L : ℝ} (hL : 8 ≤ L) :
    (cycleGraph 4).Free (fatGraph G L) := by
  have ht : 8 ≤ Nat.ceil L := by
    exact_mod_cast hL.trans (Nat.le_ceil L)
  exact SimpleGraph.free_cycleGraph_four_codegreeGraph hfree ht

/-- Edge bound on $\tilde{G}_{\rho n}$ in Lemma 2.3: if the squared off-diagonal codegrees sum
to at most $C_2 n^2$ ($C_2 \ge 0$) and $\rho > 0$, then
$|E(\tilde{G}_{\rho n})| \le C_2 / (2\rho^2)$. -/
theorem card_edgeFinset_fatGraph_le_of_sum_sq_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ρ C₂ : ℝ} (hρ : 0 < ρ) (hC₂ : 0 ≤ C₂)
    (hsq : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 ≤
      C₂ * (Fintype.card V : ℝ) ^ 2) :
    ((fatGraph G (ρ * (Fintype.card V : ℝ))).edgeFinset.card : ℝ) ≤ C₂ / (2 * ρ ^ 2) := by
  by_cases hn0 : Fintype.card V = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hemp_edge : IsEmpty (fatGraph G (ρ * (Fintype.card V : ℝ))).edgeSet := inferInstance
    have hzero : (fatGraph G (ρ * (Fintype.card V : ℝ))).edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [hzero, Nat.cast_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn0
    let F := fatGraph G (ρ * (Fintype.card V : ℝ))
    have hdeg_sum :
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, (if F.Adj u v then (1 : ℝ) else 0) =
          2 * (F.edgeFinset.card : ℝ) := by
      have h1 : ∀ u : V,
          (∑ v ∈ Finset.univ.erase u, (if F.Adj u v then (1 : ℝ) else 0)) =
            (F.degree u : ℝ) := by
        intro u
        rw [← F.card_neighborFinset_eq_degree u]
        have hsub : F.neighborFinset u = (Finset.univ.erase u).filter fun v ↦ F.Adj u v := by
          ext v
          simp only [F.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true]
          exact ⟨fun h ↦ ⟨(F.ne_of_adj h).symm, h⟩, fun h ↦ h.2⟩
        rw [hsub, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      simp_rw [h1]
      exact_mod_cast F.sum_degrees_eq_twice_card_edges
    have hterm_le : ∀ u : V, ∀ v ∈ Finset.univ.erase u,
        (if F.Adj u v then (ρ * (Fintype.card V : ℝ)) ^ 2 else 0) ≤
          (pairCodegree G u v : ℝ) ^ 2 := by
      intro u v _
      by_cases hadj : F.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hcd : ρ * (Fintype.card V : ℝ) ≤ (pairCodegree G u v : ℝ) :=
          (fatGraph_adj_iff_pairCodegree.mp hadj).2
        exact pow_le_pow_left₀ (by positivity) hcd 2
      · simp only [hadj, ↓reduceIte]
        positivity
    have hbound :
        2 * (F.edgeFinset.card : ℝ) * (ρ * (Fintype.card V : ℝ)) ^ 2 ≤
          C₂ * (Fintype.card V : ℝ) ^ 2 := by
      calc 2 * (F.edgeFinset.card : ℝ) * (ρ * (Fintype.card V : ℝ)) ^ 2
          = (∑ u : V, ∑ v ∈ Finset.univ.erase u, (if F.Adj u v then (1 : ℝ) else 0)) *
              (ρ * (Fintype.card V : ℝ)) ^ 2 := by rw [hdeg_sum]
        _ = ∑ u : V, ∑ v ∈ Finset.univ.erase u,
              (if F.Adj u v then (ρ * (Fintype.card V : ℝ)) ^ 2 else 0) := by
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
        _ ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum (hterm_le u)
        _ ≤ C₂ * (Fintype.card V : ℝ) ^ 2 := hsq
    have hden_pos : 0 < 2 * ρ ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hn_sq_pos : 0 < (Fintype.card V : ℝ) ^ 2 := by positivity
    have hmul :
        (F.edgeFinset.card : ℝ) * (2 * ρ ^ 2) * (Fintype.card V : ℝ) ^ 2 ≤
          C₂ * (Fintype.card V : ℝ) ^ 2 := by
      linarith [show 2 * (F.edgeFinset.card : ℝ) * (ρ * (Fintype.card V : ℝ)) ^ 2 =
        (F.edgeFinset.card : ℝ) * (2 * ρ ^ 2) * (Fintype.card V : ℝ) ^ 2 by ring]
    exact le_of_mul_le_mul_right hmul hn_sq_pos

/-- Final assertion of Lemma 2.3: any four pairwise distinct vertices in a finite $C_8$-free
graph have at most $3$ common neighbors. -/
theorem card_commonNeighbors_four_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {x₁ x₂ x₃ x₄ : V} (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₁₄ : x₁ ≠ x₄)
    (hx₂₃ : x₂ ≠ x₃) (hx₂₄ : x₂ ≠ x₄) (hx₃₄ : x₃ ≠ x₄) :
    #(G.neighborFinset x₁ ∩ G.neighborFinset x₂ ∩
      G.neighborFinset x₃ ∩ G.neighborFinset x₄) ≤ 3 :=
  SimpleGraph.card_commonNeighbors_four_le_three_of_free_cycleGraph_eight
    hfree hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄

/-- Quadratic codegree sum in Lemma 2.3 (`lem:basic`): there exists $C_2 > 0$ such that every
finite $C_8$-free graph $G$ on $n$ vertices satisfies $\sum_{u \ne v} d(u, v)^2 \le C_2 n^2$. -/
theorem exists_sum_sq_pairCodegree_le_of_free_cycleGraph_eight.{u} :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 ≤
          C₂ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hsq⟩ := SimpleGraph.exists_sum_sq_codegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨C₂, hC₂_pos, fun {V} _ _ G _ hfree ↦ ?_⟩
  simpa only [card_neighborFinset_inter_eq_pairCodegree] using hsq G hfree

/-- Unordered quadratic codegree sum in Lemma 2.3 (`lem:basic`): there exists $C_2 > 0$ such
that every finite linearly ordered $C_8$-free graph $G$ on $n$ vertices satisfies
$\sum_{u < v} d(u, v)^2 \le C_2 n^2$. -/
theorem exists_sum_lt_sq_pairCodegree_le_of_free_cycleGraph_eight.{u} :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), (pairCodegree G u v : ℝ) ^ 2 ≤
          C₂ * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hsq⟩ := exists_sum_sq_pairCodegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨C₂, hC₂_pos, fun {V} _ _ G _ hfree ↦ ?_⟩
  have hsub :
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), (pairCodegree G u v : ℝ) ^ 2 ≤
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro v hv
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.ne', Finset.mem_univ v⟩
    · intro v _ _
      exact sq_nonneg _
  exact hsub.trans (hsq G hfree)

/-- Unconditional $O(n^3)$ copy bound in Lemma 2.3 (`lem:basic`): there exists $C > 0$ such
that every finite $C_8$-free graph $G$ on $n$ vertices satisfies $\mathrm{N}(C_6, G) \le C n^3$. -/
theorem exists_copyCount_cycleGraph_six_le_of_free_cycleGraph_eight.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (cycleGraph 8).Free G →
        (G.copyCount (cycleGraph 6) : ℝ) ≤ C * (Fintype.card V : ℝ) ^ 3 := by
  obtain ⟨C₂, hC₂_pos, hsq⟩ := exists_sum_sq_pairCodegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨C₂ ^ ((3 : ℝ) / 2) / 12, by positivity, fun {V} _ G hfree ↦ ?_⟩
  classical
  exact copyCount_cycleGraph_six_le_of_sum_sq_codegree G hC₂_pos.le (hsq G hfree)

/-- In Lemma 2.3 (`lem:basic`), for every fixed $\rho > 0$, $\tilde{G}_{\rho n}$ is $C_4$-free
for all sufficiently large $n$. -/
theorem exists_free_cycleGraph_four_fatGraph_linear.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      N₀ ≤ Fintype.card V → (cycleGraph 8).Free G →
      (cycleGraph 4).Free (fatGraph G (ρ * (Fintype.card V : ℝ))) := by
  refine ⟨Nat.ceil (8 / ρ), fun {V} _ G hN hfree ↦ ?_⟩
  have hn : 8 / ρ ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hL : 8 ≤ ρ * (Fintype.card V : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn hρ.le
    rwa [mul_div_cancel₀ _ hρ.ne'] at hmul
  exact free_cycleGraph_four_fatGraph_of_eight_le hfree hL

/-- Unconditional $O_\rho(1)$ edge bound on $\tilde{G}_{\rho n}$ in Lemma 2.3 (`lem:basic`): for
every $\rho > 0$, there exists $C_\rho > 0$ such that every finite $C_8$-free graph $G$ on $n$
vertices satisfies $|E(\tilde{G}_{\rho n})| \le C_\rho$. -/
theorem exists_card_edgeFinset_fatGraph_linear_le.{u} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        [Fintype (fatGraph G (ρ * (Fintype.card V : ℝ))).edgeSet],
        (cycleGraph 8).Free G →
        ((fatGraph G (ρ * (Fintype.card V : ℝ))).edgeFinset.card : ℝ) ≤ C := by
  obtain ⟨C₂, hC₂_pos, hsq⟩ := exists_sum_sq_pairCodegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨C₂ / (2 * ρ ^ 2), by positivity, fun {V} _ G _ hfree ↦ ?_⟩
  classical
  convert card_edgeFinset_fatGraph_le_of_sum_sq_codegree G hρ hC₂_pos.le (hsq G hfree)

end LemmaBasic

/-! ### 3. Alternating Triples, Charging Scheme, and Equation (2) (`eq:charge`) -/

section ChargingScheme

/-- Average pair codegree $\mu(S) = \frac{1}{6} \sum_{(u,v) \in S^{\mathrm{offDiag}}} d(u, v)$
of a vertex set $S$, equal to $(d(u,v) + d(v,w) + d(w,u))/3$ when $S = \{u, v, w\}$ has size $3$. -/
@[expose] noncomputable def tripleAvgCodegree {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (∑ p ∈ S.offDiag, (pairCodegree G p.1 p.2 : ℝ)) / 6

/-- Definitional unfolding of `tripleAvgCodegree`. -/
theorem tripleAvgCodegree_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) :
    tripleAvgCodegree G S = (∑ p ∈ S.offDiag, (pairCodegree G p.1 p.2 : ℝ)) / 6 := rfl

/-- Product of the pair codegrees across the unordered pairs of distinct vertices in $S$,
equal to $d(u, v) d(v, w) d(w, u)$ when $S = \{u, v, w\}$ has size $3$. -/
@[expose] def tripleProdCodegree {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∏ e ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag),
    Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e

/-- Definitional unfolding of `tripleProdCodegree`. -/
theorem tripleProdCodegree_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) :
    tripleProdCodegree G S =
      ∏ e ∈ S.sym2.filter (fun e ↦ ¬ e.IsDiag),
        Sym2.lift ⟨pairCodegree G, pairCodegree_comm G⟩ e := rfl

private lemma offDiag_triple_eq {V : Type*} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    ({u, v, w} : Finset V).offDiag =
      {(u, v), (v, u), (v, w), (w, v), (w, u), (u, w)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  aesop

/-- Formula for `tripleAvgCodegree` on a 3-element set `{u, v, w}`. -/
theorem tripleAvgCodegree_eq_of_triple {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    tripleAvgCodegree G {u, v, w} =
      ((pairCodegree G u v : ℝ) + (pairCodegree G v w : ℝ) + (pairCodegree G w u : ℝ)) / 3 := by
  rw [tripleAvgCodegree_def, offDiag_triple_eq huv hvw hwu]
  rw [Finset.sum_insert (by aesop), Finset.sum_insert (by aesop),
    Finset.sum_insert (by aesop), Finset.sum_insert (by aesop),
    Finset.sum_insert (by aesop), Finset.sum_singleton]
  simp only [pairCodegree_comm G v u, pairCodegree_comm G w v, pairCodegree_comm G u w]
  ring

private lemma sym2_filter_not_isDiag_triple {V : Type*} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    (({u, v, w} : Finset V).sym2.filter (fun e ↦ ¬ e.IsDiag)) =
      {s(u, v), s(v, w), s(w, u)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_filter, Finset.mem_sym2_iff, Finset.mem_insert, Finset.mem_singleton,
      Sym2.mk_isDiag_iff, Sym2.eq_iff]
    aesop

/-- Formula for `tripleProdCodegree` on a 3-element set `{u, v, w}`. -/
theorem tripleProdCodegree_eq_of_triple {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    tripleProdCodegree G {u, v, w} =
      pairCodegree G u v * pairCodegree G v w * pairCodegree G w u := by
  rw [tripleProdCodegree_def, sym2_filter_not_isDiag_triple huv hvw hwu]
  have h1 : s(u, v) ∉ ({s(v, w), s(w, u)} : Finset (Sym2 V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    aesop
  have h2 : s(v, w) ∉ ({s(w, u)} : Finset (Sym2 V)) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff]
    aesop
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
  simp only [Sym2.lift_mk]
  ring

/-- Canonical lexicographic ordering of a pair of finite vertex subsets by their sorted vertex
lists. -/
@[expose] noncomputable def orderTriplePair {V : Type*} [LinearOrder V]
    (A B : Finset V) : Finset V × Finset V := by
  classical
  exact if A.sort (· ≤ ·) < B.sort (· ≤ ·) then (A, B) else (B, A)

/-- `orderTriplePair` is symmetric in its two subset arguments. -/
theorem orderTriplePair_comm {V : Type*} [LinearOrder V] (A B : Finset V) :
    orderTriplePair A B = orderTriplePair B A := by
  classical
  dsimp only [orderTriplePair]
  rcases lt_trichotomy (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) with hlt | heq | hgt
  · have hnot : ¬ B.sort (· ≤ ·) < A.sort (· ≤ ·) := lt_asymm hlt
    simp [hlt, hnot]
  · have hAB : A = B := Finset.ext fun x ↦ by
      rw [← Finset.mem_sort (r := (· ≤ ·)), heq, Finset.mem_sort]
    subst hAB
    simp
  · have hnot : ¬ A.sort (· ≤ ·) < B.sort (· ≤ ·) := lt_asymm hgt
    simp [hgt, hnot]

private lemma rot_even_odd_image (k : Fin 6) :
    (({0, 2, 4} : Finset (Fin 6)).image (cycleSixRot k) = {0, 2, 4} ∧
      ({1, 3, 5} : Finset (Fin 6)).image (cycleSixRot k) = {1, 3, 5}) ∨
    (({0, 2, 4} : Finset (Fin 6)).image (cycleSixRot k) = {1, 3, 5} ∧
      ({1, 3, 5} : Finset (Fin 6)).image (cycleSixRot k) = {0, 2, 4}) := by
  fin_cases k <;> decide

private lemma refl_even_odd_image (k : Fin 6) :
    (({0, 2, 4} : Finset (Fin 6)).image (cycleSixRefl k) = {0, 2, 4} ∧
      ({1, 3, 5} : Finset (Fin 6)).image (cycleSixRefl k) = {1, 3, 5}) ∨
    (({0, 2, 4} : Finset (Fin 6)).image (cycleSixRefl k) = {1, 3, 5} ∧
      ({1, 3, 5} : Finset (Fin 6)).image (cycleSixRefl k) = {0, 2, 4}) := by
  fin_cases k <;> decide

private lemma cycleSix_iso_even_odd_image (σ : cycleGraph 6 ≃g cycleGraph 6) :
    (({0, 2, 4} : Finset (Fin 6)).image σ = {0, 2, 4} ∧
      ({1, 3, 5} : Finset (Fin 6)).image σ = {1, 3, 5}) ∨
    (({0, 2, 4} : Finset (Fin 6)).image σ = {1, 3, 5} ∧
      ({1, 3, 5} : Finset (Fin 6)).image σ = {0, 2, 4}) := by
  rcases cycleSix_iso_classification σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact rot_even_odd_image k
  · exact refl_even_odd_image k

/-- Canonical pair of alternating 3-sets of a six-cycle subgraph `H : G.Subgraph`, ordered
lexicographically by their sorted vertex lists so the pair does not depend on the choice of
isomorphism `cycleGraph 6 ≃g H.coe`. -/
noncomputable def altTriplePair {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (H : G.Subgraph) : Finset V × Finset V := by
  classical
  exact if h : Nonempty (cycleGraph 6 ≃g H.coe) then
    let e := Classical.choice h
    orderTriplePair
      (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e i).1)
      (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e i).1)
  else (∅, ∅)

/-- `altTriplePair G H` agrees with `orderTriplePair` applied to the images of `{0, 2, 4}` and
`{1, 3, 5}` under any isomorphism `e : cycleGraph 6 ≃g H.coe`. -/
theorem altTriplePair_eq_of_iso {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    {H : G.Subgraph} (e : cycleGraph 6 ≃g H.coe) :
    altTriplePair G H = orderTriplePair
      (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e i).1)
      (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e i).1) := by
  classical
  have h : Nonempty (cycleGraph 6 ≃g H.coe) := ⟨e⟩
  simp only [altTriplePair, h, ↓reduceDIte]
  set e₀ := Classical.choice h
  let σ : cycleGraph 6 ≃g cycleGraph 6 := e.symm.comp e₀
  have hcomp : ∀ i : Fin 6, (e₀ i).1 = (e (σ i)).1 := fun i ↦ by
    simp [σ]
  have himgA : (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) =
      (({0, 2, 4} : Finset (Fin 6)).image σ).image fun i ↦ (e i).1 := by
    rw [Finset.image_image]
    refine Finset.image_congr fun i _ ↦ hcomp i
  have himgB : (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) =
      (({1, 3, 5} : Finset (Fin 6)).image σ).image fun i ↦ (e i).1 := by
    rw [Finset.image_image]
    refine Finset.image_congr fun i _ ↦ hcomp i
  rw [himgA, himgB]
  rcases cycleSix_iso_even_odd_image σ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, orderTriplePair_comm]

/-- Each alternating triple of a six-cycle subgraph has cardinality `3`. -/
theorem card_altTriplePair_of_iso {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    {H : G.Subgraph} (h : Nonempty (cycleGraph 6 ≃g H.coe)) :
    #(altTriplePair G H).1 = 3 ∧ #(altTriplePair G H).2 = 3 := by
  classical
  obtain ⟨e⟩ := h
  rw [altTriplePair_eq_of_iso G e]
  have hinj : Function.Injective fun i : Fin 6 ↦ (e i).1 :=
    Subtype.val_injective.comp e.injective
  have hcA : #(Finset.image (fun i : Fin 6 ↦ (e i).1) {0, 2, 4}) = 3 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  have hcB : #(Finset.image (fun i : Fin 6 ↦ (e i).1) {1, 3, 5}) = 3 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  dsimp only [orderTriplePair]
  split_ifs <;> exact ⟨‹_›, ‹_›⟩

/-- The alternating triple to which a six-cycle subgraph `H : G.Subgraph` is charged: the one
with strictly larger `tripleAvgCodegree`, breaking ties by lexicographically smaller sorted
vertex list. -/
@[expose] noncomputable def chargedTriple {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) : Finset V := by
  classical
  let p := altTriplePair G H
  exact if tripleAvgCodegree G p.2 < tripleAvgCodegree G p.1 then p.1
    else if tripleAvgCodegree G p.1 < tripleAvgCodegree G p.2 then p.2
    else if p.1.sort (· ≤ ·) < p.2.sort (· ≤ ·) then p.1
    else p.2

/-- The charged triple of `H` is always one of the two alternating triples in
`altTriplePair G H`. -/
theorem chargedTriple_mem_altTriplePair {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) :
    chargedTriple G H = (altTriplePair G H).1 ∨
      chargedTriple G H = (altTriplePair G H).2 := by
  classical
  dsimp only [chargedTriple]
  split_ifs <;> simp

/-- `F^#(S)`: the number of unoriented six-cycles in `G` charged to the vertex set `S`. -/
@[expose] noncomputable def chargedCount {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ := by
  classical
  exact #{H : G.Subgraph | Nonempty (cycleGraph 6 ≃g H.coe) ∧ chargedTriple G H = S}

/-- Partition of six-cycles by their charged triple: $\sum_{|S|=3} F^\#(S) = \mathrm{N}(C_6, G)$. -/
theorem sum_chargedCount_eq_copyCount {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ S ∈ Finset.univ.powersetCard 3, chargedCount G S = G.copyCount (cycleGraph 6) := by
  classical
  let 𝒞 : Finset G.Subgraph :=
    Finset.univ.filter fun H : G.Subgraph ↦ Nonempty (cycleGraph 6 ≃g H.coe)
  have hmaps : ∀ H ∈ 𝒞, chargedTriple G H ∈ Finset.univ.powersetCard 3 := by
    intro H hH
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hiso : Nonempty (cycleGraph 6 ≃g H.coe) := (Finset.mem_filter.mp hH).2
    rcases chargedTriple_mem_altTriplePair G H with h1 | h2
    · rw [h1]; exact (card_altTriplePair_of_iso G hiso).1
    · rw [h2]; exact (card_altTriplePair_of_iso G hiso).2
  have hfib := Finset.card_eq_sum_card_fiberwise (f := chargedTriple G)
    (s := 𝒞) (t := Finset.univ.powersetCard 3) hmaps
  have hC_eq : #𝒞 = G.copyCount (cycleGraph 6) := by
    rw [copyCount]
    refine Finset.card_bij (fun H _ ↦ H) ?_ ?_ ?_
    · intro H hH
      simp only [𝒞, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact hH
    · intro _ _ _ _ h
      exact h
    · intro H hH
      simp only [𝒞, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact ⟨H, hH, rfl⟩
  rw [← hC_eq, hfib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  dsimp only [chargedCount, 𝒞]
  rw [Finset.filter_filter]

private lemma exists_aligned_cycleSix_iso {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    {H : G.Subgraph} (e : cycleGraph 6 ≃g H.coe) {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hS : {u, v, w} = (altTriplePair G H).1 ∨ {u, v, w} = (altTriplePair G H).2) :
    ∃ e' : cycleGraph 6 ≃g H.coe,
      (e' 0).1 = u ∧ (e' 2).1 = v ∧ (e' 4).1 = w := by
  classical
  rw [altTriplePair_eq_of_iso G e] at hS
  have hbase : {u, v, w} = (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e i).1) ∨
      {u, v, w} = (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e i).1) := by
    unfold orderTriplePair at hS
    split_ifs at hS
    · exact hS
    · exact hS.symm
  have heven : ∃ e₁ : cycleGraph 6 ≃g H.coe,
      (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₁ i).1) = {u, v, w} := by
    rcases hbase with h0 | h1
    · exact ⟨e, h0.symm⟩
    · refine ⟨e.comp (cycleSixRot 1), ?_⟩
      rw [h1]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Iso.coe_comp,
        Function.comp_apply, cycleSixRot]
      constructor
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩
        · exact ⟨1, Or.inl rfl, rfl⟩
        · exact ⟨3, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨5, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨i, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨4, Or.inr (Or.inr rfl), rfl⟩
  obtain ⟨e₁, he₁⟩ := heven
  have hu_mem : u ∈ (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₁ i).1) := by
    rw [he₁]; simp
  obtain ⟨i₀, hi₀, hui₀⟩ := Finset.mem_image.mp hu_mem
  have hk_exists : ∃ k : Fin 6, cycleSixRot k 0 = i₀ := ⟨i₀, by simp [cycleSixRot]⟩
  obtain ⟨k, hk⟩ := hk_exists
  let e₂ : cycleGraph 6 ≃g H.coe := e₁.comp (cycleSixRot k)
  have he₂_0 : (e₂ 0).1 = u := by simp [e₂, hk, hui₀]
  have he₂_img : (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₂ i).1) = {u, v, w} := by
    rw [← he₁]
    ext x
    simp only [e₂, Iso.coe_comp, Function.comp_apply, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨cycleSixRot k i, ?_, rfl⟩
      rcases rot_even_odd_image k with ⟨hrot, _⟩ | ⟨hrot, _⟩
      · rw [← hrot]; exact Finset.mem_image_of_mem _ hi
      · exfalso
        have hi0 : i₀ ∈ ({1, 3, 5} : Finset (Fin 6)) := by
          rw [← hk, ← hrot]; exact Finset.mem_image_of_mem _ (by simp)
        fin_cases i₀ <;> simp at hi₀ hi0
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(cycleSixRot k).symm j, ?_, by simp⟩
      rcases rot_even_odd_image k with ⟨hrot, _⟩ | ⟨hrot, _⟩
      · have hj' : j ∈ ({0, 2, 4} : Finset (Fin 6)).image (cycleSixRot k) := by
          rw [hrot]; exact hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
        simpa using hi
      · exfalso
        have hi0 : i₀ ∈ ({1, 3, 5} : Finset (Fin 6)) := by
          rw [← hk, ← hrot]; exact Finset.mem_image_of_mem _ (by simp)
        fin_cases i₀ <;> simp at hi₀ hi0
  have hv_mem : v ∈ (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₂ i).1) := by
    rw [he₂_img]; simp
  have hw_mem : w ∈ (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₂ i).1) := by
    rw [he₂_img]; simp
  obtain ⟨iv, hiv, hviv⟩ := Finset.mem_image.mp hv_mem
  obtain ⟨iw, hiw, hwiw⟩ := Finset.mem_image.mp hw_mem
  have hiv0 : iv ≠ 0 := fun h ↦ huv (he₂_0.symm.trans (h ▸ hviv))
  have hiw0 : iw ≠ 0 := fun h ↦ hwu ((h ▸ hwiw).symm.trans he₂_0)
  have hivw : iv ≠ iw := fun h ↦ hvw (hviv.symm.trans (h ▸ hwiw))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hiv hiw
  rcases hiv with rfl | rfl | rfl
  · exact absurd rfl hiv0
  · rcases hiw with rfl | rfl | rfl
    · exact absurd rfl hiw0
    · exact absurd rfl hivw
    · exact ⟨e₂, he₂_0, hviv, hwiw⟩
  · rcases hiw with rfl | rfl | rfl
    · exact absurd rfl hiw0
    · refine ⟨e₂.comp (cycleSixRefl 0), ?_, ?_, ?_⟩
      · change (e₂ (cycleSixRefl 0 0)).1 = u
        rw [show cycleSixRefl 0 0 = (0 : Fin 6) by decide]
        exact he₂_0
      · change (e₂ (cycleSixRefl 0 2)).1 = v
        rw [show cycleSixRefl 0 2 = (4 : Fin 6) by decide]
        exact hviv
      · change (e₂ (cycleSixRefl 0 4)).1 = w
        rw [show cycleSixRefl 0 4 = (2 : Fin 6) by decide]
        exact hwiw
    · exact absurd rfl hivw

/-- First inequality of Equation (2) (`eq:charge`): for every triple $S = \{u, v, w\}$,
$F^\#(S) \le d(u, v) d(v, w) d(w, u)$. -/
theorem chargedCount_le_tripleProdCodegree {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    chargedCount G S ≤ tripleProdCodegree G S := by
  classical
  by_cases hcard : #S = 3
  · obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [tripleProdCodegree_eq_of_triple G huv hvw huw.symm]
    let ℱ : Finset G.Subgraph :=
      Finset.univ.filter fun H : G.Subgraph ↦
        Nonempty (cycleGraph 6 ≃g H.coe) ∧ chargedTriple G H = {u, v, w}
    let Nuv := G.neighborFinset u ∩ G.neighborFinset v
    let Nvw := G.neighborFinset v ∩ G.neighborFinset w
    let Nwu := G.neighborFinset w ∩ G.neighborFinset u
    let target : Finset (V × V × V) := Nuv ×ˢ (Nvw ×ˢ Nwu)
    have hmap : ∀ H ∈ ℱ, ∃ t ∈ target,
        ∃ e : cycleGraph 6 ≃g H.coe,
          (e 0).1 = u ∧ (e 1).1 = t.1 ∧ (e 2).1 = v ∧
          (e 3).1 = t.2.1 ∧ (e 4).1 = w ∧ (e 5).1 = t.2.2 := by
      intro H hH
      rcases (Finset.mem_filter.mp hH).2 with ⟨hiso, hchg⟩
      have hmem : {u, v, w} = (altTriplePair G H).1 ∨
          {u, v, w} = (altTriplePair G H).2 := by
        rw [← hchg]; exact chargedTriple_mem_altTriplePair G H
      obtain ⟨e⟩ := hiso
      obtain ⟨e', h0, h2, h4⟩ :=
        exists_aligned_cycleSix_iso G e huv hvw huw.symm hmem
      refine ⟨((e' 1).1, (e' 3).1, (e' 5).1), ?_, e', h0, rfl, h2, rfl, h4, rfl⟩
      simp only [target, Nuv, Nvw, Nwu, Finset.mem_product, Finset.mem_inter,
        G.mem_neighborFinset]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← h0]; exact H.adj_sub (e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr rfl))).coe
      · rw [← h2]; exact H.adj_sub (e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inl rfl))).coe
      · rw [← h2]; exact H.adj_sub (e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr rfl))).coe
      · rw [← h4]; exact H.adj_sub (e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inl rfl))).coe
      · rw [← h4]; exact H.adj_sub (e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inr rfl))).coe
      · rw [← h0]; exact H.adj_sub (e'.map_rel_iff.mpr (cycleGraph_adj.mpr (Or.inl rfl))).coe
    choose φ hφ_mem e_align h0 h1 h2 h3 h4 h5 using hmap
    have hφ_inj : ∀ H₁ (hH₁ : H₁ ∈ ℱ) H₂ (hH₂ : H₂ ∈ ℱ),
        φ H₁ hH₁ = φ H₂ hH₂ → H₁ = H₂ := by
      intro H₁ hH₁ H₂ hH₂ hφ_eq
      have heq_hom : H₁.hom.comp (e_align H₁ hH₁).toHom =
          H₂.hom.comp (e_align H₂ hH₂).toHom := by
        ext i
        have h1' : (e_align H₁ hH₁ 1).1 = (e_align H₂ hH₂ 1).1 := by
          rw [h1 H₁ hH₁, h1 H₂ hH₂, hφ_eq]
        have h3' : (e_align H₁ hH₁ 3).1 = (e_align H₂ hH₂ 3).1 := by
          rw [h3 H₁ hH₁, h3 H₂ hH₂, hφ_eq]
        have h5' : (e_align H₁ hH₁ 5).1 = (e_align H₂ hH₂ 5).1 := by
          rw [h5 H₁ hH₁, h5 H₂ hH₂, hφ_eq]
        fin_cases i
        · exact (h0 H₁ hH₁).trans (h0 H₂ hH₂).symm
        · exact h1'
        · exact (h2 H₁ hH₁).trans (h2 H₂ hH₂).symm
        · exact h3'
        · exact (h4 H₁ hH₁).trans (h4 H₂ hH₂).symm
        · exact h5'
      calc H₁ = Subgraph.map (H₁.hom.comp (e_align H₁ hH₁).toHom) ⊤ :=
            (subgraph_map_iso_eq H₁ (e_align H₁ hH₁)).symm
        _ = Subgraph.map (H₂.hom.comp (e_align H₂ hH₂).toHom) ⊤ := by rw [heq_hom]
        _ = H₂ := subgraph_map_iso_eq H₂ (e_align H₂ hH₂)
    calc chargedCount G {u, v, w} = #ℱ :=
          congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      _ = #(ℱ.attach.image fun H ↦ φ H.1 H.2) := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ h
            exact Subtype.ext (hφ_inj H₁ hH₁ H₂ hH₂ h)
      _ ≤ #target := Finset.card_le_card fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨⟨H, hH⟩, _, rfl⟩
          exact hφ_mem H hH
      _ = pairCodegree G u v * pairCodegree G v w * pairCodegree G w u := by
          simp only [target, Nuv, Nvw, Nwu, Finset.card_product,
            card_neighborFinset_inter_eq_pairCodegree, mul_assoc]
  · have hzero : chargedCount G S = 0 := by
      dsimp only [chargedCount]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hiso hchg
      apply hcard
      rw [← hchg]
      rcases chargedTriple_mem_altTriplePair G H with h1 | h2
      · rw [h1]; exact (card_altTriplePair_of_iso G hiso).1
      · rw [h2]; exact (card_altTriplePair_of_iso G hiso).2
    rw [hzero]
    exact Nat.zero_le _

/-- Second inequality of Equation (2) (`eq:charge`): $F^\#(S) \le \mu(S)^3$ for every vertex
set $S$. -/
theorem chargedCount_le_tripleAvgCodegree_cube {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (chargedCount G S : ℝ) ≤ (tripleAvgCodegree G S) ^ 3 := by
  by_cases hcard : #S = 3
  · obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 : (chargedCount G {u, v, w} : ℝ) ≤
        (tripleProdCodegree G {u, v, w} : ℝ) := by
      exact_mod_cast chargedCount_le_tripleProdCodegree G {u, v, w}
    rw [tripleProdCodegree_eq_of_triple G huv hvw huw.symm] at h1
    rw [tripleAvgCodegree_eq_of_triple G huv hvw huw.symm]
    push_cast at h1
    let a : ℝ := pairCodegree G u v
    let b : ℝ := pairCodegree G v w
    let c : ℝ := pairCodegree G w u
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb : 0 ≤ b := Nat.cast_nonneg _
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have hamgm : a * b * c ≤ ((a + b + c) / 3) ^ 3 := by
      have hid : ((a + b + c) / 3) ^ 3 - a * b * c =
          (1 / 54 : ℝ) * ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
            6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2)) := by ring
      have hnonneg : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
          6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
        have hsq1 := sq_nonneg (a - b)
        have hsq2 := sq_nonneg (b - c)
        have hsq3 := sq_nonneg (c - a)
        nlinarith
      linarith
    exact h1.trans hamgm
  · have hzero : chargedCount G S = 0 := by
      dsimp only [chargedCount]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hiso hchg
      apply hcard
      rw [← hchg]
      rcases chargedTriple_mem_altTriplePair G H with h1 | h2
      · rw [h1]; exact (card_altTriplePair_of_iso G hiso).1
      · rw [h2]; exact (card_altTriplePair_of_iso G hiso).2
    rw [hzero, Nat.cast_zero]
    have havg : 0 ≤ tripleAvgCodegree G S := by
      dsimp only [tripleAvgCodegree]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by norm_num)
    positivity

end ChargingScheme

/-! ### 4. `i`-Fat Triples with Respect to $\tilde{G}_L$ -/

section IFatTriples

/-- Number of edges of the threshold graph $\tilde{G}_L = \mathrm{fatGraph}\ G\ L$ induced by a
vertex set $S$. -/
@[expose] noncomputable def fatEdgeCountIn {V : Type*} (G : SimpleGraph V) (L : ℝ)
    (S : Finset V) : ℕ := by
  classical
  exact #((S.offDiag).filter fun p ↦ (fatGraph G L).Adj p.1 p.2) / 2

/-- For a 3-element set `{u, v, w}`, `fatEdgeCountIn G L {u, v, w}` equals the number of pairs
among `{u, v}`, `{v, w}`, `{w, u}` that are adjacent in `fatGraph G L`. -/
theorem fatEdgeCountIn_triple {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    [DecidableRel (fatGraph G L).Adj] {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    fatEdgeCountIn G L {u, v, w} =
      (if (fatGraph G L).Adj u v then 1 else 0) +
      (if (fatGraph G L).Adj v w then 1 else 0) +
      (if (fatGraph G L).Adj w u then 1 else 0) := by
  dsimp only [fatEdgeCountIn]
  rw [offDiag_triple_eq huv hvw hwu, Finset.card_filter]
  rw [Finset.sum_insert (by aesop), Finset.sum_insert (by aesop),
    Finset.sum_insert (by aesop), Finset.sum_insert (by aesop),
    Finset.sum_insert (by aesop), Finset.sum_singleton]
  dsimp only
  have h1 : (fatGraph G L).Adj v u ↔ (fatGraph G L).Adj u v := (fatGraph G L).adj_comm v u
  have h2 : (fatGraph G L).Adj w v ↔ (fatGraph G L).Adj v w := (fatGraph G L).adj_comm w v
  have h3 : (fatGraph G L).Adj u w ↔ (fatGraph G L).Adj w u := (fatGraph G L).adj_comm u w
  by_cases huv' : (fatGraph G L).Adj u v <;>
    by_cases hvw' : (fatGraph G L).Adj v w <;>
    by_cases hwu' : (fatGraph G L).Adj w u <;>
    simp only [huv', hvw', hwu', h1, h2, h3, ↓reduceIte] <;>
    norm_num

/-- A 3-element vertex subset $S$ is *$i$-fat* with respect to $\tilde{G}_L$ if exactly $i$ of
its three vertex pairs are edges of $\tilde{G}_L$. -/
@[expose] def IsIFat {V : Type*} (G : SimpleGraph V) (L : ℝ)
    (S : Finset V) (i : ℕ) : Prop :=
  #S = 3 ∧ fatEdgeCountIn G L S = i

/-- Every 3-element vertex subset is $i$-fat for some $i \in \{0, 1, 2, 3\}$. -/
theorem isIFat_cases {V : Type*} (G : SimpleGraph V) (L : ℝ)
    {S : Finset V} (hS : #S = 3) :
    IsIFat G L S 0 ∨ IsIFat G L S 1 ∨ IsIFat G L S 2 ∨ IsIFat G L S 3 := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hS
  have hcard : #({u, v, w} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  have hcnt := fatEdgeCountIn_triple G L huv hvw huw.symm
  dsimp only [IsIFat]
  rw [hcard, hcnt]
  split_ifs <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private lemma isIFat_triple_iff_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    [DecidableRel (fatGraph G L).Adj] {u v w : V}
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (i : ℕ) :
    IsIFat G L {u, v, w} i ↔
      (if (fatGraph G L).Adj u v then 1 else 0) +
      (if (fatGraph G L).Adj v w then 1 else 0) +
      (if (fatGraph G L).Adj w u then 1 else 0) = i := by
  have hcard : #({u, v, w} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  have hcnt := fatEdgeCountIn_triple G L huv hvw hwu
  dsimp only [IsIFat]
  rw [hcard, hcnt]
  simp only [true_and]

/-- Characterization of $0$-fat triples $\{u, v, w\}$: none of the three pairs is an edge of
$\tilde{G}_L$. -/
theorem isIFat_zero_triple_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    IsIFat G L {u, v, w} 0 ↔
      ¬ (fatGraph G L).Adj u v ∧ ¬ (fatGraph G L).Adj v w ∧ ¬ (fatGraph G L).Adj w u := by
  classical
  rw [isIFat_triple_iff_aux G L huv hvw hwu 0]
  split_ifs <;> simp_all

/-- Characterization of $1$-fat triples $\{u, v, w\}$: exactly one of the three pairs is an edge
of $\tilde{G}_L$. -/
theorem isIFat_one_triple_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    IsIFat G L {u, v, w} 1 ↔
      ((fatGraph G L).Adj u v ∧ ¬ (fatGraph G L).Adj v w ∧ ¬ (fatGraph G L).Adj w u) ∨
      (¬ (fatGraph G L).Adj u v ∧ (fatGraph G L).Adj v w ∧ ¬ (fatGraph G L).Adj w u) ∨
      (¬ (fatGraph G L).Adj u v ∧ ¬ (fatGraph G L).Adj v w ∧ (fatGraph G L).Adj w u) := by
  classical
  rw [isIFat_triple_iff_aux G L huv hvw hwu 1]
  split_ifs <;> simp_all

/-- Characterization of $2$-fat triples $\{u, v, w\}$: exactly two of the three pairs are edges
of $\tilde{G}_L$. -/
theorem isIFat_two_triple_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    IsIFat G L {u, v, w} 2 ↔
      ((fatGraph G L).Adj u v ∧ (fatGraph G L).Adj v w ∧ ¬ (fatGraph G L).Adj w u) ∨
      ((fatGraph G L).Adj u v ∧ ¬ (fatGraph G L).Adj v w ∧ (fatGraph G L).Adj w u) ∨
      (¬ (fatGraph G L).Adj u v ∧ (fatGraph G L).Adj v w ∧ (fatGraph G L).Adj w u) := by
  classical
  rw [isIFat_triple_iff_aux G L huv hvw hwu 2]
  split_ifs <;> simp_all

/-- Characterization of $3$-fat triples $\{u, v, w\}$ (fat triangles): all three pairs are edges
of $\tilde{G}_L$. -/
theorem isIFat_three_triple_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L : ℝ)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    IsIFat G L {u, v, w} 3 ↔
      (fatGraph G L).Adj u v ∧ (fatGraph G L).Adj v w ∧ (fatGraph G L).Adj w u := by
  classical
  rw [isIFat_triple_iff_aux G L huv hvw hwu 3]
  split_ifs <;> simp_all

end IFatTriples

end Papers.arxiv_2607_03856
