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

public import Papers.arxiv_2605_03645.CreativeSequences
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import Mathlib.Tactic.FinCases

/-!
# Neighborhood Nesting and Block-Adjacency Characterizations of Threshold Graphs

Formalization of the neighborhood-nesting characterization and block-adjacency characterization of
threshold graphs from Borg, Sciriha, and Sherman (`arXiv:2605.03645v2`), together with explicit
counterexamples to the literal statements and repaired if-and-only-if characterizations.

## Main declarations

* `Papers.arxiv_2605_03645.nestedCounterexampleGraph`,
  `Papers.arxiv_2605_03645.nestedCounterexampleGraph_degree_eq_iff`,
  `Papers.arxiv_2605_03645.not_isThresholdGraph_nestedCounterexampleGraph`,
  `Papers.arxiv_2605_03645.IsRepairedNestedPartition`,
  `Papers.arxiv_2605_03645.repaired_theoNested_iff`,
  `Papers.arxiv_2605_03645.exists_iso_compactCreativeSeq_of_connected`
* `Papers.arxiv_2605_03645.HasPaperLiteralBlockAdj`,
  `Papers.arxiv_2605_03645.hasPaperLiteralBlockAdj_offDiag_iff`,
  `Papers.arxiv_2605_03645.c212Graph`,
  `Papers.arxiv_2605_03645.isThresholdGraph_c212Graph`,
  `Papers.arxiv_2605_03645.not_hasPaperLiteralBlockAdj_c212Graph`,
  `Papers.arxiv_2605_03645.blockAdjCounterexample`,
  `Papers.arxiv_2605_03645.not_isThresholdGraph_blockAdjCounterexample`,
  `Papers.arxiv_2605_03645.HasThresholdBlockAdj`,
  `Papers.arxiv_2605_03645.isThresholdGraph_iff_hasThresholdBlockAdj`

## Source correspondence

* Section 2.1, Theorem 2.4 (`SpectralTechnqsNSGVertxLab.tex`, lines 209–222):
  `IsRepairedNestedPartition`, `card_range_degree_of_isRepairedNestedPartition`,
  `repaired_theoNested_iff`, `nestedCounterexampleGraph`
* Section 2.1, Theorem 2.5 (`SpectralTechnqsNSGVertxLab.tex`, lines 226–261):
  `HasPaperLiteralBlockAdj`, `hasPaperLiteralBlockAdj_offDiag_iff`,
  `HasThresholdBlockAdj`, `isThresholdGraph_iff_hasThresholdBlockAdj`, `c212Graph`,
  `blockAdjCounterexample`

## Formalization Notes

* Theorem 2.4 omits intra-cell twin homogeneity and restricts its formal statement to odd cell
  count; `nestedCounterexampleGraph` refutes the literal statement on 12 vertices (with 5 distinct
  degrees) and `repaired_theoNested_iff` proves the equivalence (including cross-cell degree
  distinctness) for arbitrary parity once twin homogeneity is included (see
  `README.md#formalization-notes`).
* Theorem 2.5 states an off-diagonal starting-block rule conflicting
  with its own block-matrix display (`B_{ij} = J` iff cell `j` is a clique for `i < j`);
  `c212Graph` and `blockAdjCounterexample` refute both directions of the literal prose rule and
  `isThresholdGraph_iff_hasThresholdBlockAdj` establishes the corrected characterization (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2605_03645

open SimpleGraph

/-! ### Neighborhood Nesting and Equitable Partitions -/

section NeighborhoodNesting

/-- Equitable 5-cell partition `π : Fin 12 → Fin 5` with cell sizes `2, 4, 2, 2, 2` for the
neighborhood-nesting counterexample. -/
@[expose, nolint defsWithUnderscore]
def nestedCell (u : Fin 12) : Fin 5 :=
  if Nat.blt u.val 2 then 0 else if Nat.blt u.val 6 then 1
  else if Nat.blt u.val 8 then 2 else if Nat.blt u.val 10 then 3 else 4

/-- Computable adjacency relation for `nestedCounterexampleGraph`. -/
@[expose, nolint defsWithUnderscore]
def nestedAdj (u v : Fin 12) : Bool :=
  if u == v then false
  else
    let cu := (nestedCell u).val; let cv := (nestedCell v).val
    if cu == 0 && cv == 1 then (u.val == 0) == Nat.blt v.val 4
    else if cu == 1 && cv == 0 then (v.val == 0) == Nat.blt u.val 4
    else if cu == cv then cu % 2 == 0
    else (if Nat.ble cu cv then cv else cu) % 2 == 0

/-- Symmetry of the computable adjacency predicate `nestedAdj`. -/
theorem nestedAdj_symm : ∀ u v : Fin 12, nestedAdj u v = true → nestedAdj v u = true := by decide

/-- Irreflexivity of the computable adjacency predicate `nestedAdj`. -/
theorem nestedAdj_loopless : ∀ u : Fin 12, ¬ (nestedAdj u u = true) := by decide

/-- Connected 12-vertex non-threshold counterexample to neighborhood-nesting sufficiency without
intra-cell twin homogeneity: `nestedCell` is an equitable partition into 5 cells (`K₂`, `K̄₄`,
`K₂`, `K̄₂`, `K₂`) with 5 distinct vertex degrees `{2, 5, 7, 9, 11}`, strict closed-neighborhood
nesting on even cells `N[C₀] ⊂ N[C₂] ⊂ N[C₄]`, and strict open-neighborhood nesting on odd cells
`N(C₃) ⊂ N(C₁)`, yet cell `0` violates twin homogeneity and `{2, 0, 1, 4}` induces a `P₄`. -/
@[expose, nolint defsWithUnderscore]
def nestedCounterexampleGraph : SimpleGraph (Fin 12) where
  Adj u v := nestedAdj u v = true
  symm := ⟨fun u v h ↦ nestedAdj_symm u v h⟩
  loopless := ⟨fun u h ↦ nestedAdj_loopless u h⟩

/-- Decidable adjacency instance for `nestedCounterexampleGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelNestedCounterexampleGraphAdj :
    DecidableRel nestedCounterexampleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (nestedAdj u v = true))

/-- Computable neighbor finset of `u` in `nestedCounterexampleGraph`. -/
@[expose, nolint defsWithUnderscore]
def nestedNeighborFinset (u : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter fun w ↦ nestedAdj u w = true

private lemma degree_nestedCounterexampleGraph_eq (u : Fin 12) :
    nestedCounterexampleGraph.degree u = (nestedNeighborFinset u).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp [SimpleGraph.mem_neighborFinset, nestedNeighborFinset]; rfl

/-- `nestedCounterexampleGraph` is connected. -/
theorem connected_nestedCounterexampleGraph : nestedCounterexampleGraph.Connected := by
  have hadj : ∀ u : Fin 12, u ≠ 11 → nestedCounterexampleGraph.Adj u 11 := by decide
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : Fin 12, nestedCounterexampleGraph.Reachable x 11 := fun x ↦ by
    by_cases hx : x = 11
    · subst hx; exact Reachable.rfl
    · exact (hadj x hx).reachable
  exact (hreach u).trans (hreach v).symm

/-- `nestedCounterexampleGraph` has `5` distinct vertex degrees (`{7, 5, 9, 2, 11}`), matching
the number of cells of `nestedCell`. -/
theorem card_range_degree_nestedCounterexampleGraph :
    Fintype.card (Set.range fun v ↦ nestedCounterexampleGraph.degree v) = 5 := by
  simp_rw [degree_nestedCounterexampleGraph_eq]
  let degs : Fin 5 → ℕ := ![7, 5, 9, 2, 11]
  let reps : Fin 5 → Fin 12 := ![0, 2, 6, 8, 10]
  have hmem : ∀ i : Fin 5, degs i ∈ Set.range (fun v ↦ (nestedNeighborFinset v).card) :=
    fun i ↦ ⟨reps i, by fin_cases i <;> decide⟩
  let invCell : Fin 12 → Fin 5 := ![0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4]
  have hsurj : ∀ v : Fin 12, ∃ i : Fin 5, degs i = (nestedNeighborFinset v).card :=
    fun v ↦ ⟨invCell v, by fin_cases v <;> decide⟩
  let f : Fin 5 → Set.range (fun v ↦ (nestedNeighborFinset v).card) := fun i ↦ ⟨degs i, hmem i⟩
  have hf : Function.Bijective f :=
    ⟨fun i j h ↦ by
      have hv : degs i = degs j := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> simp_all [degs],
     fun ⟨_, v, hv⟩ ↦ by obtain ⟨i, hi⟩ := hsurj v; exact ⟨i, Subtype.ext (hi.trans hv)⟩⟩
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_fin 5)

/-- Two vertices of `nestedCounterexampleGraph` have the same degree iff they belong to the same
cell of `nestedCell`. -/
theorem nestedCounterexampleGraph_degree_eq_iff (u v : Fin 12) :
    nestedCounterexampleGraph.degree u = nestedCounterexampleGraph.degree v ↔
      nestedCell u = nestedCell v := by
  have hdeg : ∀ x : Fin 12,
      (nestedNeighborFinset x).card = (![7, 5, 9, 2, 11] : Fin 5 → ℕ) (nestedCell x) := by
    decide
  simp only [degree_nestedCounterexampleGraph_eq, hdeg]
  have hinj : Function.Injective (![7, 5, 9, 2, 11] : Fin 5 → ℕ) := by decide
  exact hinj.eq_iff

/-- Natural-number entries of the quotient matrix of `nestedCounterexampleGraph`. -/
@[expose, nolint defsWithUnderscore]
def nestedQuotientNat (a b : Fin 5) : ℕ :=
  ![![1, 2, 2, 0, 2], ![1, 0, 2, 0, 2], ![2, 4, 1, 0, 2], ![0, 0, 0, 0, 2],
    ![2, 4, 2, 2, 1]] a b

/-- Equitable quotient matrix of `nestedCounterexampleGraph` with respect to `nestedCell`. -/
@[expose, nolint defsWithUnderscore]
def nestedQuotientMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun a b ↦ (nestedQuotientNat a b : ℝ)

/-- `nestedCell` is an equitable partition of `nestedCounterexampleGraph` with quotient matrix
`nestedQuotientMatrix`. -/
theorem isEquitablePartition_nestedCounterexampleGraph :
    Matrix.IsEquitablePartition nestedCell nestedQuotientMatrix
      (nestedCounterexampleGraph.adjMatrix ℝ) := by
  have hcnt : ∀ (u : Fin 12) (b : Fin 5),
      (Finset.univ.filter fun v : Fin 12 ↦
        nestedCell v = b ∧ nestedCounterexampleGraph.Adj u v).card =
      nestedQuotientNat (nestedCell u) b := by decide
  intro u b
  have h1 : (∑ v ∈ Finset.univ.filter (fun v ↦ nestedCell v = b),
      (nestedCounterexampleGraph.adjMatrix ℝ) u v) =
      ((Finset.univ.filter fun v : Fin 12 ↦
        nestedCell v = b ∧ nestedCounterexampleGraph.Adj u v).card : ℝ) := by
    rw [Finset.card_filter, Finset.sum_filter]; push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvb : nestedCell v = b <;> by_cases hadj : nestedCounterexampleGraph.Adj u v <;>
      simp [SimpleGraph.adjMatrix_apply, hvb, hadj]
  rw [h1, hcnt u b, nestedQuotientMatrix, Matrix.of_apply]

/-- Even cells of `nestedCounterexampleGraph` are cliques and odd cells are independent sets. -/
theorem nestedCounterexampleGraph_cells_alternating :
    ∀ i : Fin 5,
      (Even i.val → nestedCounterexampleGraph.IsClique {u | nestedCell u = i}) ∧
      (Odd i.val → nestedCounterexampleGraph.IsIndepSet {u | nestedCell u = i}) := by
  have hcl : ∀ (i : Fin 5) (u v : Fin 12),
      i.val % 2 = 0 → nestedCell u = i → nestedCell v = i → u ≠ v →
      nestedCounterexampleGraph.Adj u v := by decide
  have hin : ∀ (i : Fin 5) (u v : Fin 12),
      i.val % 2 = 1 → nestedCell u = i → nestedCell v = i → u ≠ v →
      ¬ nestedCounterexampleGraph.Adj u v := by decide
  exact fun i ↦ ⟨fun hi u hu v hv hne ↦ hcl i u v (Nat.even_iff.mp hi) hu hv hne,
    fun hi u hu v hv hne ↦ hin i u v (Nat.odd_iff.mp hi) hu hv hne⟩

private lemma ssubset_of_finset_ssubset {α : Type*} {s t : Finset α} {S T : Set α}
    (hst : s ⊂ t) (hs : ∀ x, x ∈ s ↔ x ∈ S) (ht : ∀ x, x ∈ t ↔ x ∈ T) : S ⊂ T := by
  rw [Finset.ssubset_def, Finset.not_subset] at hst
  rcases hst with ⟨hsub, x, hxt, hxs⟩
  exact ⟨fun w hw ↦ (ht w).mp (hsub ((hs w).mpr hw)),
    fun hsub' ↦ hxs ((hs x).mpr (hsub' ((ht x).mp hxt)))⟩

private def nestedClosedFin (u : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter fun w ↦ w = u ∨ nestedAdj u w = true

/-- Even cells of `nestedCounterexampleGraph` satisfy strict closed-neighborhood nesting:
`N[v₀] ⊂ N[v₂] ⊂ N[v₄]`. -/
theorem nestedCounterexampleGraph_closed_nesting :
    ∀ {v₀ v₂ v₄ : Fin 12},
      nestedCell v₀ = 0 → nestedCell v₂ = 2 → nestedCell v₄ = 4 →
      nestedCounterexampleGraph.closedNeighborSet v₀ ⊂
        nestedCounterexampleGraph.closedNeighborSet v₂ ∧
      nestedCounterexampleGraph.closedNeighborSet v₂ ⊂
        nestedCounterexampleGraph.closedNeighborSet v₄ := by
  have h02 : ∀ v₀ v₂ : Fin 12, nestedCell v₀ = 0 → nestedCell v₂ = 2 →
      nestedClosedFin v₀ ⊂ nestedClosedFin v₂ := by decide
  have h24 : ∀ v₂ v₄ : Fin 12, nestedCell v₂ = 2 → nestedCell v₄ = 4 →
      nestedClosedFin v₂ ⊂ nestedClosedFin v₄ := by decide
  have hmem : ∀ u w : Fin 12,
      w ∈ nestedClosedFin u ↔ w ∈ nestedCounterexampleGraph.closedNeighborSet u := fun u w ↦ by
    rw [SimpleGraph.mem_closedNeighborSet]
    simp [nestedClosedFin, nestedCounterexampleGraph]
  intro v₀ v₂ v₄ h0 h2 h4
  exact ⟨ssubset_of_finset_ssubset (h02 v₀ v₂ h0 h2) (hmem v₀) (hmem v₂),
    ssubset_of_finset_ssubset (h24 v₂ v₄ h2 h4) (hmem v₂) (hmem v₄)⟩

/-- Odd cells of `nestedCounterexampleGraph` satisfy strict open-neighborhood nesting:
`N(v₃) ⊂ N(v₁)`. -/
theorem nestedCounterexampleGraph_open_nesting :
    ∀ {v₃ v₁ : Fin 12}, nestedCell v₃ = 3 → nestedCell v₁ = 1 →
      nestedCounterexampleGraph.neighborSet v₃ ⊂
        nestedCounterexampleGraph.neighborSet v₁ := by
  have h31 : ∀ v₃ v₁ : Fin 12, nestedCell v₃ = 3 → nestedCell v₁ = 1 →
      nestedNeighborFinset v₃ ⊂ nestedNeighborFinset v₁ := by decide
  have hmem : ∀ u w : Fin 12,
      w ∈ nestedNeighborFinset u ↔ w ∈ nestedCounterexampleGraph.neighborSet u := fun u w ↦ by
    simp [nestedNeighborFinset, nestedCounterexampleGraph]
  intro v₃ v₁ h3 h1
  exact ssubset_of_finset_ssubset (h31 v₃ v₁ h3 h1) (hmem v₃) (hmem v₁)

/-- Explicit induced `P₄` embedding `(2, 0, 1, 4)` into `nestedCounterexampleGraph`. -/
@[nolint defsWithUnderscore]
def pathGraphFourEmbeddingNestedCounterexampleGraph :
    SimpleGraph.pathGraph 4 ↪g nestedCounterexampleGraph where
  toFun := ![2, 0, 1, 4]
  inj' := by decide
  map_rel_iff' {a b} := by
    have hadj : ∀ u v : Fin 4,
        (SimpleGraph.pathGraph 4).Adj u v ↔
          nestedCounterexampleGraph.Adj (![2, 0, 1, 4] u) (![2, 0, 1, 4] v) := by decide
    exact (hadj a b).symm

/-- `nestedCounterexampleGraph` is not a threshold graph. -/
theorem not_isThresholdGraph_nestedCounterexampleGraph :
    ¬ nestedCounterexampleGraph.IsThresholdGraph :=
  fun h ↦ h.isEmpty_pathGraph_four_embedding.false
    pathGraphFourEmbeddingNestedCounterexampleGraph

/-- Repaired neighborhood-nesting partition condition: `π : V → Fin r` is a surjective equitable
partition of `G` induced by its `r` distinct vertex degrees (`G.degree u = G.degree v ↔ π u = π v`),
whose cells alternate between cliques (when `SimpleGraph.thresholdBagType firstClique i.val = true`)
and cocliques (when `SimpleGraph.thresholdBagType firstClique i.val = false`), with intra-cell twin
homogeneity and strict same-type neighborhood nesting (`N[u] ⊂ N[v]` on clique cells,
`N(v) ⊂ N(u)` on coclique cells). -/
@[expose, nolint defsWithUnderscore]
def IsRepairedNestedPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (π : V → Fin r) (firstClique : Bool) : Prop :=
  Function.Surjective π ∧
  (∀ u v : V, G.degree u = G.degree v ↔ π u = π v) ∧
  (∃ M : Matrix (Fin r) (Fin r) ℝ, Matrix.IsEquitablePartition π M (G.adjMatrix ℝ)) ∧
  (∀ i : Fin r,
    (SimpleGraph.thresholdBagType firstClique i.val = true → G.IsClique {u | π u = i}) ∧
    (SimpleGraph.thresholdBagType firstClique i.val = false → G.IsIndepSet {u | π u = i})) ∧
  (∀ (i : Fin r) {u v : V}, π u = i → π v = i →
    (SimpleGraph.thresholdBagType firstClique i.val = true →
      G.closedNeighborSet u = G.closedNeighborSet v) ∧
    (SimpleGraph.thresholdBagType firstClique i.val = false →
      G.neighborSet u = G.neighborSet v)) ∧
  ((∀ {i j : Fin r} {u v : V}, i < j →
      SimpleGraph.thresholdBagType firstClique i.val = true →
      SimpleGraph.thresholdBagType firstClique j.val = true →
      π u = i → π v = j → G.closedNeighborSet u ⊂ G.closedNeighborSet v) ∧
   (∀ {i j : Fin r} {u v : V}, i < j →
      SimpleGraph.thresholdBagType firstClique i.val = false →
      SimpleGraph.thresholdBagType firstClique j.val = false →
      π u = i → π v = j → G.neighborSet v ⊂ G.neighborSet u))

/-- Any graph admitting a repaired nested partition `π : V → Fin r` has exactly `r` distinct
vertex degrees. -/
theorem card_range_degree_of_isRepairedNestedPartition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {π : V → Fin r} {firstClique : Bool}
    (hpart : IsRepairedNestedPartition G π firstClique) :
    Fintype.card (Set.range fun v ↦ G.degree v) = r := by
  obtain ⟨hsurj, hdeg, _⟩ := hpart
  let f : Fin r → Set.range (fun v ↦ G.degree v) := fun i ↦
    let u := Classical.choose (hsurj i)
    ⟨G.degree u, ⟨u, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨_, u, rfl⟩ ↦ ⟨π u, Subtype.ext ?_⟩⟩
    · have hdu : G.degree (Classical.choose (hsurj i)) =
          G.degree (Classical.choose (hsurj j)) := congrArg Subtype.val hij
      rw [hdeg, Classical.choose_spec (hsurj i), Classical.choose_spec (hsurj j)] at hdu
      exact hdu
    · exact (hdeg _ u).mpr (Classical.choose_spec (hsurj (π u)))
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_fin r)

private lemma isThresholdGraph_of_isRepairedNestedPartition
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} {π : V → Fin r} {firstClique : Bool}
    (hpart : IsRepairedNestedPartition G π firstClique) : G.IsThresholdGraph := by
  obtain ⟨_, _, _, hcells, htwin, hcl_nest, hin_nest⟩ := hpart
  let K : Set V := {u | SimpleGraph.thresholdBagType firstClique (π u).val = true}
  let I : Set V := {u | SimpleGraph.thresholdBagType firstClique (π u).val = false}
  have hK : G.IsClique K := fun u hu v hv hne ↦ by
    rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
    · rcases (SimpleGraph.mem_closedNeighborSet G v u).mp
          ((hcl_nest hlt hu hv rfl rfl).1 (G.self_mem_closedNeighborSet u)) with heq | hadj
      · exact absurd heq hne
      · exact hadj.symm
    · exact (hcells (π u)).1 hu rfl heq.symm hne
    · rcases (SimpleGraph.mem_closedNeighborSet G u v).mp
          ((hcl_nest hgt hv hu rfl rfl).1 (G.self_mem_closedNeighborSet v)) with heq | hadj
      · exact absurd heq hne.symm
      · exact hadj
  have hI : G.IsIndepSet I := fun u hu v hv hne hadj ↦ by
    rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
    · exact G.loopless.irrefl u ((hin_nest hlt hu hv rfl rfl).1 hadj.symm)
    · exact (hcells (π u)).2 hu rfl heq.symm hne hadj
    · exact G.loopless.irrefl v ((hin_nest hgt hv hu rfl rfl).1 hadj)
  have hKI : ∀ u : V, u ∈ K ∨ u ∈ I := fun u ↦ by
    cases h : SimpleGraph.thresholdBagType firstClique (π u).val <;> simp [K, I, h]
  have not_both_K : ∀ u v : V, u ≠ v → ¬ G.Adj u v → u ∈ I ∨ v ∈ I := fun u v hne hnadj ↦ by
    rcases hKI u with hu | hu <;> rcases hKI v with hv | hv
    · exact absurd (hK hu hv hne) hnadj
    · exact .inr hv
    · exact .inl hu
    · exact .inl hu
  have one_K : ∀ u v : V, u ≠ v → G.Adj u v → u ∈ K ∨ v ∈ K := fun u v hne hadj ↦ by
    rcases hKI u with hu | hu <;> rcases hKI v with hv | hv
    · exact .inl hu
    · exact .inl hu
    · exact .inr hv
    · exact absurd hadj (hI hu hv hne)
  refine SimpleGraph.isThresholdGraph_iff_forbidden.mpr ⟨⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have e01 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
    have e12 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
    have e23 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
    have n02 : ¬ G.Adj (f 0) (f 2) := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    have n13 : ¬ G.Adj (f 1) (f 3) := fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    rcases not_both_K (f 0) (f 2) (f.injective.ne (by decide)) n02 with h0I | h2I <;>
      rcases not_both_K (f 1) (f 3) (f.injective.ne (by decide)) n13 with h1I | h3I
    · exact hI h0I h1I (f.injective.ne (by decide)) e01
    · have h1K : f 1 ∈ K := (hKI (f 1)).resolve_right fun h ↦
        hI h0I h (f.injective.ne (by decide)) e01
      have h2K : f 2 ∈ K := (hKI (f 2)).resolve_right fun h ↦
        hI h h3I (f.injective.ne (by decide)) e23
      rcases lt_trichotomy (π (f 1)) (π (f 2)) with hlt | heq | hgt
      · rcases (SimpleGraph.mem_closedNeighborSet G (f 2) (f 0)).mp
            ((hcl_nest hlt h1K h2K rfl rfl).1
              ((SimpleGraph.mem_closedNeighborSet G (f 1) (f 0)).mpr (Or.inr e01.symm))) with
          heq02 | hadj
        · exact absurd heq02 (f.injective.ne (by decide))
        · exact n02 hadj.symm
      · have hmem : f 0 ∈ G.closedNeighborSet (f 2) :=
          (htwin (π (f 1)) rfl heq.symm).1 h1K ▸
            (SimpleGraph.mem_closedNeighborSet G (f 1) (f 0)).mpr (Or.inr e01.symm)
        rcases (SimpleGraph.mem_closedNeighborSet G (f 2) (f 0)).mp hmem with heq02 | hadj
        · exact absurd heq02 (f.injective.ne (by decide))
        · exact n02 hadj.symm
      · rcases (SimpleGraph.mem_closedNeighborSet G (f 1) (f 3)).mp
            ((hcl_nest hgt h2K h1K rfl rfl).1
              ((SimpleGraph.mem_closedNeighborSet G (f 2) (f 3)).mpr (Or.inr e23))) with
          heq31 | hadj
        · exact absurd heq31 (f.injective.ne (by decide))
        · exact n13 hadj
    · exact hI h1I h2I (f.injective.ne (by decide)) e12
    · exact hI h2I h3I (f.injective.ne (by decide)) e23
  · rcases not_both_K (f 0) (f 2) (f.injective.ne (by decide))
        (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) with h0I | h2I <;>
      rcases not_both_K (f 1) (f 3) (f.injective.ne (by decide))
        (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) with h1I | h3I
    · exact hI h0I h1I (f.injective.ne (by decide)) (f.map_rel_iff.mpr (by decide))
    · exact hI h3I h0I (f.injective.ne (by decide)) (f.map_rel_iff.mpr (by decide))
    · exact hI h1I h2I (f.injective.ne (by decide)) (f.map_rel_iff.mpr (by decide))
    · exact hI h2I h3I (f.injective.ne (by decide)) (f.map_rel_iff.mpr (by decide))
  · rcases one_K (f (.inl 0)) (f (.inl 1)) (f.injective.ne (by decide))
        (f.map_rel_iff.mpr (by decide)) with h0K | h1K <;>
      rcases one_K (f (.inr 0)) (f (.inr 1)) (f.injective.ne (by decide))
        (f.map_rel_iff.mpr (by decide)) with h2K | h3K
    · exact absurd (hK h0K h2K (f.injective.ne (by decide)))
        (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
    · exact absurd (hK h0K h3K (f.injective.ne (by decide)))
        (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
    · exact absurd (hK h1K h2K (f.injective.ne (by decide)))
        (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
    · exact absurd (hK h1K h3K (f.injective.ne (by decide)))
        (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))

private lemma isRepairedNestedPartition_toGraphWith {r : ℕ} (c : CompactCreativeSeq r)
    (initBit : Bool) :
    IsRepairedNestedPartition (c.toGraphWith initBit) Sigma.fst initBit := by
  let G := c.toGraphWith initBit
  have hcl_mem : ∀ (i : Fin r) (x : Fin (c.sizes i)) (w : Σ k, Fin (c.sizes k)),
      SimpleGraph.thresholdBagType initBit i.val = true →
      (w ∈ G.closedNeighborSet ⟨i, x⟩ ↔
        w.1 ≤ i ∨ SimpleGraph.thresholdBagType initBit w.1.val = true) := fun i x ⟨j, y⟩ hi ↦ by
    rw [SimpleGraph.mem_closedNeighborSet, CompactCreativeSeq.toGraphWith_adj]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hij : (⟨i, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩ := fun h ↦ hlt.ne' (congrArg Sigma.fst h)
      simp [hlt.le, hij, hi]
    · by_cases hyx : y = x
      · subst hyx; simp
      · have hij : (⟨j, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩ :=
          fun h ↦ hyx (eq_of_heq (Sigma.mk.inj h).2).symm
        simp [hij, hi]
    · have hij : (⟨i, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩ := fun h ↦ hgt.ne (congrArg Sigma.fst h)
      simp only [not_le_of_gt hgt, hij, max_eq_right hgt.le, ne_eq, not_false_eq_true, true_and,
        false_or]
      exact ⟨fun h ↦ h.elim (fun h ↦ absurd (congrArg Sigma.fst h) hgt.ne') id, Or.inr⟩
  have hin_mem : ∀ (i : Fin r) (x : Fin (c.sizes i)) (w : Σ k, Fin (c.sizes k)),
      SimpleGraph.thresholdBagType initBit i.val = false →
      (w ∈ G.neighborSet ⟨i, x⟩ ↔
        i < w.1 ∧ SimpleGraph.thresholdBagType initBit w.1.val = true) := fun i x ⟨j, y⟩ hi ↦ by
    rw [SimpleGraph.mem_neighborSet, CompactCreativeSeq.toGraphWith_adj]
    rcases le_or_gt j i with hle | hgt
    · simp [not_lt_of_ge hle, max_eq_left hle, hi]
    · have hij : (⟨i, x⟩ : Σ k, Fin (c.sizes k)) ≠ ⟨j, y⟩ := fun h ↦ hgt.ne (congrArg Sigma.fst h)
      simp [hgt, hij, max_eq_right hgt.le]
  have mid_cell : ∀ {i₁ i₂ : Fin r} (hij : i₁ < i₂) (b : Bool),
      SimpleGraph.thresholdBagType initBit i₁.val = b →
      SimpleGraph.thresholdBagType initBit i₂.val = b →
      ∃ k : Fin r, i₁ < k ∧ k < i₂ ∧ SimpleGraph.thresholdBagType initBit k.val = !b :=
    fun {i₁ i₂} hij b h1 h2 ↦ by
      have hne_succ : i₂.val ≠ i₁.val + 1 := fun heq ↦ by
        have hsucc := SimpleGraph.thresholdBagType_succ initBit i₁.val
        rw [← heq, h2, h1] at hsucc; cases b <;> simp at hsucc
      have hlt_succ : i₁.val + 1 < i₂.val := by have : i₁.val < i₂.val := hij; omega
      refine ⟨⟨i₁.val + 1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr hlt_succ, ?_⟩
      rw [SimpleGraph.thresholdBagType_succ, h1]
  refine ⟨fun i ↦ ⟨⟨i, ⟨0, c.pos_sizes i⟩⟩, rfl⟩, fun u v ↦ ?_,
    ⟨_, CompactCreativeSeq.isEquitablePartition_toGraphWith c initBit⟩, ?_, ?_, ?_, ?_⟩
  · rw [c.degree_toGraphWith_eq_cellDegree initBit u.1 u.2,
      c.degree_toGraphWith_eq_cellDegree initBit v.1 v.2,
      (c.cellDegree_injective initBit).eq_iff]
  · intro i
    refine ⟨fun hi u hu v hv hne ↦ ?_, fun hi u hu v hv hne hadj ↦ ?_⟩
    · rw [CompactCreativeSeq.toGraphWith_adj]
      have hmax : max u.1 v.1 = i := by rw [hu, hv, max_self]
      exact ⟨hne, hmax ▸ hi⟩
    · rw [CompactCreativeSeq.toGraphWith_adj] at hadj
      have hmax : max u.1 v.1 = i := by rw [hu, hv, max_self]
      rw [hmax, hi] at hadj; exact Bool.false_ne_true hadj.2
  · rintro i ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hu hv
    dsimp only at hu hv; cases hu; cases hv
    exact ⟨fun hi ↦ Set.ext fun w ↦ (hcl_mem i x₁ w hi).trans (hcl_mem i x₂ w hi).symm,
      fun hi ↦ Set.ext fun w ↦ (hin_mem i x₁ w hi).trans (hin_mem i x₂ w hi).symm⟩
  · rintro i j ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hij hi hj hu hv
    dsimp only at hu hv; cases hu; cases hv
    refine ⟨fun w hw ↦ (hcl_mem j x₂ w hj).mpr ?_, fun hsup ↦ ?_⟩
    · rcases (hcl_mem i x₁ w hi).mp hw with hle | ht
      · exact .inl (hle.trans hij.le)
      · exact .inr ht
    · obtain ⟨k, h1k, hk2, hkb⟩ := mid_cell hij true hi hj
      rcases (hcl_mem i x₁ ⟨k, ⟨0, c.pos_sizes k⟩⟩ hi).mp
          (hsup ((hcl_mem j x₂ ⟨k, ⟨0, c.pos_sizes k⟩⟩ hj).mpr (.inl hk2.le))) with hle | ht
      · exact Fin.not_le.mpr h1k hle
      · exact Bool.false_ne_true (hkb.symm.trans ht)
  · rintro i j ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hij hi hj hu hv
    dsimp only at hu hv; cases hu; cases hv
    refine ⟨fun w hw ↦ (hin_mem i x₁ w hi).mpr ?_, fun hsup ↦ ?_⟩
    · rcases (hin_mem j x₂ w hj).mp hw with ⟨hlt, ht⟩
      exact ⟨hij.trans hlt, ht⟩
    · obtain ⟨k, h1k, hk2, hkb⟩ := mid_cell hij false hi hj
      exact Fin.not_lt.mpr hk2.le
        ((hin_mem j x₂ ⟨k, ⟨0, c.pos_sizes k⟩⟩ hj).mp
          (hsup ((hin_mem i x₁ ⟨k, ⟨0, c.pos_sizes k⟩⟩ hi).mpr ⟨h1k, hkb⟩))).1

private lemma isRepairedNestedPartition_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {r : ℕ} {π : W → Fin r} {firstClique : Bool}
    (hpart : IsRepairedNestedPartition H π firstClique) :
    IsRepairedNestedPartition G (π ∘ e) firstClique := by
  obtain ⟨hsurj, hdeg, ⟨M, heq⟩, hcells, htwin, hcl_nest, hin_nest⟩ := hpart
  have hcl_eq : ∀ u : V, G.closedNeighborSet u = e.symm '' H.closedNeighborSet (e u) :=
    fun u ↦ by rw [SimpleGraph.Iso.image_closedNeighborSet, e.symm_apply_apply]
  have hop_eq : ∀ u : V, G.neighborSet u = e.symm '' H.neighborSet (e u) := fun u ↦ by
    ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    exact ⟨fun hadj ↦ ⟨e x, e.map_adj_iff.mpr hadj, e.symm_apply_apply x⟩,
      fun ⟨y, hadj, hy⟩ ↦ hy ▸ by simpa using e.symm.map_adj_iff.mpr hadj⟩
  have img_ss : ∀ {s t : Set W}, s ⊂ t → e.symm '' s ⊂ e.symm '' t := fun {s t} ⟨hsub, hnot⟩ ↦
    ⟨Set.image_mono hsub, fun hsup ↦ hnot fun x hx ↦ by
      obtain ⟨y, hys, hyx⟩ := hsup ⟨x, hx, rfl⟩
      exact e.symm.injective hyx ▸ hys⟩
  refine ⟨hsurj.comp e.surjective, fun u v ↦ ?_, ⟨M, fun u b ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← e.degree_eq u, ← e.degree_eq v, hdeg]; rfl
  · have hsum : (∑ v ∈ Finset.univ.filter (fun v : V ↦ π (e v) = b), G.adjMatrix ℝ u v) =
        ∑ w ∈ Finset.univ.filter (fun w : W ↦ π w = b), H.adjMatrix ℝ (e u) w := by
      refine Finset.sum_bij (fun v _ ↦ e v)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun w hw ↦ ⟨e.symm w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, e.apply_symm_apply w⟩)
        (fun v _ ↦ ?_)
      by_cases hadj : G.Adj u v
      · have hadj' : H.Adj (e u) (e v) := e.map_adj_iff.mpr hadj
        simp [SimpleGraph.adjMatrix_apply, hadj, hadj']
      · have hadj' : ¬ H.Adj (e u) (e v) := fun h ↦ hadj (e.map_adj_iff.mp h)
        simp [SimpleGraph.adjMatrix_apply, hadj, hadj']
    exact hsum.trans (heq (e u) b)
  · intro i
    exact ⟨fun hi u hu v hv hne ↦ e.map_adj_iff.mp ((hcells i).1 hi hu hv (e.injective.ne hne)),
      fun hi u hu v hv hne hadj ↦
        (hcells i).2 hi hu hv (e.injective.ne hne) (e.map_adj_iff.mpr hadj)⟩
  · intro i u v hu hv
    exact ⟨fun hi ↦ by rw [hcl_eq u, hcl_eq v, (htwin i hu hv).1 hi],
      fun hi ↦ by rw [hop_eq u, hop_eq v, (htwin i hu hv).2 hi]⟩
  · intro i j u v hij hi hj hu hv
    rw [hcl_eq u, hcl_eq v]; exact img_ss (hcl_nest hij hi hj hu hv)
  · intro i j u v hij hi hj hu hv
    rw [hop_eq u, hop_eq v]; exact img_ss (hin_nest hij hi hj hu hv)

private lemma sigma_fin_ext {α : Type*} {f : α → ℕ} {a₁ a₂ : α}
    {x₁ : Fin (f a₁)} {x₂ : Fin (f a₂)} (ha : a₁ = a₂) (hx : x₁.val = x₂.val) :
    (⟨a₁, x₁⟩ : Σ a, Fin (f a)) = ⟨a₂, x₂⟩ := by
  subst ha; exact congrArg (Sigma.mk a₁) (Fin.ext hx)

private def collapseHeadSizes {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ) : Fin (r - 1) → ℕ :=
  fun j ↦ if j.val = 0 then 1 + a ⟨1, by omega⟩ else a ⟨j.val + 1, by omega⟩

private lemma lt_collapseHeadSizes_zero {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ)
    (x : ℕ) (hx : x < a ⟨1, by omega⟩) :
    1 + x < collapseHeadSizes hr a ⟨0, by omega⟩ := by
  simp only [collapseHeadSizes, ↓reduceIte]; omega

private lemma lt_collapseHeadSizes_succ {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ)
    {k : ℕ} (hk0 : k ≠ 0) (hkr : k + 1 < r) (x : ℕ) (hx : x < a ⟨k + 1, hkr⟩) :
    x < collapseHeadSizes hr a ⟨k, by omega⟩ := by
  simp only [collapseHeadSizes, hk0, ↓reduceIte]; exact hx

private def collapseHeadEquiv {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ) (ha0 : a ⟨0, by omega⟩ = 1) :
    (Σ i : Fin r, Fin (a i)) ≃ (Σ j : Fin (r - 1), Fin (collapseHeadSizes hr a j)) where
  toFun := fun ⟨i, x⟩ ↦
    if h0 : i.val = 0 then ⟨⟨0, by omega⟩, ⟨0, by simp [collapseHeadSizes]⟩⟩
    else if h1 : i.val = 1 then
      ⟨⟨0, by omega⟩, ⟨1 + x.val, lt_collapseHeadSizes_zero hr a x.val
        ((Fin.ext h1 : i = ⟨1, by omega⟩) ▸ x.isLt)⟩⟩
    else
      ⟨⟨i.val - 1, by omega⟩, ⟨x.val, lt_collapseHeadSizes_succ hr a (by omega) (by omega) x.val
        (show x.val < a ⟨i.val - 1 + 1, by omega⟩ by
          have hi0 : i.val ≠ 0 := h0
          have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by simp; omega)
          exact hi'.symm ▸ x.isLt)⟩⟩
  invFun := fun ⟨j, y⟩ ↦
    if hj0 : j.val = 0 then
      if hy0 : y.val = 0 then ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
      else ⟨⟨1, by omega⟩, ⟨y.val - 1, by
        have hsz : collapseHeadSizes hr a j = collapseHeadSizes hr a ⟨0, by omega⟩ :=
          congrArg (collapseHeadSizes hr a) (Fin.ext hj0)
        have hy : y.val < collapseHeadSizes hr a ⟨0, by omega⟩ := hsz ▸ y.isLt
        simp only [collapseHeadSizes, ↓reduceIte] at hy; omega⟩⟩
    else
      ⟨⟨j.val + 1, by omega⟩, ⟨y.val, by
        have hy : y.val < collapseHeadSizes hr a j := y.isLt
        simp only [collapseHeadSizes, hj0, ↓reduceIte] at hy; exact hy⟩⟩
  left_inv := by
    rintro ⟨i, x⟩; dsimp only
    by_cases h0 : i.val = 0
    · have h0' : i = ⟨0, by omega⟩ := Fin.ext h0
      have hx0 : x.val = 0 := by
        have : x.val < a ⟨0, by omega⟩ := h0' ▸ x.isLt; omega
      rw [dite_eq_left h0, dite_eq_left rfl, dite_eq_left rfl]
      exact sigma_fin_ext h0'.symm hx0.symm
    · by_cases h1 : i.val = 1
      · rw [dite_eq_right h0, dite_eq_left h1, dite_eq_left rfl,
          dite_eq_right (by omega : ¬ (1 + x.val = 0))]
        exact sigma_fin_ext (Fin.ext h1.symm) (by simp)
      · have hne0 : i.val - 1 ≠ 0 := by omega
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hne0]
        exact sigma_fin_ext (Fin.ext (by simp; omega)) rfl
  right_inv := by
    rintro ⟨j, y⟩; dsimp only
    by_cases hj0 : j.val = 0
    · by_cases hy0 : y.val = 0
      · rw [dite_eq_left hj0, dite_eq_left hy0, dite_eq_left rfl]
        exact sigma_fin_ext (Fin.ext hj0.symm) hy0.symm
      · rw [dite_eq_left hj0, dite_eq_right hy0]
        dsimp only
        rw [dite_eq_right (by decide : ¬ ((1 : ℕ) = 0)), dite_eq_left rfl]
        exact sigma_fin_ext (Fin.ext hj0.symm) (by simp; omega)
    · have hne0 : ¬ (j.val + 1 = 0) := by omega
      have hne1 : ¬ (j.val + 1 = 1) := by omega
      rw [dite_eq_right hj0, dite_eq_right hne0, dite_eq_right hne1]
      exact sigma_fin_ext (Fin.ext rfl) rfl

private lemma collapseHeadEquiv_fst {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ)
    (ha0 : a ⟨0, by omega⟩ = 1) (u : Σ i : Fin r, Fin (a i)) :
    (collapseHeadEquiv hr a ha0 u).1 = ⟨u.1.val - 1, by omega⟩ := by
  rcases u with ⟨i, x⟩; dsimp only [collapseHeadEquiv, Equiv.coe_fn_mk]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]; exact Fin.ext (by simp [h0])
  · by_cases h1 : i.val = 1
    · rw [dite_eq_right h0, dite_eq_left h1]; exact Fin.ext (by simp [h1])
    · rw [dite_eq_right h0, dite_eq_right h1]

private def collapseHeadIso {r : ℕ} (hr : 2 ≤ r) (initBit : Bool) (a : Fin r → ℕ)
    (ha0 : a ⟨0, by omega⟩ = 1) :
    SimpleGraph.thresholdBagGraph initBit a ≃g
      SimpleGraph.thresholdBagGraph (!initBit) (collapseHeadSizes hr a) where
  toEquiv := collapseHeadEquiv hr a ha0
  map_rel_iff' {u v} := by
    let φ := collapseHeadEquiv hr a ha0
    have hφ_inj : Function.Injective φ := φ.left_inv.injective
    rcases u with ⟨i₁, x₁⟩; rcases v with ⟨i₂, x₂⟩
    rw [SimpleGraph.thresholdBagGraph_adj, SimpleGraph.thresholdBagGraph_adj, hφ_inj.ne_iff,
      collapseHeadEquiv_fst hr a ha0 ⟨i₁, x₁⟩, collapseHeadEquiv_fst hr a ha0 ⟨i₂, x₂⟩]
    have htype : ∀ k : ℕ,
        SimpleGraph.thresholdBagType (!initBit) k =
          SimpleGraph.thresholdBagType initBit (k + 1) := fun k ↦ by
      rw [SimpleGraph.thresholdBagType_def, SimpleGraph.thresholdBagType_def]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> cases initBit <;> simp [h, Nat.add_mod]
    refine and_congr_right fun hne ↦ ?_
    rcases eq_or_ne (max i₁.val i₂.val) 0 with hm0 | hmpos
    · have hi1 : i₁ = ⟨0, by omega⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (hm0 ▸ le_max_left i₁.val i₂.val))
      have hi2 : i₂ = ⟨0, by omega⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (hm0 ▸ le_max_right i₁.val i₂.val))
      have hx1 : x₁.val = 0 := by
        have := x₁.isLt; have : a i₁ = 1 := (congrArg a hi1).trans ha0; omega
      have hx2 : x₂.val = 0 := by
        have := x₂.isLt; have : a i₂ = 1 := (congrArg a hi2).trans ha0; omega
      exact absurd (sigma_fin_ext (hi1.trans hi2.symm) (hx1.trans hx2.symm)) hne
    · dsimp only
      have hmax : (max (⟨i₁.val - 1, by omega⟩ : Fin (r - 1)) ⟨i₂.val - 1, by omega⟩).val =
          max i₁.val i₂.val - 1 := by
        rcases le_total i₁.val i₂.val with hle | hle
        · have hle' : (⟨i₁.val - 1, by omega⟩ : Fin (r - 1)) ≤ ⟨i₂.val - 1, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          rw [max_eq_right hle', max_eq_right hle]
        · have hle' : (⟨i₂.val - 1, by omega⟩ : Fin (r - 1)) ≤ ⟨i₁.val - 1, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          rw [max_eq_left hle', max_eq_left hle]
      rw [hmax, htype, show max i₁.val i₂.val - 1 + 1 = max i₁.val i₂.val by omega,
        show (max i₁ i₂).val = max i₁.val i₂.val by
          rcases le_total i₁ i₂ with h | h
          · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
          · rw [max_eq_left h, max_eq_left (Fin.le_def.mp h)]]

/-- A finite simple graph `G` is a threshold graph if and only if there exist `r : ℕ`,
`firstClique : Bool`, and a partition `π : V → Fin r` satisfying
`IsRepairedNestedPartition G π firstClique`. -/
theorem repaired_theoNested_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsThresholdGraph ↔
      ∃ (r : ℕ) (firstClique : Bool) (π : V → Fin r),
        IsRepairedNestedPartition G π firstClique := by
  refine ⟨fun hG ↦ ?_, fun ⟨_, _, _, hpart⟩ ↦ isThresholdGraph_of_isRepairedNestedPartition hpart⟩
  rcases Nat.lt_trichotomy (Fintype.card V) 1 with h0 | h1 | h2
  · have h0' : Fintype.card V = 0 := by omega
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0'
    refine ⟨0, false, fun v ↦ (hempty.false v).elim, ?_⟩
    refine ⟨fun i ↦ Fin.elim0 i, fun u ↦ (hempty.false u).elim,
      ⟨0, fun u ↦ (hempty.false u).elim⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      ⟨fun {i} ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩⟩
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨1, false, fun _ ↦ 0, ?_⟩
    refine ⟨fun i ↦ ⟨v₀, Fin.ext (by omega)⟩, fun u v ↦ by simp [Subsingleton.elim u v],
      ⟨0, fun u b ↦ ?_⟩, fun i ↦ ?_, fun i u v _ _ ↦ ?_,
      ⟨fun {i j u v} hij _ _ _ _ ↦ absurd (Subsingleton.elim i j) hij.ne,
       fun {i j u v} hij _ _ _ _ ↦ absurd (Subsingleton.elim i j) hij.ne⟩⟩
    · simp only [Matrix.zero_apply]
      exact Finset.sum_eq_zero fun v _ ↦ by
        rw [Subsingleton.elim v u, SimpleGraph.adjMatrix_apply]; simp
    · exact ⟨fun _ u _ v _ hne ↦ absurd (Subsingleton.elim u v) hne,
        fun _ u _ v _ hne _ ↦ absurd (Subsingleton.elim u v) hne⟩
    · exact ⟨fun _ ↦ by rw [Subsingleton.elim u v], fun _ ↦ by rw [Subsingleton.elim u v]⟩
  · let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨r, hr, a, ha, ⟨e⟩⟩ := hG.exists_pos_iso_thresholdBagGraph
    by_cases ha0 : 2 ≤ a ⟨0, hr⟩
    · let c : CompactCreativeSeq r := ⟨a, hr, ha0, ha⟩
      exact ⟨r, false, fun v ↦ (e v).1,
        isRepairedNestedPartition_of_iso e (isRepairedNestedPartition_toGraphWith c false)⟩
    · have ha01 : a ⟨0, hr⟩ = 1 := by have := ha ⟨0, hr⟩; omega
      have hr2 : 2 ≤ r := by
        by_contra hlt; have hr1 : r = 1 := by omega
        subst hr1
        have hcard : Fintype.card V = 1 := by
          rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma, Fin.sum_univ_one,
            Fintype.card_fin]
          exact ha01
        omega
      have hr' : 0 < r - 1 := by omega
      have ha'0 : 2 ≤ collapseHeadSizes hr2 a ⟨0, hr'⟩ := by
        have := ha ⟨1, by omega⟩; simp [collapseHeadSizes]; omega
      have ha' : ∀ j : Fin (r - 1), 1 ≤ collapseHeadSizes hr2 a j := fun j ↦ by
        have h1 := ha ⟨1, by omega⟩; have h2 := ha ⟨j.val + 1, by omega⟩
        simp only [collapseHeadSizes]; split_ifs <;> omega
      let c : CompactCreativeSeq (r - 1) := ⟨collapseHeadSizes hr2 a, hr', ha'0, ha'⟩
      let e' := e.trans (collapseHeadIso hr2 false a ha01)
      exact ⟨r - 1, true, fun v ↦ (e' v).1,
        isRepairedNestedPartition_of_iso e' (isRepairedNestedPartition_toGraphWith c true)⟩

/-- Every connected finite threshold graph `G` on `2 ≤ Fintype.card V` vertices is isomorphic to
`c.toGraph` for some compact creative sequence `c : CompactCreativeSeq r`, which in particular
satisfies `IsRepairedNestedPartition c.toGraph Sigma.fst (decide (Odd r))`. -/
theorem exists_iso_compactCreativeSeq_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : G.IsThresholdGraph)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ (r : ℕ) (c : CompactCreativeSeq r), Nonempty (G ≃g c.toGraph) := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, hr, a, ha, ⟨e⟩⟩ := hG.exists_pos_iso_thresholdBagGraph
  have hconn_bag : (SimpleGraph.thresholdBagGraph false a).Connected := e.connected_iff.mp hconn
  rw [SimpleGraph.connected_thresholdBagGraph_iff hr false ha] at hconn_bag
  have hlast : SimpleGraph.thresholdBagType false (r - 1) = true := by
    rcases hconn_bag with h | ⟨r1, ha0⟩
    · exact h
    · subst r1
      have ha0' : a 0 = 1 := ha0
      have hc1 : Fintype.card V = 1 := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma, Fin.sum_univ_one]; simp [ha0']
      omega
  have hr2 : 2 ≤ r := by
    by_contra hlt; have hr1 : r = 1 := by omega
    subst hr1; simp [SimpleGraph.thresholdBagType_zero] at hlast
  have hodd_sub : (r - 1) % 2 = 1 := by simp [SimpleGraph.thresholdBagType_def] at hlast; omega
  have hnodd : decide (Odd r) = false := by
    simp [Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr (by omega : r % 2 = 0))]
  by_cases ha0 : 2 ≤ a ⟨0, hr⟩
  · refine ⟨r, ⟨a, hr, ha0, ha⟩,
      ⟨{ toEquiv := e.toEquiv,
         map_rel_iff' := fun {u v} ↦ by
           rw [CompactCreativeSeq.toGraph_adj, hnodd]; dsimp only
           exact (SimpleGraph.thresholdBagGraph_adj).symm.trans e.map_rel_iff }⟩⟩
  · have ha01 : a ⟨0, hr⟩ = 1 := by have := ha ⟨0, hr⟩; omega
    have hr' : 0 < r - 1 := by omega
    have hodd' : decide (Odd (r - 1)) = true := decide_eq_true (Nat.odd_iff.mpr hodd_sub)
    have ha'0 : 2 ≤ collapseHeadSizes hr2 a ⟨0, hr'⟩ := by
      have := ha ⟨1, by omega⟩; simp [collapseHeadSizes]; omega
    have ha' : ∀ j : Fin (r - 1), 1 ≤ collapseHeadSizes hr2 a j := fun j ↦ by
      have h1 := ha ⟨1, by omega⟩; have h2 := ha ⟨j.val + 1, by omega⟩
      simp only [collapseHeadSizes]; split_ifs <;> omega
    let c : CompactCreativeSeq (r - 1) := ⟨collapseHeadSizes hr2 a, hr', ha'0, ha'⟩
    refine ⟨r - 1, c, ⟨e.trans ((collapseHeadIso hr2 false a ha01).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {u v} ↦ by
          rw [CompactCreativeSeq.toGraph_adj, hodd', SimpleGraph.thresholdBagGraph_adj]
          rfl })⟩⟩

end NeighborhoodNesting

/-! ### Block Adjacency Characterization -/

section BlockAdjacency

/-- Paper-literal block adjacency predicate on a partition `π : V → Fin r`: diagonal blocks
alternate between cliques and cocliques (`SimpleGraph.thresholdBagType initBit (π u).val = true`),
while for `π u ≠ π v` the off-diagonal blocks `B_{i(i+1)}, ..., B_{ir}` alternate between `J`
and `0` starting with `J` if `B_{ii}` is a clique and `0` if `B_{ii}` is a coclique (which is
equivalent to `SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = false`). -/
@[expose, nolint defsWithUnderscore]
def HasPaperLiteralBlockAdj {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (π : V → Fin r) (initBit : Bool) : Prop :=
  ∀ u v : V, G.Adj u v ↔
    u ≠ v ∧
      if π u = π v then SimpleGraph.thresholdBagType initBit (π u).val = true
      else SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = false

/-- Definitional expansion of `HasPaperLiteralBlockAdj`. -/
lemma hasPaperLiteralBlockAdj_def {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (π : V → Fin r) (initBit : Bool) :
    HasPaperLiteralBlockAdj G π initBit =
      ∀ u v : V, G.Adj u v ↔
        u ≠ v ∧
          if π u = π v then SimpleGraph.thresholdBagType initBit (π u).val = true
          else SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = false := rfl

/-- Logical characterization of `HasPaperLiteralBlockAdj`. -/
@[simp, grind =]
theorem hasPaperLiteralBlockAdj_iff {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (π : V → Fin r) (initBit : Bool) :
    HasPaperLiteralBlockAdj G π initBit ↔
      ∀ u v : V, G.Adj u v ↔
        u ≠ v ∧
          if π u = π v then SimpleGraph.thresholdBagType initBit (π u).val = true
          else SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = false := Iff.rfl

private lemma thresholdBagType_max_eq_false_iff_alternating (initBit : Bool) {i j : ℕ}
    (hij : i < j) :
    SimpleGraph.thresholdBagType initBit j = false ↔
      decide ((j - i) % 2 = 1) = SimpleGraph.thresholdBagType initBit i := by
  rw [SimpleGraph.thresholdBagType_def, SimpleGraph.thresholdBagType_def]
  have hmod : j % 2 = (i % 2 + (j - i) % 2) % 2 := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hij.le]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one (j - i) with hji | hji <;>
    cases initBit <;> simp [hmod, hi, hji]

/-- Off-diagonal equivalence justifying `HasPaperLiteralBlockAdj`: for distinct cell indices
`a ≠ b`, `SimpleGraph.thresholdBagType initBit (max a b).val = false` iff the step parity
`((max a b).val - (min a b).val) % 2 = 1` matches
`SimpleGraph.thresholdBagType initBit (min a b).val` (i.e. off-diagonal blocks
`B_{i(i+1)}, ..., B_{ir}` alternate between `J` and `0` starting with `J` when `B_{ii}` is a
clique and `0` when `B_{ii}` is a coclique). -/
theorem hasPaperLiteralBlockAdj_offDiag_iff (initBit : Bool) {r : ℕ} {a b : Fin r}
    (hab : a ≠ b) :
    SimpleGraph.thresholdBagType initBit (max a b).val = false ↔
      decide (((max a b).val - (min a b).val) % 2 = 1) =
        SimpleGraph.thresholdBagType initBit (min a b).val := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [max_eq_right hlt.le, min_eq_left hlt.le]
    exact thresholdBagType_max_eq_false_iff_alternating initBit hlt
  · rw [max_eq_left hgt.le, min_eq_right hgt.le]
    exact thresholdBagType_max_eq_false_iff_alternating initBit hgt

/-- Bag sizes `(2, 1, 2)` for the 5-vertex threshold graph `C(2, 1, 2)`. -/
@[nolint defsWithUnderscore]
abbrev c212Size : Fin 3 → ℕ | 0 => 2 | 1 => 1 | 2 => 2

/-- The 5-vertex connected threshold graph `C(2, 1, 2)`
(`SimpleGraph.thresholdBagGraph true ![2, 1, 2]`) consisting of a `K₂` clique cell, a `K₁`
coclique cell, and a dominating `K₂` clique cell. -/
@[expose, nolint defsWithUnderscore]
def c212Graph : SimpleGraph (Σ i : Fin 3, Fin (c212Size i)) :=
  SimpleGraph.thresholdBagGraph true c212Size

/-- Definitional expansion of `c212Graph`. -/
lemma c212Graph_def : c212Graph = SimpleGraph.thresholdBagGraph true c212Size := rfl

/-- Decidable adjacency instance for `c212Graph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelC212GraphAdj : DecidableRel c212Graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.thresholdBagGraph true c212Size).Adj)

/-- `c212Graph` is a threshold graph. -/
theorem isThresholdGraph_c212Graph : c212Graph.IsThresholdGraph :=
  SimpleGraph.isThresholdGraph_thresholdBagGraph true c212Size

/-- The 5-vertex threshold graph `c212Graph` (`C(2, 1, 2)`) admits no surjective partition
`π : (Σ i : Fin 3, Fin (c212Size i)) → Fin r` satisfying `HasPaperLiteralBlockAdj`. -/
theorem not_hasPaperLiteralBlockAdj_c212Graph {r : ℕ} (initBit : Bool)
    (π : (Σ i : Fin 3, Fin (c212Size i)) → Fin r) (hsurj : Function.Surjective π) :
    ¬ HasPaperLiteralBlockAdj c212Graph π initBit := by
  intro hlit
  let v00 : Σ i : Fin 3, Fin (c212Size i) := ⟨0, 0⟩
  let v01 : Σ i : Fin 3, Fin (c212Size i) := ⟨0, 1⟩
  let v10 : Σ i : Fin 3, Fin (c212Size i) := ⟨1, 0⟩
  let v20 : Σ i : Fin 3, Fin (c212Size i) := ⟨2, 0⟩
  let v21 : Σ i : Fin 3, Fin (c212Size i) := ⟨2, 1⟩
  have a01 : c212Graph.Adj v00 v01 := by decide
  have a2021 : c212Graph.Adj v20 v21 := by decide
  have n0010 : ¬ c212Graph.Adj v00 v10 := by decide
  have n0110 : ¬ c212Graph.Adj v01 v10 := by decide
  have a20_all : ∀ x, x ≠ v20 → c212Graph.Adj v20 x := by decide
  have a21_all : ∀ x, x ≠ v21 → c212Graph.Adj v21 x := by decide
  have hr_pos : 0 < r := Fin.pos (π v00)
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    have h01 : π v00 = π v01 := Fin.ext (by have := (π v00).isLt; have := (π v01).isLt; omega)
    have h010 : π v00 = π v10 := Fin.ext (by have := (π v00).isLt; have := (π v10).isLt; omega)
    have ht := ((hlit v00 v01).mp a01).2
    split_ifs at ht
    have ht0 : SimpleGraph.thresholdBagType initBit (π v00).val = true := ht
    exact n0010 ((hlit v00 v10).mpr ⟨by decide, by split_ifs; exact ht0⟩)
  let last : Fin r := ⟨r - 1, by omega⟩
  let penult : Fin r := ⟨r - 2, by omega⟩
  cases hlast : SimpleGraph.thresholdBagType initBit last.val
  · have hno_in_last : ∀ {x y}, π x = last → π y = last → ¬ c212Graph.Adj x y :=
      fun {x y} hx hy hadj ↦ by
        have h := ((hlit x y).mp hadj).2
        split_ifs at h with heq
        · rw [hx, hlast] at h; exact Bool.false_ne_true h
        · exact heq (hx.trans hy.symm)
    have hnadj_to_last : ∀ {x y}, π x = last → ¬ c212Graph.Adj x y → π y = last :=
      fun {x y} hx hnadj ↦ by
        by_contra hy
        have hlt : π y < last := lt_of_le_of_ne
          (Fin.le_def.mpr (by have := (π y).isLt; dsimp [last]; omega)) hy
        have hmax : max (π x) (π y) = last := by rw [hx]; exact max_eq_left hlt.le
        have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
        have hne_pi : π x ≠ π y := fun h ↦ hy (h.symm.trans hx)
        refine hnadj ((hlit x y).mpr ⟨hxy, ?_⟩)
        split_ifs with heq
        · exact absurd heq hne_pi
        · rw [hmax]; exact hlast
    have hv10_ne : π v10 ≠ last := fun hv10 ↦ by
      have hv00 := hnadj_to_last hv10 fun h ↦ n0010 h.symm
      have hv01 := hnadj_to_last hv10 fun h ↦ n0110 h.symm
      exact hno_in_last hv00 hv01 a01
    have hv00_ne : π v00 ≠ last := fun hv00 ↦ hv10_ne (hnadj_to_last hv00 n0010)
    have hv01_ne : π v01 ≠ last := fun hv01 ↦ hv10_ne (hnadj_to_last hv01 n0110)
    obtain ⟨z, hz_ne, hz_all, hzfst⟩ :
        ∃ z, π z ≠ last ∧ (∀ x, x ≠ z → c212Graph.Adj z x) ∧ z.1 = 2 := by
      by_cases h20 : π v20 = last
      · refine ⟨v21, fun h21 ↦ hno_in_last h20 h21 a2021, a21_all, rfl⟩
      · exact ⟨v20, h20, a20_all, rfl⟩
    have hpen : SimpleGraph.thresholdBagType initBit penult.val = true := by
      have hs := SimpleGraph.thresholdBagType_succ initBit penult.val
      have hval : penult.val + 1 = last.val := by dsimp [penult, last]; omega
      rw [hval, hlast] at hs
      cases hp : SimpleGraph.thresholdBagType initBit penult.val
      · simp [hp] at hs
      · rfl
    have hno_below_pen : ∀ {x y}, π x = penult → π y < penult → ¬ c212Graph.Adj x y :=
      fun {x y} hx hy hadj ↦ by
        have hne_pi : π x ≠ π y := hx ▸ hy.ne'
        have h := ((hlit x y).mp hadj).2
        split_ifs at h with heq
        · exact hne_pi heq
        · rw [max_eq_left (hx ▸ hy.le), hx, hpen] at h
          exact Bool.false_ne_true h.symm
    have hz_le : π z ≤ penult := by
      rw [Fin.le_def]
      have hlt := (π z).isLt
      have hne : (π z).val ≠ r - 1 := fun h ↦ hz_ne (Fin.ext h)
      dsimp [penult]; omega
    rcases eq_or_lt_of_le hz_le with hz_eq | hz_lt
    · have hcell_pen : ∀ {x}, π x ≠ last → c212Graph.Adj z x → π x = penult :=
        fun {x} hx_ne hadj ↦ by
          have hx_le : π x ≤ penult := by
            rw [Fin.le_def]
            have hlt := (π x).isLt
            have hne : (π x).val ≠ r - 1 := fun h ↦ hx_ne (Fin.ext h)
            dsimp [penult]; omega
          rcases eq_or_lt_of_le hx_le with h | h
          · exact h
          · exact absurd hadj (hno_below_pen hz_eq h)
      have hv00_pen : π v00 = penult :=
        hcell_pen hv00_ne (hz_all v00 fun h ↦ by
          have h1 := (congrArg Sigma.fst h).trans hzfst; exact absurd h1 (by decide))
      have hv10_pen : π v10 = penult :=
        hcell_pen hv10_ne (hz_all v10 fun h ↦ by
          have h1 := (congrArg Sigma.fst h).trans hzfst; exact absurd h1 (by decide))
      refine n0010 ((hlit v00 v10).mpr ⟨by decide, ?_⟩)
      split_ifs with heq
      · rw [hv00_pen]; exact hpen
      · exact absurd (hv00_pen.trans hv10_pen.symm) heq
    · obtain ⟨y, hy⟩ := hsurj penult
      have hyz : y ≠ z := fun h ↦ hz_lt.ne (h ▸ hy)
      exact hno_below_pen hy hz_lt ((hz_all y hyz).symm)
  · have hconn : c212Graph.Connected := by
      refine ⟨fun a b ↦ ?_⟩
      have hr : ∀ x, c212Graph.Reachable x v20 := fun x ↦ by
        by_cases hx : x = v20
        · subst hx; exact Reachable.rfl
        · exact (a20_all x hx).symm.reachable
      exact (hr a).trans (hr b).symm
    have hclosed : ∀ {x y}, c212Graph.Adj x y → π x = last → π y = last := by
      intro x y hadj hx
      by_contra hy
      have hne_pi : π x ≠ π y := fun h ↦ hy (h.symm.trans hx)
      have hle : π y ≤ last := Fin.le_def.mpr (by have := (π y).isLt; dsimp [last]; omega)
      have h := ((hlit x y).mp hadj).2
      split_ifs at h with heq
      · exact hne_pi heq
      · rw [max_eq_left (hx ▸ hle), hx, hlast] at h
        exact Bool.false_ne_true h.symm
    have hwalk : ∀ {a b}, c212Graph.Walk a b → π a = last → π b = last := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed hadj ha)
    obtain ⟨a, ha⟩ := hsurj last
    obtain ⟨b, hb⟩ := hsurj penult
    obtain ⟨p⟩ := hconn a b
    have hpe : penult = last := hb.symm.trans (hwalk p ha)
    have hval := congrArg Fin.val hpe
    dsimp [penult, last] at hval; omega

/-- Canonical 3-cell partition `Fin 5 → Fin 3` with cell sizes `2, 1, 2`. -/
@[expose, nolint defsWithUnderscore]
def blockAdjCell : Fin 5 → Fin 3 := ![0, 0, 1, 2, 2]

/-- `blockAdjCell` is surjective onto `Fin 3`. -/
theorem surjective_blockAdjCell : Function.Surjective blockAdjCell := by decide

/-- Computable adjacency relation for `blockAdjCounterexample` (`K₃ ⊔ K₂` on `Fin 5`). -/
@[expose, nolint defsWithUnderscore]
def blockAdjBool (u v : Fin 5) : Bool :=
  let cu := (blockAdjCell u).val; let cv := (blockAdjCell v).val
  u != v && if cu == cv then cu % 2 == 0 else (if Nat.ble cu cv then cv else cu) % 2 == 1

/-- Symmetry of the computable adjacency predicate `blockAdjBool`. -/
theorem blockAdjBool_symm :
    ∀ u v : Fin 5, blockAdjBool u v = true → blockAdjBool v u = true := by decide

/-- Irreflexivity of the computable adjacency predicate `blockAdjBool`. -/
theorem blockAdjBool_loopless : ∀ u : Fin 5, ¬ (blockAdjBool u u = true) := by decide

/-- Explicit 5-vertex non-threshold counterexample `K₃ ⊔ K₂` satisfying `HasPaperLiteralBlockAdj`
with respect to `blockAdjCell` and `initBit = true`. -/
@[expose, nolint defsWithUnderscore]
def blockAdjCounterexample : SimpleGraph (Fin 5) where
  Adj u v := blockAdjBool u v = true
  symm := ⟨fun u v h ↦ blockAdjBool_symm u v h⟩
  loopless := ⟨fun u h ↦ blockAdjBool_loopless u h⟩

/-- Decidable adjacency instance for `blockAdjCounterexample`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelBlockAdjCounterexampleAdj :
    DecidableRel blockAdjCounterexample.Adj := fun u v ↦
  inferInstanceAs (Decidable (blockAdjBool u v = true))

/-- `blockAdjCounterexample` satisfies `HasPaperLiteralBlockAdj` for `blockAdjCell` and `true`. -/
theorem hasPaperLiteralBlockAdj_blockAdjCounterexample :
    HasPaperLiteralBlockAdj blockAdjCounterexample blockAdjCell true := by
  have hbag : ∀ k : ℕ, SimpleGraph.thresholdBagType true k = decide (k % 2 = 0) := fun k ↦ by
    rw [SimpleGraph.thresholdBagType_def]; simp
  intro u v; simp only [hbag]; fin_cases u <;> fin_cases v <;> decide

/-- Explicit induced `2K₂` embedding `(.inl 0 ↦ 0, .inl 1 ↦ 1, .inr 0 ↦ 3, .inr 1 ↦ 4)` into
`blockAdjCounterexample`. -/
@[nolint defsWithUnderscore]
def twoK2GraphEmbeddingBlockAdjCounterexample :
    SimpleGraph.twoK2Graph ↪g blockAdjCounterexample :=
  SimpleGraph.twoK2GraphEmbedding (v₀ := (0 : Fin 5)) (v₁ := 1) (v₂ := 3) (v₃ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `blockAdjCounterexample` is not a threshold graph. -/
theorem not_isThresholdGraph_blockAdjCounterexample :
    ¬ blockAdjCounterexample.IsThresholdGraph :=
  fun h ↦ h.isEmpty_twoK2Graph_embedding.false
    twoK2GraphEmbeddingBlockAdjCounterexample

/-- Repaired block adjacency characterization: two distinct vertices `u ≠ v` are adjacent in `G`
iff `SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = true`, including intra-cell
edges when `π u = π v` lies in a join cell. -/
@[expose, nolint defsWithUnderscore]
def HasThresholdBlockAdj {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (π : V → Fin r) (initBit : Bool) : Prop :=
  ∀ u v : V, G.Adj u v ↔
    u ≠ v ∧ SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = true

/-- Definitional expansion of `HasThresholdBlockAdj`. -/
lemma hasThresholdBlockAdj_def {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (π : V → Fin r) (initBit : Bool) :
    HasThresholdBlockAdj G π initBit =
      ∀ u v : V, G.Adj u v ↔
        u ≠ v ∧ SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = true := rfl

/-- Logical characterization of `HasThresholdBlockAdj`. -/
@[simp, grind =]
theorem hasThresholdBlockAdj_iff {V : Type*} (G : SimpleGraph V) {r : ℕ}
    (π : V → Fin r) (initBit : Bool) :
    HasThresholdBlockAdj G π initBit ↔
      ∀ u v : V, G.Adj u v ↔
        u ≠ v ∧ SimpleGraph.thresholdBagType initBit (max (π u) (π v)).val = true := Iff.rfl

/-- A finite simple graph `G` is a threshold graph if and only if there exist `r : ℕ`,
`initBit : Bool`, and a surjective partition `π : V → Fin r` satisfying
`HasThresholdBlockAdj G π initBit`. -/
theorem isThresholdGraph_iff_hasThresholdBlockAdj {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsThresholdGraph ↔
      ∃ (r : ℕ) (initBit : Bool) (π : V → Fin r),
        Function.Surjective π ∧ HasThresholdBlockAdj G π initBit := by
  cases nonempty_fintype V
  refine ⟨fun hG ↦ ?_, fun ⟨r, initBit, π, _, hadj⟩ ↦ ?_⟩
  · obtain ⟨r, a, ha, ⟨e⟩⟩ := hG.exists_iso_thresholdBagGraph
    refine ⟨r, false, fun v ↦ (e v).1, fun i ↦ ⟨e.symm ⟨i, ⟨0, ha i⟩⟩, by simp⟩, fun u v ↦ ?_⟩
    rw [← e.map_adj_iff, SimpleGraph.thresholdBagGraph_adj, e.injective.ne_iff]
  · let a : Fin r → ℕ := fun i ↦ Fintype.card {v : V // π v = i}
    let φ : V ≃ Σ i : Fin r, Fin (a i) :=
      (Equiv.sigmaFiberEquiv π).symm.trans (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin _)
    have hiso : G ≃g SimpleGraph.thresholdBagGraph initBit a :=
      { toEquiv := φ
        map_rel_iff' := fun {u v} ↦ by
          rw [SimpleGraph.thresholdBagGraph_adj, φ.injective.ne_iff]; exact (hadj u v).symm }
    exact hiso.isThresholdGraph_iff.mpr (SimpleGraph.isThresholdGraph_thresholdBagGraph initBit a)

end BlockAdjacency

end Papers.arxiv_2605_03645
