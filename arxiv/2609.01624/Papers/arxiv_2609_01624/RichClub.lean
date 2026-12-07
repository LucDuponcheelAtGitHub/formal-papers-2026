module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_01624.Density
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Filtrations and Unnormalized Hyper-Rich Club Curves on TO-Hypergraphs

This module formalizes vertex centrality filtrations, unnormalized graph and digraph rich club
curves, the abstract hyper-rich club framework, tiered and positional hyper-rich club curves on
totally ordered hypergraphs (TO-hypergraphs), `k = 2` directed-graph recovery theorems and the
`ℓ = 0` isolated-vertex boundary phenomenon, the worked `8`-vertex `3`-uniform pipeline filtration
example, and unnormalized combined `I`-hyper-rich club curves.

## Main declarations

- `Papers.arxiv_2609_01624.centralityFiltration`, `Papers.arxiv_2609_01624.maxCentrality`:
  general vertex centrality filtrations `W_ℓ` and attained maximum centrality `m`, satisfying
  `W_0 = V`, antitonicity `W_0 ⊇ W_1 ⊇ ⋯`, and `W_m ⊃ W_{m+1} = ∅` when `V` is nonempty.
- `Papers.arxiv_2609_01624.finsetSimpleGraphDensity`,
  `Papers.arxiv_2609_01624.finsetDigraphDensity`,
  `Papers.arxiv_2609_01624.simpleGraphRichClubCurve`,
  `Papers.arxiv_2609_01624.digraphOutRichClubCurve`,
  `Papers.arxiv_2609_01624.digraphInRichClubCurve`,
  `Papers.arxiv_2609_01624.digraphTotalRichClubCurve`: vertex-subset graph/digraph densities,
  undirected and directed degree filtrations, and unnormalized graph rich club curves.
- `Papers.arxiv_2609_01624.abstractRichClubCurve`,
  `Papers.arxiv_2609_01624.abstractNormalizedRichClubCurve`: unnormalized and null-model
  normalized curves in the abstract hyper-rich club framework.
- `Papers.arxiv_2609_01624.SubhypergraphMode`, `Papers.arxiv_2609_01624.KDensityMode`,
  `Papers.arxiv_2609_01624.TOHypergraph.induceByMode`,
  `Papers.arxiv_2609_01624.kDensityByMode`,
  `Papers.arxiv_2609_01624.tieredSubhypergraph`,
  `Papers.arxiv_2609_01624.posTieredSubhypergraph`,
  `Papers.arxiv_2609_01624.tieredRichClubCurve`,
  `Papers.arxiv_2609_01624.posTieredRichClubCurve`,
  `Papers.arxiv_2609_01624.weightedKEdgeCount`,
  `Papers.arxiv_2609_01624.tieredWeightedEdgeCurve`: tiered and positional unnormalized
  hyper-rich club curves and weighted subedge-count curves.
- `Papers.arxiv_2609_01624.tieredRichClubCurve_two_ofDigraph`,
  `Papers.arxiv_2609_01624.posTieredRichClubCurve_two_one_ofDigraph`,
  `Papers.arxiv_2609_01624.posTieredRichClubCurve_two_two_ofDigraph`,
  `Papers.arxiv_2609_01624.tieredRichClubCurve_two_zero_ofDigraph_of_noIsolated`,
  `Papers.arxiv_2609_01624.tieredRichClubCurve_two_zero_isolated_counterexample`: exact recovery
  of directed-graph rich club curves at `k = 2` for all `ℓ ≥ 1` (and at `ℓ = 0` when no vertices
  are isolated), together with the `ℓ = 0` counterexample in the presence of isolated vertices.
- `Papers.arxiv_2609_01624.pipelineExampleH`: the `8`-vertex `3`-uniform TO-hypergraph example
  verifying all filtration cardinalities, cropped weighted edge counts, cropped reduced rich club
  values, and regularity/simplicity contrasts between strict and cropped filtrations.
- `Papers.arxiv_2609_01624.combinedSubhypergraph`,
  `Papers.arxiv_2609_01624.combinedRichClubCurve`,
  `Papers.arxiv_2609_01624.combinedRichClubCurve_singleton_strict`: unnormalized combined
  `I`-hyper-rich club curves and singleton agreement with strict reduced tiered curves.

## Source correspondence

- `arXiv:2609.01624v2`, Section 3 (`preliminaries.tex:264-289`):
  degree filtrations and unnormalized rich club curves for undirected and directed graphs.
- `arXiv:2609.01624v2`, Section 4.1 (`to_richclub.tex:6-22`):
  abstract hyper-rich club curve and null-model normalization.
- `arXiv:2609.01624v2`, Section 4.3 (`to_richclub.tex:186-252`) and Section 4.5
  (`to_richclub.tex:364-379`): tiered and positional unnormalized
  hyper-rich club curves, `k = 2` directed-graph recovery, weighted subedge-count curve `Φ^k(ℓ)`,
  and the `8`-vertex `3`-tier worked filtration and pipeline table.
- `arXiv:2609.01624v2`, Section 4.6 (`to_richclub.tex:459-475`): unnormalized combined
  `I`-hyper-rich club curves.

In Section 4.3 (`to_richclub.tex:204-208`), the text
states without restriction on `ℓ` that at `k = 2` the tiered hyper-rich club curve `φ^2(ℓ)`
recovers the standard rich club curve of a directed graph on `[m^2]_0` for any choice of density or
subhypergraph type (and similarly at positions `i = 1, 2` for out- and in-degree). Because
`H^2 = (V^2, E^2)` is defined as the edge-induced subhypergraph on `2`-edges
(`preliminaries.tex:146-151`), its vertex set `V^2` omits isolated
vertices of `D` (`d^2(v) = 0`), whereas at `ℓ = 0` the graph degree filtration retains `W_0 = V`.
On `Fin 3` with the single arc `(0, 1)` and isolated vertex `2`, the standard digraph rich club
curve at `ℓ = 0` equals `1 / 6`, while `φ^2(0) = 1 / 2` for every subhypergraph and `2`-density
mode (`tieredRichClubCurve_two_zero_isolated_counterexample`). For all `ℓ ≥ 1` (where every vertex
in `W_ℓ` has degree at least `1` and hence lies in `V^2`), and also at `ℓ = 0` whenever `D` has no
isolated vertices, exact equality holds for all modes (`tieredRichClubCurve_two_ofDigraph`,
`posTieredRichClubCurve_two_one_ofDigraph`, `posTieredRichClubCurve_two_two_ofDigraph`,
`tieredRichClubCurve_two_zero_ofDigraph_of_noIsolated`).
-/

public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators

/-! ### 1. Vertex centrality filtrations and graph rich club curves -/

section GraphRichClub

/-- Vertex subset `W_ℓ = {v ∈ verts | ℓ ≤ deg v}` at filtration level `ℓ` with respect to a
vertex centrality function `deg : V → ℕ`. -/
def centralityFiltration {V : Type*} (verts : Finset V) (deg : V → ℕ) (ℓ : ℕ) : Finset V :=
  verts.filter fun v ↦ ℓ ≤ deg v

/-- Definitional unfolding of `centralityFiltration`. -/
theorem centralityFiltration_def {V : Type*} (verts : Finset V) (deg : V → ℕ) (ℓ : ℕ) :
    centralityFiltration verts deg ℓ = verts.filter fun v ↦ ℓ ≤ deg v := by rfl

/-- Membership in `centralityFiltration verts deg ℓ` holds iff the vertex lies in `verts` and has
centrality at least `ℓ`. -/
@[simp, grind =]
theorem mem_centralityFiltration {V : Type*} {verts : Finset V} {deg : V → ℕ} {ℓ : ℕ} {v : V} :
    v ∈ centralityFiltration verts deg ℓ ↔ v ∈ verts ∧ ℓ ≤ deg v := by
  rw [centralityFiltration_def, Finset.mem_filter]

/-- Every filtration level `centralityFiltration verts deg ℓ` is a subset of `verts`. -/
theorem centralityFiltration_subset {V : Type*} (verts : Finset V) (deg : V → ℕ) (ℓ : ℕ) :
    centralityFiltration verts deg ℓ ⊆ verts := by
  rw [centralityFiltration_def]; exact Finset.filter_subset _ _

/-- On the empty vertex set, every filtration level is empty. -/
@[simp, grind =]
theorem centralityFiltration_empty {V : Type*} (deg : V → ℕ) (ℓ : ℕ) :
    centralityFiltration (∅ : Finset V) deg ℓ = ∅ := by
  rw [centralityFiltration_def, Finset.filter_empty]

/-- At filtration level `ℓ = 0`, `centralityFiltration verts deg 0` recovers `verts`. -/
@[simp, grind =]
theorem centralityFiltration_zero {V : Type*} (verts : Finset V) (deg : V → ℕ) :
    centralityFiltration verts deg 0 = verts := by
  rw [centralityFiltration_def, Finset.filter_eq_self]; intro _ _; exact Nat.zero_le _

/-- `centralityFiltration verts deg` is antitone in the threshold `ℓ` (`W_0 ⊇ W_1 ⊇ ⋯`). -/
theorem centralityFiltration_antitone {V : Type*} (verts : Finset V) (deg : V → ℕ) :
    Antitone (centralityFiltration verts deg) := by
  intro ℓ₁ ℓ₂ hℓ v hv
  rw [mem_centralityFiltration] at hv ⊢
  exact ⟨hv.1, le_trans hℓ hv.2⟩

/-- Maximum centrality value attained on `verts` (`0` when `verts` is empty). -/
def maxCentrality {V : Type*} (verts : Finset V) (deg : V → ℕ) : ℕ :=
  (verts.image deg).sup id

/-- Definitional unfolding of `maxCentrality`. -/
theorem maxCentrality_def {V : Type*} (verts : Finset V) (deg : V → ℕ) :
    maxCentrality verts deg = (verts.image deg).sup id := by rfl

/-- `maxCentrality verts deg` agrees with `verts.sup deg`. -/
theorem maxCentrality_eq_sup {V : Type*} (verts : Finset V) (deg : V → ℕ) :
    maxCentrality verts deg = verts.sup deg := by
  rw [maxCentrality_def, Finset.sup_image]; rfl

/-- On the empty vertex set, `maxCentrality` is `0`. -/
@[simp, grind =]
theorem maxCentrality_empty {V : Type*} (deg : V → ℕ) :
    maxCentrality (∅ : Finset V) deg = 0 := by simp [maxCentrality_def]

/-- Every vertex in `verts` has centrality at most `maxCentrality verts deg`. -/
theorem le_maxCentrality {V : Type*} {verts : Finset V} {deg : V → ℕ} {v : V} (hv : v ∈ verts) :
    deg v ≤ maxCentrality verts deg := by
  rw [maxCentrality_eq_sup]; exact Finset.le_sup hv

/-- For any threshold `ℓ` strictly above `maxCentrality verts deg`, the filtration level is empty.
-/
theorem centralityFiltration_eq_empty_of_maxCentrality_lt {V : Type*} {verts : Finset V}
    {deg : V → ℕ} {ℓ : ℕ} (hℓ : maxCentrality verts deg < ℓ) :
    centralityFiltration verts deg ℓ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_centralityFiltration] at hv
  exact Nat.not_le_of_gt (lt_of_le_of_lt (le_maxCentrality hv.1) hℓ) hv.2

/-- At level `maxCentrality verts deg + 1`, the centrality filtration is empty (`W_{m+1} = ∅`). -/
@[simp, grind =]
theorem centralityFiltration_succ_max_eq_empty {V : Type*} (verts : Finset V) (deg : V → ℕ) :
    centralityFiltration verts deg (maxCentrality verts deg + 1) = ∅ :=
  centralityFiltration_eq_empty_of_maxCentrality_lt (Nat.lt_succ_self _)

/-- Whenever `verts` is nonempty, the filtration level at `maxCentrality verts deg` is nonempty
(`W_m ≠ ∅`). -/
theorem centralityFiltration_maxCentrality_nonempty {V : Type*} {verts : Finset V} (deg : V → ℕ)
    (hne : verts.Nonempty) :
    (centralityFiltration verts deg (maxCentrality verts deg)).Nonempty := by
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup (verts.image deg) (hne.image deg) id
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
  refine ⟨v, mem_centralityFiltration.mpr ⟨hv, ?_⟩⟩
  rw [maxCentrality_def, hsup]; rfl

/-- Whenever `verts` is nonempty, `W_{m+1}` is a strict subset of `W_m` (`W_m ⊃ W_{m+1} = ∅`). -/
theorem centralityFiltration_succ_max_ssubset {V : Type*} {verts : Finset V} (deg : V → ℕ)
    (hne : verts.Nonempty) :
    centralityFiltration verts deg (maxCentrality verts deg + 1) ⊂
      centralityFiltration verts deg (maxCentrality verts deg) := by
  rw [centralityFiltration_succ_max_eq_empty, Finset.empty_ssubset]
  exact centralityFiltration_maxCentrality_nonempty deg hne

/-- Edge density of the subgraph of an undirected simple graph `G` induced on a finite vertex
subset `verts`: `|{(u, v) ∈ verts.offDiag | G.Adj u v}| / (2 * choose(|verts|, 2))`. -/
noncomputable def finsetSimpleGraphDensity {V : Type*} (verts : Finset V)
    (G : SimpleGraph V) : ℝ := by
  classical
  exact ((verts.offDiag.filter fun p ↦ G.Adj p.1 p.2).card : ℝ) /
    (2 * (verts.card.choose 2 : ℝ))

/-- Definitional unfolding of `finsetSimpleGraphDensity` given `[DecidableRel G.Adj]`. -/
theorem finsetSimpleGraphDensity_def {V : Type*} (verts : Finset V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    finsetSimpleGraphDensity verts G =
      ((verts.offDiag.filter fun p ↦ G.Adj p.1 p.2).card : ℝ) /
        (2 * (verts.card.choose 2 : ℝ)) := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decRel G.Adj) ‹DecidableRel G.Adj›
  rfl

/-- `finsetSimpleGraphDensity verts G` is always non-negative. -/
theorem finsetSimpleGraphDensity_nonneg {V : Type*} (verts : Finset V) (G : SimpleGraph V) :
    0 ≤ finsetSimpleGraphDensity verts G := by
  classical
  rw [finsetSimpleGraphDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- On `Finset.univ` over `[Fintype V]`, `finsetSimpleGraphDensity` agrees with
`simpleGraphDensity V G`. -/
@[simp]
theorem finsetSimpleGraphDensity_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    finsetSimpleGraphDensity Finset.univ G = simpleGraphDensity V G := by
  classical
  rw [finsetSimpleGraphDensity_def, simpleGraphDensity_def, Finset.card_univ]
  have hcard :
      (Finset.univ.offDiag.filter fun p : V × V ↦ G.Adj p.1 p.2).card =
        2 * G.edgeFinset.card := by
    have h1 := card_kEdges_two_ofSimpleGraph G
    have hk2 : (TOHypergraph.ofSimpleGraph Finset.univ G).kEdges 2 =
        (TOHypergraph.ofSimpleGraph Finset.univ G).edges := by
      rw [TOHypergraph.kEdges_def, Multiset.filter_eq_self]
      exact TOHypergraph.isKRegular_ofSimpleGraph Finset.univ G
    rw [hk2] at h1
    change ((Finset.univ.offDiag.filter fun p : V × V ↦ G.Adj p.1 p.2).val.map
      fun p ↦ [p.1, p.2]).card = 2 * G.edgeFinset.card at h1
    rwa [Multiset.card_map, ← Finset.card_def] at h1
  rw [hcard]; push_cast; exact mul_div_mul_left _ _ two_ne_zero

/-- Arc density of the subdigraph of a directed graph `D` induced on a finite vertex subset
`verts`, counting off-diagonal arcs in `verts`:
`|{(u, v) ∈ verts.offDiag | D.Adj u v}| / (2 * choose(|verts|, 2))`. -/
noncomputable def finsetDigraphDensity {V : Type*} (verts : Finset V) (D : Digraph V) : ℝ := by
  classical
  exact ((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).card : ℝ) /
    (2 * (verts.card.choose 2 : ℝ))

/-- Definitional unfolding of `finsetDigraphDensity` given `[DecidableRel D.Adj]`. -/
theorem finsetDigraphDensity_def {V : Type*} (verts : Finset V) (D : Digraph V)
    [DecidableRel D.Adj] :
    finsetDigraphDensity verts D =
      ((verts.offDiag.filter fun p ↦ D.Adj p.1 p.2).card : ℝ) /
        (2 * (verts.card.choose 2 : ℝ)) := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decRel D.Adj) ‹DecidableRel D.Adj›
  rfl

/-- `finsetDigraphDensity verts D` is always non-negative. -/
theorem finsetDigraphDensity_nonneg {V : Type*} (verts : Finset V) (D : Digraph V) :
    0 ≤ finsetDigraphDensity verts D := by
  classical
  rw [finsetDigraphDensity_def]
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- On `Finset.univ` over `[Fintype V]`, `finsetDigraphDensity` agrees with `digraphDensity V D`
for any loopless digraph `D`. -/
theorem finsetDigraphDensity_univ {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) :
    finsetDigraphDensity Finset.univ D = digraphDensity V D := by
  classical
  rw [finsetDigraphDensity_def, digraphDensity_def, Finset.card_univ,
    Digraph.arcCount_eq_card_filter]
  congr 2; refine congrArg Finset.card ?_; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  exact hloop.ne_of_adj

/-- On any vertex subset `verts`, the digraph density of `G.toDigraph` coincides with the simple
graph density of `G`. -/
@[simp]
theorem finsetDigraphDensity_toDigraph {V : Type*} (verts : Finset V) (G : SimpleGraph V) :
    finsetDigraphDensity verts G.toDigraph = finsetSimpleGraphDensity verts G := by
  classical rw [finsetDigraphDensity_def, finsetSimpleGraphDensity_def]; rfl

/-- Undirected degree filtration `W_ℓ = {v : V | ℓ ≤ G.degree v}` of a finite simple graph `G`. -/
noncomputable def simpleGraphDegreeFiltration {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ℓ : ℕ) : Finset V := by
  classical exact centralityFiltration Finset.univ (fun v ↦ G.degree v) ℓ

/-- Definitional unfolding of `simpleGraphDegreeFiltration` given `[DecidableRel G.Adj]`. -/
theorem simpleGraphDegreeFiltration_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) :
    simpleGraphDegreeFiltration G ℓ = centralityFiltration Finset.univ (fun v ↦ G.degree v) ℓ := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decRel G.Adj) ‹DecidableRel G.Adj›
  rfl

/-- At `ℓ = 0`, `simpleGraphDegreeFiltration G 0` is `Finset.univ`. -/
@[simp, grind =]
theorem simpleGraphDegreeFiltration_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    simpleGraphDegreeFiltration G 0 = Finset.univ := by
  classical rw [simpleGraphDegreeFiltration_def, centralityFiltration_zero]

/-- `simpleGraphDegreeFiltration G` is antitone in `ℓ`. -/
theorem simpleGraphDegreeFiltration_antitone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Antitone (simpleGraphDegreeFiltration G) := by
  classical
  intro ℓ₁ ℓ₂ hℓ
  rw [simpleGraphDegreeFiltration_def, simpleGraphDegreeFiltration_def]
  exact centralityFiltration_antitone Finset.univ (fun v ↦ G.degree v) hℓ

/-- Out-degree filtration `W_ℓ = {v : V | ℓ ≤ D.outDegree v}` of a finite directed graph `D`. -/
noncomputable def digraphOutFiltration {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    Finset V :=
  centralityFiltration Finset.univ D.outDegree ℓ

/-- Definitional unfolding of `digraphOutFiltration`. -/
theorem digraphOutFiltration_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphOutFiltration D ℓ = centralityFiltration Finset.univ D.outDegree ℓ := by rfl

/-- In-degree filtration `W_ℓ = {v : V | ℓ ≤ D.inDegree v}` of a finite directed graph `D`. -/
noncomputable def digraphInFiltration {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    Finset V :=
  centralityFiltration Finset.univ D.inDegree ℓ

/-- Definitional unfolding of `digraphInFiltration`. -/
theorem digraphInFiltration_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphInFiltration D ℓ = centralityFiltration Finset.univ D.inDegree ℓ := by rfl

/-- Total-degree filtration `W_ℓ = {v : V | ℓ ≤ D.outDegree v + D.inDegree v}` of a finite
directed graph `D`. -/
noncomputable def digraphTotalFiltration {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    Finset V :=
  centralityFiltration Finset.univ (fun v ↦ D.outDegree v + D.inDegree v) ℓ

/-- Definitional unfolding of `digraphTotalFiltration`. -/
theorem digraphTotalFiltration_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphTotalFiltration D ℓ =
      centralityFiltration Finset.univ (fun v ↦ D.outDegree v + D.inDegree v) ℓ := by rfl

/-- At `ℓ = 0`, `digraphOutFiltration D 0` is `Finset.univ`. -/
@[simp, grind =]
theorem digraphOutFiltration_zero {V : Type*} [Fintype V] (D : Digraph V) :
    digraphOutFiltration D 0 = Finset.univ := by
  rw [digraphOutFiltration_def, centralityFiltration_zero]

/-- At `ℓ = 0`, `digraphInFiltration D 0` is `Finset.univ`. -/
@[simp, grind =]
theorem digraphInFiltration_zero {V : Type*} [Fintype V] (D : Digraph V) :
    digraphInFiltration D 0 = Finset.univ := by
  rw [digraphInFiltration_def, centralityFiltration_zero]

/-- At `ℓ = 0`, `digraphTotalFiltration D 0` is `Finset.univ`. -/
@[simp, grind =]
theorem digraphTotalFiltration_zero {V : Type*} [Fintype V] (D : Digraph V) :
    digraphTotalFiltration D 0 = Finset.univ := by
  rw [digraphTotalFiltration_def, centralityFiltration_zero]

/-- Unnormalized rich club curve `φ(ℓ) = δ(G_ℓ)` of a finite simple graph `G`. -/
noncomputable def simpleGraphRichClubCurve {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ℓ : ℕ) : ℝ :=
  finsetSimpleGraphDensity (simpleGraphDegreeFiltration G ℓ) G

/-- Definitional unfolding of `simpleGraphRichClubCurve`. -/
theorem simpleGraphRichClubCurve_def {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    simpleGraphRichClubCurve G ℓ =
      finsetSimpleGraphDensity (simpleGraphDegreeFiltration G ℓ) G := by rfl

/-- At `ℓ = 0`, `simpleGraphRichClubCurve G 0` equals `simpleGraphDensity V G`. -/
@[simp]
theorem simpleGraphRichClubCurve_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    simpleGraphRichClubCurve G 0 = simpleGraphDensity V G := by
  rw [simpleGraphRichClubCurve_def, simpleGraphDegreeFiltration_zero,
    finsetSimpleGraphDensity_univ]

/-- Unnormalized out-degree rich club curve of a finite directed graph `D`. -/
noncomputable def digraphOutRichClubCurve {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) : ℝ :=
  finsetDigraphDensity (digraphOutFiltration D ℓ) D

/-- Definitional unfolding of `digraphOutRichClubCurve`. -/
theorem digraphOutRichClubCurve_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphOutRichClubCurve D ℓ = finsetDigraphDensity (digraphOutFiltration D ℓ) D := by rfl

/-- Unnormalized in-degree rich club curve of a finite directed graph `D`. -/
noncomputable def digraphInRichClubCurve {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) : ℝ :=
  finsetDigraphDensity (digraphInFiltration D ℓ) D

/-- Definitional unfolding of `digraphInRichClubCurve`. -/
theorem digraphInRichClubCurve_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphInRichClubCurve D ℓ = finsetDigraphDensity (digraphInFiltration D ℓ) D := by rfl

/-- Unnormalized total-degree rich club curve of a finite directed graph `D`. -/
noncomputable def digraphTotalRichClubCurve {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) : ℝ :=
  finsetDigraphDensity (digraphTotalFiltration D ℓ) D

/-- Definitional unfolding of `digraphTotalRichClubCurve`. -/
theorem digraphTotalRichClubCurve_def {V : Type*} [Fintype V] (D : Digraph V) (ℓ : ℕ) :
    digraphTotalRichClubCurve D ℓ = finsetDigraphDensity (digraphTotalFiltration D ℓ) D := by rfl

/-- At `ℓ = 0`, `digraphOutRichClubCurve D 0` equals `digraphDensity V D` for loopless `D`. -/
theorem digraphOutRichClubCurve_zero {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) :
    digraphOutRichClubCurve D 0 = digraphDensity V D := by
  rw [digraphOutRichClubCurve_def, digraphOutFiltration_zero, finsetDigraphDensity_univ D hloop]

/-- At `ℓ = 0`, `digraphInRichClubCurve D 0` equals `digraphDensity V D` for loopless `D`. -/
theorem digraphInRichClubCurve_zero {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) :
    digraphInRichClubCurve D 0 = digraphDensity V D := by
  rw [digraphInRichClubCurve_def, digraphInFiltration_zero, finsetDigraphDensity_univ D hloop]

/-- At `ℓ = 0`, `digraphTotalRichClubCurve D 0` equals `digraphDensity V D` for loopless `D`. -/
theorem digraphTotalRichClubCurve_zero {V : Type*} [Fintype V] (D : Digraph V)
    (hloop : D.IsLoopless) :
    digraphTotalRichClubCurve D 0 = digraphDensity V D := by
  rw [digraphTotalRichClubCurve_def, digraphTotalFiltration_zero,
    finsetDigraphDensity_univ D hloop]

/-- Viewing a simple graph `G` as its bidirected digraph `G.toDigraph` identifies its out-degree,
in-degree, and even-threshold total-degree rich club curves with `simpleGraphRichClubCurve G`. -/
theorem digraphRichClubCurve_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    digraphOutRichClubCurve G.toDigraph ℓ = simpleGraphRichClubCurve G ℓ ∧
      digraphInRichClubCurve G.toDigraph ℓ = simpleGraphRichClubCurve G ℓ ∧
      digraphTotalRichClubCurve G.toDigraph (2 * ℓ) = simpleGraphRichClubCurve G ℓ := by
  classical
  have hout : G.toDigraph.outDegree = fun v ↦ G.degree v := by
    ext v; rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have hin : G.toDigraph.inDegree = fun v ↦ G.degree v := by
    ext v; rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  have htot : digraphTotalFiltration G.toDigraph (2 * ℓ) = simpleGraphDegreeFiltration G ℓ := by
    rw [digraphTotalFiltration_def, simpleGraphDegreeFiltration_def]
    ext v; simp only [mem_centralityFiltration, Finset.mem_univ, true_and, hout, hin]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [digraphOutRichClubCurve_def, digraphOutFiltration_def, hout,
      finsetDigraphDensity_toDigraph, simpleGraphRichClubCurve_def,
      simpleGraphDegreeFiltration_def]
  · rw [digraphInRichClubCurve_def, digraphInFiltration_def, hin,
      finsetDigraphDensity_toDigraph, simpleGraphRichClubCurve_def,
      simpleGraphDegreeFiltration_def]
  · rw [digraphTotalRichClubCurve_def, htot, finsetDigraphDensity_toDigraph,
      simpleGraphRichClubCurve_def]

end GraphRichClub

/-! ### 2. Abstract hyper-rich club framework -/

section AbstractFramework

/-- Unnormalized hyper-rich club curve `φ(ℓ) = μ(H|_{W_ℓ})` in the abstract hyper-rich club
framework determined by a vertex centrality function `centrality`, an induced-subhypergraph
operator `induce`, and a real-valued connectivity metric `metric`. -/
def abstractRichClubCurve {V : Type*} (H : TOHypergraph V) (centrality : V → ℕ)
    (induce : TOHypergraph V → Finset V → TOHypergraph V) (metric : TOHypergraph V → ℝ)
    (ℓ : ℕ) : ℝ :=
  metric (induce H (centralityFiltration H.verts centrality ℓ))

/-- Definitional unfolding of `abstractRichClubCurve`. -/
theorem abstractRichClubCurve_def {V : Type*} (H : TOHypergraph V) (centrality : V → ℕ)
    (induce : TOHypergraph V → Finset V → TOHypergraph V) (metric : TOHypergraph V → ℝ)
    (ℓ : ℕ) :
    abstractRichClubCurve H centrality induce metric ℓ =
      metric (induce H (centralityFiltration H.verts centrality ℓ)) := by rfl

/-- At `ℓ = 0`, `abstractRichClubCurve` evaluates `metric` on `induce H H.verts`. -/
@[simp]
theorem abstractRichClubCurve_zero {V : Type*} (H : TOHypergraph V) (centrality : V → ℕ)
    (induce : TOHypergraph V → Finset V → TOHypergraph V) (metric : TOHypergraph V → ℝ) :
    abstractRichClubCurve H centrality induce metric 0 = metric (induce H H.verts) := by
  rw [abstractRichClubCurve_def, centralityFiltration_zero]

/-- Normalized hyper-rich club curve `ρ(ℓ) = μ(H|_{W_ℓ}) / E[μ(H^{CM}|_{W^{CM}_ℓ})]` in the
abstract hyper-rich club framework relative to a hypergraph-dependent vertex centrality metric
`centrality : TOHypergraph V → V → ℕ` and a null-model law `nullLaw` on `TOHypergraph V`. -/
noncomputable def abstractNormalizedRichClubCurve {V : Type*}
    [MeasurableSpace (TOHypergraph V)] (H : TOHypergraph V)
    (centrality : TOHypergraph V → V → ℕ)
    (induce : TOHypergraph V → Finset V → TOHypergraph V) (metric : TOHypergraph V → ℝ)
    (nullLaw : MeasureTheory.Measure (TOHypergraph V)) (ℓ : ℕ) : ℝ :=
  abstractRichClubCurve H (centrality H) induce metric ℓ /
    ∫ H_cm, abstractRichClubCurve H_cm (centrality H_cm) induce metric ℓ ∂nullLaw

/-- Definitional unfolding of `abstractNormalizedRichClubCurve`. -/
theorem abstractNormalizedRichClubCurve_def {V : Type*} [MeasurableSpace (TOHypergraph V)]
    (H : TOHypergraph V) (centrality : TOHypergraph V → V → ℕ)
    (induce : TOHypergraph V → Finset V → TOHypergraph V) (metric : TOHypergraph V → ℝ)
    (nullLaw : MeasureTheory.Measure (TOHypergraph V)) (ℓ : ℕ) :
    abstractNormalizedRichClubCurve H centrality induce metric nullLaw ℓ =
      abstractRichClubCurve H (centrality H) induce metric ℓ /
        ∫ H_cm, abstractRichClubCurve H_cm (centrality H_cm) induce metric ℓ ∂nullLaw := by
  rfl

/-- Pushforward formula for `abstractNormalizedRichClubCurve` when the null-model law `μ.map sample`
is generated by sampling a random TO-hypergraph `sample : Ω → TOHypergraph V` under `μ`. -/
theorem abstractNormalizedRichClubCurve_map {V Ω : Type*}
    [MeasurableSpace (TOHypergraph V)] [MeasurableSpace Ω] (H : TOHypergraph V)
    (centrality : TOHypergraph V → V → ℕ)
    (induce : TOHypergraph V → Finset V → TOHypergraph V) (metric : TOHypergraph V → ℝ)
    (μ : MeasureTheory.Measure Ω) (sample : Ω → TOHypergraph V) (ℓ : ℕ)
    (hsample : AEMeasurable sample μ)
    (hcurve : MeasureTheory.AEStronglyMeasurable
      (fun H_cm ↦ abstractRichClubCurve H_cm (centrality H_cm) induce metric ℓ)
      (μ.map sample)) :
    abstractNormalizedRichClubCurve H centrality induce metric (μ.map sample) ℓ =
      abstractRichClubCurve H (centrality H) induce metric ℓ /
        ∫ ω, abstractRichClubCurve (sample ω) (centrality (sample ω)) induce metric ℓ ∂μ := by
  rw [abstractNormalizedRichClubCurve_def, MeasureTheory.integral_map hsample hcurve]

end AbstractFramework

/-! ### 3. Tiered unnormalized hyper-rich club curves and `k = 2` graph recovery -/

section TieredRichClub

/-- Choice of vertex-induced subhypergraph construction along a vertex filtration: either keeping
only complete hyperedges contained in the vertex subset (`strict`) or cropping hyperedges to the
vertex subset with multiplicity (`cropped`). -/
inductive SubhypergraphMode : Type
  /-- Strict vertex-induced subhypergraph retaining only hyperedges wholly inside `W`. -/
  | strict
  /-- Cropped vertex-induced subhypergraph retaining intersections of length at least `2` with
  multiplicity. -/
  | cropped

/-- Decidable equality on `SubhypergraphMode`. -/
instance instDecidableEqSubhypergraphMode : DecidableEq SubhypergraphMode
  | .strict, .strict => isTrue rfl
  | .strict, .cropped => isFalse SubhypergraphMode.noConfusion
  | .cropped, .strict => isFalse SubhypergraphMode.noConfusion
  | .cropped, .cropped => isTrue rfl

/-- Choice of `k`-density connectivity metric for tiered hyper-rich club curves: either the
reduced `k`-density `δ_r^k` (`reduced`) or the simple `k`-density `δ_s^k` (`simple`). -/
inductive KDensityMode : Type
  /-- Reduced `k`-density normalizing by `β^k * P^k(V)`. -/
  | reduced
  /-- Simple `k`-density normalizing by `∑_{i=2}^k β^i * P^i(V)`. -/
  | simple

/-- Decidable equality on `KDensityMode`. -/
instance instDecidableEqKDensityMode : DecidableEq KDensityMode
  | .reduced, .reduced => isTrue rfl
  | .reduced, .simple => isFalse KDensityMode.noConfusion
  | .simple, .reduced => isFalse KDensityMode.noConfusion
  | .simple, .simple => isTrue rfl

/-- Dispatch vertex-induced subhypergraph formation on `H` and `W` according to `mode`. -/
noncomputable def TOHypergraph.induceByMode {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (W : Finset V) : TOHypergraph V := by
  classical
  exact match mode with
    | .strict => H.strictSubhypergraph W
    | .cropped => H.croppedSubhypergraph W

/-- In `.strict` mode, `TOHypergraph.induceByMode` coincides with `H.strictSubhypergraph W`. -/
@[simp, grind =]
theorem TOHypergraph.induceByMode_strict {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (W : Finset V) : H.induceByMode .strict W = H.strictSubhypergraph W := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- In `.cropped` mode, `TOHypergraph.induceByMode` coincides with `H.croppedSubhypergraph W`. -/
@[simp, grind =]
theorem TOHypergraph.induceByMode_cropped {V : Type*} [DecidableEq V] (H : TOHypergraph V)
    (W : Finset V) : H.induceByMode .cropped W = H.croppedSubhypergraph W := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- On a `2`-regular TO-hypergraph, `.cropped` and `.strict` `induceByMode` coincide. -/
theorem TOHypergraph.induceByMode_eq_strict_of_isKRegular_two {V : Type*} {H : TOHypergraph V}
    (hk : H.IsKRegular 2) (mode : SubhypergraphMode) (W : Finset V) :
    H.induceByMode mode W = H.induceByMode .strict W := by
  classical
  cases mode with
  | strict => rfl
  | cropped =>
    rw [induceByMode_cropped, induceByMode_strict,
      croppedSubhypergraph_eq_strictSubhypergraph_of_isKRegular_two hk]

/-- Dispatch `k`-density evaluation on `H` according to `dmode`. -/
noncomputable def kDensityByMode {V : Type*} (dmode : KDensityMode) (H : TOHypergraph V)
    (k : ℕ) : ℝ :=
  match dmode with
  | .reduced => reducedKDensity H k
  | .simple => simpleKDensity H k

/-- Definitional unfolding of `kDensityByMode`. -/
theorem kDensityByMode_def {V : Type*} (dmode : KDensityMode) (H : TOHypergraph V) (k : ℕ) :
    kDensityByMode dmode H k =
      match dmode with
      | .reduced => reducedKDensity H k
      | .simple => simpleKDensity H k := by rfl

/-- In `.reduced` mode, `kDensityByMode` evaluates `reducedKDensity H k`. -/
@[simp, grind =]
theorem kDensityByMode_reduced {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    kDensityByMode .reduced H k = reducedKDensity H k := by rfl

/-- In `.simple` mode, `kDensityByMode` evaluates `simpleKDensity H k`. -/
@[simp, grind =]
theorem kDensityByMode_simple {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    kDensityByMode .simple H k = simpleKDensity H k := by rfl

/-- `kDensityByMode dmode H k` is always non-negative. -/
theorem kDensityByMode_nonneg {V : Type*} (dmode : KDensityMode) (H : TOHypergraph V) (k : ℕ) :
    0 ≤ kDensityByMode dmode H k := by
  cases dmode with
  | reduced => rw [kDensityByMode_reduced]; exact reducedKDensity_nonneg H k
  | simple => rw [kDensityByMode_simple]; exact simpleKDensity_nonneg H k

/-- Vertex `k`-degree filtration `W_ℓ = {v ∈ H.verts | ℓ ≤ d^k(v)}` of a TO-hypergraph `H`. -/
noncomputable def kDegreeFiltration {V : Type*} (H : TOHypergraph V) (k ℓ : ℕ) : Finset V := by
  classical exact centralityFiltration H.verts (H.kDegree k) ℓ

/-- Characterization of `kDegreeFiltration` given `[DecidableEq V]`. -/
theorem kDegreeFiltration_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (k ℓ : ℕ) :
    kDegreeFiltration H k ℓ = centralityFiltration H.verts (H.kDegree k) ℓ := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Maximum `k`-degree `m^k` attained by a vertex of `H` (`0` when `H.verts` is empty). -/
noncomputable def maxKDegree {V : Type*} (H : TOHypergraph V) (k : ℕ) : ℕ := by
  classical exact maxCentrality H.verts (H.kDegree k)

/-- Characterization of `maxKDegree` given `[DecidableEq V]`. -/
theorem maxKDegree_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (k : ℕ) :
    maxKDegree H k = maxCentrality H.verts (H.kDegree k) := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- At `ℓ = 0`, `kDegreeFiltration H k 0` equals `H.verts`. -/
@[simp, grind =]
theorem kDegreeFiltration_zero {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    kDegreeFiltration H k 0 = H.verts := by
  classical rw [kDegreeFiltration_eq, centralityFiltration_zero]

/-- `kDegreeFiltration H k` is antitone in `ℓ`. -/
theorem kDegreeFiltration_antitone {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    Antitone (kDegreeFiltration H k) := by
  classical
  intro ℓ₁ ℓ₂ hℓ; rw [kDegreeFiltration_eq, kDegreeFiltration_eq]
  exact centralityFiltration_antitone H.verts (H.kDegree k) hℓ

/-- Above `maxKDegree H k`, `kDegreeFiltration H k` is empty. -/
@[simp, grind =]
theorem kDegreeFiltration_succ_max_eq_empty {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    kDegreeFiltration H k (maxKDegree H k + 1) = ∅ := by
  classical rw [kDegreeFiltration_eq, maxKDegree_eq, centralityFiltration_succ_max_eq_empty]

/-- Positional `k`-degree filtration `W_ℓ = {v ∈ H.verts | ℓ ≤ d_i^k(v)}` of a TO-hypergraph `H`.
-/
noncomputable def posDegreeFiltration {V : Type*} (H : TOHypergraph V) (k i ℓ : ℕ) : Finset V := by
  classical exact centralityFiltration H.verts (H.posDegree k i) ℓ

/-- Characterization of `posDegreeFiltration` given `[DecidableEq V]`. -/
theorem posDegreeFiltration_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (k i ℓ : ℕ) :
    posDegreeFiltration H k i ℓ = centralityFiltration H.verts (H.posDegree k i) ℓ := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Maximum positional `k`-degree in position `i` attained by a vertex of `H`. -/
noncomputable def maxPosDegree {V : Type*} (H : TOHypergraph V) (k i : ℕ) : ℕ := by
  classical exact maxCentrality H.verts (H.posDegree k i)

/-- Characterization of `maxPosDegree` given `[DecidableEq V]`. -/
theorem maxPosDegree_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (k i : ℕ) :
    maxPosDegree H k i = maxCentrality H.verts (H.posDegree k i) := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- At `ℓ = 0`, `posDegreeFiltration H k i 0` equals `H.verts`. -/
@[simp, grind =]
theorem posDegreeFiltration_zero {V : Type*} (H : TOHypergraph V) (k i : ℕ) :
    posDegreeFiltration H k i 0 = H.verts := by
  classical rw [posDegreeFiltration_eq, centralityFiltration_zero]

/-- `posDegreeFiltration H k i` is antitone in `ℓ`. -/
theorem posDegreeFiltration_antitone {V : Type*} (H : TOHypergraph V) (k i : ℕ) :
    Antitone (posDegreeFiltration H k i) := by
  classical
  intro ℓ₁ ℓ₂ hℓ; rw [posDegreeFiltration_eq, posDegreeFiltration_eq]
  exact centralityFiltration_antitone H.verts (H.posDegree k i) hℓ

/-- Above `maxPosDegree H k i`, `posDegreeFiltration H k i` is empty. -/
@[simp, grind =]
theorem posDegreeFiltration_succ_max_eq_empty {V : Type*} (H : TOHypergraph V) (k i : ℕ) :
    posDegreeFiltration H k i (maxPosDegree H k i + 1) = ∅ := by
  classical rw [posDegreeFiltration_eq, maxPosDegree_eq, centralityFiltration_succ_max_eq_empty]

/-- Filtered `k`-tier subhypergraph `H^k_ℓ = (H^k)|_{W_ℓ}` induced on `kDegreeFiltration H k ℓ`
under `mode`. -/
noncomputable def tieredSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k ℓ : ℕ) : TOHypergraph V :=
  (H.kTierSubhypergraph k).induceByMode mode (kDegreeFiltration H k ℓ)

/-- Definitional unfolding of `tieredSubhypergraph`. -/
theorem tieredSubhypergraph_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (k ℓ : ℕ) :
    tieredSubhypergraph mode H k ℓ =
      (H.kTierSubhypergraph k).induceByMode mode (kDegreeFiltration H k ℓ) := by rfl

/-- Under `.strict` mode, `tieredSubhypergraph .strict H k ℓ` is always `k`-regular. -/
theorem isKRegular_tieredSubhypergraph_strict {V : Type*} (H : TOHypergraph V) (k ℓ : ℕ) :
    (tieredSubhypergraph .strict H k ℓ).IsKRegular k := by
  classical
  rw [tieredSubhypergraph_def, TOHypergraph.induceByMode_strict]
  exact (H.isKRegular_kTierSubhypergraph k).strictSubhypergraph _

/-- Filtered `k`-tier subhypergraph induced on `posDegreeFiltration H k i ℓ` under `mode`. -/
noncomputable def posTieredSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k i ℓ : ℕ) : TOHypergraph V :=
  (H.kTierSubhypergraph k).induceByMode mode (posDegreeFiltration H k i ℓ)

/-- Definitional unfolding of `posTieredSubhypergraph`. -/
theorem posTieredSubhypergraph_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (k i ℓ : ℕ) :
    posTieredSubhypergraph mode H k i ℓ =
      (H.kTierSubhypergraph k).induceByMode mode (posDegreeFiltration H k i ℓ) := by rfl

/-- Under `.strict` mode, `posTieredSubhypergraph .strict H k i ℓ` is always `k`-regular. -/
theorem isKRegular_posTieredSubhypergraph_strict {V : Type*} (H : TOHypergraph V) (k i ℓ : ℕ) :
    (posTieredSubhypergraph .strict H k i ℓ).IsKRegular k := by
  classical
  rw [posTieredSubhypergraph_def, TOHypergraph.induceByMode_strict]
  exact (H.isKRegular_kTierSubhypergraph k).strictSubhypergraph _

/-- Unnormalized tiered hyper-rich club curve `φ^k(ℓ) = δ^k(H^k_ℓ)` of `H` at tier `k` under
subhypergraph `mode` and `k`-density `dmode`. -/
noncomputable def tieredRichClubCurve {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (k ℓ : ℕ) : ℝ :=
  kDensityByMode dmode (tieredSubhypergraph mode H k ℓ) k

/-- Definitional unfolding of `tieredRichClubCurve`. -/
theorem tieredRichClubCurve_def {V : Type*} (mode : SubhypergraphMode) (dmode : KDensityMode)
    (H : TOHypergraph V) (k ℓ : ℕ) :
    tieredRichClubCurve mode dmode H k ℓ =
      kDensityByMode dmode (tieredSubhypergraph mode H k ℓ) k := by rfl

/-- `tieredRichClubCurve` is always non-negative. -/
theorem tieredRichClubCurve_nonneg {V : Type*} (mode : SubhypergraphMode) (dmode : KDensityMode)
    (H : TOHypergraph V) (k ℓ : ℕ) : 0 ≤ tieredRichClubCurve mode dmode H k ℓ := by
  rw [tieredRichClubCurve_def]; exact kDensityByMode_nonneg dmode _ k

/-- Specialization of `abstractRichClubCurve` to `tieredRichClubCurve`. -/
theorem tieredRichClubCurve_eq_abstractRichClubCurve {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (k ℓ : ℕ) :
    tieredRichClubCurve mode dmode H k ℓ =
      abstractRichClubCurve H (H.kDegree k)
        (fun H' W ↦ (H'.kTierSubhypergraph k).induceByMode mode W)
        (fun H' ↦ kDensityByMode dmode H' k) ℓ := by
  rw [tieredRichClubCurve_def, tieredSubhypergraph_def, kDegreeFiltration_eq,
    abstractRichClubCurve_def]

/-- Unnormalized positional tiered hyper-rich club curve `φ_i^k(ℓ)` of `H` at tier `k` and
`1`-based position `i` under subhypergraph `mode` and `k`-density `dmode`. -/
noncomputable def posTieredRichClubCurve {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (k i ℓ : ℕ) : ℝ :=
  kDensityByMode dmode (posTieredSubhypergraph mode H k i ℓ) k

/-- Definitional unfolding of `posTieredRichClubCurve`. -/
theorem posTieredRichClubCurve_def {V : Type*} (mode : SubhypergraphMode) (dmode : KDensityMode)
    (H : TOHypergraph V) (k i ℓ : ℕ) :
    posTieredRichClubCurve mode dmode H k i ℓ =
      kDensityByMode dmode (posTieredSubhypergraph mode H k i ℓ) k := by rfl

/-- `posTieredRichClubCurve` is always non-negative. -/
theorem posTieredRichClubCurve_nonneg {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (k i ℓ : ℕ) :
    0 ≤ posTieredRichClubCurve mode dmode H k i ℓ := by
  rw [posTieredRichClubCurve_def]; exact kDensityByMode_nonneg dmode _ k

/-- Specialization of `abstractRichClubCurve` to `posTieredRichClubCurve`. -/
theorem posTieredRichClubCurve_eq_abstractRichClubCurve {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : TOHypergraph V) (k i ℓ : ℕ) :
    posTieredRichClubCurve mode dmode H k i ℓ =
      abstractRichClubCurve H (H.posDegree k i)
        (fun H' W ↦ (H'.kTierSubhypergraph k).induceByMode mode W)
        (fun H' ↦ kDensityByMode dmode H' k) ℓ := by
  rw [posTieredRichClubCurve_def, posTieredSubhypergraph_def, posDegreeFiltration_eq,
    abstractRichClubCurve_def]

/-- Weighted subedge count `∑_{i=2}^k β^i * |E^i(H)|`, forming the common numerator of both
`reducedKDensity H k` and `simpleKDensity H k`. -/
noncomputable def weightedKEdgeCount {V : Type*} (H : TOHypergraph V) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)

/-- Definitional unfolding of `weightedKEdgeCount`. -/
theorem weightedKEdgeCount_def {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    weightedKEdgeCount H k =
      ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) := by rfl

/-- `reducedKDensity H k` is `weightedKEdgeCount H k` divided by `β^k * P^k(V)`. -/
theorem reducedKDensity_eq_weightedKEdgeCount_div {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    reducedKDensity H k =
      weightedKEdgeCount H k / ((subedgeCount k : ℝ) * (maxKEdges V H.verts k : ℝ)) := by
  rw [reducedKDensity_def, weightedKEdgeCount_def]

/-- `simpleKDensity H k` is `weightedKEdgeCount H k` divided by `∑_{i=2}^k β^i * P^i(V)`. -/
theorem simpleKDensity_eq_weightedKEdgeCount_div {V : Type*} (H : TOHypergraph V) (k : ℕ) :
    simpleKDensity H k =
      weightedKEdgeCount H k /
        (∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxKEdges V H.verts i : ℝ)) := by
  rw [simpleKDensity_def, weightedKEdgeCount_def]

/-- On a `k`-regular TO-hypergraph with `2 ≤ k`, `weightedKEdgeCount H k` reduces to
`β^k * |E^k(H)|`. -/
theorem weightedKEdgeCount_of_isKRegular {V : Type*} {H : TOHypergraph V} {k : ℕ}
    (hreg : H.IsKRegular k) (hk : 2 ≤ k) :
    weightedKEdgeCount H k = (subedgeCount k : ℝ) * ((H.kEdges k).card : ℝ) := by
  rw [weightedKEdgeCount_def]
  refine Finset.sum_eq_single k (fun i _ hik ↦ ?_)
    (fun hk_not ↦ False.elim (hk_not (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)))
  have hzero : H.kEdges i = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro e he; rw [TOHypergraph.mem_kEdges] at he
    exact hik (he.2.symm.trans (hreg e he.1))
  rw [hzero, Multiset.card_zero, Nat.cast_zero, mul_zero]

/-- Tiered weighted subedge-count curve `Φ^k(ℓ) = ∑_{i=2}^k β^i * |E^i(H^k_ℓ)|`. -/
noncomputable def tieredWeightedEdgeCurve {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k ℓ : ℕ) : ℝ :=
  weightedKEdgeCount (tieredSubhypergraph mode H k ℓ) k

/-- Definitional unfolding of `tieredWeightedEdgeCurve`. -/
theorem tieredWeightedEdgeCurve_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (k ℓ : ℕ) :
    tieredWeightedEdgeCurve mode H k ℓ =
      weightedKEdgeCount (tieredSubhypergraph mode H k ℓ) k := by rfl

/-- Under `.strict` mode for `2 ≤ k`, `tieredWeightedEdgeCurve` simplifies to
`β^k * |E^k(H^k_ℓ)|`. -/
theorem tieredWeightedEdgeCurve_strict_eq {V : Type*} (H : TOHypergraph V) {k : ℕ} (hk : 2 ≤ k)
    (ℓ : ℕ) :
    tieredWeightedEdgeCurve .strict H k ℓ =
      (subedgeCount k : ℝ) * (((tieredSubhypergraph .strict H k ℓ).kEdges k).card : ℝ) := by
  rw [tieredWeightedEdgeCurve_def]
  exact weightedKEdgeCount_of_isKRegular (isKRegular_tieredSubhypergraph_strict H k ℓ) hk

/-- Positional tiered weighted subedge-count curve along `posDegreeFiltration H k i ℓ`. -/
noncomputable def posTieredWeightedEdgeCurve {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k i ℓ : ℕ) : ℝ :=
  weightedKEdgeCount (posTieredSubhypergraph mode H k i ℓ) k

/-- Definitional unfolding of `posTieredWeightedEdgeCurve`. -/
theorem posTieredWeightedEdgeCurve_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (k i ℓ : ℕ) :
    posTieredWeightedEdgeCurve mode H k i ℓ =
      weightedKEdgeCount (posTieredSubhypergraph mode H k i ℓ) k := by rfl

private lemma isSimple_kTierSubhypergraph_of_isSimple {V : Type*} {H : TOHypergraph V}
    (hs : H.IsSimple) (k : ℕ) : (H.kTierSubhypergraph k).IsSimple := by
  rw [TOHypergraph.isSimple_def, TOHypergraph.kTierSubhypergraph_edges]
  exact hs.filter _

private lemma induceByMode_kTierSubhypergraph_two_ofDigraph {V : Type*} (verts : Finset V)
    (D : Digraph V) (mode : SubhypergraphMode) {W : Finset V}
    (hW : W ⊆ ((TOHypergraph.ofDigraph verts D).kTierSubhypergraph 2).verts) :
    ((TOHypergraph.ofDigraph verts D).kTierSubhypergraph 2).induceByMode mode W =
      TOHypergraph.ofDigraph W D := by
  classical
  let H := TOHypergraph.ofDigraph verts D
  rw [TOHypergraph.induceByMode_eq_strict_of_isKRegular_two
    (TOHypergraph.isKRegular_kTierSubhypergraph H 2) mode W, TOHypergraph.induceByMode_strict]
  have hs1 : ((H.kTierSubhypergraph 2).strictSubhypergraph W).IsSimple :=
    (isSimple_kTierSubhypergraph_of_isSimple (TOHypergraph.isSimple_ofDigraph verts D) 2
      ).strictSubhypergraph W
  have hs2 := TOHypergraph.isSimple_ofDigraph W D
  have hsub_verts : W ⊆ verts := by
    intro v hv
    have hm := hW hv
    rw [TOHypergraph.mem_kTierSubhypergraph_verts] at hm
    rcases hm with ⟨e, he, hve⟩
    exact H.subset_verts e (TOHypergraph.mem_kEdges.mp he).1 v hve
  ext1
  · rw [TOHypergraph.strictSubhypergraph_verts_of_subset hW, TOHypergraph.ofDigraph_verts]
  · rw [Multiset.Nodup.ext hs1 hs2]
    intro e
    simp only [TOHypergraph.mem_strictSubhypergraph_edges, TOHypergraph.kTierSubhypergraph_edges,
      TOHypergraph.mem_kEdges, H, TOHypergraph.mem_ofDigraph_edges]
    constructor
    · rintro ⟨⟨⟨u, _, v, _, huv, hadj, rfl⟩, _⟩, hall⟩
      exact ⟨u, hall u (by simp), v, hall v (by simp), huv, hadj, rfl⟩
    · rintro ⟨u, huW, v, hvW, huv, hadj, rfl⟩
      refine ⟨⟨⟨u, hsub_verts huW, v, hsub_verts hvW, huv, hadj, rfl⟩, rfl⟩, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact huW
      · rcases List.mem_singleton.mp hx with rfl; exact hvW

private lemma kDensityByMode_two_ofDigraph {V : Type*} (dmode : KDensityMode) (W : Finset V)
    (D : Digraph V) (hW : 2 ≤ W.card) :
    kDensityByMode dmode (TOHypergraph.ofDigraph W D) 2 = finsetDigraphDensity W D := by
  classical
  have hreg := TOHypergraph.isKRegular_ofDigraph W D
  have hdens :
      kDensityByMode dmode (TOHypergraph.ofDigraph W D) 2 =
        (((TOHypergraph.ofDigraph W D).kEdges 2).card : ℝ) / (maxKEdges V W 2 : ℝ) := by
    cases dmode with
    | reduced =>
      rw [kDensityByMode_reduced, reducedKDensity_eq_of_isKRegular hreg,
        TOHypergraph.ofDigraph_verts]
    | simple =>
      rw [kDensityByMode_simple, simpleKDensity_two_eq_of_isKRegular hreg,
        TOHypergraph.ofDigraph_verts]
  have hk_card :
      ((TOHypergraph.ofDigraph W D).kEdges 2).card =
        (W.offDiag.filter fun p ↦ D.Adj p.1 p.2).card := by
    have hk2 : (TOHypergraph.ofDigraph W D).kEdges 2 = (TOHypergraph.ofDigraph W D).edges := by
      rw [TOHypergraph.kEdges_def, Multiset.filter_eq_self]; exact hreg
    rw [hk2]
    change ((W.offDiag.filter fun p ↦ D.Adj p.1 p.2).val.map fun p ↦ [p.1, p.2]).card = _
    rw [Multiset.card_map, ← Finset.card_def]
  rw [hdens, hk_card, maxKEdges_two W hW, finsetDigraphDensity_def]
  push_cast; rfl

private lemma mem_kTierSubhypergraph_verts_of_kDegree_pos {V : Type*} [DecidableEq V]
    {H : TOHypergraph V} {k : ℕ} {v : V} (hv : 1 ≤ H.kDegree k v) :
    v ∈ (H.kTierSubhypergraph k).verts := by
  rw [TOHypergraph.mem_kTierSubhypergraph_verts]
  rw [TOHypergraph.kDegree_def] at hv
  have hpos : 0 < ((H.kEdges k).filter fun e ↦ v ∈ e).card := by omega
  rcases Multiset.card_pos_iff_exists_mem.mp hpos with ⟨e, he⟩
  rw [Multiset.mem_filter] at he
  exact ⟨e, he.1, he.2⟩

/-- **`k = 2` total-degree graph recovery**: for any finite loopless digraph `D`, any
subhypergraph `mode`, any `2`-density `dmode`, and any threshold `1 ≤ ℓ` with at least `2`
vertices in `digraphTotalFiltration D ℓ`, the tiered hyper-rich club curve at `k = 2` recovers
`digraphTotalRichClubCurve D ℓ`. -/
theorem tieredRichClubCurve_two_ofDigraph {V : Type*} [Fintype V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hcard : 2 ≤ (digraphTotalFiltration D ℓ).card) :
    tieredRichClubCurve mode dmode (TOHypergraph.ofDigraph Finset.univ D) 2 ℓ =
      digraphTotalRichClubCurve D ℓ := by
  classical
  let H := TOHypergraph.ofDigraph Finset.univ D
  have hfilt : kDegreeFiltration H 2 ℓ = digraphTotalFiltration D ℓ := by
    rw [kDegreeFiltration_eq, digraphTotalFiltration_def, TOHypergraph.ofDigraph_verts]
    ext v; simp only [mem_centralityFiltration, Finset.mem_univ, true_and]
    rw [show H.kDegree 2 v = D.outDegree v + D.inDegree v from
      TOHypergraph.kDegree_two_ofDigraph D hloop v]
  have hsub : digraphTotalFiltration D ℓ ⊆ (H.kTierSubhypergraph 2).verts := by
    intro v hv; rw [← hfilt, kDegreeFiltration_eq, mem_centralityFiltration] at hv
    exact mem_kTierSubhypergraph_verts_of_kDegree_pos (le_trans hℓ hv.2)
  rw [tieredRichClubCurve_def, tieredSubhypergraph_def, hfilt,
    induceByMode_kTierSubhypergraph_two_ofDigraph Finset.univ D mode hsub,
    kDensityByMode_two_ofDigraph dmode _ D hcard, digraphTotalRichClubCurve_def]

/-- **`k = 2`, `i = 1` out-degree graph recovery**: for any finite loopless digraph `D`, any
subhypergraph `mode`, any `2`-density `dmode`, and any threshold `1 ≤ ℓ` with at least `2`
vertices in `digraphOutFiltration D ℓ`, the positional tiered hyper-rich club curve at `k = 2`,
`i = 1` recovers `digraphOutRichClubCurve D ℓ`. -/
theorem posTieredRichClubCurve_two_one_ofDigraph {V : Type*} [Fintype V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hcard : 2 ≤ (digraphOutFiltration D ℓ).card) :
    posTieredRichClubCurve mode dmode (TOHypergraph.ofDigraph Finset.univ D) 2 1 ℓ =
      digraphOutRichClubCurve D ℓ := by
  classical
  let H := TOHypergraph.ofDigraph Finset.univ D
  have hfilt : posDegreeFiltration H 2 1 ℓ = digraphOutFiltration D ℓ := by
    rw [posDegreeFiltration_eq, digraphOutFiltration_def, TOHypergraph.ofDigraph_verts]
    ext v; simp only [mem_centralityFiltration, Finset.mem_univ, true_and]
    rw [show H.posDegree 2 1 v = D.outDegree v from
      TOHypergraph.posDegree_one_ofDigraph D hloop v]
  have hsub : digraphOutFiltration D ℓ ⊆ (H.kTierSubhypergraph 2).verts := by
    intro v hv; rw [← hfilt, posDegreeFiltration_eq, mem_centralityFiltration] at hv
    exact mem_kTierSubhypergraph_verts_of_kDegree_pos
      (le_trans hℓ (le_trans hv.2 (H.posDegree_le_kDegree 2 1 v)))
  rw [posTieredRichClubCurve_def, posTieredSubhypergraph_def, hfilt,
    induceByMode_kTierSubhypergraph_two_ofDigraph Finset.univ D mode hsub,
    kDensityByMode_two_ofDigraph dmode _ D hcard, digraphOutRichClubCurve_def]

/-- **`k = 2`, `i = 2` in-degree graph recovery**: for any finite loopless digraph `D`, any
subhypergraph `mode`, any `2`-density `dmode`, and any threshold `1 ≤ ℓ` with at least `2`
vertices in `digraphInFiltration D ℓ`, the positional tiered hyper-rich club curve at `k = 2`,
`i = 2` recovers `digraphInRichClubCurve D ℓ`. -/
theorem posTieredRichClubCurve_two_two_ofDigraph {V : Type*} [Fintype V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hcard : 2 ≤ (digraphInFiltration D ℓ).card) :
    posTieredRichClubCurve mode dmode (TOHypergraph.ofDigraph Finset.univ D) 2 2 ℓ =
      digraphInRichClubCurve D ℓ := by
  classical
  let H := TOHypergraph.ofDigraph Finset.univ D
  have hfilt : posDegreeFiltration H 2 2 ℓ = digraphInFiltration D ℓ := by
    rw [posDegreeFiltration_eq, digraphInFiltration_def, TOHypergraph.ofDigraph_verts]
    ext v; simp only [mem_centralityFiltration, Finset.mem_univ, true_and]
    rw [show H.posDegree 2 2 v = D.inDegree v from
      TOHypergraph.posDegree_two_ofDigraph D hloop v]
  have hsub : digraphInFiltration D ℓ ⊆ (H.kTierSubhypergraph 2).verts := by
    intro v hv; rw [← hfilt, posDegreeFiltration_eq, mem_centralityFiltration] at hv
    exact mem_kTierSubhypergraph_verts_of_kDegree_pos
      (le_trans hℓ (le_trans hv.2 (H.posDegree_le_kDegree 2 2 v)))
  rw [posTieredRichClubCurve_def, posTieredSubhypergraph_def, hfilt,
    induceByMode_kTierSubhypergraph_two_ofDigraph Finset.univ D mode hsub,
    kDensityByMode_two_ofDigraph dmode _ D hcard, digraphInRichClubCurve_def]

/-- When a finite loopless digraph `D` on at least `2` vertices has no isolated vertices
(`∀ v, 1 ≤ D.outDegree v + D.inDegree v`), exact `k = 2` recovery also holds at `ℓ = 0` for
total, out-, and in-degree filtrations across all modes. -/
theorem tieredRichClubCurve_two_zero_ofDigraph_of_noIsolated {V : Type*} [Fintype V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (D : Digraph V) (hloop : D.IsLoopless)
    (hiso : ∀ v : V, 1 ≤ D.outDegree v + D.inDegree v) (hcard : 2 ≤ Fintype.card V) :
    tieredRichClubCurve mode dmode (TOHypergraph.ofDigraph Finset.univ D) 2 0 =
        digraphTotalRichClubCurve D 0 ∧
      posTieredRichClubCurve mode dmode (TOHypergraph.ofDigraph Finset.univ D) 2 1 0 =
        digraphOutRichClubCurve D 0 ∧
      posTieredRichClubCurve mode dmode (TOHypergraph.ofDigraph Finset.univ D) 2 2 0 =
        digraphInRichClubCurve D 0 := by
  classical
  let H := TOHypergraph.ofDigraph Finset.univ D
  have hsub_univ : (Finset.univ : Finset V) ⊆ (H.kTierSubhypergraph 2).verts := by
    intro v _
    refine mem_kTierSubhypergraph_verts_of_kDegree_pos ?_
    rw [show H.kDegree 2 v = D.outDegree v + D.inDegree v from
      TOHypergraph.kDegree_two_ofDigraph D hloop v]
    exact hiso v
  have hc_univ : 2 ≤ (Finset.univ : Finset V).card := by simpa using hcard
  have hval :
      kDensityByMode dmode ((H.kTierSubhypergraph 2).induceByMode mode Finset.univ) 2 =
        finsetDigraphDensity Finset.univ D := by
    rw [induceByMode_kTierSubhypergraph_two_ofDigraph Finset.univ D mode hsub_univ,
      kDensityByMode_two_ofDigraph dmode Finset.univ D hc_univ]
  refine ⟨?_, ?_, ?_⟩
  · rw [tieredRichClubCurve_def, tieredSubhypergraph_def, kDegreeFiltration_zero,
      TOHypergraph.ofDigraph_verts, hval, digraphTotalRichClubCurve_def,
      digraphTotalFiltration_zero]
  · rw [posTieredRichClubCurve_def, posTieredSubhypergraph_def, posDegreeFiltration_zero,
      TOHypergraph.ofDigraph_verts, hval, digraphOutRichClubCurve_def, digraphOutFiltration_zero]
  · rw [posTieredRichClubCurve_def, posTieredSubhypergraph_def, posDegreeFiltration_zero,
      TOHypergraph.ofDigraph_verts, hval, digraphInRichClubCurve_def, digraphInFiltration_zero]

/-- Three-vertex loopless digraph with the single arc `(0, 1)` and isolated vertex `2`. -/
def isolatedDigraphExample : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Adjacency characterization of `isolatedDigraphExample`. -/
@[simp, grind =]
theorem isolatedDigraphExample_adj (u v : Fin 3) :
    isolatedDigraphExample.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

/-- `isolatedDigraphExample` is loopless. -/
theorem isLoopless_isolatedDigraphExample : isolatedDigraphExample.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hv; rw [isolatedDigraphExample_adj] at hv; exact absurd hv.2 (hv.1 ▸ by decide)

/-- Counterexample at `ℓ = 0` in the presence of an isolated vertex: on `Fin 3` with the single
arc `(0, 1)` and isolated vertex `2`, `digraphTotalRichClubCurve` at `ℓ = 0` equals `1 / 6`,
whereas `tieredRichClubCurve` of `TOHypergraph.ofDigraph Finset.univ isolatedDigraphExample` at
`k = 2`, `ℓ = 0` equals `1 / 2` for every subhypergraph and `2`-density mode. -/
theorem tieredRichClubCurve_two_zero_isolated_counterexample (mode : SubhypergraphMode)
    (dmode : KDensityMode) :
    digraphTotalRichClubCurve isolatedDigraphExample 0 = 1 / 6 ∧
      tieredRichClubCurve mode dmode
          (TOHypergraph.ofDigraph Finset.univ isolatedDigraphExample) 2 0 = 1 / 2 ∧
      tieredRichClubCurve mode dmode
          (TOHypergraph.ofDigraph Finset.univ isolatedDigraphExample) 2 0 ≠
        digraphTotalRichClubCurve isolatedDigraphExample 0 := by
  classical
  have hf_univ :
      (Finset.univ.offDiag.filter fun p : Fin 3 × Fin 3 ↦
        isolatedDigraphExample.Adj p.1 p.2) = {(0, 1)} := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      isolatedDigraphExample_adj, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide
  have hdig : digraphTotalRichClubCurve isolatedDigraphExample 0 = 1 / 6 := by
    rw [digraphTotalRichClubCurve_def, digraphTotalFiltration_zero, finsetDigraphDensity_def,
      hf_univ, Finset.card_singleton]
    have hchoose : (Finset.univ : Finset (Fin 3)).card.choose 2 = 3 := by decide
    rw [hchoose]; norm_num
  let H := TOHypergraph.ofDigraph Finset.univ isolatedDigraphExample
  have hk_edges : H.kEdges 2 = {[0, 1]} := by
    have hnod : (H.kEdges 2).Nodup := (TOHypergraph.isSimple_ofDigraph _ _).filter _
    rw [Multiset.Nodup.ext hnod (Multiset.nodup_singleton _)]
    intro e
    simp only [TOHypergraph.mem_kEdges, H, TOHypergraph.mem_ofDigraph_edges, Finset.mem_univ,
      true_and, isolatedDigraphExample_adj, Multiset.mem_singleton]
    constructor
    · rintro ⟨⟨u, v, _, ⟨rfl, rfl⟩, rfl⟩, _⟩; rfl
    · rintro rfl; exact ⟨⟨0, 1, by decide, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hverts : (H.kTierSubhypergraph 2).verts = ({0, 1} : Finset (Fin 3)) := by
    ext v; rw [TOHypergraph.mem_kTierSubhypergraph_verts, hk_edges]; fin_cases v <;> simp
  have hsub_eq : tieredSubhypergraph mode H 2 0 =
      TOHypergraph.ofDigraph ({0, 1} : Finset (Fin 3)) isolatedDigraphExample := by
    rw [tieredSubhypergraph_def, kDegreeFiltration_zero, TOHypergraph.ofDigraph_verts,
      TOHypergraph.induceByMode_eq_strict_of_isKRegular_two
        (TOHypergraph.isKRegular_kTierSubhypergraph H 2) mode Finset.univ,
      TOHypergraph.induceByMode_strict]
    have hs1 : ((H.kTierSubhypergraph 2).strictSubhypergraph Finset.univ).IsSimple :=
      (isSimple_kTierSubhypergraph_of_isSimple (TOHypergraph.isSimple_ofDigraph _ _) 2
        ).strictSubhypergraph _
    have hs2 := TOHypergraph.isSimple_ofDigraph ({0, 1} : Finset (Fin 3)) isolatedDigraphExample
    ext1
    · rw [TOHypergraph.strictSubhypergraph_verts, hverts, Finset.inter_univ,
        TOHypergraph.ofDigraph_verts]
    · rw [Multiset.Nodup.ext hs1 hs2]; intro e
      simp only [TOHypergraph.mem_strictSubhypergraph_edges, TOHypergraph.kTierSubhypergraph_edges,
        hk_edges, Multiset.mem_singleton, Finset.mem_univ, implies_true, and_true,
        TOHypergraph.mem_ofDigraph_edges, isolatedDigraphExample_adj]
      constructor
      · rintro rfl; exact ⟨0, by decide, 1, by decide, by decide, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨u, _, v, _, _, ⟨rfl, rfl⟩, rfl⟩; rfl
  have hf_pair :
      (({0, 1} : Finset (Fin 3)).offDiag.filter fun p : Fin 3 × Fin 3 ↦
        isolatedDigraphExample.Adj p.1 p.2) = {(0, 1)} := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, isolatedDigraphExample_adj,
      Finset.mem_singleton, Prod.mk.injEq]
    fin_cases u <;> fin_cases v <;> decide
  have htier : tieredRichClubCurve mode dmode H 2 0 = 1 / 2 := by
    rw [tieredRichClubCurve_def, hsub_eq,
      kDensityByMode_two_ofDigraph dmode ({0, 1} : Finset (Fin 3)) isolatedDigraphExample
        (by decide),
      finsetDigraphDensity_def, hf_pair, Finset.card_singleton]
    have hc2 : ({0, 1} : Finset (Fin 3)).card.choose 2 = 1 := by decide
    rw [hc2]; norm_num
  refine ⟨hdig, htier, ?_⟩
  rw [htier, hdig]; norm_num

end TieredRichClub

/-! ### 4. Worked `8`-vertex `3`-tier filtration and pipeline example -/

section PipelineExample

private abbrev pipelineEdgeList : List (List (Fin 8)) :=
  [[0, 1, 2], [0, 1, 5], [1, 2, 3], [4, 2, 6], [5, 4, 3], [5, 6, 0], [7, 5, 0], [6, 4, 1]]

/-- Worked `8`-vertex `3`-uniform simple TO-hypergraph with `8` directed `3`-edges
`[0, 1, 2], [0, 1, 5], [1, 2, 3], [4, 2, 6], [5, 4, 3], [5, 6, 0], [7, 5, 0], [6, 4, 1]`
(`0`-indexed on `Fin 8`). -/
def pipelineExampleH : TOHypergraph (Fin 8) where
  verts := Finset.univ
  edges := ↑pipelineEdgeList
  nodup := by decide
  two_le_length := by decide
  subset_verts _ _ v _ := Finset.mem_univ v

private lemma pipelineExampleH_verts : pipelineExampleH.verts = Finset.univ := by rfl

private lemma pipelineExampleH_edges : pipelineExampleH.edges = ↑pipelineEdgeList := by rfl

/-- `pipelineExampleH` is a simple TO-hypergraph. -/
theorem pipelineExampleH_isSimple : pipelineExampleH.IsSimple := by
  rw [TOHypergraph.isSimple_def, pipelineExampleH_edges, Multiset.coe_nodup]; decide

/-- `pipelineExampleH` is `3`-regular. -/
theorem pipelineExampleH_isKRegular : pipelineExampleH.IsKRegular 3 := by
  rw [TOHypergraph.isKRegular_def, pipelineExampleH_edges]; decide

/-- `pipelineExampleH` is reduced. -/
theorem pipelineExampleH_isReduced : pipelineExampleH.IsReduced :=
  pipelineExampleH_isSimple.isReduced_of_isKRegular pipelineExampleH_isKRegular

/-- Because `pipelineExampleH` is `3`-regular and has no isolated vertices, its `3`-tier
subhypergraph equals `pipelineExampleH` itself. -/
@[simp]
theorem kTierSubhypergraph_pipelineExampleH :
    pipelineExampleH.kTierSubhypergraph 3 = pipelineExampleH := by
  have hk_edges : pipelineExampleH.kEdges 3 = pipelineExampleH.edges := by
    rw [TOHypergraph.kEdges_def, Multiset.filter_eq_self]; exact pipelineExampleH_isKRegular
  ext1
  · ext v
    rw [TOHypergraph.mem_kTierSubhypergraph_verts, hk_edges, pipelineExampleH_verts,
      pipelineExampleH_edges]
    simp only [Finset.mem_univ, iff_true, Multiset.mem_coe]
    fin_cases v
    · exact ⟨[0, 1, 2], by decide, by decide⟩
    · exact ⟨[0, 1, 2], by decide, by decide⟩
    · exact ⟨[0, 1, 2], by decide, by decide⟩
    · exact ⟨[1, 2, 3], by decide, by decide⟩
    · exact ⟨[4, 2, 6], by decide, by decide⟩
    · exact ⟨[0, 1, 5], by decide, by decide⟩
    · exact ⟨[4, 2, 6], by decide, by decide⟩
    · exact ⟨[7, 5, 0], by decide, by decide⟩
  · rw [TOHypergraph.kTierSubhypergraph_edges, hk_edges]

private abbrev pipelineRaw : TOHypergraph (Fin 8) :=
  { verts := Finset.univ
    edges := ↑pipelineEdgeList
    nodup := by decide
    two_le_length := by decide
    subset_verts := fun _ _ v _ ↦ Finset.mem_univ v }

private lemma pipelineExampleH_eq_raw : pipelineExampleH = pipelineRaw := by rfl

/-- Maximum `3`-degree attained on `pipelineExampleH` is `4`. -/
theorem maxKDegree_pipelineExampleH : maxKDegree pipelineExampleH 3 = 4 := by
  rw [maxKDegree_eq, pipelineExampleH_eq_raw, maxCentrality_def]; decide

/-- Exact vertex cardinalities `8, 8, 7, 6, 3, 0` of `kDegreeFiltration pipelineExampleH 3 ℓ`
for `ℓ = 0, 1, 2, 3, 4, 5`. -/
theorem kDegreeFiltration_pipelineExampleH_card :
    (kDegreeFiltration pipelineExampleH 3 0).card = 8 ∧
      (kDegreeFiltration pipelineExampleH 3 1).card = 8 ∧
      (kDegreeFiltration pipelineExampleH 3 2).card = 7 ∧
      (kDegreeFiltration pipelineExampleH 3 3).card = 6 ∧
      (kDegreeFiltration pipelineExampleH 3 4).card = 3 ∧
      (kDegreeFiltration pipelineExampleH 3 5).card = 0 := by
  simp only [kDegreeFiltration_eq, pipelineExampleH_eq_raw, centralityFiltration_def]; decide

private abbrev pipelineCroppedRaw (ℓ : ℕ) : TOHypergraph (Fin 8) :=
  pipelineRaw.croppedSubhypergraph
    ( Finset.univ.filter fun v ↦ ℓ ≤ pipelineRaw.kDegree 3 v )

private lemma tieredSubhypergraph_cropped_pipelineExampleH (ℓ : ℕ) :
    tieredSubhypergraph .cropped pipelineExampleH 3 ℓ = pipelineCroppedRaw ℓ := by
  rw [tieredSubhypergraph_def, kTierSubhypergraph_pipelineExampleH,
    TOHypergraph.induceByMode_cropped, kDegreeFiltration_eq, centralityFiltration_def,
    pipelineExampleH_eq_raw]

private lemma weightedKEdgeCount_three_eq {V : Type*} (H : TOHypergraph V) :
    weightedKEdgeCount H 3 =
      ((H.kEdges 2).card : ℝ) + 4 * ((H.kEdges 3).card : ℝ) := by
  rw [weightedKEdgeCount_def]
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.sum_pair (by decide), subedgeCount_two, subedgeCount_three]; norm_num

/-- Exact cropped weighted subedge counts `32, 32, 29, 23, 7, 0` of `pipelineExampleH` at tier
`k = 3` across filtration levels `ℓ = 0, 1, 2, 3, 4, 5`. -/
theorem tieredWeightedEdgeCurve_pipelineExampleH :
    tieredWeightedEdgeCurve .cropped pipelineExampleH 3 0 = 32 ∧
      tieredWeightedEdgeCurve .cropped pipelineExampleH 3 1 = 32 ∧
      tieredWeightedEdgeCurve .cropped pipelineExampleH 3 2 = 29 ∧
      tieredWeightedEdgeCurve .cropped pipelineExampleH 3 3 = 23 ∧
      tieredWeightedEdgeCurve .cropped pipelineExampleH 3 4 = 7 ∧
      tieredWeightedEdgeCurve .cropped pipelineExampleH 3 5 = 0 := by
  simp only [tieredWeightedEdgeCurve_def, tieredSubhypergraph_cropped_pipelineExampleH,
    weightedKEdgeCount_three_eq]
  have hc :
      (((pipelineCroppedRaw 0).kEdges 2).card = 0 ∧ ((pipelineCroppedRaw 0).kEdges 3).card = 8) ∧
      (((pipelineCroppedRaw 1).kEdges 2).card = 0 ∧ ((pipelineCroppedRaw 1).kEdges 3).card = 8) ∧
      (((pipelineCroppedRaw 2).kEdges 2).card = 1 ∧ ((pipelineCroppedRaw 2).kEdges 3).card = 7) ∧
      (((pipelineCroppedRaw 3).kEdges 2).card = 3 ∧ ((pipelineCroppedRaw 3).kEdges 3).card = 5) ∧
      (((pipelineCroppedRaw 4).kEdges 2).card = 3 ∧ ((pipelineCroppedRaw 4).kEdges 3).card = 1) ∧
      (((pipelineCroppedRaw 5).kEdges 2).card = 0 ∧ ((pipelineCroppedRaw 5).kEdges 3).card = 0) :=
    by decide
  rcases hc with ⟨⟨h02, h03⟩, ⟨h12, h13⟩, ⟨h22, h23⟩, ⟨h32, h33⟩, ⟨h42, h43⟩, ⟨h52, h53⟩⟩
  rw [h02, h03, h12, h13, h22, h23, h32, h33, h42, h43, h52, h53]; norm_num

/-- Exact cropped reduced `3`-hyper-rich club values `1 / 42, 1 / 42, 29 / 840, 23 / 480, 7 / 24`
of `pipelineExampleH` at filtration levels `ℓ = 0, 1, 2, 3, 4`. -/
theorem tieredRichClubCurve_pipelineExampleH :
    tieredRichClubCurve .cropped .reduced pipelineExampleH 3 0 = 1 / 42 ∧
      tieredRichClubCurve .cropped .reduced pipelineExampleH 3 1 = 1 / 42 ∧
      tieredRichClubCurve .cropped .reduced pipelineExampleH 3 2 = 29 / 840 ∧
      tieredRichClubCurve .cropped .reduced pipelineExampleH 3 3 = 23 / 480 ∧
      tieredRichClubCurve .cropped .reduced pipelineExampleH 3 4 = 7 / 24 := by
  rcases tieredWeightedEdgeCurve_pipelineExampleH with ⟨hw0, hw1, hw2, hw3, hw4, _⟩
  rcases kDegreeFiltration_pipelineExampleH_card with ⟨hc0, hc1, hc2, hc3, hc4, _⟩
  have hstep : ∀ ℓ : ℕ,
      tieredRichClubCurve .cropped .reduced pipelineExampleH 3 ℓ =
        tieredWeightedEdgeCurve .cropped pipelineExampleH 3 ℓ /
          (4 * (maxKEdgesCard (kDegreeFiltration pipelineExampleH 3 ℓ).card 3 : ℝ)) := by
    intro ℓ
    rw [tieredRichClubCurve_def, kDensityByMode_reduced, reducedKDensity_eq_weightedKEdgeCount_div,
      ← tieredWeightedEdgeCurve_def, subedgeCount_three, maxKEdges_def]
    have hverts :
        (tieredSubhypergraph .cropped pipelineExampleH 3 ℓ).verts =
          kDegreeFiltration pipelineExampleH 3 ℓ := by
      rw [tieredSubhypergraph_def, kTierSubhypergraph_pipelineExampleH,
        TOHypergraph.induceByMode_cropped, TOHypergraph.croppedSubhypergraph_verts_of_subset
          (by rw [pipelineExampleH_verts]; exact fun _ _ ↦ Finset.mem_univ _)]
    rw [hverts]; norm_num
  rw [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4, hw0, hw1, hw2, hw3, hw4,
    hc0, hc1, hc2, hc3, hc4]
  have hm : maxKEdgesCard 8 3 = 336 ∧ maxKEdgesCard 7 3 = 210 ∧
      maxKEdgesCard 6 3 = 120 ∧ maxKEdgesCard 3 3 = 6 := by decide
  rcases hm with ⟨hm8, hm7, hm6, hm3⟩
  rw [hm8, hm7, hm6, hm3]; norm_num

/-- Under `.strict` mode, every filtration subhypergraph of `pipelineExampleH` at `k = 3` remains
both `3`-regular and simple. -/
theorem tieredSubhypergraph_strict_pipelineExampleH_regular_and_simple (ℓ : ℕ) :
    (tieredSubhypergraph .strict pipelineExampleH 3 ℓ).IsKRegular 3 ∧
      (tieredSubhypergraph .strict pipelineExampleH 3 ℓ).IsSimple := by
  refine ⟨isKRegular_tieredSubhypergraph_strict pipelineExampleH 3 ℓ, ?_⟩
  rw [tieredSubhypergraph_def, kTierSubhypergraph_pipelineExampleH,
    TOHypergraph.induceByMode_strict]
  exact pipelineExampleH_isSimple.strictSubhypergraph _

/-- Under `.cropped` mode at `ℓ = 2`, `tieredSubhypergraph .cropped pipelineExampleH 3 2` contains
the cropped `2`-edge `[5, 0]` (from `[7, 5, 0]`) and is therefore not `3`-regular. -/
theorem not_isKRegular_tieredSubhypergraph_cropped_pipelineExampleH_two :
    ([5, 0] : List (Fin 8)) ∈ (tieredSubhypergraph .cropped pipelineExampleH 3 2).edges ∧
      ¬ (tieredSubhypergraph .cropped pipelineExampleH 3 2).IsKRegular 3 := by
  rw [tieredSubhypergraph_cropped_pipelineExampleH]
  have hmem : ([5, 0] : List (Fin 8)) ∈ (pipelineCroppedRaw 2).edges := by decide
  refine ⟨hmem, fun hreg ↦ ?_⟩
  have hlen := hreg [5, 0] hmem; simp at hlen

/-- Under `.cropped` mode at `ℓ = 4`, the cropped `2`-edge `[5, 0]` occurs with multiplicity `2`
(from `[5, 6, 0]` and `[7, 5, 0]`), so `tieredSubhypergraph .cropped pipelineExampleH 3 4` is not
simple. -/
theorem not_isSimple_tieredSubhypergraph_cropped_pipelineExampleH_four :
    ((tieredSubhypergraph .cropped pipelineExampleH 3 4).edges).count ([5, 0] : List (Fin 8)) =
        2 ∧
      ¬ (tieredSubhypergraph .cropped pipelineExampleH 3 4).IsSimple := by
  rw [tieredSubhypergraph_cropped_pipelineExampleH]
  have hcount : ((pipelineCroppedRaw 4).edges).count ([5, 0] : List (Fin 8)) = 2 := by decide
  refine ⟨hcount, ?_⟩
  rw [TOHypergraph.isSimple_def, Multiset.nodup_iff_count_le_one]
  intro hnod; have hle := hnod [5, 0]; omega

end PipelineExample

/-! ### 5. Unnormalized combined hyper-rich club curves -/

section CombinedRichClub

/-- Combined `I`-degree filtration `W_ℓ = {v ∈ H.verts | ℓ ≤ d^I(v)}` of a TO-hypergraph `H`. -/
noncomputable def iDegreeFiltration {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    Finset V := by
  classical exact centralityFiltration H.verts (H.iDegree I) ℓ

/-- Characterization of `iDegreeFiltration` given `[DecidableEq V]`. -/
theorem iDegreeFiltration_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ)
    (ℓ : ℕ) : iDegreeFiltration H I ℓ = centralityFiltration H.verts (H.iDegree I) ℓ := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- Maximum `I`-degree `m^I` attained by a vertex of `H` (`0` when `H.verts` is empty). -/
noncomputable def maxIDegree {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) : ℕ := by
  classical exact maxCentrality H.verts (H.iDegree I)

/-- Characterization of `maxIDegree` given `[DecidableEq V]`. -/
theorem maxIDegree_eq {V : Type*} [DecidableEq V] (H : TOHypergraph V) (I : Finset ℕ) :
    maxIDegree H I = maxCentrality H.verts (H.iDegree I) := by
  classical obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›; rfl

/-- At `ℓ = 0`, `iDegreeFiltration H I 0` equals `H.verts`. -/
@[simp, grind =]
theorem iDegreeFiltration_zero {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    iDegreeFiltration H I 0 = H.verts := by
  classical rw [iDegreeFiltration_eq, centralityFiltration_zero]

/-- `iDegreeFiltration H I` is antitone in `ℓ`. -/
theorem iDegreeFiltration_antitone {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    Antitone (iDegreeFiltration H I) := by
  classical
  intro ℓ₁ ℓ₂ hℓ; rw [iDegreeFiltration_eq, iDegreeFiltration_eq]
  exact centralityFiltration_antitone H.verts (H.iDegree I) hℓ

/-- Above `maxIDegree H I`, `iDegreeFiltration H I` is empty. -/
@[simp, grind =]
theorem iDegreeFiltration_succ_max_eq_empty {V : Type*} (H : TOHypergraph V) (I : Finset ℕ) :
    iDegreeFiltration H I (maxIDegree H I + 1) = ∅ := by
  classical rw [iDegreeFiltration_eq, maxIDegree_eq, centralityFiltration_succ_max_eq_empty]

/-- Filtered `I`-tier subhypergraph `H^I_ℓ = (H^I)|_{W_ℓ}` induced on `iDegreeFiltration H I ℓ`
under `mode`. -/
noncomputable def combinedSubhypergraph {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : TOHypergraph V :=
  (H.iTierSubhypergraph I).induceByMode mode (iDegreeFiltration H I ℓ)

/-- Definitional unfolding of `combinedSubhypergraph`. -/
theorem combinedSubhypergraph_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (I : Finset ℕ) (ℓ : ℕ) :
    combinedSubhypergraph mode H I ℓ =
      (H.iTierSubhypergraph I).induceByMode mode (iDegreeFiltration H I ℓ) := by rfl

/-- At singleton `I = {k}`, `combinedSubhypergraph mode H {k} ℓ` coincides with
`tieredSubhypergraph mode H k ℓ` for every subhypergraph `mode`. -/
@[simp]
theorem combinedSubhypergraph_singleton {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (k ℓ : ℕ) :
    combinedSubhypergraph mode H {k} ℓ = tieredSubhypergraph mode H k ℓ := by
  classical
  have htier : H.iTierSubhypergraph {k} = H.kTierSubhypergraph k := by
    have hedges : (H.iTierSubhypergraph {k}).edges = H.kEdges k := by
      rw [TOHypergraph.iTierSubhypergraph_edges, TOHypergraph.kEdges_def]
      exact Multiset.filter_congr fun _ _ ↦ Finset.mem_singleton
    ext1
    · ext v
      change v ∈ (TOHypergraph.edgeInducedSubhypergraph H
        (H.edges.filter fun e ↦ e.length ∈ ({k} : Finset ℕ)) _).verts ↔
        v ∈ (H.kTierSubhypergraph k).verts
      rw [TOHypergraph.mem_edgeInducedSubhypergraph_verts,
        TOHypergraph.mem_kTierSubhypergraph_verts]
      simp_rw [Finset.mem_singleton, ← TOHypergraph.kEdges_def]
    · rw [hedges, TOHypergraph.kTierSubhypergraph_edges]
  have hfilt : iDegreeFiltration H {k} ℓ = kDegreeFiltration H k ℓ := by
    rw [iDegreeFiltration_eq, kDegreeFiltration_eq]
    ext v; simp [mem_centralityFiltration, TOHypergraph.iDegree_def]
  rw [combinedSubhypergraph_def, tieredSubhypergraph_def, htier, hfilt]

/-- Unnormalized combined `I`-hyper-rich club curve `φ^I(ℓ) = δ^I(H^I_ℓ)` of `H` for a finite set
`I` of edge sizes under subhypergraph `mode`. -/
noncomputable def combinedRichClubCurve {V : Type*} (mode : SubhypergraphMode)
    (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  iDensity (combinedSubhypergraph mode H I ℓ) I

/-- Definitional unfolding of `combinedRichClubCurve`. -/
theorem combinedRichClubCurve_def {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (I : Finset ℕ) (ℓ : ℕ) :
    combinedRichClubCurve mode H I ℓ = iDensity (combinedSubhypergraph mode H I ℓ) I := by rfl

/-- `combinedRichClubCurve` is always non-negative. -/
theorem combinedRichClubCurve_nonneg {V : Type*} (mode : SubhypergraphMode) (H : TOHypergraph V)
    (I : Finset ℕ) (ℓ : ℕ) : 0 ≤ combinedRichClubCurve mode H I ℓ := by
  rw [combinedRichClubCurve_def]; exact iDensity_nonneg _ I

/-- Specialization of `abstractRichClubCurve` to `combinedRichClubCurve`. -/
theorem combinedRichClubCurve_eq_abstractRichClubCurve {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : TOHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    combinedRichClubCurve mode H I ℓ =
      abstractRichClubCurve H (H.iDegree I)
        (fun H' W ↦ (H'.iTierSubhypergraph I).induceByMode mode W)
        (fun H' ↦ iDensity H' I) ℓ := by
  rw [combinedRichClubCurve_def, combinedSubhypergraph_def, iDegreeFiltration_eq,
    abstractRichClubCurve_def]

/-- At singleton `I = {k}` under `.strict` mode, the combined hyper-rich club curve coincides
with the strict reduced tiered hyper-rich club curve `tieredRichClubCurve .strict .reduced H k ℓ`.
-/
theorem combinedRichClubCurve_singleton_strict {V : Type*} (H : TOHypergraph V) (k ℓ : ℕ) :
    combinedRichClubCurve .strict H {k} ℓ = tieredRichClubCurve .strict .reduced H k ℓ := by
  rw [combinedRichClubCurve_def, combinedSubhypergraph_singleton, tieredRichClubCurve_def,
    kDensityByMode_reduced,
    reducedKDensity_eq_of_isKRegular (isKRegular_tieredSubhypergraph_strict H k ℓ),
    iDensity_def, Finset.sum_singleton, Finset.sum_singleton]

/-- At singleton `I = {2}`, the combined hyper-rich club curve coincides with
`tieredRichClubCurve mode dmode H 2 ℓ` for every subhypergraph `mode` and `2`-density `dmode`. -/
theorem combinedRichClubCurve_singleton_two {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : TOHypergraph V) (ℓ : ℕ) :
    combinedRichClubCurve mode H {2} ℓ = tieredRichClubCurve mode dmode H 2 ℓ := by
  have hmode : tieredSubhypergraph mode H 2 ℓ = tieredSubhypergraph .strict H 2 ℓ := by
    rw [tieredSubhypergraph_def, tieredSubhypergraph_def,
      TOHypergraph.induceByMode_eq_strict_of_isKRegular_two (H.isKRegular_kTierSubhypergraph 2)]
  rw [combinedRichClubCurve_def, combinedSubhypergraph_singleton, hmode, tieredRichClubCurve_def,
    hmode]
  have hreg := isKRegular_tieredSubhypergraph_strict H 2 ℓ
  cases dmode with
  | reduced =>
    rw [kDensityByMode_reduced, reducedKDensity_eq_of_isKRegular hreg, iDensity_def,
      Finset.sum_singleton, Finset.sum_singleton]
  | simple =>
    rw [kDensityByMode_simple, simpleKDensity_two_eq_of_isKRegular hreg, iDensity_def,
      Finset.sum_singleton, Finset.sum_singleton]

end CombinedRichClub

end Papers.arxiv_2609_01624
