module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Graphs with Long
   Pseudosimilarity Chains under Consecutive Vertex Deletions", arXiv:2609.00394 (v1),
   https://arxiv.org/abs/2609.00394v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00394.Clock
public import Papers.arxiv_2609_00394.SlidingGap

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The One-Clock Pseudosimilarity Chain and the 17-Vertex Example

Formalization of the one-clock vertex-deletion family and its smallest $17$-vertex instance in
Sergey Ivanov's paper *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions*
(`arXiv:2609.00394v1`), proved under standard Lean axioms:

1. **One-clock chain (`oneClockAmbient`, `oneClockStage`)**: attaching pendant leaves
   $X = \{x_0, \ldots, x_{m-1}\}$ to $Q_m$ ($m \ge 6$) via edges $x_k a_k$ and deleting
   $\{x_0, \ldots, x_{i-1}\}$ yields connected stages $G_i$ that are asymmetric for
   $1 \le i \le m - 1$, have $(x_i, x_{m-1})$ pseudosimilar for $1 \le i \le m - 2$, and satisfy
   $|V(G_1)| = 3m - 1$ and $\mathrm{psd}(G_1) \ge m - 2$ via $(x_1, \ldots, x_{m-2})$.
2. **The $17$-vertex example (`seventeenVertexGraph`)**: specialization at $m = 6$ with $17$
   vertices, $29$ edges, stage isomorphisms $G_1 - \{x_1, \ldots, x_{i-1}\} \cong G_i$
   ($1 \le i \le 5$), connected asymmetric stages $G_1, \ldots, G_4$, active pairs $(x_i, x_5)$
   ($1 \le i \le 4$), and $\mathrm{psd}(G_1) \ge 4$.

## Main declarations

- **One-clock ambient and stage graphs**: `OneClockVertex`, `oneClockVertex_def`,
  `oneClockAmbient`, `oneClockAmbient_def`, `instDecidableRelOneClockAmbientAdj`,
  `oneClockAmbient_adj_inl_inl`, `oneClockAmbient_adj_inr_inr`, `oneClockAmbient_adj_inr_inl`,
  `oneClockAmbient_adj_inl_inr`, `oneClockRotation`, `oneClockRotation_apply_inl`,
  `oneClockRotation_apply_inr`, `oneClockRotation_symm_apply_inl`,
  `oneClockRotation_symm_apply_inr`, `oneClockDeleted`, `oneClockDeleted_def`,
  `mem_oneClockDeleted_iff`, `sum_inl_notMem_oneClockDeleted`, `oneClockDeleted_notMem_of_lt`,
  `instDecidablePredMemOneClockDeleted`, `oneClockStage`, `oneClockStage_def`,
  `oneClockStage_adj`, `instDecidableRelOneClockStageAdj`, `instFintypeOneClockStageNeighborSet`.
- **One-clock chain properties and depth**: `oneClockStage_connected`,
  `oneClockStage_isAsymmetric`, `oneClockStage_connected_and_isAsymmetric`,
  `oneClockStage_isPseudosimilar`, `oneClockStage_one_card`, `oneClockStage_activeChain`,
  `oneClockStage_activeChain_def`, `oneClockStage_activeChain_coe`,
  `oneClockStage_activeChain_stageIso`, `oneClockStage_activeChain_stageIso_apply_coe`,
  `oneClockStage_activeChain_stageIso_symm_apply_coe`, `oneClockStage_activeChain_firstStageIso`,
  `oneClockStage_activeChain_firstStageIso_apply_coe`,
  `oneClockStage_activeChain_firstStageIso_symm_apply_coe`, `oneClockStage_activeChain_isActive`,
  `oneClockStage_one_depth_ge`.
- **The $17$-vertex example**: `seventeenVertexGraph`, `seventeenVertexGraph_def`,
  `seventeenVertexGraph_adj`, `instDecidableRelSeventeenVertexGraphAdj`,
  `seventeenVertexGraph_card_verts`, `seventeenVertexGraph_fintype_card_verts`,
  `seventeenVertexGraph_card_edges`, `seventeenVertexActiveChain`,
  `seventeenVertexActiveChain_def`, `seventeenVertexActiveChain_coe`, `seventeenVertexStageIso`,
  `seventeenVertexStageIso_apply_coe`, `seventeenVertexStageIso_symm_apply_coe`,
  `seventeenVertexActiveChain_isActive`, `seventeenVertexGraph_stage_connected`,
  `seventeenVertexGraph_stage_isAsymmetric`,
  `seventeenVertexGraph_stage_connected_and_isAsymmetric`,
  `seventeenVertexGraph_deletedFirst_connected_and_isAsymmetric`,
  `seventeenVertexGraph_stage_isPseudosimilar`, `seventeenVertexGraph_depth_ge`.

## Source correspondence

- `Long_Pseudosimilarity_Chains_Ivanov_v2.tex`
  (`arXiv:2609.00394v1`):
  - Section 3, Example 3.1 (`\label{ex:seventeen}`, lines 115–134), Figure 1 (`\label{fig:G17}`,
    lines 140–177), and Appendix A.3 (`\label{app:example-seventeen}`, lines 457–471):
    `seventeenVertexGraph`, `seventeenVertexGraph_card_verts`,
    `seventeenVertexGraph_fintype_card_verts`, `seventeenVertexGraph_card_edges`,
    `seventeenVertexActiveChain`, `seventeenVertexStageIso`,
    `seventeenVertexActiveChain_isActive`, `seventeenVertexGraph_stage_connected`,
    `seventeenVertexGraph_stage_isAsymmetric`,
    `seventeenVertexGraph_stage_connected_and_isAsymmetric`,
    `seventeenVertexGraph_deletedFirst_connected_and_isAsymmetric`,
    `seventeenVertexGraph_stage_isPseudosimilar`, `seventeenVertexGraph_depth_ge`.
  - Section 4, Theorem 4.2 (`\label{thm:one-clock}`, lines 210–228) and Appendix A.5
    (`\label{app:one-clock}`, lines 485–503): `OneClockVertex`, `oneClockAmbient`,
    `oneClockRotation`, `oneClockDeleted`, `oneClockStage`, `oneClockStage_connected`,
    `oneClockStage_isAsymmetric`, `oneClockStage_connected_and_isAsymmetric`,
    `oneClockStage_isPseudosimilar`, `oneClockStage_one_card`, `oneClockStage_activeChain`,
    `oneClockStage_activeChain_stageIso`, `oneClockStage_activeChain_firstStageIso`,
    `oneClockStage_activeChain_isActive`, `oneClockStage_one_depth_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_00394

/-! ### 1. One-Clock Construction and Linear-Depth Chain -/

/-- Vertex type `(ZMod m ⊕ ZMod m) ⊕ ZMod m` of the one-clock ambient graph `H_m`. -/
abbrev OneClockVertex (m : ℕ) : Type := (ZMod m ⊕ ZMod m) ⊕ ZMod m

/-- Definitional unfolding of `OneClockVertex`. -/
lemma oneClockVertex_def (m : ℕ) : OneClockVertex m = ((ZMod m ⊕ ZMod m) ⊕ ZMod m) := by rfl

/-- The one-clock ambient graph `H_m`, obtained from `clockGraph m` by adding an independent set
`X = {x_0, ..., x_{m-1}}` with `x_k` adjacent solely to `a_k`. -/
def oneClockAmbient (m : ℕ) : SimpleGraph (OneClockVertex m) where
  Adj
    | .inl u, .inl v => (clockGraph m).Adj u v
    | .inr _, .inr _ => False
    | .inr k, .inl u => u = .inl k
    | .inl u, .inr k => u = .inl k
  symm := ⟨by rintro (u | k) (v | l) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (u | k) h; exacts [(clockGraph m).loopless.irrefl u h, h]⟩

/-- Structural definition of `oneClockAmbient m`. -/
theorem oneClockAmbient_def (m : ℕ) :
    oneClockAmbient m =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => (clockGraph m).Adj u v
          | .inr _, .inr _ => False
          | .inr k, .inl u => u = .inl k
          | .inl u, .inr k => u = .inl k
        symm := ⟨by rintro (u | k) (v | l) h; exacts [h.symm, h, h, h]⟩
        loopless := ⟨by rintro (u | k) h; exacts [(clockGraph m).loopless.irrefl u h, h]⟩ } := by
  rfl

/-- Adjacency within the clock copy in `oneClockAmbient m`. -/
@[simp]
theorem oneClockAmbient_adj_inl_inl (m : ℕ) (u v : ZMod m ⊕ ZMod m) :
    (oneClockAmbient m).Adj (.inl u) (.inl v) ↔ (clockGraph m).Adj u v := by rfl

/-- Pendant vertices `X` form an independent set in `oneClockAmbient m`. -/
@[simp]
theorem oneClockAmbient_adj_inr_inr (m : ℕ) (j k : ZMod m) :
    (oneClockAmbient m).Adj (.inr j) (.inr k) ↔ False := by rfl

/-- Adjacency between `x_k` and a clock vertex `u` in `oneClockAmbient m`. -/
@[simp]
theorem oneClockAmbient_adj_inr_inl (m : ℕ) (k : ZMod m) (u : ZMod m ⊕ ZMod m) :
    (oneClockAmbient m).Adj (.inr k) (.inl u) ↔ u = .inl k := by rfl

/-- Adjacency between a clock vertex `u` and `x_k` in `oneClockAmbient m`. -/
@[simp]
theorem oneClockAmbient_adj_inl_inr (m : ℕ) (u : ZMod m ⊕ ZMod m) (k : ZMod m) :
    (oneClockAmbient m).Adj (.inl u) (.inr k) ↔ u = .inl k := by rfl

/-- Decidable adjacency instance for `oneClockAmbient m`. -/
instance instDecidableRelOneClockAmbientAdj (m : ℕ) : DecidableRel (oneClockAmbient m).Adj
  | .inl u, .inl v =>
      decidable_of_iff ((clockGraph m).Adj u v) (oneClockAmbient_adj_inl_inl m u v).symm
  | .inr j, .inr k => decidable_of_iff False (oneClockAmbient_adj_inr_inr m j k).symm
  | .inr k, .inl u => decidable_of_iff (u = .inl k) (oneClockAmbient_adj_inr_inl m k u).symm
  | .inl u, .inr k => decidable_of_iff (u = .inl k) (oneClockAmbient_adj_inl_inr m u k).symm

/-- Simultaneous cyclic rotation of `oneClockAmbient m` by `d : ZMod m`. -/
def oneClockRotation (m : ℕ) (d : ZMod m) : oneClockAmbient m ≃g oneClockAmbient m where
  toFun
    | .inl u => .inl (clockRotation m d u)
    | .inr k => .inr (k + d)
  invFun
    | .inl u => .inl ((clockRotation m d).symm u)
    | .inr k => .inr (k - d)
  left_inv := by rintro (u | k) <;> simp
  right_inv := by rintro (u | k) <;> simp
  map_rel_iff' := by
    rintro (u | k) (v | l)
    · exact (clockRotation m d).map_rel_iff
    · rcases u with i | i <;> simp
    · rcases v with i | i <;> simp
    · exact Iff.rfl

/-- Left-summand evaluation of `oneClockRotation m d`. -/
@[simp]
theorem oneClockRotation_apply_inl (m : ℕ) (d : ZMod m) (u : ZMod m ⊕ ZMod m) :
    oneClockRotation m d (.inl u) = .inl (clockRotation m d u) := by rfl

/-- Right-summand evaluation of `oneClockRotation m d`. -/
@[simp]
theorem oneClockRotation_apply_inr (m : ℕ) (d k : ZMod m) :
    oneClockRotation m d (.inr k) = .inr (k + d) := by rfl

/-- Left-summand inverse evaluation of `oneClockRotation m d`. -/
@[simp]
theorem oneClockRotation_symm_apply_inl (m : ℕ) (d : ZMod m) (u : ZMod m ⊕ ZMod m) :
    (oneClockRotation m d).symm (.inl u) = .inl ((clockRotation m d).symm u) := by rfl

/-- Right-summand inverse evaluation of `oneClockRotation m d`. -/
@[simp]
theorem oneClockRotation_symm_apply_inr (m : ℕ) (d k : ZMod m) :
    (oneClockRotation m d).symm (.inr k) = .inr (k - d) := by rfl

/-- The deleted vertex set `{x_0, ..., x_{i-1}}` at stage `i` of the one-clock construction. -/
def oneClockDeleted (m i : ℕ) : Set (OneClockVertex m) := slidingGapDeleted Sum.inr i

/-- Definitional unfolding of `oneClockDeleted`. -/
lemma oneClockDeleted_def (m i : ℕ) : oneClockDeleted m i = slidingGapDeleted Sum.inr i := by rfl

/-- Membership characterization for `oneClockDeleted m i`. -/
@[simp, grind =]
theorem mem_oneClockDeleted_iff (m i : ℕ) (w : OneClockVertex m) :
    w ∈ oneClockDeleted m i ↔
      ∃ j : ℕ, j < i ∧ (Sum.inr (j : ZMod m) : OneClockVertex m) = w := by
  rw [oneClockDeleted_def, mem_slidingGapDeleted_iff]

/-- No clock vertex `Sum.inl u` belongs to `oneClockDeleted m i`. -/
theorem sum_inl_notMem_oneClockDeleted (m i : ℕ) (u : ZMod m ⊕ ZMod m) :
    (Sum.inl u : OneClockVertex m) ∉ oneClockDeleted m i := by simp

/-- Any pendant vertex `x_a` with `i ≤ a < m` lies outside `oneClockDeleted m i`. -/
theorem oneClockDeleted_notMem_of_lt {m i a : ℕ} (hia : i ≤ a) (ham : a < m) :
    (Sum.inr (a : ZMod m) : OneClockVertex m) ∉ oneClockDeleted m i := by
  rw [oneClockDeleted_def]; exact slidingGapDeleted_notMem_of_lt Sum.inr_injective hia ham

/-- Decidable membership in `oneClockDeleted m i`. -/
instance instDecidablePredMemOneClockDeleted (m i : ℕ) :
    DecidablePred (· ∈ oneClockDeleted m i) := fun w ↦
  decidable_of_iff (∃ j ∈ Finset.range i, (Sum.inr (j : ZMod m) : OneClockVertex m) = w) (by simp)

/-- The stage-`i` induced subgraph `G_i = H_m - {x_0, ..., x_{i-1}}`. -/
def oneClockStage (m i : ℕ) : SimpleGraph {v : OneClockVertex m // v ∉ oneClockDeleted m i} :=
  (oneClockAmbient m).induce (oneClockDeleted m i)ᶜ

/-- Definitional unfolding of `oneClockStage`. -/
lemma oneClockStage_def (m i : ℕ) :
    oneClockStage m i = (oneClockAmbient m).induce (oneClockDeleted m i)ᶜ := by rfl

/-- Adjacency characterization in `oneClockStage m i`. -/
@[simp]
theorem oneClockStage_adj (m i : ℕ) (u v : {w : OneClockVertex m // w ∉ oneClockDeleted m i}) :
    (oneClockStage m i).Adj u v ↔ (oneClockAmbient m).Adj u.1 v.1 := by rfl

/-- Decidable adjacency instance for `oneClockStage m i`. -/
instance instDecidableRelOneClockStageAdj (m i : ℕ) : DecidableRel (oneClockStage m i).Adj :=
  fun u v ↦ decidable_of_iff ((oneClockAmbient m).Adj u.1 v.1) (oneClockStage_adj m i u v).symm

/-- Fintype instance for neighbor sets of `oneClockStage m i` across all `m, i : ℕ`. -/
@[instance_reducible]
instance instFintypeOneClockStageNeighborSet (m i : ℕ)
    (v : {w : OneClockVertex m // w ∉ oneClockDeleted m i}) :
    Fintype ((oneClockStage m i).neighborSet v) := by
  let s : Finset (OneClockVertex m) := match v.1 with
    | .inl (.inl j) =>
        {.inl (.inl (j - 1)), .inl (.inl (j + 1)), .inl (.inr j),
          .inl (.inr (j - 1)), .inl (.inr (j - 3)), .inr j}
    | .inl (.inr j) => {.inl (.inl j), .inl (.inl (j + 1)), .inl (.inl (j + 3))}
    | .inr k => {.inl (.inl k)}
  refine Fintype.ofEquiv ((s.subtype (· ∉ oneClockDeleted m i)).filter
      (· ∈ (oneClockStage m i).neighborSet v))
    { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr ?_, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rcases v with ⟨(j | j) | k, hv⟩ <;> rcases x with ⟨⟨(u | u) | l, hx⟩, hadj⟩ <;>
    simp only [SimpleGraph.mem_neighborSet, oneClockStage_adj, oneClockAmbient_adj_inl_inl,
      oneClockAmbient_adj_inl_inr, oneClockAmbient_adj_inr_inl, oneClockAmbient_adj_inr_inr,
      clockGraph_adj_inl_inl_iff, clockGraph_adj_inl_inr, clockGraph_adj_inr_inl,
      clockGraph_adj_inr_inr, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, false_or, or_false, s] at hadj ⊢
  · rcases hadj.2 with h | h
    · exact Or.inr h
    · exact Or.inl (by linear_combination -h)
  · rcases hadj with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl (by linear_combination -h))
    · exact Or.inr (Or.inr (by linear_combination -h))
  exacts [hadj.symm, hadj, hadj]

private def clockToStageEmbedding (m i : ℕ) : clockGraph m ↪g oneClockStage m i where
  toFun u := ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩
  inj' _ _ h := Sum.inl.inj (Subtype.ext_iff.mp h)
  map_rel_iff' := Iff.rfl

@[simp]
private lemma clockToStageEmbedding_apply (m i : ℕ) (u : ZMod m ⊕ ZMod m) :
    (clockToStageEmbedding m i u : OneClockVertex m) = .inl u := by rfl

/-- For `m ≥ 6` and every `i : ℕ`, the stage graph `oneClockStage m i` is connected. -/
theorem oneClockStage_connected {m : ℕ} (hm : 6 ≤ m) (i : ℕ) :
    (oneClockStage m i).Connected := by
  have hclock := clockGraph_connected hm
  let base : {v : OneClockVertex m // v ∉ oneClockDeleted m i} :=
    clockToStageEmbedding m i (.inl 0)
  have hreach : ∀ v, (oneClockStage m i).Reachable base v := by
    rintro ⟨u | k, hv⟩
    · exact (hclock (.inl 0) u).map (clockToStageEmbedding m i).toHom
    · exact ((hclock (.inl 0) (.inl k)).map (clockToStageEmbedding m i).toHom).trans
        (SimpleGraph.Adj.reachable (by simp [clockToStageEmbedding]))
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨base⟩ }

private lemma oneClockStage_degree_inr {m i : ℕ} (k : ZMod m)
    (hk : (Sum.inr k : OneClockVertex m) ∉ oneClockDeleted m i) :
    (oneClockStage m i).degree ⟨.inr k, hk⟩ = 1 := by
  have hnf : (oneClockStage m i).neighborFinset ⟨.inr k, hk⟩ =
      {⟨.inl (.inl k), sum_inl_notMem_oneClockDeleted m i (.inl k)⟩} := by
    ext ⟨(j | j) | j, hw⟩ <;> simp [SimpleGraph.mem_neighborFinset, Subtype.ext_iff, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private lemma oneClockStage_degree_inl_inr {m i : ℕ} (hm : 6 ≤ m) (j : ZMod m) :
    (oneClockStage m i).degree
      ⟨.inl (.inr j), sum_inl_notMem_oneClockDeleted m i (.inr j)⟩ = 3 := by
  have hsub : (oneClockStage m i).neighborSet (clockToStageEmbedding m i (.inr j)) ⊆
      Set.range (clockToStageEmbedding m i) := by
    rintro ⟨u | k, hw⟩ hadj
    · exact ⟨u, rfl⟩
    · change (oneClockAmbient m).Adj (.inl (.inr j)) (.inr k) at hadj; simp at hadj
  exact ((clockToStageEmbedding m i).degree_eq_of_neighborSet_subset_range hsub).trans
    (clockGraph_degree_inr hm j)

private lemma oneClockStage_five_le_degree_inl_inl {m i : ℕ} (hm : 6 ≤ m) (j : ZMod m) :
    5 ≤ (oneClockStage m i).degree
      ⟨.inl (.inl j), sum_inl_notMem_oneClockDeleted m i (.inl j)⟩ := by
  let f := (clockToStageEmbedding m i).toEmbedding
  have hsub : ((clockGraph m).neighborFinset (.inl j)).map f ⊆
      (oneClockStage m i).neighborFinset
        ⟨.inl (.inl j), sum_inl_notMem_oneClockDeleted m i (.inl j)⟩ := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact (clockToStageEmbedding m i).map_rel_iff.mpr hu
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, clockGraph_degree_inl hm j] at hcard

private lemma oneClockStage_degree_inl_inl_of_mem {m i : ℕ} (hm : 6 ≤ m) (j : ZMod m)
    (hj : (Sum.inr j : OneClockVertex m) ∈ oneClockDeleted m i) :
    (oneClockStage m i).degree
      ⟨.inl (.inl j), sum_inl_notMem_oneClockDeleted m i (.inl j)⟩ = 5 := by
  have hsub : (oneClockStage m i).neighborSet (clockToStageEmbedding m i (.inl j)) ⊆
      Set.range (clockToStageEmbedding m i) := by
    rintro ⟨u | k, hw⟩ hadj
    · exact ⟨u, rfl⟩
    · change (oneClockAmbient m).Adj (.inl (.inl j)) (.inr k) at hadj
      exact absurd ((by simpa using hadj : j = k) ▸ hj) hw
  exact ((clockToStageEmbedding m i).degree_eq_of_neighborSet_subset_range hsub).trans
    (clockGraph_degree_inl hm j)

private lemma oneClockStage_degree_inl_inl_of_notMem {m i : ℕ} (hm : 6 ≤ m) (j : ZMod m)
    (hj : (Sum.inr j : OneClockVertex m) ∉ oneClockDeleted m i) :
    (oneClockStage m i).degree
      ⟨.inl (.inl j), sum_inl_notMem_oneClockDeleted m i (.inl j)⟩ = 6 := by
  let f := (clockToStageEmbedding m i).toEmbedding
  let p : {v : OneClockVertex m // v ∉ oneClockDeleted m i} := ⟨.inr j, hj⟩
  have hnf : (oneClockStage m i).neighborFinset
      ⟨.inl (.inl j), sum_inl_notMem_oneClockDeleted m i (.inl j)⟩ =
      insert p (((clockGraph m).neighborFinset (.inl j)).map f) := by
    ext ⟨u | k, hw⟩
    · simp only [SimpleGraph.mem_neighborFinset, oneClockStage_adj, oneClockAmbient_adj_inl_inl,
        Finset.mem_insert, Finset.mem_map, Subtype.ext_iff, f]
      refine ⟨fun hadj ↦ Or.inr ⟨u, hadj, rfl⟩, fun h ↦ ?_⟩
      rcases h with hp | ⟨a, ha, haeq⟩
      · exact absurd hp (by simp [p])
      · obtain rfl : a = u := Sum.inl.inj haeq; exact ha
    · simp only [SimpleGraph.mem_neighborFinset, oneClockStage_adj, oneClockAmbient_adj_inl_inr,
        Sum.inl.injEq, Finset.mem_insert, Finset.mem_map, Subtype.ext_iff, Sum.inr.injEq, p, f]
      refine ⟨fun hjk ↦ Or.inl hjk.symm, fun h ↦ ?_⟩
      rcases h with hkj | ⟨a, _, haeq⟩
      · exact hkj.symm
      · exact absurd haeq (by simp)
  have hp_notMem : p ∉ ((clockGraph m).neighborFinset (.inl j)).map f := fun h ↦ by
    obtain ⟨a, _, haeq⟩ := Finset.mem_map.mp h
    exact absurd (congrArg Subtype.val haeq) (by simp [p, f])
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hp_notMem,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, clockGraph_degree_inl hm j]

private lemma oneClockStage_degree_congr {m i : ℕ}
    {u v : {w : OneClockVertex m // w ∉ oneClockDeleted m i}} (h : u = v) :
    (oneClockStage m i).degree u = (oneClockStage m i).degree v := by subst h; rfl

private lemma oneClockStage_aut_preserves_clock {m i : ℕ} (hm : 6 ≤ m)
    (φ : oneClockStage m i ≃g oneClockStage m i) (u : ZMod m ⊕ ZMod m) :
    ∃ u' : ZMod m ⊕ ZMod m,
      (φ ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩).1 = .inl u' := by
  rcases h : (φ ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩).1 with u' | k'
  · exact ⟨u', rfl⟩
  · exfalso
    have hsub : φ ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩ =
        ⟨.inr k', h ▸ (φ ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩).2⟩ := Subtype.ext h
    have hdeg := (oneClockStage_degree_congr hsub).symm.trans
      (φ.degree_eq ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩)
    rw [oneClockStage_degree_inr k' _] at hdeg
    rcases u with j | j
    · have h5 := oneClockStage_five_le_degree_inl_inl (i := i) hm j; omega
    · have h3 := oneClockStage_degree_inl_inr (i := i) hm j; omega

/-- For `m ≥ 6` and `1 ≤ i ≤ m - 1`, the stage graph `oneClockStage m i` is asymmetric. -/
theorem oneClockStage_isAsymmetric {m i : ℕ} (hm : 6 ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    (oneClockStage m i).IsAsymmetric := by
  rw [SimpleGraph.isAsymmetric_iff]
  suffices h : ∀ φ : oneClockStage m i ≃g oneClockStage m i, φ = SimpleGraph.Iso.refl from
    ⟨fun φ₁ φ₂ ↦ by rw [h φ₁, h φ₂]⟩
  intro φ
  let f : ZMod m ⊕ ZMod m → ZMod m ⊕ ZMod m :=
    fun u ↦ (oneClockStage_aut_preserves_clock hm φ u).choose
  let g : ZMod m ⊕ ZMod m → ZMod m ⊕ ZMod m :=
    fun v ↦ (oneClockStage_aut_preserves_clock hm φ.symm v).choose
  have hf_sub : ∀ u, φ ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩ =
      ⟨.inl (f u), sum_inl_notMem_oneClockDeleted m i (f u)⟩ :=
    fun u ↦ Subtype.ext (oneClockStage_aut_preserves_clock hm φ u).choose_spec
  have hg_sub : ∀ v, φ.symm ⟨.inl v, sum_inl_notMem_oneClockDeleted m i v⟩ =
      ⟨.inl (g v), sum_inl_notMem_oneClockDeleted m i (g v)⟩ :=
    fun v ↦ Subtype.ext (oneClockStage_aut_preserves_clock hm φ.symm v).choose_spec
  let ψ : clockGraph m ≃g clockGraph m :=
    { toFun := f
      invFun := g
      left_inv := fun u ↦ by
        have h1 := φ.symm_apply_apply ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩
        rw [hf_sub u, hg_sub (f u)] at h1; exact Sum.inl.inj (Subtype.ext_iff.mp h1)
      right_inv := fun v ↦ by
        have h1 := φ.apply_symm_apply ⟨.inl v, sum_inl_notMem_oneClockDeleted m i v⟩
        rw [hg_sub v, hf_sub (g v)] at h1; exact Sum.inl.inj (Subtype.ext_iff.mp h1)
      map_rel_iff' := fun {u v} ↦ by
        have h1 := φ.map_rel_iff (a := ⟨.inl u, sum_inl_notMem_oneClockDeleted m i u⟩)
          (b := ⟨.inl v, sum_inl_notMem_oneClockDeleted m i v⟩)
        rwa [hf_sub u, hf_sub v] at h1 }
  obtain ⟨d, hψ⟩ := clockRotation_eq_of_aut hm ψ
  have hf_rot : ∀ u, f u = clockRotation m d u := fun u ↦ DFunLike.congr_fun hψ u
  have hinr_rot : ∀ (k : ZMod m) (hk : (Sum.inr k : OneClockVertex m) ∉ oneClockDeleted m i),
      (φ ⟨.inr k, hk⟩).1 = .inr (k + d) := fun k hk ↦ by
    rcases h : (φ ⟨.inr k, hk⟩).1 with u' | k'
    · exfalso
      have hsub : φ ⟨.inr k, hk⟩ = ⟨.inl u', h ▸ (φ ⟨.inr k, hk⟩).2⟩ := Subtype.ext h
      have hdeg := (oneClockStage_degree_congr hsub).symm.trans (φ.degree_eq ⟨.inr k, hk⟩)
      rw [oneClockStage_degree_inr k hk] at hdeg
      rcases u' with j | j
      · have h5 := oneClockStage_five_le_degree_inl_inl (i := i) hm j; omega
      · have h3 := oneClockStage_degree_inl_inr (i := i) hm j; omega
    · have hadj : (oneClockStage m i).Adj ⟨.inr k', h ▸ (φ ⟨.inr k, hk⟩).2⟩
          ⟨.inl (.inl (k + d)), sum_inl_notMem_oneClockDeleted m i (.inl (k + d))⟩ := by
        have hsub1 : ⟨.inr k', h ▸ (φ ⟨.inr k, hk⟩).2⟩ = φ ⟨.inr k, hk⟩ := (Subtype.ext h).symm
        have hsub2 : ⟨.inl (.inl (k + d)), sum_inl_notMem_oneClockDeleted m i (.inl (k + d))⟩ =
            φ ⟨.inl (.inl k), sum_inl_notMem_oneClockDeleted m i (.inl k)⟩ := by
          rw [hf_sub (.inl k), hf_rot (.inl k), clockRotation_apply_inl]
        rw [hsub1, hsub2, φ.map_rel_iff]; simp
      exact congrArg Sum.inr (Sum.inl.inj (hadj : Sum.inl (k + d) = Sum.inl k')).symm
  have hd0 : d = 0 := by
    have instNeZero : NeZero m := ⟨by omega⟩
    by_contra hd_ne
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun hz ↦
      hd_ne (by rw [← ZMod.natCast_zmod_val d, hz, Nat.cast_zero])
    have hd_lt : d.val < m := ZMod.val_lt d
    have hd_eq : d = (d.val : ZMod m) := (ZMod.natCast_zmod_val d).symm
    by_cases hsum : i + d.val < m
    · let k : ℕ := m - d.val
      have hk_not := oneClockDeleted_notMem_of_lt (m := m) (i := i) (a := k) (by omega) (by omega)
      have hkd : ((k : ZMod m) + d) = ((0 : ℕ) : ZMod m) := by
        nth_rw 1 [hd_eq]
        rw [← Nat.cast_add, show k + d.val = m by omega, ZMod.natCast_self, Nat.cast_zero]
      have hmem : (Sum.inr ((k : ZMod m) + d) : OneClockVertex m) ∉ oneClockDeleted m i :=
        hinr_rot (k : ZMod m) hk_not ▸ (φ ⟨.inr (k : ZMod m), hk_not⟩).2
      exact (hkd ▸ hmem) ((mem_oneClockDeleted_iff m i _).mpr ⟨0, by omega, rfl⟩)
    · have hi_not := oneClockDeleted_notMem_of_lt (m := m) (i := i) le_rfl (by omega)
      have hid : ((i : ZMod m) + d) = ((i + d.val - m : ℕ) : ZMod m) := by
        nth_rw 1 [hd_eq]; rw [← Nat.cast_add]
        nth_rw 1 [show i + d.val = (i + d.val - m) + m by omega]
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      have hmem : (Sum.inr ((i : ZMod m) + d) : OneClockVertex m) ∉ oneClockDeleted m i :=
        hinr_rot (i : ZMod m) hi_not ▸ (φ ⟨.inr (i : ZMod m), hi_not⟩).2
      exact (hid ▸ hmem) ((mem_oneClockDeleted_iff m i _).mpr ⟨i + d.val - m, by omega, rfl⟩)
  subst hd0
  refine RelIso.ext fun x ↦ ?_
  rcases x with ⟨u | k, hv⟩
  · rw [hf_sub u, hf_rot u]; apply Subtype.ext; rcases u with j | j <;> simp
  · exact Subtype.ext (by rw [hinr_rot k hv, add_zero]; rfl)

/-- For `m ≥ 6` and `1 ≤ i ≤ m - 1`, the stage graph `oneClockStage m i` is both connected and
asymmetric. -/
theorem oneClockStage_connected_and_isAsymmetric {m i : ℕ} (hm : 6 ≤ m)
    (hi1 : 1 ≤ i) (him : i ≤ m - 1) :
    (oneClockStage m i).Connected ∧ (oneClockStage m i).IsAsymmetric :=
  ⟨oneClockStage_connected hm i, oneClockStage_isAsymmetric hm hi1 him⟩

/-- For `m ≥ 6` and `1 ≤ i ≤ m - 2`, the vertices `x_i` and `x_{m-1}` are pseudosimilar in
`oneClockStage m i`. -/
theorem oneClockStage_isPseudosimilar {m i : ℕ} (hm : 6 ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m - 2) :
    (oneClockStage m i).IsPseudosimilar
      ⟨Sum.inr (i : ZMod m), oneClockDeleted_notMem_of_lt le_rfl (by omega)⟩
      ⟨Sum.inr ((m - 1 : ℕ) : ZMod m), oneClockDeleted_notMem_of_lt (by omega) (by omega)⟩ := by
  have hasym := oneClockStage_isAsymmetric hm hi1 (by omega)
  have hne : (⟨Sum.inr (i : ZMod m), oneClockDeleted_notMem_of_lt le_rfl (by omega)⟩ :
      {v : OneClockVertex m // v ∉ oneClockDeleted m i}) ≠
      ⟨Sum.inr ((m - 1 : ℕ) : ZMod m), oneClockDeleted_notMem_of_lt (by omega) (by omega)⟩ := by
    have : NeZero m := ⟨by omega⟩
    intro h
    have hval := congrArg ZMod.val (Sum.inr.inj (Subtype.ext_iff.mp h))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega
  exact hasym.isPseudosimilar hne (isRemovalSimilar_slidingGap
    (oneClockAmbient m) (oneClockRotation m 1) hi1 him Sum.inr Sum.inr_injective (fun _ ↦ rfl))

/-- For `m ≥ 6`, the starting stage graph `oneClockStage m 1` has `3 * m - 1` vertices. -/
theorem oneClockStage_one_card {m : ℕ} (hm : 6 ≤ m) :
    Nat.card {v : OneClockVertex m // v ∉ oneClockDeleted m 1} = 3 * m - 1 := by
  have : NeZero m := ⟨by omega⟩
  have e : {v : OneClockVertex m // v ∉ oneClockDeleted m 1} ≃
      {v : OneClockVertex m // ¬ v = Sum.inr 0} :=
    Equiv.subtypeEquivRight fun v ↦ by simp [eq_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  simp only [Fintype.card_sum, ZMod.card]; omega

/-- Canonical active pseudosimilarity chain `(x_1, x_2, ..., x_{m-2})` of length `m - 2` in
`oneClockStage m 1`. -/
def oneClockStage_activeChain (m : ℕ) :
    Fin (m - 2) → {v : OneClockVertex m // v ∉ oneClockDeleted m 1} :=
  fun t ↦ ⟨Sum.inr ((t.1 + 1 : ℕ) : ZMod m), oneClockDeleted_notMem_of_lt (by omega) (by omega)⟩

/-- Definitional unfolding of `oneClockStage_activeChain`. -/
lemma oneClockStage_activeChain_def (m : ℕ) :
    oneClockStage_activeChain m =
      fun t ↦ ⟨Sum.inr ((t.1 + 1 : ℕ) : ZMod m),
        oneClockDeleted_notMem_of_lt (by omega) (by omega)⟩ := by rfl

/-- Underlying vertex evaluation of `oneClockStage_activeChain m`. -/
@[simp]
theorem oneClockStage_activeChain_coe (m : ℕ) (t : Fin (m - 2)) :
    (oneClockStage_activeChain m t : OneClockVertex m) =
      Sum.inr ((t.1 + 1 : ℕ) : ZMod m) := by rfl

/-- Canonical graph isomorphism between stage `j` along `oneClockStage_activeChain m` and
`oneClockStage m (j.1 + 1)`. -/
def oneClockStage_activeChain_stageIso (m : ℕ) (j : Fin (m - 2)) :
    (oneClockStage m 1).induce (deletedPrefix (oneClockStage_activeChain m) j)ᶜ ≃g
      oneClockStage m (j.1 + 1) :=
  slidingGapStageIso (oneClockAmbient m) Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl) j

/-- Forward underlying-vertex evaluation of `oneClockStage_activeChain_stageIso`. -/
@[simp]
theorem oneClockStage_activeChain_stageIso_apply_coe (m : ℕ) (j : Fin (m - 2))
    (x : ↥(deletedPrefix (oneClockStage_activeChain m) j)ᶜ) :
    (oneClockStage_activeChain_stageIso m j x : OneClockVertex m) = x.1.1 :=
  slidingGapStageIso_apply_coe (oneClockAmbient m) Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl) j x

/-- Inverse underlying-vertex evaluation of `oneClockStage_activeChain_stageIso`. -/
@[simp]
theorem oneClockStage_activeChain_stageIso_symm_apply_coe (m : ℕ) (j : Fin (m - 2))
    (y : {v : OneClockVertex m // v ∉ oneClockDeleted m (j.1 + 1)}) :
    ((oneClockStage_activeChain_stageIso m j).symm y : OneClockVertex m) = y.1 :=
  slidingGapStageIso_symm_apply_coe (oneClockAmbient m) Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl) j y

/-- Canonical graph isomorphism after deleting the first `s ≤ m - 2` vertices of
`oneClockStage_activeChain m` from `oneClockStage m 1` onto `oneClockStage m (s + 1)`. -/
def oneClockStage_activeChain_firstStageIso (m : ℕ) {s : ℕ} (hs : s ≤ m - 2) :
    (oneClockStage m 1).induce (deletedFirst (oneClockStage_activeChain m) s)ᶜ ≃g
      oneClockStage m (s + 1) :=
  slidingGapFirstStageIso (oneClockAmbient m) Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl) hs

/-- Forward underlying-vertex evaluation of `oneClockStage_activeChain_firstStageIso`. -/
@[simp]
theorem oneClockStage_activeChain_firstStageIso_apply_coe (m : ℕ) {s : ℕ} (hs : s ≤ m - 2)
    (x : ↥(deletedFirst (oneClockStage_activeChain m) s)ᶜ) :
    (oneClockStage_activeChain_firstStageIso m hs x : OneClockVertex m) = x.1.1 :=
  slidingGapFirstStageIso_apply_coe (oneClockAmbient m) Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl) hs x

/-- Inverse underlying-vertex evaluation of `oneClockStage_activeChain_firstStageIso`. -/
@[simp]
theorem oneClockStage_activeChain_firstStageIso_symm_apply_coe (m : ℕ) {s : ℕ} (hs : s ≤ m - 2)
    (y : {v : OneClockVertex m // v ∉ oneClockDeleted m (s + 1)}) :
    ((oneClockStage_activeChain_firstStageIso m hs).symm y : OneClockVertex m) = y.1 :=
  slidingGapFirstStageIso_symm_apply_coe (oneClockAmbient m) Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl) hs y

/-- For `m ≥ 6`, the sequence `oneClockStage_activeChain m` is an active pseudosimilarity chain of
length `m - 2` in `oneClockStage m 1`. -/
theorem oneClockStage_activeChain_isActive {m : ℕ} (hm : 6 ≤ m) :
    IsActivePseudosimilarChain (oneClockStage m 1) (oneClockStage_activeChain m) := by
  have hinj := slidingGap_chain_injective Sum.inr Sum.inr_injective
    (oneClockStage_activeChain m) (fun _ ↦ rfl)
  refine IsActivePseudosimilarChain.mk' hinj fun j ↦ ?_
  have himg : oneClockStage_activeChain_stageIso m j
      ⟨oneClockStage_activeChain m j, deletedPrefix_notMem_of_injective hinj j⟩ =
      ⟨Sum.inr ((j.1 + 1 : ℕ) : ZMod m), oneClockDeleted_notMem_of_lt (by omega) (by omega)⟩ :=
    Subtype.ext (by simp)
  refine ((oneClockStage_activeChain_stageIso m j).hasPseudosimilarMate_iff _).mpr ?_
  rw [himg]
  exact SimpleGraph.HasPseudosimilarMate.mk
    (oneClockStage_isPseudosimilar hm (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 ≤ m - 2)).symm

/-- For `m ≥ 6`, the starting stage graph `oneClockStage m 1` has pseudosimilarity depth at least
`m - 2`. -/
theorem oneClockStage_one_depth_ge {m : ℕ} (hm : 6 ≤ m) :
    m - 2 ≤ pseudosimilarityDepth (oneClockStage m 1) := by
  have : NeZero m := ⟨by omega⟩
  exact le_pseudosimilarityDepth (oneClockStage_activeChain_isActive hm)

/-! ### 2. The 17-Vertex Example -/

/-- The `17`-vertex starting graph `G_1 = H_6 - {x_0}` of the one-clock family at `m = 6`. -/
def seventeenVertexGraph : SimpleGraph {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1} :=
  oneClockStage 6 1

/-- Definitional unfolding of `seventeenVertexGraph`. -/
lemma seventeenVertexGraph_def : seventeenVertexGraph = oneClockStage 6 1 := by rfl

/-- Adjacency characterization in `seventeenVertexGraph`. -/
@[simp]
theorem seventeenVertexGraph_adj (u v : {w : OneClockVertex 6 // w ∉ oneClockDeleted 6 1}) :
    seventeenVertexGraph.Adj u v ↔ (oneClockAmbient 6).Adj u.1 v.1 := by rfl

/-- Decidable adjacency instance for `seventeenVertexGraph`. -/
instance instDecidableRelSeventeenVertexGraphAdj : DecidableRel seventeenVertexGraph.Adj :=
  fun u v ↦ decidable_of_iff ((oneClockAmbient 6).Adj u.1 v.1) (seventeenVertexGraph_adj u v).symm

/-- The graph `seventeenVertexGraph` has `Nat.card` equal to `17` vertices. -/
theorem seventeenVertexGraph_card_verts :
    Nat.card {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1} = 17 :=
  oneClockStage_one_card (by decide)

/-- The graph `seventeenVertexGraph` has `Fintype.card` equal to `17` vertices. -/
theorem seventeenVertexGraph_fintype_card_verts :
    Fintype.card {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1} = 17 := by
  rw [← Nat.card_eq_fintype_card]; exact seventeenVertexGraph_card_verts

/-- The graph `seventeenVertexGraph` has `29` edges. -/
theorem seventeenVertexGraph_card_edges : seventeenVertexGraph.edgeFinset.card = 29 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges seventeenVertexGraph
  let deg : {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1} → ℕ :=
    fun v ↦ @SimpleGraph.degree _ (oneClockStage 6 1) v (instFintypeOneClockStageNeighborSet 6 1 v)
  let e : (ZMod 6 ⊕ ZMod 6) ⊕ {k : ZMod 6 // k ≠ 0} ≃
      {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1} :=
    { toFun | .inl u => ⟨.inl u, sum_inl_notMem_oneClockDeleted 6 1 u⟩
            | .inr ⟨k, hk⟩ => ⟨.inr k, by simpa [eq_comm] using hk⟩
      invFun | ⟨.inl u, _⟩ => .inl u
             | ⟨.inr k, hk⟩ => .inr ⟨k, by simpa [eq_comm] using hk⟩
      left_inv := by rintro (u | ⟨k, hk⟩) <;> rfl
      right_inv := by rintro ⟨u | k, hv⟩ <;> rfl }
  have hdeg_sum : (∑ v : {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1}, deg v) = 58 := by
    rw [← Fintype.sum_equiv e (fun x ↦ deg (e x)) _ (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hA : (∑ j : ZMod 6, deg (e (.inl (.inl j)))) = 35 := by
      have h0 : deg (e (.inl (.inl 0))) = 5 :=
        oneClockStage_degree_inl_inl_of_mem (m := 6) (i := 1) (by decide) 0
          ((mem_oneClockDeleted_iff 6 1 _).mpr ⟨0, Nat.one_pos, rfl⟩)
      have hpos : ∀ j : ZMod 6, j ≠ 0 → deg (e (.inl (.inl j))) = 6 := fun j hj ↦
        oneClockStage_degree_inl_inl_of_notMem (m := 6) (i := 1) (by decide) j
          (by simpa [eq_comm] using hj)
      have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h0, hpos 1 (by decide),
        hpos 2 (by decide), hpos 3 (by decide), hpos 4 (by decide), hpos 5 (by decide)]; norm_num
    have hB : (∑ j : ZMod 6, deg (e (.inl (.inr j)))) = 18 := by
      have hdeg : ∀ j : ZMod 6, deg (e (.inl (.inr j))) = 3 :=
        fun j ↦ oneClockStage_degree_inl_inr (m := 6) (i := 1) (by decide) j
      simp [hdeg]
    have hX : (∑ k : {k : ZMod 6 // k ≠ 0}, deg (e (.inr k))) = 5 := by
      have hdeg : ∀ k : {k : ZMod 6 // k ≠ 0}, deg (e (.inr k)) = 1 :=
        fun ⟨k, _⟩ ↦ oneClockStage_degree_inr (m := 6) (i := 1) k _
      have hcardX : Fintype.card {k : ZMod 6 // k ≠ 0} = 5 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
      simp [hdeg, hcardX]
    rw [hA, hB, hX]
  have hsum' : (∑ v : {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1}, deg v) =
      2 * seventeenVertexGraph.edgeFinset.card := by
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hsum
    exact congrArg Finset.card
      (congrArg (@Set.toFinset _ ((oneClockStage 6 1).neighborSet v)) (Subsingleton.elim _ _))
  rw [hdeg_sum] at hsum'; omega

/-- The active pseudosimilarity chain `(x_1, x_2, x_3, x_4)` of length `4` in
`seventeenVertexGraph`. -/
def seventeenVertexActiveChain : Fin 4 → {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 1} :=
  oneClockStage_activeChain 6

/-- Definitional unfolding of `seventeenVertexActiveChain`. -/
lemma seventeenVertexActiveChain_def :
    seventeenVertexActiveChain = oneClockStage_activeChain 6 := by rfl

/-- Underlying vertex evaluation of `seventeenVertexActiveChain`. -/
@[simp]
theorem seventeenVertexActiveChain_coe (t : Fin 4) :
    (seventeenVertexActiveChain t : OneClockVertex 6) =
      Sum.inr ((t.1 + 1 : ℕ) : ZMod 6) := by rfl

/-- Canonical graph isomorphism identifying `G_1 - {x_1, ..., x_s}` (`0 ≤ s ≤ 4`) with
`oneClockStage 6 (s + 1)`, modeling `G_i = G_1 - {x_1, ..., x_{i-1}}` for `1 ≤ i ≤ 5` with
`i = s + 1`. -/
def seventeenVertexStageIso {s : ℕ} (hs : s ≤ 4) :
    seventeenVertexGraph.induce (deletedFirst seventeenVertexActiveChain s)ᶜ ≃g
      oneClockStage 6 (s + 1) :=
  oneClockStage_activeChain_firstStageIso 6 hs

/-- Forward underlying-vertex evaluation of `seventeenVertexStageIso`. -/
@[simp]
theorem seventeenVertexStageIso_apply_coe {s : ℕ} (hs : s ≤ 4)
    (x : ↥(deletedFirst seventeenVertexActiveChain s)ᶜ) :
    (seventeenVertexStageIso hs x : OneClockVertex 6) = x.1.1 :=
  oneClockStage_activeChain_firstStageIso_apply_coe 6 hs x

/-- Inverse underlying-vertex evaluation of `seventeenVertexStageIso`. -/
@[simp]
theorem seventeenVertexStageIso_symm_apply_coe {s : ℕ} (hs : s ≤ 4)
    (y : {v : OneClockVertex 6 // v ∉ oneClockDeleted 6 (s + 1)}) :
    ((seventeenVertexStageIso hs).symm y : OneClockVertex 6) = y.1 :=
  oneClockStage_activeChain_firstStageIso_symm_apply_coe 6 hs y

/-- The sequence `seventeenVertexActiveChain` is an active pseudosimilarity chain of length `4` in
`seventeenVertexGraph`. -/
theorem seventeenVertexActiveChain_isActive :
    IsActivePseudosimilarChain seventeenVertexGraph seventeenVertexActiveChain :=
  oneClockStage_activeChain_isActive (by decide)

/-- Every stage graph `oneClockStage 6 i` is connected. -/
theorem seventeenVertexGraph_stage_connected (i : ℕ) : (oneClockStage 6 i).Connected :=
  oneClockStage_connected (by decide) i

/-- For `1 ≤ i ≤ 4`, the intermediate graph `oneClockStage 6 i` is asymmetric. -/
theorem seventeenVertexGraph_stage_isAsymmetric {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (oneClockStage 6 i).IsAsymmetric :=
  oneClockStage_isAsymmetric (by decide) hi1 (by omega)

/-- For `1 ≤ i ≤ 4`, the intermediate graph `oneClockStage 6 i` is both connected and asymmetric. -/
theorem seventeenVertexGraph_stage_connected_and_isAsymmetric {i : ℕ}
    (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (oneClockStage 6 i).Connected ∧ (oneClockStage 6 i).IsAsymmetric :=
  ⟨seventeenVertexGraph_stage_connected i, seventeenVertexGraph_stage_isAsymmetric hi1 hi4⟩

/-- For `1 ≤ i ≤ 4`, the induced subgraph `G_i = G_1 - {x_1, ..., x_{i-1}}` of
`seventeenVertexGraph` is both connected and asymmetric. -/
theorem seventeenVertexGraph_deletedFirst_connected_and_isAsymmetric {i : ℕ}
    (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (seventeenVertexGraph.induce (deletedFirst seventeenVertexActiveChain (i - 1))ᶜ).Connected ∧
      (seventeenVertexGraph.induce
        (deletedFirst seventeenVertexActiveChain (i - 1))ᶜ).IsAsymmetric := by
  have heq : i - 1 + 1 = i := by omega
  let e := seventeenVertexStageIso (s := i - 1) (by omega)
  refine ⟨(iso_connected_iff e).mpr ?_, (iso_isAsymmetric_iff e).mpr ?_⟩
  · rw [heq]; exact seventeenVertexGraph_stage_connected i
  · rw [heq]; exact seventeenVertexGraph_stage_isAsymmetric hi1 hi4

/-- For `1 ≤ i ≤ 4`, the vertices `x_i` and `x_5` are pseudosimilar in `oneClockStage 6 i`. -/
theorem seventeenVertexGraph_stage_isPseudosimilar {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (oneClockStage 6 i).IsPseudosimilar
      ⟨Sum.inr (i : ZMod 6), oneClockDeleted_notMem_of_lt le_rfl (by omega)⟩
      ⟨Sum.inr (5 : ZMod 6), oneClockDeleted_notMem_of_lt (a := 5) (by omega) (by omega)⟩ :=
  oneClockStage_isPseudosimilar (m := 6) (i := i) (by decide) hi1 (by omega)

/-- The `17`-vertex graph `seventeenVertexGraph` has pseudosimilarity depth at least `4`. -/
theorem seventeenVertexGraph_depth_ge : 4 ≤ pseudosimilarityDepth seventeenVertexGraph :=
  oneClockStage_one_depth_ge (m := 6) (by decide)

end Papers.arxiv_2609_00394
