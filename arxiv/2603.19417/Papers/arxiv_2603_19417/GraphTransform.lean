module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Baihao Wu, Kun Yuan, Wotao
   Yin, "Automating Reformulation for Parallel ADMM", arXiv:2603.19417 (v1),
   https://arxiv.org/abs/2603.19417. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2603_19417.Defs

/-!
# Graph-Based Star-Expansion Transformation and Two-Block Bipartiteness Criterion

Section 2.2 ("Graph-based Transformation") of Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin,
*Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`).

## Main declarations

- `Papers.«arxiv-2603.19417».StarNode`,
  `Papers.«arxiv-2603.19417».MultiblockProblem.constructedGraph`:
  Algorithm 1 coupling graph replacing higher-order constraints $|S_k| > 2$ by star motifs.
- `Papers.«arxiv-2603.19417».StarVar`, `Papers.«arxiv-2603.19417».StarEdgeSpace`,
  `Papers.«arxiv-2603.19417».MultiblockProblem.toGraphProblem`,
  `Papers.«arxiv-2603.19417».MultiblockProblem.starLift`:
  star-expansion `GraphProblem` reformulation and lift $y_{k, i} = A^k_i(x_i)$, with exact
  feasibility, objective, and optimality equivalences (`starLift_isFeasible_iff`,
  `exists_toGraphProblem_isFeasible_iff`, `toGraphProblem_objective_eq`, `starLift_isOptimal_iff`).
- `Papers.«arxiv-2603.19417».prop_coupled_subproblem`,
  `Papers.«arxiv-2603.19417».isFullBipartition_iff_card_inter_eq_one`:
  Proposition 1 characterizing two-block decoupling partitions by graph bipartiteness.
- `Papers.«arxiv-2603.19417».example3MBP`, `Papers.«arxiv-2603.19417».example3_not_isBipartite`,
  `Papers.«arxiv-2603.19417».example3_not_exists_isFullBipartition`:
  Example 3 (Example 3, Fig. 3) with 4 vertices, 5 edges, and an odd 3-cycle.

## Source correspondence

- `main.tex` Algorithm 1 (lines 395--416):
  `StarNode`, `MultiblockProblem.constructedGraph`, `starNodeEquivOfCardEqTwo`,
  `MultiblockProblem.constructedGraph_isBipartiteWith_of_two_lt_card`.
- `main.tex` Eq. (8), Eq. (9) (lines 476--496):
  `StarVar`, `StarEdgeSpace`, `MultiblockProblem.toGraphProblem`, `MultiblockProblem.starLift`,
  `MultiblockProblem.starLift_isFeasible_iff`, `MultiblockProblem.starLift_isOptimal_iff`.
- `main.tex` Proposition 1 (lines 498--511):
  `prop_coupled_subproblem`, `isFullBipartition_iff_card_inter_eq_one`.
- `main.tex` Example 3 and Fig. 3 (lines 426--484):
  `example3MBP`, `card_starNode_example3MBP`, `card_edgeFinset_example3MBP`,
  `example3OddCycle_isCycle`, `example3_not_isBipartite`.
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace

/-! ### Algorithm 1: Star-Expanded Graph Construction -/

section GraphConstruction

variable {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
  [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
  (mbp : MultiblockProblem ι κ X Y)

/-- Vertex type $V = \iota \oplus \{k \in \kappa \mid |S_k| > 2\}$ of Algorithm 1
(Algorithm 1, `main.tex` lines 395--416). -/
abbrev StarNode : Type _ := ι ⊕ { k : κ // 2 < (mbp.S k).card }

/-- Coupling graph $G = (V, E)$ constructed by Algorithm 1 (Algorithm 1):
pairwise constraints $S_k = \{i, j\}$ add edges `{inl i, inl j}`, while constraints $|S_k| > 2$
add star edges `{inl i, inr ⟨k, hk⟩}` for $i \in S_k$. -/
def MultiblockProblem.constructedGraph : SimpleGraph (StarNode mbp) where
  Adj
    | Sum.inl i, Sum.inl j => i ≠ j ∧ ∃ k : κ, (mbp.S k : Set ι) = {i, j}
    | Sum.inl i, Sum.inr c => i ∈ mbp.S c.1
    | Sum.inr c, Sum.inl i => i ∈ mbp.S c.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun {u v} huv ↦ by
    rcases u with i | c <;> rcases v with j | c'
    · exact ⟨huv.1.symm, huv.2.imp fun _ hk ↦ by rwa [Set.pair_comm] at hk⟩
    · exact huv
    · exact huv
    · exact huv⟩
  loopless := ⟨fun u hu ↦ by cases u with | inl _ => exact hu.1 rfl | inr _ => exact hu⟩

theorem MultiblockProblem.constructedGraph_adj_inl_inl (i j : ι) :
    mbp.constructedGraph.Adj (Sum.inl i) (Sum.inl j) ↔
      i ≠ j ∧ ∃ k : κ, (mbp.S k : Set ι) = {i, j} := by rfl

@[simp]
theorem MultiblockProblem.constructedGraph_adj_inl_inr (i : ι)
    (c : { k : κ // 2 < (mbp.S k).card }) :
    mbp.constructedGraph.Adj (Sum.inl i) (Sum.inr c) ↔ i ∈ mbp.S c.1 := by rfl

@[simp]
theorem MultiblockProblem.constructedGraph_adj_inr_inl (c : { k : κ // 2 < (mbp.S k).card })
    (i : ι) : mbp.constructedGraph.Adj (Sum.inr c) (Sum.inl i) ↔ i ∈ mbp.S c.1 := by rfl

@[simp]
theorem MultiblockProblem.constructedGraph_adj_inr_inr
    (c₁ c₂ : { k : κ // 2 < (mbp.S k).card }) :
    ¬ mbp.constructedGraph.Adj (Sum.inr c₁) (Sum.inr c₂) := by intro h; exact h

theorem MultiblockProblem.constructedGraph_adj_inl_inl_finset [DecidableEq ι] (i j : ι) :
    mbp.constructedGraph.Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ ∃ k : κ, mbp.S k = {i, j} := by
  rw [constructedGraph_adj_inl_inl]
  exact and_congr_right fun _ ↦ exists_congr fun k ↦ by rw [← Finset.coe_inj, Finset.coe_pair]

/-- Computable decidability of `mbp.constructedGraph.Adj` over `[DecidableEq ι] [Fintype κ]`. -/
instance instDecidableRelConstructedGraphAdj [DecidableEq ι] [Fintype κ] :
    DecidableRel mbp.constructedGraph.Adj
  | Sum.inl i, Sum.inl j => decidable_of_iff _ (mbp.constructedGraph_adj_inl_inl_finset i j).symm
  | Sum.inl i, Sum.inr c => decidable_of_iff _ (mbp.constructedGraph_adj_inl_inr i c).symm
  | Sum.inr c, Sum.inl i => decidable_of_iff _ (mbp.constructedGraph_adj_inr_inl c i).symm
  | Sum.inr c₁, Sum.inr c₂ => isFalse (mbp.constructedGraph_adj_inr_inr c₁ c₂)

theorem MultiblockProblem.constructedGraph_neighborSet_inr
    (c : { k : κ // 2 < (mbp.S k).card }) :
    mbp.constructedGraph.neighborSet (Sum.inr c) = Sum.inl '' (mbp.S c.1 : Set ι) := by
  ext v; cases v <;> simp [SimpleGraph.mem_neighborSet]

theorem MultiblockProblem.isEmpty_starConstraint_of_card_eq_two
    (hcard : ∀ k, (mbp.S k).card = 2) : IsEmpty { k : κ // 2 < (mbp.S k).card } :=
  ⟨fun ⟨k, hk⟩ ↦ by have := hcard k; omega⟩

/-- Canonical equivalence `StarNode mbp ≃ ι` when every constraint satisfies `|S_k| = 2`. -/
def starNodeEquivOfCardEqTwo (hcard : ∀ k, (mbp.S k).card = 2) : StarNode mbp ≃ ι :=
  @Equiv.sumEmpty ι { k : κ // 2 < (mbp.S k).card }
    (mbp.isEmpty_starConstraint_of_card_eq_two hcard)

/-- When every constraint satisfies `|S_k| > 2`, `constructedGraph` is bipartite between variable
and constraint nodes. -/
theorem MultiblockProblem.constructedGraph_isBipartiteWith_of_two_lt_card
    (hgt : ∀ k, 2 < (mbp.S k).card) :
    mbp.constructedGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨c, ⟨⟩⟩)
  mem_of_adj := by
    intro u v hadj
    rcases u with i | c <;> rcases v with j | c'
    · rcases (constructedGraph_adj_inl_inl mbp i j).mp hadj with ⟨hij, k, hk⟩
      classical
      have hfin : mbp.S k = ({i, j} : Finset ι) := by rwa [← Finset.coe_inj, Finset.coe_pair]
      have : (mbp.S k).card = 2 := by rw [hfin, Finset.card_pair hij]
      exact False.elim (by have := hgt k; omega)
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨c', rfl⟩⟩
    · exact Or.inr ⟨⟨c, rfl⟩, ⟨j, rfl⟩⟩
    · exact False.elim (mbp.constructedGraph_adj_inr_inr c c' hadj)

theorem MultiblockProblem.constructedGraph_isBipartite_of_two_lt_card
    (hgt : ∀ k, 2 < (mbp.S k).card) : mbp.constructedGraph.IsBipartite :=
  (mbp.constructedGraph_isBipartiteWith_of_two_lt_card hgt).isBipartite

theorem MultiblockProblem.constructedGraph_edge_dichotomy (e : mbp.constructedGraph.edgeSet) :
    (∃ i j : ι, i ≠ j ∧ (e : Sym2 (StarNode mbp)) = s(Sum.inl i, Sum.inl j)) ∨
      (∃ (c : { k : κ // 2 < (mbp.S k).card }) (i : ι),
        i ∈ mbp.S c.1 ∧ (e : Sym2 (StarNode mbp)) = s(Sum.inl i, Sum.inr c)) := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    have hadj : mbp.constructedGraph.Adj u v := mbp.constructedGraph.mem_edgeSet.mp hs
    rcases u with i | c <;> rcases v with j | c'
    · exact Or.inl ⟨i, j, ((mbp.constructedGraph_adj_inl_inl i j).mp hadj).1, rfl⟩
    · exact Or.inr ⟨c', i, (mbp.constructedGraph_adj_inl_inr i c').mp hadj, rfl⟩
    · exact Or.inr ⟨c, j, (mbp.constructedGraph_adj_inr_inl c j).mp hadj, Sym2.eq_swap⟩
    · exact False.elim (mbp.constructedGraph_adj_inr_inr c c' hadj)

/-- At most one constraint node `Sum.inr c` can belong to any edge of `mbp.constructedGraph`. -/
theorem MultiblockProblem.existsUnique_inr_of_exists_inr {mbp : MultiblockProblem ι κ X Y}
    {e : mbp.constructedGraph.edgeSet} (h : ∃ c, Sum.inr c ∈ (e : Sym2 (StarNode mbp))) :
    ∃! c, Sum.inr c ∈ (e : Sym2 (StarNode mbp)) := by
  rcases mbp.constructedGraph_edge_dichotomy e with ⟨i, j, _, heq⟩ | ⟨c₀, i, _, heq⟩
  · rcases h with ⟨c, hc⟩; rw [heq, Sym2.mem_iff] at hc
    rcases hc with h | h <;> exact False.elim (Sum.inr_ne_inl h)
  · refine ⟨c₀, by dsimp only; rw [heq, Sym2.mem_iff]; exact Or.inr rfl, fun c hc ↦ ?_⟩
    rw [heq, Sym2.mem_iff] at hc
    exact hc.elim (fun h ↦ False.elim (Sum.inr_ne_inl h)) Sum.inr.inj

end GraphConstruction

/-- Closed-form proximal minimization of $\delta_Y$ at a star constraint node `c` via
`affineSumProj` (`main.tex` line 483). -/
theorem MultiblockProblem.isMinOn_proxObjective_starConstraint {ι κ : Type*}
    {X : ι → Type*} {Y : κ → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    [∀ k, NormedAddCommGroup (Y k)] [∀ k, InnerProductSpace ℝ (Y k)]
    (mbp : MultiblockProblem ι κ X Y) (c : { k : κ // 2 < (mbp.S k).card })
    {γ : ℝ} (hγ : 0 < γ) (y : PiLp 2 (fun _ : mbp.S c.1 ↦ Y c.1)) :
    IsMinOn
      (proxObjective (VariationalAnalysis.charIndicator (affineSumSet (mbp.S c.1) (mbp.b c.1))) γ
        y)
      Set.univ (affineSumProj (mbp.b c.1) y) := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_trans zero_lt_two c.2)
  have : Nonempty (mbp.S c.1) := ⟨⟨i, hi⟩⟩
  exact isMinOn_proxObjective_affineSumProj (mbp.b c.1) hγ y

/-! ### Algebraic Star-Expansion Reformulation and Equivalence -/

section StarReformulation

universe u v w

variable {ι : Type u} {κ : Type v}
  {X : ι → Type (max u v w)} {Y : κ → Type (max u v w)}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
  [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
  (mbp : MultiblockProblem ι κ X Y)

/-- Nodal variable family on `StarNode mbp`: `X i` at `Sum.inl i` and `mbp.S c.1 → Y c.1` at
`Sum.inr c` (Eq. (8), `main.tex` lines 476--481). -/
abbrev StarVar : StarNode mbp → Type (max u v w)
  | Sum.inl i => X i
  | Sum.inr c => mbp.S c.1 → Y c.1

/-- Additive group structure on `StarVar mbp v`. -/
instance instAddCommGroupStarVar (v : StarNode mbp) : AddCommGroup (StarVar mbp v) :=
  match v with
  | Sum.inl i => inferInstanceAs (AddCommGroup (X i))
  | Sum.inr c => inferInstanceAs (AddCommGroup (mbp.S c.1 → Y c.1))

/-- Real vector space structure on `StarVar mbp v`. -/
instance instModuleStarVar (v : StarNode mbp) : Module ℝ (StarVar mbp v) :=
  match v with
  | Sum.inl i => inferInstanceAs (Module ℝ (X i))
  | Sum.inr c => inferInstanceAs (Module ℝ (mbp.S c.1 → Y c.1))

/-- Affine sum set $Y_k = \{y : S_k \to Y_k \mid \sum_{i \in S_k} y_i = b^k\}$ at node `c`. -/
def MultiblockProblem.starSumSet (c : { k : κ // 2 < (mbp.S k).card }) :
    Set (mbp.S c.1 → Y c.1) := { y | ∑ u : mbp.S c.1, y u = mbp.b c.1 }

@[simp]
theorem MultiblockProblem.mem_starSumSet_iff (c : { k : κ // 2 < (mbp.S k).card })
    (y : mbp.S c.1 → Y c.1) : y ∈ mbp.starSumSet c ↔ ∑ u : mbp.S c.1, y u = mbp.b c.1 := by rfl

/-- Orientation-free edge codomain family `StarEdgeSpace mbp` for
Eq. (9): reduces to `∀ k : { k // S_k = {i, j} }, Y_k` on pairwise
edges and `Y_k` on star edges. -/
abbrev StarEdgeSpace (e : mbp.constructedGraph.edgeSet) : Type (max u v w) :=
  (∀ k : { k : κ // (mbp.S k : Set ι) = { x | Sum.inl x ∈ (e : Sym2 (StarNode mbp)) } },
    Y k.1) ×
  (∀ c : { c : { k : κ // 2 < (mbp.S k).card } //
    Sum.inr c ∈ (e : Sym2 (StarNode mbp)) }, Y c.1.1)

private theorem isEmpty_pairwiseIndex_of_starEdge (c : { k : κ // 2 < (mbp.S k).card })
    (i : ι) : IsEmpty { k : κ //
      (mbp.S k : Set ι) = { x | (Sum.inl x : StarNode mbp) ∈ s(Sum.inl i, Sum.inr c) } } := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_⟩; classical
  have hsingle : { x : ι | (Sum.inl x : StarNode mbp) ∈ s(Sum.inl i, Sum.inr c) } = {i} := by
    ext x; simp [Sym2.mem_iff]
  have hfin : mbp.S k = ({i} : Finset ι) := by
    rw [← Finset.coe_inj, Finset.coe_singleton, hk, hsingle]
  have : (mbp.S k).card = 1 := by rw [hfin, Finset.card_singleton]
  have := mbp.card_S_ge_two k; omega

private noncomputable def starInrSumProj {c₁ c₂ : { k : κ // 2 < (mbp.S k).card }}
    (hc : c₁ = c₂) (s : Sym2 (StarNode mbp)) : (mbp.S c₁.1 → Y c₁.1) →ₗ[ℝ] Y c₂.1 := by
  subst hc; classical
  exact ∑ u : mbp.S c₁.1,
    if Sum.inl u.1 ∈ s then -LinearMap.proj (R := ℝ) (φ := fun _ : mbp.S c₁.1 ↦ Y c₁.1) u else 0

private theorem starInrSumProj_apply_refl (c : { k : κ // 2 < (mbp.S k).card }) {i : ι}
    (hi : i ∈ mbp.S c.1) (y : mbp.S c.1 → Y c.1) :
    starInrSumProj mbp (rfl : c = c) s(Sum.inl i, Sum.inr c) y = -y ⟨i, hi⟩ := by
  classical
  unfold starInrSumProj; rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
  · simp [Sym2.mem_iff.mpr (Or.inl rfl : Sum.inl i = Sum.inl i ∨ Sum.inl i = Sum.inr c)]
  · intro u _ hu
    have hnot : (Sum.inl u.1 : StarNode mbp) ∉ s(Sum.inl i, Sum.inr c) := by
      rw [Sym2.mem_iff]; exact fun h ↦ h.elim (hu ∘ Subtype.ext ∘ Sum.inl.inj) Sum.inl_ne_inr
    simp [hnot]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))

/-- Graph-based pairwise reformulation Eq. (9) (`main.tex` lines
487--493) obtained from `mbp` by Algorithm 1 and star substitution Eq. (8). -/
noncomputable def MultiblockProblem.toGraphProblem :
    GraphProblem (StarNode mbp) mbp.constructedGraph (StarVar mbp) (StarEdgeSpace mbp) where
  f | Sum.inl i => mbp.f i | Sum.inr _ => 0
  g | Sum.inl i => mbp.g i | Sum.inr c => VariationalAnalysis.charIndicator (mbp.starSumSet c)
  Q e
    | Sum.inl i => by
      classical exact if Sum.inl i ∈ (e : Sym2 (StarNode mbp)) then
        (LinearMap.pi fun k ↦ mbp.A k.1 i).prod (LinearMap.pi fun c ↦ mbp.A c.1.1 i) else 0
    | Sum.inr c₀ => by
      classical exact (0 : (mbp.S c₀.1 → Y c₀.1) →ₗ[ℝ] _).prod (LinearMap.pi fun c ↦
        if hc : c₀ = c.1 then starInrSumProj mbp hc (e : Sym2 (StarNode mbp)) else 0)
  b _ := (fun k ↦ mbp.b k.1, 0)

@[simp]
theorem MultiblockProblem.toGraphProblem_f_inl (i : ι) (xi : X i) :
    mbp.toGraphProblem.f (Sum.inl i) xi = mbp.f i xi := by rfl

@[simp]
theorem MultiblockProblem.toGraphProblem_f_inr (c : { k : κ // 2 < (mbp.S k).card })
    (y : mbp.S c.1 → Y c.1) : mbp.toGraphProblem.f (Sum.inr c) y = 0 := by rfl

@[simp]
theorem MultiblockProblem.toGraphProblem_g_inl (i : ι) (xi : X i) :
    mbp.toGraphProblem.g (Sum.inl i) xi = mbp.g i xi := by rfl

@[simp]
theorem MultiblockProblem.toGraphProblem_g_inr (c : { k : κ // 2 < (mbp.S k).card })
    (y : mbp.S c.1 → Y c.1) :
    mbp.toGraphProblem.g (Sum.inr c) y =
      VariationalAnalysis.charIndicator (mbp.starSumSet c) y := by rfl

private theorem pairwiseEdge_eq_iff {i j : ι}
    (hadj : mbp.constructedGraph.Adj (Sum.inl i) (Sum.inl j)) (z : ∀ v, StarVar mbp v) :
    (let e : mbp.constructedGraph.edgeSet :=
        ⟨s(Sum.inl i, Sum.inl j), mbp.constructedGraph.mem_edgeSet.mpr hadj⟩;
      mbp.toGraphProblem.Q e (Sum.inl i) (z (Sum.inl i)) +
        mbp.toGraphProblem.Q e (Sum.inl j) (z (Sum.inl j)) = mbp.toGraphProblem.b e) ↔
      ∀ k : κ, (mbp.S k : Set ι) = {i, j} →
        mbp.A k i (z (Sum.inl i)) + mbp.A k j (z (Sum.inl j)) = mbp.b k := by
  classical
  let e : mbp.constructedGraph.edgeSet :=
    ⟨s(Sum.inl i, Sum.inl j), mbp.constructedGraph.mem_edgeSet.mpr hadj⟩
  have hset : { x : ι | Sum.inl x ∈ (e : Sym2 (StarNode mbp)) } = ({i, j} : Set ι) := by
    ext x; change Sum.inl x ∈ s(Sum.inl i, Sum.inl j) ↔ x ∈ ({i, j} : Set ι); simp [Sym2.mem_iff]
  have : IsEmpty { c : { k : κ // 2 < (mbp.S k).card } //
      Sum.inr c ∈ (e : Sym2 (StarNode mbp)) } :=
    ⟨fun ⟨c, hc⟩ ↦ by change Sum.inr c ∈ s(Sum.inl i, Sum.inl j) at hc; simp [Sym2.mem_iff] at hc⟩
  dsimp only [MultiblockProblem.toGraphProblem]
  simp only [Sym2.mem_mk_left, Sym2.mem_mk_right, ↓reduceIte,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, LinearMap.prod_apply, Function.prod]
  exact ⟨fun ⟨hfst, _⟩ k hk ↦ congrFun hfst ⟨k, hk.trans hset.symm⟩,
    fun hall ↦ ⟨funext fun ⟨k, hk⟩ ↦ hall k (hk.trans hset), Subsingleton.elim _ _⟩⟩

private theorem starEdge_eq_iff (c : { k : κ // 2 < (mbp.S k).card }) {i : ι}
    (hi : i ∈ mbp.S c.1) (z : ∀ v, StarVar mbp v) :
    (let e : mbp.constructedGraph.edgeSet :=
        ⟨s(Sum.inl i, Sum.inr c),
          mbp.constructedGraph.mem_edgeSet.mpr ((mbp.constructedGraph_adj_inl_inr i c).mpr hi)⟩;
      mbp.toGraphProblem.Q e (Sum.inl i) (z (Sum.inl i)) +
        mbp.toGraphProblem.Q e (Sum.inr c) (z (Sum.inr c)) = mbp.toGraphProblem.b e) ↔
      mbp.A c.1 i (z (Sum.inl i)) - z (Sum.inr c) ⟨i, hi⟩ = 0 := by
  classical
  have hc_mem : (Sum.inr c : StarNode mbp) ∈ s(Sum.inl i, Sum.inr c) := Sym2.mem_mk_right _ _
  have := isEmpty_pairwiseIndex_of_starEdge mbp c i
  dsimp only [MultiblockProblem.toGraphProblem]
  simp only [Sym2.mem_mk_left, ↓reduceIte, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    LinearMap.prod_apply, Function.prod, LinearMap.zero_apply]
  constructor
  · rintro ⟨_, hsnd⟩
    have hval := congrFun hsnd ⟨c, hc_mem⟩
    dsimp only [LinearMap.pi_apply, Pi.add_apply, Pi.zero_apply] at hval
    simp only [↓reduceDIte] at hval
    rwa [starInrSumProj_apply_refl mbp c hi, ← sub_eq_add_neg] at hval
  · intro h0; refine ⟨Subsingleton.elim _ _, funext fun ⟨c', hc'⟩ ↦ ?_⟩
    have hc_eq : c' = c := by
      change Sum.inr c' ∈ s(Sum.inl i, Sum.inr c) at hc'; rw [Sym2.mem_iff] at hc'
      exact hc'.elim (fun h ↦ False.elim (Sum.inr_ne_inl h)) Sum.inr.inj
    subst hc_eq
    dsimp only [LinearMap.pi_apply, Pi.add_apply, Pi.zero_apply]
    simp only [↓reduceDIte]
    rwa [starInrSumProj_apply_refl mbp c' hi, ← sub_eq_add_neg]

/-- Characterization of edge feasibility in `mbp.toGraphProblem`: pairwise constraints hold on
variable-variable edges, and $y_{k, i} = A^k_i(x_i)$ holds on every star edge. -/
theorem MultiblockProblem.toGraphProblem_isEdgeFeasible_iff (z : ∀ v, StarVar mbp v) :
    mbp.toGraphProblem.IsEdgeFeasible z ↔
      (∀ (k : κ) (i j : ι), i ≠ j → (mbp.S k : Set ι) = {i, j} →
        mbp.A k i (z (Sum.inl i)) + mbp.A k j (z (Sum.inl j)) = mbp.b k) ∧
      (∀ (c : { k : κ // 2 < (mbp.S k).card }) (u : mbp.S c.1),
        z (Sum.inr c) u = mbp.A c.1 u.1 (z (Sum.inl u.1))) := by
  constructor
  · intro hEdge; rw [GraphProblem.isEdgeFeasible_def] at hEdge
    refine ⟨fun k i j hij hk ↦ ?_, fun c ⟨i, hi⟩ ↦ ?_⟩
    · have hadj : mbp.constructedGraph.Adj (Sum.inl i) (Sum.inl j) := ⟨hij, k, hk⟩
      exact (pairwiseEdge_eq_iff mbp hadj z).mp
        (hEdge ⟨s(Sum.inl i, Sum.inl j), mbp.constructedGraph.mem_edgeSet.mpr hadj⟩
          (Sum.inl i) (Sum.inl j) rfl) k hk
    · have hadj : mbp.constructedGraph.Adj (Sum.inl i) (Sum.inr c) := hi
      exact (sub_eq_zero.mp ((starEdge_eq_iff mbp c hi z).mp
        (hEdge ⟨s(Sum.inl i, Sum.inr c), mbp.constructedGraph.mem_edgeSet.mpr hadj⟩
          (Sum.inl i) (Sum.inr c) rfl))).symm
  · rintro ⟨hpair, hstar⟩
    refine mbp.toGraphProblem.isEdgeFeasible_of_adj z fun u v hadj ↦ ?_
    rcases u with i | c <;> rcases v with j | c'
    · exact (pairwiseEdge_eq_iff mbp hadj z).mpr
        fun k hk ↦ hpair k i j ((mbp.constructedGraph_adj_inl_inl i j).mp hadj).1 hk
    · have hi := (mbp.constructedGraph_adj_inl_inr i c').mp hadj
      exact (starEdge_eq_iff mbp c' hi z).mpr (by rw [hstar c' ⟨i, hi⟩, sub_self])
    · have hj := (mbp.constructedGraph_adj_inr_inl c j).mp hadj
      have hswap : (⟨s(Sum.inr c, Sum.inl j), mbp.constructedGraph.mem_edgeSet.mpr hadj⟩ :
          mbp.constructedGraph.edgeSet) =
          ⟨s(Sum.inl j, Sum.inr c), mbp.constructedGraph.mem_edgeSet.mpr hj⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hswap, add_comm]
      exact (starEdge_eq_iff mbp c hj z).mpr (by rw [hstar c ⟨j, hj⟩, sub_self])
    · exact False.elim (mbp.constructedGraph_adj_inr_inr c c' hadj)

/-- Forward lift from primal blocks $x$ to `StarVar mbp`, setting $y_{k, i} = A^k_i(x_i)$. -/
def MultiblockProblem.starLift (x : ∀ i, X i) : ∀ v, StarVar mbp v
  | Sum.inl i => x i
  | Sum.inr c => fun u ↦ mbp.A c.1 u.1 (x u.1)

@[simp]
theorem MultiblockProblem.starLift_inl (x : ∀ i, X i) (i : ι) :
    mbp.starLift x (Sum.inl i) = x i := by rfl

@[simp]
theorem MultiblockProblem.starLift_inr (x : ∀ i, X i) (c : { k : κ // 2 < (mbp.S k).card })
    (u : mbp.S c.1) : mbp.starLift x (Sum.inr c) u = mbp.A c.1 u.1 (x u.1) := by rfl

theorem MultiblockProblem.toGraphProblem_inr_eq_of_isEdgeFeasible
    {mbp : MultiblockProblem ι κ X Y} {z : ∀ v, StarVar mbp v}
    (hz : mbp.toGraphProblem.IsEdgeFeasible z)
    (c : { k : κ // 2 < (mbp.S k).card }) (u : mbp.S c.1) :
    z (Sum.inr c) u = mbp.A c.1 u.1 (z (Sum.inl u.1)) :=
  ((mbp.toGraphProblem_isEdgeFeasible_iff z).mp hz).2 c u

/-- Every edge-feasible configuration `z` equals `mbp.starLift (fun i ↦ z (Sum.inl i))`. -/
theorem MultiblockProblem.eq_starLift_of_isEdgeFeasible {mbp : MultiblockProblem ι κ X Y}
    {z : ∀ v, StarVar mbp v} (hz : mbp.toGraphProblem.IsEdgeFeasible z) :
    z = mbp.starLift (fun i ↦ z (Sum.inl i)) := by
  funext v; cases v with
  | inl _ => rfl
  | inr c => funext u; exact mbp.toGraphProblem_inr_eq_of_isEdgeFeasible hz c u

theorem MultiblockProblem.isConstraintFeasible_iff_starLift (x : ∀ i, X i) :
    mbp.IsConstraintFeasible x ↔
      mbp.toGraphProblem.IsEdgeFeasible (mbp.starLift x) ∧
        ∀ c : { k : κ // 2 < (mbp.S k).card }, mbp.starLift x (Sum.inr c) ∈ mbp.starSumSet c := by
  classical
  rw [isConstraintFeasible_iff, toGraphProblem_isEdgeFeasible_iff]
  constructor
  · intro hfeas; refine ⟨⟨fun k i j hij hk ↦ ?_, fun _ _ ↦ rfl⟩, fun c ↦ ?_⟩
    · have hfin : mbp.S k = ({i, j} : Finset ι) := by rwa [← Finset.coe_inj, Finset.coe_pair]
      have hsum := hfeas k; rwa [hfin, Finset.sum_pair hij] at hsum
    · rw [mem_starSumSet_iff]; simp only [starLift_inr, Finset.univ_eq_attach]
      rw [Finset.sum_attach (mbp.S c.1) (fun i ↦ mbp.A c.1 i (x i))]; exact hfeas c.1
  · rintro ⟨⟨hpair, _⟩, hsum⟩ k
    rcases eq_or_lt_of_le (mbp.card_S_ge_two k) with hc2 | hgt
    · obtain ⟨i, j, hij, hfin⟩ := Finset.card_eq_two.mp hc2.symm
      rw [hfin, Finset.sum_pair hij]; exact hpair k i j hij (by rw [hfin, Finset.coe_pair])
    · have hc := hsum ⟨k, hgt⟩; rw [mem_starSumSet_iff] at hc
      simp only [starLift_inr, Finset.univ_eq_attach] at hc
      rwa [Finset.sum_attach (mbp.S k) (fun i ↦ mbp.A k i (x i))] at hc

/-- Exact primal feasibility equivalence for `mbp.starLift x`. -/
theorem MultiblockProblem.starLift_isFeasible_iff (x : ∀ i, X i) :
    mbp.toGraphProblem.IsFeasible (mbp.starLift x) ↔ mbp.IsFeasible x := by
  rw [GraphProblem.isFeasible_iff, MultiblockProblem.isFeasible_iff,
    mbp.isConstraintFeasible_iff_starLift]
  refine ⟨fun ⟨hEdge, hdom⟩ ↦ ⟨⟨hEdge, fun c ↦ ?_⟩, fun i ↦ ?_⟩,
    fun ⟨⟨hEdge, hstar⟩, hdom⟩ ↦ ⟨hEdge, fun v ↦ ?_⟩⟩
  · have hc := hdom (Sum.inr c)
    rwa [toGraphProblem_g_inr, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hc
  · simpa [toGraphProblem_g_inl] using hdom (Sum.inl i)
  · cases v with
    | inl i => simpa [toGraphProblem_g_inl] using hdom i
    | inr c =>
      rw [toGraphProblem_g_inr, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]
      exact hstar c

/-- Projection equivalence: `x` is feasible for `mbp` iff it extends to a feasible `z` of
`mbp.toGraphProblem`. -/
theorem MultiblockProblem.exists_toGraphProblem_isFeasible_iff (x : ∀ i, X i) :
    (∃ z : ∀ v, StarVar mbp v, (∀ i, z (Sum.inl i) = x i) ∧ mbp.toGraphProblem.IsFeasible z) ↔
      mbp.IsFeasible x := by
  refine ⟨fun ⟨z, hzx, hz⟩ ↦ ?_,
    fun hx ↦ ⟨mbp.starLift x, fun _ ↦ rfl, (mbp.starLift_isFeasible_iff x).mpr hx⟩⟩
  have heq : z = mbp.starLift x :=
    (mbp.eq_starLift_of_isEdgeFeasible ((mbp.toGraphProblem.isFeasible_iff z).mp hz).1).trans
      (congrArg mbp.starLift (funext hzx))
  exact (mbp.starLift_isFeasible_iff x).mp (heq ▸ hz)

theorem MultiblockProblem.toGraphProblem_objective_eq_add_indicator [Fintype ι] [Fintype κ]
    (z : ∀ v, StarVar mbp v) :
    mbp.toGraphProblem.objective z = mbp.objective (fun i ↦ z (Sum.inl i)) +
      ∑ c : { k : κ // 2 < (mbp.S k).card },
        VariationalAnalysis.charIndicator (mbp.starSumSet c) (z (Sum.inr c)) := by
  rw [GraphProblem.objective_def, Fintype.sum_sum_type, MultiblockProblem.objective_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Objective preservation when all star affine sum equations hold. -/
theorem MultiblockProblem.toGraphProblem_objective_eq [Fintype ι] [Fintype κ]
    (z : ∀ v, StarVar mbp v)
    (hsum : ∀ c : { k : κ // 2 < (mbp.S k).card }, ∑ u : mbp.S c.1, z (Sum.inr c) u = mbp.b c.1) :
    mbp.toGraphProblem.objective z = mbp.objective (fun i ↦ z (Sum.inl i)) := by
  rw [mbp.toGraphProblem_objective_eq_add_indicator,
    Finset.sum_eq_zero fun c _ ↦ VariationalAnalysis.charIndicator_of_mem (hsum c), add_zero]

private theorem sum_ne_bot_of_forall_ne_bot {α : Type*} {s : Finset α} {f : α → EReal}
    (hf : ∀ a ∈ s, f a ≠ ⊥) : ∑ a ∈ s, f a ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)⟩

/-- Global optimality equivalence between `mbp` and `mbp.toGraphProblem` for feasible `x` when
`mbp.g` never takes `⊥`. -/
theorem MultiblockProblem.starLift_isOptimal_iff [Fintype ι] [Fintype κ] {x : ∀ i, X i}
    (hx : mbp.IsFeasible x) (hg_ne_bot : ∀ i (xi : X i), mbp.g i xi ≠ ⊥) :
    mbp.IsOptimal x ↔ mbp.toGraphProblem.IsOptimal (mbp.starLift x) := by
  have hxc : mbp.IsConstraintFeasible x := ((mbp.isFeasible_iff x).mp hx).1
  have hx_star := (mbp.isConstraintFeasible_iff_starLift x).mp hxc
  have hobj_x := mbp.toGraphProblem_objective_eq (mbp.starLift x) hx_star.2
  rw [MultiblockProblem.isOptimal_iff, GraphProblem.isOptimal_iff]
  constructor
  · rintro ⟨_, hmin⟩; refine ⟨hx_star.1, fun z' hz' ↦ ?_⟩; rw [hobj_x]
    let x' : ∀ i, X i := fun i ↦ z' (Sum.inl i)
    have hz'_eq : z' = mbp.starLift x' := mbp.eq_starLift_of_isEdgeFeasible hz'
    by_cases hsum : ∀ c : { k : κ // 2 < (mbp.S k).card }, z' (Sum.inr c) ∈ mbp.starSumSet c
    · rw [mbp.toGraphProblem_objective_eq z' hsum]
      exact hmin x' ((mbp.isConstraintFeasible_iff_starLift x').mpr
        ⟨hz'_eq ▸ hz', fun c ↦ hz'_eq ▸ hsum c⟩)
    · push Not at hsum; rcases hsum with ⟨c₀, hc₀⟩
      rw [mbp.toGraphProblem_objective_eq_add_indicator]
      have hind_top : (∑ c : { k : κ // 2 < (mbp.S k).card },
          VariationalAnalysis.charIndicator (mbp.starSumSet c) (z' (Sum.inr c))) = ⊤ :=
        top_le_iff.mp ((VariationalAnalysis.charIndicator_of_notMem hc₀).symm.trans_le
          (Finset.single_le_sum
            (f := fun c ↦ VariationalAnalysis.charIndicator (mbp.starSumSet c) (z' (Sum.inr c)))
            (fun _ _ ↦ VariationalAnalysis.charIndicator_nonneg _ _) (Finset.mem_univ c₀)))
      have hobj_ne_bot : mbp.objective x' ≠ ⊥ := by
        rw [MultiblockProblem.objective_def]
        exact sum_ne_bot_of_forall_ne_bot fun i _ ↦
          EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg_ne_bot i (x' i)⟩
      rw [hind_top, EReal.add_top_of_ne_bot hobj_ne_bot]; exact le_top
  · rintro ⟨_, hmin⟩; refine ⟨hxc, fun x' hx' ↦ ?_⟩
    have hx'_star := (mbp.isConstraintFeasible_iff_starLift x').mp hx'
    have hle := hmin (mbp.starLift x') hx'_star.1
    rwa [hobj_x, mbp.toGraphProblem_objective_eq (mbp.starLift x') hx'_star.2] at hle

/-- Any feasible globally optimal solution `z` of `mbp.toGraphProblem` projects to a globally
optimal solution `fun i ↦ z (Sum.inl i)` of `mbp`. -/
theorem MultiblockProblem.isOptimal_of_toGraphProblem_isOptimal [Fintype ι] [Fintype κ]
    {mbp : MultiblockProblem ι κ X Y} {z : ∀ v, StarVar mbp v}
    (hz_feas : mbp.toGraphProblem.IsFeasible z) (hz_opt : mbp.toGraphProblem.IsOptimal z) :
    mbp.IsOptimal (fun i ↦ z (Sum.inl i)) := by
  let x : ∀ i, X i := fun i ↦ z (Sum.inl i)
  have hz_eq : z = mbp.starLift x :=
    mbp.eq_starLift_of_isEdgeFeasible ((mbp.toGraphProblem.isFeasible_iff z).mp hz_feas).1
  have hxc : mbp.IsConstraintFeasible x :=
    ((mbp.isFeasible_iff x).mp ((mbp.starLift_isFeasible_iff x).mp (hz_eq ▸ hz_feas))).1
  have hx_star := (mbp.isConstraintFeasible_iff_starLift x).mp hxc
  rw [MultiblockProblem.isOptimal_iff]
  refine ⟨hxc, fun x' hx' ↦ ?_⟩
  have hx'_star := (mbp.isConstraintFeasible_iff_starLift x').mp hx'
  have hle := ((GraphProblem.isOptimal_iff _ _).mp (hz_eq ▸ hz_opt)).2 (mbp.starLift x') hx'_star.1
  rwa [mbp.toGraphProblem_objective_eq (mbp.starLift x) hx_star.2,
    mbp.toGraphProblem_objective_eq (mbp.starLift x') hx'_star.2] at hle

end StarReformulation

/-! ### Proposition 1: Bipartiteness Characterization of Two-Block Decoupling -/

section BipartitenessCriterion

/-- **Proposition 1** (Proposition 1, `main.tex` lines 498--511): a disjoint
exhaustive partition $V = \mathrm{L} \sqcup \mathrm{R}$ decoupling every edge exists if and only if
$G$ is bipartite. -/
theorem prop_coupled_subproblem {V : Type*} (G : SimpleGraph V) :
    (∃ L R : Set V, G.IsFullBipartition L R) ↔ G.IsBipartite :=
  ⟨fun ⟨_, _, h⟩ ↦ h.isBipartite, SimpleGraph.IsBipartite.exists_isFullBipartition⟩

private theorem filter_pair_eq_left {V : Type*} [DecidableEq V] {u v : V} {S : Set V}
    [DecidablePred (· ∈ S)] (hu : u ∈ S) (hv : v ∉ S) :
    ({u, v} : Finset V).filter (· ∈ S) = {u} := by
  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hx⟩ ↦ h.elim id fun hxv ↦ False.elim (hv (hxv ▸ hx)),
    fun hxu ↦ ⟨Or.inl hxu, hxu ▸ hu⟩⟩

/-- Edge-cardinality formulation of `SimpleGraph.IsFullBipartition` (`main.tex` lines 501--503):
every edge contains one endpoint in $\mathrm{L}$ and one endpoint in $\mathrm{R}$. -/
theorem isFullBipartition_iff_card_inter_eq_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] :
    G.IsFullBipartition L R ↔
      Disjoint L R ∧ L ∪ R = Set.univ ∧
        ∀ e : G.edgeSet,
          ((e : Sym2 V).toFinset.filter (· ∈ L)).card = 1 ∧
            ((e : Sym2 V).toFinset.filter (· ∈ R)).card = 1 := by
  have hpart : G.IsFullBipartition L R ↔ Disjoint L R ∧ L ∪ R = Set.univ ∧
      ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L) := by
    rw [SimpleGraph.isFullBipartition_def]
    exact ⟨fun ⟨hb, hu⟩ ↦ ⟨hb.disjoint, hu, hb.mem_of_adj⟩,
      fun ⟨hd, hu, hadj⟩ ↦ ⟨⟨hd, hadj⟩, hu⟩⟩
  rw [hpart]
  refine and_congr_right fun hdisj ↦ and_congr_right fun huniv ↦ ⟨fun hadj ⟨s, hs⟩ ↦ ?_, ?_⟩
  · induction s using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp hs
      change (s(u, v).toFinset.filter (· ∈ L)).card = 1 ∧
        (s(u, v).toFinset.filter (· ∈ R)).card = 1
      rw [Sym2.toFinset_mk_eq]
      rcases hadj huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
      · rw [filter_pair_eq_left huL (Set.disjoint_right.mp hdisj hvR),
          Finset.pair_comm u v, filter_pair_eq_left hvR (Set.disjoint_left.mp hdisj huL),
          Finset.card_singleton]; exact ⟨rfl, rfl⟩
      · rw [Finset.pair_comm u v, filter_pair_eq_left hvL (Set.disjoint_right.mp hdisj huR),
          Finset.pair_comm v u, filter_pair_eq_left huR (Set.disjoint_left.mp hdisj hvL),
          Finset.card_singleton]; exact ⟨rfl, rfl⟩
  · intro hcard u v huv
    have hc := (hcard ⟨s(u, v), G.mem_edgeSet.mpr huv⟩).1
    change (s(u, v).toFinset.filter (· ∈ L)).card = 1 at hc; rw [Sym2.toFinset_mk_eq] at hc
    have memR : ∀ w : V, w ∉ L → w ∈ R := fun w hw ↦ (huniv.symm ▸ Set.mem_univ w).resolve_left hw
    by_cases huL : u ∈ L <;> by_cases hvL : v ∈ L
    · have hboth : ({u, v} : Finset V).filter (· ∈ L) = {u, v} :=
        Finset.filter_eq_self.mpr fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ huL) fun h ↦ (Finset.mem_singleton.mp h) ▸ hvL
      rw [hboth, Finset.card_pair huv.ne] at hc; omega
    · exact Or.inl ⟨huL, memR v hvL⟩
    · exact Or.inr ⟨memR u huL, hvL⟩
    · have hemp : ({u, v} : Finset V).filter (· ∈ L) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ huL) fun h ↦ (Finset.mem_singleton.mp h) ▸ hvL
      rw [hemp, Finset.card_empty] at hc; omega

end BipartitenessCriterion

/-! ### Example 3: Concrete 3-Block Non-Bipartite Star Expansion -/

section Example3

variable {X Y : Fin 3 → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
  [∀ k, AddCommGroup (Y k)] [∀ k, Module ℝ (Y k)]
  (f : ∀ i, X i → ℝ)
  (A₁ : X 0 →ₗ[ℝ] Y 0) (A₂ : X 1 →ₗ[ℝ] Y 0) (A₃ : X 2 →ₗ[ℝ] Y 0)
  (B₁ : X 0 →ₗ[ℝ] Y 1) (B₂ : X 1 →ₗ[ℝ] Y 1)
  (C₂ : X 1 →ₗ[ℝ] Y 2) (C₃ : X 2 →ₗ[ℝ] Y 2)
  (a : Y 0) (b : Y 1) (c : Y 2)

/-- Constraint support family of Example 3 (Example 3, `main.tex` lines 426--453). -/
def example3Support : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1, 2}
  | 1 => {0, 1}
  | 2 => {1, 2}

/-- Concrete `MultiblockProblem` for Example 3 (Example 3, `main.tex` lines 426--453)
with equations $A_1 x_1 + A_2 x_2 + A_3 x_3 = a$, $B_1 x_1 + B_2 x_2 = b$,
$C_2 x_2 + C_3 x_3 = c$. -/
noncomputable def example3MBP : MultiblockProblem (Fin 3) (Fin 3) X Y where
  f := f
  g := fun _ _ ↦ 0
  S := example3Support
  card_S_ge_two := by intro k; fin_cases k <;> decide
  A | 0, 0 => A₁ | 0, 1 => A₂ | 0, 2 => A₃
    | 1, 0 => B₁ | 1, 1 => B₂ | 1, 2 => 0
    | 2, 0 => 0  | 2, 1 => C₂ | 2, 2 => C₃
  b | 0 => a | 1 => b | 2 => c

@[simp]
theorem example3MBP_S : (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).S = example3Support := by rfl

/-- The unique auxiliary constraint node $C_1$ (`k = 0`, `|S_0| = 3 > 2`) of Example 3. -/
def example3ConstraintNode :
    { k : Fin 3 // 2 < ((example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).S k).card } :=
  ⟨0, by rw [example3MBP_S]; decide⟩

@[simp]
theorem example3ConstraintNode_val :
    (example3ConstraintNode f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).1 = 0 := by rfl

/-- Example 3's constructed graph has 4 vertices (`x₁, x₂, x₃, C₁`, Fig. 3). -/
theorem card_starNode_example3MBP :
    Fintype.card (StarNode (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c)) = 4 := by
  have hc : Fintype.card { k : Fin 3 //
      2 < ((example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).S k).card } = 1 := by
    simp only [example3MBP_S]; decide
  rw [Fintype.card_sum, Fintype.card_fin, hc]

/-- Adjacency relations of the 5 edges of Fig. 3 (`main.tex` lines 467--471). -/
theorem example3_adjacencies :
    let mbp := example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
    let c₁ := example3ConstraintNode f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
    mbp.constructedGraph.Adj (Sum.inl 0) (Sum.inl 1) ∧
      mbp.constructedGraph.Adj (Sum.inl 1) (Sum.inl 2) ∧
      mbp.constructedGraph.Adj (Sum.inl 0) (Sum.inr c₁) ∧
      mbp.constructedGraph.Adj (Sum.inl 1) (Sum.inr c₁) ∧
      mbp.constructedGraph.Adj (Sum.inl 2) (Sum.inr c₁) ∧
      ¬ mbp.constructedGraph.Adj (Sum.inl 0) (Sum.inl 2) := by
  have hmem : ∀ i : Fin 3,
      (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).constructedGraph.Adj
        (Sum.inl i) (Sum.inr (example3ConstraintNode f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c)) := fun i ↦ by
    simp only [MultiblockProblem.constructedGraph_adj_inl_inr, example3ConstraintNode_val,
      example3MBP_S]; fin_cases i <;> decide
  refine ⟨?_, ?_, hmem 0, hmem 1, hmem 2, ?_⟩
  · rw [MultiblockProblem.constructedGraph_adj_inl_inl_finset, example3MBP_S]
    exact ⟨by decide, 1, by decide⟩
  · rw [MultiblockProblem.constructedGraph_adj_inl_inl_finset, example3MBP_S]
    exact ⟨by decide, 2, by decide⟩
  · rw [MultiblockProblem.constructedGraph_adj_inl_inl_finset, example3MBP_S]
    rintro ⟨_, k, hk⟩; fin_cases k <;> revert hk <;> decide

/-- Example 3's constructed graph has 5 edges (Fig. 3). -/
theorem card_edgeFinset_example3MBP :
    (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).constructedGraph.edgeFinset.card = 5 := by
  let mbp := example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
  let c₁ := example3ConstraintNode f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
  have hc_uniq : ∀ d : { k : Fin 3 // 2 < (mbp.S k).card }, d = c₁ := by
    rintro ⟨k, hk⟩; rw [example3MBP_S] at hk; fin_cases k
    · rfl
    · exact False.elim ((by decide : ¬ 2 < (example3Support 1).card) hk)
    · exact False.elim ((by decide : ¬ 2 < (example3Support 2).card) hk)
  have hadj := example3_adjacencies f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
  have hmem : ∀ i : Fin 3, i ∈ mbp.S c₁.1 := fun i ↦ by
    rw [example3ConstraintNode_val, example3MBP_S]; fin_cases i <;> decide
  have hedge : mbp.constructedGraph.edgeFinset =
      {s(Sum.inl 0, Sum.inl 1), s(Sum.inl 1, Sum.inl 2),
        s(Sum.inl 0, Sum.inr c₁), s(Sum.inl 1, Sum.inr c₁), s(Sum.inl 2, Sum.inr c₁)} := by
    ext s; induction s using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rcases u with i | d <;> rcases v with j | d'
      · fin_cases i <;> fin_cases j
        · simp
        · simpa [mbp] using hadj.1
        · simpa [mbp] using hadj.2.2.2.2.2
        · simpa [mbp] using hadj.1.symm
        · simp
        · simpa [mbp] using hadj.2.1
        · have hnot : ¬ mbp.constructedGraph.Adj (Sum.inl 2) (Sum.inl 0) :=
            fun h ↦ hadj.2.2.2.2.2 h.symm
          simpa using hnot
        · simpa [mbp] using hadj.2.1.symm
        · simp
      · rw [hc_uniq d']; fin_cases i <;> simp [hmem]
      · rw [hc_uniq d]; fin_cases j <;> simp [hmem]
      · simp
  rw [hedge, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-- The odd 3-cycle $x_1 - x_2 - C_1 - x_1$ in Example 3's constructed graph (Fig. 3). -/
def example3OddCycle :
    (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).constructedGraph.Walk (Sum.inl 0) (Sum.inl 0) :=
  let hadj := example3_adjacencies f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
  SimpleGraph.Walk.cons hadj.1 (SimpleGraph.Walk.cons hadj.2.2.2.1
    (SimpleGraph.Walk.cons hadj.2.2.1.symm SimpleGraph.Walk.nil))

theorem example3OddCycle_isCycle :
    (example3OddCycle f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).IsCycle ∧
      (example3OddCycle f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).length = 3 :=
  ⟨(SimpleGraph.Walk.isCycle_def _).mpr
    ⟨by simp [example3OddCycle], by simp [example3OddCycle], by simp [example3OddCycle]⟩, rfl⟩

/-- Example 3's constructed graph is **not** bipartite (`main.tex` lines 512--518). -/
theorem example3_not_isBipartite :
    ¬ (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).constructedGraph.IsBipartite := by
  rintro ⟨col⟩
  have hadj := example3_adjacencies f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c
  have := col.valid hadj.1; have := col.valid hadj.2.2.2.1; have := col.valid hadj.2.2.1; omega

/-- By Proposition 1, Example 3's constructed graph admits **no**
`SimpleGraph.IsFullBipartition`. -/
theorem example3_not_exists_isFullBipartition :
    ¬ ∃ L R : Set (StarNode (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c)),
      (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).constructedGraph.IsFullBipartition L R := by
  rw [prop_coupled_subproblem]; exact example3_not_isBipartite f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c

theorem example3_isConstraintFeasible_iff (x : ∀ i, X i) :
    (example3MBP f A₁ A₂ A₃ B₁ B₂ C₂ C₃ a b c).IsConstraintFeasible x ↔
      A₁ (x 0) + A₂ (x 1) + A₃ (x 2) = a ∧ B₁ (x 0) + B₂ (x 1) = b ∧ C₂ (x 1) + C₃ (x 2) = c := by
  rw [MultiblockProblem.isConstraintFeasible_iff]
  have hfin3 : ∀ P : Fin 3 → Prop, (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption⟩
  rw [hfin3]; simp [example3MBP, example3Support, add_assoc]

/-- Explicit 3-block substitution equivalence Eq. (8)
(`main.tex` lines 478--481). -/
theorem example3_substitution_iff (x : ∀ i, X i) :
    (∃ y : Fin 3 → Y 0, (A₁ (x 0) - y 0 = 0 ∧ A₂ (x 1) - y 1 = 0 ∧ A₃ (x 2) - y 2 = 0) ∧
      y 0 + y 1 + y 2 = a) ↔ A₁ (x 0) + A₂ (x 1) + A₃ (x 2) = a :=
  ⟨fun ⟨_, ⟨h0, h1, h2⟩, hsum⟩ ↦ by
      rw [sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, hsum],
    fun ha ↦ ⟨![A₁ (x 0), A₂ (x 1), A₃ (x 2)], by simp, ha⟩⟩

/-- Non-vacuous Euclidean instantiation of `example3MBP` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_feasible_example3_euclidean :
    ∃ (mbp : MultiblockProblem (Fin 3) (Fin 3)
        (fun _ ↦ EuclideanSpace ℝ (Fin 2)) (fun _ ↦ EuclideanSpace ℝ (Fin 2)))
      (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      mbp.IsFeasible x ∧ mbp.toGraphProblem.IsFeasible (mbp.starLift x) ∧
        ¬ mbp.constructedGraph.IsBipartite := by
  let E := EuclideanSpace ℝ (Fin 2)
  let idE : E →ₗ[ℝ] E := LinearMap.id
  let v₀ : E := WithLp.toLp 2 ![1, -1]
  let mbp := example3MBP (X := fun _ ↦ E) (Y := fun _ ↦ E)
    (fun _ u ↦ ‖u‖ ^ 2) idE idE idE idE (-idE) idE (-idE) ((3 : ℝ) • v₀) 0 0
  have h3 : v₀ + v₀ + v₀ = (3 : ℝ) • v₀ := by
    have hnum : (3 : ℝ) = 1 + 1 + 1 := by norm_num
    rw [hnum, add_smul, add_smul, one_smul]
  have hc : mbp.IsConstraintFeasible (fun _ ↦ v₀) :=
    (example3_isConstraintFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨h3, sub_self v₀, sub_self v₀⟩
  have hx : mbp.IsFeasible (fun _ ↦ v₀) :=
    (mbp.isFeasible_iff _).mpr ⟨hc, fun _ ↦ EReal.coe_ne_top 0⟩
  exact ⟨mbp, fun _ ↦ v₀, hx, (mbp.starLift_isFeasible_iff _).mpr hx,
    example3_not_isBipartite _ _ _ _ _ _ _ _ _ _ _⟩

end Example3

end Papers.arxiv_2603_19417
