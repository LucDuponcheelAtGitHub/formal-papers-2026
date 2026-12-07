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

public import Papers.arxiv_2603_19417.Defs
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic

/-!
# Selective Edge Subdivision, Algorithm 3 Bipartization, and Algebraic Reformulation

This module formalizes selective edge-subdivision bipartization, Algorithm 3's bipartition
characterization and literal pseudocode counterexample, and exact algebraic equivalence of the
edge-subdivided graph optimization formulation in Kaizhao Sun, Baihao Wu, Kun Yuan, and Wotao Yin,
*Automating Reformulation for Parallel ADMM* (`arXiv:2603.19417v1`).

## Main declarations

- `Papers.«arxiv-2603.19417».isBipartiteWith_bipartiteConstructedGraph_iff`,
  `Papers.«arxiv-2603.19417».isFullBipartition_bipartiteConstructedGraph_iff`,
  `Papers.«arxiv-2603.19417».IsEdgeBipartization.isBipartite`: characterization of when
  `(leftPart c σ, rightPart c σ)` forms a bipartition of `bipartiteConstructedGraph G σ`.
- `Papers.«arxiv-2603.19417».bipartiteConstructedGraphSingleIso`: graph isomorphism between
  single-edge `bipartiteConstructedGraph` and `SimpleGraph.subdivideEdge`.
- `Papers.«arxiv-2603.19417».card_subdivVertex`,
  `Papers.«arxiv-2603.19417».card_edgeFinset_bipartiteConstructedGraph`: exact vertex and edge
  counts after selective edge subdivision.
- `Papers.«arxiv-2603.19417».alg3LiteralGraph`,
  `Papers.«arxiv-2603.19417».errata_alg3_literal_loses_constraint`: literal pseudocode graph of
  Algorithm 3 omitting subdivided edges and counterexample on `SimpleGraph.completeGraph (Fin 3)`.
- `Papers.«arxiv-2603.19417».GraphProblem.subdividedGraphProblem`,
  `Papers.«arxiv-2603.19417».GraphProblem.subdivLift`,
  `Papers.«arxiv-2603.19417».subdivLift_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».exists_subdividedGraphProblem_isFeasible_iff`,
  `Papers.«arxiv-2603.19417».subdivLift_isOptimal_iff`: algebraic edge-subdivision reformulation
  and exact equivalence of feasibility, objective values, and global optimality.

## Source correspondence

- `main.tex` Section 2.3 and Eq. (11) (lines 515--595):
  `GraphProblem.subdividedGraphProblem`, `GraphProblem.subdivLift`,
  `subdividedGraphProblem_isEdgeFeasible_iff`, `subdivLift_isFeasible_iff`,
  `exists_subdividedGraphProblem_isFeasible_iff`, `subdividedGraphProblem_objective_eq`,
  `subdividedGraphProblem_isOptimal_iff`, `subdivLift_isOptimal_iff`.
- `main.tex` Algorithm 3 (lines 666--694):
  `isBipartiteWith_bipartiteConstructedGraph_iff`,
  `isFullBipartition_bipartiteConstructedGraph_iff`, `IsEdgeBipartization.isBipartite`,
  `bipartiteConstructedGraphSingleIso`, `card_subdivVertex`,
  `card_edgeFinset_bipartiteConstructedGraph`.

## Formalization Notes

- In `main.tex` Algorithm 3 (lines 679--690), when $\sigma(e)[1] = 1$,
  the pseudocode appends the subdivision vertex $w$ to $\mathrm{L}$ or $\mathrm{R}$ without
  explicitly writing the insertion of $\{u, w\}$ and $\{v, w\}$ into $\widehat{E}$. Theorem
  `errata_alg3_literal_loses_constraint` shows on `SimpleGraph.completeGraph (Fin 3)` that
  `alg3LiteralGraph` drops subdivided constraints and admits infeasible currents, whereas
  `bipartiteConstructedGraph` and `GraphProblem.subdividedGraphProblem` preserve exact algebraic
  equivalence (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_19417

open scoped InnerProductSpace

universe u

/-! ### Algorithm 3 Bipartition Characterization, Subdivision Bridge, and Counts -/

section BipartitionCharacterization

variable {V : Type*}

/-- Decidable membership in `leftPart c σ`. -/
instance instDecidableMemLeftPart {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) (w : SubdivVertex G σ) : Decidable (w ∈ leftPart c σ) :=
  decidable_of_iff' (subdivSide c σ w = false) mem_leftPart_iff

/-- Decidable membership in `rightPart c σ`. -/
instance instDecidableMemRightPart {G : SimpleGraph V} (c : V → Bool)
    (σ : G.edgeSet → Bool × Bool) (w : SubdivVertex G σ) : Decidable (w ∈ rightPart c σ) :=
  decidable_of_iff' (subdivSide c σ w = true) mem_rightPart_iff

/-- Constructive decidability of adjacency in `bipartiteConstructedGraph G σ`. -/
instance instDecidableAdjBipartiteConstructedGraph (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (bipartiteConstructedGraph G σ).Adj
  | Sum.inl u, Sum.inl v =>
      decidable_of_iff' (∃ h : G.Adj u v, (σ ⟨s(u, v), G.mem_edgeSet.mpr h⟩).1 = false)
        (bipartiteConstructedGraph_adj_inl_inl G σ u v)
  | Sum.inl u, Sum.inr e =>
      decidable_of_iff' (u ∈ (e.1 : Sym2 V)) (bipartiteConstructedGraph_adj_inl_inr G σ u e)
  | Sum.inr e, Sum.inl v =>
      decidable_of_iff' (v ∈ (e.1 : Sym2 V)) (bipartiteConstructedGraph_adj_inr_inl G σ e v)
  | Sum.inr e₁, Sum.inr e₂ =>
      isFalse (bipartiteConstructedGraph_adj_inr_inr G σ e₁ e₂)

private lemma mem_left_right_or_iff_subdivSide_ne {G : SimpleGraph V}
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) (a b : SubdivVertex G σ) :
    (a ∈ leftPart c σ ∧ b ∈ rightPart c σ) ∨ (a ∈ rightPart c σ ∧ b ∈ leftPart c σ) ↔
      subdivSide c σ a ≠ subdivSide c σ b := by
  simp only [mem_leftPart_iff, mem_rightPart_iff]
  cases subdivSide c σ a <;> cases subdivSide c σ b <;> simp

/-- Exact characterization of when `(leftPart c σ, rightPart c σ)` is a bipartition of
`bipartiteConstructedGraph G σ` (Algorithm 3, `main.tex` lines 666--694). -/
theorem isBipartiteWith_bipartiteConstructedGraph_iff (G : SimpleGraph V)
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) :
    (bipartiteConstructedGraph G σ).IsBipartiteWith (leftPart c σ) (rightPart c σ) ↔
      IsEdgeBipartization G c σ := by
  rw [isEdgeBipartization_def]
  constructor
  · intro hBip e u v he
    have hadj : G.Adj u v := G.mem_edgeSet.mp (he ▸ e.2)
    have he_eq : (⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e := Subtype.ext he.symm
    refine ⟨fun hσ0 ↦ ?_, fun hσ1 ↦ ?_⟩
    · have hadj_sub : (bipartiteConstructedGraph G σ).Adj (Sum.inl u) (Sum.inl v) :=
        (bipartiteConstructedGraph_adj_inl_inl G σ u v).mpr ⟨hadj, by rwa [he_eq]⟩
      simpa using (mem_left_right_or_iff_subdivSide_ne c σ _ _).mp (hBip.mem_of_adj hadj_sub)
    · let eSub : { e' : G.edgeSet // (σ e').1 = true } := ⟨e, hσ1⟩
      have hne_side : ∀ w ∈ (e : Sym2 V), c w ≠ (σ e).2 := fun w hw ↦ by
        have hw_adj := (bipartiteConstructedGraph_adj_inl_inr G σ w eSub).mpr hw
        simpa [eSub] using (mem_left_right_or_iff_subdivSide_ne c σ _ _).mp (hBip.mem_of_adj hw_adj)
      have hu_ne := hne_side u (he ▸ Sym2.mem_mk_left u v)
      have hv_ne := hne_side v (he ▸ Sym2.mem_mk_right u v)
      have hσ2_u : (σ e).2 = !c u := by cases hc : c u <;> cases h2 : (σ e).2 <;> simp_all
      have hσ2_v : (σ e).2 = !c v := by cases hc : c v <;> cases h2 : (σ e).2 <;> simp_all
      exact ⟨by simpa using hσ2_u.symm.trans hσ2_v, hσ2_u⟩
  · intro hEdge
    have hcross : ∀ (w : V) (e : { e' : G.edgeSet // (σ e').1 = true }),
        w ∈ (e.1 : Sym2 V) → c w ≠ (σ e.1).2 := by
      intro w e hw
      obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hw
      have h2 := ((hEdge e.1 w v hv).2 e.2).2
      rw [h2]; cases c w <;> simp
    refine ⟨disjoint_leftPart_rightPart c σ, fun a b hab ↦ ?_⟩
    rw [mem_left_right_or_iff_subdivSide_ne]
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        rcases (bipartiteConstructedGraph_adj_inl_inl G σ u v).mp hab with ⟨hadj, hσ0⟩
        simpa using (hEdge ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ u v rfl).1 hσ0
      | inr e =>
        simpa using hcross u e ((bipartiteConstructedGraph_adj_inl_inr G σ u e).mp hab)
    | inr e =>
      cases b with
      | inl v =>
        simpa using (hcross v e ((bipartiteConstructedGraph_adj_inr_inl G σ e v).mp hab)).symm
      | inr e' => exact False.elim (bipartiteConstructedGraph_adj_inr_inr G σ e e' hab)

/-- `(leftPart c σ, rightPart c σ)` forms a valid `SimpleGraph.IsFullBipartition` of
`bipartiteConstructedGraph G σ` if and only if `IsEdgeBipartization G c σ` holds. -/
theorem isFullBipartition_bipartiteConstructedGraph_iff (G : SimpleGraph V)
    (c : V → Bool) (σ : G.edgeSet → Bool × Bool) :
    (bipartiteConstructedGraph G σ).IsFullBipartition (leftPart c σ) (rightPart c σ) ↔
      IsEdgeBipartization G c σ := by
  simp [SimpleGraph.isFullBipartition_def, union_leftPart_rightPart,
    isBipartiteWith_bipartiteConstructedGraph_iff]

/-- Every edge bipartization `(c, σ)` makes `bipartiteConstructedGraph G σ` bipartite. -/
theorem IsEdgeBipartization.isBipartite {G : SimpleGraph V}
    {c : V → Bool} {σ : G.edgeSet → Bool × Bool} (h : IsEdgeBipartization G c σ) :
    (bipartiteConstructedGraph G σ).IsBipartite :=
  ((isBipartiteWith_bipartiteConstructedGraph_iff G c σ).mpr h).isBipartite

/-- Explicit graph isomorphism identifying `bipartiteConstructedGraph G σ` when `σ` subdivides a
single edge `e₀` with the elementary edge subdivision `G.subdivideEdge (e₀ : Sym2 V)`. -/
def bipartiteConstructedGraphSingleIso (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₀ : G.edgeSet)
    (hσ : ∀ e : G.edgeSet, (σ e).1 = true ↔ e = e₀) :
    bipartiteConstructedGraph G σ ≃g G.subdivideEdge (e₀ : Sym2 V) where
  toFun | Sum.inl v => Sum.inl v | Sum.inr _ => Sum.inr ()
  invFun | Sum.inl v => Sum.inl v | Sum.inr () => Sum.inr ⟨e₀, (hσ e₀).mpr rfl⟩
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr e => congrArg Sum.inr (Subtype.ext ((hσ e.1).mp e.2).symm)
  right_inv | Sum.inl _ => rfl | Sum.inr () => rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        simp only [bipartiteConstructedGraph_adj_inl_inl]
        change (G.Adj u v ∧ s(u, v) ≠ (e₀ : Sym2 V)) ↔ _
        simp [← Bool.not_eq_true, hσ, Subtype.ext_iff]
      | inr e => simp [(hσ e.1).mp e.2]
    | inr e =>
      cases b with
      | inl v => simp [(hσ e.1).mp e.2]
      | inr _ => simp

@[simp]
theorem bipartiteConstructedGraphSingleIso_apply_inl (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₀ : G.edgeSet)
    (hσ : ∀ e : G.edgeSet, (σ e).1 = true ↔ e = e₀) (v : V) :
    bipartiteConstructedGraphSingleIso G σ e₀ hσ (Sum.inl v) = Sum.inl v := by rfl

@[simp]
theorem bipartiteConstructedGraphSingleIso_apply_inr (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₀ : G.edgeSet)
    (hσ : ∀ e : G.edgeSet, (σ e).1 = true ↔ e = e₀)
    (e : { e : G.edgeSet // (σ e).1 = true }) :
    bipartiteConstructedGraphSingleIso G σ e₀ hσ (Sum.inr e) = Sum.inr () := by rfl

@[simp]
theorem bipartiteConstructedGraphSingleIso_symm_apply_inl (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₀ : G.edgeSet)
    (hσ : ∀ e : G.edgeSet, (σ e).1 = true ↔ e = e₀) (v : V) :
    (bipartiteConstructedGraphSingleIso G σ e₀ hσ).symm (Sum.inl v) = Sum.inl v := by rfl

@[simp]
theorem bipartiteConstructedGraphSingleIso_symm_apply_inr (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₀ : G.edgeSet)
    (hσ : ∀ e : G.edgeSet, (σ e).1 = true ↔ e = e₀) :
    (bipartiteConstructedGraphSingleIso G σ e₀ hσ).symm (Sum.inr ()) =
      Sum.inr ⟨e₀, (hσ e₀).mpr rfl⟩ := by rfl

/-- Subdividing a single edge `e₀` exhibits `G` as a topological minor of
`bipartiteConstructedGraph G σ`. -/
theorem isTopologicalMinor_bipartiteConstructedGraph_of_single (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₀ : G.edgeSet)
    (hσ : ∀ e : G.edgeSet, (σ e).1 = true ↔ e = e₀) :
    G.IsTopologicalMinor (bipartiteConstructedGraph G σ) := by
  rcases e₀ with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    exact (bipartiteConstructedGraphSingleIso G σ ⟨s(u, v), hs⟩ hσ).isTopologicalMinor_congr_right
      |>.mpr (G.mem_edgeSet.mp hs).isTopologicalMinor_subdivideEdge

/-- Vertex count of `SubdivVertex G σ`: original vertices plus one subdivision vertex per selected
edge. -/
theorem card_subdivVertex [Fintype V] (G : SimpleGraph V) (σ : G.edgeSet → Bool × Bool)
    [Fintype { e : G.edgeSet // (σ e).1 = true }] :
    Fintype.card (SubdivVertex G σ) =
      Fintype.card V + Fintype.card { e : G.edgeSet // (σ e).1 = true } :=
  Fintype.card_sum

/-- Canonical projection sending each edge of `bipartiteConstructedGraph G σ` to its unique parent
edge in `G`. -/
@[expose] def subdivParentEdge {G : SimpleGraph V} {σ : G.edgeSet → Bool × Bool}
    (he : (bipartiteConstructedGraph G σ).edgeSet) : G.edgeSet :=
  let opt : Option (Sym2 V) :=
    Sym2.lift
      ⟨fun a b ↦ match a, b with
        | Sum.inl u, Sum.inl v => some s(u, v)
        | Sum.inl _, Sum.inr e => some (e.1 : Sym2 V)
        | Sum.inr e, Sum.inl _ => some (e.1 : Sym2 V)
        | Sum.inr _, Sum.inr _ => none,
      by intro a b; cases a <;> cases b <;> simp [Sym2.eq_swap]⟩
      (he : Sym2 (SubdivVertex G σ))
  have hmem : ∃ s ∈ G.edgeSet, opt = some s := by
    rcases he with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hadj := (bipartiteConstructedGraph G σ).mem_edgeSet.mp hs
      cases a with
      | inl u =>
        cases b with
        | inl v => exact ⟨s(u, v), G.mem_edgeSet.mpr
            (((bipartiteConstructedGraph_adj_inl_inl G σ u v).mp hadj).1), rfl⟩
        | inr e => exact ⟨(e.1 : Sym2 V), e.1.2, rfl⟩
      | inr e =>
        cases b with
        | inl _ => exact ⟨(e.1 : Sym2 V), e.1.2, rfl⟩
        | inr e' => exact False.elim (bipartiteConstructedGraph_adj_inr_inr G σ e e' hadj)
  ⟨opt.get (by obtain ⟨_, _, h⟩ := hmem; simp [h]),
    by obtain ⟨s, hs, h⟩ := hmem; simpa [h] using hs⟩

@[simp]
theorem subdivParentEdge_inl_inl {G : SimpleGraph V} {σ : G.edgeSet → Bool × Bool} (u v : V)
    (h : s(Sum.inl u, Sum.inl v) ∈ (bipartiteConstructedGraph G σ).edgeSet) :
    subdivParentEdge ⟨s(Sum.inl u, Sum.inl v), h⟩ =
      ⟨s(u, v), G.mem_edgeSet.mpr
        (((bipartiteConstructedGraph_adj_inl_inl G σ u v).mp
          ((bipartiteConstructedGraph G σ).mem_edgeSet.mp h)).1)⟩ := by rfl

@[simp]
theorem subdivParentEdge_inl_inr {G : SimpleGraph V} {σ : G.edgeSet → Bool × Bool}
    (u : V) (e : { e : G.edgeSet // (σ e).1 = true })
    (h : s(Sum.inl u, Sum.inr e) ∈ (bipartiteConstructedGraph G σ).edgeSet) :
    subdivParentEdge ⟨s(Sum.inl u, Sum.inr e), h⟩ = e.1 := by rfl

@[simp]
theorem subdivParentEdge_inr_inl {G : SimpleGraph V} {σ : G.edgeSet → Bool × Bool}
    (e : { e : G.edgeSet // (σ e).1 = true }) (v : V)
    (h : s(Sum.inr e, Sum.inl v) ∈ (bipartiteConstructedGraph G σ).edgeSet) :
    subdivParentEdge ⟨s(Sum.inr e, Sum.inl v), h⟩ = e.1 := by rfl

private lemma subdivParentEdge_fiber {G : SimpleGraph V} {σ : G.edgeSet → Bool × Bool}
    (he : (bipartiteConstructedGraph G σ).edgeSet) (e0 : G.edgeSet)
    (hp : subdivParentEdge he = e0) :
    ((σ e0).1 = false ∧ (he : Sym2 (SubdivVertex G σ)) = Sym2.map Sum.inl (e0 : Sym2 V)) ∨
      ∃ hσ : (σ e0).1 = true, ∃ u ∈ (e0 : Sym2 V),
        (he : Sym2 (SubdivVertex G σ)) = s(Sum.inl u, Sum.inr ⟨e0, hσ⟩) := by
  rcases he with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hab := (bipartiteConstructedGraph G σ).mem_edgeSet.mp hs
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        obtain ⟨_, hfalse⟩ := (bipartiteConstructedGraph_adj_inl_inl G σ x y).mp hab
        rw [subdivParentEdge_inl_inl] at hp
        exact Or.inl ⟨hp ▸ hfalse, by rw [← hp]; rfl⟩
      | inr e =>
        rw [subdivParentEdge_inl_inr] at hp
        subst hp
        exact Or.inr ⟨e.2, x, (bipartiteConstructedGraph_adj_inl_inr G σ x e).mp hab, rfl⟩
    | inr e =>
      cases b with
      | inl y =>
        rw [subdivParentEdge_inr_inl] at hp
        subst hp
        exact Or.inr ⟨e.2, y, (bipartiteConstructedGraph_adj_inr_inl G σ e y).mp hab, Sym2.eq_swap⟩
      | inr e' => exact False.elim (bipartiteConstructedGraph_adj_inr_inr G σ e e' hab)

/-- Edge count of `bipartiteConstructedGraph G σ`: each subdivided edge deletes `1` original edge
and inserts `2` incident edges, increasing the edge count by the number of subdivided edges. -/
theorem card_edgeFinset_bipartiteConstructedGraph (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) [Fintype G.edgeSet]
    [Fintype (bipartiteConstructedGraph G σ).edgeSet] :
    (bipartiteConstructedGraph G σ).edgeFinset.card =
      G.edgeFinset.card + Fintype.card { e : G.edgeSet // (σ e).1 = true } := by
  classical
  rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  have hfib : ∀ e0 : G.edgeSet,
      (Finset.univ.filter
        (fun he : (bipartiteConstructedGraph G σ).edgeSet ↦ subdivParentEdge he = e0)).card =
        1 + if (σ e0).1 = true then 1 else 0 := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      let e0 : G.edgeSet := ⟨s(u, v), hs⟩
      have hadj : G.Adj u v := G.mem_edgeSet.mp hs
      change (Finset.univ.filter
        (fun he : (bipartiteConstructedGraph G σ).edgeSet ↦ subdivParentEdge he = e0)).card =
        1 + if (σ e0).1 = true then 1 else 0
      by_cases hσ : (σ e0).1 = true
      · simp only [hσ, ↓reduceIte]
        let eSub : { e : G.edgeSet // (σ e).1 = true } := ⟨e0, hσ⟩
        let eL : (bipartiteConstructedGraph G σ).edgeSet := ⟨s(Sum.inl u, Sum.inr eSub),
          (bipartiteConstructedGraph G σ).mem_edgeSet.mpr
            ((bipartiteConstructedGraph_adj_inl_inr G σ u eSub).mpr (Sym2.mem_mk_left u v))⟩
        let eR : (bipartiteConstructedGraph G σ).edgeSet := ⟨s(Sum.inl v, Sum.inr eSub),
          (bipartiteConstructedGraph G σ).mem_edgeSet.mpr
            ((bipartiteConstructedGraph_adj_inl_inr G σ v eSub).mpr (Sym2.mem_mk_right u v))⟩
        have hset : Finset.univ.filter
            (fun he : (bipartiteConstructedGraph G σ).edgeSet ↦ subdivParentEdge he = e0) =
            {eL, eR} := by
          ext he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun hp ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
          rcases subdivParentEdge_fiber he e0 hp with ⟨hf, _⟩ | ⟨_, w, hw, hval⟩
          · exact False.elim (Bool.false_ne_true (hf.symm.trans hσ))
          · rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Or.inl (Subtype.ext hval)
            · exact Or.inr (Subtype.ext hval)
        have hne : eL ≠ eR := fun h ↦ by
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hu, _⟩ | ⟨hu, _⟩
          · exact hadj.ne (Sum.inl.inj hu)
          · exact Sum.inl_ne_inr hu
        rw [hset, Finset.card_pair hne]
      · have hfalse : (σ e0).1 = false := Bool.eq_false_iff.mpr hσ
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, add_zero]
        let eKeep : (bipartiteConstructedGraph G σ).edgeSet := ⟨s(Sum.inl u, Sum.inl v),
          (bipartiteConstructedGraph G σ).mem_edgeSet.mpr
            ((bipartiteConstructedGraph_adj_inl_inl G σ u v).mpr ⟨hadj, hfalse⟩)⟩
        have hset : Finset.univ.filter
            (fun he : (bipartiteConstructedGraph G σ).edgeSet ↦ subdivParentEdge he = e0) =
            {eKeep} := by
          ext he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hp ↦ ?_, by rintro rfl; rfl⟩
          rcases subdivParentEdge_fiber he e0 hp with ⟨_, hval⟩ | ⟨ht, _⟩
          · exact Subtype.ext hval
          · exact False.elim (hσ ht)
        rw [hset, Finset.card_singleton]
  have hcard : (Finset.univ : Finset (bipartiteConstructedGraph G σ).edgeSet).card =
      ∑ e0 ∈ (Finset.univ : Finset G.edgeSet),
        (Finset.univ.filter
          (fun he : (bipartiteConstructedGraph G σ).edgeSet ↦ subdivParentEdge he = e0)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [← Finset.card_univ, hcard]
  simp only [hfib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, ← Finset.card_filter, Fintype.card_subtype]

end BipartitionCharacterization

/-! ### Algorithm 3 Literal Pseudocode Counterexample -/

section Alg3LiteralCounterexample

/-- Literal graph produced by lines 679--690 of Algorithm 3 (`main.tex`),
keeping unsubdivided edges while leaving subdivision nodes `Sum.inr e` isolated. -/
def alg3LiteralGraph {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) : SimpleGraph (SubdivVertex G σ) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => ∃ h : G.Adj u v, (σ ⟨s(u, v), G.mem_edgeSet.mpr h⟩).1 = false
    | _, _ => False
  symm := ⟨fun a b hab ↦ by
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        rcases hab with ⟨h, hσ⟩
        refine ⟨h.symm, ?_⟩
        have hs : (⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
            ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
        rwa [hs]
      | inr _ => exact hab
    | inr _ => exact False.elim (by cases b <;> exact hab)⟩
  loopless := ⟨fun a ha ↦ by
    cases a with
    | inl u => exact G.loopless.irrefl u ha.1
    | inr _ => exact ha⟩

@[simp]
theorem alg3LiteralGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (u v : V) :
    (alg3LiteralGraph G σ).Adj (Sum.inl u) (Sum.inl v) ↔
      ∃ h : G.Adj u v, (σ ⟨s(u, v), G.mem_edgeSet.mpr h⟩).1 = false := by rfl

@[simp]
theorem alg3LiteralGraph_not_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (u : V) (e : { e : G.edgeSet // (σ e).1 = true }) :
    ¬ (alg3LiteralGraph G σ).Adj (Sum.inl u) (Sum.inr e) := id

@[simp]
theorem alg3LiteralGraph_not_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e : { e : G.edgeSet // (σ e).1 = true }) (v : V) :
    ¬ (alg3LiteralGraph G σ).Adj (Sum.inr e) (Sum.inl v) := id

@[simp]
theorem alg3LiteralGraph_not_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (σ : G.edgeSet → Bool × Bool) (e₁ e₂ : { e : G.edgeSet // (σ e).1 = true }) :
    ¬ (alg3LiteralGraph G σ).Adj (Sum.inr e₁) (Sum.inr e₂) := id

/-- Nodal variable family on `SubdivVertex G σ`: original vertices retain `X v` and subdivision
vertices carry `Ye e.1`. -/
abbrev SubdivVar {V : Type*} {G : SimpleGraph V}
    (X : V → Type u) (Ye : G.edgeSet → Type u) (σ : G.edgeSet → Bool × Bool) :
    SubdivVertex G σ → Type u
  | Sum.inl v => X v
  | Sum.inr e => Ye e.1

instance instAddCommGroupSubdivVar {V : Type*} {G : SimpleGraph V}
    {X : V → Type u} {Ye : G.edgeSet → Type u} {σ : G.edgeSet → Bool × Bool}
    [∀ v, AddCommGroup (X v)] [∀ e, AddCommGroup (Ye e)] :
    ∀ w, AddCommGroup (SubdivVar X Ye σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

instance instModuleSubdivVar {V : Type*} {G : SimpleGraph V}
    {X : V → Type u} {Ye : G.edgeSet → Type u} {σ : G.edgeSet → Bool × Bool}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)] :
    ∀ w, Module ℝ (SubdivVar X Ye σ w)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Projection from an edge of `alg3LiteralGraph G σ` to its parent edge in `G`. -/
@[expose] def alg3LiteralParentEdge {V : Type*} {G : SimpleGraph V}
    {σ : G.edgeSet → Bool × Bool} (he : (alg3LiteralGraph G σ).edgeSet) : G.edgeSet :=
  subdivParentEdge ⟨he.1, by
    rcases he with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab := (alg3LiteralGraph G σ).mem_edgeSet.mp hs
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          have hsub : (bipartiteConstructedGraph G σ).Adj (Sum.inl u) (Sum.inl v) :=
            (bipartiteConstructedGraph_adj_inl_inl G σ u v).mpr
              ((alg3LiteralGraph_adj_inl_inl G σ u v).mp hab)
          exact (bipartiteConstructedGraph G σ).mem_edgeSet.mpr hsub
        | inr _ => exact False.elim hab
      | inr _ => exact False.elim (by cases b <;> exact hab)⟩

@[simp]
private lemma alg3LiteralParentEdge_inl_inl {V : Type*} {G : SimpleGraph V}
    {σ : G.edgeSet → Bool × Bool} (u v : V)
    (h : s(Sum.inl u, Sum.inl v) ∈ (alg3LiteralGraph G σ).edgeSet) :
    alg3LiteralParentEdge ⟨s(Sum.inl u, Sum.inl v), h⟩ =
      ⟨s(u, v), G.mem_edgeSet.mpr (((alg3LiteralGraph G σ).mem_edgeSet.mp h).1)⟩ := by rfl

/-- Graph optimization problem carried by `alg3LiteralGraph G σ`, retaining only the unsubdivided
edge constraints of `gp`. -/
noncomputable def alg3LiteralGraphProblem {V : Type*} {G : SimpleGraph V}
    {X : V → Type u} {Ye : G.edgeSet → Type u}
    [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
    [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]
    (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool) :
    GraphProblem (SubdivVertex G σ) (alg3LiteralGraph G σ)
      (SubdivVar X Ye σ) (fun he ↦ Ye (alg3LiteralParentEdge he)) where
  f | Sum.inl v => gp.f v | Sum.inr _ => 0
  g | Sum.inl v => gp.g v | Sum.inr _ => 0
  Q he | Sum.inl v => gp.Q (alg3LiteralParentEdge he) v | Sum.inr _ => 0
  b he := gp.b (alg3LiteralParentEdge he)

/-- Triangle KCL `GraphProblem` from Example 1 (`main.tex` lines 122--126) on
`SimpleGraph.completeGraph (Fin 3)` with injection vector `J : Fin 3 → ℝ`
($I_0 - I_2 = J_0$, $I_1 - I_0 = J_1$, $I_2 - I_1 = J_2$). -/
@[expose] noncomputable def kclTriangleGraphProblem (J : Fin 3 → ℝ) :
    GraphProblem (Fin 3) (SimpleGraph.completeGraph (Fin 3)) (fun _ ↦ ℝ) (fun _ ↦ ℝ) where
  f _ x := x ^ 2
  g _ _ := 0
  Q e v :=
    if (e : Sym2 (Fin 3)) = s(0, 2) then
      if v = 0 then LinearMap.id else if v = 2 then -LinearMap.id else 0
    else if (e : Sym2 (Fin 3)) = s(0, 1) then
      if v = 1 then LinearMap.id else if v = 0 then -LinearMap.id else 0
    else
      if v = 2 then LinearMap.id else if v = 1 then -LinearMap.id else 0
  b e :=
    if (e : Sym2 (Fin 3)) = s(0, 2) then J 0
    else if (e : Sym2 (Fin 3)) = s(0, 1) then J 1
    else J 2

/-- Counterexample for the literal pseudocode of Algorithm 3 (`main.tex` lines 679--690): on
`SimpleGraph.completeGraph (Fin 3)` with Example 1's KCL constraints $I_0 - I_2 = 1$,
$I_1 - I_0 = 0$, $I_2 - I_1 = -1$, `![1, 1, 0]` is feasible and `0` is edge-infeasible, yet under
the edge bipartization `(fun _ ↦ false, fun _ ↦ (true, true))` (and likewise under single-edge
subdivision of `s(0, 2)` with `J = ![1, 0, 0]`), `0` becomes edge-feasible in
`alg3LiteralGraphProblem`. -/
theorem errata_alg3_literal_loses_constraint :
    let K3 := SimpleGraph.completeGraph (Fin 3)
    let gp := kclTriangleGraphProblem ![1, 0, -1]
    let cAll : Fin 3 → Bool := fun _ ↦ false
    let σAll : K3.edgeSet → Bool × Bool := fun _ ↦ (true, true)
    let cSingle : Fin 3 → Bool := ![false, true, false]
    let σSingle : K3.edgeSet → Bool × Bool :=
      fun e ↦ if (e : Sym2 (Fin 3)) = s(0, 2) then (true, true) else (false, false)
    gp.IsFeasible ![1, 1, 0] ∧
      ¬ gp.IsEdgeFeasible 0 ∧
      IsEdgeBipartization K3 cAll σAll ∧
      (alg3LiteralGraphProblem gp σAll).IsEdgeFeasible 0 ∧
      IsEdgeBipartization K3 cSingle σSingle ∧
      ¬ (kclTriangleGraphProblem ![1, 0, 0]).IsEdgeFeasible 0 ∧
      (alg3LiteralGraphProblem (kclTriangleGraphProblem ![1, 0, 0]) σSingle).IsEdgeFeasible 0 := by
  intro K3 gp cAll σAll cSingle σSingle
  have h02 : K3.Adj 0 2 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GraphProblem.isFeasible_iff]
    refine ⟨GraphProblem.isEdgeFeasible_of_adj gp _ fun {i j} hadj ↦ ?_, fun _ ↦ EReal.zero_ne_top⟩
    have hij : i ≠ j := hadj.ne
    fin_cases i <;> fin_cases j <;> simp_all [K3, gp, kclTriangleGraphProblem, Sym2.eq_swap]
  · intro h0
    have heq :=
      (GraphProblem.isEdgeFeasible_def gp 0 ▸ h0) ⟨s(0, 2), K3.mem_edgeSet.mpr h02⟩ 0 2 rfl
    simp [gp, kclTriangleGraphProblem] at heq
  · rw [isEdgeBipartization_def]; intro e u v _; simp [cAll, σAll]
  · apply GraphProblem.isEdgeFeasible_of_adj
    intro a b hadj
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        have hf := ((alg3LiteralGraph_adj_inl_inl _ _ u v).mp hadj).2
        exact False.elim (Bool.false_ne_true hf.symm)
      | inr _ => exact False.elim hadj
    | inr _ => exact False.elim (by cases b <;> exact hadj)
  · rw [isEdgeBipartization_def]
    intro ⟨s, hs⟩ u v huv; subst huv
    have hadj : K3.Adj u v := K3.mem_edgeSet.mp hs
    have huv_ne : u ≠ v := hadj.ne
    fin_cases u <;> fin_cases v <;> simp_all [K3, cSingle, σSingle, Sym2.eq_swap]
  · intro h0
    have heq :=
      (GraphProblem.isEdgeFeasible_def (kclTriangleGraphProblem ![1, 0, 0]) 0 ▸ h0)
        ⟨s(0, 2), K3.mem_edgeSet.mpr h02⟩ 0 2 rfl
    simp [kclTriangleGraphProblem] at heq
  · rw [GraphProblem.isEdgeFeasible_def]
    intro ⟨s, hs⟩ a b hab; subst hab
    have hadj := (alg3LiteralGraph K3 σSingle).mem_edgeSet.mp hs
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        obtain ⟨_, hfalse⟩ := (alg3LiteralGraph_adj_inl_inl K3 σSingle u v).mp hadj
        have hne02 : s(u, v) ≠ s(0, 2) := fun h ↦ by simp [σSingle, h] at hfalse
        simp [alg3LiteralGraphProblem, kclTriangleGraphProblem, hne02]
      | inr _ => exact False.elim hadj
    | inr _ => exact False.elim (by cases b <;> exact hadj)

end Alg3LiteralCounterexample

/-! ### Algebraic Edge-Subdivision Reformulation and Exact Equivalence -/

section EdgeSubdivisionReformulation

variable {V : Type*} {G : SimpleGraph V} {X : V → Type u} {Ye : G.edgeSet → Type u}
  [∀ v, AddCommGroup (X v)] [∀ v, Module ℝ (X v)]
  [∀ e, AddCommGroup (Ye e)] [∀ e, Module ℝ (Ye e)]

/-- Predicate identifying the subdivided half-edge `{Sum.inl (src e).1, Sum.inr e}` incident to
the designated source endpoint `(src e.1).1`, carrying $Q^e_i(x_i) - w_e = 0$
(Eq. (11), `main.tex` line 590). -/
def IsSrcHalfEdge {σ : G.edgeSet → Bool × Bool}
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (he : (bipartiteConstructedGraph G σ).edgeSet) : Prop :=
  ∃ e : { e : G.edgeSet // (σ e).1 = true },
    (he : Sym2 (SubdivVertex G σ)) = s(Sum.inl (src e.1).1, Sum.inr e)

@[simp]
theorem not_isSrcHalfEdge_inl_inl {σ : G.edgeSet → Bool × Bool}
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) (u v : V)
    (h : s(Sum.inl u, Sum.inl v) ∈ (bipartiteConstructedGraph G σ).edgeSet) :
    ¬ IsSrcHalfEdge src ⟨s(Sum.inl u, Sum.inl v), h⟩ := by
  rintro ⟨e, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr ‹_›

@[simp]
theorem isSrcHalfEdge_inl_inr_iff {σ : G.edgeSet → Bool × Bool}
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (u : V) (e : { e : G.edgeSet // (σ e).1 = true })
    (h : s(Sum.inl u, Sum.inr e) ∈ (bipartiteConstructedGraph G σ).edgeSet) :
    IsSrcHalfEdge src ⟨s(Sum.inl u, Sum.inr e), h⟩ ↔ u = (src e.1).1 := by
  unfold IsSrcHalfEdge
  refine ⟨fun ⟨e', heq⟩ ↦ ?_, fun hEq ↦ ⟨e, hEq ▸ rfl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · cases Sum.inr.inj h2; exact Sum.inl.inj h1
  · exact False.elim (Sum.inl_ne_inr h1)

/-- Algebraic edge-subdivision reformulation of `gp : GraphProblem V G X Ye` on
`bipartiteConstructedGraph G σ` (Eq. (11), `main.tex` lines 588--595). -/
noncomputable def GraphProblem.subdividedGraphProblem
    (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool)
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) :
    GraphProblem (SubdivVertex G σ) (bipartiteConstructedGraph G σ)
      (SubdivVar X Ye σ) (fun he ↦ Ye (subdivParentEdge he)) where
  f | Sum.inl v => gp.f v | Sum.inr _ => 0
  g | Sum.inl v => gp.g v | Sum.inr _ => 0
  Q he
    | Sum.inl v => gp.Q (subdivParentEdge he) v
    | Sum.inr e => by
        classical
        exact if hEq : e.1 = subdivParentEdge he then
          if IsSrcHalfEdge src he then -(hEq ▸ LinearMap.id) else hEq ▸ LinearMap.id
        else 0
  b he := by classical exact if IsSrcHalfEdge src he then 0 else gp.b (subdivParentEdge he)

/-- Canonical primal lift from `x : ∀ v, X v` to `SubdivVertex G σ`, setting each auxiliary
subdivision variable $w_e$ equal to $Q^e_i(x_i)$ at $i = (\mathrm{src}\,e).1$. -/
def GraphProblem.subdivLift (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool)
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (x : ∀ v, X v) : ∀ w : SubdivVertex G σ, SubdivVar X Ye σ w
  | Sum.inl v => x v
  | Sum.inr e => gp.Q e.1 (src e.1).1 (x (src e.1).1)

@[simp]
theorem GraphProblem.subdivLift_inl (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool)
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) (x : ∀ v, X v) (v : V) :
    gp.subdivLift σ src x (Sum.inl v) = x v := by rfl

@[simp]
theorem GraphProblem.subdivLift_inr (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool)
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) (x : ∀ v, X v)
    (e : { e : G.edgeSet // (σ e).1 = true }) :
    gp.subdivLift σ src x (Sum.inr e) = gp.Q e.1 (src e.1).1 (x (src e.1).1) := by rfl

private lemma subdividedGraphProblem_eq_inl_inr [DecidableEq V] (gp : GraphProblem V G X Ye)
    (σ : G.edgeSet → Bool × Bool) (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (z : ∀ w : SubdivVertex G σ, SubdivVar X Ye σ w)
    (u : V) (e : { e : G.edgeSet // (σ e).1 = true })
    (hm : s(Sum.inl u, Sum.inr e) ∈ (bipartiteConstructedGraph G σ).edgeSet) :
    ((gp.subdividedGraphProblem σ src).Q ⟨s(Sum.inl u, Sum.inr e), hm⟩ (Sum.inl u) (z (Sum.inl u)) +
      (gp.subdividedGraphProblem σ src).Q ⟨s(Sum.inl u, Sum.inr e), hm⟩
        (Sum.inr e) (z (Sum.inr e)) =
      (gp.subdividedGraphProblem σ src).b ⟨s(Sum.inl u, Sum.inr e), hm⟩) ↔
      (if u = (src e.1).1 then gp.Q e.1 u (z (Sum.inl u)) - z (Sum.inr e) = 0
       else gp.Q e.1 u (z (Sum.inl u)) + z (Sum.inr e) = gp.b e.1) := by
  classical
  dsimp only [GraphProblem.subdividedGraphProblem]
  simp only [subdivParentEdge_inl_inr, ↓reduceDIte, isSrcHalfEdge_inl_inr_iff]
  by_cases hsrc : u = (src e.1).1
  · simp only [hsrc, ↓reduceIte, sub_eq_add_neg]
    exact Iff.rfl
  · simp only [hsrc, ↓reduceIte]
    exact Iff.rfl

/-- Exact edge-feasibility characterization of `gp.subdividedGraphProblem σ src`. -/
theorem subdividedGraphProblem_isEdgeFeasible_iff (gp : GraphProblem V G X Ye)
    (σ : G.edgeSet → Bool × Bool) (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (z : ∀ w : SubdivVertex G σ, SubdivVar X Ye σ w) :
    (gp.subdividedGraphProblem σ src).IsEdgeFeasible z ↔
      gp.IsEdgeFeasible (fun v ↦ z (Sum.inl v)) ∧
        ∀ e : { e : G.edgeSet // (σ e).1 = true },
          z (Sum.inr e) = gp.Q e.1 (src e.1).1 (z (Sum.inl (src e.1).1)) := by
  classical
  constructor
  · intro hz
    have haux : ∀ e : { e : G.edgeSet // (σ e).1 = true },
        z (Sum.inr e) = gp.Q e.1 (src e.1).1 (z (Sum.inl (src e.1).1)) := fun e ↦ by
      let i : V := (src e.1).1
      have hm : s(Sum.inl i, Sum.inr e) ∈ (bipartiteConstructedGraph G σ).edgeSet :=
        (bipartiteConstructedGraph G σ).mem_edgeSet.mpr
          ((bipartiteConstructedGraph_adj_inl_inr G σ i e).mpr (src e.1).2)
      have heq := (GraphProblem.isEdgeFeasible_def (gp.subdividedGraphProblem σ src) z ▸ hz)
        ⟨s(Sum.inl i, Sum.inr e), hm⟩ (Sum.inl i) (Sum.inr e) rfl
      rw [subdividedGraphProblem_eq_inl_inr] at heq
      simp only [i, ↓reduceIte, sub_eq_zero] at heq
      exact heq.symm
    refine ⟨?_, haux⟩
    rw [GraphProblem.isEdgeFeasible_def]
    intro ⟨s, hs⟩ u v huv
    subst huv
    let e : G.edgeSet := ⟨s(u, v), hs⟩
    have hadj : G.Adj u v := G.mem_edgeSet.mp hs
    cases hσ : (σ e).1 with
    | false =>
      have hm : s(Sum.inl u, Sum.inl v) ∈ (bipartiteConstructedGraph G σ).edgeSet :=
        (bipartiteConstructedGraph G σ).mem_edgeSet.mpr
          ((bipartiteConstructedGraph_adj_inl_inl G σ u v).mpr ⟨hadj, hσ⟩)
      have heq := (GraphProblem.isEdgeFeasible_def (gp.subdividedGraphProblem σ src) z ▸ hz)
        ⟨s(Sum.inl u, Sum.inl v), hm⟩ (Sum.inl u) (Sum.inl v) rfl
      have hnot := not_isSrcHalfEdge_inl_inl src u v hm
      dsimp only [GraphProblem.subdividedGraphProblem] at heq
      simp only [hnot, ↓reduceIte] at heq
      exact heq
    | true =>
      let eSub : { e' : G.edgeSet // (σ e').1 = true } := ⟨e, hσ⟩
      have hother : ∀ (a b : V), (e : Sym2 V) = s(a, b) → (src e).1 = a →
          gp.Q e a (z (Sum.inl a)) + gp.Q e b (z (Sum.inl b)) = gp.b e := by
        intro a b hab hsrc_a
        have hne_ba : b ≠ (src eSub.1).1 := by
          change b ≠ (src e).1
          rw [hsrc_a]
          exact (G.mem_edgeSet.mp (hab ▸ e.2)).ne.symm
        have hm : s(Sum.inl b, Sum.inr eSub) ∈ (bipartiteConstructedGraph G σ).edgeSet :=
          (bipartiteConstructedGraph G σ).mem_edgeSet.mpr
            ((bipartiteConstructedGraph_adj_inl_inr G σ b eSub).mpr (hab ▸ Sym2.mem_mk_right a b))
        have heq := (GraphProblem.isEdgeFeasible_def (gp.subdividedGraphProblem σ src) z ▸ hz)
          ⟨s(Sum.inl b, Sum.inr eSub), hm⟩ (Sum.inl b) (Sum.inr eSub) rfl
        rw [subdividedGraphProblem_eq_inl_inr] at heq
        simp only [hne_ba, ↓reduceIte, haux eSub] at heq
        change gp.Q e b (z (Sum.inl b)) + gp.Q e (src e).1 (z (Sum.inl (src e).1)) = gp.b e at heq
        rw [hsrc_a, add_comm] at heq
        exact heq
      rcases Sym2.mem_iff.mp (src e).2 with hsrc_u | hsrc_v
      · exact hother u v rfl hsrc_u
      · rw [add_comm]; exact hother v u Sym2.eq_swap hsrc_v
  · rintro ⟨hgp, haux⟩
    let gpSub := gp.subdividedGraphProblem σ src
    have hinl_inr : ∀ (u : V) (e : { e : G.edgeSet // (σ e).1 = true })
        (hm : s(Sum.inl u, Sum.inr e) ∈ (bipartiteConstructedGraph G σ).edgeSet),
        gpSub.Q ⟨s(Sum.inl u, Sum.inr e), hm⟩ (Sum.inl u) (z (Sum.inl u)) +
          gpSub.Q ⟨s(Sum.inl u, Sum.inr e), hm⟩ (Sum.inr e) (z (Sum.inr e)) =
            gpSub.b ⟨s(Sum.inl u, Sum.inr e), hm⟩ := by
      intro u e hm
      rw [subdividedGraphProblem_eq_inl_inr]
      split_ifs with hsrc
      · rw [haux e, hsrc, sub_self]
      · have hu : u ∈ (e.1 : Sym2 V) :=
          (bipartiteConstructedGraph_adj_inl_inr G σ u e).mp
            ((bipartiteConstructedGraph G σ).mem_edgeSet.mp hm)
        obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu
        have hi_eq : (src e.1).1 = v :=
          (Sym2.mem_iff.mp (hv ▸ (src e.1).2)).resolve_left (Ne.symm hsrc)
        rw [haux e, hi_eq]
        exact (GraphProblem.isEdgeFeasible_def gp (fun v ↦ z (Sum.inl v)) ▸ hgp) e.1 u v hv
    apply GraphProblem.isEdgeFeasible_of_adj
    intro a b hadj
    have hm : s(a, b) ∈ (bipartiteConstructedGraph G σ).edgeSet :=
      (bipartiteConstructedGraph G σ).mem_edgeSet.mpr hadj
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        obtain ⟨huv, _⟩ := (bipartiteConstructedGraph_adj_inl_inl G σ u v).mp hadj
        have hnot := not_isSrcHalfEdge_inl_inl src u v hm
        simpa [GraphProblem.subdividedGraphProblem, hnot] using
          (GraphProblem.isEdgeFeasible_def gp (fun v ↦ z (Sum.inl v)) ▸ hgp)
            ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ u v rfl
      | inr e => exact hinl_inr u e hm
    | inr e =>
      cases b with
      | inl v =>
        have hm' : s(Sum.inl v, Sum.inr e) ∈ (bipartiteConstructedGraph G σ).edgeSet :=
          (bipartiteConstructedGraph G σ).mem_edgeSet.mpr hadj.symm
        have hswap : (⟨s(Sum.inr e, Sum.inl v), hm⟩ : (bipartiteConstructedGraph G σ).edgeSet) =
            ⟨s(Sum.inl v, Sum.inr e), hm'⟩ := Subtype.ext Sym2.eq_swap
        change gpSub.Q ⟨s(Sum.inr e, Sum.inl v), hm⟩ (Sum.inr e) (z (Sum.inr e)) +
          gpSub.Q ⟨s(Sum.inr e, Sum.inl v), hm⟩ (Sum.inl v) (z (Sum.inl v)) =
          gpSub.b ⟨s(Sum.inr e, Sum.inl v), hm⟩
        rw [hswap, add_comm]
        exact hinl_inr v e hm'
      | inr e' => exact False.elim (bipartiteConstructedGraph_adj_inr_inr G σ e e' hadj)

/-- `gp.subdivLift σ src x` is edge-feasible for `gp.subdividedGraphProblem σ src` if and only if
`x` is edge-feasible for `gp`. -/
theorem subdivLift_isEdgeFeasible_iff (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool)
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) (x : ∀ v, X v) :
    (gp.subdividedGraphProblem σ src).IsEdgeFeasible (gp.subdivLift σ src x) ↔
      gp.IsEdgeFeasible x := by
  rw [subdividedGraphProblem_isEdgeFeasible_iff]
  simp

/-- `gp.subdivLift σ src x` is primal-feasible for `gp.subdividedGraphProblem σ src` if and only if
`x` is primal-feasible for `gp`. -/
theorem subdivLift_isFeasible_iff (gp : GraphProblem V G X Ye) (σ : G.edgeSet → Bool × Bool)
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) (x : ∀ v, X v) :
    (gp.subdividedGraphProblem σ src).IsFeasible (gp.subdivLift σ src x) ↔ gp.IsFeasible x := by
  rw [GraphProblem.isFeasible_iff, GraphProblem.isFeasible_iff, subdivLift_isEdgeFeasible_iff]
  refine and_congr_right' ⟨fun h v ↦ h (Sum.inl v), fun h w ↦ ?_⟩
  cases w with | inl v => exact h v | inr _ => exact EReal.zero_ne_top

/-- Projection equivalence: `x` is feasible for `gp` if and only if it extends to a feasible vector
`z` of `gp.subdividedGraphProblem σ src`. -/
theorem exists_subdividedGraphProblem_isFeasible_iff (gp : GraphProblem V G X Ye)
    (σ : G.edgeSet → Bool × Bool) (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (x : ∀ v, X v) :
    (∃ z, (∀ v, z (Sum.inl v) = x v) ∧ (gp.subdividedGraphProblem σ src).IsFeasible z) ↔
      gp.IsFeasible x := by
  refine ⟨?_, fun hx ↦ ⟨gp.subdivLift σ src x, fun _ ↦ rfl,
    (subdivLift_isFeasible_iff gp σ src x).mpr hx⟩⟩
  rintro ⟨z, hproj, hz⟩
  rw [GraphProblem.isFeasible_iff, subdividedGraphProblem_isEdgeFeasible_iff] at hz
  rw [GraphProblem.isFeasible_iff, ← funext hproj]
  exact ⟨hz.1.1, fun v ↦ hz.2 (Sum.inl v)⟩

/-- Because subdivision nodes carry zero objective ($f = 0$, $g = 0$), the objective of
`gp.subdividedGraphProblem σ src` equals the objective of `gp` on `fun v ↦ z (Sum.inl v)`. -/
theorem subdividedGraphProblem_objective_eq [Fintype V] (gp : GraphProblem V G X Ye)
    (σ : G.edgeSet → Bool × Bool) [Fintype { e : G.edgeSet // (σ e).1 = true }]
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (z : ∀ w : SubdivVertex G σ, SubdivVar X Ye σ w) :
    (gp.subdividedGraphProblem σ src).objective z = gp.objective (fun v ↦ z (Sum.inl v)) := by
  rw [GraphProblem.objective_def, GraphProblem.objective_def, Fintype.sum_sum_type]
  simp [GraphProblem.subdividedGraphProblem]

/-- Global optimality characterization for `gp.subdividedGraphProblem σ src`. -/
theorem subdividedGraphProblem_isOptimal_iff [Fintype V] (gp : GraphProblem V G X Ye)
    (σ : G.edgeSet → Bool × Bool) [Fintype { e : G.edgeSet // (σ e).1 = true }]
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) })
    (z : ∀ w : SubdivVertex G σ, SubdivVar X Ye σ w) :
    (gp.subdividedGraphProblem σ src).IsOptimal z ↔
      (gp.subdividedGraphProblem σ src).IsEdgeFeasible z ∧
        gp.IsOptimal (fun v ↦ z (Sum.inl v)) := by
  rw [GraphProblem.isOptimal_iff, GraphProblem.isOptimal_iff]
  constructor
  · rintro ⟨hz_feas, hz_min⟩
    refine ⟨hz_feas, ((subdividedGraphProblem_isEdgeFeasible_iff gp σ src z).mp hz_feas).1,
      fun x' hx' ↦ ?_⟩
    simpa [subdividedGraphProblem_objective_eq] using
      hz_min (gp.subdivLift σ src x') ((subdivLift_isEdgeFeasible_iff gp σ src x').mpr hx')
  · rintro ⟨hz_feas, _, hx_min⟩
    refine ⟨hz_feas, fun z' hz' ↦ ?_⟩
    rw [subdividedGraphProblem_objective_eq, subdividedGraphProblem_objective_eq]
    exact hx_min _ (((subdividedGraphProblem_isEdgeFeasible_iff gp σ src z').mp hz').1)

/-- Bijective preservation of optimal solutions under `gp.subdivLift σ src`. -/
theorem subdivLift_isOptimal_iff [Fintype V] (gp : GraphProblem V G X Ye)
    (σ : G.edgeSet → Bool × Bool) [Fintype { e : G.edgeSet // (σ e).1 = true }]
    (src : ∀ e : G.edgeSet, { v : V // v ∈ (e : Sym2 V) }) (x : ∀ v, X v) :
    (gp.subdividedGraphProblem σ src).IsOptimal (gp.subdivLift σ src x) ↔ gp.IsOptimal x := by
  rw [subdividedGraphProblem_isOptimal_iff, subdivLift_isEdgeFeasible_iff]
  simp only [GraphProblem.subdivLift_inl]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((GraphProblem.isOptimal_iff gp x).mp h).1, h⟩⟩

end EdgeSubdivisionReformulation

end Papers.arxiv_2603_19417
