module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Exploration of Always $S$-Connected Temporal Graphs

This module defines the fundamental objects from Section 2 (`sec:prelims`) of Duncan Adamson and
Paul G. Spirakis, *Exploration of Always $S$-Connected Temporal Graphs* (`arXiv:2602.19657v1`):

## Main definitions

- `Papers.arxiv_2602_19657.TemporalGraph`: a finite sequence `Fin T → SimpleGraph V` of
  undirected snapshots over a common vertex type `V`.
- `Papers.arxiv_2602_19657.TemporalGraph.underlying`: the underlying static graph
  `⨆ t : Fin T, G t`.
- `Papers.arxiv_2602_19657.TemporalGraph.avgDegree`: average degree
  `(∑ v : V, deg_{U(G)}(v)) / |V|` of the underlying graph.
- `Papers.arxiv_2602_19657.TemporalGraph.IsAlwaysConnected`: every snapshot `G t` is connected.
- `Papers.arxiv_2602_19657.TemporalGraph.IsAlwaysSConnected`: every vertex is connected in every
  snapshot to at least one vertex in `S` (Definition at `main.tex:163-165`).
- `Papers.arxiv_2602_19657.TemporalWalk`: a temporal walk traversing at most one active edge per
  snapshot (equivalently, strictly increasing edge-snapshot steps with waiting allowed).
- `Papers.arxiv_2602_19657.TemporalGraph.IsExplorableFrom`,
  `Papers.arxiv_2602_19657.TemporalGraph.IsExplorableBy`,
  `Papers.arxiv_2602_19657.TemporalGraph.IsSingleAgentExplorable`: multi-agent and single-agent
  exploration predicates (Problem 1 `prob:exploration_problem_decide`, `main.tex:181-184`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

/-- A *temporal graph* on vertex type `V` with lifetime `T` is a sequence of `T` static simple
graphs (snapshots) `G 0, G 1, ..., G (T - 1)` over the common vertex set `V`. -/
@[nolint defsWithUnderscore]
abbrev TemporalGraph (V : Type u) (T : ℕ) := Fin T → SimpleGraph V

namespace TemporalGraph

variable {V : Type u} {T : ℕ}

/-- The *underlying static graph* `U(𝒢)` of a temporal graph `𝒢`, whose edge set is the union of
the edge sets of all snapshots `G t`. -/
@[expose, nolint defsWithUnderscore]
def underlying (G : TemporalGraph V T) : SimpleGraph V :=
  ⨆ t : Fin T, G t

/-- Adjacency in the underlying graph holds iff the edge is active in at least one snapshot. -/
theorem underlying_adj_iff (G : TemporalGraph V T) {u v : V} :
    G.underlying.Adj u v ↔ ∃ t : Fin T, (G t).Adj u v := by
  simp [underlying, SimpleGraph.iSup_adj]

/-- Every snapshot is a subgraph of the underlying graph. -/
theorem le_underlying (G : TemporalGraph V T) (t : Fin T) : G t ≤ G.underlying :=
  le_iSup G t

/-- The *average degree* `Δ` of a temporal graph `𝒢`, defined as
`(∑ v : V, deg_{U(𝒢)}(v)) / |V|`. -/
@[nolint defsWithUnderscore]
noncomputable def avgDegree [Fintype V] (G : TemporalGraph V T) : ℝ :=
  let _ : DecidableRel G.underlying.Adj := Classical.decRel _
  (∑ v : V, (G.underlying.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Sum of degrees in the underlying graph equals `Δ * |V|` when `V` is nonempty. -/
theorem sum_degree_underlying_eq [Fintype V] [Nonempty V] (G : TemporalGraph V T)
    [DecidableRel G.underlying.Adj] :
    (∑ v : V, (G.underlying.degree v : ℝ)) = G.avgDegree * (Fintype.card V : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold avgDegree
  rw [div_mul_cancel₀ _ hcard]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  simp only [SimpleGraph.degree]
  convert rfl

/-- The average degree of any temporal graph is nonnegative. -/
theorem avgDegree_nonneg [Fintype V] (G : TemporalGraph V T) : 0 ≤ G.avgDegree := by
  unfold avgDegree
  positivity

/-- Monotonicity of average degree under underlying-graph inclusion (across possibly different
lifetimes). -/
theorem avgDegree_mono [Fintype V] {T₁ T₂ : ℕ}
    {G₁ : TemporalGraph V T₁} {G₂ : TemporalGraph V T₂}
    (h : G₁.underlying ≤ G₂.underlying) : G₁.avgDegree ≤ G₂.avgDegree := by
  classical
  unfold avgDegree
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun v _ ↦ ?_
  exact Nat.cast_le.mpr (SimpleGraph.degree_le_of_le h)

/-- A temporal graph is *always connected* if every snapshot `G t` is connected. -/
@[nolint defsWithUnderscore]
def IsAlwaysConnected (G : TemporalGraph V T) : Prop :=
  ∀ t : Fin T, (G t).Connected

/-- Characterization of `IsAlwaysConnected`. -/
theorem isAlwaysConnected_iff (G : TemporalGraph V T) :
    G.IsAlwaysConnected ↔ ∀ t : Fin T, (G t).Connected := Iff.rfl

/-- Definition (Always $S$-Connected Temporal Graphs, `main.tex:163-165`):
a temporal graph `G` is *always `S`-connected* if, for every snapshot `t` and every vertex `v`,
there exists `u ∈ S` connected to `v` in `G t`. -/
@[nolint defsWithUnderscore]
def IsAlwaysSConnected (G : TemporalGraph V T) (S : Set V) : Prop :=
  ∀ t : Fin T, ∀ v : V, ∃ u ∈ S, (G t).Reachable u v

/-- Characterization of `IsAlwaysSConnected`. -/
theorem isAlwaysSConnected_iff (G : TemporalGraph V T) (S : Set V) :
    G.IsAlwaysSConnected S ↔ ∀ t : Fin T, ∀ v : V, ∃ u ∈ S, (G t).Reachable u v := Iff.rfl

/-- An always-connected temporal graph is always `S`-connected for any nonempty `S ⊆ V`. -/
theorem IsAlwaysConnected.isAlwaysSConnected {G : TemporalGraph V T} (h : G.IsAlwaysConnected)
    {S : Set V} (hS : S.Nonempty) : G.IsAlwaysSConnected S := by
  intro t v
  obtain ⟨u, hu⟩ := hS
  exact ⟨u, hu, (h t) u v⟩

/-- Monotonicity of `IsAlwaysSConnected` in the set `S`. -/
theorem IsAlwaysSConnected.mono_set {G : TemporalGraph V T} {S₁ S₂ : Set V}
    (h : G.IsAlwaysSConnected S₁) (hsub : S₁ ⊆ S₂) : G.IsAlwaysSConnected S₂ := by
  intro t v
  obtain ⟨u, hu, hr⟩ := h t v
  exact ⟨u, hsub hu, hr⟩

/-- If `G` is always `S`-connected and `T > 0` and `V` is nonempty, then `S` is nonempty. -/
theorem IsAlwaysSConnected.nonempty_set {G : TemporalGraph V T} {S : Set V}
    (h : G.IsAlwaysSConnected S) [Nonempty V] (hT : 0 < T) : S.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, hu, _⟩ := h ⟨0, hT⟩ v
  exact ⟨u, hu⟩

/-- Every isolated vertex of `U(G)` must lie in `S` when `G` is always `S`-connected and `T > 0`. -/
theorem IsAlwaysSConnected.mem_of_forall_not_adj {G : TemporalGraph V T} {S : Set V}
    (h : G.IsAlwaysSConnected S) (hT : 0 < T) {v : V} (hiso : ∀ w : V, ¬ G.underlying.Adj v w) :
    v ∈ S := by
  obtain ⟨u, hu, hr⟩ := h ⟨0, hT⟩ v
  have hrU : G.underlying.Reachable v u :=
    (hr.mono (G.le_underlying ⟨0, hT⟩)).symm
  obtain ⟨p⟩ := hrU
  cases p with
  | nil => exact hu
  | cons hadj _ => exact absurd hadj (hiso _)

/-- Restricting a temporal graph to the contiguous slice of snapshots `[a, a + L)`. -/
@[expose, nolint defsWithUnderscore]
def slice (G : TemporalGraph V T) (a L : ℕ) (h : a + L ≤ T) : TemporalGraph V L :=
  fun i ↦ G ⟨a + i.val, by omega⟩

/-- Evaluating a sliced temporal graph at snapshot `i` returns snapshot `a + i`. -/
theorem slice_apply (G : TemporalGraph V T) (a L : ℕ) (h : a + L ≤ T) (i : Fin L) :
    G.slice a L h i = G ⟨a + i.val, by omega⟩ :=
  rfl

/-- The underlying graph of a slice is a subgraph of the original underlying graph. -/
theorem underlying_slice_le (G : TemporalGraph V T) (a L : ℕ) (h : a + L ≤ T) :
    (G.slice a L h).underlying ≤ G.underlying := by
  intro u v huv
  rw [underlying_adj_iff] at huv ⊢
  obtain ⟨i, hi⟩ := huv
  exact ⟨⟨a + i.val, by omega⟩, hi⟩

/-- The average degree of a slice is at most the average degree of the full temporal graph. -/
theorem avgDegree_slice_le [Fintype V] (G : TemporalGraph V T) (a L : ℕ) (h : a + L ≤ T) :
    (G.slice a L h).avgDegree ≤ G.avgDegree :=
  avgDegree_mono (G.underlying_slice_le a L h)

/-- Slicing preserves `IsAlwaysConnected`. -/
theorem IsAlwaysConnected.slice {G : TemporalGraph V T} (hG : G.IsAlwaysConnected)
    (a L : ℕ) (h : a + L ≤ T) : (G.slice a L h).IsAlwaysConnected :=
  fun i ↦ hG ⟨a + i.val, by omega⟩

/-- Slicing preserves `IsAlwaysSConnected`. -/
theorem IsAlwaysSConnected.slice {G : TemporalGraph V T} {S : Set V}
    (hG : G.IsAlwaysSConnected S) (a L : ℕ) (h : a + L ≤ T) :
    (G.slice a L h).IsAlwaysSConnected S :=
  fun i v ↦ hG ⟨a + i.val, by omega⟩ v

/-- Taking a subsequence of snapshots `idx : Fin L → Fin T`. -/
@[expose, nolint defsWithUnderscore]
def subseq (G : TemporalGraph V T) {L : ℕ} (idx : Fin L → Fin T) : TemporalGraph V L :=
  fun i ↦ G (idx i)

/-- The induced temporal graph on a subset `A ⊆ V` of vertices. -/
@[expose, nolint defsWithUnderscore]
def induce (G : TemporalGraph V T) (A : Set V) : TemporalGraph A T :=
  fun t ↦ (G t).induce A

/-- The underlying graph of an induced temporal graph equals the induced underlying graph. -/
theorem underlying_induce (G : TemporalGraph V T) (A : Set V) :
    (G.induce A).underlying = G.underlying.induce A := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [underlying_adj_iff, induce]

/-- Every connected graph on at least `2` vertices has average degree at least `1`. -/
theorem one_le_avgDegree_of_connected [Fintype V] {G : TemporalGraph V T}
    (hconn : G.underlying.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ G.avgDegree := by
  classical
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  unfold avgDegree
  rw [one_le_div hpos]
  have hdeg : ∀ v : V, (1 : ℝ) ≤ (G.underlying.degree v : ℝ) := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
        (hall a).trans (hall b).symm
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ =>
      have h1 : 1 ≤ G.underlying.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
      exact_mod_cast h1
  calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, (G.underlying.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ hdeg v

/-- An always-connected temporal graph with `T > 0` and `|V| ≥ 2` has average degree `≥ 1`. -/
theorem IsAlwaysConnected.one_le_avgDegree [Fintype V] {G : TemporalGraph V T}
    (hG : G.IsAlwaysConnected) (hT : 0 < T) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ G.avgDegree := by
  apply one_le_avgDegree_of_connected _ hcard
  exact (hG ⟨0, hT⟩).mono (G.le_underlying ⟨0, hT⟩)

end TemporalGraph

/-- A *temporal walk* in a temporal graph `G : TemporalGraph V T`, represented by its vertex
trajectory `pos : Fin (T + 1) → V` across snapshots `0, ..., T - 1`. At each snapshot `t`, the
agent either waits (`pos t.succ = pos t.castSucc`) or traverses a single active edge
`(G t).Adj (pos t.castSucc) (pos t.succ)`. This is in 1-to-1 correspondence with a starting vertex
together with a strictly increasing sequence of active edge-snapshot steps (`main.tex:171-177`). -/
@[ext]
structure TemporalWalk {V : Type u} {T : ℕ} (G : TemporalGraph V T) where
  /-- Vertex occupied at each time step `0, 1, ..., T`. -/
  pos : Fin (T + 1) → V
  /-- At each snapshot `t`, the walk either stays put or crosses an edge active in `G t`. -/
  step : ∀ t : Fin T, pos t.succ = pos t.castSucc ∨ (G t).Adj (pos t.castSucc) (pos t.succ)

attribute [nolint defsWithUnderscore] TemporalWalk.pos

namespace TemporalWalk

variable {V : Type u} {T : ℕ} {G : TemporalGraph V T}

/-- The starting vertex of a temporal walk. -/
@[expose, nolint defsWithUnderscore]
def start (w : TemporalWalk G) : V := w.pos 0

/-- The starting vertex of a temporal walk is its position at time `0`. -/
theorem start_eq_pos_zero (w : TemporalWalk G) : w.start = w.pos 0 :=
  rfl

/-- The ending vertex of a temporal walk. -/
@[expose, nolint defsWithUnderscore]
def finish (w : TemporalWalk G) : V := w.pos (Fin.last T)

/-- The set of vertices visited by a temporal walk. -/
@[expose, nolint defsWithUnderscore]
def visited (w : TemporalWalk G) : Set V := Set.range w.pos

/-- Predicate that a temporal walk visits vertex `v`. -/
@[expose, nolint defsWithUnderscore]
def Visits (w : TemporalWalk G) (v : V) : Prop := v ∈ w.visited

/-- The starting vertex is visited. -/
theorem start_mem_visited (w : TemporalWalk G) : w.start ∈ w.visited :=
  ⟨0, rfl⟩

/-- The finishing vertex is visited. -/
theorem finish_mem_visited (w : TemporalWalk G) : w.finish ∈ w.visited :=
  ⟨Fin.last T, rfl⟩

/-- The stationary temporal walk that remains at `v` for all snapshots. -/
@[nolint defsWithUnderscore]
def stay (G : TemporalGraph V T) (v : V) : TemporalWalk G where
  pos := fun _ ↦ v
  step := fun _ ↦ Or.inl rfl

@[simp]
theorem stay_start (G : TemporalGraph V T) (v : V) : (stay G v).start = v := by
  simp [stay, start]

@[simp]
theorem stay_finish (G : TemporalGraph V T) (v : V) : (stay G v).finish = v := by
  simp [stay, finish]

@[simp]
theorem stay_pos (G : TemporalGraph V T) (v : V) (i : Fin (T + 1)) :
    (stay G v).pos i = v := by
  simp [stay]

/-- The stationary walk visits `{v}`. -/
theorem stay_visited (G : TemporalGraph V T) (v : V) : (stay G v).visited = {v} := by
  ext x
  simp [visited, stay, eq_comm]

/-- A temporal walk on a single snapshot `G : TemporalGraph V 1` crossing an edge `(u, v)`. -/
@[nolint defsWithUnderscore]
def singleEdge {G : TemporalGraph V 1} {u v : V} (h : (G 0).Adj u v) : TemporalWalk G where
  pos := fun i ↦ if i.val = 0 then u else v
  step := fun t ↦ by
    have ht : t = 0 := Fin.ext (by omega)
    subst ht
    exact Or.inr h

/-- Extending a temporal walk from a lifetime-`T₁` prefix and a lifetime-`T₂` suffix
whose endpoints match, yielding a walk on `T₁ + T₂` snapshots. -/
@[nolint defsWithUnderscore]
def append {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)}
    (w₁ : TemporalWalk (G.slice 0 T₁ (by omega)))
    (w₂ : TemporalWalk (G.slice T₁ T₂ (by omega)))
    (hmatch : w₁.finish = w₂.start) : TemporalWalk G where
  pos := fun i ↦
    if h : i.val ≤ T₁ then
      w₁.pos ⟨i.val, by omega⟩
    else
      w₂.pos ⟨i.val - T₁, by omega⟩
  step := fun t ↦ by
    by_cases ht : t.val < T₁
    · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
      have h2 : t.succ.val ≤ T₁ := by simp; omega
      simp only [h1, h2, dite_true]
      have hs := w₁.step ⟨t.val, ht⟩
      have hG : G.slice 0 T₁ (by omega) ⟨t.val, ht⟩ = G t := by
        simp [TemporalGraph.slice]
      rw [hG] at hs
      simpa [Fin.castSucc, Fin.succ] using hs
    · have h2 : ¬ t.succ.val ≤ T₁ := by simp; omega
      have hlt2 : t.val - T₁ < T₂ := by omega
      let t₂ : Fin T₂ := ⟨t.val - T₁, hlt2⟩
      have hs := w₂.step t₂
      have hG : G.slice T₁ T₂ (by omega) t₂ = G t := by
        simp only [TemporalGraph.slice, t₂]
        congr 1
        exact Fin.ext (by simp; omega)
      rw [hG] at hs
      by_cases hteq : t.val = T₁
      · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
        simp only [h1, h2, dite_true, dite_false]
        have hcast : w₁.pos ⟨t.castSucc.val, by simp; omega⟩ = w₂.pos t₂.castSucc := by
          have ha : (⟨t.castSucc.val, by simp; omega⟩ : Fin (T₁ + 1)) = Fin.last T₁ :=
            Fin.ext (by simp [hteq])
          have hb : t₂.castSucc = 0 := Fin.ext (by simp [t₂, hteq])
          rw [ha, hb]
          exact hmatch
        have hsucc : (⟨t.succ.val - T₁, by omega⟩ : Fin (T₂ + 1)) = t₂.succ :=
          Fin.ext (by simp [t₂, hteq])
        rw [hcast, hsucc]
        exact hs
      · have h1 : ¬ t.castSucc.val ≤ T₁ := by simp; omega
        simp only [h1, h2, dite_false]
        have hcast : (⟨t.castSucc.val - T₁, by omega⟩ : Fin (T₂ + 1)) = t₂.castSucc :=
          Fin.ext (by simp [t₂])
        have hsucc : (⟨t.succ.val - T₁, by omega⟩ : Fin (T₂ + 1)) = t₂.succ :=
          Fin.ext (by simp [t₂]; omega)
        rw [hcast, hsucc]
        exact hs

/-- Start vertex of an appended temporal walk. -/
theorem append_start {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)}
    (w₁ : TemporalWalk (G.slice 0 T₁ (by omega)))
    (w₂ : TemporalWalk (G.slice T₁ T₂ (by omega)))
    (hmatch : w₁.finish = w₂.start) :
    (append w₁ w₂ hmatch).start = w₁.start := by
  simp [start, append]

/-- Finish vertex of an appended temporal walk. -/
theorem append_finish {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)}
    (w₁ : TemporalWalk (G.slice 0 T₁ (by omega)))
    (w₂ : TemporalWalk (G.slice T₁ T₂ (by omega)))
    (hmatch : w₁.finish = w₂.start) :
    (append w₁ w₂ hmatch).finish = w₂.finish := by
  simp only [finish, append, Fin.val_last]
  split_ifs with h
  · have hT₂ : T₂ = 0 := by omega
    subst hT₂
    have h1 : (⟨T₁ + 0, by omega⟩ : Fin (T₁ + 1)) = Fin.last T₁ := Fin.ext (by simp)
    rw [h1]
    exact hmatch
  · congr 1
    exact Fin.ext (by simp)

/-- Vertices visited by the first part are visited by the appended walk. -/
theorem visited_left_subset_append {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)}
    (w₁ : TemporalWalk (G.slice 0 T₁ (by omega)))
    (w₂ : TemporalWalk (G.slice T₁ T₂ (by omega)))
    (hmatch : w₁.finish = w₂.start) :
    w₁.visited ⊆ (append w₁ w₂ hmatch).visited := by
  rintro v ⟨i, rfl⟩
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  have hi : i.val ≤ T₁ := Nat.le_of_lt_succ i.isLt
  simp [append, hi]

/-- Vertices visited by the second part are visited by the appended walk. -/
theorem visited_right_subset_append {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)}
    (w₁ : TemporalWalk (G.slice 0 T₁ (by omega)))
    (w₂ : TemporalWalk (G.slice T₁ T₂ (by omega)))
    (hmatch : w₁.finish = w₂.start) :
    w₂.visited ⊆ (append w₁ w₂ hmatch).visited := by
  rintro v ⟨i, rfl⟩
  by_cases hi : i.val = 0
  · refine ⟨⟨T₁, by omega⟩, ?_⟩
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp only [append, le_refl, dite_true]
    have hlast : (⟨T₁, by omega⟩ : Fin (T₁ + 1)) = Fin.last T₁ := Fin.ext (by simp)
    rw [hlast]
    exact hmatch
  · refine ⟨⟨T₁ + i.val, by omega⟩, ?_⟩
    have hgt : ¬ T₁ + i.val ≤ T₁ := by omega
    simp only [append, hgt, dite_false]
    congr 1
    exact Fin.ext (by simp)

/-- Lifting a walk from a slice `[a, a + L)` to the full temporal graph `G` by waiting at
`w.start` before `a` and waiting at `w.finish` after `a + L`. -/
@[nolint defsWithUnderscore]
def liftSlice {a L : ℕ} (h : a + L ≤ T) (w : TemporalWalk (G.slice a L h)) :
    TemporalWalk G where
  pos := fun i ↦
    if h1 : i.val ≤ a then
      w.start
    else if h2 : i.val ≤ a + L then
      w.pos ⟨i.val - a, by omega⟩
    else
      w.finish
  step := fun t ↦ by
    by_cases hlt : t.val < a
    · have h1 : t.castSucc.val ≤ a := by simp; omega
      have h2 : t.succ.val ≤ a := by simp; omega
      simp only [h1, h2, dite_true]
      exact Or.inl trivial
    · by_cases hge : a + L ≤ t.val
      · have h2 : ¬ t.succ.val ≤ a := by simp; omega
        have h3 : ¬ t.succ.val ≤ a + L := by simp; omega
        by_cases heq : t.val = a + L
        · by_cases hL : L = 0
          · have ha1 : t.castSucc.val ≤ a := by simp [heq, hL]
            simp only [ha1, h2, h3, dite_true, dite_false]
            left
            have h0 : (0 : Fin (L + 1)) = Fin.last L := Fin.ext (by simp [hL])
            simp [start, finish, h0]
          · have ha1 : ¬ t.castSucc.val ≤ a := by simp [heq]; omega
            have ha2 : t.castSucc.val ≤ a + L := by simp [heq]
            simp only [ha1, ha2, h2, h3, dite_true, dite_false]
            left
            have hlast : (⟨t.castSucc.val - a, by simp [heq]⟩ : Fin (L + 1)) =
                Fin.last L := Fin.ext (by simp [heq])
            rw [hlast]
            rfl
        · have ha1 : ¬ t.castSucc.val ≤ a := by simp; omega
          have ha2 : ¬ t.castSucc.val ≤ a + L := by simp; omega
          simp only [ha1, ha2, h2, h3, dite_false]
          exact Or.inl trivial
      · have h2 : ¬ t.succ.val ≤ a := by simp; omega
        have h3 : t.succ.val ≤ a + L := by simp; omega
        have hltL : t.val - a < L := by omega
        let t' : Fin L := ⟨t.val - a, hltL⟩
        have hs := w.step t'
        have hG : G.slice a L h t' = G t := by
          simp only [TemporalGraph.slice, t']
          congr 1
          exact Fin.ext (by simp; omega)
        rw [hG] at hs
        by_cases heq : t.val = a
        · have h1 : t.castSucc.val ≤ a := by simp [heq]
          simp only [h1, h2, h3, dite_true, dite_false]
          have hc : w.start = w.pos t'.castSucc := by
            simp only [start]
            congr 1
            exact Fin.ext (by simp [t', heq])
          have hsucc : (⟨t.succ.val - a, by omega⟩ : Fin (L + 1)) = t'.succ :=
            Fin.ext (by simp [t', heq])
          rw [hc, hsucc]
          exact hs
        · have h1 : ¬ t.castSucc.val ≤ a := by simp; omega
          have h4 : t.castSucc.val ≤ a + L := by simp; omega
          simp only [h1, h4, h2, h3, dite_true, dite_false]
          have hcast : (⟨t.castSucc.val - a, by omega⟩ : Fin (L + 1)) = t'.castSucc :=
            Fin.ext (by simp [t'])
          have hsucc : (⟨t.succ.val - a, by omega⟩ : Fin (L + 1)) = t'.succ :=
            Fin.ext (by simp [t']; omega)
          rw [hcast, hsucc]
          exact hs

/-- Start vertex of a lifted slice walk. -/
theorem liftSlice_start {a L : ℕ} (h : a + L ≤ T) (w : TemporalWalk (G.slice a L h)) :
    (liftSlice h w).start = w.start := by
  simp only [start, liftSlice, Fin.val_zero, Nat.zero_le]
  exact congrArg w.pos rfl

/-- Finish vertex of a lifted slice walk. -/
theorem liftSlice_finish {a L : ℕ} (h : a + L ≤ T) (w : TemporalWalk (G.slice a L h)) :
    (liftSlice h w).finish = w.finish := by
  simp only [finish, liftSlice, Fin.val_last]
  split_ifs with h1 h2
  · have hL : L = 0 := by omega
    have h0 : (0 : Fin (L + 1)) = Fin.last L := Fin.ext (by simp [hL])
    simp [start, h0]
  · exact congrArg w.pos (Fin.ext (by simp; omega))
  · rfl

/-- Vertices visited by a slice walk are visited by its lifted walk. -/
theorem visited_subset_liftSlice {a L : ℕ} (h : a + L ≤ T) (w : TemporalWalk (G.slice a L h)) :
    w.visited ⊆ (liftSlice h w).visited := by
  rintro v ⟨i, rfl⟩
  by_cases hi : i.val = 0
  · refine ⟨⟨a, by omega⟩, ?_⟩
    have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp [liftSlice, start]
  · refine ⟨⟨a + i.val, by omega⟩, ?_⟩
    have h1 : ¬ a + i.val ≤ a := by omega
    have h2 : a + i.val ≤ a + L := by omega
    simp only [liftSlice, h1, h2, dite_false, dite_true]
    congr 1
    exact Fin.ext (by simp)

private noncomputable def countBefore {L : ℕ} (idx : Fin L → Fin T) (k : ℕ) : Fin (L + 1) :=
  let _ := Classical.decPred (fun j : Fin L ↦ (idx j).val < k)
  ⟨(Finset.univ.filter fun j : Fin L ↦ (idx j).val < k).card, by
    have hle : (Finset.univ.filter fun j : Fin L ↦ (idx j).val < k).card ≤ L := by
      calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = L := Fintype.card_fin L
    omega⟩

/-- Lifting a walk from a strictly increasing subsequence of snapshots `idx : Fin L → Fin T`
to the full temporal graph `G`. -/
@[nolint defsWithUnderscore]
noncomputable def liftSubseq {L : ℕ} {idx : Fin L → Fin T} (hmono : StrictMono idx)
    (w : TemporalWalk (G.subseq idx)) : TemporalWalk G where
  pos := fun i ↦ w.pos (countBefore idx i.val)
  step := fun t ↦ by
    classical
    by_cases hex : ∃ j : Fin L, idx j = t
    · obtain ⟨j₀, hj₀⟩ := hex
      have hS₁_eq : (Finset.univ.filter fun j : Fin L ↦ (idx j).val < t.val) =
          Finset.univ.filter fun j : Fin L ↦ j.val < j₀.val := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : j < j₀ ↔ idx j < idx j₀ := hmono.lt_iff_lt.symm
        rw [← hj₀]
        exact hlt.symm
      have hS₂_eq : (Finset.univ.filter fun j : Fin L ↦ (idx j).val < t.val + 1) =
          insert j₀ (Finset.univ.filter fun j : Fin L ↦ (idx j).val < t.val) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_cases hlt : (idx j).val < t.val
          · exact Or.inr hlt
          · left
            exact hmono.injective (Fin.ext (by rw [hj₀]; omega))
        · rintro (rfl | hlt)
          · rw [hj₀]; omega
          · omega
      have hj₀_not : j₀ ∉ Finset.univ.filter fun j : Fin L ↦ (idx j).val < t.val := by
        simp [hj₀]
      have hcard₁ : (Finset.univ.filter fun j : Fin L ↦ (idx j).val < t.val).card = j₀.val := by
        rw [hS₁_eq]
        have hbij : (Finset.univ.filter fun j : Fin L ↦ j.val < j₀.val).card =
            (Finset.range j₀.val).card := by
          refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro a _ b _ hab
            exact Fin.ext hab
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨⟨m, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hm
        rw [hbij, Finset.card_range]
      have hcard₂ : (Finset.univ.filter fun j : Fin L ↦ (idx j).val < t.val + 1).card =
          j₀.val + 1 := by
        rw [hS₂_eq, Finset.card_insert_of_notMem hj₀_not, hcard₁]
      have h1 : countBefore idx t.castSucc.val = j₀.castSucc := by
        apply Fin.ext
        simpa [countBefore, Fin.val_castSucc] using hcard₁
      have h2 : countBefore idx t.succ.val = j₀.succ := by
        apply Fin.ext
        simpa [countBefore, Fin.val_succ] using hcard₂
      rw [h1, h2, ← hj₀]
      exact w.step j₀
    · left
      congr 1
      apply Fin.ext
      simp only [countBefore, Fin.val_succ, Fin.val_castSucc]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        have hne : (idx j).val ≠ t.val := fun heq ↦ hex ⟨j, Fin.ext heq⟩
        omega
      · intro hj; omega

/-- Start vertex of a lifted subsequence walk. -/
theorem liftSubseq_start {L : ℕ} {idx : Fin L → Fin T} (hmono : StrictMono idx)
    (w : TemporalWalk (G.subseq idx)) : (liftSubseq hmono w).start = w.start := by
  classical
  simp only [start, liftSubseq]
  exact congrArg w.pos (Fin.ext (by simp [countBefore]))

/-- Finish vertex of a lifted subsequence walk. -/
theorem liftSubseq_finish {L : ℕ} {idx : Fin L → Fin T} (hmono : StrictMono idx)
    (w : TemporalWalk (G.subseq idx)) : (liftSubseq hmono w).finish = w.finish := by
  classical
  simp only [finish, liftSubseq]
  exact congrArg w.pos (Fin.ext (by simp [countBefore]))

/-- Lifting a walk from an induced temporal graph `G.induce A` back to `G`. -/
@[nolint defsWithUnderscore]
def liftInduce {A : Set V} (w : TemporalWalk (G.induce A)) : TemporalWalk G where
  pos := fun i ↦ (w.pos i).val
  step := fun t ↦ by
    rcases w.step t with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr h

/-- Start vertex of an induced-subgraph lifted walk. -/
theorem liftInduce_start {A : Set V} (w : TemporalWalk (G.induce A)) :
    (liftInduce w).start = (w.start).val := by rfl

/-- Finish vertex of an induced-subgraph lifted walk. -/
theorem liftInduce_finish {A : Set V} (w : TemporalWalk (G.induce A)) :
    (liftInduce w).finish = (w.finish).val := by rfl

/-- Vertices visited by an induced-subgraph lifted walk. -/
theorem mem_visited_liftInduce_iff {A : Set V} (w : TemporalWalk (G.induce A)) {v : V} :
    v ∈ (liftInduce w).visited ↔ ∃ hv : v ∈ A, ⟨v, hv⟩ ∈ w.visited := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(w.pos i).property, i, rfl⟩
  · rintro ⟨hv, i, hi⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- Mapping a temporal walk along a pointwise subgraph inequality `G₁ ≤ G₂`. -/
@[nolint defsWithUnderscore]
def mapLe {G₁ G₂ : TemporalGraph V T} (hle : ∀ t, G₁ t ≤ G₂ t)
    (w : TemporalWalk G₁) : TemporalWalk G₂ where
  pos := w.pos
  step := fun t ↦ (w.step t).imp_right fun hadj ↦ hle t hadj

@[simp]
theorem mapLe_pos {G₁ G₂ : TemporalGraph V T} (hle : ∀ t, G₁ t ≤ G₂ t)
    (w : TemporalWalk G₁) (i : Fin (T + 1)) : (mapLe hle w).pos i = w.pos i := by rfl

@[simp]
theorem mapLe_start {G₁ G₂ : TemporalGraph V T} (hle : ∀ t, G₁ t ≤ G₂ t)
    (w : TemporalWalk G₁) : (mapLe hle w).start = w.start := by rfl

@[simp]
theorem mapLe_finish {G₁ G₂ : TemporalGraph V T} (hle : ∀ t, G₁ t ≤ G₂ t)
    (w : TemporalWalk G₁) : (mapLe hle w).finish = w.finish := by rfl

@[simp]
theorem mapLe_visited {G₁ G₂ : TemporalGraph V T} (hle : ∀ t, G₁ t ≤ G₂ t)
    (w : TemporalWalk G₁) : (mapLe hle w).visited = w.visited := by rfl

/-- Every vertex visited by a temporal walk lies in the connected component of its start vertex in
the underlying graph `U(G)`. -/
theorem reachable_underlying_of_mem_visited (w : TemporalWalk G) {v : V}
    (hv : v ∈ w.visited) : G.underlying.Reachable w.start v := by
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := w.step ⟨k, by omega⟩
    have hc : (⟨k, by omega⟩ : Fin T).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
    have hs : (⟨k, by omega⟩ : Fin T).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
    rw [hc, hs] at hstep
    rcases hstep with heq | hadj
    · rw [heq]; exact hprev
    · exact hprev.trans (G.le_underlying ⟨k, by omega⟩ hadj).reachable

/-- Every temporal walk visits at most the size of the connected component of its start vertex in
the underlying graph. -/
theorem ncard_visited_le_connectedComponent [Finite V] (w : TemporalWalk G) :
    w.visited.ncard ≤ (G.underlying.connectedComponentMk w.start).supp.ncard := by
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro v hv
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact (w.reachable_underlying_of_mem_visited hv).symm

/-- Reindexing a temporal walk along a lifetime equality `T₁ = T₂`. -/
@[nolint defsWithUnderscore]
def castLifetime {T₁ T₂ : ℕ} (h : T₁ = T₂) {G : TemporalGraph V T₁}
    (w : TemporalWalk G) : TemporalWalk (h ▸ G) := by
  subst h
  exact w

/-- Restricting a temporal walk on `G` to a slice `[a, a + L)`. -/
@[nolint defsWithUnderscore]
def restrictSlice {a L : ℕ} (h : a + L ≤ T) (w : TemporalWalk G) :
    TemporalWalk (G.slice a L h) where
  pos := fun i ↦ w.pos ⟨a + i.val, by omega⟩
  step := fun t ↦ by
    have hs := w.step ⟨a + t.val, by omega⟩
    have h1 : (⟨a + t.val, by omega⟩ : Fin T).castSucc = ⟨a + t.castSucc.val, by omega⟩ :=
      Fin.ext (by simp)
    have h2 : (⟨a + t.val, by omega⟩ : Fin T).succ = ⟨a + t.succ.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h1, h2] at hs
    exact hs

end TemporalWalk

namespace TemporalGraph

variable {V : Type u} {T : ℕ}

/-- Existence of a temporal walk from `u` to `v` in `G`. -/
@[nolint defsWithUnderscore]
def HasTemporalWalk (G : TemporalGraph V T) (u v : V) : Prop :=
  ∃ w : TemporalWalk G, w.start = u ∧ w.finish = v

/-- Characterization of `HasTemporalWalk`. -/
theorem hasTemporalWalk_iff (G : TemporalGraph V T) (u v : V) :
    G.HasTemporalWalk u v ↔ ∃ w : TemporalWalk G, w.start = u ∧ w.finish = v := Iff.rfl

/-- Reflexivity of temporal reachability (stationary walk). -/
theorem hasTemporalWalk_refl (G : TemporalGraph V T) (v : V) : G.HasTemporalWalk v v :=
  ⟨TemporalWalk.stay G v, TemporalWalk.stay_start G v, TemporalWalk.stay_finish G v⟩

/-- Concatenating temporal reachability across two consecutive slices. -/
theorem hasTemporalWalk_append {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)} {u v z : V}
    (h1 : (G.slice 0 T₁ (by omega)).HasTemporalWalk u v)
    (h2 : (G.slice T₁ T₂ (by omega)).HasTemporalWalk v z) :
    G.HasTemporalWalk u z := by
  obtain ⟨w₁, hs₁, hf₁⟩ := h1
  obtain ⟨w₂, hs₂, hf₂⟩ := h2
  refine ⟨TemporalWalk.append w₁ w₂ (hf₁.trans hs₂.symm), ?_, ?_⟩
  · rw [TemporalWalk.append_start, hs₁]
  · rw [TemporalWalk.append_finish, hf₂]

/-- Lifting temporal reachability from a slice `[a, a + L)` to `G`. -/
theorem hasTemporalWalk_of_slice {G : TemporalGraph V T} {a L : ℕ} (h : a + L ≤ T) {u v : V}
    (hw : (G.slice a L h).HasTemporalWalk u v) : G.HasTemporalWalk u v := by
  obtain ⟨w, hs, hf⟩ := hw
  exact ⟨TemporalWalk.liftSlice h w, (TemporalWalk.liftSlice_start h w).trans hs,
    (TemporalWalk.liftSlice_finish h w).trans hf⟩

/-- Problem 1 (`prob:exploration_problem_decide`, `main.tex:181-184`):
a subset `X ⊆ V` is *explorable from* starting set `S` if there is a family of temporal walks,
one starting at each vertex `s ∈ S`, whose union of visited vertices covers `X`. -/
@[nolint defsWithUnderscore]
def IsExplorableFrom (G : TemporalGraph V T) (S X : Set V) : Prop :=
  ∃ walks : S → TemporalWalk G,
    (∀ s : S, (walks s).start = s.val) ∧
    ∀ v ∈ X, ∃ s : S, v ∈ (walks s).visited

/-- Characterization of `IsExplorableFrom`. -/
theorem isExplorableFrom_iff (G : TemporalGraph V T) (S X : Set V) :
    G.IsExplorableFrom S X ↔
      ∃ walks : S → TemporalWalk G,
        (∀ s : S, (walks s).start = s.val) ∧
        ∀ v ∈ X, ∃ s : S, v ∈ (walks s).visited := Iff.rfl

/-- Stronger exploration predicate where agents start on `S` and also return to their starting
vertices in `S` at time `T` (the invariant maintained across epochs in Section 3). -/
@[nolint defsWithUnderscore]
def IsExplorableReturning (G : TemporalGraph V T) (S X : Set V) : Prop :=
  ∃ walks : S → TemporalWalk G,
    (∀ s : S, (walks s).start = s.val ∧ (walks s).finish = s.val) ∧
    ∀ v ∈ X, ∃ s : S, v ∈ (walks s).visited

/-- Characterization of `IsExplorableReturning`. -/
theorem isExplorableReturning_iff (G : TemporalGraph V T) (S X : Set V) :
    G.IsExplorableReturning S X ↔
      ∃ walks : S → TemporalWalk G,
        (∀ s : S, (walks s).start = s.val ∧ (walks s).finish = s.val) ∧
        ∀ v ∈ X, ∃ s : S, v ∈ (walks s).visited := Iff.rfl

/-- Returning exploration implies standard exploration. -/
theorem IsExplorableReturning.isExplorableFrom {G : TemporalGraph V T} {S X : Set V}
    (h : G.IsExplorableReturning S X) : G.IsExplorableFrom S X := by
  obtain ⟨walks, hsf, hcov⟩ := h
  exact ⟨walks, fun s ↦ (hsf s).1, hcov⟩

/-- `G` is explorable by `k` agents (from some set of at most `k` starting vertices) if there
exist `k` temporal walks covering all of `V`. -/
@[nolint defsWithUnderscore]
def IsExplorableBy (G : TemporalGraph V T) (k : ℕ) : Prop :=
  ∃ walks : Fin k → TemporalWalk G, ∀ v : V, ∃ i : Fin k, v ∈ (walks i).visited

/-- Characterization of `IsExplorableBy`. -/
theorem isExplorableBy_iff (G : TemporalGraph V T) (k : ℕ) :
    G.IsExplorableBy k ↔
      ∃ walks : Fin k → TemporalWalk G, ∀ v : V, ∃ i : Fin k, v ∈ (walks i).visited := Iff.rfl

/-- `G` is explorable by a single agent starting from any chosen vertex `v₀ : V`. -/
@[nolint defsWithUnderscore]
def IsSingleAgentExplorableFrom (G : TemporalGraph V T) (v₀ : V) : Prop :=
  ∃ w : TemporalWalk G, w.start = v₀ ∧ ∀ v : V, v ∈ w.visited

/-- Characterization of `IsSingleAgentExplorableFrom`. -/
theorem isSingleAgentExplorableFrom_iff (G : TemporalGraph V T) (v₀ : V) :
    G.IsSingleAgentExplorableFrom v₀ ↔
      ∃ w : TemporalWalk G, w.start = v₀ ∧ ∀ v : V, v ∈ w.visited := Iff.rfl

/-- `G` is explorable by a single agent from every starting vertex `v₀ : V`. -/
@[nolint defsWithUnderscore]
def IsSingleAgentExplorable (G : TemporalGraph V T) : Prop :=
  ∀ v₀ : V, G.IsSingleAgentExplorableFrom v₀

/-- Characterization of `IsSingleAgentExplorable`. -/
theorem isSingleAgentExplorable_iff (G : TemporalGraph V T) :
    G.IsSingleAgentExplorable ↔ ∀ v₀ : V, G.IsSingleAgentExplorableFrom v₀ := Iff.rfl

/-- Single-agent exploration from any starting vertex implies `IsExplorableBy G 1` when `V` is
nonempty. -/
theorem IsSingleAgentExplorable.isExplorableBy_one [Nonempty V] {G : TemporalGraph V T}
    (h : G.IsSingleAgentExplorable) : G.IsExplorableBy 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w, _, hcov⟩ := h v₀
  exact ⟨fun _ ↦ w, fun v ↦ ⟨0, hcov v⟩⟩

/-- Exploration from a finite set `S` of cardinality `≤ k` implies `IsExplorableBy G k`. -/
theorem IsExplorableFrom.isExplorableBy {G : TemporalGraph V T} {S : Finset V} {k : ℕ}
    (hcard : S.card ≤ k) (hS : S.Nonempty) (hexp : G.IsExplorableFrom (S : Set V) Set.univ) :
    G.IsExplorableBy k := by
  obtain ⟨walks, _, hcov⟩ := hexp
  have heq : Fintype.card {x // x ∈ (S : Set V)} = S.card := by
    simp
  let e : Fin S.card ≃ {x // x ∈ (S : Set V)} := (Fintype.equivFinOfCardEq heq).symm
  obtain ⟨s₀, hs₀⟩ := hS
  refine ⟨fun i ↦ if hi : i.val < S.card then walks (e ⟨i.val, hi⟩)
    else walks ⟨s₀, hs₀⟩, fun v ↦ ?_⟩
  obtain ⟨s, hs⟩ := hcov v (Set.mem_univ v)
  let j := e.symm s
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, ?_⟩
  simp only [j.isLt, dite_true]
  simpa [j] using hs

/-- Composing two returning explorations across consecutive slices explores the union `X₁ ∪ X₂`. -/
theorem isExplorableReturning_append {T₁ T₂ : ℕ} {G : TemporalGraph V (T₁ + T₂)} {S X₁ X₂ : Set V}
    (h1 : (G.slice 0 T₁ (by omega)).IsExplorableReturning S X₁)
    (h2 : (G.slice T₁ T₂ (by omega)).IsExplorableReturning S X₂) :
    G.IsExplorableReturning S (X₁ ∪ X₂) := by
  obtain ⟨w₁, hsf₁, hcov₁⟩ := h1
  obtain ⟨w₂, hsf₂, hcov₂⟩ := h2
  refine ⟨fun s ↦ TemporalWalk.append (w₁ s) (w₂ s) ((hsf₁ s).2.trans (hsf₂ s).1.symm),
    fun s ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · rw [TemporalWalk.append_start, (hsf₁ s).1]
  · rw [TemporalWalk.append_finish, (hsf₂ s).2]
  · rcases hv with hv₁ | hv₂
    · obtain ⟨s, hs⟩ := hcov₁ v hv₁
      exact ⟨s, TemporalWalk.visited_left_subset_append _ _ _ hs⟩
    · obtain ⟨s, hs⟩ := hcov₂ v hv₂
      exact ⟨s, TemporalWalk.visited_right_subset_append _ _ _ hs⟩

/-- Lifting a returning exploration from a slice `[a, a + L)` to `G`. -/
theorem isExplorableReturning_of_slice {G : TemporalGraph V T} {a L : ℕ} (h : a + L ≤ T)
    {S X : Set V} (hexp : (G.slice a L h).IsExplorableReturning S X) :
    G.IsExplorableReturning S X := by
  obtain ⟨walks, hsf, hcov⟩ := hexp
  refine ⟨fun s ↦ TemporalWalk.liftSlice h (walks s), fun s ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · rw [TemporalWalk.liftSlice_start, (hsf s).1]
  · rw [TemporalWalk.liftSlice_finish, (hsf s).2]
  · obtain ⟨s, hs⟩ := hcov v hv
    exact ⟨s, TemporalWalk.visited_subset_liftSlice h (walks s) hs⟩

/-- Lifting a single-agent exploration from a prefix slice `[0, L)` to `G`. -/
theorem isSingleAgentExplorable_of_le {G : TemporalGraph V T} {L : ℕ} (h : L ≤ T)
    (hexp : (G.slice 0 L (by omega)).IsSingleAgentExplorable) :
    G.IsSingleAgentExplorable := by
  intro v₀
  obtain ⟨w, hstart, hcov⟩ := hexp v₀
  refine ⟨TemporalWalk.liftSlice (by omega : 0 + L ≤ T) w, ?_, fun v ↦ ?_⟩
  · rw [TemporalWalk.liftSlice_start, hstart]
  · exact TemporalWalk.visited_subset_liftSlice _ w (hcov v)

/-- Monotonicity of `IsExplorableReturning` under subset inclusion on `X`. -/
theorem IsExplorableReturning.mono_target {G : TemporalGraph V T} {S X₁ X₂ : Set V}
    (h : G.IsExplorableReturning S X₂) (hsub : X₁ ⊆ X₂) : G.IsExplorableReturning S X₁ := by
  obtain ⟨w, hsf, hcov⟩ := h
  exact ⟨w, hsf, fun v hv ↦ hcov v (hsub hv)⟩

/-- Any temporal graph trivially returning-explores `S` (or any subset of `S`) in any lifetime
`T`. -/
theorem isExplorableReturning_subset_start (G : TemporalGraph V T) (S : Set V) :
    G.IsExplorableReturning S S :=
  ⟨fun s ↦ TemporalWalk.stay G s.val,
    fun s ↦ ⟨TemporalWalk.stay_start G s.val, TemporalWalk.stay_finish G s.val⟩,
    fun v hv ↦ ⟨⟨v, hv⟩, by simpa [TemporalWalk.stay_start] using
      TemporalWalk.start_mem_visited (TemporalWalk.stay G v)⟩⟩

end TemporalGraph

end Papers.arxiv_2602_19657
end
