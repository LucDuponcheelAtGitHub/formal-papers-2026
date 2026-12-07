module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie Favreau, Yan Gerard, Pascal
   Lafourcade, Léo Robert, "Lozenge Tiling by Computing Distances", arXiv:2603.02476,
   https://arxiv.org/abs/2603.02476. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02476.ExtremalDicuts
public import CslibFrontier.Algorithms.Lean.DFS.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Advancing Surface Algorithm (`Theorem wall`) and Calisson Puzzle (`Corollary maincalissons`)

This module formalizes Section 2 (Theorem `wall` and Corollary `maincalissons`) and Section 5.3
of *Lozenge Tiling by Computing Distances* (`arXiv:2603.02476`,
`main.tex:332-345, 1013-1082`):

- a timed DFS wrapper `dfsTimed` over the verified upstream implementation
  `Cslib.Algorithms.Lean.DFS.dfs` in `Cslib.Algorithms.Lean.TimeM ℕ`, proving exact value
  equivalence (`dfsTimed_ret`) and linear visit/edge complexity (`dfsTimed_time_le`);
- the finite intermediate cube band `CubeBand R E` between the lower and upper extremal dicuts
  `E : ExtremalHeights R`, together with its bounded-degree (`≤ 12`) reversed enhanced adjacency
  list `revEnhancedAdjList`;
- Step 2 of the advancing surface algorithm (`advancingSurfaceFromBounds`): predecessor closure
  from the `|R⁰|` frontier cubes of the lower cut via `dfsTimed`, proving exact correctness
  (`advancingSurfaceFromBounds_isSome_iff`) and time bound `O((E.gapBound + 1) · |R|)`;
- **Theorem `wall`** (`advancingSurface_isSome_iff`, `advancingSurface_time_bound`,
  `main.tex:332-336`): solving `Tiling(R, X₁, X₂)` for any finite simply connected region $R$
  in running time $O(|\partial R| \cdot |R|)$;
- **Corollary `maincalissons`** (`calissonAdvancingSurface_isSome_iff`,
  `calissonAdvancingSurface_time_bound`, `main.tex:340-344`): closed-form empty/full
  $n \times n \times n$ cube extremal heights on $\varhexagon_n$ (`hexExtremalHeights`), solving
  Calisson puzzle instances `Tiling(⬡_n, ∅, X₂)` in running time $O(n^3)$;
- concrete joint non-vacuity and benchmark witnesses (solvable and unsolvable Calisson instances
  on $\varhexagon_2$ and infinite-grid instances on $\triangle$).

## Main definitions

- `Papers.arxiv_2603_02476.dfsTimed`: timed wrapper over `Cslib.Algorithms.Lean.DFS.dfs`.
- `Papers.arxiv_2603_02476.CubeBand`: finite cube domain between the lower and upper cuts.
- `Papers.arxiv_2603_02476.advancingSurface`: full two-step advancing surface solver.
- `Papers.arxiv_2603_02476.hexLowerHeight`, `Papers.arxiv_2603_02476.hexUpperHeight`,
  `Papers.arxiv_2603_02476.hexExtremalHeights`: empty/full $n \times n \times n$ cube cuts.
- `Papers.arxiv_2603_02476.calissonAdvancingSurface`: $O(n^3)$ Calisson puzzle solver.

## Main results

- `Papers.arxiv_2603_02476.advancingSurface_isSome_iff` and
  `Papers.arxiv_2603_02476.advancingSurface_time_bound`: Theorem `wall` (`main.tex:332-336`).
- `Papers.arxiv_2603_02476.calissonAdvancingSurface_isSome_iff` and
  `Papers.arxiv_2603_02476.calissonAdvancingSurface_time_bound`: Corollary `maincalissons`
  (`main.tex:340-344`).
-/

public section

namespace Papers.arxiv_2603_02476

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DFS

/-! ### Timed wrapper over upstream `Cslib.Algorithms.Lean.DFS.dfs` -/

section TimedDFS

variable {V : Type*} [DecidableEq V]

/-- Timed DFS visit mirroring `Cslib.Algorithms.Lean.DFS.visit`, charging `1` unit per recursive
call entry (including skipped already-visited vertices). -/
def visitTimed (adj : V → List V) : ℕ → V → DFS.State V → TimeM ℕ (DFS.State V)
  | 0, _, s => pure s
  | k + 1, u, s =>
    TimeM.tick 1 >>= fun _ =>
      if u ∈ s.visited then pure s
      else
        let s₀ : DFS.State V := ⟨insert u s.visited, s.finished⟩
        (adj u).foldl (fun m v => m >>= fun t => visitTimed adj k v t) (pure s₀) >>= fun t =>
          pure ⟨t.visited, u :: t.finished⟩

/-- Timed depth-first search mirroring `Cslib.Algorithms.Lean.DFS.dfs`. -/
def dfsTimed (adj : V → List V) (k : ℕ) (roots : List V) : TimeM ℕ (DFS.State V) :=
  roots.foldl (fun m u => m >>= fun s => visitTimed adj k u s) (pure ⟨∅, []⟩)

private theorem visit_visited_subset (adj : V → List V) :
    ∀ (k : ℕ) (u : V) (s : DFS.State V), s.visited ⊆ (DFS.visit adj k u s).visited
  | 0, _, _ => Finset.Subset.rfl
  | k + 1, u, s => by
    by_cases hu : u ∈ s.visited
    · rw [DFS.visit_of_mem hu]
    · rw [DFS.visit_of_notMem hu]
      have hfold : ∀ (l : List V) (t : DFS.State V),
          t.visited ⊆ (l.foldl (fun t v => DFS.visit adj k v t) t).visited := by
        intro l
        induction l with
        | nil => intro t; exact Finset.Subset.rfl
        | cons v l ih =>
          intro t
          rw [List.foldl_cons]
          exact Finset.Subset.trans (visit_visited_subset adj k v t) (ih _)
      exact Finset.Subset.trans (Finset.subset_insert u s.visited)
        (hfold (adj u) ⟨insert u s.visited, s.finished⟩)

private theorem foldl_visit_visited_subset (adj : V → List V) (k : ℕ) (l : List V) :
    ∀ s : DFS.State V, s.visited ⊆ (l.foldl (fun t v => DFS.visit adj k v t) s).visited := by
  induction l with
  | nil => intro s; exact Finset.Subset.rfl
  | cons v l ih =>
    intro s
    rw [List.foldl_cons]
    exact Finset.Subset.trans (visit_visited_subset adj k v s) (ih _)

private theorem visitTimed_spec (adj : V → List V) :
    ∀ (k : ℕ) (u : V) (s : DFS.State V),
      (visitTimed adj k u s).ret = DFS.visit adj k u s ∧
      (visitTimed adj k u s).time ≤
        1 + ∑ x ∈ (DFS.visit adj k u s).visited \ s.visited, (adj x).length
  | 0, _, _ => by simp [visitTimed, DFS.visit]
  | k + 1, u, s => by
    by_cases hu : u ∈ s.visited
    · simp [visitTimed, DFS.visit, hu]
    · have hfold : ∀ (l : List V) (m : TimeM ℕ (DFS.State V)),
          (l.foldl (fun m v => m >>= fun t => visitTimed adj k v t) m).ret =
            l.foldl (fun t v => DFS.visit adj k v t) m.ret ∧
          (l.foldl (fun m v => m >>= fun t => visitTimed adj k v t) m).time ≤
            m.time + l.length +
              ∑ x ∈ (l.foldl (fun t v => DFS.visit adj k v t) m.ret).visited \ m.ret.visited,
                (adj x).length := by
        intro l
        induction l with
        | nil => intro m; simp
        | cons v l ih =>
          intro m
          rw [List.foldl_cons, List.foldl_cons]
          have h1 := visitTimed_spec adj k v m.ret
          have h2 := ih (m >>= fun t => visitTimed adj k v t)
          simp only [TimeM.ret_bind, TimeM.time_bind, h1.1] at h2
          refine ⟨h2.1, ?_⟩
          set s₁ := DFS.visit adj k v m.ret
          set s₂ := l.foldl (fun t w => DFS.visit adj k w t) s₁
          have hsub1 : m.ret.visited ⊆ s₁.visited := visit_visited_subset adj k v m.ret
          have hsub2 : s₁.visited ⊆ s₂.visited := foldl_visit_visited_subset adj k l s₁
          have hdisj : Disjoint (s₁.visited \ m.ret.visited) (s₂.visited \ s₁.visited) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
          have hunion : (s₁.visited \ m.ret.visited) ∪ (s₂.visited \ s₁.visited) =
              s₂.visited \ m.ret.visited := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
              · exact ⟨hsub2 h1', h2'⟩
              · exact ⟨h1', fun hm => h2' (hsub1 hm)⟩
            · rintro ⟨h1', h2'⟩
              by_cases hx1 : x ∈ s₁.visited
              · exact Or.inl ⟨hx1, h2'⟩
              · exact Or.inr ⟨h1', hx1⟩
          have hsum_eq :
              (∑ x ∈ s₁.visited \ m.ret.visited, (adj x).length) +
              (∑ x ∈ s₂.visited \ s₁.visited, (adj x).length) =
              ∑ x ∈ s₂.visited \ m.ret.visited, (adj x).length := by
            rw [← Finset.sum_union hdisj, hunion]
          have htime1 := h1.2
          have htime2 := h2.2
          simp only [List.length_cons]
          omega
      set s₀ : DFS.State V := ⟨insert u s.visited, s.finished⟩
      have hf := hfold (adj u) (pure s₀)
      simp only [TimeM.ret_pure, TimeM.time_pure, zero_add] at hf
      set t := (adj u).foldl (fun t v => DFS.visit adj k v t) s₀
      have hsub_t : s₀.visited ⊆ t.visited := foldl_visit_visited_subset adj k (adj u) s₀
      have hu_in_t : u ∈ t.visited := hsub_t (Finset.mem_insert_self u s.visited)
      have hsdiff_eq : t.visited \ s.visited = insert u (t.visited \ s₀.visited) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, s₀]
        constructor
        · rintro ⟨hxt, hxs⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hxt, by simp [hxu, hxs]⟩
        · rintro (rfl | ⟨hxt, hnot⟩)
          · exact ⟨hu_in_t, hu⟩
          · exact ⟨hxt, fun h => hnot (Or.inr h)⟩
      have hu_not_in : u ∉ t.visited \ s₀.visited := by
        simp [s₀]
      have hsum_ins : ∑ x ∈ t.visited \ s.visited, (adj x).length =
          (adj u).length + ∑ x ∈ t.visited \ s₀.visited, (adj x).length := by
        rw [hsdiff_eq, Finset.sum_insert hu_not_in]
      have hret_f := hf.1
      have htime_f := hf.2
      dsimp only [s₀, t] at hret_f htime_f hsum_ins
      rw [DFS.visit_of_notMem hu]
      simp only [visitTimed, hu, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [hret_f, hsum_ins]
      exact ⟨rfl, by omega⟩

theorem dfsTimed_ret (adj : V → List V) (k : ℕ) (roots : List V) :
    (dfsTimed adj k roots).ret = DFS.dfs adj k roots := by
  have haux : ∀ (l : List V) (m : TimeM ℕ (DFS.State V)),
      (l.foldl (fun m u => m >>= fun s => visitTimed adj k u s) m).ret =
        l.foldl (fun s u => DFS.visit adj k u s) m.ret := by
    intro l
    induction l with
    | nil => intro m; rfl
    | cons u l ih =>
      intro m
      rw [List.foldl_cons, List.foldl_cons, ih]
      simp only [TimeM.ret_bind, (visitTimed_spec adj k u m.ret).1]
  exact haux roots (pure ⟨∅, []⟩)

theorem dfsTimed_time_le (adj : V → List V) (k : ℕ) (roots : List V) :
    (dfsTimed adj k roots).time ≤
      roots.length + ∑ x ∈ (DFS.dfs adj k roots).visited, (adj x).length := by
  have haux : ∀ (l : List V) (m : TimeM ℕ (DFS.State V)),
      (l.foldl (fun m u => m >>= fun s => visitTimed adj k u s) m).time ≤
        m.time + l.length +
          ∑ x ∈ (l.foldl (fun s u => DFS.visit adj k u s) m.ret).visited \ m.ret.visited,
            (adj x).length := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons u l ih =>
      intro m
      rw [List.foldl_cons, List.foldl_cons]
      have h1 := visitTimed_spec adj k u m.ret
      have h2 := ih (m >>= fun s => visitTimed adj k u s)
      simp only [TimeM.ret_bind, TimeM.time_bind, h1.1] at h2
      set s₁ := DFS.visit adj k u m.ret
      set s₂ := l.foldl (fun s v => DFS.visit adj k v s) s₁
      have hsub1 : m.ret.visited ⊆ s₁.visited := visit_visited_subset adj k u m.ret
      have hsub2 : s₁.visited ⊆ s₂.visited := foldl_visit_visited_subset adj k l s₁
      have hdisj : Disjoint (s₁.visited \ m.ret.visited) (s₂.visited \ s₁.visited) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
      have hunion : (s₁.visited \ m.ret.visited) ∪ (s₂.visited \ s₁.visited) =
          s₂.visited \ m.ret.visited := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · exact ⟨hsub2 h1', h2'⟩
          · exact ⟨h1', fun hm => h2' (hsub1 hm)⟩
        · rintro ⟨h1', h2'⟩
          by_cases hx1 : x ∈ s₁.visited
          · exact Or.inl ⟨hx1, h2'⟩
          · exact Or.inr ⟨h1', hx1⟩
      have hsum_eq :
          (∑ x ∈ s₁.visited \ m.ret.visited, (adj x).length) +
          (∑ x ∈ s₂.visited \ s₁.visited, (adj x).length) =
          ∑ x ∈ s₂.visited \ m.ret.visited, (adj x).length := by
        rw [← Finset.sum_union hdisj, hunion]
      have htime1 := h1.2
      have htime2 := h2
      simp only [List.length_cons]
      omega
  have h := haux roots (pure ⟨∅, []⟩)
  simpa [dfsTimed, DFS.dfs] using h

end TimedDFS

/-! ### Finite Intermediate Cube Band and Reversed Enhanced Adjacency List -/

/-- The finite band of cubes `D(R, E) ⊆ □_R³` lying between the frontier of the lower cut and
the first layer above the upper cut: `E.hMin c.proj ≤ c.height ≤ E.hMax c.proj + 3`. -/
abbrev CubeBand (R : Region) (E : ExtremalHeights R) : Type :=
  {c : RegionCube R // E.hMin c.1.proj ≤ c.1.height ∧ c.1.height ≤ E.hMax c.1.proj + 3}

/-- Explicit finite enumeration of `CubeBand R E`, giving `Fintype (CubeBand R E)` and the
cardinality bound `|CubeBand R E| ≤ (E.gapBound + 2) * |R⁰|`. -/
private noncomputable def cubeBandFinset {R : Region} (hfin : R.IsFinite)
    (E : ExtremalHeights R) : Finset (CubeBand R E) := by
  classical
  let Vfin : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let pairs : Finset (TriVertex × ℕ) := Vfin ×ˢ Finset.range (E.gapBound + 2)
  exact pairs.biUnion fun p =>
    let c : Cube := p.1.liftAtHeight (E.hMin p.1 + 3 * (p.2 : ℤ))
    if h : c ∈ R.cubes ∧ E.hMin c.proj ≤ c.height ∧ c.height ≤ E.hMax c.proj + 3 then
      {⟨⟨c, h.1⟩, h.2⟩}
    else ∅

private theorem mem_cubeBandFinset {R : Region} (hfin : R.IsFinite) (E : ExtremalHeights R)
    (x : CubeBand R E) : x ∈ cubeBandFinset hfin E := by
  classical
  unfold cubeBandFinset
  rw [Finset.mem_biUnion]
  have hv : x.1.1.proj ∈ R.vertices := x.1.2
  have hmod1 := TriVertex.height_modEq_baseHeight x.1.1
  have hmod2 := E.hMin_modEq x.1.1.proj hv
  have hdiff_mod : x.1.1.height ≡ E.hMin x.1.1.proj [ZMOD 3] := hmod1.trans hmod2.symm
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hdiff_mod
  have hlo := x.2.1
  have hhi := x.2.2
  have hgap := E.h_gap_le x.1.1.proj hv
  have hm_nonpos : m ≤ 0 := by omega
  let j : ℕ := (-m).toNat
  have hj_eq : (j : ℤ) = -m := by omega
  have hj_lt : j < E.gapBound + 2 := by omega
  refine ⟨(x.1.1.proj, j), Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv,
    Finset.mem_range.mpr hj_lt⟩, ?_⟩
  have hc_eq : x.1.1.proj.liftAtHeight (E.hMin x.1.1.proj + 3 * (j : ℤ)) = x.1.1 := by
    have hht : E.hMin x.1.1.proj + 3 * (j : ℤ) = x.1.1.height := by omega
    rw [hht]
    exact TriVertex.liftAtHeight_height x.1.1
  have hcond : x.1.1.proj.liftAtHeight (E.hMin x.1.1.proj + 3 * (j : ℤ)) ∈ R.cubes ∧
      E.hMin (x.1.1.proj.liftAtHeight (E.hMin x.1.1.proj + 3 * (j : ℤ))).proj ≤
        (x.1.1.proj.liftAtHeight (E.hMin x.1.1.proj + 3 * (j : ℤ))).height ∧
      (x.1.1.proj.liftAtHeight (E.hMin x.1.1.proj + 3 * (j : ℤ))).height ≤
        E.hMax (x.1.1.proj.liftAtHeight (E.hMin x.1.1.proj + 3 * (j : ℤ))).proj + 3 := by
    rw [hc_eq]; exact ⟨x.1.2, x.2⟩
  dsimp only
  split_ifs
  rw [Finset.mem_singleton]
  exact Subtype.ext (Subtype.ext hc_eq.symm)

@[instance_reducible]
private noncomputable def fintypeCubeBand {R : Region} (hfin : R.IsFinite)
    (E : ExtremalHeights R) : Fintype (CubeBand R E) :=
  ⟨cubeBandFinset hfin E, mem_cubeBandFinset hfin E⟩

private theorem card_cubeBand_le {R : Region} (hfin : R.IsFinite) (E : ExtremalHeights R) :
    (cubeBandFinset hfin E).card ≤
      (E.gapBound + 2) * (Region.vertices_finite_of_isFinite hfin).toFinset.card := by
  classical
  unfold cubeBandFinset
  dsimp only
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => 1) fun p _ => by split_ifs <;> simp) ?_
  simp [Finset.card_product, Nat.mul_comm]

/-- Bounded-degree (`≤ 12`) reversed enhanced adjacency list on `CubeBand R E`: lists all cubes
`u ∈ CubeBand R E` with a directed edge `u → c` in `enhancedDigraph R X₁ X₂`. -/
noncomputable def revEnhancedAdjList (R : Region) (X₁ X₂ : Set PosEdge) (E : ExtremalHeights R)
    (c : CubeBand R E) : List (CubeBand R E) := by
  classical
  let dirs : List Dir := [.e1, .e2, .e3]
  let mkBand : Cube → Option (CubeBand R E) := fun u =>
    if h : u ∈ R.cubes ∧ E.hMin u.proj ≤ u.height ∧ u.height ≤ E.hMax u.proj + 3 then
      some ⟨⟨u, h.1⟩, h.2⟩
    else none
  -- Type 1: ascendant predecessor `u = c.stepBack d`, edge `⟨u.proj, d⟩ ∈ R.edges`
  let ascPreds : List (CubeBand R E) :=
    dirs.filterMap fun d =>
      let u := c.1.1.stepBack d
      if PosEdge.mk u.proj d ∈ R.edges then mkBand u else none
  -- Type 2: descending predecessor `u = c.step d`, edge `⟨c.proj, d⟩ ∈ ∂R ∪ X₁ ∪ X₂`
  let descPreds : List (CubeBand R E) :=
    dirs.filterMap fun d =>
      let u := c.1.1.step d
      if PosEdge.mk c.1.1.proj d ∈ R.boundaryEdges ∪ X₁ ∪ X₂ then mkBand u else none
  -- Type 3a: lateral predecessor `L_k → R_k` (`c = R_k`, `e.rightVertex = c.proj`, `e ∈ X₂`)
  let latL : List (CubeBand R E) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨c.1.1.proj.step d.next, d⟩
      if e ∈ X₂ then mkBand (e.leftVertex.liftAtHeight c.1.1.height) else none
  -- Type 3b: lateral predecessor `R_k → L_k` (`c = L_k`, `e.leftVertex = c.proj`, `e ∈ X₂`)
  let latR : List (CubeBand R E) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨c.1.1.proj.step d.prev, d⟩
      if e ∈ X₂ then mkBand (e.rightVertex.liftAtHeight c.1.1.height) else none
  exact ascPreds ++ descPreds ++ latL ++ latR

theorem revEnhancedAdjList_length_le (R : Region) (X₁ X₂ : Set PosEdge) (E : ExtremalHeights R)
    (c : CubeBand R E) : (revEnhancedAdjList R X₁ X₂ E c).length ≤ 12 := by
  classical
  unfold revEnhancedAdjList
  dsimp only
  simp only [List.length_append]
  have hle : ∀ (f : Dir → Option (CubeBand R E)),
      (([.e1, .e2, .e3] : List Dir).filterMap f).length ≤ 3 := fun f =>
    le_trans (List.length_filterMap_le f [.e1, .e2, .e3]) (by decide)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hle _) (hle _)) (hle _)) (hle _)

private theorem mem_revEnhancedAdjList_iff {R : Region} {X₁ X₂ : Set PosEdge}
    {E : ExtremalHeights R} {c u : CubeBand R E} :
    u ∈ revEnhancedAdjList R X₁ X₂ E c ↔ (enhancedDigraph R X₁ X₂).Adj u.1 c.1 := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold revEnhancedAdjList
  simp only [List.mem_append, List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro (((⟨d, hd⟩ | ⟨d, hd⟩) | ⟨d, hd⟩) | ⟨d, hd⟩)
    · split_ifs at hd with he hband
      · injection hd with hu
        have hu1 : u.1.1 = c.1.1.stepBack d := (congrArg (fun x => x.1.1) hu).symm
        left
        refine ⟨d, by rw [hu1, Cube.step_stepBack], ?_⟩
        simpa [hu1] using he
    · split_ifs at hd with he hband
      · injection hd with hu
        have hu1 : u.1.1 = c.1.1.step d := (congrArg (fun x => x.1.1) hu).symm
        exact Or.inr (Or.inl ⟨d, hu1, he⟩)
    · split_ifs at hd with he hband
      · injection hd with hu
        let e : PosEdge := ⟨c.1.1.proj.step d.next, d⟩
        have hu1 : u.1.1 = e.leftVertex.liftAtHeight c.1.1.height :=
          (congrArg (fun x => x.1.1) hu).symm
        have hc_proj : c.1.1.proj = e.rightVertex := by simp [e, PosEdge.rightVertex_eq_stepBack]
        obtain ⟨k, hk⟩ : ∃ k : ℤ, c.1.1 = cubeR e k := by
          have hp : (cubeR e 0).proj = c.1.1.proj := by rw [proj_cubeR, hc_proj]
          obtain ⟨k, hk⟩ := (Cube.proj_eq_iff _ _).mp hp
          exact ⟨k, by rw [hk]; simp⟩
        have hu_eq : u.1.1 = cubeL e k := by
          apply Cube.eq_of_proj_eq_of_height_eq
          · rw [hu1, TriVertex.proj_liftAtHeight, proj_cubeL]
          · rw [hu1, hk, height_cubeL_eq_cubeR]
            have hm1 := TriVertex.height_modEq_baseHeight (cubeR e k)
            have hm2 : (cubeR e k).proj.baseHeight ≡ e.leftVertex.baseHeight [ZMOD 3] := by
              rw [proj_cubeR]; exact (PosEdge.baseHeight_leftVertex_modEq_rightVertex e).symm
            exact TriVertex.height_liftAtHeight (hm1.trans hm2)
        exact Or.inr (Or.inr ⟨e, he, k, Or.inl ⟨hu_eq, hk⟩⟩)
    · split_ifs at hd with he hband
      · injection hd with hu
        let e : PosEdge := ⟨c.1.1.proj.step d.prev, d⟩
        have hu1 : u.1.1 = e.rightVertex.liftAtHeight c.1.1.height :=
          (congrArg (fun x => x.1.1) hu).symm
        have hc_proj : c.1.1.proj = e.leftVertex := by simp [e, PosEdge.leftVertex_eq_stepBack]
        obtain ⟨k, hk⟩ : ∃ k : ℤ, c.1.1 = cubeL e k := by
          have hp : (cubeL e 0).proj = c.1.1.proj := by rw [proj_cubeL, hc_proj]
          obtain ⟨k, hk⟩ := (Cube.proj_eq_iff _ _).mp hp
          exact ⟨k, by rw [hk]; simp⟩
        have hu_eq : u.1.1 = cubeR e k := by
          apply Cube.eq_of_proj_eq_of_height_eq
          · rw [hu1, TriVertex.proj_liftAtHeight, proj_cubeR]
          · rw [hu1, hk, ← height_cubeL_eq_cubeR]
            have hm1 := TriVertex.height_modEq_baseHeight (cubeL e k)
            have hm2 : (cubeL e k).proj.baseHeight ≡ e.rightVertex.baseHeight [ZMOD 3] := by
              rw [proj_cubeL]; exact PosEdge.baseHeight_leftVertex_modEq_rightVertex e
            exact TriVertex.height_liftAtHeight (hm1.trans hm2)
        exact Or.inr (Or.inr ⟨e, he, k, Or.inr ⟨hu_eq, hk⟩⟩)
  · rintro (⟨d, hstep, he⟩ | ⟨d, hstep, he⟩ | ⟨e, he, k, ⟨huL, hcR⟩ | ⟨huR, hcL⟩⟩)
    · left; left; left
      refine ⟨d, ?_⟩
      have hu_eq : c.1.1.stepBack d = u.1.1 := by rw [hstep, Cube.stepBack_step]
      have hcond : u.1.1 ∈ R.cubes ∧ E.hMin u.1.1.proj ≤ u.1.1.height ∧
          u.1.1.height ≤ E.hMax u.1.1.proj + 3 := ⟨u.1.2, u.2⟩
      have he' : PosEdge.mk (c.1.1.stepBack d).proj d ∈ R.edges := by simpa [hu_eq] using he
      have hcond' : c.1.1.stepBack d ∈ R.cubes ∧
          E.hMin (c.1.1.stepBack d).proj ≤ (c.1.1.stepBack d).height ∧
          (c.1.1.stepBack d).height ≤ E.hMax (c.1.1.stepBack d).proj + 3 := by
        simpa [hu_eq] using hcond
      split_ifs
      congr 1; exact Subtype.ext (Subtype.ext hu_eq)
    · left; left; right
      refine ⟨d, ?_⟩
      have hcond : u.1.1 ∈ R.cubes ∧ E.hMin u.1.1.proj ≤ u.1.1.height ∧
          u.1.1.height ≤ E.hMax u.1.1.proj + 3 := ⟨u.1.2, u.2⟩
      have hcond' : c.1.1.step d ∈ R.cubes ∧
          E.hMin (c.1.1.step d).proj ≤ (c.1.1.step d).height ∧
          (c.1.1.step d).height ≤ E.hMax (c.1.1.step d).proj + 3 := by
        simpa [← hstep] using hcond
      split_ifs
      congr 1; exact Subtype.ext (Subtype.ext hstep.symm)
    · left; right
      refine ⟨e.dir, ?_⟩
      have he_eq : PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir = e := by
        rw [hcR, proj_cubeR]
        exact PosEdge.ext (by simp [PosEdge.rightVertex_eq_stepBack]) rfl
      have hu_eq : e.leftVertex.liftAtHeight c.1.1.height = u.1.1 := by
        rw [hcR, ← height_cubeL_eq_cubeR, ← huL, ← proj_cubeL e k, ← huL]
        exact TriVertex.liftAtHeight_height u.1.1
      have hcond : u.1.1 ∈ R.cubes ∧ E.hMin u.1.1.proj ≤ u.1.1.height ∧
          u.1.1.height ≤ E.hMax u.1.1.proj + 3 := ⟨u.1.2, u.2⟩
      have he' : PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir ∈ X₂ := he_eq ▸ he
      have hu_eq' : (PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir).leftVertex.liftAtHeight
          c.1.1.height = u.1.1 := by simpa [he_eq] using hu_eq
      have hcond' : (PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir).leftVertex.liftAtHeight
          c.1.1.height ∈ R.cubes ∧
          E.hMin ((PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir).leftVertex.liftAtHeight
            c.1.1.height).proj ≤
          ((PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir).leftVertex.liftAtHeight
            c.1.1.height).height ∧
          ((PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir).leftVertex.liftAtHeight
            c.1.1.height).height ≤
          E.hMax ((PosEdge.mk (c.1.1.proj.step e.dir.next) e.dir).leftVertex.liftAtHeight
            c.1.1.height).proj + 3 := by rw [hu_eq']; exact hcond
      split_ifs
      congr 1; exact Subtype.ext (Subtype.ext hu_eq')
    · right
      refine ⟨e.dir, ?_⟩
      have he_eq : PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir = e := by
        rw [hcL, proj_cubeL]
        exact PosEdge.ext (by simp [PosEdge.leftVertex_eq_stepBack]) rfl
      have hu_eq : e.rightVertex.liftAtHeight c.1.1.height = u.1.1 := by
        rw [hcL, height_cubeL_eq_cubeR, ← huR, ← proj_cubeR e k, ← huR]
        exact TriVertex.liftAtHeight_height u.1.1
      have hcond : u.1.1 ∈ R.cubes ∧ E.hMin u.1.1.proj ≤ u.1.1.height ∧
          u.1.1.height ≤ E.hMax u.1.1.proj + 3 := ⟨u.1.2, u.2⟩
      have he' : PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir ∈ X₂ := he_eq ▸ he
      have hu_eq' : (PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir).rightVertex.liftAtHeight
          c.1.1.height = u.1.1 := by simpa [he_eq] using hu_eq
      have hcond' : (PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir).rightVertex.liftAtHeight
          c.1.1.height ∈ R.cubes ∧
          E.hMin ((PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir).rightVertex.liftAtHeight
            c.1.1.height).proj ≤
          ((PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir).rightVertex.liftAtHeight
            c.1.1.height).height ∧
          ((PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir).rightVertex.liftAtHeight
            c.1.1.height).height ≤
          E.hMax ((PosEdge.mk (c.1.1.proj.step e.dir.prev) e.dir).rightVertex.liftAtHeight
            c.1.1.height).proj + 3 := by rw [hu_eq']; exact hcond
      split_ifs
      congr 1; exact Subtype.ext (Subtype.ext hu_eq')

/-! ### Frontier-closedness below `hMin - 3` and ceiling-boundedness above `hMax` -/

/-- For any mod-3-congruent solution `h` of `DC(R, ∅, ∅)` and any interior edge `e ∈ int(R¹)`,
the lateral vertices satisfy `|h e.rightVertex - h e.leftVertex| ≤ 3`. -/
private theorem lateral_height_diff_le_three {R : Region} {h : TriVertex → ℤ}
    (hdc : IsDCSolution R ∅ ∅ h) {e : PosEdge} (he : e ∈ R.intEdges) :
    |h e.rightVertex - h e.leftVertex| ≤ 3 := by
  have heR : e ∈ R.edges := R.intEdges_subset_edges he
  have he_up1 : PosEdge.mk e.tgt e.dir.next ∈ R.edges := by
    rw [← TriFace.upTriangle_edge_next e]; exact R.edge_mem_edges_of_mem_triangles he.1 _
  have he_up2 : PosEdge.mk e.leftVertex e.dir.prev ∈ R.edges := by
    rw [← TriFace.upTriangle_edge_prev e]; exact R.edge_mem_edges_of_mem_triangles he.1 _
  have he_dn1 : PosEdge.mk e.tgt e.dir.prev ∈ R.edges := by
    rw [← TriFace.downTriangle_edge_prev e]; exact R.edge_mem_edges_of_mem_triangles he.2 _
  have he_dn2 : PosEdge.mk e.rightVertex e.dir.next ∈ R.edges := by
    rw [← TriFace.downTriangle_edge_next e]; exact R.edge_mem_edges_of_mem_triangles he.2 _
  have h1 := hdc e.src e.tgt 1 (Or.inl ⟨e, heR, rfl, rfl, rfl⟩)
  have h2 := hdc e.tgt e.leftVertex 1
    (Or.inl ⟨⟨e.tgt, e.dir.next⟩, he_up1, rfl, (PosEdge.tgt_step_next e).symm, rfl⟩)
  have h3 := hdc e.leftVertex e.src 1
    (Or.inl ⟨⟨e.leftVertex, e.dir.prev⟩, he_up2, rfl, (PosEdge.leftVertex_step_prev e).symm, rfl⟩)
  have h4 := hdc e.tgt e.rightVertex 1
    (Or.inl ⟨⟨e.tgt, e.dir.prev⟩, he_dn1, rfl, (PosEdge.tgt_step_prev e).symm, rfl⟩)
  have h5 := hdc e.rightVertex e.src 1
    (Or.inl ⟨⟨e.rightVertex, e.dir.next⟩, he_dn2, rfl, (PosEdge.rightVertex_step_next e).symm, rfl⟩)
  rw [abs_le]
  omega

/-- Every enhanced-graph predecessor of a cube strictly below the lower-cut frontier
(`c.height ≤ E.hMin c.proj - 3`) automatically lies inside the lower cut. -/
private theorem pred_in_lowerCut_of_below_frontier {R : Region} {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) (E : ExtremalHeights R)
    {u c : RegionCube R} (hadj : (enhancedDigraph R X₁ X₂).Adj u c)
    (hbelow : c.1.height ≤ E.hMin c.1.proj - 3) :
    u.1.height ≤ E.hMin u.1.proj := by
  have hpos : ∀ e ∈ R.edges, E.hMin e.tgt - E.hMin e.src ≤ 1 :=
    fun e he => E.hMin_dc e.src e.tgt 1 (Or.inl ⟨e, he, rfl, rfl, rfl⟩)
  have hcong : ∀ x ∈ R.vertices, ∀ y ∈ R.vertices,
      E.hMin y - E.hMin x ≡ y.baseHeight - x.baseHeight [ZMOD 3] :=
    fun x hx y hy => (E.hMin_modEq y hy).sub (E.hMin_modEq x hx)
  rcases hadj with ⟨d, hstep, heR⟩ | ⟨d, hstep, heX⟩ | ⟨e, he2, k, ⟨huL, hcR⟩ | ⟨huR, hcL⟩⟩
  · have h1 := hpos ⟨u.1.proj, d⟩ heR
    rw [hstep, Cube.height_step, TriVertex.proj_step] at hbelow
    simp only [PosEdge.tgt_eq_step] at h1
    omega
  · have heR : PosEdge.mk c.1.proj d ∈ R.edges := by
      rcases heX with (hb | h1) | h2
      · exact R.boundaryEdges_subset_edges hb
      · exact hX₁ h1
      · exact R.intEdges_subset_edges (hX₂ h2)
    have hval := congruent_height_edge_eq_one_or_neg_two hcong hpos heR
    rw [hstep, Cube.height_step, TriVertex.proj_step]
    simp only [PosEdge.tgt_eq_step] at hval
    rcases hval with h1 | h2 <;> omega
  · have hlat := lateral_height_diff_le_three E.hMin_dc (hX₂ he2)
    rw [abs_le] at hlat
    rw [huL, proj_cubeL]
    rw [hcR, proj_cubeR] at hbelow
    have := height_cubeL_eq_cubeR e k
    omega
  · have hlat := lateral_height_diff_le_three E.hMin_dc (hX₂ he2)
    rw [abs_le] at hlat
    rw [huR, proj_cubeR]
    rw [hcL, proj_cubeL] at hbelow
    have := height_cubeL_eq_cubeR e k
    omega

/-- Every enhanced-graph predecessor of a cube in the upper cut (`c.height ≤ E.hMax c.proj`)
stays within `E.hMax u.proj + 3` (cannot jump over `CubeBand R E`). -/
private theorem pred_le_ceiling_of_in_upperCut {R : Region} {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) (E : ExtremalHeights R)
    {u c : RegionCube R} (hadj : (enhancedDigraph R X₁ X₂).Adj u c)
    (hin : c.1.height ≤ E.hMax c.1.proj) :
    u.1.height ≤ E.hMax u.1.proj + 3 := by
  have hpos : ∀ e ∈ R.edges, E.hMax e.tgt - E.hMax e.src ≤ 1 :=
    fun e he => E.hMax_dc e.src e.tgt 1 (Or.inl ⟨e, he, rfl, rfl, rfl⟩)
  have hcong : ∀ x ∈ R.vertices, ∀ y ∈ R.vertices,
      E.hMax y - E.hMax x ≡ y.baseHeight - x.baseHeight [ZMOD 3] :=
    fun x hx y hy => (E.hMax_modEq y hy).sub (E.hMax_modEq x hx)
  rcases hadj with ⟨d, hstep, heR⟩ | ⟨d, hstep, heX⟩ | ⟨e, he2, k, ⟨huL, hcR⟩ | ⟨huR, hcL⟩⟩
  · have h1 := hpos ⟨u.1.proj, d⟩ heR
    rw [hstep, Cube.height_step, TriVertex.proj_step] at hin
    simp only [PosEdge.tgt_eq_step] at h1
    omega
  · have heR : PosEdge.mk c.1.proj d ∈ R.edges := by
      rcases heX with (hb | h1) | h2
      · exact R.boundaryEdges_subset_edges hb
      · exact hX₁ h1
      · exact R.intEdges_subset_edges (hX₂ h2)
    have hval := congruent_height_edge_eq_one_or_neg_two hcong hpos heR
    rw [hstep, Cube.height_step, TriVertex.proj_step]
    simp only [PosEdge.tgt_eq_step] at hval
    rcases hval with h1 | h2 <;> omega
  · have hlat := lateral_height_diff_le_three E.hMax_dc (hX₂ he2)
    rw [abs_le] at hlat
    rw [huL, proj_cubeL]
    rw [hcR, proj_cubeR] at hin
    have := height_cubeL_eq_cubeR e k
    omega
  · have hlat := lateral_height_diff_le_three E.hMax_dc (hX₂ he2)
    rw [abs_le] at hlat
    rw [huR, proj_cubeR]
    rw [hcL, proj_cubeL] at hin
    have := height_cubeL_eq_cubeR e k
    omega

/-! ### Step 2 of Advancing Surface (`advancingSurfaceFromBounds`) and Theorem `wall` -/

/-- Frontier roots `{v.liftAtHeight (E.hMin v) | v ∈ R⁰}` inside `CubeBand R E`. -/
private noncomputable def frontierRoots {R : Region} (hfin : R.IsFinite)
    (E : ExtremalHeights R) : List (CubeBand R E) :=
  let Vfin : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  Vfin.attach.toList.map fun (v : {x // x ∈ Vfin}) =>
    let hv : v.1 ∈ R.vertices := (Set.Finite.mem_toFinset _).mp v.2
    let c : Cube := v.1.liftAtHeight (E.hMin v.1)
    have hp : c.proj = v.1 := TriVertex.proj_liftAtHeight _ _
    have hh : c.height = E.hMin v.1 := TriVertex.height_liftAtHeight (E.hMin_modEq v.1 hv)
    ⟨⟨c, by simpa [hp] using hv⟩, by
      dsimp only
      rw [hp, hh]
      exact ⟨le_rfl, by have := E.hMin_le_hMax v.1 hv; omega⟩⟩

/-- **Step 2 of the Advancing Surface Algorithm (`main.tex:1050-1064`)**:
given extremal cuts `E : ExtremalHeights R`, runs `dfsTimed` from the `|R⁰|` frontier cubes in
`CubeBand R E` along reversed edges of `ℋ_R^{X₁, X₂}`. If any reachable cube exceeds `E.hMax`,
returns `none`; otherwise the union of the lower cut and visited cubes forms a dicut yielding a
valid `TilingSolution R X₁ X₂`. -/
noncomputable def advancingSurfaceFromBounds {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) (E : ExtremalHeights R) :
    TimeM ℕ (Option (TilingSolution R X₁ X₂)) := by
  classical
  let adj := revEnhancedAdjList R X₁ X₂ E
  let roots := frontierRoots hfin E
  let budget := (cubeBandFinset hfin E).card
  exact TimeM.tick roots.length >>= fun _ =>
    dfsTimed adj budget roots >>= fun st =>
      TimeM.tick st.visited.card >>= fun _ =>
        if hok : ∀ c ∈ st.visited, c.1.1.height ≤ E.hMax c.1.1.proj then
          let bot : Set (RegionCube R) :=
            {c : RegionCube R | c.1.height ≤ E.hMin c.1.proj} ∪
            {c : RegionCube R | ∃ x ∈ st.visited, x.1 = c}
          if hdic : IsDicut (enhancedDigraph R X₁ X₂) bot then
            pure (some (dicut_yields_tilingSolution hR.connected hX₁ hX₂ hdic).choose)
          else
            pure none
        else
          pure none

theorem advancingSurfaceFromBounds_isSome_iff {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) (E : ExtremalHeights R) :
    (advancingSurfaceFromBounds hfin hR hX₁ hX₂ E).ret.isSome ↔
      Nonempty (TilingSolution R X₁ X₂) := by
  classical
  let adj := revEnhancedAdjList R X₁ X₂ E
  let roots := frontierRoots hfin E
  let budget := (cubeBandFinset hfin E).card
  have hbudget : @Fintype.card (CubeBand R E) (fintypeCubeBand hfin E) ≤ budget := le_rfl
  set st := DFS.dfs adj budget roots
  have hret : (dfsTimed adj budget roots).ret = st := dfsTimed_ret adj budget roots
  unfold advancingSurfaceFromBounds
  dsimp only
  simp only [TimeM.ret_bind]
  dsimp only [adj, roots, budget] at hret
  rw [hret]
  by_cases hok : ∀ c ∈ st.visited, c.1.1.height ≤ E.hMax c.1.1.proj
  · -- Construct valid dicut `bot` of `ℋ_R^{X₁, X₂}`
    let bot : Set (RegionCube R) :=
      {c : RegionCube R | c.1.height ≤ E.hMin c.1.proj} ∪
      {c : RegionCube R | ∃ x ∈ st.visited, x.1 = c}
    have hdic : IsDicut (enhancedDigraph R X₁ X₂) bot := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
        let c₀ : RegionCube R := ⟨v₀.liftAtHeight (E.hMin v₀), by
          simp [hv₀]⟩
        refine ⟨c₀, Or.inl ?_⟩
        simp [c₀, TriVertex.height_liftAtHeight (E.hMin_modEq v₀ hv₀)]
      · obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
        let c₁ : RegionCube R := ⟨v₀.liftAtHeight (E.hMax v₀ + 3), by
          simp [hv₀]⟩
        have hm : E.hMax v₀ + 3 ≡ v₀.baseHeight [ZMOD 3] := by
          have := E.hMax_modEq v₀ hv₀
          rw [Int.modEq_iff_dvd] at this ⊢
          obtain ⟨k, hk⟩ := this; exact ⟨k - 1, by omega⟩
        have hht : c₁.1.height = E.hMax v₀ + 3 := TriVertex.height_liftAtHeight hm
        have hp : c₁.1.proj = v₀ := TriVertex.proj_liftAtHeight _ _
        refine ⟨c₁, fun hmem => ?_⟩
        rcases hmem with hlo | ⟨x, hx, hxeq⟩
        · have := E.hMin_le_hMax v₀ hv₀
          change c₁.1.height ≤ E.hMin c₁.1.proj at hlo
          rw [hp, hht] at hlo
          omega
        · have hxle := hok x hx
          rw [hxeq, hp, hht] at hxle
          omega
      · intro u c hadj hc_in
        -- First note `c` lies in `upperCut`: `c.height ≤ E.hMax c.proj`
        have hc_upper : c.1.height ≤ E.hMax c.1.proj := by
          rcases hc_in with hlo | ⟨x, hx, hxeq⟩
          · have := E.hMin_le_hMax c.1.proj c.2
            change c.1.height ≤ E.hMin c.1.proj at hlo
            omega
          · rw [← hxeq]; exact hok x hx
        by_cases hbelow : c.1.height ≤ E.hMin c.1.proj - 3
        · exact Or.inl (pred_in_lowerCut_of_below_frontier hX₁ hX₂ E hadj hbelow)
        · -- `c` is in `CubeBand R E` AND in `st.visited`!
          have hc_ge : E.hMin c.1.proj ≤ c.1.height := by
            have hm1 := TriVertex.height_modEq_baseHeight c.1
            have hm2 := E.hMin_modEq c.1.proj c.2
            obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp (hm1.trans hm2.symm)
            omega
          let cb : CubeBand R E := ⟨c, hc_ge, by omega⟩
          have hcb_vis : cb ∈ st.visited := by
            rcases hc_in with hlo | ⟨x, hx, hxeq⟩
            · -- `c.height = E.hMin c.proj`, so `cb ∈ roots`, hence `cb ∈ st.visited`!
              change c.1.height ≤ E.hMin c.1.proj at hlo
              have hht : c.1.height = E.hMin c.1.proj := by omega
              have hcb_root : cb ∈ roots := by
                dsimp only [roots, frontierRoots]
                rw [List.mem_map]
                refine ⟨⟨c.1.proj, (Set.Finite.mem_toFinset _).mpr c.2⟩,
                  Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
                apply Subtype.ext; apply Subtype.ext
                dsimp only [cb]
                rw [← hht]
                exact TriVertex.liftAtHeight_height c.1
              exact (@DFS.mem_dfs_visited_iff _ adj _ (fintypeCubeBand hfin E) budget hbudget
                roots cb).mpr ⟨cb, hcb_root, .refl⟩
            · have : x = cb := Subtype.ext hxeq
              rwa [← this]
          by_cases hu_low : u.1.height ≤ E.hMin u.1.proj
          · exact Or.inl hu_low
          · -- `u` lies in `CubeBand R E` and has edge `cb → u` in `revEnhancedAdjList`!
            have hu_ceil : u.1.height ≤ E.hMax u.1.proj + 3 :=
              pred_le_ceiling_of_in_upperCut hX₁ hX₂ E hadj hc_upper
            let ub : CubeBand R E := ⟨u, by omega, hu_ceil⟩
            have hedge : DFS.Edge adj cb ub := mem_revEnhancedAdjList_iff.mpr hadj
            obtain ⟨r, hr, hreach⟩ :=
              (@DFS.mem_dfs_visited_iff _ adj _ (fintypeCubeBand hfin E) budget hbudget
                roots cb).mp hcb_vis
            have hub_vis : ub ∈ st.visited :=
              (@DFS.mem_dfs_visited_iff _ adj _ (fintypeCubeBand hfin E) budget hbudget
                roots ub).mpr ⟨r, hr, hreach.tail hedge⟩
            exact Or.inr ⟨ub, hub_vis, rfl⟩
    dsimp only [bot] at hdic
    split_ifs
    simp only [TimeM.ret_pure, Option.isSome_some, true_iff]
    exact ⟨(dicut_yields_tilingSolution hR.connected hX₁ hX₂ hdic).choose⟩
  · split_ifs
    simp only [TimeM.ret_pure, Option.isSome_none, Bool.false_eq_true, false_iff]
    push Not at hok
    obtain ⟨cb, hcb_vis, hcb_gt⟩ := hok
    obtain ⟨r, hr_mem, hreach⟩ :=
      (@DFS.mem_dfs_visited_iff _ adj _ (fintypeCubeBand hfin E) budget hbudget
        roots cb).mp hcb_vis
    rintro ⟨T⟩
    obtain ⟨bot0, hbot0, _⟩ := (tiling_isSolution_iff_dicut hR hX₁ hX₂ T.1).mp T.2
    obtain ⟨k, hbot', hlo_in, hhi_out⟩ := E.dicut_sandwich hfin hR hX₂ hbot0
    -- Every reversed-graph path `r →* cb` is a forward path `cb →* r` in `ℋ_R^{X₁, X₂}`
    have hr_in : r.1 ∈ {c : RegionCube R | c.shift (-k) ∈ bot0} := by
      apply hlo_in
      dsimp only [roots, frontierRoots] at hr_mem
      rw [List.mem_map] at hr_mem
      obtain ⟨v, _, hv_eq⟩ := hr_mem
      have hr1 : r.1.1 = v.1.liftAtHeight (E.hMin v.1) := congrArg (fun x => x.1.1) hv_eq.symm
      rw [hr1, TriVertex.proj_liftAtHeight,
        TriVertex.height_liftAtHeight (E.hMin_modEq v.1 ((Set.Finite.mem_toFinset _).mp v.2))]
    have hcb_in : ∀ {x : CubeBand R E}, Relation.ReflTransGen (DFS.Edge adj) r x →
        x.1 ∈ {c : RegionCube R | c.shift (-k) ∈ bot0} := by
      intro x hx
      induction hx with
      | refl => exact hr_in
      | tail _ hedge ih =>
        exact hbot'.2.2 _ _ (mem_revEnhancedAdjList_iff.mp hedge) ih
    have hcb_le := hhi_out cb.1 (hcb_in hreach)
    omega

theorem advancingSurfaceFromBounds_time_le {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) (E : ExtremalHeights R) :
    (advancingSurfaceFromBounds hfin hR hX₁ hX₂ E).time ≤
      (13 * E.gapBound + 28) * (Region.vertices_finite_of_isFinite hfin).toFinset.card := by
  classical
  let adj := revEnhancedAdjList R X₁ X₂ E
  let roots := frontierRoots hfin E
  let budget := (cubeBandFinset hfin E).card
  have hroots_len : roots.length = (Region.vertices_finite_of_isFinite hfin).toFinset.card := by
    simp [roots, frontierRoots, Finset.length_toList]
  have hcard : budget ≤
      (E.gapBound + 2) * (Region.vertices_finite_of_isFinite hfin).toFinset.card :=
    card_cubeBand_le hfin E
  have hst_card : (DFS.dfs adj budget roots).visited.card ≤ budget :=
    @Finset.card_le_univ _ (fintypeCubeBand hfin E) _
  have hdfs_time : (dfsTimed adj budget roots).time ≤
      (Region.vertices_finite_of_isFinite hfin).toFinset.card + 12 * budget := by
    have h1 := dfsTimed_time_le adj budget roots
    have hsum : ∑ x ∈ (DFS.dfs adj budget roots).visited, (adj x).length ≤
        12 * (DFS.dfs adj budget roots).visited.card := by
      calc ∑ x ∈ (DFS.dfs adj budget roots).visited, (adj x).length
          ≤ ∑ _x ∈ (DFS.dfs adj budget roots).visited, 12 :=
            Finset.sum_le_sum fun x _ => revEnhancedAdjList_length_le R X₁ X₂ E x
        _ = 12 * (DFS.dfs adj budget roots).visited.card := by simp [Nat.mul_comm]
    omega
  unfold advancingSurfaceFromBounds
  dsimp only
  simp only [TimeM.time_bind, TimeM.time_tick, dfsTimed_ret]
  split_ifs <;> simp only [TimeM.time_pure, add_zero] <;> nlinarith

/-- **The Advancing Surface Algorithm (`Theorem wall`, `main.tex:332-336, 1013-1075`)**:
two-step algorithm for solving `Tiling(R, X₁, X₂)` on any finite simply connected region `R`:
1. Compute lower and upper extremal dicuts of `ℋ_R^{∅, ∅}` (`computeExtremalHeights`).
2. Close the lower cut under predecessors in `ℋ_R^{X₁, X₂}` inside `CubeBand R E`
   (`advancingSurfaceFromBounds`). -/
noncomputable def advancingSurface {R : Region} (hfin : R.IsFinite) (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    TimeM ℕ (Option (TilingSolution R X₁ X₂)) :=
  computeExtremalHeights hfin hR >>= fun res =>
    match res with
    | none => pure none
    | some E => advancingSurfaceFromBounds hfin hR hX₁ hX₂ E

/-- **Theorem `wall` (Correctness, `main.tex:332-336`)**: for any finite simply connected region
`R` and constraints `X₁ ⊆ R¹`, `X₂ ⊆ int(R¹)`, `advancingSurface` returns a valid tiling
solution if and only if `Tiling(R, X₁, X₂)` admits a solution. -/
theorem advancingSurface_isSome_iff {R : Region} (hfin : R.IsFinite) (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    (advancingSurface hfin hR hX₁ hX₂).ret.isSome ↔ Nonempty (TilingSolution R X₁ X₂) := by
  unfold advancingSurface
  simp only [TimeM.ret_bind]
  cases hstep1 : (computeExtremalHeights hfin hR).ret with
  | none =>
    simp only [TimeM.ret_pure, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨T⟩
    have h1 : Nonempty (TilingSolution R ∅ ∅) := ⟨⟨T.1, by simp, by simp⟩⟩
    have hsome := (computeExtremalHeights_isSome_iff hfin hR).mpr h1
    simp [hstep1] at hsome
  | some E =>
    exact advancingSurfaceFromBounds_isSome_iff hfin hR hX₁ hX₂ E

/-- **Theorem `wall` (Time Complexity `O(|∂R| · |R|)`, `main.tex:332-336, 1065-1075`)**:
for any finite simply connected region `R`, the running time of `advancingSurface` is at most
`9723 * |∂R| * |R²|`. -/
theorem advancingSurface_time_bound {R : Region} (hfin : R.IsFinite) (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    (advancingSurface hfin hR hX₁ hX₂).time ≤
      9723 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card * hfin.toFinset.card := by
  have h1 := computeExtremalHeights_time_bound hfin hR
  have hb_pos : 1 ≤ (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
    obtain ⟨e, he⟩ := boundaryEdges_nonempty_of_isFinite hfin hR.nonempty
    exact Finset.one_le_card.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
  have hv_le := card_vertices_le_three_mul_triangles hfin
  unfold advancingSurface
  simp only [TimeM.time_bind]
  cases hstep1 : (computeExtremalHeights hfin hR).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  | some E =>
    have hgap_eq : E.gapBound = (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card :=
      computeExtremalHeights_gapBound hfin hR hstep1
    have h2 := advancingSurfaceFromBounds_time_le hfin hR hX₁ hX₂ E
    rw [hgap_eq] at h2
    set B := (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card
    set T := hfin.toFinset.card
    set V := (Region.vertices_finite_of_isFinite hfin).toFinset.card
    have h2' : (advancingSurfaceFromBounds hfin hR hX₁ hX₂ E).time ≤ 123 * B * T := by
      calc (advancingSurfaceFromBounds hfin hR hX₁ hX₂ E).time
          ≤ (13 * B + 28) * V := h2
        _ ≤ (13 * B + 28 * B) * (3 * T) :=
            Nat.mul_le_mul (by omega) hv_le
        _ = 123 * B * T := by ring
    dsimp only
    calc (computeExtremalHeights hfin hR).time +
            (advancingSurfaceFromBounds hfin hR hX₁ hX₂ E).time
        ≤ 9600 * B * T + 123 * B * T := Nat.add_le_add h1 h2'
      _ = 9723 * B * T := by ring

/-! ### Corollary `maincalissons`: The Calisson Puzzle in `O(n³)` (`main.tex:340-344, 1076-1081`) -/

/-- Closed-form height function of the lower cut (empty `n × n × n` cube) on `⬡_n`. -/
@[expose] def hexLowerHeight (_n : ℕ) (v : TriVertex) : ℤ :=
  v.a + v.b + 3 * (max (-v.a) (max (-v.b) 0) - 1)

/-- Closed-form height function of the upper cut (full `n × n × n` cube) on `⬡_n`. -/
@[expose] def hexUpperHeight (n : ℕ) (v : TriVertex) : ℤ :=
  v.a + v.b + 3 * ((n : ℤ) - 1 - max v.a (max v.b 0))

/-- Closed-form extremal dicuts `(hexLowerHeight n, hexUpperHeight n)` for the regular hexagon
`⬡_n` (`n ≥ 1`), avoiding Step 1 altogether (`main.tex:338, 1076-1080`). -/
def hexExtremalHeights {n : ℕ} (hn : 1 ≤ n) : ExtremalHeights (hexagon n) where
  hMin := hexLowerHeight n
  hMax := hexUpperHeight n
  gapBound := n
  hMin_modEq v _ := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(max (-v.a) (max (-v.b) 0) - 1), by
      simp only [hexLowerHeight, TriVertex.baseHeight_eq_add]; omega⟩
  hMax_modEq v _ := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-((n : ℤ) - 1 - max v.a (max v.b 0)), by
      simp only [hexUpperHeight, TriVertex.baseHeight_eq_add]; omega⟩
  hMin_dc u v w he := by
    rcases he with ⟨e, _, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
    · rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2,
        TriVertex.step_e3, hexLowerHeight] <;> omega
    · have hb : e ∈ (hexagon n).boundaryEdges := by
        rcases heX with (hb | h1) | h2
        · exact hb
        · exact False.elim h1
        · exact False.elim h2
      rw [mem_hexagon_boundaryEdges_iff] at hb
      rcases hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
          ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
        simp only [PosEdge.tgt_mk, TriVertex.step_e1, TriVertex.step_e2, TriVertex.step_e3,
          hexLowerHeight] <;> omega
    · exact False.elim he2
  hMax_dc u v w he := by
    rcases he with ⟨e, _, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
    · rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;>
        simp only [PosEdge.tgt_mk, TriVertex.step_e1, TriVertex.step_e2, TriVertex.step_e3,
          hexUpperHeight] <;> omega
    · have hb : e ∈ (hexagon n).boundaryEdges := by
        rcases heX with (hb | h1) | h2
        · exact hb
        · exact False.elim h1
        · exact False.elim h2
      rw [mem_hexagon_boundaryEdges_iff] at hb
      rcases hb with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
          ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
        simp only [PosEdge.tgt_mk, TriVertex.step_e1, TriVertex.step_e2, TriVertex.step_e3,
          hexUpperHeight] <;> omega
    · exact False.elim he2
  hMin_le_hMax v hv := by
    rw [mem_hexagon_vertices_iff hn] at hv
    simp only [inHexagonVert_iff, hexLowerHeight, hexUpperHeight] at hv ⊢
    omega
  h_boundary_eq b hb := by
    obtain ⟨e, he, hinc⟩ := hb
    rw [mem_hexagon_boundaryEdges_iff] at he
    rcases he with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ |
        ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
      rcases hinc with rfl | rfl <;>
      simp only [PosEdge.tgt_mk, TriVertex.step_e1, TriVertex.step_e2, TriVertex.step_e3,
        hexLowerHeight, hexUpperHeight] <;> omega
  h_gap_le v hv := by
    rw [mem_hexagon_vertices_iff hn] at hv
    simp only [inHexagonVert_iff, hexLowerHeight, hexUpperHeight] at hv ⊢
    omega
  sandwich h hdc hagree v hv := by
    -- Build straight positive walks inside `⬡_n` from boundary to `v` and from `v` to boundary
    -- realizing `hexUpperHeight n v` and `hexLowerHeight n v`!
    rw [mem_hexagon_vertices_iff hn] at hv
    rcases v with ⟨a, b⟩
    simp only [inHexagonVert_iff] at hv
    have hdir_walk : ∀ (d : Dir) (x : TriVertex) (k : ℕ),
        (∀ j < k, PosEdge.mk (match d with
          | .e1 => ⟨x.a + j, x.b⟩
          | .e2 => ⟨x.a, x.b + j⟩
          | .e3 => ⟨x.a - j, x.b - j⟩) d ∈ (hexagon n).edges) →
        h (match d with
          | .e1 => ⟨x.a + k, x.b⟩
          | .e2 => ⟨x.a, x.b + k⟩
          | .e3 => ⟨x.a - k, x.b - k⟩) - h x ≤ k := by
      intro d x k
      induction k with
      | zero => intro _; cases d <;> simp
      | succ k ih =>
        intro hk
        have hprev := ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
        have hlast := hk k (Nat.lt_succ_self k)
        have hed := hdc _ _ 1 (Or.inl ⟨_, hlast, rfl, rfl, rfl⟩)
        cases d <;>
          simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2, TriVertex.step_e3,
            Nat.cast_add, Nat.cast_one] at hprev hed ⊢
        · have heq : TriVertex.mk (x.a + k + 1) x.b = ⟨x.a + (k + 1), x.b⟩ :=
            TriVertex.ext (by dsimp; omega) rfl
          rw [heq] at hed; omega
        · have heq : TriVertex.mk x.a (x.b + k + 1) = ⟨x.a, x.b + (k + 1)⟩ :=
            TriVertex.ext rfl (by dsimp; omega)
          rw [heq] at hed; omega
        · have heq : TriVertex.mk (x.a - k - 1) (x.b - k - 1) =
              ⟨x.a - (k + 1), x.b - (k + 1)⟩ := by
            ext <;> dsimp <;> omega
          rw [heq] at hed; omega
    have hedge_in : ∀ e : PosEdge, InHexagonVert n e.src → InHexagonVert n e.tgt →
        e ∈ (hexagon n).edges := by
      rintro ⟨⟨ea, eb⟩, d⟩ h1 h2
      cases d
      · simp only [inHexagonVert_iff, PosEdge.tgt_eq_step, TriVertex.step_e1] at h1 h2
        by_cases hb' : eb + 1 ≤ n ∧ ea + 1 - eb ≤ n
        · left; simp only [PosEdge.upTriangle_e1,
          mem_hexagon_up_iff]; omega
        · right; simp only [PosEdge.downTriangle_e1,
            mem_hexagon_down_iff]; omega
      · simp only [inHexagonVert_iff, PosEdge.tgt_eq_step, TriVertex.step_e2] at h1 h2
        by_cases ha' : ea + 1 ≤ n ∧ ea + 1 - eb ≤ n
        · right; simp only [PosEdge.downTriangle_e2,
          mem_hexagon_down_iff]; omega
        · left; simp only [PosEdge.upTriangle_e2,
            mem_hexagon_up_iff]; omega
      · simp only [inHexagonVert_iff, PosEdge.tgt_eq_step,
        TriVertex.step_e3] at h1 h2
        by_cases hab' : ea - (eb - 1) ≤ n
        · left; simp only [PosEdge.upTriangle_e3,
            mem_hexagon_up_iff]; omega
        · right; simp only [
          PosEdge.downTriangle_e3,
            mem_hexagon_down_iff]; omega
    have hbd_vert : ∀ w : TriVertex, InHexagonVert n w →
        (w.a = n ∨ w.a = -(n : ℤ) ∨ w.b = n ∨ w.b = -(n : ℤ) ∨
         w.a - w.b = n ∨ w.a - w.b = -(n : ℤ)) → w ∈ (hexagon n).boundaryVertices := by
      intro w hw hside
      rcases w with ⟨wa, wb⟩
      simp only [inHexagonVert_iff] at hw
      dsimp only at hside
      have hwR : TriVertex.mk wa wb ∈ (hexagon n).vertices := (mem_hexagon_vertices_iff hn _).mpr hw
      rcases hside with h1 | h1 | h1 | h1 | h1 | h1
      · refine mem_boundaryVertices_of_incident_not_mem_edges hwR (Or.inl rfl)
          (e := ⟨⟨wa, wb⟩, .e1⟩) ?_
        rintro (hu | hd)
        · simp only [PosEdge.upTriangle_e1,
          mem_hexagon_up_iff] at hu; omega
        · simp only [PosEdge.downTriangle_e1,
            mem_hexagon_down_iff] at hd; omega
      · refine mem_boundaryVertices_of_incident_not_mem_edges hwR
          (Or.inr (by simp [PosEdge.tgt_eq_step])) (e := ⟨⟨wa - 1, wb⟩, .e1⟩) ?_
        rintro (hu | hd)
        · simp only [PosEdge.upTriangle_e1,
          mem_hexagon_up_iff] at hu; omega
        · simp only [PosEdge.downTriangle_e1,
            mem_hexagon_down_iff] at hd; omega
      · refine mem_boundaryVertices_of_incident_not_mem_edges hwR (Or.inl rfl)
          (e := ⟨⟨wa, wb⟩, .e2⟩) ?_
        rintro (hu | hd)
        · simp only [PosEdge.upTriangle_e2,
            mem_hexagon_up_iff] at hu; omega
        · simp only [PosEdge.downTriangle_e2,
          mem_hexagon_down_iff] at hd; omega
      · refine mem_boundaryVertices_of_incident_not_mem_edges hwR
          (Or.inr (by simp [PosEdge.tgt_eq_step])) (e := ⟨⟨wa, wb - 1⟩, .e2⟩) ?_
        rintro (hu | hd)
        · simp only [PosEdge.upTriangle_e2,
            mem_hexagon_up_iff] at hu; omega
        · simp only [PosEdge.downTriangle_e2,
          mem_hexagon_down_iff] at hd; omega
      · refine mem_boundaryVertices_of_incident_not_mem_edges hwR (Or.inl rfl)
          (e := ⟨⟨wa, wb⟩, .e1⟩) ?_
        rintro (hu | hd)
        · simp only [PosEdge.upTriangle_e1,
          mem_hexagon_up_iff] at hu; omega
        · simp only [PosEdge.downTriangle_e1,
            mem_hexagon_down_iff] at hd; omega
      · refine mem_boundaryVertices_of_incident_not_mem_edges hwR (Or.inl rfl)
          (e := ⟨⟨wa, wb⟩, .e2⟩) ?_
        rintro (hu | hd)
        · simp only [PosEdge.upTriangle_e2,
            mem_hexagon_up_iff] at hu; omega
        · simp only [PosEdge.downTriangle_e2,
          mem_hexagon_down_iff] at hd; omega
    constructor
    · -- Lower bound `hexLowerHeight n ⟨a, b⟩ ≤ h ⟨a, b⟩`:
      -- Walk along a `+1`-slope ray of the active face of `hexLowerHeight` to `∂⬡_n`:
      -- `.e2` when `-a ≥ max (-b) 0`, and `.e1` otherwise.
      by_cases h1 : -a ≥ -b ∧ -a ≥ 0
      · let k : ℕ := (min (n : ℤ) (a + n) - b).toNat
        have hstep := hdir_walk .e2 ⟨a, b⟩ k fun j hj =>
          hedge_in _ (by simp [inHexagonVert_iff]; omega)
            (by simp [inHexagonVert_iff, PosEdge.tgt_eq_step]; omega)
        dsimp only at hstep
        have hbd : TriVertex.mk a (b + k) ∈ (hexagon n).boundaryVertices :=
          hbd_vert _ (by simp [inHexagonVert_iff]; omega) (by dsimp; omega)
        have ha_eq := hagree _ hbd
        simp only [hexLowerHeight] at ha_eq ⊢
        omega
      · let k : ℕ := (min (n : ℤ) (b + n) - a).toNat
        have hstep := hdir_walk .e1 ⟨a, b⟩ k fun j hj =>
          hedge_in _ (by simp [inHexagonVert_iff]; omega)
            (by simp [inHexagonVert_iff, PosEdge.tgt_eq_step]; omega)
        dsimp only at hstep
        have hbd : TriVertex.mk (a + k) b ∈ (hexagon n).boundaryVertices :=
          hbd_vert _ (by simp [inHexagonVert_iff]; omega) (by dsimp; omega)
        have ha_eq := hagree _ hbd
        simp only [hexLowerHeight] at ha_eq ⊢
        omega
    · -- Upper bound `h ⟨a, b⟩ ≤ hexUpperHeight n ⟨a, b⟩`:
      -- Walk INTO `⟨a, b⟩` from `∂⬡_n` along a `+1`-slope ray of `hexUpperHeight`:
      -- `.e2` when `a ≥ max b 0`, and `.e1` otherwise.
      by_cases h1 : a ≥ b ∧ a ≥ 0
      · let k : ℕ := (b - max (-(n : ℤ)) (a - n)).toNat
        have hstep := hdir_walk .e2 ⟨a, b - k⟩ k fun j hj =>
          hedge_in _ (by simp [inHexagonVert_iff]; omega)
            (by simp [inHexagonVert_iff, PosEdge.tgt_eq_step]; omega)
        dsimp only at hstep
        have hbd : TriVertex.mk a (b - k) ∈ (hexagon n).boundaryVertices :=
          hbd_vert _ (by simp [inHexagonVert_iff]; omega) (by dsimp; omega)
        have ha_eq := hagree _ hbd
        have hend : TriVertex.mk a (b - k + k) = ⟨a, b⟩ := TriVertex.ext rfl (by dsimp; omega)
        rw [hend] at hstep
        simp only [hexLowerHeight, hexUpperHeight] at ha_eq ⊢
        omega
      · let k : ℕ := (a - max (-(n : ℤ)) (b - n)).toNat
        have hstep := hdir_walk .e1 ⟨a - k, b⟩ k fun j hj =>
          hedge_in _ (by simp [inHexagonVert_iff]; omega)
            (by simp [inHexagonVert_iff, PosEdge.tgt_eq_step]; omega)
        dsimp only at hstep
        have hbd : TriVertex.mk (a - k) b ∈ (hexagon n).boundaryVertices :=
          hbd_vert _ (by simp [inHexagonVert_iff]; omega) (by dsimp; omega)
        have ha_eq := hagree _ hbd
        have hend : TriVertex.mk (a - k + k) b = ⟨a, b⟩ := TriVertex.ext (by dsimp; omega) rfl
        rw [hend] at hstep
        simp only [hexLowerHeight, hexUpperHeight] at ha_eq ⊢
        omega

/-- **Advancing Surface Algorithm specialized to the Calisson Puzzle (`Corollary maincalissons`,
`main.tex:340-344, 1076-1081`)**: skips Step 1 by using the trivial empty/full `n × n × n` cube
extremal cuts `hexExtremalHeights hn`. -/
noncomputable def calissonAdvancingSurface {n : ℕ} (hn : 1 ≤ n) {X₂ : Set PosEdge}
    (hX₂ : X₂ ⊆ (hexagon n).intEdges) :
    TimeM ℕ (Option (TilingSolution (hexagon n) ∅ X₂)) :=
  advancingSurfaceFromBounds (hexagon_isFinite n) (hexagon_isSimplyConnected hn)
    (Set.empty_subset _) hX₂ (hexExtremalHeights hn)

/-- **Corollary `maincalissons` (Correctness, `main.tex:340-344`)**:
`calissonAdvancingSurface` returns a valid tiling of `Tiling(⬡_n, ∅, X₂)` if and only if the
Calisson puzzle instance admits a solution. -/
theorem calissonAdvancingSurface_isSome_iff {n : ℕ} (hn : 1 ≤ n) {X₂ : Set PosEdge}
    (hX₂ : X₂ ⊆ (hexagon n).intEdges) :
    (calissonAdvancingSurface hn hX₂).ret.isSome ↔
      Nonempty (TilingSolution (hexagon n) ∅ X₂) :=
  advancingSurfaceFromBounds_isSome_iff (hexagon_isFinite n) (hexagon_isSimplyConnected hn)
    (Set.empty_subset _) hX₂ (hexExtremalHeights hn)

/-- **Corollary `maincalissons` (Time Complexity `O(n³)`, `main.tex:340-344, 1080-1081`)**:
for any `n ≥ 1`, `calissonAdvancingSurface` runs in at most `287 * n³` operations. -/
theorem calissonAdvancingSurface_time_bound {n : ℕ} (hn : 1 ≤ n) {X₂ : Set PosEdge}
    (hX₂ : X₂ ⊆ (hexagon n).intEdges) :
    (calissonAdvancingSurface hn hX₂).time ≤ 287 * n ^ 3 := by
  have h1 := advancingSurfaceFromBounds_time_le (hexagon_isFinite n)
    (hexagon_isSimplyConnected hn) (Set.empty_subset _) hX₂ (hexExtremalHeights hn)
  have hcard_eq : (Region.vertices_finite_of_isFinite (hexagon_isFinite n)).toFinset.card =
      3 * n ^ 2 + 3 * n + 1 := by
    have hset : (Region.vertices_finite_of_isFinite (hexagon_isFinite n)).toFinset =
        hexagonVerticesFinset n := by
      ext v
      rw [Set.Finite.mem_toFinset, mem_hexagonVerticesFinset hn]
    rw [hset]
    exact hexagon_vertices_card n
  dsimp only [calissonAdvancingSurface, hexExtremalHeights] at h1 ⊢
  rw [hcard_eq] at h1
  have hn1 : 1 ≤ n := hn
  have hpoly : (13 * n + 28) * (3 * n ^ 2 + 3 * n + 1) ≤ 287 * n ^ 3 := by nlinarith
  exact le_trans h1 hpoly

/-! ### Joint Non-Vacuity & Benchmark Witnesses -/

/-- Joint non-vacuity witness (solvable Calisson puzzle on `⬡_2` with nonempty `X₂`):
requiring the central interior edge `⟨(0, 0), .e1⟩` to be salient admits a valid tiling, and both
`calissonAdvancingSurface` and `solveTilingBellmanFord` return `some T`. -/
theorem calisson_hex2_solvable_witness :
    let X₂ : Set PosEdge := {⟨⟨0, 0⟩, .e1⟩}
    ∃ (hX₂ : X₂ ⊆ (hexagon 2).intEdges),
      Nonempty (TilingSolution (hexagon 2) ∅ X₂) ∧
      (calissonAdvancingSurface (n := 2) (by decide) hX₂).ret.isSome = true := by
  intro X₂
  have hX₂ : X₂ ⊆ (hexagon 2).intEdges := by
    rintro e rfl
    exact ⟨by simp [mem_hexagon_up_iff],
      by simp [mem_hexagon_down_iff]⟩
  have hne : Nonempty (TilingSolution (hexagon 2) ∅ X₂) := by
    rw [nonempty_tiling_iff_nonempty_dc (hexagon_isSimplyConnected (by decide))
      (Set.empty_subset _) hX₂]
    refine ⟨⟨hexLowerHeight 2, fun u v w he => ?_⟩⟩
    rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, heR, rfl, rfl, rfl⟩ |
        ⟨e, he2, _, hlr, rfl⟩
    · exact (hexExtremalHeights (n := 2) (by decide)).hMin_dc e.src e.tgt 1
        (Or.inl ⟨e, heR, rfl, rfl, rfl⟩)
    · rcases heX with (hb | h1) | h2
      · exact (hexExtremalHeights (n := 2) (by decide)).hMin_dc e.tgt e.src (-1)
          (Or.inr (Or.inl ⟨e, Or.inl (Or.inl hb), heR, rfl, rfl, rfl⟩))
      · exact False.elim h1
      · rcases h2 with rfl
        simp [PosEdge.tgt_eq_step, hexLowerHeight]
    · rcases he2 with rfl
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [PosEdge.leftVertex_eq_stepBack, PosEdge.rightVertex_eq_stepBack, hexLowerHeight]
  exact ⟨hX₂, hne, (calissonAdvancingSurface_isSome_iff (by decide) hX₂).mpr hne⟩

/-- Joint non-vacuity witness (unsolvable Calisson puzzle on `⬡_2` with nonempty `X₂`):
forbidding all three edges of the central triangle `⟨(0, 0), .up⟩` creates an absorbing cycle of
weight `-3`, so no tiling exists and `calissonAdvancingSurface` returns `none`. -/
theorem calisson_hex2_unsolvable_witness :
    let X₂ : Set PosEdge := {⟨⟨0, 0⟩, .e1⟩, ⟨⟨1, 0⟩, .e2⟩, ⟨⟨1, 1⟩, .e3⟩}
    ∃ (hX₂ : X₂ ⊆ (hexagon 2).intEdges),
      ¬ Nonempty (TilingSolution (hexagon 2) ∅ X₂) ∧
      (calissonAdvancingSurface (n := 2) (by decide) hX₂).ret = none := by
  intro X₂
  have hX₂ : X₂ ⊆ (hexagon 2).intEdges := by
    rintro e (rfl | rfl | rfl)
    · exact ⟨by simp [mem_hexagon_up_iff],
        by simp [mem_hexagon_down_iff]⟩
    · exact ⟨by simp [mem_hexagon_up_iff],
        by simp [mem_hexagon_down_iff]⟩
    · exact ⟨by simp [mem_hexagon_up_iff],
        by simp [mem_hexagon_down_iff]⟩
  have hno : ¬ Nonempty (TilingSolution (hexagon 2) ∅ X₂) := by
    rintro ⟨⟨T, hno_ov, _⟩⟩
    have ht : TriFace.mk ⟨0, 0⟩ .up ∈ (hexagon 2).triangles := by
      simp [mem_hexagon_up_iff]
    obtain ⟨d, hd, _⟩ := T.unique_overlapped_edge_of_triangle ht
    cases d
    · exact hno_ov ⟨⟨0, 0⟩, .e1⟩ (Or.inr (Or.inl rfl)) (by simpa using hd)
    · exact hno_ov ⟨⟨1, 0⟩, .e2⟩ (Or.inr (Or.inr (Or.inl rfl))) (by simpa using hd)
    · exact hno_ov ⟨⟨1, 1⟩, .e3⟩ (Or.inr (Or.inr (Or.inr rfl))) (by simpa using hd)
  have hnone : (calissonAdvancingSurface (n := 2) (by decide) hX₂).ret = none := by
    cases h : (calissonAdvancingSurface (n := 2) (by decide) hX₂).ret with
    | none => rfl
    | some _ =>
      exfalso
      exact hno ((calissonAdvancingSurface_isSome_iff (by decide) hX₂).mp (by simp [h]))
  exact ⟨hX₂, hno, hnone⟩

/-- Joint non-vacuity witnesses for tiling the entire infinite triangular grid `Tiling(△, X₁, X₂)`
with nonempty finite constraint sets `X₁` and `X₂` (both a feasible and an infeasible instance). -/
theorem infinite_grid_witnesses :
    (Nonempty (TilingSolution fullTriGrid
        ({⟨⟨0, 0⟩, .e1⟩} : Finset PosEdge) ({⟨⟨0, 0⟩, .e2⟩} : Finset PosEdge)) ∧
      (decideInfiniteTiling {⟨⟨0, 0⟩, .e1⟩} {⟨⟨0, 0⟩, .e2⟩}).ret = true) ∧
    (¬ Nonempty (TilingSolution fullTriGrid
        ({⟨⟨0, 0⟩, .e1⟩, ⟨⟨1, 0⟩, .e2⟩} : Finset PosEdge) ({⟨⟨1, 1⟩, .e3⟩} : Finset PosEdge)) ∧
      (decideInfiniteTiling {⟨⟨0, 0⟩, .e1⟩, ⟨⟨1, 0⟩, .e2⟩} {⟨⟨1, 1⟩, .e3⟩}).ret = false) := by
  have hsol : Nonempty (TilingSolution fullTriGrid
      ({⟨⟨0, 0⟩, .e1⟩} : Finset PosEdge) ({⟨⟨0, 0⟩, .e2⟩} : Finset PosEdge)) := by
    rw [nonempty_tiling_iff_nonempty_dc fullTriGrid_isSimplyConnected
      (fun _ _ => Or.inl (Set.mem_univ _)) (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)]
    refine ⟨⟨fun v => v.a + v.b + 3 * max (-v.a) (max (-v.b) 0), fun u v w he => ?_⟩⟩
    rcases he with ⟨e, _, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨e, he2, _, hlr, rfl⟩
    · rcases e with ⟨⟨a, b⟩, d⟩; cases d <;> simp [PosEdge.tgt_eq_step] <;> omega
    · rcases heX with (hb | h1) | h2
      · exact False.elim (hb.2 ⟨Set.mem_univ _, Set.mem_univ _⟩)
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h1
        subst h1; simp [PosEdge.tgt_eq_step]
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h2
        subst h2; simp [PosEdge.tgt_eq_step]
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he2
      subst he2
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [PosEdge.leftVertex_eq_stepBack, PosEdge.rightVertex_eq_stepBack]
  have hunsol : ¬ Nonempty (TilingSolution fullTriGrid
      ({⟨⟨0, 0⟩, .e1⟩, ⟨⟨1, 0⟩, .e2⟩} : Finset PosEdge) ({⟨⟨1, 1⟩, .e3⟩} : Finset PosEdge)) := by
    rintro ⟨⟨T, hno_ov, _⟩⟩
    obtain ⟨d, hd, _⟩ := T.unique_overlapped_edge_of_triangle (Set.mem_univ ⟨⟨0, 0⟩, .up⟩)
    cases d
    · exact hno_ov ⟨⟨0, 0⟩, .e1⟩ (Or.inl (by simp)) (by simpa using hd)
    · exact hno_ov ⟨⟨1, 0⟩, .e2⟩ (Or.inl (by simp)) (by simpa using hd)
    · exact hno_ov ⟨⟨1, 1⟩, .e3⟩ (Or.inr (by simp)) (by simpa using hd)
  refine ⟨⟨hsol, (decideInfiniteTiling_correct _ _).mpr hsol⟩, ⟨hunsol, ?_⟩⟩
  cases h : (decideInfiniteTiling {⟨⟨0, 0⟩, .e1⟩, ⟨⟨1, 0⟩, .e2⟩} {⟨⟨1, 1⟩, .e3⟩}).ret with
  | false => rfl
  | true => exact absurd ((decideInfiniteTiling_correct _ _).mp h) hunsol

end Papers.arxiv_2603_02476
