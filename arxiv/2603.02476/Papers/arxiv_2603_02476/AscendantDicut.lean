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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2603_02476.SimpleConnectivity
import Mathlib.Order.Int.LeastGreatest

/-!
# Ascendant Graph, Enhanced Ascendant Graph, and Directed Cuts

This module formalizes Sections 4.3–4.4 of *Lozenge Tiling by Computing Distances*
(`arXiv:2603.02476`, `main.tex:580-880`):

- the ascendant directed graph $\mathcal{H}_R = (\square_R^3, \wedge_R)$ (`ascendantDigraph`) on
  cubes projecting into $R^0$, its acyclicity (`ascendantDigraph_acyclic`), and its
  $\mathbb{Z}$-periodicity along $(1,1,1)$ (`ascendantDigraph_periodic`);
- directed cuts (`IsDicut`) and the no-double-crossing property along directed paths
  (`IsDicut.no_double_cross`, `main.tex:650`);
- the Claim (`main.tex:655-657`) that the roof of any lozenge tiling of a simply connected region
  defines a dicut of $\mathcal{H}_R$ (`roof_defines_dicut`);
- the four cube families $B_k, L_k, R_k, F_k$ around an edge (`cubeB`, `cubeL`, `cubeR`,
  `cubeF`, `main.tex:725-732`) and the enhanced ascendant graph $\mathcal{H}_R^{X_1, X_2}$
  (`enhancedDigraph`, `main.tex:783-797`);
- **Proposition `propi`** (`main.tex:801-806`) characterizing solutions of `Tiling(R, X₁, X₂)` as
  projections of dicuts of $\mathcal{H}_R^{X_1, X_2}$, uniquely up to $(1,1,1)$-translation
  (`tiling_isSolution_iff_dicut`, `dicut_yields_tilingSolution`, `dicut_unique_up_to_shift`);
- extraction of the maximum cube height function `dicutMaxHeight` from any dicut of
  $\mathcal{H}_R$ (Section 4.4, `main.tex:864-879`).

## Main definitions

- `Papers.arxiv_2603_02476.ascendantDigraph`: the ascendant graph $\mathcal{H}_R$.
- `Papers.arxiv_2603_02476.IsDicut`: directed cut `(bot, botᶜ)` of a `Digraph`.
- `Papers.arxiv_2603_02476.cubeB`, `cubeL`, `cubeR`, `cubeF`: the cubes around an edge.
- `Papers.arxiv_2603_02476.enhancedDigraph`: the enhanced ascendant graph
  $\mathcal{H}_R^{X_1, X_2}$.
- `Papers.arxiv_2603_02476.dicutProj`: the lozenges obtained by projecting a dicut under
  $\varphi$.
- `Papers.arxiv_2603_02476.dicutMaxHeight`: the maximum height below a dicut in each fiber
  $\varphi^{-1}(v)$.

## Main results

- `Papers.arxiv_2603_02476.roof_defines_dicut`: Claim (`main.tex:655-657`).
- `Papers.arxiv_2603_02476.tiling_isSolution_iff_dicut`,
  `Papers.arxiv_2603_02476.dicut_yields_tilingSolution`,
  `Papers.arxiv_2603_02476.dicut_unique_up_to_shift`: Proposition `propi` (`main.tex:801-809`).
-/

public section

namespace Papers.arxiv_2603_02476

/-! ### Directed cuts and the ascendant graph `ℋ_R` -/

/-- A **directed cut** (dicut) of a directed graph `G` is a nonempty proper subset `bot` of
vertices such that every edge crossing the cut goes from `bot` to `botᶜ` (equivalently, `bot` is
closed under predecessors in `G`). -/
@[expose] def IsDicut {V : Type*} (G : Digraph V) (bot : Set V) : Prop :=
  bot.Nonempty ∧ botᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ bot → u ∈ bot

/-- A directed walk cannot be crossed twice by a dicut (`main.tex:650`): once a vertex lies
outside `bot`, every vertex reachable from it also lies outside `bot`. -/
theorem IsDicut.no_double_cross {V : Type*} {G : Digraph V} {bot : Set V}
    (hbot : IsDicut G bot) {u v : V} (hp : Relation.ReflTransGen G.Adj u v) (hu : u ∉ bot) :
    v ∉ bot := by
  induction hp with
  | refl => exact hu
  | tail _ hadj ih =>
    intro hv
    exact ih (hbot.2.2 _ _ hadj hv)

/-- Subtype of cubes belonging to `□_R³`. -/
abbrev RegionCube (R : Region) : Type := {c : Cube // c ∈ R.cubes}

/-- Translation of a cube in `□_R³` by `(k, k, k)`. -/
@[expose] def RegionCube.shift {R : Region} (c : RegionCube R) (k : ℤ) : RegionCube R :=
  ⟨c.1.shift k, (Region.mem_cubes_iff R _).mpr
    (by rw [Cube.proj_shift]; exact (Region.mem_cubes_iff R _).mp c.2)⟩

/-- The **ascendant graph** `ℋ_R = (□_R³, ∧_R)` (`main.tex:595-607`): there is a directed edge
`c → c'` iff `c' = c.step d` for some `d : Dir` and the projected edge `φ(c) → φ(c')` belongs
to `R¹`. -/
@[expose] def ascendantDigraph (R : Region) : Digraph (RegionCube R) where
  Adj u v := ∃ d : Dir, v.1 = u.1.step d ∧ PosEdge.mk u.1.proj d ∈ R.edges

theorem ascendantDigraph_adj_iff {R : Region} {u v : RegionCube R} :
    (ascendantDigraph R).Adj u v ↔
      ∃ d : Dir, v.1 = u.1.step d ∧ PosEdge.mk u.1.proj d ∈ R.edges :=
  Iff.rfl

theorem ascendantDigraph_height_lt {R : Region} {u v : RegionCube R}
    (h : Relation.TransGen (ascendantDigraph R).Adj u v) : u.1.height < v.1.height := by
  induction h with
  | single hadj =>
    obtain ⟨d, hstep, _⟩ := hadj
    rw [hstep, Cube.height_step]
    omega
  | tail _ hadj ih =>
    obtain ⟨d, hstep, _⟩ := hadj
    rw [hstep, Cube.height_step]
    omega

/-- The ascendant graph `ℋ_R` is acyclic (a DAG, `main.tex:625`). -/
theorem ascendantDigraph_acyclic (R : Region) (u : RegionCube R) :
    ¬ Relation.TransGen (ascendantDigraph R).Adj u u := fun h =>
  lt_irrefl _ (ascendantDigraph_height_lt h)

/-- The ascendant graph `ℋ_R` is invariant under `(k, k, k)`-translations (`main.tex:626-627`). -/
theorem ascendantDigraph_periodic (R : Region) (u v : RegionCube R) (k : ℤ) :
    (ascendantDigraph R).Adj u v ↔
      (ascendantDigraph R).Adj (u.shift k) (v.shift k) := by
  constructor
  · rintro ⟨d, hstep, he⟩
    refine ⟨d, ?_, ?_⟩
    · simp [RegionCube.shift, hstep]
    · simpa [RegionCube.shift] using he
  · rintro ⟨d, hstep, he⟩
    refine ⟨d, ?_, ?_⟩
    · simp only [RegionCube.shift, Cube.step_shift] at hstep
      have := congrArg (fun c : Cube => c.shift (-k)) hstep
      simpa using this
    · simpa [RegionCube.shift] using he

/-- **Claim (`main.tex:655-657`)**: the roof of a lozenge tiling `T` of a simply connected region
`R` defines a dicut of the ascendant graph `ℋ_R`. -/
theorem roof_defines_dicut {R : Region} (hR : R.IsSimplyConnected) (T : Tiling R) :
    ∃ (h : TriVertex → ℤ),
      (∀ v ∈ R.vertices, h v ≡ v.baseHeight [ZMOD 3]) ∧
      (∀ e ∈ R.edges, h e.tgt - h e.src = tilingCochain T e) ∧
      IsDicut (ascendantDigraph R) {c : RegionCube R | c.1.height ≤ h c.1.proj} ∧
      {f : SquareFace | f.projEdge ∈ R.edges ∧
        ∃ (hu : f.base ∈ R.cubes) (hv : f.base.step f.dir ∈ R.cubes),
          (⟨f.base, hu⟩ : RegionCube R) ∈ {c : RegionCube R | c.1.height ≤ h c.1.proj} ∧
          (⟨f.base.step f.dir, hv⟩ : RegionCube R) ∉
            {c : RegionCube R | c.1.height ≤ h c.1.proj}} = roofOfHeight R h := by
  obtain ⟨h, hmod, hdiff, _, _, _⟩ := thurston_roof_lift hR T
  refine ⟨h, hmod, hdiff, ?_, ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨v₀.liftAtHeight (h v₀), by simp [hv₀]⟩, ?_⟩
      simp [TriVertex.height_liftAtHeight (hmod v₀ hv₀)]
    · refine ⟨⟨(v₀.liftAtHeight (h v₀)).shift 1, by simp [hv₀]⟩, ?_⟩
      simp [TriVertex.height_liftAtHeight (hmod v₀ hv₀)]
    · intro u v ⟨d, hstep, he⟩ hv
      simp only [Set.mem_ofPred_eq] at hv ⊢
      have hd := hdiff ⟨u.1.proj, d⟩ he
      rw [hstep, Cube.height_step, TriVertex.proj_step] at hv
      simp only [tilingCochain_eq_ite, PosEdge.tgt_eq_step] at hd
      split_ifs at hd <;> omega
  · ext f
    simp only [mem_roofOfHeight_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, _, _, hlo, hhi⟩
      exact ⟨he, hlo, by omega⟩
    · rintro ⟨he, hlo, hhi⟩
      refine ⟨he, R.src_mem_vertices_of_mem_edges he, ?_, hlo, by omega⟩
      simpa [SquareFace.projEdge_eq_mk, PosEdge.tgt_eq_step] using
        R.tgt_mem_vertices_of_mem_edges he

/-! ### The cube families `B_k, L_k, R_k, F_k` and enhanced ascendant graph `ℋ_R^{X₁, X₂}` -/

/-- The cube `F_k` associated with an edge `e` at level `k` (`main.tex:729`). -/
@[expose] def cubeF (e : PosEdge) (k : ℤ) : Cube := e.src.lift k

/-- The cube `B_k` associated with an edge `e` at level `k` (`main.tex:730`). -/
@[expose] def cubeB (e : PosEdge) (k : ℤ) : Cube := ((e.src.lift k).step e.dir).shift (-1)

/-- The left lateral cube `L_k` associated with an edge `e` at level `k` (`main.tex:727`). -/
@[expose] def cubeL (e : PosEdge) (k : ℤ) : Cube := (e.src.lift k).stepBack e.dir.prev

/-- The right lateral cube `R_k` associated with an edge `e` at level `k` (`main.tex:728`). -/
@[expose] def cubeR (e : PosEdge) (k : ℤ) : Cube := (e.src.lift k).stepBack e.dir.next

@[simp] theorem proj_cubeF (e : PosEdge) (k : ℤ) : (cubeF e k).proj = e.src := by
  rw [cubeF]; exact TriVertex.proj_lift e.src k

@[simp] theorem proj_cubeB (e : PosEdge) (k : ℤ) : (cubeB e k).proj = e.tgt := by
  simp [cubeB, PosEdge.tgt_eq_step]

@[simp] theorem proj_cubeL (e : PosEdge) (k : ℤ) : (cubeL e k).proj = e.leftVertex := by
  simp [cubeL, PosEdge.leftVertex_eq_stepBack]

@[simp] theorem proj_cubeR (e : PosEdge) (k : ℤ) : (cubeR e k).proj = e.rightVertex := by
  simp [cubeR, PosEdge.rightVertex_eq_stepBack]

@[simp] theorem height_cubeL_eq_cubeR (e : PosEdge) (k : ℤ) :
    (cubeL e k).height = (cubeR e k).height := by
  cases e.dir <;> simp [cubeL, cubeR]

theorem cubeB_step_next (e : PosEdge) (k : ℤ) :
    (cubeB e k).step e.dir.next = cubeL e k := by
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> ext <;>
    simp only [cubeB, cubeL, TriVertex.lift_x, TriVertex.lift_y, TriVertex.lift_z, Cube.step_e1,
      Cube.step_e2, Cube.step_e3, Cube.stepBack_e1, Cube.stepBack_e2, Cube.stepBack_e3,
        Cube.shift_x, Cube.shift_y, Cube.shift_z, Dir.next_e1, Dir.next_e2, Dir.next_e3,
          Dir.prev_e1, Dir.prev_e2, Dir.prev_e3] <;> omega

theorem cubeB_step_prev (e : PosEdge) (k : ℤ) :
    (cubeB e k).step e.dir.prev = cubeR e k := by
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> ext <;>
    simp only [cubeB, cubeR, TriVertex.lift_x, TriVertex.lift_y, TriVertex.lift_z, Cube.step_e1,
      Cube.step_e2, Cube.step_e3, Cube.stepBack_e1, Cube.stepBack_e2, Cube.stepBack_e3,
        Cube.shift_x, Cube.shift_y, Cube.shift_z, Dir.next_e1, Dir.next_e2, Dir.next_e3,
          Dir.prev_e1, Dir.prev_e2, Dir.prev_e3] <;> omega

theorem cubeL_step_prev (e : PosEdge) (k : ℤ) :
    (cubeL e k).step e.dir.prev = cubeF e k := by
  rw [cubeL, cubeF]; exact Cube.step_stepBack (e.src.lift k) e.dir.prev

theorem cubeR_step_next (e : PosEdge) (k : ℤ) :
    (cubeR e k).step e.dir.next = cubeF e k := by
  rw [cubeR, cubeF]; exact Cube.step_stepBack (e.src.lift k) e.dir.next

theorem cubeF_step_dir (e : PosEdge) (k : ℤ) :
    (cubeF e k).step e.dir = cubeB e (k + 1) := by
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> ext <;>
    simp only [cubeF, cubeB, TriVertex.lift_x, TriVertex.lift_y, TriVertex.lift_z, Cube.step_e1,
      Cube.step_e2, Cube.step_e3, Cube.shift_x, Cube.shift_y, Cube.shift_z] <;> omega

@[simp] theorem cubeL_shift (e : PosEdge) (k m : ℤ) :
    (cubeL e k).shift m = cubeL e (k + m) := by
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> ext <;>
    simp only [cubeL, TriVertex.lift_x, TriVertex.lift_y, TriVertex.lift_z, Cube.stepBack_e1,
      Cube.stepBack_e2, Cube.stepBack_e3, Cube.shift_x, Cube.shift_y, Cube.shift_z, Dir.prev_e1,
        Dir.prev_e2, Dir.prev_e3] <;> omega

@[simp] theorem cubeR_shift (e : PosEdge) (k m : ℤ) :
    (cubeR e k).shift m = cubeR e (k + m) := by
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> ext <;>
    simp only [cubeR, TriVertex.lift_x, TriVertex.lift_y, TriVertex.lift_z, Cube.stepBack_e1,
      Cube.stepBack_e2, Cube.stepBack_e3, Cube.shift_x, Cube.shift_y, Cube.shift_z, Dir.next_e1,
        Dir.next_e2, Dir.next_e3] <;> omega

/-- The **enhanced ascendant graph** `ℋ_R^{X₁, X₂}` (`main.tex:783-797`), obtained from `ℋ_R` by
adding unbreakable descending edges for `∂R ∪ X₁ ∪ X₂` and bidirectional lateral edges `L_k ↔ R_k`
for every `e ∈ X₂`. -/
@[expose] def enhancedDigraph (R : Region) (X₁ X₂ : Set PosEdge) : Digraph (RegionCube R) where
  Adj u v :=
    (ascendantDigraph R).Adj u v ∨
    (∃ d : Dir, u.1 = v.1.step d ∧ PosEdge.mk v.1.proj d ∈ R.boundaryEdges ∪ X₁ ∪ X₂) ∨
    (∃ e ∈ X₂, ∃ k : ℤ,
      (u.1 = cubeL e k ∧ v.1 = cubeR e k) ∨ (u.1 = cubeR e k ∧ v.1 = cubeL e k))

theorem ascendant_le_enhanced (R : Region) (X₁ X₂ : Set PosEdge) :
    ascendantDigraph R ≤ enhancedDigraph R X₁ X₂ :=
  fun _ _ h => Or.inl h

theorem enhancedDigraph_periodic (R : Region) (X₁ X₂ : Set PosEdge)
    (u v : RegionCube R) (k : ℤ) :
    (enhancedDigraph R X₁ X₂).Adj u v ↔
      (enhancedDigraph R X₁ X₂).Adj (u.shift k) (v.shift k) := by
  constructor
  · rintro (h | ⟨d, hstep, he⟩ | ⟨e, he, m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl ((ascendantDigraph_periodic R u v k).mp h)
    · refine Or.inr (Or.inl ⟨d, ?_, ?_⟩)
      · simp [RegionCube.shift, hstep]
      · simpa [RegionCube.shift] using he
    · exact Or.inr (Or.inr ⟨e, he, m + k, Or.inl ⟨by simp [RegionCube.shift, h1],
        by simp [RegionCube.shift, h2]⟩⟩)
    · exact Or.inr (Or.inr ⟨e, he, m + k, Or.inr ⟨by simp [RegionCube.shift, h1],
        by simp [RegionCube.shift, h2]⟩⟩)
  · rintro (h | ⟨d, hstep, he⟩ | ⟨e, he, m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl ((ascendantDigraph_periodic R u v k).mpr h)
    · refine Or.inr (Or.inl ⟨d, ?_, ?_⟩)
      · simp only [RegionCube.shift, Cube.step_shift] at hstep
        have := congrArg (fun c : Cube => c.shift (-k)) hstep
        simpa using this
      · simpa [RegionCube.shift] using he
    · refine Or.inr (Or.inr ⟨e, he, m - k, Or.inl ⟨?_, ?_⟩⟩)
      · have := congrArg (fun c : Cube => c.shift (-k)) h1
        simpa [RegionCube.shift, sub_eq_add_neg] using this
      · have := congrArg (fun c : Cube => c.shift (-k)) h2
        simpa [RegionCube.shift, sub_eq_add_neg] using this
    · refine Or.inr (Or.inr ⟨e, he, m - k, Or.inr ⟨?_, ?_⟩⟩)
      · have := congrArg (fun c : Cube => c.shift (-k)) h1
        simpa [RegionCube.shift, sub_eq_add_neg] using this
      · have := congrArg (fun c : Cube => c.shift (-k)) h2
        simpa [RegionCube.shift, sub_eq_add_neg] using this

/-! ### From dicuts to height functions (Section 4.4, `main.tex:864-879`) -/

/-- Helper: in `ℋ_R`, for any edge `e ∈ R¹` and cube `c` over `e.src`, there is a 1-step path
`c → c.step e.dir` and a 2-step path `c.step e.dir → ... → c.shift 1`. -/
private theorem ascendant_edge_loop {R : Region} {e : PosEdge} (he : e ∈ R.edges)
    (c : RegionCube R) (hc : c.1.proj = e.src) :
    let c' : RegionCube R := ⟨c.1.step e.dir, by
      simpa [hc, PosEdge.tgt_eq_step] using R.tgt_mem_vertices_of_mem_edges he⟩
    (ascendantDigraph R).Adj c c' ∧
    Relation.ReflTransGen (ascendantDigraph R).Adj c' (c.shift 1) := by
  intro c'
  refine ⟨⟨e.dir, rfl, by simpa [hc] using he⟩, ?_⟩
  rcases he with hu | hd
  · have hnext : PosEdge.mk c'.1.proj e.dir.next ∈ R.edges := by
      have hproj : c'.1.proj = e.tgt := by simp [c', hc, PosEdge.tgt_eq_step]
      rw [hproj, ← TriFace.upTriangle_edge_next e]
      exact R.edge_mem_edges_of_mem_triangles hu _
    let c'' : RegionCube R := ⟨c'.1.step e.dir.next, by
      simpa [PosEdge.tgt_eq_step] using R.tgt_mem_vertices_of_mem_edges hnext⟩
    have hprev : PosEdge.mk c''.1.proj e.dir.prev ∈ R.edges := by
      have hproj : c''.1.proj = e.leftVertex := by
        simp [c'', c', hc, PosEdge.leftVertex_eq_stepBack, TriVertex.step_next_eq_stepBack_prev]
      rw [hproj, ← TriFace.upTriangle_edge_prev e]
      exact R.edge_mem_edges_of_mem_triangles hu _
    have h1 : (ascendantDigraph R).Adj c' c'' := ⟨e.dir.next, rfl, hnext⟩
    have h2 : (ascendantDigraph R).Adj c'' (c.shift 1) :=
      ⟨e.dir.prev, (Cube.step_cycle c.1 e.dir).symm, hprev⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
  · have hprev : PosEdge.mk c'.1.proj e.dir.prev ∈ R.edges := by
      have hproj : c'.1.proj = e.tgt := by simp [c', hc, PosEdge.tgt_eq_step]
      rw [hproj, ← TriFace.downTriangle_edge_prev e]
      exact R.edge_mem_edges_of_mem_triangles hd _
    let c'' : RegionCube R := ⟨c'.1.step e.dir.prev, by
      simpa [PosEdge.tgt_eq_step] using R.tgt_mem_vertices_of_mem_edges hprev⟩
    have hnext : PosEdge.mk c''.1.proj e.dir.next ∈ R.edges := by
      have hproj : c''.1.proj = e.rightVertex := by
        simp [c'', c', hc, PosEdge.rightVertex_eq_stepBack, TriVertex.step_prev_eq_stepBack_next]
      rw [hproj, ← TriFace.downTriangle_edge_next e]
      exact R.edge_mem_edges_of_mem_triangles hd _
    have h1 : (ascendantDigraph R).Adj c' c'' := ⟨e.dir.prev, rfl, hprev⟩
    have h2 : (ascendantDigraph R).Adj c'' (c.shift 1) :=
      ⟨e.dir.next, (Cube.step_cycle_rev c.1 e.dir).symm, hnext⟩
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

/-- For any cube `c ∈ □_R³`, `c` reaches `c.shift 1` in `ℋ_R` (in 3 steps around any incident
triangle). -/
theorem ascendant_reaches_shift_one {R : Region} (c : RegionCube R) :
    Relation.ReflTransGen (ascendantDigraph R).Adj c (c.shift 1) := by
  obtain ⟨e, he, hv⟩ := R.mem_vertices_iff_exists_edge.mp c.2
  rcases hv with hsrc | htgt
  · obtain ⟨h1, h2⟩ := ascendant_edge_loop he c hsrc
    exact Relation.ReflTransGen.head h1 h2
  · let c₀ : RegionCube R := ⟨c.1.stepBack e.dir, by
      have hproj : (c.1.stepBack e.dir).proj = e.src := by
        rw [TriVertex.proj_stepBack, htgt]; exact TriVertex.stepBack_step _ _
      simpa [hproj] using R.src_mem_vertices_of_mem_edges he⟩
    have hc0 : c₀.1.proj = e.src := by
      simp only [c₀, TriVertex.proj_stepBack, htgt]; exact TriVertex.stepBack_step _ _
    obtain ⟨h1, h2⟩ := ascendant_edge_loop he c₀ hc0
    have hceq : (⟨c₀.1.step e.dir, by
        simpa [hc0, PosEdge.tgt_eq_step] using R.tgt_mem_vertices_of_mem_edges he⟩ :
        RegionCube R) = c := by
      apply Subtype.ext; simp [c₀]
    rw [hceq] at h2
    have h3 : (ascendantDigraph R).Adj (c₀.shift 1) (c.shift 1) := by
      rw [← hceq]; exact (ascendantDigraph_periodic R c₀ _ 1).mp h1
    exact h2.tail h3

/-- In a connected region `R`, every dicut `bot` of `ℋ_R` has a maximum cube height in every
vertical fiber `φ⁻¹(v)` (`v ∈ R⁰`), which completely characterizes `bot`. -/
theorem dicut_exists_maxHeight {R : Region} (hconn : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
    Nonempty (GridWalk R u v)) {bot : Set (RegionCube R)}
    (hbot : IsDicut (ascendantDigraph R) bot) :
    ∃ h : TriVertex → ℤ,
      (∀ v ∈ R.vertices, h v ≡ v.baseHeight [ZMOD 3]) ∧
      (∀ c : RegionCube R, c ∈ bot ↔ c.1.height ≤ h c.1.proj) := by
  -- Downward closure along vertical shifts `k ↦ v.lift k`:
  have hshift_down : ∀ (c : RegionCube R) (n : ℕ), c.shift (n : ℤ) ∈ bot → c ∈ bot := by
    intro c n
    induction n generalizing c with
    | zero => simp [RegionCube.shift]
    | succ n ih =>
      intro hmem
      have hstep : Relation.ReflTransGen (ascendantDigraph R).Adj c (c.shift 1) :=
        ascendant_reaches_shift_one c
      have h1 : c.shift 1 ∈ bot := by
        have heq : (c.shift 1).shift (n : ℤ) = c.shift ((n + 1 : ℕ) : ℤ) := by
          apply Subtype.ext; simp [RegionCube.shift, add_comm]
        exact ih (c.shift 1) (by rwa [heq])
      by_contra hnot
      exact hbot.no_double_cross hstep hnot h1
  -- Show that every fiber `v ∈ R.vertices` has BOTH a cube in `bot` and a cube outside `bot`!
  have hfiber_step : ∀ {u v : TriVertex} (hu : u ∈ R.vertices) (hv : v ∈ R.vertices)
      (s : GridStep R u v),
      (∃ k : ℤ, (⟨u.lift k, by simp [hu]⟩ : RegionCube R) ∈ bot) →
      (∃ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∈ bot) := by
    intro u v hu hv s ⟨k, hk⟩
    cases s with
    | fwd e he h1 h2 =>
      subst h1; subst h2
      let cu : RegionCube R := ⟨e.src.lift k, by simp [hu]⟩
      have hpath := (ascendant_edge_loop he (cu.shift (-1)) (by simp [cu, RegionCube.shift])).2
      have heq : (cu.shift (-1)).shift 1 = cu := by apply Subtype.ext; simp [RegionCube.shift]
      rw [heq] at hpath
      have hcv' : (⟨(cu.shift (-1)).1.step e.dir, by
        simpa [cu, RegionCube.shift, PosEdge.tgt_eq_step] using hv⟩ : RegionCube R) ∈ bot := by
        by_contra hnot
        exact hbot.no_double_cross hpath hnot hk
      exact ⟨((cu.shift (-1)).1.step e.dir).z, by
        have heqz : (e.tgt.lift ((cu.shift (-1)).1.step e.dir).z) =
            (cu.shift (-1)).1.step e.dir := by
          have hproj : ((cu.shift (-1)).1.step e.dir).proj = e.tgt := by
            simp [cu, RegionCube.shift, PosEdge.tgt_eq_step]
          rw [← hproj]; exact TriVertex.lift_proj_z _
        convert hcv' using 1; exact Subtype.ext heqz⟩
    | bwd e he h1 h2 =>
      subst h1; subst h2
      let c0 : RegionCube R := ⟨(e.tgt.lift k).stepBack e.dir, by
        have hproj : ((e.tgt.lift k).stepBack e.dir).proj = e.src := by
          simp [PosEdge.tgt_eq_step]
        simpa [hproj] using hv⟩
      have hadj : (ascendantDigraph R).Adj c0
          ⟨e.tgt.lift k, by simp [hu]⟩ := by
        refine ⟨e.dir, by simp [c0], ?_⟩
        have hproj : c0.1.proj = e.src := by simp [c0, PosEdge.tgt_eq_step]
        simpa [hproj] using he
      have hc0_in : c0 ∈ bot := hbot.2.2 _ _ hadj hk
      exact ⟨c0.1.z, by
        have heqz : e.src.lift c0.1.z = c0.1 := by
          have hproj : c0.1.proj = e.src := by simp [c0, PosEdge.tgt_eq_step]
          rw [← hproj]; exact TriVertex.lift_proj_z _
        convert hc0_in using 1; exact Subtype.ext heqz⟩
  have hfiber_out_step : ∀ {u v : TriVertex} (hu : u ∈ R.vertices) (hv : v ∈ R.vertices)
      (s : GridStep R u v),
      (∃ k : ℤ, (⟨u.lift k, by simp [hu]⟩ : RegionCube R) ∉ bot) →
      (∃ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∉ bot) := by
    intro u v hu hv s ⟨k, hk⟩
    cases s with
    | fwd e he h1 h2 =>
      subst h1; subst h2
      let cu : RegionCube R := ⟨e.src.lift k, by simp [hu]⟩
      obtain ⟨hadj, _⟩ := ascendant_edge_loop he cu (by simp [cu])
      have hout : (⟨cu.1.step e.dir, by
          simpa [cu, PosEdge.tgt_eq_step] using hv⟩ :
          RegionCube R) ∉ bot := fun hmem => hk (hbot.2.2 _ _ hadj hmem)
      exact ⟨(cu.1.step e.dir).z, by
        have heqz : e.tgt.lift (cu.1.step e.dir).z = cu.1.step e.dir := by
          have hproj : (cu.1.step e.dir).proj = e.tgt := by simp [cu, PosEdge.tgt_eq_step]
          rw [← hproj]; exact TriVertex.lift_proj_z _
        exact fun h => hout (by convert h using 1; exact Subtype.ext heqz.symm)⟩
    | bwd e he h1 h2 =>
      subst h1; subst h2
      let c0 : RegionCube R := ⟨(e.tgt.lift k).stepBack e.dir, by
        have hproj : ((e.tgt.lift k).stepBack e.dir).proj = e.src := by simp [PosEdge.tgt_eq_step]
        simpa [hproj] using hv⟩
      have hc0 : c0.1.proj = e.src := by simp [c0, PosEdge.tgt_eq_step]
      obtain ⟨_, h2⟩ := ascendant_edge_loop he c0 hc0
      have hceq : (⟨c0.1.step e.dir, by
          simpa [hc0, PosEdge.tgt_eq_step] using hu⟩ :
          RegionCube R) = ⟨e.tgt.lift k, by simp [hu]⟩ := by
        apply Subtype.ext; simp [c0]
      rw [hceq] at h2
      have hout : c0.shift 1 ∉ bot := hbot.no_double_cross h2 hk
      exact ⟨(c0.shift 1).1.z, by
        have heqz : e.src.lift (c0.shift 1).1.z = (c0.shift 1).1 := by
          have hproj : (c0.shift 1).1.proj = e.src := by simp [RegionCube.shift, hc0]
          rw [← hproj]; exact TriVertex.lift_proj_z _
        exact fun h => hout (by convert h using 1; exact Subtype.ext heqz.symm)⟩
  have hfiber_in_walk : ∀ {u v : TriVertex} (p : GridWalk R u v) (hu : u ∈ R.vertices)
      (hv : v ∈ R.vertices),
      (∃ k : ℤ, (⟨u.lift k, by simp [hu]⟩ : RegionCube R) ∈ bot) →
      (∃ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∈ bot) := by
    intro u v p
    induction p with
    | nil _ => intro _ _ h; exact h
    | @cons u w z s p ih =>
      intro hu hz h
      have hw : w ∈ R.vertices := by
        cases s with
        | fwd e he _ h2 => subst h2; exact R.tgt_mem_vertices_of_mem_edges he
        | bwd e he _ h2 => subst h2; exact R.src_mem_vertices_of_mem_edges he
      exact ih hw hz (hfiber_step hu hw s h)
  have hfiber_out_walk : ∀ {u v : TriVertex} (p : GridWalk R u v) (hu : u ∈ R.vertices)
      (hv : v ∈ R.vertices),
      (∃ k : ℤ, (⟨u.lift k, by simp [hu]⟩ : RegionCube R) ∉ bot) →
      (∃ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∉ bot) := by
    intro u v p
    induction p with
    | nil _ => intro _ _ h; exact h
    | @cons u w z s p ih =>
      intro hu hz h
      have hw : w ∈ R.vertices := by
        cases s with
        | fwd e he _ h2 => subst h2; exact R.tgt_mem_vertices_of_mem_edges he
        | bwd e he _ h2 => subst h2; exact R.src_mem_vertices_of_mem_edges he
      exact ih hw hz (hfiber_out_step hu hw s h)
  obtain ⟨c_in, hc_in⟩ := hbot.1
  obtain ⟨c_out, hc_out⟩ := hbot.2.1
  have hmax_k : ∀ v (hv : v ∈ R.vertices),
      ∃ k₀ : ℤ, ∀ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∈ bot ↔
        k ≤ k₀ := by
    intro v hv
    obtain ⟨p1⟩ := hconn c_in.1.proj c_in.2 v hv
    obtain ⟨p2⟩ := hconn c_out.1.proj c_out.2 v hv
    have hin : ∃ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∈ bot :=
      hfiber_in_walk p1 c_in.2 hv
        ⟨c_in.1.z, by convert hc_in using 1; exact Subtype.ext (TriVertex.lift_proj_z _)⟩
    have hout : ∃ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∉ bot :=
      hfiber_out_walk p2 c_out.2 hv
        ⟨c_out.1.z, fun h => hc_out (by
          convert h using 1; exact Subtype.ext (TriVertex.lift_proj_z _).symm)⟩
    obtain ⟨k₁, hk₁⟩ := hin
    obtain ⟨k₂, hk₂⟩ := hout
    have hbdd : ∀ k : ℤ, (⟨v.lift k, by simp [hv]⟩ : RegionCube R) ∈ bot →
      k ≤ k₂ := by
      intro k hk
      by_contra hlt
      have hsh : RegionCube.shift (R := R) ⟨v.lift k₂, by simp [hv]⟩
          ((k - k₂).toNat : ℤ) = (⟨v.lift k, by simp [hv]⟩ : RegionCube R) := by
        apply Subtype.ext; ext <;> simp [RegionCube.shift] <;> omega
      exact hk₂ (hshift_down ⟨v.lift k₂, by simp [hv]⟩ (k - k₂).toNat
        (by rwa [hsh]))
    obtain ⟨k₀, hk₀in, hk₀max⟩ :=
      Int.exists_greatest_of_bdd (P := fun k => (⟨v.lift k, by simp [hv]⟩ :
        RegionCube R) ∈ bot) ⟨k₂, fun k hk => hbdd k hk⟩ ⟨k₁, hk₁⟩
    refine ⟨k₀, fun k => ⟨fun hk => hk₀max k hk, fun hle => ?_⟩⟩
    have hsh : RegionCube.shift (R := R) ⟨v.lift k, by simp [hv]⟩
        ((k₀ - k).toNat : ℤ) = (⟨v.lift k₀, by simp [hv]⟩ : RegionCube R) := by
      apply Subtype.ext; ext <;> simp [RegionCube.shift] <;> omega
    exact hshift_down ⟨v.lift k, by simp [hv]⟩ (k₀ - k).toNat (by rwa [hsh])
  classical
  let h : TriVertex → ℤ := fun v =>
    if hv : v ∈ R.vertices then v.baseHeight + 3 * (hmax_k v hv).choose else 0
  refine ⟨h, ?_, ?_⟩
  · intro v hv
    simp only [h, hv, ↓reduceDIte]
    rw [Int.modEq_iff_dvd]
    exact ⟨-(hmax_k v hv).choose, by omega⟩
  · intro c
    have hc_proj : c.1.proj ∈ R.vertices := c.2
    have hc_eq : c = ⟨c.1.proj.lift c.1.z, by simp⟩ :=
      Subtype.ext (TriVertex.lift_proj_z c.1).symm
    conv_lhs => rw [hc_eq]
    rw [(hmax_k c.1.proj hc_proj).choose_spec c.1.z]
    simp only [h, hc_proj, ↓reduceDIte]
    have hht : c.1.height = c.1.proj.baseHeight + 3 * c.1.z := by
      rw [← TriVertex.height_lift c.1.proj c.1.z, TriVertex.lift_proj_z]
    omega

/-- The height function `h : TriVertex → ℤ` giving the maximum height of a cube in `φ⁻¹(v)`
belonging to a dicut `bot` of `ℋ_R` (Section 4.4, `main.tex:866-875`). -/
noncomputable def dicutMaxHeight {R : Region}
    (hconn : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices, Nonempty (GridWalk R u v))
    {bot : Set (RegionCube R)} (hbot : IsDicut (ascendantDigraph R) bot) : TriVertex → ℤ :=
  (dicut_exists_maxHeight hconn hbot).choose

theorem dicutMaxHeight_modEq {R : Region}
    (hconn : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices, Nonempty (GridWalk R u v))
    {bot : Set (RegionCube R)} (hbot : IsDicut (ascendantDigraph R) bot)
    {v : TriVertex} (hv : v ∈ R.vertices) :
    dicutMaxHeight hconn hbot v ≡ v.baseHeight [ZMOD 3] :=
  (dicut_exists_maxHeight hconn hbot).choose_spec.1 v hv

theorem mem_dicut_iff_height_le {R : Region}
    (hconn : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices, Nonempty (GridWalk R u v))
    {bot : Set (RegionCube R)} (hbot : IsDicut (ascendantDigraph R) bot) (c : RegionCube R) :
    c ∈ bot ↔ c.1.height ≤ dicutMaxHeight hconn hbot c.1.proj :=
  (dicut_exists_maxHeight hconn hbot).choose_spec.2 c

/-! ### Projection of a dicut and Proposition `propi` (`main.tex:801-809`) -/

/-- The set of lozenges (represented by their overlapped grid edges) obtained by projecting under
`φ` all ascendant edges of `ℋ_R` crossed by a dicut `bot`. -/
@[expose] def dicutProj (R : Region) (bot : Set (RegionCube R)) : Set PosEdge :=
  {e | e ∈ R.edges ∧ ∃ (u v : RegionCube R),
    u.1.proj = e.src ∧ v.1 = u.1.step e.dir ∧ u ∈ bot ∧ v ∉ bot}

/-- Every dicut of `ℋ_R^{X₁, X₂}` induces a height function satisfying all local edge constraints
(ascendant `+1`, descending `-1` on `∂R ∪ X₁ ∪ X₂`, lateral `0` on `X₂`). -/
theorem dicutMaxHeight_constraints {R : Region}
    (hconn : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices, Nonempty (GridWalk R u v))
    {X₁ X₂ : Set PosEdge} (hX₂ : X₂ ⊆ R.intEdges)
    {bot : Set (RegionCube R)} (hbot : IsDicut (enhancedDigraph R X₁ X₂) bot) :
    let h := dicutMaxHeight hconn (hbot := (⟨hbot.1, hbot.2.1,
      fun u v hadj => hbot.2.2 u v (Or.inl hadj)⟩ : IsDicut (ascendantDigraph R) bot))
    (∀ e ∈ R.edges, h e.tgt - h e.src ≤ 1) ∧
    (∀ e ∈ R.boundaryEdges ∪ X₁ ∪ X₂, e ∈ R.edges → h e.src - h e.tgt ≤ -1) ∧
    (∀ e ∈ X₂, h e.leftVertex = h e.rightVertex) := by
  have hbot0 : IsDicut (ascendantDigraph R) bot :=
    ⟨hbot.1, hbot.2.1, fun u v hadj => hbot.2.2 u v (Or.inl hadj)⟩
  set h := dicutMaxHeight hconn hbot0
  have hmem : ∀ c : RegionCube R, c ∈ bot ↔ c.1.height ≤ h c.1.proj :=
    mem_dicut_iff_height_le hconn hbot0
  have hmod : ∀ v ∈ R.vertices, h v ≡ v.baseHeight [ZMOD 3] :=
    fun v hv => dicutMaxHeight_modEq hconn hbot0 hv
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hs := R.src_mem_vertices_of_mem_edges he
    have ht := R.tgt_mem_vertices_of_mem_edges he
    let cv : RegionCube R := ⟨e.tgt.liftAtHeight (h e.tgt), by simp [ht]⟩
    let cu : RegionCube R := ⟨cv.1.stepBack e.dir, by
      have hp : (cv.1.stepBack e.dir).proj = e.src := by
        simp [cv, PosEdge.tgt_eq_step]
      simpa [hp] using hs⟩
    have hadj : (ascendantDigraph R).Adj cu cv := by
      refine ⟨e.dir, by simp [cu], ?_⟩
      have hp : cu.1.proj = e.src := by simp [cu, cv, PosEdge.tgt_eq_step]
      simpa [hp] using he
    have hcv_in : cv ∈ bot := by
      rw [hmem]
      simp [cv, TriVertex.height_liftAtHeight (hmod e.tgt ht)]
    have hcu_in : cu ∈ bot := hbot0.2.2 cu cv hadj hcv_in
    rw [hmem] at hcu_in
    have hp : cu.1.proj = e.src := by simp [cu, cv, PosEdge.tgt_eq_step]
    have hht : cu.1.height = h e.tgt - 1 := by
      simp [cu, cv, TriVertex.height_liftAtHeight (hmod e.tgt ht)]
    rw [hp, hht] at hcu_in
    omega
  · intro e heX heR
    have hs := R.src_mem_vertices_of_mem_edges heR
    have ht := R.tgt_mem_vertices_of_mem_edges heR
    let cu : RegionCube R := ⟨e.src.liftAtHeight (h e.src), by simp [hs]⟩
    let cv : RegionCube R := ⟨cu.1.step e.dir, by
      have hp : (cu.1.step e.dir).proj = e.tgt := by simp [cu, PosEdge.tgt_eq_step]
      simpa [hp] using ht⟩
    have hadj : (enhancedDigraph R X₁ X₂).Adj cv cu := by
      refine Or.inr (Or.inl ⟨e.dir, rfl, ?_⟩)
      have hp : cu.1.proj = e.src := by simp [cu]
      simpa [hp] using heX
    have hcu_in : cu ∈ bot := by
      rw [hmem]; simp [cu, TriVertex.height_liftAtHeight (hmod e.src hs)]
    have hcv_in : cv ∈ bot := hbot.2.2 cv cu hadj hcu_in
    rw [hmem] at hcv_in
    have hp : cv.1.proj = e.tgt := by simp [cv, cu, PosEdge.tgt_eq_step]
    have hht : cv.1.height = h e.src + 1 := by
      simp [cv, cu, TriVertex.height_liftAtHeight (hmod e.src hs)]
    rw [hp, hht] at hcv_in
    omega
  · intro e he
    have hint := hX₂ he
    have hL := R.leftVertex_mem_vertices_of_mem_intEdges hint
    have hR' := R.rightVertex_mem_vertices_of_mem_intEdges hint
    -- Show `h e.leftVertex ≤ h e.rightVertex` and symmetrically `h e.rightVertex ≤ h e.leftVertex`
    have hle : ∀ (v₁ v₂ : TriVertex), (v₁ = e.leftVertex ∧ v₂ = e.rightVertex) ∨
        (v₁ = e.rightVertex ∧ v₂ = e.leftVertex) → h v₁ ≤ h v₂ := by
      intro v₁ v₂ hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let cL : RegionCube R := ⟨e.leftVertex.liftAtHeight (h e.leftVertex), by
          simp [hL]⟩
        have hhtL : cL.1.height = h e.leftVertex :=
          TriVertex.height_liftAtHeight (hmod _ hL)
        obtain ⟨k, hk⟩ : ∃ k : ℤ, cL.1 = cubeL e k := by
          have hp : (cubeL e 0).proj = cL.1.proj := by simp [cL]
          obtain ⟨k, hk⟩ := (Cube.proj_eq_iff _ _).mp hp
          exact ⟨k, by rw [hk]; simp⟩
        let cR : RegionCube R := ⟨cubeR e k, by simp [hR']⟩
        have hadj : (enhancedDigraph R X₁ X₂).Adj cR cL :=
          Or.inr (Or.inr ⟨e, he, k, Or.inr ⟨rfl, hk⟩⟩)
        have hcL_in : cL ∈ bot := by rw [hmem]; simp [cL, hhtL]
        have hcR_in : cR ∈ bot := hbot.2.2 cR cL hadj hcL_in
        rw [hmem] at hcR_in
        have hhtR : cR.1.height = h e.leftVertex := by
          rw [← hhtL, hk]; simp [cR]
        rw [hhtR] at hcR_in
        simp only [cR, proj_cubeR] at hcR_in
        omega
      · let cR : RegionCube R := ⟨e.rightVertex.liftAtHeight (h e.rightVertex), by
          simp [hR']⟩
        have hhtR : cR.1.height = h e.rightVertex :=
          TriVertex.height_liftAtHeight (hmod _ hR')
        obtain ⟨k, hk⟩ : ∃ k : ℤ, cR.1 = cubeR e k := by
          have hp : (cubeR e 0).proj = cR.1.proj := by simp [cR]
          obtain ⟨k, hk⟩ := (Cube.proj_eq_iff _ _).mp hp
          exact ⟨k, by rw [hk]; simp⟩
        let cL : RegionCube R := ⟨cubeL e k, by simp [hL]⟩
        have hadj : (enhancedDigraph R X₁ X₂).Adj cL cR :=
          Or.inr (Or.inr ⟨e, he, k, Or.inl ⟨rfl, hk⟩⟩)
        have hcR_in : cR ∈ bot := by rw [hmem]; simp [cR, hhtR]
        have hcL_in : cL ∈ bot := hbot.2.2 cL cR hadj hcR_in
        rw [hmem] at hcL_in
        have hhtL : cL.1.height = h e.rightVertex := by
          rw [← hhtR, hk]; simp [cL]
        rw [hhtL] at hcL_in
        simp only [cL, proj_cubeL] at hcL_in
        omega
    exact le_antisymm (hle _ _ (Or.inl ⟨rfl, rfl⟩)) (hle _ _ (Or.inr ⟨rfl, rfl⟩))

/-- Helper: around any triangle `t ∈ R²`, a mod-3-congruent height function satisfying
`h v - h u ≤ 1` on all positive edges of `R` has `h e.tgt - h e.src = -2` on **exactly one** edge
of `t` and `+1` on the other two edges. -/
theorem congruent_height_edge_values {R : Region} {h : TriVertex → ℤ}
    (hmod : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
      h v - h u ≡ v.baseHeight - u.baseHeight [ZMOD 3])
    (hpos : ∀ e ∈ R.edges, h e.tgt - h e.src ≤ 1)
    {t : TriFace} (ht : t ∈ R.triangles) :
    ∃! d : Dir, h (t.edge d).tgt - h (t.edge d).src ≠ 1 := by
  have he1 := R.edge_mem_edges_of_mem_triangles ht .e1
  have he2 := R.edge_mem_edges_of_mem_triangles ht .e2
  have he3 := R.edge_mem_edges_of_mem_triangles ht .e3
  have hd_mod : ∀ d : Dir, h (t.edge d).tgt - h (t.edge d).src ≡ 1 [ZMOD 3] := by
    intro d
    have he := R.edge_mem_edges_of_mem_triangles ht d
    have hm := hmod _ (R.src_mem_vertices_of_mem_edges he) _ (R.tgt_mem_vertices_of_mem_edges he)
    have hbh := TriVertex.baseHeight_step_modEq (t.edge d).src (t.edge d).dir
    rw [Int.modEq_iff_dvd] at hm hbh ⊢
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k2, hk2⟩ := hbh
    exact ⟨k1 + k2, by simp only [PosEdge.tgt_eq_step] at hk1 ⊢; omega⟩
  have hsum : (h (t.edge .e1).tgt - h (t.edge .e1).src) +
      (h (t.edge .e2).tgt - h (t.edge .e2).src) +
      (h (t.edge .e3).tgt - h (t.edge .e3).src) = 0 := by
    rcases t with ⟨v, o⟩
    cases o
    · obtain ⟨c1, c2, c3⟩ := TriFace.edge_cycle_up v
      rw [c1, c2, c3]; omega
    · obtain ⟨c1, c2, c3⟩ := TriFace.edge_cycle_down v
      rw [c1, c2, c3]; omega
  have h1le := hpos _ he1
  have h2le := hpos _ he2
  have h3le := hpos _ he3
  have h1m := Int.modEq_iff_dvd.mp (hd_mod .e1)
  have h2m := Int.modEq_iff_dvd.mp (hd_mod .e2)
  have h3m := Int.modEq_iff_dvd.mp (hd_mod .e3)
  obtain ⟨k1, hk1⟩ := h1m
  obtain ⟨k2, hk2⟩ := h2m
  obtain ⟨k3, hk3⟩ := h3m
  have hk_sum : k1 + k2 + k3 = 1 := by omega
  have hk1_ge : 0 ≤ k1 := by omega
  have hk2_ge : 0 ≤ k2 := by omega
  have hk3_ge : 0 ≤ k3 := by omega
  have hcases : (k1 = 1 ∧ k2 = 0 ∧ k3 = 0) ∨ (k1 = 0 ∧ k2 = 1 ∧ k3 = 0) ∨
      (k1 = 0 ∧ k2 = 0 ∧ k3 = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨.e1, by omega, ?_⟩
    intro d hd; cases d <;> first | rfl | omega
  · refine ⟨.e2, by omega, ?_⟩
    intro d hd; cases d <;> first | rfl | omega
  · refine ⟨.e3, by omega, ?_⟩
    intro d hd; cases d <;> first | rfl | omega

/-- Helper: on every edge `e ∈ R¹`, a mod-3-congruent height function satisfying `h v - h u ≤ 1`
has `h e.tgt - h e.src ∈ {1, -2}`. -/
theorem congruent_height_edge_eq_one_or_neg_two {R : Region} {h : TriVertex → ℤ}
    (hmod : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
      h v - h u ≡ v.baseHeight - u.baseHeight [ZMOD 3])
    (hpos : ∀ e ∈ R.edges, h e.tgt - h e.src ≤ 1)
    {e : PosEdge} (he : e ∈ R.edges) :
    h e.tgt - h e.src = 1 ∨ h e.tgt - h e.src = -2 := by
  have htri : ∃ t ∈ R.triangles, t.edge e.dir = e := by
    rcases he with hu | hd
    · exact ⟨e.upTriangle, hu, TriFace.upTriangle_edge e⟩
    · exact ⟨e.downTriangle, hd, TriFace.downTriangle_edge e⟩
  obtain ⟨t, ht, hte⟩ := htri
  have he1 := R.edge_mem_edges_of_mem_triangles ht .e1
  have he2 := R.edge_mem_edges_of_mem_triangles ht .e2
  have he3 := R.edge_mem_edges_of_mem_triangles ht .e3
  have hd_mod : ∀ d : Dir, h (t.edge d).tgt - h (t.edge d).src ≡ 1 [ZMOD 3] := by
    intro d
    have he' := R.edge_mem_edges_of_mem_triangles ht d
    have hm := hmod _ (R.src_mem_vertices_of_mem_edges he') _ (R.tgt_mem_vertices_of_mem_edges he')
    have hbh := TriVertex.baseHeight_step_modEq (t.edge d).src (t.edge d).dir
    rw [Int.modEq_iff_dvd] at hm hbh ⊢
    obtain ⟨k1, hk1⟩ := hm; obtain ⟨k2, hk2⟩ := hbh
    exact ⟨k1 + k2, by simp only [PosEdge.tgt_eq_step] at hk1 ⊢; omega⟩
  have hsum : (h (t.edge .e1).tgt - h (t.edge .e1).src) +
      (h (t.edge .e2).tgt - h (t.edge .e2).src) +
      (h (t.edge .e3).tgt - h (t.edge .e3).src) = 0 := by
    rcases t with ⟨v, o⟩
    cases o
    · obtain ⟨c1, c2, c3⟩ := TriFace.edge_cycle_up v; rw [c1, c2, c3]; omega
    · obtain ⟨c1, c2, c3⟩ := TriFace.edge_cycle_down v; rw [c1, c2, c3]; omega
  obtain ⟨k1, hk1⟩ := Int.modEq_iff_dvd.mp (hd_mod .e1)
  obtain ⟨k2, hk2⟩ := Int.modEq_iff_dvd.mp (hd_mod .e2)
  obtain ⟨k3, hk3⟩ := Int.modEq_iff_dvd.mp (hd_mod .e3)
  have h1le := hpos _ he1; have h2le := hpos _ he2; have h3le := hpos _ he3
  rw [← hte]
  cases e.dir <;> omega

/-- Recovering a tiling from a mod-3-congruent height function satisfying the local constraints:
tiles are precisely the edges of `R¹` with `h e.tgt - h e.src = -2` (equivalently `≠ 1`). -/
@[expose] def tilingOfCongruentHeight {R : Region} {X₁ X₂ : Set PosEdge}
    (_hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges)
    {h : TriVertex → ℤ}
    (hmod : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
      h v - h u ≡ v.baseHeight - u.baseHeight [ZMOD 3])
    (hpos : ∀ e ∈ R.edges, h e.tgt - h e.src ≤ 1)
    (hneg : ∀ e ∈ R.boundaryEdges ∪ X₁ ∪ X₂, h e.src - h e.tgt ≤ -1)
    (hlat : ∀ e ∈ X₂, h e.leftVertex = h e.rightVertex) :
    TilingSolution R X₁ X₂ := by
  let tiles : Set PosEdge := {e | e ∈ R.edges ∧ h e.tgt - h e.src = -2}
  have hsub : tiles ⊆ R.intEdges := by
    intro e ⟨heR, hdiff⟩
    by_contra hni
    have hb : e ∈ R.boundaryEdges := ⟨heR, hni⟩
    have hn := hneg e (Or.inl (Or.inl hb))
    omega
  have hcov : ∀ t ∈ R.triangles, ∃! e, e ∈ tiles ∧ (e.upTriangle = t ∨ e.downTriangle = t) := by
    intro t ht
    obtain ⟨d, hd, huniq⟩ := congruent_height_edge_values hmod hpos ht
    have heR := R.edge_mem_edges_of_mem_triangles ht d
    have hval := (congruent_height_edge_eq_one_or_neg_two hmod hpos heR).resolve_left hd
    refine ⟨t.edge d, ⟨⟨heR, hval⟩, (TriFace.incident_iff (t.edge d) t).mpr (by simp)⟩, ?_⟩
    rintro e ⟨⟨_, hdiff⟩, hinc⟩
    have hte : t.edge e.dir = e := (TriFace.incident_iff e t).mp hinc
    have hdeq : e.dir = d := huniq e.dir (by dsimp only; rw [hte]; omega)
    rw [← hte, hdeq]
  let T : Tiling R := ⟨tiles, hsub, hcov⟩
  refine ⟨T, ?_, ?_⟩
  · intro e he hmem
    rcases he with h1 | h2
    · have hn := hneg e (Or.inl (Or.inr h1)); have := hmem.2; omega
    · have hn := hneg e (Or.inr h2); have := hmem.2; omega
  · intro e he hu hd heq_dir
    have hne_e : e ∉ T.tiles := by
      intro hmem; have hn := hneg e (Or.inr he); have := hmem.2; omega
    have htile_u := T.tileOf_mem hu
    have htile_d := T.tileOf_mem hd
    have heq_u := T.tileOf_eq_edge hu
    have heq_d := T.tileOf_eq_edge hd
    have hne_dir : (T.tileOf hu).dir ≠ e.dir := by
      intro hdir
      rw [hdir, TriFace.upTriangle_edge] at heq_u
      exact hne_e (heq_u ▸ htile_u)
    have hcases := Dir.eq_or_eq_next_or_eq_prev e.dir (T.tileOf hu).dir
    have hhe_val : h e.tgt - h e.src = 1 :=
      (congruent_height_edge_eq_one_or_neg_two hmod hpos
        (R.intEdges_subset_edges (hX₂ he))).resolve_right (fun h2 =>
          hne_e ⟨R.intEdges_subset_edges (hX₂ he), h2⟩)
    have hL_eq_R := hlat e he
    rcases hcases.resolve_left hne_dir with hnext | hprev
    · -- `(T.tileOf hu).dir = e.dir.next`, and `(T.tileOf hd).dir = e.dir.next`!
      rw [hnext, TriFace.upTriangle_edge_next] at heq_u
      rw [← heq_dir, hnext, TriFace.downTriangle_edge_next] at heq_d
      have h1 : h e.leftVertex - h e.tgt = -2 := by
        have := htile_u.2
        rw [← heq_u] at this
        simpa [PosEdge.tgt_eq_step, PosEdge.leftVertex_eq_stepBack,
          TriVertex.step_next_eq_stepBack_prev] using this
      have h2 : h e.src - h e.rightVertex = -2 := by
        have := htile_d.2
        rw [← heq_d] at this
        simpa [PosEdge.tgt_eq_step] using this
      omega
    · -- `(T.tileOf hu).dir = e.dir.prev`, and `(T.tileOf hd).dir = e.dir.prev`!
      rw [hprev, TriFace.upTriangle_edge_prev] at heq_u
      rw [← heq_dir, hprev, TriFace.downTriangle_edge_prev] at heq_d
      have h1 : h e.src - h e.leftVertex = -2 := by
        have := htile_u.2
        rw [← heq_u] at this
        simpa [PosEdge.tgt_eq_step] using this
      have h2 : h e.rightVertex - h e.tgt = -2 := by
        have := htile_d.2
        rw [← heq_d] at this
        simpa [PosEdge.tgt_eq_step, PosEdge.rightVertex_eq_stepBack,
          TriVertex.step_prev_eq_stepBack_next] using this
      omega

theorem mem_tilingOfCongruentHeight_tiles {R : Region} {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) {h : TriVertex → ℤ}
    (hmod : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
      h v - h u ≡ v.baseHeight - u.baseHeight [ZMOD 3])
    (hpos : ∀ e ∈ R.edges, h e.tgt - h e.src ≤ 1)
    (hneg : ∀ e ∈ R.boundaryEdges ∪ X₁ ∪ X₂, h e.src - h e.tgt ≤ -1)
    (hlat : ∀ e ∈ X₂, h e.leftVertex = h e.rightVertex) (e : PosEdge) :
    e ∈ (tilingOfCongruentHeight hX₁ hX₂ hmod hpos hneg hlat).1.tiles ↔
      e ∈ R.edges ∧ h e.tgt - h e.src = -2 := by rfl

/-- **Proposition `propi` (`main.tex:801-806`), converse direction**: the projection under `φ` of
every dicut of the enhanced ascendant graph `ℋ_R^{X₁, X₂}` is a valid solution of
`Tiling(R, X₁, X₂)`. -/
theorem dicut_yields_tilingSolution {R : Region}
    (hconn : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices, Nonempty (GridWalk R u v))
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges)
    {bot : Set (RegionCube R)} (hbot : IsDicut (enhancedDigraph R X₁ X₂) bot) :
    ∃ T : TilingSolution R X₁ X₂, T.1.tiles = dicutProj R bot := by
  have hbot0 : IsDicut (ascendantDigraph R) bot :=
    ⟨hbot.1, hbot.2.1, fun u v hadj => hbot.2.2 u v (Or.inl hadj)⟩
  set h := dicutMaxHeight hconn hbot0 with hh_def
  have hmod1 : ∀ v ∈ R.vertices, h v ≡ v.baseHeight [ZMOD 3] :=
    fun v hv => dicutMaxHeight_modEq hconn hbot0 hv
  have hmod : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
      h v - h u ≡ v.baseHeight - u.baseHeight [ZMOD 3] := fun u hu v hv =>
    (hmod1 v hv).sub (hmod1 u hu)
  obtain ⟨hpos, hneg0, hlat⟩ := dicutMaxHeight_constraints hconn hX₂ hbot
  have hneg : ∀ e ∈ R.boundaryEdges ∪ X₁ ∪ X₂, h e.src - h e.tgt ≤ -1 := by
    intro e he
    refine hneg0 e he ?_
    rcases he with (hb | h1) | h2
    · exact R.boundaryEdges_subset_edges hb
    · exact hX₁ h1
    · exact R.intEdges_subset_edges (hX₂ h2)
  refine ⟨tilingOfCongruentHeight hX₁ hX₂ hmod hpos hneg hlat, ?_⟩
  ext e
  simp only [tilingOfCongruentHeight, dicutProj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨heR, hdiff⟩
    refine ⟨heR, ?_⟩
    have hs := R.src_mem_vertices_of_mem_edges heR
    have ht := R.tgt_mem_vertices_of_mem_edges heR
    let u : RegionCube R := ⟨e.src.liftAtHeight (h e.src), by simp [hs]⟩
    let v : RegionCube R := ⟨u.1.step e.dir, by
      have hp : (u.1.step e.dir).proj = e.tgt := by simp [u, PosEdge.tgt_eq_step]
      simpa [hp] using ht⟩
    refine ⟨u, v, by simp [u], rfl, ?_, ?_⟩
    · rw [mem_dicut_iff_height_le hconn hbot0, ← hh_def]
      simp [u, TriVertex.height_liftAtHeight (hmod1 _ hs)]
    · rw [mem_dicut_iff_height_le hconn hbot0, ← hh_def]
      have hp : v.1.proj = e.tgt := by simp [v, u, PosEdge.tgt_eq_step]
      have hht : v.1.height = h e.src + 1 := by
        simp [v, u, TriVertex.height_liftAtHeight (hmod1 _ hs)]
      rw [hp, hht]; omega
  · rintro ⟨heR, u, v, hu_proj, hv_step, hu_in, hv_out⟩
    refine ⟨heR, ?_⟩
    rw [mem_dicut_iff_height_le hconn hbot0, ← hh_def] at hu_in hv_out
    rw [hu_proj] at hu_in
    rw [hv_step, Cube.height_step, TriVertex.proj_step, hu_proj] at hv_out
    exact (congruent_height_edge_eq_one_or_neg_two hmod hpos heR).resolve_left (by
      simp only [PosEdge.tgt_eq_step] at hv_out ⊢; omega)

/-- **Proposition `propi` (`main.tex:801-806`)**: for a simply connected region `R` and constraint
sets `X₁ ⊆ R¹`, `X₂ ⊆ int(R¹)`, a lozenge tiling `T` of `R` is a solution of `Tiling(R, X₁, X₂)`
if and only if `T` is the projection under `φ` of a dicut of the enhanced ascendant graph
`ℋ_R^{X₁, X₂}`. -/
theorem tiling_isSolution_iff_dicut {R : Region} (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) (T : Tiling R) :
    T.IsSolution R X₁ X₂ ↔
      ∃ bot : Set (RegionCube R),
        IsDicut (enhancedDigraph R X₁ X₂) bot ∧ dicutProj R bot = T.tiles := by
  constructor
  · intro hsol
    obtain ⟨h, hmod, hdiff, hbot0, _⟩ := roof_defines_dicut hR T
    let bot : Set (RegionCube R) := {c : RegionCube R | c.1.height ≤ h c.1.proj}
    have hbot_enh : IsDicut (enhancedDigraph R X₁ X₂) bot := by
      refine ⟨hbot0.1, hbot0.2.1, ?_⟩
      intro u v hadj hv
      rcases hadj with hasc | ⟨d, hstep, heX⟩ | ⟨e, he2, k, ⟨huL, hvR⟩ | ⟨huR, hvL⟩⟩
      · exact hbot0.2.2 u v hasc hv
      · have heR : PosEdge.mk v.1.proj d ∈ R.edges := by
          rcases heX with (hb | h1) | h2
          · exact R.boundaryEdges_subset_edges hb
          · exact hX₁ h1
          · exact R.intEdges_subset_edges (hX₂ h2)
        have hnot : PosEdge.mk v.1.proj d ∉ T.tiles := by
          rcases heX with (hb | h1) | h2
          · intro hm; exact hb.2 (T.subset_intEdges hm)
          · exact hsol.1 _ (Or.inl h1)
          · exact hsol.1 _ (Or.inr h2)
        have hd := hdiff ⟨v.1.proj, d⟩ heR
        simp only [tilingCochain_eq_ite, hnot, ↓reduceIte, PosEdge.tgt_eq_step] at hd
        simp only [bot, Set.mem_ofPred_eq] at hv ⊢
        rw [hstep, Cube.height_step, TriVertex.proj_step]
        omega
      · -- Lateral edge `L_k → R_k` for `e ∈ X₂`: saliency forces equal lateral heights!
        have hint := hX₂ he2
        have hne_e : e ∉ T.tiles := hsol.1 e (Or.inr he2)
        have hsal := hsol.2 e he2 hint.1 hint.2
        have hL_eq_R : h e.leftVertex = h e.rightVertex := by
          have heR := R.intEdges_subset_edges hint
          have hde := hdiff e heR
          simp only [tilingCochain_eq_ite, hne_e, ↓reduceIte] at hde
          have hu_dir_ne : (T.tileOf hint.1).dir ≠ e.dir := by
            intro hdir
            have := T.tileOf_eq_edge hint.1
            rw [hdir, TriFace.upTriangle_edge] at this
            exact hne_e (this ▸ T.tileOf_mem hint.1)
          have hd_dir_ne : (T.tileOf hint.2).dir ≠ e.dir := by
            intro hdir
            have := T.tileOf_eq_edge hint.2
            rw [hdir, TriFace.downTriangle_edge] at this
            exact hne_e (this ▸ T.tileOf_mem hint.2)
          have hu_cases := (Dir.eq_or_eq_next_or_eq_prev e.dir (T.tileOf hint.1).dir).resolve_left
            hu_dir_ne
          have hd_cases := (Dir.eq_or_eq_next_or_eq_prev e.dir (T.tileOf hint.2).dir).resolve_left
            hd_dir_ne
          rcases hu_cases with hu_n | hu_p <;> rcases hd_cases with hd_n | hd_p
          · exact absurd (hu_n.trans hd_n.symm) hsal
          · have heu := T.tileOf_eq_edge hint.1
            rw [hu_n, TriFace.upTriangle_edge_next] at heu
            have hed := T.tileOf_eq_edge hint.2
            rw [hd_p, TriFace.downTriangle_edge_prev] at hed
            have h1 := hdiff ⟨e.tgt, e.dir.next⟩ (by
              rw [← TriFace.upTriangle_edge_next e]
              exact R.edge_mem_edges_of_mem_triangles hint.1 _)
            have h2 := hdiff ⟨e.tgt, e.dir.prev⟩ (by
              rw [← TriFace.downTriangle_edge_prev e]
              exact R.edge_mem_edges_of_mem_triangles hint.2 _)
            have hm1 : PosEdge.mk e.tgt e.dir.next ∈ T.tiles := heu ▸ T.tileOf_mem hint.1
            have hm2 : PosEdge.mk e.tgt e.dir.prev ∈ T.tiles := hed ▸ T.tileOf_mem hint.2
            simp only [tilingCochain_eq_ite, hm1, hm2, ↓reduceIte] at h1 h2
            change h (e.tgt.step e.dir.next) - h e.tgt = -2 at h1
            change h (e.tgt.step e.dir.prev) - h e.tgt = -2 at h2
            rw [PosEdge.tgt_step_next] at h1
            rw [PosEdge.tgt_step_prev] at h2
            omega
          · have heu := T.tileOf_eq_edge hint.1
            rw [hu_p, TriFace.upTriangle_edge_prev] at heu
            have hed := T.tileOf_eq_edge hint.2
            rw [hd_n, TriFace.downTriangle_edge_next] at hed
            have h1 := hdiff ⟨e.leftVertex, e.dir.prev⟩ (by
              rw [← TriFace.upTriangle_edge_prev e]
              exact R.edge_mem_edges_of_mem_triangles hint.1 _)
            have h2 := hdiff ⟨e.rightVertex, e.dir.next⟩ (by
              rw [← TriFace.downTriangle_edge_next e]
              exact R.edge_mem_edges_of_mem_triangles hint.2 _)
            have hm1 : PosEdge.mk e.leftVertex e.dir.prev ∈ T.tiles := heu ▸ T.tileOf_mem hint.1
            have hm2 : PosEdge.mk e.rightVertex e.dir.next ∈ T.tiles := hed ▸ T.tileOf_mem hint.2
            simp only [tilingCochain_eq_ite, hm1, hm2, ↓reduceIte] at h1 h2
            change h (e.leftVertex.step e.dir.prev) - h e.leftVertex = -2 at h1
            change h (e.rightVertex.step e.dir.next) - h e.rightVertex = -2 at h2
            rw [PosEdge.leftVertex_step_prev] at h1
            rw [PosEdge.rightVertex_step_next] at h2
            omega
          · exact absurd (hu_p.trans hd_p.symm) hsal
        simp only [bot, Set.mem_ofPred_eq] at hv ⊢
        rw [huL, proj_cubeL]
        rw [hvR, proj_cubeR] at hv
        have := height_cubeL_eq_cubeR e k
        omega
      · -- Symmetric lateral edge `R_k → L_k`
        have hint := hX₂ he2
        have hne_e : e ∉ T.tiles := hsol.1 e (Or.inr he2)
        have hsal := hsol.2 e he2 hint.1 hint.2
        have hL_eq_R : h e.leftVertex = h e.rightVertex := by
          have hu_dir_ne : (T.tileOf hint.1).dir ≠ e.dir := by
            intro hdir
            have := T.tileOf_eq_edge hint.1
            rw [hdir, TriFace.upTriangle_edge] at this
            exact hne_e (this ▸ T.tileOf_mem hint.1)
          have hd_dir_ne : (T.tileOf hint.2).dir ≠ e.dir := by
            intro hdir
            have := T.tileOf_eq_edge hint.2
            rw [hdir, TriFace.downTriangle_edge] at this
            exact hne_e (this ▸ T.tileOf_mem hint.2)
          have hu_cases := (Dir.eq_or_eq_next_or_eq_prev e.dir (T.tileOf hint.1).dir).resolve_left
            hu_dir_ne
          have hd_cases := (Dir.eq_or_eq_next_or_eq_prev e.dir (T.tileOf hint.2).dir).resolve_left
            hd_dir_ne
          rcases hu_cases with hu_n | hu_p <;> rcases hd_cases with hd_n | hd_p
          · exact absurd (hu_n.trans hd_n.symm) hsal
          · have heu := T.tileOf_eq_edge hint.1
            rw [hu_n, TriFace.upTriangle_edge_next] at heu
            have hed := T.tileOf_eq_edge hint.2
            rw [hd_p, TriFace.downTriangle_edge_prev] at hed
            have h1 := hdiff ⟨e.tgt, e.dir.next⟩ (by
              rw [← TriFace.upTriangle_edge_next e]
              exact R.edge_mem_edges_of_mem_triangles hint.1 _)
            have h2 := hdiff ⟨e.tgt, e.dir.prev⟩ (by
              rw [← TriFace.downTriangle_edge_prev e]
              exact R.edge_mem_edges_of_mem_triangles hint.2 _)
            have hm1 : PosEdge.mk e.tgt e.dir.next ∈ T.tiles := heu ▸ T.tileOf_mem hint.1
            have hm2 : PosEdge.mk e.tgt e.dir.prev ∈ T.tiles := hed ▸ T.tileOf_mem hint.2
            simp only [tilingCochain_eq_ite, hm1, hm2, ↓reduceIte] at h1 h2
            change h (e.tgt.step e.dir.next) - h e.tgt = -2 at h1
            change h (e.tgt.step e.dir.prev) - h e.tgt = -2 at h2
            rw [PosEdge.tgt_step_next] at h1
            rw [PosEdge.tgt_step_prev] at h2
            omega
          · have heu := T.tileOf_eq_edge hint.1
            rw [hu_p, TriFace.upTriangle_edge_prev] at heu
            have hed := T.tileOf_eq_edge hint.2
            rw [hd_n, TriFace.downTriangle_edge_next] at hed
            have h1 := hdiff ⟨e.leftVertex, e.dir.prev⟩ (by
              rw [← TriFace.upTriangle_edge_prev e]
              exact R.edge_mem_edges_of_mem_triangles hint.1 _)
            have h2 := hdiff ⟨e.rightVertex, e.dir.next⟩ (by
              rw [← TriFace.downTriangle_edge_next e]
              exact R.edge_mem_edges_of_mem_triangles hint.2 _)
            have hm1 : PosEdge.mk e.leftVertex e.dir.prev ∈ T.tiles := heu ▸ T.tileOf_mem hint.1
            have hm2 : PosEdge.mk e.rightVertex e.dir.next ∈ T.tiles := hed ▸ T.tileOf_mem hint.2
            simp only [tilingCochain_eq_ite, hm1, hm2, ↓reduceIte] at h1 h2
            change h (e.leftVertex.step e.dir.prev) - h e.leftVertex = -2 at h1
            change h (e.rightVertex.step e.dir.next) - h e.rightVertex = -2 at h2
            rw [PosEdge.leftVertex_step_prev] at h1
            rw [PosEdge.rightVertex_step_next] at h2
            omega
          · exact absurd (hu_p.trans hd_p.symm) hsal
        simp only [bot, Set.mem_ofPred_eq] at hv ⊢
        rw [huR, proj_cubeR]
        rw [hvL, proj_cubeL] at hv
        have := height_cubeL_eq_cubeR e k
        omega
    refine ⟨bot, hbot_enh, ?_⟩
    ext e
    simp only [dicutProj, bot, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨heR, u, v, hu_proj, hv_step, hu_in, hv_out⟩
      have hd := hdiff e heR
      rw [hv_step, Cube.height_step, TriVertex.proj_step, hu_proj] at hv_out
      rw [hu_proj] at hu_in
      simp only [tilingCochain_eq_ite, PosEdge.tgt_eq_step] at hd
      split_ifs at hd with hmem
      · exact hmem
      · omega
    · intro heT
      have heR := R.intEdges_subset_edges (T.subset_intEdges heT)
      have hs := R.src_mem_vertices_of_mem_edges heR
      have ht := R.tgt_mem_vertices_of_mem_edges heR
      let u : RegionCube R := ⟨e.src.liftAtHeight (h e.src), by simp [hs]⟩
      let v : RegionCube R := ⟨u.1.step e.dir, by
        have hp : (u.1.step e.dir).proj = e.tgt := by simp [u, PosEdge.tgt_eq_step]
        simpa [hp] using ht⟩
      have hd := hdiff e heR
      simp only [tilingCochain_eq_ite, heT, ↓reduceIte] at hd
      refine ⟨heR, u, v, by simp [u], rfl, ?_, ?_⟩
      · simp [u, TriVertex.height_liftAtHeight (hmod _ hs)]
      · have hp : v.1.proj = e.tgt := by simp [v, u, PosEdge.tgt_eq_step]
        have hht : v.1.height = h e.src + 1 := by
          simp [v, u, TriVertex.height_liftAtHeight (hmod _ hs)]
        rw [hp, hht]; omega
  · rintro ⟨bot, hbot, hproj⟩
    obtain ⟨T', hT'⟩ := dicut_yields_tilingSolution hR.connected hX₁ hX₂ hbot
    have hTeq : T = T'.1 := Tiling.ext (hproj.symm.trans hT'.symm)
    rw [hTeq]
    exact T'.2

/-- Uniqueness addendum to Proposition `propi` (`main.tex:808-809`): two dicuts of
`ℋ_R^{X₁, X₂}` projecting to the same tiling differ by a global `(k, k, k)`-translation. -/
theorem dicut_unique_up_to_shift {R : Region} (hR : R.IsSimplyConnected)
    {X₁ X₂ : Set PosEdge} {bot₁ bot₂ : Set (RegionCube R)}
    (hbot₁ : IsDicut (enhancedDigraph R X₁ X₂) bot₁)
    (hbot₂ : IsDicut (enhancedDigraph R X₁ X₂) bot₂)
    (heq : dicutProj R bot₁ = dicutProj R bot₂) :
    ∃ k : ℤ, ∀ c : RegionCube R, c ∈ bot₂ ↔ c.shift (-k) ∈ bot₁ := by
  have hb1 : IsDicut (ascendantDigraph R) bot₁ :=
    ⟨hbot₁.1, hbot₁.2.1, fun u v h => hbot₁.2.2 u v (Or.inl h)⟩
  have hb2 : IsDicut (ascendantDigraph R) bot₂ :=
    ⟨hbot₂.1, hbot₂.2.1, fun u v h => hbot₂.2.2 u v (Or.inl h)⟩
  set h₁ := dicutMaxHeight hR.connected hb1
  set h₂ := dicutMaxHeight hR.connected hb2
  have hmod1 : ∀ v ∈ R.vertices, h₁ v ≡ v.baseHeight [ZMOD 3] :=
    fun v hv => dicutMaxHeight_modEq hR.connected hb1 hv
  have hmod2 : ∀ v ∈ R.vertices, h₂ v ≡ v.baseHeight [ZMOD 3] :=
    fun v hv => dicutMaxHeight_modEq hR.connected hb2 hv
  have hpos_of : ∀ {bot : Set (RegionCube R)} (hb : IsDicut (ascendantDigraph R) bot),
      ∀ e ∈ R.edges,
        dicutMaxHeight hR.connected hb e.tgt - dicutMaxHeight hR.connected hb e.src ≤ 1 := by
    intro bot hb e he
    have hs := R.src_mem_vertices_of_mem_edges he
    have ht := R.tgt_mem_vertices_of_mem_edges he
    let cv : RegionCube R := ⟨e.tgt.liftAtHeight (dicutMaxHeight hR.connected hb e.tgt),
      by simp [ht]⟩
    let cu : RegionCube R := ⟨cv.1.stepBack e.dir, by
      have hp : (cv.1.stepBack e.dir).proj = e.src := by simp [cv, PosEdge.tgt_eq_step]
      simpa [hp] using hs⟩
    have hadj : (ascendantDigraph R).Adj cu cv := by
      refine ⟨e.dir, by simp [cu], ?_⟩
      have hp : cu.1.proj = e.src := by simp [cu, cv, PosEdge.tgt_eq_step]
      simpa [hp] using he
    have hcv_in : cv ∈ bot := by
      rw [mem_dicut_iff_height_le hR.connected hb]
      simp [cv, TriVertex.height_liftAtHeight (dicutMaxHeight_modEq hR.connected hb ht)]
    have hcu_in := hb.2.2 cu cv hadj hcv_in
    rw [mem_dicut_iff_height_le hR.connected hb] at hcu_in
    have hp : cu.1.proj = e.src := by simp [cu, cv, PosEdge.tgt_eq_step]
    have hht : cu.1.height = dicutMaxHeight hR.connected hb e.tgt - 1 := by
      simp [cu, cv, TriVertex.height_liftAtHeight (dicutMaxHeight_modEq hR.connected hb ht)]
    rw [hp, hht] at hcu_in; omega
  have hproj_iff : ∀ {bot : Set (RegionCube R)} (hb : IsDicut (ascendantDigraph R) bot),
      ∀ e ∈ R.edges, e ∈ dicutProj R bot ↔
        dicutMaxHeight hR.connected hb e.tgt - dicutMaxHeight hR.connected hb e.src = -2 := by
    intro bot hb e he
    have hm : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
        dicutMaxHeight hR.connected hb v - dicutMaxHeight hR.connected hb u ≡
          v.baseHeight - u.baseHeight [ZMOD 3] :=
      fun u hu v hv => (dicutMaxHeight_modEq hR.connected hb hv).sub
        (dicutMaxHeight_modEq hR.connected hb hu)
    constructor
    · rintro ⟨_, u, v, hup, hvs, huin, hvout⟩
      rw [mem_dicut_iff_height_le hR.connected hb] at huin hvout
      rw [hup] at huin
      rw [hvs, Cube.height_step, TriVertex.proj_step, hup] at hvout
      exact (congruent_height_edge_eq_one_or_neg_two hm (hpos_of hb) he).resolve_left (by
        simp only [PosEdge.tgt_eq_step] at hvout ⊢; omega)
    · intro hdiff
      have hs := R.src_mem_vertices_of_mem_edges he
      have ht := R.tgt_mem_vertices_of_mem_edges he
      let u : RegionCube R := ⟨e.src.liftAtHeight (dicutMaxHeight hR.connected hb e.src),
        by simp [hs]⟩
      let v : RegionCube R := ⟨u.1.step e.dir, by
        have hp : (u.1.step e.dir).proj = e.tgt := by simp [u, PosEdge.tgt_eq_step]
        simpa [hp] using ht⟩
      refine ⟨he, u, v, by simp [u], rfl, ?_, ?_⟩
      · rw [mem_dicut_iff_height_le hR.connected hb]
        simp [u, TriVertex.height_liftAtHeight (dicutMaxHeight_modEq hR.connected hb hs)]
      · rw [mem_dicut_iff_height_le hR.connected hb]
        have hp : v.1.proj = e.tgt := by simp [v, u, PosEdge.tgt_eq_step]
        have hht : v.1.height = dicutMaxHeight hR.connected hb e.src + 1 := by
          simp [v, u, TriVertex.height_liftAtHeight (dicutMaxHeight_modEq hR.connected hb hs)]
        rw [hp, hht]; omega
  have hdiff_eq : ∀ e ∈ R.edges, h₁ e.tgt - h₁ e.src = h₂ e.tgt - h₂ e.src := by
    intro e he
    have hm1 : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
        h₁ v - h₁ u ≡ v.baseHeight - u.baseHeight [ZMOD 3] :=
      fun u hu v hv => (hmod1 v hv).sub (hmod1 u hu)
    have hm2 : ∀ u ∈ R.vertices, ∀ v ∈ R.vertices,
        h₂ v - h₂ u ≡ v.baseHeight - u.baseHeight [ZMOD 3] :=
      fun u hu v hv => (hmod2 v hv).sub (hmod2 u hu)
    by_cases hmem : e ∈ dicutProj R bot₁
    · have h1 : h₁ e.tgt - h₁ e.src = -2 := (hproj_iff hb1 e he).mp hmem
      have h2 : h₂ e.tgt - h₂ e.src = -2 := (hproj_iff hb2 e he).mp (heq ▸ hmem)
      omega
    · have h1 := (congruent_height_edge_eq_one_or_neg_two hm1 (hpos_of hb1) he).resolve_right
        (fun h => hmem ((hproj_iff hb1 e he).mpr h))
      have h2 := (congruent_height_edge_eq_one_or_neg_two hm2 (hpos_of hb2) he).resolve_right
        (fun h => hmem (heq.symm ▸ (hproj_iff hb2 e he).mpr h))
      omega
  obtain ⟨c, hc⟩ := potential_unique_up_to_const hR hdiff_eq
  obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
  have hmodc : c ≡ 0 [ZMOD 3] := by
    have hm1 := hmod1 v₀ hv₀
    have hm2 := hmod2 v₀ hv₀
    have hv := hc v₀ hv₀
    rw [Int.modEq_iff_dvd] at hm1 hm2 ⊢
    obtain ⟨a, ha⟩ := hm1; obtain ⟨b, hb⟩ := hm2
    exact ⟨b - a, by omega⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmodc
  refine ⟨-k, fun u => ?_⟩
  rw [mem_dicut_iff_height_le hR.connected hb2, mem_dicut_iff_height_le hR.connected hb1]
  have hcu : dicutMaxHeight hR.connected hb2 u.1.proj =
      dicutMaxHeight hR.connected hb1 u.1.proj + c := hc u.1.proj u.2
  simp only [RegionCube.shift, Cube.height_shift, Cube.proj_shift]
  omega

/-! ### Semantic Projection Lemmas -/

@[simp] theorem RegionCube.val_shift {R : Region} (c : RegionCube R) (k : ℤ) :
    (c.shift k).1 = c.1.shift k := rfl

@[simp] theorem RegionCube.shift_zero {R : Region} (c : RegionCube R) :
    c.shift 0 = c := Subtype.ext (Cube.shift_zero c.1)

@[simp] theorem RegionCube.shift_shift {R : Region} (c : RegionCube R) (k₁ k₂ : ℤ) :
    (c.shift k₁).shift k₂ = c.shift (k₁ + k₂) := Subtype.ext (Cube.shift_shift c.1 k₁ k₂)

theorem mem_dicutProj_iff {R : Region} {bot : Set (RegionCube R)} {e : PosEdge} :
    e ∈ dicutProj R bot ↔
      e ∈ R.edges ∧ ∃ (u v : RegionCube R),
        u.1.proj = e.src ∧ v.1 = u.1.step e.dir ∧ u ∈ bot ∧ v ∉ bot := Iff.rfl

end Papers.arxiv_2603_02476
