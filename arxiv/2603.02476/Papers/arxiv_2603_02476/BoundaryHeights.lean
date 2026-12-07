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

public import Papers.arxiv_2603_02476.ThurstonBoundary
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Linear-Time Boundary Height Traversal and Graph Adjacency Lists (`Sections 5.2–5.3`)

This module provides the $O(|\partial R|)$ boundary-traversal front end and bounded-degree graph
representations used by Thurston's $O(|R| \log |R|)$ algorithm and Step 1 of the Advancing Surface
Algorithm (`main.tex:984-1049`):

- `BoundaryVert`, `boundaryAdjList`: weighted boundary graph $\partial R$ (out-degree $\le 6$);
- `posAdjList`, `revPosAdjList`: positive and reversed-positive adjacency lists $G^+_R$ and
  $(G^+_R)^{\mathrm{rev}}$ on $R^0$ (out-degree $\le 3$), with exact walk-equivalence lemmas;
- `computeBoundaryHeights` and `computeBoundaryHeights_spec`: $O(|\partial R|)$ DFS traversal
  along $\partial R$ assigning boundary heights $h_B$ and checking boundary-cycle balance;
- `card_vertices_le_16_mul_boundary_sq` and logarithmic bounds relating $\log |R^0|$ to
  $|\partial R|$ and $|R^2|$.
-/

public section

namespace Papers.arxiv_2603_02476

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BellmanFord

/-- Boundary vertex subtype `V(∂R)`. -/
abbrev BoundaryVert (R : Region) : Type := {v : TriVertex // v ∈ R.boundaryVertices}

/-- Adjacency list of the boundary graph `∂R` with weights `+1` forward and `-1` backward
(out-degree `≤ 6`). -/
noncomputable def boundaryAdjList (R : Region) (u : BoundaryVert R) :
    List (BoundaryVert R × ℤ) := by
  classical
  let dirs : List Dir := [.e1, .e2, .e3]
  let fwd : List (BoundaryVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1, d⟩
      if he : e ∈ R.boundaryEdges then some (⟨e.tgt, ⟨e, he, Or.inr rfl⟩⟩, 1) else none
  let bwd : List (BoundaryVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.stepBack d, d⟩
      if he : e ∈ R.boundaryEdges then some (⟨e.src, ⟨e, he, Or.inl rfl⟩⟩, -1) else none
  exact fwd ++ bwd

theorem boundaryAdjList_length_le (R : Region) (u : BoundaryVert R) :
    (boundaryAdjList R u).length ≤ 6 := by
  classical
  unfold boundaryAdjList
  simp only [List.length_append]
  calc _ ≤ ([.e1, .e2, .e3] : List Dir).length + ([.e1, .e2, .e3] : List Dir).length :=
        Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)
    _ = 6 := rfl

/-- Adjacency list of the positive graph `G⁺_R` on `RegionVert R` (weight `+1`,
out-degree `≤ 3`). -/
noncomputable def posAdjList (R : Region) (u : RegionVert R) : List (RegionVert R × ℤ) := by
  classical
  exact ([.e1, .e2, .e3] : List Dir).filterMap fun d =>
    let e : PosEdge := ⟨u.1, d⟩
    if he : e ∈ R.edges then some (⟨e.tgt, R.tgt_mem_vertices_of_mem_edges he⟩, 1) else none

/-- Adjacency list of the reversed positive graph `(G⁺_R)^rev` on `RegionVert R` (weight `+1`,
out-degree `≤ 3`). -/
noncomputable def revPosAdjList (R : Region) (u : RegionVert R) : List (RegionVert R × ℤ) := by
  classical
  exact ([.e1, .e2, .e3] : List Dir).filterMap fun d =>
    let e : PosEdge := ⟨u.1.stepBack d, d⟩
    if he : e ∈ R.edges then some (⟨e.src, R.src_mem_vertices_of_mem_edges he⟩, 1) else none

theorem posAdjList_length_le (R : Region) (u : RegionVert R) : (posAdjList R u).length ≤ 3 := by
  classical
  unfold posAdjList
  exact le_trans (List.length_filterMap_le _ _) (by simp)

theorem revPosAdjList_length_le (R : Region) (u : RegionVert R) :
    (revPosAdjList R u).length ≤ 3 := by
  classical
  unfold revPosAdjList
  exact le_trans (List.length_filterMap_le _ _) (by simp)

theorem mem_boundaryAdjList_iff {R : Region} {u v : BoundaryVert R} {w : ℤ} :
    (v, w) ∈ boundaryAdjList R u ↔
      (∃ e ∈ R.boundaryEdges, u.1 = e.src ∧ v.1 = e.tgt ∧ w = 1) ∨
      (∃ e ∈ R.boundaryEdges, u.1 = e.tgt ∧ v.1 = e.src ∧ w = -1) := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold boundaryAdjList
  simp only [List.mem_append, List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro (⟨d, hd⟩ | ⟨d, hd⟩)
    · split_ifs at hd with he
      · injection hd with hp
        exact Or.inl ⟨⟨u.1, d⟩, he, rfl, (congrArg (fun p => p.1.1) hp).symm,
          (congrArg Prod.snd hp).symm⟩
    · split_ifs at hd with he
      · injection hd with hp
        exact Or.inr ⟨⟨u.1.stepBack d, d⟩, he, by simp [PosEdge.tgt_eq_step],
          (congrArg (fun p => p.1.1) hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro (⟨e, he, hu, hv, rfl⟩ | ⟨e, he, hu, hv, rfl⟩)
    · left; refine ⟨e.dir, ?_⟩
      have he' : PosEdge.mk u.1 e.dir = e := PosEdge.ext hu rfl
      split_ifs with h'
      · congr 1; exact Prod.ext (Subtype.ext (by simpa [he'] using hv.symm)) rfl
      · exact absurd (he' ▸ he) h'
    · right; refine ⟨e.dir, ?_⟩
      have hsrc : u.1.stepBack e.dir = e.src := by
        rw [hu, PosEdge.tgt_eq_step, TriVertex.stepBack_step]
      have he' : PosEdge.mk (u.1.stepBack e.dir) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; exact Prod.ext (Subtype.ext (hsrc.trans hv.symm)) rfl
      · exact absurd (he' ▸ he) h'

theorem mem_posAdjList_iff {R : Region} {u v : RegionVert R} {w : ℤ} :
    (v, w) ∈ posAdjList R u ↔ ∃ e ∈ R.edges, u.1 = e.src ∧ v.1 = e.tgt ∧ w = 1 := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold posAdjList
  simp only [List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro ⟨d, hd⟩
    split_ifs at hd with he
    · injection hd with hp
      exact ⟨⟨u.1, d⟩, he, rfl, (congrArg (fun p => p.1.1) hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨e, he, hu, hv, rfl⟩
    refine ⟨e.dir, ?_⟩
    have he' : PosEdge.mk u.1 e.dir = e := PosEdge.ext hu rfl
    split_ifs with h'
    · congr 1; exact Prod.ext (Subtype.ext (by simpa [he'] using hv.symm)) rfl
    · exact absurd (he' ▸ he) h'

theorem mem_revPosAdjList_iff {R : Region} {u v : RegionVert R} {w : ℤ} :
    (v, w) ∈ revPosAdjList R u ↔ ∃ e ∈ R.edges, u.1 = e.tgt ∧ v.1 = e.src ∧ w = 1 := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := fun d => by cases d <;> simp
  unfold revPosAdjList
  simp only [List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro ⟨d, hd⟩
    split_ifs at hd with he
    · injection hd with hp
      exact ⟨⟨u.1.stepBack d, d⟩, he, by simp [PosEdge.tgt_eq_step],
        (congrArg (fun p => p.1.1) hp).symm, (congrArg Prod.snd hp).symm⟩
  · rintro ⟨e, he, hu, hv, rfl⟩
    refine ⟨e.dir, ?_⟩
    have hsrc : u.1.stepBack e.dir = e.src := by
      rw [hu, PosEdge.tgt_eq_step, TriVertex.stepBack_step]
    have he' : PosEdge.mk (u.1.stepBack e.dir) e.dir = e := PosEdge.ext hsrc rfl
    split_ifs with h'
    · congr 1; exact Prod.ext (Subtype.ext (hsrc.trans hv.symm)) rfl
    · exact absurd (he' ▸ he) h'

private theorem walk_length_comp {V : Type*} {adj : V → List (V × ℤ)} {a b c : V}
    (p : Walk adj a b) (q : Walk adj b c) :
    (Quiver.Path.comp p q).length = p.length + q.length :=
  Quiver.Path.length_comp p q

theorem posWalkOfPosAdjWalk {R : Region} {u v : RegionVert R}
    (p : Walk (posAdjList R) u v) :
    ∃ q : PosRegionWalk R u.1 v.1, (q.length : ℤ) = walkWeight p ∧ q.length = p.length := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp, rfl⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hqw, hql⟩ := ih
    obtain ⟨e, he, hb, hc, rfl⟩ := mem_posAdjList_iff.mp hw
    refine ⟨q.append (.cons e he hb.symm hc.symm (.nil c.1)), ?_, ?_⟩
    · simp only [PosRegionWalk.length_append, PosRegionWalk.length_nil, PosRegionWalk.length_cons,
      walkWeight_snoc, Nat.cast_add, Nat.cast_one, hqw]
      omega
    · rw [show Quiver.Path.length (p.snoc hw) = p.length + 1 from rfl]
      simp [hql]

theorem posAdjWalkOfPosWalk {R : Region} {u v : TriVertex} (p : PosRegionWalk R u v)
    (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) :
    ∃ q : Walk (posAdjList R) ⟨u, hu⟩ ⟨v, hv⟩,
      walkWeight q = (p.length : ℤ) ∧ q.length = p.length := by
  induction p with
  | nil u => exact ⟨.nil, by simp, rfl⟩
  | @cons a b c e he h1 h2 p ih =>
    have hb : b ∈ R.vertices := h2 ▸ R.tgt_mem_vertices_of_mem_edges he
    obtain ⟨q, hqw, hql⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, (1 : ℤ)) ∈ posAdjList R ⟨a, hu⟩ :=
      mem_posAdjList_iff.mpr ⟨e, he, h1.symm, h2.symm, rfl⟩
    let step : Walk (posAdjList R) ⟨a, hu⟩ ⟨b, hb⟩ := Walk.snoc Quiver.Path.nil hadj
    refine ⟨Quiver.Path.comp step q, ?_, ?_⟩
    · rw [walkWeight_comp, hqw]; simp [step]; omega
    · rw [walk_length_comp, hql, show step.length = 1 from rfl]
      simp; omega

theorem posWalkOfRevPosAdjWalk {R : Region} {u v : RegionVert R}
    (p : Walk (revPosAdjList R) u v) :
    ∃ q : PosRegionWalk R v.1 u.1, (q.length : ℤ) = walkWeight p ∧ q.length = p.length := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp, rfl⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hqw, hql⟩ := ih
    obtain ⟨e, he, hb, hc, rfl⟩ := mem_revPosAdjList_iff.mp hw
    refine ⟨.cons e he hc.symm hb.symm q, ?_, ?_⟩
    · simp only [PosRegionWalk.length_cons, walkWeight_snoc, Nat.cast_add,
      Nat.cast_one, hqw]
    · rw [show Quiver.Path.length (p.snoc hw) = p.length + 1 from rfl]
      simp [hql]

theorem revPosAdjWalkOfPosWalk {R : Region} {u v : TriVertex} (p : PosRegionWalk R u v)
    (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) :
    ∃ q : Walk (revPosAdjList R) ⟨v, hv⟩ ⟨u, hu⟩,
      walkWeight q = (p.length : ℤ) ∧ q.length = p.length := by
  induction p with
  | nil u => exact ⟨.nil, by simp, rfl⟩
  | @cons a b c e he h1 h2 p ih =>
    have hb : b ∈ R.vertices := h2 ▸ R.tgt_mem_vertices_of_mem_edges he
    obtain ⟨q, hqw, hql⟩ := ih hb hv
    have hadj : (⟨a, hu⟩, (1 : ℤ)) ∈ revPosAdjList R ⟨b, hb⟩ :=
      mem_revPosAdjList_iff.mpr ⟨e, he, h2.symm, h1.symm, rfl⟩
    refine ⟨q.snoc hadj, ?_, ?_⟩
    · rw [walkWeight_snoc, hqw]; simp
    · rw [show Quiver.Path.length (q.snoc hadj) = q.length + 1 from rfl, hql]; rfl

theorem boundaryWalkOfAdjWalk {R : Region} {u v : BoundaryVert R}
    (p : Walk (boundaryAdjList R) u v) :
    ∃ q : BoundaryWalk R u.1 v.1, q.weight = walkWeight p := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hq⟩ := ih
    rcases mem_boundaryAdjList_iff.mp hw with ⟨e, he, hb, hc, rfl⟩ | ⟨e, he, hb, hc, rfl⟩
    · refine ⟨q.append (.fwd e he hb.symm hc.symm (.nil c.1)), ?_⟩
      simp [walkWeight_snoc, hq]
    · refine ⟨q.append (.bwd e he hb.symm hc.symm (.nil c.1)), ?_⟩
      simp [walkWeight_snoc, hq]

theorem adjWalkOfBoundaryWalk {R : Region} {u v : TriVertex} (p : BoundaryWalk R u v)
    (hu : u ∈ R.boundaryVertices) (hv : v ∈ R.boundaryVertices) :
    ∃ q : Walk (boundaryAdjList R) ⟨u, hu⟩ ⟨v, hv⟩, walkWeight q = p.weight := by
  induction p with
  | nil u => exact ⟨.nil, by simp⟩
  | @fwd a b c e he h1 h2 p ih =>
    have hb : b ∈ R.boundaryVertices := ⟨e, he, Or.inr h2.symm⟩
    obtain ⟨q, hq⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, (1 : ℤ)) ∈ boundaryAdjList R ⟨a, hu⟩ :=
      mem_boundaryAdjList_iff.mpr (Or.inl ⟨e, he, h1.symm, h2.symm, rfl⟩)
    refine ⟨Quiver.Path.comp (Walk.snoc Quiver.Path.nil hadj) q, ?_⟩
    rw [walkWeight_comp, hq]; simp
  | @bwd a b c e he h1 h2 p ih =>
    have hb : b ∈ R.boundaryVertices := ⟨e, he, Or.inl h2.symm⟩
    obtain ⟨q, hq⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, (-1 : ℤ)) ∈ boundaryAdjList R ⟨a, hu⟩ :=
      mem_boundaryAdjList_iff.mpr (Or.inr ⟨e, he, h1.symm, h2.symm, rfl⟩)
    refine ⟨Quiver.Path.comp (Walk.snoc Quiver.Path.nil hadj) q, ?_⟩
    rw [walkWeight_comp, hq]; simp

/-! ### `O(|∂R|)` Boundary Traversal (`computeBoundaryHeights`) -/

private structure BState (R : Region) where
  visited : Finset (BoundaryVert R)
  val : BoundaryVert R → ℤ

private noncomputable def visitBoundary (R : Region) :
    ℕ → BoundaryVert R → ℤ → BState R → TimeM ℕ (BState R)
  | 0, _, _, s => pure s
  | k + 1, u, h, s =>
    TimeM.tick 1 >>= fun _ =>
      if u ∈ s.visited then pure s
      else
        let s₀ : BState R := ⟨insert u s.visited, Function.update s.val u h⟩
        (boundaryAdjList R u).foldl
          (fun m vw => m >>= fun t => visitBoundary R k vw.1 (h + vw.2) t) (pure s₀)

private theorem visitBoundary_spec {R : Region} (b₀ : BoundaryVert R)
    {bvs : List (BoundaryVert R)} (hbvs : ∀ x : BoundaryVert R, x ∈ bvs) :
    ∀ (k : ℕ) (u : BoundaryVert R) (h : ℤ) (s : BState R),
      (∀ x ∈ s.visited,
        ∃ p : Walk (boundaryAdjList R) b₀ x, s.val x = b₀.1.baseHeight + walkWeight p) →
      (∃ pu : Walk (boundaryAdjList R) b₀ u, h = b₀.1.baseHeight + walkWeight pu) →
      bvs.length ≤ s.visited.card + k →
      let t := (visitBoundary R k u h s).ret
      s.visited ⊆ t.visited ∧
      (∀ x ∈ s.visited, t.val x = s.val x) ∧
      u ∈ t.visited ∧
      (∀ x ∈ t.visited,
        ∃ p : Walk (boundaryAdjList R) b₀ x, t.val x = b₀.1.baseHeight + walkWeight p) ∧
      (∀ x ∈ t.visited \ s.visited, ∀ vw ∈ boundaryAdjList R x, vw.1 ∈ t.visited) ∧
      (visitBoundary R k u h s).time ≤
        1 + (∑ x ∈ t.visited \ s.visited, (boundaryAdjList R x).length) := by
  intro k
  induction k with
  | zero =>
    intro u h s hs hpu hfuel
    have hret : (visitBoundary R 0 u h s).ret = s := rfl
    have htime : (visitBoundary R 0 u h s).time = 0 := rfl
    have hu_vis : u ∈ s.visited := by
      by_contra hnu
      have hsub : insert u s.visited ⊆ bvs.toFinset := fun x _ => List.mem_toFinset.mpr (hbvs x)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnu] at hcard
      have hto := List.toFinset_card_le bvs
      omega
    dsimp only
    rw [hret, htime]
    exact ⟨Finset.Subset.rfl, fun _ _ => rfl, hu_vis, hs,
      fun x hx => absurd hx (by simp), Nat.zero_le _⟩
  | succ k ih =>
    intro u h s hs hpu hfuel
    by_cases hu : u ∈ s.visited
    · have hret : (visitBoundary R (k + 1) u h s).ret = s := by simp [visitBoundary, hu]
      have htime : (visitBoundary R (k + 1) u h s).time = 1 := by simp [visitBoundary, hu]
      dsimp only
      rw [hret, htime]
      exact ⟨Finset.Subset.rfl, fun _ _ => rfl, hu, hs,
        fun x hx => absurd hx (by simp), Nat.le_add_right _ _⟩
    · have hfold : ∀ (l : List (BoundaryVert R × ℤ)) (m : TimeM ℕ (BState R)),
          (∀ x ∈ m.ret.visited,
            ∃ p : Walk (boundaryAdjList R) b₀ x, m.ret.val x = b₀.1.baseHeight + walkWeight p) →
          (∀ vw ∈ l,
            ∃ p : Walk (boundaryAdjList R) b₀ vw.1,
              h + vw.2 = b₀.1.baseHeight + walkWeight p) →
          bvs.length ≤ m.ret.visited.card + k →
          let t := (l.foldl (fun m vw => m >>= fun t => visitBoundary R k vw.1 (h + vw.2) t) m).ret
          m.ret.visited ⊆ t.visited ∧
          (∀ x ∈ m.ret.visited, t.val x = m.ret.val x) ∧
          (∀ vw ∈ l, vw.1 ∈ t.visited) ∧
          (∀ x ∈ t.visited,
            ∃ p : Walk (boundaryAdjList R) b₀ x, t.val x = b₀.1.baseHeight + walkWeight p) ∧
          (∀ x ∈ t.visited \ m.ret.visited,
            ∀ vw ∈ boundaryAdjList R x, vw.1 ∈ t.visited) ∧
          (l.foldl (fun m vw => m >>= fun t => visitBoundary R k vw.1 (h + vw.2) t) m).time ≤
            m.time + l.length +
              ∑ x ∈ t.visited \ m.ret.visited, (boundaryAdjList R x).length := by
        intro l
        induction l with
        | nil =>
          intro m hm _ _
          dsimp only
          rw [List.foldl_nil]
          exact ⟨Finset.Subset.rfl, fun _ _ => rfl, fun _ h => by simp at h, hm,
            fun x hx => by simp at hx, Nat.le_add_right _ _⟩
        | cons vw l ihl =>
          intro m hm hl hfm
          rw [List.foldl_cons]
          have hvw_walk := hl vw (by simp)
          have hl' : ∀ vw' ∈ l, ∃ p : Walk (boundaryAdjList R) b₀ vw'.1,
              h + vw'.2 = b₀.1.baseHeight + walkWeight p := fun vw' hmem => hl vw' (by simp [hmem])
          have h1 := ih vw.1 (h + vw.2) m.ret hm hvw_walk hfm
          set m1 := m >>= fun t => visitBoundary R k vw.1 (h + vw.2) t
          have hm1_ret : m1.ret = (visitBoundary R k vw.1 (h + vw.2) m.ret).ret := by
            simp [m1, TimeM.ret_bind]
          have hsub1 : m.ret.visited ⊆ m1.ret.visited := by rw [hm1_ret]; exact h1.1
          have hfm1 : bvs.length ≤ m1.ret.visited.card + k := by
            have := Finset.card_le_card hsub1; omega
          have h2 := ihl m1 (by rw [hm1_ret]; exact h1.2.2.2.1) hl' hfm1
          set t := (l.foldl _ m1).ret
          have hsub2 : m1.ret.visited ⊆ t.visited := h2.1
          have hdisj : Disjoint (m1.ret.visited \ m.ret.visited) (t.visited \ m1.ret.visited) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
          have hunion : (m1.ret.visited \ m.ret.visited) ∪ (t.visited \ m1.ret.visited) =
              t.visited \ m.ret.visited := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨hx1, hx0⟩ | ⟨hxt, hx1⟩)
              · exact ⟨hsub2 hx1, hx0⟩
              · exact ⟨hxt, fun hm0 => hx1 (hsub1 hm0)⟩
            · rintro ⟨hxt, hx0⟩
              by_cases hx1 : x ∈ m1.ret.visited
              · exact Or.inl ⟨hx1, hx0⟩
              · exact Or.inr ⟨hxt, hx1⟩
          have hsum_eq :
              (∑ x ∈ m1.ret.visited \ m.ret.visited, (boundaryAdjList R x).length) +
              (∑ x ∈ t.visited \ m1.ret.visited, (boundaryAdjList R x).length) =
              ∑ x ∈ t.visited \ m.ret.visited, (boundaryAdjList R x).length := by
            rw [← Finset.sum_union hdisj, hunion]
          refine ⟨Finset.Subset.trans hsub1 hsub2, ?_, ?_, h2.2.2.2.1, ?_, ?_⟩
          · intro x hx
            exact (h2.2.1 x (hsub1 hx)).trans (by rw [hm1_ret]; exact h1.2.1 x hx)
          · rintro vw' hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact hsub2 (hm1_ret ▸ h1.2.2.1)
            · exact h2.2.2.1 vw' hmem
          · intro x hx
            rw [Finset.mem_sdiff] at hx
            by_cases hx1 : x ∈ m1.ret.visited
            · intro vw' hvw'
              have hx' :
                  x ∈ (visitBoundary R k vw.1 (h + vw.2) m.ret).ret.visited \ m.ret.visited :=
                Finset.mem_sdiff.mpr ⟨hm1_ret ▸ hx1, hx.2⟩
              exact hsub2 (hm1_ret ▸ h1.2.2.2.2.1 x hx' vw' hvw')
            · exact h2.2.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨hx.1, hx1⟩)
          · have ht1 : m1.time = m.time + (visitBoundary R k vw.1 (h + vw.2) m.ret).time := by
              simp [m1, TimeM.time_bind]
            have ht_b1 := h1.2.2.2.2.2
            have ht_b2 := h2.2.2.2.2.2
            rw [← hm1_ret] at ht_b1
            simp only [List.length_cons]
            omega
      obtain ⟨pu, hpu_eq⟩ := hpu
      set s₀ : BState R := ⟨insert u s.visited, Function.update s.val u h⟩
      have hs₀_walk : ∀ x ∈ s₀.visited,
          ∃ p : Walk (boundaryAdjList R) b₀ x, s₀.val x = b₀.1.baseHeight + walkWeight p := by
        intro x hx
        simp only [s₀, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact ⟨pu, by simp [s₀, hpu_eq]⟩
        · obtain ⟨px, hpx⟩ := hs x hx
          have hne : x ≠ u := fun heq => hu (heq ▸ hx)
          exact ⟨px, by simp [s₀, Function.update_of_ne hne, hpx]⟩
      have hadj_walk : ∀ vw ∈ boundaryAdjList R u,
          ∃ p : Walk (boundaryAdjList R) b₀ vw.1, h + vw.2 = b₀.1.baseHeight + walkWeight p := by
        intro ⟨v, w⟩ hvw
        refine ⟨pu.snoc hvw, ?_⟩
        rw [walkWeight_snoc]
        omega
      have hfm0 : bvs.length ≤ s₀.visited.card + k := by
        simp only [s₀, Finset.card_insert_of_notMem hu]; omega
      have hf := hfold (boundaryAdjList R u) (pure s₀) hs₀_walk hadj_walk hfm0
      simp only [TimeM.ret_pure, TimeM.time_pure, zero_add] at hf
      set t : BState R := (List.foldl
        (fun (m : TimeM ℕ (BState R)) vw => m >>= fun t => visitBoundary R k vw.1 (h + vw.2) t)
        (pure s₀) (boundaryAdjList R u)).ret
      have hsub_t : s₀.visited ⊆ t.visited := hf.1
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
      have hu_not_in : u ∉ t.visited \ s₀.visited := by simp [s₀]
      have hsum_ins : ∑ x ∈ t.visited \ s.visited, (boundaryAdjList R x).length =
          (boundaryAdjList R u).length +
            ∑ x ∈ t.visited \ s₀.visited, (boundaryAdjList R x).length := by
        rw [hsdiff_eq, Finset.sum_insert hu_not_in]
      simp only [visitBoundary, hu, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      refine ⟨Finset.Subset.trans (Finset.subset_insert u s.visited) hsub_t, ?_, hu_in_t,
        hf.2.2.2.1, ?_, ?_⟩
      · intro x hx
        have hne : x ≠ u := fun heq => hu (heq ▸ hx)
        exact (hf.2.1 x (Finset.mem_insert_of_mem hx)).trans (by simp [s₀, hne])
      · intro x hx vw hvw
        rw [Finset.mem_sdiff] at hx
        by_cases hxu : x = u
        · subst hxu; exact hf.2.2.1 vw hvw
        · have hx' : x ∈ t.visited \ s₀.visited :=
            Finset.mem_sdiff.mpr ⟨hx.1, by simp [s₀, hxu, hx.2]⟩
          exact hf.2.2.2.2.1 x hx' vw hvw
      · rw [hsum_ins]; have := hf.2.2.2.2.2; dsimp only [s₀] at *; omega

private noncomputable def checkBoundaryEdges (R : Region) (hB : BoundaryVert R → ℤ) :
    List (BoundaryVert R) → TimeM ℕ Bool
  | [] => pure true
  | u :: rest =>
    TimeM.tick (1 + (boundaryAdjList R u).length) >>= fun _ =>
      if (boundaryAdjList R u).all (fun vw => decide (hB vw.1 = hB u + vw.2)) then
        checkBoundaryEdges R hB rest
      else
        pure false

private theorem checkBoundaryEdges_ret_iff {R : Region} (hB : BoundaryVert R → ℤ) :
    ∀ us : List (BoundaryVert R),
      (checkBoundaryEdges R hB us).ret = true ↔
        ∀ u ∈ us, ∀ vw ∈ boundaryAdjList R u, hB vw.1 = hB u + vw.2
  | [] => by simp [checkBoundaryEdges]
  | u :: rest => by
    simp only [checkBoundaryEdges, TimeM.ret_bind]
    by_cases hall : (boundaryAdjList R u).all (fun vw => decide (hB vw.1 = hB u + vw.2))
    · simp only [hall, ↓reduceIte, checkBoundaryEdges_ret_iff hB rest, List.mem_cons]
      rw [List.all_eq_true] at hall
      constructor
      · rintro h x (rfl | hx) vw hvw
        · exact decide_eq_true_eq.mp (hall vw hvw)
        · exact h x hx vw hvw
      · intro h x hx vw hvw
        exact h x (Or.inr hx) vw hvw
    · simp only [hall, ↓reduceIte, TimeM.ret_pure, Bool.false_eq_true, false_iff, not_forall]
      have hne : ¬ (∀ vw ∈ boundaryAdjList R u, hB vw.1 = hB u + vw.2) := by
        intro h
        apply hall
        rw [List.all_eq_true]
        intro vw hvw
        exact decide_eq_true_eq.mpr (h vw hvw)
      push Not at hne
      obtain ⟨vw, hvw, hne⟩ := hne
      exact ⟨u, by simp, vw, hvw, hne⟩

private theorem checkBoundaryEdges_time_le {R : Region} (hB : BoundaryVert R → ℤ) :
    ∀ us : List (BoundaryVert R), (checkBoundaryEdges R hB us).time ≤ 7 * us.length
  | [] => by simp [checkBoundaryEdges]
  | u :: rest => by
    simp only [checkBoundaryEdges, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hdeg : (boundaryAdjList R u).length ≤ 6 := boundaryAdjList_length_le R u
    have hih := checkBoundaryEdges_time_le hB rest
    split_ifs <;> (try simp only [TimeM.time_pure, add_zero]) <;> omega

/-- **`O(|∂R|)` Boundary Height Computation (`main.tex:990-993, 1005-1006, 1026-1028`)**:
traverses `∂R` via DFS from an arbitrary boundary vertex `b₀`, assigns potential `hB`, and verifies
every boundary edge in linear time. Returns `none` iff a nonzero-weight boundary cycle exists. -/
noncomputable def computeBoundaryHeights {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) : TimeM ℕ (Option (TriVertex → ℤ)) := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  let bvs : List (BoundaryVert R) :=
    bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : BoundaryVert R := ⟨b₀_ex.some, b₀_ex.some_mem⟩
  exact TimeM.tick (bFin.card + bvs.length) >>= fun _ =>
    visitBoundary R bvs.length b₀ b₀.1.baseHeight ⟨∅, fun _ => 0⟩ >>= fun st =>
      checkBoundaryEdges R st.val bvs >>= fun ok =>
        if ok then
          pure (some fun v => if hv : v ∈ R.boundaryVertices then st.val ⟨v, hv⟩ else 0)
        else
          pure none

theorem computeBoundaryHeights_spec {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (∀ hB, (computeBoundaryHeights hfin hR).ret = some hB →
      (∀ e ∈ R.boundaryEdges, hB e.tgt - hB e.src = 1) ∧
      (∀ b ∈ R.boundaryVertices, hB b ≡ b.baseHeight [ZMOD 3])) ∧
    ((computeBoundaryHeights hfin hR).ret = none → ¬ Nonempty (TilingSolution R ∅ ∅)) ∧
    (computeBoundaryHeights hfin hR).time ≤
      16 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  let bvs : List (BoundaryVert R) :=
    bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : BoundaryVert R := ⟨b₀_ex.some, b₀_ex.some_mem⟩
  have hbvs : ∀ b : BoundaryVert R, b ∈ bvs := by
    intro ⟨b, hb⟩
    simp only [bvs, List.mem_map, Finset.mem_toList]
    exact ⟨⟨b, (Set.Finite.mem_toFinset _).mpr hb⟩, Finset.mem_attach _ _, rfl⟩
  have hvb := visitBoundary_spec b₀ hbvs bvs.length b₀ b₀.1.baseHeight ⟨∅, fun _ => 0⟩
    (fun x hx => by simp at hx) ⟨.nil, by simp⟩ (by simp)
  set st := (visitBoundary R bvs.length b₀ b₀.1.baseHeight ⟨∅, fun _ => 0⟩).ret
  have hclosed : ∀ x ∈ st.visited, ∀ vw ∈ boundaryAdjList R x, vw.1 ∈ st.visited := by
    intro x hx vw hvw
    exact hvb.2.2.2.2.1 x (Finset.mem_sdiff.mpr ⟨hx, by simp⟩) vw hvw
  have hall_vis : ∀ b : BoundaryVert R, b ∈ st.visited := by
    intro b
    obtain ⟨bw⟩ := boundary_connected_of_isSimplyConnected hfin hR b₀.1 b₀.2 b.1 b.2
    obtain ⟨q, _⟩ := adjWalkOfBoundaryWalk bw b₀.2 b.2
    have hwalk : ∀ {y : BoundaryVert R}, Walk (boundaryAdjList R) b₀ y → y ∈ st.visited := by
      intro y p
      induction p using Walk.induction with
      | nil => exact hvb.2.2.1
      | @snoc a c w p hw ih => exact hclosed a ih (c, w) hw
    exact hwalk q
  have hwalks : ∀ b : BoundaryVert R,
      ∃ bw : BoundaryWalk R b₀.1 b.1, st.val b = b₀.1.baseHeight + bw.weight := by
    intro b
    obtain ⟨q, hq⟩ := hvb.2.2.2.1 b (hall_vis b)
    obtain ⟨bw, hbw⟩ := boundaryWalkOfAdjWalk q
    exact ⟨bw, by rw [hq, hbw]⟩
  have hret_def : (computeBoundaryHeights hfin hR).ret =
      if (checkBoundaryEdges R st.val bvs).ret then
        some fun v => if hv : v ∈ R.boundaryVertices then st.val ⟨v, hv⟩ else 0
      else none := by
    unfold computeBoundaryHeights
    dsimp only
    simp only [TimeM.ret_bind]
    split_ifs <;> simp only [TimeM.ret_pure]; rfl
  have htime_le : (computeBoundaryHeights hfin hR).time ≤ 16 * bFin.card := by
    have hb_pos : 1 ≤ bFin.card := by
      obtain ⟨e, he⟩ := boundaryEdges_nonempty_of_isFinite hfin hR.nonempty
      exact Finset.one_le_card.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
    have hbv_le : bvs.length ≤ bFin.card := by
      have hlen : bvs.length = bvFin.card := by simp [bvs, Finset.length_toList]
      rw [hlen]
      exact card_boundaryVertices_le_card_boundaryEdges hfin
    have hvisit_t : (visitBoundary R bvs.length b₀ b₀.1.baseHeight ⟨∅, fun _ => 0⟩).time ≤
        1 + 6 * bvs.length := by
      have h0 : st.visited \ (∅ : Finset (BoundaryVert R)) = st.visited := Finset.sdiff_empty
      have h1 := hvb.2.2.2.2.2
      change (visitBoundary R bvs.length b₀ b₀.1.baseHeight ⟨∅, fun _ => 0⟩).time ≤
        1 + (∑ x ∈ st.visited \ (∅ : Finset (BoundaryVert R)),
          (boundaryAdjList R x).length) at h1
      rw [h0] at h1
      have hsum : ∑ x ∈ st.visited, (boundaryAdjList R x).length ≤ 6 * st.visited.card := by
        calc ∑ x ∈ st.visited, (boundaryAdjList R x).length
            ≤ ∑ _x ∈ st.visited, 6 := Finset.sum_le_sum fun x _ => boundaryAdjList_length_le R x
          _ = 6 * st.visited.card := by simp [Nat.mul_comm]
      have hcard : st.visited.card ≤ bvs.length := by
        have hsub : st.visited ⊆ bvs.toFinset := fun x _ => List.mem_toFinset.mpr (hbvs x)
        exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le bvs)
      omega
    have hchk_t := checkBoundaryEdges_time_le st.val bvs
    unfold computeBoundaryHeights
    dsimp only
    simp only [TimeM.time_bind, TimeM.time_tick]
    change (bFin.card + bvs.length) +
      ((visitBoundary R bvs.length b₀ b₀.1.baseHeight ⟨∅, fun _ => 0⟩).time +
        ((checkBoundaryEdges R st.val bvs).time + _)) ≤ _
    split_ifs <;> simp only [TimeM.time_pure, add_zero] <;> omega
  refine ⟨?_, ?_, htime_le⟩
  · intro hB hret
    rw [hret_def] at hret
    cases hok : (checkBoundaryEdges R st.val bvs).ret with
    | false => simp [hok] at hret
    | true =>
      simp only [hok, ↓reduceIte, Option.some.injEq] at hret
      have hall := (checkBoundaryEdges_ret_iff st.val bvs).mp hok
      constructor
      · intro e he
        have hs : e.src ∈ R.boundaryVertices := ⟨e, he, Or.inl rfl⟩
        have ht : e.tgt ∈ R.boundaryVertices := ⟨e, he, Or.inr rfl⟩
        have hf : (⟨e.tgt, ht⟩, (1 : ℤ)) ∈ boundaryAdjList R ⟨e.src, hs⟩ :=
          mem_boundaryAdjList_iff.mpr (Or.inl ⟨e, he, rfl, rfl, rfl⟩)
        have hdiff := hall ⟨e.src, hs⟩ (hbvs ⟨e.src, hs⟩) (⟨e.tgt, ht⟩, 1) hf
        rw [← hret]
        simp only [hs, ht, ↓reduceDIte]
        dsimp only at hdiff
        omega
      · intro b hb
        obtain ⟨bw, hbw⟩ := hwalks ⟨b, hb⟩
        have hhb : hB b = b₀.1.baseHeight + bw.weight := by
          rw [← hret]; simp [hb, hbw]
        obtain ⟨dc, hdc⟩ := bw.toDCWalk (X₁ := ∅) (X₂ := ∅)
        have hm := dc.weight_modEq
        dsimp only at hm
        rw [Int.modEq_iff_dvd] at hm ⊢
        obtain ⟨k, hk⟩ := hm
        exact ⟨k, by omega⟩
  · intro hret
    rw [hret_def] at hret
    cases hok : (checkBoundaryEdges R st.val bvs).ret with
    | true => simp [hok] at hret
    | false =>
      have hne : ¬ (∀ u ∈ bvs, ∀ vw ∈ boundaryAdjList R u, st.val vw.1 = st.val u + vw.2) := by
        intro h; exact absurd ((checkBoundaryEdges_ret_iff st.val bvs).mpr h) (by simp [hok])
      push Not at hne
      obtain ⟨u, _, ⟨v, w⟩, hvw, hbad⟩ := hne
      dsimp only at hbad
      obtain ⟨bwu, hbwu⟩ := hwalks u
      obtain ⟨bwv, hbwv⟩ := hwalks v
      have hb_step : ∃ bs : BoundaryWalk R u.1 v.1, bs.weight = w := by
        rcases mem_boundaryAdjList_iff.mp hvw with ⟨e, he, hu1, hv1, rfl⟩ |
            ⟨e, he, hu1, hv1, rfl⟩
        · exact ⟨.fwd e he hu1.symm hv1.symm (.nil v.1), by simp⟩
        · exact ⟨.bwd e he hu1.symm hv1.symm (.nil v.1), by simp⟩
      obtain ⟨bs, hbs⟩ := hb_step
      let c : BoundaryWalk R b₀.1 b₀.1 := (bwu.append bs).append bwv.reverse
      have hc_ne : c.weight ≠ 0 := by
        simp only [c, BoundaryWalk.weight_append, BoundaryWalk.weight_reverse, hbs]
        omega
      rw [tilable_iff_no_neg_cycle hR (Set.empty_subset _) (Set.empty_subset _), not_not]
      rcases Int.lt_trichotomy c.weight 0 with hlt | heq | hgt
      · obtain ⟨dc, hdc⟩ := c.toDCWalk (X₁ := ∅) (X₂ := ∅)
        exact ⟨b₀.1, dc, R.boundaryVertices_subset_vertices b₀.2, by rw [hdc]; exact hlt⟩
      · exact absurd heq hc_ne
      · obtain ⟨dc, hdc⟩ := c.reverse.toDCWalk (X₁ := ∅) (X₂ := ∅)
        refine ⟨b₀.1, dc, R.boundaryVertices_subset_vertices b₀.2, ?_⟩
        rw [hdc, BoundaryWalk.weight_reverse]; omega

/-! ### Cardinality, Logarithmic, and Boundary-Extremum Lemmas -/

private theorem bwalk_length_nil {R : Region} (u : TriVertex) :
    (BoundaryWalk.nil u : BoundaryWalk R u u).length = 0 := rfl

private theorem bwalk_length_fwd {R : Region} {u v w : TriVertex} {e : PosEdge}
    (he : e ∈ R.boundaryEdges) (h1 : e.src = u) (h2 : e.tgt = v) (p : BoundaryWalk R v w) :
    (BoundaryWalk.fwd e he h1 h2 p).length = p.length + 1 := rfl

private theorem bwalk_length_bwd {R : Region} {u v w : TriVertex} {e : PosEdge}
    (he : e ∈ R.boundaryEdges) (h1 : e.tgt = u) (h2 : e.src = v) (p : BoundaryWalk R v w) :
    (BoundaryWalk.bwd e he h1 h2 p).length = p.length + 1 := rfl

private theorem posRegionWalk_coord_diff_le {R : Region} {u v : TriVertex}
    (p : PosRegionWalk R u v) : |v.a - u.a| ≤ p.length ∧ |v.b - u.b| ≤ p.length := by
  induction p with
  | nil _ =>
    simp only [PosRegionWalk.length_nil, Nat.cast_zero, sub_self, abs_zero, le_refl, and_self]
  | cons e _ h1 h2 p ih =>
    subst h1; subst h2
    have hstep : |e.tgt.a - e.src.a| ≤ 1 ∧ |e.tgt.b - e.src.b| ≤ 1 := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> (simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2,
        TriVertex.step_e3, abs_le]; omega)
    simp only [abs_le] at hstep ih
    simp only [PosRegionWalk.length_cons, Nat.cast_add, Nat.cast_one, abs_le]
    omega

private theorem boundaryWalk_coord_b_diff_le {R : Region} {u v : TriVertex}
    (p : BoundaryWalk R u v) : |v.b - u.b| ≤ p.length := by
  induction p with
  | nil _ => simp only [bwalk_length_nil, Nat.cast_zero, sub_self, abs_zero, le_refl]
  | fwd e he h1 h2 p ih =>
    subst h1; subst h2
    have hstep : |e.tgt.b - e.src.b| ≤ 1 := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> (simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2,
        TriVertex.step_e3, abs_le]; omega)
    rw [abs_le] at hstep ih ⊢
    rw [bwalk_length_fwd he rfl rfl p]
    simp only [Nat.cast_add, Nat.cast_one]
    omega
  | bwd e he h1 h2 p ih =>
    subst h1; subst h2
    have hstep : |e.src.b - e.tgt.b| ≤ 1 := by
      rcases e with ⟨⟨a, b⟩, d⟩
      cases d <;> (simp only [PosEdge.tgt_eq_step, TriVertex.step_e1, TriVertex.step_e2,
        TriVertex.step_e3, abs_le]; omega)
    rw [abs_le] at hstep ih ⊢
    rw [bwalk_length_bwd he rfl rfl p]
    simp only [Nat.cast_add, Nat.cast_one]
    omega

theorem card_vertices_le_16_mul_boundary_sq {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (Region.vertices_finite_of_isFinite hfin).toFinset.card ≤
      16 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card ^ 2 := by
  let bFin := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let vFin := (Region.vertices_finite_of_isFinite hfin).toFinset
  let b₀_ex := boundaryVertices_nonempty_of_isFinite hfin hR.nonempty
  let b₀ : TriVertex := b₀_ex.some
  have hb₀ : b₀ ∈ R.boundaryVertices := b₀_ex.some_mem
  have hbound : ∀ v ∈ vFin, |v.a - b₀.a| < 2 * (bFin.card : ℤ) ∧
      |v.b - b₀.b| < 2 * (bFin.card : ℤ) := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨bL, hbL, _, _, pL, _, hpL⟩ := exists_horizontal_rays_to_boundary hfin hR hv
    obtain ⟨bw, hbw⟩ := exists_short_boundaryWalk hfin hR hb₀ hbL
    have hp := posRegionWalk_coord_diff_le pL
    have hwa := bw.coord_a_diff_le_length
    have hwb := boundaryWalk_coord_b_diff_le bw
    simp only [abs_le] at hp hwa hwb
    simp only [abs_lt]
    dsimp only [bFin] at hpL hbw ⊢
    omega
  let f : TriVertex → ℕ × ℕ := fun v =>
    ((v.a - b₀.a + 2 * (bFin.card : ℤ)).toNat, (v.b - b₀.b + 2 * (bFin.card : ℤ)).toNat)
  let box : Finset (ℕ × ℕ) := Finset.range (4 * bFin.card) ×ˢ Finset.range (4 * bFin.card)
  have hmaps : ∀ v ∈ vFin, f v ∈ box := by
    intro v hv
    have hb := hbound v hv
    have hba := abs_lt.mp hb.1
    have hbb := abs_lt.mp hb.2
    simp only [f, box, Finset.mem_product, Finset.mem_range]
    omega
  have hinj : Set.InjOn f vFin := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hb₁ := hbound v₁ hv₁; have hb₂ := hbound v₂ hv₂
    have h1a := abs_lt.mp hb₁.1; have h1b := abs_lt.mp hb₁.2
    have h2a := abs_lt.mp hb₂.1; have h2b := abs_lt.mp hb₂.2
    simp only [f, Prod.mk.injEq] at heq
    ext <;> omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [box, Finset.card_product, Finset.card_range] at hcard
  calc vFin.card ≤ 4 * bFin.card * (4 * bFin.card) := hcard
    _ = 16 * bFin.card ^ 2 := by ring

theorem log_pos_n_le_7_mul_B {V B : ℕ} (hB : 1 ≤ B) (hV : V ≤ 16 * B ^ 2) :
    Nat.log 2 (V + 1) + 1 ≤ 7 * B := by
  have hBpow : B < 2 ^ B := Nat.lt_two_pow_self
  have hsq : B ^ 2 < 2 ^ (2 * B) := by
    calc B ^ 2 = B * B := by ring
      _ < 2 ^ B * B := Nat.mul_lt_mul_of_pos_right hBpow hB
      _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_left _ hBpow.le
      _ = 2 ^ (2 * B) := by rw [← Nat.pow_add, two_mul]
  have hn_lt : V + 1 < 2 ^ (2 * B + 5) := by
    calc V + 1 ≤ 16 * B ^ 2 + 1 := by omega
      _ ≤ 17 * B ^ 2 := by have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB; omega
      _ < 32 * 2 ^ (2 * B) := by omega
      _ = 2 ^ 5 * 2 ^ (2 * B) := by norm_num
      _ = 2 ^ (2 * B + 5) := by rw [← Nat.pow_add, add_comm]
  have hlog : Nat.log 2 (V + 1) < 2 * B + 5 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero V) hn_lt
  omega

theorem log_4_mul_le {T : ℕ} (hT : 1 ≤ T) :
    Nat.log 2 (4 * T) + 1 ≤ 3 * (Nat.log 2 T + 1) := by
  have hlt : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by decide) T
  have hlt4 : 4 * T < 2 ^ (Nat.log 2 T + 3) := by
    calc 4 * T < 4 * 2 ^ (Nat.log 2 T + 1) := by omega
      _ = 2 ^ 2 * 2 ^ (Nat.log 2 T + 1) := by norm_num
      _ = 2 ^ (Nat.log 2 T + 3) := by rw [← Nat.pow_add]; ring_nf
  have hlog : Nat.log 2 (4 * T) < Nat.log 2 T + 3 :=
    Nat.log_lt_of_lt_pow (by omega) hlt4
  omega

/-- Minimum of `hB` over the boundary vertex list `bvs` (seeded at `b₀`). -/
noncomputable def minBoundaryHeight {R : Region} (hB : TriVertex → ℤ)
    (bvs : List (BoundaryVert R)) (b₀ : BoundaryVert R) : ℤ :=
  bvs.foldl (fun acc b => min acc (hB b.1)) (hB b₀.1)

/-- Maximum of `hB` over the boundary vertex list `bvs` (seeded at `b₀`). -/
noncomputable def maxBoundaryHeight {R : Region} (hB : TriVertex → ℤ)
    (bvs : List (BoundaryVert R)) (b₀ : BoundaryVert R) : ℤ :=
  bvs.foldl (fun acc b => max acc (hB b.1)) (hB b₀.1)

theorem minBoundaryHeight_le {R : Region} (hB : TriVertex → ℤ)
    (bvs : List (BoundaryVert R)) (b₀ : BoundaryVert R) :
    ∀ b ∈ bvs, minBoundaryHeight hB bvs b₀ ≤ hB b.1 := by
  have haux : ∀ (l : List (BoundaryVert R)) (acc : ℤ),
      ∀ b ∈ l, l.foldl (fun a x => min a (hB x.1)) acc ≤ hB b.1 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc b hb
      rw [List.foldl_cons]
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have hmono : ∀ (ys : List (BoundaryVert R)) (a : ℤ),
            ys.foldl (fun c y => min c (hB y.1)) a ≤ a := by
          intro ys
          induction ys with
          | nil => simp
          | cons y ys' ihy =>
            intro a; rw [List.foldl_cons]
            exact le_trans (ihy _) (min_le_left _ _)
        exact le_trans (hmono xs _) (min_le_right _ _)
      · exact ih _ b hb
  exact haux bvs (hB b₀.1)

theorem le_maxBoundaryHeight {R : Region} (hB : TriVertex → ℤ)
    (bvs : List (BoundaryVert R)) (b₀ : BoundaryVert R) :
    ∀ b ∈ bvs, hB b.1 ≤ maxBoundaryHeight hB bvs b₀ := by
  have haux : ∀ (l : List (BoundaryVert R)) (acc : ℤ),
      ∀ b ∈ l, hB b.1 ≤ l.foldl (fun a x => max a (hB x.1)) acc := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc b hb
      rw [List.foldl_cons]
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have hmono : ∀ (ys : List (BoundaryVert R)) (a : ℤ),
            a ≤ ys.foldl (fun c y => max c (hB y.1)) a := by
          intro ys
          induction ys with
          | nil => simp
          | cons y ys' ihy =>
            intro a; rw [List.foldl_cons]
            exact le_trans (le_max_left _ _) (ihy _)
        exact le_trans (le_max_right _ _) (hmono xs _)
      · exact ih _ b hb
  exact haux bvs (hB b₀.1)

end Papers.arxiv_2603_02476
