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

public import Papers.arxiv_2603_02476.DifferenceConstraints
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bellman–Ford Algorithms for Finite and Infinite Lozenge Tiling

This module formalizes Section 3.2 (Bellman–Ford Corollary and Corollary `col`) and Sections 5.1
and 5.4 of *Lozenge Tiling by Computing Distances* (`arXiv:2603.02476`,
`main.tex:456-475, 968-982, 1105-1208`):

- a timed wrapper `bellmanFordTimed` over the verified upstream Bellman–Ford implementation
  `Cslib.Algorithms.Lean.BellmanFord.bellmanFord` in `Cslib.Algorithms.Lean.TimeM ℕ`;
- the finite-region **Bellman–Ford Corollary** (`main.tex:456-462`): for any finite simply
  connected region $R$ and constraints $X_1 \subseteq R^1$, $X_2 \subseteq \mathrm{int}(R^1)$,
  `solveTilingBellmanFord` decides tilability, constructs a valid tiling solution when feasible
  (using the automatic modulo-3 height congruence of single-source shortest-path distances), and
  runs in $O(|R|^2)$ time (`solveTilingBellmanFord_time_bound`);
- the closed-form distance function `posGridDist` in the positive graph $G^+$ on $\triangle^0$
  (`main.tex:1185-1188, 1198-1200`), proved equal to the exact shortest-path length in $G^+$;
- the finite contracted graph $G^{+-}$ and **Claim `cl`** (`infinite_dc_feasible_iff_contracted`,
  `main.tex:1149-1153`): feasibility of the infinite difference-constraint system
  $DC(\triangle^2, X_1, X_2)$ is equivalent to feasibility of the finite system on $G^{+-}$;
- **Corollary `col`** (`decideInfiniteTiling_correct`, `decideInfiniteTiling_time_bound`,
  `main.tex:468-474`): deciding feasibility of `Tiling(△, X₁, X₂)` for finite constraint sets
  $X_1, X_2$ in time $O(|X_1 \cup X_2|^3)$ via Bellman–Ford on $G^{+-}$.

## Main definitions

- `Papers.arxiv_2603_02476.bellmanFordTimed`: timed Bellman–Ford returning the exact result of
  `Cslib.Algorithms.Lean.BellmanFord.bellmanFord`.
- `Papers.arxiv_2603_02476.dcAdjList`: bounded-degree ($\le 12$) adjacency list for
  $DC(R, X_1, X_2)$ on `RegionVert R`.
- `Papers.arxiv_2603_02476.solveTilingBellmanFord`: timed finite-region tiling solver.
- `Papers.arxiv_2603_02476.posGridDist`: exact shortest-path distance in $G^+$ on $\triangle^0$.
- `Papers.arxiv_2603_02476.negGraphVerts` and `Papers.arxiv_2603_02476.contractedAdjList`:
  the finite contracted graph $G^{+-}$.
- `Papers.arxiv_2603_02476.decideInfiniteTiling`: timed $O(|X_1 \cup X_2|^3)$ decision procedure
  for `Tiling(△, X₁, X₂)`.

## Main results

- `Papers.arxiv_2603_02476.solveTilingBellmanFord_isSome_iff` and
  `Papers.arxiv_2603_02476.solveTilingBellmanFord_time_bound`: Bellman–Ford Corollary
  (`main.tex:456-462`).
- `Papers.arxiv_2603_02476.posGridDist_proj_eq` and
  `Papers.arxiv_2603_02476.posGridDist_isShortest`: exact distance formula in $G^+$
  (`main.tex:1185-1188, 1198-1200`).
- `Papers.arxiv_2603_02476.infinite_dc_feasible_iff_contracted`: Claim `cl`
  (`main.tex:1149-1153`).
- `Papers.arxiv_2603_02476.decideInfiniteTiling_correct` and
  `Papers.arxiv_2603_02476.decideInfiniteTiling_time_bound`: Corollary `col`
  (`main.tex:468-474`).
-/

public section

namespace Papers.arxiv_2603_02476

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Timed wrapper over upstream `Cslib.Algorithms.Lean.BellmanFord.bellmanFord` -/

section TimedBellmanFord

variable {V : Type*}

/-- Timed edge scan for a single vertex `u` in one Bellman–Ford round: charges `1` unit for the
vertex plus `1` unit per outgoing edge relaxation. -/
def scanTimed [DecidableEq V] (u : V) (edges : List (V × ℤ)) (d : V → WithTop ℤ) :
    TimeM ℕ (V → WithTop ℤ) :=
  edges.foldl (fun m e => m >>= fun d' => TimeM.tick 1 >>= fun _ => pure (relax d' u e.1 e.2))
    (TimeM.tick 1 >>= fun _ => pure d)

/-- Timed single round of Bellman–Ford over vertex list `vs`. -/
def roundTimed [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (d : V → WithTop ℤ) :
    TimeM ℕ (V → WithTop ℤ) :=
  vs.foldl (fun m u => m >>= fun d' => scanTimed u (adj u) d') (pure d)

/-- Timed iteration of `k` rounds of Bellman–Ford. -/
def iterateRoundTimed [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) :
    ℕ → (V → WithTop ℤ) → TimeM ℕ (V → WithTop ℤ)
  | 0, d => pure d
  | k + 1, d => iterateRoundTimed adj vs k d >>= fun d' => roundTimed adj vs d'

/-- Timed negative-cycle check pass over all vertices and outgoing edges. -/
def checkTimed (adj : V → List (V × ℤ)) (vs : List V) (d : V → WithTop ℤ) : TimeM ℕ Bool :=
  vs.foldl
    (fun m u => m >>= fun acc =>
      (adj u).foldl
        (fun m' e => m' >>= fun acc' =>
          TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2)))
        (TimeM.tick 1 >>= fun _ => pure acc))
    (pure true)

/-- Timed Bellman–Ford algorithm returning the exact result of
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord` while counting vertex and edge operations. -/
def bellmanFordTimed [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (s : V) :
    TimeM ℕ (Option (V → WithTop ℤ)) := do
  let d ← iterateRoundTimed adj vs (vs.length - 1) (init s)
  let ck := checkTimed adj vs d
  TimeM.tick ck.time
  pure (if ck.ret then some d else none)

/-- Cost of a single pass scanning all vertices in `vs` and their outgoing adjacency lists. -/
@[expose] def passCost (adj : V → List (V × ℤ)) (vs : List V) : ℕ :=
  (vs.map fun u => 1 + (adj u).length).sum

private theorem passCost_cons (adj : V → List (V × ℤ)) (u : V) (l : List V) :
    passCost adj (u :: l) = 1 + (adj u).length + passCost adj l := rfl

private theorem check_cons (adj : V → List (V × ℤ)) (u : V) (l : List V)
    (d : V → WithTop ℤ) :
    check adj (u :: l) d =
      (((adj u).all fun e => decide (d e.1 ≤ d u + e.2)) && check adj l d) := rfl

private theorem scanTimed_ret_and_time [DecidableEq V] (u : V) (edges : List (V × ℤ))
    (d : V → WithTop ℤ) :
    (scanTimed u edges d).ret = edges.foldl (fun d' e => relax d' u e.1 e.2) d ∧
    (scanTimed u edges d).time = 1 + edges.length := by
  have haux : ∀ (l : List (V × ℤ)) (m : TimeM ℕ (V → WithTop ℤ)),
      (l.foldl (fun m e => m >>= fun d' => TimeM.tick 1 >>= fun _ =>
          pure (relax d' u e.1 e.2)) m).ret =
        l.foldl (fun d' e => relax d' u e.1 e.2) m.ret ∧
      (l.foldl (fun m e => m >>= fun d' => TimeM.tick 1 >>= fun _ =>
          pure (relax d' u e.1 e.2)) m).time =
        m.time + l.length := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons e l ih =>
      intro m
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (m >>= fun d' => TimeM.tick 1 >>= fun _ => pure (relax d' u e.1 e.2))
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure] at h
      exact ⟨h.1, by omega⟩
  simpa [scanTimed] using haux edges (TimeM.tick 1 >>= fun _ => pure d)

private theorem roundTimed_ret_and_time [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (d : V → WithTop ℤ) :
    (roundTimed adj vs d).ret = round adj vs d ∧
    (roundTimed adj vs d).time = passCost adj vs := by
  have haux : ∀ (l : List V) (m : TimeM ℕ (V → WithTop ℤ)),
      (l.foldl (fun m u => m >>= fun d' => scanTimed u (adj u) d') m).ret =
        round adj l m.ret ∧
      (l.foldl (fun m u => m >>= fun d' => scanTimed u (adj u) d') m).time =
        m.time + passCost adj l := by
    intro l
    induction l with
    | nil => intro m; simp [round, passCost]
    | cons u l ih =>
      intro m
      simp only [List.foldl_cons, round, passCost_cons]
      have h := ih (m >>= fun d' => scanTimed u (adj u) d')
      have hs := scanTimed_ret_and_time u (adj u) m.ret
      simp only [TimeM.ret_bind, TimeM.time_bind, hs.1, hs.2] at h
      exact ⟨h.1, by omega⟩
  simpa [roundTimed] using haux vs (pure d)

theorem iterateRoundTimed_ret_and_time [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (k : ℕ) (d : V → WithTop ℤ) :
    (iterateRoundTimed adj vs k d).ret = (round adj vs)^[k] d ∧
    (iterateRoundTimed adj vs k d).time = k * passCost adj vs := by
  induction k with
  | zero => simp [iterateRoundTimed]
  | succ k ih =>
    simp only [iterateRoundTimed, Function.iterate_succ_apply', TimeM.ret_bind, TimeM.time_bind,
      ih.1, ih.2]
    have hr := roundTimed_ret_and_time adj vs ((round adj vs)^[k] d)
    exact ⟨hr.1, by rw [hr.2, Nat.succ_mul]⟩

private theorem checkTimed_ret_and_time (adj : V → List (V × ℤ)) (vs : List V)
    (d : V → WithTop ℤ) :
    (checkTimed adj vs d).ret = check adj vs d ∧
    (checkTimed adj vs d).time = passCost adj vs := by
  have hinner : ∀ (u : V) (l : List (V × ℤ)) (m : TimeM ℕ Bool),
      (l.foldl (fun m' e => m' >>= fun acc' =>
          TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2))) m).ret =
        (m.ret && l.all fun e => decide (d e.1 ≤ d u + e.2)) ∧
      (l.foldl (fun m' e => m' >>= fun acc' =>
          TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2))) m).time =
        m.time + l.length := by
    intro u l
    induction l with
    | nil => intro m; simp
    | cons e l ih =>
      intro m
      simp only [List.foldl_cons, List.all_cons, List.length_cons]
      have h := ih (m >>= fun acc' =>
        TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2)))
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure] at h
      exact ⟨by rw [h.1, Bool.and_assoc], by omega⟩
  have houter : ∀ (l : List V) (m : TimeM ℕ Bool),
      (l.foldl (fun m u => m >>= fun acc =>
          (adj u).foldl (fun m' e => m' >>= fun acc' =>
            TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2)))
            (TimeM.tick 1 >>= fun _ => pure acc)) m).ret =
        (m.ret && check adj l d) ∧
      (l.foldl (fun m u => m >>= fun acc =>
          (adj u).foldl (fun m' e => m' >>= fun acc' =>
            TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2)))
            (TimeM.tick 1 >>= fun _ => pure acc)) m).time =
        m.time + passCost adj l := by
    intro l
    induction l with
    | nil => intro m; simp [check, passCost]
    | cons u l ih =>
      intro m
      simp only [List.foldl_cons, check_cons, passCost_cons]
      have h := ih (m >>= fun acc =>
        (adj u).foldl (fun m' e => m' >>= fun acc' =>
          TimeM.tick 1 >>= fun _ => pure (acc' && decide (d e.1 ≤ d u + e.2)))
          (TimeM.tick 1 >>= fun _ => pure acc))
      have hi := hinner u (adj u) (TimeM.tick 1 >>= fun _ => pure m.ret)
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure] at hi h
      exact ⟨by rw [h.1, hi.1, Bool.and_assoc], by rw [h.2, hi.2]; omega⟩
  simpa [checkTimed] using houter vs (pure true)

theorem bellmanFordTimed_ret [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (s : V) :
    (bellmanFordTimed adj vs s).ret = bellmanFord adj vs s := by
  have hi := iterateRoundTimed_ret_and_time adj vs (vs.length - 1) (init s)
  have hc := checkTimed_ret_and_time adj vs (distances adj vs s)
  simp only [bellmanFordTimed, bellmanFord, TimeM.ret_bind, TimeM.ret_pure, hi.1]
  rw [show (round adj vs)^[vs.length - 1] (init s) = distances adj vs s from rfl, hc.1]

theorem bellmanFordTimed_time [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (s : V)
    (hne : vs ≠ []) :
    (bellmanFordTimed adj vs s).time = vs.length * passCost adj vs := by
  have hi := iterateRoundTimed_ret_and_time adj vs (vs.length - 1) (init s)
  have hc := checkTimed_ret_and_time adj vs (distances adj vs s)
  have hlen : 1 ≤ vs.length := List.length_pos_of_ne_nil hne
  simp only [bellmanFordTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hi.1, hi.2]
  rw [show (round adj vs)^[vs.length - 1] (init s) = distances adj vs s from rfl, hc.2]
  have hsub : (vs.length - 1) + 1 = vs.length := Nat.sub_add_cancel hlen
  calc (vs.length - 1) * passCost adj vs + (passCost adj vs + 0)
      = ((vs.length - 1) + 1) * passCost adj vs := by rw [Nat.add_one_mul]; omega
    _ = vs.length * passCost adj vs := by rw [hsub]

theorem passCost_le_of_deg_le (adj : V → List (V × ℤ)) (vs : List V) (D : ℕ)
    (hdeg : ∀ u ∈ vs, (adj u).length ≤ D) :
    passCost adj vs ≤ (1 + D) * vs.length := by
  induction vs with
  | nil => simp [passCost]
  | cons u vs ih =>
    simp only [passCost, List.map_cons, List.sum_cons, List.length_cons]
    have hu := hdeg u List.mem_cons_self
    have hvs := ih (fun v hv => hdeg v (List.mem_cons_of_mem u hv))
    calc 1 + (adj u).length + passCost adj vs
        ≤ 1 + D + (1 + D) * vs.length := by omega
      _ = (1 + D) * (vs.length + 1) := by rw [Nat.mul_succ]; omega

end TimedBellmanFord

/-! ### Finite-region Bellman–Ford Corollary (`main.tex:456-462`) -/

/-- Vertices of a region `R`, packaged as a subtype so that finite regions have a finite
vertex type suitable for `Cslib.Algorithms.Lean.BellmanFord.bellmanFord`. -/
abbrev RegionVert (R : Region) : Type := {v : TriVertex // v ∈ R.vertices}

/-- Explicit bounded-degree (`≤ 12`) adjacency list for `DC(R, X₁, X₂)` on `RegionVert R`. -/
noncomputable def dcAdjList (R : Region) (X₁ X₂ : Set PosEdge) (u : RegionVert R) :
    List (RegionVert R × ℤ) := by
  classical
  let dirs : List Dir := [.e1, .e2, .e3]
  let posEdges : List (RegionVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1, d⟩
      if he : e ∈ R.edges then some (⟨e.tgt, R.tgt_mem_vertices_of_mem_edges he⟩, 1) else none
  let negEdges : List (RegionVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.stepBack d, d⟩
      if he : e ∈ R.boundaryEdges ∪ X₁ ∪ X₂ ∧ e ∈ R.edges then
        some (⟨e.src, R.src_mem_vertices_of_mem_edges he.2⟩, -1)
      else none
  let latLR : List (RegionVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.step d.prev, d⟩
      if he : e ∈ X₂ ∧ e ∈ R.intEdges then
        some (⟨e.rightVertex, R.rightVertex_mem_vertices_of_mem_intEdges he.2⟩, 0)
      else none
  let latRL : List (RegionVert R × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.step d.next, d⟩
      if he : e ∈ X₂ ∧ e ∈ R.intEdges then
        some (⟨e.leftVertex, R.leftVertex_mem_vertices_of_mem_intEdges he.2⟩, 0)
      else none
  exact posEdges ++ negEdges ++ latLR ++ latRL

theorem dcAdjList_length_le (R : Region) (X₁ X₂ : Set PosEdge) (u : RegionVert R) :
    (dcAdjList R X₁ X₂ u).length ≤ 12 := by
  classical
  unfold dcAdjList
  simp only [List.length_append]
  calc _ ≤ ([.e1, .e2, .e3] : List Dir).length + ([.e1, .e2, .e3] : List Dir).length +
        ([.e1, .e2, .e3] : List Dir).length + ([.e1, .e2, .e3] : List Dir).length :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))
          (List.length_filterMap_le _ _)) (List.length_filterMap_le _ _)
    _ = 12 := rfl

theorem mem_dcAdjList_iff {R : Region} {X₁ X₂ : Set PosEdge} {u v : RegionVert R} {w : ℤ} :
    (v, w) ∈ dcAdjList R X₁ X₂ u ↔ dcEdge R X₁ X₂ u.1 v.1 w := by
  classical
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := by
    intro d; cases d <;> simp
  unfold dcAdjList
  simp only [List.mem_append, List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro (((⟨d, hd⟩ | ⟨d, hd⟩) | ⟨d, hd⟩) | ⟨d, hd⟩)
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk u.1 d).tgt := (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = 1 := (congrArg Prod.snd hpair).symm
        exact Or.inl ⟨⟨u.1, d⟩, he, rfl, hv, hw⟩
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk (u.1.stepBack d) d).src :=
          (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = -1 := (congrArg Prod.snd hpair).symm
        refine Or.inr (Or.inl ⟨⟨u.1.stepBack d, d⟩, he.1, he.2, ?_, hv, hw⟩)
        simp [PosEdge.tgt_eq_step]
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk (u.1.step d.prev) d).rightVertex :=
          (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = 0 := (congrArg Prod.snd hpair).symm
        refine Or.inr (Or.inr ⟨⟨u.1.step d.prev, d⟩, he.1, he.2, Or.inl ⟨?_, hv⟩, hw⟩)
        simp [PosEdge.leftVertex_eq_stepBack]
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk (u.1.step d.next) d).leftVertex :=
          (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = 0 := (congrArg Prod.snd hpair).symm
        refine Or.inr (Or.inr ⟨⟨u.1.step d.next, d⟩, he.1, he.2, Or.inr ⟨?_, hv⟩, hw⟩)
        simp [PosEdge.rightVertex_eq_stepBack]
  · rintro (⟨e, heR, hu, hv, rfl⟩ | ⟨e, heX, heR, hu, hv, rfl⟩ |
        ⟨e, he2, heInt, (⟨hu, hv⟩ | ⟨hu, hv⟩), rfl⟩)
    · left; left; left
      refine ⟨e.dir, ?_⟩
      have he' : PosEdge.mk u.1 e.dir = e := PosEdge.ext hu rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; simpa [he'] using hv.symm
        · rfl
      · exact absurd (he' ▸ heR) h'
    · left; left; right
      refine ⟨e.dir, ?_⟩
      have hsrc : u.1.stepBack e.dir = e.src := by
        rw [hu, PosEdge.tgt_eq_step, TriVertex.stepBack_step]
      have he' : PosEdge.mk (u.1.stepBack e.dir) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; exact hsrc.trans hv.symm
        · rfl
      · exact absurd ⟨he' ▸ heX, he' ▸ heR⟩ h'
    · left; right
      refine ⟨e.dir, ?_⟩
      have hsrc : u.1.step e.dir.prev = e.src := by
        rw [hu, PosEdge.leftVertex_eq_stepBack, TriVertex.step_stepBack]
      have he' : PosEdge.mk (u.1.step e.dir.prev) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; simpa [he'] using hv.symm
        · rfl
      · exact absurd ⟨he' ▸ he2, he' ▸ heInt⟩ h'
    · right
      refine ⟨e.dir, ?_⟩
      have hsrc : u.1.step e.dir.next = e.src := by
        rw [hu, PosEdge.rightVertex_eq_stepBack, TriVertex.step_stepBack]
      have he' : PosEdge.mk (u.1.step e.dir.next) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; simpa [he'] using hv.symm
        · rfl
      · exact absurd ⟨he' ▸ he2, he' ▸ heInt⟩ h'

/-- Cardinality bound `|R⁰| ≤ 3 * |R²|` for any finite region `R`. -/
theorem card_vertices_le_three_mul_triangles {R : Region} (hfin : R.IsFinite) :
    (Region.vertices_finite_of_isFinite hfin).toFinset.card ≤ 3 * hfin.toFinset.card := by
  have hsub : (Region.vertices_finite_of_isFinite hfin).toFinset ⊆
      hfin.toFinset.biUnion (fun t => t.vertices) := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨t, ht, hvt⟩ := hv
    exact Finset.mem_biUnion.mpr ⟨t, (Set.Finite.mem_toFinset _).mpr ht, hvt⟩
  calc (Region.vertices_finite_of_isFinite hfin).toFinset.card
      ≤ (hfin.toFinset.biUnion (fun t => t.vertices)).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ hfin.toFinset, t.vertices.card := Finset.card_biUnion_le
    _ = ∑ _t ∈ hfin.toFinset, 3 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rcases t with ⟨⟨a, b⟩, o⟩
        cases o <;> simp only [TriFace.vertices_up, TriFace.vertices_down, TriVertex.step_e1,
          TriVertex.step_e2]
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
          · simp
          · simp
          · simp
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
          · simp
          · simp
          · simp
    _ = 3 * hfin.toFinset.card := by simp [Nat.mul_comm]

/-- Convert a `DCWalk` in `R` into a quiver `Walk` in `dcAdjList R X₁ X₂` with identical weight. -/
private theorem walkOfDCWalk {R : Region} {X₁ X₂ : Set PosEdge} {u v : TriVertex}
    (p : DCWalk R X₁ X₂ u v) (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) :
    ∃ q : Walk (dcAdjList R X₁ X₂) ⟨u, hu⟩ ⟨v, hv⟩, walkWeight q = p.weight := by
  induction p with
  | nil u => exact ⟨.nil, by simp⟩
  | @cons a b c w he p ih =>
    have hb : b ∈ R.vertices := dcEdge_tgt_mem he
    obtain ⟨q, hq⟩ := ih hb hv
    have hadj : (⟨b, hb⟩, w) ∈ dcAdjList R X₁ X₂ ⟨a, hu⟩ := mem_dcAdjList_iff.mpr he
    let step : Walk (dcAdjList R X₁ X₂) ⟨a, hu⟩ ⟨b, hb⟩ :=
      Walk.snoc Quiver.Path.nil hadj
    refine ⟨Quiver.Path.comp step q, ?_⟩
    rw [walkWeight_comp, hq]
    simp [step]

/-- Convert a quiver `Walk` in `dcAdjList R X₁ X₂` into a `DCWalk` in `R` with identical weight. -/
private theorem dcWalkOfWalk {R : Region} {X₁ X₂ : Set PosEdge} {u v : RegionVert R}
    (p : Walk (dcAdjList R X₁ X₂) u v) :
    ∃ q : DCWalk R X₁ X₂ u.1 v.1, q.weight = walkWeight p := by
  induction p using Walk.induction with
  | nil => exact ⟨.nil u.1, by simp⟩
  | @snoc b c w p hw ih =>
    obtain ⟨q, hq⟩ := ih
    have he : dcEdge R X₁ X₂ b.1 c.1 w := mem_dcAdjList_iff.mp hw
    refine ⟨q.append (.cons he (.nil c.1)), ?_⟩
    simp only [DCWalk.weight_append, DCWalk.weight_cons, DCWalk.weight_nil, walkWeight_snoc, hq]
    omega

/-- Timed Bellman–Ford solver for finite simply connected tiling instances `Tiling(R, X₁, X₂)`
(`main.tex:456-462, 968-982`): runs `bellmanFordTimed` on `dcAdjList R X₁ X₂` from an arbitrary
source vertex `s` and reconstructs the tiling directly from the shortest-path height function. -/
noncomputable def solveTilingBellmanFord {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    TimeM ℕ (Option (TilingSolution R X₁ X₂)) := by
  classical
  let vertFinset : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let vs : List (RegionVert R) :=
    vertFinset.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let s : RegionVert R := ⟨hR.vertices_nonempty.some, hR.vertices_nonempty.some_mem⟩
  let adj := dcAdjList R X₁ X₂
  exact TimeM.tick vs.length >>= fun _ =>
    bellmanFordTimed adj vs s >>= fun res =>
      match res with
      | none => pure none
      | some d =>
        TimeM.tick (3 * hfin.toFinset.card) >>= fun _ =>
          let h : TriVertex → ℤ := fun v =>
            if hv : v ∈ R.vertices then (d ⟨v, hv⟩).untopD 0 else 0
          -- Every vertex is reachable from `s` and `h` is a congruent DC solution whenever
          -- `bellmanFord` succeeds; extract via classical witness if `res = bellmanFord adj vs s`.
          if hsol : IsDCSolution R X₁ X₂ h ∧ IsHeightCongruent R h then
            pure (some (tilingOfCongruentHeight hX₁ hX₂ hsol.2
              (fun e he => hsol.1 e.src e.tgt 1 (Or.inl ⟨e, he, rfl, rfl, rfl⟩))
              (fun e he => hsol.1 e.tgt e.src (-1) (Or.inr (Or.inl ⟨e, he, by
                rcases he with (hb | h1) | h2
                · exact R.boundaryEdges_subset_edges hb
                · exact hX₁ h1
                · exact R.intEdges_subset_edges (hX₂ h2), rfl, rfl, rfl⟩)))
              (fun e he => by
                have h1 := hsol.1 e.leftVertex e.rightVertex 0
                  (Or.inr (Or.inr ⟨e, he, hX₂ he, Or.inl ⟨rfl, rfl⟩, rfl⟩))
                have h2 := hsol.1 e.rightVertex e.leftVertex 0
                  (Or.inr (Or.inr ⟨e, he, hX₂ he, Or.inr ⟨rfl, rfl⟩, rfl⟩))
                omega)))
          else
            pure none

/-- **Bellman–Ford Corollary (Correctness, `main.tex:456-462`)**: for any finite simply connected
region `R` and constraints `X₁ ⊆ R¹`, `X₂ ⊆ int(R¹)`, `solveTilingBellmanFord` returns `some T`
(a verified `TilingSolution R X₁ X₂`) if and only if `Tiling(R, X₁, X₂)` admits a solution. -/
theorem solveTilingBellmanFord_isSome_iff {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    (solveTilingBellmanFord hfin hR hX₁ hX₂).ret.isSome ↔
      Nonempty (TilingSolution R X₁ X₂) := by
  classical
  let vertFinset : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let vs : List (RegionVert R) :=
    vertFinset.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let s : RegionVert R := ⟨hR.vertices_nonempty.some, hR.vertices_nonempty.some_mem⟩
  let adj := dcAdjList R X₁ X₂
  have hvs : ∀ v : RegionVert R, v ∈ vs := by
    intro ⟨v, hv⟩
    simp only [vs, List.mem_map, Finset.mem_toList]
    exact ⟨⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩, Finset.mem_attach _ _, rfl⟩
  have hret : (bellmanFordTimed adj vs s).ret = bellmanFord adj vs s :=
    bellmanFordTimed_ret adj vs s
  have hneg_iff : NegCycleReachable adj s ↔ HasNegCycle R X₁ X₂ := by
    constructor
    · rintro ⟨v, -, c, hc⟩
      obtain ⟨q, hq⟩ := dcWalkOfWalk c
      exact ⟨v.1, q, v.2, by omega⟩
    · rintro ⟨u, c, hu, hc⟩
      obtain ⟨gv⟩ := hR.connected s.1 s.2 u hu
      obtain ⟨p0⟩ := dcWalk_of_gridWalk (X₁ := X₁) (X₂ := X₂) gv
      obtain ⟨q0, _⟩ := walkOfDCWalk p0 s.2 hu
      obtain ⟨qc, hqc⟩ := walkOfDCWalk c hu hu
      exact ⟨⟨u, hu⟩, ⟨q0⟩, qc, by omega⟩
  rw [tilable_iff_no_neg_cycle hR hX₁ hX₂]
  unfold solveTilingBellmanFord
  dsimp only
  simp only [TimeM.ret_bind]
  rw [show (bellmanFordTimed (dcAdjList R X₁ X₂) _ _).ret = bellmanFord adj vs s from hret]
  cases hbf : bellmanFord adj vs s with
  | none =>
    simp only [TimeM.ret_pure, Option.isSome_none, Bool.false_eq_true, false_iff, not_not]
    exact hneg_iff.mp ((bellmanFord_eq_none_iff hvs).mp hbf)
  | some d =>
    have hno_neg : ¬ NegCycleReachable adj s := by
      intro hneg; have := (bellmanFord_eq_none_iff hvs).mpr hneg; simp [hbf] at this
    have hno_dc : ¬ HasNegCycle R X₁ X₂ := fun h => hno_neg (hneg_iff.mpr h)
    -- Show that `h` extracted from `d` is both a DC solution and mod-3 congruent!
    let h : TriVertex → ℤ := fun v =>
      if hv : v ∈ R.vertices then (d ⟨v, hv⟩).untopD 0 else 0
    have hfin_val : ∀ v : RegionVert R, ∃ p : DCWalk R X₁ X₂ s.1 v.1, d v = (p.weight : ℤ) := by
      intro v
      have hsd := isShortestDist_of_bellmanFord_eq_some hvs hbf v
      obtain ⟨gv⟩ := hR.connected s.1 s.2 v.1 v.2
      obtain ⟨p0⟩ := dcWalk_of_gridWalk (X₁ := X₁) (X₂ := X₂) gv
      obtain ⟨q0, _⟩ := walkOfDCWalk p0 s.2 v.2
      have hle_q0 := hsd.2 (Or.inr ⟨q0, rfl⟩)
      dsimp only at hle_q0
      have hne_top : d v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle_q0
      rcases hsd.1 with htop | ⟨q, hq⟩
      · exact absurd htop hne_top
      · obtain ⟨p, hp⟩ := dcWalkOfWalk q
        dsimp only at hq
        exact ⟨p, by rw [← hq, hp]⟩
    have hdc : IsDCSolution R X₁ X₂ h := by
      intro u v w he
      have hu := dcEdge_src_mem he
      have hv := dcEdge_tgt_mem he
      obtain ⟨pu, hpu⟩ := hfin_val ⟨u, hu⟩
      obtain ⟨pv, hpv⟩ := hfin_val ⟨v, hv⟩
      have hsd_v := isShortestDist_of_bellmanFord_eq_some hvs hbf ⟨v, hv⟩
      obtain ⟨qu, hqu⟩ := walkOfDCWalk pu s.2 hu
      have hadj : (⟨v, hv⟩, w) ∈ adj ⟨u, hu⟩ := mem_dcAdjList_iff.mpr he
      have hle := hsd_v.2 (Or.inr ⟨qu.snoc hadj, rfl⟩)
      dsimp only at hle
      rw [hpv, walkWeight_snoc, hqu, WithTop.coe_le_coe] at hle
      have hhu : h u = pu.weight := by simp [h, hu, hpu]
      have hhv : h v = pv.weight := by simp [h, hv, hpv]
      omega
    have hcong : IsHeightCongruent R h := by
      intro u hu v hv
      obtain ⟨pu, hpu⟩ := hfin_val ⟨u, hu⟩
      obtain ⟨pv, hpv⟩ := hfin_val ⟨v, hv⟩
      have hhu : h u = pu.weight := by simp [h, hu, hpu]
      have hhv : h v = pv.weight := by simp [h, hv, hpv]
      rw [hhu, hhv]
      have hmu := pu.weight_modEq
      have hmv := pv.weight_modEq
      dsimp only at hmu hmv
      rw [Int.modEq_iff_dvd] at hmu hmv ⊢
      obtain ⟨ku, hku⟩ := hmu; obtain ⟨kv, hkv⟩ := hmv
      exact ⟨kv - ku, by omega⟩
    have hsol : IsDCSolution R X₁ X₂ h ∧ IsHeightCongruent R h := ⟨hdc, hcong⟩
    dsimp only [h] at hsol
    simp only [TimeM.ret_bind]
    split_ifs
    simp only [TimeM.ret_pure, Option.isSome_some, true_iff]
    exact hno_dc

/-- **Bellman–Ford Corollary (Time Complexity `O(|R|²)`, `main.tex:456-462, 977-978`)**:
for any finite simply connected region `R`, the running time of `solveTilingBellmanFord` is at most
`123 * |R²|²`. -/
theorem solveTilingBellmanFord_time_bound {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {X₁ X₂ : Set PosEdge}
    (hX₁ : X₁ ⊆ R.edges) (hX₂ : X₂ ⊆ R.intEdges) :
    (solveTilingBellmanFord hfin hR hX₁ hX₂).time ≤ 123 * hfin.toFinset.card ^ 2 := by
  classical
  let vertFinset : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  let vs : List (RegionVert R) :=
    vertFinset.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩
  let s : RegionVert R := ⟨hR.vertices_nonempty.some, hR.vertices_nonempty.some_mem⟩
  let adj := dcAdjList R X₁ X₂
  have hvs_len : vs.length = vertFinset.card := by
    simp [vs, Finset.length_toList]
  have hvs_ne : vs ≠ [] := by
    intro hemp
    have h0 : vertFinset.card = 0 := by rw [← hvs_len, hemp]; rfl
    obtain ⟨v₀, hv₀⟩ := hR.vertices_nonempty
    have hmem : v₀ ∈ vertFinset := (Set.Finite.mem_toFinset _).mpr hv₀
    exact absurd (Finset.card_eq_zero.mp h0 ▸ hmem) (Finset.notMem_empty v₀)
  have hcard_pos : 1 ≤ hfin.toFinset.card := by
    obtain ⟨t, ht⟩ := hR.nonempty
    exact Finset.one_le_card.mpr ⟨t, (Set.Finite.mem_toFinset _).mpr ht⟩
  have hvert_le : vs.length ≤ 3 * hfin.toFinset.card := by
    rw [hvs_len]; exact card_vertices_le_three_mul_triangles hfin
  have hsetup_le : vs.length ≤ 3 * hfin.toFinset.card ^ 2 := by nlinarith
  have hbf_time : (bellmanFordTimed adj vs s).time ≤ 117 * hfin.toFinset.card ^ 2 := by
    rw [bellmanFordTimed_time adj vs s hvs_ne]
    have hpass := passCost_le_of_deg_le adj vs 12 (fun u _ => dcAdjList_length_le R X₁ X₂ u)
    calc vs.length * passCost adj vs
        ≤ vs.length * (13 * vs.length) := Nat.mul_le_mul_left _ hpass
      _ = 13 * (vs.length * vs.length) := by ring
      _ ≤ 13 * ((3 * hfin.toFinset.card) * (3 * hfin.toFinset.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hvert_le hvert_le)
      _ = 117 * hfin.toFinset.card ^ 2 := by ring
  unfold solveTilingBellmanFord
  dsimp only
  simp only [TimeM.time_bind, TimeM.time_tick]
  change vs.length + ((bellmanFordTimed adj vs s).time + _) ≤ _
  cases hres : (bellmanFordTimed adj vs s).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    omega
  | some d =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> simp only [TimeM.time_pure, add_zero]
    · have hlin : 3 * hfin.toFinset.card ≤ 3 * hfin.toFinset.card ^ 2 := by nlinarith
      omega
    · have hlin : 3 * hfin.toFinset.card ≤ 3 * hfin.toFinset.card ^ 2 := by nlinarith
      omega

/-! ### Exact Distance Formula in `G⁺` (`main.tex:1185-1188, 1198-1200`) -/

/-- Exact shortest-path distance from `u` to `v` in the positive graph `G⁺` on `△⁰`:
`(v.a - u.a) + (v.b - u.b) - 3 * min (v.a - u.a) (min (v.b - u.b) 0)`. -/
@[expose] def posGridDist (u v : TriVertex) : ℤ :=
  (v.a - u.a) + (v.b - u.b) - 3 * min (v.a - u.a) (min (v.b - u.b) 0)

/-- **Closed-form distance formula in `G⁺` (`main.tex:1185-1188, 1198-1200`)**:
for any two cubes `c₁ = (x, y, z)` and `c₂ = (x', y', z')`,
`posGridDist c₁.proj c₂.proj =
  (x' - x) + (y' - y) + (z' - z) - 3 * min {x' - x, y' - y, z' - z}`. -/
theorem posGridDist_proj_eq (c₁ c₂ : Cube) :
    posGridDist c₁.proj c₂.proj =
      (c₂.x - c₁.x) + (c₂.y - c₁.y) + (c₂.z - c₁.z) -
        3 * min (c₂.x - c₁.x) (min (c₂.y - c₁.y) (c₂.z - c₁.z)) := by
  simp only [posGridDist, Cube.proj_a, Cube.proj_b]
  omega

theorem posGridDist_nonneg (u v : TriVertex) : 0 ≤ posGridDist u v := by
  simp only [posGridDist]; omega

@[simp] theorem posGridDist_self (u : TriVertex) : posGridDist u u = 0 := by
  simp [posGridDist]

theorem posGridDist_step_le (u : TriVertex) (d : Dir) : posGridDist u (u.step d) = 1 := by
  cases d <;> simp [posGridDist]

theorem posGridDist_triangle (u v w : TriVertex) :
    posGridDist u w ≤ posGridDist u v + posGridDist v w := by
  simp only [posGridDist]; omega

theorem posGridDist_modEq (u v : TriVertex) :
    posGridDist u v ≡ v.baseHeight - u.baseHeight [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨min (v.a - u.a) (min (v.b - u.b) 0), ?_⟩
  simp only [posGridDist, TriVertex.baseHeight_eq_add]
  omega

/-- A directed walk using only positive edges (weight `+1`) of `G⁺` on `△`. -/
inductive PosWalk : TriVertex → TriVertex → Type
  | nil (u : TriVertex) : PosWalk u u
  | cons {u w : TriVertex} (d : Dir) (p : PosWalk (u.step d) w) : PosWalk u w

namespace PosWalk

/-- Length (= total weight) of a positive walk in `G⁺`. -/
@[expose] def length {u v : TriVertex} : PosWalk u v → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

/-- Concatenation of two positive walks. -/
@[expose] def append {u v w : TriVertex} : PosWalk u v → PosWalk v w → PosWalk u w
  | .nil _, q => q
  | .cons d p, q => .cons d (p.append q)

@[simp] theorem length_append {u v w : TriVertex} (p : PosWalk u v) (q : PosWalk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append, length]
  | cons d p ih => simp only [append, length, ih]; omega

/-- Lift a `PosWalk` into `DCWalk fullTriGrid X₁ X₂` with weight equal to its length. -/
theorem toDCWalk {X₁ X₂ : Set PosEdge} {u v : TriVertex}
    (p : PosWalk u v) : ∃ q : DCWalk fullTriGrid X₁ X₂ u v, q.weight = (p.length : ℤ) := by
  induction p with
  | nil u => exact ⟨.nil u, by simp [length]⟩
  | @cons u w d p ih =>
    obtain ⟨q, hq⟩ := ih
    have he : dcEdge fullTriGrid X₁ X₂ u (u.step d) 1 :=
      Or.inl ⟨⟨u, d⟩, Or.inl (show _ ∈ fullTriGrid.triangles from Set.mem_univ _), rfl, rfl, rfl⟩
    refine ⟨.cons he q, ?_⟩
    rw [DCWalk.weight_cons, hq]
    simp only [length, Nat.cast_add, Nat.cast_one]
    omega

end PosWalk

/-- Repeat `k` positive steps in direction `d` starting from `u`. -/
private theorem posWalkRepeat (d : Dir) : (k : ℕ) → (u : TriVertex) →
    ∃ v : TriVertex,
      (d = .e1 → v = ⟨u.a + k, u.b⟩) ∧
      (d = .e2 → v = ⟨u.a, u.b + k⟩) ∧
      (d = .e3 → v = ⟨u.a - k, u.b - k⟩) ∧
      ∃ p : PosWalk u v, p.length = k
  | 0, u =>
    ⟨u, fun _ => by ext <;> simp, fun _ => by ext <;> simp, fun _ => by ext <;> simp, ⟨.nil u, rfl⟩⟩
  | k + 1, u => by
    obtain ⟨v, h1, h2, h3, ⟨p, hp⟩⟩ := posWalkRepeat d k (u.step d)
    exact ⟨v,
      fun hd => by subst hd; rw [h1 rfl]; ext <;> simp; omega,
      fun hd => by subst hd; rw [h2 rfl]; ext <;> simp; omega,
      fun hd => by subst hd; rw [h3 rfl]; ext <;> simp <;> omega,
      ⟨.cons d p, by simp [PosWalk.length, hp]⟩⟩

/-- **Shortest-path optimality of `posGridDist` in `G⁺`**:
1. every positive walk from `u` to `v` has length at least `posGridDist u v`;
2. there exists a positive walk from `u` to `v` whose length equals `posGridDist u v`. -/
theorem posGridDist_le_posWalk_length {u v : TriVertex} (p : PosWalk u v) :
    posGridDist u v ≤ p.length := by
  induction p with
  | nil u => simp [PosWalk.length]
  | @cons u w d p ih =>
    have htri := posGridDist_triangle u (u.step d) w
    rw [posGridDist_step_le u d] at htri
    simp only [PosWalk.length, Nat.cast_add, Nat.cast_one]
    omega

theorem exists_posWalk_eq_posGridDist (u v : TriVertex) :
    ∃ p : PosWalk u v, (p.length : ℤ) = posGridDist u v := by
  set da := v.a - u.a
  set db := v.b - u.b
  by_cases h0 : 0 ≤ da ∧ 0 ≤ db
  · let k1 := da.toNat
    let k2 := db.toNat
    obtain ⟨w, hw1, _, _, ⟨p1, hp1⟩⟩ := posWalkRepeat .e1 k1 u
    obtain ⟨z, _, hz2, _, ⟨p2, hp2⟩⟩ := posWalkRepeat .e2 k2 w
    have hz : z = v := by
      rw [hz2 rfl, hw1 rfl]
      ext <;> simp [k1, k2, da, db] <;> omega
    subst hz
    refine ⟨p1.append p2, ?_⟩
    simp only [PosWalk.length_append, hp1, hp2, posGridDist, k1, k2]
    omega
  · by_cases h1 : da ≤ db
    · have hda_le : da ≤ 0 := by omega
      let k3 := (-da).toNat
      let k2 := (db - da).toNat
      obtain ⟨w, _, _, hw3, ⟨p1, hp1⟩⟩ := posWalkRepeat .e3 k3 u
      obtain ⟨z, _, hz2, _, ⟨p2, hp2⟩⟩ := posWalkRepeat .e2 k2 w
      have hz : z = v := by
        rw [hz2 rfl, hw3 rfl]
        ext <;> simp [k3, k2, da, db] <;> omega
      subst hz
      refine ⟨p1.append p2, ?_⟩
      simp only [PosWalk.length_append, hp1, hp2, posGridDist, k3, k2]
      omega
    · have hdb_le : db ≤ 0 := by omega
      let k3 := (-db).toNat
      let k1 := (da - db).toNat
      obtain ⟨w, _, _, hw3, ⟨p1, hp1⟩⟩ := posWalkRepeat .e3 k3 u
      obtain ⟨z, hz1, _, _, ⟨p2, hp2⟩⟩ := posWalkRepeat .e1 k1 w
      have hz : z = v := by
        rw [hz1 rfl, hw3 rfl]
        ext <;> simp [k3, k1, da, db] <;> omega
      subst hz
      refine ⟨p1.append p2, ?_⟩
      simp only [PosWalk.length_append, hp1, hp2, posGridDist, k3, k1]
      omega

/-- Any DC solution on `fullTriGrid` automatically satisfies `h v - h u ≤ posGridDist u v`. -/
theorem IsDCSolution.le_posGridDist {X₁ X₂ : Set PosEdge} {h : TriVertex → ℤ}
    (hh : IsDCSolution fullTriGrid X₁ X₂ h) (u v : TriVertex) :
    h v - h u ≤ posGridDist u v := by
  obtain ⟨p, hp⟩ := exists_posWalk_eq_posGridDist u v
  obtain ⟨q, hq⟩ := p.toDCWalk (X₁ := X₁) (X₂ := X₂)
  have hle := hh.walk_le q
  omega

/-! ### Finite Contracted Graph `G⁺⁻`, Claim `cl`, and Corollary `col` -/

/-- The finite vertex set `V⁻` of the negative graph `G⁻` (`main.tex:1137-1141`): all endpoints
of edges in `X₁ ∪ X₂` together with all lateral vertices of edges in `X₂`. -/
@[expose] def negGraphVerts (X₁ X₂ : Finset PosEdge) : Finset TriVertex :=
  (X₁ ∪ X₂).biUnion (fun e => {e.src, e.tgt}) ∪
    X₂.biUnion (fun e => {e.leftVertex, e.rightVertex})

theorem card_negGraphVerts_le (X₁ X₂ : Finset PosEdge) :
    (negGraphVerts X₁ X₂).card ≤ 4 * (X₁ ∪ X₂).card := by
  have h1 : ((X₁ ∪ X₂).biUnion (fun e => ({e.src, e.tgt} : Finset TriVertex))).card ≤
      2 * (X₁ ∪ X₂).card := by
    calc ((X₁ ∪ X₂).biUnion (fun e => ({e.src, e.tgt} : Finset TriVertex))).card
        ≤ ∑ e ∈ X₁ ∪ X₂, ({e.src, e.tgt} : Finset TriVertex).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ X₁ ∪ X₂, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * (X₁ ∪ X₂).card := by simp [Nat.mul_comm]
  have h2 : (X₂.biUnion (fun e => ({e.leftVertex, e.rightVertex} : Finset TriVertex))).card ≤
      2 * (X₁ ∪ X₂).card := by
    calc (X₂.biUnion (fun e => ({e.leftVertex, e.rightVertex} : Finset TriVertex))).card
        ≤ ∑ e ∈ X₂, ({e.leftVertex, e.rightVertex} : Finset TriVertex).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ X₂, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * X₂.card := by simp [Nat.mul_comm]
      _ ≤ 2 * (X₁ ∪ X₂).card :=
          Nat.mul_le_mul_left 2 (Finset.card_le_card Finset.subset_union_right)
  exact le_trans (Finset.card_union_le _ _) (by omega)

/-- Weighted directed edges of the finite contracted graph `G⁺⁻` (`main.tex:1144-1148`). -/
@[expose] def contractedEdge (X₁ X₂ : Finset PosEdge) (u v : TriVertex) (w : ℤ) : Prop :=
  (u ∈ negGraphVerts X₁ X₂ ∧ v ∈ negGraphVerts X₁ X₂ ∧ w = posGridDist u v) ∨
  (∃ e ∈ X₁ ∪ X₂, u = e.tgt ∧ v = e.src ∧ w = -1) ∨
  (∃ e ∈ X₂,
    ((u = e.leftVertex ∧ v = e.rightVertex) ∨ (u = e.rightVertex ∧ v = e.leftVertex)) ∧ w = 0)

/-- Feasibility of the difference-constraint system induced by `G⁺⁻`. -/
@[expose] def IsContractedDCSolution (X₁ X₂ : Finset PosEdge) (h : TriVertex → ℤ) : Prop :=
  ∀ u v w, contractedEdge X₁ X₂ u v w → h v - h u ≤ w

/-- **Claim `cl` (`main.tex:1149-1153`)**: The infinite difference-constraint system induced by
`DC(△², X₁, X₂)` is feasible if and only if the finite system induced by `G⁺⁻` is feasible. -/
theorem infinite_dc_feasible_iff_contracted (X₁ X₂ : Finset PosEdge) :
    Nonempty {h : TriVertex →
      ℤ // IsDCSolution fullTriGrid (X₁ : Set PosEdge) (X₂ : Set PosEdge) h} ↔
    Nonempty {h : TriVertex → ℤ // IsContractedDCSolution X₁ X₂ h} := by
  constructor
  · rintro ⟨⟨h, hh⟩⟩
    refine ⟨⟨h, fun u v w he => ?_⟩⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨e, heU, rfl, rfl, rfl⟩ | ⟨e, he2, hlr, rfl⟩
    · exact hh.le_posGridDist u v
    · have heX : e ∈ fullTriGrid.boundaryEdges ∪ (X₁ : Set PosEdge) ∪ (X₂ : Set PosEdge) := by
        rcases Finset.mem_union.mp heU with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      exact hh e.tgt e.src (-1)
        (Or.inr (Or.inl ⟨e, heX, Or.inl (Set.mem_univ _), rfl, rfl, rfl⟩))
    · exact hh u v 0
        (Or.inr (Or.inr ⟨e, he2, ⟨Set.mem_univ _, Set.mem_univ _⟩, hlr, rfl⟩))
  · rintro ⟨⟨h0, hh0⟩⟩
    by_cases hne : (negGraphVerts X₁ X₂).Nonempty
    · -- Extend `h0` from `V⁻` to all of `△⁰` via `h(x) = min_{u ∈ V⁻} (h0 u + posGridDist u x)`.
      let h : TriVertex → ℤ := fun x =>
        (negGraphVerts X₁ X₂).inf' hne fun u => h0 u + posGridDist u x
      have hh_eq : ∀ v ∈ negGraphVerts X₁ X₂, h v = h0 v := by
        intro v hv
        apply le_antisymm
        · have hle := Finset.inf'_le (f := fun u => h0 u + posGridDist u v) hv
          simpa using hle
        · refine Finset.le_inf' hne _ fun u hu => ?_
          have hc := hh0 u v (posGridDist u v) (Or.inl ⟨hu, hv, rfl⟩)
          omega
      refine ⟨⟨h, fun u v w he => ?_⟩⟩
      rcases he with ⟨e, _, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨e, he2, _, hlr, rfl⟩
      · -- Positive edge `e.src → e.tgt`: pick minimizer `a ∈ V⁻` attaining `h e.src`
        obtain ⟨a, ha, hmin⟩ :=
          Finset.exists_mem_eq_inf' hne (fun u => h0 u + posGridDist u e.src)
        have hle_tgt : h e.tgt ≤ h0 a + posGridDist a e.tgt :=
          Finset.inf'_le (f := fun u => h0 u + posGridDist u e.tgt) ha
        have htri := posGridDist_triangle a e.src e.tgt
        have hstep : posGridDist e.src e.tgt = 1 := posGridDist_step_le e.src e.dir
        have hsrc : h e.src = h0 a + posGridDist a e.src := hmin
        omega
      · -- Negative edge in `∂△ ∪ X₁ ∪ X₂`; note `∂△ = ∅`
        have heU : e ∈ X₁ ∪ X₂ := by
          rcases heX with (hb | h1) | h2
          · exfalso
            have : e ∈ fullTriGrid.intEdges := ⟨Set.mem_univ _, Set.mem_univ _⟩
            exact hb.2 this
          · exact Finset.mem_union_left X₂ h1
          · exact Finset.mem_union_right X₁ h2
        have hsrc_mem : e.src ∈ negGraphVerts X₁ X₂ :=
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heU, by simp⟩)
        have htgt_mem : e.tgt ∈ negGraphVerts X₁ X₂ :=
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heU, by simp⟩)
        rw [hh_eq _ hsrc_mem, hh_eq _ htgt_mem]
        exact hh0 e.tgt e.src (-1) (Or.inr (Or.inl ⟨e, heU, rfl, rfl, rfl⟩))
      · -- Lateral edge of `e ∈ X₂`
        have he2' : e ∈ X₂ := he2
        have hl_mem : e.leftVertex ∈ negGraphVerts X₁ X₂ :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he2', by simp⟩)
        have hr_mem : e.rightVertex ∈ negGraphVerts X₁ X₂ :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he2', by simp⟩)
        rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hh_eq _ hl_mem, hh_eq _ hr_mem]
          exact hh0 e.leftVertex e.rightVertex 0
            (Or.inr (Or.inr ⟨e, he2', Or.inl ⟨rfl, rfl⟩, rfl⟩))
        · rw [hh_eq _ hl_mem, hh_eq _ hr_mem]
          exact hh0 e.rightVertex e.leftVertex 0
            (Or.inr (Or.inr ⟨e, he2', Or.inr ⟨rfl, rfl⟩, rfl⟩))
    · -- `X₁ = X₂ = ∅`: constant `h = 0` solves `DC(△, ∅, ∅)`
      have hemp : X₁ ∪ X₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact hne ⟨e.src, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩
      refine ⟨⟨fun _ => 0, fun u v w he => ?_⟩⟩
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨e, heX, _, _, _, rfl⟩ | ⟨e, he2, _, _, _⟩
      · dsimp only; omega
      · exfalso
        rcases heX with (hb | h1) | h2
        · exact hb.2 ⟨Set.mem_univ _, Set.mem_univ _⟩
        · exact Finset.notMem_empty e (hemp ▸ Finset.mem_union_left X₂ h1)
        · exact Finset.notMem_empty e (hemp ▸ Finset.mem_union_right X₁ h2)
      · exact False.elim (Finset.notMem_empty e (hemp ▸ Finset.mem_union_right X₁ he2))

/-- Vertex subtype of `G⁺⁻`. -/
abbrev NegVert (X₁ X₂ : Finset PosEdge) : Type := {v : TriVertex // v ∈ negGraphVerts X₁ X₂}

/-- Adjacency list of the finite contracted graph `G⁺⁻` (`main.tex:1144-1148`), with out-degree
bounded by `|V⁻| + 9`. -/
def contractedAdjList (X₁ X₂ : Finset PosEdge) (vs : List (NegVert X₁ X₂))
    (u : NegVert X₁ X₂) : List (NegVert X₁ X₂ × ℤ) :=
  let dirs : List Dir := [.e1, .e2, .e3]
  let posEdges : List (NegVert X₁ X₂ × ℤ) :=
    vs.map fun v => (v, posGridDist u.1 v.1)
  let negEdges : List (NegVert X₁ X₂ × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.stepBack d, d⟩
      if he : e ∈ X₁ ∪ X₂ then
        some (⟨e.src, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩, -1)
      else none
  let latLR : List (NegVert X₁ X₂ × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.step d.prev, d⟩
      if he : e ∈ X₂ then
        some (⟨e.rightVertex, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩,
          0)
      else none
  let latRL : List (NegVert X₁ X₂ × ℤ) :=
    dirs.filterMap fun d =>
      let e : PosEdge := ⟨u.1.step d.next, d⟩
      if he : e ∈ X₂ then
        some (⟨e.leftVertex, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩,
          0)
      else none
  posEdges ++ negEdges ++ latLR ++ latRL

theorem contractedAdjList_length_le (X₁ X₂ : Finset PosEdge) (vs : List (NegVert X₁ X₂))
    (u : NegVert X₁ X₂) :
    (contractedAdjList X₁ X₂ vs u).length ≤ vs.length + 9 := by
  unfold contractedAdjList
  simp only [List.length_append, List.length_map]
  calc _ ≤ vs.length + ([.e1, .e2, .e3] : List Dir).length +
        ([.e1, .e2, .e3] : List Dir).length + ([.e1, .e2, .e3] : List Dir).length :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          le_rfl (List.length_filterMap_le _ _))
          (List.length_filterMap_le _ _)) (List.length_filterMap_le _ _)
    _ = vs.length + 9 := by simp

theorem mem_contractedAdjList_iff {X₁ X₂ : Finset PosEdge} {vs : List (NegVert X₁ X₂)}
    (hvs : ∀ v : NegVert X₁ X₂, v ∈ vs) {u v : NegVert X₁ X₂} {w : ℤ} :
    (v, w) ∈ contractedAdjList X₁ X₂ vs u ↔ contractedEdge X₁ X₂ u.1 v.1 w := by
  have hdirs : ∀ d : Dir, d ∈ ([.e1, .e2, .e3] : List Dir) := by
    intro d; cases d <;> simp
  unfold contractedAdjList
  simp only [List.mem_append, List.mem_map, List.mem_filterMap, hdirs, true_and]
  constructor
  · rintro (((⟨v', _, hpair⟩ | ⟨d, hd⟩) | ⟨d, hd⟩) | ⟨d, hd⟩)
    · injection hpair with hv hw
      subst hv; subst hw
      exact Or.inl ⟨u.2, v'.2, rfl⟩
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk (u.1.stepBack d) d).src :=
          (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = -1 := (congrArg Prod.snd hpair).symm
        exact Or.inr (Or.inl ⟨⟨u.1.stepBack d, d⟩, he, by simp [PosEdge.tgt_eq_step], hv, hw⟩)
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk (u.1.step d.prev) d).rightVertex :=
          (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = 0 := (congrArg Prod.snd hpair).symm
        exact Or.inr (Or.inr ⟨⟨u.1.step d.prev, d⟩, he,
          Or.inl ⟨by simp [PosEdge.leftVertex_eq_stepBack], hv⟩, hw⟩)
    · split_ifs at hd with he
      · injection hd with hpair
        have hv : v.1 = (PosEdge.mk (u.1.step d.next) d).leftVertex :=
          (congrArg (fun p => p.1.1) hpair).symm
        have hw : w = 0 := (congrArg Prod.snd hpair).symm
        exact Or.inr (Or.inr ⟨⟨u.1.step d.next, d⟩, he,
          Or.inr ⟨by simp [PosEdge.rightVertex_eq_stepBack], hv⟩, hw⟩)
  · rintro (⟨_, _, rfl⟩ | ⟨e, he, hu, hv, rfl⟩ | ⟨e, he, (⟨hu, hv⟩ | ⟨hu, hv⟩), rfl⟩)
    · left; left; left
      exact ⟨v, hvs v, rfl⟩
    · left; left; right
      refine ⟨e.dir, ?_⟩
      have hsrc : u.1.stepBack e.dir = e.src := by
        rw [hu, PosEdge.tgt_eq_step, TriVertex.stepBack_step]
      have he' : PosEdge.mk (u.1.stepBack e.dir) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; exact hsrc.trans hv.symm
        · rfl
      · exact absurd (he' ▸ he) h'
    · left; right
      refine ⟨e.dir, ?_⟩
      have hsrc : u.1.step e.dir.prev = e.src := by
        rw [hu, PosEdge.leftVertex_eq_stepBack, TriVertex.step_stepBack]
      have he' : PosEdge.mk (u.1.step e.dir.prev) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; simpa [he'] using hv.symm
        · rfl
      · exact absurd (he' ▸ he) h'
    · right
      refine ⟨e.dir, ?_⟩
      have hsrc : u.1.step e.dir.next = e.src := by
        rw [hu, PosEdge.rightVertex_eq_stepBack, TriVertex.step_stepBack]
      have he' : PosEdge.mk (u.1.step e.dir.next) e.dir = e := PosEdge.ext hsrc rfl
      split_ifs with h'
      · congr 1; apply Prod.ext
        · apply Subtype.ext; simpa [he'] using hv.symm
        · rfl
      · exact absurd (he' ▸ he) h'

/-- Timed decision procedure for tiling the entire infinite triangular grid `Tiling(△, X₁, X₂)`
(`Corollary col`, `main.tex:468-474, 1192-1207`): constructs `G⁺⁻` on `negGraphVerts X₁ X₂`
and runs `bellmanFordTimed`. -/
noncomputable def decideInfiniteTiling (X₁ X₂ : Finset PosEdge) : TimeM ℕ Bool :=
  let vs : List (NegVert X₁ X₂) :=
    (negGraphVerts X₁ X₂).attach.toList
  match vs with
  | [] => TimeM.tick 1 >>= fun _ => pure true
  | s :: rest =>
    let allVs := s :: rest
    TimeM.tick allVs.length >>= fun _ =>
      bellmanFordTimed (contractedAdjList X₁ X₂ allVs) allVs s >>= fun res =>
        pure res.isSome

/-- **Corollary `col` (Correctness, `main.tex:468-474`)**: for any finite edge constraint sets
`X₁, X₂`, `decideInfiniteTiling X₁ X₂` returns `true` if and only if the infinite tiling instance
`Tiling(△, X₁, X₂)` admits a solution. -/
theorem decideInfiniteTiling_correct (X₁ X₂ : Finset PosEdge) :
    (decideInfiniteTiling X₁ X₂).ret = true ↔
      Nonempty (TilingSolution fullTriGrid (X₁ : Set PosEdge) (X₂ : Set PosEdge)) := by
  have hX₁ : (X₁ : Set PosEdge) ⊆ fullTriGrid.edges := fun _ _ => Or.inl (Set.mem_univ _)
  have hX₂ : (X₂ : Set PosEdge) ⊆ fullTriGrid.intEdges :=
    fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  rw [nonempty_tiling_iff_nonempty_dc fullTriGrid_isSimplyConnected hX₁ hX₂,
    infinite_dc_feasible_iff_contracted X₁ X₂]
  unfold decideInfiniteTiling
  set vs : List (NegVert X₁ X₂) := (negGraphVerts X₁ X₂).attach.toList with hvs_def
  have hvs : ∀ v : NegVert X₁ X₂, v ∈ vs := by
    intro v; rw [hvs_def, Finset.mem_toList]; exact Finset.mem_attach _ v
  cases hlist : vs with
  | nil =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, true_iff]
    refine ⟨⟨fun _ => 0, fun u v w he => ?_⟩⟩
    have hnone : ∀ x : TriVertex, x ∉ negGraphVerts X₁ X₂ := by
      intro x hx
      have := hvs ⟨x, hx⟩
      rw [hlist] at this
      exact List.not_mem_nil this
    rcases he with ⟨hu, _, _⟩ | ⟨e, he, _, _, _⟩ | ⟨e, he, _, _⟩
    · exact absurd hu (hnone u)
    · exact absurd (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩))
        (hnone e.src)
    · exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩))
        (hnone e.leftVertex)
  | cons s rest =>
    dsimp only
    set allVs := s :: rest
    have hallVs : ∀ v : NegVert X₁ X₂, v ∈ allVs := fun v => hlist ▸ hvs v
    let adj := contractedAdjList X₁ X₂ allVs
    simp only [TimeM.ret_bind, TimeM.ret_pure, bellmanFordTimed_ret]
    cases hbf : bellmanFord adj allVs s with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨⟨h, hh⟩⟩
      obtain ⟨v, -, c, hc⟩ := (bellmanFord_eq_none_iff hallVs).mp hbf
      -- Any contracted DC solution `h` makes every cycle weight nonnegative
      have hwalk_le : ∀ {a b : NegVert X₁ X₂} (p : Walk adj a b),
          h b.1 - h a.1 ≤ walkWeight p := by
        intro a b p
        induction p using Walk.induction with
        | nil => simp
        | @snoc x y w p hw ih =>
          have he := (mem_contractedAdjList_iff hallVs).mp hw
          have hxy := hh x.1 y.1 w he
          rw [walkWeight_snoc]
          omega
      have hcycle := hwalk_le c
      omega
    | some d =>
      simp only [Option.isSome_some, true_iff]
      have hfin_val : ∀ v : NegVert X₁ X₂, ∃ a : ℤ, d v = (a : WithTop ℤ) := by
        intro v
        have hsd := isShortestDist_of_bellmanFord_eq_some hallVs hbf v
        have hedge : (v, posGridDist s.1 v.1) ∈ adj s :=
          (mem_contractedAdjList_iff hallVs).mpr (Or.inl ⟨s.2, v.2, rfl⟩)
        let p0 : Walk adj s v := Walk.snoc Quiver.Path.nil hedge
        have hle := hsd.2 (Or.inr ⟨p0, rfl⟩)
        have hne_top : d v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne_top
        exact ⟨a, ha.symm⟩
      let h : TriVertex → ℤ := fun x =>
        if hx : x ∈ negGraphVerts X₁ X₂ then (d ⟨x, hx⟩).untopD 0 else 0
      refine ⟨⟨h, fun u v w he => ?_⟩⟩
      have hu : u ∈ negGraphVerts X₁ X₂ := by
        rcases he with ⟨hu, _, _⟩ | ⟨e, heU, rfl, _, _⟩ | ⟨e, he2, (⟨rfl, _⟩ | ⟨rfl, _⟩), _⟩
        · exact hu
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heU, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he2, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he2, by simp⟩)
      have hv : v ∈ negGraphVerts X₁ X₂ := by
        rcases he with ⟨_, hv, _⟩ | ⟨e, heU, _, rfl, _⟩ | ⟨e, he2, (⟨_, rfl⟩ | ⟨_, rfl⟩), _⟩
        · exact hv
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heU, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he2, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he2, by simp⟩)
      obtain ⟨au, hau⟩ := hfin_val ⟨u, hu⟩
      obtain ⟨av, hav⟩ := hfin_val ⟨v, hv⟩
      have hsd_u := isShortestDist_of_bellmanFord_eq_some hallVs hbf ⟨u, hu⟩
      have hsd_v := isShortestDist_of_bellmanFord_eq_some hallVs hbf ⟨v, hv⟩
      rcases hsd_u.1 with htop | ⟨pu, hpu⟩
      · exact absurd (hau.symm.trans htop) WithTop.coe_ne_top
      · have hadj : (⟨v, hv⟩, w) ∈ adj ⟨u, hu⟩ := (mem_contractedAdjList_iff hallVs).mpr he
        have hle := hsd_v.2 (Or.inr ⟨pu.snoc hadj, rfl⟩)
        dsimp only at hpu hle
        have hpu' : walkWeight pu = au := WithTop.coe_inj.mp (hpu.trans hau)
        rw [hav, walkWeight_snoc, hpu', WithTop.coe_le_coe] at hle
        have hhu : h u = au := by simp [h, hu, hau]
        have hhv : h v = av := by simp [h, hv, hav]
        omega

/-- **Corollary `col` (Time Complexity `O(|X₁ ∪ X₂|³)`, `main.tex:468-474, 1203-1207`)**:
when `X₁ ∪ X₂` is nonempty, `decideInfiniteTiling X₁ X₂` runs in at most
`228 * (X₁ ∪ X₂).card ^ 3` steps (and in `1` step when `X₁ ∪ X₂ = ∅`). -/
theorem decideInfiniteTiling_time_bound (X₁ X₂ : Finset PosEdge) :
    (decideInfiniteTiling X₁ X₂).time ≤ 228 * (X₁ ∪ X₂).card ^ 3 + 1 := by
  unfold decideInfiniteTiling
  set vs : List (NegVert X₁ X₂) := (negGraphVerts X₁ X₂).attach.toList with hvs_def
  have hlen : vs.length = (negGraphVerts X₁ X₂).card := by
    rw [hvs_def, Finset.length_toList, Finset.card_attach]
  cases hlist : vs with
  | nil => simp
  | cons s rest =>
    dsimp only
    set allVs := s :: rest
    have hne : allVs ≠ [] := List.cons_ne_nil s rest
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [bellmanFordTimed_time _ allVs s hne]
    have hpass := passCost_le_of_deg_le (contractedAdjList X₁ X₂ allVs) allVs (allVs.length + 9)
      (fun u _ => contractedAdjList_length_le X₁ X₂ allVs u)
    have hlen' : allVs.length = (negGraphVerts X₁ X₂).card := by
      rw [← hlen, hlist]
    have hcard_le : allVs.length ≤ 4 * (X₁ ∪ X₂).card := by
      rw [hlen']; exact card_negGraphVerts_le X₁ X₂
    have hcard_pos : 1 ≤ (X₁ ∪ X₂).card := by
      have : 1 ≤ allVs.length := by simp [allVs]
      omega
    have hsetup_le : allVs.length ≤ 4 * (X₁ ∪ X₂).card ^ 3 := by
      have hp : (X₁ ∪ X₂).card ≤ (X₁ ∪ X₂).card ^ 3 := Nat.le_self_pow (by decide) _
      omega
    have hbound : allVs.length * passCost (contractedAdjList X₁ X₂ allVs) allVs ≤
        224 * (X₁ ∪ X₂).card ^ 3 := by
      calc allVs.length * passCost (contractedAdjList X₁ X₂ allVs) allVs
          ≤ allVs.length * ((1 + (allVs.length + 9)) * allVs.length) :=
            Nat.mul_le_mul_left _ hpass
        _ = allVs.length ^ 2 * (allVs.length + 10) := by ring
        _ ≤ (4 * (X₁ ∪ X₂).card) ^ 2 * (4 * (X₁ ∪ X₂).card + 10 * (X₁ ∪ X₂).card) := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_left hcard_le 2) ?_
            omega
        _ = 224 * (X₁ ∪ X₂).card ^ 3 := by ring
    omega

theorem decideInfiniteTiling_time_bound_of_nonempty {X₁ X₂ : Finset PosEdge}
    (hne : (X₁ ∪ X₂).Nonempty) :
    (decideInfiniteTiling X₁ X₂).time ≤ 228 * (X₁ ∪ X₂).card ^ 3 := by
  unfold decideInfiniteTiling
  set vs : List (NegVert X₁ X₂) := (negGraphVerts X₁ X₂).attach.toList with hvs_def
  have hlen : vs.length = (negGraphVerts X₁ X₂).card := by
    rw [hvs_def, Finset.length_toList, Finset.card_attach]
  have hvs_ne : vs ≠ [] := by
    intro hemp
    obtain ⟨e, he⟩ := hne
    have hmem : e.src ∈ negGraphVerts X₁ X₂ :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
    have h0 : (negGraphVerts X₁ X₂).card = 0 := by rw [← hlen, hemp]; rfl
    exact absurd (Finset.card_eq_zero.mp h0 ▸ hmem) (Finset.notMem_empty _)
  cases hlist : vs with
  | nil => exact absurd hlist hvs_ne
  | cons s rest =>
    dsimp only
    set allVs := s :: rest
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [bellmanFordTimed_time _ allVs s (List.cons_ne_nil s rest)]
    have hpass := passCost_le_of_deg_le (contractedAdjList X₁ X₂ allVs) allVs (allVs.length + 9)
      (fun u _ => contractedAdjList_length_le X₁ X₂ allVs u)
    have hlen' : allVs.length = (negGraphVerts X₁ X₂).card := by rw [← hlen, hlist]
    have hcard_le : allVs.length ≤ 4 * (X₁ ∪ X₂).card := by
      rw [hlen']; exact card_negGraphVerts_le X₁ X₂
    have hcard_pos : 1 ≤ (X₁ ∪ X₂).card := Finset.one_le_card.mpr hne
    have hsetup_le : allVs.length ≤ 4 * (X₁ ∪ X₂).card ^ 3 := by
      have hp : (X₁ ∪ X₂).card ≤ (X₁ ∪ X₂).card ^ 3 := Nat.le_self_pow (by decide) _
      omega
    have hbf : allVs.length * passCost (contractedAdjList X₁ X₂ allVs) allVs ≤
        224 * (X₁ ∪ X₂).card ^ 3 := by
      calc allVs.length * passCost (contractedAdjList X₁ X₂ allVs) allVs
          ≤ allVs.length * ((1 + (allVs.length + 9)) * allVs.length) :=
            Nat.mul_le_mul_left _ hpass
        _ = allVs.length ^ 2 * (allVs.length + 10) := by ring
        _ ≤ (4 * (X₁ ∪ X₂).card) ^ 2 * (4 * (X₁ ∪ X₂).card + 10 * (X₁ ∪ X₂).card) := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_left hcard_le 2) ?_
            omega
        _ = 224 * (X₁ ∪ X₂).card ^ 3 := by ring
    omega

end Papers.arxiv_2603_02476
