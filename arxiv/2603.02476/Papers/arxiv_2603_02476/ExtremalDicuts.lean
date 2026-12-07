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

public import Papers.arxiv_2603_02476.BoundaryHeights
import CslibFrontier.Algorithms.Lean.Dijkstra.Memory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Thurston's Algorithm and Computing the Extremal Dicuts (`Sections 5.2–5.3`)

This module formalizes Thurston's $O(|R| \log |R|)$ algorithm (`Section 5.2`,
`main.tex:984-1012`) and Step 1 of the Advancing Surface Algorithm (`Section 5.3`,
`main.tex:1025-1049`) for a finite simply connected region $R$:

- `dijkstraTimed`: timed wrapper around `Cslib.Algorithms.Lean.Dijkstra.Memory.run` running in
  time $O((m + 1) \log n)$ via a shifted super-source graph on `G⁺_R` and `(G⁺_R)^rev`;
- `thurstonSolve`, `thurstonSolve_isSome_iff`, and `thurstonSolve_time_bound`: Thurston's
  $O(|R| \log |R|)$ algorithm for `Tiling(R, ∅, ∅)` (`main.tex:1004-1012`);
- `computeExtremalHeights`: Step 1 of Advancing Surface, computing `(hMin, hMax)` via
  `computeBoundaryHeights` ($O(|\partial R|)$) and forward/reverse `dijkstraTimed` in time
  $O(|R| \log |R|)$ (`computeExtremalHeights_time_bound_logLinear`) and hence
  $O(|\partial R| \cdot |R|)$ (`computeExtremalHeights_time_bound`).

## Main definitions

- `Papers.arxiv_2603_02476.thurstonSolve`: timed $O(|R| \log |R|)$ solver for
  `Tiling(R, ∅, ∅)`.
- `Papers.arxiv_2603_02476.computeExtremalHeights`: timed $O(|R| \log |R|)$ computation of
  `ExtremalHeights R`.

## Main results

- `Papers.arxiv_2603_02476.thurstonSolve_isSome_iff` and
  `Papers.arxiv_2603_02476.thurstonSolve_time_bound`: Section 5.2 correctness and
  $O(|R| \log |R|)$ runtime (`main.tex:1004-1012`).
- `Papers.arxiv_2603_02476.computeExtremalHeights_isSome_iff`: exact feasibility equivalence
  with `Nonempty (TilingSolution R ∅ ∅)`.
- `Papers.arxiv_2603_02476.computeExtremalHeights_time_bound_logLinear` and
  `Papers.arxiv_2603_02476.computeExtremalHeights_time_bound`: $O(|R| \log |R|)$ and
  $O(|\partial R| \cdot |R|)$ bounds for Step 1.
-/

public section

namespace Papers.arxiv_2603_02476

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Timed Dijkstra Wrapper (`CslibFrontier`) and Super-Source Graph Reduction -/

private def vertIdxAux {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if a = x then 0 else vertIdxAux a xs + 1

private theorem vertIdxAux_lt {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    vertIdxAux a l < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [vertIdxAux, List.length_cons]
    split_ifs
    · exact Nat.zero_lt_succ _
    · have hxs : a ∈ xs := by
        simp only [List.mem_cons] at h
        exact h.resolve_left (by assumption)
      exact Nat.succ_lt_succ (ih hxs)

private theorem getElem_vertIdxAux {α : Type*} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : l[vertIdxAux a l]'(vertIdxAux_lt h) = a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [vertIdxAux]
    split_ifs with heq
    · simp [heq]
    · have hxs : a ∈ xs := by
        simp only [List.mem_cons] at h
        exact h.resolve_left heq
      exact ih hxs

/-- Timed wrapper around `Cslib.Algorithms.Lean.Dijkstra.Memory.run`: accounts for constructing the
CSR graph input (`n + m`), running heap-based Dijkstra in memory (`≤ 52 (m + 1) (⌊log₂ n⌋ + 1)`),
and decoding the output array. -/
private noncomputable def dijkstraTimed (G : Cslib.Algorithms.Dijkstra.ListInstance) :
    TimeM ℕ (Fin G.n → ℕ∞) :=
  let w : ℕ := 8 * (G.n + G.m + 2) * (G.maxWeight + 2)
  let s' := (Cslib.DataStructure.Memory.spec w).clientState
    (Cslib.DataStructure.Memory.State.init G.encode) Cslib.Algorithms.Lean.Dijkstra.Memory.run
  let cost := (Cslib.DataStructure.Memory.spec w).totalCost Cslib.DataStructure.Memory.charge
    (Cslib.DataStructure.Memory.State.init G.encode)
    ((Cslib.DataStructure.Memory.spec w).clientHistory
      (Cslib.DataStructure.Memory.State.init G.encode) Cslib.Algorithms.Lean.Dijkstra.Memory.run)
  TimeM.tick (G.n + G.m + cost) >>= fun _ =>
    pure fun v => Cslib.Algorithms.WordRAM.Dijkstra.decodeDist (s'.mem (G.outAddr v))

private theorem dijkstraTimed_ret (G : Cslib.Algorithms.Dijkstra.ListInstance) :
    (dijkstraTimed G).ret = fun v => G.dist G.source v := by
  funext v
  have hfit : Cslib.WordRAM.Fits (8 * (G.n + G.m + 2) * (G.maxWeight + 2))
      (8 * (G.n + G.m + 2) * (G.maxWeight + 2)) := Nat.lt_two_pow_self
  have hspec := Cslib.Algorithms.Lean.Dijkstra.Memory.run_spec G hfit
  simp only [dijkstraTimed, TimeM.ret_bind, TimeM.ret_pure, hspec.2.1 v,
    Cslib.Algorithms.WordRAM.Dijkstra.decodeDist_encodeDist]

private theorem dijkstraTimed_time (G : Cslib.Algorithms.Dijkstra.ListInstance) :
    (dijkstraTimed G).time ≤
      G.n + G.m + 52 * (G.m + 1) * (Nat.log 2 G.n + 1) := by
  have hfit : Cslib.WordRAM.Fits (8 * (G.n + G.m + 2) * (G.maxWeight + 2))
      (8 * (G.n + G.m + 2) * (G.maxWeight + 2)) := Nat.lt_two_pow_self
  have hspec := Cslib.Algorithms.Lean.Dijkstra.Memory.run_spec G hfit
  simp only [dijkstraTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  exact Nat.add_le_add_left hspec.2.2 _

private noncomputable def posDijkstraInst (R : Region)
    (vs : List (RegionVert R)) (hvs : ∀ v : RegionVert R, v ∈ vs)
    (bvs : List (BoundaryVert R))
    (adjList : RegionVert R → List (RegionVert R × ℤ))
    (initPot : BoundaryVert R → ℕ) : Cslib.Algorithms.Dijkstra.ListInstance where
  n := vs.length + 1
  adj := fun i =>
    if hi : i.1 < vs.length then
      (adjList vs[i.1]).map fun vw =>
        (⟨vertIdxAux vw.1 vs, by have := vertIdxAux_lt (hvs vw.1); omega⟩, 1)
    else
      bvs.map fun b =>
        let bv : RegionVert R := ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩
        (⟨vertIdxAux bv vs, by have := vertIdxAux_lt (hvs bv); omega⟩, initPot b)
  source := Fin.last vs.length

private noncomputable def vIdx {R : Region} (vs : List (RegionVert R))
    (hvs : ∀ v : RegionVert R, v ∈ vs) (v : RegionVert R) : Fin (vs.length + 1) :=
  ⟨vertIdxAux v vs, by have := vertIdxAux_lt (hvs v); omega⟩

private theorem posDijkstraInst_m_le {R : Region}
    (vs : List (RegionVert R)) (hvs : ∀ v : RegionVert R, v ∈ vs)
    (bvs : List (BoundaryVert R))
    (adjList : RegionVert R → List (RegionVert R × ℤ))
    (hdeg : ∀ v : RegionVert R, (adjList v).length ≤ 3)
    (initPot : BoundaryVert R → ℕ) :
    (posDijkstraInst R vs hvs bvs adjList initPot).m ≤ 3 * vs.length + bvs.length := by
  let G := posDijkstraInst R vs hvs bvs adjList initPot
  change ∑ i : Fin (vs.length + 1), (G.adj i).length ≤ 3 * vs.length + bvs.length
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin vs.length, (G.adj i.castSucc).length ≤ 3 := by
    intro i
    simp only [G, posDijkstraInst, Fin.val_castSucc, i.isLt, ↓reduceDIte, List.length_map]
    exact hdeg vs[i.1]
  have hsum : ∑ i : Fin vs.length, (G.adj i.castSucc).length ≤ 3 * vs.length := by
    calc ∑ i : Fin vs.length, (G.adj i.castSucc).length
        ≤ ∑ _i : Fin vs.length, 3 := Finset.sum_le_sum fun i _ => hcast i
      _ = 3 * vs.length := by simp [Nat.mul_comm]
  have hlast : (G.adj (Fin.last vs.length)).length = bvs.length := by
    simp [G, posDijkstraInst]
  omega

private theorem lightest_le_of_mem {G : Cslib.Algorithms.Dijkstra.ListInstance}
    {u v : Fin G.n} {w : ℕ} (hw : (v, w) ∈ G.adj u) :
    ∃ c ≤ w, G.lightest u v = some c := by
  let l := (G.adj u).filterMap fun e => if e.1 = v then some e.2 else none
  have hmem : w ∈ l := List.mem_filterMap.mpr ⟨(v, w), hw, by simp⟩
  have hne : l ≠ [] := List.ne_nil_of_mem hmem
  have hisSome : l.min?.isSome := by
    cases hl : l with
    | nil => exact absurd hl hne
    | cons a as => simp [List.min?_cons]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hisSome
  have hle := (G.lightest_eq_some_iff.mp hc).2 w hw
  exact ⟨c, hle, hc⟩

private theorem posDijkstraInst_dist_le_walk {R : Region}
    {vs : List (RegionVert R)} {hvs : ∀ v : RegionVert R, v ∈ vs}
    {bvs : List (BoundaryVert R)} (hbvs : ∀ b : BoundaryVert R, b ∈ bvs)
    {adjList : RegionVert R → List (RegionVert R × ℤ)}
    {initPot : BoundaryVert R → ℕ}
    {b : BoundaryVert R} {v : RegionVert R}
    (q : Walk adjList ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ v) :
    let G := posDijkstraInst R vs hvs bvs adjList initPot
    G.dist G.source (vIdx vs hvs v) ≤ ((initPot b + q.length : ℕ) : ℕ∞) := by
  intro G
  induction q using Walk.induction with
  | nil =>
    have hw : (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩, initPot b) ∈
        G.adj G.source := by
      simp only [G, posDijkstraInst, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      exact List.mem_map.mpr ⟨b, hbvs b, rfl⟩
    obtain ⟨c, hcle, hc⟩ := lightest_le_of_mem hw
    have hle := G.toInstance.dist_le_edge hc
    change G.dist G.source (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) ≤
      G.toInstance.dist G.toInstance.source G.toInstance.source + c at hle
    rw [G.toInstance.dist_self, zero_add] at hle
    exact hle.trans (Nat.cast_le.mpr (by omega))
  | @snoc x y w q hxy ih =>
    have hw : (vIdx vs hvs y, 1) ∈ G.adj (vIdx vs hvs x) := by
      have hlt : (vIdx vs hvs x).1 < vs.length := vertIdxAux_lt (hvs x)
      simp only [G, posDijkstraInst, hlt, ↓reduceDIte]
      have hget : vs[(vIdx vs hvs x).1] = x := getElem_vertIdxAux (hvs x)
      exact List.mem_map.mpr ⟨(y, w), by simpa [hget] using hxy, rfl⟩
    obtain ⟨c, hcle, hc⟩ := lightest_le_of_mem hw
    have hle := G.toInstance.dist_le_edge hc
    have hlen : (q.snoc hxy).length = q.length + 1 := rfl
    calc G.dist G.source (vIdx vs hvs y)
        ≤ G.dist G.source (vIdx vs hvs x) + c := hle
      _ ≤ ((initPot b + q.length : ℕ) : ℕ∞) + (1 : ℕ) :=
          add_le_add ih (Nat.cast_le.mpr hcle)
      _ = ((initPot b + (q.snoc hxy).length : ℕ) : ℕ∞) := by
          rw [hlen, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc]

private def walkOfEq {V : Type*} {adj : V → List (V × ℤ)} {a b : V} (h : a = b) :
    Walk adj a b :=
  h ▸ Quiver.Path.nil

private theorem walkOfEq_length {V : Type*} {adj : V → List (V × ℤ)} {a b : V} (h : a = b) :
    (walkOfEq (adj := adj) h).length = 0 := by
  subst h; rfl

private lemma mem_posDijkstraAdj_of_lt {R : Region} {vs : List (RegionVert R)}
    {hvs : ∀ v : RegionVert R, v ∈ vs} {bvs : List (BoundaryVert R)}
    {adjList : RegionVert R → List (RegionVert R × ℤ)} {initPot : BoundaryVert R → ℕ}
    {x y : Fin (posDijkstraInst R vs hvs bvs adjList initPot).n} {w : ℕ}
    (h : (y, w) ∈ (posDijkstraInst R vs hvs bvs adjList initPot).adj x)
    (hx : x.1 < vs.length) :
    ∃ vw ∈ adjList vs[x.1], vertIdxAux vw.1 vs = y.1 ∧ w = 1 := by
  obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp h
  have hlen : ((posDijkstraInst R vs hvs bvs adjList initPot).adj x).length =
      (adjList vs[x.1]).length := by
    simp [posDijkstraInst, hx]
  refine ⟨(adjList vs[x.1])[i]'(by omega), List.getElem_mem _, ?_, ?_⟩
  · have h1 := congrArg (fun p => p.1.1) hpair
    simpa [posDijkstraInst, hx] using h1
  · have h2 := congrArg Prod.snd hpair
    simpa [posDijkstraInst, hx] using h2.symm

private lemma mem_posDijkstraAdj_of_not_lt {R : Region} {vs : List (RegionVert R)}
    {hvs : ∀ v : RegionVert R, v ∈ vs} {bvs : List (BoundaryVert R)}
    {adjList : RegionVert R → List (RegionVert R × ℤ)} {initPot : BoundaryVert R → ℕ}
    {x y : Fin (posDijkstraInst R vs hvs bvs adjList initPot).n} {w : ℕ}
    (h : (y, w) ∈ (posDijkstraInst R vs hvs bvs adjList initPot).adj x)
    (hx : ¬ x.1 < vs.length) :
    ∃ b ∈ bvs, vertIdxAux ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ vs = y.1 ∧
      initPot b = w := by
  obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp h
  have hlen : ((posDijkstraInst R vs hvs bvs adjList initPot).adj x).length =
      bvs.length := by
    simp [posDijkstraInst, hx]
  refine ⟨bvs[i]'(by omega), List.getElem_mem _, ?_, ?_⟩
  · have h1 := congrArg (fun p => p.1.1) hpair
    simpa [posDijkstraInst, hx] using h1
  · have h2 := congrArg Prod.snd hpair
    simpa [posDijkstraInst, hx] using h2

private theorem posDijkstraInst_path_lower {R : Region}
    {vs : List (RegionVert R)} {hvs : ∀ v : RegionVert R, v ∈ vs}
    {bvs : List (BoundaryVert R)}
    {adjList : RegionVert R → List (RegionVert R × ℤ)}
    (hadj_one : ∀ u v : RegionVert R, ∀ w : ℤ, (v, w) ∈ adjList u → w = 1)
    {initPot : BoundaryVert R → ℕ} :
    let G := posDijkstraInst R vs hvs bvs adjList initPot
    ∀ {u w : G.toInstance.Vertex} (p : Quiver.Path u w),
      u = G.source → (hw : (show Fin G.n from w).1 < vs.length) →
      ∃ b : BoundaryVert R,
        ∃ q : Walk adjList ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩
          vs[(show Fin G.n from w).1],
        ((initPot b + q.length : ℕ) : ℕ∞) ≤ p.addWeight G.toInstance.arrowWeight := by
  intro G u w p hu hw
  induction p with
  | nil =>
    rw [hu] at hw
    simp [G, posDijkstraInst] at hw
  | @cons x y p e ih =>
    let x' : Fin G.n := x
    let y' : Fin G.n := y
    have he_mem : (y', e.1) ∈ G.adj x' := (G.lightest_eq_some_iff.mp e.2).1
    by_cases hx : x'.1 < vs.length
    · obtain ⟨b, q, hq⟩ := ih hx
      obtain ⟨⟨v', w'⟩, hv'mem, hidx, he1⟩ := mem_posDijkstraAdj_of_lt he_mem hx
      have hv'_eq : v' = vs[y'.1] := by
        have hget := getElem_vertIdxAux (hvs v')
        simpa [hidx] using hget.symm
      have hw'1 : w' = 1 := hadj_one vs[x'.1] v' w' hv'mem
      have hstep : (vs[y'.1], (1 : ℤ)) ∈ adjList vs[x'.1] := by
        simpa [hv'_eq, hw'1] using hv'mem
      refine ⟨b, q.snoc hstep, ?_⟩
      change _ ≤ (p.cons e).addWeight G.toInstance.arrowWeight
      rw [Quiver.Path.addWeight_cons]
      have harrow : G.toInstance.arrowWeight e = (1 : ℕ∞) := by
        change (e.1 : ℕ∞) = 1; simp [he1]
      rw [harrow]
      have hlen : (q.snoc hstep).length = q.length + 1 := rfl
      rw [hlen, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      exact add_le_add hq le_rfl
    · obtain ⟨b, _, hidx, he_eq⟩ := mem_posDijkstraAdj_of_not_lt he_mem hx
      have hb_eq : (⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ : RegionVert R) = vs[y'.1] := by
        have hget := getElem_vertIdxAux (hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩)
        simpa [hidx] using hget.symm
      refine ⟨b, walkOfEq hb_eq, ?_⟩
      change _ ≤ (p.cons e).addWeight G.toInstance.arrowWeight
      rw [walkOfEq_length hb_eq, add_zero, Quiver.Path.addWeight_cons]
      have harrow : G.toInstance.arrowWeight e = (initPot b : ℕ∞) := by
        change (e.1 : ℕ∞) = _; simp [he_eq]
      rw [harrow]
      exact le_add_self

private theorem walk_length_cast {V : Type*} {adj : V → List (V × ℤ)} {a b c : V}
    (h : b = c) (p : Walk adj a b) : (h ▸ p).length = p.length := by
  subst h; rfl

private theorem posDijkstraInst_eq_coe_iff {R : Region}
    {vs : List (RegionVert R)} {hvs : ∀ v : RegionVert R, v ∈ vs}
    {bvs : List (BoundaryVert R)} (hbvs : ∀ b : BoundaryVert R, b ∈ bvs)
    {adjList : RegionVert R → List (RegionVert R × ℤ)}
    (hadj_one : ∀ u v : RegionVert R, ∀ w : ℤ, (v, w) ∈ adjList u → w = 1)
    {initPot : BoundaryVert R → ℕ} {v : RegionVert R} {d : ℕ}
    (hd : (posDijkstraInst R vs hvs bvs adjList initPot).dist
      (posDijkstraInst R vs hvs bvs adjList initPot).source (vIdx vs hvs v) = d) :
    ∃ b : BoundaryVert R, ∃ q : Walk adjList ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ v,
      initPot b + q.length = d := by
  let G := posDijkstraInst R vs hvs bvs adjList initPot
  have hlt_succ : G.dist G.source (vIdx vs hvs v) < ((d + 1 : ℕ) : ℕ∞) := by
    rw [hd]; exact Nat.cast_lt.mpr (Nat.lt_succ_self d)
  have hex_p : ∃ p : Quiver.Path (V := G.toInstance.Vertex) G.source (vIdx vs hvs v),
      p.addWeight G.toInstance.arrowWeight < ((d + 1 : ℕ) : ℕ∞) := by
    by_contra hall
    push Not at hall
    exact absurd (le_iInf hall : ((d + 1 : ℕ) : ℕ∞) ≤ G.dist G.source (vIdx vs hvs v))
      (not_le.mpr hlt_succ)
  obtain ⟨p, hp⟩ := hex_p
  have hlt : (vIdx vs hvs v).1 < vs.length := vertIdxAux_lt (hvs v)
  obtain ⟨b, q0, hq⟩ := posDijkstraInst_path_lower hadj_one p rfl hlt
  have hv_eq : vs[(vIdx vs hvs v).1] = v := getElem_vertIdxAux (hvs v)
  let q : Walk adjList ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩ v := hv_eq ▸ q0
  have hqlen : q.length = q0.length := walk_length_cast hv_eq q0
  have hle_lt : ((initPot b + q.length : ℕ) : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := by
    rw [hqlen]; exact lt_of_le_of_lt hq hp
  have hle : initPot b + q.length ≤ d := by
    have := Nat.cast_lt.mp hle_lt; omega
  have hwalk_le := posDijkstraInst_dist_le_walk (initPot := initPot) (vs := vs) (hvs := hvs) hbvs q
  change G.dist G.source (vIdx vs hvs v) ≤ ((initPot b + q.length : ℕ) : ℕ∞) at hwalk_le
  rw [hd, Nat.cast_le] at hwalk_le
  exact ⟨b, q, by omega⟩

private theorem posDijkstraInst_lt_iff {R : Region}
    {vs : List (RegionVert R)} {hvs : ∀ v : RegionVert R, v ∈ vs}
    {bvs : List (BoundaryVert R)} (hbvs : ∀ b : BoundaryVert R, b ∈ bvs)
    {adjList : RegionVert R → List (RegionVert R × ℤ)}
    (hadj_one : ∀ u v : RegionVert R, ∀ w : ℤ, (v, w) ∈ adjList u → w = 1)
    {initPot : BoundaryVert R → ℕ} (b₀ : BoundaryVert R) :
    let G := posDijkstraInst R vs hvs bvs adjList initPot
    G.dist G.source (vIdx vs hvs ⟨b₀.1, R.boundaryVertices_subset_vertices b₀.2⟩) <
        (initPot b₀ : ℕ∞) ↔
      ∃ b₁ : BoundaryVert R,
        ∃ q : Walk adjList ⟨b₁.1, R.boundaryVertices_subset_vertices b₁.2⟩
          ⟨b₀.1, R.boundaryVertices_subset_vertices b₀.2⟩,
        initPot b₁ + q.length < initPot b₀ := by
  intro G
  let bv₀ : RegionVert R := ⟨b₀.1, R.boundaryVertices_subset_vertices b₀.2⟩
  constructor
  · intro hlt
    have hex_p : ∃ p : Quiver.Path (V := G.toInstance.Vertex) G.source (vIdx vs hvs bv₀),
        p.addWeight G.toInstance.arrowWeight < (initPot b₀ : ℕ∞) := by
      by_contra hall
      push Not at hall
      exact absurd (le_iInf hall : (initPot b₀ : ℕ∞) ≤ G.dist G.source (vIdx vs hvs bv₀))
        (not_le.mpr hlt)
    obtain ⟨p, hp⟩ := hex_p
    have hvlt : (vIdx vs hvs bv₀).1 < vs.length := vertIdxAux_lt (hvs bv₀)
    obtain ⟨b₁, q0, hq⟩ := posDijkstraInst_path_lower hadj_one p rfl hvlt
    have hveq : vs[(vIdx vs hvs bv₀).1] = bv₀ := getElem_vertIdxAux (hvs bv₀)
    let q : Walk adjList ⟨b₁.1, R.boundaryVertices_subset_vertices b₁.2⟩ bv₀ := hveq ▸ q0
    have hqlen : q.length = q0.length := walk_length_cast hveq q0
    have hlt' : ((initPot b₁ + q.length : ℕ) : ℕ∞) < (initPot b₀ : ℕ∞) := by
      rw [hqlen]; exact lt_of_le_of_lt hq hp
    exact ⟨b₁, q, Nat.cast_lt.mp hlt'⟩
  · rintro ⟨b₁, q, hlt⟩
    exact lt_of_le_of_lt (posDijkstraInst_dist_le_walk hbvs q) (Nat.cast_lt.mpr hlt)

/-! ### Shared Forward Dijkstra Analysis, Thurston's Algorithm, and Step 1 -/

private noncomputable def bVerts {R : Region} (hfin : R.IsFinite) : List (BoundaryVert R) := by
  classical
  let bvFin : Finset TriVertex := (R.boundaryVertices_finite_of_isFinite hfin).toFinset
  exact bvFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩

private noncomputable def rVerts {R : Region} (hfin : R.IsFinite) : List (RegionVert R) := by
  classical
  let vFin : Finset TriVertex := (Region.vertices_finite_of_isFinite hfin).toFinset
  exact vFin.attach.toList.map fun x => ⟨x.1, (Set.Finite.mem_toFinset _).mp x.2⟩

private theorem mem_bVerts {R : Region} (hfin : R.IsFinite) (b : BoundaryVert R) :
    b ∈ bVerts hfin := by
  classical
  rcases b with ⟨b, hb⟩
  simp only [bVerts, List.mem_map, Finset.mem_toList]
  exact ⟨⟨b, (Set.Finite.mem_toFinset _).mpr hb⟩, Finset.mem_attach _ _, rfl⟩

private theorem mem_rVerts {R : Region} (hfin : R.IsFinite) (v : RegionVert R) :
    v ∈ rVerts hfin := by
  classical
  rcases v with ⟨v, hv⟩
  simp only [rVerts, List.mem_map, Finset.mem_toList]
  exact ⟨⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩, Finset.mem_attach _ _, rfl⟩

private theorem bVerts_length_le {R : Region} (hfin : R.IsFinite) :
    (bVerts hfin).length ≤ (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  classical
  have hlen : (bVerts hfin).length =
      (R.boundaryVertices_finite_of_isFinite hfin).toFinset.card := by
    simp [bVerts, Finset.length_toList]
  rw [hlen]
  exact card_boundaryVertices_le_card_boundaryEdges hfin

private theorem rVerts_length_eq {R : Region} (hfin : R.IsFinite) :
    (rVerts hfin).length = (Region.vertices_finite_of_isFinite hfin).toFinset.card := by
  classical
  simp [rVerts, Finset.length_toList]

private noncomputable def defaultBVert {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) : BoundaryVert R :=
  ⟨(boundaryVertices_nonempty_of_isFinite hfin hR.nonempty).some,
   (boundaryVertices_nonempty_of_isFinite hfin hR.nonempty).some_mem⟩

private theorem forwardDijkstra_spec {R : Region} (hfin : R.IsFinite) (hR : R.IsSimplyConnected)
    {bvs : List (BoundaryVert R)} (hbvs : ∀ b : BoundaryVert R, b ∈ bvs)
    {vs : List (RegionVert R)} (hvs : ∀ v : RegionVert R, v ∈ vs)
    {hB : TriVertex → ℤ}
    (hhB_edge : ∀ e ∈ R.boundaryEdges, hB e.tgt - hB e.src = 1)
    (hhB_mod : ∀ b ∈ R.boundaryVertices, hB b ≡ b.baseHeight [ZMOD 3])
    {minB : ℤ} (hminB : ∀ b ∈ bvs, minB ≤ hB b.1) :
    let initPot : BoundaryVert R → ℕ := fun b => (hB b.1 - minB).toNat
    let G := posDijkstraInst R vs hvs bvs (posAdjList R) initPot
    let ok : Bool := bvs.all fun b =>
      decide (G.dist G.source (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
        (initPot b : ℕ∞))
    let hMax : TriVertex → ℤ := fun v =>
      @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
        (fun hv => minB + ((G.dist G.source (vIdx vs hvs ⟨v, hv⟩)).toNat : ℤ)) (fun _ => 0)
    (ok = true ↔ Nonempty (TilingSolution R ∅ ∅)) ∧
    (∀ v ∈ R.vertices, ∃ b ∈ R.boundaryVertices, ∃ p : PosRegionWalk R b v,
      hMax v = hB b + p.length) ∧
    (∀ v ∈ R.vertices, ∀ b ∈ R.boundaryVertices, ∀ p : PosRegionWalk R b v,
      hMax v ≤ hB b + p.length) ∧
    (ok = true → ∀ b ∈ R.boundaryVertices, hMax b = hB b) ∧
    (ok = true → (∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3]) ∧
      IsDCSolution R ∅ ∅ hMax) := by
  classical
  intro initPot G ok hMax
  have hpot_val : ∀ b : BoundaryVert R, ((initPot b : ℕ) : ℤ) = hB b.1 - minB := by
    intro b
    have hle := hminB b (hbvs b)
    simp only [initPot]; omega
  have hadj_one : ∀ u v : RegionVert R, ∀ w : ℤ, (v, w) ∈ posAdjList R u → w = 1 :=
    fun _ _ _ h => by obtain ⟨_, _, _, _, hw⟩ := mem_posAdjList_iff.mp h; exact hw
  have hok_iff : ok = true ↔ Nonempty (TilingSolution R ∅ ∅) := by
    rw [← not_iff_not, not_tilable_iff_exists_boundary_shortcut hfin hR hhB_edge]
    simp only [ok, List.all_eq_true, not_forall, decide_eq_true_eq]
    constructor
    · rintro ⟨b, _, hne⟩
      have hle : G.dist G.source (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) ≤
          (initPot b : ℕ∞) := by
        have h0 := posDijkstraInst_dist_le_walk (initPot := initPot) (vs := vs) (hvs := hvs)
          (b := b) hbvs
          (Quiver.Path.nil : Walk (posAdjList R)
            ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩
            ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩)
        change G.dist G.source (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) ≤
          ((initPot b + 0 : ℕ) : ℕ∞) at h0
        simpa only [add_zero] using h0
      have hlt : G.dist G.source (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) <
          (initPot b : ℕ∞) := lt_of_le_of_ne hle hne
      obtain ⟨b₁, q, hq⟩ := (posDijkstraInst_lt_iff hbvs hadj_one b).mp hlt
      obtain ⟨p, hpw, hpl⟩ := posWalkOfPosAdjWalk q
      have h1 := hpot_val b₁; have h2 := hpot_val b
      exact ⟨b₁.1, b₁.2, b.1, b.2, p, by omega⟩
    · rintro ⟨b₁, hb₁, b₂, hb₂, p, hlt⟩
      obtain ⟨q, hqw, hql⟩ := posAdjWalkOfPosWalk p
        (R.boundaryVertices_subset_vertices hb₁) (R.boundaryVertices_subset_vertices hb₂)
      have h1 := hpot_val ⟨b₁, hb₁⟩; have h2 := hpot_val ⟨b₂, hb₂⟩
      dsimp only at h1 h2
      have hlt_nat : initPot ⟨b₁, hb₁⟩ + q.length < initPot ⟨b₂, hb₂⟩ := by omega
      have hlt_dist := (posDijkstraInst_lt_iff (vs := vs) (hvs := hvs) hbvs hadj_one
        ⟨b₂, hb₂⟩).mpr ⟨⟨b₁, hb₁⟩, q, hlt_nat⟩
      exact ⟨⟨b₂, hb₂⟩, hbvs ⟨b₂, hb₂⟩, ne_of_lt hlt_dist⟩
  have hhMax_fin : ∀ v ∈ R.vertices,
      ∃ b ∈ R.boundaryVertices, ∃ p : PosRegionWalk R b v, hMax v = hB b + p.length := by
    intro v hv
    obtain ⟨bL, hbL, _, _, pL, _, _⟩ := exists_horizontal_rays_to_boundary hfin hR hv
    obtain ⟨qL, _, _⟩ := posAdjWalkOfPosWalk pL (R.boundaryVertices_subset_vertices hbL) hv
    have hle := posDijkstraInst_dist_le_walk (initPot := initPot) (vs := vs) (hvs := hvs)
      (b := ⟨bL, hbL⟩) hbvs qL
    have hne_top : G.dist G.source (vIdx vs hvs ⟨v, hv⟩) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    let d : ℕ := (G.dist G.source (vIdx vs hvs ⟨v, hv⟩)).toNat
    have hd : G.dist G.source (vIdx vs hvs ⟨v, hv⟩) = d := (ENat.natCast_toNat hne_top).symm
    obtain ⟨b, q, hq⟩ := posDijkstraInst_eq_coe_iff hbvs hadj_one hd
    obtain ⟨p, _, hpl⟩ := posWalkOfPosAdjWalk q
    have hpb := hpot_val b
    have hval : hMax v = minB + (d : ℤ) := by
      simp only [hMax, hv, ↓reduceDIte]; rfl
    exact ⟨b.1, b.2, p, by omega⟩
  have hhMax_opt : ∀ v ∈ R.vertices, ∀ b ∈ R.boundaryVertices, ∀ p : PosRegionWalk R b v,
      hMax v ≤ hB b + p.length := by
    intro v hv b hb p
    obtain ⟨q, _, hql⟩ := posAdjWalkOfPosWalk p (R.boundaryVertices_subset_vertices hb) hv
    have hle := posDijkstraInst_dist_le_walk (initPot := initPot) (vs := vs) (hvs := hvs)
      (b := ⟨b, hb⟩) hbvs q
    have hne_top : G.dist G.source (vIdx vs hvs ⟨v, hv⟩) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have hle_nat : (G.dist G.source (vIdx vs hvs ⟨v, hv⟩)).toNat ≤ initPot ⟨b, hb⟩ + q.length := by
      change G.dist G.source (vIdx vs hvs ⟨v, hv⟩) ≤ _ at hle
      rw [← ENat.natCast_toNat hne_top] at hle
      exact Nat.cast_le.mp hle
    have hpb := hpot_val ⟨b, hb⟩
    dsimp only at hpb
    have hval : hMax v = minB + ((G.dist G.source (vIdx vs hvs ⟨v, hv⟩)).toNat : ℤ) := by
      simp only [hMax, hv, ↓reduceDIte]
    rw [hql] at hle_nat
    omega
  have hhMax_b : ok = true → ∀ b ∈ R.boundaryVertices, hMax b = hB b := by
    intro hok b hb
    have hmem := List.all_eq_true.mp hok ⟨b, hb⟩ (hbvs ⟨b, hb⟩)
    rw [decide_eq_true_eq] at hmem
    have hpb := hpot_val ⟨b, hb⟩
    dsimp only at hpb
    simp only [hMax, R.boundaryVertices_subset_vertices hb, ↓reduceDIte]
    rw [hmem, ENat.toNat_natCast]
    omega
  refine ⟨hok_iff, hhMax_fin, hhMax_opt, hhMax_b, fun hok => ⟨?_, ?_⟩⟩
  · intro v hv
    obtain ⟨b, hb, p, hval⟩ := hhMax_fin v hv
    have hm1 := hhB_mod b hb
    have hm2 := p.length_modEq
    rw [Int.modEq_iff_dvd] at hm1 hm2 ⊢
    obtain ⟨k1, hk1⟩ := hm1; obtain ⟨k2, hk2⟩ := hm2
    exact ⟨k1 + k2, by omega⟩
  · intro u v w he
    rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
    · have hs := R.src_mem_vertices_of_mem_edges heR
      have ht := R.tgt_mem_vertices_of_mem_edges heR
      obtain ⟨b, hb, ps, hvs'⟩ := hhMax_fin e.src hs
      have hle := hhMax_opt e.tgt ht b hb (ps.append (.cons e heR rfl rfl (.nil _)))
      simp only [PosRegionWalk.length_append, PosRegionWalk.length_nil,
        PosRegionWalk.length_cons, Nat.cast_add, Nat.cast_one] at hle
      omega
    · have hb_e : e ∈ R.boundaryEdges := by
        rcases heX with (hb | h1) | h2
        · exact hb
        · exact False.elim h1
        · exact False.elim h2
      rw [hhMax_b hok e.src ⟨e, hb_e, Or.inl rfl⟩, hhMax_b hok e.tgt ⟨e, hb_e, Or.inr rfl⟩]
      have := hhB_edge e hb_e; omega
    · exact False.elim he2

/-- **Thurston's Algorithm (`Section 5.2`, `main.tex:984-1012`)**:
solves any unconstrained finite simply connected tiling instance `Tiling(R, ∅, ∅)` in
`O(|R| log |R|)` time by computing boundary heights along `∂R`, running Dijkstra on shifted `G⁺_R`,
checking for boundary shortcuts, and reconstructing a tiling from the height function. -/
noncomputable def thurstonSolve {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) : TimeM ℕ (Option (TilingSolution R ∅ ∅)) :=
  let bvs := bVerts hfin
  let vs := rVerts hfin
  let hvs := mem_rVerts hfin
  let b₀ := defaultBVert hfin hR
  computeBoundaryHeights hfin hR >>= fun bRes =>
    match bRes with
    | none => pure none
    | some hB =>
      let minB : ℤ := minBoundaryHeight hB bvs b₀
      let initPot : BoundaryVert R → ℕ := fun b => (hB b.1 - minB).toNat
      let Gpos := posDijkstraInst R vs hvs bvs (posAdjList R) initPot
      TimeM.tick (vs.length + bvs.length) >>= fun _ =>
        dijkstraTimed Gpos >>= fun dMax =>
          TimeM.tick bvs.length >>= fun _ =>
            let ok : Bool := bvs.all fun b =>
              decide (dMax (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
                (initPot b : ℕ∞))
            if !ok then
              pure none
            else
              let tFin : Finset TriFace := Set.Finite.toFinset (hfin : R.triangles.Finite)
              TimeM.tick (3 * tFin.card) >>= fun _ =>
                let hMax : TriVertex → ℤ := fun v =>
                  @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
                    (fun hv => minB + ((dMax (vIdx vs hvs ⟨v, hv⟩)).toNat : ℤ)) (fun _ => 0)
                @dite (TimeM ℕ (Option (TilingSolution R ∅ ∅)))
                  (IsDCSolution R ∅ ∅ hMax ∧ IsHeightCongruent R hMax)
                  (Classical.propDecidable _)
                  (fun hsol => pure (some (tilingOfCongruentHeight (Set.empty_subset _)
                    (Set.empty_subset _) hsol.2
                    (fun e he => hsol.1 e.src e.tgt 1 (Or.inl ⟨e, he, rfl, rfl, rfl⟩))
                    (fun e he => hsol.1 e.tgt e.src (-1) (Or.inr (Or.inl ⟨e, he, by
                      rcases he with (hb | h1) | h2
                      · exact R.boundaryEdges_subset_edges hb
                      · exact False.elim h1
                      · exact False.elim h2, rfl, rfl, rfl⟩)))
                    (fun _ h2 => False.elim h2))))
                  (fun _ => pure none)

/-- **Correctness of Thurston's Algorithm (`Section 5.2`, `main.tex:1004-1010`)**:
`thurstonSolve` returns a valid tiling of `Tiling(R, ∅, ∅)` if and only if `R` is tilable. -/
theorem thurstonSolve_isSome_iff {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (thurstonSolve hfin hR).ret.isSome ↔ Nonempty (TilingSolution R ∅ ∅) := by
  have hcb := computeBoundaryHeights_spec hfin hR
  unfold thurstonSolve
  simp only [TimeM.ret_bind]
  cases hbres : (computeBoundaryHeights hfin hR).ret with
  | none =>
    simp only [TimeM.ret_pure, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hcb.2.1 hbres
  | some hB =>
    obtain ⟨hhB_edge, hhB_mod⟩ := hcb.1 hB hbres
    have hminB := minBoundaryHeight_le hB (bVerts hfin) (defaultBVert hfin hR)
    have hfwd := forwardDijkstra_spec hfin hR (mem_bVerts hfin) (mem_rVerts hfin)
      hhB_edge hhB_mod hminB
    dsimp only
    simp only [TimeM.ret_bind, dijkstraTimed_ret]
    set initPot : BoundaryVert R → ℕ :=
      fun b => (hB b.1 - minBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)).toNat
    set Gpos := posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin)
      (posAdjList R) initPot
    set ok : Bool := (bVerts hfin).all fun b =>
      decide (Gpos.dist Gpos.source
        (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
        (initPot b : ℕ∞))
    have hok_eq : ok = ((bVerts hfin).all fun b =>
        decide (Gpos.dist Gpos.source
          (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
          (initPot b : ℕ∞))) := rfl
    cases hok : ok with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, TimeM.ret_pure, Option.isSome_none,
        Bool.false_eq_true, false_iff]
      intro htil
      have htrue := hfwd.1.mpr htil
      change ok = true at htrue
      rw [hok] at htrue
      exact Bool.false_ne_true htrue
    | true =>
      have hok' : ((bVerts hfin).all fun b =>
          decide (Gpos.dist Gpos.source
            (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
            (initPot b : ℕ∞))) = true := by rw [← hok_eq, hok]
      have htil : Nonempty (TilingSolution R ∅ ∅) := hfwd.1.mp hok'
      obtain ⟨hmod, hdc⟩ := hfwd.2.2.2.2 hok'
      have hcong : IsHeightCongruent R (fun v =>
          @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
            (fun hv => minBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR) +
              ((Gpos.dist Gpos.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩)).toNat : ℤ))
            (fun _ => 0)) := by
        intro u hu v hv
        have h1 := hmod u hu; have h2 := hmod v hv
        dsimp only [Gpos] at h1 h2 ⊢
        exact h2.sub h1
      dsimp only [Gpos] at hcong
      have hsol : IsDCSolution R ∅ ∅ _ ∧ IsHeightCongruent R _ := ⟨hdc, hcong⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, dijkstraTimed_ret]
      split_ifs with hcond
      · simp only [TimeM.ret_pure, Option.isSome_some, true_iff]; exact htil
      · simp only [dijkstraTimed_ret] at hcond
        exact absurd hsol hcond

private lemma rVerts_length_le {R : Region} (hfin : R.IsFinite) :
    (rVerts hfin).length ≤ 3 * hfin.toFinset.card := by
  rw [rVerts_length_eq hfin]
  exact card_vertices_le_three_mul_triangles hfin

private lemma boundaryHeights_time_le {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (computeBoundaryHeights hfin hR).time ≤ 48 * hfin.toFinset.card := by
  have h0 := (computeBoundaryHeights_spec hfin hR).2.2
  have hB_le := card_boundaryEdges_le_three_mul_triangles hfin
  change (computeBoundaryHeights hfin hR).time ≤
    16 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card at h0
  omega

private lemma dijkstra_pos_logLinear {R : Region} (hfin : R.IsFinite) (hR : R.IsSimplyConnected)
    (adjList : RegionVert R → List (RegionVert R × ℤ))
    (hdeg : ∀ u : RegionVert R, (adjList u).length ≤ 3)
    (initPot : BoundaryVert R → ℕ) :
    (dijkstraTimed (posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin)
      adjList initPot)).time ≤
      2044 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by
  have hT_pos : 1 ≤ hfin.toFinset.card := by
    obtain ⟨t, ht⟩ := hR.nonempty
    exact Finset.one_le_card.mpr ⟨t, (Set.Finite.mem_toFinset _).mpr ht⟩
  have hL_pos : 1 ≤ Nat.log 2 hfin.toFinset.card + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hv_le := rVerts_length_le hfin
  have hbv_le : (bVerts hfin).length ≤ 3 * hfin.toFinset.card :=
    le_trans (bVerts_length_le hfin) (card_boundaryEdges_le_three_mul_triangles hfin)
  have hlog4 := log_4_mul_le hT_pos
  let G := posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin) adjList initPot
  have hd := dijkstraTimed_time G
  have hm := posDijkstraInst_m_le (rVerts hfin) (mem_rVerts hfin) (bVerts hfin) adjList hdeg initPot
  have hn : G.n ≤ 4 * hfin.toFinset.card := by
    change (rVerts hfin).length + 1 ≤ _; omega
  have hlogn : Nat.log 2 G.n + 1 ≤ 3 * (Nat.log 2 hfin.toFinset.card + 1) := by
    have := Nat.log_mono_right (b := 2) hn; omega
  have hm1 : G.m + 1 ≤ 13 * hfin.toFinset.card := by
    dsimp only [G] at hm ⊢; omega
  have hmul : 52 * (G.m + 1) * (Nat.log 2 G.n + 1) ≤
      2028 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by
    calc 52 * (G.m + 1) * (Nat.log 2 G.n + 1)
        ≤ 52 * (13 * hfin.toFinset.card) * (3 * (Nat.log 2 hfin.toFinset.card + 1)) := by
          gcongr
      _ = 2028 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by ring
  have hlin : G.n + G.m ≤ 16 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by
    nlinarith
  linarith

/-- **Time Complexity of Thurston's Algorithm (`Section 5.2`, `main.tex:1011`)**:
for any finite simply connected region `R`, `thurstonSolve` runs in at most
`2200 * |R²| * (Nat.log 2 |R²| + 1)` operations (`O(|R| log |R|)`). -/
theorem thurstonSolve_time_bound {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (thurstonSolve hfin hR).time ≤
      2200 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by
  classical
  have hL_pos : 1 ≤ Nat.log 2 hfin.toFinset.card + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hB_le := card_boundaryEdges_le_three_mul_triangles hfin
  have hbv_le := le_trans (bVerts_length_le hfin) hB_le
  have hv_le := rVerts_length_le hfin
  have hcb_time := boundaryHeights_time_le hfin hR
  unfold thurstonSolve
  simp only [TimeM.time_bind]
  cases hres : (computeBoundaryHeights hfin hR).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    have h1 : 48 * hfin.toFinset.card ≤ 2200 * hfin.toFinset.card *
        (Nat.log 2 hfin.toFinset.card + 1) := by nlinarith
    omega
  | some hB =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hdt := dijkstra_pos_logLinear hfin hR (posAdjList R) (posAdjList_length_le R)
      (fun b => (hB b.1 - minBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)).toNat)
    have hlin2 : ((rVerts hfin).length + (bVerts hfin).length) + (bVerts hfin).length +
        3 * hfin.toFinset.card + 48 * hfin.toFinset.card ≤
        156 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by
      nlinarith
    split_ifs <;> simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero] <;>
      linarith

/-- **Step 1 of the Advancing Surface Algorithm (`main.tex:1025-1049`)**:
for any finite simply connected region `R`, checks boundary cycle balance in `O(|∂R|)` time via
`computeBoundaryHeights`, detects boundary shortcuts and computes `hMax` via Dijkstra on shifted
`G⁺_R` in `O(|R| log |R|)` time, and computes `hMin` via Dijkstra on shifted `(G⁺_R)^rev` in
`O(|R| log |R|)` time. -/
noncomputable def computeExtremalHeights {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) : TimeM ℕ (Option (ExtremalHeights R)) :=
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  let bvs := bVerts hfin
  let vs := rVerts hfin
  let hvs := mem_rVerts hfin
  let b₀ := defaultBVert hfin hR
  computeBoundaryHeights hfin hR >>= fun bRes =>
    match bRes with
    | none => pure none
    | some hB =>
      let minB : ℤ := minBoundaryHeight hB bvs b₀
      let maxB : ℤ := maxBoundaryHeight hB bvs b₀
      let initPotPos : BoundaryVert R → ℕ := fun b => (hB b.1 - minB).toNat
      let initPotRev : BoundaryVert R → ℕ := fun b => (maxB - hB b.1).toNat
      let Gpos := posDijkstraInst R vs hvs bvs (posAdjList R) initPotPos
      let Grev := posDijkstraInst R vs hvs bvs (revPosAdjList R) initPotRev
      TimeM.tick (vs.length + 2 * bvs.length) >>= fun _ =>
        dijkstraTimed Gpos >>= fun dMax =>
          TimeM.tick bvs.length >>= fun _ =>
            let ok : Bool := bvs.all fun b =>
              decide (dMax (vIdx vs hvs ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
                (initPotPos b : ℕ∞))
            if !ok then
              pure none
            else
              dijkstraTimed Grev >>= fun dMin =>
                let hMax : TriVertex → ℤ := fun v =>
                  @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
                    (fun hv => minB + ((dMax (vIdx vs hvs ⟨v, hv⟩)).toNat : ℤ)) (fun _ => 0)
                let hMin : TriVertex → ℤ := fun v =>
                  @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
                    (fun hv => maxB - ((dMin (vIdx vs hvs ⟨v, hv⟩)).toNat : ℤ)) (fun _ => 0)
                @dite (TimeM ℕ (Option (ExtremalHeights R)))
                  ((∀ v ∈ R.vertices, hMin v ≡ v.baseHeight [ZMOD 3]) ∧
                    (∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3]) ∧
                    IsDCSolution R ∅ ∅ hMin ∧
                    IsDCSolution R ∅ ∅ hMax ∧
                    (∀ v ∈ R.vertices, hMin v ≤ hMax v) ∧
                    (∀ b ∈ R.boundaryVertices, hMin b = hMax b) ∧
                    (∀ v ∈ R.vertices, hMax v - hMin v ≤ 3 * (bFin.card : ℤ)) ∧
                    (∀ h : TriVertex → ℤ, IsDCSolution R ∅ ∅ h →
                      (∀ b ∈ R.boundaryVertices, h b = hMin b) →
                      ∀ v ∈ R.vertices, hMin v ≤ h v ∧ h v ≤ hMax v))
                  (Classical.propDecidable _)
                  (fun hE =>
                    pure (some ⟨hMin, hMax, bFin.card, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1,
                      hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2⟩))
                  (fun _ => pure none)

/-- **Correctness of Step 1 (`computeExtremalHeights`, `main.tex:1025-1049`)**:
`computeExtremalHeights` returns `some E` if and only if the unconstrained tiling instance
`Tiling(R, ∅, ∅)` admits a solution. -/
theorem computeExtremalHeights_isSome_iff {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (computeExtremalHeights hfin hR).ret.isSome ↔ Nonempty (TilingSolution R ∅ ∅) := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  have hcb := computeBoundaryHeights_spec hfin hR
  unfold computeExtremalHeights
  simp only [TimeM.ret_bind]
  cases hbres : (computeBoundaryHeights hfin hR).ret with
  | none =>
    simp only [TimeM.ret_pure, Option.isSome_none, Bool.false_eq_true, false_iff]
    exact hcb.2.1 hbres
  | some hB =>
    obtain ⟨hhB_edge, hhB_mod⟩ := hcb.1 hB hbres
    have hminB := minBoundaryHeight_le hB (bVerts hfin) (defaultBVert hfin hR)
    have hmaxB := le_maxBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)
    have hfwd := forwardDijkstra_spec hfin hR (mem_bVerts hfin) (mem_rVerts hfin)
      hhB_edge hhB_mod hminB
    dsimp only
    simp only [TimeM.ret_bind, dijkstraTimed_ret]
    set minB : ℤ := minBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)
    set maxB : ℤ := maxBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)
    set initPotPos : BoundaryVert R → ℕ := fun b => (hB b.1 - minB).toNat
    set initPotRev : BoundaryVert R → ℕ := fun b => (maxB - hB b.1).toNat
    set Gpos := posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin)
      (posAdjList R) initPotPos
    set Grev := posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin)
      (revPosAdjList R) initPotRev
    set ok : Bool := (bVerts hfin).all fun b =>
      decide (Gpos.dist Gpos.source
        (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
        (initPotPos b : ℕ∞))
    have hok_eq : ok = ((bVerts hfin).all fun b =>
        decide (Gpos.dist Gpos.source
          (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
          (initPotPos b : ℕ∞))) := rfl
    cases hok : ok with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, TimeM.ret_pure, Option.isSome_none,
        Bool.false_eq_true, false_iff]
      intro htil
      have htrue := hfwd.1.mpr htil
      change ok = true at htrue
      rw [hok] at htrue
      exact Bool.false_ne_true htrue
    | true =>
      have hok' : ((bVerts hfin).all fun b =>
          decide (Gpos.dist Gpos.source
            (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨b.1, R.boundaryVertices_subset_vertices b.2⟩) =
            (initPotPos b : ℕ∞))) = true := by rw [← hok_eq, hok]
      have htil : Nonempty (TilingSolution R ∅ ∅) := hfwd.1.mp hok'
      have hno_short : ∀ b₁ ∈ R.boundaryVertices, ∀ b₂ ∈ R.boundaryVertices,
          ∀ p : PosRegionWalk R b₁ b₂, hB b₂ - hB b₁ ≤ (p.length : ℤ) := by
        intro b₁ hb₁ b₂ hb₂ p
        by_contra hlt
        exact ((not_tilable_iff_exists_boundary_shortcut hfin hR hhB_edge).mpr
          ⟨b₁, hb₁, b₂, hb₂, p, by omega⟩) htil
      have hhB_diff_lt : ∀ b₁ ∈ R.boundaryVertices, ∀ b₂ ∈ R.boundaryVertices,
          |hB b₂ - hB b₁| < (bFin.card : ℤ) := by
        intro b₁ hb₁ b₂ hb₂
        obtain ⟨bw, _⟩ := exists_short_boundaryWalk hfin hR hb₁ hb₂
        rw [bw.diff_of_boundary_height hhB_edge]
        have habs := bw.weight_abs_le_length
        dsimp only [bFin]
        omega
      have hadj_rev : ∀ u v : RegionVert R, ∀ w : ℤ, (v, w) ∈ revPosAdjList R u → w = 1 :=
        fun _ _ _ h => by obtain ⟨_, _, _, _, hw⟩ := mem_revPosAdjList_iff.mp h; exact hw
      have hpot_rev : ∀ b : BoundaryVert R, ((initPotRev b : ℕ) : ℤ) = maxB - hB b.1 := by
        intro b
        have hle := hmaxB b (mem_bVerts hfin b)
        simp only [initPotRev]; omega
      let hMax : TriVertex → ℤ := fun v =>
        @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
          (fun hv => minB +
            ((Gpos.dist Gpos.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩)).toNat : ℤ))
          (fun _ => 0)
      let hMin : TriVertex → ℤ := fun v =>
        @dite ℤ (v ∈ R.vertices) (Classical.propDecidable _)
          (fun hv => maxB -
            ((Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩)).toNat : ℤ))
          (fun _ => 0)
      have hhMin_fin : ∀ v ∈ R.vertices,
          ∃ b ∈ R.boundaryVertices, ∃ p : PosRegionWalk R v b, hMin v = hB b - p.length := by
        intro v hv
        obtain ⟨_, _, bR, hbR, _, pR, _⟩ := exists_horizontal_rays_to_boundary hfin hR hv
        obtain ⟨qR, _, _⟩ := revPosAdjWalkOfPosWalk pR hv (R.boundaryVertices_subset_vertices hbR)
        have hle := posDijkstraInst_dist_le_walk (initPot := initPotRev)
          (vs := rVerts hfin) (hvs := mem_rVerts hfin) (b := ⟨bR, hbR⟩) (mem_bVerts hfin) qR
        have hne_top : Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        let d : ℕ := (Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩)).toNat
        have hd : Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩) = d :=
          (ENat.natCast_toNat hne_top).symm
        obtain ⟨b, q, hq⟩ := posDijkstraInst_eq_coe_iff (mem_bVerts hfin) hadj_rev hd
        obtain ⟨p, _, _⟩ := posWalkOfRevPosAdjWalk q
        have hpr := hpot_rev b
        have hval : hMin v = maxB - (d : ℤ) := by
          simp only [hMin, hv, ↓reduceDIte]; rfl
        exact ⟨b.1, b.2, p, by omega⟩
      have hhMin_opt : ∀ v ∈ R.vertices, ∀ b ∈ R.boundaryVertices, ∀ p : PosRegionWalk R v b,
          hB b - p.length ≤ hMin v := by
        intro v hv b hb p
        obtain ⟨q, _, hql⟩ := revPosAdjWalkOfPosWalk p hv (R.boundaryVertices_subset_vertices hb)
        have hle := posDijkstraInst_dist_le_walk (initPot := initPotRev)
          (vs := rVerts hfin) (hvs := mem_rVerts hfin) (b := ⟨b, hb⟩) (mem_bVerts hfin) q
        have hne_top : Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
        have hle_nat :
            (Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩)).toNat ≤
              initPotRev ⟨b, hb⟩ + q.length := by
          change Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩) ≤ _ at hle
          rw [← ENat.natCast_toNat hne_top] at hle
          exact Nat.cast_le.mp hle
        have hpr := hpot_rev ⟨b, hb⟩
        dsimp only at hpr
        have hval : hMin v = maxB -
            ((Grev.dist Grev.source (vIdx (rVerts hfin) (mem_rVerts hfin) ⟨v, hv⟩)).toNat : ℤ) := by
          simp only [hMin, hv, ↓reduceDIte]
        rw [hql] at hle_nat
        omega
      have hhMax_b := hfwd.2.2.2.1 hok'
      have hhMin_b : ∀ b ∈ R.boundaryVertices, hMin b = hB b := by
        intro b hb
        have hbR := R.boundaryVertices_subset_vertices hb
        have h1 : hB b ≤ hMin b := by simpa using hhMin_opt b hbR b hb (.nil b)
        obtain ⟨b', hb', p', hval⟩ := hhMin_fin b hbR
        have hns := hno_short b hb b' hb' p'
        omega
      obtain ⟨hhMax_fin, hhMax_opt, -, -⟩ := hfwd.2
      obtain ⟨hhMax_mod, hhMax_dc⟩ := hfwd.2.2.2.2 hok'
      change ∀ v ∈ R.vertices, ∃ b ∈ R.boundaryVertices, ∃ p : PosRegionWalk R b v,
        hMax v = hB b + p.length at hhMax_fin
      change ∀ v ∈ R.vertices, ∀ b ∈ R.boundaryVertices, ∀ p : PosRegionWalk R b v,
        hMax v ≤ hB b + p.length at hhMax_opt
      change ∀ b ∈ R.boundaryVertices, hMax b = hB b at hhMax_b
      change ∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3] at hhMax_mod
      change IsDCSolution R ∅ ∅ hMax at hhMax_dc
      have hE :
          (∀ v ∈ R.vertices, hMin v ≡ v.baseHeight [ZMOD 3]) ∧
          (∀ v ∈ R.vertices, hMax v ≡ v.baseHeight [ZMOD 3]) ∧
          IsDCSolution R ∅ ∅ hMin ∧
          IsDCSolution R ∅ ∅ hMax ∧
          (∀ v ∈ R.vertices, hMin v ≤ hMax v) ∧
          (∀ b ∈ R.boundaryVertices, hMin b = hMax b) ∧
          (∀ v ∈ R.vertices, hMax v - hMin v ≤ 3 * (bFin.card : ℤ)) ∧
          (∀ h : TriVertex → ℤ, IsDCSolution R ∅ ∅ h →
            (∀ b ∈ R.boundaryVertices, h b = hMin b) →
            ∀ v ∈ R.vertices, hMin v ≤ h v ∧ h v ≤ hMax v) := by
        refine ⟨?_, hhMax_mod, ?_, hhMax_dc, ?_, ?_, ?_, ?_⟩
        · intro v hv
          obtain ⟨b, hb, p, hval⟩ := hhMin_fin v hv
          have hm1 := hhB_mod b hb
          have hm2 := p.length_modEq
          rw [Int.modEq_iff_dvd] at hm1 hm2 ⊢
          obtain ⟨k1, hk1⟩ := hm1; obtain ⟨k2, hk2⟩ := hm2
          exact ⟨k1 - k2, by omega⟩
        · intro u v w he
          rcases he with ⟨e, heR, rfl, rfl, rfl⟩ | ⟨e, heX, _, rfl, rfl, rfl⟩ | ⟨_, he2, _, _, _⟩
          · have hs := R.src_mem_vertices_of_mem_edges heR
            have ht := R.tgt_mem_vertices_of_mem_edges heR
            obtain ⟨b, hb, pt, hvt⟩ := hhMin_fin e.tgt ht
            have hle := hhMin_opt e.src hs b hb (.cons e heR rfl rfl pt)
            simp only [PosRegionWalk.length_cons, Nat.cast_add, Nat.cast_one] at hle
            omega
          · have hb_e : e ∈ R.boundaryEdges := by
              rcases heX with (hb | h1) | h2
              · exact hb
              · exact False.elim h1
              · exact False.elim h2
            rw [hhMin_b e.src ⟨e, hb_e, Or.inl rfl⟩, hhMin_b e.tgt ⟨e, hb_e, Or.inr rfl⟩]
            have := hhB_edge e hb_e; omega
          · exact False.elim he2
        · intro v hv
          obtain ⟨b1, hb1, p1, h1⟩ := hhMax_fin v hv
          obtain ⟨b2, hb2, p2, h2⟩ := hhMin_fin v hv
          have hns := hno_short b1 hb1 b2 hb2 (p1.append p2)
          simp only [PosRegionWalk.length_append, Nat.cast_add] at hns
          omega
        · intro b hb; rw [hhMin_b b hb, hhMax_b b hb]
        · intro v hv
          obtain ⟨bL, hbL, bR, hbR, pL, pR, hray⟩ := exists_horizontal_rays_to_boundary hfin hR hv
          have h1 := hhMax_opt v hv bL hbL pL
          have h2 := hhMin_opt v hv bR hbR pR
          have hbd := hhB_diff_lt bR hbR bL hbL
          rw [abs_lt] at hbd
          dsimp only [bFin] at hbd ⊢
          omega
        · intro h hdc hagree v hv
          obtain ⟨b1, hb1, p1, h1⟩ := hhMax_fin v hv
          obtain ⟨b2, hb2, p2, h2⟩ := hhMin_fin v hv
          have hle1 := p1.height_diff_le_length hdc
          have hle2 := p2.height_diff_le_length hdc
          have ha1 : h b1 = hB b1 := (hagree b1 hb1).trans (hhMin_b b1 hb1)
          have ha2 : h b2 = hB b2 := (hagree b2 hb2).trans (hhMin_b b2 hb2)
          omega
      dsimp only [hMin, hMax, Gpos, Grev, minB, maxB, initPotPos, initPotRev, bFin] at hE
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, dijkstraTimed_ret]
      split_ifs with hcond
      · simp only [TimeM.ret_pure, Option.isSome_some, true_iff]; exact htil
      · exact absurd hE hcond

/-- **Log-Linear Time Complexity of Step 1 (`computeExtremalHeights`, `O(|R| log |R|)`)**:
for any finite simply connected region `R`, `computeExtremalHeights` runs in at most
`4200 * |R²| * (Nat.log 2 |R²| + 1)` operations (`main.tex:1011, 1046-1048`). -/
theorem computeExtremalHeights_time_bound_logLinear {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (computeExtremalHeights hfin hR).time ≤
      4200 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by
  classical
  have hL_pos : 1 ≤ Nat.log 2 hfin.toFinset.card + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hB_le := card_boundaryEdges_le_three_mul_triangles hfin
  have hbv_le := le_trans (bVerts_length_le hfin) hB_le
  have hv_le := rVerts_length_le hfin
  have hcb_time := boundaryHeights_time_le hfin hR
  unfold computeExtremalHeights
  simp only [TimeM.time_bind]
  cases hres : (computeBoundaryHeights hfin hR).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    have h1 : 48 * hfin.toFinset.card ≤
        4200 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by nlinarith
    omega
  | some hB =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hd1 := dijkstra_pos_logLinear hfin hR (posAdjList R) (posAdjList_length_le R)
      (fun b => (hB b.1 - minBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)).toNat)
    have hd2 := dijkstra_pos_logLinear hfin hR (revPosAdjList R) (revPosAdjList_length_le R)
      (fun b => (maxBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR) - hB b.1).toNat)
    have hlin : ((rVerts hfin).length + 2 * (bVerts hfin).length) + (bVerts hfin).length +
        48 * hfin.toFinset.card ≤
        60 * hfin.toFinset.card * (Nat.log 2 hfin.toFinset.card + 1) := by nlinarith
    split_ifs <;> simp only [TimeM.time_bind, TimeM.time_pure, add_zero] <;>
      (try split_ifs) <;> (try simp only [TimeM.time_pure, add_zero]) <;> linarith

private lemma dijkstra_pos_boundary_mul {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) (adjList : RegionVert R → List (RegionVert R × ℤ))
    (hdeg : ∀ u : RegionVert R, (adjList u).length ≤ 3)
    (initPot : BoundaryVert R → ℕ) :
    (dijkstraTimed (posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin)
      adjList initPot)).time ≤
      4748 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card * hfin.toFinset.card := by
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  have hT_pos : 1 ≤ hfin.toFinset.card := by
    obtain ⟨t, ht⟩ := hR.nonempty
    exact Finset.one_le_card.mpr ⟨t, (Set.Finite.mem_toFinset _).mpr ht⟩
  have hB_pos : 1 ≤ bFin.card := by
    obtain ⟨e, he⟩ := boundaryEdges_nonempty_of_isFinite hfin hR.nonempty
    exact Finset.one_le_card.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
  have hV_sq := card_vertices_le_16_mul_boundary_sq hfin hR
  have hlogB := log_pos_n_le_7_mul_B hB_pos hV_sq
  have hv_le := rVerts_length_le hfin
  have hbv_le : (bVerts hfin).length ≤ 3 * hfin.toFinset.card :=
    le_trans (bVerts_length_le hfin) (card_boundaryEdges_le_three_mul_triangles hfin)
  let G := posDijkstraInst R (rVerts hfin) (mem_rVerts hfin) (bVerts hfin) adjList initPot
  have hd := dijkstraTimed_time G
  have hm := posDijkstraInst_m_le (rVerts hfin) (mem_rVerts hfin) (bVerts hfin) adjList hdeg initPot
  change G.m ≤ 3 * (rVerts hfin).length + (bVerts hfin).length at hm
  have hn_eq : G.n = (Region.vertices_finite_of_isFinite hfin).toFinset.card + 1 := by
    change (rVerts hfin).length + 1 = _; rw [rVerts_length_eq hfin]
  have hlogn : Nat.log 2 G.n + 1 ≤ 7 * bFin.card := by rw [hn_eq]; exact hlogB
  have hm1 : G.m + 1 ≤ 13 * hfin.toFinset.card := by omega
  have hmul : 52 * (G.m + 1) * (Nat.log 2 G.n + 1) ≤
      4732 * (bFin.card * hfin.toFinset.card) := by
    calc 52 * (G.m + 1) * (Nat.log 2 G.n + 1)
        ≤ 52 * (13 * hfin.toFinset.card) * (7 * bFin.card) := by gcongr
      _ = 4732 * (bFin.card * hfin.toFinset.card) := by ring
  have hn_le : G.n ≤ 4 * hfin.toFinset.card := by change (rVerts hfin).length + 1 ≤ _; omega
  have hm_le : G.m ≤ 12 * hfin.toFinset.card := by omega
  have hlin : G.n + G.m ≤ 16 * (bFin.card * hfin.toFinset.card) := by nlinarith
  change _ ≤ 4748 * bFin.card * hfin.toFinset.card
  rw [Nat.mul_assoc 4748]
  linarith

/-- **Time Complexity of Step 1 (`computeExtremalHeights`, `O(|∂R| · |R|)`)**:
for any finite simply connected region `R`, `computeExtremalHeights` runs in at most
`9600 * |∂R| * |R²|` operations. -/
theorem computeExtremalHeights_time_bound {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) :
    (computeExtremalHeights hfin hR).time ≤
      9600 * (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card * hfin.toFinset.card := by
  classical
  let bFin : Finset PosEdge := (R.boundaryEdges_finite_of_isFinite hfin).toFinset
  have hT_pos : 1 ≤ hfin.toFinset.card := by
    obtain ⟨t, ht⟩ := hR.nonempty
    exact Finset.one_le_card.mpr ⟨t, (Set.Finite.mem_toFinset _).mpr ht⟩
  have hB_pos : 1 ≤ bFin.card := by
    obtain ⟨e, he⟩ := boundaryEdges_nonempty_of_isFinite hfin hR.nonempty
    exact Finset.one_le_card.mpr ⟨e, (Set.Finite.mem_toFinset _).mpr he⟩
  have hB_le := card_boundaryEdges_le_three_mul_triangles hfin
  have hbv_le : (bVerts hfin).length ≤ bFin.card := bVerts_length_le hfin
  have hv_le := rVerts_length_le hfin
  have hcb_time : (computeBoundaryHeights hfin hR).time ≤ 16 * bFin.card :=
    (computeBoundaryHeights_spec hfin hR).2.2
  unfold computeExtremalHeights
  simp only [TimeM.time_bind]
  cases hres : (computeBoundaryHeights hfin hR).ret with
  | none =>
    simp only [TimeM.time_pure, add_zero]
    change (computeBoundaryHeights hfin hR).time ≤ 9600 * bFin.card * hfin.toFinset.card
    nlinarith
  | some hB =>
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hd1 := dijkstra_pos_boundary_mul hfin hR (posAdjList R) (posAdjList_length_le R)
      (fun b => (hB b.1 - minBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR)).toNat)
    have hd2 := dijkstra_pos_boundary_mul hfin hR (revPosAdjList R) (revPosAdjList_length_le R)
      (fun b => (maxBoundaryHeight hB (bVerts hfin) (defaultBVert hfin hR) - hB b.1).toNat)
    have hmul : ∀ c : ℕ, c * bFin.card * hfin.toFinset.card =
        c * (bFin.card * hfin.toFinset.card) := fun c => Nat.mul_assoc c _ _
    change _ ≤ _ at hd1 hd2
    rw [hmul 4748] at hd1 hd2
    rw [Nat.mul_assoc 9600]
    have hlin : ((rVerts hfin).length + 2 * (bVerts hfin).length) + (bVerts hfin).length +
        16 * bFin.card ≤ 26 * (bFin.card * hfin.toFinset.card) := by nlinarith
    split_ifs <;> simp only [TimeM.time_bind, TimeM.time_pure, add_zero] <;>
      (try split_ifs) <;> (try simp only [TimeM.time_pure, add_zero]) <;> linarith

/-- Whenever `computeExtremalHeights` returns `some E`, its gap bound equals `|∂R|`. -/
theorem computeExtremalHeights_gapBound {R : Region} (hfin : R.IsFinite)
    (hR : R.IsSimplyConnected) {E : ExtremalHeights R}
    (h : (computeExtremalHeights hfin hR).ret = some E) :
    E.gapBound = (R.boundaryEdges_finite_of_isFinite hfin).toFinset.card := by
  classical
  unfold computeExtremalHeights at h
  dsimp only at h
  simp only [TimeM.ret_bind] at h
  cases hbres : (computeBoundaryHeights hfin hR).ret with
  | none => simp [hbres] at h
  | some hB =>
    simp only [hbres, TimeM.ret_bind] at h
    split_ifs at h with hok
    · simp only [TimeM.ret_pure, reduceCtorEq] at h
    · simp only [TimeM.ret_bind] at h
      split_ifs at h with hE
      · simp only [TimeM.ret_pure, Option.some.injEq] at h
        rw [← h]
      · simp only [TimeM.ret_pure, reduceCtorEq] at h

end Papers.arxiv_2603_02476
