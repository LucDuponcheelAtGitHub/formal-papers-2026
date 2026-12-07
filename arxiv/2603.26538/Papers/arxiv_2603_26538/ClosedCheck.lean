module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2603_26538.Syncpoints
public import Papers.arxiv_2603_26538.VertexPaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Reachability Precomputation and Algorithm 4 (`ClosedCheck`, `alg:closedcheck`)

This module formalizes the topological-sweep reachability precomputation (`precomputeReachTimed`,
`main.tex:672-680`) and Algorithm 4 (`ClosedCheck`, `closedCheckTimed`, `main.tex:500-521,
701-706`) of Ulrich Vogl and Markus Siegle, *Finding Minimal Clusters in st-DAGs*
(`arXiv:2603.26538`).

## Main results

* `Papers.arxiv_2603_26538.StDAG.precomputeReachTimed_spec` and `precomputeReachTimed_time_le`:
  exactness and `O(n²)` complexity of neighborhood/reachability table precomputation.
* `Papers.arxiv_2603_26538.StDAG.closedCheckTimed_sound`, `closedCheckTimed_complete`, and
  `closedCheckTimed_time_le`: soundness, completeness, and `O(n²)` complexity of Algorithm 4.
-/

public section

namespace Papers.arxiv_2603_26538

open Cslib.Algorithms.Lean

namespace StDAG

variable {V : Type*} [Fintype V]

/-! ### Forward and backward reachability sets (`FwReach`, `BwReach`) -/

/-- Forward reachability set `FwReach(u)` of a single vertex `u`. -/
noncomputable def fwReach (G : StDAG V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V ↦ G.Reaches u v)

/-- Membership in `fwReach`. -/
@[simp]
theorem mem_fwReach (G : StDAG V) (u v : V) : v ∈ G.fwReach u ↔ G.Reaches u v := by
  classical
  simp [fwReach]

/-- Backward reachability set `BwReach(v)` of a single vertex `v`. -/
noncomputable def bwReach (G : StDAG V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u : V ↦ G.Reaches u v)

/-- Membership in `bwReach`. -/
@[simp]
theorem mem_bwReach (G : StDAG V) (u v : V) : u ∈ G.bwReach v ↔ G.Reaches u v := by
  classical
  simp [bwReach]

/-- Forward reachability set `FwReach(S) = ⋃_{u ∈ S} FwReach(u)` of a vertex set `S`. -/
noncomputable def fwReachSet (G : StDAG V) (S : Finset V) : Finset V := by
  classical
  exact S.biUnion G.fwReach

/-- Membership in `fwReachSet`. -/
@[simp]
theorem mem_fwReachSet (G : StDAG V) (S : Finset V) (v : V) :
    v ∈ G.fwReachSet S ↔ ∃ u ∈ S, G.Reaches u v := by
  classical
  simp [fwReachSet]

/-- Backward reachability set `BwReach(S) = ⋃_{v ∈ S} BwReach(v)` of a vertex set `S`. -/
noncomputable def bwReachSet (G : StDAG V) (S : Finset V) : Finset V := by
  classical
  exact S.biUnion G.bwReach

/-- Membership in `bwReachSet`. -/
@[simp]
theorem mem_bwReachSet (G : StDAG V) (S : Finset V) (u : V) :
    u ∈ G.bwReachSet S ↔ ∃ v ∈ S, G.Reaches u v := by
  classical
  simp [bwReachSet]

/-- Precomputed neighborhood and reachability tables (`Pred`, `Succ`, `FwReach`, `BwReach`)
for `G` (`main.tex:672-679`). -/
structure ReachTables (V : Type*) where
  /-- Immediate predecessor sets `Pred(v)`. -/
  pred : V → Finset V
  /-- Immediate successor sets `Succ(v)`. -/
  succ : V → Finset V
  /-- Forward reachability sets `FwReach(v)`. -/
  fwReach : V → Finset V
  /-- Backward reachability sets `BwReach(v)`. -/
  bwReach : V → Finset V

/-- Single reverse-topological-sweep step computing `FwReach(u) = {u} ∪ ⋃_{v ∈ Succ(u)} FwReach(v)`
(`main.tex:674-676`), charging `1 + |Succ(u)|` symbolic set operations. -/
private noncomputable def fwSweepStep [DecidableEq V] (G : StDAG V) (u : V)
    (fw : V → Finset V) : TimeM ℕ (V → Finset V) :=
  ⟨fun w ↦ if w = u then insert u ((G.succSet u).biUnion fw) else fw w,
    1 + (G.succSet u).card⟩

/-- Reverse topological sweep computing `FwReach` for all vertices in `vs`. -/
private noncomputable def fwSweep [DecidableEq V] (G : StDAG V) :
    List V → (V → Finset V) → TimeM ℕ (V → Finset V)
  | [], fw => pure fw
  | u :: us, fw => do
    let fw' ← G.fwSweepStep u fw
    G.fwSweep us fw'

/-- Single forward-topological-sweep step computing `BwReach(v) = {v} ∪ ⋃_{u ∈ Pred(v)} BwReach(u)`
(`main.tex:677-678`), charging `1 + |Pred(v)|` symbolic set operations. -/
private noncomputable def bwSweepStep [DecidableEq V] (G : StDAG V) (v : V)
    (bw : V → Finset V) : TimeM ℕ (V → Finset V) :=
  ⟨fun w ↦ if w = v then insert v ((G.predSet v).biUnion bw) else bw w,
    1 + (G.predSet v).card⟩

/-- Forward topological sweep computing `BwReach` for all vertices in `vs`. -/
private noncomputable def bwSweep [DecidableEq V] (G : StDAG V) :
    List V → (V → Finset V) → TimeM ℕ (V → Finset V)
  | [], bw => pure bw
  | v :: vs, bw => do
    let bw' ← G.bwSweepStep v bw
    G.bwSweep vs bw'

private theorem fwReach_eq_insert_biUnion [DecidableEq V] (G : StDAG V) (u : V) :
    G.fwReach u = insert u ((G.succSet u).biUnion G.fwReach) := by
  ext w; simp only [mem_fwReach, Finset.mem_insert, Finset.mem_biUnion, mem_succSet]
  exact ⟨fun h ↦ by rcases Relation.ReflTransGen.cases_head h with rfl | ⟨v, h1, h2⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨v, h1, h2⟩,
    fun h ↦ by
      rcases h with rfl | ⟨v, h1, h2⟩
      · exact .refl
      · exact .head h1 h2⟩

private theorem bwReach_eq_insert_biUnion [DecidableEq V] (G : StDAG V) (v : V) :
    G.bwReach v = insert v ((G.predSet v).biUnion G.bwReach) := by
  ext u; simp only [mem_bwReach, Finset.mem_insert, Finset.mem_biUnion, mem_predSet]
  exact ⟨fun h ↦ by rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨w, h1, h2⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨w, h2, h1⟩,
    fun h ↦ by
      rcases h with rfl | ⟨w, h1, h2⟩
      · exact .refl
      · exact .tail h2 h1⟩

private theorem fwSweep_invariant [DecidableEq V] (G : StDAG V) [DecidableRel G.digraph.Adj]
    (htopo : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder
      (digraphAdjList G.digraph) (dagTopoOrder G.digraph)) :
    ∀ (revPref revSuf : List V) (fw : V → Finset V),
      (dagTopoOrder G.digraph).reverse = revPref ++ revSuf →
      (∀ w ∈ revPref, fw w = G.fwReach w) →
      (∀ w ∈ revPref ++ revSuf, (G.fwSweep revSuf fw).ret w = G.fwReach w) ∧
      (G.fwSweep revSuf fw).time = (revSuf.map (fun u ↦ 1 + (G.succSet u).card)).sum := by
  intro revPref revSuf; induction revSuf generalizing revPref with
  | nil => intro fw _ hinv; exact ⟨fun w hw ↦ hinv w (by simpa using hw), by simp [fwSweep]⟩
  | cons u us ih =>
    intro fw heq hinv
    have hnd : (revPref ++ u :: us).Nodup := heq ▸ (List.nodup_reverse.2 htopo.nodup)
    have hu_not_pref : u ∉ revPref :=
      fun hu ↦ (List.nodup_append.1 hnd).2.2 u hu u List.mem_cons_self rfl
    have hsucc_in_pref : ∀ v ∈ G.succSet u, v ∈ revPref := by
      intro v hv; rw [G.mem_succSet] at hv
      have hlt := idxOf_lt_of_adj htopo hv
      have hrev : dagTopoOrder G.digraph = us.reverse ++ u :: revPref.reverse := by
        simpa [List.reverse_reverse, List.append_assoc] using congrArg List.reverse heq
      have hvm : v ∈ (dagTopoOrder G.digraph).reverse := List.mem_reverse.2 (htopo.mem v)
      rw [heq, List.mem_append, List.mem_cons] at hvm
      rcases hvm with hvp | hvu | hvus
      · exact hvp
      · exact absurd (hvu ▸ hv) (G.not_adj_self u)
      · have hvr : v ∈ us.reverse := List.mem_reverse.2 hvus
        have h1 : (dagTopoOrder G.digraph).idxOf v < us.reverse.length := by
          rw [hrev, List.idxOf_append_of_mem hvr]; exact List.idxOf_lt_length_iff.2 hvr
        have huns : u ∉ us.reverse := by
          have hnd' : (us.reverse ++ u :: revPref.reverse).Nodup := hrev ▸ htopo.nodup
          exact fun hu ↦ (List.nodup_append.1 hnd').2.2 u hu u List.mem_cons_self rfl
        have h2 : (dagTopoOrder G.digraph).idxOf u = us.reverse.length := by
          rw [hrev, List.idxOf_append_of_notMem huns, List.idxOf_cons_self]; omega
        omega
    let fw' := (G.fwSweepStep u fw).ret
    have hfw'_inv : ∀ w ∈ revPref ++ [u], fw' w = G.fwReach w := by
      intro w hw; rw [List.mem_append, List.mem_singleton] at hw
      rcases hw with hwp | rfl
      · have hwu : w ≠ u := fun h ↦ hu_not_pref (h ▸ hwp)
        simpa [fw', fwSweepStep, hwu] using hinv w hwp
      · have hbi : (G.succSet w).biUnion fw = (G.succSet w).biUnion G.fwReach :=
          Finset.biUnion_congr rfl fun v hv ↦ hinv v (hsucc_in_pref v hv)
        simpa [fw', fwSweepStep, hbi] using (G.fwReach_eq_insert_biUnion w).symm
    have hrec := ih (revPref ++ [u]) fw' (by simpa [List.append_assoc] using heq) hfw'_inv
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · simpa [fwSweep, TimeM.ret_bind] using hrec.1 w (by simpa [List.append_assoc] using hw)
    · simp only [fwSweep, TimeM.time_bind, List.map_cons, List.sum_cons]; rw [hrec.2]; rfl

private theorem bwSweep_invariant [DecidableEq V] (G : StDAG V) [DecidableRel G.digraph.Adj]
    (htopo : Cslib.Algorithms.Lean.DFS.IsTopologicalOrder
      (digraphAdjList G.digraph) (dagTopoOrder G.digraph)) :
    ∀ (pref suf : List V) (bw : V → Finset V),
      dagTopoOrder G.digraph = pref ++ suf →
      (∀ w ∈ pref, bw w = G.bwReach w) →
      (∀ w ∈ pref ++ suf, (G.bwSweep suf bw).ret w = G.bwReach w) ∧
      (G.bwSweep suf bw).time = (suf.map (fun v ↦ 1 + (G.predSet v).card)).sum := by
  intro pref suf; induction suf generalizing pref with
  | nil => intro bw _ hinv; exact ⟨fun w hw ↦ hinv w (by simpa using hw), by simp [bwSweep]⟩
  | cons v vs ih =>
    intro bw heq hinv
    have hnd : (pref ++ v :: vs).Nodup := heq ▸ htopo.nodup
    have hv_not_pref : v ∉ pref :=
      fun hv ↦ (List.nodup_append.1 hnd).2.2 v hv v List.mem_cons_self rfl
    have hpred_in_pref : ∀ u ∈ G.predSet v, u ∈ pref := by
      intro u hu; rw [G.mem_predSet] at hu
      have hlt := idxOf_lt_of_adj htopo hu
      have hum : u ∈ dagTopoOrder G.digraph := htopo.mem u
      rw [heq, List.mem_append] at hum
      rcases hum with hup | huvs
      · exact hup
      · have hunp : u ∉ pref := fun h ↦ (List.nodup_append.1 hnd).2.2 u h u huvs rfl
        have h1 : (dagTopoOrder G.digraph).idxOf v = pref.length := by
          rw [heq, List.idxOf_append_of_notMem hv_not_pref, List.idxOf_cons_self]; omega
        have h2 : pref.length ≤ (dagTopoOrder G.digraph).idxOf u := by
          rw [heq, List.idxOf_append_of_notMem hunp]; omega
        omega
    let bw' := (G.bwSweepStep v bw).ret
    have hbw'_inv : ∀ w ∈ pref ++ [v], bw' w = G.bwReach w := by
      intro w hw; rw [List.mem_append, List.mem_singleton] at hw
      rcases hw with hwp | rfl
      · have hwv : w ≠ v := fun h ↦ hv_not_pref (h ▸ hwp)
        simpa [bw', bwSweepStep, hwv] using hinv w hwp
      · have hbi : (G.predSet w).biUnion bw = (G.predSet w).biUnion G.bwReach :=
          Finset.biUnion_congr rfl fun u hu ↦ hinv u (hpred_in_pref u hu)
        simpa [bw', bwSweepStep, hbi] using (G.bwReach_eq_insert_biUnion w).symm
    have hrec := ih (pref ++ [v]) bw' (by simpa [List.append_assoc] using heq) hbw'_inv
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · simpa [bwSweep, TimeM.ret_bind] using hrec.1 w (by simpa [List.append_assoc] using hw)
    · simp only [bwSweep, TimeM.time_bind, List.map_cons, List.sum_cons]; rw [hrec.2]; rfl

private theorem sum_succSet_card_eq (G : StDAG V) :
    ∑ u : V, (G.succSet u).card = G.edgeFinset.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := G.edgeFinset)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ (Finset.card_bij (fun e _ ↦ e.2)
    (fun e he ↦ (Finset.mem_filter.1 he).2 ▸
      (G.mem_succSet e.1 e.2).2 ((G.mem_edgeFinset e).1 (Finset.mem_filter.1 he).1))
    (fun _ h₁ _ h₂ h2 ↦ Prod.ext ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm)
      h2)
    (fun v hv ↦ ⟨(u, v), Finset.mem_filter.2
      ⟨(G.mem_edgeFinset (u, v)).2 ((G.mem_succSet u v).1 hv), rfl⟩, rfl⟩)).symm

private theorem sum_predSet_card_eq (G : StDAG V) :
    ∑ v : V, (G.predSet v).card = G.edgeFinset.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := G.edgeFinset)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ (Finset.mem_filter.1 he).2 ▸
      (G.mem_predSet e.1 e.2).2 ((G.mem_edgeFinset e).1 (Finset.mem_filter.1 he).1))
    (fun _ h₁ _ h₂ h1 ↦ Prod.ext h1
      ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm))
    (fun u hu ↦ ⟨(u, v), Finset.mem_filter.2
      ⟨(G.mem_edgeFinset (u, v)).2 ((G.mem_predSet u v).1 hu), rfl⟩, rfl⟩)).symm

/-- Iterative `Pred`/`Succ` adjacency-table builder over the edge list `es`, charging `1` op
per edge (`main.tex:672-679`). -/
private noncomputable def buildSuccPredLoop [DecidableEq V] :
    List (V × V) → (V → Finset V) × (V → Finset V) →
      TimeM ℕ ((V → Finset V) × (V → Finset V))
  | [], ps => pure ps
  | (u, v) :: es, (pred, succ) => do
    TimeM.tick 1
    let pred' := fun w ↦ if w = v then insert u (pred w) else pred w
    let succ' := fun w ↦ if w = u then insert v (succ w) else succ w
    buildSuccPredLoop es (pred', succ')

omit [Fintype V] in
private theorem buildSuccPredLoop_spec [DecidableEq V] (es : List (V × V))
    (pred succ : V → Finset V) :
    (∀ u v, u ∈ (buildSuccPredLoop es (pred, succ)).ret.1 v ↔
      u ∈ pred v ∨ (u, v) ∈ es) ∧
    (∀ u v, v ∈ (buildSuccPredLoop es (pred, succ)).ret.2 u ↔
      v ∈ succ u ∨ (u, v) ∈ es) ∧
    (buildSuccPredLoop es (pred, succ)).time = es.length := by
  induction es generalizing pred succ with
  | nil => simp [buildSuccPredLoop]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    have hrec := ih (fun w ↦ if w = b then insert a (pred w) else pred w)
      (fun w ↦ if w = a then insert b (succ w) else succ w)
    refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, ?_⟩
    · simp only [buildSuccPredLoop, TimeM.ret_bind, hrec.1 u v, List.mem_cons]
      split_ifs with hvb <;> simp [hvb, Prod.ext_iff]; tauto
    · simp only [buildSuccPredLoop, TimeM.ret_bind, hrec.2.1 u v, List.mem_cons]
      split_ifs with hua <;> simp [hua, Prod.ext_iff]; tauto
    · simp only [buildSuccPredLoop, TimeM.time_bind, TimeM.time_tick, hrec.2.2, List.length_cons]
      omega

/-- Precomputed reachability/neighborhood tables for `G` (`main.tex:672-679`):
computes `dagTopoOrder G.digraph` (`n + m` ops), builds `Pred`/`Succ` via `buildSuccPredLoop`
(`m` ops), and runs reverse and forward topological sweeps (`fwSweep` and `bwSweep`, `n + m`
symbolic set-union ops each, `main.tex:675-680`). -/
noncomputable def precomputeReachTimed (G : StDAG V) : TimeM ℕ (ReachTables V) := by
  classical
  exact do
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let topo := dagTopoOrder G.digraph
    TimeM.tick (n + m)
    let sp ← buildSuccPredLoop G.edgeFinset.toList (fun _ ↦ ∅, fun _ ↦ ∅)
    let fw ← G.fwSweep topo.reverse (fun _ ↦ ∅)
    let bw ← G.bwSweep topo (fun _ ↦ ∅)
    pure { pred := sp.1, succ := sp.2, fwReach := fw, bwReach := bw }

/-- Correctness of `precomputeReachTimed`: the computed tables equal `G.predSet`, `G.succSet`,
`G.fwReach`, and `G.bwReach`. -/
theorem precomputeReachTimed_spec (G : StDAG V) :
    (G.precomputeReachTimed).ret =
      { pred := G.predSet, succ := G.succSet, fwReach := G.fwReach, bwReach := G.bwReach } := by
  classical
  have htopo := isTopologicalOrder_dagTopoOrder G.digraph G.acyclic
  have hsp := buildSuccPredLoop_spec G.edgeFinset.toList (fun _ ↦ ∅) (fun _ ↦ ∅)
  have hpred_eq : (buildSuccPredLoop G.edgeFinset.toList (fun _ ↦ ∅, fun _ ↦ ∅)).ret.1 =
      G.predSet := by
    ext v u
    simp [hsp.1 u v, Finset.mem_toList, G.mem_edgeFinset, G.mem_predSet]
  have hsucc_eq : (buildSuccPredLoop G.edgeFinset.toList (fun _ ↦ ∅, fun _ ↦ ∅)).ret.2 =
      G.succSet := by
    ext u v
    simp [hsp.2.1 u v, Finset.mem_toList, G.mem_edgeFinset, G.mem_succSet]
  have hfw := G.fwSweep_invariant htopo [] (dagTopoOrder G.digraph).reverse (fun _ ↦ ∅) rfl
    (fun _ h ↦ by simp at h)
  have hbw := G.bwSweep_invariant htopo [] (dagTopoOrder G.digraph) (fun _ ↦ ∅) rfl
    (fun _ h ↦ by simp at h)
  have hfw_eq : (G.fwSweep (dagTopoOrder G.digraph).reverse (fun _ ↦ ∅)).ret = G.fwReach :=
    funext fun w ↦ hfw.1 w (by simp [htopo.mem w])
  have hbw_eq : (G.bwSweep (dagTopoOrder G.digraph) (fun _ ↦ ∅)).ret = G.bwReach :=
    funext fun w ↦ hbw.1 w (by simp [htopo.mem w])
  unfold precomputeReachTimed
  simp only [TimeM.ret_bind, TimeM.ret_pure, hpred_eq, hsucc_eq, hfw_eq, hbw_eq]

/-- Precomputation cost is bounded by `4 * n²` for every st-DAG (`O(n²)`). -/
theorem precomputeReachTimed_time_le_four (G : StDAG V) :
    (G.precomputeReachTimed).time ≤ 4 * (Fintype.card V) ^ 2 := by
  classical
  have htopo := isTopologicalOrder_dagTopoOrder G.digraph G.acyclic
  have hsp := buildSuccPredLoop_spec G.edgeFinset.toList (fun _ ↦ ∅) (fun _ ↦ ∅)
  have hfw := G.fwSweep_invariant htopo [] (dagTopoOrder G.digraph).reverse (fun _ ↦ ∅) rfl
    (fun _ h ↦ by simp at h)
  have hbw := G.bwSweep_invariant htopo [] (dagTopoOrder G.digraph) (fun _ ↦ ∅) rfl
    (fun _ h ↦ by simp at h)
  have huniv : (dagTopoOrder G.digraph).toFinset = Finset.univ := by
    ext v; simp [htopo.mem v]
  have huniv_rev : (dagTopoOrder G.digraph).reverse.toFinset = Finset.univ := by
    ext v; simp [htopo.mem v]
  have hfw_time : (G.fwSweep (dagTopoOrder G.digraph).reverse (fun _ ↦ ∅)).time =
      Fintype.card V + G.edgeFinset.card := by
    rw [hfw.2, ← List.sum_toFinset _ (List.nodup_reverse.2 htopo.nodup), huniv_rev,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_id, G.sum_succSet_card_eq]
  have hbw_time : (G.bwSweep (dagTopoOrder G.digraph) (fun _ ↦ ∅)).time =
      Fintype.card V + G.edgeFinset.card := by
    rw [hbw.2, ← List.sum_toFinset _ htopo.nodup, huniv, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id, G.sum_predSet_card_eq]
  have hm_n : G.edgeFinset.card + Fintype.card V ≤ (Fintype.card V) ^ 2 := by
    let diag : Finset (V × V) := Finset.univ.image (fun v : V ↦ (v, v))
    have hdisj : Disjoint G.edgeFinset diag := by
      rw [Finset.disjoint_left]
      intro e he hd
      rcases Finset.mem_image.1 hd with ⟨v, _, rfl⟩
      exact G.not_adj_self v ((G.mem_edgeFinset (v, v)).1 he)
    have hdiag_card : diag.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by cases h; rfl), Finset.card_univ]
    calc G.edgeFinset.card + Fintype.card V
        = (G.edgeFinset ∪ diag).card := by rw [Finset.card_union_of_disjoint hdisj, hdiag_card]
      _ ≤ Fintype.card (V × V) := Finset.card_le_univ _
      _ = (Fintype.card V) ^ 2 := by rw [Fintype.card_prod, sq]
  have htime_eq : (G.precomputeReachTimed).time =
      (Fintype.card V + G.edgeFinset.card) + G.edgeFinset.card +
      (Fintype.card V + G.edgeFinset.card) + (Fintype.card V + G.edgeFinset.card) := by
    unfold precomputeReachTimed
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, hsp.2.2,
      Finset.length_toList, hfw_time, hbw_time]
    omega
  rw [htime_eq]
  omega

/-- Precomputation cost is bounded by `7 * n²` for every st-DAG (`O(n²)`). -/
theorem precomputeReachTimed_time_le (G : StDAG V) :
    (G.precomputeReachTimed).time ≤ 7 * (Fintype.card V) ^ 2 :=
  le_trans G.precomputeReachTimed_time_le_four (Nat.mul_le_mul_right _ (by omega))

/-- Every call to `precomputeReachTimed` takes strictly positive time. -/
theorem precomputeReachTimed_time_pos (G : StDAG V) :
    0 < (G.precomputeReachTimed).time := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 G.nonempty_verts
  unfold precomputeReachTimed
  simp only [TimeM.time_bind, TimeM.time_tick]
  omega

/-! ### Algorithm 4 (`ClosedCheck`, `alg:closedcheck`, `main.tex:500-521`) -/

/-- The candidate vertex set `FwReach(Xset) ∩ BwReach(Yset)` inspected by `ClosedCheck`
(line 2 of Algorithm 4). -/
noncomputable def betweenVerts (G : StDAG V) (Xset Yset : Finset V) : Finset V := by
  classical
  exact G.fwReachSet Xset ∩ G.bwReachSet Yset

/-- Membership in `betweenVerts`. -/
@[simp]
theorem mem_betweenVerts (G : StDAG V) (Xset Yset : Finset V) (v : V) :
    v ∈ G.betweenVerts Xset Yset ↔
      (∃ x ∈ Xset, G.Reaches x v) ∧ (∃ y ∈ Yset, G.Reaches v y) := by
  classical
  simp [betweenVerts]

/-- Loop checking whether `adj v ⊆ target` for every `v` in a list of vertices
(lines 8–13 of Algorithm 4), charging `1 + |adj v|` ops per vertex until a failure is found. -/
private noncomputable def checkSubsetTimed {W : Type*} (adj : W → Finset W)
    (target : Finset W) : List W → TimeM ℕ Bool
  | [] => pure true
  | v :: vs => by
    classical
    exact do
      TimeM.tick (1 + (adj v).card)
      if adj v ⊆ target then checkSubsetTimed adj target vs else pure false

private theorem checkSubsetTimed_spec {W : Type*} (adj : W → Finset W)
    (target : Finset W) (vs : List W) :
    ((checkSubsetTimed adj target vs).ret = true ↔ ∀ v ∈ vs, adj v ⊆ target) ∧
    (checkSubsetTimed adj target vs).time ≤ (vs.map (fun v ↦ 1 + (adj v).card)).sum := by
  classical
  induction vs with
  | nil => simp [checkSubsetTimed]
  | cons v vs ih =>
    unfold checkSubsetTimed
    split_ifs with hsub
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.mem_cons,
        forall_eq_or_imp, List.map_cons, List.sum_cons]
      exact ⟨⟨fun h ↦ ⟨hsub, ih.1.1 h⟩, fun h ↦ ih.1.2 h.2⟩, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, List.mem_cons, forall_eq_or_imp, Bool.false_eq_true,
        false_iff, not_and, List.map_cons, List.sum_cons]
      exact ⟨fun h _ ↦ absurd h hsub, by omega⟩

/-- Iterative union of precomputed reachability sets over a vertex list `vs`, charging `n` ops
per vertex union (`main.tex:502-505, 703-706`). -/
private noncomputable def unionReachLoop {W : Type*} [Fintype W] [DecidableEq W]
    (reach : W → Finset W) : List W → Finset W → TimeM ℕ (Finset W)
  | [], acc => pure acc
  | v :: vs, acc => do
    TimeM.tick (Fintype.card W)
    unionReachLoop reach vs (acc ∪ reach v)

private theorem unionReachLoop_spec {W : Type*} [Fintype W] [DecidableEq W]
    (reach : W → Finset W) (vs : List W) (acc : Finset W) :
    (unionReachLoop reach vs acc).ret = acc ∪ vs.toFinset.biUnion reach ∧
    (unionReachLoop reach vs acc).time = vs.length * Fintype.card W := by
  induction vs generalizing acc with
  | nil => simp [unionReachLoop]
  | cons v vs ih =>
    have hrec := ih (acc ∪ reach v)
    simp only [unionReachLoop, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
      List.length_cons, hrec.1, hrec.2]
    refine ⟨?_, by ring⟩
    ext w
    simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro ((h | h) | ⟨a, ha, hwa⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, Or.inl rfl, h⟩
      · exact Or.inr ⟨a, Or.inr ha, hwa⟩
    · rintro (h | ⟨a, rfl | ha, hwa⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hwa)
      · exact Or.inr ⟨a, ha, hwa⟩

private def seqTimeM {α : Type*} {β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    TimeM ℕ β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

/-- **Algorithm 4 (`ClosedCheck`, `alg:closedcheck`, `main.tex:500-521`)** in `TimeM ℕ`
parameterized by precomputed `ReachTables`: iteratively builds `FwReach(Xset)` and
`BwReach(Yset)` via `unionReachLoop`, takes `VertexSet := FwReach(Xset) ∩ BwReach(Yset)`,
verifies nonemptiness, and checks `tables.pred` on `VertexSet \ Xset` and `tables.succ` on
`VertexSet \ Yset`. -/
noncomputable def closedCheckTimedWith (_G : StDAG V) (tables : ReachTables V)
    (Xset Yset : Finset V) : TimeM ℕ Bool := by
  classical
  exact
    seqTimeM (unionReachLoop tables.fwReach Xset.toList ∅) fun fwX ↦
    seqTimeM (unionReachLoop tables.bwReach Yset.toList ∅) fun bwY ↦
    let vertexSet : Finset V := fwX ∩ bwY
    do
      TimeM.tick (Fintype.card V + 1)
      if vertexSet = ∅ then pure false
      else
        let okPred ← checkSubsetTimed tables.pred vertexSet (vertexSet \ Xset).toList
        if okPred then checkSubsetTimed tables.succ vertexSet (vertexSet \ Yset).toList
        else pure false

/-- **Algorithm 4 (`ClosedCheck`, `alg:closedcheck`, `main.tex:500-521`)** in `TimeM ℕ`:
executes `closedCheckTimedWith` using the precomputed reachability tables of `G`. -/
noncomputable def closedCheckTimed (G : StDAG V) (Xset Yset : Finset V) : TimeM ℕ Bool :=
  G.closedCheckTimedWith (G.precomputeReachTimed).ret Xset Yset

/-- Equation lemma for `closedCheckTimed`. -/
theorem closedCheckTimed_eq (G : StDAG V) (Xset Yset : Finset V) :
    G.closedCheckTimed Xset Yset =
      G.closedCheckTimedWith (G.precomputeReachTimed).ret Xset Yset := by
  simp [closedCheckTimed]

/-- Exact Boolean specification of `closedCheckTimed`. -/
theorem closedCheckTimed_ret_eq_true_iff (G : StDAG V) (Xset Yset : Finset V) :
    (G.closedCheckTimed Xset Yset).ret = true ↔
      (G.betweenVerts Xset Yset).Nonempty ∧
      (∀ v ∈ G.betweenVerts Xset Yset, v ∉ Xset → G.predSet v ⊆ G.betweenVerts Xset Yset) ∧
      (∀ v ∈ G.betweenVerts Xset Yset, v ∉ Yset → G.succSet v ⊆ G.betweenVerts Xset Yset) := by
  classical
  unfold closedCheckTimed closedCheckTimedWith seqTimeM
  rw [G.precomputeReachTimed_spec]
  dsimp only
  have hfwX := (unionReachLoop_spec G.fwReach Xset.toList ∅).1
  have hbwY := (unionReachLoop_spec G.bwReach Yset.toList ∅).1
  simp only [Finset.toList_toFinset, Finset.empty_union] at hfwX hbwY
  have hvs : (unionReachLoop G.fwReach Xset.toList ∅).ret ∩
      (unionReachLoop G.bwReach Yset.toList ∅).ret = G.betweenVerts Xset Yset := by
    rw [hfwX, hbwY]; rfl
  rw [hvs, TimeM.ret_bind]
  split_ifs with hemp
  · simp [hemp]
  · have hne : (G.betweenVerts Xset Yset).Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
    have hpred := (checkSubsetTimed_spec G.predSet (G.betweenVerts Xset Yset)
      (G.betweenVerts Xset Yset \ Xset).toList).1
    have hsucc := (checkSubsetTimed_spec G.succSet (G.betweenVerts Xset Yset)
      (G.betweenVerts Xset Yset \ Yset).toList).1
    rw [TimeM.ret_bind]
    split_ifs with hok
    · rw [hsucc]
      refine ⟨fun h ↦ ⟨hne, fun v hv hnx ↦
          hpred.1 hok v (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hv, hnx⟩)),
        fun v hv hny ↦ h v (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hv, hny⟩))⟩,
        fun ⟨_, _, h⟩ v hv ↦
          let ⟨hvB, hny⟩ := Finset.mem_sdiff.1 (Finset.mem_toList.1 hv); h v hvB hny⟩
    · simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff, not_and]
      intro _ hpred_all _
      exact hok (hpred.2 fun v hv ↦
        let ⟨hvB, hnx⟩ := Finset.mem_sdiff.1 (Finset.mem_toList.1 hv); hpred_all v hvB hnx)

/-- **Runtime bound of Algorithm 4 (`ClosedCheck`, `main.tex:701-706`)**:
Every call to `closedCheckTimed` performs at most `8 * n²` elementary operations (`O(n²)`). -/
theorem closedCheckTimed_time_le (G : StDAG V) (Xset Yset : Finset V) :
    (G.closedCheckTimed Xset Yset).time ≤ 8 * (Fintype.card V) ^ 2 := by
  classical
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 G.nonempty_verts
  have hn_sq : Fintype.card V ≤ (Fintype.card V) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hXle : Xset.card ≤ Fintype.card V := Finset.card_le_univ Xset
  have hYle : Yset.card ≤ Fintype.card V := Finset.card_le_univ Yset
  have hfw_spec := unionReachLoop_spec G.fwReach Xset.toList ∅
  have hbw_spec := unionReachLoop_spec G.bwReach Yset.toList ∅
  have hfw_time : (unionReachLoop G.fwReach Xset.toList ∅).time ≤ (Fintype.card V) ^ 2 := by
    rw [hfw_spec.2, Finset.length_toList, sq]; exact Nat.mul_le_mul_right _ hXle
  have hbw_time : (unionReachLoop G.bwReach Yset.toList ∅).time ≤ (Fintype.card V) ^ 2 := by
    rw [hbw_spec.2, Finset.length_toList, sq]; exact Nat.mul_le_mul_right _ hYle
  have hsum_adj : ∀ (adj : V → Finset V) (S : Finset V),
      (S.toList.map (fun v ↦ 1 + (adj v).card)).sum ≤ 2 * (Fintype.card V) ^ 2 := by
    intro adj S
    have hsum_eq : (S.toList.map (fun v ↦ 1 + (adj v).card)).sum =
        S.card + ∑ v ∈ S, (adj v).card := by
      rw [← List.sum_toFinset _ (Finset.nodup_toList S), Finset.toList_toFinset,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id]
    have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hsum : ∑ v ∈ S, (adj v).card ≤ S.card * Fintype.card V :=
      (Finset.sum_le_sum fun v _ ↦ Finset.card_le_univ _).trans (by simp)
    have hmul : S.card * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_right _ hS
    have hsq : Fintype.card V * Fintype.card V = (Fintype.card V) ^ 2 := (sq _).symm
    omega
  set vs := (unionReachLoop G.fwReach Xset.toList ∅).ret ∩
    (unionReachLoop G.bwReach Yset.toList ∅).ret
  have hp := le_trans (checkSubsetTimed_spec G.predSet vs (vs \ Xset).toList).2
    (hsum_adj G.predSet (vs \ Xset))
  have hs := le_trans (checkSubsetTimed_spec G.succSet vs (vs \ Yset).toList).2
    (hsum_adj G.succSet (vs \ Yset))
  dsimp only [vs] at hp hs
  unfold closedCheckTimed closedCheckTimedWith seqTimeM
  rw [G.precomputeReachTimed_spec]; dsimp only
  simp only [TimeM.time_bind, TimeM.time_tick]
  split_ifs
  · simp only [TimeM.time_pure]; omega
  · simp only [TimeM.time_bind]
    split_ifs
    · omega
    · simp only [TimeM.time_pure]; omega

/-- **Soundness of Algorithm 4 (`ClosedCheck`)**:
If `Xset` is a set of in-twins, `Yset` is a set of out-twins, `Disjoint Xset Yset`, every
vertex of `Xset` reaches `Yset` and every vertex of `Yset` is reached from `Xset`, and
`closedCheckTimed G Xset Yset` returns `true`, then `betweenVerts Xset Yset` is a cluster
with exact entry set `Xset` and exact exit set `Yset`. -/
theorem closedCheckTimed_sound (G : StDAG V) {Xset Yset : Finset V}
    (hXin : G.IsInTwins Xset) (hYout : G.IsOutTwins Yset) (hdisj : Disjoint Xset Yset)
    (hXY : ∀ x ∈ Xset, ∃ y ∈ Yset, G.Reaches x y)
    (hYX : ∀ y ∈ Yset, ∃ x ∈ Xset, G.Reaches x y)
    (hok : (G.closedCheckTimed Xset Yset).ret = true) :
    G.entrySet (G.betweenVerts Xset Yset) = Xset ∧
    G.exitSet (G.betweenVerts Xset Yset) = Yset ∧
    G.IsCluster (G.betweenVerts Xset Yset) := by
  set V' := G.betweenVerts Xset Yset
  rcases (G.closedCheckTimed_ret_eq_true_iff Xset Yset).1 hok with ⟨_, hpred, hsucc⟩
  have hXsub : Xset ⊆ V' := fun x hx ↦
    (G.mem_betweenVerts Xset Yset x).2 ⟨⟨x, hx, .refl⟩, hXY x hx⟩
  have hYsub : Yset ⊆ V' := fun y hy ↦
    (G.mem_betweenVerts Xset Yset y).2 ⟨hYX y hy, ⟨y, hy, .refl⟩⟩
  have hs_not_X : G.s ∉ Xset := by
    intro hs
    rcases Finset.exists_mem_ne (by have := hXin.two_le_card; omega : 1 < Xset.card) G.s with
      ⟨a, ha, hne⟩
    have hp := hXin.predSet_eq a ha G.s hs
    rw [G.predSet_source, G.predSet_eq_empty_iff] at hp
    exact hne hp
  have ht_not_Y : G.t ∉ Yset := by
    intro ht
    rcases Finset.exists_mem_ne (by have := hYout.two_le_card; omega : 1 < Yset.card) G.t with
      ⟨b, hb, hne⟩
    have hs := hYout.succSet_eq b hb G.t ht
    rw [G.succSet_target, G.succSet_eq_empty_iff] at hs
    exact hne hs
  have hAeq : G.entrySet V' = Xset := by
    ext v
    rw [G.mem_entrySet]
    constructor
    · rintro ⟨hvV, ⟨u, huV, huv⟩ | rfl⟩
      · by_contra hvX
        exact huV (hpred v hvV hvX ((G.mem_predSet u v).2 huv))
      · rcases ((G.mem_betweenVerts Xset Yset G.s).1 hvV).1 with ⟨x, hxX, hxs⟩
        rcases Relation.ReflTransGen.cases_tail hxs with rfl | ⟨w, _, hws⟩
        · exact absurd hxX hs_not_X
        · exact absurd hws (G.not_adj_source w)
    · intro hvX
      refine ⟨hXsub hvX, Or.inl ?_⟩
      have hvs : v ≠ G.s := fun heq ↦ hs_not_X (heq ▸ hvX)
      rcases G.exists_pred_of_ne_source hvs with ⟨u, huv⟩
      refine ⟨u, ?_, huv⟩
      intro huV
      rcases ((G.mem_betweenVerts Xset Yset u).1 huV).1 with ⟨x, hxX, hxu⟩
      have hux : G.Adj u x := by
        rw [← G.mem_predSet, hXin.predSet_eq x hxX v hvX, G.mem_predSet]
        exact huv
      exact G.acyclic.irrefl x (Relation.TransGen.tail' hxu hux)
  have hBeq : G.exitSet V' = Yset := by
    ext v
    rw [G.mem_exitSet]
    constructor
    · rintro ⟨hvV, ⟨w, hwV, hvw⟩ | rfl⟩
      · by_contra hvY
        exact hwV (hsucc v hvV hvY ((G.mem_succSet v w).2 hvw))
      · rcases ((G.mem_betweenVerts Xset Yset G.t).1 hvV).2 with ⟨y, hyY, hty⟩
        rcases Relation.ReflTransGen.cases_head hty with rfl | ⟨w, htw, _⟩
        · exact absurd hyY ht_not_Y
        · exact absurd htw (G.not_adj_target w)
    · intro hvY
      refine ⟨hYsub hvY, Or.inl ?_⟩
      have hvt : v ≠ G.t := fun heq ↦ ht_not_Y (heq ▸ hvY)
      rcases G.exists_succ_of_ne_target hvt with ⟨w, hvw⟩
      refine ⟨w, ?_, hvw⟩
      intro hwV
      rcases ((G.mem_betweenVerts Xset Yset w).1 hwV).2 with ⟨y, hyY, hwy⟩
      have hyw : G.Adj y w := by
        rw [← G.mem_succSet, hYout.succSet_eq y hyY v hvY, G.mem_succSet]
        exact hvw
      exact G.acyclic.irrefl y (Relation.TransGen.head' hyw hwy)
  refine ⟨hAeq, hBeq, ⟨?_, ?_, ?_⟩⟩
  · rw [hAeq, hBeq]; exact hdisj
  · rw [hAeq]; exact hXin
  · rw [hBeq]; exact hYout

/-- **Completeness of Algorithm 4 (`ClosedCheck`)**:
In any non-redundant st-DAG, every cluster `V'` with entry set `A` and exit set `B` satisfies
`V' = FwReach(A) ∩ BwReach(B)` and passes `closedCheckTimed G A B`. -/
theorem closedCheckTimed_complete (G : StDAG V) (hnr : G.IsNonRedundant) {V' : Finset V}
    (hC : G.IsCluster V') :
    V' = G.betweenVerts (G.entrySet V') (G.exitSet V') ∧
    (G.closedCheckTimed (G.entrySet V') (G.exitSet V')).ret = true := by
  set A := G.entrySet V'
  set B := G.exitSet V'
  have hVeq : V' = G.betweenVerts A B := by
    ext w
    rw [G.mem_betweenVerts]
    constructor
    · intro hw
      exact ⟨G.exists_entry_reaches V' hw, G.exists_exit_reaches V' hw⟩
    · rintro ⟨⟨a, ha, haw⟩, ⟨b, hb, hwb⟩⟩
      by_contra hwV
      have hex_enter : ∀ x : V, x ∉ V' → G.Reaches x b → ∃ a' ∈ A, G.StrictReaches x a' := by
        intro x hxV hxb
        refine G.wellFounded_strictReaches_rev.induction
          (C := fun z ↦ z ∉ V' → G.Reaches z b → ∃ a' ∈ A, G.StrictReaches z a')
          x (fun z ih hzV hzb ↦ ?_) hxV hxb
        rcases Relation.ReflTransGen.cases_head hzb with rfl | ⟨y, hzy, hyb⟩
        · exact absurd (G.exitSet_subset V' hb) hzV
        · by_cases hyV : y ∈ V'
          · exact ⟨y, (G.mem_entrySet V' y).2 ⟨hyV, Or.inl ⟨z, hzV, hzy⟩⟩, .single hzy⟩
          · rcases ih y (.single hzy) hyV hyb with ⟨a', ha', hya'⟩
            exact ⟨a', ha', Relation.TransGen.head hzy hya'⟩
      rcases hex_enter w hwV hwb with ⟨a', ha', hwa'⟩
      have haa' : G.StrictReaches a a' := Relation.TransGen.trans_right haw hwa'
      have ha's : a' ≠ G.s := fun heq ↦ hC.source_notMem (heq ▸ G.entrySet_subset V' ha')
      rcases G.exists_pred_of_ne_source ha's with ⟨p, hpa'⟩
      have hpa : G.Adj p a := by
        rw [← G.mem_predSet, hC.entry_inTwins.predSet_eq a ha a' ha', G.mem_predSet]
        exact hpa'
      exact (G.isNonRedundant_iff.1 hnr) (p, a')
        ((G.isRedundantEdge_iff_exists_mid p a').2 ⟨hpa', a, hpa, haa'⟩)
  refine ⟨hVeq, (G.closedCheckTimed_ret_eq_true_iff A B).2 ⟨?_, ?_, ?_⟩⟩
  · rw [← hVeq]
    have h4 := hC.four_le_card
    exact Finset.card_pos.1 (by omega)
  · intro v hv hvA u hu
    rw [← hVeq] at hv ⊢
    by_contra huV
    exact hvA ((G.mem_entrySet V' v).2 ⟨hv, Or.inl ⟨u, huV, (G.mem_predSet u v).1 hu⟩⟩)
  · intro v hv hvB w hw
    rw [← hVeq] at hv ⊢
    by_contra hwV
    exact hvB ((G.mem_exitSet V' v).2 ⟨hv, Or.inl ⟨w, hwV, (G.mem_succSet v w).1 hw⟩⟩)

end StDAG

end Papers.arxiv_2603_26538
