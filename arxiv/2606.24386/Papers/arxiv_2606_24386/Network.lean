module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf van Lieshout, Bart van Rossum, "Line
   Planning at Scale: Models, Methods, and Insights", arXiv:2606.24386,
   https://arxiv.org/abs/2606.24386v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.Network.MinCostFlow
import Mathlib.Tactic.Positivity

/-!
# Public Transport, Change-and-Go, and Direction-Expanded Networks

Core network carriers for *Line Planning at Scale: Models, Methods, and Insights*
(`arXiv:2606.24386`, Sections 3 and 4):

## Main declarations

- `DirectedLine G`: candidate transit lines as nonempty simple directed paths in the undirected
  public transport network `G : SimpleGraph S`.
- `LinePlanningInstance S L OD`: complete line planning data (PTN graph, connection travel times
  and maximum frequencies, line pool with capacities and variable/fixed costs, budget, OD demand
  pairs with unserved penalties, and transfer penalty).
- `CGNVertex`, `CGNHom`, `cgnArcTime`, `cgnRouteTime`: the change-and-go network (CGN) built over
  `TauCeti.ArrowWalk` and `TauCeti.SimplePath`.
- `DPTNVertex`, `DPTNHom`, `IsDPTNRoute`, `dptnArcTime`, `dptnLines`, `dptnRouteTime`: the
  direction-expanded PTN (DPTN) built over `TauCeti.ArrowWalk` and `TauCeti.SimplePath`.

## Source correspondence

- `Sections/3Formulation.tex` (Section 3, Figure `fig:ptn-cgn`): `DirectedLine`,
  `LinePlanningInstance`, `maxLineFreq`, `linesOnEdge`, `CGNVertex`, `CGNHom`, `cgnArcTime`,
  `cgnRouteTime`.
- `Sections/4Models.tex` (Section 4.2, Figure `fig:dptn`): `DPTNVertex`,
  `DPTNHom`, `IsDPTNRoute`, `dptnLines`, `dptnArcTime`, `dptnRouteTime`.

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2606_24386

open Finset

universe u v w

/-! ### Candidate directed lines in the PTN -/

/-- A candidate directed line in an undirected PTN `G : SimpleGraph S`: a nonempty simple
directed path from `src` to `dst`. -/
@[ext]
structure DirectedLine {S : Type u} (G : SimpleGraph S) where
  /-- Origin terminal station of the line. -/
  src : S
  /-- Destination terminal station of the line. -/
  dst : S
  /-- Underlying simple path in the PTN. -/
  path : G.Path src dst
  /-- Every line traverses at least one connection. -/
  nonempty : 0 < (path : G.Walk src dst).length

namespace DirectedLine

variable {S : Type u} {G : SimpleGraph S}

/-- Underlying `SimpleGraph.Walk` of a directed line. -/
def walk (ℓ : DirectedLine G) : G.Walk ℓ.src ℓ.dst := ℓ.path

theorem walk_def (ℓ : DirectedLine G) : ℓ.walk = (ℓ.path : G.Walk ℓ.src ℓ.dst) := rfl

/-- Ordered list of stations visited by `ℓ`. -/
def support (ℓ : DirectedLine G) : List S := ℓ.walk.support

theorem support_def (ℓ : DirectedLine G) : ℓ.support = ℓ.walk.support := rfl

/-- Ordered list of directed connections (`G.Dart`) traversed by `ℓ`. -/
def darts (ℓ : DirectedLine G) : List G.Dart := ℓ.walk.darts

theorem darts_def (ℓ : DirectedLine G) : ℓ.darts = ℓ.walk.darts := rfl

/-- Ordered list of undirected PTN connections traversed by `ℓ`. -/
def edges (ℓ : DirectedLine G) : List (Sym2 S) := ℓ.walk.edges

theorem edges_def (ℓ : DirectedLine G) : ℓ.edges = ℓ.walk.edges := rfl

/-- Predicate expressing that line `ℓ` traverses undirected connection `c`. -/
def usesEdge (ℓ : DirectedLine G) (c : G.edgeSet) : Prop := c.1 ∈ ℓ.edges

theorem usesEdge_def (ℓ : DirectedLine G) (c : G.edgeSet) : ℓ.usesEdge c = (c.1 ∈ ℓ.edges) := rfl

instance instDecidableUsesEdge [DecidableEq S] (ℓ : DirectedLine G) :
    DecidablePred ℓ.usesEdge :=
  fun c ↦ inferInstanceAs (Decidable (c.1 ∈ ℓ.edges))

theorem support_nodup (ℓ : DirectedLine G) : ℓ.support.Nodup := ℓ.path.nodup_support

theorem edges_nodup (ℓ : DirectedLine G) : ℓ.edges.Nodup := ℓ.path.isTrail.edges_nodup

theorem darts_nodup (ℓ : DirectedLine G) : ℓ.darts.Nodup :=
  SimpleGraph.Walk.darts_nodup_of_support_nodup ℓ.support_nodup

theorem length_pos (ℓ : DirectedLine G) : 0 < ℓ.walk.length := ℓ.nonempty

theorem darts_ne_nil (ℓ : DirectedLine G) : ℓ.darts ≠ [] := by
  intro h
  have hlen : ℓ.walk.length = 0 := by
    have := congrArg List.length h
    simpa [darts_def] using this
  have hpos := ℓ.length_pos
  omega

theorem edges_ne_nil (ℓ : DirectedLine G) : ℓ.edges ≠ [] := by
  intro h
  have hlen : ℓ.walk.length = 0 := by
    have := congrArg List.length h
    simpa [edges_def] using this
  have hpos := ℓ.length_pos
  omega

theorem fst_mem_support_of_mem_darts {ℓ : DirectedLine G} {d : G.Dart} (hd : d ∈ ℓ.darts) :
    d.fst ∈ ℓ.support :=
  SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts ℓ.walk hd

theorem snd_mem_support_of_mem_darts {ℓ : DirectedLine G} {d : G.Dart} (hd : d ∈ ℓ.darts) :
    d.snd ∈ ℓ.support :=
  (SimpleGraph.Walk.mem_darts_iff_fst_snd_infix_support.mp hd).subset (by simp)

theorem edge_mem_edges_of_mem_darts {ℓ : DirectedLine G} {d : G.Dart} (hd : d ∈ ℓ.darts) :
    d.edge ∈ ℓ.edges :=
  SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd

theorem usesEdge_of_mem_darts {ℓ : DirectedLine G} {d : G.Dart} (hd : d ∈ ℓ.darts) :
    ℓ.usesEdge ⟨d.edge, d.edge_mem⟩ :=
  edge_mem_edges_of_mem_darts hd

theorem mem_darts_or_symm_of_usesEdge {ℓ : DirectedLine G} {c : G.edgeSet} (hc : ℓ.usesEdge c) :
    ∃ d ∈ ℓ.darts, d.edge = c.1 := by
  rw [usesEdge_def, edges_def, SimpleGraph.Walk.edges_eq_map_darts, List.mem_map] at hc
  exact hc

theorem symm_notMem_darts {ℓ : DirectedLine G} {d : G.Dart} (hd : d ∈ ℓ.darts) :
    d.symm ∉ ℓ.darts := by
  intro hsymm
  obtain ⟨i, hi, hid₁⟩ := List.mem_iff_getElem.mp (show d ∈ ℓ.walk.darts from hd)
  obtain ⟨j, hj, hid₂⟩ := List.mem_iff_getElem.mp (show d.symm ∈ ℓ.walk.darts from hsymm)
  have hi' : i < ℓ.walk.edges.length := by simpa using hi
  have hj' : j < ℓ.walk.edges.length := by simpa using hj
  have heq : ℓ.walk.edges[i]'hi' = ℓ.walk.edges[j]'hj' := by
    rw [SimpleGraph.Walk.getElem_edges_eq_edge_getElem_darts hi',
      SimpleGraph.Walk.getElem_edges_eq_edge_getElem_darts hj', hid₁, hid₂]
    simp
  have hij : i = j := by
    have hinj := List.nodup_iff_injective_getElem.mp ℓ.edges_nodup
    exact congrArg Fin.val (@hinj ⟨i, hi'⟩ ⟨j, hj'⟩ heq)
  subst hij
  exact d.symm_ne (hid₁.symm.trans hid₂).symm

theorem eq_of_mem_darts_fst_eq {ℓ : DirectedLine G} {d₁ d₂ : G.Dart}
    (h₁ : d₁ ∈ ℓ.darts) (h₂ : d₂ ∈ ℓ.darts) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  obtain ⟨i, hi, hid₁⟩ := List.mem_iff_getElem.mp (show d₁ ∈ ℓ.walk.darts from h₁)
  obtain ⟨j, hj, hid₂⟩ := List.mem_iff_getElem.mp (show d₂ ∈ ℓ.walk.darts from h₂)
  have hdl : ℓ.walk.support.dropLast.length = ℓ.walk.darts.length := by simp
  have hsi : ℓ.walk.support.dropLast[i]'(by omega) = d₁.fst := by
    rw [← hid₁, ℓ.walk.fst_darts_getElem hi]
  have hsj : ℓ.walk.support.dropLast[j]'(by omega) = d₂.fst := by
    rw [← hid₂, ℓ.walk.fst_darts_getElem hj]
  have hnd : ℓ.walk.support.dropLast.Nodup :=
    ℓ.support_nodup.sublist (List.dropLast_sublist _)
  have hij : i = j := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp [hsi, hsj, hfst]))
  subst hij
  exact hid₁.symm.trans hid₂

theorem eq_of_mem_darts_snd_eq {ℓ : DirectedLine G} {d₁ d₂ : G.Dart}
    (h₁ : d₁ ∈ ℓ.darts) (h₂ : d₂ ∈ ℓ.darts) (hsnd : d₁.snd = d₂.snd) : d₁ = d₂ := by
  obtain ⟨i, hi, hid₁⟩ := List.mem_iff_getElem.mp (show d₁ ∈ ℓ.walk.darts from h₁)
  obtain ⟨j, hj, hid₂⟩ := List.mem_iff_getElem.mp (show d₂ ∈ ℓ.walk.darts from h₂)
  have htl : ℓ.walk.support.tail.length = ℓ.walk.darts.length := by simp
  have hsi : ℓ.walk.support.tail[i]'(by omega) = d₁.snd := by
    rw [← hid₁, ℓ.walk.snd_darts_getElem hi]
  have hsj : ℓ.walk.support.tail[j]'(by omega) = d₂.snd := by
    rw [← hid₂, ℓ.walk.snd_darts_getElem hj]
  have hnd : ℓ.walk.support.tail.Nodup := ℓ.support_nodup.tail
  have hij : i = j := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp [hsi, hsj, hsnd]))
  subst hij
  exact hid₁.symm.trans hid₂

/-- Two consecutive darts `(d₁, d₂)` traversed by line `ℓ` through station `s`. -/
def ConsecutiveDarts (ℓ : DirectedLine G) (s : S) (d₁ d₂ : G.Dart) : Prop :=
  d₁ ∈ ℓ.darts ∧ d₂ ∈ ℓ.darts ∧ d₁.snd = s ∧ d₂.fst = s

lemma consecutiveDarts_def (ℓ : DirectedLine G) (s : S) (d₁ d₂ : G.Dart) :
    ℓ.ConsecutiveDarts s d₁ d₂ =
      (d₁ ∈ ℓ.darts ∧ d₂ ∈ ℓ.darts ∧ d₁.snd = s ∧ d₂.fst = s) := rfl

@[simp, grind =]
lemma consecutiveDarts_iff (ℓ : DirectedLine G) (s : S) (d₁ d₂ : G.Dart) :
    ℓ.ConsecutiveDarts s d₁ d₂ ↔
      d₁ ∈ ℓ.darts ∧ d₂ ∈ ℓ.darts ∧ d₁.snd = s ∧ d₂.fst = s := Iff.rfl

theorem consecutiveDarts_edge_ne {ℓ : DirectedLine G} {s : S} {d₁ d₂ : G.Dart}
    (h : ℓ.ConsecutiveDarts s d₁ d₂) : d₁.edge ≠ d₂.edge := by
  intro heq
  rcases SimpleGraph.dart_edge_eq_iff d₁ d₂ |>.mp heq with rfl | hsymm
  · exact d₁.fst_ne_snd (h.2.2.2.trans h.2.2.1.symm)
  · exact ℓ.symm_notMem_darts h.2.1 (hsymm ▸ h.1)

theorem length_support_le_two_mul_length (ℓ : DirectedLine G) :
    ℓ.support.length ≤ 2 * ℓ.walk.length := by
  rw [support_def, SimpleGraph.Walk.length_support]
  have hpos := ℓ.length_pos
  omega

theorem length_darts_le_card_edgeSet [Fintype G.edgeSet] (ℓ : DirectedLine G) :
    ℓ.darts.length ≤ Fintype.card G.edgeSet := by
  classical
  rw [darts_def, SimpleGraph.Walk.length_darts, ← SimpleGraph.Walk.length_edges, ← edges_def]
  have hsub : ℓ.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact ℓ.walk.edges_subset_edgeSet (List.mem_toFinset.mp he)
  calc
    ℓ.edges.length = ℓ.edges.toFinset.card := (List.toFinset_card_of_nodup ℓ.edges_nodup).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
    _ = Fintype.card G.edgeSet := G.edgeFinset_card

end DirectedLine

/-! ### Line planning problem instance -/

/-- Complete data of a passenger-oriented line planning problem on a finite PTN. -/
structure LinePlanningInstance (S : Type u) (L : Type v) (OD : Type w) where
  /-- Public transport network as an undirected graph on stations `S`. -/
  ptn : SimpleGraph S
  /-- Connection travel times `τ_c ≥ 0`. -/
  connTime : ptn.edgeSet → ℝ
  /-- Connection travel times are nonnegative. -/
  connTime_nonneg : ∀ c, 0 ≤ connTime c
  /-- Maximum service frequency `f_c ≥ 0` on each connection. -/
  maxFreq : ptn.edgeSet → ℝ
  /-- Maximum connection frequencies are nonnegative. -/
  maxFreq_nonneg : ∀ c, 0 ≤ maxFreq c
  /-- Candidate line pool `L` mapped to directed lines in `ptn`. -/
  line : L → DirectedLine ptn
  /-- Passenger capacity `κ_ℓ ≥ 0` per unit frequency of line `ℓ`. -/
  lineCap : L → ℝ
  /-- Line capacities are nonnegative. -/
  lineCap_nonneg : ∀ ℓ, 0 ≤ lineCap ℓ
  /-- Variable operating cost `c^V_ℓ ≥ 0` per unit frequency. -/
  varCost : L → ℝ
  /-- Variable costs are nonnegative. -/
  varCost_nonneg : ∀ ℓ, 0 ≤ varCost ℓ
  /-- Fixed activation cost `c^F_ℓ ≥ 0`. -/
  fixCost : L → ℝ
  /-- Fixed costs are nonnegative. -/
  fixCost_nonneg : ∀ ℓ, 0 ≤ fixCost ℓ
  /-- Total operating budget `B ≥ 0`. -/
  budget : ℝ
  /-- Operating budget is nonnegative. -/
  budget_nonneg : 0 ≤ budget
  /-- Origin station `o_k` of OD pair `k`. -/
  origin : OD → S
  /-- Destination station `d_k` of OD pair `k`. -/
  dest : OD → S
  /-- Each OD pair has distinct origin and destination. -/
  origin_ne_dest : ∀ k, origin k ≠ dest k
  /-- Passenger demand volume `v_k ≥ 0`. -/
  demand : OD → ℝ
  /-- Demand volumes are nonnegative. -/
  demand_nonneg : ∀ k, 0 ≤ demand k
  /-- Penalty `π_k ≥ 0` per unserved passenger. -/
  penalty : OD → ℝ
  /-- Unserved demand penalties are nonnegative. -/
  penalty_nonneg : ∀ k, 0 ≤ penalty k
  /-- Transfer penalty `σ ≥ 0` per line transfer. -/
  transferPenalty : ℝ
  /-- Transfer penalty is nonnegative. -/
  transferPenalty_nonneg : 0 ≤ transferPenalty

namespace LinePlanningInstance

section Basic

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Candidate lines traversing connection `c` (`\mathcal{L}(c)`). -/
def linesOnEdge [DecidableEq S] [Fintype L] (c : inst.ptn.edgeSet) : Finset L :=
  Finset.univ.filter fun ℓ ↦ (inst.line ℓ).usesEdge c

theorem mem_linesOnEdge_iff [DecidableEq S] [Fintype L] (c : inst.ptn.edgeSet) (ℓ : L) :
    ℓ ∈ inst.linesOnEdge c ↔ (inst.line ℓ).usesEdge c := by
  simp [linesOnEdge]

/-- Set of PTN connections traversed by line `ℓ`. -/
def lineEdgeFinset [DecidableEq S] [Fintype inst.ptn.edgeSet] (ℓ : L) :
    Finset inst.ptn.edgeSet :=
  Finset.univ.filter fun c ↦ (inst.line ℓ).usesEdge c

@[simp]
theorem mem_lineEdgeFinset_iff [DecidableEq S] [Fintype inst.ptn.edgeSet] (ℓ : L)
    (c : inst.ptn.edgeSet) :
    c ∈ inst.lineEdgeFinset ℓ ↔ (inst.line ℓ).usesEdge c := by
  simp [lineEdgeFinset]

theorem lineEdgeFinset_nonempty [DecidableEq S] [Fintype inst.ptn.edgeSet] (ℓ : L) :
    (inst.lineEdgeFinset ℓ).Nonempty := by
  cases h : (inst.line ℓ).darts with
  | nil => exact False.elim ((inst.line ℓ).darts_ne_nil h)
  | cons d ds =>
    refine ⟨⟨d.edge, d.edge_mem⟩, ?_⟩
    rw [mem_lineEdgeFinset_iff]
    exact DirectedLine.usesEdge_of_mem_darts (h ▸ List.mem_cons_self)

/-- Natural upper bound `\bar{f}_\ell = \min_{c \in \ell} f_c` on the frequency of line `ℓ`. -/
noncomputable def maxLineFreq [DecidableEq S] [Fintype inst.ptn.edgeSet] (ℓ : L) : ℝ :=
  (inst.lineEdgeFinset ℓ).inf' (inst.lineEdgeFinset_nonempty ℓ) inst.maxFreq

theorem maxLineFreq_def [DecidableEq S] [Fintype inst.ptn.edgeSet] (ℓ : L) :
    inst.maxLineFreq ℓ =
      (inst.lineEdgeFinset ℓ).inf' (inst.lineEdgeFinset_nonempty ℓ) inst.maxFreq := rfl

theorem le_maxLineFreq_iff [DecidableEq S] [Fintype inst.ptn.edgeSet] {ℓ : L} {r : ℝ} :
    r ≤ inst.maxLineFreq ℓ ↔ ∀ c ∈ inst.lineEdgeFinset ℓ, r ≤ inst.maxFreq c :=
  Finset.le_inf'_iff _ _

theorem maxLineFreq_le [DecidableEq S] [Fintype inst.ptn.edgeSet] {ℓ : L}
    {c : inst.ptn.edgeSet} (hc : (inst.line ℓ).usesEdge c) :
    inst.maxLineFreq ℓ ≤ inst.maxFreq c :=
  Finset.inf'_le _ ((inst.mem_lineEdgeFinset_iff ℓ c).mpr hc)

theorem maxLineFreq_nonneg [DecidableEq S] [Fintype inst.ptn.edgeSet] (ℓ : L) :
    0 ≤ inst.maxLineFreq ℓ := by
  rw [le_maxLineFreq_iff]
  intro c _
  exact inst.maxFreq_nonneg c

/-- Total travel time `\tau_r = \sum_{c \in r} \tau_c` of a simple path `r` in the PTN. -/
noncomputable def ptnPathTime {u v : S} (r : inst.ptn.Path u v) : ℝ := by
  classical
  exact ((r : inst.ptn.Walk u v).edges.map fun e ↦
    if h : e ∈ inst.ptn.edgeSet then inst.connTime ⟨e, h⟩ else 0).sum

theorem ptnPathTime_def {u v : S} (r : inst.ptn.Path u v) :
    inst.ptnPathTime r =
      (by classical
        exact ((r : inst.ptn.Walk u v).edges.map fun e ↦
          if h : e ∈ inst.ptn.edgeSet then inst.connTime ⟨e, h⟩ else 0).sum) := rfl

theorem ptnPathTime_nonneg {u v : S} (r : inst.ptn.Path u v) :
    0 ≤ inst.ptnPathTime r := by
  classical
  rw [ptnPathTime_def]
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨e, _, rfl⟩
  split_ifs with he
  · exact inst.connTime_nonneg ⟨e, he⟩
  · exact le_rfl

theorem ptnPathTime_eq_sum_darts {u v : S} (r : inst.ptn.Path u v) :
    inst.ptnPathTime r =
      ((r : inst.ptn.Walk u v).darts.map fun d ↦ inst.connTime ⟨d.edge, d.edge_mem⟩).sum := by
  classical
  rw [ptnPathTime_def, SimpleGraph.Walk.edges_eq_map_darts, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun d _ ↦ ?_)
  simp [d.edge_mem]

end Basic

end LinePlanningInstance

/-! ### Change-and-Go Network (CGN) -/

section CGN

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Vertices `\mathcal{V}` of the change-and-go network `G^{\text{CGN}}`: station nodes
`station s` and travel nodes `travel ℓ s hs`. -/
inductive CGNVertex : Type (max u v) where
  /-- Station node for boarding, alighting, and transferring at `s`. -/
  | station (s : S) : CGNVertex
  /-- Travel node `(ℓ, s)` for riding line `ℓ` at station `s`. -/
  | travel (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) : CGNVertex

/-- Equivalence between CGN vertices and station/travel-node disjoint union. -/
def cgnVertexEquiv :
    CGNVertex inst ≃ S ⊕ (Σ ℓ : L, { s : S // s ∈ (inst.line ℓ).support }) where
  toFun
    | .station s => .inl s
    | .travel ℓ s hs => .inr ⟨ℓ, ⟨s, hs⟩⟩
  invFun
    | .inl s => .station s
    | .inr ⟨ℓ, ⟨s, hs⟩⟩ => .travel ℓ s hs
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with s | ⟨ℓ, ⟨s, hs⟩⟩ <;> rfl

instance instDecidableEqCGNVertex [DecidableEq S] [DecidableEq L] :
    DecidableEq (CGNVertex inst) :=
  (cgnVertexEquiv inst).decidableEq

instance instFintypeCGNVertex [Fintype S] [DecidableEq S] [Fintype L] :
    Fintype (CGNVertex inst) :=
  Fintype.ofEquiv _ (cgnVertexEquiv inst).symm

/-- Directed arcs `\mathcal{A}` of the change-and-go network `G^{\text{CGN}}`:
running arcs along a line, boarding arcs `s → (ℓ, s)`, and alighting arcs `(ℓ, s) → s`. -/
def CGNHom : CGNVertex inst → CGNVertex inst → Type
  | .station s, .travel _ s' _ => PLift (s = s')
  | .travel _ s _, .station s' => PLift (s = s')
  | .travel ℓ s _, .travel ℓ' s' _ =>
      PLift (ℓ = ℓ' ∧ ∃ d ∈ (inst.line ℓ).darts, d.fst = s ∧ d.snd = s')
  | .station _, .station _ => PEmpty

namespace CGNHom

variable {inst}

/-- Boarding arc from station `s` to travel node `(ℓ, s)`. -/
def board (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    CGNHom inst (.station s) (.travel ℓ s hs) := ⟨rfl⟩

/-- Alighting arc from travel node `(ℓ, s)` to station `s`. -/
def alight (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    CGNHom inst (.travel ℓ s hs) (.station s) := ⟨rfl⟩

/-- Running arc from `(ℓ, d.fst)` to `(ℓ, d.snd)` along dart `d` of line `ℓ`. -/
def run (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    CGNHom inst
      (.travel ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd))
      (.travel ℓ d.snd (DirectedLine.snd_mem_support_of_mem_darts hd)) :=
  ⟨⟨rfl, d, hd, rfl, rfl⟩⟩

instance instSubsingleton (a b : CGNVertex inst) : Subsingleton (CGNHom inst a b) where
  allEq x y := by
    cases a <;> cases b <;> rcases x with ⟨hx⟩ <;> rcases y with ⟨hy⟩ <;> rfl

instance instDecidableEq (a b : CGNVertex inst) : DecidableEq (CGNHom inst a b) :=
  fun x y ↦ isTrue (Subsingleton.elim x y)

instance instFintype [DecidableEq S] [DecidableEq L] (a b : CGNVertex inst) :
    Fintype (CGNHom inst a b) := by
  classical
  cases a <;> cases b
  · exact inferInstanceAs (Fintype PEmpty)
  · exact inferInstanceAs (Fintype (PLift _))
  · exact inferInstanceAs (Fintype (PLift _))
  · exact inferInstanceAs (Fintype (PLift _))

/-- Predicate selecting running arcs `\mathcal{A}^R` of `G^{\text{CGN}}`. -/
def isRunning {a b : CGNVertex inst} (_ : CGNHom inst a b) : Prop :=
  match a, b with
  | .travel _ _ _, .travel _ _ _ => True
  | _, _ => False

instance instDecidableIsRunning {a b : CGNVertex inst} (e : CGNHom inst a b) :
    Decidable (isRunning e) := by
  cases a <;> cases b <;> dsimp only [isRunning] <;> infer_instance

/-- Predicate selecting transfer (boarding/alighting) arcs `\mathcal{A}^T` of `G^{\text{CGN}}`. -/
def isTransfer {a b : CGNVertex inst} (_ : CGNHom inst a b) : Prop :=
  match a, b with
  | .station _, .travel _ _ _ => True
  | .travel _ _ _, .station _ => True
  | _, _ => False

instance instDecidableIsTransfer {a b : CGNVertex inst} (e : CGNHom inst a b) :
    Decidable (isTransfer e) := by
  cases a <;> cases b <;> dsimp only [isTransfer] <;> infer_instance

theorem isRunning_or_isTransfer {a b : CGNVertex inst} (e : CGNHom inst a b) :
    isRunning e ∨ isTransfer e := by
  cases a <;> cases b
  · exact PEmpty.elim e
  · exact Or.inr trivial
  · exact Or.inr trivial
  · exact Or.inl trivial

/-- Line `\ell(a)` associated with a CGN travel-node arc (or running arc). -/
def arcLine : ∀ {a b : CGNVertex inst}, CGNHom inst a b → Option L
  | .travel ℓ _ _, .travel _ _ _, _ => some ℓ
  | _, _, _ => none

/-- PTN dart traversed by a CGN running arc. -/
noncomputable def arcDart {a b : CGNVertex inst} (e : CGNHom inst a b) :
    Option inst.ptn.Dart := by
  classical
  exact match a, b, e with
  | .travel ℓ _ _, .travel _ _ _, h => some (Classical.choose h.down.2)
  | _, _, _ => none

lemma arcDart_run (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    arcDart (run ℓ d hd) = some d := by
  classical
  dsimp [arcDart, run]
  congr 1
  have hspec := Classical.choose_spec (⟨d, hd, rfl, rfl⟩ : ∃ d' ∈ (inst.line ℓ).darts,
    d'.fst = d.fst ∧ d'.snd = d.snd)
  exact DirectedLine.eq_of_mem_darts_fst_eq hspec.1 hd hspec.2.1

@[simp] theorem isRunning_run (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    isRunning (run ℓ d hd) := trivial

@[simp] theorem not_isRunning_board (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    ¬ isRunning (board ℓ s hs) := by simp [isRunning]

@[simp] theorem not_isRunning_alight (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    ¬ isRunning (alight ℓ s hs) := by simp [isRunning]

@[simp] theorem arcLine_run (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    arcLine (run ℓ d hd) = some ℓ := rfl

@[simp] theorem arcLine_board (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    arcLine (board ℓ s hs) = none := rfl

@[simp] theorem arcLine_alight (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    arcLine (alight ℓ s hs) = none := rfl

/-- Any running CGN arc is uniquely realized as `CGNHom.run ℓ d hd` for a line `ℓ` and dart
`d ∈ (inst.line ℓ).darts`. -/
theorem exists_run_of_isRunning {a b : CGNVertex inst} (e : CGNHom inst a b)
    (he : isRunning e) :
    ∃ (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts),
      a = .travel ℓ d.fst (DirectedLine.fst_mem_support_of_mem_darts hd) ∧
      b = .travel ℓ d.snd (DirectedLine.snd_mem_support_of_mem_darts hd) ∧
      arcLine e = some ℓ ∧ arcDart e = some d := by
  cases a with
  | station _ => cases b <;> simp [isRunning] at he
  | travel ℓ s hs =>
    cases b with
    | station _ => simp [isRunning] at he
    | travel ℓ' s' hs' =>
      rcases e with ⟨⟨rfl, d, hd, rfl, rfl⟩⟩
      exact ⟨ℓ, d, hd, rfl, rfl, rfl, arcDart_run ℓ d hd⟩

end CGNHom

/-- CGN arc travel times `\tau_a`: running arcs carry connection travel time `\tau_c`, while
boarding and alighting arcs each carry `\sigma / 2` so that every transfer `(ℓ₁, s) → s → (ℓ₂, s)`
incurs `\sigma` and an `o → d` trip (`o ≠ d`) has `\tau_p = \sum_{a \in p} \tau_a - \sigma`. -/
noncomputable def cgnArcTime : TauCeti.Assignment (CGNHom inst) ℝ
  | .station _, .travel _ _ _, _ => inst.transferPenalty / 2
  | .travel _ _ _, .station _, _ => inst.transferPenalty / 2
  | .travel _ s _, .travel _ s' _, _h =>
      let _ : DecidableRel inst.ptn.Adj := Classical.decRel _
      if hadj : inst.ptn.Adj s s' then inst.connTime ⟨s(s, s'), hadj⟩ else 0
  | .station _, .station _, e => PEmpty.elim e

theorem cgnArcTime_nonneg {a b : CGNVertex inst} (e : CGNHom inst a b) :
    0 ≤ cgnArcTime inst e := by
  cases a <;> cases b
  · exact PEmpty.elim e
  · exact div_nonneg inst.transferPenalty_nonneg (by norm_num)
  · exact div_nonneg inst.transferPenalty_nonneg (by norm_num)
  · dsimp [cgnArcTime]
    split_ifs with h
    · exact inst.connTime_nonneg ⟨_, h⟩
    · exact le_rfl

@[simp]
theorem cgnArcTime_board (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    cgnArcTime inst (CGNHom.board ℓ s hs) = inst.transferPenalty / 2 := rfl

@[simp]
theorem cgnArcTime_alight (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    cgnArcTime inst (CGNHom.alight ℓ s hs) = inst.transferPenalty / 2 := rfl

@[simp]
theorem cgnArcTime_run (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    cgnArcTime inst (CGNHom.run ℓ d hd) = inst.connTime ⟨d.edge, d.edge_mem⟩ := by
  dsimp [cgnArcTime, CGNHom.run]
  split_ifs with h
  · rfl
  · exact absurd d.adj h

/-- Boolean indicator selecting station nodes in `CGNVertex`. -/
def cgnIsStation : CGNVertex inst → Bool
  | .station _ => true
  | .travel _ _ _ => false

lemma cgnIsStation_def (v : CGNVertex inst) :
    cgnIsStation inst v = match v with | .station _ => true | .travel _ _ _ => false := rfl

/-- Boolean indicator selecting transfer (boarding/alighting) arcs in `CGN`. -/
def cgnIsTransferArc : (Σ a b : CGNVertex inst, CGNHom inst a b) → Bool
  | ⟨.station _, .travel _ _ _, _⟩ => true
  | ⟨.travel _ _ _, .station _, _⟩ => true
  | _ => false

lemma cgnIsTransferArc_def (a : Σ u v : CGNVertex inst, CGNHom inst u v) :
    cgnIsTransferArc inst a =
      match a with
      | ⟨.station _, .travel _ _ _, _⟩ => true
      | ⟨.travel _ _ _, .station _, _⟩ => true
      | _ => false := rfl

/-- Running-only CGN arc weight assignment (connection times on running arcs, zero elsewhere). -/
noncomputable def cgnRunningArcTime : TauCeti.Assignment (CGNHom inst) ℝ
  | .travel _ _ _, .travel _ _ _, e => cgnArcTime inst e
  | _, _, _ => 0

lemma cgnRunningArcTime_def {u v : CGNVertex inst} (e : CGNHom inst u v) :
    cgnRunningArcTime inst e =
      match u, v, e with
      | .travel _ _ _, .travel _ _ _, e' => cgnArcTime inst e'
      | _, _, _ => 0 := rfl

@[simp] theorem cgnRunningArcTime_board (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    cgnRunningArcTime inst (CGNHom.board ℓ s hs) = 0 := rfl

@[simp] theorem cgnRunningArcTime_alight (ℓ : L) (s : S) (hs : s ∈ (inst.line ℓ).support) :
    cgnRunningArcTime inst (CGNHom.alight ℓ s hs) = 0 := rfl

@[simp] theorem cgnRunningArcTime_run (ℓ : L) (d : inst.ptn.Dart) (hd : d ∈ (inst.line ℓ).darts) :
    cgnRunningArcTime inst (CGNHom.run ℓ d hd) = inst.connTime ⟨d.edge, d.edge_mem⟩ :=
  cgnArcTime_run inst ℓ d hd

/-- Number of line transfers along a CGN route `p` (number of intermediate station nodes). -/
def cgnRouteTransfers {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) : ℕ :=
  (p.1.vertices.tail.dropLast.filter (cgnIsStation inst)).length

lemma cgnRouteTransfers_def {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) :
    cgnRouteTransfers inst p =
      (p.1.vertices.tail.dropLast.filter (cgnIsStation inst)).length := rfl

/-- Total running time of a CGN route `p` along running arcs. -/
noncomputable def cgnRunningTime {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) : ℝ :=
  TauCeti.walkCost (cgnRunningArcTime inst) p.1

lemma cgnRunningTime_def {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) :
    cgnRunningTime inst p = TauCeti.walkCost (cgnRunningArcTime inst) p.1 := rfl

/-- Total travel time `\tau_p` of a CGN route `p`: sum of traversed running arc times plus
`\sigma` per line transfer. -/
noncomputable def cgnRouteTime {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) : ℝ :=
  cgnRunningTime inst p + inst.transferPenalty * (cgnRouteTransfers inst p : ℝ)

lemma cgnRouteTime_def {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) :
    cgnRouteTime inst p =
      cgnRunningTime inst p + inst.transferPenalty * (cgnRouteTransfers inst p : ℝ) := rfl

theorem cgnRouteTime_nonneg {o d : S}
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) :
    0 ≤ cgnRouteTime inst p := by
  rw [cgnRouteTime, cgnRunningTime]
  refine add_nonneg (TauCeti.walkCost_nonneg fun a _ ↦ ?_)
    (mul_nonneg inst.transferPenalty_nonneg (Nat.cast_nonneg _))
  rcases a with ⟨x, y, e⟩
  cases x <;> cases y <;> try exact le_rfl
  exact cgnArcTime_nonneg inst e

private lemma walkCost_cgnArcTime_eq_aux :
    ∀ {u v : CGNVertex inst} (q : TauCeti.ArrowWalk (CGNHom inst) u v),
      TauCeti.walkCost (cgnArcTime inst) q =
        TauCeti.walkCost (cgnRunningArcTime inst) q +
          (inst.transferPenalty / 2) *
            ((TauCeti.ArrowWalk.arrows q |>.filter (cgnIsTransferArc inst)).length : ℝ) := by
  intro u v q
  induction q with
  | nil => simp
  | @cons x y q e ih =>
    change TauCeti.walkCost (cgnArcTime inst) (TauCeti.ArrowWalk.cons q e) = _
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.ArrowWalk.arrows_cons,
      List.filter_append, ih]
    cases x <;> cases y
    · exact PEmpty.elim e
    · simp only [cgnArcTime, cgnRunningArcTime, cgnIsTransferArc, List.length_append,
        List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons, List.length_nil,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [cgnArcTime, cgnRunningArcTime, cgnIsTransferArc, List.length_append,
        List.filter_cons, List.filter_nil, ↓reduceIte, List.length_cons, List.length_nil,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [cgnRunningArcTime, cgnIsTransferArc, List.length_append, List.filter_cons,
        List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      ring

private lemma arrowWalk_station_transfer_count_of_ne {o d : S} (hod : o ≠ d)
    (q : TauCeti.ArrowWalk (CGNHom inst) (.station o) (.station d)) :
    (TauCeti.ArrowWalk.arrows q |>.filter (cgnIsTransferArc inst)).length =
      2 * (TauCeti.ArrowWalk.vertices q |>.tail.dropLast.filter (cgnIsStation inst)).length +
        2 := by
  have hstep : ∀ {v : CGNVertex inst} (w : TauCeti.ArrowWalk (CGNHom inst) (.station o) v),
      (TauCeti.ArrowWalk.arrows w |>.filter (cgnIsTransferArc inst)).length =
        2 * (TauCeti.ArrowWalk.vertices w |>.tail.filter (cgnIsStation inst)).length +
          (if cgnIsStation inst v then 0 else 1) := by
    intro v w
    induction w with
    | nil => simp [cgnIsStation]
    | @cons x y w e ih =>
      change (TauCeti.ArrowWalk.arrows (TauCeti.ArrowWalk.cons w e) |>.filter
        (cgnIsTransferArc inst)).length = _
      rw [TauCeti.ArrowWalk.arrows_cons, List.filter_append, List.length_append,
        TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      have hne_w : TauCeti.ArrowWalk.vertices w ≠ [] :=
        @Quiver.Path.vertices_ne_nil (CGNVertex inst) ⟨CGNHom inst⟩ _ _ w
      have htail : (TauCeti.ArrowWalk.vertices w ++ [y]).tail =
          (TauCeti.ArrowWalk.vertices w).tail ++ [y] :=
        List.tail_append_of_ne_nil hne_w
      rw [htail, List.filter_append, List.length_append]
      cases x <;> cases y
      · exact PEmpty.elim e
      · simp only [cgnIsTransferArc, cgnIsStation, List.filter_cons, List.filter_nil,
          List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte, add_zero] at ih ⊢
        omega
      · simp only [cgnIsTransferArc, cgnIsStation, List.filter_cons, List.filter_nil,
          List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte, add_zero] at ih ⊢
        omega
      · simp only [cgnIsTransferArc, cgnIsStation, List.filter_cons, List.filter_nil,
          Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero] at ih ⊢
        omega
  have h1 := hstep q
  have hne : (TauCeti.ArrowWalk.vertices q).tail ≠ [] := by
    intro hemp
    have hlen : (TauCeti.ArrowWalk.vertices q).length ≤ 1 := by
      have htl : (TauCeti.ArrowWalk.vertices q).tail.length = 0 := by rw [hemp]; rfl
      rw [List.length_tail] at htl
      omega
    have hlen2 : (TauCeti.ArrowWalk.vertices q).length = TauCeti.ArrowWalk.length q + 1 :=
      @Quiver.Path.vertices_length (CGNVertex inst) ⟨CGNHom inst⟩ _ _ q
    have hq0 : TauCeti.ArrowWalk.length q = 0 := by omega
    exact hod (by
      have := @Quiver.Path.eq_of_length_zero (CGNVertex inst) ⟨CGNHom inst⟩ _ _ q hq0
      cases this; rfl)
  have hlast_opt : (TauCeti.ArrowWalk.vertices q).getLast? = some (.station d) :=
    TauCeti.ArrowWalk.vertices_getLast? q
  have hcons : TauCeti.ArrowWalk.vertices q =
      .station o :: (TauCeti.ArrowWalk.vertices q).tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? (CGNVertex inst) ⟨CGNHom inst⟩ _ _ q)
  have htail_opt : (TauCeti.ArrowWalk.vertices q).tail.getLast? = some (.station d) := by
    rw [← hlast_opt]
    conv_rhs => rw [hcons]
    cases ht : (TauCeti.ArrowWalk.vertices q).tail with
    | nil => exact absurd ht hne
    | cons _ _ => simp
  have htail_last : (TauCeti.ArrowWalk.vertices q).tail.getLast hne = .station d :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans htail_opt)
  have hsplit : (TauCeti.ArrowWalk.vertices q).tail =
      (TauCeti.ArrowWalk.vertices q).tail.dropLast ++ [.station d] := by
    have hdl := (List.dropLast_append_getLast hne).symm
    rwa [htail_last] at hdl
  have hhead : ([CGNVertex.station (inst := inst) d].filter (cgnIsStation inst)).length = 1 := by
    rw [List.filter_cons]
    simp [cgnIsStation]
  rw [hsplit, List.filter_append, List.length_append, hhead] at h1
  dsimp only [cgnIsStation] at h1
  simp only [↓reduceIte, add_zero] at h1
  omega

/-- For any CGN simple path between distinct stations `o ≠ d`, `cgnRouteTime` equals the sum of
arc weights `\sum_{a \in p} \tau_a` minus one transfer penalty `\sigma`. -/
theorem cgnRouteTime_eq_walkCost_sub {o d : S} (hod : o ≠ d)
    (p : TauCeti.SimplePath (CGNHom inst) (.station o) (.station d)) :
    cgnRouteTime inst p = TauCeti.walkCost (cgnArcTime inst) p.1 - inst.transferPenalty := by
  rw [walkCost_cgnArcTime_eq_aux inst p.1,
    arrowWalk_station_transfer_count_of_ne inst hod p.1,
    cgnRouteTime, cgnRunningTime, cgnRouteTransfers]
  push_cast
  ring

end CGN

/-! ### Direction-Expanded PTN (DPTN) -/

section DPTN

variable {S : Type u} {L : Type v} {OD : Type w} (inst : LinePlanningInstance S L OD)

/-- Arrival / departure orientation of a DPTN travel node. -/
inductive DPTNStopKind : Type where
  | arr : DPTNStopKind
  | dep : DPTNStopKind
  deriving DecidableEq

/-- Equivalence `DPTNStopKind ≃ Bool`. -/
def dptnStopKindEquivBool : DPTNStopKind ≃ Bool where
  toFun | .arr => false | .dep => true
  invFun | false => .arr | true => .dep
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeDPTNStopKind : Fintype DPTNStopKind :=
  Fintype.ofEquiv Bool dptnStopKindEquivBool.symm

@[simp]
theorem card_dptnStopKind : Fintype.card DPTNStopKind = 2 := by
  rw [Fintype.card_congr dptnStopKindEquivBool, Fintype.card_bool]

/-- Inter-connection transition type at a station in the DPTN: either dwelling along a through
line or transferring between lines. -/
inductive DPTNMoveKind : Type where
  | dwell : DPTNMoveKind
  | transfer : DPTNMoveKind
  deriving DecidableEq

/-- Equivalence `DPTNMoveKind ≃ Bool`. -/
def dptnMoveKindEquivBool : DPTNMoveKind ≃ Bool where
  toFun | .dwell => false | .transfer => true
  invFun | false => .dwell | true => .transfer
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeDPTNMoveKind : Fintype DPTNMoveKind :=
  Fintype.ofEquiv Bool dptnMoveKindEquivBool.symm

@[simp]
theorem card_dptnMoveKind : Fintype.card DPTNMoveKind = 2 := by
  rw [Fintype.card_congr dptnMoveKindEquivBool, Fintype.card_bool]

/-- Vertices `\mathcal{W}` of the direction-expanded PTN `G^{\text{DPTN}}`: OD-nodes `od s` and
travel nodes `trv s c hc kind`. -/
inductive DPTNVertex : Type u where
  /-- OD-node for station `s` (used strictly for origin boarding and destination alighting). -/
  | od (s : S) : DPTNVertex
  /-- Direction-expanded travel node `(s, c, arr/dep)`. -/
  | trv (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) (kind : DPTNStopKind) : DPTNVertex

/-- Equivalence between DPTN vertices and OD-nodes/travel-nodes disjoint union. -/
def dptnVertexEquiv :
    DPTNVertex inst ≃ S ⊕ (Σ s : S, { c : inst.ptn.edgeSet // s ∈ c.1 } × DPTNStopKind) where
  toFun
    | .od s => .inl s
    | .trv s c hc kind => .inr ⟨s, ⟨⟨c, hc⟩, kind⟩⟩
  invFun
    | .inl s => .od s
    | .inr ⟨s, ⟨⟨c, hc⟩, kind⟩⟩ => .trv s c hc kind
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with s | ⟨s, ⟨⟨c, hc⟩, kind⟩⟩ <;> rfl

instance instDecidableEqDPTNVertex [DecidableEq S] :
    DecidableEq (DPTNVertex inst) :=
  (dptnVertexEquiv inst).decidableEq

instance instFintypeDPTNVertex [Fintype S] [DecidableEq S] [Fintype inst.ptn.edgeSet] :
    Fintype (DPTNVertex inst) :=
  Fintype.ofEquiv _ (dptnVertexEquiv inst).symm

/-- Directed arcs `\mathcal{E}` of `G^{\text{DPTN}}`: running arcs `\mathcal{E}^R`,
dwelling arcs `\mathcal{E}^D`, transfer arcs `\mathcal{E}^T`, and boarding/alighting arcs
`\mathcal{E}^A`. -/
def DPTNHom : DPTNVertex inst → DPTNVertex inst → Type
  | .od s, .trv s' _ _ .dep => PLift (s = s')
  | .trv s _ _ .arr, .od s' => PLift (s = s')
  | .trv s c _ .dep, .trv s' c' _ .arr =>
      PLift (c = c' ∧ inst.ptn.Adj s s' ∧ s(s, s') = c.1)
  | .trv s c _ .arr, .trv s' c' _ .dep =>
      PLift (s = s' ∧ c ≠ c') × DPTNMoveKind
  | _, _ => PEmpty

namespace DPTNHom

variable {inst}

/-- Boarding arc from OD-node `s` to departure node `(s, c, dep)`. -/
def board (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    DPTNHom inst (.od s) (.trv s c hc .dep) := ⟨rfl⟩

/-- Alighting arc from arrival node `(s, c, arr)` to OD-node `s`. -/
def alight (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    DPTNHom inst (.trv s c hc .arr) (.od s) := ⟨rfl⟩

/-- Running arc from `(d.fst, c, dep)` to `(d.snd, c, arr)` for dart `d` on connection `c`. -/
def run (d : inst.ptn.Dart) :
    DPTNHom inst
      (.trv d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) .dep)
      (.trv d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) .arr) :=
  ⟨⟨rfl, d.adj, rfl⟩⟩

/-- Dwelling arc at station `s` from `(s, c, arr)` to `(s, c', dep)` (`c ≠ c'`). -/
def dwell (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1) (hc' : s ∈ c'.1)
    (hne : c ≠ c') :
    DPTNHom inst (.trv s c hc .arr) (.trv s c' hc' .dep) :=
  (⟨⟨rfl, hne⟩⟩, .dwell)

/-- Transfer arc at station `s` from `(s, c, arr)` to `(s, c', dep)` (`c ≠ c'`). -/
def transfer (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1) (hc' : s ∈ c'.1)
    (hne : c ≠ c') :
    DPTNHom inst (.trv s c hc .arr) (.trv s c' hc' .dep) :=
  (⟨⟨rfl, hne⟩⟩, .transfer)

instance instDecidableEq (a b : DPTNVertex inst) :
    DecidableEq (DPTNHom inst a b) := by
  cases a with
  | od s =>
    cases b with
    | od s' => exact inferInstanceAs (DecidableEq PEmpty)
    | trv s' c' hc' k' => cases k' with
      | arr => exact inferInstanceAs (DecidableEq PEmpty)
      | dep => exact fun x y ↦ isTrue (by rcases x with ⟨hx⟩; rcases y with ⟨hy⟩; rfl)
  | trv s c hc k =>
    cases k with
    | arr =>
      cases b with
      | od s' => exact fun x y ↦ isTrue (by rcases x with ⟨hx⟩; rcases y with ⟨hy⟩; rfl)
      | trv s' c' hc' k' => cases k' with
        | arr => exact inferInstanceAs (DecidableEq PEmpty)
        | dep =>
          dsimp only [DPTNHom]
          exact fun ⟨⟨hx⟩, m₁⟩ ⟨⟨hy⟩, m₂⟩ ↦
            if hm : m₁ = m₂ then isTrue (by cases hm; rfl)
            else isFalse (fun h ↦ hm (congrArg Prod.snd h))
    | dep =>
      cases b with
      | od s' => exact inferInstanceAs (DecidableEq PEmpty)
      | trv s' c' hc' k' => cases k' with
        | arr => exact fun x y ↦ isTrue (by rcases x with ⟨hx⟩; rcases y with ⟨hy⟩; rfl)
        | dep => exact inferInstanceAs (DecidableEq PEmpty)

noncomputable instance instFintype [DecidableEq S] (a b : DPTNVertex inst) :
    Fintype (DPTNHom inst a b) := by
  classical
  cases a with
  | od s =>
    cases b with
    | od s' => exact inferInstanceAs (Fintype PEmpty)
    | trv s' c' hc' k' => cases k' with
      | arr => exact inferInstanceAs (Fintype PEmpty)
      | dep => dsimp only [DPTNHom]; infer_instance
  | trv s c hc k =>
    cases k with
    | arr =>
      cases b with
      | od s' => dsimp only [DPTNHom]; infer_instance
      | trv s' c' hc' k' => cases k' with
        | arr => exact inferInstanceAs (Fintype PEmpty)
        | dep => dsimp only [DPTNHom]; infer_instance
    | dep =>
      cases b with
      | od s' => exact inferInstanceAs (Fintype PEmpty)
      | trv s' c' hc' k' => cases k' with
        | arr => dsimp only [DPTNHom]; infer_instance
        | dep => exact inferInstanceAs (Fintype PEmpty)

/-- Predicate selecting running arcs `\mathcal{E}^R`. -/
def isRunning {a b : DPTNVertex inst} (_ : DPTNHom inst a b) : Prop :=
  match a, b with
  | .trv _ _ _ .dep, .trv _ _ _ .arr => True
  | _, _ => False

/-- Predicate selecting dwelling arcs `\mathcal{E}^D`. -/
def isDwell : ∀ {a b : DPTNVertex inst}, DPTNHom inst a b → Prop
  | .trv _ _ _ .arr, .trv _ _ _ .dep, e => e.2 = DPTNMoveKind.dwell
  | _, _, _ => False

/-- Predicate selecting transfer arcs `\mathcal{E}^T`. -/
def isTransfer : ∀ {a b : DPTNVertex inst}, DPTNHom inst a b → Prop
  | .trv _ _ _ .arr, .trv _ _ _ .dep, e => e.2 = DPTNMoveKind.transfer
  | _, _, _ => False

/-- Predicate selecting capacity-constrained running and dwelling arcs `\mathcal{E}^{\text{RD}}`. -/
def isRD {a b : DPTNVertex inst} (e : DPTNHom inst a b) : Prop :=
  isRunning e ∨ isDwell e

instance instDecidableIsRunning {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    Decidable (isRunning e) := by
  cases a with
  | od _ => exact Decidable.isFalse (by simp [isRunning])
  | trv _ _ _ k => cases k with
    | arr => exact Decidable.isFalse (by simp [isRunning])
    | dep => cases b with
      | od _ => exact Decidable.isFalse (by simp [isRunning])
      | trv _ _ _ k' => cases k' with
        | arr => exact Decidable.isTrue trivial
        | dep => exact Decidable.isFalse (by simp [isRunning])

instance instDecidableIsDwell {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    Decidable (isDwell e) := by
  cases a with
  | od _ => exact Decidable.isFalse (by simp [isDwell])
  | trv _ _ _ k => cases k with
    | dep => exact Decidable.isFalse (by simp [isDwell])
    | arr => cases b with
      | od _ => exact Decidable.isFalse (by simp [isDwell])
      | trv _ _ _ k' => cases k' with
        | arr => exact Decidable.isFalse (by simp [isDwell])
        | dep => exact inferInstanceAs (Decidable (e.2 = DPTNMoveKind.dwell))

instance instDecidableIsRD {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    Decidable (isRD e) :=
  inferInstanceAs (Decidable (isRunning e ∨ isDwell e))

lemma isRunning_def {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    isRunning e = match a, b with | .trv _ _ _ .dep, .trv _ _ _ .arr => True | _, _ => False :=
  rfl

lemma isDwell_def {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    isDwell e =
      match a, b, e with
      | .trv _ _ _ .arr, .trv _ _ _ .dep, e' => e'.2 = DPTNMoveKind.dwell
      | _, _, _ => False := by
  cases a with
  | od _ => rfl
  | trv _ _ _ k => cases k with
    | dep => cases b with | od _ => rfl | trv _ _ _ k' => cases k' <;> rfl
    | arr => cases b with | od _ => rfl | trv _ _ _ k' => cases k' <;> rfl

lemma isTransfer_def {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    isTransfer e =
      match a, b, e with
      | .trv _ _ _ .arr, .trv _ _ _ .dep, e' => e'.2 = DPTNMoveKind.transfer
      | _, _, _ => False := by
  cases a with
  | od _ => rfl
  | trv _ _ _ k => cases k with
    | dep => cases b with | od _ => rfl | trv _ _ _ k' => cases k' <;> rfl
    | arr => cases b with | od _ => rfl | trv _ _ _ k' => cases k' <;> rfl

lemma isRD_def {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    isRD e = (isRunning e ∨ isDwell e) := rfl

@[simp] theorem isRunning_run (d : inst.ptn.Dart) : isRunning (run d) := trivial
@[simp] theorem isDwell_dwell (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1)
    (hc' : s ∈ c'.1) (hne : c ≠ c') : isDwell (dwell s c c' hc hc' hne) := by
  simp [isDwell, dwell]
@[simp] theorem not_isDwell_transfer (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1)
    (hc' : s ∈ c'.1) (hne : c ≠ c') : ¬ isDwell (transfer s c c' hc hc' hne) := by
  simp [isDwell, transfer]
@[simp] theorem isTransfer_transfer (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1)
    (hc' : s ∈ c'.1) (hne : c ≠ c') : isTransfer (transfer s c c' hc hc' hne) := by
  simp [isTransfer, transfer]
@[simp] theorem isRD_run (d : inst.ptn.Dart) : isRD (run d) := Or.inl trivial
@[simp] theorem isRD_dwell (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1)
    (hc' : s ∈ c'.1) (hne : c ≠ c') : isRD (dwell s c c' hc hc' hne) := Or.inr rfl
@[simp] theorem not_isRD_board (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    ¬ isRD (board s c hc) := by simp [isRD, isRunning, isDwell]
@[simp] theorem not_isRD_alight (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    ¬ isRD (alight s c hc) := by simp [isRD, isRunning, isDwell]
@[simp] theorem not_isRD_transfer (s : S) (c c' : inst.ptn.edgeSet) (hc : s ∈ c.1)
    (hc' : s ∈ c'.1) (hne : c ≠ c') : ¬ isRD (transfer s c c' hc hc' hne) := by
  simp [isRD, isRunning, isDwell, transfer]

end DPTNHom

/-- Lines `\mathcal{L}(b)` traversing a DPTN arc `b` (populated on running and dwelling arcs
`\mathcal{E}^{\text{RD}}`, empty otherwise). -/
noncomputable def dptnLines [Fintype L] :
    ∀ {a b : DPTNVertex inst}, DPTNHom inst a b → Finset L
  | .trv s c _ .dep, .trv s' _ _ .arr, _ => by
    classical
    exact Finset.univ.filter fun ℓ ↦
      ∃ (d : inst.ptn.Dart), d ∈ (inst.line ℓ).darts ∧ d.fst = s ∧ d.snd = s' ∧ d.edge = c.1
  | .trv s c _ .arr, .trv _ c' _ .dep, e => by
    classical
    exact match e.2 with
    | .dwell => Finset.univ.filter fun ℓ ↦
        ∃ (d₁ d₂ : inst.ptn.Dart),
          (inst.line ℓ).ConsecutiveDarts s d₁ d₂ ∧ d₁.edge = c.1 ∧ d₂.edge = c'.1
    | .transfer => ∅
  | _, _, _ => ∅

@[simp]
theorem dptnLines_board [Fintype L] (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    dptnLines inst (DPTNHom.board s c hc) = ∅ := rfl

@[simp]
theorem dptnLines_alight [Fintype L] (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    dptnLines inst (DPTNHom.alight s c hc) = ∅ := rfl

@[simp]
theorem dptnLines_transfer [Fintype L] (s : S) (c c' : inst.ptn.edgeSet)
    (hc : s ∈ c.1) (hc' : s ∈ c'.1) (hne : c ≠ c') :
    dptnLines inst (DPTNHom.transfer s c c' hc hc' hne) = ∅ := rfl

theorem mem_dptnLines_run_iff [Fintype L] (d : inst.ptn.Dart) (ℓ : L) :
    ℓ ∈ dptnLines inst (DPTNHom.run d) ↔ d ∈ (inst.line ℓ).darts := by
  classical
  simp only [dptnLines, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨d', hd', hfst, hsnd, _⟩ ↦ ?_, fun hd ↦ ⟨d, hd, rfl, rfl, rfl⟩⟩
  have heq : d' = d := SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
  exact heq ▸ hd'

theorem mem_dptnLines_dwell_iff [Fintype L] (s : S) (c c' : inst.ptn.edgeSet)
    (hc : s ∈ c.1) (hc' : s ∈ c'.1) (hne : c ≠ c') (ℓ : L) :
    ℓ ∈ dptnLines inst (DPTNHom.dwell s c c' hc hc' hne) ↔
      ∃ d₁ d₂ : inst.ptn.Dart,
        (inst.line ℓ).ConsecutiveDarts s d₁ d₂ ∧ d₁.edge = c.1 ∧ d₂.edge = c'.1 := by
  classical
  simp [dptnLines, DPTNHom.dwell]

/-- DPTN arc travel times `\tau_b`: connection travel time `\tau_c` on running arcs, `\sigma` on
transfer arcs, and `0` on dwelling, boarding, and alighting arcs. -/
noncomputable def dptnArcTime : TauCeti.Assignment (DPTNHom inst) ℝ
  | .trv _ c _ .dep, .trv _ _ _ .arr, _ => inst.connTime c
  | .trv _ _ _ .arr, .trv _ _ _ .dep, e =>
    match e.2 with
    | .dwell => 0
    | .transfer => inst.transferPenalty
  | _, _, _ => 0

theorem dptnArcTime_nonneg {a b : DPTNVertex inst} (e : DPTNHom inst a b) :
    0 ≤ dptnArcTime inst e := by
  cases a with
  | od s =>
    cases b with
    | od s' => exact PEmpty.elim e
    | trv s' c' hc' k' => cases k' with
      | arr => exact PEmpty.elim e
      | dep => exact le_rfl
  | trv s c hc k =>
    cases k with
    | arr =>
      cases b with
      | od s' => exact le_rfl
      | trv s' c' hc' k' => cases k' with
        | arr => exact PEmpty.elim e
        | dep =>
          dsimp only [dptnArcTime]
          cases e.2 with
          | dwell => exact le_rfl
          | transfer => exact inst.transferPenalty_nonneg
    | dep =>
      cases b with
      | od s' => exact PEmpty.elim e
      | trv s' c' hc' k' => cases k' with
        | arr => exact inst.connTime_nonneg c
        | dep => exact PEmpty.elim e

@[simp]
theorem dptnArcTime_board (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    dptnArcTime inst (DPTNHom.board s c hc) = 0 := rfl

@[simp]
theorem dptnArcTime_alight (s : S) (c : inst.ptn.edgeSet) (hc : s ∈ c.1) :
    dptnArcTime inst (DPTNHom.alight s c hc) = 0 := rfl

@[simp]
theorem dptnArcTime_run (d : inst.ptn.Dart) :
    dptnArcTime inst (DPTNHom.run d) = inst.connTime ⟨d.edge, d.edge_mem⟩ := rfl

@[simp]
theorem dptnArcTime_dwell (s : S) (c c' : inst.ptn.edgeSet)
    (hc : s ∈ c.1) (hc' : s ∈ c'.1) (hne : c ≠ c') :
    dptnArcTime inst (DPTNHom.dwell s c c' hc hc' hne) = 0 := rfl

@[simp]
theorem dptnArcTime_transfer (s : S) (c c' : inst.ptn.edgeSet)
    (hc : s ∈ c.1) (hc' : s ∈ c'.1) (hne : c ≠ c') :
    dptnArcTime inst (DPTNHom.transfer s c c' hc hc' hne) = inst.transferPenalty := rfl

/-- Boolean indicator distinguishing DPTN travel nodes (`true`) from OD-nodes (`false`). -/
def dptnIsTravelVertex : DPTNVertex inst → Bool
  | .od _ => false
  | .trv _ _ _ _ => true

lemma dptnIsTravelVertex_def (v : DPTNVertex inst) :
    dptnIsTravelVertex inst v = match v with | .od _ => false | .trv _ _ _ _ => true := rfl

/-- A feasible passenger path `q \in \mathcal{Q}_k` in the DPTN: a simple path from `od o` to
`od d` visiting no intermediate OD-nodes. -/
def IsDPTNRoute {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) : Prop :=
  ∀ w ∈ q.1.vertices.tail.dropLast, ∀ s : S, w ≠ .od s

lemma isDPTNRoute_def {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    IsDPTNRoute inst q = (∀ w ∈ q.1.vertices.tail.dropLast, ∀ s : S, w ≠ .od s) := rfl

/-- Characterization of `IsDPTNRoute` via `dptnIsTravelVertex` along interior vertices. -/
theorem isDPTNRoute_iff_forall_travel {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    IsDPTNRoute inst q ↔ ∀ w ∈ q.1.vertices.tail.dropLast, dptnIsTravelVertex inst w = true := by
  refine forall₂_congr fun w _ ↦ ?_
  cases w <;> simp [dptnIsTravelVertex]

instance instDecidableIsDPTNRoute {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    Decidable (IsDPTNRoute inst q) :=
  decidable_of_iff _ (isDPTNRoute_iff_forall_travel inst q).symm

/-- Total travel time `\tau_q` of a DPTN route `q`. -/
noncomputable def dptnRouteTime {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) : ℝ :=
  TauCeti.walkCost (dptnArcTime inst) q.1

lemma dptnRouteTime_def {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    dptnRouteTime inst q = TauCeti.walkCost (dptnArcTime inst) q.1 := rfl

theorem dptnRouteTime_nonneg {o d : S}
    (q : TauCeti.SimplePath (DPTNHom inst) (.od o) (.od d)) :
    0 ≤ dptnRouteTime inst q :=
  TauCeti.walkCost_nonneg fun a _ ↦ dptnArcTime_nonneg inst a.2.2

end DPTN

end Papers.arxiv_2606_24386
