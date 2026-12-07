module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doan Dai Nguyen, Ana Bušić, "Stability in
   stochastic hypergraph matching I: necessary and sufficient criteria", arXiv:2607.23778,
   https://arxiv.org/abs/2607.23778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Combinatorics.Hypergraph.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stochastic Hypergraph Matching

This module formalizes the foundational objects, policies, Lyapunov function, and stability
criteria from Doan Dai Nguyen and Ana Bušić, *Stability in stochastic hypergraph matching I:
necessary and sufficient criteria* (`arXiv:2607.23778`, Sections 2–6).

## Main definitions

* `MatchingModel`: a finite compatibility hypergraph `G = (V, E)` with nonempty hyperedges and a
  strictly positive arrival-rate probability distribution `μ` on `V` (`main.tex:131-145`), with
  bridges `MatchingModel.toHypergraph` to Mathlib's `Hypergraph V` and `MatchingModel.ofSimpleGraph`
  from Mathlib's `SimpleGraph V` via `TauCeti.UniformHypergraph`.
* `BufferState`, `IsTypeMatching`, `IsAdmissibleMatching`, `AdmissibleStep`, `GeneralPolicyRun`,
  `GeneralPolicy`, `IsStabilizable`: multiset buffer states, admissible matchings, history
  filtrations, and general matching policy stability (`main.tex:150-203`).
* `IncPair`, `ReducedState`, `IsAssignmentRate`, `IsSupport`, `OnlCond`, `lyapunovPlus`,
  `OnlineAssignmentRun`, `OnlineAssignmentPolicy`, `IsOnlineStabilizable`: online assignment
  policies, supports, condition `(eq:onlcond)`, and the quadratic imbalance Lyapunov function `L_+`
  (`main.tex:220-286, 394-400`).
* `ReassignTriple`, `IsLiteralReassignmentRate`, `LiteralGenCond`, `IsReassignmentRate`,
  `netReassignment`, `GenCond`: reassignment rates and condition `(eq:gencond)`
  (`main.tex:494-548`), recording both the literal per-vertex normalization and the repaired global
  sub-probability normalization.
* `IncCond`, `NCond`: the incidence-matrix surjectivity and positive-flow criterion `(eq:inccond)`
  (`main.tex:628-637`) and the graph criterion `NCOND` (`main.tex:253-256, 754-756`).
-/

public section

namespace Papers.arxiv_2607_23778

universe u

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Matching models and hypergraph incidences (Section 2.1) -/

/-- A stochastic hypergraph matching model `(G, μ)` on a finite vertex type `V`
(`main.tex:131-141`): `edges` is a finite family of nonempty subsets of `V`, and `arrivalRate` is a
strictly positive probability distribution on `V`. -/
@[ext]
structure MatchingModel (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The set of compatibility hyperedges `E ⊆ P(V)`. -/
  edges : Finset (Finset V)
  /-- Every hyperedge is a nonempty subset of vertices. -/
  nonempty_edges : ∀ e ∈ edges, e.Nonempty
  /-- Arrival rate `μ_v` of class-`v` items. -/
  arrivalRate : V → ℝ
  /-- Strict positivity of arrival rates (`μ_v > 0` for all `v ∈ V`). -/
  arrivalRate_pos : ∀ v : V, 0 < arrivalRate v
  /-- Normalization `∑ v, μ_v = 1`. -/
  arrivalRate_sum : ∑ v : V, arrivalRate v = 1

namespace MatchingModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- View the compatibility hypergraph of `M` as a canonical Mathlib `Hypergraph V`. -/
def toHypergraph (M : MatchingModel V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s : Set V | ∃ e ∈ M.edges, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `M.toHypergraph` is `Set.univ`. -/
@[simp]
theorem toHypergraph_vertexSet (M : MatchingModel V) :
    M.toHypergraph.vertexSet = Set.univ := by rfl

/-- A finset is an edge of `M.toHypergraph` iff it belongs to `M.edges`. -/
@[simp]
theorem coe_mem_toHypergraph_edgeSet (M : MatchingModel V) {e : Finset V} :
    (e : Set V) ∈ M.toHypergraph.edgeSet ↔ e ∈ M.edges :=
  ⟨fun ⟨_e', (he' : _e' ∈ M.edges), heq⟩ => Finset.coe_inj.1 heq ▸ he', fun he => ⟨e, he, rfl⟩⟩

/-- Every hyperedge in `M.toHypergraph` is nonempty. -/
theorem toHypergraph_nonempty_edges (M : MatchingModel V) :
    ∀ s ∈ M.toHypergraph.edgeSet, s.Nonempty := by
  rintro s ⟨e, he, rfl⟩
  exact Finset.coe_nonempty.2 (M.nonempty_edges e he)

/-- Construct a `MatchingModel` from a finite `SimpleGraph V` via
`SimpleGraph.toUniformHypergraph`. -/
def ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1) : MatchingModel V where
  edges := G.toUniformHypergraph.edges
  nonempty_edges e he :=
    Finset.card_pos.1 (by have hcard := G.toUniformHypergraph.edge_card e he; omega)
  arrivalRate := μ
  arrivalRate_pos := hμ_pos
  arrivalRate_sum := hμ_sum

/-- The hypergraph underlying `ofSimpleGraph G` coincides with
`G.toUniformHypergraph.toHypergraph`. -/
theorem ofSimpleGraph_toHypergraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1) :
    (ofSimpleGraph G μ hμ_pos hμ_sum).toHypergraph = G.toUniformHypergraph.toHypergraph := by
  cases h : (ofSimpleGraph G μ hμ_pos hμ_sum).toHypergraph
  cases h' : G.toUniformHypergraph.toHypergraph
  congr 1
  · have h1 : (ofSimpleGraph G μ hμ_pos hμ_sum).toHypergraph.vertexSet = Set.univ := rfl
    have h2 : G.toUniformHypergraph.toHypergraph.vertexSet = Set.univ :=
      TauCeti.UniformHypergraph.toHypergraph_vertexSet _
    rw [← h1, h, h'] at h2; exact h2.symm
  · have h1 : (ofSimpleGraph G μ hμ_pos hμ_sum).toHypergraph.edgeSet =
        {e | ∃ f ∈ G.toUniformHypergraph.edges, (f : Set V) = e} := rfl
    have h2 : G.toUniformHypergraph.toHypergraph.edgeSet =
        {e | ∃ f ∈ G.toUniformHypergraph.edges, (f : Set V) = e} :=
      TauCeti.UniformHypergraph.toHypergraph_edgeSet _
    rw [← h1, h, h'] at h2; exact h2.symm

/-- A pair `{u, v}` is an edge of `ofSimpleGraph G` iff `G.Adj u v`. -/
@[simp]
theorem pair_mem_ofSimpleGraph_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1) {u v : V} :
    ({u, v} : Finset V) ∈ (ofSimpleGraph G μ hμ_pos hμ_sum).edges ↔ G.Adj u v :=
  SimpleGraph.insert_mem_toUniformHypergraph_edges

/-- Every hyperedge of `ofSimpleGraph G` has cardinality `2`. -/
theorem card_ofSimpleGraph_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {e : Finset V} (he : e ∈ (ofSimpleGraph G μ hμ_pos hμ_sum).edges) : e.card = 2 :=
  G.toUniformHypergraph.edge_card e he

/-- The arrival-rate vector of `ofSimpleGraph G μ` equals `μ`. -/
@[simp]
theorem ofSimpleGraph_arrivalRate (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℝ) (hμ_pos : ∀ v, 0 < μ v) (hμ_sum : ∑ v : V, μ v = 1) :
    (ofSimpleGraph G μ hμ_pos hμ_sum).arrivalRate = μ := by rfl

/-- The finite type of hyperedges of `M`. -/
abbrev Edge (M : MatchingModel V) := {e : Finset V // e ∈ M.edges}

/-- Cardinality `|e|` of a hyperedge `e` of `M`. -/
def edgeCard (M : MatchingModel V) (e : M.Edge) : ℕ := e.1.card

/-- Every hyperedge has positive cardinality (`1 ≤ |e|`). -/
theorem edgeCard_pos (M : MatchingModel V) (e : M.Edge) : 0 < M.edgeCard e :=
  Finset.card_pos.2 (M.nonempty_edges e.1 e.2)

/-- Every hyperedge has positive real cardinality. -/
theorem edgeCard_cast_pos (M : MatchingModel V) (e : M.Edge) : (0 : ℝ) < (M.edgeCard e : ℝ) :=
  Nat.cast_pos.2 (M.edgeCard_pos e)

/-- Every hyperedge has cardinality at most `Fintype.card V`. -/
theorem edgeCard_le_card (M : MatchingModel V) (e : M.Edge) : M.edgeCard e ≤ Fintype.card V :=
  Finset.card_le_univ (e : M.Edge).1

/-- `M.edgeCard e` equals the cardinality of the underlying vertex finset `e.1`. -/
theorem edgeCard_eq_card (M : MatchingModel V) (e : M.Edge) : M.edgeCard e = e.1.card := by rfl

/-- The vertex type of a `MatchingModel` is nonempty (since `∑ v, μ_v = 1`). -/
theorem nonempty_vertex (M : MatchingModel V) : Nonempty V := by
  by_contra h
  have hE : IsEmpty V := not_nonempty_iff.1 h
  have hsum : ∑ v : V, M.arrivalRate v = 0 := Finset.univ_eq_empty_iff.2 hE ▸ rfl
  linarith [M.arrivalRate_sum]

/-- Every arrival rate is at most `1`. -/
theorem arrivalRate_le_one (M : MatchingModel V) (v : V) : M.arrivalRate v ≤ 1 := by
  rw [← M.arrivalRate_sum]
  exact Finset.single_le_sum (fun u _ => (M.arrivalRate_pos u).le) (Finset.mem_univ v)

/-- An incidence pair `(v, e) ∈ G` (`e ∈ E` and `v ∈ e`, `main.tex:135`). -/
@[ext]
structure IncPair (M : MatchingModel V) where
  /-- The vertex class `v ∈ V`. -/
  vertex : V
  /-- The hyperedge `e ∈ E`. -/
  edge : M.Edge
  /-- Incidence witness `v ∈ e`. -/
  mem : vertex ∈ edge.1

instance instDecidableEqIncPair (M : MatchingModel V) : DecidableEq M.IncPair :=
  fun p q => decidable_of_iff (p.vertex = q.vertex ∧ p.edge = q.edge) (IncPair.ext_iff.symm)

/-- Canonical equivalence between `M.IncPair` and `(e : M.Edge) × {v : V // v ∈ e.1}`. -/
def incPairEquiv (M : MatchingModel V) :
    M.IncPair ≃ (e : M.Edge) × {v : V // v ∈ e.1} where
  toFun p := ⟨p.edge, ⟨p.vertex, p.mem⟩⟩
  invFun x := ⟨x.2.1, x.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeIncPair (M : MatchingModel V) : Fintype M.IncPair :=
  Fintype.ofEquiv _ M.incPairEquiv.symm

instance instMeasurableSpaceIncPair (M : MatchingModel V) : MeasurableSpace M.IncPair := ⊤

instance instDiscreteMeasurableSpaceIncPair (M : MatchingModel V) :
    DiscreteMeasurableSpace M.IncPair :=
  ⟨fun _ => trivial⟩

/-- The number of incidence pairs with edge `e` equals `|e|`. -/
theorem card_incPair_edge (M : MatchingModel V) (e : M.Edge) :
    (Finset.univ.filter (fun p : M.IncPair => p.edge = e)).card = M.edgeCard e := by
  let f : {v : V // v ∈ e.1} ≃ {p : M.IncPair // p.edge = e} :=
    { toFun := fun v => ⟨⟨v.1, e, v.2⟩, rfl⟩
      invFun := fun p => ⟨p.1.vertex, by have hm := p.1.mem; rw [p.2] at hm; exact hm⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by cases p with | mk p hp => cases p; cases hp; rfl }
  have h1 : (Finset.univ.filter (fun p : M.IncPair => p.edge = e)).card =
      Fintype.card {p : M.IncPair // p.edge = e} := (Fintype.card_subtype _).symm
  rw [h1, ← Fintype.card_congr f, Fintype.card_coe]
  rfl

/-- Sum over incidence pairs with fixed edge `e` rewritten as a sum over `e.1.attach`. -/
theorem sum_incPair_edge {β : Type*} [AddCommMonoid β] (M : MatchingModel V) (e : M.Edge)
    (f : M.IncPair → β) :
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), f p =
      ∑ v ∈ e.1.attach, f ⟨v.1, e, v.2⟩ := by
  symm
  refine Finset.sum_nbij (fun v => (⟨v.1, e, v.2⟩ : M.IncPair)) ?_ ?_ ?_ ?_
  · intro v _
    simp
  · intro v₁ _ v₂ _ h
    exact Subtype.ext (congrArg IncPair.vertex h)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases p with
    | mk v e' hv =>
      subst hp
      exact ⟨⟨v, hv⟩, Finset.mem_coe.2 (Finset.mem_attach _ _), rfl⟩
  · intro _ _
    rfl

/-- Sum over incidence pairs with fixed vertex `v` rewritten as a sum over incident edges `e ∋ v`.
-/
theorem sum_incPair_vertex {β : Type*} [AddCommMonoid β] (M : MatchingModel V) (v : V)
    (f : M.IncPair → β) :
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), f p =
      ∑ e ∈ (Finset.univ.filter (fun e : M.Edge => v ∈ e.1)).attach,
        f ⟨v, e.1, (Finset.mem_filter.1 e.2).2⟩ := by
  symm
  refine Finset.sum_nbij
    (fun e : {x // x ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1)} =>
      (⟨v, e.1, (Finset.mem_filter.1 e.2).2⟩ : M.IncPair)) ?_ ?_ ?_ ?_
  · intro e _
    simp
  · intro e₁ _ e₂ _ h
    exact Subtype.ext (congrArg IncPair.edge h)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    cases p with
    | mk v' e hv =>
      subst hp
      exact ⟨⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, hv⟩⟩,
        Finset.mem_coe.2 (Finset.mem_attach _ _), rfl⟩
  · intro _ _
    rfl

/-- Partitioning a sum over `M.IncPair` by edge. -/
theorem sum_incPair_eq_sum_edges {β : Type*} [AddCommMonoid β] (M : MatchingModel V)
    (f : M.IncPair → β) :
    ∑ p : M.IncPair, f p =
      ∑ e : M.Edge, ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := IncPair.edge (M := M))
    (fun _ _ => Finset.mem_univ _)]

/-- Partitioning a sum over `M.IncPair` by vertex. -/
theorem sum_incPair_eq_sum_vertices {β : Type*} [AddCommMonoid β] (M : MatchingModel V)
    (f : M.IncPair → β) :
    ∑ p : M.IncPair, f p =
      ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := IncPair.vertex (M := M))
    (fun _ _ => Finset.mem_univ _)]

/-- The vertex-hyperedge incidence matrix `A = (A_{v, e})_{v ∈ V, e ∈ E}` (`main.tex:211`),
where `A_{v, e} = 1` if `v ∈ e` and `0` otherwise. -/
def incidenceMatrix (M : MatchingModel V) : Matrix V M.Edge ℝ :=
  Matrix.of fun v e => if v ∈ e.1 then 1 else 0

/-- Entry formula for `M.incidenceMatrix`. -/
@[simp]
theorem incidenceMatrix_apply (M : MatchingModel V) (v : V) (e : M.Edge) :
    M.incidenceMatrix v e = if v ∈ e.1 then 1 else 0 := by rfl

/-- Action of `M.incidenceMatrix` on a vector `lam : M.Edge → ℝ`:
`(A *ᵥ lam) v = ∑ e ∈ univ with v ∈ e, lam e`. -/
theorem incidenceMatrix_mulVec (M : MatchingModel V) (lam : M.Edge → ℝ) (v : V) :
    M.incidenceMatrix.mulVec lam v =
      ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), lam e :=
  calc M.incidenceMatrix.mulVec lam v
      = ∑ e : M.Edge, M.incidenceMatrix v e * lam e := rfl
    _ = ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), lam e := by
        simp [incidenceMatrix, Finset.sum_filter]

/-- Transpose action of `M.incidenceMatrix` on a vector `y : V → ℝ`:
`(y ᵥ* A) e = ∑ v ∈ e, y v`. -/
theorem vecMul_incidenceMatrix (M : MatchingModel V) (y : V → ℝ) (e : M.Edge) :
    Matrix.vecMul y M.incidenceMatrix e = ∑ v ∈ e.1, y v :=
  calc Matrix.vecMul y M.incidenceMatrix e
      = ∑ v : V, y v * M.incidenceMatrix v e := rfl
    _ = ∑ v ∈ e.1, y v := by simp [incidenceMatrix]

end MatchingModel

/-! ### Buffers, matchings, and general matching policies (Section 2.2–2.3) -/

/-- A buffer state `B = (B_v)_{v ∈ V}` assigning to each class `v` a finite multiset of arrival
times (`main.tex:152`). -/
abbrev BufferState (V : Type*) := V → Multiset ℕ

/-- The buffer size vector `Z_v = |B_v|` (`main.tex:196-199`). -/
def bufferSize {V : Type*} (B : BufferState V) : V → ℕ :=
  fun v => (B v).card

/-- Coordinate formula for `bufferSize`. -/
theorem bufferSize_apply {V : Type*} (B : BufferState V) (v : V) :
    bufferSize B v = (B v).card := by rfl

/-- `bufferSize` of the zero buffer state is zero. -/
@[simp]
theorem bufferSize_zero {V : Type*} (v : V) : bufferSize (0 : BufferState V) v = 0 := by rfl

/-- A buffer state has all buffer sizes `0` iff it is `0`. -/
theorem bufferSize_eq_zero_iff {V : Type*} (B : BufferState V) :
    (∀ v : V, bufferSize B v = 0) ↔ B = 0 := by
  constructor
  · intro h
    funext v
    exact Multiset.card_eq_zero.1 (h v)
  · rintro rfl v
    rfl

/-- Buffer state `B(t)` after a class-`v` item arrives at time `t` (`main.tex:161-168`). -/
def arrivalBuffer {V : Type*} [DecidableEq V] (B : BufferState V) (v : V) (t : ℕ) :
    BufferState V :=
  fun u => if u = v then B u + {t} else B u

/-- Coordinate formula for `arrivalBuffer`. -/
theorem arrivalBuffer_apply {V : Type*} [DecidableEq V] (B : BufferState V) (v u : V) (t : ℕ) :
    arrivalBuffer B v t u = if u = v then B u + {t} else B u := by rfl

/-- Adding an arriving item increments `bufferSize` at `v` by `1` and leaves other classes
unchanged. -/
@[simp]
theorem bufferSize_arrivalBuffer {V : Type*} [DecidableEq V] (B : BufferState V) (v u : V)
    (t : ℕ) :
    bufferSize (arrivalBuffer B v t) u = bufferSize B u + if u = v then 1 else 0 := by
  by_cases h : u = v <;> simp [bufferSize, arrivalBuffer, h]

/-- A type-`e` matching `m = (m_v)_{v ∈ V}` (`main.tex:154-158`, Definition 2.1): `|m_v| = 1` iff
`v ∈ e` and `|m_v| = 0` otherwise. -/
def IsTypeMatching {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (e : M.Edge) (m : BufferState V) : Prop :=
  ∀ v : V, (m v).card = if v ∈ e.1 then 1 else 0

/-- Characterization of `IsTypeMatching`. -/
theorem isTypeMatching_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (e : M.Edge) (m : BufferState V) :
    IsTypeMatching M e m ↔ ∀ v : V, (m v).card = if v ∈ e.1 then 1 else 0 :=
  by rfl

/-- A matching `m` is admissible for buffer `B` if `m_v ≤ B_v` for every class `v`
(`main.tex:157`). -/
def IsAdmissibleMatching {V : Type*} (m B : BufferState V) : Prop :=
  ∀ v : V, m v ≤ B v

/-- Characterization of `IsAdmissibleMatching`. -/
theorem isAdmissibleMatching_iff {V : Type*} (m B : BufferState V) :
    IsAdmissibleMatching m B ↔ ∀ v : V, m v ≤ B v :=
  Iff.rfl

/-- Resulting buffer state `B \ m` after realizing matching `m` (`main.tex:157`). -/
def realizeMatching {V : Type*} (B m : BufferState V) : BufferState V :=
  fun v => B v - m v

/-- Coordinate formula for `realizeMatching`. -/
theorem realizeMatching_apply {V : Type*} (B m : BufferState V) (v : V) :
    realizeMatching B m v = B v - m v := by rfl

/-- Buffer state `Z'` is obtainable from `B` by realizing zero or more admissible matchings
(`main.tex:169`). -/
inductive AdmissibleStep {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    BufferState V → BufferState V → Prop
  | refl (B : BufferState V) : AdmissibleStep M B B
  | cons {B Z' : BufferState V} (e : M.Edge) (m : BufferState V)
      (hm : IsTypeMatching M e m) (hadm : IsAdmissibleMatching m B)
      (hrest : AdmissibleStep M (realizeMatching B m) Z') : AdmissibleStep M B Z'

/-- Every admissible matching transition corresponds to realizing a nonnegative integer count
`c e` of type-`e` matchings (`c : M.Edge → ℕ`). -/
theorem admissibleStep_exists_counts {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {B Z' : BufferState V} (h : AdmissibleStep M B Z') :
    ∃ c : M.Edge → ℕ, (∀ v : V, Z' v ≤ B v) ∧
      ∀ v : V, bufferSize Z' v + ∑ e ∈ Finset.univ.filter (fun e : M.Edge => v ∈ e.1), c e =
        bufferSize B v := by
  induction h with
  | refl B =>
    exact ⟨0, fun _ => le_rfl, fun v => by simp [bufferSize]⟩
  | @cons B Z' e m hm hadm hrest ih =>
    rcases ih with ⟨c, hle, hcard⟩
    refine ⟨Function.update c e (c e + 1), ?_, ?_⟩
    · intro v
      exact (hle v).trans (Multiset.sub_le_self _ _)
    · intro v
      have hsub : bufferSize (realizeMatching B m) v + (m v).card = bufferSize B v := by
        simp only [bufferSize, realizeMatching, Multiset.card_sub (hadm v)]
        exact Nat.sub_add_cancel (Multiset.card_le_card (hadm v))
      have hmv : (m v).card = if v ∈ e.1 then 1 else 0 := hm v
      have hsum :
          ∑ f ∈ Finset.univ.filter (fun f : M.Edge => v ∈ f.1), Function.update c e (c e + 1) f =
            (∑ f ∈ Finset.univ.filter (fun f : M.Edge => v ∈ f.1), c f) +
              if v ∈ e.1 then 1 else 0 := by
        by_cases hve : v ∈ e.1
        · have hemem : e ∈ Finset.univ.filter (fun f : M.Edge => v ∈ f.1) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ e, hve⟩
          rw [← Finset.add_sum_erase _ _ hemem, ← Finset.add_sum_erase _ _ hemem]
          simp only [Function.update_self, hve, ↓reduceIte]
          have hcongr :
              ∑ f ∈ (Finset.univ.filter (fun f : M.Edge => v ∈ f.1)).erase e,
                Function.update c e (c e + 1) f =
              ∑ f ∈ (Finset.univ.filter (fun f : M.Edge => v ∈ f.1)).erase e, c f := by
            refine Finset.sum_congr rfl fun f hf => ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hf) _ _
          rw [hcongr]
          omega
        · simp only [hve, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun f hf => ?_
          have hne : f ≠ e := by
            rintro rfl
            exact hve (Finset.mem_filter.1 hf).2
          exact Function.update_of_ne hne _ _
      rw [hsum, ← hmv, ← add_assoc, hcard v, hsub]

/-- Clearing time `τ_T = min {t ≥ 0 | X(t + T) = 0}` (`main.tex:181-185, 242-246`). -/
noncomputable def clearingTime {Ω α : Type*} [Zero α] (X : ℕ → Ω → α) (T : ℕ) (ω : Ω) :
    WithTop ℕ :=
  hittingAfter (fun k ω => X (k + T) ω) {0} 0 ω

/-- Formula for `clearingTime` in terms of `hittingAfter`. -/
theorem clearingTime_eq {Ω α : Type*} [Zero α] (X : ℕ → Ω → α) (T : ℕ) (ω : Ω) :
    clearingTime X T ω = hittingAfter (fun k ω => X (k + T) ω) {0} 0 ω := by rfl

/-- A stochastic execution (run) of a general matching policy on `M` starting from initial buffer
state `B₀` (`main.tex:150-186`, Definitions 2.1–2.2). The filtration `hist` models `ℋ_t`, arrivals
`arrival (t + 1)` are i.i.d. with distribution `M.arrivalRate` independent of `hist t`, and each
step applies an admissible sequence of matchings. -/
structure GeneralPolicyRun {V : Type u} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (B₀ : BufferState V) where
  /-- Underlying probability sample space `Ω`. -/
  Ω : Type u
  /-- Measurable space structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Probability measure `P` on `(Ω, mΩ)`. -/
  P : @Measure Ω mΩ
  /-- `P` is a probability measure. -/
  isProb : @IsProbabilityMeasure Ω mΩ P
  /-- History filtration `(ℋ_t)_{t ∈ ℕ}` (`main.tex:173-175`). -/
  hist : @Filtration Ω ℕ _ mΩ
  /-- Arrival process `(A_t)_{t ∈ ℕ}` (item `A_{t+1}` arrives at step `t + 1`). -/
  arrival : ℕ → Ω → V
  /-- `A_{t+1}` is `ℋ_{t+1}`-measurable. -/
  arrival_measurable : ∀ (t : ℕ) (v : V),
    MeasurableSet[hist (t + 1)] {ω | arrival (t + 1) ω = v}
  /-- `A_{t+1}` is independent of `ℋ_t` with law `M.arrivalRate`. -/
  arrival_indep_law : ∀ (t : ℕ) (s : Set Ω), MeasurableSet[hist t] s → ∀ v : V,
    P (s ∩ {ω | arrival (t + 1) ω = v}) = P s * ENNReal.ofReal (M.arrivalRate v)
  /-- Buffer state process `Zhat(t)`. -/
  buffer : ℕ → Ω → BufferState V
  /-- `Zhat(t)` is adapted to `ℋ_t`. -/
  buffer_adapted : ∀ (t : ℕ) (B : BufferState V), MeasurableSet[hist t] {ω | buffer t ω = B}
  /-- Initial buffer state `Zhat(0) = B₀`. -/
  buffer_init : ∀ ω, buffer 0 ω = B₀
  /-- Every step realizes an admissible sequence of matchings after the arrival `A_{t+1}`. -/
  buffer_step : ∀ (t : ℕ) (ω : Ω),
    AdmissibleStep M (arrivalBuffer (buffer t ω) (arrival (t + 1) ω) (t + 1)) (buffer (t + 1) ω)

/-- A general policy run is stabilizing if the conditional expected clearing time
`E[τ_T | ℋ_T]` is almost surely finite for every `T ≥ 0` (`main.tex:181-185`). -/
def GeneralPolicyRun.IsStabilizing {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {B₀ : BufferState V} (r : GeneralPolicyRun M B₀) : Prop :=
  ∀ T : ℕ, ∀ᵐ ω ∂r.P,
    r.P⁻[fun ω' => ENat.toENNReal (clearingTime r.buffer T ω') | r.hist T] ω < ∞

/-- Characterization of `GeneralPolicyRun.IsStabilizing`. -/
theorem GeneralPolicyRun.isStabilizing_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {B₀ : BufferState V} (r : GeneralPolicyRun M B₀) :
    r.IsStabilizing ↔ ∀ T : ℕ, ∀ᵐ ω ∂r.P,
      r.P⁻[fun ω' => ENat.toENNReal (clearingTime r.buffer T ω') | r.hist T] ω < ∞ :=
  by rfl

/-- A general matching policy on `M` specifies an execution for every initial buffer state `B₀`
(`main.tex:161-186`). -/
structure GeneralPolicy {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) where
  /-- The execution starting from initial buffer state `B₀`. -/
  run : ∀ B₀ : BufferState V, GeneralPolicyRun M B₀

/-- A matching model `(G, μ)` is stabilizable if there exists a general matching policy stabilizing
every initial buffer state (`main.tex:185`). -/
def IsStabilizable {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) : Prop :=
  ∃ Φ : GeneralPolicy M, ∀ B₀ : BufferState V, (Φ.run B₀).IsStabilizing

/-- Characterization of `IsStabilizable`. -/
theorem isStabilizable_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    IsStabilizable M ↔ ∃ Φ : GeneralPolicy M, ∀ B₀ : BufferState V, (Φ.run B₀).IsStabilizing :=
  by rfl

/-- Definition 2.3 (`main.tex:193-203`): a general policy run is size-based if the transition law
of buffer sizes at step `t + 1` depends only on the past buffer size trajectory and `A_{t+1}`. -/
def GeneralPolicyRun.IsSizeBased {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {B₀ : BufferState V} (r : GeneralPolicyRun M B₀) : Prop :=
  ∃ f : ∀ t : ℕ, (Fin (t + 1) → V → ℕ) → V → (V → ℕ),
    ∀ (t : ℕ) (ω : r.Ω),
      bufferSize (r.buffer (t + 1) ω) =
        f t (fun i => bufferSize (r.buffer i.1 ω)) (r.arrival (t + 1) ω)

/-- Definition 2.3 (`main.tex:201`): a deterministic policy run is Markovian if `Zhat(t+1)` depends
only on `t`, `Zhat(t)`, and `A_{t+1}`. -/
def GeneralPolicyRun.IsMarkovian {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {B₀ : BufferState V} (r : GeneralPolicyRun M B₀) : Prop :=
  ∃ f : ℕ → BufferState V → V → BufferState V,
    ∀ (t : ℕ) (ω : r.Ω), r.buffer (t + 1) ω = f t (r.buffer t ω) (r.arrival (t + 1) ω)

/-- Definition 2.3 (`main.tex:201`): a deterministic policy run is stationary if `Zhat(t+1)` depends
only on `Zhat(t)` and `A_{t+1}`, independent of `t`. -/
def GeneralPolicyRun.IsStationary {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {B₀ : BufferState V} (r : GeneralPolicyRun M B₀) : Prop :=
  ∃ f : BufferState V → V → BufferState V,
    ∀ (t : ℕ) (ω : r.Ω), r.buffer (t + 1) ω = f (r.buffer t ω) (r.arrival (t + 1) ω)

/-! ### Online assignment policies, supports, and Lyapunov function `L_+` (Section 3) -/

/-- Dedicated assigned buffer `Xhat = (Xhat_{v, e})_{(v, e) ∈ G}` (`main.tex:222-226`, Definition
3.1): items in `Xhat p` are class-`p.vertex` items assigned to hyperedge `p.edge`. -/
abbrev AssignedBuffer {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :=
  M.IncPair → Multiset ℕ

/-- Buffer counts `X_{v, e} = |Xhat_{v, e}|` of an assigned buffer (`main.tex:248`). -/
def assignedCounts {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (X : AssignedBuffer M) : M.IncPair → ℕ :=
  fun p => (X p).card

/-- Coordinate formula for `assignedCounts`. -/
theorem assignedCounts_apply {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (X : AssignedBuffer M) (p : M.IncPair) : assignedCounts X p = (X p).card := by rfl

/-- Project an assigned buffer `Xhat` to the aggregated class buffer `Zhat_v = ∑_{e ∋ v} Xhat_{v,e}`
(`main.tex:248`). -/
def aggregateAssignedBuffer {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (X : AssignedBuffer M) : BufferState V :=
  fun v => ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), X p

/-- Coordinate formula for `aggregateAssignedBuffer`. -/
theorem aggregateAssignedBuffer_apply {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (X : AssignedBuffer M) (v : V) :
    aggregateAssignedBuffer X v =
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), X p := by rfl

/-- `aggregateAssignedBuffer X = 0` iff `X = 0`. -/
theorem aggregateAssignedBuffer_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} (X : AssignedBuffer M) :
    aggregateAssignedBuffer X = 0 ↔ X = 0 := by
  constructor
  · intro h
    funext p
    have hv : aggregateAssignedBuffer X p.vertex = 0 := congrFun h p.vertex
    rw [aggregateAssignedBuffer_apply] at hv
    have hcard : (∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.vertex = p.vertex), X q).card =
        0 := by rw [hv]; rfl
    rw [Multiset.card_sum] at hcard
    exact Multiset.card_eq_zero.1
      (Finset.sum_eq_zero_iff.1 hcard p (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩))
  · rintro rfl
    funext v
    simp [aggregateAssignedBuffer]

/-- Aggregating assigned buffer counts yields `∑_{e ∋ v} X_{v, e} = Z_v` (`main.tex:248`). -/
theorem bufferSize_aggregateAssignedBuffer {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} (X : AssignedBuffer M) (v : V) :
    bufferSize (aggregateAssignedBuffer X) v =
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), assignedCounts X p := by
  simp [bufferSize, aggregateAssignedBuffer, assignedCounts]

/-- An assigned buffer `X'` is obtained from `X` after assigning an arriving item to `p` at time
`t` and realizing zero or more type-`e` matchings strictly within each dedicated edge buffer
(`main.tex:222-224`). -/
def AdmissibleAssignedStep {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V)
    (X : AssignedBuffer M) (p : M.IncPair) (t : ℕ) (X' : AssignedBuffer M) : Prop :=
  ∃ m : M.Edge → ℕ,
    (∀ q : M.IncPair, X' q ≤ if q = p then X q + {t} else X q) ∧
    ∀ q : M.IncPair,
      (X' q).card + m q.edge = (X q).card + if q = p then 1 else 0

/-- Characterization of `AdmissibleAssignedStep`. -/
theorem admissibleAssignedStep_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V)
    (X : AssignedBuffer M) (p : M.IncPair) (t : ℕ) (X' : AssignedBuffer M) :
    AdmissibleAssignedStep M X p t X' ↔
      ∃ m : M.Edge → ℕ,
        (∀ q : M.IncPair, X' q ≤ if q = p then X q + {t} else X q) ∧
        ∀ q : M.IncPair,
          (X' q).card + m q.edge = (X q).card + if q = p then 1 else 0 :=
  by rfl

/-- An assignment rate `ν = (ν_{v, e})_{(v, e) ∈ G}` for `M` (`main.tex:230-236`, Definition 3.2):
`ν_{v, e} ≥ 0` and `∑_{e ∋ v} ν_{v, e} = μ_v` for every vertex `v ∈ V`. -/
def IsAssignmentRate {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (ν : M.IncPair → ℝ) : Prop :=
  (∀ p : M.IncPair, 0 ≤ ν p) ∧
  ∀ v : V, ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), ν p = M.arrivalRate v

/-- Characterization of `IsAssignmentRate`. -/
theorem isAssignmentRate_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (ν : M.IncPair → ℝ) :
    IsAssignmentRate M ν ↔
      (∀ p : M.IncPair, 0 ≤ ν p) ∧
      ∀ v : V, ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), ν p =
        M.arrivalRate v :=
  by rfl

/-- Nonnegativity of every coordinate of an assignment rate. -/
theorem IsAssignmentRate.nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {ν : M.IncPair → ℝ} (hν : IsAssignmentRate M ν) (p : M.IncPair) :
    0 ≤ ν p :=
  hν.1 p

/-- Per-vertex conservation `∑_{e ∋ v} ν_{v, e} = μ_v` for an assignment rate. -/
theorem IsAssignmentRate.sum_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {ν : M.IncPair → ℝ} (hν : IsAssignmentRate M ν) (v : V) :
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), ν p = M.arrivalRate v :=
  hν.2 v

/-- Total assignment rate `ν_e = ∑_{u ∈ e} ν_{u, e}` into hyperedge `e` (`main.tex:276`). -/
def edgeRate {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (ν : M.IncPair → ℝ) (e : M.Edge) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), ν p

/-- Sum formula for `edgeRate`. -/
theorem edgeRate_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (ν : M.IncPair → ℝ) (e : M.Edge) :
    edgeRate ν e = ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), ν p := by rfl

/-- Additivity of `edgeRate`. -/
theorem edgeRate_add {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (ν₁ ν₂ : M.IncPair → ℝ) (e : M.Edge) :
    edgeRate (ν₁ + ν₂) e = edgeRate ν₁ e + edgeRate ν₂ e := by
  simp [edgeRate, Finset.sum_add_distrib]

/-- Homogeneity of `edgeRate`. -/
theorem edgeRate_smul {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (r : ℝ) (ν : M.IncPair → ℝ) (e : M.Edge) :
    edgeRate (r • ν) e = r * edgeRate ν e := by
  simp [edgeRate, Finset.mul_sum]

/-- Total mass of an assignment rate equals `1` (`main.tex:428`). -/
theorem IsAssignmentRate.sum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {ν : M.IncPair → ℝ} (hν : IsAssignmentRate M ν) :
    ∑ p : M.IncPair, ν p = 1 := by
  rw [M.sum_incPair_eq_sum_vertices]
  simp_rw [hν.2]
  exact M.arrivalRate_sum

/-- Every coordinate of an assignment rate is at most `1`. -/
theorem IsAssignmentRate.le_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {ν : M.IncPair → ℝ} (hν : IsAssignmentRate M ν) (p : M.IncPair) :
    ν p ≤ 1 := by
  rw [← hν.sum_eq_one]
  exact Finset.single_le_sum (fun q _ => hν.1 q) (Finset.mem_univ p)

/-- A set `U ⊆ G` of incidence pairs is a *support* (`main.tex:265-268`, Definition 3.3) if for
every hyperedge `e ∈ E`, the slice `U_e = {v | (v, e) ∈ U}` is a strict subset of `e`. -/
def IsSupport {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) : Prop :=
  ∀ e : M.Edge, ∃ v : V, ∃ hv : v ∈ e.1, (⟨v, e, hv⟩ : M.IncPair) ∉ U

/-- Characterization of `IsSupport`. -/
theorem isSupport_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) :
    IsSupport M U ↔ ∀ e : M.Edge, ∃ v : V, ∃ hv : v ∈ e.1, (⟨v, e, hv⟩ : M.IncPair) ∉ U :=
  by rfl

/-- The empty set `∅` is always a support (since every hyperedge is nonempty). -/
theorem isSupport_empty {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    IsSupport M ∅ := by
  intro e
  obtain ⟨v, hv⟩ := M.nonempty_edges e.1 e.2
  exact ⟨v, hv, Finset.notMem_empty _⟩

/-- For a support `U`, the `e`-slice has cardinality strictly smaller than `|e|`. -/
theorem IsSupport.card_slice_lt {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {U : Finset M.IncPair} (hU : IsSupport M U) (e : M.Edge) :
    (U.filter (fun p : M.IncPair => p.edge = e)).card < M.edgeCard e := by
  rw [← M.card_incPair_edge e]
  obtain ⟨v, hv, hnot⟩ := hU e
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ p, (Finset.mem_filter.1 hp).2⟩, ?_⟩
  intro heq
  have hmem : (⟨v, e, hv⟩ : M.IncPair) ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [← heq] at hmem
  exact hnot (Finset.mem_filter.1 hmem).1

/-- Condition `(eq:onlcond)` (`main.tex:279-286`): for every support `U`, there exists an
assignment rate `ν` such that `ν_{v, e} < ν_e / |e|` for all `(v, e) ∈ U`. -/
def OnlCond {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) : Prop :=
  ∀ U : Finset M.IncPair, IsSupport M U →
    ∃ ν : M.IncPair → ℝ, IsAssignmentRate M ν ∧
      ∀ p ∈ U, ν p < edgeRate ν p.edge / (M.edgeCard p.edge : ℝ)

/-- Characterization of `OnlCond`. -/
theorem onlCond_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    OnlCond M ↔
      ∀ U : Finset M.IncPair, IsSupport M U →
        ∃ ν : M.IncPair → ℝ, IsAssignmentRate M ν ∧
          ∀ p ∈ U, ν p < edgeRate ν p.edge / (M.edgeCard p.edge : ℝ) :=
  by rfl

/-- A reduced assigned count state `c ∈ ℕ^G` satisfying `min_{v ∈ e} c_{v, e} = 0` for every
hyperedge `e ∈ E` (`main.tex:260-262`). -/
@[ext]
structure ReducedState {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) where
  /-- Number of class-`p.vertex` items assigned to hyperedge `p.edge`. -/
  count : M.IncPair → ℕ
  /-- Every hyperedge has at least one vertex with count `0` (all available matches realized). -/
  exists_zero : ∀ e : M.Edge, ∃ v : V, ∃ hv : v ∈ e.1, count ⟨v, e, hv⟩ = 0

namespace ReducedState

variable {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}

instance instDecidableEq (M : MatchingModel V) : DecidableEq (ReducedState M) :=
  fun c₁ c₂ => decidable_of_iff (c₁.count = c₂.count) (ReducedState.ext_iff.symm)

instance instZero (M : MatchingModel V) : Zero (ReducedState M) where
  zero :=
    { count := 0
      exists_zero := fun e => by
        obtain ⟨v, hv⟩ := M.nonempty_edges e.1 e.2
        exact ⟨v, hv, rfl⟩ }

@[simp]
theorem zero_count (M : MatchingModel V) (p : M.IncPair) : (0 : ReducedState M).count p = 0 := rfl

instance instInhabited (M : MatchingModel V) : Inhabited (ReducedState M) := ⟨0⟩

instance instCountable (M : MatchingModel V) : Countable (ReducedState M) :=
  Function.Injective.countable (f := ReducedState.count) fun _ _ h => ReducedState.ext h

instance instMeasurableSpace (M : MatchingModel V) : MeasurableSpace (ReducedState M) := ⊤

instance instDiscreteMeasurableSpace (M : MatchingModel V) :
    DiscreteMeasurableSpace (ReducedState M) :=
  ⟨fun _ => trivial⟩

/-- Support `U(c) = {(v, e) ∈ G | c_{v, e} > 0}` of a reduced state `c` (`main.tex:263`). -/
def support (c : ReducedState M) : Finset M.IncPair :=
  Finset.univ.filter (fun p : M.IncPair => 0 < c.count p)

/-- Membership in `c.support`. -/
@[simp]
theorem mem_support (c : ReducedState M) (p : M.IncPair) :
    p ∈ c.support ↔ 0 < c.count p := by
  change p ∈ Finset.univ.filter (fun q : M.IncPair => 0 < c.count q) ↔ _; simp

/-- The support of any reduced state is a support in the sense of Definition 3.3. -/
theorem support_isSupport (c : ReducedState M) : IsSupport M c.support := by
  intro e; obtain ⟨v, hv, h0⟩ := c.exists_zero e; exact ⟨v, hv, by simp [h0]⟩

/-- Total number of items `‖c‖₁ = ∑_{(v, e) ∈ G} c_{v, e}` in reduced state `c`. -/
def l1Norm (c : ReducedState M) : ℕ := ∑ p : M.IncPair, c.count p

/-- Sum formula for `l1Norm`. -/
theorem l1Norm_eq_sum (c : ReducedState M) : c.l1Norm = ∑ p : M.IncPair, c.count p := by rfl

/-- `l1Norm 0 = 0`. -/
@[simp]
theorem l1Norm_zero (M : MatchingModel V) : (0 : ReducedState M).l1Norm = 0 := by
  rw [l1Norm_eq_sum]; exact Finset.sum_eq_zero fun p _ => zero_count M p

/-- `l1Norm c` equals the sum of `c.count p` over `c.support`. -/
theorem l1Norm_eq_sum_support (c : ReducedState M) :
    c.l1Norm = ∑ p ∈ c.support, c.count p := by
  unfold l1Norm
  symm
  refine Finset.sum_subset (Finset.subset_univ c.support) fun p _ hp => ?_
  simp only [mem_support, not_lt, Nat.le_zero] at hp
  exact hp

/-- `l1Norm c = 0` iff `c = 0`. -/
theorem l1Norm_eq_zero_iff (c : ReducedState M) : c.l1Norm = 0 ↔ c = 0 := by
  constructor
  · intro h; ext p; exact (Finset.sum_eq_zero_iff.1 h p (Finset.mem_univ p) : c.count p = 0)
  · rintro rfl; simp [l1Norm]

/-- Edge count sum `c_e = ∑_{v ∈ e} c_{v, e}` (`main.tex:422`). -/
def edgeSum (c : ReducedState M) (e : M.Edge) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), c.count p

/-- Sum formula for `edgeSum`. -/
theorem edgeSum_eq_sum (c : ReducedState M) (e : M.Edge) :
    c.edgeSum e = ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), c.count p := by rfl

/-- `edgeSum` of the zero reduced state is `0`. -/
@[simp]
theorem edgeSum_zero (M : MatchingModel V) (e : M.Edge) :
    (0 : ReducedState M).edgeSum e = 0 := by
  rw [edgeSum_eq_sum]; exact Finset.sum_eq_zero fun p _ => zero_count M p

/-- `c.edgeSum e = 0` iff every incidence pair on `e` has count `0`. -/
theorem edgeSum_eq_zero_iff (c : ReducedState M) (e : M.Edge) :
    c.edgeSum e = 0 ↔ ∀ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), c.count p = 0 :=
  by rw [edgeSum_eq_sum c]; exact Finset.sum_eq_zero_iff

/-- Reduce an arbitrary nonnegative count vector `f : M.IncPair → ℕ` by subtracting
`min_{v ∈ e} f_{v, e}` on each hyperedge `e`. -/
def reduce (M : MatchingModel V) (f : M.IncPair → ℕ) : ReducedState M where
  count p :=
    let s := Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge)
    have hne : s.Nonempty := ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩⟩
    f p - s.inf' hne f
  exists_zero e := by
    let s := Finset.univ.filter (fun q : M.IncPair => q.edge = e)
    obtain ⟨v₀, hv₀⟩ := M.nonempty_edges e.1 e.2
    have hne : s.Nonempty := ⟨⟨v₀, e, hv₀⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨q, hqs, hqmin⟩ := Finset.exists_mem_eq_inf' hne f
    have hqe : q.edge = e := (Finset.mem_filter.1 hqs).2
    cases q with
    | mk v e' hv =>
      dsimp at hqe
      subst hqe
      refine ⟨v, hv, ?_⟩
      simp only [s] at hqmin ⊢
      rw [← hqmin, Nat.sub_self]

/-- Coordinate formula for `ReducedState.reduce M f`. -/
theorem reduce_count (M : MatchingModel V) (f : M.IncPair → ℕ) (p : M.IncPair) :
    (reduce M f).count p =
      f p - (Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge)).inf'
        ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩⟩ f := by rfl

/-- Helper: one-step update of a reduced state `c` when an item arrives at incidence pair `p`
and any resulting type-`p.edge` matching is immediately realized. -/
def assignStep (c : ReducedState M) (p : M.IncPair) : ReducedState M :=
  reduce M (Function.update c.count p (c.count p + 1))

/-- Characterization of `assignStep` via `reduce`. -/
theorem assignStep_eq_reduce (c : ReducedState M) (p : M.IncPair) :
    c.assignStep p = reduce M (Function.update c.count p (c.count p + 1)) := by rfl

/-- Indicator (`0` or `1`) of whether assigning an arrival at `p` triggers a type-`p.edge` match
from reduced state `c`. -/
def assignMatchFlag (c : ReducedState M) (p : M.IncPair) : ℕ :=
  if ∀ q : M.IncPair, q.edge = p.edge → q ≠ p → 0 < c.count q then 1 else 0

/-- `c.assignMatchFlag p` is bounded by the pre-match count at every `q` on `p.edge`. -/
theorem assignMatchFlag_le (c : ReducedState M) (p q : M.IncPair) (hqe : q.edge = p.edge) :
    c.assignMatchFlag p ≤ if q = p then c.count q + 1 else c.count q := by
  unfold assignMatchFlag
  by_cases hall : ∀ r : M.IncPair, r.edge = p.edge → r ≠ p → 0 < c.count r
  · rw [ite_eq_left hall]
    by_cases hqp : q = p
    · simp [hqp]
    · simp only [hqp, ↓reduceIte]
      exact hall q hqe hqp
  · rw [ite_eq_right hall]
    exact Nat.zero_le _

/-- `c.assignMatchFlag p ≤ 1`. -/
theorem assignMatchFlag_le_one (c : ReducedState M) (p : M.IncPair) :
    c.assignMatchFlag p ≤ 1 := by
  unfold assignMatchFlag
  by_cases h : ∀ q : M.IncPair, q.edge = p.edge → q ≠ p → 0 < c.count q
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact Nat.zero_le 1

/-- Explicit coordinate formula for `assignStep c p`. -/
theorem assignStep_count (c : ReducedState M) (p q : M.IncPair) :
    (c.assignStep p).count q =
      (if q = p then c.count q + 1 else c.count q) -
        if q.edge = p.edge then c.assignMatchFlag p else 0 := by
  let f : M.IncPair → ℕ := Function.update c.count p (c.count p + 1)
  have hf : f q = if q = p then c.count q + 1 else c.count q := by
    by_cases hqp : q = p <;> simp [f, hqp]
  have hne : (Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).Nonempty :=
    ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, rfl⟩⟩
  change f q - (Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).inf' hne f = _
  rw [hf]
  set I := (Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge)).inf' hne f
  congr 1
  by_cases hqe : q.edge = p.edge
  · simp only [hqe, ↓reduceIte]
    by_cases hall : ∀ r : M.IncPair, r.edge = p.edge → r ≠ p → 0 < c.count r
    · have hflag : c.assignMatchFlag p = 1 := by
        unfold assignMatchFlag
        exact ite_eq_left hall
      rw [hflag]
      have hge : 1 ≤ I := by
        rw [Finset.le_inf'_iff]
        intro r hr
        have hre : r.edge = p.edge := (Finset.mem_filter.1 hr).2.trans hqe
        by_cases hrp : r = p
        · subst hrp
          simp [f]
        · simp only [f, Function.update_of_ne hrp]
          exact hall r hre hrp
      have hle : I ≤ 1 := by
        obtain ⟨v₀, hv₀, h0⟩ := c.exists_zero p.edge
        let r₀ : M.IncPair := ⟨v₀, p.edge, hv₀⟩
        have hr₀mem : r₀ ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hqe.symm⟩
        have hinf_le : I ≤ f r₀ := Finset.inf'_le f hr₀mem
        have hfr₀ : f r₀ ≤ 1 := by
          by_cases hrp : r₀ = p
          · have hcp : c.count p = 0 := by rw [← hrp]; exact h0
            rw [hrp]
            simp [f, hcp]
          · simp [f, Function.update_of_ne hrp, r₀, h0]
        exact hinf_le.trans hfr₀
      omega
    · have hflag : c.assignMatchFlag p = 0 := by
        unfold assignMatchFlag
        exact ite_eq_right hall
      rw [hflag]
      push Not at hall
      obtain ⟨r₀, hr₀e, hr₀ne, hr₀zero⟩ := hall
      have h0 : c.count r₀ = 0 := Nat.eq_zero_of_le_zero hr₀zero
      have hr₀mem : r₀ ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ r₀, hr₀e.trans hqe.symm⟩
      have hle : I ≤ f r₀ := Finset.inf'_le f hr₀mem
      have hfr₀ : f r₀ = 0 := by simp [f, Function.update_of_ne hr₀ne, h0]
      omega
  · simp only [hqe, ↓reduceIte]
    obtain ⟨v₀, hv₀, h0⟩ := c.exists_zero q.edge
    let r₀ : M.IncPair := ⟨v₀, q.edge, hv₀⟩
    have hr₀mem : r₀ ∈ Finset.univ.filter (fun r : M.IncPair => r.edge = q.edge) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ r₀, rfl⟩
    have hr₀ne : r₀ ≠ p := by
      intro heq
      have hedge : r₀.edge = p.edge := congrArg MatchingModel.IncPair.edge heq
      exact hqe hedge
    have hle : I ≤ f r₀ := Finset.inf'_le f hr₀mem
    have hfr₀ : f r₀ = 0 := by simp [f, Function.update_of_ne hr₀ne, r₀, h0]
    omega

/-- The set of reduced states with bounded `l1Norm` is finite. -/
theorem finite_setOf_l1Norm_le (M : MatchingModel V) (R : ℕ) :
    {c : ReducedState M | c.l1Norm ≤ R}.Finite := by
  have hsub : {c : ReducedState M | c.l1Norm ≤ R} ⊆
      ReducedState.count ⁻¹' {f : M.IncPair → ℕ | ∀ p, f p ≤ R} := by
    intro c hc p
    exact (Finset.single_le_sum (f := c.count) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)).trans hc
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage (fun _ _ _ _ h => ReducedState.ext h) ?_
  have hpi : {f : M.IncPair → ℕ | ∀ p, f p ≤ R} =
      Set.pi Set.univ (fun _ : M.IncPair => Set.Iic R) := by
    ext f; simp [Pi.le_def]
  rw [hpi]
  exact Set.Finite.pi fun _ => Set.finite_Iic R

end ReducedState

/-! ### Quadratic imbalance Lyapunov function `L_+` (Section 3.3) -/

/-- The quadratic pairwise-imbalance Lyapunov function (`main.tex:394-398`):
`L_+(c) = (1 / 4) * ∑_{e ∈ E} ∑_{u, v ∈ e} (c_{u, e} - c_{v, e})^2`,
which equals `(1 / 2) * ∑_{e ∈ E} ∑_{{u, v} ⊆ e} (c_{u, e} - c_{v, e})^2` over unordered pairs. -/
noncomputable def lyapunovPlus {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : M.IncPair → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ e : M.Edge,
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
      ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
        (c p - c q) ^ 2

/-- `L_+(c) ≥ 0` for all `c`. -/
theorem lyapunovPlus_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : M.IncPair → ℝ) : 0 ≤ lyapunovPlus M c := by
  unfold lyapunovPlus
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun (e : M.Edge) _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `L_+(0) = 0`. -/
@[simp]
theorem lyapunovPlus_zero {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    lyapunovPlus M 0 = 0 := by
  rw [lyapunovPlus, Finset.sum_eq_zero fun (e : M.Edge) _ => by simp, mul_zero]

/-- Equivalent variance-form identity for a single edge's contribution to `L_+`:
`(1/4) ∑_{p, q ∈ A_e} (c_p - c_q)^2 = (1/2)|e| ∑_{p ∈ A_e} c_p^2 - (1/2) (∑_{p ∈ A_e} c_p)^2`. -/
private theorem edge_lyapunov_eq_variance {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (e : M.Edge) (c : M.IncPair → ℝ) :
    (1 / 4 : ℝ) *
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
          (c p - c q) ^ 2 =
      (1 / 2 : ℝ) * (M.edgeCard e : ℝ) *
        (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), (c p) ^ 2) -
      (1 / 2 : ℝ) *
        (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), c p) ^ 2 := by
  set s := Finset.univ.filter (fun p : M.IncPair => p.edge = e)
  have hcard : (s.card : ℝ) = (M.edgeCard e : ℝ) := by exact_mod_cast M.card_incPair_edge e
  have hexp :
      ∑ p ∈ s, ∑ q ∈ s, (c p - c q) ^ 2 =
        2 * (s.card : ℝ) * (∑ p ∈ s, (c p) ^ 2) - 2 * (∑ p ∈ s, c p) ^ 2 := by
    have h1 : ∀ p ∈ s, ∑ q ∈ s, (c p - c q) ^ 2 =
        (s.card : ℝ) * (c p) ^ 2 - 2 * c p * (∑ q ∈ s, c q) + ∑ q ∈ s, (c q) ^ 2 := by
      intro p _
      calc
        ∑ q ∈ s, (c p - c q) ^ 2
            = ∑ q ∈ s, ((c p) ^ 2 - 2 * c p * c q + (c q) ^ 2) := by
              refine Finset.sum_congr rfl fun q _ => by ring
        _ = (∑ _q ∈ s, (c p) ^ 2) - (∑ q ∈ s, 2 * c p * c q) + ∑ q ∈ s, (c q) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (c p) ^ 2 - 2 * c p * (∑ q ∈ s, c q) + ∑ q ∈ s, (c q) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ p ∈ s, 2 * c p * (∑ q ∈ s, c q) = 2 * (∑ p ∈ s, c p) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  rw [hexp, hcard]
  ring

/-- Shifting all coordinates of an edge `e` by the same constant leaves `L_+` invariant
(`main.tex:400`). -/
theorem lyapunovPlus_shift_edge {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : M.IncPair → ℝ) (e₀ : M.Edge) (δ : ℝ) :
    lyapunovPlus M (fun p => if p.edge = e₀ then c p - δ else c p) = lyapunovPlus M c := by
  unfold lyapunovPlus
  congr 1
  refine Finset.sum_congr rfl fun (e : M.Edge) _ => ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  have hpe : p.edge = e := (Finset.mem_filter.1 hp).2
  have hqe : q.edge = e := (Finset.mem_filter.1 hq).2
  by_cases he : e = e₀
  · subst he
    simp [hpe, hqe]
  · simp [hpe, hqe, he]

/-- Exact change of `L_+` under adding `δ` to coordinate `p₀` (`main.tex:416-421`):
`L_+(c + δ e_{p₀}) - L_+(c) = δ (|e| c_{p₀} - c_e) + ((|e| - 1) / 2) δ^2`. -/
theorem lyapunovPlus_add_single {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : M.IncPair → ℝ) (p₀ : M.IncPair) (δ : ℝ) :
    lyapunovPlus M (Function.update c p₀ (c p₀ + δ)) - lyapunovPlus M c =
      δ * ((M.edgeCard p₀.edge : ℝ) * c p₀ -
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p₀.edge), c q) +
      (((M.edgeCard p₀.edge : ℝ) - 1) / 2) * δ ^ 2 := by
  unfold lyapunovPlus
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hother : ∀ e : M.Edge, e ≠ p₀.edge →
      (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
          (Function.update c p₀ (c p₀ + δ) p - Function.update c p₀ (c p₀ + δ) q) ^ 2) -
      (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
        ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
          (c p - c q) ^ 2) = 0 := by
    intro e he
    have hcongr :
        (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
            (Function.update c p₀ (c p₀ + δ) p - Function.update c p₀ (c p₀ + δ) q) ^ 2) =
        (∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e),
          ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = e),
            (c p - c q) ^ 2) := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      have hpne : p ≠ p₀ := fun h => he ((Finset.mem_filter.1 hp).2.symm.trans (congrArg _ h))
      have hqne : q ≠ p₀ := fun h => he ((Finset.mem_filter.1 hq).2.symm.trans (congrArg _ h))
      simp [Function.update_of_ne hpne, Function.update_of_ne hqne]
    rw [hcongr, sub_self]
  rw [Finset.sum_eq_single p₀.edge (fun e _ he => hother e he)
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [mul_sub, edge_lyapunov_eq_variance, edge_lyapunov_eq_variance]
  set s := Finset.univ.filter (fun q : M.IncPair => q.edge = p₀.edge)
  have hp₀s : p₀ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ p₀, rfl⟩
  have hsum1 : ∑ q ∈ s, Function.update c p₀ (c p₀ + δ) q = (∑ q ∈ s, c q) + δ := by
    rw [← Finset.add_sum_erase _ _ hp₀s, ← Finset.add_sum_erase _ _ hp₀s]
    simp only [Function.update_self]
    have hrest : ∑ q ∈ s.erase p₀, Function.update c p₀ (c p₀ + δ) q =
        ∑ q ∈ s.erase p₀, c q :=
      Finset.sum_congr rfl fun q hq => Function.update_of_ne (Finset.ne_of_mem_erase hq) _ _
    rw [hrest]
    ring
  have hsum2 : ∑ q ∈ s, (Function.update c p₀ (c p₀ + δ) q) ^ 2 =
      (∑ q ∈ s, (c q) ^ 2) + 2 * δ * c p₀ + δ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hp₀s, ← Finset.add_sum_erase _ _ hp₀s]
    simp only [Function.update_self]
    have hrest : ∑ q ∈ s.erase p₀, (Function.update c p₀ (c p₀ + δ) q) ^ 2 =
        ∑ q ∈ s.erase p₀, (c q) ^ 2 :=
      Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hrest]
    ring
  rw [hsum1, hsum2]
  ring

/-- Convenience real-valued wrapper `L_+(c)` for a `ReducedState M`. -/
noncomputable def lyapunovPlusState {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : ReducedState M) : ℝ :=
  lyapunovPlus M (fun p => (c.count p : ℝ))

/-- Expansion of `lyapunovPlusState` as `lyapunovPlus` applied to real counts. -/
theorem lyapunovPlusState_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : ReducedState M) :
    lyapunovPlusState M c = lyapunovPlus M (fun p => (c.count p : ℝ)) := by rfl

/-- `lyapunovPlusState M c ≥ 0`. -/
theorem lyapunovPlusState_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : ReducedState M) : 0 ≤ lyapunovPlusState M c :=
  lyapunovPlus_nonneg M (fun p => (c.count p : ℝ))

/-- `lyapunovPlusState M 0 = 0`. -/
@[simp]
theorem lyapunovPlusState_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) : lyapunovPlusState M 0 = 0 := by
  unfold lyapunovPlusState
  have h : (fun p : M.IncPair => ((0 : ReducedState M).count p : ℝ)) = 0 := by
    funext p; simp
  rw [h, lyapunovPlus_zero]

/-- Exact one-step increment `L_+(assignStep c p) - L_+(c)` (`main.tex:416-421`). -/
theorem lyapunovPlusState_assignStep {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (c : ReducedState M) (p : M.IncPair) :
    lyapunovPlusState M (c.assignStep p) - lyapunovPlusState M c =
      (M.edgeCard p.edge : ℝ) * (c.count p : ℝ) - (c.edgeSum p.edge : ℝ) +
      ((M.edgeCard p.edge : ℝ) - 1) / 2 := by
  unfold lyapunovPlusState
  have hshift :
      (fun q : M.IncPair => ((c.assignStep p).count q : ℝ)) =
      (fun q : M.IncPair =>
        if q.edge = p.edge then
          Function.update (fun r : M.IncPair => (c.count r : ℝ)) p ((c.count p : ℝ) + 1) q -
            (c.assignMatchFlag p : ℝ)
        else
          Function.update (fun r : M.IncPair => (c.count r : ℝ)) p ((c.count p : ℝ) + 1) q) := by
    funext q
    rw [c.assignStep_count p q]
    by_cases hqe : q.edge = p.edge
    · simp only [hqe, ↓reduceIte]
      have hle : c.assignMatchFlag p ≤ if q = p then c.count q + 1 else c.count q := by
        by_cases hall : ∀ r : M.IncPair, r.edge = p.edge → r ≠ p → 0 < c.count r
        · have hflag : c.assignMatchFlag p = 1 := by
            unfold ReducedState.assignMatchFlag
            exact ite_eq_left hall
          rw [hflag]
          by_cases hqp : q = p
          · simp [hqp]
          · simp only [hqp, ↓reduceIte]
            exact hall q hqe hqp
        · have hflag : c.assignMatchFlag p = 0 := by
            unfold ReducedState.assignMatchFlag
            exact ite_eq_right hall
          rw [hflag]
          exact Nat.zero_le _
      rw [Nat.cast_sub hle]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    · simp only [hqe, ↓reduceIte, Nat.sub_zero]
      have hqp : q ≠ p := fun h => hqe (congrArg MatchingModel.IncPair.edge h)
      simp [hqp]
  rw [hshift, lyapunovPlus_shift_edge, lyapunovPlus_add_single]
  have hsum :
      ∑ q ∈ Finset.univ.filter (fun q : M.IncPair => q.edge = p.edge), (c.count q : ℝ) =
        (c.edgeSum p.edge : ℝ) := by
    simp [ReducedState.edgeSum]
  rw [hsum]
  ring

/-- A stochastic execution (run) of an online assignment policy on `M` starting from initial
assigned buffer `X₀` (`main.tex:222-248`). At step `t + 1`, the policy chooses an `ℋ_t`-measurable
assignment rate `rate t`, assigns the arriving item to an incidence pair `assigned (t + 1)` with
conditional law `rate t`, and realizes admissible matchings strictly within dedicated edge
buffers. -/
structure OnlineAssignmentRun {V : Type u} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (X₀ : AssignedBuffer M) where
  /-- Underlying sample space `Ω`. -/
  Ω : Type u
  /-- Measurable space structure on `Ω`. -/
  mΩ : MeasurableSpace Ω
  /-- Probability measure `P`. -/
  P : @Measure Ω mΩ
  /-- `P` is a probability measure. -/
  isProb : @IsProbabilityMeasure Ω mΩ P
  /-- History filtration `(ℋ_t)_{t ∈ ℕ}`. -/
  hist : @Filtration Ω ℕ _ mΩ
  /-- Chosen assignment rate `ν(t)` adapted to `ℋ_t`. -/
  rate : ℕ → Ω → (M.IncPair → ℝ)
  /-- Every chosen `ν(t)` is a valid assignment rate. -/
  rate_valid : ∀ (t : ℕ) (ω : Ω), IsAssignmentRate M (rate t ω)
  /-- `ν_{v, e}(t)` is `ℋ_t`-measurable. -/
  rate_measurable : ∀ (t : ℕ) (p : M.IncPair), Measurable[hist t] (fun ω => rate t ω p)
  /-- Assigned incidence pair `(A_{t+1}, E_{t+1})` at step `t + 1`. -/
  assigned : ℕ → Ω → M.IncPair
  /-- `assigned (t + 1)` is `ℋ_{t+1}`-measurable. -/
  assigned_measurable : ∀ (t : ℕ) (p : M.IncPair),
    MeasurableSet[hist (t + 1)] {ω | assigned (t + 1) ω = p}
  /-- Conditional assignment law: `P(s ∩ {assigned (t+1) = p}) = ∫⁻_{s} ν(t) p dP`. -/
  assigned_law : ∀ (t : ℕ) (s : Set Ω), MeasurableSet[hist t] s → ∀ p : M.IncPair,
    P (s ∩ {ω | assigned (t + 1) ω = p}) = ∫⁻ ω in s, ENNReal.ofReal (rate t ω p) ∂P
  /-- Dedicated assigned buffer process `Xhat(t)`. -/
  buffer : ℕ → Ω → AssignedBuffer M
  /-- `Xhat(t)` is adapted to `ℋ_t`. -/
  buffer_adapted : ∀ (t : ℕ) (X : AssignedBuffer M), MeasurableSet[hist t] {ω | buffer t ω = X}
  /-- Initial assigned buffer state `Xhat(0) = X₀`. -/
  buffer_init : ∀ ω, buffer 0 ω = X₀
  /-- Admissible dedicated-buffer matching transition at step `t + 1`. -/
  buffer_step : ∀ (t : ℕ) (ω : Ω),
    AdmissibleAssignedStep M (buffer t ω) (assigned (t + 1) ω) (t + 1) (buffer (t + 1) ω)

/-- An online assignment run is stabilizing if the conditional expected clearing time
`E[τ_T | ℋ_T]` is almost surely finite for every `T ≥ 0` (`main.tex:242-246`). -/
def OnlineAssignmentRun.IsStabilizing {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {X₀ : AssignedBuffer M} (r : OnlineAssignmentRun M X₀) : Prop :=
  ∀ T : ℕ, ∀ᵐ ω ∂r.P,
    r.P⁻[fun ω' => ENat.toENNReal (clearingTime r.buffer T ω') | r.hist T] ω < ∞

/-- Characterization of `OnlineAssignmentRun.IsStabilizing`. -/
theorem OnlineAssignmentRun.isStabilizing_iff {V : Type*} [Fintype V] [DecidableEq V]
    {M : MatchingModel V} {X₀ : AssignedBuffer M} (r : OnlineAssignmentRun M X₀) :
    r.IsStabilizing ↔ ∀ T : ℕ, ∀ᵐ ω ∂r.P,
      r.P⁻[fun ω' => ENat.toENNReal (clearingTime r.buffer T ω') | r.hist T] ω < ∞ :=
  by rfl

/-- An online assignment policy specifies an online assignment run for every initial assigned
buffer state `X₀` (`main.tex:238-246`). -/
structure OnlineAssignmentPolicy {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) where
  /-- The execution starting from initial assigned buffer `X₀`. -/
  run : ∀ X₀ : AssignedBuffer M, OnlineAssignmentRun M X₀

/-- `(G, μ)` is stabilizable within the class of online assignment policies (`main.tex:246`). -/
def IsOnlineStabilizable {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) : Prop :=
  ∃ Φ : OnlineAssignmentPolicy M, ∀ X₀ : AssignedBuffer M, (Φ.run X₀).IsStabilizing

/-- Characterization of `IsOnlineStabilizable`. -/
theorem isOnlineStabilizable_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    IsOnlineStabilizable M ↔
      ∃ Φ : OnlineAssignmentPolicy M, ∀ X₀ : AssignedBuffer M, (Φ.run X₀).IsStabilizing :=
  by rfl

/-! ### Reassignment rates and general-policy criterion `(eq:gencond)` (Section 4) -/

/-- A reassignment triple `(v, e, e')` with `v ∈ e` and `v ∈ e'` (`main.tex:496`). -/
@[ext]
structure ReassignTriple {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) where
  /-- The vertex class `v ∈ V`. -/
  vertex : V
  /-- Source hyperedge `e ∋ v`. -/
  src : M.Edge
  /-- Destination hyperedge `e' ∋ v`. -/
  dst : M.Edge
  /-- Witness `v ∈ e`. -/
  mem_src : vertex ∈ src.1
  /-- Witness `v ∈ e'`. -/
  mem_dst : vertex ∈ dst.1

namespace ReassignTriple

variable {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}

instance instDecidableEq (M : MatchingModel V) : DecidableEq (ReassignTriple M) :=
  fun t₁ t₂ => decidable_of_iff (t₁.vertex = t₂.vertex ∧ t₁.src = t₂.src ∧ t₁.dst = t₂.dst)
    (ReassignTriple.ext_iff.symm)

/-- The source incidence pair `(v, e)` of a reassignment triple. -/
def srcPair (t : ReassignTriple M) : M.IncPair := ⟨t.vertex, t.src, t.mem_src⟩

/-- The destination incidence pair `(v, e')` of a reassignment triple. -/
def dstPair (t : ReassignTriple M) : M.IncPair := ⟨t.vertex, t.dst, t.mem_dst⟩

@[simp]
theorem srcPair_vertex (t : ReassignTriple M) : t.srcPair.vertex = t.vertex := by rfl

@[simp]
theorem srcPair_edge (t : ReassignTriple M) : t.srcPair.edge = t.src := by rfl

@[simp]
theorem dstPair_vertex (t : ReassignTriple M) : t.dstPair.vertex = t.vertex := by rfl

@[simp]
theorem dstPair_edge (t : ReassignTriple M) : t.dstPair.edge = t.dst := by rfl

/-- Equivalence with `(p : M.IncPair) × {e' : M.Edge // p.vertex ∈ e'.1}` giving `Fintype`. -/
def equivSigma (M : MatchingModel V) :
    ReassignTriple M ≃ (p : M.IncPair) × {e' : M.Edge // p.vertex ∈ e'.1} where
  toFun t := ⟨t.srcPair, ⟨t.dst, t.mem_dst⟩⟩
  invFun x := ⟨x.1.vertex, x.1.edge, x.2.1, x.1.mem, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (M : MatchingModel V) : Fintype (ReassignTriple M) :=
  Fintype.ofEquiv _ (equivSigma M).symm

end ReassignTriple

/-- Literal per-vertex-normalized reassignment rate from Definition 4.1 (`main.tex:494-503`):
`γ ≥ 0`, `γ_{v, e, e'} = 0` for `(v, e) ∉ U`, and `∑_{e, e' ∋ v} γ_{v, e, e'} = 1` for every `v`.
(Unsatisfiable whenever some vertex `v` does not appear in `U`, e.g. `U = ∅`; see
`Formalization Notes`.) -/
def IsLiteralReassignmentRate {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) (γ : ReassignTriple M → ℝ) : Prop :=
  (∀ t : ReassignTriple M, 0 ≤ γ t) ∧
  (∀ t : ReassignTriple M, t.srcPair ∉ U → γ t = 0) ∧
  ∀ v : V, ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.vertex = v), γ t = 1

/-- Characterization of `IsLiteralReassignmentRate`. -/
theorem isLiteralReassignmentRate_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) (γ : ReassignTriple M → ℝ) :
    IsLiteralReassignmentRate M U γ ↔
      (∀ t : ReassignTriple M, 0 ≤ γ t) ∧
      (∀ t : ReassignTriple M, t.srcPair ∉ U → γ t = 0) ∧
      ∀ v : V, ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.vertex = v), γ t = 1 :=
  by rfl

/-- Repaired reassignment rate adapted to support `U` (`main.tex:494-510`):
`γ ≥ 0`, `γ_{v, e, e'} = 0` for `(v, e) ∉ U`, and global sub-probability normalization
`∑_{v, e, e'} γ_{v, e, e'} ≤ 1` (matching `main.tex:508`, "with probability `γ_{v, e, e'}` we
reassign one class-`v` item from `e` to `e'`"). -/
def IsReassignmentRate {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) (γ : ReassignTriple M → ℝ) : Prop :=
  (∀ t : ReassignTriple M, 0 ≤ γ t) ∧
  (∀ t : ReassignTriple M, t.srcPair ∉ U → γ t = 0) ∧
  ∑ t : ReassignTriple M, γ t ≤ 1

/-- Characterization of `IsReassignmentRate`. -/
theorem isReassignmentRate_iff {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) (γ : ReassignTriple M → ℝ) :
    IsReassignmentRate M U γ ↔
      (∀ t : ReassignTriple M, 0 ≤ γ t) ∧
      (∀ t : ReassignTriple M, t.srcPair ∉ U → γ t = 0) ∧
      ∑ t : ReassignTriple M, γ t ≤ 1 :=
  by rfl

/-- The zero tuple is always a valid repaired reassignment rate adapted to any support `U`. -/
theorem isReassignmentRate_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (U : Finset M.IncPair) :
    IsReassignmentRate M U 0 :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩

/-- Net reassignment rate `Γ_{v, e} = ∑_{e' ∋ v} (γ_{v, e', e} - γ_{v, e, e'})`
(`main.tex:528`). Self-reassignment terms `e' = e` cancel automatically. -/
def netReassignment {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (γ : ReassignTriple M → ℝ) (p : M.IncPair) : ℝ :=
  (∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dstPair = p), γ t) -
    ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.srcPair = p), γ t

/-- Sum formula for `netReassignment`. -/
theorem netReassignment_eq {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (γ : ReassignTriple M → ℝ) (p : M.IncPair) :
    netReassignment γ p =
      (∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dstPair = p), γ t) -
        ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.srcPair = p), γ t := by rfl

/-- Total net reassignment rate `Γ_e = ∑_{v ∈ e} Γ_{v, e}` into edge `e` (`main.tex:528`). -/
def edgeNetReassignment {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (γ : ReassignTriple M → ℝ) (e : M.Edge) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), netReassignment γ p

/-- Sum formula for `edgeNetReassignment`. -/
theorem edgeNetReassignment_eq {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (γ : ReassignTriple M → ℝ) (e : M.Edge) :
    edgeNetReassignment γ e =
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.edge = e), netReassignment γ p := by rfl

@[simp]
theorem netReassignment_zero {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (p : M.IncPair) : netReassignment (M := M) 0 p = 0 := by
  simp [netReassignment]

@[simp]
theorem edgeNetReassignment_zero {V : Type*} [Fintype V] [DecidableEq V] {M : MatchingModel V}
    (e : M.Edge) : edgeNetReassignment (M := M) 0 e = 0 := by
  simp [edgeNetReassignment]

/-- Net reassignment preserves every vertex's total count: `∑_{e ∋ v} Γ_{v, e} = 0`. -/
theorem sum_netReassignment_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (M : MatchingModel V) (γ : ReassignTriple M → ℝ) (v : V) :
    ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v), netReassignment γ p = 0 := by
  unfold netReassignment
  rw [Finset.sum_sub_distrib]
  have hdst :
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
        ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.dstPair = p), γ t =
      ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.vertex = v), γ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ReassignTriple.dstPair)
      (t := Finset.univ.filter (fun p : M.IncPair => p.vertex = v))]
    · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨by rw [← (Finset.mem_filter.1 hp).2, ← h]; rfl, h⟩, fun h => h.2⟩
    · intro t ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2⟩
  have hsrc :
      ∑ p ∈ Finset.univ.filter (fun p : M.IncPair => p.vertex = v),
        ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.srcPair = p), γ t =
      ∑ t ∈ Finset.univ.filter (fun t : ReassignTriple M => t.vertex = v), γ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ReassignTriple.srcPair)
      (t := Finset.univ.filter (fun p : M.IncPair => p.vertex = v))]
    · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨by rw [← (Finset.mem_filter.1 hp).2, ← h]; rfl, h⟩, fun h => h.2⟩
    · intro t ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2⟩
  rw [hdst, hsrc, sub_self]

/-- Literal condition `(eq:gencond)` using `IsLiteralReassignmentRate` (`main.tex:541-548`). -/
def LiteralGenCond {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) : Prop :=
  ∀ U : Finset M.IncPair, IsSupport M U →
    ∃ (ν : M.IncPair → ℝ) (γ : ReassignTriple M → ℝ) (α : ℝ),
      IsAssignmentRate M ν ∧ IsLiteralReassignmentRate M U γ ∧ 0 ≤ α ∧ α ≤ 1 ∧
      ∀ p ∈ U, α * ν p + (1 - α) * netReassignment γ p <
        (α * edgeRate ν p.edge + (1 - α) * edgeNetReassignment γ p.edge) /
          (M.edgeCard p.edge : ℝ)

/-- Characterization of `LiteralGenCond`. -/
theorem literalGenCond_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    LiteralGenCond M ↔
      ∀ U : Finset M.IncPair, IsSupport M U →
        ∃ (ν : M.IncPair → ℝ) (γ : ReassignTriple M → ℝ) (α : ℝ),
          IsAssignmentRate M ν ∧ IsLiteralReassignmentRate M U γ ∧ 0 ≤ α ∧ α ≤ 1 ∧
          ∀ p ∈ U, α * ν p + (1 - α) * netReassignment γ p <
            (α * edgeRate ν p.edge + (1 - α) * edgeNetReassignment γ p.edge) /
              (M.edgeCard p.edge : ℝ) :=
  by rfl

/-- Repaired condition `(eq:gencond)` (`main.tex:541-548`) with global sub-probability reassignment
rates `IsReassignmentRate M U γ`. -/
def GenCond {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) : Prop :=
  ∀ U : Finset M.IncPair, IsSupport M U →
    ∃ (ν : M.IncPair → ℝ) (γ : ReassignTriple M → ℝ) (α : ℝ),
      IsAssignmentRate M ν ∧ IsReassignmentRate M U γ ∧ 0 ≤ α ∧ α ≤ 1 ∧
      ∀ p ∈ U, α * ν p + (1 - α) * netReassignment γ p <
        (α * edgeRate ν p.edge + (1 - α) * edgeNetReassignment γ p.edge) /
          (M.edgeCard p.edge : ℝ)

/-- Characterization of `GenCond`. -/
theorem genCond_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    GenCond M ↔
      ∀ U : Finset M.IncPair, IsSupport M U →
        ∃ (ν : M.IncPair → ℝ) (γ : ReassignTriple M → ℝ) (α : ℝ),
          IsAssignmentRate M ν ∧ IsReassignmentRate M U γ ∧ 0 ≤ α ∧ α ≤ 1 ∧
          ∀ p ∈ U, α * ν p + (1 - α) * netReassignment γ p <
            (α * edgeRate ν p.edge + (1 - α) * edgeNetReassignment γ p.edge) /
              (M.edgeCard p.edge : ℝ) :=
  by rfl

/-! ### Incidence-matrix criterion `(eq:inccond)` and graph criterion `NCOND` (Sections 5–6) -/

/-- Condition `(eq:inccond)` (`main.tex:633-637`): the incidence matrix `A` is surjective and
`A λ = μ` admits a strictly positive solution `λ ∈ ℝ_{> 0}^E`. -/
def IncCond {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) : Prop :=
  Function.Surjective M.incidenceMatrix.mulVecLin ∧
  ∃ lam : M.Edge → ℝ, (∀ e : M.Edge, 0 < lam e) ∧ M.incidenceMatrix.mulVec lam = M.arrivalRate

/-- Characterization of `IncCond`. -/
theorem incCond_iff {V : Type*} [Fintype V] [DecidableEq V] (M : MatchingModel V) :
    IncCond M ↔
      Function.Surjective M.incidenceMatrix.mulVecLin ∧
      ∃ lam : M.Edge → ℝ, (∀ e : M.Edge, 0 < lam e) ∧
        M.incidenceMatrix.mulVec lam = M.arrivalRate :=
  by rfl

/-- Graph stability criterion `NCOND` (`main.tex:253-256, 754-756, 791`): for every nonempty
independent set `I` of a finite simple graph `G`, `μ(I) < μ(N(I))`. -/
def NCond {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ) : Prop :=
  ∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
    ∑ u ∈ I, μ u < ∑ v ∈ Finset.univ.filter (fun v : V => ∃ u ∈ I, G.Adj u v), μ v

/-- Characterization of `NCond`. -/
theorem nCond_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℝ) :
    NCond G μ ↔
      ∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
        ∑ u ∈ I, μ u < ∑ v ∈ Finset.univ.filter (fun v : V => ∃ u ∈ I, G.Adj u v), μ v :=
  by rfl

end Papers.arxiv_2607_23778
end
