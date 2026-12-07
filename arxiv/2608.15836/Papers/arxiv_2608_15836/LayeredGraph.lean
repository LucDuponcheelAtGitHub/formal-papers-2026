module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Jackiewicz, Adam Kasperski, Pawel
   Zielinski, "Recoverable robust representatives selection problem under interval continuous
   budgeted uncertainty", arXiv:2608.15836, https://arxiv.org/abs/2608.15836. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Layered
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2608_15836.Adversarial
public import Papers.arxiv_2608_15836.Defs
public import Papers.arxiv_2608_15836.Subproblem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_15836.Reformulation

/-!
# Layered digraph `G^\beta` and Lemma 3 (Section 4, Part 2)

Constructs the layered digraph `G^\beta = (V, A)` of Section 4 (`main.tex:397--433`) using
`Cslib.LayeredDigraph`, proves its exact size bounds (`|V_i| = O(n^2 m)`, `|V| = O(n^3 m)`,
out-degree `O(m)`, `|A| = O(n^3 m^2)`), and formalizes Lemma 3:

* `lsp_of_path`: the `(\Leftarrow)` direction holds unconditionally for every fixed `β ∈ [0, 1]`.
* `lsp_fixed_beta_counterexample`: public compiling counterexample (`n = 4, m_i = 2, r = 1,
  β = 1/4 ∈ B`) disproving the literal fixed-`β` `(\Rightarrow)` claim in `main.tex:424--427`.
* `lsp_of_vertex`: the sharp `(\Rightarrow)` direction holds for every vertex `(y, α, β)` of
  the adversarial LP polyhedron (Eqs. (15)–(20)), where `β` is a free variable.
* `lsp_iff_exists_beta`: sharp global equivalence over `β ∈ betaCandidates`, recovering the full
  correctness of the Section 4 algorithm and Theorem 1.
-/

public section

namespace Papers.arxiv_2608_15836

section GraphConstruction

/-- Vertex of the layered digraph `G^\beta` (`main.tex:397--408`):
either a state `(i, a, bIdx)` in layer `V_i` (`0 ≤ i ≤ n`) representing accumulated label
`L_i = a + (bIdx - i * (m - 1)) * β`, or the unique sink node `t` in layer `V_{n+1}`. -/
inductive LayeredVertex (n m : ℕ) : Type
  /-- Node in layer `V_i` (`0 ≤ i ≤ n`) with `l₁ = a ≤ i` and shifted `l₂ - l₃ = bIdx - i(m-1)`. -/
  | state (i : Fin (n + 1)) (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1))
  /-- Terminal sink node `t` in layer `V_{n+1}`. -/
  | sink
  deriving DecidableEq

/-- Equivalence between `LayeredVertex n m` and `(Σ i, Fin (i + 1) × Fin (i * m + 1)) ⊕ Unit`. -/
def layeredVertexEquiv (n m : ℕ) :
    LayeredVertex n m ≃
      (Σ i : Fin (n + 1), Fin (i.1 + 1) × Fin (i.1 * m + 1)) ⊕ Unit where
  toFun
    | LayeredVertex.state i a bIdx => Sum.inl ⟨i, (a, bIdx)⟩
    | LayeredVertex.sink => Sum.inr ()
  invFun
    | Sum.inl ⟨i, (a, bIdx)⟩ => LayeredVertex.state i a bIdx
    | Sum.inr () => LayeredVertex.sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨i, ⟨a, b⟩⟩ | ⟨⟩ <;> rfl

/-- `Fintype` instance on `LayeredVertex n m`. -/
instance instFintypeLayeredVertex (n m : ℕ) : Fintype (LayeredVertex n m) :=
  Fintype.ofEquiv _ (layeredVertexEquiv n m).symm

/-- Unique source node `s ∈ V_0` with label `0`. -/
def layeredSource (n m : ℕ) : LayeredVertex n m :=
  LayeredVertex.state ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, by simp⟩

/-- Unique sink node `t ∈ V_{n+1}`. -/
def layeredSink (n m : ℕ) : LayeredVertex n m := LayeredVertex.sink

/-- Layer index `0, 1, ..., n, n + 1` of a vertex in `G^\beta`. -/
def layeredLayer {n m : ℕ} : LayeredVertex n m → ℕ
  | LayeredVertex.state i _ _ => i.1
  | LayeredVertex.sink => n + 1

/-- Accumulated numeric label `L_i = l_1 + (l_2 - l_3) β` of a vertex (and `r` for `sink`). -/
def vertexLabel {K : Type*} [Ring K] {n m : ℕ} (r : ℕ) (β : K) : LayeredVertex n m → K
  | LayeredVertex.state i a bIdx =>
      (a.1 : K) + (((bIdx.1 : ℤ) - ((i.1 * (m - 1) : ℕ) : ℤ) : ℤ) : K) * β
  | LayeredVertex.sink => (r : K)

/-- Evaluation of `vertexLabel` on a state vertex. -/
@[simp]
theorem vertexLabel_state {K : Type*} [Ring K] {n m : ℕ} (r : ℕ) (β : K)
    (i : Fin (n + 1)) (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1)) :
    vertexLabel r β (LayeredVertex.state i a bIdx) =
      (a.1 : K) + (((bIdx.1 : ℤ) - ((i.1 * (m - 1) : ℕ) : ℤ) : ℤ) : K) * β := by
  unfold vertexLabel; rfl

/-- Evaluation of `vertexLabel` on the sink vertex. -/
@[simp]
theorem vertexLabel_sink {K : Type*} [Ring K] {n m : ℕ} (r : ℕ) (β : K) :
    vertexLabel (n := n) (m := m) r β LayeredVertex.sink = (r : K) := by
  unfold vertexLabel; rfl

/-- `bIdx` shift added when taking a `GammaTag m` transition from layer `i` to `i + 1`. -/
def tagBShift {m : ℕ} : GammaTag m → ℕ
  | GammaTag.zero => m - 1
  | GammaTag.beta => m
  | GammaTag.oneSub ℓ => m - 1 - ℓ.1

/-- `tagBShift` on `GammaTag.zero`. -/
@[simp]
theorem tagBShift_zero {m : ℕ} : tagBShift (GammaTag.zero : GammaTag m) = m - 1 := by
  unfold tagBShift; rfl

/-- `tagBShift` on `GammaTag.beta`. -/
@[simp]
theorem tagBShift_beta {m : ℕ} : tagBShift (GammaTag.beta : GammaTag m) = m := by
  unfold tagBShift; rfl

/-- `tagBShift` on `GammaTag.oneSub ℓ`. -/
@[simp]
theorem tagBShift_oneSub {m : ℕ} (ℓ : Fin m) :
    tagBShift (GammaTag.oneSub ℓ) = m - 1 - ℓ.1 := by
  unfold tagBShift; rfl

/-- Deterministic transition from `(i, a, bIdx)` (`i < n`) along `tag : GammaTag m`. -/
def stepState {n m : ℕ} (hm : 1 ≤ m) {i : Fin (n + 1)} (hi : i.1 < n)
    (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1)) (tag : GammaTag m) :
    LayeredVertex n m :=
  let i' : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
  let a' : Fin (i'.1 + 1) := ⟨a.1 + gammaAInc tag, by
    cases tag <;> (simp only [gammaAInc_zero, gammaAInc_beta, gammaAInc_oneSub, i']; omega)⟩
  let bIdx' : Fin (i'.1 * m + 1) := ⟨bIdx.1 + tagBShift tag, by
    cases tag with
    | zero =>
      simp only [tagBShift, i', Nat.add_mul, one_mul]
      omega
    | beta =>
      simp only [tagBShift, i', Nat.add_mul, one_mul]
      omega
    | oneSub ℓ =>
      simp only [tagBShift, i', Nat.add_mul, one_mul]
      have hℓ := ℓ.2
      omega⟩
  LayeredVertex.state i' a' bIdx'

/-- Formula for `stepState` in terms of `LayeredVertex.state`. -/
theorem stepState_eq {n m : ℕ} (hm : 1 ≤ m) {i : Fin (n + 1)} (hi : i.1 < n)
    (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1)) (tag : GammaTag m)
    (ha' : a.1 + gammaAInc tag < (i.1 + 1) + 1)
    (hb' : bIdx.1 + tagBShift tag < (i.1 + 1) * m + 1) :
    stepState hm hi a bIdx tag =
      LayeredVertex.state ⟨i.1 + 1, by omega⟩ ⟨a.1 + gammaAInc tag, ha'⟩
        ⟨bIdx.1 + tagBShift tag, hb'⟩ := by
  unfold stepState; rfl

/-- `stepState` adds `gammaVal β tag` to `vertexLabel`. -/
theorem stepState_label {K : Type*} [CommRing K] {n m : ℕ} (hm : 1 ≤ m) (r : ℕ) (β : K)
    {i : Fin (n + 1)} (hi : i.1 < n) (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1))
    (tag : GammaTag m) :
    vertexLabel r β (stepState hm hi a bIdx tag) =
      vertexLabel r β (LayeredVertex.state i a bIdx) + gammaVal β tag := by
  have hb : (((bIdx.1 + tagBShift tag : ℕ) : ℤ) - (((i.1 + 1) * (m - 1) : ℕ) : ℤ)) =
      ((bIdx.1 : ℤ) - ((i.1 * (m - 1) : ℕ) : ℤ)) + gammaBInc tag := by
    cases tag with
    | zero =>
      simp only [tagBShift, gammaBInc_zero, Nat.add_mul, one_mul]
      omega
    | beta =>
      simp only [tagBShift, gammaBInc_beta, Nat.add_mul, one_mul]
      omega
    | oneSub ℓ =>
      simp only [tagBShift, gammaBInc_oneSub, Nat.add_mul, one_mul]
      have hℓ := ℓ.2
      omega
  have hbK : ((((bIdx.1 + tagBShift tag : ℕ) : ℤ) - (((i.1 + 1) * (m - 1) : ℕ) : ℤ) : ℤ) : K) =
      (((bIdx.1 : ℤ) - ((i.1 * (m - 1) : ℕ) : ℤ) : ℤ) : K) + (gammaBInc tag : K) := by
    have h1 := congrArg (Int.cast (R := K)) hb
    simpa [Int.cast_add] using h1
  rw [gammaVal_eq_affine]
  simp only [stepState, vertexLabel]
  rw [hbK]
  push_cast
  ring

/-- `stepState` is injective in `tag` (no parallel arcs exist between two states). -/
theorem stepState_injective_tag {n m : ℕ} (hm : 1 ≤ m) {i : Fin (n + 1)} (hi : i.1 < n)
    (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1)) :
    Function.Injective (stepState hm hi a bIdx) := by
  intro t₁ t₂ h
  simp only [stepState, LayeredVertex.state.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at h
  obtain ⟨ha, hb⟩ := h
  cases t₁ with
  | zero =>
    cases t₂ with
    | zero => rfl
    | beta => simp [tagBShift] at hb; omega
    | oneSub ℓ => simp at ha
  | beta =>
    cases t₂ with
    | zero => simp [tagBShift] at hb; omega
    | beta => rfl
    | oneSub ℓ => simp at ha
  | oneSub ℓ₁ =>
    cases t₂ with
    | zero => simp at ha
    | beta => simp at ha
    | oneSub ℓ₂ =>
      simp only [tagBShift] at hb
      have h1 := ℓ₁.2
      have h2 := ℓ₂.2
      congr 1
      exact Fin.ext (by omega)

/-- Recover the unique `GammaTag m` labeling a transition from `u` to `v`, if any. -/
def edgeTag {n m : ℕ} : LayeredVertex n m → LayeredVertex n m → Option (GammaTag m)
  | LayeredVertex.state _ a bIdx, LayeredVertex.state _ a' bIdx' =>
      let da := a'.1 - a.1
      let db := bIdx'.1 - bIdx.1
      if da = 0 ∧ db = m - 1 then some GammaTag.zero
      else if da = 0 ∧ db = m then some GammaTag.beta
      else if h : da = 1 ∧ db < m then some (GammaTag.oneSub ⟨m - 1 - db, by omega⟩)
      else none
  | _, _ => none

/-- `edgeTag` recovers `tag` from `stepState`. -/
theorem edgeTag_stepState {n m : ℕ} (hm : 1 ≤ m) {i : Fin (n + 1)} (hi : i.1 < n)
    (a : Fin (i.1 + 1)) (bIdx : Fin (i.1 * m + 1)) (tag : GammaTag m) :
    edgeTag (LayeredVertex.state i a bIdx) (stepState hm hi a bIdx tag) = some tag := by
  cases tag with
  | zero => simp [edgeTag, stepState, tagBShift]
  | beta =>
    have hne : m ≠ m - 1 := by omega
    simp [edgeTag, stepState, tagBShift, hne]
  | oneSub ℓ =>
    have hℓ := ℓ.2
    have hlt : m - 1 - ℓ.1 < m := by omega
    have hinv : (⟨m - 1 - (m - 1 - ℓ.1), by omega⟩ : Fin m) = ℓ := by
      apply Fin.ext; dsimp only; omega
    simp only [edgeTag, stepState, gammaAInc_oneSub, tagBShift, Nat.add_sub_cancel_left]
    simp [hlt, hinv]

section DigraphAndSizes

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Adjacency relation of the layered digraph `G^\beta` (`main.tex:406--408`). -/
def layeredAdj (inst : RRRSInstance K) (β : K) :
    LayeredVertex inst.n inst.maxGroupSize → LayeredVertex inst.n inst.maxGroupSize → Prop
  | LayeredVertex.state i a bIdx, v =>
      if hi : i.1 < inst.n then
        ∃ tag : GammaTag inst.maxGroupSize,
          IsValidGamma inst ⟨i.1, hi⟩ (gammaVal β tag) ∧
          v = stepState inst.maxGroupSize_pos hi a bIdx tag
      else
        v = LayeredVertex.sink ∧
          (inst.r : K) ≤ vertexLabel inst.r β (LayeredVertex.state i a bIdx)
  | LayeredVertex.sink, _ => False

/-- The layered digraph `G^\beta = (V, A)` of Section 4 (`main.tex:397--421`) instantiated as a
`Cslib.LayeredDigraph`. -/
def layeredDigraph (inst : RRRSInstance K) (β : K) :
    Cslib.LayeredDigraph (LayeredVertex inst.n inst.maxGroupSize) where
  Adj := layeredAdj inst β
  layer := layeredLayer
  layer_adj {u v} h := by
    cases u with
    | sink => exact False.elim h
    | state i a bIdx =>
      simp only [layeredAdj] at h
      split_ifs at h with hi
      · obtain ⟨tag, _, rfl⟩ := h
        rfl
      · rcases h with ⟨rfl, _⟩
        simp only [layeredLayer]
        omega

/-- Layer size bound `|V_i| ≤ (n + 1) * (n * m + 1) = O(n^2 m)` (`main.tex:419`). -/
theorem layer_card_le (n m k : ℕ) :
    (Finset.univ.filter (fun v : LayeredVertex n m ↦ layeredLayer v = k)).card ≤
      (n + 1) * (n * m + 1) := by
  by_cases hk : k ≤ n
  · let i : Fin (n + 1) := ⟨k, by omega⟩
    let emb : Fin (i.1 + 1) × Fin (i.1 * m + 1) ↪ LayeredVertex n m :=
      ⟨fun p ↦ LayeredVertex.state i p.1 p.2, fun p q h ↦ by
        simp only [LayeredVertex.state.injEq, heq_eq_eq, true_and] at h
        exact Prod.ext h.1 h.2⟩
    have hsub : Finset.univ.filter (fun v : LayeredVertex n m ↦ layeredLayer v = k) ⊆
        Finset.univ.map emb := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      cases v with
      | sink => simp [layeredLayer] at hv; omega
      | state j a b =>
        simp only [layeredLayer] at hv
        have hj : j = i := Fin.ext hv
        subst hj
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨(a, b), rfl⟩
    calc (Finset.univ.filter (fun v : LayeredVertex n m ↦ layeredLayer v = k)).card
        ≤ (Finset.univ.map emb).card := Finset.card_le_card hsub
      _ = (k + 1) * (k * m + 1) := by
          simp [Finset.card_map, Fintype.card_prod, i]
      _ ≤ (n + 1) * (n * m + 1) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right m hk) 1)
  · by_cases hk1 : k = n + 1
    · subst hk1
      have hsub : Finset.univ.filter (fun v : LayeredVertex n m ↦ layeredLayer v = n + 1) ⊆
          {LayeredVertex.sink} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        cases v with
        | sink => simp
        | state j _ _ => simp [layeredLayer] at hv; omega
      calc (Finset.univ.filter (fun v : LayeredVertex n m ↦ layeredLayer v = n + 1)).card
          ≤ ({LayeredVertex.sink} : Finset (LayeredVertex n m)).card := Finset.card_le_card hsub
        _ = 1 := by simp
        _ ≤ (n + 1) * (n * m + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _)
    · have hempty : Finset.univ.filter (fun v : LayeredVertex n m ↦ layeredLayer v = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _
        cases v with
        | sink => simp [layeredLayer]; omega
        | state j _ _ => simp [layeredLayer]; omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

/-- Total vertex bound `|V| ≤ (n + 1)^2 * (n * m + 1) + 1 = O(n^3 m)` (`main.tex:419`). -/
theorem total_vertices_card_le (n m : ℕ) :
    Fintype.card (LayeredVertex n m) ≤ (n + 1) ^ 2 * (n * m + 1) + 1 := by
  rw [Fintype.card_congr (layeredVertexEquiv n m), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_unit]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ i : Fin (n + 1), Fintype.card (Fin (i.1 + 1) × Fin (i.1 * m + 1))
      = ∑ i : Fin (n + 1), (i.1 + 1) * (i.1 * m + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ by simp
    _ ≤ ∑ _i : Fin (n + 1), (n + 1) * (n * m + 1) := by
        refine Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_right m (by omega)) 1)
    _ = (n + 1) ^ 2 * (n * m + 1) := by
        simp [Finset.sum_const, pow_two, mul_assoc]

omit [IsStrictOrderedRing K] in
/-- Out-degree bound: every vertex of `G^\beta` has at most `m + 2 = O(m)` outgoing arcs
(`main.tex:420`). -/
theorem out_degree_le (inst : RRRSInstance K) (β : K)
    (u : LayeredVertex inst.n inst.maxGroupSize) :
    (by classical exact (Finset.univ.filter (fun v ↦ (layeredDigraph inst β).Adj u v)).card) ≤
      inst.maxGroupSize + 2 := by
  classical
  cases u with
  | sink =>
    have hempty : Finset.univ.filter (fun v ↦ (layeredDigraph inst β).Adj LayeredVertex.sink v) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      exact id
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  | state i a bIdx =>
    by_cases hi : i.1 < inst.n
    · let img : Finset (LayeredVertex inst.n inst.maxGroupSize) :=
        (allGammaTags inst.maxGroupSize).toFinset.image
          (stepState inst.maxGroupSize_pos hi a bIdx)
      have hsub : Finset.univ.filter
          (fun v ↦ (layeredDigraph inst β).Adj (LayeredVertex.state i a bIdx) v) ⊆ img := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, layeredDigraph, layeredAdj,
          hi, ↓reduceDIte] at hv
        obtain ⟨tag, _, rfl⟩ := hv
        exact Finset.mem_image.mpr ⟨tag, List.mem_toFinset.mpr (mem_allGammaTags tag), rfl⟩
      calc (Finset.univ.filter
              (fun v ↦ (layeredDigraph inst β).Adj (LayeredVertex.state i a bIdx) v)).card
          ≤ img.card := Finset.card_le_card hsub
        _ ≤ (allGammaTags inst.maxGroupSize).toFinset.card := Finset.card_image_le
        _ ≤ (allGammaTags inst.maxGroupSize).length := List.toFinset_card_le _
        _ = inst.maxGroupSize + 2 := allGammaTags_length inst.maxGroupSize
    · have hsub : Finset.univ.filter
          (fun v ↦ (layeredDigraph inst β).Adj (LayeredVertex.state i a bIdx) v) ⊆
          {LayeredVertex.sink} := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, layeredDigraph, layeredAdj,
          hi, ↓reduceDIte] at hv
        simp [hv.1]
      calc (Finset.univ.filter
              (fun v ↦ (layeredDigraph inst β).Adj (LayeredVertex.state i a bIdx) v)).card
          ≤ ({LayeredVertex.sink} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := by simp
        _ ≤ inst.maxGroupSize + 2 := by omega

omit [IsStrictOrderedRing K] in
/-- Total arc bound `|A| ≤ ((n + 1)^2 * (n * m + 1) + 1) * (m + 2) = O(n^3 m^2)`
(`main.tex:421`). -/
theorem total_arcs_card_le (inst : RRRSInstance K) (β : K) :
    (by classical exact (Finset.univ.filter
      (fun e : LayeredVertex inst.n inst.maxGroupSize × LayeredVertex inst.n inst.maxGroupSize ↦
        (layeredDigraph inst β).Adj e.1 e.2)).card) ≤
      ((inst.n + 1) ^ 2 * (inst.n * inst.maxGroupSize + 1) + 1) * (inst.maxGroupSize + 2) := by
  classical
  have hbij : (Finset.univ.filter
      (fun e : LayeredVertex inst.n inst.maxGroupSize × LayeredVertex inst.n inst.maxGroupSize ↦
        (layeredDigraph inst β).Adj e.1 e.2)).card =
      ∑ u : LayeredVertex inst.n inst.maxGroupSize,
        (Finset.univ.filter (fun v ↦ (layeredDigraph inst β).Adj u v)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun e _ ↦ ⟨e.1, e.2⟩) ?_ ?_ ?_
    · intro ⟨u, v⟩ h; simpa using h
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      have h1 := congrArg Sigma.fst h
      have h2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h1 h2
    · intro ⟨u, v⟩ h; exact ⟨(u, v), by simpa using h, rfl⟩
  rw [hbij]
  calc ∑ u : LayeredVertex inst.n inst.maxGroupSize,
          (Finset.univ.filter (fun v ↦ (layeredDigraph inst β).Adj u v)).card
      ≤ ∑ _u : LayeredVertex inst.n inst.maxGroupSize, (inst.maxGroupSize + 2) :=
        Finset.sum_le_sum fun u _ ↦ out_degree_le inst β u
    _ = Fintype.card (LayeredVertex inst.n inst.maxGroupSize) * (inst.maxGroupSize + 2) := by
        simp [Finset.sum_const]
    _ ≤ ((inst.n + 1) ^ 2 * (inst.n * inst.maxGroupSize + 1) + 1) * (inst.maxGroupSize + 2) :=
        Nat.mul_le_mul_right _ (total_vertices_card_le inst.n inst.maxGroupSize)

/-- Cost of a directed arc `(u, v)` in `G^\beta`: `f_{i+1}^\gamma` on layer transitions and `0` on
terminal arcs to `sink` (`main.tex:407`). -/
def edgeCost (inst : RRRSInstance K) (β : K)
    (u v : LayeredVertex inst.n inst.maxGroupSize) : K :=
  match u with
  | LayeredVertex.state i _ _ =>
      if hi : i.1 < inst.n then
        match edgeTag u v with
        | some tag => groupArcCost inst ⟨i.1, hi⟩ β (gammaVal β tag)
        | none => 0
      else 0
  | LayeredVertex.sink => 0

omit [IsStrictOrderedRing K] in
/-- Edge cost along a `stepState` transition equals `groupArcCost` (`f_{i+1}^\gamma`). -/
theorem edgeCost_stepState (inst : RRRSInstance K) (β : K)
    {i : Fin (inst.n + 1)} (hi : i.1 < inst.n) (a : Fin (i.1 + 1))
    (bIdx : Fin (i.1 * inst.maxGroupSize + 1)) (tag : GammaTag inst.maxGroupSize) :
    edgeCost inst β (LayeredVertex.state i a bIdx)
        (stepState inst.maxGroupSize_pos hi a bIdx tag) =
      groupArcCost inst ⟨i.1, hi⟩ β (gammaVal β tag) := by
  simp only [edgeCost, hi, ↓reduceDIte, edgeTag_stepState]

omit [IsStrictOrderedRing K] in
/-- Terminal arcs into `layeredSink` have cost `0`. -/
theorem edgeCost_to_sink (inst : RRRSInstance K) (β : K)
    (u : LayeredVertex inst.n inst.maxGroupSize) :
    edgeCost inst β u (layeredSink inst.n inst.maxGroupSize) = 0 := by
  cases u with
  | sink => rfl
  | state i a bIdx =>
    simp only [edgeCost, layeredSink]
    split_ifs
    · simp [edgeTag]
    · rfl

/-- Total cost of a directed path `p` in `G^\beta`. -/
def pathCost (inst : RRRSInstance K) (β : K) {u v : LayeredVertex inst.n inst.maxGroupSize}
    (p : (layeredDigraph inst β).Path u v) : K :=
  @Quiver.Path.rec _ (layeredDigraph inst β).toQuiver u (fun _ _ ↦ K) 0
    (fun {w v'} _ _ acc ↦ acc + edgeCost inst β w v') v p

omit [IsStrictOrderedRing K] in
@[simp]
theorem pathCost_nil (inst : RRRSInstance K) (β : K)
    (u : LayeredVertex inst.n inst.maxGroupSize) :
    pathCost inst β (@Quiver.Path.nil _ (layeredDigraph inst β).toQuiver u) = 0 := by
  unfold pathCost
  rfl

omit [IsStrictOrderedRing K] in
@[simp]
theorem pathCost_cons (inst : RRRSInstance K) (β : K)
    {u w v : LayeredVertex inst.n inst.maxGroupSize}
    (p : (layeredDigraph inst β).Path u w)
    (e : @Quiver.Hom _ (layeredDigraph inst β).toQuiver w v) :
    pathCost inst β (@Quiver.Path.cons _ (layeredDigraph inst β).toQuiver u w v p e) =
      pathCost inst β p + edgeCost inst β w v := by
  unfold pathCost
  rfl

end DigraphAndSizes

end GraphConstruction

section PathTagBijection

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Build the prefix path from `layeredSource` to layer `k` (`k ≤ n`) induced by `tags`. -/
private theorem prefix_path_of_tags (inst : RRRSInstance K) (β : K)
    (tags : Fin inst.n → GammaTag inst.maxGroupSize)
    (hvalid : ∀ i : Fin inst.n, IsValidGamma inst i (gammaVal β (tags i))) :
    ∀ (k : ℕ) (hk : k ≤ inst.n),
      ∃ (a : Fin (k + 1)) (bIdx : Fin (k * inst.maxGroupSize + 1))
        (p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
          (LayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ a bIdx)),
        vertexLabel inst.r β (LayeredVertex.state ⟨k, Nat.lt_succ_of_le hk⟩ a bIdx) =
          ∑ i : Fin k, gammaVal β (tags ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ∧
        pathCost inst β p =
          ∑ i : Fin k, groupArcCost inst ⟨i.1, lt_of_lt_of_le i.2 hk⟩ β
            (gammaVal β (tags ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ⟨0, by simp⟩,
      @Quiver.Path.nil _ (layeredDigraph inst β).toQuiver _, ?_, ?_⟩
    · simp [vertexLabel]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact pathCost_nil inst β _
  | succ k ih =>
    obtain ⟨a, bIdx, p, hlab, hcost⟩ := ih (Nat.le_of_succ_le hk)
    have hlt : k < inst.n := hk
    let i_fin : Fin (inst.n + 1) := ⟨k, by omega⟩
    let tag := tags ⟨k, hlt⟩
    let a' : Fin (k + 2) := ⟨a.1 + gammaAInc tag, by
      cases tag <;> (simp only [gammaAInc_zero, gammaAInc_beta, gammaAInc_oneSub]; omega)⟩
    let bIdx' : Fin ((k + 1) * inst.maxGroupSize + 1) := ⟨bIdx.1 + tagBShift tag, by
      cases tag with
      | zero => simp only [tagBShift, Nat.add_mul, one_mul]; omega
      | beta => simp only [tagBShift, Nat.add_mul, one_mul]; omega
      | oneSub ℓ => simp only [tagBShift, Nat.add_mul, one_mul]; have := ℓ.2; omega⟩
    have hv_def : stepState inst.maxGroupSize_pos (i := i_fin) hlt a bIdx tag =
        LayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ a' bIdx' := rfl
    have hadj : (layeredDigraph inst β).Adj (LayeredVertex.state i_fin a bIdx)
        (LayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ a' bIdx') := by
      simp only [layeredDigraph, layeredAdj, i_fin, hlt, ↓reduceDIte]
      exact ⟨tag, hvalid ⟨k, hlt⟩, hv_def.symm⟩
    let p' : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
        (LayeredVertex.state ⟨k + 1, Nat.lt_succ_of_le hk⟩ a' bIdx') :=
      @Quiver.Path.cons _ (layeredDigraph inst β).toQuiver _ _ _ p (PLift.up hadj)
    refine ⟨a', bIdx', p', ?_, ?_⟩
    · rw [← hv_def, stepState_label, hlab, Fin.sum_univ_castSucc]
      rfl
    · rw [pathCost_cons, hcost, ← hv_def, edgeCost_stepState, Fin.sum_univ_castSucc]
      rfl

/-- Construct an `s-t` path in `G^\beta` from any sequence of `n` valid tags whose values sum to
at least `r`. -/
theorem exists_path_of_valid_tags (inst : RRRSInstance K) (β : K)
    (tags : Fin inst.n → GammaTag inst.maxGroupSize)
    (hvalid : ∀ i : Fin inst.n, IsValidGamma inst i (gammaVal β (tags i)))
    (hsum : (inst.r : K) ≤ ∑ i : Fin inst.n, gammaVal β (tags i)) :
    ∃ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
        (layeredSink inst.n inst.maxGroupSize),
      pathCost inst β p =
        ∑ i : Fin inst.n, groupArcCost inst i β (gammaVal β (tags i)) := by
  obtain ⟨a, bIdx, p, hlab, hcost⟩ := prefix_path_of_tags inst β tags hvalid inst.n le_rfl
  have hadj : (layeredDigraph inst β).Adj
      (LayeredVertex.state ⟨inst.n, Nat.lt_succ_self inst.n⟩ a bIdx)
      (layeredSink inst.n inst.maxGroupSize) := by
    simp only [layeredDigraph, layeredAdj, lt_irrefl, ↓reduceDIte, layeredSink, true_and]
    rw [hlab]
    exact hsum
  refine ⟨@Quiver.Path.cons _ (layeredDigraph inst β).toQuiver _ _ _ p (PLift.up hadj), ?_⟩
  rw [pathCost_cons, edgeCost_to_sink, add_zero, hcost]

omit [IsStrictOrderedRing K] in
/-- Extract the prefix tag sequence from any path in `G^\beta` starting at `layeredSource` and
ending at a state node `LayeredVertex.state k a bIdx`. -/
private theorem tags_of_prefix_path (inst : RRRSInstance K) (β : K) :
    ∀ {v : LayeredVertex inst.n inst.maxGroupSize}
      (p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize) v),
      ∀ {k : Fin (inst.n + 1)} {a : Fin (k.1 + 1)} {bIdx : Fin (k.1 * inst.maxGroupSize + 1)},
        v = LayeredVertex.state k a bIdx →
        ∃ tags : Fin k.1 → GammaTag inst.maxGroupSize,
          (∀ j : Fin k.1, IsValidGamma inst ⟨j.1, by omega⟩ (gammaVal β (tags j))) ∧
          vertexLabel inst.r β (LayeredVertex.state k a bIdx) =
            ∑ j : Fin k.1, gammaVal β (tags j) ∧
          pathCost inst β p =
            ∑ j : Fin k.1, groupArcCost inst ⟨j.1, by omega⟩ β (gammaVal β (tags j)) := by
  intro v p
  induction p with
  | nil =>
    intro k a bIdx hv
    simp only [layeredSource, LayeredVertex.state.injEq] at hv
    obtain ⟨hk, ha, hb⟩ := hv
    have hk0 : k.1 = 0 := congrArg Fin.val hk.symm
    refine ⟨fun j ↦ absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _), fun j ↦
      absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _), ?_, ?_⟩
    · have hsrc : LayeredVertex.state k a bIdx = layeredSource inst.n inst.maxGroupSize :=
        LayeredVertex.state.injEq _ _ _ _ _ _ |>.mpr ⟨hk.symm, ha.symm, hb.symm⟩
      rw [hsrc]
      simp only [layeredSource, vertexLabel, Nat.cast_zero, Int.cast_zero, sub_self,
        zero_mul, add_zero]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _)
    · rw [pathCost_nil]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ absurd (show j.1 < 0 by omega) (Nat.not_lt_zero _)
  | @cons u w p' e ih =>
    intro k a bIdx hw
    have he : (layeredDigraph inst β).Adj u w := e.down
    cases u with
    | sink => exact False.elim he
    | state i₀ a₀ b₀ =>
      simp only [layeredDigraph, layeredAdj] at he
      split_ifs at he with hi₀
      · obtain ⟨tag, hval_tag, hw_step⟩ := he
        have hk_eq : k.1 = i₀.1 + 1 := by
          have hlay := congrArg layeredLayer (hw.symm.trans hw_step)
          simpa [layeredLayer, stepState] using hlay
        obtain ⟨tags₀, hval₀, hlab₀, hcost₀⟩ := ih rfl
        let tags : Fin k.1 → GammaTag inst.maxGroupSize := fun j ↦
          if hj : j.1 < i₀.1 then tags₀ ⟨j.1, hj⟩ else tag
        refine ⟨tags, ?_, ?_, ?_⟩
        · intro j
          simp only [tags]
          split_ifs with hj
          · exact hval₀ ⟨j.1, hj⟩
          · have hjeq : j.1 = i₀.1 := by omega
            have hfin : (⟨j.1, by omega⟩ : Fin inst.n) = ⟨i₀.1, hi₀⟩ := Fin.ext hjeq
            rw [hfin]
            exact hval_tag
        · rw [← hw, hw_step, stepState_label, hlab₀]
          have hsum_split : ∑ j : Fin k.1, gammaVal β (tags j) =
              (∑ j : Fin i₀.1, gammaVal β (tags₀ j)) + gammaVal β tag := by
            let heqv : Fin k.1 ≃ Fin (i₀.1 + 1) := finCongr hk_eq
            rw [← Equiv.sum_comp heqv.symm, Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hjlt : (heqv.symm j.castSucc).1 < i₀.1 := by simp [heqv]
              simp only [tags, hjlt, ↓reduceDIte]
              rfl
            · have hnotlt : ¬ (heqv.symm (Fin.last i₀.1)).1 < i₀.1 := by simp [heqv]
              simp [tags, hnotlt]
          exact hsum_split.symm
        · rw [pathCost_cons, hcost₀, hw_step, edgeCost_stepState]
          have hsum_split : ∑ j : Fin k.1,
              groupArcCost inst ⟨j.1, by omega⟩ β (gammaVal β (tags j)) =
              (∑ j : Fin i₀.1, groupArcCost inst ⟨j.1, by omega⟩ β (gammaVal β (tags₀ j))) +
              groupArcCost inst ⟨i₀.1, hi₀⟩ β (gammaVal β tag) := by
            let heqv : Fin k.1 ≃ Fin (i₀.1 + 1) := finCongr hk_eq
            rw [← Equiv.sum_comp heqv.symm, Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hjlt : (heqv.symm j.castSucc).1 < i₀.1 := by simp [heqv]
              have hval_eq : (heqv.symm j.castSucc).1 = j.1 := by simp [heqv]
              simp only [tags, hjlt, ↓reduceDIte]
              have hfin1 : (⟨(heqv.symm j.castSucc).1, by omega⟩ : Fin inst.n) = ⟨j.1, by omega⟩ :=
                Fin.ext hval_eq
              have hfin2 : (⟨(heqv.symm j.castSucc).1, hjlt⟩ : Fin i₀.1) = j := Fin.ext hval_eq
              rw [hfin1, hfin2]
            · have hnotlt : ¬ (heqv.symm (Fin.last i₀.1)).1 < i₀.1 := by simp [heqv]
              have hval_eq : (heqv.symm (Fin.last i₀.1)).1 = i₀.1 := by simp [heqv]
              simp only [tags, hnotlt, ↓reduceDIte]
              have hfin : (⟨(heqv.symm (Fin.last i₀.1)).1, by omega⟩ : Fin inst.n) = ⟨i₀.1, hi₀⟩ :=
                Fin.ext hval_eq
              rw [hfin]
          exact hsum_split.symm
      · rcases he with ⟨hwsink, _⟩
        rw [hwsink] at hw
        cases hw

omit [IsStrictOrderedRing K] in
/-- Extract the sequence of `n` valid tags with `∑ γ_i ≥ r` from any `s-t` path in `G^\beta`. -/
theorem valid_tags_of_path (inst : RRRSInstance K) (β : K)
    (p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
      (layeredSink inst.n inst.maxGroupSize)) :
    ∃ tags : Fin inst.n → GammaTag inst.maxGroupSize,
      (∀ i : Fin inst.n, IsValidGamma inst i (gammaVal β (tags i))) ∧
      (inst.r : K) ≤ ∑ i : Fin inst.n, gammaVal β (tags i) ∧
      pathCost inst β p = ∑ i : Fin inst.n, groupArcCost inst i β (gammaVal β (tags i)) := by
  cases p with
  | @cons u _ p' e =>
    have he : (layeredDigraph inst β).Adj u (layeredSink inst.n inst.maxGroupSize) := e.down
    cases u with
    | sink => exact False.elim he
    | state i a bIdx =>
      simp only [layeredDigraph, layeredAdj] at he
      split_ifs at he with hi
      · obtain ⟨tag, _, hsink⟩ := he
        cases hsink
      · rcases he with ⟨_, hge_r⟩
        have hin : i.1 = inst.n := by omega
        obtain ⟨tags₀, hval₀, hlab₀, hcost₀⟩ := tags_of_prefix_path inst β p' rfl
        let tags : Fin inst.n → GammaTag inst.maxGroupSize := fun j ↦
          tags₀ ⟨j.1, hin.symm ▸ j.2⟩
        refine ⟨tags, fun j ↦ hval₀ ⟨j.1, hin.symm ▸ j.2⟩, ?_, ?_⟩
        · rw [hlab₀] at hge_r
          let heqv : Fin i.1 ≃ Fin inst.n := finCongr hin
          rw [← Equiv.sum_comp heqv.symm] at hge_r
          have hcongr : ∑ x : Fin inst.n, gammaVal β (tags₀ (heqv.symm x)) =
              ∑ x : Fin inst.n, gammaVal β (tags x) :=
            Finset.sum_congr rfl fun j _ ↦ rfl
          rwa [hcongr] at hge_r
        · rw [pathCost_cons, edgeCost_to_sink, add_zero, hcost₀]
          let heqv : Fin i.1 ≃ Fin inst.n := finCongr hin
          rw [← Equiv.sum_comp heqv.symm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfin2 : heqv.symm j = ⟨j.1, hin.symm ▸ j.2⟩ := by
            apply Fin.ext; simp [heqv]
          simp only [tags, hfin2]

end PathTagBijection

section Lemma3

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 3 (`main.tex:424--427`, `(\Leftarrow)` direction)**: unconditionally for EVERY fixed
`β ∈ [0, 1]`, any `s-t` path `p` in `G^\beta` yields a feasible MIP solution `(x, y, α)` at `β`
with `mipObj inst x y α β = pathCost inst β p + β * inst.gamma`. -/
theorem lsp_of_path {inst : RRRSInstance K} {β : K} (hβ : 0 ≤ β ∧ β ≤ 1)
    (p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
      (layeredSink inst.n inst.maxGroupSize)) :
    ∃ x y α, MipFeasible inst x y α β ∧
      mipObj inst x y α β = pathCost inst β p + β * inst.gamma := by
  obtain ⟨tags, hvalid, hsum, hcost⟩ := valid_tags_of_path inst β p
  have hlocal : ∀ i : Fin inst.n, ∃ y_i α_i,
      SubproblemFeasible inst i β (groupArcItem inst i β (gammaVal β (tags i)))
        (gammaVal β (tags i)) y_i α_i ∧
      inst.C i (groupArcItem inst i β (gammaVal β (tags i))) + subproblemObj inst i y_i α_i =
        groupArcCost inst i β (gammaVal β (tags i)) :=
    fun i ↦ (groupArcCost_spec hβ (hvalid i)).1
  choose yLoc αLoc hfeasLoc hobjLoc using hlocal
  let σ : ∀ i : Fin inst.n, Fin (inst.m i) := fun i ↦
    groupArcItem inst i β (gammaVal β (tags i))
  let x : ItemIdx inst → K := choiceToVec inst σ
  let y : ItemIdx inst → K := fun q ↦ yLoc q.1 q.2
  let α : ItemIdx inst → K := fun q ↦ αLoc q.1 q.2
  refine ⟨x, y, α, ?_, ?_⟩
  · rw [mipFeasible_iff]
    refine ⟨choiceToVec_mem_firstStageSet inst σ,
      fun i ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).1, ?_,
      fun ⟨i, j⟩ ↦ ⟨(subproblemFeasible_iff.mp (hfeasLoc i)).2.2.1 j,
        by linarith [(subproblemFeasible_iff.mp (hfeasLoc i)).2.1 j]⟩,
      fun ⟨i, j⟩ ↦ (subproblemFeasible_iff.mp (hfeasLoc i)).2.2.2.1 j, hβ.1⟩
    rw [overlap_choiceToVec]
    have hy_eq : ∀ i : Fin inst.n, y ⟨i, σ i⟩ = gammaVal β (tags i) := fun i ↦
      (subproblemFeasible_iff.mp (hfeasLoc i)).2.2.2.2
    simpa [hy_eq] using hsum
  · rw [mipObj_eq, hcost]
    have h1 : itemDot inst (firstStageCostVec inst) x = ∑ i : Fin inst.n, inst.C i (σ i) := by
      simp only [itemDot_eq_sum, Fintype.sum_sigma, x, firstStageCostVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (σ i)]
      · simp [choiceToVec_apply]
      · intro j _ hne; simp [choiceToVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : itemDot inst (nomCostVec inst) y + itemDot inst (devVec inst) α =
        ∑ i : Fin inst.n, subproblemObj inst i (yLoc i) (αLoc i) := by
      simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, devVec_apply,
        subproblemObj_eq, y, α, Finset.sum_add_distrib]
    have h3 : ∑ i : Fin inst.n, (inst.C i (σ i) + subproblemObj inst i (yLoc i) (αLoc i)) =
        ∑ i : Fin inst.n, groupArcCost inst i β (gammaVal β (tags i)) :=
      Finset.sum_congr rfl fun i _ ↦ hobjLoc i
    rw [Finset.sum_add_distrib] at h3
    linarith

/-- **Lemma 3 (`main.tex:424--427`, sharp `(\Rightarrow)` direction)**: for any first-stage
solution `x ∈ X` and any vertex `z` of the adversarial LP polyhedron (Eqs. (15)–(20)),
letting `β = advBeta z`, there exists an `s-t` path `p` in `G^\beta` with
`pathCost inst β p + β * inst.gamma ≤ mipObj inst x (advY z) (advAlpha z) β`. -/
theorem lsp_of_vertex {inst : RRRSInstance K} {x : ItemIdx inst → K}
    (hx : x ∈ firstStageSet inst) {z : AdvVar inst → K}
    (hz : z ∈ Set.extremePoints K (advPolyhedron inst x)) :
    advBeta z ∈ betaCandidates inst.n inst.maxGroupSize inst.r ∧
    ∃ p : (layeredDigraph inst (advBeta z)).Path (layeredSource inst.n inst.maxGroupSize)
        (layeredSink inst.n inst.maxGroupSize),
      pathCost inst (advBeta z) p + advBeta z * inst.gamma ≤
        mipObj inst x (advY z) (advAlpha z) (advBeta z) := by
  refine ⟨vertex_beta_mem_betaCandidates hx hz, ?_⟩
  obtain ⟨σ, hσ, _⟩ := existsUnique_choice_of_mem_firstStageSet hx
  have hmem := mem_advPolyhedron_iff.mp hz.1
  obtain ⟨heq, hcard, hbound, hy0, hα0, _⟩ := hmem
  have hβ := vertex_beta_bounds hz
  have hlem2 := (lemma_vertex_characterization hx hz).1
  have htag_ex : ∀ i : Fin inst.n, ∃ tag : GammaTag inst.maxGroupSize,
      gammaVal (advBeta z) tag = advY z ⟨i, σ i⟩ := by
    intro i
    rcases isLemma2YVal_iff.mp (hlem2 ⟨i, σ i⟩) with h0 | hB | ⟨ℓ, hℓ, h1⟩
    · exact ⟨GammaTag.zero, by simpa using h0.symm⟩
    · exact ⟨GammaTag.beta, by simpa using hB.symm⟩
    · exact ⟨GammaTag.oneSub ⟨ℓ, hℓ⟩, by simpa using h1.symm⟩
  choose tags htags using htag_ex
  have hloc_feas : ∀ i : Fin inst.n,
      SubproblemFeasible inst i (advBeta z) (σ i) (gammaVal (advBeta z) (tags i))
        (fun j ↦ advY z ⟨i, j⟩) (fun j ↦ advAlpha z ⟨i, j⟩) := fun i ↦
    subproblemFeasible_iff.mpr
      ⟨heq i, fun j ↦ hbound ⟨i, j⟩, fun j ↦ hy0 ⟨i, j⟩, fun j ↦ hα0 ⟨i, j⟩, (htags i).symm⟩
  have hvalid : ∀ i : Fin inst.n, IsValidGamma inst i (gammaVal (advBeta z) (tags i)) :=
    fun i ↦ isValidGamma_of_subproblemFeasible (hloc_feas i)
  have hsum : (inst.r : K) ≤ ∑ i : Fin inst.n, gammaVal (advBeta z) (tags i) := by
    rw [hσ, overlap_choiceToVec] at hcard
    simpa [htags] using hcard
  obtain ⟨p, hpcost⟩ := exists_path_of_valid_tags inst (advBeta z) tags hvalid hsum
  refine ⟨p, ?_⟩
  rw [hpcost, mipObj_eq]
  have h1 : itemDot inst (firstStageCostVec inst) x = ∑ i : Fin inst.n, inst.C i (σ i) := by
    simp only [itemDot_eq_sum, Fintype.sum_sigma, hσ, firstStageCostVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp [choiceToVec_apply]
    · intro j _ hne; simp [choiceToVec_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : itemDot inst (nomCostVec inst) (advY z) + itemDot inst (devVec inst) (advAlpha z) =
      ∑ i : Fin inst.n,
        subproblemObj inst i (fun j ↦ advY z ⟨i, j⟩) (fun j ↦ advAlpha z ⟨i, j⟩) := by
    simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply, devVec_apply,
      subproblemObj_eq, Finset.sum_add_distrib]
  have h3 : ∑ i : Fin inst.n, groupArcCost inst i (advBeta z) (gammaVal (advBeta z) (tags i)) ≤
      ∑ i : Fin inst.n, (inst.C i (σ i) +
        subproblemObj inst i (fun j ↦ advY z ⟨i, j⟩) (fun j ↦ advAlpha z ⟨i, j⟩)) :=
    Finset.sum_le_sum fun i _ ↦ (groupArcCost_spec hβ (hvalid i)).2 (σ i) _ _ (hloc_feas i)
  rw [Finset.sum_add_distrib] at h3
  linarith

/-- **Sharp global equivalence (repaired Lemma 3)**: there exists a feasible solution to MIP
(Eqs. (8)–(14)) with total cost at most `c` if and only if there exists a
candidate `β ∈ betaCandidates` and an `s-t` path `p` in `G^\beta` with
`pathCost inst β p + β * inst.gamma ≤ c`. -/
theorem lsp_iff_exists_beta (inst : RRRSInstance K) (c : K) :
    (∃ x y α β, MipFeasible inst x y α β ∧ mipObj inst x y α β ≤ c) ↔
      ∃ β ∈ betaCandidates inst.n inst.maxGroupSize inst.r,
        ∃ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
            (layeredSink inst.n inst.maxGroupSize),
          pathCost inst β p + β * inst.gamma ≤ c := by
  constructor
  · rintro ⟨x, y, α, β, hfeas, hle⟩
    obtain ⟨hx, hz_mem⟩ := mipFeasible_iff_advPolyhedron.mp hfeas
    obtain ⟨vAdv, _, hleast, _, ⟨z_ext, hz_ext, hz_val⟩⟩ := adversarial_eq_minimax_and_lp hx
    have hopt_le : advRecourseObj inst z_ext ≤ advRecourseObj inst (advPack y α β) := by
      rw [hz_val]
      exact hleast.2 ⟨advPack y α β, hz_mem, rfl⟩
    obtain ⟨hβ_mem, p, hp_le⟩ := lsp_of_vertex hx hz_ext
    refine ⟨advBeta z_ext, hβ_mem, p, ?_⟩
    have hm1 : mipObj inst x (advY z_ext) (advAlpha z_ext) (advBeta z_ext) =
        itemDot inst (firstStageCostVec inst) x + advRecourseObj inst z_ext := by
      rw [mipObj_eq, advRecourseObj_eq]; ring
    have hm2 : mipObj inst x y α β =
        itemDot inst (firstStageCostVec inst) x + advRecourseObj inst (advPack y α β) :=
      mipObj_eq_add_advRecourseObj inst x y α β
    linarith
  · rintro ⟨β, hβ_mem, p, hle⟩
    obtain ⟨x, y, α, hfeas, hobj⟩ := lsp_of_path (mem_betaCandidates_bounds hβ_mem) p
    exact ⟨x, y, α, β, hfeas, hobj ▸ hle⟩

/-- **Counterexample to literal fixed-`β` Lemma 3 (`main.tex:424--427`)**:
There exists a valid `RRRSInstance ℚ` (`n = 4, m_i = 2, r = 1, Γ = 1`) and a candidate
`β = 1/4 ∈ betaCandidates 4 2 1` admitting a feasible solution to the MIP (Eqs. (8)–(14))
at fixed `β` with cost `5 + (1/4) * Γ`, whereas NO `s-t` path in `G^{1/4}` has cost `≤ 5`. -/
theorem lsp_fixed_beta_counterexample :
    ∃ (inst : RRRSInstance ℚ) (β : ℚ),
      β ∈ betaCandidates inst.n inst.maxGroupSize inst.r ∧
      (∃ x y α, MipFeasible inst x y α β ∧ mipObj inst x y α β ≤ 5 + β * inst.gamma) ∧
      ∀ p : (layeredDigraph inst β).Path (layeredSource inst.n inst.maxGroupSize)
        (layeredSink inst.n inst.maxGroupSize),
        5 < pathCost inst β p := by
  let inst : RRRSInstance ℚ :=
    { n := 4
      hn := by decide
      m := fun _ ↦ 2
      hm := fun _ ↦ by decide
      r := 1
      hr := by decide
      C := fun _ j ↦ if j.1 = 0 then 0 else 1000
      hC := fun _ j ↦ by split_ifs <;> norm_num
      cNom := fun i j ↦
        if j.1 = 0 then (if i.1 = 0 then 10 else if i.1 = 3 then 100 else 0) else 0
      hcNom := fun i j ↦ by split_ifs <;> norm_num
      delta := fun i j ↦
        if j.1 = 0 then (if i.1 = 1 ∨ i.1 = 2 then 100 else 0) else 0
      hdelta := fun i j ↦ by split_ifs <;> norm_num
      gamma := 1
      hgamma := by norm_num }
  have hm_eq : inst.maxGroupSize = 2 := by
    obtain ⟨i₀, hi₀⟩ := inst.exists_eq_maxGroupSize
    exact hi₀.symm
  refine ⟨inst, (1 / 4 : ℚ), ?_, ?_, ?_⟩
  · apply mem_betaCandidates_of_isLemma2BetaVal inst.maxGroupSize_pos (by norm_num)
    rw [isLemma2BetaVal_iff]
    right
    exact ⟨4, 0, 0, le_rfl, Nat.zero_le _, by decide, by simp, by norm_num, by norm_num⟩
  · let σ : ∀ i : Fin inst.n, Fin (inst.m i) := fun i ↦ ⟨0, inst.hm i⟩
    let x : ItemIdx inst → ℚ := choiceToVec inst σ
    let y0val : Fin 4 → ℚ := fun i ↦
      if i.1 = 0 then 1 / 2 else if i.1 = 1 ∨ i.1 = 2 then 1 / 4 else 0
    let y : ItemIdx inst → ℚ := fun q ↦ if q.2.1 = 0 then y0val q.1 else 1 - y0val q.1
    let α : ItemIdx inst → ℚ := fun q ↦ max 0 (y q - 1 / 4)
    refine ⟨x, y, α, ?_, ?_⟩
    · rw [mipFeasible_iff]
      refine ⟨choiceToVec_mem_firstStageSet inst σ, ?_, ?_, ?_, ?_, by norm_num⟩
      · intro i
        change (∑ j : Fin 2, y ⟨i, j⟩) = 1
        rw [Fin.sum_univ_two]
        simp [y]
      · rw [overlap_choiceToVec]
        change (1 : ℚ) ≤ ∑ i : Fin 4, y ⟨i, 0⟩
        rw [Fin.sum_univ_four]
        norm_num [y, y0val]
      · intro ⟨i, j⟩
        refine ⟨?_, ?_⟩
        · fin_cases i <;> fin_cases j <;> norm_num [y, y0val]
        · dsimp only [α]
          linarith [le_max_right (0 : ℚ) (y ⟨i, j⟩ - 1 / 4)]
      · intro q; exact le_max_left _ _
    · rw [mipObj_eq]
      have hC : itemDot inst (firstStageCostVec inst) x = 0 := by
        simp only [itemDot_eq_sum, Fintype.sum_sigma, firstStageCostVec_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        change ∑ j : Fin 2, inst.C i j * choiceToVec inst σ ⟨i, j⟩ = 0
        rw [Fin.sum_univ_two]
        simp [choiceToVec_apply, σ, inst]
      have hcNom : itemDot inst (nomCostVec inst) y = 5 := by
        simp only [itemDot_eq_sum, Fintype.sum_sigma, nomCostVec_apply]
        change ∑ i : Fin 4, ∑ j : Fin 2, inst.cNom i j * y ⟨i, j⟩ = 5
        rw [Fin.sum_univ_four]
        simp only [Fin.sum_univ_two]
        norm_num [inst, y, y0val]
      have hdel : itemDot inst (devVec inst) α = 0 := by
        simp only [itemDot_eq_sum, Fintype.sum_sigma, devVec_apply]
        change ∑ i : Fin 4, ∑ j : Fin 2, inst.delta i j * α ⟨i, j⟩ = 0
        rw [Fin.sum_univ_four]
        simp only [Fin.sum_univ_two]
        norm_num [inst, α, y, y0val]
      rw [hC, hcNom, hdel]
      norm_num [inst]
  · intro p
    obtain ⟨tags, hvalid, hsum, hcost⟩ := valid_tags_of_path inst (1 / 4) p
    rw [hcost]
    have hlb : ∀ (i : Fin inst.n) (γ : ℚ), IsValidGamma inst i γ →
        min 1000 (inst.cNom i ⟨0, inst.hm i⟩ * γ +
          inst.delta i ⟨0, inst.hm i⟩ * max 0 (γ - 1 / 4)) ≤
        groupArcCost inst i (1 / 4) γ := by
      intro i γ hγ
      obtain ⟨y_i, α_i, hfeas_i, hobj_i⟩ :=
        (groupArcCost_spec (inst := inst) (i := i) (β := (1 / 4 : ℚ)) (γ := γ)
          (by norm_num) hγ).1
      rw [← hobj_i]
      obtain ⟨_, hbd, hy0, hα0, hyp⟩ := subproblemFeasible_iff.mp hfeas_i
      have hobj_ge : ∀ q : Fin (inst.m i),
          inst.cNom i q * y_i q + inst.delta i q * α_i q ≤ subproblemObj inst i y_i α_i := by
        intro q
        rw [subproblemObj_eq]
        have h1 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (inst.hcNom i j) (hy0 j))
          (Finset.mem_univ q)
        have h2 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (inst.hdelta i j) (hα0 j))
          (Finset.mem_univ q)
        linarith
      let q := groupArcItem inst i (1 / 4) γ
      change min 1000 _ ≤ inst.C i q + subproblemObj inst i y_i α_i
      by_cases hq0 : q.1 = 0
      · have hqeq : q = ⟨0, inst.hm i⟩ := Fin.ext hq0
        have hyq : y_i ⟨0, inst.hm i⟩ = γ := hqeq ▸ hyp
        have hαq : max 0 (γ - 1 / 4) ≤ α_i ⟨0, inst.hm i⟩ :=
          max_le (hα0 _) (by linarith [hbd ⟨0, inst.hm i⟩, hyq])
        have hmul : inst.delta i ⟨0, inst.hm i⟩ * max 0 (γ - 1 / 4) ≤
            inst.delta i ⟨0, inst.hm i⟩ * α_i ⟨0, inst.hm i⟩ :=
          mul_le_mul_of_nonneg_left hαq (inst.hdelta i _)
        have hsub := hobj_ge ⟨0, inst.hm i⟩
        rw [hyq] at hsub
        have hCq : 0 ≤ inst.C i q := inst.hC i q
        exact (min_le_right _ _).trans (by linarith)
      · have hCq : inst.C i q = 1000 := by simp [inst, hq0]
        have hsub0 : 0 ≤ subproblemObj inst i y_i α_i := by
          rw [subproblemObj_eq]
          exact add_nonneg
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inst.hcNom i j) (hy0 j))
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inst.hdelta i j) (hα0 j))
        exact (min_le_left _ _).trans (by linarith)
    have htag_vals : ∀ t : GammaTag inst.maxGroupSize,
        gammaVal (1 / 4 : ℚ) t = 0 ∨ gammaVal (1 / 4 : ℚ) t = 1 / 4 ∨
        gammaVal (1 / 4 : ℚ) t = 3 / 4 ∨ gammaVal (1 / 4 : ℚ) t = 1 := by
      intro t
      cases t with
      | zero => left; simp
      | beta => right; left; simp
      | oneSub ℓ =>
        have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 := by have := ℓ.2; omega
        rcases hℓ with h0 | h1
        · right; right; right; simp [h0]
        · right; right; left; simp [h1]; norm_num
    let i0 : Fin inst.n := (0 : Fin 4)
    let i1 : Fin inst.n := (1 : Fin 4)
    let i2 : Fin inst.n := (2 : Fin 4)
    let i3 : Fin inst.n := (3 : Fin 4)
    have h0 := hlb i0 _ (hvalid i0)
    have h1 := hlb i1 _ (hvalid i1)
    have h2 := hlb i2 _ (hvalid i2)
    have h3 := hlb i3 _ (hvalid i3)
    have hc_sum : ∑ i : Fin inst.n, groupArcCost inst i (1 / 4) (gammaVal (1 / 4) (tags i)) =
        groupArcCost inst i0 (1 / 4) (gammaVal (1 / 4) (tags i0)) +
        groupArcCost inst i1 (1 / 4) (gammaVal (1 / 4) (tags i1)) +
        groupArcCost inst i2 (1 / 4) (gammaVal (1 / 4) (tags i2)) +
        groupArcCost inst i3 (1 / 4) (gammaVal (1 / 4) (tags i3)) := by
      change ∑ i : Fin 4, _ = _
      rw [Fin.sum_univ_four]
    have hg_sum : (1 : ℚ) ≤
        gammaVal (1 / 4) (tags i0) + gammaVal (1 / 4) (tags i1) +
        gammaVal (1 / 4) (tags i2) + gammaVal (1 / 4) (tags i3) := by
      change (1 : ℚ) ≤ ∑ i : Fin 4, _ at hsum
      rw [Fin.sum_univ_four] at hsum
      exact hsum
    have hnonneg : ∀ i : Fin inst.n,
        0 ≤ groupArcCost inst i (1 / 4) (gammaVal (1 / 4) (tags i)) := by
      intro i
      obtain ⟨y_i, α_i, hfeas_i, hobj_i⟩ :=
        (groupArcCost_spec (inst := inst) (i := i) (β := (1 / 4 : ℚ))
          (γ := gammaVal (1 / 4 : ℚ) (tags i)) (by norm_num) (hvalid i)).1
      obtain ⟨_, _, hy0, hα0, _⟩ := subproblemFeasible_iff.mp hfeas_i
      rw [← hobj_i, subproblemObj_eq]
      have hC0 := inst.hC i (groupArcItem inst i (1 / 4) (gammaVal (1 / 4) (tags i)))
      have h1_0 : 0 ≤ ∑ j, inst.cNom i j * y_i j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (inst.hcNom i j) (hy0 j)
      have h2_0 : 0 ≤ ∑ j, inst.delta i j * α_i j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (inst.hdelta i j) (hα0 j)
      linarith
    have hn0 := hnonneg i0
    have hn1 := hnonneg i1
    have hn2 := hnonneg i2
    have hn3 := hnonneg i3
    rw [hc_sum]
    by_contra hle5
    push Not at hle5
    have hle_g0 : gammaVal (1 / 4 : ℚ) (tags i0) ≤ 1 / 4 := by
      rcases htag_vals (tags i0) with h | h | h | h
      · linarith
      · linarith
      · have h0' : (15 / 2 : ℚ) ≤ groupArcCost inst i0 (1 / 4) (gammaVal (1 / 4) (tags i0)) := by
          rw [h] at h0 ⊢; norm_num [inst, i0] at h0 ⊢; linarith
        linarith
      · have h0' : (10 : ℚ) ≤ groupArcCost inst i0 (1 / 4) (gammaVal (1 / 4) (tags i0)) := by
          rw [h] at h0 ⊢; norm_num [inst, i0] at h0 ⊢; linarith
        linarith
    have hle_g1 : gammaVal (1 / 4 : ℚ) (tags i1) ≤ 1 / 4 := by
      rcases htag_vals (tags i1) with h | h | h | h
      · linarith
      · linarith
      · have h1' : (50 : ℚ) ≤ groupArcCost inst i1 (1 / 4) (gammaVal (1 / 4) (tags i1)) := by
          rw [h] at h1 ⊢; norm_num [inst, i1] at h1 ⊢; linarith
        linarith
      · have h1' : (75 : ℚ) ≤ groupArcCost inst i1 (1 / 4) (gammaVal (1 / 4) (tags i1)) := by
          rw [h] at h1 ⊢; norm_num [inst, i1] at h1 ⊢; linarith
        linarith
    have hle_g2 : gammaVal (1 / 4 : ℚ) (tags i2) ≤ 1 / 4 := by
      rcases htag_vals (tags i2) with h | h | h | h
      · linarith
      · linarith
      · have h2' : (50 : ℚ) ≤ groupArcCost inst i2 (1 / 4) (gammaVal (1 / 4) (tags i2)) := by
          rw [h] at h2 ⊢; norm_num [inst, i2] at h2 ⊢; linarith
        linarith
      · have h2' : (75 : ℚ) ≤ groupArcCost inst i2 (1 / 4) (gammaVal (1 / 4) (tags i2)) := by
          rw [h] at h2 ⊢; norm_num [inst, i2] at h2 ⊢; linarith
        linarith
    have hle_g3 : gammaVal (1 / 4 : ℚ) (tags i3) = 0 := by
      rcases htag_vals (tags i3) with h | h | h | h
      · exact h
      · have h3' : (25 : ℚ) ≤ groupArcCost inst i3 (1 / 4) (gammaVal (1 / 4) (tags i3)) := by
          rw [h] at h3 ⊢; norm_num [inst, i3] at h3 ⊢; linarith
        linarith
      · have h3' : (75 : ℚ) ≤ groupArcCost inst i3 (1 / 4) (gammaVal (1 / 4) (tags i3)) := by
          rw [h] at h3 ⊢; norm_num [inst, i3] at h3 ⊢; linarith
        linarith
      · have h3' : (100 : ℚ) ≤ groupArcCost inst i3 (1 / 4) (gammaVal (1 / 4) (tags i3)) := by
          rw [h] at h3 ⊢; norm_num [inst, i3] at h3 ⊢; linarith
        linarith
    linarith

end Lemma3

end Papers.arxiv_2608_15836
