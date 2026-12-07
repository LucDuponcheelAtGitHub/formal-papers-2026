module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2605_13392.Tightening

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

/-!
# Contraction DAG and Branching Factor (Section 3)

This module formalizes the auxiliary directed acyclic graph `𝒢 = (𝒱, ℰ)`, its quotient
contractions `𝒢' = (𝒱', ℰ')`, and the recursive branching factor `B : 𝒱' → ℕ` from Section 3 of
Asaf Lev-Ran, Pavel Arkhipov, and Vladimir Kolmogorov, *Tighter relaxations for MAP-MRF
optimization via Singleton Arc Consistency* (`arXiv:2605.13392`, `main.tex:406-412`).
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section ContractionDAG

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V]
variable [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Auxiliary DAG `𝒢 = (𝒱, ℰ)` on deleted label indices `Fin seq.len`, with directed edge
`(i, j)` iff `i < j` and `v_i = u_j` (`main.tex:406`). -/
@[expose] public def deletionDigraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s) :
    Digraph (Fin seq.len) where
  Adj i j := i < j ∧ seq.vert i = seq.cause j

/-- Quotient adjacency `ℰ'` between subsets `A, C ⊆ Fin seq.len`: there is an edge `(A, C)` iff
some `i ∈ A` has an edge to some `j ∈ C` in `𝒢` (`main.tex:408`). -/
@[expose] public def quotAdj {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (A C : Finset (Fin seq.len)) : Prop :=
  ∃ i ∈ A, ∃ j ∈ C, (deletionDigraph seq).Adj i j

/-- Initial partition of `Fin seq.len` into singleton nodes `{{0}, ..., {K - 1}}`
(`main.tex:408`). -/
@[expose] public def initNodes (K : ℕ) : Finset (Finset (Fin K)) :=
  Finset.univ.image (fun i : Fin K ↦ ({i} : Finset (Fin K)))

/-- A partition `nodes` of `Fin seq.len` is acyclic under `quotAdj`. -/
@[expose] public def IsAcyclicQuot {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (nodes : Finset (Finset (Fin seq.len))) : Prop :=
  ∀ A ∈ nodes,
    ¬ Relation.TransGen (fun P Q ↦ P ∈ nodes ∧ Q ∈ nodes ∧ quotAdj seq P Q) A A

/-- One valid contraction step (`main.tex:408`): merge two distinct nodes `A, B ∈ nodes₁` into
`A ∪ B` provided (1) all labels in `A` and `B` belong to the same vertex `v`, (2) all incoming
edges to `A ∪ B` originate from subsets of a single vertex `u`, and (3) the resulting quotient
graph remains acyclic. -/
@[expose] public def ContractionStep {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (nodes₁ nodes₂ : Finset (Finset (Fin seq.len))) : Prop :=
  ∃ A ∈ nodes₁, ∃ B ∈ nodes₁, A ≠ B ∧
    (∀ i ∈ A, ∀ j ∈ B, seq.vert i = seq.vert j) ∧
    let nodes' := insert (A ∪ B) ((nodes₁.erase A).erase B)
    (∃ u : V, ∀ C ∈ nodes', quotAdj seq C (A ∪ B) → ∀ k ∈ C, seq.vert k = u) ∧
    IsAcyclicQuot seq nodes' ∧
    nodes₂ = nodes'

/-- A contraction graph `𝒢' = (𝒱', ℰ')` obtained from `𝒢` by a finite sequence of valid
contractions (`main.tex:408-409`). -/
@[expose] public def ValidContractionSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (nodes : Finset (Finset (Fin seq.len))) : Prop :=
  Relation.ReflTransGen (ContractionStep seq) (initNodes seq.len) nodes

/-- Structural invariants satisfied by every contracted DAG `𝒢' = (𝒱', ℰ')`. -/
public structure ContractionGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (nodes : Finset (Finset (Fin seq.len))) : Prop where
  /-- Every node `A ∈ 𝒱'` is nonempty. -/
  nonempty : ∀ A ∈ nodes, A.Nonempty
  /-- Distinct nodes in `𝒱'` are pairwise disjoint. -/
  disjoint : ∀ A ∈ nodes, ∀ B ∈ nodes, A ≠ B → Disjoint A B
  /-- The nodes in `𝒱'` cover all deleted labels `Fin seq.len`. -/
  cover : ∀ i : Fin seq.len, ∃ A ∈ nodes, i ∈ A
  /-- All labels in a node `A ∈ 𝒱'` belong to the same vertex `v ∈ V`. -/
  mono : ∀ A ∈ nodes, ∀ i ∈ A, ∀ j ∈ A, seq.vert i = seq.vert j
  /-- All incoming edges to any node `C ∈ 𝒱'` come from the same vertex `u ∈ V`. -/
  single_in : ∀ C ∈ nodes, ∃ u : V, ∀ A ∈ nodes, quotAdj seq A C → ∀ i ∈ A, seq.vert i = u
  /-- The contracted digraph `(𝒱', ℰ')` is acyclic. -/
  acyclic : IsAcyclicQuot seq nodes

/-- The singleton sink `{s}` belongs to every contracted DAG `𝒢'` (`main.tex:409`). -/
theorem sink_mem_of_contractionGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} {seq : ACDeletionSeq G θ ε r s}
    {nodes : Finset (Finset (Fin seq.len))} (hcg : ContractionGraph seq nodes) :
    {seq.lastIdx} ∈ nodes := by
  obtain ⟨S, hS, hmem⟩ := hcg.cover seq.lastIdx
  have hSeq : S = {seq.lastIdx} := by
    ext j
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      have hj_lt : j.1 + 1 < seq.len := by
        have hlt := j.2
        have : j.1 ≠ seq.len - 1 := fun h ↦ hne (Fin.ext h)
        omega
      have hv1 : seq.vert j ≠ r := seq.vert_ne_root j hj_lt
      have hv2 : seq.vert j = seq.vert seq.lastIdx := hcg.mono S hS j hj seq.lastIdx hmem
      exact hv1 (hv2.trans seq.last_vert)
    · rintro rfl
      exact hmem
  exact hSeq ▸ hS

/-- The sink `{s}` has no outgoing edges in `𝒢'`. -/
theorem not_quotAdj_from_sink {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (C : Finset (Fin seq.len)) :
    ¬ quotAdj seq {seq.lastIdx} C := by
  rintro ⟨i, hi, j, _, hij, _⟩
  rw [Finset.mem_singleton.mp hi] at hij
  have : seq.len - 1 < j.1 := hij
  have := j.2
  omega

/-- The initial singleton partition `initNodes seq.len` satisfies `ContractionGraph`. -/
theorem contractionGraph_init {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s) :
    ContractionGraph seq (initNodes seq.len) where
  nonempty A hA := by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    exact Finset.singleton_nonempty i
  disjoint A hA B hB hne := by
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    rw [Finset.disjoint_singleton]
    intro hij
    exact hne (by subst hij; rfl)
  cover i := ⟨{i}, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, Finset.mem_singleton_self i⟩
  mono A hA i hi j hj := by
    rcases Finset.mem_image.mp hA with ⟨k, _, rfl⟩
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
  single_in C hC := by
    rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
    refine ⟨seq.cause j, fun A hA hadj i hi ↦ ?_⟩
    rcases Finset.mem_image.mp hA with ⟨k, _, rfl⟩
    rw [Finset.mem_singleton.mp hi]
    rcases hadj with ⟨i', hi', j', hj', _, hvc⟩
    rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hvc
    exact hvc
  acyclic A hA hcyc := by
    have hlt : ∀ P Q,
        Relation.TransGen
          (fun X Y ↦ X ∈ initNodes seq.len ∧ Y ∈ initNodes seq.len ∧ quotAdj seq X Y) P Q →
        ∀ i ∈ P, ∀ j ∈ Q, i < j := by
      intro P Q htr
      induction htr with
      | single h =>
        rcases h with ⟨hP, hQ, ⟨i', hi', j', hj', hij, _⟩⟩
        rcases Finset.mem_image.mp hP with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp hQ with ⟨q, _, rfl⟩
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj,
          ← Finset.mem_singleton.mp hi', ← Finset.mem_singleton.mp hj']
        exact hij
      | tail _ hlast ih =>
        rcases hlast with ⟨hM, hQ, ⟨i', hi', j', hj', hij, _⟩⟩
        rcases Finset.mem_image.mp hM with ⟨m, _, rfl⟩
        rcases Finset.mem_image.mp hQ with ⟨q, _, rfl⟩
        intro i hi j hj
        have h1 : i < i' := ih i hi i' hi'
        rw [Finset.mem_singleton.mp hj, ← Finset.mem_singleton.mp hj']
        exact h1.trans hij
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    exact lt_irrefl i
      (hlt {i} {i} hcyc i (Finset.mem_singleton_self i) i (Finset.mem_singleton_self i))

/-- Any partition obtained by a valid sequence of contractions satisfies `ContractionGraph`. -/
theorem contractionGraph_of_validSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} {seq : ACDeletionSeq G θ ε r s}
    {nodes : Finset (Finset (Fin seq.len))} (hseq : ValidContractionSeq seq nodes) :
    ContractionGraph seq nodes := by
  induction hseq with
  | refl => exact contractionGraph_init seq
  | tail _ hstep ih =>
    rcases hstep with ⟨A, hA, B, hB, hAB, hmonoAB, hinAB, hacyc, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hacyc⟩
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact (ih.nonempty A hA).mono Finset.subset_union_left
      · exact ih.nonempty C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC'))
    · intro P hP Q hQ hPQ
      rcases Finset.mem_insert.mp hP with rfl | hP' <;>
        rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact (hPQ rfl).elim
      · have hQ1 : Q ≠ B := (Finset.mem_erase.mp hQ').1
        have hQ2 := (Finset.mem_erase.mp hQ').2
        have hQ3 : Q ≠ A := (Finset.mem_erase.mp hQ2).1
        have hQ0 := (Finset.mem_erase.mp hQ2).2
        exact Finset.disjoint_union_left.mpr
          ⟨ih.disjoint A hA Q hQ0 hQ3.symm, ih.disjoint B hB Q hQ0 hQ1.symm⟩
      · have hP1 : P ≠ B := (Finset.mem_erase.mp hP').1
        have hP2 := (Finset.mem_erase.mp hP').2
        have hP3 : P ≠ A := (Finset.mem_erase.mp hP2).1
        have hP0 := (Finset.mem_erase.mp hP2).2
        exact Finset.disjoint_union_right.mpr
          ⟨ih.disjoint P hP0 A hA hP3, ih.disjoint P hP0 B hB hP1⟩
      · exact ih.disjoint P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP'))
          Q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ')) hPQ
    · intro i
      obtain ⟨C, hC, hi⟩ := ih.cover i
      by_cases hCA : C = A
      · subst C
        exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left B hi⟩
      · by_cases hCB : C = B
        · subst C
          exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_right A hi⟩
        · exact ⟨C, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hC⟩⟩), hi⟩
    · intro C hC i hi j hj
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · rcases Finset.mem_union.mp hi with hiA | hiB <;>
          rcases Finset.mem_union.mp hj with hjA | hjB
        · exact ih.mono A hA i hiA j hjA
        · exact hmonoAB i hiA j hjB
        · exact (hmonoAB j hjA i hiB).symm
        · exact ih.mono B hB i hiB j hjB
      · exact ih.mono C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC')) i hi j hj
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hinAB
      · have hC0 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC')
        obtain ⟨u, hu⟩ := ih.single_in C hC0
        refine ⟨u, fun P hP hadj i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases hadj with ⟨i', hi', j', hj', hij⟩
          rcases Finset.mem_union.mp hi' with hi'A | hi'B
          · have hAu : seq.vert i' = u := hu A hA ⟨i', hi'A, j', hj', hij⟩ i' hi'A
            rcases Finset.mem_union.mp hi with hiA | hiB
            · exact (ih.mono A hA i hiA i' hi'A).trans hAu
            · exact (hmonoAB i' hi'A i hiB).symm.trans hAu
          · have hBu : seq.vert i' = u := hu B hB ⟨i', hi'B, j', hj', hij⟩ i' hi'B
            rcases Finset.mem_union.mp hi with hiA | hiB
            · exact (hmonoAB i hiA i' hi'B).trans hBu
            · exact (ih.mono B hB i hiB i' hi'B).trans hBu
        · exact hu P (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hP')) hadj i hi

/-- Reverse quotient adjacency is well-founded whenever `nodes` is acyclic, justifying the
bottom-up recursive definition of the branching factor `B` (`main.tex:411`). -/
theorem wf_revQuotAdj {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} {seq : ACDeletionSeq G θ ε r s}
    {nodes : Finset (Finset (Fin seq.len))} (hacyc : IsAcyclicQuot seq nodes) :
    WellFounded (fun Q P : nodes ↦ quotAdj seq P.1 Q.1) := by
  let R : nodes → nodes → Prop := fun Q P ↦ quotAdj seq P.1 Q.1
  have hirr : ∀ x : nodes, ¬ Relation.TransGen R x x := by
    intro x hxx
    apply hacyc x.1 x.2
    suffices h : ∀ a b : nodes, Relation.TransGen R a b →
        Relation.TransGen (fun P Q ↦ P ∈ nodes ∧ Q ∈ nodes ∧ quotAdj seq P Q) b.1 a.1 from
      h x x hxx
    intro a b hab
    induction hab with
    | @single b h => exact Relation.TransGen.single ⟨b.2, a.2, h⟩
    | @tail b c _ hlast ih => exact Relation.TransGen.head ⟨c.2, b.2, hlast⟩ ih
  have : IsTrans nodes (Relation.TransGen R) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen R) := ⟨hirr⟩
  have hwfT : WellFounded (Relation.TransGen R) := Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun {_ _} h ↦ Relation.TransGen.single (r := R) h) hwfT

/-- Recursive branching factor `B : 𝒱' → ℕ` on an acyclic contracted DAG `𝒢' = (𝒱', ℰ')`
(`main.tex:411`): `B({s}) = 1` and `B(A) = ∑_{C : (A, C) ∈ ℰ'} B(C)` for `A ≠ {s}`. -/
@[expose] public noncomputable def branchingFactor {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    (nodes : Finset (Finset (Fin seq.len))) (hacyc : IsAcyclicQuot seq nodes) :
    nodes → ℕ :=
  WellFounded.fix (wf_revQuotAdj hacyc) fun A rec ↦ by
    classical
    exact if A.1 = {seq.lastIdx} then 1
      else ∑ C ∈ nodes.attach, if h : quotAdj seq A.1 C.1 then rec C h else 0

/-- Base case `B({s}) = 1` of the recursive branching factor (`main.tex:411`). -/
theorem branchingFactor_sink {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hacyc : IsAcyclicQuot seq nodes)
    (hsink : {seq.lastIdx} ∈ nodes) :
    branchingFactor seq nodes hacyc ⟨{seq.lastIdx}, hsink⟩ = 1 := by
  unfold branchingFactor
  rw [WellFounded.fix_eq]
  change (if ({seq.lastIdx} : Finset (Fin seq.len)) = {seq.lastIdx} then 1 else _) = 1
  simp

/-- Recursive identity `B(A) = ∑_{C : (A, C) ∈ ℰ'} B(C)` for non-sink nodes `A ≠ {s}`
(`main.tex:411`). -/
theorem branchingFactor_ne_sink {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hacyc : IsAcyclicQuot seq nodes)
    (A : nodes) (hA : A.1 ≠ {seq.lastIdx}) :
    branchingFactor seq nodes hacyc A =
      by classical exact
        ∑ C ∈ nodes.attach,
          if quotAdj seq A.1 C.1 then branchingFactor seq nodes hacyc C else 0 := by
  classical
  unfold branchingFactor
  rw [WellFounded.fix_eq]
  simp only [hA, ↓reduceIte]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases h : quotAdj seq A.1 C.1
  · simp [h]
  · simp [h]

/-- Maximum branching factor `max_{A ∈ 𝒱'} B(A)` (`main.tex:415`). -/
@[expose] public noncomputable def maxBranchingFactor {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hcg : ContractionGraph seq nodes) : ℕ :=
  nodes.attach.sup'
    ⟨⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩, Finset.mem_attach _ _⟩
    (branchingFactor seq nodes hcg.acyclic)

/-- `maxBranchingFactor` is at most `m` whenever every node's branching factor is at most `m`. -/
theorem maxBranchingFactor_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hcg : ContractionGraph seq nodes)
    {m : ℕ} (hm : ∀ A : nodes, branchingFactor seq nodes hcg.acyclic A ≤ m) :
    maxBranchingFactor seq hcg ≤ m :=
  Finset.sup'_le _ (branchingFactor seq nodes hcg.acyclic) fun A _ ↦ hm A

/-- Every node's branching factor is at most `maxBranchingFactor`. -/
theorem le_maxBranchingFactor {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hcg : ContractionGraph seq nodes)
    (A : nodes) :
    branchingFactor seq nodes hcg.acyclic A ≤ maxBranchingFactor seq hcg :=
  Finset.le_sup' (branchingFactor seq nodes hcg.acyclic) (Finset.mem_attach _ A)

/-- Since `B({s}) = 1`, `maxBranchingFactor` is always at least `1`. -/
theorem one_le_maxBranchingFactor {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r} (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hcg : ContractionGraph seq nodes) :
    1 ≤ maxBranchingFactor seq hcg := by
  have hsink := sink_mem_of_contractionGraph hcg
  rw [← branchingFactor_sink seq hcg.acyclic hsink]
  exact le_maxBranchingFactor seq hcg ⟨{seq.lastIdx}, hsink⟩

end ContractionDAG

end Papers.arxiv_2605_13392

end
