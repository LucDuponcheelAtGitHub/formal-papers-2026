module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2609_01624.SimplicialBridge
public import Papers.arxiv_2609_01624.TOHypergraph
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Hereditary TO-Hypergraphs, Symmetrization, Functoriality, and Maximal-Simplex Hypergraphs

This module completes the topological bridge between undirected and directed graphs, simplicial
complexes, and totally ordered hypergraphs:

1. **Hereditary TO-hypergraphs**: characterization of `DirectedSimplicialComplex` as simple
   hereditary `TOHypergraph`, fixed-point identities for closure and core on simple hereditary
   TO-hypergraphs, and equivalence `hereditaryTOEquivDirectedSimplicialComplex`.
2. **Symmetrization (`Symm`)**: `symmUndirectedHypergraph` (`k!` ordered `k`-edges per unordered
   `k`-edge), `symmSimplicialComplex` (`(k + 1)!` directed `k`-simplices per undirected
   `k`-simplex), and object-level commutativity of the flag-complex and hypergraph diagram.
3. **Functoriality and filtrations**: morphisms across all six categories (including vertex
   collapse when vertices are regarded as `1`-edges), identity and composition laws, naturality
   squares `naturality_dFlag_symm` and `naturality_symm_toTOHypergraph`, and commutation with
   vertex filtrations.
4. **Maximal-simplex reduced hypergraphs**: `UndirectedHypergraph.IsReduced`,
   `maximalFacesHypergraph`, `maximalSimplicesTOHypergraph`, compatibility under symmetrization,
   non-hereditariness and non-functoriality counterexamples, and the `Fin 4` worked example.

## Main declarations

- `Papers.arxiv_2609_01624.TOHypergraph.IsHereditary`,
  `Papers.arxiv_2609_01624.hereditaryTOEquivDirectedSimplicialComplex`: hereditary
  TO-hypergraphs and their equivalence with `DirectedSimplicialComplex`.
- `Papers.arxiv_2609_01624.symmUndirectedHypergraph`,
  `Papers.arxiv_2609_01624.symmSimplicialComplex`,
  `Papers.arxiv_2609_01624.directedFlagComplex_toDigraph`,
  `Papers.arxiv_2609_01624.toTOHypergraph_symmSimplicialComplex`: symmetrization and object-level
  commutativity of the simplicial-hypergraph diagram.
- `Papers.arxiv_2609_01624.DirectedSimplicialComplex.Hom`,
  `Papers.arxiv_2609_01624.UndirectedHypergraph.Hom`,
  `Papers.arxiv_2609_01624.TOHypergraph.Hom`,
  `Papers.arxiv_2609_01624.DigraphCollapseHom`,
  `Papers.arxiv_2609_01624.naturality_dFlag_symm`,
  `Papers.arxiv_2609_01624.naturality_symm_toTOHypergraph`: functorial action and naturality.
- `Papers.arxiv_2609_01624.UndirectedHypergraph.IsReduced`,
  `Papers.arxiv_2609_01624.maximalFacesHypergraph`,
  `Papers.arxiv_2609_01624.maximalSimplicesTOHypergraph`,
  `Papers.arxiv_2609_01624.not_functorial_maximalFacesHypergraph`,
  `Papers.arxiv_2609_01624.not_functorial_maximalSimplicesTOHypergraph`,
  `Papers.arxiv_2609_01624.fig3Graph`: reduced maximal-simplex hypergraphs, non-functoriality,
  and the `Fin 4` worked example.

## Source correspondence

- `arXiv:2609.01624v2`, Section 2.2 (`preliminaries.tex`, lines 181–242).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2609_01624

/-! ### Section 1: Hereditary TO-hypergraphs and equivalence with directed simplicial complexes -/

namespace TOHypergraph

/-- A TO-hypergraph `H` is *hereditary* if every ordered sublist of length at least `2` of a
hyperedge of `H` is again a hyperedge of `H`. -/
def IsHereditary {V : Type*} (H : TOHypergraph V) : Prop :=
  ∀ ⦃e₁ e₂ : List V⦄, e₂ ∈ H.edges → e₁.Sublist e₂ → 2 ≤ e₁.length → e₁ ∈ H.edges

/-- Definitional unfolding of `TOHypergraph.IsHereditary`. -/
lemma isHereditary_def {V : Type*} (H : TOHypergraph V) :
    H.IsHereditary =
      (∀ ⦃e₁ e₂ : List V⦄, e₂ ∈ H.edges → e₁.Sublist e₂ → 2 ≤ e₁.length → e₁ ∈ H.edges) := rfl

end TOHypergraph

section HereditaryTOEquivalence
variable {V : Type*}

/-- Vertex set of `DirectedSimplicialComplex.ofTOHypergraphClosure H`. -/
@[simp, grind =] lemma DirectedSimplicialComplex.ofTOHypergraphClosure_verts (H : TOHypergraph V) :
    (DirectedSimplicialComplex.ofTOHypergraphClosure H).verts = H.verts := by
  classical exact rfl

/-- Vertex set of `DirectedSimplicialComplex.ofTOHypergraphCore H`. -/
@[simp, grind =] lemma DirectedSimplicialComplex.ofTOHypergraphCore_verts (H : TOHypergraph V) :
    (DirectedSimplicialComplex.ofTOHypergraphCore H).verts = H.verts := by
  classical exact rfl

/-- Every directed simplicial complex `K` gives rise to a hereditary TO-hypergraph. -/
theorem DirectedSimplicialComplex.isHereditary_toTOHypergraph
    (K : DirectedSimplicialComplex V) : K.toTOHypergraph.IsHereditary := by
  intro e₁ e₂ he₂ hsub hlen
  rw [DirectedSimplicialComplex.mem_toTOHypergraph_edges] at he₂ ⊢
  exact ⟨K.lower_closed he₂.1 hsub (List.ne_nil_of_length_pos (by omega)), hlen⟩

/-- Any simple TO-hypergraph sits between the TO-hypergraphs of its core and closure complexes. -/
theorem DirectedSimplicialComplex.core_le_self_le_closure_of_isSimple {H : TOHypergraph V}
    (hS : H.IsSimple) :
    (DirectedSimplicialComplex.ofTOHypergraphCore H).toTOHypergraph ≤ H ∧
      H ≤ (DirectedSimplicialComplex.ofTOHypergraphClosure H).toTOHypergraph :=
  ⟨DirectedSimplicialComplex.toTOHypergraph_ofTOHypergraphCore_le H,
    DirectedSimplicialComplex.le_toTOHypergraph_ofTOHypergraphClosure hS⟩

/-- For a simple hereditary TO-hypergraph `H`, converting its closure complex back to a
TO-hypergraph recovers `H`. -/
theorem DirectedSimplicialComplex.toTOHypergraph_ofTOHypergraphClosure_of_isHereditary
    {H : TOHypergraph V} (hS : H.IsSimple) (hH : H.IsHereditary) :
    (DirectedSimplicialComplex.ofTOHypergraphClosure H).toTOHypergraph = H := by
  ext1; · simp
  rw [Multiset.Nodup.ext (DirectedSimplicialComplex.isSimple_toTOHypergraph _) hS]; intro e
  rw [DirectedSimplicialComplex.mem_toTOHypergraph_edges,
    DirectedSimplicialComplex.mem_ofTOHypergraphClosure_simplices]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨⟨_, ⟨v, _, rfl⟩ | ⟨σ, hσ, hsub⟩⟩, hlen⟩; · simp at hlen
    · exact hH hσ hsub hlen
  · have hlen := H.two_le_length e he
    exact ⟨⟨List.ne_nil_of_length_pos (by omega), Or.inr ⟨e, he, List.Sublist.refl e⟩⟩, hlen⟩

/-- For a simple hereditary TO-hypergraph `H`, converting its core complex back to a
TO-hypergraph recovers `H`. -/
theorem DirectedSimplicialComplex.toTOHypergraph_ofTOHypergraphCore_of_isHereditary
    {H : TOHypergraph V} (hS : H.IsSimple) (hH : H.IsHereditary) :
    (DirectedSimplicialComplex.ofTOHypergraphCore H).toTOHypergraph = H := by
  ext1; · simp
  rw [Multiset.Nodup.ext (DirectedSimplicialComplex.isSimple_toTOHypergraph _) hS]; intro e
  rw [DirectedSimplicialComplex.mem_toTOHypergraph_edges,
    DirectedSimplicialComplex.mem_ofTOHypergraphCore_simplices]
  refine ⟨?_, fun he ↦ ⟨Or.inr ⟨he, fun _ hsub hlen ↦ hH he hsub hlen⟩, H.two_le_length e he⟩⟩
  rintro ⟨⟨v, _, rfl⟩ | ⟨he, _⟩, hlen⟩; · simp at hlen
  · exact he

/-- On any hereditary TO-hypergraph `H`, the core and closure directed simplicial complexes
coincide. -/
theorem DirectedSimplicialComplex.ofTOHypergraphCore_eq_ofTOHypergraphClosure_of_isHereditary
    {H : TOHypergraph V} (hH : H.IsHereditary) :
    DirectedSimplicialComplex.ofTOHypergraphCore H =
      DirectedSimplicialComplex.ofTOHypergraphClosure H := by
  ext1; · simp
  ext σ; rw [DirectedSimplicialComplex.mem_ofTOHypergraphCore_simplices,
    DirectedSimplicialComplex.mem_ofTOHypergraphClosure_simplices]
  refine ⟨?_, ?_⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨hσ, _⟩); · exact ⟨by simp, Or.inl ⟨v, hv, rfl⟩⟩
    · have hlen := H.two_le_length σ hσ
      exact ⟨List.ne_nil_of_length_pos (by omega), Or.inr ⟨σ, hσ, List.Sublist.refl σ⟩⟩
  · rintro ⟨hne, ⟨v, hv, rfl⟩ | ⟨τ, hτ, hsub⟩⟩; · exact Or.inl ⟨v, hv, rfl⟩
    · rcases (by have := List.length_pos_of_ne_nil hne; omega :
        σ.length = 1 ∨ 2 ≤ σ.length) with h1 | h2
      · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
        exact Or.inl ⟨v, H.subset_verts τ hτ v (hsub.mem List.mem_cons_self), rfl⟩
      · exact Or.inr ⟨hH hτ hsub h2, fun _ hsub' h2' ↦ hH hτ (hsub'.trans hsub) h2'⟩

/-- Equivalence between simple hereditary TO-hypergraphs with vertex set `verts` and directed
simplicial complexes with vertex set `verts`. -/
noncomputable def hereditaryTOEquivDirectedSimplicialComplex (verts : Finset V) :
    {H : TOHypergraph V // H.verts = verts ∧ H.IsSimple ∧ H.IsHereditary} ≃
      {K : DirectedSimplicialComplex V // K.verts = verts} where
  toFun H := ⟨DirectedSimplicialComplex.ofTOHypergraphClosure H.1, by simp [H.2.1]⟩
  invFun K := ⟨K.1.toTOHypergraph, by simp [K.2],
    DirectedSimplicialComplex.isSimple_toTOHypergraph K.1,
    DirectedSimplicialComplex.isHereditary_toTOHypergraph K.1⟩
  left_inv H := Subtype.ext
    (DirectedSimplicialComplex.toTOHypergraph_ofTOHypergraphClosure_of_isHereditary
      H.2.2.1 H.2.2.2)
  right_inv K := Subtype.ext (DirectedSimplicialComplex.ofTOHypergraphClosure_toTOHypergraph K.1)

/-- Forward evaluation of `hereditaryTOEquivDirectedSimplicialComplex`. -/
@[simp] lemma hereditaryTOEquivDirectedSimplicialComplex_apply_coe (verts : Finset V)
    (H : {H : TOHypergraph V // H.verts = verts ∧ H.IsSimple ∧ H.IsHereditary}) :
    (hereditaryTOEquivDirectedSimplicialComplex verts H).1 =
      DirectedSimplicialComplex.ofTOHypergraphClosure H.1 := rfl

/-- Inverse evaluation of `hereditaryTOEquivDirectedSimplicialComplex`. -/
@[simp] lemma hereditaryTOEquivDirectedSimplicialComplex_symm_apply_coe (verts : Finset V)
    (K : {K : DirectedSimplicialComplex V // K.verts = verts}) :
    ((hereditaryTOEquivDirectedSimplicialComplex verts).symm K).1 = K.1.toTOHypergraph := rfl

end HereditaryTOEquivalence

/-! ### Section 2: Symmetrization `Symm` and object-level commutativity -/

section Symmetrization

private lemma ofFn_toList_perm_toFinset {V : Type*} [DecidableEq V] {k : ℕ} (s : Finset V)
    (hs : s.card = k) (π : Equiv.Perm (Fin k)) :
    (List.ofFn fun i : Fin k ↦
      s.toList[(π i).1]'(by rw [Finset.length_toList, hs]; exact (π i).2)).toFinset = s := by
  ext x; rw [List.mem_toFinset, List.mem_ofFn]; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, rfl⟩; exact Finset.mem_toList.mp (List.getElem_mem _)
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
    exact ⟨π⁻¹ ⟨j, by rw [← hs, ← Finset.length_toList]; exact hj⟩, by simp⟩

private lemma card_nodup_lists_with_toFinset_mem {V : Type*} [DecidableEq V] (verts : Finset V)
    (S : Finset (Finset V)) (hS : ∀ s ∈ S, s ⊆ verts) (m : ℕ) :
    ((nodupLists verts).filter fun e ↦ e.Nodup ∧ e.length = m ∧ e.toFinset ∈ S).card =
      Nat.factorial m * (S.filter (·.card = m)).card := by
  classical
  let Sm := S.filter (·.card = m)
  have hbij : ((nodupLists verts).filter fun e ↦ e.Nodup ∧ e.length = m ∧ e.toFinset ∈ S).card =
      (Sm.sigma fun _ ↦ (Finset.univ : Finset (Equiv.Perm (Fin m)))).card := by
    refine (Finset.card_bij
      (fun (p : Σ _ : Finset V, Equiv.Perm (Fin m)) hp ↦
        List.ofFn fun i : Fin m ↦ p.1.toList[(p.2 i).1]'(by
          rw [Finset.length_toList, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2]
          exact (p.2 i).2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
    · rcases p with ⟨s, π⟩; have hs := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
      have hnod : (List.ofFn fun i : Fin m ↦
          s.toList[(π i).1]'(by rw [Finset.length_toList, hs.2]; exact (π i).2)).Nodup :=
        List.nodup_ofFn.mpr fun i j hij ↦
          π.injective (Fin.ext ((Finset.nodup_toList s).getElem_inj_iff.mp hij))
      have htf := ofFn_toList_perm_toFinset s hs.2 π
      refine Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup hnod fun v hv ↦ ?_,
        hnod, List.length_ofFn, by rw [htf]; exact hs.1⟩
      exact hS s hs.1 (by rw [← htf]; exact List.mem_toFinset.mpr hv)
    · rcases p₁ with ⟨s₁, π₁⟩; rcases p₂ with ⟨s₂, π₂⟩
      have hs₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
      have hs₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2
      have hset : s₁ = s₂ := by
        have htf := congrArg List.toFinset heq
        rwa [ofFn_toList_perm_toFinset s₁ hs₁ π₁, ofFn_toList_perm_toFinset s₂ hs₂ π₂] at htf
      subst hset
      have hpi : π₁ = π₂ := Equiv.ext fun i ↦ Fin.ext
        ((Finset.nodup_toList s₁).getElem_inj_iff.mp (congrFun (List.ofFn_injective heq) i))
      subst hpi; rfl
    · rcases (Finset.mem_filter.mp he).2 with ⟨henod, helen, heS⟩
      have hscard : e.toFinset.card = m := by rw [List.toFinset_card_of_nodup henod, helen]
      let f : Fin m → Fin m := fun i ↦
        ⟨e.toFinset.toList.idxOf (e[i.1]'(by omega)),
          lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr
            (Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.getElem_mem _))))
            (by rw [Finset.length_toList, hscard])⟩
      have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (by
        have hidx : e.toFinset.toList.idxOf e[i.1] = e.toFinset.toList.idxOf e[j.1] :=
          Fin.mk.inj hij
        have hi_lt : e.toFinset.toList.idxOf e[i.1] < e.toFinset.toList.length :=
          List.idxOf_lt_length_iff.mpr
            (Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.getElem_mem _)))
        have hj_lt : e.toFinset.toList.idxOf e[j.1] < e.toFinset.toList.length :=
          List.idxOf_lt_length_iff.mpr
            (Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.getElem_mem _)))
        have hget : e[i.1]'(by omega) = e[j.1]'(by omega) := by
          calc e[i.1] = e.toFinset.toList[e.toFinset.toList.idxOf e[i.1]] :=
                (List.getElem_idxOf hi_lt).symm
            _ = e.toFinset.toList[e.toFinset.toList.idxOf e[j.1]] := by simp only [hidx]
            _ = e[j.1] := List.getElem_idxOf hj_lt
        exact henod.getElem_inj_iff.mp hget)
      refine ⟨⟨e.toFinset, Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨heS, hscard⟩, Finset.mem_univ _⟩, ?_⟩
      refine List.ext_getElem (by simp [helen]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_ofFn]; exact List.getElem_idxOf _
  rw [hbij, Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, mul_comm]

/-- Symmetrization of an undirected hypergraph `H` into a simple TO-hypergraph: each unordered
`k`-edge produces all `k!` duplicate-free ordered `k`-tuples with the same vertex set. -/
noncomputable def symmUndirectedHypergraph {V : Type*} [DecidableEq V]
    (H : UndirectedHypergraph V) : TOHypergraph V where
  verts := H.verts
  edges := ((nodupLists H.verts).filter fun e ↦ e.Nodup ∧ e.toFinset ∈ H.edges).val
  nodup := fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_val.mp he)).2.1
  two_le_length := fun e he ↦ by
    rcases (Finset.mem_filter.mp (Finset.mem_val.mp he)).2 with ⟨hnod, heH⟩
    rw [← List.toFinset_card_of_nodup hnod]; exact H.two_le_card e.toFinset heH
  subset_verts := fun e he v hv ↦ by
    rcases (Finset.mem_filter.mp (Finset.mem_val.mp he)).2 with ⟨_, heH⟩
    exact H.subset_verts e.toFinset heH (List.mem_toFinset.mpr hv)

/-- Vertex set of `symmUndirectedHypergraph H`. -/
@[simp, grind =] lemma symmUndirectedHypergraph_verts {V : Type*} [DecidableEq V]
    (H : UndirectedHypergraph V) : (symmUndirectedHypergraph H).verts = H.verts := rfl

/-- Membership in the edge multiset of `symmUndirectedHypergraph H`. -/
@[simp, grind =] lemma mem_symmUndirectedHypergraph_edges {V : Type*} [DecidableEq V]
    {H : UndirectedHypergraph V} {e : List V} :
    e ∈ (symmUndirectedHypergraph H).edges ↔ e.Nodup ∧ e.toFinset ∈ H.edges := by
  change e ∈ ((nodupLists H.verts).filter fun e ↦ e.Nodup ∧ e.toFinset ∈ H.edges).val ↔ _
  rw [Finset.mem_val, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hnod, heH⟩
  exact mem_nodupLists_of_nodup hnod fun v hv ↦
    H.subset_verts e.toFinset heH (List.mem_toFinset.mpr hv)

/-- `symmUndirectedHypergraph H` is always a simple TO-hypergraph. -/
theorem isSimple_symmUndirectedHypergraph {V : Type*} [DecidableEq V]
    (H : UndirectedHypergraph V) : (symmUndirectedHypergraph H).IsSimple := Finset.nodup _

/-- Symmetrizing a hereditary undirected hypergraph produces a hereditary TO-hypergraph. -/
theorem isHereditary_symmUndirectedHypergraph {V : Type*} [DecidableEq V]
    {H : UndirectedHypergraph V} (hH : H.IsHereditary) :
    (symmUndirectedHypergraph H).IsHereditary := by
  intro e₁ e₂ he₂ hsub hlen; rw [mem_symmUndirectedHypergraph_edges] at he₂ ⊢
  have hnod₁ : e₁.Nodup := he₂.1.sublist hsub
  refine ⟨hnod₁, hH he₂.2 (fun v hv ↦ List.mem_toFinset.mpr (hsub.mem (List.mem_toFinset.mp hv)))
    ?_⟩
  rwa [List.toFinset_card_of_nodup hnod₁]

/-- Each unordered `k`-edge of `H` gives rise to `k!` ordered `k`-edges in
`symmUndirectedHypergraph H`. -/
theorem card_kEdges_symmUndirectedHypergraph {V : Type*} [DecidableEq V]
    (H : UndirectedHypergraph V) (k : ℕ) :
    ((symmUndirectedHypergraph H).kEdges k).card =
      Nat.factorial k * (H.edges.filter (·.card = k)).card := by
  have hnod : ((symmUndirectedHypergraph H).kEdges k).Nodup :=
    (isSimple_symmUndirectedHypergraph H).filter _
  rw [← Multiset.toFinset_card_of_nodup hnod, ← card_nodup_lists_with_toFinset_mem H.verts H.edges
    H.subset_verts k]
  congr 1; ext e
  rw [Multiset.mem_toFinset, TOHypergraph.mem_kEdges, mem_symmUndirectedHypergraph_edges,
    Finset.mem_filter]
  exact ⟨fun ⟨⟨hnod, heH⟩, hlen⟩ ↦ ⟨mem_nodupLists_of_nodup hnod fun v hv ↦
      H.subset_verts e.toFinset heH (List.mem_toFinset.mpr hv), hnod, hlen, heH⟩,
    fun ⟨_, hnod, hlen, heH⟩ ↦ ⟨⟨hnod, heH⟩, hlen⟩⟩

/-- Symmetrization of an `AbstractSimplicialComplex V` on `verts` into a
`DirectedSimplicialComplex V`: each undirected `k`-simplex in `verts` produces all `(k + 1)!`
directed `k`-simplices ordering its vertices. -/
noncomputable def symmSimplicialComplex {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) : DirectedSimplicialComplex V := by
  classical
  exact ⟨verts, (nodupLists verts).filter fun σ ↦
      σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧ σ.toFinset ∈ K,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.1,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.2.1,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.2.2.1,
    fun v hv ↦ Finset.mem_filter.mpr ⟨mem_nodupLists_of_nodup (List.nodup_singleton v)
      (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv),
      List.nodup_singleton v, by simp, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hv,
      by have hs : ([v] : List V).toFinset = {v} := by ext; simp
         rw [hs]; exact K.singleton_mem v⟩,
    fun τ σ hσ hsub hne ↦ by
      rw [Finset.mem_filter] at hσ ⊢; rcases hσ with ⟨_, hnod, _, hverts, hK⟩
      have hτsub : τ.toFinset ⊆ σ.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (hsub.mem (List.mem_toFinset.mp hx))
      exact ⟨mem_nodupLists_of_nodup (hnod.sublist hsub) fun v hv ↦ hverts v (hsub.mem hv),
        hnod.sublist hsub, List.length_pos_of_ne_nil hne, fun v hv ↦ hverts v (hsub.mem hv),
        (K.isRelLowerSet_faces hK).2 hτsub ⟨_, List.mem_toFinset.mpr (List.head_mem hne)⟩⟩⟩

/-- Vertex set of `symmSimplicialComplex verts K`. -/
@[simp, grind =] lemma symmSimplicialComplex_verts {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) : (symmSimplicialComplex verts K).verts = verts := by
  classical rfl

/-- Characterization of simplices in `symmSimplicialComplex verts K`. -/
theorem mem_symmSimplicialComplex_iff {V : Type*} [DecidableEq V] {verts : Finset V}
    {K : AbstractSimplicialComplex V} {σ : List V} :
    σ ∈ (symmSimplicialComplex verts K).simplices ↔
      σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧ σ.toFinset ∈ K := by
  classical
  obtain rfl := Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›
  change σ ∈ (nodupLists verts).filter (fun σ ↦
    σ.Nodup ∧ 1 ≤ σ.length ∧ (∀ v ∈ σ, v ∈ verts) ∧ σ.toFinset ∈ K) ↔ _
  rw [Finset.mem_filter, and_iff_right_of_imp fun ⟨hnod, _, hverts, _⟩ ↦
    mem_nodupLists_of_nodup hnod hverts]

/-- Each undirected `k`-simplex (`(k + 1)`-element face in `verts`) of `K` yields `(k + 1)!`
directed `k`-simplices (lists of length `k + 1`) in `symmSimplicialComplex verts K`. -/
theorem card_simplices_symmSimplicialComplex {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) (k : ℕ) :
    ((symmSimplicialComplex verts K).simplices.filter fun σ ↦ σ.length = k + 1).card =
      Nat.factorial (k + 1) *
        (by classical exact ((verts.powersetCard (k + 1)).filter (· ∈ K)).card) := by
  classical
  let S := (verts.powersetCard (k + 1)).filter (· ∈ K)
  have hgoal_rhs :
      (by classical exact ((verts.powersetCard (k + 1)).filter (· ∈ K)).card) = S.card := by
    congr 2
  rw [hgoal_rhs]
  have hS : ∀ s ∈ S, s ⊆ verts := fun s hs ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1
  have hS_card : S.filter (·.card = k + 1) = S := Finset.filter_eq_self.mpr fun s hs ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  rw [← hS_card, ← card_nodup_lists_with_toFinset_mem verts S hS (k + 1)]
  congr 1; ext σ
  rw [Finset.mem_filter, mem_symmSimplicialComplex_iff, Finset.mem_filter]
  refine ⟨fun ⟨⟨hnod, _, hverts, hK⟩, hlen⟩ ↦
    ⟨mem_nodupLists_of_nodup hnod hverts, hnod, hlen,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun v hv ↦
        hverts v (List.mem_toFinset.mp hv), by rw [List.toFinset_card_of_nodup hnod, hlen]⟩, hK⟩⟩,
    fun ⟨_, hnod, hlen, hs⟩ ↦ ?_⟩
  rcases Finset.mem_filter.mp hs with ⟨hpow, hK⟩
  rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, _⟩
  exact ⟨⟨hnod, by omega, fun v hv ↦ hsub (List.mem_toFinset.mpr hv), hK⟩, hlen⟩

/-- Object-level commutativity of the left square (`dFlag ∘ Symm = Symm ∘ Flag`): the directed
flag complex of `G.toDigraph` equals the symmetrization of `G.cliqueComplex`. -/
theorem directedFlagComplex_toDigraph {V : Type*} (verts : Finset V) (G : SimpleGraph V) :
    directedFlagComplex verts G.toDigraph = symmSimplicialComplex verts G.cliqueComplex := by
  classical
  ext1; · rfl
  ext σ; rw [mem_directedFlagComplex_iff, mem_symmSimplicialComplex_iff,
    SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun hnod ↦ and_congr_right fun hlen ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hadj
    refine ⟨⟨_, List.mem_toFinset.mpr (List.head_mem (List.ne_nil_of_length_pos (by omega)))⟩,
      fun u hu v hv huv ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hadj hi hj hij
    · exact False.elim (huv rfl)
    · exact (hadj hj hi hji).symm
  · rintro ⟨_, hcl⟩ i j hi hj hij
    exact hcl (List.mem_toFinset.mpr (List.getElem_mem hi))
      (List.mem_toFinset.mpr (List.getElem_mem hj)) (hnod.getElem_inj_iff.ne.mpr hij.ne)

/-- Object-level commutativity of the right square: viewing `symmSimplicialComplex verts K` as a
TO-hypergraph equals symmetrizing `undirectedOfSimplicialComplex verts K`. -/
theorem toTOHypergraph_symmSimplicialComplex {V : Type*} [DecidableEq V] (verts : Finset V)
    (K : AbstractSimplicialComplex V) :
    (symmSimplicialComplex verts K).toTOHypergraph =
      symmUndirectedHypergraph (undirectedOfSimplicialComplex verts K) := by
  ext1; · rfl
  rw [Multiset.Nodup.ext (DirectedSimplicialComplex.isSimple_toTOHypergraph _)
    (isSimple_symmUndirectedHypergraph _)]
  intro e; rw [DirectedSimplicialComplex.mem_toTOHypergraph_edges, mem_symmSimplicialComplex_iff,
    mem_symmUndirectedHypergraph_edges, mem_undirectedOfSimplicialComplex_edges]
  exact ⟨fun ⟨⟨hn, _, hv, hK⟩, hl⟩ ↦ ⟨hn, fun v h ↦ hv v (List.mem_toFinset.mp h), hK,
      by rw [List.toFinset_card_of_nodup hn]; exact hl⟩,
    fun ⟨hn, hv, hK, hc⟩ ↦ ⟨⟨hn, by rw [← List.toFinset_card_of_nodup hn]; omega,
      fun v h ↦ hv (List.mem_toFinset.mpr h), hK⟩,
      by rw [← List.toFinset_card_of_nodup hn]; exact hc⟩⟩

/-- The `2`-uniform undirected hypergraph of `G` embeds as a subhypergraph of the undirected
hypergraph of `G.cliqueComplex`. -/
theorem ofSimpleGraph_le_undirectedOfSimplicialComplex_cliqueComplex {V : Type*}
    (verts : Finset V) (G : SimpleGraph V) :
    UndirectedHypergraph.ofSimpleGraph verts G ≤
      undirectedOfSimplicialComplex verts G.cliqueComplex := by
  refine ⟨Finset.Subset.rfl, fun e he ↦ ?_⟩
  rw [UndirectedHypergraph.mem_ofSimpleGraph_edges] at he
  rw [mem_undirectedOfSimplicialComplex_edges, SimpleGraph.mem_cliqueComplex_iff]
  exact ⟨he.1, ⟨Finset.card_pos.mp (by omega), he.2.2⟩, by omega⟩

/-- Outer rectangle commutativity: converting the directed flag complex of `G.toDigraph` to a
TO-hypergraph equals symmetrizing the undirected hypergraph of `G.cliqueComplex`. -/
theorem toTOHypergraph_directedFlagComplex_toDigraph {V : Type*} [DecidableEq V]
    (verts : Finset V) (G : SimpleGraph V) :
    (directedFlagComplex verts G.toDigraph).toTOHypergraph =
      symmUndirectedHypergraph (undirectedOfSimplicialComplex verts G.cliqueComplex) := by
  rw [directedFlagComplex_toDigraph, toTOHypergraph_symmSimplicialComplex]

end Symmetrization

/-! ### Section 3: Functoriality across all six categories, naturality, and filtrations -/

section FunctorialityAndFiltrations

private lemma dedup_map_dedup {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (l : List α) (f : α → β) (g : β → γ) :
    ((l.map f).dedup.map g).dedup = (l.map (g ∘ f)).dedup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons]
    by_cases h1 : f a ∈ l.map f
    · have h2 : g (f a) ∈ l.map (g ∘ f) := by rw [← List.map_map]; exact List.mem_map_of_mem h1
      rw [List.dedup_cons_of_mem h1]; dsimp only [Function.comp_apply]
      rw [List.dedup_cons_of_mem h2, ih]
    · rw [List.dedup_cons_of_notMem h1, List.map_cons]
      by_cases h2 : g (f a) ∈ l.map (g ∘ f)
      · have h2' : g (f a) ∈ (l.map f).dedup.map g := by
          rcases List.mem_map.mp h2 with ⟨x, hx, hfx⟩
          exact List.mem_map.mpr ⟨f x, List.mem_dedup.mpr (List.mem_map_of_mem hx), hfx⟩
        rw [List.dedup_cons_of_mem h2']; dsimp only [Function.comp_apply]
        rw [List.dedup_cons_of_mem h2, ih]
      · have h2' : g (f a) ∉ (l.map f).dedup.map g := by
          intro h; rcases List.mem_map.mp h with ⟨y, hy, hgy⟩
          rcases List.mem_map.mp (List.mem_dedup.mp hy) with ⟨x, hx, rfl⟩
          exact h2 (List.mem_map.mpr ⟨x, hx, hgy⟩)
        rw [List.dedup_cons_of_notMem h2']; dsimp only [Function.comp_apply]
        rw [List.dedup_cons_of_notMem h2, ih]

/-- Morphism of directed simplicial complexes: a vertex map sending `verts` into `verts` whose
order-preserving deduplicated image of any directed simplex is a directed simplex. -/
@[ext] structure DirectedSimplicialComplex.Hom {V W : Type*} [DecidableEq W]
    (K₁ : DirectedSimplicialComplex V) (K₂ : DirectedSimplicialComplex W) where
  /-- Underlying function on ambient vertex types. -/
  toFun : V → W
  /-- Vertices of `K₁` map into vertices of `K₂`. -/
  map_verts' : ∀ ⦃v : V⦄, v ∈ K₁.verts → toFun v ∈ K₂.verts
  /-- Every directed simplex maps (after deduplication of collapsed vertices) to a simplex. -/
  map_simplex' : ∀ ⦃σ : List V⦄, σ ∈ K₁.simplices → (σ.map toFun).dedup ∈ K₂.simplices

/-- Scoped notation `K₁ →d K₂` for morphisms of directed simplicial complexes. -/
scoped[Papers.arxiv_2609_01624] infixr:25 " →d " => DirectedSimplicialComplex.Hom
open scoped Papers.arxiv_2609_01624

namespace DirectedSimplicialComplex.Hom
section
variable {V W U Z : Type*} [DecidableEq W] [DecidableEq U] [DecidableEq Z]
  {K₁ : DirectedSimplicialComplex V} {K₂ : DirectedSimplicialComplex W}
  {K₃ : DirectedSimplicialComplex U} {K₄ : DirectedSimplicialComplex Z}

/-- Coercion of `DirectedSimplicialComplex.Hom` to functions `V → W`. -/
instance instFunLike : FunLike (K₁ →d K₂) V W where
  coe := toFun; coe_injective f g h := by cases f; cases g; simp_all

/-- Identity morphism of a directed simplicial complex `K`. -/
def id [DecidableEq V] (K : DirectedSimplicialComplex V) : K →d K :=
  ⟨_root_.id, fun _ hv ↦ hv, fun σ hσ ↦ by simpa [(K.nodup σ hσ).dedup] using hσ⟩

/-- Underlying function of `DirectedSimplicialComplex.Hom.id`. -/
@[simp] lemma coe_id [DecidableEq V] (K : DirectedSimplicialComplex V) : ⇑(id K) = _root_.id := rfl

/-- Composition of morphisms of directed simplicial complexes. -/
def comp (g : K₂ →d K₃) (f : K₁ →d K₂) : K₁ →d K₃ :=
  ⟨g ∘ f, fun _ hv ↦ g.map_verts' (f.map_verts' hv),
    fun σ hσ ↦ by rw [← dedup_map_dedup]; exact g.map_simplex' (f.map_simplex' hσ)⟩

/-- Underlying function of `DirectedSimplicialComplex.Hom.comp`. -/
@[simp] lemma coe_comp (g : K₂ →d K₃) (f : K₁ →d K₂) : ⇑(g.comp f) = g ∘ f := rfl

/-- Right identity law for `DirectedSimplicialComplex.Hom.comp`. -/
@[simp] theorem comp_id [DecidableEq V] (f : K₁ →d K₂) : f.comp (id K₁) = f := rfl

/-- Left identity law for `DirectedSimplicialComplex.Hom.comp`. -/
@[simp] theorem id_comp (f : K₁ →d K₂) : (id K₂).comp f = f := rfl

/-- Associativity of `DirectedSimplicialComplex.Hom.comp`. -/
@[simp] theorem comp_assoc (h : K₃ →d K₄) (g : K₂ →d K₃) (f : K₁ →d K₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end
end DirectedSimplicialComplex.Hom

/-- Morphism of finite simple undirected hypergraphs when vertices are regarded as `1`-edges:
each hyperedge either collapses to a single vertex in `H₂.verts` or maps onto a hyperedge of
`H₂`. -/
@[ext] structure UndirectedHypergraph.Hom {V W : Type*} [DecidableEq W]
    (H₁ : UndirectedHypergraph V) (H₂ : UndirectedHypergraph W) where
  /-- Underlying function on ambient vertex types. -/
  toFun : V → W
  /-- Vertices of `H₁` map into vertices of `H₂`. -/
  map_verts' : ∀ ⦃v : V⦄, v ∈ H₁.verts → toFun v ∈ H₂.verts
  /-- Non-collapsed hyperedge images (`2 ≤ (e.image toFun).card`) belong to `H₂.edges`. -/
  map_edge' : ∀ ⦃e : Finset V⦄, e ∈ H₁.edges → 2 ≤ (e.image toFun).card →
    e.image toFun ∈ H₂.edges

/-- Scoped notation `H₁ →uh H₂` for morphisms of finite simple undirected hypergraphs. -/
scoped[Papers.arxiv_2609_01624] infixr:25 " →uh " => UndirectedHypergraph.Hom

namespace UndirectedHypergraph.Hom
section
variable {V W U Z : Type*} [DecidableEq W] [DecidableEq U] [DecidableEq Z]
  {H₁ : UndirectedHypergraph V} {H₂ : UndirectedHypergraph W}
  {H₃ : UndirectedHypergraph U} {H₄ : UndirectedHypergraph Z}

/-- Coercion of `UndirectedHypergraph.Hom` to functions `V → W`. -/
instance instFunLike : FunLike (H₁ →uh H₂) V W where
  coe := toFun; coe_injective f g h := by cases f; cases g; simp_all

/-- Identity morphism of an undirected hypergraph `H`. -/
def id [DecidableEq V] (H : UndirectedHypergraph V) : H →uh H :=
  ⟨_root_.id, fun _ hv ↦ hv, fun e he _ ↦ by simpa using he⟩

/-- Underlying function of `UndirectedHypergraph.Hom.id`. -/
@[simp] lemma coe_id [DecidableEq V] (H : UndirectedHypergraph V) : ⇑(id H) = _root_.id := rfl

/-- Composition of morphisms of undirected hypergraphs. -/
def comp (g : H₂ →uh H₃) (f : H₁ →uh H₂) : H₁ →uh H₃ :=
  ⟨g ∘ f, fun _ hv ↦ g.map_verts' (f.map_verts' hv), fun e he hcard ↦ by
    rw [← Finset.image_image] at hcard ⊢
    exact g.map_edge' (f.map_edge' he (hcard.trans Finset.card_image_le)) hcard⟩

/-- Underlying function of `UndirectedHypergraph.Hom.comp`. -/
@[simp] lemma coe_comp (g : H₂ →uh H₃) (f : H₁ →uh H₂) : ⇑(g.comp f) = g ∘ f := rfl

/-- Right identity law for `UndirectedHypergraph.Hom.comp`. -/
@[simp] theorem comp_id [DecidableEq V] (f : H₁ →uh H₂) : f.comp (id H₁) = f := rfl

/-- Left identity law for `UndirectedHypergraph.Hom.comp`. -/
@[simp] theorem id_comp (f : H₁ →uh H₂) : (id H₂).comp f = f := rfl

/-- Associativity of `UndirectedHypergraph.Hom.comp`. -/
@[simp] theorem comp_assoc (h : H₃ →uh H₄) (g : H₂ →uh H₃) (f : H₁ →uh H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end
end UndirectedHypergraph.Hom

/-- Morphism of TO-hypergraphs when vertices are regarded as `1`-edges: each ordered hyperedge
either collapses to a single vertex in `H₂.verts` or deduplicates to an ordered hyperedge of
`H₂`. -/
@[ext] structure TOHypergraph.Hom {V W : Type*} [DecidableEq W]
    (H₁ : TOHypergraph V) (H₂ : TOHypergraph W) where
  /-- Underlying function on ambient vertex types. -/
  toFun : V → W
  /-- Vertices of `H₁` map into vertices of `H₂`. -/
  map_verts' : ∀ ⦃v : V⦄, v ∈ H₁.verts → toFun v ∈ H₂.verts
  /-- Non-collapsed deduplicated hyperedge images belong to `H₂.edges`. -/
  map_edge' : ∀ ⦃e : List V⦄, e ∈ H₁.edges → 2 ≤ (e.map toFun).dedup.length →
    (e.map toFun).dedup ∈ H₂.edges

/-- Scoped notation `H₁ →th H₂` for morphisms of TO-hypergraphs. -/
scoped[Papers.arxiv_2609_01624] infixr:25 " →th " => TOHypergraph.Hom

namespace TOHypergraph.Hom
section
variable {V W U Z : Type*} [DecidableEq W] [DecidableEq U] [DecidableEq Z]
  {H₁ : TOHypergraph V} {H₂ : TOHypergraph W}
  {H₃ : TOHypergraph U} {H₄ : TOHypergraph Z}

/-- Coercion of `TOHypergraph.Hom` to functions `V → W`. -/
instance instFunLike : FunLike (H₁ →th H₂) V W where
  coe := toFun; coe_injective f g h := by cases f; cases g; simp_all

/-- Identity morphism of a TO-hypergraph `H`. -/
def id [DecidableEq V] (H : TOHypergraph V) : H →th H :=
  ⟨_root_.id, fun _ hv ↦ hv, fun e he _ ↦ by simpa [(H.nodup e he).dedup] using he⟩

/-- Underlying function of `TOHypergraph.Hom.id`. -/
@[simp] lemma coe_id [DecidableEq V] (H : TOHypergraph V) : ⇑(id H) = _root_.id := rfl

/-- Composition of morphisms of TO-hypergraphs. -/
def comp (g : H₂ →th H₃) (f : H₁ →th H₂) : H₁ →th H₃ :=
  ⟨g ∘ f, fun _ hv ↦ g.map_verts' (f.map_verts' hv), fun e he hlen ↦ by
    rw [← dedup_map_dedup] at hlen ⊢
    have hle : ((e.map f).dedup.map g).dedup.length ≤ (e.map f).dedup.length :=
      (List.dedup_sublist ((e.map f).dedup.map g)).length_le.trans (by simp)
    exact g.map_edge' (f.map_edge' he (hlen.trans hle)) hlen⟩

/-- Underlying function of `TOHypergraph.Hom.comp`. -/
@[simp] lemma coe_comp (g : H₂ →th H₃) (f : H₁ →th H₂) : ⇑(g.comp f) = g ∘ f := rfl

/-- Right identity law for `TOHypergraph.Hom.comp`. -/
@[simp] theorem comp_id [DecidableEq V] (f : H₁ →th H₂) : f.comp (id H₁) = f := rfl

/-- Left identity law for `TOHypergraph.Hom.comp`. -/
@[simp] theorem id_comp (f : H₁ →th H₂) : (id H₂).comp f = f := rfl

/-- Associativity of `TOHypergraph.Hom.comp`. -/
@[simp] theorem comp_assoc (h : H₃ →th H₄) (g : H₂ →th H₃) (f : H₁ →th H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
end
end TOHypergraph.Hom

/-- Vertex-collapsing digraph homomorphism when vertices are regarded as `1`-edges: every arc
`D₁.Adj u v` either collapses to a single vertex (`toFun u = toFun v`) or maps to an arc
`D₂.Adj (toFun u) (toFun v)`. -/
@[ext] structure DigraphCollapseHom {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) where
  /-- Underlying function on vertex types. -/
  toFun : V → W
  /-- Every directed edge either collapses to a single vertex or maps to a directed edge. -/
  map_adj' : ∀ ⦃u v : V⦄, D₁.Adj u v → toFun u = toFun v ∨ D₂.Adj (toFun u) (toFun v)

namespace DigraphCollapseHom
section
variable {V W U Z : Type*} {D₁ : Digraph V} {D₂ : Digraph W} {D₃ : Digraph U} {D₄ : Digraph Z}

/-- Coercion of `DigraphCollapseHom` to functions `V → W`. -/
instance instFunLike : FunLike (DigraphCollapseHom D₁ D₂) V W where
  coe := toFun; coe_injective f g h := by cases f; cases g; simp_all

/-- Identity vertex-collapsing digraph homomorphism. -/
def id (D : Digraph V) : DigraphCollapseHom D D := ⟨_root_.id, fun _ _ hadj ↦ Or.inr hadj⟩

/-- Underlying function of `DigraphCollapseHom.id`. -/
@[simp] lemma coe_id (D : Digraph V) : ⇑(id D) = _root_.id := rfl

/-- Composition of vertex-collapsing digraph homomorphisms. -/
def comp (g : DigraphCollapseHom D₂ D₃) (f : DigraphCollapseHom D₁ D₂) :
    DigraphCollapseHom D₁ D₃ :=
  ⟨g ∘ f, fun _ _ hadj ↦ (f.map_adj' hadj).elim (fun h ↦ Or.inl (congrArg g h)) (g.map_adj' ·)⟩

/-- Underlying function of `DigraphCollapseHom.comp`. -/
@[simp] lemma coe_comp (g : DigraphCollapseHom D₂ D₃) (f : DigraphCollapseHom D₁ D₂) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Right identity law for `DigraphCollapseHom.comp`. -/
@[simp] theorem comp_id (f : DigraphCollapseHom D₁ D₂) : f.comp (id D₁) = f := rfl

/-- Left identity law for `DigraphCollapseHom.comp`. -/
@[simp] theorem id_comp (f : DigraphCollapseHom D₁ D₂) : (id D₂).comp f = f := rfl

/-- Associativity of `DigraphCollapseHom.comp`. -/
@[simp] theorem comp_assoc (h : DigraphCollapseHom D₃ D₄) (g : DigraphCollapseHom D₂ D₃)
    (f : DigraphCollapseHom D₁ D₂) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Every strict digraph homomorphism `D₁.Hom D₂` induces a `DigraphCollapseHom D₁ D₂`. -/
def ofHom (f : D₁.Hom D₂) : DigraphCollapseHom D₁ D₂ := ⟨f, fun _ _ hadj ↦ Or.inr (f.map_rel hadj)⟩

/-- Underlying function of `DigraphCollapseHom.ofHom`. -/
@[simp] lemma coe_ofHom (f : D₁.Hom D₂) : ⇑(ofHom f) = f := rfl
end
end DigraphCollapseHom

section FunctorialMaps
variable {V W U : Type*}

/-- Functorial action of `SimpleGraph.toDigraph` on strict graph homomorphisms. -/
def toDigraphHom {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) : G₁.toDigraph.Hom G₂.toDigraph where
  toFun := f; map_rel' h := f.map_adj h

/-- Pointwise evaluation of `toDigraphHom`. -/
@[simp, grind =] lemma toDigraphHom_apply {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ →g G₂) (v : V) : toDigraphHom f v = f v := rfl

/-- Identity law for `toDigraphHom`. -/
@[simp] theorem toDigraphHom_id (G : SimpleGraph V) :
    toDigraphHom (SimpleGraph.Hom.id : G →g G) = @RelHom.id _ G.toDigraph.Adj := rfl

/-- Composition law for `toDigraphHom`. -/
@[simp] theorem toDigraphHom_comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {G₃ : SimpleGraph U} (g : G₂ →g G₃) (f : G₁ →g G₂) :
    toDigraphHom (g.comp f) = (toDigraphHom g).comp (toDigraphHom f) := rfl

/-- Functorial action of `SimpleGraph.toDigraph` on vertex-collapsing graph maps. -/
def toDigraphCollapseHom {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : V → W)
    (hf : ∀ ⦃u v : V⦄, G₁.Adj u v → f u = f v ∨ G₂.Adj (f u) (f v)) :
    DigraphCollapseHom G₁.toDigraph G₂.toDigraph := ⟨f, hf⟩

/-- Underlying function of `toDigraphCollapseHom`. -/
@[simp] lemma coe_toDigraphCollapseHom {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : V → W)
    (hf : ∀ ⦃u v : V⦄, G₁.Adj u v → f u = f v ∨ G₂.Adj (f u) (f v)) :
    ⇑(toDigraphCollapseHom f hf) = f := rfl

/-- Functorial action of `directedFlagComplex` on vertex-collapsing digraph homomorphisms. -/
def directedFlagComplexCollapseMap [DecidableEq W] {D₁ : Digraph V} {D₂ : Digraph W}
    (f : DigraphCollapseHom D₁ D₂) {verts₁ : Finset V} {verts₂ : Finset W}
    (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    directedFlagComplex verts₁ D₁ →d directedFlagComplex verts₂ D₂ where
  toFun := f; map_verts' _ hv := hf _ hv
  map_simplex' σ hσ := by
    rw [mem_directedFlagComplex_iff_pairwise] at hσ ⊢
    rcases hσ with ⟨_, hlen, hverts, hpair⟩
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_length_pos hlen
    have hnod_d : (σ.map f).dedup.Nodup := List.nodup_dedup _
    have hpair_or : (σ.map f).dedup.Pairwise (fun x y ↦ x = y ∨ D₂.Adj x y) :=
      (List.pairwise_map.mpr (hpair.imp fun hadj ↦ f.map_adj' hadj)).sublist
        (List.dedup_sublist _)
    refine ⟨hnod_d, List.length_pos_of_ne_nil
      (List.ne_nil_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem hv₀))),
      fun w hw ↦ ?_, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
    · rcases List.mem_map.mp (List.mem_dedup.mp hw) with ⟨v, hv, rfl⟩; exact hf v (hverts v hv)
    · rcases List.pairwise_iff_getElem.mp hpair_or i j hi hj hij with heq | hadj₂
      · exact False.elim (hij.ne (hnod_d.getElem_inj_iff.mp heq))
      · exact hadj₂

/-- Pointwise evaluation of `directedFlagComplexCollapseMap`. -/
@[simp, grind =] lemma directedFlagComplexCollapseMap_apply [DecidableEq W] {D₁ : Digraph V}
    {D₂ : Digraph W} (f : DigraphCollapseHom D₁ D₂) {verts₁ : Finset V} {verts₂ : Finset W}
    (hf : ∀ v ∈ verts₁, f v ∈ verts₂) (v : V) :
    directedFlagComplexCollapseMap f hf v = f v := rfl

/-- Identity law for `directedFlagComplexCollapseMap`. -/
@[simp] theorem directedFlagComplexCollapseMap_id [DecidableEq V] (verts : Finset V)
    (D : Digraph V) : directedFlagComplexCollapseMap (DigraphCollapseHom.id D) (fun _ h ↦ h) =
      DirectedSimplicialComplex.Hom.id (directedFlagComplex verts D) := rfl

/-- Composition law for `directedFlagComplexCollapseMap`. -/
@[simp] theorem directedFlagComplexCollapseMap_comp [DecidableEq W] [DecidableEq U]
    {D₁ : Digraph V} {D₂ : Digraph W} {D₃ : Digraph U}
    (g : DigraphCollapseHom D₂ D₃) (f : DigraphCollapseHom D₁ D₂)
    {verts₁ : Finset V} {verts₂ : Finset W} {verts₃ : Finset U}
    (hg : ∀ v ∈ verts₂, g v ∈ verts₃) (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    directedFlagComplexCollapseMap (g.comp f) (fun v hv ↦ hg _ (hf v hv)) =
      (directedFlagComplexCollapseMap g hg).comp (directedFlagComplexCollapseMap f hf) := rfl

/-- Functorial action of `directedFlagComplex` on strict digraph homomorphisms `D₁.Hom D₂`. -/
def directedFlagComplexMap [DecidableEq W] {D₁ : Digraph V} {D₂ : Digraph W} (f : D₁.Hom D₂)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    directedFlagComplex verts₁ D₁ →d directedFlagComplex verts₂ D₂ :=
  directedFlagComplexCollapseMap (DigraphCollapseHom.ofHom f) hf

/-- Pointwise evaluation of `directedFlagComplexMap`. -/
@[simp, grind =] lemma directedFlagComplexMap_apply [DecidableEq W] {D₁ : Digraph V}
    {D₂ : Digraph W} (f : D₁.Hom D₂) {verts₁ : Finset V} {verts₂ : Finset W}
    (hf : ∀ v ∈ verts₁, f v ∈ verts₂) (v : V) : directedFlagComplexMap f hf v = f v := rfl

/-- Identity law for `directedFlagComplexMap`. -/
@[simp] theorem directedFlagComplexMap_id [DecidableEq V] (verts : Finset V) (D : Digraph V) :
    directedFlagComplexMap (@RelHom.id _ D.Adj) (fun _ h ↦ h) =
      DirectedSimplicialComplex.Hom.id (directedFlagComplex verts D) := rfl

/-- Composition law for `directedFlagComplexMap`. -/
@[simp] theorem directedFlagComplexMap_comp [DecidableEq W] [DecidableEq U]
    {D₁ : Digraph V} {D₂ : Digraph W} {D₃ : Digraph U} (g : D₂.Hom D₃) (f : D₁.Hom D₂)
    {verts₁ : Finset V} {verts₂ : Finset W} {verts₃ : Finset U}
    (hg : ∀ v ∈ verts₂, g v ∈ verts₃) (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    directedFlagComplexMap (g.comp f) (fun v hv ↦ hg _ (hf v hv)) =
      (directedFlagComplexMap g hg).comp (directedFlagComplexMap f hf) := rfl

/-- Functorial action of `symmSimplicialComplex` on simplicial maps. -/
def symmSimplicialComplexMap [DecidableEq W]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    symmSimplicialComplex verts₁ K₁ →d symmSimplicialComplex verts₂ K₂ where
  toFun := f; map_verts' _ hv := hf _ hv
  map_simplex' σ hσ := by
    classical
    rw [mem_symmSimplicialComplex_iff] at hσ ⊢; rcases hσ with ⟨_, hlen, hverts, hK⟩
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_length_pos hlen
    refine ⟨List.nodup_dedup _, List.length_pos_of_ne_nil
      (List.ne_nil_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem hv₀))), fun w hw ↦ ?_, ?_⟩
    · rcases List.mem_map.mp (List.mem_dedup.mp hw) with ⟨v, hv, rfl⟩; exact hf v (hverts v hv)
    · have htf : (σ.map f).dedup.toFinset = σ.toFinset.image f := by ext x; simp
      rw [htf]; exact f.map_face hK

/-- Underlying function of `symmSimplicialComplexMap`. -/
@[simp] lemma coe_symmSimplicialComplexMap [DecidableEq W]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    ⇑(symmSimplicialComplexMap f hf) = f := rfl

/-- Identity law for `symmSimplicialComplexMap`. -/
@[simp] theorem symmSimplicialComplexMap_id [DecidableEq V] (verts : Finset V)
    (K : AbstractSimplicialComplex V) :
    symmSimplicialComplexMap (PreAbstractSimplicialComplex.SimplicialMap.id
      K.toPreAbstractSimplicialComplex)
      (fun _ h ↦ by rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]; exact h) =
      DirectedSimplicialComplex.Hom.id (symmSimplicialComplex verts K) :=
  DFunLike.ext _ _ fun _ ↦ by simp [PreAbstractSimplicialComplex.SimplicialMap.id_apply]

/-- Composition law for `symmSimplicialComplexMap`. -/
theorem symmSimplicialComplexMap_comp [DecidableEq W] [DecidableEq U]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    {K₃ : AbstractSimplicialComplex U}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K₂.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} {verts₃ : Finset U}
    (hg : ∀ v ∈ verts₂, g v ∈ verts₃) (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    symmSimplicialComplexMap (g.comp f) (fun v hv ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]; exact hg _ (hf v hv)) =
      (symmSimplicialComplexMap g hg).comp (symmSimplicialComplexMap f hf) :=
  DFunLike.ext _ _ fun _ ↦ by simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]

/-- Functorial action of `undirectedOfSimplicialComplex` on simplicial maps. -/
def undirectedHypergraphMap [DecidableEq W]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    undirectedOfSimplicialComplex verts₁ K₁ →uh undirectedOfSimplicialComplex verts₂ K₂ where
  toFun := f; map_verts' _ hv := hf _ hv
  map_edge' e he hcard := by
    rw [mem_undirectedOfSimplicialComplex_edges] at he ⊢
    refine ⟨fun w hw ↦ ?_, f.map_face he.2.1, hcard⟩
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact hf v (he.1 hv)

/-- Underlying function of `undirectedHypergraphMap`. -/
@[simp] lemma coe_undirectedHypergraphMap [DecidableEq W]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    ⇑(undirectedHypergraphMap f hf) = f := rfl

/-- Identity law for `undirectedHypergraphMap`. -/
@[simp] theorem undirectedHypergraphMap_id [DecidableEq V] (verts : Finset V)
    (K : AbstractSimplicialComplex V) :
    undirectedHypergraphMap (PreAbstractSimplicialComplex.SimplicialMap.id
      K.toPreAbstractSimplicialComplex)
      (fun _ h ↦ by rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]; exact h) =
      UndirectedHypergraph.Hom.id (undirectedOfSimplicialComplex verts K) :=
  DFunLike.ext _ _ fun _ ↦ by simp [PreAbstractSimplicialComplex.SimplicialMap.id_apply]

/-- Composition law for `undirectedHypergraphMap`. -/
theorem undirectedHypergraphMap_comp [DecidableEq W] [DecidableEq U]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    {K₃ : AbstractSimplicialComplex U}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K₂.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} {verts₃ : Finset U}
    (hg : ∀ v ∈ verts₂, g v ∈ verts₃) (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    undirectedHypergraphMap (g.comp f) (fun v hv ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]; exact hg _ (hf v hv)) =
      (undirectedHypergraphMap g hg).comp (undirectedHypergraphMap f hf) :=
  DFunLike.ext _ _ fun _ ↦ by simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]

/-- Functorial action of `TOHypergraph.ofDigraph` on vertex-collapsing digraph homomorphisms. -/
def DigraphCollapseHom.toTOHypergraphMap [DecidableEq W]
    {D₁ : Digraph V} {D₂ : Digraph W} (f : DigraphCollapseHom D₁ D₂)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    TOHypergraph.ofDigraph verts₁ D₁ →th TOHypergraph.ofDigraph verts₂ D₂ where
  toFun := f; map_verts' _ hv := hf _ hv
  map_edge' e he hlen := by
    rcases TOHypergraph.mem_ofDigraph_edges.mp he with ⟨u, hu, v, hv, _, hadj, rfl⟩
    by_cases heq : f u = f v
    · simp [heq] at hlen
    · rcases f.map_adj' hadj with hcoll | hadj₂
      · exact False.elim (heq hcoll)
      · have hdedup : ([f u, f v] : List W).dedup = [f u, f v] := by simp [heq]
        simp only [List.map_cons, List.map_nil, hdedup]
        exact TOHypergraph.mem_ofDigraph_edges.mpr ⟨f u, hf u hu, f v, hf v hv, heq, hadj₂, rfl⟩

/-- Identity law for `DigraphCollapseHom.toTOHypergraphMap`. -/
@[simp] theorem DigraphCollapseHom.toTOHypergraphMap_id [DecidableEq V]
    (verts : Finset V) (D : Digraph V) :
    (DigraphCollapseHom.id D).toTOHypergraphMap (verts₁ := verts) (verts₂ := verts)
      (fun _ h ↦ h) = TOHypergraph.Hom.id (TOHypergraph.ofDigraph verts D) := rfl

/-- Composition law for `DigraphCollapseHom.toTOHypergraphMap`. -/
@[simp] theorem DigraphCollapseHom.toTOHypergraphMap_comp [DecidableEq W] [DecidableEq U]
    {D₁ : Digraph V} {D₂ : Digraph W} {D₃ : Digraph U}
    (g : DigraphCollapseHom D₂ D₃) (f : DigraphCollapseHom D₁ D₂)
    {verts₁ : Finset V} {verts₂ : Finset W} {verts₃ : Finset U}
    (hg : ∀ v ∈ verts₂, g v ∈ verts₃) (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    (g.comp f).toTOHypergraphMap (fun v hv ↦ hg _ (hf v hv)) =
      (g.toTOHypergraphMap hg).comp (f.toTOHypergraphMap hf) := rfl

/-- Functorial action of `symmUndirectedHypergraph` on `UndirectedHypergraph.Hom`. -/
def UndirectedHypergraph.Hom.symmMap [DecidableEq V] [DecidableEq W]
    {H₁ : UndirectedHypergraph V} {H₂ : UndirectedHypergraph W} (f : H₁ →uh H₂) :
    symmUndirectedHypergraph H₁ →th symmUndirectedHypergraph H₂ where
  toFun := f; map_verts' _ hv := f.map_verts' hv
  map_edge' e he hlen := by
    rw [mem_symmUndirectedHypergraph_edges] at he ⊢; refine ⟨List.nodup_dedup _, ?_⟩
    have htf : (e.map f).dedup.toFinset = e.toFinset.image f := by ext x; simp
    rw [htf]; refine f.map_edge' he.2 ?_; change 2 ≤ (e.toFinset.image f).card
    rw [← htf, List.toFinset_card_of_nodup (List.nodup_dedup _)]; exact hlen

/-- Identity law for `UndirectedHypergraph.Hom.symmMap`. -/
@[simp] theorem UndirectedHypergraph.Hom.symmMap_id [DecidableEq V] (H : UndirectedHypergraph V) :
    (UndirectedHypergraph.Hom.id H).symmMap = TOHypergraph.Hom.id (symmUndirectedHypergraph H) :=
  rfl

/-- Composition law for `UndirectedHypergraph.Hom.symmMap`. -/
@[simp] theorem UndirectedHypergraph.Hom.symmMap_comp [DecidableEq V] [DecidableEq W]
    [DecidableEq U] {H₁ : UndirectedHypergraph V} {H₂ : UndirectedHypergraph W}
    {H₃ : UndirectedHypergraph U} (g : H₂ →uh H₃) (f : H₁ →uh H₂) :
    (g.comp f).symmMap = g.symmMap.comp f.symmMap := rfl

/-- Functorial action of `DirectedSimplicialComplex.toTOHypergraph` on morphisms. -/
def DirectedSimplicialComplex.Hom.toTOHypergraphMap [DecidableEq W]
    {K₁ : DirectedSimplicialComplex V} {K₂ : DirectedSimplicialComplex W} (f : K₁ →d K₂) :
    K₁.toTOHypergraph →th K₂.toTOHypergraph where
  toFun := f; map_verts' _ hv := f.map_verts' hv
  map_edge' e he hlen := by
    rw [DirectedSimplicialComplex.mem_toTOHypergraph_edges] at he ⊢
    exact ⟨f.map_simplex' he.1, hlen⟩

/-- Identity law for `DirectedSimplicialComplex.Hom.toTOHypergraphMap`. -/
@[simp] theorem DirectedSimplicialComplex.Hom.toTOHypergraphMap_id [DecidableEq V]
    (K : DirectedSimplicialComplex V) : (DirectedSimplicialComplex.Hom.id K).toTOHypergraphMap =
      TOHypergraph.Hom.id K.toTOHypergraph := rfl

/-- Composition law for `DirectedSimplicialComplex.Hom.toTOHypergraphMap`. -/
@[simp] theorem DirectedSimplicialComplex.Hom.toTOHypergraphMap_comp [DecidableEq W] [DecidableEq U]
    {K₁ : DirectedSimplicialComplex V} {K₂ : DirectedSimplicialComplex W}
    {K₃ : DirectedSimplicialComplex U} (g : K₂ →d K₃) (f : K₁ →d K₂) :
    (g.comp f).toTOHypergraphMap = g.toTOHypergraphMap.comp f.toTOHypergraphMap := rfl

private lemma dSimpHom_heq [DecidableEq W]
    {K₁ K₁' : DirectedSimplicialComplex V} {K₂ K₂' : DirectedSimplicialComplex W}
    (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (φ : K₁ →d K₂) (ψ : K₁' →d K₂') (hfun : ⇑φ = ⇑ψ) :
    φ ≍ ψ := by subst h₁ h₂; exact heq_of_eq (DFunLike.ext' hfun)

private lemma toHypergraphHom_heq [DecidableEq W]
    {H₁ H₁' : TOHypergraph V} {H₂ H₂' : TOHypergraph W}
    (h₁ : H₁ = H₁') (h₂ : H₂ = H₂') (φ : H₁ →th H₂) (ψ : H₁' →th H₂') (hfun : ⇑φ = ⇑ψ) :
    φ ≍ ψ := by subst h₁ h₂; exact heq_of_eq (DFunLike.ext' hfun)

/-- Morphism-level naturality of the left square (`dFlag ∘ Symm = Symm ∘ Flag`) for
vertex-collapsing graph homomorphisms. -/
theorem naturality_dFlag_symm_collapse [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : V → W)
    (hf_adj : ∀ ⦃u v : V⦄, G₁.Adj u v → f u = f v ∨ G₂.Adj (f u) (f v))
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    directedFlagComplexCollapseMap (toDigraphCollapseHom f hf_adj) hf ≍
      symmSimplicialComplexMap (verts₁ := verts₁) (verts₂ := verts₂)
        (SimpleGraph.cliqueComplexMap f hf_adj)
        (fun v hv ↦ by rw [SimpleGraph.cliqueComplexMap_apply]; exact hf v hv) :=
  dSimpHom_heq (directedFlagComplex_toDigraph verts₁ G₁) (directedFlagComplex_toDigraph verts₂ G₂)
    _ _ (by ext v; simp [SimpleGraph.cliqueComplexMap_apply]; rfl)

/-- Morphism-level naturality of the left square (`dFlag ∘ Symm = Symm ∘ Flag`) on strict graph
homomorphisms `f : G₁ →g G₂`. -/
theorem naturality_dFlag_symm [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ →g G₂)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    directedFlagComplexMap (toDigraphHom f) hf ≍
      symmSimplicialComplexMap (verts₁ := verts₁) (verts₂ := verts₂) f.cliqueComplexMap
        (fun v hv ↦ by rw [SimpleGraph.Hom.cliqueComplexMap_apply]; exact hf v hv) :=
  dSimpHom_heq (directedFlagComplex_toDigraph verts₁ G₁) (directedFlagComplex_toDigraph verts₂ G₂)
    _ _ (by ext v; simp [SimpleGraph.Hom.cliqueComplexMap_apply]; rfl)

/-- Morphism-level naturality of the right square (`toTOHypergraph ∘ Symm = Symm ∘ toHypergraph`)
on simplicial maps. -/
theorem naturality_symm_toTOHypergraph [DecidableEq V] [DecidableEq W]
    {K₁ : AbstractSimplicialComplex V} {K₂ : AbstractSimplicialComplex W}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    {verts₁ : Finset V} {verts₂ : Finset W} (hf : ∀ v ∈ verts₁, f v ∈ verts₂) :
    (symmSimplicialComplexMap f hf).toTOHypergraphMap ≍
      (undirectedHypergraphMap f hf).symmMap :=
  toHypergraphHom_heq (toTOHypergraph_symmSimplicialComplex verts₁ K₁)
    (toTOHypergraph_symmSimplicialComplex verts₂ K₂) _ _ rfl

/-- Vertex filtration commutation for `symmSimplicialComplex`. -/
theorem symmSimplicialComplex_restrict (verts W : Finset V) (K : AbstractSimplicialComplex V) :
    (symmSimplicialComplex verts K).restrict W =
      symmSimplicialComplex (by classical exact verts.filter (· ∈ W)) K := by
  classical
  ext1; · rfl
  ext σ; rw [DirectedSimplicialComplex.mem_restrict_simplices, mem_symmSimplicialComplex_iff,
    mem_symmSimplicialComplex_iff]; simp only [Finset.mem_filter, forall_and]; tauto

/-- Vertex filtration commutation for `DirectedSimplicialComplex.toTOHypergraph`. -/
theorem toTOHypergraph_restrict [DecidableEq V] (K : DirectedSimplicialComplex V) (W : Finset V) :
    (K.restrict W).toTOHypergraph = K.toTOHypergraph.strictSubhypergraph W := by
  ext1
  · ext v; simp only [DirectedSimplicialComplex.toTOHypergraph_verts,
      DirectedSimplicialComplex.mem_restrict_verts, TOHypergraph.strictSubhypergraph_verts,
      Finset.mem_inter]
  · rw [Multiset.Nodup.ext (DirectedSimplicialComplex.isSimple_toTOHypergraph _)
      ((DirectedSimplicialComplex.isSimple_toTOHypergraph K).strictSubhypergraph W)]
    intro e; simp only [DirectedSimplicialComplex.mem_toTOHypergraph_edges,
      DirectedSimplicialComplex.mem_restrict_simplices, TOHypergraph.mem_strictSubhypergraph_edges]
    tauto

/-- Vertex filtration commutation for `symmUndirectedHypergraph`. -/
theorem symmUndirectedHypergraph_induce [DecidableEq V]
    (H : UndirectedHypergraph V) (W : Finset V) :
    symmUndirectedHypergraph (H.induce W) = (symmUndirectedHypergraph H).strictSubhypergraph W := by
  ext1
  · ext v; simp only [symmUndirectedHypergraph_verts, UndirectedHypergraph.mem_induce_verts,
      TOHypergraph.strictSubhypergraph_verts, Finset.mem_inter]
  · rw [Multiset.Nodup.ext (isSimple_symmUndirectedHypergraph _)
      ((isSimple_symmUndirectedHypergraph H).strictSubhypergraph W)]
    intro e; simp only [mem_symmUndirectedHypergraph_edges, UndirectedHypergraph.mem_induce_edges,
      TOHypergraph.mem_strictSubhypergraph_edges, Finset.subset_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun v hv ↦ h3 (List.mem_toFinset.mpr hv)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun v hv ↦ h3 v (List.mem_toFinset.mp hv)⟩⟩

end FunctorialMaps
end FunctorialityAndFiltrations

/-! ### Section 4: Maximal-simplex reduced hypergraphs, non-functoriality, and worked example -/

namespace UndirectedHypergraph

/-- An undirected hypergraph `H` is *reduced* (a clutter / Sperner hypergraph) if no hyperedge is
properly contained in another hyperedge of `H`. -/
def IsReduced {V : Type*} (H : UndirectedHypergraph V) : Prop :=
  ∀ ⦃e₁ e₂ : Finset V⦄, e₁ ∈ H.edges → e₂ ∈ H.edges → e₁ ⊆ e₂ → e₁ = e₂

/-- Definitional unfolding of `UndirectedHypergraph.IsReduced`. -/
lemma isReduced_def {V : Type*} (H : UndirectedHypergraph V) :
    H.IsReduced = (∀ ⦃e₁ e₂ : Finset V⦄, e₁ ∈ H.edges → e₂ ∈ H.edges → e₁ ⊆ e₂ → e₁ = e₂) := rfl

end UndirectedHypergraph

section MaximalSimplicesAndWorkedExample

/-- The undirected hypergraph of maximal simplices of size at least `2` of an
`AbstractSimplicialComplex V` supported on `verts`. -/
noncomputable def maximalFacesHypergraph {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) : UndirectedHypergraph V := by
  classical
  exact ⟨verts,
    verts.powerset.filter fun σ ↦
      σ ∈ K ∧ 2 ≤ σ.card ∧ ∀ τ ∈ K, τ ⊆ verts → σ ⊆ τ → σ = τ,
    fun _ hσ ↦ (Finset.mem_filter.mp hσ).2.2.1,
    fun _ hσ ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hσ).1⟩

/-- Vertex set of `maximalFacesHypergraph verts K`. -/
@[simp, grind =] lemma maximalFacesHypergraph_verts {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) : (maximalFacesHypergraph verts K).verts = verts := by
  classical rfl

/-- Membership in `(maximalFacesHypergraph verts K).edges`. -/
@[simp, grind =] lemma mem_maximalFacesHypergraph_edges {V : Type*} {verts σ : Finset V}
    {K : AbstractSimplicialComplex V} :
    σ ∈ (maximalFacesHypergraph verts K).edges ↔
      σ ⊆ verts ∧ σ ∈ K ∧ 2 ≤ σ.card ∧ ∀ τ ∈ K, τ ⊆ verts → σ ⊆ τ → σ = τ := by
  classical
  change σ ∈ verts.powerset.filter (fun σ ↦
    σ ∈ K ∧ 2 ≤ σ.card ∧ ∀ τ ∈ K, τ ⊆ verts → σ ⊆ τ → σ = τ) ↔ _
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- `maximalFacesHypergraph verts K` is always a reduced undirected hypergraph. -/
theorem isReduced_maximalFacesHypergraph {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) : (maximalFacesHypergraph verts K).IsReduced := by
  intro e₁ e₂ he₁ he₂ hsub
  rw [mem_maximalFacesHypergraph_edges] at he₁ he₂
  exact he₁.2.2.2 e₂ he₂.2.1 he₂.1 hsub

/-- `maximalFacesHypergraph verts K` is always a subhypergraph of
`undirectedOfSimplicialComplex verts K`. -/
theorem maximalFacesHypergraph_le_undirectedOfSimplicialComplex {V : Type*} (verts : Finset V)
    (K : AbstractSimplicialComplex V) :
    maximalFacesHypergraph verts K ≤ undirectedOfSimplicialComplex verts K := by
  refine ⟨Finset.Subset.rfl, fun σ hσ ↦ ?_⟩
  rw [mem_maximalFacesHypergraph_edges] at hσ
  exact mem_undirectedOfSimplicialComplex_edges.mpr ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩

/-- Concrete witness on `Fin 3` showing that `maximalFacesHypergraph` need not be hereditary: for
the clique complex of `⊤` on `Fin 3`, `{0, 1, 2}` is the unique hyperedge, so `{0, 1}` is
omitted. -/
theorem exists_not_isHereditary_maximalFacesHypergraph :
    ∃ K : AbstractSimplicialComplex (Fin 3),
      ¬ (maximalFacesHypergraph Finset.univ K).IsHereditary := by
  let K : AbstractSimplicialComplex (Fin 3) := (⊤ : SimpleGraph (Fin 3)).cliqueComplex
  have htop : ({0, 1, 2} : Finset (Fin 3)) ∈ K :=
    SimpleGraph.mem_cliqueComplex_iff.mpr ⟨by decide, fun _ _ _ _ hxy ↦ hxy⟩
  refine ⟨K, fun hhered ↦ ?_⟩
  have h012 : ({0, 1, 2} : Finset (Fin 3)) ∈ (maximalFacesHypergraph Finset.univ K).edges := by
    rw [mem_maximalFacesHypergraph_edges]
    refine ⟨Finset.subset_univ _, htop, by decide, fun τ _ _ hsub ↦ Finset.Subset.antisymm hsub ?_⟩
    intro x _; fin_cases x <;> decide
  have h01 := hhered h012 (e₁ := {0, 1}) (by decide) (by decide)
  rw [mem_maximalFacesHypergraph_edges] at h01
  have heq := h01.2.2.2 {0, 1, 2} htop (Finset.subset_univ _) (by decide)
  have hmem : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := heq.symm ▸ (by decide)
  revert hmem; decide

/-- Non-functoriality of `maximalFacesHypergraph`: a subcomplex inclusion `L ≤ K` on `Fin 3` need
not induce `maximalFacesHypergraph Finset.univ L ≤ maximalFacesHypergraph Finset.univ K`. -/
theorem not_functorial_maximalFacesHypergraph :
    ∃ L K : AbstractSimplicialComplex (Fin 3),
      L ≤ K ∧ ¬ (maximalFacesHypergraph Finset.univ L ≤ maximalFacesHypergraph Finset.univ K) := by
  let G_L : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let K : AbstractSimplicialComplex (Fin 3) := (⊤ : SimpleGraph (Fin 3)).cliqueComplex
  refine ⟨G_L.cliqueComplex, K, SimpleGraph.cliqueComplex_mono le_top, fun hle ↦ ?_⟩
  have hL : ({0, 1} : Finset (Fin 3)) ∈
      (maximalFacesHypergraph Finset.univ G_L.cliqueComplex).edges := by
    rw [mem_maximalFacesHypergraph_edges, SimpleGraph.mem_cliqueComplex_iff]
    refine ⟨Finset.subset_univ _, ⟨by decide, fun x hx y hy hxy ↦ ?_⟩, by decide,
      fun τ hτ _ hsub ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hxy rfl)
    · rw [SimpleGraph.mem_cliqueComplex_iff] at hτ
      refine Finset.Subset.antisymm hsub fun x hx ↦ ?_
      fin_cases x
      · exact by decide
      · exact by decide
      · exfalso
        have hadj : G_L.Adj 0 2 := hτ.2 (hsub (by decide)) hx (by decide)
        rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
  have hK := (mem_maximalFacesHypergraph_edges.mp (hle.2 hL)).2.2.2
  have htop : ({0, 1, 2} : Finset (Fin 3)) ∈ K :=
    SimpleGraph.mem_cliqueComplex_iff.mpr ⟨by decide, fun _ _ _ _ hxy ↦ hxy⟩
  have heq := hK {0, 1, 2} htop (Finset.subset_univ _) (by decide)
  have hmem : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := heq.symm ▸ (by decide)
  revert hmem; decide

/-- The TO-hypergraph of maximal simplices of size at least `2` in a directed simplicial
complex `K`. -/
noncomputable def maximalSimplicesTOHypergraph {V : Type*} (K : DirectedSimplicialComplex V) :
    TOHypergraph V := by
  classical
  exact ⟨K.verts,
    (K.simplices.filter fun σ ↦ 2 ≤ σ.length ∧ ∀ τ ∈ K.simplices, σ.Sublist τ → σ = τ).val,
    fun σ hσ ↦ K.nodup σ (Finset.mem_filter.mp (Finset.mem_val.mp hσ)).1,
    fun σ hσ ↦ (Finset.mem_filter.mp (Finset.mem_val.mp hσ)).2.1,
    fun σ hσ v hv ↦ K.subset_verts σ (Finset.mem_filter.mp (Finset.mem_val.mp hσ)).1 v hv⟩

/-- Vertex set of `maximalSimplicesTOHypergraph K`. -/
@[simp, grind =] lemma maximalSimplicesTOHypergraph_verts {V : Type*}
    (K : DirectedSimplicialComplex V) : (maximalSimplicesTOHypergraph K).verts = K.verts := by
  classical rfl

/-- Membership in `(maximalSimplicesTOHypergraph K).edges`. -/
@[simp, grind =] lemma mem_maximalSimplicesTOHypergraph_edges {V : Type*}
    {K : DirectedSimplicialComplex V} {e : List V} :
    e ∈ (maximalSimplicesTOHypergraph K).edges ↔
      e ∈ K.simplices ∧ 2 ≤ e.length ∧ ∀ τ ∈ K.simplices, e.Sublist τ → e = τ := by
  classical
  change e ∈ (K.simplices.filter fun σ ↦
    2 ≤ σ.length ∧ ∀ τ ∈ K.simplices, σ.Sublist τ → σ = τ).val ↔ _
  rw [Finset.mem_val, Finset.mem_filter]

/-- `maximalSimplicesTOHypergraph K` is always a reduced TO-hypergraph. -/
theorem isReduced_maximalSimplicesTOHypergraph {V : Type*} (K : DirectedSimplicialComplex V) :
    (maximalSimplicesTOHypergraph K).IsReduced := by
  classical
  refine ⟨Finset.nodup _, fun e₁ e₂ he₁ he₂ hsub ↦ ?_⟩
  rw [mem_maximalSimplicesTOHypergraph_edges] at he₁ he₂; exact he₁.2.2 e₂ he₂.1 hsub

/-- Symmetrizing the undirected maximal-faces hypergraph of `K` coincides with taking the directed
maximal-simplices TO-hypergraph of `symmSimplicialComplex verts K`. -/
theorem symmUndirectedHypergraph_maximalFacesHypergraph {V : Type*} [DecidableEq V]
    (verts : Finset V) (K : AbstractSimplicialComplex V) :
    symmUndirectedHypergraph (maximalFacesHypergraph verts K) =
      maximalSimplicesTOHypergraph (symmSimplicialComplex verts K) := by
  ext1; · simp
  rw [Multiset.Nodup.ext (isSimple_symmUndirectedHypergraph _)
    (isReduced_maximalSimplicesTOHypergraph _).isSimple]
  intro e; rw [mem_symmUndirectedHypergraph_edges, mem_maximalFacesHypergraph_edges,
    mem_maximalSimplicesTOHypergraph_edges, mem_symmSimplicialComplex_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hnod, hsub, heK, hcard, hmax⟩
    have hlen : 2 ≤ e.length := by rwa [← List.toFinset_card_of_nodup hnod]
    refine ⟨⟨hnod, by omega, fun v hv ↦ hsub (List.mem_toFinset.mpr hv), heK⟩, hlen,
      fun τ hτ hsub_list ↦ ?_⟩
    rw [mem_symmSimplicialComplex_iff] at hτ
    have htf_eq : e.toFinset = τ.toFinset :=
      hmax τ.toFinset hτ.2.2.2 (fun v hv ↦ hτ.2.2.1 v (List.mem_toFinset.mp hv))
        (fun v hv ↦ List.mem_toFinset.mpr (hsub_list.mem (List.mem_toFinset.mp hv)))
    exact hsub_list.eq_of_length (by
      rw [← List.toFinset_card_of_nodup hnod, htf_eq, List.toFinset_card_of_nodup hτ.1])
  · rintro ⟨⟨hnod, _, hverts, heK⟩, hlen, hmax⟩
    refine ⟨hnod, fun v hv ↦ hverts v (List.mem_toFinset.mp hv), heK,
      by rwa [List.toFinset_card_of_nodup hnod], fun τ₀ hτ₀ hτ₀_verts hsub_set ↦ ?_⟩
    by_contra hne
    obtain ⟨x, hxτ, hxe⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub_set hne)
    have hx_not_mem : x ∉ e := fun hx ↦ hxe (List.mem_toFinset.mpr hx)
    have hxe_mem : (x :: e) ∈ (symmSimplicialComplex verts K).simplices := by
      rw [mem_symmSimplicialComplex_iff]
      have hsub_ins : (x :: e).toFinset ⊆ τ₀ := fun y hy ↦ by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hy'
        · exact hxτ
        · exact hsub_set (List.mem_toFinset.mpr hy')
      refine ⟨List.nodup_cons.mpr ⟨hx_not_mem, hnod⟩, by simp, fun y hy ↦ ?_,
        (K.isRelLowerSet_faces hτ₀).2 hsub_ins ⟨x, by simp⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy'; exacts [hτ₀_verts hxτ, hverts y hy']
    have hlen_bad := congrArg List.length (hmax (x :: e) hxe_mem (List.sublist_cons_self x e))
    simp at hlen_bad

/-- Concrete witness on `Fin 3` showing that `maximalSimplicesTOHypergraph` need not be
hereditary. -/
theorem exists_not_isHereditary_maximalSimplicesTOHypergraph :
    ∃ K : DirectedSimplicialComplex (Fin 3),
      ¬ (maximalSimplicesTOHypergraph K).IsHereditary := by
  let K : DirectedSimplicialComplex (Fin 3) :=
    directedFlagComplex Finset.univ ⟨fun u v ↦ u < v⟩
  have h012_mem : ([0, 1, 2] : List (Fin 3)) ∈ K.simplices :=
    mem_directedFlagComplex_iff_pairwise.mpr ⟨by decide, by decide, fun _ _ ↦ Finset.mem_univ _,
      List.Pairwise.cons (by decide)
        (List.Pairwise.cons (by decide) (List.Pairwise.cons (by decide) List.Pairwise.nil))⟩
  refine ⟨K, fun hhered ↦ ?_⟩
  have h012 : ([0, 1, 2] : List (Fin 3)) ∈ (maximalSimplicesTOHypergraph K).edges := by
    rw [mem_maximalSimplicesTOHypergraph_edges]
    refine ⟨h012_mem, by decide, fun τ hτ hsub ↦ ?_⟩
    rw [mem_directedFlagComplex_iff_pairwise] at hτ
    have hle : τ.length ≤ 3 := by
      have hcard := Finset.card_le_card (Finset.subset_univ τ.toFinset)
      rwa [List.toFinset_card_of_nodup hτ.1, Finset.card_univ, Fintype.card_fin] at hcard
    exact hsub.eq_of_length (le_antisymm hsub.length_le hle)
  have h01 := hhered h012 (e₁ := [0, 1]) (by decide) (by decide)
  have heq := (mem_maximalSimplicesTOHypergraph_edges.mp h01).2.2 [0, 1, 2] h012_mem (by decide)
  simp at heq

/-- Non-functoriality of `maximalSimplicesTOHypergraph`: a subcomplex inclusion `L ≤ K` on `Fin 3`
need not induce `maximalSimplicesTOHypergraph L ≤ maximalSimplicesTOHypergraph K`. -/
theorem not_functorial_maximalSimplicesTOHypergraph :
    ∃ L K : DirectedSimplicialComplex (Fin 3),
      L ≤ K ∧ ¬ (maximalSimplicesTOHypergraph L ≤ maximalSimplicesTOHypergraph K) := by
  let L : DirectedSimplicialComplex (Fin 3) :=
    directedFlagComplex Finset.univ ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  let K : DirectedSimplicialComplex (Fin 3) :=
    directedFlagComplex Finset.univ ⟨fun u v ↦ u < v⟩
  refine ⟨L, K, directedFlagComplex_mono Finset.Subset.rfl (fun _ _ h ↦ by omega), fun hle ↦ ?_⟩
  have hL : ([0, 1] : List (Fin 3)) ∈ (maximalSimplicesTOHypergraph L).edges := by
    rw [mem_maximalSimplicesTOHypergraph_edges, mem_directedFlagComplex_iff_pairwise]
    refine ⟨⟨by decide, by decide, fun _ _ ↦ Finset.mem_univ _,
      List.Pairwise.cons (by decide) (List.Pairwise.cons (by decide) List.Pairwise.nil)⟩,
      by decide, fun τ hτ hsub ↦ ?_⟩
    rw [mem_directedFlagComplex_iff_pairwise] at hτ; rcases hτ with ⟨_, _, _, hpair⟩
    have hlen_le : τ.length ≤ 2 := by
      by_contra! hgt
      have h01 := List.pairwise_iff_getElem.mp hpair 0 1 (by omega) (by omega) (by omega)
      have h12 := List.pairwise_iff_getElem.mp hpair 1 2 (by omega) (by omega) (by omega)
      omega
    exact hsub.eq_of_length (le_antisymm hsub.length_le hlen_le)
  have hK := (mem_maximalSimplicesTOHypergraph_edges.mp (Multiset.mem_of_le hle.2 hL)).2.2
  have h012 : ([0, 1, 2] : List (Fin 3)) ∈ K.simplices :=
    mem_directedFlagComplex_iff_pairwise.mpr
      ⟨by decide, by decide, fun _ _ ↦ Finset.mem_univ _,
        List.Pairwise.cons (by decide)
          (List.Pairwise.cons (by decide) (List.Pairwise.cons (by decide) List.Pairwise.nil))⟩
  have heq := hK [0, 1, 2] h012 (by decide); simp at heq

/-- Concrete simple graph on `Fin 4` consisting of the triangle `{0, 1, 2}` and the bridge edge
`{2, 3}`. -/
def fig3Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `fig3Graph`. -/
instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj := fun u v ↦ inferInstanceAs
  (Decidable (u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- On `fig3Graph`, `dFlag(Symm(G))` coincides with `Symm(Flag(G))`. -/
theorem fig3_diagram_commutes :
    directedFlagComplex Finset.univ fig3Graph.toDigraph =
      symmSimplicialComplex Finset.univ fig3Graph.cliqueComplex :=
  directedFlagComplex_toDigraph Finset.univ fig3Graph

/-- On `fig3Graph`, the TO-hypergraph of `dFlag(Symm(G))` coincides with the symmetrized
hypergraph of `Flag(G)`. -/
theorem fig3_toTOHypergraph_eq :
    (directedFlagComplex Finset.univ fig3Graph.toDigraph).toTOHypergraph =
      symmUndirectedHypergraph
        (undirectedOfSimplicialComplex Finset.univ fig3Graph.cliqueComplex) :=
  toTOHypergraph_directedFlagComplex_toDigraph Finset.univ fig3Graph

private lemma isClique_coe_finset_iff {V : Type*} {G : SimpleGraph V} {σ : Finset V} :
    G.IsClique (σ : Set V) ↔ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → G.Adj x y := Iff.rfl

private lemma fig3_filter_three :
    ((undirectedOfSimplicialComplex Finset.univ fig3Graph.cliqueComplex).edges.filter
      (·.card = 3)) = {{0, 1, 2}} := by
  have hall : ∀ σ ∈ (Finset.univ : Finset (Fin 4)).powerset,
      ((((σ ⊆ Finset.univ ∧ σ.Nonempty) ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → fig3Graph.Adj x y) ∧
        2 ≤ σ.card) ∧ σ.card = 3) ↔ σ ∈ ({ {0, 1, 2} } : Finset (Finset (Fin 4))) := by decide
  ext σ; rw [Finset.mem_filter, mem_undirectedOfSimplicialComplex_edges,
    SimpleGraph.mem_cliqueComplex_iff, isClique_coe_finset_iff]; simp only [← and_assoc]
  exact hall σ (Finset.mem_powerset.mpr (Finset.subset_univ σ))

private lemma fig3_filter_two :
    ((undirectedOfSimplicialComplex Finset.univ fig3Graph.cliqueComplex).edges.filter
      (·.card = 2)) = {{0, 1}, {0, 2}, {1, 2}, {2, 3}} := by
  have hall : ∀ σ ∈ (Finset.univ : Finset (Fin 4)).powerset,
      ((((σ ⊆ Finset.univ ∧ σ.Nonempty) ∧ ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → fig3Graph.Adj x y) ∧
        2 ≤ σ.card) ∧ σ.card = 2) ↔
        σ ∈ ({ {0, 1}, {0, 2}, {1, 2}, {2, 3} } : Finset (Finset (Fin 4))) := by decide
  ext σ; rw [Finset.mem_filter, mem_undirectedOfSimplicialComplex_edges,
    SimpleGraph.mem_cliqueComplex_iff, isClique_coe_finset_iff]; simp only [← and_assoc]
  exact hall σ (Finset.mem_powerset.mpr (Finset.subset_univ σ))

/-- Edge-count check: the symmetrized TO-hypergraph of `fig3Graph` has `3! * 1 = 6` `3`-edges. -/
theorem fig3_kEdges_three_card :
    ((directedFlagComplex Finset.univ fig3Graph.toDigraph).toTOHypergraph.kEdges 3).card = 6 := by
  rw [fig3_toTOHypergraph_eq, card_kEdges_symmUndirectedHypergraph _ 3,
    fig3_filter_three, Finset.card_singleton]; rfl

/-- Edge-count check: the symmetrized TO-hypergraph of `fig3Graph` has `2! * 4 = 8` `2`-edges. -/
theorem fig3_kEdges_two_card :
    ((directedFlagComplex Finset.univ fig3Graph.toDigraph).toTOHypergraph.kEdges 2).card = 8 := by
  rw [fig3_toTOHypergraph_eq, card_kEdges_symmUndirectedHypergraph _ 2, fig3_filter_two]; decide

/-- On `fig3Graph`, `maximalSimplicesTOHypergraph` is reduced and strictly smaller than the full
symmetrized TO-hypergraph. -/
theorem fig3_maximalSimplices_reduced_and_strictly_smaller :
    (maximalSimplicesTOHypergraph (directedFlagComplex Finset.univ fig3Graph.toDigraph)).IsReduced ∧
      maximalSimplicesTOHypergraph (directedFlagComplex Finset.univ fig3Graph.toDigraph) <
        (directedFlagComplex Finset.univ fig3Graph.toDigraph).toTOHypergraph := by
  let K := directedFlagComplex Finset.univ fig3Graph.toDigraph
  refine ⟨isReduced_maximalSimplicesTOHypergraph K, lt_of_le_of_ne ⟨Finset.Subset.rfl, ?_⟩ ?_⟩
  · refine (Multiset.le_iff_subset (by classical exact Finset.nodup _)).mpr fun e he ↦ ?_
    rw [mem_maximalSimplicesTOHypergraph_edges] at he
    exact DirectedSimplicialComplex.mem_toTOHypergraph_edges.mpr ⟨he.1, he.2.1⟩
  · intro heq
    have hp01 : List.Pairwise fig3Graph.Adj [0, 1] :=
      List.Pairwise.cons (by decide) (List.Pairwise.cons (by decide) List.Pairwise.nil)
    have h01 : ([0, 1] : List (Fin 4)) ∈ K.toTOHypergraph.edges := by
      rw [DirectedSimplicialComplex.mem_toTOHypergraph_edges, mem_directedFlagComplex_iff_pairwise]
      exact ⟨⟨by decide, by decide, fun _ _ ↦ Finset.mem_univ _, hp01⟩, by decide⟩
    rw [← heq, mem_maximalSimplicesTOHypergraph_edges] at h01
    have hp012 : List.Pairwise fig3Graph.Adj [0, 1, 2] :=
      List.Pairwise.cons (by decide)
        (List.Pairwise.cons (by decide) (List.Pairwise.cons (by decide) List.Pairwise.nil))
    have h012 : ([0, 1, 2] : List (Fin 4)) ∈ K.simplices :=
      mem_directedFlagComplex_iff_pairwise.mpr
        ⟨by decide, by decide, fun _ _ ↦ Finset.mem_univ _, hp012⟩
    have absurd_eq := h01.2.2 [0, 1, 2] h012 (by decide); simp at absurd_eq

end MaximalSimplicesAndWorkedExample

end Papers.arxiv_2609_01624
