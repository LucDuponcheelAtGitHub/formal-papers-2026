module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vidya S, Prasanna Poojary, Bilal Ahmad
   Rather, Vadiraja Bhatta G R, "Metric Bases of Barycentric and Matching Subdivisions of
   Zero-Divisor Graphs", arXiv:2609.09896 (v1), https://arxiv.org/abs/2609.09896v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09896.SubdivisionBounds
public import Mathlib.Combinatorics.SimpleGraph.Matching

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases

/-!
# Metric Dimension of Matching Subdivisions of $\Gamma(\mathbb{Z}_{pq})$

Formalizes the exact matching-subdivision metric dimension formulas, metric bases, and concrete
examples of Section 3 of *Metric Bases of Barycentric and Matching Subdivisions of Zero-Divisor
Graphs* (`arXiv:2609.09896v1`) under standard Lean axioms:
1. Mathlib matching bridge (`matchingSubgraph`, `isMatching_matchingSubgraph`,
   `edgeSet_matchingSubgraph`, `isMatchingSet_edgeSet_of_isMatching`).
2. Canonical matching subdivisions (`matchingSet`, `matchingSubdivVert`), distance table
   (`subdivideEdges_matchingSet_dist_*`), `(a + b - r - 2)`-vertex basis `matchingWitness`
   (`isMetricBasis_matchingWitness`), exact matching dimension, and boundary counterexample
   `not_isMetricGenerator_triple_two_four_one` on `(K_{a, b})_M`.
3. Section 3 theorems (`theorem_3_3`, `thm_general_matching`, `thm_general_matching_subgraph`,
   `cor_p3_exact`, `zdgMatchingSet`, `zdgMatchingWitness`, `ex_matching_z55`,
   `ex_matching_z55_universal`).

## Source correspondence
* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 3, L516–629): `\label{theorem-3.3}`, `\label{ex-matching-z55}`.

## Formalization Notes
* In the proof of `\label{thm-general-matching}` (L556–564), the upper-bound witness omits
  separation of `m_1` and `p_b` when `p = 3, r = 1` (`not_isMetricGenerator_triple_two_four_one`);
  proved unconditionally here via `matchingWitness` / `zdgMatchingWitness`.
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Bridge Between `SimpleGraph.IsMatchingSet` and `SimpleGraph.Subgraph.IsMatching` -/

section MatchingSubgraphBridge

/-- Converts a matching edge set `M : Set (Sym2 V)` (`G.IsMatchingSet M`) into a `G.Subgraph`
whose vertices are the endpoints of edges in `M` and whose edges are precisely `M`. -/
def matchingSubgraph {V : Type*} (G : SimpleGraph V) {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) : G.Subgraph where
  verts := ⋃ e ∈ M, (e : Set V)
  Adj u v := s(u, v) ∈ M
  adj_sub h := G.mem_edgeSet.mp (((isMatchingSet_iff G M).mp hM).1 h)
  edge_vert h := Set.mem_biUnion h (Sym2.mem_mk_left _ _)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩
/-- Definitional expansion of `matchingSubgraph`. -/
theorem matchingSubgraph_def {V : Type*} (G : SimpleGraph V) {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) : matchingSubgraph G hM =
      { verts := ⋃ e ∈ M, (e : Set V)
        Adj := fun u v ↦ s(u, v) ∈ M
        adj_sub := fun h ↦ G.mem_edgeSet.mp (((isMatchingSet_iff G M).mp hM).1 h)
        edge_vert := fun h ↦ Set.mem_biUnion h (Sym2.mem_mk_left _ _)
        symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap] using h⟩ } := by rfl
/-- Vertex set of `matchingSubgraph G hM`. -/
theorem matchingSubgraph_verts {V : Type*} (G : SimpleGraph V) {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) : (matchingSubgraph G hM).verts = ⋃ e ∈ M, (e : Set V) := by rfl
/-- Adjacency characterization in `matchingSubgraph G hM`. -/
@[simp, grind =] theorem matchingSubgraph_adj {V : Type*} (G : SimpleGraph V) {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) {u v : V} : (matchingSubgraph G hM).Adj u v ↔ s(u, v) ∈ M := by rfl
/-- Every `matchingSubgraph G hM` satisfies Mathlib's `SimpleGraph.Subgraph.IsMatching`. -/
theorem isMatching_matchingSubgraph {V : Type*} (G : SimpleGraph V) {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) : (matchingSubgraph G hM).IsMatching := by
  have hMpair := ((isMatchingSet_iff G M).mp hM).2
  intro v hv; obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp hv
  induction e using Sym2.ind with | _ a b =>
    have huniq : ∀ {w w' : V}, s(v, w) ∈ M → s(v, w') ∈ M → w' = w := fun {w w'} hw hw' ↦ by
      by_cases heq : s(v, w') = s(v, w)
      · exact Sym2.congr_right.mp heq
      · exact False.elim (Set.disjoint_left.mp (hMpair hw' hw heq)
          (Sym2.mem_mk_left v w') (Sym2.mem_mk_left v w))
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, (matchingSubgraph_adj G hM).mpr he, fun w hw ↦ huniq he hw⟩
    · exact ⟨a, by simpa only [matchingSubgraph_adj, Sym2.eq_swap] using he,
        fun w hw ↦ huniq (by simpa only [Sym2.eq_swap] using he) hw⟩
/-- The edge set of `matchingSubgraph G hM` equals `M`. -/
theorem edgeSet_matchingSubgraph {V : Type*} (G : SimpleGraph V) {M : Set (Sym2 V)}
    (hM : G.IsMatchingSet M) : (matchingSubgraph G hM).edgeSet = M := by
  ext e; induction e using Sym2.ind with | _ u v => simp [Subgraph.mem_edgeSet]
/-- Every Mathlib matching subgraph `H : G.Subgraph` has edge set satisfying
`SimpleGraph.IsMatchingSet`. -/
theorem isMatchingSet_edgeSet_of_isMatching {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.IsMatching) : G.IsMatchingSet H.edgeSet := by
  rw [isMatchingSet_iff]
  refine ⟨H.edgeSet_subset, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
    rw [Subgraph.mem_edgeSet] at he₁ he₂
    rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
    · exact hne (by rw [hH.eq_of_adj_left he₁ he₂])
    · exact hne (by rw [hH.eq_of_adj_left he₁ he₂.symm, Sym2.eq_swap])
    · exact hne (by rw [hH.eq_of_adj_right he₁ he₂.symm, Sym2.eq_swap])
    · exact hne (by rw [hH.eq_of_adj_right he₁ he₂])

end MatchingSubgraphBridge

/-! ### 2. Canonical Matching Subdivisions, Distance Table, and Basis on `(K_{a, b})_M` -/

/-- The canonical `r`-edge matching `{s(.inl k, .inr k) | k < r}` in `K_{a, b}`. -/
def matchingSet (a b r : ℕ) : Finset (Sym2 (Fin a ⊕ Fin b)) :=
  ((Finset.univ : Finset (Fin a × Fin b)).filter fun p ↦ p.1.1 = p.2.1 ∧ p.1.1 < r).image
    fun p ↦ s(.inl p.1, .inr p.2)

section BipartiteMatchingSubdivision
/-- Definitional expansion of `matchingSet`. -/
theorem matchingSet_def (a b r : ℕ) : matchingSet a b r =
    ((Finset.univ : Finset (Fin a × Fin b)).filter fun p ↦ p.1.1 = p.2.1 ∧ p.1.1 < r).image
      fun p ↦ s(.inl p.1, .inr p.2) := by rfl
/-- Membership characterization for `matchingSet`. -/
@[simp, grind =] theorem mem_matchingSet {a b r : ℕ} {e : Sym2 (Fin a ⊕ Fin b)} :
    e ∈ matchingSet a b r ↔
      ∃ (i : Fin a) (j : Fin b), i.1 = j.1 ∧ i.1 < r ∧ e = s(.inl i, .inr j) := by
  simp only [matchingSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hij, hr⟩, he⟩ ↦ ⟨i, j, hij, hr, he.symm⟩,
    fun ⟨i, j, hij, hr, he⟩ ↦ ⟨i, j, ⟨hij, hr⟩, he.symm⟩⟩
/-- Every edge in `matchingSet a b r` is an edge of `K_{a, b}`. -/
theorem matchingSet_subset_edgeSet (a b r : ℕ) :
    (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))) ⊆
      (completeBipartiteGraph (Fin a) (Fin b)).edgeSet := fun _ he ↦ by
  obtain ⟨_, _, _, _, rfl⟩ := mem_matchingSet.mp he; simp
/-- Cardinality of `matchingSet a b r` when `r ≤ a` and `r ≤ b`. -/
@[simp] theorem card_matchingSet {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    (matchingSet a b r).card = r := by
  have heq : matchingSet a b r = (Finset.univ : Finset (Fin r)).image
      fun k ↦ s(.inl ⟨k.1, k.2.trans_le ha⟩, .inr ⟨k.1, k.2.trans_le hb⟩) := by
    ext e; simp only [mem_matchingSet, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨i, j, hij, hr, rfl⟩
      exact ⟨⟨i.1, hr⟩, congrArg₂ (fun (x : Fin a) (y : Fin b) ↦ s(Sum.inl x, Sum.inr y))
        (Fin.ext rfl) (Fin.ext hij)⟩
    · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, k.2.trans_le ha⟩, ⟨k.1, k.2.trans_le hb⟩, rfl, k.2, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [Fin.ext (Fin.mk.inj (Sum.inl.inj h1)), (Sum.inl_ne_inr h1).elim]),
    Finset.card_univ, Fintype.card_fin]
private lemma ncard_matchingSet {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))).ncard = r := by
  rw [Set.ncard_coe_finset, card_matchingSet ha hb]
/-- `matchingSet a b r` is always a matching set of `K_{a, b}`. -/
theorem isMatchingSet_matchingSet (a b r : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).IsMatchingSet
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))) := by
  rw [isMatchingSet_iff]
  refine ⟨matchingSet_subset_edgeSet a b r, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr ?_⟩
  intro v hv₁ hv₂
  obtain ⟨i₁, j₁, hij₁, _, rfl⟩ := mem_matchingSet.mp he₁
  obtain ⟨i₂, j₂, hij₂, _, rfl⟩ := mem_matchingSet.mp he₂
  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
  · have hi := Sum.inl.inj h
    exact hne (by rw [hi, Fin.ext (hij₁.symm.trans ((congrArg Fin.val hi).trans hij₂))])
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · have hj := Sum.inr.inj h
    exact hne (by rw [Fin.ext (hij₁.trans ((congrArg Fin.val hj).trans hij₂.symm)), hj])
/-- The `k`-th subdivision vertex `m_k` in `(K_{a, b})_{M_r}` for `k : Fin r`. -/
def matchingSubdivVert {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (k : Fin r) :
    (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))) :=
  ⟨s(.inl ⟨k.1, k.2.trans_le ha⟩, .inr ⟨k.1, k.2.trans_le hb⟩),
    Finset.mem_coe.mpr (mem_matchingSet.mpr ⟨_, _, rfl, k.2, rfl⟩)⟩
/-- Definitional expansion of `matchingSubdivVert`. -/
theorem matchingSubdivVert_def {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (k : Fin r) :
    matchingSubdivVert ha hb k =
      ⟨s(.inl ⟨k.1, k.2.trans_le ha⟩, .inr ⟨k.1, k.2.trans_le hb⟩),
        Finset.mem_coe.mpr (mem_matchingSet.mpr ⟨_, _, rfl, k.2, rfl⟩)⟩ := by rfl
/-- Underlying edge of `matchingSubdivVert ha hb k`. -/
@[simp] theorem matchingSubdivVert_val {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (k : Fin r) :
    (matchingSubdivVert ha hb k).1 =
      s(.inl ⟨k.1, k.2.trans_le ha⟩, .inr ⟨k.1, k.2.trans_le hb⟩) := by rfl
/-- `matchingSubdivVert ha hb` is injective. -/
theorem matchingSubdivVert_injective {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    Function.Injective (matchingSubdivVert ha hb) := fun k₁ k₂ h ↦ by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hL, _⟩ | ⟨hL, _⟩
  exacts [Fin.ext (Fin.mk.inj (Sum.inl.inj hL)), (Sum.inl_ne_inr hL).elim]
/-- `matchingSubdivVert ha hb` is surjective onto the subdivision vertices of `M_r`. -/
theorem matchingSubdivVert_surjective {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    Function.Surjective (matchingSubdivVert ha hb) := by
  rintro ⟨e, he⟩; obtain ⟨i, j, hij, hr, rfl⟩ := mem_matchingSet.mp (Finset.mem_coe.mp he)
  exact ⟨⟨i.1, hr⟩, Subtype.ext (congrArg₂
    (fun (x : Fin a) (y : Fin b) ↦ s(Sum.inl x, Sum.inr y)) (Fin.ext rfl) (Fin.ext hij))⟩
private lemma exists_perm_extending {r n : ℕ} (hr : r ≤ n) {f : Fin r → Fin n}
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin r, σ ⟨k.1, k.2.trans_le hr⟩ = f k := by
  classical
  let S : Set (Fin n) := {i | i.1 < r}
  let eS : Fin r ≃ S :=
    { toFun := fun k ↦ ⟨⟨k.1, k.2.trans_le hr⟩, k.2⟩, invFun := fun i ↦ ⟨i.1.1, i.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eT : Fin r ≃ Set.range f := Equiv.ofInjective f hf
  let eCompl : ↥Sᶜ ≃ ↥(Set.range f)ᶜ := Fintype.equivOfCardEq <| by
    have hS : Fintype.card S = r := by simpa using (Fintype.card_congr eS).symm
    have hT : Fintype.card (Set.range f) = r := by simpa using (Fintype.card_congr eT).symm
    exact ((Fintype.card_subtype_compl (fun x ↦ x ∈ S)).trans
      (congrArg (Fintype.card (Fin n) - ·) hS)).trans
      ((Fintype.card_subtype_compl (fun x ↦ x ∈ Set.range f)).trans
        (congrArg (Fintype.card (Fin n) - ·) hT)).symm
  refine ⟨(Equiv.Set.sumCompl S).symm.trans
    (((eS.symm.trans eT).sumCongr eCompl).trans (Equiv.Set.sumCompl (Set.range f))), fun k ↦ ?_⟩
  change (Equiv.Set.sumCompl (Set.range f))
    (((eS.symm.trans eT).sumCongr eCompl) ((Equiv.Set.sumCompl S).symm ⟨k.1, k.2.trans_le hr⟩)) =
    f k
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (k.2 : (⟨k.1, k.2.trans_le hr⟩ : Fin n) ∈ S)]; rfl
private def completeBipartiteGraphIso {a b : ℕ} (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) :
    completeBipartiteGraph (Fin a) (Fin b) ≃g completeBipartiteGraph (Fin a) (Fin b) where
  toEquiv := σ.sumCongr τ
  map_rel_iff' := by rintro (i₁ | j₁) (i₂ | j₂) <;> simp
/-- Any matching `M` of size `r` in `K_{a, b}` yields a subdivided graph isomorphic to
`(K_{a, b}).subdivideEdges (matchingSet a b r)`. -/
theorem iso_subdivideEdges_matchingSet_of_isMatchingSet {a b r : ℕ}
    {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : (completeBipartiteGraph (Fin a) (Fin b)).IsMatchingSet M) (hcard : M.ncard = r) :
    Nonempty (((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M) ≃g
      ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
        (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))))) := by
  classical
  obtain ⟨hMsub, hMpair⟩ := (isMatchingSet_iff _ _).mp hM
  let Mfin := (Set.toFinite M).toFinset
  have hMfin_coe : (Mfin : Set (Sym2 (Fin a ⊕ Fin b))) = M := Set.Finite.coe_toFinset _
  let e : Fin r ≃ Mfin := (Fintype.equivFinOfCardEq (by
    simpa [← Set.ncard_coe_finset, hMfin_coe] using hcard)).symm
  have hedge : ∀ k : Fin r, ∃ (i : Fin a) (j : Fin b), (e k).1 = s(.inl i, .inr j) := fun k ↦
    eq_inl_inr_of_mem_completeBipartite_edgeSet (hMsub (hMfin_coe ▸ (e k).2))
  let fL : Fin r → Fin a := fun k ↦ (hedge k).choose
  let fR : Fin r → Fin b := fun k ↦ (hedge k).choose_spec.choose
  have hf_eq : ∀ k : Fin r, (e k).1 = s(.inl (fL k), .inr (fR k)) := fun k ↦
    (hedge k).choose_spec.choose_spec
  have hfL_inj : Function.Injective fL := fun k₁ k₂ h ↦ e.injective <| Subtype.ext <| by
    by_contra hne
    exact Set.disjoint_left.mp (hMpair (hMfin_coe ▸ (e k₁).2) (hMfin_coe ▸ (e k₂).2) hne)
      (by rw [hf_eq k₁]; simp : Sum.inl (fL k₁) ∈ ((e k₁).1 : Set (Fin a ⊕ Fin b)))
      (by rw [hf_eq k₂, ← h]; simp : Sum.inl (fL k₁) ∈ ((e k₂).1 : Set (Fin a ⊕ Fin b)))
  have hfR_inj : Function.Injective fR := fun k₁ k₂ h ↦ e.injective <| Subtype.ext <| by
    by_contra hne
    exact Set.disjoint_left.mp (hMpair (hMfin_coe ▸ (e k₁).2) (hMfin_coe ▸ (e k₂).2) hne)
      (by rw [hf_eq k₁]; simp : Sum.inr (fR k₁) ∈ ((e k₁).1 : Set (Fin a ⊕ Fin b)))
      (by rw [hf_eq k₂, ← h]; simp : Sum.inr (fR k₁) ∈ ((e k₂).1 : Set (Fin a ⊕ Fin b)))
  have ha_ge : r ≤ a := by simpa using Fintype.card_le_of_injective fL hfL_inj
  have hb_ge : r ≤ b := by simpa using Fintype.card_le_of_injective fR hfR_inj
  obtain ⟨σ, hσ⟩ := exists_perm_extending ha_ge hfL_inj
  obtain ⟨τ, hτ⟩ := exists_perm_extending hb_ge hfR_inj
  let φ := completeBipartiteGraphIso σ τ
  have him : Sym2.map φ '' (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))) = M := by
    ext s; simp only [Set.mem_image, Finset.mem_coe, mem_matchingSet]; constructor
    · rintro ⟨m, ⟨i, j, hij, hr, rfl⟩, rfl⟩
      have hs : Sym2.map φ s(.inl i, .inr j) = (e ⟨i.1, hr⟩).1 := by
        simp [φ, completeBipartiteGraphIso, hf_eq ⟨i.1, hr⟩,
          (congrArg σ (Fin.ext rfl)).trans (hσ ⟨i.1, hr⟩),
          (congrArg τ (Fin.ext hij.symm)).trans (hτ ⟨i.1, hr⟩)]
      rw [hs, ← hMfin_coe]; exact (e ⟨i.1, hr⟩).2
    · intro hs; have hs' : s ∈ Mfin := by rwa [← hMfin_coe] at hs
      let k := e.symm ⟨s, hs'⟩
      have hk : (e k).1 = s := congrArg Subtype.val (e.apply_symm_apply ⟨s, hs'⟩)
      refine ⟨s(.inl ⟨k.1, k.2.trans_le ha_ge⟩, .inr ⟨k.1, k.2.trans_le hb_ge⟩),
        ⟨⟨k.1, k.2.trans_le ha_ge⟩, ⟨k.1, k.2.trans_le hb_ge⟩, rfl, k.2, rfl⟩, ?_⟩
      simp [φ, completeBipartiteGraphIso, hσ k, hτ k, ← hf_eq k, hk]
  have iso := φ.subdivideEdges (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))
  rw [him] at iso; exact ⟨iso.symm⟩
private lemma mem_matchingSet_iff_val_eq {a b r : ℕ} (i : Fin a) (j : Fin b) :
    s(.inl i, .inr j) ∈ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))) ↔
      i.1 = j.1 ∧ i.1 < r := by
  rw [Finset.mem_coe, mem_matchingSet]; constructor
  · rintro ⟨i', j', hij, hr, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases Sum.inl.inj h1; cases Sum.inr.inj h2; exact ⟨hij, hr⟩
    · exact False.elim (Sum.inl_ne_inr h1)
  · rintro ⟨hij, hr⟩; exact ⟨i, j, hij, hr, rfl⟩
private lemma dist_two_of_common_neighbor {V : Type*} {G : SimpleGraph V}
    {M : Set (Sym2 V)} {x y z : V ⊕ M} (hne : x ≠ y)
    (hnadj : ¬ (G.subdivideEdges M).Adj x y)
    (hxz : (G.subdivideEdges M).Adj x z) (hzy : (G.subdivideEdges M).Adj z y) :
    (G.subdivideEdges M).dist x y = 2 := by
  have hle : (G.subdivideEdges M).dist x y ≤ 2 := dist_le (Walk.cons hxz (Walk.cons hzy .nil))
  have hlt := (hxz.reachable.trans hzy.reachable).one_lt_dist_of_ne_of_not_adj hne hnadj
  omega
/-- Distance between distinct left vertices in `(K_{a, b})_{M_r}` (`1 ≤ a < b`): `dist = 2`. -/
theorem subdivideEdges_matchingSet_dist_inl_inl {a b r : ℕ} (ha : 1 ≤ a) (hab : a < b)
    {i₁ i₂ : Fin a} (hne : i₁ ≠ i₂) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).dist
      (.inl (.inl i₁)) (.inl (.inl i₂)) = 2 := by
  let j₀ : Fin b := ⟨b - 1, by omega⟩
  refine dist_two_of_common_neighbor (z := .inl (.inr j₀))
    (fun h ↦ hne (Sum.inl.inj (Sum.inl.inj h)))
    (by rw [subdivideEdges_adj_inl_inl]; rintro ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩ <;> simp at h)
    (by rw [subdivideEdges_adj_inl_inl]
        exact ⟨by simp, by rw [mem_matchingSet_iff_val_eq]; dsimp only [j₀]; omega⟩)
    (by rw [subdivideEdges_adj_inl_inl]
        exact ⟨by simp, by rw [Sym2.eq_swap, mem_matchingSet_iff_val_eq]; dsimp only [j₀]; omega⟩)
/-- Distance between distinct right vertices in `(K_{a, b})_{M_r}` (`1 ≤ a`, `r ≤ a - 1`):
`dist = 2`. -/
theorem subdivideEdges_matchingSet_dist_inr_inr {a b r : ℕ} (ha : 1 ≤ a) (hr : r ≤ a - 1)
    {j₁ j₂ : Fin b} (hne : j₁ ≠ j₂) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).dist
      (.inl (.inr j₁)) (.inl (.inr j₂)) = 2 := by
  let i₀ : Fin a := ⟨a - 1, by omega⟩
  refine dist_two_of_common_neighbor (z := .inl (.inl i₀))
    (fun h ↦ hne (Sum.inr.inj (Sum.inl.inj h)))
    (by rw [subdivideEdges_adj_inl_inl]; rintro ⟨⟨h, -⟩ | ⟨-, h⟩, -⟩ <;> simp at h)
    (by rw [subdivideEdges_adj_inl_inl]
        exact ⟨by simp, by rw [Sym2.eq_swap, mem_matchingSet_iff_val_eq]; dsimp only [i₀]; omega⟩)
    (by rw [subdivideEdges_adj_inl_inl]
        exact ⟨by simp, by rw [mem_matchingSet_iff_val_eq]; dsimp only [i₀]; omega⟩)
/-- Distance between `q_i` and `p_j` in `(K_{a, b})_{M_r}`: `2` if matched in `M_r`, else `1`. -/
theorem subdivideEdges_matchingSet_dist_inl_inr {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b)
    (i : Fin a) (j : Fin b) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).dist (.inl (.inl i))
      (.inl (.inr j)) = if i.1 = j.1 ∧ i.1 < r then 2 else 1 := by
  split_ifs with h
  · let m := matchingSubdivVert ha hb ⟨i.1, h.2⟩
    refine dist_two_of_common_neighbor (z := .inr m)
      (fun h' ↦ Sum.inl_ne_inr (Sum.inl.inj h'))
      (by rw [subdivideEdges_adj_inl_inl, not_and_not_right]
          exact fun _ ↦ (mem_matchingSet_iff_val_eq i j).mpr h)
      (by rw [subdivideEdges_adj_inl_inr]; exact ⟨by simp [m], by simp [m]⟩)
      (by rw [subdivideEdges_adj_inr_inl]; exact ⟨by simp [m], by simp [m, h.1]⟩)
  · exact dist_eq_one_iff_adj.mpr (by
      rw [subdivideEdges_adj_inl_inl]; exact ⟨by simp, by rwa [mem_matchingSet_iff_val_eq]⟩)
/-- Distance between `q_i` and `m_k` in `(K_{a, b})_{M_r}`: `1` if `i = k` and `2` otherwise. -/
theorem subdivideEdges_matchingSet_dist_inl_matchingSubdivVert {a b r : ℕ} (ha : r ≤ a)
    (hb : r ≤ b) (i : Fin a) (k : Fin r) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).dist (.inl (.inl i))
      (.inr (matchingSubdivVert ha hb k)) = if i.1 = k.1 then 1 else 2 := by
  split_ifs with h
  · exact dist_eq_one_iff_adj.mpr (by
      rw [subdivideEdges_adj_inl_inr]; exact ⟨by simp, by simp [Fin.ext_iff, h]⟩)
  · refine dist_two_of_common_neighbor (z := .inl (.inr ⟨k.1, k.2.trans_le hb⟩))
      Sum.inl_ne_inr ?_
      (by rw [subdivideEdges_adj_inl_inl]
          exact ⟨by simp, by rw [mem_matchingSet_iff_val_eq]; exact fun ⟨heq, _⟩ ↦ h heq⟩)
      (by rw [subdivideEdges_adj_inl_inr]; exact ⟨by simp, by simp⟩)
    rw [subdivideEdges_adj_inl_inr]; rintro ⟨_, him⟩
    simp only [matchingSubdivVert_val, Sym2.mem_iff] at him
    exact him.elim (fun heq ↦ h (congrArg Fin.val (Sum.inl.inj heq))) Sum.inl_ne_inr
/-- Distance between `p_j` and `m_k` in `(K_{a, b})_{M_r}`: `1` if `j = k` and `2` otherwise. -/
theorem subdivideEdges_matchingSet_dist_inr_matchingSubdivVert {a b r : ℕ} (ha : r ≤ a)
    (hb : r ≤ b) (j : Fin b) (k : Fin r) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).dist (.inl (.inr j))
      (.inr (matchingSubdivVert ha hb k)) = if j.1 = k.1 then 1 else 2 := by
  split_ifs with h
  · exact dist_eq_one_iff_adj.mpr (by
      rw [subdivideEdges_adj_inl_inr]; exact ⟨by simp, by simp [Fin.ext_iff, h]⟩)
  · refine dist_two_of_common_neighbor (z := .inl (.inl ⟨k.1, k.2.trans_le ha⟩))
      Sum.inl_ne_inr ?_
      (by rw [subdivideEdges_adj_inl_inl]
          exact ⟨by simp,
            by rw [Sym2.eq_swap, mem_matchingSet_iff_val_eq]; exact fun ⟨heq, _⟩ ↦ h heq.symm⟩)
      (by rw [subdivideEdges_adj_inl_inr]; exact ⟨by simp, by simp⟩)
    rw [subdivideEdges_adj_inl_inr]; rintro ⟨_, hjm⟩
    simp only [matchingSubdivVert_val, Sym2.mem_iff] at hjm
    exact hjm.elim Sum.inr_ne_inl fun heq ↦ h (congrArg Fin.val (Sum.inr.inj heq))
private lemma exists_common_neighbor_of_dist_eq_two {V : Type*} {G : SimpleGraph V}
    {u v : V} (h : G.dist u v = 2) : ∃ z : V, G.Adj u z ∧ G.Adj z v := by
  obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (by rw [h]; decide); rw [h] at hp
  cases p with | nil => simp at hp | @cons _ z _ huz p2 =>
    cases p2 with | nil => simp at hp | @cons _ _ _ hzv p3 =>
      cases p3 with | nil => exact ⟨z, huz, hzv⟩ | cons _ _ => simp at hp
/-- Distance between distinct subdivision vertices `m_k` and `m_l` in `(K_{a, b})_{M_r}` is `3`. -/
theorem subdivideEdges_matchingSet_dist_matchingSubdivVert_matchingSubdivVert {a b r : ℕ}
    (ha : r ≤ a) (hb : r ≤ b) {k l : Fin r} (hne : k ≠ l) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).dist
      (.inr (matchingSubdivVert ha hb k)) (.inr (matchingSubdivVert ha hb l)) = 3 := by
  let GM := (completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
    (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))
  have h1 : GM.Adj (.inr (matchingSubdivVert ha hb k)) (.inl (.inl ⟨k.1, k.2.trans_le ha⟩)) := by
    rw [subdivideEdges_adj_inr_inl]; exact ⟨by simp, by simp⟩
  have h2 : GM.Adj (.inl (.inl ⟨k.1, k.2.trans_le ha⟩)) (.inl (.inr ⟨l.1, l.2.trans_le hb⟩)) := by
    rw [subdivideEdges_adj_inl_inl]
    exact ⟨by simp, by rw [mem_matchingSet_iff_val_eq]; exact fun ⟨heq, _⟩ ↦ hne (Fin.ext heq)⟩
  have h3 : GM.Adj (.inl (.inr ⟨l.1, l.2.trans_le hb⟩)) (.inr (matchingSubdivVert ha hb l)) := by
    rw [subdivideEdges_adj_inl_inr]; exact ⟨by simp, by simp⟩
  have hle : GM.dist (.inr (matchingSubdivVert ha hb k)) (.inr (matchingSubdivVert ha hb l)) ≤ 3 :=
    dist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))
  have hpos : 0 < GM.dist (.inr (matchingSubdivVert ha hb k)) (.inr (matchingSubdivVert ha hb l)) :=
    ((h1.reachable.trans h2.reachable).trans h3.reachable).pos_dist_of_ne
      (fun h ↦ hne (matchingSubdivVert_injective ha hb (Sum.inr.inj h)))
  have hne1 : GM.dist (.inr (matchingSubdivVert ha hb k)) (.inr (matchingSubdivVert ha hb l)) ≠ 1 :=
    fun h1' ↦ not_subdivideEdges_adj_inr_inr _ _ _ _ (dist_eq_one_iff_adj.mp h1')
  have hne2 : GM.dist (.inr (matchingSubdivVert ha hb k)) (.inr (matchingSubdivVert ha hb l)) ≠ 2 :=
    fun h2' ↦ by
      obtain ⟨z, hkz, hzl⟩ := exists_common_neighbor_of_dist_eq_two h2'
      rcases z with v | e
      · rw [subdivideEdges_adj_inr_inl] at hkz; rw [subdivideEdges_adj_inl_inr] at hzl
        have hpair := ((isMatchingSet_iff _ _).mp (isMatchingSet_matchingSet a b r)).2
        exact Set.disjoint_left.mp (hpair
          (matchingSubdivVert ha hb k).2 (matchingSubdivVert ha hb l).2
          (fun h ↦ hne (matchingSubdivVert_injective ha hb (Subtype.ext h)))) hkz.2 hzl.2
      · exact not_subdivideEdges_adj_inr_inr _ _ _ _ hkz
  change GM.dist _ _ = 3; omega
/-- Explicit `(a + b - r - 2)`-element metric basis for `(K_{a, b})_{M_r}` (`1 ≤ a < b`,
`r ≤ a - 1`), consisting of all `r` subdivision vertices `m_k`, `q_r, …, q_{a-2}`, and
`p_r, …, p_{b-2}`. -/
def matchingWitness (a b r : ℕ) :
    Finset ((Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))) :=
  ((matchingSet a b r).attach.image fun e ↦ Sum.inr ⟨e.1, Finset.mem_coe.mpr e.2⟩) ∪
    (((Finset.univ : Finset (Fin a)).filter fun i ↦ r ≤ i.1 ∧ i.1 + 1 < a).image
      fun i ↦ .inl (.inl i)) ∪
    (((Finset.univ : Finset (Fin b)).filter fun j ↦ r ≤ j.1 ∧ j.1 + 1 < b).image
      fun j ↦ .inl (.inr j))
/-- Definitional expansion of `matchingWitness`. -/
theorem matchingWitness_def (a b r : ℕ) : matchingWitness a b r =
    ((matchingSet a b r).attach.image fun e ↦ Sum.inr ⟨e.1, Finset.mem_coe.mpr e.2⟩) ∪
      (((Finset.univ : Finset (Fin a)).filter fun i ↦ r ≤ i.1 ∧ i.1 + 1 < a).image
        fun i ↦ .inl (.inl i)) ∪
      (((Finset.univ : Finset (Fin b)).filter fun j ↦ r ≤ j.1 ∧ j.1 + 1 < b).image
        fun j ↦ .inl (.inr j)) := by rfl
/-- Membership characterization for `matchingWitness`. -/
@[simp, grind =] theorem mem_matchingWitness {a b r : ℕ}
    {x : (Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))} :
    x ∈ matchingWitness a b r ↔
      (∃ e, x = .inr e) ∨
        (∃ i : Fin a, x = .inl (.inl i) ∧ r ≤ i.1 ∧ i.1 + 1 < a) ∨
        (∃ j : Fin b, x = .inl (.inr j) ∧ r ≤ j.1 ∧ j.1 + 1 < b) := by
  simp only [matchingWitness, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · rintro ((⟨⟨e, he⟩, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩)
    exacts [Or.inl ⟨⟨e, Finset.mem_coe.mpr he⟩, rfl⟩, Or.inr (Or.inl ⟨i, rfl, hi⟩),
      Or.inr (Or.inr ⟨j, rfl, hj⟩)]
  · rintro (⟨⟨e, he⟩, rfl⟩ | ⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩)
    exacts [Or.inl (Or.inl ⟨⟨e, Finset.mem_coe.mp he⟩, rfl⟩), Or.inl (Or.inr ⟨i, hi, rfl⟩),
      Or.inr ⟨j, hj, rfl⟩]
private lemma card_filter_Ico_fin (n r : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦ r ≤ i.1 ∧ i.1 + 1 < n).card = n - 1 - r := by
  have heq : (Finset.univ : Finset (Fin n)).filter (fun i ↦ r ≤ i.1 ∧ i.1 + 1 < n) =
      (Finset.univ : Finset (Fin (n - 1 - r))).image fun k ↦ ⟨r + k.1, by omega⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; constructor
    · rintro ⟨h1, h2⟩; refine ⟨⟨i.1 - r, by omega⟩, Fin.ext ?_⟩; dsimp only; omega
    · rintro ⟨k, rfl⟩; dsimp only; exact ⟨by omega, by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_univ, Fintype.card_fin]
/-- Cardinality of `matchingWitness a b r` for `1 ≤ a < b` and `r ≤ a - 1`: `a + b - r - 2`. -/
@[simp] theorem card_matchingWitness {a b r : ℕ} (ha : 1 ≤ a) (hab : a < b) (hr : r ≤ a - 1) :
    (matchingWitness a b r).card = a + b - r - 2 := by
  let S0 : Finset ((Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))) :=
    (matchingSet a b r).attach.image fun e ↦ Sum.inr ⟨e.1, Finset.mem_coe.mpr e.2⟩
  let S1 : Finset ((Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))) :=
    ((Finset.univ : Finset (Fin a)).filter fun i ↦ r ≤ i.1 ∧ i.1 + 1 < a).image
      fun i ↦ .inl (.inl i)
  let S2 : Finset ((Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))) :=
    ((Finset.univ : Finset (Fin b)).filter fun j ↦ r ≤ j.1 ∧ j.1 + 1 < b).image
      fun j ↦ .inl (.inr j)
  have h01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; exact Sum.inl_ne_inr h
  have h012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun _ h01' h2 ↦ by
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; rcases Finset.mem_union.mp h01' with h0 | h1
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0; exact Sum.inl_ne_inr h2'
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; exact Sum.inr_ne_inl (Sum.inl.inj h2')
  have hS0 : S0.card = r := (Finset.card_image_of_injective _
    (fun (e₁ e₂ : {x // x ∈ matchingSet a b r}) h ↦
      Subtype.ext (congrArg Subtype.val (Sum.inr.inj h)))).trans
    (by rw [Finset.card_attach, card_matchingSet (by omega) (by omega)])
  have hS1 : S1.card = a - 1 - r := by
    dsimp only [S1]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)),
      card_filter_Ico_fin a r]
  have hS2 : S2.card = b - 1 - r := by
    dsimp only [S2]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)),
      card_filter_Ico_fin b r]
  change (S0 ∪ S1 ∪ S2).card = a + b - r - 2
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01, hS0, hS1, hS2]; omega
/-- `matchingWitness a b r` resolves `(K_{a, b})_{M_r}` whenever `1 ≤ a < b` and `r ≤ a - 1`. -/
theorem isMetricGenerator_matchingWitness {a b r : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hr : r ≤ a - 1) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
        (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).IsMetricGenerator
      (matchingWitness a b r :
        Set ((Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))))) := by
  let GM := (completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
    (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))
  have ha' : r ≤ a := hr.trans (Nat.sub_le _ _); have hb' : r ≤ b := ha'.trans hab.le
  have hconn := connected_subdivideEdges_completeBipartiteGraph ha (by omega : 1 ≤ b)
    (matchingSet_subset_edgeSet a b r)
  rw [hconn.isMetricGenerator_iff_dist]; intro x y hxy
  by_cases hx : x ∈ matchingWitness a b r
  · exact ⟨x, hx, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
  by_cases hy : y ∈ matchingWitness a b r
  · exact ⟨y, hy, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne'⟩
  have hnotL : ∀ i : Fin a, (.inl (.inl i) : (Fin a ⊕ Fin b) ⊕ _) ∉ matchingWitness a b r →
      i.1 < r ∨ i.1 = a - 1 := fun i hi ↦ by
    rw [mem_matchingWitness] at hi; push Not at hi; have := hi.2.1 i rfl; omega
  have hnotR : ∀ j : Fin b, (.inl (.inr j) : (Fin a ⊕ Fin b) ⊕ _) ∉ matchingWitness a b r →
      j.1 < r ∨ j.1 = b - 1 := fun j hj ↦ by
    rw [mem_matchingWitness] at hj; push Not at hj; have := hj.2.2 j rfl; omega
  have hresL : ∀ i₁ i₂ : Fin a, i₁ ≠ i₂ → i₁.1 < r → ∃ w ∈ matchingWitness a b r,
      GM.dist w (.inl (.inl i₁)) ≠ GM.dist w (.inl (.inl i₂)) := fun i₁ i₂ hne hi₁ ↦ by
    refine ⟨.inr (matchingSubdivVert ha' hb' ⟨i₁.1, hi₁⟩),
      mem_matchingWitness.mpr (Or.inl ⟨_, rfl⟩), ?_⟩
    (conv_lhs => rw [dist_comm]); (conv_rhs => rw [dist_comm])
    rw [subdivideEdges_matchingSet_dist_inl_matchingSubdivVert ha' hb',
      subdivideEdges_matchingSet_dist_inl_matchingSubdivVert ha' hb']
    have h12 : i₂.1 ≠ i₁.1 := fun h ↦ hne (Fin.ext h.symm); simp [h12]
  have hresR : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → j₁.1 < r → ∃ w ∈ matchingWitness a b r,
      GM.dist w (.inl (.inr j₁)) ≠ GM.dist w (.inl (.inr j₂)) := fun j₁ j₂ hne hj₁ ↦ by
    refine ⟨.inr (matchingSubdivVert ha' hb' ⟨j₁.1, hj₁⟩),
      mem_matchingWitness.mpr (Or.inl ⟨_, rfl⟩), ?_⟩
    (conv_lhs => rw [dist_comm]); (conv_rhs => rw [dist_comm])
    rw [subdivideEdges_matchingSet_dist_inr_matchingSubdivVert ha' hb',
      subdivideEdges_matchingSet_dist_inr_matchingSubdivVert ha' hb']
    have h12 : j₂.1 ≠ j₁.1 := fun h ↦ hne (Fin.ext h.symm); simp [h12]
  let p_star : Fin b := ⟨r, by omega⟩
  have hpW : (.inl (.inr p_star) : (Fin a ⊕ Fin b) ⊕ _) ∈ matchingWitness a b r :=
    mem_matchingWitness.mpr (Or.inr (Or.inr ⟨p_star, rfl, le_rfl, by dsimp [p_star]; omega⟩))
  have hLR : ∀ (i : Fin a) (j : Fin b), (.inl (.inr j) : (Fin a ⊕ Fin b) ⊕ _) ∉
      matchingWitness a b r → ∃ w ∈ matchingWitness a b r,
        GM.dist w (.inl (.inl i)) ≠ GM.dist w (.inl (.inr j)) := fun i j hj ↦ by
    refine ⟨.inl (.inr p_star), hpW, ?_⟩
    rw [dist_comm, subdivideEdges_matchingSet_dist_inl_inr ha' hb',
      subdivideEdges_matchingSet_dist_inr_inr ha hr (fun h ↦ hj (by rw [← h]; exact hpW))]
    have : ¬ (i.1 = p_star.1 ∧ i.1 < r) := by dsimp [p_star]; omega
    simp [this]
  rcases x with (i₁ | j₁) | e₁ <;> rcases y with (i₂ | j₂) | e₂
  · have hne : i₁ ≠ i₂ := fun h ↦ hxy (by rw [h])
    rcases hnotL i₁ hx with hi₁ | hi₁ <;> rcases hnotL i₂ hy with hi₂ | hi₂
    · exact hresL i₁ i₂ hne hi₁
    · exact hresL i₁ i₂ hne hi₁
    · obtain ⟨w, hw, hd⟩ := hresL i₂ i₁ hne.symm hi₂; exact ⟨w, hw, hd.symm⟩
    · exact False.elim (hne (Fin.ext (hi₁.trans hi₂.symm)))
  · exact hLR i₁ j₂ hy
  · exact False.elim (hy (mem_matchingWitness.mpr (Or.inl ⟨e₂, rfl⟩)))
  · obtain ⟨w, hw, hd⟩ := hLR i₂ j₁ hx; exact ⟨w, hw, hd.symm⟩
  · have hne : j₁ ≠ j₂ := fun h ↦ hxy (by rw [h])
    rcases hnotR j₁ hx with hj₁ | hj₁ <;> rcases hnotR j₂ hy with hj₂ | hj₂
    · exact hresR j₁ j₂ hne hj₁
    · exact hresR j₁ j₂ hne hj₁
    · obtain ⟨w, hw, hd⟩ := hresR j₂ j₁ hne.symm hj₂; exact ⟨w, hw, hd.symm⟩
    · exact False.elim (hne (Fin.ext (hj₁.trans hj₂.symm)))
  · exact False.elim (hy (mem_matchingWitness.mpr (Or.inl ⟨e₂, rfl⟩)))
  · exact False.elim (hx (mem_matchingWitness.mpr (Or.inl ⟨e₁, rfl⟩)))
  · exact False.elim (hx (mem_matchingWitness.mpr (Or.inl ⟨e₁, rfl⟩)))
  · exact False.elim (hx (mem_matchingWitness.mpr (Or.inl ⟨e₁, rfl⟩)))
/-- Exact metric dimension of `(K_{a, b})_{M_r}` for `1 ≤ a < b` and `r ≤ a - 1`. -/
theorem metricDim_subdivideEdges_completeBipartiteGraph_matchingSet {a b r : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hr : r ≤ a - 1) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
      (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).metricDim = a + b - r - 2 := by
  refine le_antisymm ((metricDim_le_of_isMetricGenerator
    (isMetricGenerator_matchingWitness ha hab hr)).trans_eq (card_matchingWitness ha hab hr)) ?_
  have h := sub_ncard_sub_two_le_metricDim_subdivideEdges_completeBipartiteGraph
    ha (by omega : 1 ≤ b) (matchingSet_subset_edgeSet a b r)
    (by rw [ncard_matchingSet (by omega) (by omega)]; omega)
  rwa [ncard_matchingSet (by omega) (by omega)] at h
/-- `matchingWitness a b r` is a metric basis of `(K_{a, b})_{M_r}` (`1 ≤ a < b`, `r ≤ a - 1`). -/
theorem isMetricBasis_matchingWitness {a b r : ℕ} (ha : 1 ≤ a) (hab : a < b) (hr : r ≤ a - 1) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges
        (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b)))).IsMetricBasis
      (matchingWitness a b r :
        Set ((Fin a ⊕ Fin b) ⊕ (matchingSet a b r : Set (Sym2 (Fin a ⊕ Fin b))))) :=
  isMetricBasis_coe_finset_iff.mpr ⟨isMetricGenerator_matchingWitness ha hab hr,
    (card_matchingWitness ha hab hr).trans
      (metricDim_subdivideEdges_completeBipartiteGraph_matchingSet ha hab hr).symm⟩
/-- Exact metric dimension for any matching subdivision `(K_{a, b})_M` (`1 ≤ a < b`,
`M.ncard ≤ a - 1`): `metricDim = a + b - M.ncard - 2`. -/
theorem metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : (completeBipartiteGraph (Fin a) (Fin b)).IsMatchingSet M) (hMa : M.ncard ≤ a - 1) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).metricDim =
      a + b - M.ncard - 2 := by
  obtain ⟨φ⟩ := iso_subdivideEdges_matchingSet_of_isMatchingSet hM (rfl : M.ncard = M.ncard)
  rw [φ.metricDim_eq, metricDim_subdivideEdges_completeBipartiteGraph_matchingSet ha hab hMa]
/-- Exact metric dimension at `M.ncard = a - 1` (`1 ≤ a < b`): `metricDim = b - 1`. -/
theorem metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet_ncard_sub_one {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : (completeBipartiteGraph (Fin a) (Fin b)).IsMatchingSet M) (hcard : M.ncard = a - 1) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).metricDim = b - 1 := by
  rw [metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet ha hab hM (by omega), hcard]
  omega
/-- Exact metric dimension at `M.ncard = a - 2` (`2 ≤ a < b`): `metricDim = b`. -/
theorem metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet_ncard_sub_two {a b : ℕ}
    (ha : 2 ≤ a) (hab : a < b) {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : (completeBipartiteGraph (Fin a) (Fin b)).IsMatchingSet M) (hcard : M.ncard = a - 2) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).metricDim = b := by
  rw [metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet (by omega) hab hM (by omega),
    hcard]; omega
/-- `{q₀, p₁, p₂}` fails to resolve `(K_{2, 4})_{M_1}` because `p₃` and `m₀` share `(1, 2, 2)`. -/
theorem not_isMetricGenerator_triple_two_four_one :
    ¬ ((completeBipartiteGraph (Fin 2) (Fin 4)).subdivideEdges
          (matchingSet 2 4 1 : Set (Sym2 (Fin 2 ⊕ Fin 4)))).IsMetricGenerator
        ({.inl (.inl 0), .inl (.inr 1), .inl (.inr 2)} :
          Set ((Fin 2 ⊕ Fin 4) ⊕ (matchingSet 2 4 1 : Set (Sym2 (Fin 2 ⊕ Fin 4))))) := by
  rw [(connected_subdivideEdges_completeBipartiteGraph (by omega : 1 ≤ 2) (by omega : 1 ≤ 4)
    (matchingSet_subset_edgeSet 2 4 1)).isMetricGenerator_iff_dist]; push Not
  refine ⟨.inl (.inr 3), .inr (matchingSubdivVert (by decide) (by decide) (0 : Fin 1)),
    by simp, ?_⟩
  rintro w (rfl | rfl | rfl)
  · rw [subdivideEdges_matchingSet_dist_inl_inr (by decide) (by decide),
      subdivideEdges_matchingSet_dist_inl_matchingSubdivVert (by decide) (by decide)]; decide
  · rw [subdivideEdges_matchingSet_dist_inr_inr (by decide) (by decide)
        (by decide : (1 : Fin 4) ≠ 3),
      subdivideEdges_matchingSet_dist_inr_matchingSubdivVert (by decide) (by decide)]; decide
  · rw [subdivideEdges_matchingSet_dist_inr_inr (by decide) (by decide)
        (by decide : (2 : Fin 4) ≠ 3),
      subdivideEdges_matchingSet_dist_inr_matchingSubdivVert (by decide) (by decide)]; decide

end BipartiteMatchingSubdivision

/-! ### 3. Section 3 Matching-Subdivision Theorems and Examples on `Γ(ℤ/(pq)ℤ)` -/

section ZdgMatchingSubdivision

/-- Exact metric dimension `q - 2` for any matching subdivision of size `p - 2` on
`Γ(ℤ/(pq)ℤ)` (`p < q`). -/
theorem theorem_3_3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M)
    (hcard : M.ncard = p - 2) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim = q - 2 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  rw [(zdgSubdivIso hp hq hpq M).metricDim_eq]
  have h := metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet_ncard_sub_one
    (a := p - 1) (b := q - 1) (by omega) (by omega)
    ((isMatchingSet_sym2Map_zdgBipartiteIso hp hq hpq M).mpr hM)
    (by rw [ncard_sym2Map_zdgBipartiteIso, hcard]; omega)
  omega
/-- Exact metric dimension `p + q - r - 4` for any matching subdivision of size `r ≤ p - 2` on
`Γ(ℤ/(pq)ℤ)` (`p < q`). -/
theorem thm_general_matching {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr : r ≤ p - 2) {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M)
    (hcard : M.ncard = r) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim =
      p + q - r - 4 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  rw [(zdgSubdivIso hp hq hpq M).metricDim_eq]
  have h := metricDim_subdivideEdges_completeBipartiteGraph_of_isMatchingSet
    (a := p - 1) (b := q - 1) (by omega) (by omega)
    ((isMatchingSet_sym2Map_zdgBipartiteIso hp hq hpq M).mpr hM)
    (by rw [ncard_sym2Map_zdgBipartiteIso, hcard]; omega)
  rw [ncard_sym2Map_zdgBipartiteIso, hcard] at h; omega
/-- Mathlib `SimpleGraph.Subgraph.IsMatching` formulation of the exact metric dimension formula
`p + q - r - 4` for matching subdivisions of size `r ≤ p - 2` on `Γ(ℤ/(pq)ℤ)`. -/
theorem thm_general_matching_subgraph {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hr : r ≤ p - 2) {H : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).Subgraph}
    (hH : H.IsMatching) (hcard : H.edgeSet.ncard = r) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges H.edgeSet).metricDim =
      p + q - r - 4 :=
  thm_general_matching hp hq hpq hr (isMatchingSet_edgeSet_of_isMatching hH) hcard
/-- Exact metric dimension `q - 1` for any matching subdivision of size `p - 3` on `Γ(ℤ/(pq)ℤ)`
(`p` odd prime, `p < q`). -/
theorem cor_p3_exact {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M)
    (hcard : M.ncard = p - 3) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).metricDim = q - 1 := by
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
  have hq2 := hq.two_le; rw [thm_general_matching hp hq hpq (by omega) hM hcard]; omega
/-- Canonical `r`-edge matching `{q_1 p_1, ..., q_r p_r}` in `Γ(ℤ/(pq)ℤ)`. -/
def zdgMatchingSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (r : ℕ) :
    Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))) :=
  Sym2.map (zdgBipartiteIso hp hq hpq).symm ''
    (matchingSet (p - 1) (q - 1) r : Set (Sym2 (Fin (p - 1) ⊕ Fin (q - 1))))
/-- Definitional expansion of `zdgMatchingSet`. -/
theorem zdgMatchingSet_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (r : ℕ) :
    zdgMatchingSet hp hq hpq r =
      Sym2.map (zdgBipartiteIso hp hq hpq).symm ''
        (matchingSet (p - 1) (q - 1) r : Set (Sym2 (Fin (p - 1) ⊕ Fin (q - 1)))) := by rfl
/-- Mapping `zdgMatchingSet` through `zdgBipartiteIso` recovers `matchingSet`. -/
theorem sym2Map_zdgBipartiteIso_zdgMatchingSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (r : ℕ) :
    Sym2.map (zdgBipartiteIso hp hq hpq) '' zdgMatchingSet hp hq hpq r =
      (matchingSet (p - 1) (q - 1) r : Set (Sym2 (Fin (p - 1) ⊕ Fin (q - 1)))) := by
  rw [zdgMatchingSet_def, Set.image_image]; ext e; simp [Sym2.map_map]
/-- `zdgMatchingSet` is a matching set of `Γ(ℤ/(pq)ℤ)`. -/
theorem isMatchingSet_zdgMatchingSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (r : ℕ) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet (zdgMatchingSet hp hq hpq r) := by
  rw [← isMatchingSet_sym2Map_zdgBipartiteIso hp hq hpq, sym2Map_zdgBipartiteIso_zdgMatchingSet]
  exact isMatchingSet_matchingSet (p - 1) (q - 1) r
/-- Cardinality of `zdgMatchingSet` when `r ≤ p - 1`. -/
theorem ncard_zdgMatchingSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {r : ℕ}
    (hr : r ≤ p - 1) : (zdgMatchingSet hp hq hpq r).ncard = r := by
  rw [← ncard_sym2Map_zdgBipartiteIso hp hq hpq, sym2Map_zdgBipartiteIso_zdgMatchingSet]
  exact ncard_matchingSet hr (by omega)
/-- Canonical `(p + q - r - 4)`-element metric basis for the matching subdivision of `Γ(ℤ/(pq)ℤ)`
along `zdgMatchingSet hp hq hpq r` (`r ≤ p - 2`). -/
def zdgMatchingWitness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (r : ℕ) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ zdgMatchingSet hp hq hpq r) :=
  (zdgSubdivIso hp hq hpq (zdgMatchingSet hp hq hpq r)).symm ''
    (Sum.map id (fun e :
        (matchingSet (p - 1) (q - 1) r : Set (Sym2 (Fin (p - 1) ⊕ Fin (q - 1)))) ↦
      (⟨e.1, (sym2Map_zdgBipartiteIso_zdgMatchingSet hp hq hpq r).symm ▸ e.2⟩ :
        (Sym2.map (zdgBipartiteIso hp hq hpq) '' zdgMatchingSet hp hq hpq r : Set _))) ''
      (matchingWitness (p - 1) (q - 1) r : Set _))
/-- Definitional expansion of `zdgMatchingWitness`. -/
theorem zdgMatchingWitness_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (r : ℕ) :
    zdgMatchingWitness hp hq hpq r =
      (zdgSubdivIso hp hq hpq (zdgMatchingSet hp hq hpq r)).symm ''
        (Sum.map id (fun e :
            (matchingSet (p - 1) (q - 1) r : Set (Sym2 (Fin (p - 1) ⊕ Fin (q - 1)))) ↦
          (⟨e.1, (sym2Map_zdgBipartiteIso_zdgMatchingSet hp hq hpq r).symm ▸ e.2⟩ :
            (Sym2.map (zdgBipartiteIso hp hq hpq) '' zdgMatchingSet hp hq hpq r : Set _))) ''
          (matchingWitness (p - 1) (q - 1) r : Set _)) := by rfl
private def matchingSetCongrIso {a b : ℕ} {M₁ M₂ : Set (Sym2 (Fin a ⊕ Fin b))} (h : M₁ = M₂) :
    (completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M₁ ≃g
      (completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M₂ where
  toFun | .inl v => .inl v | .inr e => .inr ⟨e.1, h ▸ e.2⟩
  invFun | .inl v => .inl v | .inr e => .inr ⟨e.1, h.symm ▸ e.2⟩
  left_inv := by rintro (v | ⟨e, he⟩) <;> rfl
  right_inv := by rintro (v | ⟨e, he⟩) <;> rfl
  map_rel_iff' := by subst h; rintro (u | e₁) (v | e₂) <;> rfl
/-- `zdgMatchingWitness hp hq hpq r` is a metric basis of the canonical matching subdivision
of `Γ(ℤ/(pq)ℤ)` of size `r ≤ p - 2`. -/
theorem isMetricBasis_zdgMatchingWitness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {r : ℕ} (hr : r ≤ p - 2) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges
        (zdgMatchingSet hp hq hpq r)).IsMetricBasis
      (zdgMatchingWitness hp hq hpq r) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  let eqIso := matchingSetCongrIso (sym2Map_zdgBipartiteIso_zdgMatchingSet hp hq hpq r).symm
  have him : (Sum.map id (fun e :
          (matchingSet (p - 1) (q - 1) r : Set (Sym2 (Fin (p - 1) ⊕ Fin (q - 1)))) ↦
        (⟨e.1, (sym2Map_zdgBipartiteIso_zdgMatchingSet hp hq hpq r).symm ▸ e.2⟩ :
          (Sym2.map (zdgBipartiteIso hp hq hpq) '' zdgMatchingSet hp hq hpq r : Set _))) ''
        (matchingWitness (p - 1) (q - 1) r : Set _)) =
      (eqIso '' (matchingWitness (p - 1) (q - 1) r : Set _)) := by
    ext x; simp [eqIso, matchingSetCongrIso]
  rw [zdgMatchingWitness, him,
    (zdgSubdivIso hp hq hpq (zdgMatchingSet hp hq hpq r)).symm.isMetricBasis_iff,
    eqIso.isMetricBasis_iff]
  exact isMetricBasis_matchingWitness (a := p - 1) (b := q - 1) (r := r)
    (by omega) (by omega) (by omega)
/-- Concrete matching-subdivision dimensions on `Γ(ℤ_55)` (`p = 5, q = 11`):
`{q_1 p_1, q_2 p_2, q_3 p_3}` has size `3` and metric dimension `9 = q - 2`, while
`{q_1 p_1, q_2 p_2}` has size `2` and metric dimension `10 = q - 1`. -/
theorem ex_matching_z55 :
    let hp5 : Nat.Prime 5 := by decide
    let hq11 : Nat.Prime 11 := by decide
    let hpq511 : 5 < 11 := by decide
    let M3 : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 11)))) :=
      {s(qVert hp5 hq11 hpq511 0, pVert hp5 hq11 hpq511 0),
       s(qVert hp5 hq11 hpq511 1, pVert hp5 hq11 hpq511 1),
       s(qVert hp5 hq11 hpq511 2, pVert hp5 hq11 hpq511 2)}
    let M2 : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 11)))) :=
      {s(qVert hp5 hq11 hpq511 0, pVert hp5 hq11 hpq511 0),
       s(qVert hp5 hq11 hpq511 1, pVert hp5 hq11 hpq511 1)}
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).IsMatchingSet M3 ∧ M3.ncard = 3 ∧
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M3).metricDim = 9 ∧
    (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).IsMatchingSet M2 ∧ M2.ncard = 2 ∧
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M2).metricDim = 10 := by
  have hp5 : Nat.Prime 5 := by decide
  have hq11 : Nat.Prime 11 := by decide
  have hpq511 : 5 < 11 := by decide
  have hM3_eq : ({s(qVert hp5 hq11 hpq511 0, pVert hp5 hq11 hpq511 0),
      s(qVert hp5 hq11 hpq511 1, pVert hp5 hq11 hpq511 1),
      s(qVert hp5 hq11 hpq511 2, pVert hp5 hq11 hpq511 2)} :
        Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 11))))) =
      zdgMatchingSet hp5 hq11 hpq511 3 := by
    apply (Sym2.map.injective (zdgBipartiteIso hp5 hq11 hpq511).injective).image_injective
    rw [sym2Map_zdgBipartiteIso_zdgMatchingSet]; ext e
    simp only [Set.image_insert_eq, Set.image_singleton, Sym2.map_mk, zdgBipartiteIso_qVert,
      zdgBipartiteIso_pVert, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
      mem_matchingSet]; constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, 0, rfl, by decide, rfl⟩, ⟨1, 1, rfl, by decide, rfl⟩, ⟨2, 2, rfl, by decide, rfl⟩]
    · rintro ⟨i, j, hij, hr, rfl⟩; fin_cases i <;> fin_cases j <;> simp_all
  have hM2_eq : ({s(qVert hp5 hq11 hpq511 0, pVert hp5 hq11 hpq511 0),
      s(qVert hp5 hq11 hpq511 1, pVert hp5 hq11 hpq511 1)} :
        Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 11))))) =
      zdgMatchingSet hp5 hq11 hpq511 2 := by
    apply (Sym2.map.injective (zdgBipartiteIso hp5 hq11 hpq511).injective).image_injective
    rw [sym2Map_zdgBipartiteIso_zdgMatchingSet]; ext e
    simp only [Set.image_insert_eq, Set.image_singleton, Sym2.map_mk, zdgBipartiteIso_qVert,
      zdgBipartiteIso_pVert, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
      mem_matchingSet]; constructor
    · rintro (rfl | rfl); exacts [⟨0, 0, rfl, by decide, rfl⟩, ⟨1, 1, rfl, by decide, rfl⟩]
    · rintro ⟨i, j, hij, hr, rfl⟩; fin_cases i <;> fin_cases j <;> simp_all
  have hM3_is := isMatchingSet_zdgMatchingSet hp5 hq11 hpq511 3
  have hM3_card := ncard_zdgMatchingSet hp5 hq11 hpq511 (r := 3) (by decide)
  have hM2_is := isMatchingSet_zdgMatchingSet hp5 hq11 hpq511 2
  have hM2_card := ncard_zdgMatchingSet hp5 hq11 hpq511 (r := 2) (by decide)
  dsimp only; rw [hM3_eq, hM2_eq]
  exact ⟨hM3_is, hM3_card, theorem_3_3 hp5 hq11 hpq511 hM3_is hM3_card,
    hM2_is, hM2_card, cor_p3_exact hp5 (by decide) hq11 hpq511 hM2_is hM2_card⟩
/-- Universal matching-subdivision dimensions on `Γ(ℤ_55)` for arbitrary matchings of sizes
`3` and `2`. -/
theorem ex_matching_z55_universal :
    (∀ M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 11)))),
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).IsMatchingSet M → M.ncard = 3 →
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = 9) ∧
    (∀ M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (5 * 11)))),
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).IsMatchingSet M → M.ncard = 2 →
      ((SimpleGraph.zeroDivisorGraph (ZMod (5 * 11))).subdivideEdges M).metricDim = 10) :=
  ⟨fun _ hM hcard ↦ theorem_3_3 (by decide) (by decide) (by decide) hM hcard,
   fun _ hM hcard ↦ cor_p3_exact (by decide) (by decide) (by decide) (by decide) hM hcard⟩

end ZdgMatchingSubdivision

end Papers.arxiv_2609_09896
