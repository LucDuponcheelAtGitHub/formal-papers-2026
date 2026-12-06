module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.ChromaticBounds
public import Papers.arxiv_2604_15274.ParametersCliqueWidth
public import Papers.arxiv_2604_15274.ParametersTransitiveClosure

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Finset.Card
import TauCeti.Computability.Primrec.Bitwise

/-!
# Mixed-Graph Parameter Hierarchy and Transitive-Closure Separations (`arXiv:2604.15274`)

This module completes Section 2 (`paper.tex:574–686`) and Appendix A.1 (`paper.tex:1195–1209`) of
*"The Parameterized Complexity of Coloring Mixed Graphs"* (`arXiv:2604.15274`) under standard Lean
axioms:

## Main results

* `Papers.«arxiv-2604.15274».prop_ndm_ndu`: **Proposition 5** (`\label{prop:ndm-ndu}`) —
  `nd(G) ≤ mnd(G)` and `ParamStrictBounds mndParam ndParam`.
* `Papers.«arxiv-2604.15274».prop_ndm_vc`: **Proposition 6** (`\label{prop:ndm-vc}`) —
  `mnd(G) ≤ vc(G) + 4 ^ vc(G)` and `ParamStrictBounds vcParam mndParam`.
* `Papers.«arxiv-2604.15274».prop_cwm_ndu_incomp`: **Proposition 8**
  (`\label{prop:cwm-ndu-incomp}`) — `ParamIncomparable mcwParam ndParam`.
* `Papers.«arxiv-2604.15274».prop_param_tc_upper_bound`: **Proposition 9**
  (`\label{prop:param-tc-upper-bound}`) — for `α ∈ {vc, td, fvs, pw, tw}`, `α(G) ≤ α(G⁺)` and
  `ParamStrictBounds (tcParam α) α`.
* `Papers.«arxiv-2604.15274».prop_nd_cw_tc_not_upper_bound`: **Proposition 10**
  (`\label{prop:nd-cw-tc-not-upper-bound}`) — `¬ ParamBounds (tcParam α) α` for
  `α ∈ {mnd, nd, mcw, cw}`.
* `Papers.«arxiv-2604.15274».prop_ndu_cwu_tc_incomparable`: **Proposition 12**
  (`\label{prop:ndu-cwu-tc-incomparable}`) — `ParamIncomparable ndParam (tcParam ndParam)` and
  `ParamIncomparable cwParam (tcParam cwParam)`.
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib PaperLib.Digraph

/-! ### 1. Proposition 5 (`prop:ndm-ndu`, `paper.tex:574–577`) -/

/-- `nd(G) ≤ mnd(G)` for every finite mixed graph `G` (`paper.tex:575, 579–580`). -/
theorem neighborhoodDiversity_le_mixedNeighborhoodDiversity {V : Type*} [Finite V]
    (G : MixedGraph V) : G.neighborhoodDiversity ≤ G.mixedNeighborhoodDiversity := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let w := G.mixedNeighborhoodDiversity
  have _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
  let eqQ : Quotient G.mixedTypeSetoid ≃ Fin w := Finite.equivFin _
  let P : Fin w → Set V := fun i ↦ {v : V | eqQ (Quotient.mk G.mixedTypeSetoid v) = i}
  have hpart : G.underlyingGraph.IsTwinPartition P := by
    rw [SimpleGraph.isTwinPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro v hvi hvj
      exact hij (hvi.symm.trans hvj)
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨eqQ (Quotient.mk _ v), rfl⟩
    · intro i
      rw [SimpleGraph.isTwinClass_iff]
      intro u v hu hv hne
      have hsame : G.SameMixedType u v := Quotient.exact (eqQ.injective (hu.trans hv.symm))
      rw [SimpleGraph.areTwins_iff]
      refine ⟨hne, fun x hxu hxv ↦ ?_⟩
      simp only [MixedGraph.underlyingGraph_adj]
      have hedge : G.Edge u x ↔ G.Edge v x := by
        simpa [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff, hxu, hxv] using
          Set.ext_iff.mp hsame.1 x
      have hout : G.Arc u x ↔ G.Arc v x := by
        simpa [MixedGraph.mem_outNeigh_iff] using Set.ext_iff.mp hsame.2.2 x
      have hin : G.Arc x u ↔ G.Arc x v := by
        simpa [MixedGraph.mem_inNeigh_iff] using Set.ext_iff.mp hsame.2.1 x
      simp only [hedge, hout, hin]
  exact (SimpleGraph.hasNeighborhoodDiversity_iff.mpr ⟨P, hpart⟩).neighborhoodDiversity_le

/-- Complete graph `K_{ℓ + 1}` with a directed Hamiltonian path `0 → 1 → ... → ℓ`
(`paper.tex:582`). -/
def completeDirPathGraph (ℓ : ℕ) : MixedGraph (Fin (ℓ + 1)) where
  edgeGraph := SimpleGraph.fromRel fun i j ↦ i ≠ j ∧ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1
  arcGraph := { Adj := fun i j ↦ i.1 + 1 = j.1 }
  arc_loopless := isLoopless_iff.mpr fun _ h ↦ by omega
  disjoint_edge_arc {u v} he ha := by
    obtain ⟨_, ⟨_, h1, _⟩ | ⟨_, _, h2⟩⟩ := (SimpleGraph.fromRel_adj _ u v).mp he
    · exact h1 ha
    · exact h2 ha

theorem isAcyclic_completeDirPathGraph (ℓ : ℕ) : (completeDirPathGraph ℓ).IsAcyclic := by
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {a b : Fin (ℓ + 1)},
      Relation.TransGen (completeDirPathGraph ℓ).Arc a b → a.1 < b.1 := by
    intro a b h; induction h with
    | single hab => change _ + 1 = _ at hab; omega
    | tail _ hbc ih => change _ + 1 = _ at hbc; omega
  exact fun i hi ↦ Nat.lt_irrefl _ (hlt hi)

theorem underlyingGraph_completeDirPathGraph (ℓ : ℕ) :
    (completeDirPathGraph ℓ).underlyingGraph = ⊤ := by
  ext i j
  simp only [MixedGraph.underlyingGraph_adj, SimpleGraph.top_adj]
  constructor
  · rintro (he | ha | har)
    · exact he.ne
    · exact ha.ne
    · exact har.ne.symm
  · intro hne
    by_cases h1 : i.1 + 1 = j.1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : j.1 + 1 = i.1
      · exact Or.inr (Or.inr h2)
      · left
        change (SimpleGraph.fromRel _).Adj i j
        rw [SimpleGraph.fromRel_adj]
        exact ⟨hne, Or.inl ⟨hne, h1, h2⟩⟩

/-- **Proposition 5 (`\label{prop:ndm-ndu}`, `paper.tex:574–577`)**: for every finite mixed graph
`G`, `nd(G) ≤ mnd(G)`, and `mnd` strictly bounds `nd` (`nd` does not bound `mnd`). -/
theorem prop_ndm_ndu :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V),
      G.neighborhoodDiversity ≤ G.mixedNeighborhoodDiversity) ∧
    ParamStrictBounds mndParam ndParam := by
  refine ⟨fun G ↦ neighborhoodDiversity_le_mixedNeighborhoodDiversity G,
    ⟨id, Computable.id, fun G _ ↦ neighborhoodDiversity_le_mixedNeighborhoodDiversity G⟩, ?_⟩
  refine not_paramBounds_of_family (B := 1) fun ℓ ↦ ?_
  refine ⟨Fin (ℓ + 1), inferInstance, completeDirPathGraph ℓ,
    isAcyclic_completeDirPathGraph ℓ, ?_, ?_⟩
  · change (completeDirPathGraph ℓ).underlyingGraph.neighborhoodDiversity ≤ 1
    rw [underlyingGraph_completeDirPathGraph, SimpleGraph.neighborhoodDiversity_top_fin (by omega)]
  · -- Lift `dirPathCanonicalWalk ℓ` to `completeDirPathGraph ℓ` and apply Lemma 4:
    have hlift : ∀ {a b : Fin (ℓ + 1)} (p : (dirPathMixedGraph ℓ).DirWalk a b),
        ∃ q : (completeDirPathGraph ℓ).DirWalk a b, q.length = p.length := by
      intro a b p
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | cons h _ ih =>
          obtain ⟨q, hq⟩ := ih
          exact ⟨.cons (show (completeDirPathGraph ℓ).Arc _ _ from
              (dirPathMixedGraph_arc ℓ _ _).mp h) q,
            by rw [MixedGraph.DirWalk.length_cons, MixedGraph.DirWalk.length_cons, hq]⟩
    obtain ⟨q, hqlen⟩ := hlift (dirPathCanonicalWalk ℓ)
    have hpath := (isAcyclic_completeDirPathGraph ℓ).isDirPath q
    have hlem := lem_ndm_dir_path (isAcyclic_completeDirPathGraph ℓ) q hpath
    rw [hqlen, length_dirPathCanonicalWalk] at hlem
    change ℓ ≤ (completeDirPathGraph ℓ).mixedNeighborhoodDiversity
    omega

/-! ### 2. Proposition 6 (`prop:ndm-vc`, `paper.tex:587–590`) -/

/-- `mnd(G) ≤ vc(G) + 4 ^ vc(G)` for every finite acyclic mixed graph `G`
(`paper.tex:589, 591–593`). -/
theorem mixedNeighborhoodDiversity_le_vertexCoverNum_add_four_pow {V : Type*} [Finite V]
    (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.mixedNeighborhoodDiversity ≤ G.vertexCoverNum + 4 ^ G.vertexCoverNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC_enc, hC_cov⟩ := G.underlyingGraph.vertexCoverNum_exists
  let _ : Fintype C := Fintype.ofFinite C
  have hvc_eq : G.vertexCoverNum = Fintype.card C := by
    rw [MixedGraph.vertexCoverNum_eq_underlying, ← hC_enc, ← Set.ncard_def,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let sig (v : V) (c : C) : Fin 4 :=
    if G.Edge v c.1 then 1
    else if G.Arc c.1 v then 2
    else if G.Arc v c.1 then 3
    else 0
  let tag (v : V) : C ⊕ (C → Fin 4) :=
    if hv : v ∈ C then .inl ⟨v, hv⟩ else .inr (sig v)
  have htag_same : ∀ {u v : V}, tag u = tag v → G.SameMixedType u v := by
    intro u v htag
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · simp only [tag, hu, hv, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at htag
      subst htag; exact MixedGraph.SameMixedType.refl G u
    · simp only [tag, hu, hv, ↓reduceDIte, reduceCtorEq] at htag
    · simp only [tag, hu, hv, ↓reduceDIte, reduceCtorEq] at htag
    · simp only [tag, hu, hv, ↓reduceDIte, Sum.inr.injEq] at htag
      have hnot_out : ∀ {x y : V}, x ∉ C → y ∉ C → ¬ G.Edge x y ∧ ¬ G.Arc x y ∧ ¬ G.Arc y x := by
        intro x y hx hy
        refine ⟨fun h ↦ (hC_cov (Or.inl h)).elim hx hy,
          fun h ↦ (hC_cov (Or.inr (Or.inl h))).elim hx hy,
          fun h ↦ (hC_cov (Or.inr (Or.inr h))).elim hx hy⟩
      have hsig_eq : ∀ c : C, sig u c = sig v c := congrFun htag
      have hedge_c : ∀ c : C, G.Edge u c.1 ↔ G.Edge v c.1 := fun c ↦ by
        have h := hsig_eq c
        dsimp only [sig] at h
        by_cases h1 : G.Edge u c.1 <;> by_cases h2 : G.Edge v c.1
        · exact iff_of_true h1 h2
        · simp only [h1, h2, ↓reduceIte] at h
          split_ifs at h <;> exact absurd h (by decide)
        · simp only [h1, h2, ↓reduceIte] at h
          split_ifs at h <;> exact absurd h (by decide)
        · exact iff_of_false h1 h2
      have hin_c : ∀ c : C, G.Arc c.1 u ↔ G.Arc c.1 v := fun c ↦ by
        have h := hsig_eq c
        dsimp only [sig] at h
        by_cases he1 : G.Edge u c.1
        · have he2 := (hedge_c c).mp he1
          exact iff_of_false he1.not_arc_rev he2.not_arc_rev
        · have he2 : ¬ G.Edge v c.1 := fun h2 ↦ he1 ((hedge_c c).mpr h2)
          simp only [he1, he2, ↓reduceIte] at h
          by_cases ha1 : G.Arc c.1 u <;> by_cases ha2 : G.Arc c.1 v
          · exact iff_of_true ha1 ha2
          · simp only [ha1, ha2, ↓reduceIte] at h
            split_ifs at h <;> exact absurd h (by decide)
          · simp only [ha1, ha2, ↓reduceIte] at h
            split_ifs at h <;> exact absurd h (by decide)
          · exact iff_of_false ha1 ha2
      have hout_c : ∀ c : C, G.Arc u c.1 ↔ G.Arc v c.1 := fun c ↦ by
        have h := hsig_eq c
        dsimp only [sig] at h
        by_cases he1 : G.Edge u c.1
        · have he2 := (hedge_c c).mp he1
          exact iff_of_false he1.not_arc he2.not_arc
        · have he2 : ¬ G.Edge v c.1 := fun h2 ↦ he1 ((hedge_c c).mpr h2)
          by_cases hi1 : G.Arc c.1 u
          · have hi2 := (hin_c c).mp hi1
            exact iff_of_false (hG.not_arc_symm hi1) (hG.not_arc_symm hi2)
          · have hi2 : ¬ G.Arc c.1 v := fun h2 ↦ hi1 ((hin_c c).mpr h2)
            simp only [he1, he2, hi1, hi2, ↓reduceIte] at h
            by_cases ho1 : G.Arc u c.1 <;> by_cases ho2 : G.Arc v c.1
            · exact iff_of_true ho1 ho2
            · simp only [ho1, ho2, ↓reduceIte] at h; exact absurd h (by decide)
            · simp only [ho1, ho2, ↓reduceIte] at h; exact absurd h (by decide)
            · exact iff_of_false ho1 ho2
      refine ⟨?_, ?_, ?_⟩
      · ext w
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff]
        by_cases hw : w ∈ C
        · have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
          simp only [hwu, hwv, not_false_eq_true, and_true]
          exact hedge_c ⟨w, hw⟩
        · simp [(hnot_out hu hw).1, (hnot_out hv hw).1]
      · ext w
        simp only [MixedGraph.mem_inNeigh_iff]
        by_cases hw : w ∈ C
        · exact hin_c ⟨w, hw⟩
        · exact iff_of_false (hnot_out hu hw).2.2 (hnot_out hv hw).2.2
      · ext w
        simp only [MixedGraph.mem_outNeigh_iff]
        by_cases hw : w ∈ C
        · exact hout_c ⟨w, hw⟩
        · exact iff_of_false (hnot_out hu hw).2.1 (hnot_out hv hw).2.1
  -- `Quotient G.mixedTypeSetoid` embeds into `Set.range tag ⊆ C ⊕ (C → Fin 4)`:
  have _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
  let pick (q : Quotient G.mixedTypeSetoid) : C ⊕ (C → Fin 4) := tag q.out
  have hpick_inj : Injective pick := fun q₁ q₂ h ↦ by
    have hsame : G.SameMixedType q₁.out q₂.out := htag_same h
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound hsame
  have hle := Fintype.card_le_of_injective pick hpick_inj
  rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, ← hvc_eq,
    ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- **Proposition 6 (`\label{prop:ndm-vc}`, `paper.tex:587–590`)**: for every finite acyclic mixed
graph `G`, `mnd(G) ≤ vc(G) + 4 ^ vc(G)`, and `vc` strictly bounds `mnd`. -/
theorem prop_ndm_vc :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V), G.IsAcyclic →
      G.mixedNeighborhoodDiversity ≤ G.vertexCoverNum + 4 ^ G.vertexCoverNum) ∧
    ParamStrictBounds vcParam mndParam := by
  refine ⟨fun G hG ↦ mixedNeighborhoodDiversity_le_vertexCoverNum_add_four_pow G hG,
    ⟨fun k ↦ k + 4 ^ k,
      (Primrec.nat_add.comp Primrec.id (Primrec.nat_pow.comp (Primrec.const 4) Primrec.id)).to_comp,
      fun G hG ↦ mixedNeighborhoodDiversity_le_vertexCoverNum_add_four_pow G hG⟩, ?_⟩
  refine not_paramBounds_of_family (B := 1) fun ℓ ↦ ?_
  let G := MixedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin (ℓ + 1)))
  refine ⟨Fin (ℓ + 1), inferInstance, G, MixedGraph.isAcyclic_ofSimpleGraph _, ?_, ?_⟩
  · -- `mnd(K_{ℓ + 1}) = 1`:
    have hall : ∀ u v : Fin (ℓ + 1), G.SameMixedType u v := fun u v ↦ by
      refine ⟨?_, ?_, ?_⟩
      · ext w
        simp [G, MixedGraph.ofSimpleGraph_edge, SimpleGraph.top_adj]
        tauto
      · ext w; simp [G, MixedGraph.ofSimpleGraph_arc]
      · ext w; simp [G, MixedGraph.ofSimpleGraph_arc]
    have hsub : Subsingleton (Quotient G.mixedTypeSetoid) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun u v ↦ Quotient.sound (hall u v)⟩
    have _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
    change Nat.card (Quotient G.mixedTypeSetoid) ≤ 1
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  · -- `vc(K_{ℓ + 1}) = ℓ`:
    change ℓ ≤ G.vertexCoverNum
    rw [MixedGraph.vertexCoverNum_eq_underlying, MixedGraph.underlyingGraph_ofSimpleGraph,
      SimpleGraph.vertexCoverNum_top]
    simp

/-! ### 3. Proposition 8 (`prop:cwm-ndu-incomp`, `paper.tex:606–609, 1195–1199`) -/

/-- Every directed path `dirPathMixedGraph ℓ` has mixed clique-width at most `3`
(`paper.tex:503`). -/
theorem mixedCliqueWidth_dirPathMixedGraph_le_three (ℓ : ℕ) :
    (dirPathMixedGraph ℓ).mixedCliqueWidth ≤ 3 := by
  suffices ∀ m : ℕ, ∃ (e : MixedCwExpr 3) (eqv : e.Vertex ≃ Fin (m + 1)),
      (∀ x, e.label x = if eqv x = Fin.last m then 1 else 0) ∧
      (∀ x y, ¬ e.edgeRel x y) ∧
      (∀ x y, e.arcRel x y ↔ (eqv x).1 + 1 = (eqv y).1) by
    obtain ⟨e, eqv, _, he, ha⟩ := this ℓ
    exact MixedGraph.mixedCliqueWidth_le_iff.mpr
      ⟨e, eqv, fun x y ↦ ⟨fun h ↦ (he x y h).elim, fun h ↦ ((dirPathMixedGraph_edge ℓ _ _) h).elim⟩,
        fun x y ↦ (ha x y).trans (dirPathMixedGraph_arc ℓ _ _).symm⟩
  intro m
  induction m with
  | zero =>
    refine ⟨.vertex 1,
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ()
        left_inv := fun () ↦ rfl
        right_inv := fun i ↦ Fin.ext (by omega) },
      fun () ↦ by simp,
      fun () () h ↦ h,
      fun () () ↦ by simp⟩
  | succ m ih =>
    obtain ⟨e₀, eqv₀, hl₀, he₀, ha₀⟩ := ih
    let e' : MixedCwExpr 3 :=
      .relabel 2 1 (.relabel 1 0 (.arc 1 2 (by decide) (.union e₀ (.vertex 2))))
    let eqv' : (e₀.Vertex ⊕ Unit) ≃ Fin (m + 2) :=
      (eqv₀.sumCongr (Equiv.refl Unit)).trans
        { toFun := fun | .inl i => i.castSucc | .inr () => Fin.last (m + 1)
          invFun := Fin.lastCases (.inr ()) (fun i ↦ .inl i)
          left_inv := fun | .inl _ => by simp | .inr () => by simp
          right_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }
    have hlu_l : ∀ z : e₀.Vertex,
        (e₀.union (.vertex 2)).label (.inl z) = if eqv₀ z = Fin.last m then 1 else 0 := hl₀
    have hlu_r : (e₀.union (.vertex 2)).label (.inr ()) = 2 := rfl
    have heu_lr : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 2)).edgeRel (.inl z) (.inr ()) :=
      fun _ ↦ id
    have heu_rl : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 2)).edgeRel (.inr ()) (.inl z) :=
      fun _ ↦ id
    have heu_rr : ¬ (e₀.union (.vertex 2)).edgeRel (.inr ()) (.inr ()) := id
    have hau_ll : ∀ x y : e₀.Vertex,
        (e₀.union (.vertex 2)).arcRel (.inl x) (.inl y) ↔ (eqv₀ x).1 + 1 = (eqv₀ y).1 := ha₀
    have hau_lr : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 2)).arcRel (.inl z) (.inr ()) :=
      fun _ ↦ id
    have hau_rl : ∀ z : e₀.Vertex, ¬ (e₀.union (.vertex 2)).arcRel (.inr ()) (.inl z) :=
      fun _ ↦ id
    have hau_rr : ¬ (e₀.union (.vertex 2)).arcRel (.inr ()) (.inr ()) := id
    refine ⟨e', eqv', fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rcases x with x | ⟨⟩
      · have hne_last : eqv' (.inl x) ≠ Fin.last (m + 1) := by
          simp [eqv', Fin.castSucc_ne_last]
        simp only [e', MixedCwExpr.label_relabel, MixedCwExpr.label_arc, hlu_l x, hne_last,
          ↓reduceIte]
        by_cases hlast : eqv₀ x = Fin.last m <;> simp [hlast]
      · simp [e', eqv', hlu_r]
    · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · exact he₀ x y
      · simp [e', heu_lr x]
      · simp [e', heu_rl y]
      · simp [e', heu_rr]
    · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩
      · simp only [e', eqv', MixedCwExpr.arcRel_relabel, MixedCwExpr.arcRel_arc,
          hau_ll x y, hlu_l x, hlu_l y,
          Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_fn_mk, Fin.val_castSucc]
        split_ifs <;> simp
      · simp only [e', eqv', MixedCwExpr.arcRel_relabel, MixedCwExpr.arcRel_arc,
          hau_lr x, hlu_l x, hlu_r, false_or,
          Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
          Fin.val_castSucc, Fin.val_last]
        by_cases hlast : eqv₀ x = Fin.last m
        · simp [hlast]
        · have hne : (eqv₀ x).1 ≠ m := fun h ↦ hlast (Fin.ext h)
          have hlt := (eqv₀ x).2
          simp only [hlast, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, false_and, false_iff]
          omega
      · simp only [e', eqv', MixedCwExpr.arcRel_relabel, MixedCwExpr.arcRel_arc,
          hau_rl y, hlu_l y, hlu_r, false_or,
          Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk,
          Fin.val_castSucc, Fin.val_last]
        have hlt := (eqv₀ y).2
        simp only [show (2 : Fin 3) ≠ 1 by decide, false_and, false_iff]
        omega
      · simp [e', eqv', MixedCwExpr.arcRel_arc, hau_rr, hlu_r]

/-- For `ℓ ≥ 3`, the undirected path `(dirPathMixedGraph ℓ).underlyingGraph` has no twin pair, so
its neighborhood diversity equals `ℓ + 1`. -/
theorem neighborhoodDiversity_dirPathMixedGraph (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (dirPathMixedGraph ℓ).neighborhoodDiversity = ℓ + 1 := by
  let H := (dirPathMixedGraph ℓ).underlyingGraph
  have hadj : ∀ u v : Fin (ℓ + 1), H.Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := fun u v ↦ by
    simp [H, MixedGraph.underlyingGraph_adj]
  have hnot_twin : ¬ H.HasTwinPair := by
    rintro ⟨u, v, huv⟩
    rw [SimpleGraph.areTwins_iff] at huv
    obtain ⟨hne, hall⟩ := huv
    wlog hlt : u.1 < v.1 generalizing u v
    · exact this v u hne.symm (fun w h1 h2 ↦ (hall w h2 h1).symm)
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne).symm)
    by_cases hu0 : u.1 = 0
    · by_cases hv1 : v.1 = 1
      · let w : Fin (ℓ + 1) := ⟨2, by omega⟩
        have hiff := hall w (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
        have hvw : H.Adj v w := (hadj v w).mpr (Or.inl (by dsimp [w]; omega))
        have huw := hiff.mpr hvw
        rw [hadj] at huw; dsimp [w] at huw; omega
      · by_cases hv2 : v.1 = 2
        · let w : Fin (ℓ + 1) := ⟨3, by omega⟩
          have hiff := hall w (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
          have hvw : H.Adj v w := (hadj v w).mpr (Or.inl (by dsimp [w]; omega))
          have huw := hiff.mpr hvw
          rw [hadj] at huw; dsimp [w] at huw; omega
        · let w : Fin (ℓ + 1) := ⟨1, by omega⟩
          have hiff := hall w (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
          have huw : H.Adj u w := (hadj u w).mpr (Or.inl (by dsimp [w]; omega))
          have hvw := hiff.mp huw
          rw [hadj] at hvw; dsimp [w] at hvw; omega
    · let w : Fin (ℓ + 1) := ⟨u.1 - 1, by omega⟩
      have hiff := hall w (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
      have huw : H.Adj u w := (hadj u w).mpr (Or.inr (by dsimp [w]; omega))
      have hvw := hiff.mp huw
      rw [hadj] at hvw; dsimp [w] at hvw; omega
  change H.neighborhoodDiversity = ℓ + 1
  simpa [Fintype.card_fin] using
    SimpleGraph.neighborhoodDiversity_eq_card_of_not_hasTwinPair hnot_twin

/-- **Proposition 8 (`\label{prop:cwm-ndu-incomp}`, `paper.tex:606–609, 1195–1199`)**: `mcw` and
`nd` are incomparable parameters (`ParamIncomparable mcwParam ndParam`). -/
theorem prop_cwm_ndu_incomp : ParamIncomparable mcwParam ndParam := by
  constructor
  · -- `¬ ParamBounds mcwParam ndParam` via `dirPathMixedGraph (max ℓ 3)`:
    refine not_paramBounds_of_family (B := 3) fun ℓ ↦ ?_
    let m := max ℓ 3
    refine ⟨Fin (m + 1), inferInstance, dirPathMixedGraph m,
      isAcyclic_dirPathMixedGraph m, mixedCliqueWidth_dirPathMixedGraph_le_three m, ?_⟩
    change ℓ ≤ (dirPathMixedGraph m).neighborhoodDiversity
    rw [neighborhoodDiversity_dirPathMixedGraph m (le_max_right ℓ 3)]
    exact (le_max_left ℓ 3).trans (Nat.le_succ m)
  · -- `¬ ParamBounds ndParam mcwParam` via `gridCliqueMixedGraph (6 * max ℓ 1)`:
    refine not_paramBounds_of_family (B := 1) fun ℓ ↦ ?_
    let m := max ℓ 1
    refine ⟨Fin (6 * m) × Fin (6 * m), inferInstance, gridCliqueMixedGraph (6 * m),
      isAcyclic_gridCliqueMixedGraph (6 * m), ?_, ?_⟩
    · change (gridCliqueMixedGraph (6 * m)).underlyingGraph.neighborhoodDiversity ≤ 1
      rw [underlyingGraph_gridCliqueMixedGraph]
      exact SimpleGraph.hasNeighborhoodDiversity_one_top.neighborhoodDiversity_le
    · change ℓ ≤ (gridCliqueMixedGraph (6 * m)).mixedCliqueWidth
      calc ℓ ≤ m := le_max_left ℓ 1
        _ ≤ (gridGraph (6 * m)).cliqueWidth := le_cliqueWidth_gridGraph m (le_max_right ℓ 1)
        _ = (gridCliqueMixedGraph (6 * m)).arcSubgraph.cliqueWidth := by
            rw [MixedGraph.cliqueWidth_eq_underlying, arcSubgraph_underlying_gridCliqueMixedGraph]
        _ ≤ (gridCliqueMixedGraph (6 * m)).arcSubgraph.mixedCliqueWidth :=
            cliqueWidth_le_mixedCliqueWidth _
        _ ≤ (gridCliqueMixedGraph (6 * m)).mixedCliqueWidth :=
            mixedCliqueWidth_arcSubgraph_le _

/-! ### 4. Proposition 9 (`prop:param-tc-upper-bound`, `paper.tex:619–623, 1201–1208`) -/

/-- Treewidth lower bound for `completeBipartiteGraph (Fin ℓ) (Fin ℓ)`: every chordal supergraph
makes one side a clique, yielding a clique of size `ℓ + 1` (`paper.tex:1207`). -/
theorem le_treewidth_completeBipartiteGraph (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ℓ ≤ (completeBipartiteGraph (Fin ℓ) (Fin ℓ)).treewidth := by
  classical
  let K := completeBipartiteGraph (Fin ℓ) (Fin ℓ)
  let k := K.treewidth
  obtain ⟨H, hKH, hHchord, hHtw⟩ :=
    SimpleGraph.hasTreewidthLe_iff_exists_isChordal_supergraph.mp K.hasTreewidthLe_treewidth
  -- Either the left side `Fin ℓ` is a clique in `H` or the right side `Fin ℓ` is a clique in `H`:
  have hside_clique :
      (∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → H.Adj (.inl i₁) (.inl i₂)) ∨
      (∀ j₁ j₂ : Fin ℓ, j₁ ≠ j₂ → H.Adj (.inr j₁) (.inr j₂)) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨i₁, i₂, hi, hni⟩, ⟨j₁, j₂, hj, hnj⟩⟩ := hboth
    -- Construct an induced 4-cycle embedding `cycleGraph 4 ↪g H`, contradicting chordality:
    have hno4 := (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hHchord)
      4 (by omega)
    let f : Fin 4 → Fin ℓ ⊕ Fin ℓ
      | 0 => .inl i₁
      | 1 => .inr j₁
      | 2 => .inl i₂
      | 3 => .inr j₂
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [f, hi, hj, hi.symm, hj.symm] at hab ⊢
    have hemb : SimpleGraph.cycleGraph 4 ↪g H :=
      { toFun := f
        inj' := hfinj
        map_rel_iff' := fun {a b} ↦ by
          have e1 : H.Adj (.inl i₁) (.inr j₁) := hKH (Or.inl ⟨rfl, rfl⟩)
          have e2 : H.Adj (.inr j₁) (.inl i₂) := hKH (Or.inr ⟨rfl, rfl⟩)
          have e3 : H.Adj (.inl i₂) (.inr j₂) := hKH (Or.inl ⟨rfl, rfl⟩)
          have e4 : H.Adj (.inr j₂) (.inl i₁) := hKH (Or.inr ⟨rfl, rfl⟩)
          have hni' : ¬ H.Adj (.inl i₂) (.inl i₁) := fun h ↦ hni h.symm
          have hnj' : ¬ H.Adj (.inr j₂) (.inr j₁) := fun h ↦ hnj h.symm
          fin_cases a <;> fin_cases b <;>
            simp [f, SimpleGraph.cycleGraph_adj, e1, e2, e3, e4, e1.symm, e2.symm, e3.symm,
              e4.symm, hni, hnj, hni', hnj', show (-(2 : Fin 4)) ≠ 1 by decide,
              show (-(3 : Fin 4)) = 1 by decide] }
    exact hno4.false hemb
  let z₀ : Fin ℓ := ⟨0, hℓ⟩
  rcases hside_clique with hL | hR
  · let S : Finset (Fin ℓ ⊕ Fin ℓ) := insert (.inr z₀) (Finset.univ.map Function.Embedding.inl)
    have hcl : H.IsClique (S : Set (Fin ℓ ⊕ Fin ℓ)) := by
      intro x hx y hy hne
      simp only [S, Finset.coe_insert, Finset.coe_map, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range, Function.Embedding.inl_apply] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact (hne rfl).elim
      · exact hKH (Or.inr ⟨rfl, rfl⟩)
      · exact hKH (Or.inl ⟨rfl, rfl⟩)
      · exact hL i j fun hij ↦ hne (congrArg Sum.inl hij)
    have hcard : S.card = ℓ + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    have hle := hcl.card_le_cliqueNum.trans hHtw
    change ℓ ≤ K.treewidth; omega
  · let S : Finset (Fin ℓ ⊕ Fin ℓ) := insert (.inl z₀) (Finset.univ.map Function.Embedding.inr)
    have hcl : H.IsClique (S : Set (Fin ℓ ⊕ Fin ℓ)) := by
      intro x hx y hy hne
      simp only [S, Finset.coe_insert, Finset.coe_map, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range, Function.Embedding.inr_apply] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact (hne rfl).elim
      · exact hKH (Or.inl ⟨rfl, rfl⟩)
      · exact hKH (Or.inr ⟨rfl, rfl⟩)
      · exact hR i j fun hij ↦ hne (congrArg Sum.inr hij)
    have hcard : S.card = ℓ + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    have hle := hcl.card_le_cliqueNum.trans hHtw
    change ℓ ≤ K.treewidth; omega

/-- Treewidth is bounded above by `vertexCoverNum`, `treedepth`, `feedbackVertexNum + 1`, and
`pathwidth` on every finite simple graph (`paper.tex:1207`). -/
private theorem treewidth_le_vertexCoverNum {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.treewidth ≤ H.vertexCoverNum.toNat := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC_enc, hC_cov⟩ := H.vertexCoverNum_exists
  have hvc : H.vertexCoverNum.toNat = C.ncard := by rw [← hC_enc, Set.ncard_def]
  rw [hvc]
  -- Star tree decomposition on `Fin (Fintype.card V + 1)` with center bag `C` and leaf bags `C ∪
  -- {v}`:
  let m := Fintype.card V
  let eqV : Fin m ≃ V := (Fintype.equivFin V).symm
  let T : SimpleGraph (Fin (m + 1)) :=
    SimpleGraph.fromRel fun a b ↦ a = Fin.last m ∧ b ≠ Fin.last m
  let X : Fin (m + 1) → Set V :=
    Fin.lastCases C (fun i ↦ insert (eqV i) C)
  have hT_tree : T.IsTree := by
    refine ⟨⟨?_⟩, ?_⟩
    · intro u v
      have hreach_last : ∀ x : Fin (m + 1), T.Reachable x (Fin.last m) := fun x ↦ by
        by_cases hx : x = Fin.last m
        · subst hx; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ x (Fin.last m)).mpr
            ⟨hx, Or.inr ⟨rfl, hx⟩⟩)
      exact (hreach_last u).trans (hreach_last v).symm
    · intro u p hp
      -- In a star centered at `Fin.last m`, every edge touches `Fin.last m`, so no cycle exists:
      have hstep : ∀ {a b : Fin (m + 1)}, T.Adj a b →
          (a = Fin.last m ∧ b ≠ Fin.last m) ∨ (b = Fin.last m ∧ a ≠ Fin.last m) := by
        intro a b hab
        obtain ⟨hne, h | h⟩ := (SimpleGraph.fromRel_adj _ a b).mp hab
        · exact Or.inl h
        · exact Or.inr h
      -- Every cycle has length ≥ 3, hence visits `Fin.last m` at least twice in `p.support.tail`:
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ b _ hab p1 =>
        cases p1 with
        | nil => exact T.loopless.irrefl _ hab
        | @cons _ c _ hbc p2 =>
          cases p2 with
          | nil =>
            have hnd := hp.edges_nodup
            simp [SimpleGraph.Walk.edges, Sym2.eq_swap] at hnd
          | @cons _ d _ hcd p3 =>
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
              List.mem_cons, not_or] at hnd
            rcases hstep hab with ⟨hu, hb⟩ | ⟨hb, hu⟩
            · rcases hstep hbc with ⟨hb', _⟩ | ⟨hc, _⟩
              · exact hb hb'
              · have hu_c : c = u := hc.trans hu.symm
                rcases hstep hcd with ⟨_, hd⟩ | ⟨hd, hc'⟩
                · subst hu_c
                  have hmem_c : c ∈ p3.support := SimpleGraph.Walk.end_mem_support p3
                  exact hnd.2.1 (by cases p3 <;> simp_all)
                · exact hc' hc
            · rcases hstep hbc with ⟨_, hc⟩ | ⟨hc, hb'⟩
              · rcases hstep hcd with ⟨hc', _⟩ | ⟨hd, _⟩
                · exact hc hc'
                · exact hnd.1.2 (by
                    have hbd : b = d := hb.trans hd.symm
                    rw [hbd]; exact SimpleGraph.Walk.start_mem_support p3)
              · exact hb' hb
  have hTD : H.IsTreeDecompositionOfWidthLe T X C.ncard := by
    refine ⟨⟨hT_tree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨(eqV.symm v).castSucc, ?_⟩
      simp [X, eqV.apply_symm_apply]
    · intro u v huv
      rcases hC_cov huv with hu | hv
      · refine ⟨(eqV.symm v).castSucc, ?_, ?_⟩
        · simp [X, hu]
        · simp [X, eqV.apply_symm_apply]
      · refine ⟨(eqV.symm u).castSucc, ?_, ?_⟩
        · simp [X, eqV.apply_symm_apply]
        · simp [X, hv]
    · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      by_cases hvC : v ∈ C
      · have hlast : v ∈ X (Fin.last m) := by simp [X, hvC]
        have hr : ∀ t : {t | v ∈ X t}, (T.induce {t | v ∈ X t}).Reachable t ⟨Fin.last m,
          hlast⟩ := by
          intro ⟨t, ht⟩
          by_cases htl : t = Fin.last m
          · subst htl; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable
              (SimpleGraph.induce_adj.mpr
                ((SimpleGraph.fromRel_adj _ t (Fin.last m)).mpr ⟨htl, Or.inr ⟨rfl, htl⟩⟩))
        exact (hr ⟨t₁, ht₁⟩).trans (hr ⟨t₂, ht₂⟩).symm
      · have ht_eq : ∀ t : Fin (m + 1), v ∈ X t → t = (eqV.symm v).castSucc := by
          intro t ht
          refine Fin.lastCases ?_ (fun i ↦ ?_) t ht
          · intro h; simp only [X, Fin.lastCases_last] at h; exact (hvC h).elim
          · intro h; simp [X, hvC] at h
            exact congrArg Fin.castSucc
              (eqV.injective (by simpa [eqV.apply_symm_apply] using h.symm))
        have heq : (⟨t₁, ht₁⟩ : {t | v ∈ X t}) = ⟨t₂, ht₂⟩ :=
          Subtype.ext ((ht_eq t₁ ht₁).trans (ht_eq t₂ ht₂).symm)
        rw [heq]
    · refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · simp only [X, Fin.lastCases_last]
        exact ⟨C.toFinite, Nat.le_succ _⟩
      · simp only [X, Fin.lastCases_castSucc]
        exact ⟨(C.toFinite.insert _), Set.ncard_insert_le _ _⟩
  exact SimpleGraph.treewidth_le_iff.mpr ⟨m + 1, T, X, hTD⟩

private theorem treewidth_le_feedbackVertexNum_add_one {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.treewidth ≤ H.feedbackVertexNum.toNat + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS_enc, hS_fvs⟩ := H.feedbackVertexNum_exists
  have hfvs : H.feedbackVertexNum.toNat = S.ncard := by rw [← hS_enc, Set.ncard_def]
  rw [hfvs]
  have hacyc : (H.induce Sᶜ).IsAcyclic := (SimpleGraph.isFeedbackVertexSet_iff.mp hS_fvs)
  have htw1 : (H.induce Sᶜ).HasTreewidthLe 1 :=
    SimpleGraph.treewidth_le_iff.mp (SimpleGraph.treewidth_le_one_iff_isAcyclic.mpr hacyc)
  obtain ⟨m, T, X, ⟨hT, hcov, hedge, hfib⟩, hbags⟩ := htw1
  let X' : Fin m → Set V := fun t ↦ S ∪ Subtype.val '' X t
  have hTD : H.IsTreeDecompositionOfWidthLe T X' (S.ncard + 1) := by
    refine ⟨⟨hT, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X', Set.mem_union]
      by_cases hv : v ∈ S
      · have hne : Nonempty (Fin m) := hT.1.nonempty
        exact ⟨Classical.arbitrary _, Or.inl hv⟩
      · have hmem : (⟨v, hv⟩ : (Sᶜ : Set V)) ∈ ⋃ t, X t := by rw [hcov]; trivial
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hmem
        exact ⟨t, Or.inr ⟨⟨v, hv⟩, ht, rfl⟩⟩
    · intro u v huv
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · have _ : Nonempty (Fin m) := hT.1.nonempty
          exact ⟨Classical.arbitrary _, Or.inl hu, Or.inl hv⟩
        · have hmem : (⟨v, hv⟩ : (Sᶜ : Set V)) ∈ ⋃ t, X t := by rw [hcov]; trivial
          obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hmem
          exact ⟨t, Or.inl hu, Or.inr ⟨⟨v, hv⟩, ht, rfl⟩⟩
      · by_cases hv : v ∈ S
        · have hmem : (⟨u, hu⟩ : (Sᶜ : Set V)) ∈ ⋃ t, X t := by rw [hcov]; trivial
          obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hmem
          exact ⟨t, Or.inr ⟨⟨u, hu⟩, ht, rfl⟩, Or.inl hv⟩
        · obtain ⟨t, hut, hvt⟩ := hedge (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
          exact ⟨t, Or.inr ⟨⟨u, hu⟩, hut, rfl⟩, Or.inr ⟨⟨v, hv⟩, hvt, rfl⟩⟩
    · intro v
      by_cases hv : v ∈ S
      · have heq : {t : Fin m | v ∈ X' t} = Set.univ := by
          ext t; simp [X', hv]
        rw [heq]
        intro ⟨t₁, _⟩ ⟨t₂, _⟩
        obtain ⟨p⟩ := hT.1.preconnected t₁ t₂
        exact ⟨p.induce Set.univ fun _ _ ↦ trivial⟩
      · have heq : {t : Fin m | v ∈ X' t} = {t : Fin m | (⟨v, hv⟩ : (Sᶜ : Set V)) ∈ X t} := by
          ext t; simp only [Set.mem_ofPred_eq, X', Set.mem_union, hv, false_or, Set.mem_image]
          exact ⟨fun ⟨x, hx, hxv⟩ ↦ by
              have hxe : x = ⟨v, hv⟩ := Subtype.ext hxv
              rwa [← hxe],
            fun hx ↦ ⟨⟨v, hv⟩, hx, rfl⟩⟩
        rw [heq]
        exact hfib ⟨v, hv⟩
    · refine ⟨S.toFinite.union ((hbags t).1.image _), ?_⟩
      calc (S ∪ Subtype.val '' X t).ncard
          ≤ S.ncard + (Subtype.val '' X t).ncard := Set.ncard_union_le S _
        _ = S.ncard + (X t).ncard := by rw [Set.ncard_image_of_injective _ Subtype.val_injective]
        _ ≤ S.ncard + (1 + 1) := Nat.add_le_add_left (hbags t).2 _
  exact SimpleGraph.treewidth_le_iff.mpr ⟨m, T, X', hTD⟩

private theorem treewidth_le_treedepth {V : Type*} [Finite V] (H : SimpleGraph V) :
    H.treewidth ≤ MixedGraph.simpleGraphTreedepth H := by
  classical
  -- Construct a tree decomposition directly from the treedepth forest: each vertex `v` is a tree
  -- node whose bag is its ancestor set `ancSet v` (`≤ d` vertices), adding a dummy root joining
  -- all forest roots!
  let _ : Fintype V := Fintype.ofFinite V
  let d := MixedGraph.simpleGraphTreedepth H
  obtain ⟨parent, hf, hadj⟩ := exists_isTreedepthForestLe_simpleGraphTreedepth H
  -- In fact, the ancestor-comparability supergraph `H'` is chordal with `cliqueNum ≤ d`?
  -- Even simpler: direct `treewidth ≤ d` by induction on `d`? No, direct tree decomposition on
  -- `Option V` (`none` = super-root, `some v` = vertex `v`, bag `X (some v) = {u | IsParentAncestor
  -- parent u v}`, `X none = ∅`)!
  let ancSet (v : V) : Set V := {u : V | MixedGraph.IsParentAncestor parent u v}
  have hanc_card : ∀ v : V, (ancSet v).ncard ≤ d := by
    intro v
    have hsub : ancSet v ⊆ ⋃ i ∈ Finset.range d,
        (((fun o : Option V ↦ o.bind parent)^[i]) (some v)).toFinset := by
      intro u ⟨k, hk⟩
      have hkd : k < d := by
        by_contra hge
        have hstep : ∀ m ≥ d, ((fun o : Option V ↦ o.bind parent)^[m]) (some v) = none := by
          intro m hm
          have heq : m = (m - d) + d := by omega
          rw [heq, Function.iterate_add_apply, hf v]
          clear heq hm hk hge
          induction (m - d) with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
        rw [hstep k (Nat.le_of_not_lt hge)] at hk; cases hk
      simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_coe, Option.mem_toFinset]
      exact ⟨k, hkd, hk⟩
    have hfin : (ancSet v).Finite := Set.toFinite _
    let B : Finset V := (Finset.range d).biUnion fun i ↦
      (((fun o : Option V ↦ o.bind parent)^[i]) (some v)).toFinset
    have hsubB : ancSet v ⊆ (B : Set V) := by
      intro u hu
      have := hsub hu
      simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_coe, Option.mem_toFinset] at this
      obtain ⟨i, hi, hui⟩ := this
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
        by simpa using hui⟩)
    calc (ancSet v).ncard ≤ (B : Set V).ncard := Set.ncard_le_ncard hsubB B.finite_toSet
      _ = B.card := Set.ncard_coe_finset B
      _ ≤ ∑ i ∈ Finset.range d,
          ((((fun o : Option V ↦ o.bind parent)^[i]) (some v)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range d, 1 := Finset.sum_le_sum fun i _ ↦ by
          cases ((fun o : Option V ↦ o.bind parent)^[i]) (some v) <;> simp
      _ = d := by simp
  let I := Option V
  let parI (x : I) : Option I :=
    match x with
    | none => none
    | some v => some (parent v)
  let T : SimpleGraph I := SimpleGraph.fromRel fun a b ↦ parI a = some b
  let X : I → Set V := fun
    | none => ∅
    | some v => ancSet v
  have hT_tree : T.IsTree := by
    have hreach_root : ∀ x : I, T.Reachable x none := by
      intro x
      cases x with
      | none => exact SimpleGraph.Reachable.refl none
      | some v =>
        suffices ∀ (k : ℕ) (o : Option V),
            ((fun o : Option V ↦ o.bind parent)^[k]) o = none →
              T.Reachable o none from this d (some v) (hf v)
        intro k
        induction k with
        | zero => intro o ho; subst ho; exact SimpleGraph.Reachable.refl none
        | succ k ih =>
          intro o ho
          cases o with
          | none => exact SimpleGraph.Reachable.refl none
          | some w =>
            have hstep : T.Adj (some w) (parent w) := by
              rw [SimpleGraph.fromRel_adj]
              refine ⟨fun heq ↦ ?_, Or.inl rfl⟩
              -- `parent w = some w` would make `parent^[d] (some w) = some w ≠ none`!
              have hfix : ∀ t : ℕ, ((fun o : Option V ↦ o.bind parent)^[t]) (some w) = some w := by
                intro t; induction t with
                | zero => rfl
                | succ t iht => rw [Function.iterate_succ_apply', iht]; exact heq.symm
              have h0 := hf w; rw [hfix d] at h0; cases h0
            rw [Function.iterate_succ_apply] at ho
            exact hstep.reachable.trans (ih (parent w) ho)
    -- Acyclicity of `T`: define strict depth `dep : I → ℕ` such that `parI x = some y → dep y < dep
    -- x`!
    let dep (x : I) : ℕ :=
      match x with
      | none => 0
      | some v => (ancSet v).ncard
    have hanc_strict : ∀ (v u : V), parent v = some u → (ancSet u).ncard < (ancSet v).ncard := by
      intro v u hvu
      have hsub : ancSet u ⊂ ancSet v := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨fun z ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩, fun heq ↦ ?_⟩
        · rw [Function.iterate_succ_apply, show (some v).bind parent = some u from hvu]; exact hk
        · have hv_mem : v ∈ ancSet u := by rw [heq]; exact ⟨0, rfl⟩
          obtain ⟨k, hk⟩ := hv_mem
          have hcyc : ((fun o : Option V ↦ o.bind parent)^[k + 1]) (some v) = some v := by
            rw [Function.iterate_succ_apply, show (some v).bind parent = some u from hvu]; exact hk
          have hiter : ∀ m : ℕ, ((fun o : Option V ↦ o.bind parent)^[m * (k + 1)]) (some v) =
            some v := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ihm, hcyc]
          have hge : d ≤ d * (k + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos k)
          have hnone : ((fun o : Option V ↦ o.bind parent)^[d * (k + 1)]) (some v) = none := by
            have heq' : d * (k + 1) = (d * (k + 1) - d) + d := by omega
            rw [heq', Function.iterate_add_apply, hf v]
            clear heq' hge
            induction (d * (k + 1) - d) with
            | zero => rfl
            | succ t iht => rw [Function.iterate_succ_apply', iht]; rfl
          rw [hiter d] at hnone; cases hnone
      exact Set.ncard_lt_ncard hsub (Set.toFinite _)
    have hpar_dep : ∀ {a b : I}, parI a = some b → dep b < dep a := by
      intro a b hab
      cases a with
      | none => cases hab
      | some v =>
        simp only [parI, Option.some.injEq] at hab
        subst hab
        cases hpv : parent v with
        | none =>
          change 0 < (ancSet v).ncard
          exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, 0, rfl⟩
        | some u =>
          exact hanc_strict v u hpv
    have _ : Nonempty I := ⟨none⟩
    refine ⟨⟨fun u v ↦ (hreach_root u).trans (hreach_root v).symm⟩, fun u p hp ↦ ?_⟩
    -- Pick a vertex `x` on the cycle `p` with MAXIMUM `dep x`: both its cycle neighbors must have
    -- strictly smaller `dep`, so both equal `parI x`, contradicting distinctness of cycle
    -- neighbors!
    let S : Finset I := p.support.toFinset
    have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
    obtain ⟨x, hxS, hxmax⟩ := S.exists_max_image dep hSne
    have hrot_ex : ∃ (q : T.Walk x x), q.IsCycle ∧ ∀ z ∈ q.support, z ∈ p.support := by
      have hx_mem : x ∈ p.support := List.mem_toFinset.mp hxS
      refine ⟨p.rotate x hx_mem, (SimpleGraph.Walk.isCycle_rotate hx_mem).mpr hp, fun z hz ↦ ?_⟩
      have hsub := SimpleGraph.Walk.toSubgraph_rotate p hx_mem
      have hzv : z ∈ (p.rotate x hx_mem).toSubgraph.verts :=
        (p.rotate x hx_mem).mem_verts_toSubgraph.mpr hz
      rw [hsub] at hzv
      exact p.mem_verts_toSubgraph.mp hzv
    obtain ⟨q, hq_cyc, hq_sub⟩ := hrot_ex
    cases q with
    | nil => exact hq_cyc.ne_nil rfl
    | @cons _ b _ hxb q1 =>
      -- Also get the last step `c → x` of `q`:
      have hxb_par : parI x = some b := by
        obtain ⟨_, h1 | h2⟩ := (SimpleGraph.fromRel_adj _ x b).mp hxb
        · exact h1
        · have hlt := hpar_dep h2
          have hb_le := hxmax b (List.mem_toFinset.mpr (hq_sub b (by simp)))
          omega
      -- Use `q1.reverse` starting at `x` to get the other neighbor `c` of `x` on `q`:
      cases hrev : q1.reverse with
      | nil => exact T.loopless.irrefl x hxb
      | @cons _ c _ hxc q2 =>
        have hc_mem : c ∈ q1.support := by
          have : c ∈ q1.reverse.support := by rw [hrev]; simp
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        have hxc_par : parI x = some c := by
          obtain ⟨_, h1 | h2⟩ := (SimpleGraph.fromRel_adj _ x c).mp hxc
          · exact h1
          · have hlt := hpar_dep h2
            have hc_le := hxmax c (List.mem_toFinset.mpr (hq_sub c (List.mem_cons_of_mem _ hc_mem)))
            omega
        have hbc : b = c := Option.some.inj (hxb_par.symm.trans hxc_par)
        -- Then `s(x, b)` appears BOTH as the first edge and as the last edge of `q`, contradicting
        -- `edges_nodup`!
        have hedg_last : s(c, x) ∈ q1.edges := by
          have : s(x, c) ∈ q1.reverse.edges := by rw [hrev]; simp
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
          rwa [Sym2.eq_swap]
        have hnd_e := hq_cyc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
        rw [← hbc, Sym2.eq_swap] at hedg_last
        exact hnd_e.1 hedg_last
  -- Now reindex `T` from `I = Option V` to `Fin (Fintype.card I)` and verify
  -- `IsTreeDecompositionOfWidthLe`:
  let _ : Fintype I := inferInstance
  let eqI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let T' : SimpleGraph (Fin (Fintype.card I)) := T.comap eqI
  let isoT : T' ≃g T := { toEquiv := eqI, map_rel_iff' := Iff.rfl }
  have hTD_I : H.IsTreeDecomposition T X := by
    refine ⟨hT_tree, ?_, ?_, ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨some v, 0, rfl⟩
    · intro u v huv
      rcases hadj huv with h1 | h2
      · exact ⟨some v, h1, ⟨0, rfl⟩⟩
      · exact ⟨some u, ⟨0, rfl⟩, h2⟩
    · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      -- Every `t` with `v ∈ X t` is `some w` with `IsParentAncestor parent v w`, so walking upward
      -- from `some w` via `parent` stays in `{t | v ∈ X t}` until reaching `some v`!
      have hv_self : v ∈ X (some v) := ⟨0, rfl⟩
      have hreach_v : ∀ t : {t | v ∈ X t}, (T.induce {t | v ∈ X t}).Reachable t ⟨some v,
        hv_self⟩ := by
        rintro ⟨t, ht⟩
        cases t with
        | none => exact ht.elim
        | some w =>
          obtain ⟨k, hk⟩ := ht
          induction k generalizing w with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at hk
            subst hk; exact SimpleGraph.Reachable.refl _
          | succ k ih =>
            rw [Function.iterate_succ_apply] at hk
            dsimp only [Option.bind_some] at hk
            cases hpw : parent w with
            | none =>
              rw [hpw] at hk
              have hnone : ∀ t, ((fun o : Option V ↦ o.bind parent)^[t]) none = none := by
                intro t; induction t with
                | zero => rfl
                | succ t iht => rw [Function.iterate_succ_apply', iht]; rfl
              rw [hnone k] at hk; cases hk
            | some w' =>
              rw [hpw] at hk
              have hstep : T.Adj (some w) (some w') := by
                rw [SimpleGraph.fromRel_adj]
                refine ⟨fun heq ↦ ?_, Or.inl (by simp [parI, hpw])⟩
                have hww' : w = w' := Option.some.inj heq
                subst hww'
                have hfix : ∀ t, ((fun o : Option V ↦ o.bind parent)^[t]) (some w) = some w := by
                  intro t; induction t with
                  | zero => rfl
                  | succ t iht => rw [Function.iterate_succ_apply', iht]; exact hpw
                have h0 := hf w; rw [hfix d] at h0; cases h0
              have hw'_mem : v ∈ X (some w') := ⟨k, hk⟩
              exact (SimpleGraph.Adj.reachable (show (T.induce {t | v ∈ X t}).Adj
                ⟨some w, ⟨k + 1, by rw [Function.iterate_succ_apply, show (some w).bind parent =
                  some w' from hpw]; exact hk⟩⟩
                ⟨some w', hw'_mem⟩ from hstep)).trans (ih w' hk)
      exact (hreach_v ⟨t₁, ht₁⟩).trans (hreach_v ⟨t₂, ht₂⟩).symm
  have hTD' : H.IsTreeDecompositionOfWidthLe T' (X ∘ eqI) d := by
    refine ⟨hTD_I.comap_treeIso isoT, fun i ↦ ?_⟩
    cases h : eqI i with
    | none => simp [X, h]
    | some v =>
      rw [Function.comp_apply, h]
      exact ⟨Set.toFinite _, (hanc_card v).trans (Nat.le_succ d)⟩
  exact SimpleGraph.treewidth_le_iff.mpr ⟨Fintype.card I, T', X ∘ eqI, hTD'⟩

/-- Oriented star `K_{1, 2ℓ}` from `paper.tex:625, 1207`: vertices `u_i` (`Fin ℓ`), center `v`,
and `w_j` (`Fin ℓ`), with arcs `u_i → v` and `v → w_j`. -/
def orientedStarGraph (ℓ : ℕ) : MixedGraph (Fin ℓ ⊕ Unit ⊕ Fin ℓ) where
  edgeGraph := ⊥
  arcGraph :=
    { Adj := fun a b ↦
        (∃ i : Fin ℓ, a = .inl i ∧ b = .inr (.inl ())) ∨
        (∃ j : Fin ℓ, a = .inr (.inl ()) ∧ b = .inr (.inr j)) }
  arc_loopless := isLoopless_iff.mpr fun a h ↦ by
    rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> (rw [h1] at h2; cases h2)
  disjoint_edge_arc h := False.elim h

theorem isAcyclic_orientedStarGraph (ℓ : ℕ) : (orientedStarGraph ℓ).IsAcyclic := by
  let rank : Fin ℓ ⊕ Unit ⊕ Fin ℓ → ℕ
    | .inl _ => 0
    | .inr (.inl ()) => 1
    | .inr (.inr _) => 2
  rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
  have hlt : ∀ {a b}, Relation.TransGen (orientedStarGraph ℓ).Arc a b → rank a < rank b := by
    intro a b h; induction h with
    | single hab =>
        rcases hab with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> dsimp [rank] <;> omega
    | tail _ hbc ih =>
        rcases hbc with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> dsimp [rank] at ih ⊢ <;> omega
  exact fun x hx ↦ Nat.lt_irrefl _ (hlt hx)

private theorem param_le_transitiveClosure {V : Type*} [Finite V] (G : MixedGraph V) :
    G.vertexCoverNum ≤ G.transitiveClosure.vertexCoverNum ∧
    G.treedepth ≤ G.transitiveClosure.treedepth ∧
    G.feedbackVertexNum ≤ G.transitiveClosure.feedbackVertexNum ∧
    G.pathwidth ≤ G.transitiveClosure.pathwidth ∧
    G.treewidth ≤ G.transitiveClosure.treewidth := by
  have hle := G.underlyingGraph_le_transitiveClosure
  refine ⟨?_, ?_, ?_, SimpleGraph.pathwidth_mono hle, SimpleGraph.treewidth_mono hle⟩
  · exact ENat.toNat_le_toNat (SimpleGraph.vertexCoverNum_mono hle)
      SimpleGraph.vertexCoverNum_ne_top_of_finite
  · obtain ⟨parent, hf, hadj⟩ :=
      exists_isTreedepthForestLe_simpleGraphTreedepth G.transitiveClosure.underlyingGraph
    exact simpleGraphTreedepth_le_iff.mpr ⟨parent, hf, fun u v huv ↦ hadj (hle huv)⟩
  · exact ENat.toNat_le_toNat (SimpleGraph.feedbackVertexNum_mono hle)
      SimpleGraph.feedbackVertexNum_ne_top_of_finite

/-- **Proposition 9 (`\label{prop:param-tc-upper-bound}`, `paper.tex:619–623, 1201–1208`)**: for
every `α ∈ {vc, td, fvs, pw, tw}`, `α(G) ≤ α(G⁺)` for all finite acyclic mixed graphs `G`, and
`α⁺` strictly bounds `α` (`α` does not bound `α⁺`). -/
theorem prop_param_tc_upper_bound :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V),
      G.vertexCoverNum ≤ G.transitiveClosure.vertexCoverNum ∧
      G.treedepth ≤ G.transitiveClosure.treedepth ∧
      G.feedbackVertexNum ≤ G.transitiveClosure.feedbackVertexNum ∧
      G.pathwidth ≤ G.transitiveClosure.pathwidth ∧
      G.treewidth ≤ G.transitiveClosure.treewidth) ∧
    ParamStrictBounds (tcParam vcParam) vcParam ∧
    ParamStrictBounds (tcParam tdParam) tdParam ∧
    ParamStrictBounds (tcParam fvsParam) fvsParam ∧
    ParamStrictBounds (tcParam pwParam) pwParam ∧
    ParamStrictBounds (tcParam twParam) twParam := by
  -- Shared lower bound on `orientedStarGraph m`: `vc ≤ 1, td ≤ 2, fvs ≤ 1, pw ≤ 1, tw ≤ 1`
  -- while `tw⁺ ≥ m`:
  have hstar_tw_tc : ∀ m : ℕ, 1 ≤ m → m ≤ (orientedStarGraph m).transitiveClosure.treewidth := by
    intro m hm
    let G := orientedStarGraph m
    let rank : Fin m ⊕ Unit ⊕ Fin m → ℕ
      | .inl _ => 0
      | .inr (.inl ()) => 1
      | .inr (.inr _) => 2
    have hrank : ∀ {x y}, Relation.TransGen G.Arc x y → rank x < rank y := by
      intro x y h; induction h with
      | single hab =>
          rcases hab with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> dsimp [rank] <;> omega
      | tail _ hbc ih =>
          rcases hbc with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> dsimp [rank] at ih ⊢ <;> omega
    let emb : completeBipartiteGraph (Fin m) (Fin m) ↪g G.transitiveClosure.underlyingGraph :=
      { toFun := fun | .inl i => .inl i | .inr j => .inr (.inr j)
        inj' := fun a b h ↦ by cases a <;> cases b <;> simp_all
        map_rel_iff' := fun {a b} ↦ by
          rcases a with i | i <;> rcases b with j | j
          · constructor
            · intro h
              rw [MixedGraph.underlyingGraph_adj, MixedGraph.transitiveClosure_edge,
                MixedGraph.transitiveClosure_arc, MixedGraph.transitiveClosure_arc] at h
              rcases h with h | ⟨_, htr⟩ | ⟨_, htr⟩
              · exact False.elim h.1
              · exact (Nat.lt_irrefl 0 (hrank htr)).elim
              · exact (Nat.lt_irrefl 0 (hrank htr)).elim
            · intro h; simp [completeBipartiteGraph] at h
          · constructor
            · intro _; simp [completeBipartiteGraph]
            · intro _
              rw [MixedGraph.underlyingGraph_adj, MixedGraph.transitiveClosure_arc]
              exact Or.inr (Or.inl ⟨by simp, Relation.TransGen.head (Or.inl ⟨i, rfl, rfl⟩)
                (.single (Or.inr ⟨j, rfl, rfl⟩))⟩)
          · constructor
            · intro _; simp [completeBipartiteGraph]
            · intro _
              rw [MixedGraph.underlyingGraph_adj, MixedGraph.transitiveClosure_arc]
              exact Or.inr (Or.inr ⟨by simp, Relation.TransGen.head (Or.inl ⟨j, rfl, rfl⟩)
                (.single (Or.inr ⟨i, rfl, rfl⟩))⟩)
          · constructor
            · intro h
              rw [MixedGraph.underlyingGraph_adj, MixedGraph.transitiveClosure_edge,
                MixedGraph.transitiveClosure_arc, MixedGraph.transitiveClosure_arc] at h
              rcases h with h | ⟨_, htr⟩ | ⟨_, htr⟩
              · exact False.elim h.1
              · exact (Nat.lt_irrefl 2 (hrank htr)).elim
              · exact (Nat.lt_irrefl 2 (hrank htr)).elim
            · intro h; simp [completeBipartiteGraph] at h }
    have htw_emb : (completeBipartiteGraph (Fin m) (Fin m)).treewidth ≤
        G.transitiveClosure.underlyingGraph.treewidth := by
      obtain ⟨k_t, T, X, ⟨hT, hcov, hedge, hfib⟩, hbags⟩ :=
        G.transitiveClosure.underlyingGraph.hasTreewidthLe_treewidth
      refine SimpleGraph.treewidth_le_iff.mpr ⟨k_t, T, fun t ↦ emb ⁻¹' X t, ⟨hT, ?_, ?_, ?_⟩,
        fun t ↦ ?_⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        have : emb x ∈ ⋃ t, X t := by rw [hcov]; trivial
        exact Set.mem_iUnion.mp this
      · intro a b hab
        obtain ⟨t, ht1, ht2⟩ := hedge (emb.map_rel_iff.mpr hab)
        exact ⟨t, ht1, ht2⟩
      · intro x; exact hfib (emb x)
      · refine ⟨(hbags t).1.preimage emb.injective.injOn, ?_⟩
        calc (emb ⁻¹' X t).ncard = (emb '' (emb ⁻¹' X t)).ncard :=
              (Set.ncard_image_of_injective _ emb.injective).symm
          _ ≤ (X t).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hbags t).1
          _ ≤ _ := (hbags t).2
    exact (le_treewidth_completeBipartiteGraph m hm).trans htw_emb
  have hstar_vc : ∀ m : ℕ, (orientedStarGraph m).vertexCoverNum ≤ 1 := by
    intro m
    let center : Fin m ⊕ Unit ⊕ Fin m := .inr (.inl ())
    have hcov : (orientedStarGraph m).underlyingGraph.IsVertexCover {center} := by
      intro a b hab
      rw [MixedGraph.underlyingGraph_adj] at hab
      rcases hab with h | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact False.elim h
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hle := hcov.vertexCoverNum_le
    rw [Set.encard_singleton] at hle
    exact ENat.toNat_le_of_le_natCast hle
  have hstar_td : ∀ m : ℕ, (orientedStarGraph m).treedepth ≤ 2 := by
    intro m
    let center : Fin m ⊕ Unit ⊕ Fin m := .inr (.inl ())
    let par : Fin m ⊕ Unit ⊕ Fin m → Option (Fin m ⊕ Unit ⊕ Fin m)
      | .inr (.inl ()) => none
      | _ => some center
    refine simpleGraphTreedepth_le_iff.mpr ⟨par, fun x ↦ ?_, fun a b hab ↦ ?_⟩
    · cases x with
      | inl _ => rfl
      | inr y => cases y <;> rfl
    · rw [MixedGraph.underlyingGraph_adj] at hab
      rcases hab with h | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact False.elim h
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
  have hstar_fvs : ∀ m : ℕ, (orientedStarGraph m).feedbackVertexNum ≤ 1 := by
    intro m
    let center : Fin m ⊕ Unit ⊕ Fin m := .inr (.inl ())
    have hcov : (orientedStarGraph m).underlyingGraph.IsVertexCover {center} := by
      intro a b hab
      rw [MixedGraph.underlyingGraph_adj] at hab
      rcases hab with h | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact False.elim h
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hfvs := SimpleGraph.IsFeedbackVertexSet.of_isVertexCover hcov
    have hle := hfvs.feedbackVertexNum_le
    rw [Set.encard_singleton] at hle
    exact ENat.toNat_le_of_le_natCast hle
  have hstar_pw : ∀ m : ℕ, (orientedStarGraph m).pathwidth ≤ 1 := by
    intro m
    let V := Fin m ⊕ Unit ⊕ Fin m
    let center : V := .inr (.inl ())
    let n := Fintype.card V
    let eqV : Fin n ≃ V := (Fintype.equivFin V).symm
    let X : Fin (n + 1) → Set V := Fin.lastCases {center} (fun i ↦ {center, eqV i})
    refine SimpleGraph.pathwidth_le_iff.mpr ⟨n + 1, X, ⟨Nat.succ_pos n, ?_, ?_, ?_⟩, fun i ↦ ?_⟩
    · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨(eqV.symm v).castSucc, ?_⟩
      simp [X, eqV.apply_symm_apply]
    · intro a b hab
      rw [MixedGraph.underlyingGraph_adj] at hab
      rcases hab with h | (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) | (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
      · exact False.elim h
      · exact ⟨(eqV.symm (.inl i)).castSucc, by simp [X, eqV.apply_symm_apply], by simp [X, center]⟩
      · exact ⟨(eqV.symm (.inr (.inr j))).castSucc, by simp [X, center], by simp [X,
        eqV.apply_symm_apply]⟩
      · exact ⟨(eqV.symm (.inl i)).castSucc, by simp [X, center], by simp [X, eqV.apply_symm_apply]⟩
      · exact ⟨(eqV.symm (.inr (.inr j))).castSucc, by simp [X, eqV.apply_symm_apply], by simp [X,
        center]⟩
    · intro i j l hij hjl x ⟨hxi, hxl⟩
      by_cases hxc : x = center
      · subst hxc; refine Fin.lastCases (by simp [X]) (fun _ ↦ by simp [X]) j
      · have hne_il : i ≠ l → False := by
          intro hne
          have h1 : ∀ t : Fin (n + 1), x ∈ X t → t = (eqV.symm x).castSucc := by
            intro t ht
            refine Fin.lastCases ?_ (fun a ↦ ?_) t ht
            · intro h; simp [X, hxc] at h
            · intro h; simp [X, hxc] at h
              exact congrArg Fin.castSucc
                (eqV.injective (by simpa [eqV.apply_symm_apply] using h.symm))
          exact hne ((h1 i hxi).trans (h1 l hxl).symm)
        have heq_il : i = l := by_contra hne_il
        have heq_ij : i = j := le_antisymm hij (heq_il ▸ hjl)
        exact heq_ij ▸ hxi
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · simp only [X, Fin.lastCases_last]
        exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]; omega⟩
      · simp only [X, Fin.lastCases_castSucc]
        exact ⟨(Set.finite_singleton _).insert _, (Set.ncard_insert_le _ _).trans
          (by rw [Set.ncard_singleton])⟩
  refine ⟨fun G ↦ param_le_transitiveClosure G,
    ⟨⟨id, Computable.id, fun G _ ↦ (param_le_transitiveClosure G).1⟩,
      not_paramBounds_of_family (B := 1) fun ℓ ↦
      ⟨_, inferInstance, orientedStarGraph (max ℓ 1), isAcyclic_orientedStarGraph _,
        hstar_vc _, (le_max_left ℓ 1).trans ((hstar_tw_tc _ (le_max_right ℓ 1)).trans
          (treewidth_le_vertexCoverNum _))⟩⟩,
    ⟨⟨id, Computable.id, fun G _ ↦ (param_le_transitiveClosure G).2.1⟩,
      not_paramBounds_of_family (B := 2) fun ℓ ↦
      ⟨_, inferInstance, orientedStarGraph (max ℓ 1), isAcyclic_orientedStarGraph _,
        hstar_td _, (le_max_left ℓ 1).trans ((hstar_tw_tc _ (le_max_right ℓ 1)).trans
          (treewidth_le_treedepth _))⟩⟩,
    ⟨⟨id, Computable.id, fun G _ ↦ (param_le_transitiveClosure G).2.2.1⟩,
      not_paramBounds_of_family (B := 1) fun ℓ ↦
      ⟨_, inferInstance, orientedStarGraph (ℓ + 1), isAcyclic_orientedStarGraph _,
        hstar_fvs _, by
          have h1 := hstar_tw_tc (ℓ + 1) (Nat.succ_pos ℓ)
          have h2 := treewidth_le_feedbackVertexNum_add_one
            (orientedStarGraph (ℓ + 1)).transitiveClosure.underlyingGraph
          change ℓ ≤ (orientedStarGraph (ℓ + 1)).transitiveClosure.feedbackVertexNum
          rw [MixedGraph.treewidth_eq_underlying] at h1
          rw [MixedGraph.feedbackVertexNum_eq_underlying]
          omega⟩⟩,
    ⟨⟨id, Computable.id, fun G _ ↦ (param_le_transitiveClosure G).2.2.2.1⟩,
      not_paramBounds_of_family (B := 1) fun ℓ ↦
      ⟨_, inferInstance, orientedStarGraph (max ℓ 1), isAcyclic_orientedStarGraph _,
        hstar_pw _, (le_max_left ℓ 1).trans ((hstar_tw_tc _ (le_max_right ℓ 1)).trans
          (SimpleGraph.treewidth_le_pathwidth _))⟩⟩,
    ⟨⟨id, Computable.id, fun G _ ↦ (param_le_transitiveClosure G).2.2.2.2⟩,
      not_paramBounds_of_family (B := 1) fun ℓ ↦
      ⟨_, inferInstance, orientedStarGraph (max ℓ 1), isAcyclic_orientedStarGraph _,
        (SimpleGraph.treewidth_le_pathwidth _).trans (hstar_pw _),
        (le_max_left ℓ 1).trans (hstar_tw_tc _ (le_max_right ℓ 1))⟩⟩⟩


end Papers.arxiv_2604_15274
