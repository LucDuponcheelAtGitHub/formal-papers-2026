module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "The Class
   Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two", arXiv:2609.02389 (v1),
   https://arxiv.org/abs/2609.02389. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02389.DegreeBookkeeping
public import Papers.arxiv_2609_02389.FlipSurgery

/-!
# The Two-Parent Lemma, Flip Degree Shifts, and Two-Candidate Reduction

This module formalizes the two-parent lemma, the degree changes under
a diagonal flip, and the one-card / two-card identification reductions for maximal planar graphs
(`arXiv:2609.02389v1`, under standard Lean axioms):

* Deleting any flippable edge `d.edge` from a maximal planar graph `G` yields a
  `3`-vertex-connected graph `G.deleteEdges {d.edge}`
  (`isVertexConnected_three_deleteEdges_of_isFlippableDart`).
* By Whitney's uniqueness theorem
  (`SimpleGraph.RotationMap.IsSpherical.eq_or_eq_reverse_of_threeConnected`) together with the
  length-`4`/length-`3` face-cycle characterization of `deleteEdgeMap`, every maximal-planar
  parent of `G.deleteEdges {d.edge}` is isomorphic either to `G` or to `flipGraph M d`
  (`exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent`, `two_parent_lemma`).
* If `flipGraph M d ≃g G` then the single card `G.deleteEdges {d.edge}` identifies `G`, and any
  second edge card of `G` whose multiplicity exceeds its multiplicity in `edgeDeck (flipGraph M d)`
  identifies `G` within two cards (`identifiesWithinM_pair_of_count_lt`).
* Exact vertex-degree formulas for `flipGraph M d` (`vdeg_flipGraph_fst`, `vdeg_flipGraph_snd`,
  `vdeg_flipGraph_faceOpp`, `vdeg_flipGraph_faceOpp_symm`, `vdeg_flipGraph_of_ne`).

## Main declarations

* `Papers.arxiv_2609_02389.isVertexConnected_three_deleteEdges_of_isFlippableDart`
* `Papers.arxiv_2609_02389.exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent`
* `Papers.arxiv_2609_02389.two_parent_lemma`
* `Papers.arxiv_2609_02389.identifiesWithinM_singleton_of_iso_flipGraph`
* `Papers.arxiv_2609_02389.identifiesWithinM_pair_of_count_lt`
* `Papers.arxiv_2609_02389.vdeg_flipGraph_fst`, `Papers.arxiv_2609_02389.vdeg_flipGraph_snd`,
  `Papers.arxiv_2609_02389.vdeg_flipGraph_faceOpp`,
  `Papers.arxiv_2609_02389.vdeg_flipGraph_faceOpp_symm`,
  `Papers.arxiv_2609_02389.vdeg_flipGraph_of_ne`

## Source correspondence

Formalizes  (Section 3) and its full proof in  of
`maximal_planar_edge_reconstruction_v2.tex` (`arXiv:2609.02389v1`),
together with the two-candidate reduction and flip degree formulas used in Sections 4--5 and
Appendices D--E.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_02389

open Equiv Equiv.Perm SimpleGraph

universe u v

section TwoParent

variable {V : Type u} {W : Type v}

private lemma reachable_induce_of_subset_adj {α : Type*} {G₁ G₂ : SimpleGraph α}
    (hpre : G₁.Preconnected) (hle : ∀ a b : α, G₁.Adj a b → G₂.Adj a b) :
    G₂.Preconnected := by
  intro a b
  obtain ⟨w⟩ := hpre a b
  exact ⟨w.map ⟨id, fun {p q} hpq ↦ hle p q hpq⟩⟩

/-- Deleting a flippable edge `d.edge` from a maximal planar graph `G` yields a `3`-vertex-connected
graph. -/
theorem isVertexConnected_three_deleteEdges_of_isFlippableDart [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d : G.Dart} (hf : IsFlippableDart M d) :
    (G.deleteEdges {d.edge}).IsVertexConnected 3 := by
  have hV : 4 ≤ Nat.card V := hf.four_le_natCard hG
  have hG3 : G.IsVertexConnected 3 := isVertexConnected_three_of_isMaximalPlanarGraph hV hG
  have hH : (flipGraph M d).IsMaximalPlanarGraph := isMaximalPlanarGraph_flipGraph hG hM hf
  have hH3 : (flipGraph M d).IsVertexConnected 3 :=
    isVertexConnected_three_of_isMaximalPlanarGraph hV hH
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hV, fun S hS ↦ ?_⟩
  have hG_pre : (G.induce Sᶜ).Preconnected := (SimpleGraph.isVertexConnected_iff.mp hG3).2 hS
  have hH_pre : ((flipGraph M d).induce Sᶜ).Preconnected :=
    (SimpleGraph.isVertexConnected_iff.mp hH3).2 hS
  let C := G.deleteEdges {d.edge}
  let x := faceOpp M d
  by_cases hxS : x ∈ S
  · refine reachable_induce_of_subset_adj hH_pre fun a b hab ↦ ?_
    change (flipGraph M d).Adj a.1 b.1 at hab
    rw [flipGraph_adj_iff hf] at hab
    rcases hab with ⟨hadj, hne⟩ | ⟨ha, _⟩ | ⟨_, hb⟩
    · exact SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩
    · exact absurd (ha ▸ hxS) a.2
    · exact absurd (hb ▸ hxS) b.2
  · by_cases huvS : d.fst ∈ S ∨ d.snd ∈ S
    · refine reachable_induce_of_subset_adj hG_pre fun a b hab ↦ ?_
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun heq ↦ ?_⟩
      change s(a.1, b.1) = s(d.fst, d.snd) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases huvS with h1 | h2
      · exact a.2 (ha ▸ h1)
      · exact b.2 (hb ▸ h2)
      · exact b.2 (hb ▸ h1)
      · exact a.2 (ha ▸ h2)
    · rw [not_or] at huvS
      let u' : (Sᶜ : Set V) := ⟨d.fst, huvS.1⟩
      let x' : (Sᶜ : Set V) := ⟨x, hxS⟩
      let v' : (Sᶜ : Set V) := ⟨d.snd, huvS.2⟩
      have hux_adj : (C.induce Sᶜ).Adj u' x' :=
        SimpleGraph.deleteEdges_adj.mpr ⟨(faceOpp_adj_fst hG hM d).symm, fun hmem ↦ by
          rw [Set.mem_singleton_iff] at hmem
          change s(d.fst, x) = s(d.fst, d.snd) at hmem
          rw [Sym2.eq_iff] at hmem
          rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact faceOpp_ne_snd M d h2
          · exact faceOpp_ne_fst hG hM d h2⟩
      have hxv_adj : (C.induce Sᶜ).Adj x' v' :=
        SimpleGraph.deleteEdges_adj.mpr ⟨(faceOpp_adj_snd M d).symm, fun hmem ↦ by
          rw [Set.mem_singleton_iff] at hmem
          change s(x, d.snd) = s(d.fst, d.snd) at hmem
          rw [Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact faceOpp_ne_fst hG hM d h1
          · exact d.adj.ne h2.symm⟩
      have huv_reach : (C.induce Sᶜ).Reachable u' v' :=
        hux_adj.reachable.trans hxv_adj.reachable
      have hadj_reach : ∀ {p q : (Sᶜ : Set V)},
          (G.induce Sᶜ).Adj p q → (C.induce Sᶜ).Reachable p q := by
        intro p q hpq
        by_cases he : s(p.1, q.1) = d.edge
        · change s(p.1, q.1) = s(d.fst, d.snd) at he
          rw [Sym2.eq_iff] at he
          rcases he with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have hpu : p = u' := Subtype.ext hp
            have hqv : q = v' := Subtype.ext hq
            subst hpu hqv
            exact huv_reach
          · have hpv : p = v' := Subtype.ext hp
            have hqu : q = u' := Subtype.ext hq
            subst hpv hqu
            exact huv_reach.symm
        · exact Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hpq, he⟩)
      intro a b
      obtain ⟨w⟩ := hG_pre a b
      induction w with
      | nil => exact Reachable.refl _
      | cons hpq _ ih => exact (hadj_reach hpq).trans ih

private lemma minimalPeriod_permCongr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod (e.permCongr σ : β → β) (e x) =
      Function.minimalPeriod (σ : α → α) x := by
  have hiter : ∀ k : ℕ, ((e.permCongr σ : β → β)^[k]) (e x) = e ((σ^[k]) x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
  have hper1 : e x ∈ Function.periodicPts (e.permCongr σ : β → β) :=
    (e.permCongr σ).injective.mem_periodicPts (e x)
  have hper2 : x ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts x
  have hpos1 : 0 < Function.minimalPeriod (e.permCongr σ : β → β) (e x) :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper1
  have hpos2 : 0 < Function.minimalPeriod (σ : α → α) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper2
  have hpt1 : Function.IsPeriodicPt (σ : α → α)
      (Function.minimalPeriod (e.permCongr σ : β → β) (e x)) x := by
    apply e.injective
    rw [← hiter]
    exact Function.isPeriodicPt_minimalPeriod (e.permCongr σ : β → β) (e x)
  have hpt2 : Function.IsPeriodicPt (e.permCongr σ : β → β)
      (Function.minimalPeriod (σ : α → α) x) (e x) := by
    change ((e.permCongr σ : β → β)^[Function.minimalPeriod (σ : α → α) x]) (e x) = e x
    rw [hiter, Function.isPeriodicPt_minimalPeriod (σ : α → α) x]
  exact Nat.le_antisymm
    (Function.IsPeriodicPt.minimalPeriod_le hpos2 hpt2)
    (Function.IsPeriodicPt.minimalPeriod_le hpos1 hpt1)

private lemma perm_inv_iterate_apply {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (z : α) :
    (σ^[k]) (((σ⁻¹ : Equiv.Perm α)^[k]) z) = z ∧
      ((σ⁻¹ : Equiv.Perm α)^[k]) ((σ^[k]) z) = z := by
  induction k generalizing z with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply, (ih (σ⁻¹ z)).1]
      exact Equiv.apply_symm_apply σ z
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply, (ih (σ z)).2]
      exact Equiv.symm_apply_apply σ z

private lemma minimalPeriod_reverse_facePerm [Finite V] {G : SimpleGraph V}
    (M : RotationMap G) (w : G.Dart) :
    let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    Function.minimalPeriod M.reverse.facePerm w = Function.minimalPeriod M.facePerm w.symm := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hstep : ∀ z : G.Dart, M.reverse.facePerm z = (M.facePerm⁻¹ z.symm).symm := by
    intro z
    rw [M.facePerm_reverse_eq_conj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rfl
  have hiter : ∀ k : ℕ, (M.reverse.facePerm^[k]) w =
      (((M.facePerm⁻¹ : Equiv.Perm G.Dart)^[k]) w.symm).symm := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep, Dart.symm_symm]
  have hper1 : w ∈ Function.periodicPts (M.reverse.facePerm : G.Dart → G.Dart) :=
    M.reverse.facePerm.injective.mem_periodicPts w
  have hper2 : w.symm ∈ Function.periodicPts (M.facePerm : G.Dart → G.Dart) :=
    M.facePerm.injective.mem_periodicPts w.symm
  have hpos1 : 0 < Function.minimalPeriod M.reverse.facePerm w :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper1
  have hpos2 : 0 < Function.minimalPeriod M.facePerm w.symm :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper2
  have hpt1 : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart)
      (Function.minimalPeriod M.reverse.facePerm w) w.symm := by
    change (M.facePerm^[Function.minimalPeriod M.reverse.facePerm w]) w.symm = w.symm
    have hm : (M.reverse.facePerm^[Function.minimalPeriod M.reverse.facePerm w]) w = w :=
      Function.isPeriodicPt_minimalPeriod M.reverse.facePerm w
    rw [hiter] at hm
    have hm' :
        ((M.facePerm⁻¹ : Equiv.Perm G.Dart)^[Function.minimalPeriod M.reverse.facePerm w])
          w.symm = w.symm :=
      Dart.symm_involutive.injective (by simpa using hm)
    have hres := (perm_inv_iterate_apply M.facePerm
      (Function.minimalPeriod M.reverse.facePerm w) w.symm).1
    rwa [hm'] at hres
  have hpt2 : Function.IsPeriodicPt (M.reverse.facePerm : G.Dart → G.Dart)
      (Function.minimalPeriod M.facePerm w.symm) w := by
    change (M.reverse.facePerm^[Function.minimalPeriod M.facePerm w.symm]) w = w
    rw [hiter]
    have hm : (M.facePerm^[Function.minimalPeriod M.facePerm w.symm]) w.symm = w.symm :=
      Function.isPeriodicPt_minimalPeriod M.facePerm w.symm
    have hres := (perm_inv_iterate_apply M.facePerm
      (Function.minimalPeriod M.facePerm w.symm) w.symm).2
    rw [hm] at hres
    rw [hres, Dart.symm_symm]
  exact Nat.le_antisymm
    (Function.IsPeriodicPt.minimalPeriod_le hpos2 hpt2)
    (Function.IsPeriodicPt.minimalPeriod_le hpos1 hpt1)

private lemma iso_of_deleteEdges_iso {V₁ V₂ : Type*} {H : SimpleGraph V₁} {K : SimpleGraph V₂}
    {C : SimpleGraph V₂} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (hx₁y₁ : H.Adj x₁ y₁)
    (φ : H.deleteEdges {s(x₁, y₁)} ≃g C)
    (hK : ∀ a b : V₂, K.Adj a b ↔ C.Adj a b ∨ s(a, b) = s(x₂, y₂))
    (hsym : s(φ x₁, φ y₁) = s(x₂, y₂)) : Nonempty (H ≃g K) := by
  refine ⟨⟨φ.toEquiv, fun {a b} ↦ ?_⟩⟩
  change K.Adj (φ a) (φ b) ↔ H.Adj a b
  rw [hK]
  have hC : C.Adj (φ a) (φ b) ↔ (H.deleteEdges {s(x₁, y₁)}).Adj a b := φ.map_rel_iff
  have he : s(φ a, φ b) = s(x₂, y₂) ↔ s(a, b) = s(x₁, y₁) := by
    rw [← hsym]
    change Sym2.map φ s(a, b) = Sym2.map φ s(x₁, y₁) ↔ s(a, b) = s(x₁, y₁)
    exact (Sym2.map.injective φ.injective).eq_iff
  rw [hC, he, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hab, _⟩ | hEq)
    · exact hab
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx₁y₁
      · exact hx₁y₁.symm
  · intro hab
    by_cases hEq : s(a, b) = s(x₁, y₁)
    · exact Or.inr hEq
    · exact Or.inl ⟨hab, hEq⟩

/-- Every maximal-planar parent `H` of the single-edge-deleted card `G.deleteEdges {d.edge}`
(where `d` is flippable in `G`) is isomorphic either to `G` or to `flipGraph M d`. -/
theorem exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d : G.Dart} (hf : IsFlippableDart M d) {W : Type v} [Finite W] {H : SimpleGraph W}
    (hpar : IsMaximalPlanarParent (unlabeledClass (G.deleteEdges {d.edge})) H) :
    Nonempty (H ≃g G) ∨ Nonempty (H ≃g flipGraph M d) := by
  have hV : 4 ≤ Nat.card V := hf.four_le_natCard hG
  obtain ⟨hH, hX⟩ := isMaximalPlanarParent_iff.mp hpar
  obtain ⟨f, hf_edge, hX_eq⟩ := mem_edgeDeck_iff.mp hX
  have hcard_eq : Nat.card W = Nat.card V := card_eq_of_unlabeledClass_eq hX_eq
  have hW : 4 ≤ Nat.card W := hcard_eq.symm ▸ hV
  induction f using Sym2.ind with | _ a₁ b₁ =>
  let d_H : H.Dart := ⟨(a₁, b₁), H.mem_edgeSet.mp hf_edge⟩
  let C := G.deleteEdges {s(d.fst, d.snd)}
  let C' := H.deleteEdges {s(d_H.fst, d_H.snd)}
  change unlabeledClass C' = unlabeledClass C at hX_eq
  obtain ⟨φ⟩ := unlabeledClass_eq_iff.mp hX_eq
  obtain ⟨M_H, hM_H⟩ := exists_spherical_rotationMap_of_isMaximalPlanarGraph hH
  let M₀ := deleteEdgeMap M d.adj
  let M' := deleteEdgeMap M_H d_H.adj
  let M₁ := M'.mapIso φ
  have hM₀ : M₀.IsSpherical := hM.deleteEdge d.adj
  have hM' : M'.IsSpherical := hM_H.deleteEdge d_H.adj
  have hM₁ : M₁.IsSpherical := hM'.mapIso φ
  have hC3 : C.IsVertexConnected 3 :=
    isVertexConnected_three_deleteEdges_of_isFlippableDart hG hM hf
  let p₁ := quadDartOne hH hM_H d_H
  let p₂ := quadDartTwo hH hM_H d_H
  let p₃ := quadDartThree hH hM_H d_H
  let p₄ := quadDartFour hH hM_H d_H
  have hp12 : M'.facePerm p₁ = p₂ := deleteEdgeMap_facePerm_quadOne hW hH hM_H d_H
  have hp23 : M'.facePerm p₂ = p₃ := deleteEdgeMap_facePerm_quadTwo hW hH hM_H d_H
  let q₁ := quadDartOne hG hM d
  let q₂ := quadDartTwo hG hM d
  let q₃ := quadDartThree hG hM d
  let q₄ := quadDartFour hG hM d
  have hq12 : M₀.facePerm q₁ = q₂ := deleteEdgeMap_facePerm_quadOne hV hG hM d
  have hq23 : M₀.facePerm q₂ = q₃ := deleteEdgeMap_facePerm_quadTwo hV hG hM d
  have hq34 : M₀.facePerm q₃ = q₄ := deleteEdgeMap_facePerm_quadThree hV hG hM d
  have hq41 : M₀.facePerm q₄ = q₁ := deleteEdgeMap_facePerm_quadFour hV hG hM d
  let _ : Finite C.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite C'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hp_per : Function.minimalPeriod M'.facePerm p₁ = 4 :=
    (minimalPeriod_deleteEdgeMap_facePerm_quad hW hH hM_H d_H).1
  let w : C.Dart := RotationMap.isoDartEquiv φ p₁
  have hw_per : Function.minimalPeriod M₁.facePerm w = 4 := by
    change Function.minimalPeriod ((RotationMap.isoDartEquiv φ).permCongr M'.facePerm :
      C.Dart → C.Dart) (RotationMap.isoDartEquiv φ p₁) = 4
    rw [minimalPeriod_permCongr (RotationMap.isoDartEquiv φ) M'.facePerm p₁, hp_per]
  have hw_fst : w.fst = φ d_H.snd := by
    rw [RotationMap.isoDartEquiv_fst, quadDartOne_fst]
  have hw2 : M₁.facePerm (M₁.facePerm w) = RotationMap.isoDartEquiv φ p₃ := by
    change (M'.mapIso φ).facePerm ((M'.mapIso φ).facePerm (RotationMap.isoDartEquiv φ p₁)) =
      RotationMap.isoDartEquiv φ p₃
    rw [M'.mapIso_facePerm, Equiv.permCongr_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, hp12, hp23]
  have hw2_fst : (M₁.facePerm (M₁.facePerm w)).fst = φ d_H.fst := by
    rw [hw2, RotationMap.isoDartEquiv_fst, quadDartThree_fst]
  have hG_adj : ∀ a b : V, G.Adj a b ↔ C.Adj a b ∨ s(a, b) = s(d.fst, d.snd) := by
    intro a b
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · intro hab
      by_cases hEq : s(a, b) = s(d.fst, d.snd)
      · exact Or.inr hEq
      · exact Or.inl ⟨hab, hEq⟩
    · rintro (⟨hab, _⟩ | hEq)
      · exact hab
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d.adj
        · exact d.adj.symm
  have hflip_adj : ∀ a b : V,
      (flipGraph M d).Adj a b ↔ C.Adj a b ∨ s(a, b) = s(faceOpp M d, faceOpp M d.symm) := by
    intro a b
    rw [flipGraph_adj_iff hf]
    constructor
    · rintro (⟨hab, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hne⟩)
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
    · rintro (h | hEq)
      · rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h
        exact Or.inl h
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have finish_old : s(φ d_H.fst, φ d_H.snd) = s(d.fst, d.snd) →
      Nonempty (H ≃g G) ∨ Nonempty (H ≃g flipGraph M d) := fun hsym ↦
    Or.inl (iso_of_deleteEdges_iso d_H.adj φ hG_adj hsym)
  have finish_new : s(φ d_H.fst, φ d_H.snd) = s(faceOpp M d, faceOpp M d.symm) →
      Nonempty (H ≃g G) ∨ Nonempty (H ≃g flipGraph M d) := fun hsym ↦
    Or.inr (iso_of_deleteEdges_iso d_H.adj φ hflip_adj hsym)
  rcases hM₀.eq_or_eq_reverse_of_threeConnected hC3 hM₁ with hM_eq | hM_rev
  · have hq_mem : w = q₁ ∨ w = q₂ ∨ w = q₃ ∨ w = q₄ := by
      by_contra hnot
      push Not at hnot
      have h3 := minimalPeriod_deleteEdgeMap_facePerm_not_mem hV hG hM d
        hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
      change Function.minimalPeriod M₀.facePerm w = 3 at h3
      rw [← hM_eq, hw_per] at h3
      omega
    rw [hM_eq] at hw2_fst
    rcases hq_mem with hq | hq | hq | hq
    · rw [hq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = d.snd := hw_fst.symm.trans (quadDartOne_fst hG hM d)
      have hf2 : φ d_H.fst = d.fst := by
        rw [hq12, hq23, quadDartThree_fst] at hw2_fst
        exact hw2_fst.symm
      exact finish_old (by rw [hf1, hf2])
    · rw [hq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = faceOpp M d := hw_fst.symm.trans (quadDartTwo_fst hG hM d)
      have hf2 : φ d_H.fst = faceOpp M d.symm := by
        rw [hq23, hq34, quadDartFour_fst] at hw2_fst
        exact hw2_fst.symm
      exact finish_new (by rw [hf1, hf2, Sym2.eq_swap])
    · rw [hq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = d.fst := hw_fst.symm.trans (quadDartThree_fst hG hM d)
      have hf2 : φ d_H.fst = d.snd := by
        rw [hq34, hq41, quadDartOne_fst] at hw2_fst
        exact hw2_fst.symm
      exact finish_old (by rw [hf1, hf2, Sym2.eq_swap])
    · rw [hq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = faceOpp M d.symm := hw_fst.symm.trans (quadDartFour_fst hG hM d)
      have hf2 : φ d_H.fst = faceOpp M d := by
        rw [hq41, hq12, quadDartTwo_fst] at hw2_fst
        exact hw2_fst.symm
      exact finish_new (by rw [hf1, hf2])
  · have hw_sym_per : Function.minimalPeriod M₀.facePerm w.symm = 4 := by
      rw [← minimalPeriod_reverse_facePerm M₀ w, ← hM_rev, hw_per]
    have hq_mem : w.symm = q₁ ∨ w.symm = q₂ ∨ w.symm = q₃ ∨ w.symm = q₄ := by
      by_contra hnot
      push Not at hnot
      have h3 := minimalPeriod_deleteEdgeMap_facePerm_not_mem hV hG hM d
        hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
      change Function.minimalPeriod M₀.facePerm w.symm = 3 at h3
      rw [hw_sym_per] at h3
      omega
    have hrev_step : ∀ z : C.Dart, M₀.reverse.facePerm z = (M₀.facePerm⁻¹ z.symm).symm := by
      intro z
      rw [M₀.facePerm_reverse_eq_conj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rfl
    have hinv1 : M₀.facePerm⁻¹ q₂ = q₁ := Equiv.Perm.inv_eq_iff_eq.mpr hq12.symm
    have hinv2 : M₀.facePerm⁻¹ q₃ = q₂ := Equiv.Perm.inv_eq_iff_eq.mpr hq23.symm
    have hinv3 : M₀.facePerm⁻¹ q₄ = q₃ := Equiv.Perm.inv_eq_iff_eq.mpr hq34.symm
    have hinv4 : M₀.facePerm⁻¹ q₁ = q₄ := Equiv.Perm.inv_eq_iff_eq.mpr hq41.symm
    rw [hM_rev] at hw2_fst
    rcases hq_mem with hq | hq | hq | hq
    · have hwq : w = q₁.symm := by rw [← Dart.symm_symm w, hq]
      rw [hwq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = faceOpp M d := hw_fst.symm.trans (quadDartOne_snd hG hM d)
      have hw_sq : M₀.reverse.facePerm (M₀.reverse.facePerm q₁.symm) = q₃.symm := by
        simp only [hrev_step, Dart.symm_symm, hinv4, hinv3]
      rw [hw_sq] at hw2_fst
      have hf2 : φ d_H.fst = faceOpp M d.symm := hw2_fst.symm.trans (quadDartThree_snd hG hM d)
      exact finish_new (by rw [hf1, hf2, Sym2.eq_swap])
    · have hwq : w = q₂.symm := by rw [← Dart.symm_symm w, hq]
      rw [hwq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = d.fst := hw_fst.symm.trans (quadDartTwo_snd hG hM d)
      have hw_sq : M₀.reverse.facePerm (M₀.reverse.facePerm q₂.symm) = q₄.symm := by
        simp only [hrev_step, Dart.symm_symm, hinv1, hinv4]
      rw [hw_sq] at hw2_fst
      have hf2 : φ d_H.fst = d.snd := hw2_fst.symm.trans (quadDartFour_snd hG hM d)
      exact finish_old (by rw [hf1, hf2, Sym2.eq_swap])
    · have hwq : w = q₃.symm := by rw [← Dart.symm_symm w, hq]
      rw [hwq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = faceOpp M d.symm := hw_fst.symm.trans (quadDartThree_snd hG hM d)
      have hw_sq : M₀.reverse.facePerm (M₀.reverse.facePerm q₃.symm) = q₁.symm := by
        simp only [hrev_step, Dart.symm_symm, hinv2, hinv1]
      rw [hw_sq] at hw2_fst
      have hf2 : φ d_H.fst = faceOpp M d := hw2_fst.symm.trans (quadDartOne_snd hG hM d)
      exact finish_new (by rw [hf1, hf2])
    · have hwq : w = q₄.symm := by rw [← Dart.symm_symm w, hq]
      rw [hwq] at hw_fst hw2_fst
      have hf1 : φ d_H.snd = d.snd := hw_fst.symm.trans (quadDartFour_snd hG hM d)
      have hw_sq : M₀.reverse.facePerm (M₀.reverse.facePerm q₄.symm) = q₂.symm := by
        simp only [hrev_step, Dart.symm_symm, hinv3, hinv2]
      rw [hw_sq] at hw2_fst
      have hf2 : φ d_H.fst = d.fst := hw2_fst.symm.trans (quadDartTwo_snd hG hM d)
      exact finish_old (by rw [hf1, hf2])

/-- **Two-parent lemma**: if `d` is a flippable dart of a maximal planar graph `G`, then
`G.deleteEdges {d.edge}` is `3`-vertex-connected and its only maximal-planar parents up to
isomorphism are `G` and `flipGraph M d`. -/
theorem two_parent_lemma [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    (G.deleteEdges {d.edge}).IsVertexConnected 3 ∧
      ∀ {W : Type v} [Finite W] {H : SimpleGraph W},
        IsMaximalPlanarParent (unlabeledClass (G.deleteEdges {d.edge})) H →
          Nonempty (H ≃g G) ∨ Nonempty (H ≃g flipGraph M d) :=
  ⟨isVertexConnected_three_deleteEdges_of_isFlippableDart hG hM hf,
    fun hpar ↦ exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent hG hM hf hpar⟩

/-- If the diagonal flip `flipGraph M d` is isomorphic to `G`, then the single card
`unlabeledClass (G.deleteEdges {d.edge})` identifies `G` within `M`. -/
theorem identifiesWithinM_singleton_of_iso_flipGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d : G.Dart} (hf : IsFlippableDart M d)
    (hiso : Nonempty (flipGraph M d ≃g G)) :
    IdentifiesWithinM G {unlabeledClass (G.deleteEdges {d.edge})} := by
  refine identifiesWithinM_iff.mpr ⟨Multiset.singleton_le.mpr
    (mem_edgeDeck_iff.mpr ⟨d.edge, d.edge_mem, rfl⟩), fun n H hH hSH ↦ ?_⟩
  have hpar : IsMaximalPlanarParent (unlabeledClass (G.deleteEdges {d.edge})) H :=
    isMaximalPlanarParent_iff.mpr ⟨hH, Multiset.singleton_le.mp hSH⟩
  rcases exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent hG hM hf hpar with h1 | h2
  · exact h1
  · exact ⟨h2.some.trans hiso.some⟩

/-- Two-candidate elimination via a second card: given a flippable dart `d` and a second distinct
edge `e₂` of `G`, if the card `X₂ = unlabeledClass (G.deleteEdges {e₂})` occurs strictly fewer
times in `edgeDeck (flipGraph M d)` than in the selected pair
`{unlabeledClass (G.deleteEdges {d.edge}), X₂}`, then that pair identifies `G` within `M` (so
`cernM G ≤ 2`). -/
theorem identifiesWithinM_pair_of_count_lt [Finite V] {G : SimpleGraph V}
    (hG : G.IsMaximalPlanarGraph) {M : RotationMap G} (hM : M.IsSpherical)
    {d : G.Dart} (hf : IsFlippableDart M d) {e₂ : G.edgeSet}
    (hne : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) ≠ e₂)
    (hcount :
      (edgeDeck (flipGraph M d)).count (unlabeledClass (G.deleteEdges {e₂.1})) <
        ({unlabeledClass (G.deleteEdges {d.edge}),
            unlabeledClass (G.deleteEdges {e₂.1})} : Multiset UnlabeledGraph).count
          (unlabeledClass (G.deleteEdges {e₂.1}))) :
    IdentifiesWithinM G
      {unlabeledClass (G.deleteEdges {d.edge}), unlabeledClass (G.deleteEdges {e₂.1})} := by
  let X₁ := unlabeledClass (G.deleteEdges {d.edge})
  let X₂ := unlabeledClass (G.deleteEdges {e₂.1})
  let S : Multiset UnlabeledGraph := {X₁, X₂}
  have hle : S ≤ edgeDeck G :=
    pair_le_edgeDeck_of_ne (G := G) (e₁ := ⟨d.edge, d.edge_mem⟩) (e₂ := e₂) hne
  refine identifiesWithinM_iff.mpr ⟨hle, fun n H hH hSH ↦ ?_⟩
  have hX₁_H : X₁ ∈ edgeDeck H :=
    Multiset.mem_of_le hSH (Multiset.mem_cons_self X₁ {X₂})
  have hpar : IsMaximalPlanarParent X₁ H := isMaximalPlanarParent_iff.mpr ⟨hH, hX₁_H⟩
  rcases exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent hG hM hf hpar with h1 | h2
  · exact h1
  · have hdeck : edgeDeck H = edgeDeck (flipGraph M d) := edgeDeck_eq_of_iso h2
    have hcnt : S.count X₂ ≤ (edgeDeck H).count X₂ := (Multiset.le_iff_count.mp hSH) X₂
    change (edgeDeck (flipGraph M d)).count X₂ < S.count X₂ at hcount
    rw [hdeck] at hcnt
    omega

end TwoParent

section FlipDegrees

variable {V : Type u}

private lemma neighborSet_flipGraph_eq_insert_of_ne {G : SimpleGraph V}
    {M : RotationMap G} {d : G.Dart} (hf : IsFlippableDart M d) {a b : V}
    (ha_d : a ≠ d.fst ∧ a ≠ d.snd) (ha_eq : (a = faceOpp M d ∧ b = faceOpp M d.symm) ∨
      (a = faceOpp M d.symm ∧ b = faceOpp M d)) :
    (flipGraph M d).neighborSet a = insert b (G.neighborSet a) := by
  ext z
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, flipGraph_adj_iff hf]
  constructor
  · rintro (⟨haz, _⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩)
    · exact Or.inr haz
    · rcases ha_eq with ⟨_, rfl⟩ | ⟨hxy, _⟩
      · exact Or.inl rfl
      · exact absurd (ha.symm.trans hxy) hf.1
    · rcases ha_eq with ⟨hxy, _⟩ | ⟨_, rfl⟩
      · exact absurd (ha.symm.trans hxy) hf.1.symm
      · exact Or.inl rfl
  · rintro (rfl | haz)
    · rcases ha_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · refine Or.inl ⟨haz, fun hEq ↦ ?_⟩
      change s(a, z) = s(d.fst, d.snd) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha_d.1 h1
      · exact ha_d.2 h1

/-- Flipping `d` lowers `vdeg` at `d.fst` by `1`. -/
theorem vdeg_flipGraph_fst [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    vdeg (flipGraph M d) d.fst = vdeg G d.fst - 1 := by
  have h1 : d.fst ≠ faceOpp M d := (faceOpp_ne_fst hG hM d).symm
  have h2 : d.fst ≠ faceOpp M d.symm := (faceOpp_ne_snd M d.symm).symm
  have hns : (flipGraph M d).neighborSet d.fst = G.neighborSet d.fst \ {d.snd} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      flipGraph_adj_iff hf]
    constructor
    · rintro (⟨hdz, hne⟩ | ⟨hxy, _⟩ | ⟨hxy, _⟩)
      · exact ⟨hdz, fun hz ↦ hne (by rw [hz]; rfl)⟩
      · exact absurd hxy h1
      · exact absurd hxy h2
    · rintro ⟨hdz, hz⟩
      refine Or.inl ⟨hdz, fun hEq ↦ ?_⟩
      change s(d.fst, z) = s(d.fst, d.snd) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, hzv⟩ | ⟨huv, _⟩
      · exact hz hzv
      · exact d.adj.ne huv
  have hcard := Set.ncard_sdiff_singleton_add_one (d.adj : d.snd ∈ G.neighborSet d.fst)
    (Set.toFinite (G.neighborSet d.fst))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hcard
  rw [vdeg_def, hns, vdeg_def]
  omega

/-- Flipping `d` lowers `vdeg` at `d.snd` by `1`. -/
theorem vdeg_flipGraph_snd [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    vdeg (flipGraph M d) d.snd = vdeg G d.snd - 1 := by
  rw [← flipGraph_symm]
  exact vdeg_flipGraph_fst hG hM hf.symm

/-- Flipping `d` raises `vdeg` at `faceOpp M d` by `1`. -/
theorem vdeg_flipGraph_faceOpp [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    vdeg (flipGraph M d) (faceOpp M d) = vdeg G (faceOpp M d) + 1 := by
  have hns : (flipGraph M d).neighborSet (faceOpp M d) =
      insert (faceOpp M d.symm) (G.neighborSet (faceOpp M d)) :=
    neighborSet_flipGraph_eq_insert_of_ne hf
      ⟨faceOpp_ne_fst hG hM d, faceOpp_ne_snd M d⟩ (Or.inl ⟨rfl, rfl⟩)
  rw [vdeg_def, hns, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem (hf.2 : faceOpp M d.symm ∉ G.neighborSet (faceOpp M d))
      (Set.toFinite _),
    ← Nat.card_coe_set_eq, ← vdeg_def]

/-- Flipping `d` raises `vdeg` at `faceOpp M d.symm` by `1`. -/
theorem vdeg_flipGraph_faceOpp_symm [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) :
    vdeg (flipGraph M d) (faceOpp M d.symm) = vdeg G (faceOpp M d.symm) + 1 := by
  rw [← flipGraph_symm]
  exact vdeg_flipGraph_faceOpp hG hM hf.symm

/-- Flipping `d` preserves `vdeg` at every vertex outside `{d.fst, d.snd, faceOpp M d,
faceOpp M d.symm}`. -/
theorem vdeg_flipGraph_of_ne {G : SimpleGraph V} {M : RotationMap G} {d : G.Dart}
    (hf : IsFlippableDart M d) {w : V} (hw1 : w ≠ d.fst) (hw2 : w ≠ d.snd)
    (hw3 : w ≠ faceOpp M d) (hw4 : w ≠ faceOpp M d.symm) :
    vdeg (flipGraph M d) w = vdeg G w := by
  have hns : (flipGraph M d).neighborSet w = G.neighborSet w := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, flipGraph_adj_iff hf]
    constructor
    · rintro (⟨hwz, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩)
      · exact hwz
      · exact absurd hx hw3
      · exact absurd hy hw4
    · intro hwz
      refine Or.inl ⟨hwz, fun hEq ↦ ?_⟩
      change s(w, z) = s(d.fst, d.snd) at hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hw1 h
      · exact hw2 h
  rw [vdeg_def, hns, vdeg_def]

/-- Every vertex loses at most one neighbor under a diagonal flip. -/
theorem sub_one_le_vdeg_flipGraph [Finite V] {G : SimpleGraph V} (hG : G.IsMaximalPlanarGraph)
    {M : RotationMap G} (hM : M.IsSpherical) {d : G.Dart} (hf : IsFlippableDart M d) (w : V) :
    vdeg G w - 1 ≤ vdeg (flipGraph M d) w := by
  by_cases h1 : w = d.fst
  · subst h1; rw [vdeg_flipGraph_fst hG hM hf]
  · by_cases h2 : w = d.snd
    · subst h2; rw [vdeg_flipGraph_snd hG hM hf]
    · by_cases h3 : w = faceOpp M d
      · subst h3; rw [vdeg_flipGraph_faceOpp hG hM hf]; omega
      · by_cases h4 : w = faceOpp M d.symm
        · subst h4; rw [vdeg_flipGraph_faceOpp_symm hG hM hf]; omega
        · rw [vdeg_flipGraph_of_ne hf h1 h2 h3 h4]; omega

end FlipDegrees

end Papers.arxiv_2609_02389
