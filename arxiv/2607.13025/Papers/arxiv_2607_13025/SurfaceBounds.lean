module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken-ichi Kawarabayashi, Hirotaka Yoneda,
   Masataka Yoneda, "The Balanced Four-Color Theorem", arXiv:2607.13025 (v1),
   https://arxiv.org/abs/2607.13025. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.CutComponents
public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import PaperLib.Combinatorics.SurfaceEmbedding.Iso
public import Papers.arxiv_2607_13025.Algorithm

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Surface Bipartite Edge Bounds and Corollary 19

Formalizes Section 5.2 (Proposition 18, `\label{prop:bipartite-max-surface}`, and Corollary 19) of
Ken-ichi Kawarabayashi, Hirotaka Yoneda, and Masataka Yoneda, *The Balanced Four-Color Theorem*
(`arXiv:2607.13025v1`), directly on canonical closed surface embedding carriers
(`SimpleGraph.SurfaceEmbedding`, `SimpleGraph.HasOrientableEmbedding`), with no strong-embedding
(`Φ.IsStrong`) assumption and no external bipartite-edge-bound hypothesis.

## Main declarations

* Walk parity: `walk_color_eq_iff_even_length`, `even_length_closed_walk_of_colorable_two`.
* Proposition 18 (`\label{prop:bipartite-max-surface}`):
  `bipartite_subgraph_edge_bound_of_surfaceEmbedding`,
  `ncard_edgeSet_le_two_mul_card_sub_two_mul_eulerChar_of_surfaceEmbedding`.
* Corollary 19: `isBalancedColoring_algIter_surfaceEmbedding`,
  `isBalancedColoring_algIter_subgraph_surfaceEmbedding`,
  `isBalancedColoring_algIter_orientable_genus`,
  `isBalancedColoring_algIter_hasOrientableEmbedding`,
  `isBalancedColoring_algIter_torus_or_klein_four`,
  `isBalancedColoring_algIter_subgraph_torus_or_klein_four`.
* Non-vacuity witness: `exists_surfaceEmbedding_balanced_witness`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_13025

open SimpleGraph TauCeti

/-! ### Part 1: Walk Parity in Bipartite Graphs -/

/-- In a `2`-colorable simple graph $H$, a walk has even length iff its endpoints have equal
color. -/
theorem walk_color_eq_iff_even_length {V : Type*} {H : SimpleGraph V}
    (c : H.Coloring (Fin 2)) {u v : V} (p : H.Walk u v) :
    c u = c v ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b d hadj q ih =>
    have hab : c a ≠ c b := c.valid hadj
    rw [Walk.length_cons, Nat.even_add_one, ← ih]
    generalize c a = x, c b = y, c d = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- In a `2`-colorable simple graph $H$, every closed walk has even length. -/
theorem even_length_closed_walk_of_colorable_two {V : Type*} {H : SimpleGraph V}
    (hcol : H.Colorable 2) {u : V} (p : H.Walk u u) :
    Even p.length := by
  obtain ⟨c⟩ := hcol
  exact (walk_color_eq_iff_even_length c p).mp rfl

/-! ### Part 2: $\mathbb{F}_2$ Homological Proof of Proposition 18 -/

section HomologicalBound

private lemma connected_of_surfaceEmbedding {V : Type*} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding) : G.Connected := by
  obtain ⟨hne, hpre⟩ := G.toSerreGraph.connected_iff.mp Φ.connected
  refine { preconnected := fun u v ↦ ?_, nonempty := hne }
  obtain ⟨p⟩ := G.toSerreGraph.preconnected_iff.mp hpre u v
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons m n _ e ih =>
    obtain ⟨w⟩ := ih; obtain ⟨d, hsrc, htgt⟩ := e
    exact ⟨w.append (.cons (by rw [← hsrc, ← htgt]; exact d.adj) .nil)⟩

private noncomputable def sideCountF {V : Type*} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding)
    (f : Φ.Face) (e : Sym2 V) : ℕ :=
  let _ := Classical.decEq (Sym2 V)
  (Finset.univ.filter fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge = e).card

private def delDualGraph {V : Type*} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding)
    (E_H : Set (Sym2 V)) : SimpleGraph Φ.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ e ∈ G.edgeSet \ E_H, e ∈ Φ.faceEdges f₁ ∧ e ∈ Φ.faceEdges f₂
  symm := ⟨fun _ _ ⟨hne, e, he, h1, h2⟩ ↦ ⟨hne.symm, e, he, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma sum_sideCountF_eq_card_corners {V : Type*} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding) [Fintype Φ.Face] (Ψ : Set Φ.Face) [DecidablePred (· ∈ Ψ)]
    (e : Sym2 V) :
    (∑ f ∈ Finset.univ.filter (· ∈ Ψ), sideCountF Φ f e) =
      Nat.card {c : Φ.toSurfaceModel.Corner //
        c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} := by
  classical
  have hcard : Nat.card {c : Φ.toSurfaceModel.Corner //
      c.1 ∈ Ψ ∧ (Φ.toSurfaceModel.outgoing c).edge = e} =
      Fintype.card {c : Σ f : Φ.Face, Fin (Φ.sides f) // c.1 ∈ Ψ ∧ (Φ.side c.1 c.2).edge = e} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, by rw [Φ.toSurfaceModel.outgoing_def c] at h2; exact h2⟩
        invFun := fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, by rw [Φ.toSurfaceModel.outgoing_def c]; exact h2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ Ψ)))]
  · refine Finset.sum_congr rfl fun f hf ↦ ?_
    simp only [sideCountF, Finset.card_filter, (Finset.mem_filter.mp hf).2, true_and]
    convert rfl
  · intro f _ hnf
    have hfr : f ∉ Ψ := fun h ↦ hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hfr]

private lemma sum_sideCountF_eq_two {V : Type*} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding)
    [Fintype Φ.Face] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (∑ f : Φ.Face, sideCountF Φ f e) = 2 := by
  classical
  have h := sum_sideCountF_eq_card_corners Φ Set.univ e
  have hfilt : (Finset.univ.filter (· ∈ (Set.univ : Set Φ.Face))) = Finset.univ := by ext f; simp
  rw [hfilt] at h; rw [h]
  rw [Nat.card_congr (⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, trivial, hc⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {c : Φ.toSurfaceModel.Corner //
        c.1 ∈ (Set.univ : Set Φ.Face) ∧ (Φ.toSurfaceModel.outgoing c).edge = e} ≃
      {c : Φ.toSurfaceModel.Corner // (Φ.toSurfaceModel.outgoing c).edge = e})]
  exact Φ.natCard_corners_edge_eq_two he

private lemma even_card_sides_incident {V : Type*} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding)
    (f : Φ.Face) (w : V) [DecidableEq V] :
    Even (Finset.univ.filter fun i : Fin (Φ.sides f) ↦ w ∈ (Φ.side f i).edge).card := by
  let s₁ := Finset.univ.filter fun i : Fin (Φ.sides f) ↦ (Φ.side f i).fst = w
  let s₂ := Finset.univ.filter fun i : Fin (Φ.sides f) ↦ (Φ.side f i).snd = w
  have hunion : (Finset.univ.filter fun i : Fin (Φ.sides f) ↦ w ∈ (Φ.side f i).edge) = s₁ ∪ s₂ := by
    ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Dart.edge, Sym2.mem_iff, eq_comm]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (Φ.side f i).adj.ne (h1.trans h2.symm)
  have hcard : s₂.card = s₁.card :=
    Finset.card_bij (fun i _ ↦ finRotate (Φ.sides f) i)
      (fun i hi ↦ by
        simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [← Φ.tgt_side f i, hi])
      (fun _ _ _ _ h ↦ (finRotate (Φ.sides f)).injective h)
      (fun j hj ↦ ⟨(finRotate (Φ.sides f)).symm j, by
        simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [Φ.tgt_side f _, Equiv.apply_symm_apply, hj], Equiv.apply_symm_apply _ j⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard]; exact ⟨s₁.card, rfl⟩

private lemma sum_zmod2_sideCountF_incident_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding) [DecidablePred (· ∈ G.edgeSet)] [DecidableEq V]
    (f : Φ.Face) (w : V) :
    (∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
      if w ∈ e then (sideCountF Φ f e : ZMod 2) else 0) = 0 := by
  classical
  have hnat : (∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
      if w ∈ e then sideCountF Φ f e else 0) =
      (Finset.univ.filter fun i : Fin (Φ.sides f) ↦ w ∈ (Φ.side f i).edge).card := by
    have hrew : (∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
        if w ∈ e then sideCountF Φ f e else 0) =
        ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet), ∑ i : Fin (Φ.sides f),
          if w ∈ e ∧ (Φ.side f i).edge = e then 1 else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by
        by_cases hw : w ∈ e
        · simp only [hw, true_and, ↓reduceIte, sideCountF, Finset.card_filter]; convert rfl
        · simp [hw]
    rw [hrew, Finset.sum_comm, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hw : w ∈ (Φ.side f i).edge
    · rw [Finset.sum_eq_single (Φ.side f i).edge]
      · simp [hw]
      · intro _ _ hne; simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Φ.side f i).edge_mem⟩) hnot
    · simp only [hw, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases h : w ∈ e ∧ (Φ.side f i).edge = e
      · exact absurd (h.2.symm ▸ h.1) hw
      · simp [h]
  have hcast : (∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
      if w ∈ e then (sideCountF Φ f e : ZMod 2) else 0) =
      ((∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
        if w ∈ e then sideCountF Φ f e else 0 : ℕ) : ZMod 2) := by
    push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hcast, hnat, ZMod.natCast_eq_zero_iff_even]
  exact even_card_sides_incident Φ f w

private lemma zmod2_sum_sideCountF_eq_zero_iff {V : Type*} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding) [Fintype Φ.Face] {e : Sym2 V} (he : e ∈ G.edgeSet)
    (x : Φ.Face → ZMod 2) :
    (∑ f : Φ.Face, (sideCountF Φ f e : ZMod 2) * x f) = 0 ↔
      ∀ f₁ f₂ : Φ.Face, f₁ ≠ f₂ → e ∈ Φ.faceEdges f₁ → e ∈ Φ.faceEdges f₂ → x f₁ = x f₂ := by
  classical
  have hsum2 : (∑ f : Φ.Face, sideCountF Φ f e) = 2 := sum_sideCountF_eq_two Φ he
  have hpos_iff : ∀ f : Φ.Face, e ∈ Φ.faceEdges f ↔ 0 < sideCountF Φ f e := fun f ↦ by
    rw [Φ.mem_faceEdges_iff]
    simp only [sideCountF, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hex : ∃ f₁ : Φ.Face, 0 < sideCountF Φ f₁ e := by
    by_contra hall; push Not at hall
    have h0 := Finset.sum_eq_zero (s := Finset.univ)
      fun f _ ↦ Nat.eq_zero_of_le_zero (hall f); omega
  obtain ⟨f₁, hf₁⟩ := hex
  by_cases hex2 : ∃ f₂ : Φ.Face, f₂ ≠ f₁ ∧ 0 < sideCountF Φ f₂ e
  · obtain ⟨f₂, hne, hf₂⟩ := hex2
    have hrest : ∀ f : Φ.Face, f ≠ f₁ → f ≠ f₂ → sideCountF Φ f e = 0 := fun f h1 h2 ↦ by
      have hle := Finset.sum_le_sum_of_subset (f := fun g ↦ sideCountF Φ g e)
        (Finset.subset_univ ({f₁, f₂, f} : Finset Φ.Face))
      rw [Finset.sum_insert (by simp [hne.symm, h1.symm]),
        Finset.sum_insert (by simp [h2.symm]), Finset.sum_singleton] at hle; omega
    have hpair : sideCountF Φ f₁ e = 1 ∧ sideCountF Φ f₂ e = 1 := by
      have h0 : (∑ f ∈ (Finset.univ.erase f₁).erase f₂, sideCountF Φ f e) = 0 :=
        Finset.sum_eq_zero fun f hf ↦ hrest f (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
          (Finset.mem_erase.mp hf).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ f₂⟩), h0] at hsum2
      omega
    have hsum_x : (∑ f : Φ.Face, (sideCountF Φ f e : ZMod 2) * x f) = x f₁ + x f₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ f₂⟩),
        Finset.sum_eq_zero fun f hf ↦ by
          rw [hrest f (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
            (Finset.mem_erase.mp hf).1]; simp, add_zero, hpair.1, hpair.2]; simp
    rw [hsum_x]
    refine ⟨fun hadd g₁ g₂ hgne hg1 hg2 ↦ ?_, fun hall ↦ ?_⟩
    · have h12 : x f₁ = x f₂ := by
        simpa [add_assoc, CharTwo.add_self_eq_zero] using congrArg (· + x f₂) hadd
      have hmem : ∀ g, e ∈ Φ.faceEdges g → g = f₁ ∨ g = f₂ := fun g hg ↦ by
        by_contra h; push Not at h; have := hrest g h.1 h.2; rw [hpos_iff] at hg; omega
      rcases hmem g₁ hg1 with rfl | rfl <;> rcases hmem g₂ hg2 with rfl | rfl <;>
        first | exact (hgne rfl).elim | exact h12 | exact h12.symm
    · rw [hall f₁ f₂ hne.symm ((hpos_iff f₁).mpr hf₁) ((hpos_iff f₂).mpr hf₂),
        CharTwo.add_self_eq_zero]
  · push Not at hex2
    have hrest : ∀ f : Φ.Face, f ≠ f₁ → sideCountF Φ f e = 0 := fun f hne ↦
      Nat.eq_zero_of_le_zero (hex2 f hne)
    have hf1_eq : sideCountF Φ f₁ e = 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁),
        Finset.sum_eq_zero fun f hf ↦ hrest f (Finset.mem_erase.mp hf).1] at hsum2; omega
    have hsum_x : (∑ f : Φ.Face, (sideCountF Φ f e : ZMod 2) * x f) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₁),
        Finset.sum_eq_zero fun f hf ↦ by rw [hrest f (Finset.mem_erase.mp hf).1]; simp,
        add_zero, hf1_eq, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
    rw [hsum_x]; refine ⟨fun _ g₁ g₂ hne hg1 hg2 ↦ ?_, fun _ ↦ rfl⟩
    rw [hpos_iff] at hg1 hg2
    by_cases h1 : g₁ = f₁
    · subst h1; have := hrest g₂ hne.symm; omega
    · have := hrest g₁ h1; omega

private lemma card_dual_euler_ineq {V : Type*} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding)
    (U : Set V) (hU_ne : U.Nonempty) (E_H : Set (Sym2 V)) (hEH_sub : E_H ⊆ G.edgeSet)
    (hEH_end : ∀ e ∈ E_H, ∀ v ∈ e, v ∈ U) :
    Φ.eulerChar ≤ (U.ncard : ℤ) - (E_H.ncard : ℤ) +
      (Nat.card (delDualGraph Φ E_H).ConnectedComponent : ℤ) := by
  classical
  have _ : Finite V := Φ.finite_vertex; cases nonempty_fintype V; cases nonempty_fintype Φ.Face
  let E_del : Set (Sym2 V) := G.edgeSet \ E_H; set D_del := delDualGraph Φ E_H
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fintype E_del := Fintype.ofFinite E_del
  have _ : Fintype ↥(Uᶜ : Set V) := Fintype.ofFinite _
  have _ : Finite D_del.ConnectedComponent := Finite.of_surjective D_del.connectedComponentMk
    fun r ↦ by obtain ⟨f, hf⟩ := r.nonempty_supp; exact ⟨f, (r.mem_supp_iff f).mp hf⟩
  have _ : Fintype D_del.ConnectedComponent := Fintype.ofFinite _
  let d2 : (Φ.Face → ZMod 2) →ₗ[ZMod 2] (E_del → ZMod 2) :=
    { toFun := fun x e ↦ ∑ f : Φ.Face, (sideCountF Φ f e.1 : ZMod 2) * x f
      map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let d1 : (E_del → ZMod 2) →ₗ[ZMod 2] (↥(Uᶜ : Set V) → ZMod 2) :=
    { toFun := fun y v ↦ ∑ e : E_del, if v.1 ∈ e.1 then y e else 0
      map_add' := fun _ _ ↦ by
        ext; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp }
  have hker_iff : ∀ x : Φ.Face → ZMod 2, x ∈ LinearMap.ker d2 ↔
      ∀ f₁ f₂ : Φ.Face, D_del.Adj f₁ f₂ → x f₁ = x f₂ := fun x ↦ by
    rw [LinearMap.mem_ker]
    refine ⟨fun hx f₁ f₂ ⟨hne, e, he, h1, h2⟩ ↦
      (zmod2_sum_sideCountF_eq_zero_iff Φ he.1 x).mp (congrFun hx ⟨e, he⟩) f₁ f₂ hne h1 h2,
      fun hadj ↦ funext fun ⟨e, he⟩ ↦ (zmod2_sum_sideCountF_eq_zero_iff Φ he.1 x).mpr
        fun f₁ f₂ hne h1 h2 ↦ hadj f₁ f₂ ⟨hne, e, he, h1, h2⟩⟩
  have hker_reach : ∀ x ∈ LinearMap.ker d2, ∀ {f₁ f₂ : Φ.Face},
      D_del.Reachable f₁ f₂ → x f₁ = x f₂ := by
    intro x hx f₁ f₂ ⟨p⟩; induction p with
    | nil => rfl
    | @cons a b _ hab _ ih => exact ((hker_iff x).mp hx a b hab).trans ih
  let kerEquiv : (D_del.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker d2 :=
    { toFun := fun g ↦ ⟨fun f ↦ g (D_del.connectedComponentMk f),
        (hker_iff _).mpr fun _ _ hadj ↦ congrArg g (ConnectedComponent.eq.mpr hadj.reachable)⟩
      invFun := fun ⟨x, hx⟩ ↦ Quot.lift x fun _ _ h ↦ hker_reach x hx h
      left_inv := fun _ ↦ by ext r; exact r.ind fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin_ker2 : Module.finrank (ZMod 2) (LinearMap.ker d2) =
      Fintype.card D_del.ConnectedComponent := by rw [← kerEquiv.finrank_eq, Module.finrank_pi]
  have hrange_le : LinearMap.range d2 ≤ LinearMap.ker d1 := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨v, hv⟩
    change (∑ e : E_del, if v ∈ e.1 then
      ∑ f : Φ.Face, (sideCountF Φ f e.1 : ZMod 2) * x f else 0) = 0
    have h1 : (∑ e : E_del, if v ∈ e.1 then
        ∑ f : Φ.Face, (sideCountF Φ f e.1 : ZMod 2) * x f else 0) =
        ∑ e : E_del, ∑ f : Φ.Face, (if v ∈ e.1 then (sideCountF Φ f e.1 : ZMod 2) else 0) * x f :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [h1, Finset.sum_comm]; refine Finset.sum_eq_zero fun f _ ↦ ?_; rw [← Finset.sum_mul]
    have hcoe : (∑ e : E_del, if v ∈ e.1 then (sideCountF Φ f e.1 : ZMod 2) else 0) =
        ∑ e ∈ Finset.univ.filter (· ∈ E_del), if v ∈ e then (sideCountF Φ f e : ZMod 2) else 0 := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ E_del))]
      exact Fintype.sum_equiv
        ⟨fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩,
         fun e ↦ ⟨e.1, (Finset.mem_filter.mp e.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
    have hsub_eq : (∑ e ∈ Finset.univ.filter (· ∈ E_del),
        if v ∈ e then (sideCountF Φ f e : ZMod 2) else 0) =
        ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
          if v ∈ e then (sideCountF Φ f e : ZMod 2) else 0 :=
      Finset.sum_subset (fun e he ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩) fun e heG hndel ↦
        by
          have heH : e ∈ E_H := by
            by_contra hnot
            exact hndel (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heG).2,
              hnot⟩)
          simp [show v ∉ e from fun hve ↦ hv (hEH_end e heH v hve)]
    rw [hcoe, hsub_eq, sum_zmod2_sideCountF_incident_eq_zero, zero_mul]
  have hrange1 : LinearMap.range d1 = ⊤ := by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    have hsingle : ∀ v : ↥(Uᶜ : Set V), Pi.single v (1 : ZMod 2) ∈ LinearMap.range d1 := by
      intro ⟨v, hv⟩
      obtain ⟨w⟩ := (connected_of_surfaceEmbedding Φ).preconnected v u₀
      suffices ∀ {a b : V} (p : G.Walk a b), b ∈ U → ∀ ha : a ∈ Uᶜ,
          Pi.single (⟨a, ha⟩ : ↥(Uᶜ : Set V)) (1 : ZMod 2) ∈ LinearMap.range d1 from
        this w hu₀ hv
      intro a b p; induction p with
      | nil => intro hb ha; exact (ha hb).elim
      | @cons x y z hxy q ih =>
        intro hz hx
        have he_del : s(x, y) ∈ E_del :=
          ⟨G.mem_edgeSet.mpr hxy, fun hmem ↦ hx (hEH_end _ hmem x (by simp))⟩
        have hxy_ne : x ≠ y := hxy.ne
        by_cases hy : y ∈ U
        · refine ⟨Pi.single ⟨s(x, y), he_del⟩ 1, ?_⟩
          ext ⟨w, hw⟩; simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
          rw [Finset.sum_eq_single ⟨s(x, y), he_del⟩]
          · by_cases hwx : w = x
            · subst hwx; simp
            · have hwy : w ≠ y := fun h ↦ hw (h ▸ hy)
              have hnot : w ∉ s(x, y) := by simp [Sym2.mem_iff, hwx, hwy]
              have hnx : (⟨w, hw⟩ : ↥(Uᶜ : Set V)) ≠ ⟨x, hx⟩ :=
                fun h ↦ hwx (congrArg Subtype.val h)
              simp [hnot, hnx]
          · intro _ _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · obtain ⟨y', hy'⟩ := ih hz hy
          refine ⟨Pi.single ⟨s(x, y), he_del⟩ 1 + y', ?_⟩
          rw [map_add, hy']; ext ⟨w, hw⟩
          simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.single_apply]
          rw [Finset.sum_eq_single ⟨s(x, y), he_del⟩]
          · by_cases hwx : w = x
            · subst hwx; simp [hxy_ne]
            · by_cases hwy : w = y
              · subst hwy; simp [hwx, CharTwo.add_self_eq_zero]
              · have hnot : w ∉ s(x, y) := by simp [Sym2.mem_iff, hwx, hwy]
                have hnx : (⟨w, hw⟩ : ↥(Uᶜ : Set V)) ≠ ⟨x, hx⟩ :=
                  fun h ↦ hwx (congrArg Subtype.val h)
                have hny : (⟨w, hw⟩ : ↥(Uᶜ : Set V)) ≠ ⟨y, hy⟩ :=
                  fun h ↦ hwy (congrArg Subtype.val h)
                simp [hnot, hnx, hny]
          · intro _ _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
    rw [eq_top_iff]; intro g _
    rw [show g = ∑ v : ↥(Uᶜ : Set V), g v • Pi.single v (1 : ZMod 2) by
      ext; simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hsingle v)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker d2
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d1
  rw [Module.finrank_pi, hfin_ker2] at hrn2
  rw [Module.finrank_pi, hrange1, finrank_top, Module.finrank_pi] at hrn1
  have hmono := Submodule.finrank_mono hrange_le
  have hV_split : Nat.card V = U.ncard + Fintype.card ↥(Uᶜ : Set V) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Set.ncard_union_eq
      disjoint_compl_right (Set.toFinite _) (Set.toFinite _), Set.union_compl_self, Set.ncard_univ]
  have hE_split : G.edgeSet.ncard = E_H.ncard + Fintype.card E_del := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
      Set.union_sdiff_cancel hEH_sub]
  have heuler : Φ.eulerChar = (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (Nat.card Φ.Face : ℤ) := by
    rw [Φ.eulerChar_def, Φ.toSurfaceModel.eulerChar_def]
    exact congrArg (fun e : ℕ ↦ (Nat.card V : ℤ) - (e : ℤ) + (Nat.card Φ.Face : ℤ))
      (SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet G)
  have hF_card : Nat.card Φ.Face = Fintype.card Φ.Face := Nat.card_eq_fintype_card
  have hR_card : Nat.card D_del.ConnectedComponent = Fintype.card D_del.ConnectedComponent :=
    Nat.card_eq_fintype_card
  omega

/-- **Proposition 18** (`\label{prop:bipartite-max-surface}`, subgraph form on `SurfaceEmbedding`,
no `Φ.IsStrong` hypothesis): every bipartite subgraph $H' \le G[U]$ on $|U| \ge 3$ vertices of a
graph $G$ equipped with a closed 2-cell surface embedding `Φ : G.SurfaceEmbedding` has at most
$2|U| - 2\chi(\Phi)$ edges. -/
theorem bipartite_subgraph_edge_bound_of_surfaceEmbedding {V : Type*} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding) (U : Set V) (H' : SimpleGraph U)
    (hle : H' ≤ G.induce U) (hcol : H'.Colorable 2) (hU : 3 ≤ U.ncard) :
    (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) - 2 * Φ.eulerChar := by
  classical
  have _ : Finite V := Φ.finite_vertex; cases nonempty_fintype V; cases nonempty_fintype Φ.Face
  have hχ2 : Φ.eulerChar ≤ 2 := Φ.eulerChar_le_two
  by_cases hm : H'.edgeSet.ncard ≤ 1
  · omega
  · have hm2 : 2 ≤ H'.edgeSet.ncard := by omega
    let E_H : Set (Sym2 V) := Sym2.map (Subtype.val : U → V) '' H'.edgeSet
    have hEH_card : E_H.ncard = H'.edgeSet.ncard :=
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
    have hEH_sub : E_H ⊆ G.edgeSet := by
      rintro s ⟨t, ht, rfl⟩; induction t using Sym2.ind with | _ a b => exact hle ht
    have hEH_end : ∀ e ∈ E_H, ∀ v ∈ e, v ∈ U := by
      rintro s ⟨t, _, rfl⟩ v hv; obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hv; exact a.2
    have hU_ne : U.Nonempty := (Set.ncard_pos (Set.toFinite U)).mp (by omega)
    set D_del := delDualGraph Φ E_H
    have heuler : Φ.eulerChar ≤ (U.ncard : ℤ) - (E_H.ncard : ℤ) +
        (Nat.card D_del.ConnectedComponent : ℤ) :=
      card_dual_euler_ineq Φ U hU_ne E_H hEH_sub hEH_end
    have _ : Finite D_del.ConnectedComponent := Finite.of_surjective D_del.connectedComponentMk
      fun r ↦ by obtain ⟨f, hf⟩ := r.nonempty_supp; exact ⟨f, (r.mem_supp_iff f).mp hf⟩
    cases nonempty_fintype D_del.ConnectedComponent
    let b : D_del.ConnectedComponent → ℕ := fun r ↦
      ∑ f ∈ Finset.univ.filter (· ∈ r.supp), ∑ e ∈ E_H.toFinset, sideCountF Φ f e
    have hsum_b : (∑ r : D_del.ConnectedComponent, b r) = 2 * E_H.ncard := by
      have hpart : (∑ r : D_del.ConnectedComponent, b r) =
          ∑ f : Φ.Face, ∑ e ∈ E_H.toFinset, sideCountF Φ f e := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext f; simp [ConnectedComponent.mem_supp_iff]
        · intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ConnectedComponent.mem_supp_iff] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hpart, Finset.sum_comm, Finset.sum_congr rfl fun e he ↦
        sum_sideCountF_eq_two Φ (hEH_sub (Set.mem_toFinset.mp he)), Finset.sum_const, smul_eq_mul,
        mul_comm, Set.ncard_eq_toFinset_card']
    have h4_le_b : ∀ r : D_del.ConnectedComponent, 4 ≤ b r := by
      intro r; let β := Φ.faceSumEdges r.supp
      have hcnt_eq := sum_sideCountF_eq_card_corners Φ r.supp
      have hβ_sub : β ⊆ E_H := by
        intro e he
        obtain ⟨heG, c₁, c₂, h1, h2, hc₁, hc₂⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he
        rw [Φ.toSurfaceModel.outgoing_def] at h1 h2
        by_contra hnot
        have hadj : D_del.Adj c₁.1 c₂.1 :=
          ⟨fun h ↦ hc₂ (h ▸ hc₁), e, ⟨heG, hnot⟩,
            Φ.mem_faceEdges_iff.mpr ⟨c₁.2, h1⟩, Φ.mem_faceEdges_iff.mpr ⟨c₂.2, h2⟩⟩
        exact hc₂ ((r.mem_supp_iff c₂.1).mpr
          ((ConnectedComponent.eq.mpr hadj.reachable).symm.trans ((r.mem_supp_iff c₁.1).mp hc₁)))
      have hβ_le_b : β.ncard ≤ b r := by
        rw [Set.ncard_eq_toFinset_card']
        calc β.toFinset.card
            = ∑ e ∈ β.toFinset, ∑ f ∈ Finset.univ.filter (· ∈ r.supp), sideCountF Φ f e := by
              rw [Finset.card_eq_sum_ones]
              exact Finset.sum_congr rfl fun e he ↦ by
                rw [hcnt_eq e, ((Φ.mem_faceSumEdges_iff).mp (Set.mem_toFinset.mp he)).2]
          _ ≤ ∑ e ∈ E_H.toFinset, ∑ f ∈ Finset.univ.filter (· ∈ r.supp), sideCountF Φ f e :=
              Finset.sum_le_sum_of_subset fun e he ↦
                Set.mem_toFinset.mpr (hβ_sub (Set.mem_toFinset.mp he))
          _ = b r := Finset.sum_comm
      by_cases hβ_emp : β = ∅
      · have huniv : r.supp = Set.univ := by
          rcases (Φ.faceSumEdges_eq_empty_iff r.supp).mp hβ_emp with h0 | hu
          · obtain ⟨f, hf⟩ := r.nonempty_supp; rw [h0] at hf; exact hf.elim
          · exact hu
        have hbr : b r = 2 * E_H.ncard := by
          have hfilt : (Finset.univ.filter (· ∈ r.supp)) = Finset.univ := by ext f; simp [huniv]
          simp only [b, hfilt]; rw [Finset.sum_comm, Finset.sum_congr rfl fun e he ↦
            sum_sideCountF_eq_two Φ (hEH_sub (Set.mem_toFinset.mp he)), Finset.sum_const,
            smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
        omega
      · let Rsupp := Finset.univ.filter (· ∈ r.supp)
        let Gedges := Finset.univ.filter (· ∈ G.edgeSet)
        have heven_deg : ∀ w : V, Even (β.toFinset.filter fun e ↦ w ∈ e).card := by
          intro w; rw [← ZMod.natCast_eq_zero_iff_even]
          have h1 : ((β.toFinset.filter fun e ↦ w ∈ e).card : ZMod 2) =
              ∑ e ∈ Gedges, if w ∈ e then ((∑ f ∈ Rsupp,
                sideCountF Φ f e : ℕ) : ZMod 2) else 0 := by
            rw [Finset.card_filter, Nat.cast_sum,
              ← Finset.sum_subset (s₁ := β.toFinset) (s₂ := Gedges)]
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              rw [hcnt_eq e, (Φ.mem_faceSumEdges_iff.mp (Set.mem_toFinset.mp he)).2]
              split_ifs <;> simp
            · exact fun e he ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hEH_sub (hβ_sub (Set.mem_toFinset.mp he))⟩
            · intro e heG hne
              have heG' : e ∈ G.edgeSet := (Finset.mem_filter.mp heG).2
              have hle2 : (∑ f ∈ Rsupp, sideCountF Φ f e) ≤ 2 := by
                rw [← sum_sideCountF_eq_two Φ heG']
                exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              have hne1 : (∑ f ∈ Rsupp, sideCountF Φ f e) ≠ 1 := fun h1 ↦
                hne (Set.mem_toFinset.mpr (Φ.mem_faceSumEdges_iff.mpr ⟨heG', hcnt_eq e ▸ h1⟩))
              have hev : Even (∑ f ∈ Rsupp, sideCountF Φ f e) := by
                have h02 : (∑ f ∈ Rsupp, sideCountF Φ f e) = 0 ∨
                    (∑ f ∈ Rsupp, sideCountF Φ f e) = 2 := by omega
                rcases h02 with h0 | h2 <;> [exact ⟨0, h0⟩; exact ⟨1, h2⟩]
              rw [ZMod.natCast_eq_zero_iff_even.mpr hev]; split_ifs <;> rfl
          have h3 : (∑ e ∈ Gedges,
              if w ∈ e then ((∑ f ∈ Rsupp, sideCountF Φ f e : ℕ) : ZMod 2) else 0) =
              ∑ e ∈ Gedges, ∑ f ∈ Rsupp, if w ∈ e then (sideCountF Φ f e : ZMod 2) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
          rw [h1, h3, Finset.sum_comm]
          exact Finset.sum_eq_zero fun f _ ↦ sum_zmod2_sideCountF_incident_eq_zero Φ f w
        have heven_β : Even β.ncard := by
          obtain ⟨c⟩ := hcol; let A : Finset U := Finset.univ.filter fun u : U ↦ c u = 0
          have hpart : β.toFinset = A.biUnion fun u ↦ β.toFinset.filter fun e ↦ u.1 ∈ e := by
            ext e; simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
            obtain ⟨t, ht, rfl⟩ := hβ_sub (Set.mem_toFinset.mp he)
            induction t using Sym2.ind with | _ x y =>
            have hne : c x ≠ c y := c.valid ht
            have hx0 : c x = 0 ∨ c y = 0 := by
              generalize c x = cx, c y = cy at hne; fin_cases cx <;> fin_cases cy <;> simp_all
            rcases hx0 with hx | hy
            · exact ⟨x, hx, he, Sym2.mem_map.mpr ⟨x, by simp, rfl⟩⟩
            · exact ⟨y, hy, he, Sym2.mem_map.mpr ⟨y, by simp, rfl⟩⟩
          have hdisj : (A : Set U).PairwiseDisjoint fun u ↦ β.toFinset.filter fun e ↦ u.1 ∈ e := by
            intro x hx y hy hxy; rw [Function.onFun, Finset.disjoint_left]; intro e hex hey
            simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            simp only [Finset.mem_filter] at hex hey
            obtain ⟨t, ht, rfl⟩ := hβ_sub (Set.mem_toFinset.mp hex.1)
            induction t using Sym2.ind with | _ a b =>
            have hab : c a ≠ c b := c.valid ht
            obtain ⟨x', hx'm, hx'e⟩ := Sym2.mem_map.mp hex.2
            obtain ⟨y', hy'm, hy'e⟩ := Sym2.mem_map.mp hey.2
            have hx' : x' = x := Subtype.ext hx'e; have hy' : y' = y := Subtype.ext hy'e
            subst hx'; subst hy'; simp only [Sym2.mem_iff] at hx'm hy'm
            rcases hx'm with rfl | rfl <;> rcases hy'm with rfl | rfl <;>
              first | exact hxy rfl | exact hab (hx.trans hy.symm) | exact hab (hy.trans hx.symm)
          rw [Set.ncard_eq_toFinset_card', hpart, Finset.card_biUnion hdisj]
          exact Finset.even_sum _ fun u _ ↦ heven_deg u.1
        have h3_le : 3 ≤ β.ncard := by
          obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hβ_emp
          obtain ⟨t₀, ht₀, rfl⟩ := hβ_sub he₀
          induction t₀ using Sym2.ind with | _ u v =>
          have huv_ne : u.1 ≠ v.1 := fun h ↦ ht₀.ne (Subtype.ext h)
          have hdeg2 : ∀ w : V, w ∈ s(u.1, v.1) → 2 ≤ (β.toFinset.filter fun e ↦ w ∈ e).card := by
            intro w hw; obtain ⟨k, hk⟩ := heven_deg w
            have hpos : 0 < (β.toFinset.filter fun e ↦ w ∈ e).card :=
              Finset.card_pos.mpr ⟨s(u.1, v.1),
                Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr he₀, hw⟩⟩
            omega
          obtain ⟨e₁, he₁_mem, he₁_ne⟩ := Finset.exists_mem_ne (hdeg2 u.1 (by simp)) s(u.1, v.1)
          obtain ⟨e₂, he₂_mem, he₂_ne⟩ := Finset.exists_mem_ne (hdeg2 v.1 (by simp)) s(u.1, v.1)
          simp only [Finset.mem_filter, Set.mem_toFinset] at he₁_mem he₂_mem
          have hv_not_e1 : v.1 ∉ e₁ := fun hv1 ↦ he₁_ne <| by
            obtain ⟨t₁, _, rfl⟩ := hβ_sub he₁_mem.1
            induction t₁ using Sym2.ind with | _ a b =>
            obtain ⟨a', ha'm, ha'e⟩ := Sym2.mem_map.mp he₁_mem.2
            obtain ⟨b', hb'm, hb'e⟩ := Sym2.mem_map.mp hv1
            have ha' : a' = u := Subtype.ext ha'e; have hb' : b' = v := Subtype.ext hb'e
            subst ha'; subst hb'; simp only [Sym2.mem_iff] at ha'm hb'm
            rcases ha'm with rfl | rfl <;> rcases hb'm with rfl | rfl <;>
              first | exact (huv_ne rfl).elim | rfl | exact Sym2.eq_swap
          have h12 : e₁ ≠ e₂ := fun h ↦ hv_not_e1 (h ▸ he₂_mem.2)
          have hsub3 : ({s(u.1, v.1), e₁, e₂} : Finset (Sym2 V)) ⊆ β.toFinset := fun e he ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;>
              exact Set.mem_toFinset.mpr (by first | exact he₀ | exact he₁_mem.1 | exact he₂_mem.1)
          have hcard3 : ({s(u.1, v.1), e₁, e₂} : Finset (Sym2 V)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [he₁_ne.symm, he₂_ne.symm]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
          rw [Set.ncard_eq_toFinset_card']; exact hcard3 ▸ Finset.card_le_card hsub3
        obtain ⟨k, hk⟩ := heven_β; omega
    have h4R : 4 * Nat.card D_del.ConnectedComponent ≤ 2 * E_H.ncard := by
      calc 4 * Nat.card D_del.ConnectedComponent
          = ∑ _r : D_del.ConnectedComponent, 4 := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
                Nat.card_eq_fintype_card]
        _ ≤ ∑ r : D_del.ConnectedComponent, b r := Finset.sum_le_sum fun r _ ↦ h4_le_b r
        _ = 2 * E_H.ncard := hsum_b
    rw [hEH_card] at heuler h4R; omega

/-- **Proposition 18** (`\label{prop:bipartite-max-surface}`, `SurfaceEmbedding` form, no
`Φ.IsStrong` hypothesis): every bipartite (`H.Colorable 2`) simple graph $H$ on $n \ge 3$ vertices
equipped with a closed 2-cell surface embedding `Φ : H.SurfaceEmbedding` has at most
$2n - 2\chi(\Phi)$ edges. -/
theorem ncard_edgeSet_le_two_mul_card_sub_two_mul_eulerChar_of_surfaceEmbedding
    {V : Type*} {H : SimpleGraph V} (Φ : H.SurfaceEmbedding)
    (hcol : H.Colorable 2) (hV : 3 ≤ Nat.card V) :
    (H.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card V : ℤ) - 2 * Φ.eulerChar := by
  have _ : Finite V := Φ.finite_vertex
  have hcol' : (H.induce Set.univ).Colorable 2 := by
    obtain ⟨c⟩ := hcol; exact ⟨⟨fun x ↦ c x.1, fun hab ↦ c.valid hab⟩⟩
  have hb := bipartite_subgraph_edge_bound_of_surfaceEmbedding Φ Set.univ
    (H.induce Set.univ) (le_refl _) hcol' (by rwa [Set.ncard_univ])
  have himg : Sym2.map (Subtype.val : ↥(Set.univ : Set V) → V) '' (H.induce Set.univ).edgeSet =
      H.edgeSet := by
    ext s; induction s using Sym2.ind with | _ a b =>
    simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
    refine ⟨fun ⟨t, ht, hst⟩ ↦ ?_, fun hab ↦ ⟨s(⟨a, trivial⟩, ⟨b, trivial⟩), hab, rfl⟩⟩
    induction t using Sym2.ind with | _ x y =>
    rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ht; exact ht.symm]
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), himg,
    Set.ncard_univ] at hb; exact hb

end HomologicalBound

/-! ### Part 3: Corollary 19 on Closed Surfaces -/

private theorem isBalancedColoring_algIter_of_bipartite_bound {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} {χ : ℤ} (hV : 3 ≤ Nat.card V) (hχ : χ ≤ 2)
    (hbip : ∀ (U : Set V) (H' : SimpleGraph U),
      H' ≤ G.induce U → H'.Colorable 2 → 3 ≤ U.ncard →
        (H'.edgeSet.ncard : ℤ) ≤ 2 * (U.ncard : ℤ) - 2 * χ)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring (algIter (-2 * χ) (maxAlgLoops (Nat.card V) k) φ₀) (-2 * χ) ∧
      ∀ c : Fin k,
        (colorClass (algIter (-2 * χ) (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) - 2 * (χ : ℝ) + 2) / ((k : ℝ) - 2)⌉₊ := by
  have hbal := isBalancedColoring_algIter_maxAlgLoops hk hV (by omega : -4 ≤ -2 * χ)
    (fun U H' hle hcol hU ↦ by have := hbip U H' hle hcol hU; omega) φ₀
  refine ⟨hbal, fun c ↦ ?_⟩
  have hc := hbal c; rw [balancedThreshold_def] at hc
  have hEq : ((Nat.card V : ℝ) + ((-2 * χ : ℤ) : ℝ) + 2) / ((k : ℝ) - 2) =
      ((Nat.card V : ℝ) - 2 * (χ : ℝ) + 2) / ((k : ℝ) - 2) := by push_cast; ring
  rwa [hEq] at hc

/-- **Corollary 19** (`\label{sec:consequences}`, lines 462–464, `SurfaceEmbedding` form):
for $k \ge 3$ and `Φ : G.SurfaceEmbedding` on $n \ge 3$ vertices, **Algorithm 1** rebalances any
$k$-coloring to color classes of size $\le \lceil (n - 2\chi(\Phi) + 2) / (k - 2) \rceil$. -/
theorem isBalancedColoring_algIter_surfaceEmbedding {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding) (hV : 3 ≤ Nat.card V)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring
        (algIter (-2 * Φ.eulerChar) (maxAlgLoops (Nat.card V) k) φ₀) (-2 * Φ.eulerChar) ∧
      ∀ c : Fin k,
        (colorClass (algIter (-2 * Φ.eulerChar) (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) - 2 * (Φ.eulerChar : ℝ) + 2) / ((k : ℝ) - 2)⌉₊ :=
  isBalancedColoring_algIter_of_bipartite_bound hk hV Φ.eulerChar_le_two
    (bipartite_subgraph_edge_bound_of_surfaceEmbedding Φ) φ₀

/-- **Corollary 19** (`\label{sec:consequences}`, lines 462–464, arbitrary possibly disconnected
subgraph form): for any graph $G$ on $n \ge 3$ vertices admitting an injective homomorphism
`f : G →g G₀` into `Φ : G₀.SurfaceEmbedding`, **Algorithm 1** achieves classes of size
$\le \lceil (n - 2\chi(\Phi) + 2) / (k - 2) \rceil$. -/
theorem isBalancedColoring_algIter_subgraph_surfaceEmbedding {V W : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} {G₀ : SimpleGraph W} (Φ : G₀.SurfaceEmbedding)
    (f : G →g G₀) (hf : Function.Injective f) (hV : 3 ≤ Nat.card V)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring
        (algIter (-2 * Φ.eulerChar) (maxAlgLoops (Nat.card V) k) φ₀) (-2 * Φ.eulerChar) ∧
      ∀ c : Fin k,
        (colorClass (algIter (-2 * Φ.eulerChar) (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) - 2 * (Φ.eulerChar : ℝ) + 2) / ((k : ℝ) - 2)⌉₊ := by
  have _ : Finite W := Φ.finite_vertex
  refine isBalancedColoring_algIter_of_bipartite_bound hk hV Φ.eulerChar_le_two ?_ φ₀
  intro U H' hle hcol hU
  let U₀ : Set W := f '' U
  let e : U ≃ U₀ := Equiv.ofBijective (fun x : U ↦ ⟨f x.1, x.1, x.2, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  let H₀ : SimpleGraph U₀ := H'.comap e.symm
  have hfe : ∀ x : U₀, f (e.symm x).1 = x.1 := fun x ↦ congrArg Subtype.val (e.apply_symm_apply x)
  have hle₀ : H₀ ≤ G₀.induce U₀ := fun {x y} hab ↦ by
    change G₀.Adj x.1 y.1; rw [← hfe x, ← hfe y]; exact f.map_rel (hle hab)
  have hcol₀ : H₀.Colorable 2 := by
    obtain ⟨c⟩ := hcol; exact ⟨⟨fun x ↦ c (e.symm x), fun hab ↦ c.valid hab⟩⟩
  have hU₀ : U₀.ncard = U.ncard := Set.ncard_image_of_injective U hf
  have hE₀ : H₀.edgeSet.ncard = H'.edgeSet.ncard := by
    have heq : Sym2.map e '' H'.edgeSet = H₀.edgeSet := by
      ext s; induction s using Sym2.ind with | _ x y =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet, H₀, SimpleGraph.comap_adj]
      refine ⟨fun ⟨t, ht, hst⟩ ↦ ?_, fun hxy ↦ ⟨s(e.symm x, e.symm y), hxy, by simp⟩⟩
      induction t using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using ht
      · simpa using ht.symm
    rw [← heq, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  have hb := bipartite_subgraph_edge_bound_of_surfaceEmbedding Φ U₀ H₀ hle₀ hcol₀
    (hU₀.symm ▸ hU)
  rwa [hE₀, hU₀] at hb

/-- **Corollary 19 for closed orientable surfaces of genus $g$** (`HasOrientableEmbedding` form):
achieves classes of size $\le \lceil (n + 4g - 2) / (k - 2) \rceil$. -/
theorem isBalancedColoring_algIter_hasOrientableEmbedding {V : Type*} [Finite V] {k : ℕ}
    (hk : 3 ≤ k) {G : SimpleGraph V} {g : ℕ} (hG : G.HasOrientableEmbedding g)
    (hV : 3 ≤ Nat.card V) (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring
        (algIter (-2 * (2 - 2 * (g : ℤ))) (maxAlgLoops (Nat.card V) k) φ₀)
        (-2 * (2 - 2 * (g : ℤ))) ∧
      ∀ c : Fin k,
        (colorClass
          (algIter (-2 * (2 - 2 * (g : ℤ))) (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) + 4 * (g : ℝ) - 2) / ((k : ℝ) - 2)⌉₊ := by
  obtain ⟨Φ, hor, hle_g⟩ := (G.hasOrientableEmbedding_iff g).mp hG
  have hχ_eq := Φ.eulerChar_eq_two_sub_two_mul_genus hor
  obtain ⟨hbal, hbound⟩ := isBalancedColoring_algIter_of_bipartite_bound (χ := 2 - 2 * (g : ℤ))
    hk hV (by omega)
    (fun U H' hle hcol hU ↦ by
      have := bipartite_subgraph_edge_bound_of_surfaceEmbedding Φ U H' hle hcol hU; omega) φ₀
  refine ⟨hbal, fun c ↦ ?_⟩
  have hc := hbound c
  have hEq : ((Nat.card V : ℝ) - 2 * ((2 - 2 * (g : ℤ) : ℤ) : ℝ) + 2) / ((k : ℝ) - 2) =
      ((Nat.card V : ℝ) + 4 * (g : ℝ) - 2) / ((k : ℝ) - 2) := by push_cast; ring
  rwa [hEq] at hc

/-- **Corollary 19 for closed orientable surfaces of genus $g$** (`SurfaceEmbedding` form):
achieves classes of size $\le \lceil (n + 4g - 2) / (k - 2) \rceil$. -/
theorem isBalancedColoring_algIter_orientable_genus {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding) (hor : Φ.IsOrientable) (hV : 3 ≤ Nat.card V)
    (φ₀ : G.Coloring (Fin k)) :
    IsBalancedColoring
        (algIter (-2 * (2 - 2 * (Φ.genus : ℤ))) (maxAlgLoops (Nat.card V) k) φ₀)
        (-2 * (2 - 2 * (Φ.genus : ℤ))) ∧
      ∀ c : Fin k,
        (colorClass
          (algIter (-2 * (2 - 2 * (Φ.genus : ℤ))) (maxAlgLoops (Nat.card V) k) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) + 4 * (Φ.genus : ℝ) - 2) / ((k : ℝ) - 2)⌉₊ :=
  isBalancedColoring_algIter_hasOrientableEmbedding hk
    (G.hasOrientableEmbedding_of_surfaceEmbedding Φ hor (le_refl _)) hV φ₀

/-- **Corollary 19 for the torus or Klein bottle ($\chi = 0, k = 4$)** (possibly disconnected
subgraph form): achieves color classes of size $\le \lceil (n + 2) / 2 \rceil$. -/
theorem isBalancedColoring_algIter_subgraph_torus_or_klein_four {V W : Type*} [Finite V]
    {G : SimpleGraph V} {G₀ : SimpleGraph W} (Φ : G₀.SurfaceEmbedding) (hχ : Φ.eulerChar = 0)
    (f : G →g G₀) (hf : Function.Injective f) (hV : 3 ≤ Nat.card V)
    (φ₀ : G.Coloring (Fin 4)) :
    IsBalancedColoring (algIter 0 (maxAlgLoops (Nat.card V) 4) φ₀) 0 ∧
      ∀ c : Fin 4,
        (colorClass (algIter 0 (maxAlgLoops (Nat.card V) 4) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) + 2) / 2⌉₊ := by
  obtain ⟨hbal, hbound⟩ := isBalancedColoring_algIter_subgraph_surfaceEmbedding
    (by decide : 3 ≤ 4) Φ f hf hV φ₀
  rw [hχ] at hbal hbound
  refine ⟨by simpa using hbal, fun c ↦ ?_⟩
  have hc := hbound c
  have hEq : ((Nat.card V : ℝ) - 2 * ((0 : ℤ) : ℝ) + 2) / (((4 : ℕ) : ℝ) - 2) =
      ((Nat.card V : ℝ) + 2) / 2 := by push_cast; ring
  rw [hEq] at hc; simpa using hc

/-- **Corollary 19 for the torus or Klein bottle ($\chi = 0, k = 4$)** (`SurfaceEmbedding` form):
achieves color classes of size $\le \lceil (n + 2) / 2 \rceil$. -/
theorem isBalancedColoring_algIter_torus_or_klein_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding) (hχ : Φ.eulerChar = 0) (hV : 3 ≤ Nat.card V)
    (φ₀ : G.Coloring (Fin 4)) :
    IsBalancedColoring (algIter 0 (maxAlgLoops (Nat.card V) 4) φ₀) 0 ∧
      ∀ c : Fin 4,
        (colorClass (algIter 0 (maxAlgLoops (Nat.card V) 4) φ₀) c).ncard ≤
          ⌈((Nat.card V : ℝ) + 2) / 2⌉₊ :=
  isBalancedColoring_algIter_subgraph_torus_or_klein_four Φ hχ Hom.id Function.injective_id hV φ₀

/-! ### Part 4: Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Proposition 18 and Corollary 19 on concrete closed surfaces:
1. $K_4$ embedded on the sphere ($\chi = 2, g = 0$) satisfies the orientable genus-$0$ balanced
   $4$-coloring bound;
2. $K_{3,3}$ embedded on the torus ($\chi = 0, g = 1$) is bipartite (`Colorable 2`), satisfies the
   Proposition 18 bound $|E| \le 2|V|$, and satisfies the torus $4$-coloring bound. -/
theorem exists_surfaceEmbedding_balanced_witness :
    (∃ (Φ : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0})
      (φ : (⊤ : SimpleGraph (Fin 4)).Coloring (Fin 4)),
      Φ.IsOrientable ∧ Φ.genus = 0 ∧ IsBalancedColoring φ (-4)) ∧
    (∃ (Φ : k33Graph.SurfaceEmbedding.{0, 0}) (φ : k33Graph.Coloring (Fin 4)),
      Φ.IsOrientable ∧ Φ.genus = 1 ∧ Φ.eulerChar = 0 ∧ k33Graph.Colorable 2 ∧
        (k33Graph.edgeSet.ncard : ℤ) ≤ 2 * (Nat.card (Fin 6) : ℤ) - 2 * Φ.eulerChar ∧
        IsBalancedColoring φ 0) := by
  refine ⟨?_, ?_⟩
  · let Φ := completeGraphFin4SurfaceEmbedding
    have hor := isOrientable_completeGraphFin4SurfaceEmbedding
    have hg := genus_completeGraphFin4SurfaceEmbedding
    let φ₀ : (⊤ : SimpleGraph (Fin 4)).Coloring (Fin 4) := ⟨id, fun h ↦ h⟩
    obtain ⟨hbal, _⟩ := isBalancedColoring_algIter_orientable_genus (by decide : 3 ≤ 4) Φ hor
      (by simp) φ₀
    rw [hg] at hbal; exact ⟨Φ, _, hor, hg, by simpa using hbal⟩
  · let Φ := k33TorusEmbedding
    have hcol2 : k33Graph.Colorable 2 :=
      ⟨⟨fun u ↦ ⟨u.1 % 2, Nat.mod_lt _ (by decide)⟩,
        fun {u v} hadj h ↦ (k33Graph_adj_iff u v).mp hadj (congrArg Fin.val h)⟩⟩
    have hedge := ncard_edgeSet_le_two_mul_card_sub_two_mul_eulerChar_of_surfaceEmbedding Φ hcol2
      (by simp)
    let φ₀ : k33Graph.Coloring (Fin 4) :=
      ⟨fun u ↦ ⟨u.1 % 2, by omega⟩,
        fun {u v} hadj h ↦ (k33Graph_adj_iff u v).mp hadj (congrArg Fin.val h)⟩
    obtain ⟨hbal, _⟩ := isBalancedColoring_algIter_torus_or_klein_four Φ
      eulerChar_k33TorusEmbedding (by simp) φ₀
    exact ⟨Φ, _, isOrientable_k33TorusEmbedding, genus_k33TorusEmbedding,
      eulerChar_k33TorusEmbedding, hcol2, hedge, hbal⟩

end Papers.arxiv_2607_13025
