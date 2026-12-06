module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs

import Papers.arxiv_2604_25829.Theta4BlockClass
import Papers.arxiv_2604_25829.Theta4Blocks
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Upper Bound for $\mathrm{ex}_{\mathcal{P}}(n, \Theta_4^{\mathrm{ind}})$

Formalizes Section 2 (`Theorem \ref{theta4}`, upper bound) of `arXiv:2604.25829`
(`main.tex:268-270, 540-565`), proving
$\mathrm{ex}_{\mathcal{P}}(n, \Theta_4^{\mathrm{ind}}) \le \frac{8}{3}(n - 2)$ for every
`5 ≤ n` under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

Sections 1–3 of the upper-bound argument (common-neighbor clique/uniqueness lemmas, triangular
blocks, two-face blocks, and block classification) live in `Theta4CommonNeighbors`,
`Theta4Blocks`, `Theta4TwoFaceBlock`, and `Theta4BlockClass`.

## Main declarations

* `ncard_edgeSet_thetaFour_free_of_isVertexConnected_two`: `3 * |E| ≤ 8 * (|V| - 2)` for
  `2`-vertex-connected $\Theta_4^{\mathrm{ind}}$-free planar graphs on `5 ≤ |V|` vertices.
* `ncard_edgeSet_thetaFour_free_le`: `3 * |E| ≤ 8 * (|V| - 2)` for all finite
  $\Theta_4^{\mathrm{ind}}$-free planar graphs on `5 ≤ |V|` vertices.
* `inducedPlanarExtremalNumber_thetaFour_le`:
  `3 * inducedPlanarExtremalNumber n thetaFourGraph ≤ 8 * (n - 2)` for `5 ≤ n`.
* `inducedPlanarExtremalNumber_thetaFour_le_real`: real-division form for `5 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829):
* Lines 268–270, 540–565 (`\label{theta4}` upper bound):
  `ncard_edgeSet_thetaFour_free_of_isVertexConnected_two`, `ncard_edgeSet_thetaFour_free_le`,
  `inducedPlanarExtremalNumber_thetaFour_le`, `inducedPlanarExtremalNumber_thetaFour_le_real`.

## Formalization notes

None in the upper-bound results formalized in this module.
-/

public section

open Equiv Equiv.Perm SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section UpperBound

/-- The upper bound `3 * |E| ≤ 8 * (|V| - 2)` for `2`-vertex-connected
$\Theta_4^{\mathrm{ind}}$-free planar graphs on `5 ≤ |V|` vertices (`main.tex:545-546`). -/
theorem ncard_edgeSet_thetaFour_free_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hV : 5 ≤ Nat.card V) (h2 : G.IsVertexConnected 2)
    (hpl : G.IsTopologicallyPlanar) (hfree : G.IsInducedSubgraphFree thetaFourGraph) :
    3 * G.edgeSet.ncard ≤ 8 * (Nat.card V - 2) := by
  cases nonempty_fintype V
  obtain ⟨P⟩ := hpl.isWagnerPlanar.hasPlanarRotation_of_isVertexConnected_two h2
  have hsum_le : ∑ B ∈ TriangularBlock.blockFinset P,
      (8 * TriangularBlock.faceContribution P B - 5 * (TriangularBlock.edgeCount P B : ℚ)) ≤
      0 := by
    refine Finset.sum_nonpos fun B _ ↦
      eight_mul_faceContribution_sub_five_mul_edgeCount_le_zero hV h2 hpl hfree P B
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  rw [sum_triangularBlock_faceContribution, ← Nat.cast_sum, sum_triangularBlock_edgeCount]
    at hsum_le
  have hq : (8 : ℚ) * (orbitCount P.facePerm : ℚ) ≤ 5 * (G.edgeSet.ncard : ℚ) := by linarith
  have hnat : 8 * orbitCount P.facePerm ≤ 5 * G.edgeSet.ncard := by
    exact_mod_cast hq
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨w, _, _, hw, _⟩ := exists_two_neighbors_of_isVertexConnected_two h2 v
    exact ⟨w, hw⟩
  have heu := P.euler_formula hnoiso
  rw [Nat.card_eq_fintype_card] at hV ⊢
  omega

private lemma ncard_edgeSet_le_choose_two {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Nat.card V).choose 2 := by
  cases nonempty_fintype V
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    ← card_edgeFinset_top_eq_card_choose_two]
  exact Finset.card_le_card (edgeFinset_mono le_top)

private lemma ncard_edgeSet_partition_subset {V : Type*} {G : SimpleGraph V} [Finite V]
    {v : V} {A B : Set V} (huniv : A ∪ B = Set.univ) (hsub : A ∩ B ⊆ {v})
    (hcross : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w → u ∈ A ∩ B ∨ w ∈ A ∩ B) :
    G.edgeSet.ncard = (G.induce A).edgeSet.ncard + (G.induce B).edgeSet.ncard := by
  classical
  let EA : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ A}
  let EB : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ B}
  have hunion : EA ∪ EB = G.edgeSet := by
    ext e
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := he
      have hx_ab : x ∈ A ∨ x ∈ B := by
        have : x ∈ A ∪ B := huniv ▸ Set.mem_univ x
        exact this
      have hy_ab : y ∈ A ∨ y ∈ B := by
        have : y ∈ A ∪ B := huniv ▸ Set.mem_univ y
        exact this
      rcases hx_ab with hxA | hxB <;> rcases hy_ab with hyA | hyB
      · left; exact ⟨he, fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hxA; exact hyA]⟩
      · rcases hcross x hxA y hyB hxy with hx_ab | hy_ab
        · right; exact ⟨he, fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hx_ab.2; exact hyB]⟩
        · left; exact ⟨he, fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hxA; exact hy_ab.1]⟩
      · rcases hcross y hyA x hxB hxy.symm with hy_ab | hx_ab
        · right; exact ⟨he, fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hxB; exact hy_ab.2]⟩
        · left; exact ⟨he, fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hx_ab.1; exact hyA]⟩
      · right; exact ⟨he, fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hxB; exact hyB]⟩
  have hdisj : Disjoint EA EB := by
    rw [Set.disjoint_left]
    intro e ⟨he, heA⟩ ⟨_, heB⟩
    induction e using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := he
    have hx : x ∈ A ∩ B := ⟨heA x (Sym2.mem_mk_left x y), heB x (Sym2.mem_mk_left x y)⟩
    have hy : y ∈ A ∩ B := ⟨heA y (Sym2.mem_mk_right x y), heB y (Sym2.mem_mk_right x y)⟩
    have hxv := Set.mem_singleton_iff.mp (hsub hx)
    have hyv := Set.mem_singleton_iff.mp (hsub hy)
    exact hxy.ne (hxv.trans hyv.symm)
  have hcard_eq : ∀ T : Set V,
      {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ T}.ncard = (G.induce T).edgeSet.ncard := by
    intro T
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    symm
    let f : (G.induce T).edgeSet → {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ T} := fun ⟨e, he⟩ ↦
      ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with | _ a b =>
        refine ⟨he, fun z hz ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hz
        exact y.2⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_, fun ⟨e, heG, heT⟩ ↦ ?_⟩
      · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)
      · induction e using Sym2.ind with | _ a b =>
        exact ⟨⟨s(⟨a, heT a (Sym2.mem_mk_left a b)⟩, ⟨b, heT b (Sym2.mem_mk_right a b)⟩),
          heG⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite EA) (Set.toFinite EB),
    hcard_eq A, hcard_eq B]

private lemma ncard_edgeSet_thetaFour_free_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsTopologicallyPlanar → G.IsInducedSubgraphFree thetaFourGraph →
      5 ≤ n → 3 * G.edgeSet.ncard ≤ 8 * (n - 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hpl hfree hn5
    have hsmall1 : ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
        H.IsTopologicallyPlanar → H.IsInducedSubgraphFree thetaFourGraph →
        1 ≤ Nat.card W → Nat.card W < n →
        3 * H.edgeSet.ncard ≤ 8 * (Nat.card W - 1) := by
      intro W _ H hHpl hHfree hW1 hWn
      by_cases hW5 : 5 ≤ Nat.card W
      · have := ih (Nat.card W) hWn rfl hHpl hHfree hW5; omega
      · have hle := ncard_edgeSet_le_choose_two H
        have hW_cases : Nat.card W = 1 ∨ Nat.card W = 2 ∨ Nat.card W = 3 ∨
            Nat.card W = 4 := by omega
        rcases hW_cases with hw | hw | hw | hw <;> rw [hw] at hle ⊢
        · have : Nat.choose 1 2 = 0 := by decide
          omega
        · have : Nat.choose 2 2 = 1 := by decide
          omega
        · have : Nat.choose 3 2 = 3 := by decide
          omega
        · have : Nat.choose 4 2 = 6 := by decide
          omega
    have hsmall2 : ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
        H.IsTopologicallyPlanar → H.IsInducedSubgraphFree thetaFourGraph →
        2 ≤ Nat.card W → Nat.card W < n →
        3 * H.edgeSet.ncard ≤ 8 * Nat.card W - 13 := by
      intro W _ H hHpl hHfree hW2 hWn
      by_cases hW5 : 5 ≤ Nat.card W
      · have := ih (Nat.card W) hWn rfl hHpl hHfree hW5; omega
      · have hle := ncard_edgeSet_le_choose_two H
        have hW_cases : Nat.card W = 2 ∨ Nat.card W = 3 ∨ Nat.card W = 4 := by omega
        rcases hW_cases with hw | hw | hw <;> rw [hw] at hle ⊢
        · have : Nat.choose 2 2 = 1 := by decide
          omega
        · have : Nat.choose 3 2 = 3 := by decide
          omega
        · have : Nat.choose 4 2 = 6 := by decide
          omega
    by_cases h2 : G.IsVertexConnected 2
    · rw [← hcard]
      exact ncard_edgeSet_thetaFour_free_of_isVertexConnected_two (hcard ▸ hn5) h2 hpl hfree
    · by_cases hconn : G.Connected
      · have hcard3 : 3 ≤ ENat.card V := by
          rw [ENat.card_eq_coe_natCard, hcard]; exact_mod_cast (by omega : 3 ≤ n)
        rw [isVertexConnected_iff] at h2
        push Not at h2
        obtain ⟨s, hs_lt, hnot_pre⟩ := h2 hcard3
        have hs1 : s.encard ≤ 1 := ENat.lt_two_iff.mp hs_lt
        have hs_ne : s ≠ ∅ := by
          intro hemp
          apply hnot_pre
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          obtain ⟨p⟩ := hconn.preconnected a b
          exact ⟨p.induce sᶜ fun z _ ↦ by simp [hemp]⟩
        obtain ⟨v, hv_eq⟩ : ∃ v : V, s = {v} := by
          obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hs_ne
          exact ⟨v, Set.Subset.antisymm (fun x hx ↦
            Set.mem_singleton_iff.mpr (Set.encard_le_one_iff.mp hs1 x v hx hv))
            (Set.singleton_subset_iff.mpr hv)⟩
        rw [hv_eq] at hnot_pre
        have hex_xy : ∃ x y : ({v}ᶜ : Set V),
            ¬ (G.induce ({v}ᶜ : Set V)).Reachable x y := by
          by_contra hno
          push Not at hno
          exact hnot_pre hno
        obtain ⟨x, y, hxy_nr⟩ := hex_xy
        let C : Set V := Subtype.val '' {w : ({v}ᶜ : Set V) |
          (G.induce ({v}ᶜ : Set V)).Reachable x w}
        let A : Set V := insert v C
        let B : Set V := insert v (({v}ᶜ : Set V) \ C)
        have hvC : v ∉ C := by
          rintro ⟨⟨w, hw⟩, _, h⟩
          exact hw (Set.mem_singleton_iff.mpr h)
        have huniv : A ∪ B = Set.univ := by
          ext z
          simp only [A, B, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          by_cases hzv : z = v
          · exact Or.inl (Or.inl hzv)
          · by_cases hzC : z ∈ C
            · exact Or.inl (Or.inr hzC)
            · exact Or.inr (Or.inr ⟨hzv, hzC⟩)
        have hinter : A ∩ B = {v} := by
          ext z
          simp only [A, B, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hzC, h | ⟨_, hnzC⟩⟩
            · rfl
            · rfl
            · exact h
            · exact (hnzC hzC).elim
          · rintro rfl
            exact ⟨Or.inl rfl, Or.inl rfl⟩
        have hcross : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w → u ∈ A ∩ B ∨ w ∈ A ∩ B := by
          intro u hu w hw huw
          by_cases huv : u = v
          · left; rw [hinter]; exact huv
          · by_cases hwv : w = v
            · right; rw [hinter]; exact hwv
            · exfalso
              have huC : u ∈ C := hu.resolve_left huv
              have hwC : w ∉ C := (hw.resolve_left hwv).2
              obtain ⟨u', hu'r, rfl⟩ := huC
              have hreach_w : (G.induce ({v}ᶜ : Set V)).Reachable x ⟨w, hwv⟩ :=
                hu'r.trans (SimpleGraph.Adj.reachable huw)
              exact hwC ⟨⟨w, hwv⟩, hreach_w, rfl⟩
        have hedge := ncard_edgeSet_partition_subset huniv (hinter.subset) hcross
        have hsumV : Nat.card A + Nat.card B = n + 1 := by
          have h := Set.ncard_union_add_ncard_inter A B
          rw [huniv, hinter, Set.ncard_univ, Set.ncard_singleton, hcard] at h
          simpa [Nat.card_coe_set_eq] using h.symm
        have ha2 : 2 ≤ Nat.card A := by
          have hxA : x.1 ∈ A := Or.inr ⟨x, SimpleGraph.Reachable.refl x, rfl⟩
          have hvA : v ∈ A := Or.inl rfl
          have hne_xv : x.1 ≠ v := fun h ↦ x.2 (Set.mem_singleton_iff.mpr h)
          have hsub : ({v, x.1} : Set V) ⊆ A := fun z hz ↦ by
            rcases hz with rfl | rfl <;> [exact hvA; exact hxA]
          have hle := Set.ncard_le_ncard hsub (Set.toFinite A)
          rw [Set.ncard_pair hne_xv.symm, ← Nat.card_coe_set_eq] at hle
          exact hle
        have hb2 : 2 ≤ Nat.card B := by
          have hyC : y.1 ∉ C := by
            rintro ⟨w, hw, hweq⟩
            have hyw : y = w := Subtype.ext hweq.symm
            exact hxy_nr (hyw ▸ hw)
          have hyB : y.1 ∈ B := Or.inr ⟨y.2, hyC⟩
          have hvB : v ∈ B := Or.inl rfl
          have hne_yv : y.1 ≠ v := fun h ↦ y.2 (Set.mem_singleton_iff.mpr h)
          have hsub : ({v, y.1} : Set V) ⊆ B := fun z hz ↦ by
            rcases hz with rfl | rfl <;> [exact hvB; exact hyB]
          have hle := Set.ncard_le_ncard hsub (Set.toFinite B)
          rw [Set.ncard_pair hne_yv.symm, ← Nat.card_coe_set_eq] at hle
          exact hle
        have ha_lt : Nat.card A < n := by omega
        have hb_lt : Nat.card B < n := by omega
        have hA := hsmall2 (G.induce A) (hpl.induce A) (hfree.induce A) ha2 ha_lt
        have hB := hsmall2 (G.induce B) (hpl.induce B) (hfree.induce B) hb2 hb_lt
        rw [hedge]
        omega
      · have hneV : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
        obtain ⟨v₀⟩ := hneV
        let A : Set V := {w : V | G.Reachable v₀ w}
        let B : Set V := Aᶜ
        have huniv : A ∪ B = Set.univ := Set.union_compl_self A
        have hinter : A ∩ B = ∅ := Set.inter_compl_self A
        have hcross : ∀ u ∈ A, ∀ w ∈ B, G.Adj u w → u ∈ A ∩ B ∨ w ∈ A ∩ B := by
          intro u hu w hw huw
          exfalso
          exact hw (hu.trans huw.reachable)
        have hedge := ncard_edgeSet_partition_subset (v := v₀) huniv (by simp [hinter]) hcross
        have hsumV : Nat.card A + Nat.card B = n := by
          have h := Set.ncard_add_ncard_compl A (Set.toFinite A) (Set.toFinite Aᶜ)
          change A.ncard + B.ncard = Nat.card V at h
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard] at h
          exact h
        have ha1 : 1 ≤ Nat.card A := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_pos (Set.toFinite A)).mpr ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
        have hb_ne : B.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
          refine hconn (@SimpleGraph.Connected.mk _ G (fun a b ↦ ?_) ⟨v₀⟩)
          have ha : G.Reachable v₀ a := by change a ∈ A; rw [hempty]; trivial
          have hb : G.Reachable v₀ b := by change b ∈ A; rw [hempty]; trivial
          exact ha.symm.trans hb
        have hb1 : 1 ≤ Nat.card B := by
          rw [Nat.card_coe_set_eq]
          exact (Set.ncard_pos (Set.toFinite B)).mpr hb_ne
        have ha_lt : Nat.card A < n := by omega
        have hb_lt : Nat.card B < n := by omega
        have hA := hsmall1 (G.induce A) (hpl.induce A) (hfree.induce A) ha1 ha_lt
        have hB := hsmall1 (G.induce B) (hpl.induce B) (hfree.induce B) hb1 hb_lt
        rw [hedge]
        omega

/-- **Theorem 1.1 (`\label{theta4}`, upper bound on graphs)**: every finite
$\Theta_4^{\mathrm{ind}}$-free planar graph on `5 ≤ |V|` vertices satisfies
`3 * |E(G)| ≤ 8 * (|V| - 2)` (`main.tex:268-270, 540-565`). -/
theorem ncard_edgeSet_thetaFour_free_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV : 5 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar)
    (hfree : G.IsInducedSubgraphFree thetaFourGraph) :
    3 * G.edgeSet.ncard ≤ 8 * (Nat.card V - 2) :=
  ncard_edgeSet_thetaFour_free_aux (Nat.card V) rfl hpl hfree hV

/-- **Theorem 1.1 (`\label{theta4}`, upper bound)**: for every `5 ≤ n`,
`3 * inducedPlanarExtremalNumber n thetaFourGraph ≤ 8 * (n - 2)`. -/
theorem inducedPlanarExtremalNumber_thetaFour_le {n : ℕ} (hn : 5 ≤ n) :
    3 * inducedPlanarExtremalNumber n thetaFourGraph ≤ 8 * (n - 2) := by
  have hdiv : inducedPlanarExtremalNumber n thetaFourGraph ≤ 8 * (n - 2) / 3 := by
    rw [inducedPlanarExtremalNumber_le_iff]
    intro G hpl hfree
    have hle := ncard_edgeSet_thetaFour_free_le (by simpa only [Nat.card_fin] using hn) hpl hfree
    rw [Nat.card_fin] at hle
    omega
  omega

/-- Real-division formulation of the upper bound in **Theorem 1.1 (`\label{theta4}`)**:
for every `5 ≤ n`,
`(inducedPlanarExtremalNumber n thetaFourGraph : ℝ) ≤ (8 : ℝ) / 3 * ((n : ℝ) - 2)`. -/
theorem inducedPlanarExtremalNumber_thetaFour_le_real {n : ℕ} (hn : 5 ≤ n) :
    (inducedPlanarExtremalNumber n thetaFourGraph : ℝ) ≤ (8 : ℝ) / 3 * ((n : ℝ) - 2) := by
  have h := inducedPlanarExtremalNumber_thetaFour_le hn
  have hr : (3 : ℝ) * (inducedPlanarExtremalNumber n thetaFourGraph : ℝ) ≤
      8 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hcast] at hr
  linarith

end UpperBound

end Papers.arxiv_2604_25829
