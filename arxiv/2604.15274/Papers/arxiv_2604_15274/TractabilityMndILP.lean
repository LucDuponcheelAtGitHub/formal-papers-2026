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

public import Papers.arxiv_2604_15274.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Type-Endpoint Preorders and ILP Formulation for Mixed Neighborhood Diversity (`arXiv:2604.15274`)

This module formalizes the mixed-type quotient structure, WLOG independent-set type merging,
**Claim 27** (`\label{claim:proper-preorder-colorings}`, `paper.tex:954–958, 1479–1486`), the
literal-endpoint counterexample (`paper.tex:994, 1502`, eq. `(1g)` on `K_2, k = 2`), and the
repaired **Claim 28** (`\label{claim:ilp-correctness}`, `paper.tex:1024–1027, 1488–1511`) used in
**Theorem 23** (`\label{thm:fpt-ndm}`), under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».MixedGraph.TypeEdge`, `MixedGraph.TypeArc`: quotient edge and arc
  relations between distinct mixed neighborhood types (`paper.tex:935–938`).
* `Papers.«arxiv-2604.15274».TypeEndpointPreorder`, `TypeEndpointPreorder.IsProper`,
  `CorrespondsToPreorder`: type-endpoint preorders, properness, and coloring correspondence
  (`paper.tex:943–952`).
* `Papers.«arxiv-2604.15274».PreorderILPSolution`: the integer linear program for a proper
  preorder `p` parameterized by endpoint upper bound `endpointCap` (`endpointCap = k` is literal
  `c_i ∈ [k]`, `endpointCap = k + 1` is repaired `c_i ∈ [k + 1]`).

## Main results

* `Papers.«arxiv-2604.15274».claim_proper_preorder_colorings`: **Claim 27**
  (`\label{claim:proper-preorder-colorings}`).
* `Papers.«arxiv-2604.15274».claim_ilp_correctness_literal_counterexample`: counterexample to the
  literal eq. `(1g)` (`c_i ∈ [k]`) on `K_2` with `k = 2`.
* `Papers.«arxiv-2604.15274».claim_ilp_correctness`: repaired **Claim 28**
  (`\label{claim:ilp-correctness}`) with `c_i ∈ [k + 1]`.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib

/-! ### 1. Mixed-Type Quotient Relations and Independent-Set Merging -/

namespace MixedGraph

universe u

variable {V : Type u}

/-- Undirected edge relation `{C₁, C₂} ∈ E(G)` between distinct mixed types (`paper.tex:936`). -/
@[expose] def TypeEdge (G : MixedGraph V) (C₁ C₂ : Quotient G.mixedTypeSetoid) : Prop :=
  C₁ ≠ C₂ ∧ ∃ u v : V, Quotient.mk G.mixedTypeSetoid u = C₁ ∧
    Quotient.mk G.mixedTypeSetoid v = C₂ ∧ G.Edge u v

/-- Directed arc relation `(C₁, C₂) ∈ A(G)` between mixed types (`paper.tex:936`). -/
@[expose] def TypeArc (G : MixedGraph V) (C₁ C₂ : Quotient G.mixedTypeSetoid) : Prop :=
  ∃ u v : V, Quotient.mk G.mixedTypeSetoid u = C₁ ∧
    Quotient.mk G.mixedTypeSetoid v = C₂ ∧ G.Arc u v

theorem typeEdge_iff_forall (G : MixedGraph V) {C₁ C₂ : Quotient G.mixedTypeSetoid}
    (hne : C₁ ≠ C₂) :
    G.TypeEdge C₁ C₂ ↔
      ∀ u v : V, Quotient.mk G.mixedTypeSetoid u = C₁ →
        Quotient.mk G.mixedTypeSetoid v = C₂ → G.Edge u v := by
  constructor
  · rintro ⟨_, u₀, v₀, hu₀, hv₀, he₀⟩ u v hu hv
    have htu : G.SameMixedType u₀ u := Quotient.exact (hu₀.trans hu.symm)
    have htv : G.SameMixedType v₀ v := Quotient.exact (hv₀.trans hv.symm)
    have huv₀ : v₀ ≠ u₀ := fun h ↦ hne (hu₀.symm.trans ((congrArg _ h.symm).trans hv₀))
    have hvu : v₀ ≠ u := fun h ↦ hne (hu.symm.trans ((congrArg _ h.symm).trans hv₀))
    have huv : u ≠ v := fun h ↦ hne (hu.symm.trans ((congrArg _ h).trans hv))
    have h1 : G.Edge u v₀ := by
      have hm : v₀ ∈ G.undirNeigh u₀ \ {u} := ⟨he₀, hvu⟩
      rw [htu.1] at hm
      exact hm.1
    have h2 : G.Edge u v := by
      have hm : u ∈ G.undirNeigh v₀ \ {v} := ⟨h1.symm, huv⟩
      rw [htv.1] at hm
      exact hm.1.symm
    exact h2
  · intro hall
    refine ⟨hne, ?_⟩
    obtain ⟨u, rfl⟩ := Quotient.exists_rep C₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep C₂
    exact ⟨u, v, rfl, rfl, hall u v rfl rfl⟩

theorem typeArc_iff_forall (G : MixedGraph V) {C₁ C₂ : Quotient G.mixedTypeSetoid} :
    G.TypeArc C₁ C₂ ↔
      ∀ u v : V, Quotient.mk G.mixedTypeSetoid u = C₁ →
        Quotient.mk G.mixedTypeSetoid v = C₂ → G.Arc u v := by
  constructor
  · rintro ⟨u₀, v₀, hu₀, hv₀, ha₀⟩ u v hu hv
    have htu : G.SameMixedType u₀ u := Quotient.exact (hu₀.trans hu.symm)
    have htv : G.SameMixedType v₀ v := Quotient.exact (hv₀.trans hv.symm)
    have h1 : G.Arc u v₀ := by
      have hm : v₀ ∈ G.outNeigh u₀ := ha₀
      rw [htu.2.2] at hm
      exact hm
    have h2 : G.Arc u v := by
      have hm : u ∈ G.inNeigh v₀ := h1
      rw [htv.2.1] at hm
      exact hm
    exact h2
  · intro hall
    obtain ⟨u, rfl⟩ := Quotient.exists_rep C₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep C₂
    exact ⟨u, v, rfl, rfl, hall u v rfl rfl⟩

theorem TypeArc.ne {G : MixedGraph V} {C₁ C₂ : Quotient G.mixedTypeSetoid}
    (h : G.TypeArc C₁ C₂) : C₁ ≠ C₂ := by
  rintro rfl
  obtain ⟨u, v, hu, hv, ha⟩ := h
  exact (Quotient.exact (hu.trans hv.symm)).not_arc ha

/-- Every mixed type of `G` induces an undirected clique in `G.edgeGraph`. -/
@[expose] def AllTypesClique (G : MixedGraph V) : Prop :=
  ∀ u v : V, G.SameMixedType u v → u ≠ v → G.Edge u v

/-- A mixed type `C` induces an independent set (no internal undirected edges or arcs). -/
def IsIndepType (G : MixedGraph V) (C : Quotient G.mixedTypeSetoid) : Prop :=
  ∀ u v : V, Quotient.mk G.mixedTypeSetoid u = C →
    Quotient.mk G.mixedTypeSetoid v = C → ¬ G.Edge u v

/-- Every mixed type is either an undirected clique or an independent set. -/
theorem clique_or_indep_of_type (G : MixedGraph V) (C : Quotient G.mixedTypeSetoid) :
    (∀ u v : V, Quotient.mk G.mixedTypeSetoid u = C →
        Quotient.mk G.mixedTypeSetoid v = C → u ≠ v → G.Edge u v) ∨
      G.IsIndepType C := by
  have hS := (G.lem_ndm_equiv_relation).2 {v : V | Quotient.mk G.mixedTypeSetoid v = C}
    (fun _ _ hu hv ↦ Quotient.exact (hu.trans hv.symm))
  rcases hS.2 with hcl | hind
  · left
    intro u v hu hv hne
    have hadj := hcl hu hv hne
    rw [underlyingGraph_adj] at hadj
    rcases hadj with he | ha | ha
    · exact he
    · exact (hS.1 hu hv ha).elim
    · exact (hS.1 hv hu ha).elim
  · right
    intro u v hu hv he
    exact hind hu hv he.ne (Or.inl he)

/-- WLOG independent-set type merging (`paper.tex:929–933`): repeatedly deleting one vertex from any
non-singleton independent-set mixed type yields an induced subgraph `G'` in which every mixed type
is a clique, `G'` is `k`-colorable iff `G` is `k`-colorable, and `mnd(G') ≤ mnd(G)`. -/
theorem exists_allTypesClique_merge [Finite V] (G : MixedGraph V) :
    ∃ (S : Set V),
      (G.induce S).AllTypesClique ∧
      (∀ k : ℕ, (G.induce S).Colorable k ↔ G.Colorable k) ∧
      (G.induce S).mixedNeighborhoodDiversity ≤ G.mixedNeighborhoodDiversity := by
  classical
  suffices hrec : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : MixedGraph W),
      Fintype.card W ≤ n →
      ∃ (S : Set W),
        (H.induce S).AllTypesClique ∧
        (∀ k : ℕ, (H.induce S).Colorable k ↔ H.Colorable k) ∧
        (H.induce S).mixedNeighborhoodDiversity ≤ H.mixedNeighborhoodDiversity by
    let _ : Fintype V := Fintype.ofFinite V
    exact hrec (Fintype.card V) G le_rfl
  intro n
  induction n with
  | zero =>
    intro W _ H hcard
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨Set.univ, fun u ↦ isEmptyElim u.1, fun k ↦ ?_, ?_⟩
    · constructor
      · rintro ⟨c⟩
        exact ⟨{
          color := fun v ↦ isEmptyElim v
          valid_edge := fun {u} _ ↦ isEmptyElim u
          valid_arc := fun {u} _ ↦ isEmptyElim u }⟩
      · rintro ⟨c⟩
        exact ⟨{
          color := fun v ↦ isEmptyElim v.1
          valid_edge := fun {u} _ ↦ isEmptyElim u.1
          valid_arc := fun {u} _ ↦ isEmptyElim u.1 }⟩
    · have _ : IsEmpty {v : W // v ∈ (Set.univ : Set W)} := ⟨fun v ↦ isEmptyElim v.1⟩
      simp [mixedNeighborhoodDiversity_of_isEmpty]
  | succ n ih =>
    intro W _ H hcard
    by_cases hall : H.AllTypesClique
    · refine ⟨Set.univ, fun u v hsame hne ↦ ?_, fun k ↦ ?_, ?_⟩
      · have hsame' : H.SameMixedType u.1 v.1 := by
          refine ⟨?_, ?_, ?_⟩
          · ext w
            have hw := Set.ext_iff.mp hsame.1 ⟨w, trivial⟩
            simpa [Set.mem_sdiff, Set.mem_singleton_iff, mem_undirNeigh_iff, induce_edge,
              Subtype.ext_iff] using hw
          · ext w
            have hw := Set.ext_iff.mp hsame.2.1 ⟨w, trivial⟩
            simpa [mem_inNeigh_iff, induce_arc] using hw
          · ext w
            have hw := Set.ext_iff.mp hsame.2.2 ⟨w, trivial⟩
            simpa [mem_outNeigh_iff, induce_arc] using hw
        exact hall u.1 v.1 hsame' (Subtype.coe_ne_coe.mpr hne)
      · constructor
        · rintro ⟨c⟩
          exact ⟨{
            color := fun v ↦ c.color ⟨v, trivial⟩
            valid_edge := fun he ↦ c.valid_edge he
            valid_arc := fun ha ↦ c.valid_arc ha }⟩
        · rintro ⟨c⟩
          exact ⟨{
            color := fun v ↦ c.color v.1
            valid_edge := fun he ↦ c.valid_edge he
            valid_arc := fun ha ↦ c.valid_arc ha }⟩
      · have hsurj : Function.Surjective (fun q : Quotient H.mixedTypeSetoid ↦
            Quotient.liftOn q (fun v ↦ Quotient.mk (H.induce Set.univ).mixedTypeSetoid ⟨v, trivial⟩)
              fun a b hab ↦ Quotient.sound ⟨by
                ext ⟨w, _⟩
                have hw := Set.ext_iff.mp hab.1 w
                simpa [Set.mem_sdiff, Set.mem_singleton_iff, mem_undirNeigh_iff, induce_edge,
                  Subtype.ext_iff] using hw,
                by ext ⟨w, _⟩; simpa [mem_inNeigh_iff, induce_arc] using Set.ext_iff.mp hab.2.1 w,
                by
                  ext ⟨w, _⟩
                  simpa [mem_outNeigh_iff, induce_arc] using Set.ext_iff.mp hab.2.2 w⟩) := by
          intro q; obtain ⟨⟨v, _⟩, rfl⟩ := Quotient.exists_rep q
          exact ⟨Quotient.mk _ v, rfl⟩
        have _ : Finite (Quotient H.mixedTypeSetoid) :=
          Finite.of_surjective _ Quotient.mk_surjective
        have _ : Finite (Quotient (H.induce Set.univ).mixedTypeSetoid) :=
          Finite.of_surjective _ Quotient.mk_surjective
        let _ : Fintype (Quotient H.mixedTypeSetoid) := Fintype.ofFinite _
        let _ : Fintype (Quotient (H.induce Set.univ).mixedTypeSetoid) := Fintype.ofFinite _
        simpa [mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card] using
          Fintype.card_le_of_surjective _ hsurj
    · -- There exist distinct `u, v : W` of the same mixed type with `¬ H.Edge u v`.
      unfold AllTypesClique at hall
      push Not at hall
      obtain ⟨u, v, hsame, huv_ne, hno_edge⟩ := hall
      let S₁ : Set W := {w : W | w ≠ v}
      let H₁ := H.induce S₁
      have huS₁ : u ∈ S₁ := huv_ne
      have hcard₁ : Fintype.card {w : W // w ∈ S₁} ≤ n := by
        have hlt : Fintype.card {w : W // w ∈ S₁} < Fintype.card W := by
          have heq : Fintype.card {w : W // w ∈ S₁} = (Finset.univ.erase v).card := by
            rw [Fintype.card_subtype]
            congr 1; ext w; simp [S₁]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.zero_lt_one
        omega
      -- Single-vertex deletion preserves `Colorable k` and does not increase `mnd`:
      have hcol₁ : ∀ k : ℕ, H₁.Colorable k ↔ H.Colorable k := fun k ↦ by
        constructor
        · rintro ⟨c⟩
          refine ⟨{
            color := fun w ↦ if hw : w = v then c.color ⟨u, huS₁⟩ else c.color ⟨w, hw⟩
            valid_edge := fun {a b} he ↦ by
              by_cases hav : a = v <;> by_cases hbv : b = v
              · subst a; subst b; exact (H.not_edge_self v he).elim
              · subst a
                have hbu : b ≠ u := fun h ↦ by subst h; exact hno_edge he.symm
                have he' : H.Edge u b := by
                  have hm : b ∈ H.undirNeigh v \ {u} := ⟨he, hbu⟩
                  rw [← hsame.1] at hm
                  exact hm.1
                simp only [↓reduceDIte, hbv]
                exact c.valid_edge (u := ⟨u, huS₁⟩) (v := ⟨b, hbv⟩) he'
              · subst b
                have hau : a ≠ u := fun h ↦ by subst h; exact hno_edge he
                have he' : H.Edge a u := by
                  have hm : a ∈ H.undirNeigh v \ {u} := ⟨he.symm, hau⟩
                  rw [← hsame.1] at hm
                  exact hm.1.symm
                simp only [hav, ↓reduceDIte]
                exact c.valid_edge (u := ⟨a, hav⟩) (v := ⟨u, huS₁⟩) he'
              · simp only [hav, hbv, ↓reduceDIte]
                exact c.valid_edge (u := ⟨a, hav⟩) (v := ⟨b, hbv⟩) he
            valid_arc := fun {a b} ha ↦ by
              by_cases hav : a = v <;> by_cases hbv : b = v
              · subst a; subst b; exact (H.not_arc_self v ha).elim
              · subst a
                have ha' : H.Arc u b := by
                  have hm : b ∈ H.outNeigh v := ha; rw [← hsame.2.2] at hm; exact hm
                simp only [↓reduceDIte, hbv]
                exact c.valid_arc (u := ⟨u, huS₁⟩) (v := ⟨b, hbv⟩) ha'
              · subst b
                have ha' : H.Arc a u := by
                  have hm : a ∈ H.inNeigh v := ha; rw [← hsame.2.1] at hm; exact hm
                simp only [hav, ↓reduceDIte]
                exact c.valid_arc (u := ⟨a, hav⟩) (v := ⟨u, huS₁⟩) ha'
              · simp only [hav, hbv, ↓reduceDIte]
                exact c.valid_arc (u := ⟨a, hav⟩) (v := ⟨b, hbv⟩) ha }⟩
        · rintro ⟨c⟩
          exact ⟨{
            color := fun w ↦ c.color w.1
            valid_edge := fun he ↦ c.valid_edge he
            valid_arc := fun ha ↦ c.valid_arc ha }⟩
      have hmnd₁ : H₁.mixedNeighborhoodDiversity ≤ H.mixedNeighborhoodDiversity := by
        let f : W → {w : W // w ∈ S₁} := fun w ↦ if hw : w = v then ⟨u, huS₁⟩ else ⟨w, hw⟩
        have hf_same : ∀ w : W, H.SameMixedType w (f w).1 := fun w ↦ by
          dsimp only [f]; split_ifs with hw
          · subst hw; exact hsame.symm
          · exact SameMixedType.refl H w
        let φ : Quotient H.mixedTypeSetoid → Quotient H₁.mixedTypeSetoid :=
          fun q ↦ Quotient.liftOn q (fun w ↦ Quotient.mk H₁.mixedTypeSetoid (f w))
            fun a b hab ↦ Quotient.sound <| by
              have h1 : H.SameMixedType (f a).1 (f b).1 :=
                (hf_same a).symm.trans (hab.trans (hf_same b))
              refine ⟨?_, ?_, ?_⟩
              · ext z
                have hz := Set.ext_iff.mp h1.1 z.1
                simpa [H₁, Set.mem_sdiff, Set.mem_singleton_iff, mem_undirNeigh_iff, induce_edge,
                  Subtype.ext_iff] using hz
              · ext z
                simpa [H₁, mem_inNeigh_iff, induce_arc] using Set.ext_iff.mp h1.2.1 z.1
              · ext z
                simpa [H₁, mem_outNeigh_iff, induce_arc] using Set.ext_iff.mp h1.2.2 z.1
        have hsurj : Function.Surjective φ := by
          intro q
          obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep q
          refine ⟨Quotient.mk H.mixedTypeSetoid w, ?_⟩
          change Quotient.mk H₁.mixedTypeSetoid (f w) = Quotient.mk H₁.mixedTypeSetoid ⟨w, hw⟩
          simp only [f, show ¬ w = v from hw, ↓reduceDIte]
        have _ : Finite (Quotient H.mixedTypeSetoid) :=
          Finite.of_surjective _ Quotient.mk_surjective
        have _ : Finite (Quotient H₁.mixedTypeSetoid) :=
          Finite.of_surjective _ Quotient.mk_surjective
        let _ : Fintype (Quotient H.mixedTypeSetoid) := Fintype.ofFinite _
        let _ : Fintype (Quotient H₁.mixedTypeSetoid) := Fintype.ofFinite _
        simpa [mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card] using
          Fintype.card_le_of_surjective φ hsurj
      -- Apply IH to `H₁`:
      obtain ⟨S₂, hclq₂, hcol₂, hmnd₂⟩ := ih H₁ hcard₁
      let S : Set W := Subtype.val '' S₂
      let e : {x : {w : W // w ∈ S₁} // x ∈ S₂} ≃ {w : W // w ∈ S} :=
        { toFun := fun ⟨⟨w, hw1⟩, hw2⟩ ↦ ⟨w, ⟨⟨w, hw1⟩, hw2, rfl⟩⟩
          invFun := fun ⟨w, hw⟩ ↦ by
            have hw1 : w ∈ S₁ := by obtain ⟨⟨x, hx1⟩, _, rfl⟩ := hw; exact hx1
            have hw2 : (⟨w, hw1⟩ : {x : W // x ∈ S₁}) ∈ S₂ := by
              obtain ⟨⟨x, hx1⟩, hx2, hxw⟩ := hw; subst hxw; exact hx2
            exact ⟨⟨w, hw1⟩, hw2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have he_edge : ∀ x y, (H.induce S).Edge (e x) (e y) ↔ (H₁.induce S₂).Edge x y :=
        fun _ _ ↦ Iff.rfl
      have he_arc : ∀ x y, (H.induce S).Arc (e x) (e y) ↔ (H₁.induce S₂).Arc x y :=
        fun _ _ ↦ Iff.rfl
      have he_edge_symm : ∀ a b, (H₁.induce S₂).Edge (e.symm a) (e.symm b) ↔
          (H.induce S).Edge a b := fun a b ↦ by
        rw [← he_edge, e.apply_symm_apply, e.apply_symm_apply]
      have he_arc_symm : ∀ a b, (H₁.induce S₂).Arc (e.symm a) (e.symm b) ↔
          (H.induce S).Arc a b := fun a b ↦ by
        rw [← he_arc, e.apply_symm_apply, e.apply_symm_apply]
      refine ⟨S, ?_, fun k ↦ ?_, ?_⟩
      · intro a b hsame_ab hne_ab
        have hsame' : (H₁.induce S₂).SameMixedType (e.symm a) (e.symm b) := by
          refine ⟨?_, ?_, ?_⟩
          · ext z
            have hz := Set.ext_iff.mp hsame_ab.1 (e z)
            simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_undirNeigh_iff] at hz ⊢
            rw [← he_edge, ← he_edge, e.apply_symm_apply, e.apply_symm_apply,
              e.eq_symm_apply, e.eq_symm_apply]
            exact hz
          · ext z
            have hz := Set.ext_iff.mp hsame_ab.2.1 (e z)
            simp only [mem_inNeigh_iff] at hz ⊢
            rw [← he_arc, ← he_arc, e.apply_symm_apply, e.apply_symm_apply]
            exact hz
          · ext z
            have hz := Set.ext_iff.mp hsame_ab.2.2 (e z)
            simp only [mem_outNeigh_iff] at hz ⊢
            rw [← he_arc, ← he_arc, e.apply_symm_apply, e.apply_symm_apply]
            exact hz
        have he := hclq₂ _ _ hsame' (e.symm.injective.ne hne_ab)
        exact (he_edge_symm a b).mp he
      · have heq_col : (H.induce S).Colorable k ↔ (H₁.induce S₂).Colorable k := by
          constructor
          · rintro ⟨c⟩
            exact ⟨{
              color := fun x ↦ c.color (e x)
              valid_edge := fun he ↦ c.valid_edge ((he_edge _ _).mpr he)
              valid_arc := fun ha ↦ c.valid_arc ((he_arc _ _).mpr ha) }⟩
          · rintro ⟨c⟩
            exact ⟨{
              color := fun x ↦ c.color (e.symm x)
              valid_edge := fun he ↦ c.valid_edge ((he_edge_symm _ _).mpr he)
              valid_arc := fun ha ↦ c.valid_arc ((he_arc_symm _ _).mpr ha) }⟩
        exact heq_col.trans ((hcol₂ k).trans (hcol₁ k))
      · have hsurj : Function.Surjective (fun q : Quotient (H₁.induce S₂).mixedTypeSetoid ↦
            Quotient.liftOn q (fun x ↦ Quotient.mk (H.induce S).mixedTypeSetoid (e x))
              fun a b hab ↦ Quotient.sound ⟨by
                ext z
                have hz := Set.ext_iff.mp hab.1 (e.symm z)
                simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_undirNeigh_iff] at hz ⊢
                rw [← he_edge_symm, ← he_edge_symm, e.symm_apply_apply,
                  e.symm_apply_apply, ← e.symm_apply_eq, ← e.symm_apply_eq]
                exact hz,
                by ext z
                   have hz := Set.ext_iff.mp hab.2.1 (e.symm z)
                   simp only [mem_inNeigh_iff] at hz ⊢
                   rw [← he_arc_symm, ← he_arc_symm, e.symm_apply_apply, e.symm_apply_apply]
                   exact hz,
                by ext z
                   have hz := Set.ext_iff.mp hab.2.2 (e.symm z)
                   simp only [mem_outNeigh_iff] at hz ⊢
                   rw [← he_arc_symm, ← he_arc_symm, e.symm_apply_apply, e.symm_apply_apply]
                   exact hz⟩) := by
          intro q; obtain ⟨y, rfl⟩ := Quotient.exists_rep q
          exact ⟨Quotient.mk _ (e.symm y), by
            change Quotient.mk _ (e (e.symm y)) = Quotient.mk _ y
            rw [e.apply_symm_apply]⟩
        have _ : Finite (Quotient (H₁.induce S₂).mixedTypeSetoid) :=
          Finite.of_surjective _ Quotient.mk_surjective
        have _ : Finite (Quotient (H.induce S).mixedTypeSetoid) :=
          Finite.of_surjective _ Quotient.mk_surjective
        let _ : Fintype (Quotient (H₁.induce S₂).mixedTypeSetoid) := Fintype.ofFinite _
        let _ : Fintype (Quotient (H.induce S).mixedTypeSetoid) := Fintype.ofFinite _
        have hle_iso : (H.induce S).mixedNeighborhoodDiversity ≤
            (H₁.induce S₂).mixedNeighborhoodDiversity := by
          simpa [mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card] using
            Fintype.card_le_of_surjective _ hsurj
        exact hle_iso.trans (hmnd₂.trans hmnd₁)

end MixedGraph

/-! ### 2. Type-Endpoint Preorders and Claim 27 (`claim:proper-preorder-colorings`) -/

/-- A *type-endpoint preorder* `p` over type set `T` (`paper.tex:943–946`), assigning to each
type `C : T` two indices `low C < high C` in `Fin numEndpoints`. -/
@[ext]
structure TypeEndpointPreorder (T : Type*) where
  /-- Number of distinct endpoint levels `ℓ`. -/
  numEndpoints : ℕ
  /-- Lower endpoint index `p⁻(C)`. -/
  low : T → Fin numEndpoints
  /-- Upper endpoint index `p⁺(C)`. -/
  high : T → Fin numEndpoints
  /-- Every type has strictly ordered endpoints `p⁻(C) < p⁺(C)`. -/
  low_lt_high : ∀ C : T, low C < high C

/-- A type-endpoint preorder `p` is *proper* for `G` (`paper.tex:952`) if `p⁺(C₁) ≤ p⁻(C₂)` for
every inter-type arc `(C₁, C₂) ∈ A(G)`. -/
@[expose] def TypeEndpointPreorder.IsProper {V : Type*} (G : MixedGraph V)
    (p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid)) : Prop :=
  ∀ C₁ C₂ : Quotient G.mixedTypeSetoid, G.TypeArc C₁ C₂ → p.high C₁ ≤ p.low C₂

theorem TypeEndpointPreorder.isProper_iff {V : Type*} {G : MixedGraph V}
    {p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid)} :
    p.IsProper G ↔
      ∀ C₁ C₂ : Quotient G.mixedTypeSetoid, G.TypeArc C₁ C₂ → p.high C₁ ≤ p.low C₂ := Iff.rfl

/-- A `k`-coloring `c : V → Fin k` *corresponds* to type-endpoint preorder `p` (`paper.tex:947–951`)
if there is a strictly ascending sequence `seq : Fin p.numEndpoints → ℕ` bounded by `k` (so
intervals `[seq i, seq (i + 1))` partition colors in `{0, ..., k - 1}`) such that for every
vertex `v`, `c v ∈ [seq (p⁻([v])), seq (p⁺([v])))`. -/
def CorrespondsToPreorder {V : Type*} (G : MixedGraph V) {k : ℕ}
    (p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid)) (c : V → Fin k) : Prop :=
  ∃ seq : Fin p.numEndpoints → ℕ,
    StrictMono seq ∧
    (∀ i, seq i ≤ k) ∧
    ∀ v : V,
      seq (p.low (Quotient.mk G.mixedTypeSetoid v)) ≤ (c v).1 ∧
      (c v).1 < seq (p.high (Quotient.mk G.mixedTypeSetoid v))

/-- **Claim 27 (`\label{claim:proper-preorder-colorings}`, `paper.tex:954–958, 1479–1486`)**:
1. Given a proper type-endpoint preorder `p`, any `k`-coloring `c` corresponding to `p` respects
   all directed arcs of `G`.
2. Conversely, any proper `k`-coloring of a finite mixed graph `G` corresponds to at least one
   proper type-endpoint preorder `p` with `p.numEndpoints ≤ 2 * mnd(G)`. -/
theorem claim_proper_preorder_colorings {V : Type*} [Finite V] (G : MixedGraph V) (k : ℕ) :
    (∀ (p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid)) (c : V → Fin k),
      p.IsProper G → CorrespondsToPreorder G p c →
      ∀ ⦃u v : V⦄, G.Arc u v → c u < c v) ∧
    (∀ c : G.ProperColoring k,
      ∃ p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid),
        p.numEndpoints ≤ 2 * G.mixedNeighborhoodDiversity ∧
        p.IsProper G ∧
        CorrespondsToPreorder G p c.color) := by
  classical
  constructor
  · intro p c hprop ⟨seq, hmono, _, hcov⟩ u v ha
    have hta : G.TypeArc (Quotient.mk G.mixedTypeSetoid u) (Quotient.mk G.mixedTypeSetoid v) :=
      ⟨u, v, rfl, rfl, ha⟩
    have hle : p.high (Quotient.mk G.mixedTypeSetoid u) ≤
        p.low (Quotient.mk G.mixedTypeSetoid v) := hprop _ _ hta
    have hseq : seq (p.high (Quotient.mk G.mixedTypeSetoid u)) ≤
        seq (p.low (Quotient.mk G.mixedTypeSetoid v)) := hmono.monotone hle
    have hu := (hcov u).2
    have hv := (hcov v).1
    exact Fin.lt_def.mpr (by omega)
  · intro c
    let _ : Fintype V := Fintype.ofFinite V
    have _ : Finite (Quotient G.mixedTypeSetoid) :=
      Finite.of_surjective _ Quotient.mk_surjective
    let _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
    let colSet (C : Quotient G.mixedTypeSetoid) : Finset ℕ :=
      (Finset.univ.filter fun v : V ↦ Quotient.mk G.mixedTypeSetoid v = C).image
        fun v ↦ (c.color v).1
    have hmem_colSet : ∀ v : V, (c.color v).1 ∈ colSet (Quotient.mk G.mixedTypeSetoid v) :=
      fun v ↦ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, rfl⟩
    have hcolSet_ne : ∀ C : Quotient G.mixedTypeSetoid, (colSet C).Nonempty := fun C ↦ by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep C
      exact ⟨(c.color v).1, hmem_colSet v⟩
    let cMin (C : Quotient G.mixedTypeSetoid) : ℕ := (colSet C).min' (hcolSet_ne C)
    let cMax (C : Quotient G.mixedTypeSetoid) : ℕ := (colSet C).max' (hcolSet_ne C) + 1
    have hcMin_le : ∀ v : V, cMin (Quotient.mk G.mixedTypeSetoid v) ≤ (c.color v).1 := fun v ↦
      Finset.min'_le (colSet (Quotient.mk G.mixedTypeSetoid v)) _ (hmem_colSet v)
    have hcMax_gt : ∀ v : V, (c.color v).1 < cMax (Quotient.mk G.mixedTypeSetoid v) := fun v ↦
      Nat.lt_succ_of_le
        (Finset.le_max' (colSet (Quotient.mk G.mixedTypeSetoid v)) _ (hmem_colSet v))
    have hcMin_lt_cMax : ∀ C : Quotient G.mixedTypeSetoid, cMin C < cMax C := fun C ↦ by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep C
      exact lt_of_le_of_lt (hcMin_le v) (hcMax_gt v)
    have hcMax_le_k : ∀ C : Quotient G.mixedTypeSetoid, cMax C ≤ k := fun C ↦ by
      have hmem := Finset.max'_mem (colSet C) (hcolSet_ne C)
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      have hlt := (c.color v).2
      dsimp only [cMax]
      omega
    let E : Finset ℕ := Finset.univ.biUnion fun C : Quotient G.mixedTypeSetoid ↦ {cMin C, cMax C}
    have hmin_mem : ∀ C, cMin C ∈ E := fun C ↦
      Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, by simp⟩
    have hmax_mem : ∀ C, cMax C ∈ E := fun C ↦
      Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, by simp⟩
    have hE_card : E.card ≤ 2 * G.mixedNeighborhoodDiversity := by
      rw [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card]
      calc E.card
          ≤ ∑ C : Quotient G.mixedTypeSetoid, ({cMin C, cMax C} : Finset ℕ).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ : Quotient G.mixedTypeSetoid, 2 :=
            Finset.sum_le_sum fun C _ ↦ Finset.card_le_two
        _ = 2 * Fintype.card (Quotient G.mixedTypeSetoid) := by
            simp [Finset.sum_const, mul_comm]
    let emb : Fin E.card ↪o ℕ := E.orderEmbOfFin rfl
    let iso : Fin E.card ≃o E := E.orderIsoOfFin rfl
    let p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid) :=
      { numEndpoints := E.card
        low := fun C ↦ iso.symm ⟨cMin C, hmin_mem C⟩
        high := fun C ↦ iso.symm ⟨cMax C, hmax_mem C⟩
        low_lt_high := fun C ↦ by
          rw [iso.symm.lt_iff_lt]
          exact hcMin_lt_cMax C }
    have hemb_low : ∀ C, emb (p.low C) = cMin C := fun C ↦ by
      have := congrArg Subtype.val (iso.apply_symm_apply ⟨cMin C, hmin_mem C⟩)
      exact this
    have hemb_high : ∀ C, emb (p.high C) = cMax C := fun C ↦ by
      have := congrArg Subtype.val (iso.apply_symm_apply ⟨cMax C, hmax_mem C⟩)
      exact this
    refine ⟨p, hE_card, ?_, ?_⟩
    · intro C₁ C₂ hta
      have hmax_in := Finset.max'_mem (colSet C₁) (hcolSet_ne C₁)
      have hmin_in := Finset.min'_mem (colSet C₂) (hcolSet_ne C₂)
      obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hmax_in
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hmin_in
      have ha : G.Arc u v :=
        G.typeArc_iff_forall.mp hta u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
      have hlt : (c.color u).1 < (c.color v).1 := c.valid_arc ha
      have hle_val : cMax C₁ ≤ cMin C₂ := by
        dsimp only [cMax, cMin]; omega
      change iso.symm ⟨cMax C₁, hmax_mem C₁⟩ ≤ iso.symm ⟨cMin C₂, hmin_mem C₂⟩
      rw [iso.symm.le_iff_le]
      exact hle_val
    · refine ⟨emb, emb.strictMono, fun i ↦ ?_, fun v ↦ ?_⟩
      · have hmem : emb i ∈ E := E.orderEmbOfFin_mem rfl i
        obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with h1 | h2
        · rw [h1]; exact (le_of_lt (hcMin_lt_cMax C)).trans (hcMax_le_k C)
        · rw [h2]; exact hcMax_le_k C
      · rw [hemb_low, hemb_high]
        exact ⟨hcMin_le v, hcMax_gt v⟩

/-! ### 3. Preorder ILP, Literal Counterexample (`K_2, k = 2`), and Repaired Claim 28 -/

/-- Classical `Finset` of all mixed types of a finite mixed graph `G`. -/
noncomputable def mixedTypeFinset {V : Type*} [Finite V] (G : MixedGraph V) :
    Finset (Quotient G.mixedTypeSetoid) :=
  let _ : Finite (Quotient G.mixedTypeSetoid) := Finite.of_surjective _ Quotient.mk_surjective
  (Set.finite_univ (α := Quotient G.mixedTypeSetoid)).toFinset

/-- Classical `Finset` of all subsets of mixed types of `G`. -/
noncomputable def allTypeSubsets {V : Type*} [Finite V] (G : MixedGraph V) :
    Finset (Finset (Quotient G.mixedTypeSetoid)) :=
  (mixedTypeFinset G).powerset

/-- Classical `Finset` of all vertices of `G` belonging to mixed type `C`. -/
noncomputable def typeClassFinset {V : Type*} [Fintype V] (G : MixedGraph V)
    (C : Quotient G.mixedTypeSetoid) : Finset V :=
  @Finset.filter V (fun v ↦ Quotient.mk G.mixedTypeSetoid v = C) (Classical.decPred _) Finset.univ

theorem mem_mixedTypeFinset {V : Type*} [Finite V] (G : MixedGraph V)
    (C : Quotient G.mixedTypeSetoid) : C ∈ mixedTypeFinset G := by
  simp [mixedTypeFinset]

theorem mem_allTypeSubsets {V : Type*} [Finite V] (G : MixedGraph V)
    (S : Finset (Quotient G.mixedTypeSetoid)) : S ∈ allTypeSubsets G := by
  simp [allTypeSubsets, Finset.subset_iff, mem_mixedTypeFinset]

theorem mem_typeClassFinset_iff {V : Type*} [Fintype V] (G : MixedGraph V)
    (C : Quotient G.mixedTypeSetoid) (v : V) :
    v ∈ typeClassFinset G C ↔ Quotient.mk G.mixedTypeSetoid v = C := by
  simp [typeClassFinset]

/-- A feasible solution to the preorder ILP (`paper.tex:1494–1504`) with endpoint upper bound
`c_i < endpointCap` (`endpointCap = k` corresponds to literal `c_i ∈ [k]` in 1-based indexing;
`endpointCap = k + 1` corresponds to repaired `c_i ∈ [k + 1]`). -/
@[ext]
structure PreorderILPSolution {V : Type*} [Fintype V] (G : MixedGraph V)
    (p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid)) (k endpointCap : ℕ) where
  /-- Endpoint color variables `c_i` (0-based, corresponding to `c_i - 1` in 1-based indexing). -/
  cVar : Fin p.numEndpoints → ℕ
  /-- Subset-interval count variables `x_{S', i}`. -/
  xVar : Finset (Quotient G.mixedTypeSetoid) → Fin (p.numEndpoints - 1) → ℕ
  /-- Endpoint bound `c_i < endpointCap` (`paper.tex:1502`). -/
  cVar_lt : ∀ i, cVar i < endpointCap
  /-- Count upper bound `x_{S', i} ≤ k` (`paper.tex:1503`). -/
  xVar_le : ∀ S i, xVar S i ≤ k
  /-- Strict monotonicity `c_i + 1 ≤ c_{i+1}` (`paper.tex:1495`). -/
  cVar_strictMono : ∀ (i : ℕ) (hi : i + 1 < p.numEndpoints),
    cVar ⟨i, by omega⟩ + 1 ≤ cVar ⟨i + 1, hi⟩
  /-- Interval capacity `∑_{S'} x_{S', i} ≤ c_{i+1} - c_i` (`paper.tex:1496`). -/
  interval_cap : ∀ i : Fin (p.numEndpoints - 1),
    (∑ S ∈ allTypeSubsets G, xVar S i) ≤ cVar ⟨i.1 + 1, by omega⟩ - cVar ⟨i.1, by omega⟩
  /-- Zero colors before `p⁻(C)` (`paper.tex:1497`). -/
  lower_zero : ∀ C : Quotient G.mixedTypeSetoid,
    ∑ i ∈ Finset.univ.filter (fun i : Fin (p.numEndpoints - 1) ↦ i.1 < (p.low C).1),
      ∑ S ∈ @Finset.filter _ (fun S : Finset (Quotient G.mixedTypeSetoid) ↦ C ∈ S)
          (Classical.decPred _) (allTypeSubsets G),
        xVar S i = 0
  /-- Exact clique size inside `[p⁻(C), p⁺(C))` (`paper.tex:1498`). -/
  clique_size : ∀ C : Quotient G.mixedTypeSetoid,
    ∑ i ∈ Finset.univ.filter
        (fun i : Fin (p.numEndpoints - 1) ↦ (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1),
      ∑ S ∈ @Finset.filter _ (fun S : Finset (Quotient G.mixedTypeSetoid) ↦ C ∈ S)
          (Classical.decPred _) (allTypeSubsets G),
        xVar S i =
      (typeClassFinset G C).card
  /-- Zero colors at or after `p⁺(C)` (`paper.tex:1499`). -/
  upper_zero : ∀ C : Quotient G.mixedTypeSetoid,
    ∑ i ∈ Finset.univ.filter (fun i : Fin (p.numEndpoints - 1) ↦ (p.high C).1 ≤ i.1),
      ∑ S ∈ @Finset.filter _ (fun S : Finset (Quotient G.mixedTypeSetoid) ↦ C ∈ S)
          (Classical.decPred _) (allTypeSubsets G),
        xVar S i = 0
  /-- No two adjacent types share a color (`paper.tex:1500–1501`). -/
  edge_zero : ∀ (i : Fin (p.numEndpoints - 1)) (S : Finset (Quotient G.mixedTypeSetoid)),
    (∃ C₁ ∈ S, ∃ C₂ ∈ S, G.TypeEdge C₁ C₂) → xVar S i = 0

/-- Undirected `K_2` as a mixed graph on `Fin 2` (used for the literal-ILP counterexample). -/
def k2MixedGraph : MixedGraph (Fin 2) where
  edgeGraph := ⊤
  arcGraph := { Adj := fun _ _ ↦ False }
  arc_loopless := PaperLib.Digraph.isLoopless_iff.mpr fun _ h ↦ h
  disjoint_edge_arc := fun _ h ↦ h

/-- **Literal-ILP Counterexample (`paper.tex:994, 1502`, eq. `(1g)`)**:
Under the literal endpoint bound `c_i ∈ [k]` (`endpointCap = k`, i.e., `0 ≤ c_i < k`), Claim 28
fails on the acyclic clique `K_2` with `k = 2`: `K_2` satisfies all standing hypotheses
(acyclic, every mixed type is a clique, `mnd(K_2) = 1`), admits a proper preorder `p` with
`ℓ = 2` endpoints and a proper `2`-coloring corresponding to `p`, yet NO feasible solution exists
to the literal ILP (`endpointCap = 2`), because `0 ≤ c_0 < c_1 < 2` forces `c_1 - c_0 = 1 < 2 =
|K_2|`. -/
theorem claim_ilp_correctness_literal_counterexample :
    k2MixedGraph.IsAcyclic ∧
    k2MixedGraph.AllTypesClique ∧
    k2MixedGraph.mixedNeighborhoodDiversity = 1 ∧
    ∃ (p : TypeEndpointPreorder (Quotient k2MixedGraph.mixedTypeSetoid))
      (c : k2MixedGraph.ProperColoring 2),
      p.numEndpoints = 2 ∧
      p.IsProper k2MixedGraph ∧
      CorrespondsToPreorder k2MixedGraph p c.color ∧
      IsEmpty (PreorderILPSolution k2MixedGraph p 2 2) := by
  classical
  have hacyc : k2MixedGraph.IsAcyclic := by
    rw [MixedGraph.isAcyclic_iff_irrefl_transGen]
    intro v hv; cases hv with | single h => exact h | tail _ h => exact h
  have hsame : ∀ u v : Fin 2, k2MixedGraph.SameMixedType u v := fun u v ↦ by
    refine ⟨?_, rfl, rfl⟩
    ext w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
      k2MixedGraph, MixedGraph.edge_iff_edgeGraph_adj, SimpleGraph.top_adj]
    tauto
  have hclq : k2MixedGraph.AllTypesClique := fun u v _ hne ↦ hne
  have hmnd : k2MixedGraph.mixedNeighborhoodDiversity = 1 := by
    rw [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card]
    have huniq : Unique (Quotient k2MixedGraph.mixedTypeSetoid) :=
      { default := Quotient.mk _ 0
        uniq := fun q ↦ by
          obtain ⟨u, rfl⟩ := Quotient.exists_rep q
          exact Quotient.sound (hsame u 0) }
    exact Fintype.card_unique
  let p : TypeEndpointPreorder (Quotient k2MixedGraph.mixedTypeSetoid) :=
    { numEndpoints := 2
      low := fun _ ↦ ⟨0, by decide⟩
      high := fun _ ↦ ⟨1, by decide⟩
      low_lt_high := fun _ ↦ by decide }
  let c : k2MixedGraph.ProperColoring 2 :=
    { color := id
      valid_edge := fun he ↦ he
      valid_arc := fun h ↦ h.elim }
  refine ⟨hacyc, hclq, hmnd, p, c, rfl, fun _ _ ⟨_, _, _, _, ha⟩ ↦ ha.elim, ?_, ⟨fun sol ↦ ?_⟩⟩
  · refine ⟨fun i ↦ 2 * i.1, fun i j hij ↦ by dsimp only; omega, fun i ↦ by fin_cases i <;> decide,
      fun v ↦ by fin_cases v <;> simp [p, c]⟩
  · have hc0 := sol.cVar_lt ⟨0, by decide⟩
    have hc1 := sol.cVar_lt ⟨1, by decide⟩
    have hmono : sol.cVar ⟨0, by decide⟩ + 1 ≤ sol.cVar ⟨1, by decide⟩ :=
      sol.cVar_strictMono 0 (by decide)
    have hcap : (∑ S ∈ allTypeSubsets k2MixedGraph, sol.xVar S ⟨0, by decide⟩) ≤
        sol.cVar ⟨1, by decide⟩ - sol.cVar ⟨0, by decide⟩ :=
      sol.interval_cap ⟨0, by decide⟩
    have hsz := sol.clique_size (Quotient.mk k2MixedGraph.mixedTypeSetoid 0)
    have hcard : (typeClassFinset k2MixedGraph (Quotient.mk k2MixedGraph.mixedTypeSetoid 0)).card =
        2 := by
      have heq : typeClassFinset k2MixedGraph (Quotient.mk k2MixedGraph.mixedTypeSetoid 0) =
          Finset.univ := by
        ext v
        simp only [mem_typeClassFinset_iff, Finset.mem_univ, iff_true]
        exact Quotient.sound (s := k2MixedGraph.mixedTypeSetoid) (hsame v 0)
      rw [heq]; decide
    rw [hcard] at hsz
    have hfilt_i : (Finset.univ.filter fun i : Fin (2 - 1) ↦
        (p.low (Quotient.mk k2MixedGraph.mixedTypeSetoid 0)).1 ≤ i.1 ∧
        i.1 < (p.high (Quotient.mk k2MixedGraph.mixedTypeSetoid 0)).1) = {⟨0, by decide⟩} := by
      ext i; fin_cases i; simp [p]
    rw [hfilt_i, Finset.sum_singleton] at hsz
    have hle_sum : ∑ S ∈ @Finset.filter _
          (fun S : Finset (Quotient k2MixedGraph.mixedTypeSetoid) ↦
            Quotient.mk k2MixedGraph.mixedTypeSetoid 0 ∈ S)
          (Classical.decPred _) (allTypeSubsets k2MixedGraph),
          sol.xVar S ⟨0, by decide⟩ ≤
        ∑ S ∈ allTypeSubsets k2MixedGraph, sol.xVar S ⟨0, by decide⟩ :=
      Finset.sum_le_sum_of_subset (@Finset.filter_subset _ _ (Classical.decPred _) _)
    omega

/-- **Claim 28 (`\label{claim:ilp-correctness}`, `paper.tex:1024–1027, 1488–1511`, repaired
endpoint bound `c_i ∈ [k + 1]`)**:
For a finite mixed graph `G` in which every mixed type induces a clique and a proper
type-endpoint preorder `p`, the repaired ILP (`endpointCap = k + 1`, i.e., `c_i ∈ {0, ..., k}`)
has a feasible solution if and only if `G` admits a proper `k`-coloring corresponding to `p`. -/
theorem claim_ilp_correctness {V : Type*} [Fintype V] (G : MixedGraph V)
    (hclq : G.AllTypesClique)
    (p : TypeEndpointPreorder (Quotient G.mixedTypeSetoid)) (hprop : p.IsProper G) (k : ℕ) :
    Nonempty (PreorderILPSolution G p k (k + 1)) ↔
      ∃ c : G.ProperColoring k, CorrespondsToPreorder G p c.color := by
  classical
  have _ : Finite (Quotient G.mixedTypeSetoid) :=
    Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
  constructor
  · -- Soundness: construct a proper `k`-coloring from a feasible ILP solution.
    rintro ⟨sol⟩
    -- Helper: strict monotonicity of `sol.cVar` on arbitrary `i < j`:
    have hc_strict : StrictMono sol.cVar := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ (i : ℕ) (hi : i + d < p.numEndpoints),
          sol.cVar ⟨i, by omega⟩ + d ≤ sol.cVar ⟨i + d, hi⟩ := by
        intro d
        induction d with
        | zero => intro i _; simp
        | succ d ih =>
          intro i hi
          have h1 := ih i (by omega)
          have h2 := sol.cVar_strictMono (i + d) hi
          have heq : (⟨i + (d + 1), hi⟩ : Fin p.numEndpoints) = ⟨i + d + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq]
          omega
      have hd := hstep (b.1 - a.1) a.1 (by omega)
      have heqb : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin p.numEndpoints) = b :=
        Fin.ext (by dsimp only; omega)
      have heqa : (⟨a.1, by omega⟩ : Fin p.numEndpoints) = a := Fin.ext rfl
      rw [heqb, heqa] at hd
      omega
    -- List all subsets of `Quotient G.mixedTypeSetoid` in a fixed arbitrary order:
    let allSubs : List (Finset (Quotient G.mixedTypeSetoid)) := (allTypeSubsets G).toList
    have hallSubs_nodup : allSubs.Nodup := Finset.nodup_toList _
    have hallSubs_mem : ∀ S, S ∈ allSubs := fun S ↦ Finset.mem_toList.mpr (mem_allTypeSubsets G S)
    -- For each interval `i` and subset `S`, assign an explicit contiguous sub-block of colors
    -- `[base i S, base i S + sol.xVar S i)` inside `[sol.cVar i, sol.cVar (i + 1))`:
    let idxOf (S : Finset (Quotient G.mixedTypeSetoid)) : ℕ := allSubs.idxOf S
    let offset (i : Fin (p.numEndpoints - 1)) (S : Finset (Quotient G.mixedTypeSetoid)) : ℕ :=
      sol.cVar ⟨i.1, by omega⟩ +
        ((allSubs.take (idxOf S)).map fun S' ↦ sol.xVar S' i).sum
    let block (i : Fin (p.numEndpoints - 1)) (S : Finset (Quotient G.mixedTypeSetoid)) :
        Finset ℕ :=
      Finset.Ico (offset i S) (offset i S + sol.xVar S i)
    -- Every color in `block i S` lies in `[sol.cVar i, sol.cVar (i + 1))`:
    have hblock_sub : ∀ (i : Fin (p.numEndpoints - 1)) (S : Finset (Quotient G.mixedTypeSetoid))
        (d : ℕ), d ∈ block i S →
        sol.cVar ⟨i.1, by omega⟩ ≤ d ∧ d < sol.cVar ⟨i.1 + 1, by omega⟩ := by
      intro i S d hd
      simp only [block, Finset.mem_Ico] at hd
      have hidx_lt : idxOf S < allSubs.length := List.idxOf_lt_length_iff.mpr (hallSubs_mem S)
      have htake_sum : ((allSubs.take (idxOf S)).map fun S' ↦ sol.xVar S' i).sum + sol.xVar S i ≤
          ∑ S' ∈ allTypeSubsets G, sol.xVar S' i := by
        have htake1 : allSubs.take (idxOf S + 1) = allSubs.take (idxOf S) ++ [S] := by
          rw [List.take_succ_eq_append_getElem hidx_lt, List.getElem_idxOf]
        have hsub : (allSubs.take (idxOf S + 1)).Sublist allSubs := List.take_sublist _ _
        have hsum_le : ((allSubs.take (idxOf S + 1)).map fun S' ↦ sol.xVar S' i).sum ≤
            (allSubs.map fun S' ↦ sol.xVar S' i).sum :=
          (hsub.map _).sum_le_sum fun _ _ ↦ Nat.zero_le _
        have hall_sum : (allSubs.map fun S' ↦ sol.xVar S' i).sum =
            ∑ S' ∈ allTypeSubsets G, sol.xVar S' i := by
          rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
        rw [htake1, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton] at hsum_le
        omega
      have hcap := sol.interval_cap i
      have hmono := sol.cVar_strictMono i.1 (by omega)
      dsimp only [offset] at hd
      omega
    -- Blocks `(i₁, S₁)` and `(i₂, S₂)` are pairwise disjoint whenever `(i₁, S₁) ≠ (i₂, S₂)`:
    have hblock_disj : ∀ (i₁ i₂ : Fin (p.numEndpoints - 1))
        (S₁ S₂ : Finset (Quotient G.mixedTypeSetoid)),
        (i₁, S₁) ≠ (i₂, S₂) → Disjoint (block i₁ S₁) (block i₂ S₂) := by
      intro i₁ i₂ S₁ S₂ hne
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      by_cases hi : i₁ = i₂
      · subst hi
        have hS : S₁ ≠ S₂ := fun h ↦ hne (Prod.ext rfl h)
        have hidx_ne : idxOf S₁ ≠ idxOf S₂ := by
          intro heq
          have h1 : allSubs[idxOf S₁]'(List.idxOf_lt_length_iff.mpr (hallSubs_mem S₁)) = S₁ :=
            List.getElem_idxOf _
          have h2 : allSubs[idxOf S₂]'(List.idxOf_lt_length_iff.mpr (hallSubs_mem S₂)) = S₂ :=
            List.getElem_idxOf _
          exact hS (h1.symm.trans ((by congr 1 : allSubs[idxOf S₁]'(List.idxOf_lt_length_iff.mpr
            (hallSubs_mem S₁)) = allSubs[idxOf S₂]'(List.idxOf_lt_length_iff.mpr
              (hallSubs_mem S₂))).trans h2))
        have horder : ∀ (A B : Finset (Quotient G.mixedTypeSetoid)),
            idxOf A < idxOf B → offset i₁ A + sol.xVar A i₁ ≤ offset i₁ B := by
          intro A B hlt
          dsimp only [offset]
          have hltA : idxOf A < allSubs.length := List.idxOf_lt_length_iff.mpr (hallSubs_mem A)
          have htake1 : allSubs.take (idxOf A + 1) = allSubs.take (idxOf A) ++ [A] := by
            rw [List.take_succ_eq_append_getElem hltA, List.getElem_idxOf]
          have hsub : (allSubs.take (idxOf A + 1)).Sublist (allSubs.take (idxOf B)) := by
            rw [show allSubs.take (idxOf A + 1) = (allSubs.take (idxOf B)).take (idxOf A + 1) by
              rw [List.take_take, Nat.min_eq_left (by omega)]]
            exact List.take_sublist _ _
          have hsum_le : ((allSubs.take (idxOf A + 1)).map fun S' ↦ sol.xVar S' i₁).sum ≤
              ((allSubs.take (idxOf B)).map fun S' ↦ sol.xVar S' i₁).sum :=
            (hsub.map _).sum_le_sum fun _ _ ↦ Nat.zero_le _
          rw [htake1, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton] at hsum_le
          omega
        simp only [block, Finset.mem_Ico] at hd1 hd2
        rcases lt_or_gt_of_ne hidx_ne with hlt | hlt
        · have := horder S₁ S₂ hlt; omega
        · have := horder S₂ S₁ hlt; omega
      · have h1 := hblock_sub i₁ S₁ d hd1
        have h2 := hblock_sub i₂ S₂ d hd2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
        · have hle : sol.cVar ⟨i₁.1 + 1, by omega⟩ ≤ sol.cVar ⟨i₂.1, by omega⟩ :=
            hc_strict.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
        · have hle : sol.cVar ⟨i₂.1 + 1, by omega⟩ ≤ sol.cVar ⟨i₁.1, by omega⟩ :=
            hc_strict.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
    -- For each type `C`, collect all colors allocated to `C` across intervals in `[p⁻(C), p⁺(C))`:
    let pairsFor (C : Quotient G.mixedTypeSetoid) :
        Finset (Fin (p.numEndpoints - 1) × Finset (Quotient G.mixedTypeSetoid)) :=
      (Finset.univ.filter fun i : Fin (p.numEndpoints - 1) ↦
          (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1) ×ˢ
        (@Finset.filter _ (fun S : Finset (Quotient G.mixedTypeSetoid) ↦ C ∈ S)
          (Classical.decPred _) (allTypeSubsets G))
    let colorPool (C : Quotient G.mixedTypeSetoid) : Finset ℕ :=
      (pairsFor C).biUnion fun q ↦ block q.1 q.2
    have hpool_card : ∀ C : Quotient G.mixedTypeSetoid,
        (colorPool C).card = (typeClassFinset G C).card := by
      intro C
      rw [Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hblock_disj q₁.1 q₂.1 q₁.2 q₂.2 hne)]
      have hcard_b : ∀ q : Fin (p.numEndpoints - 1) × Finset (Quotient G.mixedTypeSetoid),
          (block q.1 q.2).card = sol.xVar q.2 q.1 := fun q ↦ by
        simp [block, Nat.card_Ico]
      simp_rw [hcard_b]
      rw [Finset.sum_product]
      exact sol.clique_size C
    -- Every color `d ∈ colorPool C` lies in `[sol.cVar (p⁻(C)), sol.cVar (p⁺(C)))` (and `< k`):
    have hpool_range : ∀ C d, d ∈ colorPool C →
        sol.cVar (p.low C) ≤ d ∧ d < sol.cVar (p.high C) ∧ d < k := by
      intro C d hd
      obtain ⟨⟨i, S⟩, hq, hdb⟩ := Finset.mem_biUnion.mp hd
      simp only [pairsFor, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hlow, hhigh⟩ := hblock_sub i S d hdb
      have h1 : sol.cVar (p.low C) ≤ sol.cVar ⟨i.1, by omega⟩ :=
        hc_strict.monotone (Fin.mk_le_mk.mpr hq.1.1)
      have hhigh_lt := (p.high C).2
      have h2 : sol.cVar ⟨i.1 + 1, by omega⟩ ≤ sol.cVar (p.high C) :=
        hc_strict.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hq.1.2))
      have h3 : sol.cVar (p.high C) < k + 1 := sol.cVar_lt (p.high C)
      omega
    -- Biject each type class `{v | [v] = C}` onto `colorPool C`:
    have hex_bij : ∀ C : Quotient G.mixedTypeSetoid,
        ∃ f : {v : V // Quotient.mk G.mixedTypeSetoid v = C} → ℕ,
          Function.Injective f ∧ ∀ x, f x ∈ colorPool C := fun C ↦ by
      have hcard_eq : (typeClassFinset G C).card = (colorPool C).card := (hpool_card C).symm
      let eq1 : {v : V // Quotient.mk G.mixedTypeSetoid v = C} ≃ typeClassFinset G C :=
        { toFun := fun ⟨v, hv⟩ ↦ ⟨v, (mem_typeClassFinset_iff G C v).mpr hv⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨v, (mem_typeClassFinset_iff G C v).mp hv⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let eq2 : typeClassFinset G C ≃ colorPool C := Fintype.equivOfCardEq (by
        simp [Fintype.card_coe, hcard_eq])
      refine ⟨fun x ↦ (eq2 (eq1 x)).1, fun x y h ↦ eq1.injective (eq2.injective (Subtype.ext h)),
        fun x ↦ (eq2 (eq1 x)).2⟩
    choose fClass hfClass_inj hfClass_mem using hex_bij
    let col : V → Fin k := fun v ↦
      ⟨fClass (Quotient.mk G.mixedTypeSetoid v) ⟨v, rfl⟩,
        (hpool_range _ _ (hfClass_mem _ ⟨v, rfl⟩)).2.2⟩
    refine ⟨{
      color := col
      valid_edge := fun {u v} he heq ↦ by
        have hval := congrArg Fin.val heq
        dsimp only [col] at hval
        by_cases hC : Quotient.mk G.mixedTypeSetoid u = Quotient.mk G.mixedTypeSetoid v
        · have hfEq : ∀ (C₁ C₂ : Quotient G.mixedTypeSetoid) (h : C₁ = C₂)
              (x : {w : V // Quotient.mk G.mixedTypeSetoid w = C₁})
              (y : {w : V // Quotient.mk G.mixedTypeSetoid w = C₂}),
              x.1 = y.1 → fClass C₁ x = fClass C₂ y := by
            rintro C _ rfl x y hxy; rw [Subtype.ext hxy]
          have huv : (⟨u, rfl⟩ : {w : V // Quotient.mk G.mixedTypeSetoid w =
              Quotient.mk G.mixedTypeSetoid u}) = ⟨v, hC.symm⟩ :=
            hfClass_inj _ (hval.trans (hfEq _ _ hC.symm ⟨v, rfl⟩ ⟨v, hC.symm⟩ rfl))
          exact he.ne (congrArg Subtype.val huv)
        · have hte : G.TypeEdge (Quotient.mk G.mixedTypeSetoid u)
              (Quotient.mk G.mixedTypeSetoid v) := ⟨hC, u, v, rfl, rfl, he⟩
          obtain ⟨⟨i₁, S₁⟩, hq1, hd1⟩ := Finset.mem_biUnion.mp (hfClass_mem _ ⟨u, rfl⟩)
          obtain ⟨⟨i₂, S₂⟩, hq2, hd2⟩ := Finset.mem_biUnion.mp (hfClass_mem _ ⟨v, rfl⟩)
          rw [← hval] at hd2
          have hpeq : (i₁, S₁) = (i₂, S₂) := by
            by_contra hne
            exact Finset.disjoint_left.mp (hblock_disj i₁ i₂ S₁ S₂ hne) hd1 hd2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
          simp only [pairsFor, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            mem_allTypeSubsets, true_and] at hq1 hq2
          have hx0 := sol.edge_zero i₁ S₁ ⟨_, hq1.2, _, hq2.2, hte⟩
          simp only [block, hx0, add_zero, Finset.Ico_self, Finset.notMem_empty] at hd1
      valid_arc := fun {u v} ha ↦ by
        have hta : G.TypeArc (Quotient.mk G.mixedTypeSetoid u)
            (Quotient.mk G.mixedTypeSetoid v) := ⟨u, v, rfl, rfl, ha⟩
        have hle := hc_strict.monotone (hprop _ _ hta)
        have hu := (hpool_range _ _ (hfClass_mem _ ⟨u, rfl⟩)).2.1
        have hv := (hpool_range _ _ (hfClass_mem _ ⟨v, rfl⟩)).1
        exact Fin.lt_def.mpr (by dsimp only [col]; omega) },
      sol.cVar, hc_strict, fun i ↦ Nat.le_of_lt_succ (sol.cVar_lt i),
      fun v ↦ ⟨(hpool_range _ _ (hfClass_mem _ ⟨v, rfl⟩)).1,
        (hpool_range _ _ (hfClass_mem _ ⟨v, rfl⟩)).2.1⟩⟩
  · -- Completeness: build a feasible ILP solution from `(c, seq)` (`paper.tex:1507`).
    rintro ⟨c, seq, hmono, hseq_le, hcov⟩
    let typeOfColor (d : ℕ) : Finset (Quotient G.mixedTypeSetoid) :=
      Finset.univ.filter fun C : Quotient G.mixedTypeSetoid ↦
        ∃ v : V, Quotient.mk G.mixedTypeSetoid v = C ∧ (c.color v).1 = d
    let intervalColors (i : Fin (p.numEndpoints - 1)) : Finset ℕ :=
      Finset.Ico (seq ⟨i.1, by omega⟩) (seq ⟨i.1 + 1, by omega⟩)
    let xVal (S : Finset (Quotient G.mixedTypeSetoid)) (i : Fin (p.numEndpoints - 1)) : ℕ :=
      ((intervalColors i).filter fun d ↦ typeOfColor d = S).card
    have hx_sum_eq : ∀ (i : Fin (p.numEndpoints - 1)),
        (∑ S ∈ allTypeSubsets G, xVal S i) = (intervalColors i).card := by
      intro i
      rw [← Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun d h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext d
      simp only [Finset.mem_biUnion, mem_allTypeSubsets, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, hd, _⟩ ↦ hd, fun hd ↦ ⟨typeOfColor d, hd, rfl⟩⟩
    have hx_type_eq : ∀ (i : Fin (p.numEndpoints - 1)) (C : Quotient G.mixedTypeSetoid),
        (∑ S ∈ @Finset.filter _ (fun S : Finset (Quotient G.mixedTypeSetoid) ↦ C ∈ S)
              (Classical.decPred _) (allTypeSubsets G),
            xVal S i) =
          ((intervalColors i).filter fun d ↦ C ∈ typeOfColor d).card := by
      intro i C
      rw [← Finset.card_biUnion (fun S₁ _ S₂ _ hne ↦ Finset.disjoint_left.mpr fun d h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext d
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_allTypeSubsets, true_and]
      exact ⟨fun ⟨S, hCS, hd, heq⟩ ↦ ⟨hd, heq ▸ hCS⟩,
        fun ⟨hd, hC⟩ ↦ ⟨typeOfColor d, hC, hd, rfl⟩⟩
    refine ⟨{
      cVar := seq
      xVar := xVal
      cVar_lt := fun i ↦ Nat.lt_succ_of_le (hseq_le i)
      xVar_le := fun S i ↦ by
        calc xVal S i ≤ (intervalColors i).card := Finset.card_filter_le _ _
          _ = seq ⟨i.1 + 1, by omega⟩ - seq ⟨i.1, by omega⟩ := Nat.card_Ico _ _
          _ ≤ k := by have := hseq_le ⟨i.1 + 1, by omega⟩; omega
      cVar_strictMono := fun i hi ↦ hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      interval_cap := fun i ↦ by
        rw [hx_sum_eq i, Nat.card_Ico]
      lower_zero := fun C ↦ by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hx_type_eq i C, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d hd hC
        simp only [typeOfColor, Finset.mem_filter, Finset.mem_univ, true_and] at hi hC
        obtain ⟨v, hvC, rfl⟩ := hC
        simp only [intervalColors, Finset.mem_Ico] at hd
        have h1 : seq ⟨i.1 + 1, by omega⟩ ≤ seq (p.low C) :=
          hmono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hi))
        have h2 := (hcov v).1
        rw [hvC] at h2
        omega
      clique_size := fun C ↦ by
        simp_rw [hx_type_eq _ C]
        let Iset : Finset (Fin (p.numEndpoints - 1)) :=
          Finset.univ.filter fun i ↦ (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1
        rw [← Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun d h1 h2 ↦ by
          have hd1 := (Finset.mem_filter.mp h1).1
          have hd2 := (Finset.mem_filter.mp h2).1
          simp only [intervalColors, Finset.mem_Ico] at hd1 hd2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hle : seq ⟨i₁.1 + 1, by omega⟩ ≤ seq ⟨i₂.1, by omega⟩ :=
              hmono.monotone (Fin.mk_le_mk.mpr (by omega))
            omega
          · have hle : seq ⟨i₂.1 + 1, by omega⟩ ≤ seq ⟨i₁.1, by omega⟩ :=
              hmono.monotone (Fin.mk_le_mk.mpr (by omega))
            omega)]
        have hImg : (Iset.biUnion fun i ↦ (intervalColors i).filter fun d ↦ C ∈ typeOfColor d) =
            (typeClassFinset G C).image (fun v ↦ (c.color v).1) := by
          ext d
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Iset, mem_typeClassFinset_iff, typeOfColor]
          constructor
          · rintro ⟨_, _, _, v, hvC, rfl⟩
            exact ⟨v, hvC, rfl⟩
          · rintro ⟨v, hvC, rfl⟩
            have hlow := (hcov v).1; have hhigh := (hcov v).2
            rw [hvC] at hlow hhigh
            -- Find the largest `i` with `p.low C ≤ i < p.high C` and `seq i ≤ c v`:
            let cand : Finset (Fin (p.numEndpoints - 1)) :=
              Finset.univ.filter fun i ↦
                (p.low C).1 ≤ i.1 ∧ i.1 < (p.high C).1 ∧ seq ⟨i.1, by omega⟩ ≤ (c.color v).1
            have hcand_ne : cand.Nonempty := by
              have hlt := p.low_lt_high C
              refine ⟨⟨(p.low C).1, by omega⟩, ?_⟩
              simp [cand, hlt, hlow]
            let i0 := cand.max' hcand_ne
            have hi0 := Finset.mem_filter.mp (Finset.max'_mem cand hcand_ne)
            refine ⟨i0, ⟨hi0.2.1, hi0.2.2.1⟩, ?_, v, hvC, rfl⟩
            simp only [intervalColors, Finset.mem_Ico]
            refine ⟨hi0.2.2.2, ?_⟩
            by_contra hge
            push Not at hge
            by_cases hlast : i0.1 + 1 = (p.high C).1
            · have heq : (⟨i0.1 + 1, by omega⟩ : Fin p.numEndpoints) = p.high C := Fin.ext hlast
              rw [heq] at hge; omega
            · have hmem' : (⟨i0.1 + 1, by omega⟩ : Fin (p.numEndpoints - 1)) ∈ cand := by
                simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by omega, by omega, hge⟩
              have hle' := Finset.le_max' cand _ hmem'
              exact absurd hle' (fun h ↦ by have := Fin.le_def.mp h; dsimp only at this; omega)
        rw [hImg, Finset.card_image_of_injOn]
        intro u hu v hv heq
        by_contra hne
        have huC := (mem_typeClassFinset_iff G C u).mp hu
        have hvC := (mem_typeClassFinset_iff G C v).mp hv
        have hedge : G.Edge u v := hclq u v (Quotient.exact (huC.trans hvC.symm)) hne
        exact c.valid_edge hedge (Fin.ext heq)
      upper_zero := fun C ↦ by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hx_type_eq i C, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d hd hC
        simp only [typeOfColor, Finset.mem_filter, Finset.mem_univ, true_and] at hi hC
        obtain ⟨v, hvC, rfl⟩ := hC
        simp only [intervalColors, Finset.mem_Ico] at hd
        have h1 : seq (p.high C) ≤ seq ⟨i.1, by omega⟩ :=
          hmono.monotone (Fin.mk_le_mk.mpr hi)
        have h2 := (hcov v).2
        rw [hvC] at h2
        omega
      edge_zero := fun i S ⟨C₁, hC₁, C₂, hC₂, hte⟩ ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d _ heq
        rw [← heq] at hC₁ hC₂
        simp only [typeOfColor, Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
        obtain ⟨u, hu, hcu⟩ := hC₁
        obtain ⟨v, hv, hcv⟩ := hC₂
        have hedge : G.Edge u v := (G.typeEdge_iff_forall hte.1).mp hte u v hu hv
        exact c.valid_edge hedge (Fin.ext (hcu.trans hcv.symm)) }⟩

end Papers.arxiv_2604_15274
