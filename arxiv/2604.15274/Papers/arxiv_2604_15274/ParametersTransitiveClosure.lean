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


public import Papers.arxiv_2604_15274.ParametersCliqueWidth

import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Computability.Primrec.Bitwise

/-!
# Transitive-Closure Bounds for Mixed Diversity and Clique-Width (`arXiv:2604.15274`)

This module formalizes Proposition 11 (`\label{prop:ndm/cwm-upper-bound-tc}`,
`paper.tex:654–657, 1219–1242`) of *"The Parameterized Complexity of Coloring Mixed Graphs"*
(`arXiv:2604.15274`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_15274

open Function PaperLib PaperLib.Digraph

/-! ### 5. Proposition 11 (`prop:ndm/cwm-upper-bound-tc`, `paper.tex:654–657, 1219–1242`) -/

/-- `mnd(G⁺) ≤ mnd(G)` for every finite acyclic mixed graph `G` (`paper.tex:656, 1222`). -/
theorem mixedNeighborhoodDiversity_transitiveClosure_le {V : Type*} [Finite V]
    (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.transitiveClosure.mixedNeighborhoodDiversity ≤ G.mixedNeighborhoodDiversity := by
  classical
  have hsame : ∀ {u v : V}, G.SameMixedType u v → G.transitiveClosure.SameMixedType u v := by
    intro u v huv
    have hin : ∀ w, Relation.TransGen G.Arc w u ↔ Relation.TransGen G.Arc w v := fun w ↦ by
      have harc : ∀ x, G.Arc x u ↔ G.Arc x v := fun x ↦ by
        simpa [MixedGraph.mem_inNeigh_iff] using Set.ext_iff.mp huv.2.1 x
      constructor
      · intro h; cases h with
        | single hab => exact .single ((harc _).mp hab)
        | tail h1 h2 => exact h1.tail ((harc _).mp h2)
      · intro h; cases h with
        | single hab => exact .single ((harc _).mpr hab)
        | tail h1 h2 => exact h1.tail ((harc _).mpr h2)
    have hout : ∀ w, Relation.TransGen G.Arc u w ↔ Relation.TransGen G.Arc v w := fun w ↦ by
      have harc : ∀ x, G.Arc u x ↔ G.Arc v x := fun x ↦ by
        simpa [MixedGraph.mem_outNeigh_iff] using Set.ext_iff.mp huv.2.2 x
      constructor
      · intro h
        induction h with
        | single hab => exact .single ((harc _).mp hab)
        | tail _ hbc ih => exact ih.tail hbc
      · intro h
        induction h with
        | single hab => exact .single ((harc _).mpr hab)
        | tail _ hbc ih => exact ih.tail hbc
    refine ⟨?_, ?_, ?_⟩
    · ext w
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
        MixedGraph.transitiveClosure_edge]
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hwv : w = v
        · subst hwv; simp
        · have hedge : G.Edge u w ↔ G.Edge v w := by
            simpa [Set.mem_sdiff, Set.mem_singleton_iff, MixedGraph.mem_undirNeigh_iff,
              hwu, hwv] using Set.ext_iff.mp huv.1 w
          simp only [hwu, hwv, not_false_eq_true, and_true, hedge, hin w, hout w]
    · ext w
      simp only [MixedGraph.mem_inNeigh_iff, hG.transitiveClosure_arc_iff]
      exact hin w
    · ext w
      simp only [MixedGraph.mem_outNeigh_iff, hG.transitiveClosure_arc_iff]
      exact hout w
  let f : Quotient G.mixedTypeSetoid → Quotient G.transitiveClosure.mixedTypeSetoid :=
    Quotient.lift (Quotient.mk G.transitiveClosure.mixedTypeSetoid)
      fun _ _ h ↦ Quotient.sound (hsame h)
  have hsurj : Surjective f := fun q ↦ by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk _ v, rfl⟩
  have _ : Fintype (Quotient G.mixedTypeSetoid) := Fintype.ofFinite _
  have _ : Fintype (Quotient G.transitiveClosure.mixedTypeSetoid) := Fintype.ofFinite _
  simpa [MixedGraph.mixedNeighborhoodDiversity_eq_card_quotient, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective f hsurj

/-- Sequential relabeling applying `y ↦ h y` for every `y ∈ L` with `h y ≠ y`. When `h` is
idempotent (`∀ a, h (h a) = h a`), applying this over `List.finRange k` maps every label `a`
to `h a` without requiring any auxiliary label! -/
private theorem exists_relabelIdemList {k : ℕ} (h : Fin k → Fin k) (hidem : ∀ a, h (h a) = h a) :
    ∀ (L : List (Fin k)) (e : MixedCwExpr k),
      ∃ (e' : MixedCwExpr k) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = if e.label (eqv x) ∈ L then h (e.label (eqv x)) else e.label (eqv x)) ∧
        (∀ x y, e'.edgeRel x y ↔ e.edgeRel (eqv x) (eqv y)) ∧
        (∀ x y, e'.arcRel x y ↔ e.arcRel (eqv x) (eqv y))
  | [], e =>
      ⟨e, Equiv.refl _, fun _ ↦ by simp, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  | y :: rest, e => by
      obtain ⟨e₀, eqv₀, hl, he, ha⟩ := exists_relabelIdemList h hidem rest e
      by_cases hy : h y = y
      · refine ⟨e₀, eqv₀, fun x ↦ ?_, he, ha⟩
        rw [hl x]
        by_cases hmem : e.label (eqv₀ x) ∈ rest
        · simp [hmem]
        · by_cases hly : e.label (eqv₀ x) = y
          · simp [hly, hy]
          · simp [hmem, hly]
      · refine ⟨.relabel y (h y) e₀, eqv₀, fun x ↦ ?_, he, ha⟩
        change (if e₀.label x = y then h y else e₀.label x) = _
        rw [hl x]
        by_cases hmem : e.label (eqv₀ x) ∈ rest
        · have hne : h (e.label (eqv₀ x)) ≠ y := fun heq ↦ hy (by rw [← heq, hidem])
          simp [hmem, hne]
        · by_cases hly : e.label (eqv₀ x) = y
          · rw [hly] at hmem; simp [hmem, hly]
          · simp [hmem, hly]

/-- Composite label `(c, I, O)` for the transitive-closure `MixedCwExpr` construction
(`paper.tex:1225–1237`). -/
private abbrev CompLabel (ℓ : ℕ) : Type :=
  {t : Fin ℓ × Finset (Fin ℓ) × Finset (Fin ℓ) // t.1 ∈ t.2.1 ∧ t.1 ∈ t.2.2}

private theorem card_compLabel (ℓ : ℕ) :
    Fintype.card (CompLabel ℓ) = ℓ * 4 ^ (ℓ - 1) := by
  classical
  let eq1 : CompLabel ℓ ≃ Σ c : Fin ℓ,
    {I : Finset (Fin ℓ) // c ∈ I} × {O : Finset (Fin ℓ) // c ∈ O} :=
    { toFun := fun ⟨(c, I, O), hI, hO⟩ ↦ ⟨c, ⟨I, hI⟩, ⟨O, hO⟩⟩
      invFun := fun ⟨c, ⟨I, hI⟩, ⟨O, hO⟩⟩ ↦ ⟨(c, I, O), hI, hO⟩
      left_inv := fun ⟨(_, _, _), _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hsub : ∀ c : Fin ℓ, Fintype.card {S : Finset (Fin ℓ) // c ∈ S} = 2 ^ (ℓ - 1) := by
    intro c
    let eq2 : {S : Finset (Fin ℓ) // c ∈ S} ≃ Finset {j : Fin ℓ // j ≠ c} :=
      { toFun := fun ⟨S, _⟩ ↦ (S.erase c).subtype (· ≠ c)
        invFun := fun T ↦ ⟨insert c (T.map (Function.Embedding.subtype _)),
          Finset.mem_insert_self c _⟩
        left_inv := fun ⟨S, hS⟩ ↦ by
          ext j
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
            Function.Embedding.coe_subtype, Subtype.exists]
          by_cases hjc : j = c
          · subst hjc; simp [hS]
          · simp [hjc]
        right_inv := fun T ↦ by
          ext ⟨j, hj⟩
          simp [hj] }
    rw [Fintype.card_congr eq2, Fintype.card_finset, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
  rw [Fintype.card_congr eq1, Fintype.card_sigma]
  simp only [Fintype.card_prod, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have h4 : 2 ^ (ℓ - 1) * 2 ^ (ℓ - 1) = 4 ^ (ℓ - 1) := by
    rw [← mul_pow]; norm_num
  rw [h4]

/-- Reachability label sets `I_e u` and `O_e u` inside a `MixedCwExpr ℓ`. -/
private noncomputable def inReachLabels {ℓ : ℕ} (e : MixedCwExpr ℓ) (u : e.Vertex) : Finset (Fin ℓ)
    :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun a ↦ ∃ z : e.Vertex, e.label z = a ∧ Relation.ReflTransGen e.arcRel z u

private noncomputable def outReachLabels {ℓ : ℕ} (e : MixedCwExpr ℓ) (u : e.Vertex) : Finset (Fin ℓ)
    :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun b ↦ ∃ z : e.Vertex, e.label z = b ∧ Relation.ReflTransGen e.arcRel u z

private theorem mem_inReachLabels_iff {ℓ : ℕ} (e : MixedCwExpr ℓ) (u : e.Vertex) (a : Fin ℓ) :
    a ∈ inReachLabels e u ↔
      ∃ z : e.Vertex, e.label z = a ∧ Relation.ReflTransGen e.arcRel z u := by
  classical
  simp [inReachLabels]

private theorem mem_outReachLabels_iff {ℓ : ℕ} (e : MixedCwExpr ℓ) (u : e.Vertex) (b : Fin ℓ) :
    b ∈ outReachLabels e u ↔
      ∃ z : e.Vertex, e.label z = b ∧ Relation.ReflTransGen e.arcRel u z := by
  classical
  simp [outReachLabels]

private theorem mem_inReachLabels_self {ℓ : ℕ} (e : MixedCwExpr ℓ) (u : e.Vertex) :
    e.label u ∈ inReachLabels e u :=
  (mem_inReachLabels_iff e u _).mpr ⟨u, rfl, .refl⟩

private theorem mem_outReachLabels_self {ℓ : ℕ} (e : MixedCwExpr ℓ) (u : e.Vertex) :
    e.label u ∈ outReachLabels e u :=
  (mem_outReachLabels_iff e u _).mpr ⟨u, rfl, .refl⟩

/-- Raw transitive-closure expression builder on `CompLabel ℓ` (`paper.tex:1225–1237`): preserves
`edgeRel` verbatim and upgrades `arcRel` to `Relation.TransGen e.arcRel` whenever `e` has no
directed cycles. -/
private theorem exists_tcRawExpr {ℓ : ℕ} :
    ∀ (e : MixedCwExpr ℓ), (∀ x : e.Vertex, ¬ Relation.TransGen e.arcRel x x) →
      ∃ (e' : MixedCwExpr (Fintype.card (CompLabel ℓ))) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x, (Fintype.equivFin (CompLabel ℓ)).symm (e'.label x) =
          ⟨(e.label (eqv x), inReachLabels e (eqv x), outReachLabels e (eqv x)),
            mem_inReachLabels_self e (eqv x), mem_outReachLabels_self e (eqv x)⟩) ∧
        (∀ x y, e'.edgeRel x y ↔ e.edgeRel (eqv x) (eqv y)) ∧
        (∀ x y, e'.arcRel x y ↔ Relation.TransGen e.arcRel (eqv x) (eqv y)) := by
  classical
  let k₀ := Fintype.card (CompLabel ℓ)
  let encL : CompLabel ℓ ≃ Fin k₀ := Fintype.equivFin (CompLabel ℓ)
  intro e
  induction e with
  | empty =>
      intro _
      exact ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim, fun x _ ↦ x.elim⟩
  | vertex l =>
      intro _
      let t₀ : CompLabel ℓ :=
        ⟨(l, {l}, {l}), Finset.mem_singleton_self l, Finset.mem_singleton_self l⟩
      refine ⟨.vertex (encL t₀), Equiv.refl _, fun () ↦ ?_,
        fun () () ↦ Iff.rfl, fun () () ↦ ?_⟩
      · dsimp only [encL]
        simp only [MixedCwExpr.label_vertex, Equiv.symm_apply_apply, t₀]
        refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
        · ext a
          rw [Finset.mem_singleton, mem_inReachLabels_iff]
          exact ⟨fun h ↦ ⟨(), h.symm, .refl⟩, fun ⟨(), h, _⟩ ↦ h.symm⟩
        · ext a
          rw [Finset.mem_singleton, mem_outReachLabels_iff]
          exact ⟨fun h ↦ ⟨(), h.symm, .refl⟩, fun ⟨(), h, _⟩ ↦ h.symm⟩
      · simp only [MixedCwExpr.arcRel_vertex, Equiv.refl_apply, false_iff]
        intro htr; cases htr with
        | single h => exact h
        | tail _ h => exact h
  | union e₁ e₂ ih1 ih2 =>
      intro hacyc
      have hacyc1 : ∀ x : e₁.Vertex, ¬ Relation.TransGen e₁.arcRel x x := by
        intro x hx
        have hmap : ∀ {a b}, Relation.TransGen e₁.arcRel a b →
            Relation.TransGen (MixedCwExpr.union e₁ e₂).arcRel (.inl a) (.inl b) := fun h ↦ by
          induction h with
          | single hab => exact .single hab
          | tail _ hbc ih => exact ih.tail hbc
        exact hacyc (.inl x) (hmap hx)
      have hacyc2 : ∀ x : e₂.Vertex, ¬ Relation.TransGen e₂.arcRel x x := by
        intro x hx
        have hmap : ∀ {a b}, Relation.TransGen e₂.arcRel a b →
            Relation.TransGen (MixedCwExpr.union e₁ e₂).arcRel (.inr a) (.inr b) := fun h ↦ by
          induction h with
          | single hab => exact .single hab
          | tail _ hbc ih => exact ih.tail hbc
        exact hacyc (.inr x) (hmap hx)
      obtain ⟨t₁, eqv₁, hl₁, he₁, ha₁⟩ := ih1 hacyc1
      obtain ⟨t₂, eqv₂, hl₂, he₂, ha₂⟩ := ih2 hacyc2
      have hrt_inl : ∀ (u : e₁.Vertex) (z : e₁.Vertex ⊕ e₂.Vertex),
          Relation.ReflTransGen (MixedCwExpr.union e₁ e₂).arcRel z (.inl u) ↔
            ∃ z₁, z = .inl z₁ ∧ Relation.ReflTransGen e₁.arcRel z₁ u := by
        intro u z
        constructor
        · intro h
          suffices ∀ {w₁ w₂ : e₁.Vertex ⊕ e₂.Vertex},
              Relation.ReflTransGen (MixedCwExpr.union e₁ e₂).arcRel w₁ w₂ →
              ∀ v : e₁.Vertex, w₂ = .inl v →
                ∃ z₁, w₁ = .inl z₁ ∧ Relation.ReflTransGen e₁.arcRel z₁ v
            from this h u rfl
          intro w₁ w₂ h'
          induction h' with
          | refl => intro v hv; exact ⟨v, hv, .refl⟩
          | @tail b c _ hbc ih =>
              intro v hc; subst hc
              cases b with
              | inl b₁ =>
                  obtain ⟨z₁, hz₁, hpath⟩ := ih b₁ rfl
                  exact ⟨z₁, hz₁, hpath.tail hbc⟩
              | inr _ => exact False.elim hbc
        · rintro ⟨z₁, rfl, h⟩
          induction h with
          | refl => exact .refl
          | tail _ hbc ih => exact ih.tail hbc
      have hrt_inl_out : ∀ (u : e₁.Vertex) (z : e₁.Vertex ⊕ e₂.Vertex),
          Relation.ReflTransGen (MixedCwExpr.union e₁ e₂).arcRel (.inl u) z ↔
            ∃ z₁, z = .inl z₁ ∧ Relation.ReflTransGen e₁.arcRel u z₁ := by
        intro u z
        constructor
        · intro h
          induction h with
          | refl => exact ⟨u, rfl, .refl⟩
          | @tail b c _ hbc ih =>
              obtain ⟨z₁, rfl, hz₁⟩ := ih
              cases c with
              | inl w₁ => exact ⟨w₁, rfl, hz₁.tail hbc⟩
              | inr _ => exact False.elim hbc
        · rintro ⟨z₁, rfl, h⟩
          induction h with
          | refl => exact .refl
          | tail _ hbc ih => exact ih.tail hbc
      have hrt_inr : ∀ (u : e₂.Vertex) (z : e₁.Vertex ⊕ e₂.Vertex),
          Relation.ReflTransGen (MixedCwExpr.union e₁ e₂).arcRel z (.inr u) ↔
            ∃ z₂, z = .inr z₂ ∧ Relation.ReflTransGen e₂.arcRel z₂ u := by
        intro u z
        constructor
        · intro h
          suffices ∀ {w₁ w₂ : e₁.Vertex ⊕ e₂.Vertex},
              Relation.ReflTransGen (MixedCwExpr.union e₁ e₂).arcRel w₁ w₂ →
              ∀ v : e₂.Vertex, w₂ = .inr v →
                ∃ z₂, w₁ = .inr z₂ ∧ Relation.ReflTransGen e₂.arcRel z₂ v
            from this h u rfl
          intro w₁ w₂ h'
          induction h' with
          | refl => intro v hv; exact ⟨v, hv, .refl⟩
          | @tail b c _ hbc ih =>
              intro v hc; subst hc
              cases b with
              | inl _ => exact False.elim hbc
              | inr b₂ =>
                  obtain ⟨z₂, hz₂, hpath⟩ := ih b₂ rfl
                  exact ⟨z₂, hz₂, hpath.tail hbc⟩
        · rintro ⟨z₂, rfl, h⟩
          induction h with
          | refl => exact .refl
          | tail _ hbc ih => exact ih.tail hbc
      have hrt_inr_out : ∀ (u : e₂.Vertex) (z : e₁.Vertex ⊕ e₂.Vertex),
          Relation.ReflTransGen (MixedCwExpr.union e₁ e₂).arcRel (.inr u) z ↔
            ∃ z₂, z = .inr z₂ ∧ Relation.ReflTransGen e₂.arcRel u z₂ := by
        intro u z
        constructor
        · intro h
          induction h with
          | refl => exact ⟨u, rfl, .refl⟩
          | @tail b c _ hbc ih =>
              obtain ⟨z₂, rfl, hz₂⟩ := ih
              cases c with
              | inl _ => exact False.elim hbc
              | inr w₂ => exact ⟨w₂, rfl, hz₂.tail hbc⟩
        · rintro ⟨z₂, rfl, h⟩
          induction h with
          | refl => exact .refl
          | tail _ hbc ih => exact ih.tail hbc
      have htg_sum : ∀ x y : e₁.Vertex ⊕ e₂.Vertex,
          Relation.TransGen (MixedCwExpr.union e₁ e₂).arcRel x y ↔
            match x, y with
            | .inl u, .inl v => Relation.TransGen e₁.arcRel u v
            | .inr u, .inr v => Relation.TransGen e₂.arcRel u v
            | _, _ => False := by
        intro x y
        constructor
        · intro h
          induction h with
          | @single b hab =>
              rcases x with u | u <;> rcases b with v | v
              · exact .single hab
              · exact False.elim hab
              · exact False.elim hab
              · exact .single hab
          | @tail b c _ hbc ih =>
              rcases x with u | u <;> rcases b with b | b <;> rcases c with v | v
              · exact ih.tail hbc
              · exact False.elim hbc
              · exact False.elim ih
              · exact False.elim ih
              · exact False.elim ih
              · exact False.elim ih
              · exact False.elim hbc
              · exact ih.tail hbc
        · rcases x with u | u <;> rcases y with v | v
          · intro h; induction h with
            | single hab => exact .single hab
            | tail _ hbc ih => exact ih.tail hbc
          · exact False.elim
          · exact False.elim
          · intro h; induction h with
            | single hab => exact .single hab
            | tail _ hbc ih => exact ih.tail hbc
      refine ⟨.union t₁ t₂, eqv₁.sumCongr eqv₂, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · rcases x with x | y
        · rw [show (MixedCwExpr.union t₁ t₂).label (.inl x) = t₁.label x from rfl, hl₁ x]
          refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
          · ext a; rw [mem_inReachLabels_iff, mem_inReachLabels_iff]
            simp only [Equiv.sumCongr_apply, Sum.map_inl]
            constructor
            · rintro ⟨z₁, hz, hp⟩
              exact ⟨.inl z₁, hz, (hrt_inl (eqv₁ x) (.inl z₁)).mpr ⟨z₁, rfl, hp⟩⟩
            · rintro ⟨z, hz, hp⟩
              obtain ⟨z₁, rfl, hp₁⟩ := (hrt_inl (eqv₁ x) z).mp hp
              exact ⟨z₁, hz, hp₁⟩
          · ext a; rw [mem_outReachLabels_iff, mem_outReachLabels_iff]
            simp only [Equiv.sumCongr_apply, Sum.map_inl]
            constructor
            · rintro ⟨z₁, hz, hp⟩
              exact ⟨.inl z₁, hz, (hrt_inl_out (eqv₁ x) (.inl z₁)).mpr ⟨z₁, rfl, hp⟩⟩
            · rintro ⟨z, hz, hp⟩
              obtain ⟨z₁, rfl, hp₁⟩ := (hrt_inl_out (eqv₁ x) z).mp hp
              exact ⟨z₁, hz, hp₁⟩
        · rw [show (MixedCwExpr.union t₁ t₂).label (.inr y) = t₂.label y from rfl, hl₂ y]
          refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
          · ext a; rw [mem_inReachLabels_iff, mem_inReachLabels_iff]
            simp only [Equiv.sumCongr_apply, Sum.map_inr]
            constructor
            · rintro ⟨z₂, hz, hp⟩
              exact ⟨.inr z₂, hz, (hrt_inr (eqv₂ y) (.inr z₂)).mpr ⟨z₂, rfl, hp⟩⟩
            · rintro ⟨z, hz, hp⟩
              obtain ⟨z₂, rfl, hp₂⟩ := (hrt_inr (eqv₂ y) z).mp hp
              exact ⟨z₂, hz, hp₂⟩
          · ext a; rw [mem_outReachLabels_iff, mem_outReachLabels_iff]
            simp only [Equiv.sumCongr_apply, Sum.map_inr]
            constructor
            · rintro ⟨z₂, hz, hp⟩
              exact ⟨.inr z₂, hz, (hrt_inr_out (eqv₂ y) (.inr z₂)).mpr ⟨z₂, rfl, hp⟩⟩
            · rintro ⟨z, hz, hp⟩
              obtain ⟨z₂, rfl, hp₂⟩ := (hrt_inr_out (eqv₂ y) z).mp hp
              exact ⟨z₂, hz, hp₂⟩
      · rcases x with x | x <;> rcases y with y | y
        · exact he₁ x y
        · exact Iff.rfl
        · exact Iff.rfl
        · exact he₂ x y
      · rcases x with x | x <;> rcases y with y | y
        · rw [show (MixedCwExpr.union t₁ t₂).arcRel (.inl x) (.inl y) = t₁.arcRel x y from rfl,
            ha₁ x y]
          simpa [Equiv.sumCongr_apply, Sum.map_inl] using
            (htg_sum (.inl (eqv₁ x)) (.inl (eqv₁ y))).symm
        · simp [htg_sum]
        · simp [htg_sum]
        · rw [show (MixedCwExpr.union t₁ t₂).arcRel (.inr x) (.inr y) = t₂.arcRel x y from rfl,
            ha₂ x y]
          simpa [Equiv.sumCongr_apply, Sum.map_inr] using
            (htg_sum (.inr (eqv₂ x)) (.inr (eqv₂ y))).symm
  | edge s d hne e ih =>
      intro hacyc
      obtain ⟨e', eqv, hl, he, ha⟩ := ih hacyc
      let pairs : List {p : Fin k₀ × Fin k₀ // p.1 ≠ p.2} :=
        (List.finRange k₀).flatMap fun i ↦
          (List.finRange k₀).filterMap fun j ↦
            if h : (encL.symm i).1.1 = s ∧ (encL.symm j).1.1 = d then
              some ⟨(i, j), fun hij ↦ hne (((show i = j from hij) ▸ h.1).symm.trans h.2)⟩
            else none
      obtain ⟨hl', he', ha'⟩ := addMixedEdgesCw_spec pairs e'
      refine ⟨addMixedEdgesCw pairs e', (addMixedEdgesCwEquiv pairs e').trans eqv,
        fun x ↦ by rw [hl' x]; exact hl _,
        fun x y ↦ ?_,
        fun x y ↦ (ha' x y).trans (ha _ _)⟩
      rw [he' x y, he _ _]
      set x' := addMixedEdgesCwEquiv pairs e' x
      set y' := addMixedEdgesCwEquiv pairs e' y
      have hpx : (encL.symm (e'.label x')).1.1 = e.label (eqv x') := by rw [hl x']
      have hpy : (encL.symm (e'.label y')).1.1 = e.label (eqv y') := by rw [hl y']
      simp only [MixedCwExpr.edgeRel_edge, Equiv.trans_apply]
      apply or_congr_right
      constructor
      · rintro ⟨p, hp, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
        · simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and] at hp
          obtain ⟨i, j, hij⟩ := hp; split_ifs at hij with hc
          simp only [Option.some.injEq] at hij; subst hij
          left; rw [← hpx, h1, ← hpy, h2]; exact hc
        · simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and] at hp
          obtain ⟨i, j, hij⟩ := hp; split_ifs at hij with hc
          simp only [Option.some.injEq] at hij; subst hij
          right; rw [← hpx, h1, ← hpy, h2]; exact ⟨hc.2, hc.1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨⟨(e'.label x', e'.label y'), fun hij ↦ hne (h1.symm.trans
              (by dsimp only at hij; rw [← hpx, hij, hpy]; exact h2))⟩, ?_, Or.inl ⟨rfl, rfl⟩⟩
          simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
          have hc : (encL.symm (e'.label x')).1.1 = s ∧ (encL.symm (e'.label y')).1.1 = d :=
            ⟨hpx.trans h1, hpy.trans h2⟩
          exact ⟨e'.label x', e'.label y', by simp [hc]⟩
        · refine ⟨⟨(e'.label y', e'.label x'), fun hij ↦ hne (h2.symm.trans
              (by dsimp only at hij; rw [← hpy, hij, hpx]; exact h1))⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
          simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
          have hc : (encL.symm (e'.label y')).1.1 = s ∧ (encL.symm (e'.label x')).1.1 = d :=
            ⟨hpy.trans h2, hpx.trans h1⟩
          exact ⟨e'.label y', e'.label x', by simp [hc]⟩
  | relabel a b e ih =>
      intro hacyc
      obtain ⟨e', eqv, hl, he, ha⟩ := ih hacyc
      let r : Fin ℓ → Fin ℓ := fun c ↦ if c = a then b else c
      have hr_idem : ∀ c, r (r c) = r c := fun c ↦ by
        dsimp [r]; split_ifs <;> simp_all
      have himg_idem : ∀ S : Finset (Fin ℓ), (S.image r).image r = S.image r := fun S ↦ by
        ext c; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, by rwa [hr_idem] at h⟩,
          fun ⟨u, hu, h⟩ ↦ ⟨r u, ⟨u, hu, rfl⟩, by rwa [hr_idem]⟩⟩
      let hC : CompLabel ℓ → CompLabel ℓ := fun ⟨(c, I, O), hI, hO⟩ ↦
        ⟨(r c, I.image r, O.image r), Finset.mem_image_of_mem r hI, Finset.mem_image_of_mem r hO⟩
      have hhC_idem : ∀ t, hC (hC t) = hC t := fun ⟨(c, I, O), hI, hO⟩ ↦
        Subtype.ext (Prod.ext (hr_idem c) (Prod.ext (himg_idem I) (himg_idem O)))
      let hFin : Fin k₀ → Fin k₀ := fun i ↦ encL (hC (encL.symm i))
      have hhFin_idem : ∀ i, hFin (hFin i) = hFin i := fun i ↦ by
        simp [hFin, hhC_idem]
      obtain ⟨e₂, eqv₂, hl', he', ha'⟩ :=
        exists_relabelIdemList hFin hhFin_idem (List.finRange k₀) e'
      refine ⟨e₂, eqv₂.trans eqv,
        fun x ↦ ?_, fun x y ↦ (he' x y).trans (he _ _), fun x y ↦ (ha' x y).trans (ha _ _)⟩
      rw [hl' x]
      simp only [List.mem_finRange, ↓reduceIte, hFin, encL, Equiv.symm_apply_apply, hl,
        Equiv.trans_apply]
      refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext c
        simp only [hC, Finset.mem_image]
        rw [mem_inReachLabels_iff]
        constructor
        · rintro ⟨c', hc', rfl⟩
          obtain ⟨z, rfl, hz⟩ := (mem_inReachLabels_iff e _ _).mp hc'
          exact ⟨z, rfl, hz⟩
        · rintro ⟨z, hz_lbl, hz⟩
          exact ⟨e.label z, (mem_inReachLabels_iff e _ _).mpr ⟨z, rfl, hz⟩, hz_lbl⟩
      · ext c
        simp only [hC, Finset.mem_image]
        rw [mem_outReachLabels_iff]
        constructor
        · rintro ⟨c', hc', rfl⟩
          obtain ⟨z, rfl, hz⟩ := (mem_outReachLabels_iff e _ _).mp hc'
          exact ⟨z, rfl, hz⟩
        · rintro ⟨z, hz_lbl, hz⟩
          exact ⟨e.label z, (mem_outReachLabels_iff e _ _).mpr ⟨z, rfl, hz⟩, hz_lbl⟩
  | arc s d hne e ih =>
      intro hacyc
      have htg_mono : ∀ {a b : e.Vertex}, Relation.TransGen e.arcRel a b →
          Relation.TransGen (MixedCwExpr.arc s d hne e).arcRel a b := fun h ↦ by
        induction h with
        | single hab => exact .single (Or.inl hab)
        | tail _ hbc ih => exact ih.tail (Or.inl hbc)
      have hrt_mono : ∀ {a b : e.Vertex}, Relation.ReflTransGen e.arcRel a b →
          Relation.ReflTransGen (MixedCwExpr.arc s d hne e).arcRel a b := fun h ↦ by
        induction h with
        | refl => exact .refl
        | tail _ hbc ih => exact ih.tail (Or.inl hbc)
      have hacyc_e : ∀ x : e.Vertex, ¬ Relation.TransGen e.arcRel x x := fun x hx ↦
        hacyc x (htg_mono hx)
      obtain ⟨e', eqv, hl, he, ha⟩ := ih hacyc_e
      -- Characterize `TransGen (.arc s d hne e).arcRel`:
      have htg_arc : ∀ x y : e.Vertex,
          Relation.TransGen (MixedCwExpr.arc s d hne e).arcRel x y ↔
            Relation.TransGen e.arcRel x y ∨
              (s ∈ outReachLabels e x ∧ d ∈ inReachLabels e y) := by
        intro x y
        constructor
        · intro h
          induction h with
          | single hab =>
              rcases hab with h1 | ⟨hx, hy⟩
              · exact Or.inl (.single h1)
              · right; rw [← hx, ← hy]
                exact ⟨mem_outReachLabels_self e _, mem_inReachLabels_self e _⟩
          | @tail b c _ hbc ih_h =>
              rcases hbc with hbc_e | ⟨hb, hc⟩
              · rcases ih_h with he_xb | ⟨hs_x, hd_b⟩
                · exact Or.inl (he_xb.tail hbc_e)
                · right; refine ⟨hs_x, ?_⟩
                  rw [mem_inReachLabels_iff] at hd_b ⊢
                  obtain ⟨z, hz, hzb⟩ := hd_b
                  exact ⟨z, hz, hzb.tail hbc_e⟩
              · right
                refine ⟨?_, hc ▸ mem_inReachLabels_self e c⟩
                rcases ih_h with he_xb | ⟨hs_x, _⟩
                · rw [mem_outReachLabels_iff]
                  exact ⟨b, hb, he_xb.to_reflTransGen⟩
                · exact hs_x
        · rintro (h | ⟨hs_x, hd_y⟩)
          · exact htg_mono h
          · rw [mem_outReachLabels_iff] at hs_x
            rw [mem_inReachLabels_iff] at hd_y
            obtain ⟨u, hu, hxu⟩ := hs_x
            obtain ⟨v, hv, hvy⟩ := hd_y
            have h1 := hrt_mono hxu
            have h2 : (MixedCwExpr.arc s d hne e).arcRel u v := Or.inr ⟨hu, hv⟩
            have h3 := hrt_mono hvy
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with rfl | h1'
            · exact Relation.TransGen.head' h2 h3
            · exact h1'.trans (Relation.TransGen.head' h2 h3)
      -- No vertex can satisfy both `s ∈ outReachLabels e x` and `d ∈ inReachLabels e x`:
      have hdisj_sd : ∀ x : e.Vertex, ¬ (s ∈ outReachLabels e x ∧ d ∈ inReachLabels e x) :=
        fun x h ↦ hacyc x ((htg_arc x x).mpr (Or.inr h))
      -- Step 1: Add all transitive arcs `(i, j)` with `s ∈ i.O`, `d ∈ j.I`, and `i ≠ j`:
      let arcPairs : List {p : Fin k₀ × Fin k₀ // p.1 ≠ p.2} :=
        (List.finRange k₀).flatMap fun i ↦
          (List.finRange k₀).filterMap fun j ↦
            if h : i ≠ j ∧ s ∈ (encL.symm i).1.2.2 ∧ d ∈ (encL.symm j).1.2.1 then
              some ⟨(i, j), h.1⟩
            else none
      let e1 := addMixedArcsCw arcPairs e'
      obtain ⟨hl1, he1, ha1⟩ := addMixedArcsCw_spec arcPairs e'
      -- Step 2: Update labels via the idempotent map `hC`:
      let I_all_s : Finset (Fin ℓ) :=
        Finset.univ.filter fun a ↦ ∃ w : e.Vertex, e.label w = s ∧ a ∈ inReachLabels e w
      let O_all_d : Finset (Fin ℓ) :=
        Finset.univ.filter fun b ↦ ∃ w : e.Vertex, e.label w = d ∧ b ∈ outReachLabels e w
      let hC : CompLabel ℓ → CompLabel ℓ := fun ⟨(c, I, O), hI, hO⟩ ↦
        ⟨(c, if d ∈ I then I ∪ I_all_s else I, if s ∈ O then O ∪ O_all_d else O),
          by by_cases hd : d ∈ I <;> simp [hd, hI],
          by by_cases hs : s ∈ O <;> simp [hs, hO]⟩
      have hhC_idem : ∀ t, hC (hC t) = hC t := fun ⟨(c, I, O), hI, hO⟩ ↦ by
        refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
        · by_cases hdI : d ∈ I
          · have hdU : d ∈ I ∪ I_all_s := Finset.mem_union_left _ hdI
            simp [hC, hdI, hdU]
          · simp [hC, hdI]
        · by_cases hsO : s ∈ O
          · have hsU : s ∈ O ∪ O_all_d := Finset.mem_union_left _ hsO
            simp [hC, hsO, hsU]
          · simp [hC, hsO]
      let hFin : Fin k₀ → Fin k₀ := fun i ↦ encL (hC (encL.symm i))
      have hhFin_idem : ∀ i, hFin (hFin i) = hFin i := fun i ↦ by simp [hFin, hhC_idem]
      obtain ⟨e2, eqv2, hl2, he2, ha2⟩ :=
        exists_relabelIdemList hFin hhFin_idem (List.finRange k₀) e1
      refine ⟨e2, eqv2.trans ((addMixedArcsCwEquiv arcPairs e').trans eqv),
        fun x ↦ ?_,
        fun x y ↦ (he2 x y).trans ((he1 _ _).trans (he _ _)),
        fun x y ↦ ?_⟩
      · rw [hl2 x]
        simp only [List.mem_finRange, ↓reduceIte, hFin, encL, Equiv.symm_apply_apply, e1, hl1, hl,
          hC, Equiv.trans_apply]
        set u := eqv (addMixedArcsCwEquiv arcPairs e' (eqv2 x))
        refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
        · ext a
          have hmem_new : a ∈ inReachLabels (.arc s d hne e) u ↔
              a ∈ inReachLabels e u ∨ (d ∈ inReachLabels e u ∧ a ∈ I_all_s) := by
            simp only [mem_inReachLabels_iff, I_all_s, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨z, rfl, hzu⟩
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp hzu with rfl | htg
              · exact Or.inl ⟨u, rfl, .refl⟩
              · rcases (htg_arc z u).mp htg with he_zu | ⟨hs_z, hd_u⟩
                · exact Or.inl ⟨z, rfl, he_zu.to_reflTransGen⟩
                · right
                  rw [mem_outReachLabels_iff] at hs_z
                  rw [mem_inReachLabels_iff] at hd_u
                  obtain ⟨w, hws, hzw⟩ := hs_z
                  exact ⟨hd_u, w, hws, z, rfl, hzw⟩
            · rintro (⟨z, rfl, hzu⟩ | ⟨⟨v, hvd, hvu⟩, w, hws, z, rfl, hzw⟩)
              · exact ⟨z, rfl, hrt_mono hzu⟩
              · refine ⟨z, rfl, ?_⟩
                have h1 := hrt_mono hzw
                have h2 : (MixedCwExpr.arc s d hne e).arcRel w v := Or.inr ⟨hws, hvd⟩
                have h3 := hrt_mono hvu
                exact (h1.tail h2).trans h3
          rw [hmem_new]
          by_cases hd : d ∈ inReachLabels e u <;> simp [hd, u]
        · ext b
          have hmem_new : b ∈ outReachLabels (.arc s d hne e) u ↔
              b ∈ outReachLabels e u ∨ (s ∈ outReachLabels e u ∧ b ∈ O_all_d) := by
            simp only [mem_outReachLabels_iff, O_all_d, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨z, rfl, huz⟩
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp huz with rfl | htg
              · exact Or.inl ⟨u, rfl, .refl⟩
              · rcases (htg_arc u z).mp htg with he_uz | ⟨hs_u, hd_z⟩
                · exact Or.inl ⟨z, rfl, he_uz.to_reflTransGen⟩
                · right
                  rw [mem_inReachLabels_iff] at hd_z
                  rw [mem_outReachLabels_iff] at hs_u
                  obtain ⟨w, hwd, hwz⟩ := hd_z
                  exact ⟨hs_u, w, hwd, z, rfl, hwz⟩
            · rintro (⟨z, rfl, huz⟩ | ⟨⟨w, hws, huw⟩, v, hvd, z, rfl, hvz⟩)
              · exact ⟨z, rfl, hrt_mono huz⟩
              · refine ⟨z, rfl, ?_⟩
                have h1 := hrt_mono huw
                have h2 : (MixedCwExpr.arc s d hne e).arcRel w v := Or.inr ⟨hws, hvd⟩
                have h3 := hrt_mono hvz
                exact (h1.tail h2).trans h3
          rw [hmem_new]
          by_cases hs : s ∈ outReachLabels e u <;> simp [hs, u]
      · rw [ha2 x y, ha1 _ _, ha _ _]
        simp only [Equiv.trans_apply, htg_arc]
        set x' := addMixedArcsCwEquiv arcPairs e' (eqv2 x)
        set y' := addMixedArcsCwEquiv arcPairs e' (eqv2 y)
        have hO : (encL.symm (e'.label x')).1.2.2 = outReachLabels e (eqv x') := by rw [hl x']
        have hI : (encL.symm (e'.label y')).1.2.1 = inReachLabels e (eqv y') := by rw [hl y']
        apply or_congr_right
        constructor
        · rintro ⟨p, hp, hx, hy⟩
          simp only [arcPairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
            true_and] at hp
          obtain ⟨i, j, hij⟩ := hp; split_ifs at hij with hc
          simp only [Option.some.injEq] at hij; subst hij
          rw [← hO, hx, ← hI, hy]; exact hc.2
        · rintro ⟨hs_x, hd_y⟩
          have hne_lbl : e'.label x' ≠ e'.label y' := fun heq ↦ by
            have hd_x : d ∈ inReachLabels e (eqv x') := by
              rw [show inReachLabels e (eqv x') = (encL.symm (e'.label x')).1.2.1 by rw [hl x'],
                heq, hI]
              exact hd_y
            exact hdisj_sd (eqv x') ⟨hs_x, hd_x⟩
          refine ⟨⟨(e'.label x', e'.label y'), hne_lbl⟩, ?_, rfl, rfl⟩
          simp only [arcPairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
          have hc : e'.label x' ≠ e'.label y' ∧
              s ∈ (encL.symm (e'.label x')).1.2.2 ∧ d ∈ (encL.symm (e'.label y')).1.2.1 :=
            ⟨hne_lbl, hO.symm ▸ hs_x, hI.symm ▸ hd_y⟩
          exact ⟨e'.label x', e'.label y', by simp [hc]⟩

/-- Top-down parallel-edge eliminator transforming any `MixedCwExpr k` (possibly having edges
parallel to arcs) into a `MixedCwExpr (2 * k)` whose edges exclude all arcs and reverse arcs
(`paper.tex:1239`). -/
private theorem exists_cleanParallelEdges {k : ℕ} :
    ∀ (e : MixedCwExpr k) (Fe Fa : Fin k → Fin k → Prop), (∀ a b, Fe a b ↔ Fe b a) →
      ∃ (e' : MixedCwExpr (2 * k)) (eqv : e'.Vertex ≃ e.Vertex),
        (∀ x : e'.Vertex, e'.label x = ⟨(e.label (⇑eqv x)).1, by omega⟩) ∧
        (∀ x y, e'.edgeRel x y ↔
          (e.edgeRel (eqv x) (eqv y) ∨
            (x ≠ y ∧ Fe (e.label (eqv x)) (e.label (eqv y)))) ∧
          ¬ (e.arcRel (eqv x) (eqv y) ∨
            (x ≠ y ∧ Fa (e.label (eqv x)) (e.label (eqv y)))) ∧
          ¬ (e.arcRel (eqv y) (eqv x) ∨
            (y ≠ x ∧ Fa (e.label (eqv y)) (e.label (eqv x))))) ∧
        (∀ x y, e'.arcRel x y ↔
          e.arcRel (eqv x) (eqv y) ∨
            (x ≠ y ∧ Fa (e.label (eqv x)) (e.label (eqv y))))
  | .empty, _, _, _ =>
      ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex l, _, _, _ =>
      ⟨.vertex ⟨l.1, by omega⟩, Equiv.refl _, fun _ ↦ rfl,
        fun () () ↦ by simp [MixedCwExpr.edgeRel, MixedCwExpr.arcRel],
        fun () () ↦ by simp [MixedCwExpr.arcRel]⟩
  | .relabel a b e, Fe, Fa, hFe => by
      let Fe' : Fin k → Fin k → Prop :=
        fun x y ↦ Fe (if x = a then b else x) (if y = a then b else y)
      let Fa' : Fin k → Fin k → Prop :=
        fun x y ↦ Fa (if x = a then b else x) (if y = a then b else y)
      obtain ⟨e', eqv, hl, he, ha⟩ := exists_cleanParallelEdges e Fe' Fa' (fun _ _ ↦ hFe _ _)
      refine ⟨.relabel ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ e', eqv, fun x ↦ ?_,
        fun x y ↦ he x y, fun x y ↦ ha x y⟩
      change (if e'.label x = ⟨a.1, by omega⟩ then ⟨b.1, by omega⟩ else e'.label x) =
        ⟨(if e.label (eqv x) = a then b else e.label (eqv x)).1, by omega⟩
      rw [hl x]
      by_cases hax : e.label (eqv x) = a
      · simp [hax]
      · have hne : (⟨(e.label (eqv x)).1, by omega⟩ : Fin (2 * k)) ≠ ⟨a.1, by omega⟩ :=
          fun h ↦ hax (Fin.ext (Fin.mk.inj h))
        simp [hax, hne]
  | .edge s d hne e, Fe, Fa, hFe => by
      let Fe' : Fin k → Fin k → Prop := fun x y ↦ Fe x y ∨ (x = s ∧ y = d) ∨ (x = d ∧ y = s)
      have hFe' : ∀ x y, Fe' x y ↔ Fe' y x := fun x y ↦ by simp only [Fe', hFe x y]; tauto
      obtain ⟨e', eqv, hl, he, ha⟩ := exists_cleanParallelEdges e Fe' Fa hFe'
      have hE : ∀ x y,
          (e.edgeRel (eqv x) (eqv y) ∨ (x ≠ y ∧ Fe' (e.label (eqv x)) (e.label (eqv y)))) ↔
          ((MixedCwExpr.edge s d hne e).edgeRel (eqv x) (eqv y) ∨
            (x ≠ y ∧ Fe (e.label (eqv x)) (e.label (eqv y)))) := fun x y ↦ by
        simp only [MixedCwExpr.edgeRel_edge, Fe']
        constructor
        · rintro (h | ⟨hxy, hF | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨hxy, hF⟩
          · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))
        · rintro ((h | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨hxy, hF⟩)
          · exact Or.inl h
          · exact Or.inr ⟨fun heq ↦ hne ((heq ▸ h1).symm.trans h2), Or.inr (Or.inl ⟨h1, h2⟩)⟩
          · exact Or.inr ⟨fun heq ↦ hne ((heq ▸ h2).symm.trans h1), Or.inr (Or.inr ⟨h1, h2⟩)⟩
          · exact Or.inr ⟨hxy, Or.inl hF⟩
      exact ⟨e', eqv, hl, fun x y ↦ (he x y).trans (and_congr_left fun _ ↦ hE x y), ha⟩
  | .arc s d hne e, Fe, Fa, hFe => by
      let Fa' : Fin k → Fin k → Prop := fun x y ↦ Fa x y ∨ (x = s ∧ y = d)
      obtain ⟨e', eqv, hl, he, ha⟩ := exists_cleanParallelEdges e Fe Fa' hFe
      have hA : ∀ x y,
          (e.arcRel (eqv x) (eqv y) ∨ (x ≠ y ∧ Fa' (e.label (eqv x)) (e.label (eqv y)))) ↔
          ((MixedCwExpr.arc s d hne e).arcRel (eqv x) (eqv y) ∨
            (x ≠ y ∧ Fa (e.label (eqv x)) (e.label (eqv y)))) := fun x y ↦ by
        simp only [MixedCwExpr.arcRel_arc, Fa']
        constructor
        · rintro (h | ⟨hxy, hF | ⟨h1, h2⟩⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨hxy, hF⟩
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · rintro ((h | ⟨h1, h2⟩) | ⟨hxy, hF⟩)
          · exact Or.inl h
          · exact Or.inr ⟨fun heq ↦ hne ((heq ▸ h1).symm.trans h2), Or.inr ⟨h1, h2⟩⟩
          · exact Or.inr ⟨hxy, Or.inl hF⟩
      exact ⟨e', eqv, hl, fun x y ↦ (he x y).trans (and_congr_right fun _ ↦
        and_congr (not_congr (hA x y)) (not_congr (hA y x))),
        fun x y ↦ (ha x y).trans (hA x y)⟩
  | .union e₁ e₂, Fe, Fa, hFe => by
      classical
      obtain ⟨t₁, eqv₁, hl1, he1, ha1⟩ := exists_cleanParallelEdges e₁ Fe Fa hFe
      obtain ⟨t₂₀, eqv₂, hl2, he2, ha2⟩ := exists_cleanParallelEdges e₂ Fe Fa hFe
      let t₂ := t₂₀.mapLabels (swapHalves k) (swapHalves_injective k)
      let eqvM : t₂.Vertex ≃ t₂₀.Vertex :=
        MixedCwExpr.mapLabelsEquiv (swapHalves k) (swapHalves_injective k) t₂₀
      have ht₂_lbl : ∀ y : t₂.Vertex,
          t₂.label y = ⟨k + (e₂.label (eqv₂ (eqvM y))).1, by omega⟩ :=
        fun y ↦ by rw [MixedCwExpr.mapLabels_label, hl2, swapHalves_of_lt]
      let cEdges : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if (Fe a b ∨ Fe b a) ∧ ¬ Fa a b ∧ ¬ Fa b a then
              some ⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let cArcsFwd : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if Fa a b then
              some ⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let cArcsBwd : List {p : Fin (2 * k) × Fin (2 * k) // p.1 ≠ p.2} :=
        (List.finRange k).flatMap fun a ↦
          (List.finRange k).filterMap fun b ↦
            if Fa b a then
              some ⟨(⟨k + b.1, by omega⟩, ⟨a.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            else none
      let e_out := relabelUpperToLowerMixed (List.finRange k)
        (addMixedArcsCw (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂)))
      let eqv_step : e_out.Vertex ≃ (t₁.Vertex ⊕ t₂.Vertex) :=
        (relabelUpperToLowerMixedEquiv _ _).trans
          ((addMixedArcsCwEquiv _ _).trans (addMixedEdgesCwEquiv _ _))
      let eqv_out : e_out.Vertex ≃ (e₁.Vertex ⊕ e₂.Vertex) :=
        eqv_step.trans (eqv₁.sumCongr (eqvM.trans eqv₂))
      have hstep : ∀ z : e_out.Vertex,
          addMixedEdgesCwEquiv cEdges (.union t₁ t₂)
            (addMixedArcsCwEquiv (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂))
              (relabelUpperToLowerMixedEquiv (List.finRange k)
                (addMixedArcsCw (cArcsFwd ++ cArcsBwd)
                  (addMixedEdgesCw cEdges (.union t₁ t₂))) z)) =
            eqv_step z := fun _ ↦ rfl
      obtain ⟨hrel_l, hrel_e, hrel_a⟩ := relabelUpperToLowerMixed_spec (List.finRange k)
        (addMixedArcsCw (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂)))
      obtain ⟨harc_l, harc_e, harc_a⟩ :=
        addMixedArcsCw_spec (cArcsFwd ++ cArcsBwd) (addMixedEdgesCw cEdges (.union t₁ t₂))
      obtain ⟨hedg_l, hedg_e, hedg_a⟩ := addMixedEdgesCw_spec cEdges (.union t₁ t₂)
      have hmem_e : ∀ (l₁ l₂ : Fin (2 * k)),
          (∃ p ∈ cEdges, (l₁ = p.1.1 ∧ l₂ = p.1.2) ∨ (l₁ = p.1.2 ∧ l₂ = p.1.1)) ↔
          (∃ a b : Fin k, Fe a b ∧ ¬ Fa a b ∧ ¬ Fa b a ∧
            ((l₁ = ⟨a.1, by omega⟩ ∧ l₂ = ⟨k + b.1, by omega⟩) ∨
             (l₁ = ⟨k + b.1, by omega⟩ ∧ l₂ = ⟨a.1, by omega⟩))) := by
        intro l₁ l₂
        simp only [cEdges, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
        constructor
        · rintro ⟨p, ⟨a, b, hab⟩, hlr⟩
          split_ifs at hab with hc
          simp only [Option.some.injEq] at hab; subst hab
          exact ⟨a, b, hc.1.elim id (hFe a b).mpr, hc.2.1, hc.2.2, hlr⟩
        · rintro ⟨a, b, h1, h2, h3, hlr⟩
          exact ⟨⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega⟩,
            ⟨a, b, by simp [h1, h2, h3]⟩, hlr⟩
      have hmem_a : ∀ (l₁ l₂ : Fin (2 * k)),
          (∃ p ∈ cArcsFwd ++ cArcsBwd, l₁ = p.1.1 ∧ l₂ = p.1.2) ↔
          (∃ a b : Fin k, Fa a b ∧ l₁ = ⟨a.1, by omega⟩ ∧ l₂ = ⟨k + b.1, by omega⟩) ∨
          (∃ a b : Fin k, Fa b a ∧ l₁ = ⟨k + b.1, by omega⟩ ∧ l₂ = ⟨a.1, by omega⟩) := by
        intro l₁ l₂
        simp only [List.mem_append, or_and_right, exists_or, cArcsFwd, cArcsBwd, List.mem_flatMap,
          List.mem_finRange, List.mem_filterMap, true_and]
        constructor
        · rintro (⟨p, ⟨a, b, hab⟩, h1, h2⟩ | ⟨p, ⟨a, b, hab⟩, h1, h2⟩)
          · left; split_ifs at hab with hF
            simp only [Option.some.injEq] at hab; subst hab
            exact ⟨a, b, hF, h1, h2⟩
          · right; split_ifs at hab with hF
            simp only [Option.some.injEq] at hab; subst hab
            exact ⟨a, b, hF, h1, h2⟩
        · rintro (⟨a, b, hF, rfl, rfl⟩ | ⟨a, b, hF, rfl, rfl⟩)
          · left; exact ⟨⟨(⟨a.1, by omega⟩, ⟨k + b.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩,
              ⟨a, b, by simp [hF]⟩, rfl, rfl⟩
          · right; exact ⟨⟨(⟨k + b.1, by omega⟩, ⟨a.1, by omega⟩), fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩,
              ⟨a, b, by simp [hF]⟩, rfl, rfl⟩
      refine ⟨e_out, eqv_out, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · have hstep_l : (addMixedArcsCw (cArcsFwd ++ cArcsBwd)
            (addMixedEdgesCw cEdges (.union t₁ t₂))).label
            (relabelUpperToLowerMixedEquiv (List.finRange k)
              (addMixedArcsCw (cArcsFwd ++ cArcsBwd)
                (addMixedEdgesCw cEdges (.union t₁ t₂))) x) =
            (MixedCwExpr.union t₁ t₂).label (eqv_step x) := by rw [harc_l _, hedg_l _, hstep x]
        dsimp only [e_out]; rw [hrel_l x]; simp only [hstep_l]
        have hres : ∀ w : t₁.Vertex ⊕ t₂.Vertex,
            (if h : ∃ a ∈ List.finRange k, ((MixedCwExpr.union t₁ t₂).label w).1 = k + a.1
             then ⟨((MixedCwExpr.union t₁ t₂).label w).1 - k, by obtain ⟨a, _, ha⟩ := h; omega⟩
             else (MixedCwExpr.union t₁ t₂).label w) =
            ⟨((e₁.union e₂).label ((eqv₁.sumCongr (eqvM.trans eqv₂)) w)).1, by omega⟩ := by
          rintro (u | v)
          · have hlu := hl1 u
            split_ifs with h
            · obtain ⟨a, _, ha⟩ := h
              change (t₁.label u).1 = k + a.1 at ha
              have := (e₁.label (eqv₁ u)).2; rw [hlu] at ha; dsimp at ha; omega
            · simp only [Equiv.sumCongr_apply, Sum.map_inl, MixedCwExpr.label_union_inl]
              exact hlu
          · have hlv := ht₂_lbl v
            split_ifs with h
            · simp only [Equiv.sumCongr_apply, Sum.map_inr, MixedCwExpr.label_union_inr]
              ext; change (t₂.label v).1 - k = _; rw [hlv]; dsimp; omega
            · exact (h ⟨e₂.label (eqv₂ (eqvM v)), List.mem_finRange _,
                by change (t₂.label v).1 = _; rw [hlv]⟩).elim
        exact hres (eqv_step x)
      · dsimp only [e_out]; rw [hrel_e x y, harc_e _ _, hedg_e _ _, hstep x, hstep y, hmem_e]
        have hxy_iff : x ≠ y ↔ eqv_step x ≠ eqv_step y := eqv_step.injective.ne_iff.symm
        rcases hpx : eqv_step x with u₁ | u₂ <;> rcases hpy : eqv_step y with v₁ | v₂
        · have hne1 : x ≠ y ↔ u₁ ≠ v₁ := by rw [hxy_iff, hpx, hpy]; simp
          have hne2 : y ≠ x ↔ v₁ ≠ u₁ := ⟨fun h heq ↦ hne1.mp h.symm heq.symm,
            fun h heq ↦ hne1.mpr h.symm heq.symm⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inl, MixedCwExpr.edgeRel_union_inl_inl, MixedCwExpr.arcRel_union_inl_inl,
            MixedCwExpr.label_union_inl, hl1, hne1, hne2]
          rw [he1 u₁ v₁]
          refine or_iff_left ?_
          rintro ⟨_, b, _, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · have := Fin.mk.inj h2; have := (e₁.label (eqv₁ v₁)).2; omega
          · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          have hne2 : y ≠ x := hne1.symm
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, MixedCwExpr.edgeRel_union_inl_inr,
            MixedCwExpr.arcRel_union_inl_inr, MixedCwExpr.arcRel_union_inr_inl,
            MixedCwExpr.label_union_inl, MixedCwExpr.label_union_inr,
            hl1, ht₂_lbl, eq_true hne1, eq_true hne2, true_and, false_or]
          constructor
          · rintro ⟨a, b, h1, h2, h3, ⟨ha', hb'⟩ | ⟨ha', _⟩⟩
            · have hA : e₁.label (eqv₁ u₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM v₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact ⟨h1, h2, h3⟩
            · have := Fin.mk.inj ha'; have := (e₁.label (eqv₁ u₁)).2; omega
          · rintro ⟨h1, h2, h3⟩; exact ⟨_, _, h1, h2, h3, Or.inl ⟨rfl, rfl⟩⟩
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          have hne2 : y ≠ x := hne1.symm
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, MixedCwExpr.edgeRel_union_inr_inl,
            MixedCwExpr.arcRel_union_inl_inr, MixedCwExpr.arcRel_union_inr_inl,
            MixedCwExpr.label_union_inl, MixedCwExpr.label_union_inr,
            hl1, ht₂_lbl, eq_true hne1, eq_true hne2, true_and, false_or]
          constructor
          · rintro ⟨a, b, h1, h2, h3, ⟨ha', _⟩ | ⟨hb', ha'⟩⟩
            · have := Fin.mk.inj ha'; have := a.2; omega
            · have hA : e₁.label (eqv₁ v₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM u₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact ⟨(hFe a b).mp h1, h3, h2⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨_, _, (hFe _ _).mp h1, h3, h2, Or.inr ⟨rfl, rfl⟩⟩
        · have hne1 : x ≠ y ↔ eqvM u₂ ≠ eqvM v₂ := by
            rw [hxy_iff, hpx, hpy]
            exact ⟨fun h heq ↦ h (congrArg Sum.inr (eqvM.injective heq)),
              fun h heq ↦ h (congrArg eqvM (Sum.inr.inj heq))⟩
          have hne2 : y ≠ x ↔ eqvM v₂ ≠ eqvM u₂ :=
            ⟨fun h heq ↦ hne1.mp h.symm heq.symm, fun h heq ↦ hne1.mpr h.symm heq.symm⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inr, MixedCwExpr.edgeRel_union_inr_inr, MixedCwExpr.arcRel_union_inr_inr,
            MixedCwExpr.label_union_inr, ht₂_lbl, hne1, hne2]
          change t₂.edgeRel u₂ v₂ ∨ _ ↔ _
          rw [MixedCwExpr.mapLabels_edgeRel, he2]
          refine or_iff_left ?_
          rintro ⟨a, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · have := Fin.mk.inj h1; have := a.2; omega
          · have := Fin.mk.inj h2; have := a.2; omega
      · dsimp only [e_out]
        rw [hrel_a x y, harc_a _ _, hedg_a _ _, hedg_l _, hedg_l _, hstep x, hstep y, hmem_a]
        have hxy_iff : x ≠ y ↔ eqv_step x ≠ eqv_step y := eqv_step.injective.ne_iff.symm
        rcases hpx : eqv_step x with u₁ | u₂ <;> rcases hpy : eqv_step y with v₁ | v₂
        · have hne1 : x ≠ y ↔ u₁ ≠ v₁ := by rw [hxy_iff, hpx, hpy]; simp
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inl, MixedCwExpr.arcRel_union_inl_inl, MixedCwExpr.label_union_inl, hl1, hne1]
          rw [ha1 u₁ v₁]
          refine or_iff_left ?_
          rintro (⟨_, b, _, _, h2⟩ | ⟨_, b, _, h1, _⟩)
          · have := Fin.mk.inj h2; have := (e₁.label (eqv₁ v₁)).2; omega
          · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, MixedCwExpr.arcRel_union_inl_inr,
            MixedCwExpr.label_union_inl, MixedCwExpr.label_union_inr, hl1, ht₂_lbl,
            eq_true hne1, true_and, false_or]
          constructor
          · rintro (⟨a, b, hF, ha', hb'⟩ | ⟨_, b, _, h1, _⟩)
            · have hA : e₁.label (eqv₁ u₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM v₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact hF
            · have := Fin.mk.inj h1; have := (e₁.label (eqv₁ u₁)).2; omega
          · intro hF; exact Or.inl ⟨_, _, hF, rfl, rfl⟩
        · have hne1 : x ≠ y := hxy_iff.mpr (by rw [hpx, hpy]; simp)
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, MixedCwExpr.arcRel_union_inr_inl,
            MixedCwExpr.label_union_inl, MixedCwExpr.label_union_inr, hl1, ht₂_lbl,
            eq_true hne1, true_and, false_or]
          constructor
          · rintro (⟨a, _, _, h1, _⟩ | ⟨a, b, hF, hb', ha'⟩)
            · have := Fin.mk.inj h1; have := a.2; omega
            · have hA : e₁.label (eqv₁ v₁) = a := Fin.ext (Fin.mk.inj ha')
              have hB : e₂.label (eqv₂ (eqvM u₂)) = b :=
                Fin.ext (by have := Fin.mk.inj hb'; omega)
              rw [hA, hB]; exact hF
          · intro hF; exact Or.inr ⟨_, _, hF, rfl, rfl⟩
        · have hne1 : x ≠ y ↔ eqvM u₂ ≠ eqvM v₂ := by
            rw [hxy_iff, hpx, hpy]
            exact ⟨fun h heq ↦ h (congrArg Sum.inr (eqvM.injective heq)),
              fun h heq ↦ h (congrArg eqvM (Sum.inr.inj heq))⟩
          simp only [eqv_out, Equiv.trans_apply, hpx, hpy, Equiv.sumCongr_apply,
            Sum.map_inr, MixedCwExpr.arcRel_union_inr_inr, MixedCwExpr.label_union_inr,
            ht₂_lbl, hne1]
          change t₂.arcRel u₂ v₂ ∨ _ ↔ _
          rw [MixedCwExpr.mapLabels_arcRel, ha2]
          refine or_iff_left ?_
          rintro (⟨a, _, _, h1, _⟩ | ⟨a, _, _, _, h2⟩)
          · have := Fin.mk.inj h1; have := a.2; omega
          · have := Fin.mk.inj h2; have := a.2; omega

/-- `mcw(G⁺) ≤ 4 ^ mcw(G) * mcw(G)` for every finite acyclic mixed graph `G`
(`paper.tex:656, 1224–1242`). -/
theorem mixedCliqueWidth_transitiveClosure_le {V : Type*} [Finite V]
    (G : MixedGraph V) (hG : G.IsAcyclic) :
    G.transitiveClosure.mixedCliqueWidth ≤ 4 ^ G.mixedCliqueWidth * G.mixedCliqueWidth := by
  let ℓ := G.mixedCliqueWidth
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · have hhas0 : G.HasMixedCliqueWidth 0 := by
      have hhas := G.hasMixedCliqueWidth_mixedCliqueWidth
      rwa [show G.mixedCliqueWidth = 0 from h0] at hhas
    have hempty : IsEmpty V := MixedGraph.hasMixedCliqueWidth_zero_iff.mp hhas0
    have htc0 : G.transitiveClosure.HasMixedCliqueWidth 0 :=
      MixedGraph.hasMixedCliqueWidth_zero_iff.mpr hempty
    have hle := MixedGraph.mixedCliqueWidth_le_iff.mpr htc0
    omega
  · obtain ⟨e, eqv, he, ha⟩ := G.hasMixedCliqueWidth_mixedCliqueWidth
    have htg_eqv : ∀ {x y : e.Vertex},
        Relation.TransGen e.arcRel x y ↔ Relation.TransGen G.Arc (eqv x) (eqv y) := by
      intro x y
      constructor
      · intro h; induction h with
        | single hab => exact .single ((ha _ _).mp hab)
        | tail _ hbc ih => exact ih.tail ((ha _ _).mp hbc)
      · intro h
        generalize ha' : eqv x = a at h
        generalize hb' : eqv y = b at h
        induction h generalizing x y with
        | single hab =>
            subst ha'; subst hb'
            exact .single ((ha x y).mpr hab)
        | @tail b c _ hbc ih =>
            subst ha'; subst hb'
            exact (ih rfl (eqv.apply_symm_apply b)).tail
              ((ha (eqv.symm b) y).mpr (by simpa using hbc))
    have hacyc_e : ∀ x : e.Vertex, ¬ Relation.TransGen e.arcRel x x := fun x hx ↦
      MixedGraph.isAcyclic_iff_irrefl_transGen.mp hG (eqv x) (htg_eqv.mp hx)
    obtain ⟨e_raw, eqv_raw, _, he_raw, ha_raw⟩ := exists_tcRawExpr e hacyc_e
    obtain ⟨e_clean, eqv_clean, _, he_c, ha_c⟩ :=
      exists_cleanParallelEdges e_raw (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ _ ↦ Iff.rfl)
    have hhas : G.transitiveClosure.HasMixedCliqueWidth (2 * Fintype.card (CompLabel ℓ)) := by
      refine ⟨e_clean, eqv_clean.trans (eqv_raw.trans eqv), fun x y ↦ ?_, fun x y ↦ ?_⟩
      · rw [he_c x y]
        simp only [and_false, or_false, he_raw, ha_raw, Equiv.trans_apply, he, htg_eqv,
          MixedGraph.transitiveClosure_edge]
      · rw [ha_c x y]
        simp only [and_false, or_false, ha_raw, Equiv.trans_apply, htg_eqv,
          hG.transitiveClosure_arc_iff]
    have hcard_le : 2 * Fintype.card (CompLabel ℓ) ≤ 4 ^ ℓ * ℓ := by
      rw [card_compLabel ℓ]
      have hpow : 4 ^ ℓ = 4 * 4 ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      calc 2 * (ℓ * 4 ^ (ℓ - 1))
          ≤ 4 * (ℓ * 4 ^ (ℓ - 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * 4 ^ (ℓ - 1) * ℓ := by rw [mul_comm ℓ, ← mul_assoc]
        _ = 4 ^ ℓ * ℓ := by rw [← hpow]
    exact (MixedGraph.mixedCliqueWidth_le_iff.mpr hhas).trans hcard_le

/-- **Proposition 11 (`\label{prop:ndm/cwm-upper-bound-tc}`, `paper.tex:654–657, 1219–1242`)**:
for every finite acyclic mixed graph `G`, `mnd(G⁺) ≤ mnd(G)` and `mcw(G⁺) ≤ 4 ^ mcw(G) * mcw(G)`,
so `mnd` bounds `mnd⁺` and `mcw` bounds `mcw⁺`. -/
theorem prop_ndm_cwm_upper_bound_tc :
    (∀ {V : Type*} [Finite V] (G : MixedGraph V), G.IsAcyclic →
      G.transitiveClosure.mixedNeighborhoodDiversity ≤ G.mixedNeighborhoodDiversity ∧
      G.transitiveClosure.mixedCliqueWidth ≤ 4 ^ G.mixedCliqueWidth * G.mixedCliqueWidth) ∧
    ParamBounds mndParam (tcParam mndParam) ∧
    ParamBounds mcwParam (tcParam mcwParam) := by
  refine ⟨fun G hG ↦ ⟨mixedNeighborhoodDiversity_transitiveClosure_le G hG,
      mixedCliqueWidth_transitiveClosure_le G hG⟩,
    ⟨id, Computable.id, fun G hG ↦ mixedNeighborhoodDiversity_transitiveClosure_le G hG⟩,
    ⟨fun k ↦ 4 ^ k * k,
      (Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.const 4) Primrec.id) Primrec.id).to_comp,
      fun G hG ↦ mixedCliqueWidth_transitiveClosure_le G hG⟩⟩

end Papers.arxiv_2604_15274
