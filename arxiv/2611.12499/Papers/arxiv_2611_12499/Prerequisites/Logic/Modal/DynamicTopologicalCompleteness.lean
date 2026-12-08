module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernández-Duque, "Dynamic Topological
   Completeness for $\mathbb R^2$", arXiv:2611.12499, https://arxiv.org/abs/2611.12499v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2611_12499.Prerequisites.Logic.Modal.DynamicTopological

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Locally Finite Dynamic Kripke Completeness for $\mathrm{DTL}_1$

Completeness of the $\mathrm{DTL}_1$ fragment of dynamic topological logic with respect to locally
finite dynamic preorder Kripke models, proved under standard Lean axioms following the
Konev–Kontchakov–Wolter–Zakharyaschev construction:

1. Finite-horizon $\mathrm{DTL}_0$ diagrams are realized in finite dynamic preorder Kripke models
   via `DTLFormula.dtlO_finite_dynamic_completeness`.
2. Within each finite horizon model, bounded-size $\mathbf{S4}$ clusters witness all negated
   $\Box$-subformulas uniformly across levels, bounding the size of the $k$-th slice independently
   of the horizon.
3. König's infinity lemma extracts an infinite coherent sequence of finite slices whose disjoint
   union forms a locally finite dynamic preorder Kripke model satisfying the original
   $\mathrm{DTL}_1$ formula.

## Main declarations

- `DTLFormula.isDtl1_of_mem_subformulas`: subformulas of a $\mathrm{DTL}_1$ formula lie in
  $\mathrm{DTL}_1$.
- `DTLFormula.dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable`: equivalence between
  topological satisfiability and locally finite dynamic preorder Kripke satisfiability for
  $\mathrm{DTL}_1$ across arbitrary universes.
- `DTLFormula.dtl1LocallyFiniteKripkeHypothesis_holds`: unconditional proof of
  `DTLFormula.Dtl1LocallyFiniteKripkeHypothesis`.
-/

public section

namespace DTLFormula

/-! ### Subformula closure for $\mathrm{DTL}_1$ -/

/-- Subformulas of a $\mathrm{DTL}_1$ formula belong to $\mathrm{DTL}_1$. -/
theorem isDtl1_of_mem_subformulas {P : Type*} [DecidableEq P] {φ ψ : DTLFormula P}
    (hφ : φ.isDtl1 = true) (hψ : ψ ∈ φ.subformulas) : ψ.isDtl1 = true := by
  induction φ with
  | var _ | bot =>
    simp only [subformulas_var, subformulas_bot, Finset.mem_singleton] at hψ
    subst hψ; exact hφ
  | imp a b iha ihb =>
    simp only [isDtl1_imp, Bool.and_eq_true] at hφ
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | ha | hb
    · simp [hφ.1, hφ.2]
    · exact iha hφ.1 ha
    · exact ihb hφ.2 hb
  | box a _ =>
    simp only [isDtl1_box] at hφ
    simp only [subformulas_box, Finset.mem_insert] at hψ
    rcases hψ with rfl | ha
    · exact hφ
    · exact isDtl1_of_isDtlO (isDtlO_of_mem_subformulas hφ ha)
  | next _ ih | henceforth _ ih =>
    simp only [subformulas_next, subformulas_henceforth, Finset.mem_insert] at hψ
    rcases hψ with rfl | ha <;> [exact hφ; exact ih hφ ha]

/-! ### Private syntactic helpers -/

section SyntacticHelpers
variable {P : Type*}

private def vars [DecidableEq P] : DTLFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .imp φ ψ => vars φ ∪ vars ψ
  | .box φ | .next φ | .henceforth φ => vars φ

private lemma vars_subset_of_mem_subformulas [DecidableEq P] {φ ψ : DTLFormula P}
    (hψ : ψ ∈ φ.subformulas) : ψ.vars ⊆ φ.vars := by
  induction φ with
  | var _ | bot =>
    simp only [subformulas_var, subformulas_bot, Finset.mem_singleton] at hψ
    subst hψ; exact Finset.Subset.rfl
  | imp a b iha ihb =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at hψ
    rcases hψ with rfl | ha | hb
    · exact Finset.Subset.rfl
    · exact (iha ha).trans Finset.subset_union_left
    · exact (ihb hb).trans Finset.subset_union_right
  | box _ ih | next _ ih | henceforth _ ih =>
    simp only [subformulas_box, subformulas_next, subformulas_henceforth, Finset.mem_insert] at hψ
    rcases hψ with rfl | ha <;> [exact Finset.Subset.rfl; exact ih ha]

private def andList : List (DTLFormula P) → DTLFormula P
  | [] => DTLFormula.top
  | a :: l => a.and (andList l)

private lemma isDtlO_andList {l : List (DTLFormula P)}
    (hl : ∀ ψ ∈ l, ψ.isDtlO = true) : (andList l).isDtlO = true := by
  induction l with
  | nil => simp [andList, top_def, neg_def]
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := ih fun ψ hψ ↦ hl ψ (by simp [hψ])
    simp [andList, and_def, neg_def, ha, ht]

private lemma topSatisfies_andList_iff {X : Type*} [TopologicalSpace X]
    (f : X → X) (V : P → Set X) (x : X) (l : List (DTLFormula P)) :
    (andList l).TopSatisfies f V x ↔ ∀ ψ ∈ l, ψ.TopSatisfies f V x := by
  induction l with
  | nil => simp [andList]
  | cons a t ih => simp [andList, ih]

private lemma kripkeSatisfies_andList_iff {W : Type*}
    (R : W → W → Prop) (g : W → W) (V : P → Set W) (w : W) (l : List (DTLFormula P)) :
    (andList l).KripkeSatisfies R g V w ↔ ∀ ψ ∈ l, ψ.KripkeSatisfies R g V w := by
  induction l with
  | nil => simp [andList]
  | cons a t ih => simp [andList, ih]

private lemma isDtlO_next_iterate (k : ℕ) (ψ : DTLFormula P) :
    (DTLFormula.next^[k] ψ).isDtlO = ψ.isDtlO := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, isDtlO_next]

private lemma topSatisfies_next_iterate {X : Type*} [TopologicalSpace X]
    (k : ℕ) (f : X → X) (V : P → Set X) (x : X) (ψ : DTLFormula P) :
    (DTLFormula.next^[k] ψ).TopSatisfies f V x ↔ ψ.TopSatisfies f V (f^[k] x) := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, topSatisfies_next, ← Function.iterate_succ_apply' f k x]

private lemma kripkeSatisfies_next_iterate {W : Type*}
    (k : ℕ) (R : W → W → Prop) (g : W → W) (V : P → Set W) (w : W) (ψ : DTLFormula P) :
    (DTLFormula.next^[k] ψ).KripkeSatisfies R g V w ↔ ψ.KripkeSatisfies R g V (g^[k] w) := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, kripkeSatisfies_next, ← Function.iterate_succ_apply' g k w]

private lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (B : ℕ) (hB : ∀ a ∈ s, (f a).card ≤ B) :
    (s.biUnion f).card ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    calc (f a ∪ t.biUnion f).card
        ≤ (f a).card + (t.biUnion f).card := Finset.card_union_le _ _
      _ ≤ B + t.card * B := Nat.add_le_add (hB a (by simp))
          (ih fun x hx ↦ hB x (Finset.mem_insert_of_mem hx))
      _ = t.card * B + B := Nat.add_comm _ _

end SyntacticHelpers

/-! ### Bounded-size $\mathbf{S4}$ cluster selection inside a finite dynamic model -/

private def boundCard (s : ℕ) : ℕ → ℕ
  | 0 => 2
  | m + 1 => 2 + s * boundCard s m

private lemma two_le_boundCard (s m : ℕ) : 2 ≤ boundCard s m := by
  cases m <;> simp [boundCard]

private lemma boundCard_le_succ (s m : ℕ) : boundCard s m ≤ boundCard s (m + 1) := by
  induction m with
  | zero => simp [boundCard]
  | succ m ih => exact Nat.add_le_add_left (Nat.mul_le_mul_left s ih) 2

private lemma boundCard_mono {s m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : boundCard s m₁ ≤ boundCard s m₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (boundCard_le_succ s _)

private def levelBound (s : ℕ) : ℕ → ℕ
  | 0 => boundCard s s
  | k + 1 => (1 + levelBound s k) * boundCard s s

private lemma levelBound_pos (s k : ℕ) : 0 < levelBound s k := by
  have hb : 0 < boundCard s s := lt_of_lt_of_le (by decide) (two_le_boundCard s s)
  cases k with
  | zero => exact hb
  | succ k => exact Nat.mul_pos (Nat.add_pos_left Nat.one_pos _) hb

private def zeroFin (s k : ℕ) : Fin (levelBound s k) := ⟨0, levelBound_pos s k⟩

private def isBoxFormula {P : Type*} : DTLFormula P → Bool
  | .box _ => true
  | _ => false

section ClusterSelection
variable {P : Type*} {W : Type*}

private noncomputable def boxSet (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (Sbox : Finset (DTLFormula P)) (u : W) : Finset (DTLFormula P) := by
  classical exact Sbox.filter (fun ψ ↦ ψ.KripkeSatisfies R g V u)

private lemma boxSet_mono {R : W → W → Prop} (hpre : IsPreorder W R) (g : W → W) (V : P → Set W)
    {Sbox : Finset (DTLFormula P)} (hSbox : ∀ ψ ∈ Sbox, isBoxFormula ψ = true)
    {u v : W} (huv : R u v) : boxSet R g V Sbox u ⊆ boxSet R g V Sbox v := by
  classical
  intro ψ hψ
  simp only [boxSet, Finset.mem_filter] at hψ ⊢
  refine ⟨hψ.1, ?_⟩
  have hbox := hSbox ψ hψ.1
  cases ψ with
  | box α => exact fun z hvz ↦ hψ.2 z (hpre.trans u v z huv hvz)
  | var _ | bot | imp _ _ | next _ | henceforth _ => simp [isBoxFormula] at hbox

private noncomputable def clusterMinSet [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (Sbox : Finset (DTLFormula P)) (u : W) : Finset W := by
  classical exact Finset.univ.filter (fun z ↦ R u z ∧ boxSet R g V Sbox z = boxSet R g V Sbox u)

private noncomputable def clusterRep [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (Sbox : Finset (DTLFormula P)) (u : W) : W := by
  classical
  exact if hne : (clusterMinSet R g V Sbox u).Nonempty then
    (Finset.exists_min_image (clusterMinSet R g V Sbox u)
      (fun x ↦ ((clusterMinSet R g V Sbox u).filter (fun y ↦ R x y)).card) hne).choose
  else u

private lemma clusterRep_spec [Fintype W] {R : W → W → Prop} (hpre : IsPreorder W R)
    (g : W → W) (V : P → Set W) (Sbox : Finset (DTLFormula P)) (u : W) :
    let c := clusterRep R g V Sbox u
    R u c ∧ boxSet R g V Sbox c = boxSet R g V Sbox u ∧
      ∀ z, R u z → boxSet R g V Sbox z = boxSet R g V Sbox u → R c z → R z c := by
  classical
  have hne : (clusterMinSet R g V Sbox u).Nonempty :=
    ⟨u, by simp [clusterMinSet, hpre.refl u]⟩
  have hc_def : clusterRep R g V Sbox u =
      (Finset.exists_min_image (clusterMinSet R g V Sbox u)
        (fun x ↦ ((clusterMinSet R g V Sbox u).filter (fun y ↦ R x y)).card) hne).choose := by
    simp [clusterRep, hne]
  have hspec := (Finset.exists_min_image (clusterMinSet R g V Sbox u)
    (fun x ↦ ((clusterMinSet R g V Sbox u).filter (fun y ↦ R x y)).card) hne).choose_spec
  set c := clusterRep R g V Sbox u
  have hc_mem : c ∈ clusterMinSet R g V Sbox u := hc_def ▸ hspec.1
  have hc_prop : R u c ∧ boxSet R g V Sbox c = boxSet R g V Sbox u := by
    simpa [clusterMinSet] using hc_mem
  refine ⟨hc_prop.1, hc_prop.2, fun z huz hbz hcz ↦ ?_⟩
  have hz_mem : z ∈ clusterMinSet R g V Sbox u := by simp [clusterMinSet, huz, hbz]
  set A := (clusterMinSet R g V Sbox u).filter (fun y ↦ R z y)
  set B := (clusterMinSet R g V Sbox u).filter (fun y ↦ R c y)
  have hAB : A ⊆ B := fun y hy ↦ by
    simp only [A, B, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hpre.trans c z y hcz hy.2⟩
  have hcard : B.card ≤ A.card := by simpa [A, B, c, hc_def] using hspec.2 z hz_mem
  have hcA : c ∈ A := Finset.eq_of_subset_of_card_le hAB hcard ▸ by simp [B, hc_mem, hpre.refl c]
  exact (Finset.mem_filter.mp hcA).2

private noncomputable def boxWitness (R : W → W → Prop) (g : W → W) (V : P → Set W) (c : W) :
    DTLFormula P → W
  | .box α => by
      classical exact if h : ∃ y, R c y ∧ ¬ α.KripkeSatisfies R g V y then h.choose else c
  | _ => c

private lemma boxWitness_spec (R : W → W → Prop) (g : W → W) (V : P → Set W) (c : W)
    {α : DTLFormula P} (hnot : ¬ (box α).KripkeSatisfies R g V c) :
    R c (boxWitness R g V c (box α)) ∧
      ¬ α.KripkeSatisfies R g V (boxWitness R g V c (box α)) := by
  classical
  have hex : ∃ y, R c y ∧ ¬ α.KripkeSatisfies R g V y := by
    simp only [kripkeSatisfies_box] at hnot; push Not at hnot; exact hnot
  simpa [boxWitness, hex] using hex.choose_spec

private noncomputable def clusterExpand [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (Sbox : Finset (DTLFormula P)) (u : W) : Finset W := by
  classical
  exact {u, clusterRep R g V Sbox u} ∪ (Sbox \ boxSet R g V Sbox u).biUnion fun ψ ↦
    let w := boxWitness R g V (clusterRep R g V Sbox u) ψ
    if boxSet R g V Sbox w = boxSet R g V Sbox u then {w}
    else if hlt : Sbox.card - (boxSet R g V Sbox w).card <
        Sbox.card - (boxSet R g V Sbox u).card then
      clusterExpand R g V Sbox w
    else ∅
termination_by Sbox.card - (boxSet R g V Sbox u).card

private lemma mem_clusterExpand_self [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (Sbox : Finset (DTLFormula P)) (u : W) : u ∈ clusterExpand R g V Sbox u := by
  classical rw [clusterExpand]; simp

private lemma card_clusterExpand_le [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (Sbox : Finset (DTLFormula P)) (u : W) :
    (clusterExpand R g V Sbox u).card ≤
      boundCard Sbox.card (Sbox.card - (boxSet R g V Sbox u).card) := by
  classical
  induction hm : Sbox.card - (boxSet R g V Sbox u).card using Nat.strong_induction_on
      generalizing u with
  | ind m ih =>
    rw [clusterExpand]
    cases m with
    | zero =>
      have hsub : boxSet R g V Sbox u ⊆ Sbox := Finset.filter_subset _ _
      have heq : boxSet R g V Sbox u = Sbox := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [heq, Finset.sdiff_self, Finset.biUnion_empty, Finset.union_empty]
      exact Finset.card_le_two
    | succ m =>
      have h2 : ∀ ψ ∈ Sbox \ boxSet R g V Sbox u,
          (let w := boxWitness R g V (clusterRep R g V Sbox u) ψ
           if boxSet R g V Sbox w = boxSet R g V Sbox u then ({w} : Finset W)
           else if Sbox.card - (boxSet R g V Sbox w).card <
               Sbox.card - (boxSet R g V Sbox u).card then
             clusterExpand R g V Sbox w
           else ∅).card ≤ boundCard Sbox.card m := by
        intro ψ _; dsimp only
        split_ifs with hEq hlt
        · exact (by simp : ({_} : Finset W).card ≤ 2).trans (two_le_boundCard Sbox.card m)
        · have hlt' : Sbox.card - (boxSet R g V Sbox
              (boxWitness R g V (clusterRep R g V Sbox u) ψ)).card < m + 1 := hm ▸ hlt
          exact (ih _ hlt' _ rfl).trans (boundCard_mono (Nat.lt_succ_iff.mp hlt'))
        · simp
      have h3 := (Finset.card_union_le ({u, clusterRep R g V Sbox u} : Finset W) _).trans
        (Nat.add_le_add Finset.card_le_two (card_biUnion_le_mul _ _ _ h2))
      have h4 : (Sbox \ boxSet R g V Sbox u).card ≤ Sbox.card :=
        Finset.card_le_card Finset.sdiff_subset
      exact h3.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) 2)

private lemma mem_clusterExpand_of_sdiff [Fintype W] {R : W → W → Prop}
    (hpre : IsPreorder W R) (g : W → W) (V : P → Set W) {Sbox : Finset (DTLFormula P)}
    (hSbox : ∀ ψ ∈ Sbox, isBoxFormula ψ = true) (u : W) {α : DTLFormula P}
    (hαS : box α ∈ Sbox) (hnot_u : box α ∉ boxSet R g V Sbox u) :
    let w := boxWitness R g V (clusterRep R g V Sbox u) (box α)
    R (clusterRep R g V Sbox u) w ∧ ¬ α.KripkeSatisfies R g V w ∧
      w ∈ clusterExpand R g V Sbox u := by
  classical
  obtain ⟨huc, hbc, _⟩ := clusterRep_spec hpre g V Sbox u
  have hnot_c : ¬ (box α).KripkeSatisfies R g V (clusterRep R g V Sbox u) := by
    intro hsat
    have : box α ∈ boxSet R g V Sbox (clusterRep R g V Sbox u) :=
      Finset.mem_filter.mpr ⟨hαS, hsat⟩
    rw [hbc] at this
    exact hnot_u this
  obtain ⟨hcw, hnot_w⟩ := boxWitness_spec R g V (clusterRep R g V Sbox u) hnot_c
  refine ⟨hcw, hnot_w, ?_⟩
  rw [clusterExpand]
  refine Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨box α, Finset.mem_sdiff.mpr ⟨hαS, hnot_u⟩, ?_⟩)
  dsimp only
  split_ifs with hEq hlt
  · simp
  · exact mem_clusterExpand_self R g V Sbox _
  · exfalso
    have hsub_bw : boxSet R g V Sbox u ⊆
        boxSet R g V Sbox (boxWitness R g V (clusterRep R g V Sbox u) (box α)) :=
      boxSet_mono hpre g V hSbox (hpre.trans u _ _ huc hcw)
    have hlt_card := Finset.card_lt_card (lt_of_le_of_ne hsub_bw (Ne.symm hEq))
    have hle_S : (boxSet R g V Sbox
        (boxWitness R g V (clusterRep R g V Sbox u) (box α))).card ≤ Sbox.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact hlt (by omega)

private lemma clusterExpand_witness_closed [Fintype W] {R : W → W → Prop} (hpre : IsPreorder W R)
    (g : W → W) (V : P → Set W) {Sbox : Finset (DTLFormula P)}
    (hSbox : ∀ ψ ∈ Sbox, isBoxFormula ψ = true) (u : W) :
    ∀ v ∈ clusterExpand R g V Sbox u, ∀ α : DTLFormula P, box α ∈ Sbox →
      ¬ (box α).KripkeSatisfies R g V v →
        ∃ y ∈ clusterExpand R g V Sbox u, R v y ∧ ¬ α.KripkeSatisfies R g V y := by
  classical
  induction hm : Sbox.card - (boxSet R g V Sbox u).card using Nat.strong_induction_on
      generalizing u with
  | ind m ih =>
    intro v hv α hαS hnot_v
    obtain ⟨huc, hbc, hmin⟩ := clusterRep_spec hpre g V Sbox u
    have hv' := hv
    rw [clusterExpand] at hv'
    rcases Finset.mem_union.mp hv' with hv_pair | hv_bi
    · rcases Finset.mem_insert.mp hv_pair with rfl | hv_c
      · have hnot_u : box α ∉ boxSet R g V Sbox v := fun h ↦ hnot_v (Finset.mem_filter.mp h).2
        obtain ⟨hcw, hnot_w, hw_mem⟩ := mem_clusterExpand_of_sdiff hpre g V hSbox v hαS hnot_u
        exact ⟨_, hw_mem, hpre.trans v _ _ huc hcw, hnot_w⟩
      · have hvc : v = clusterRep R g V Sbox u := Finset.mem_singleton.mp hv_c
        subst hvc
        have hnot_u : box α ∉ boxSet R g V Sbox u :=
          fun h ↦ hnot_v (Finset.mem_filter.mp (hbc.symm ▸ h)).2
        obtain ⟨hcw, hnot_w, hw_mem⟩ := mem_clusterExpand_of_sdiff hpre g V hSbox u hαS hnot_u
        exact ⟨_, hw_mem, hcw, hnot_w⟩
    · obtain ⟨ψ, hψ_sdiff, hv_branch⟩ := Finset.mem_biUnion.mp hv_bi
      dsimp only at hv_branch
      set w := boxWitness R g V (clusterRep R g V Sbox u) ψ
      split_ifs at hv_branch with hEq hlt
      · have hvw : v = w := Finset.mem_singleton.mp hv_branch
        subst hvw
        have hψS : ψ ∈ Sbox := (Finset.mem_sdiff.mp hψ_sdiff).1
        have hψbox := hSbox ψ hψS
        have hcw : R (clusterRep R g V Sbox u) w := by
          cases ψ with
          | box β =>
            have hnot_c : ¬ (box β).KripkeSatisfies R g V (clusterRep R g V Sbox u) := fun hsat ↦
              (Finset.mem_sdiff.mp hψ_sdiff).2 (hbc ▸ Finset.mem_filter.mpr ⟨hψS, hsat⟩)
            exact (boxWitness_spec R g V (clusterRep R g V Sbox u) hnot_c).1
          | var _ | bot | imp _ _ | next _ | henceforth _ => simp [isBoxFormula] at hψbox
        have hwc : R w (clusterRep R g V Sbox u) := hmin w (hpre.trans u _ w huc hcw) hEq hcw
        have hnot_u : box α ∉ boxSet R g V Sbox u :=
          fun h ↦ hnot_v (Finset.mem_filter.mp (hEq.symm ▸ h)).2
        obtain ⟨hcy, hnot_y, hy_mem⟩ := mem_clusterExpand_of_sdiff hpre g V hSbox u hαS hnot_u
        exact ⟨_, hy_mem, hpre.trans w _ _ hwc hcy, hnot_y⟩
      · have hlt' : Sbox.card - (boxSet R g V Sbox w).card < m := hm ▸ hlt
        obtain ⟨y, hy_w, hvy, hnot_y⟩ := ih _ hlt' w rfl v hv_branch α hαS hnot_v
        refine ⟨y, ?_, hvy, hnot_y⟩
        rw [clusterExpand]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ψ, hψ_sdiff, ?_⟩)
        dsimp only
        split_ifs
        · exact absurd ‹_› hEq
        · exact hy_w
      · exact absurd hv_branch (Finset.notMem_empty _)

/-! ### Finite-level slice extraction from a finite dynamic model -/

private noncomputable def levelSeed [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (w₀ : W) (Sbox : Finset (DTLFormula P)) : ℕ → Finset W
  | 0 => {w₀}
  | k + 1 => by
      classical
      exact insert (g^[k + 1] w₀) (((levelSeed R g V w₀ Sbox k).biUnion
        (clusterExpand R g V Sbox)).image g)

private noncomputable def levelWorlds [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (w₀ : W) (Sbox : Finset (DTLFormula P)) (k : ℕ) : Finset W := by
  classical exact (levelSeed R g V w₀ Sbox k).biUnion (clusterExpand R g V Sbox)

private lemma mem_levelWorlds_orbit [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (w₀ : W) (Sbox : Finset (DTLFormula P)) (k : ℕ) :
    g^[k] w₀ ∈ levelWorlds R g V w₀ Sbox k := by
  classical
  refine Finset.mem_biUnion.mpr ⟨g^[k] w₀, ?_, mem_clusterExpand_self R g V Sbox _⟩
  cases k <;> simp [levelSeed]

private lemma mem_levelWorlds_step [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (w₀ : W) (Sbox : Finset (DTLFormula P)) {k : ℕ} {u : W}
    (hu : u ∈ levelWorlds R g V w₀ Sbox k) :
    g u ∈ levelWorlds R g V w₀ Sbox (k + 1) := by
  classical
  exact Finset.mem_biUnion.mpr ⟨g u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hu),
    mem_clusterExpand_self R g V Sbox _⟩

private lemma card_levelWorlds_le [Fintype W] (R : W → W → Prop) (g : W → W) (V : P → Set W)
    (w₀ : W) (Sbox : Finset (DTLFormula P)) (k : ℕ) :
    (levelWorlds R g V w₀ Sbox k).card ≤ levelBound Sbox.card k := by
  classical
  have hexp : ∀ u : W, (clusterExpand R g V Sbox u).card ≤ boundCard Sbox.card Sbox.card :=
    fun u ↦ (card_clusterExpand_le R g V Sbox u).trans (boundCard_mono (Nat.sub_le _ _))
  induction k with
  | zero =>
    calc (levelWorlds R g V w₀ Sbox 0).card
        ≤ (levelSeed R g V w₀ Sbox 0).card * boundCard Sbox.card Sbox.card :=
          card_biUnion_le_mul _ _ _ fun u _ ↦ hexp u
      _ = boundCard Sbox.card Sbox.card := by simp [levelSeed]
  | succ k ih =>
    have hseed : (levelSeed R g V w₀ Sbox (k + 1)).card ≤ 1 + levelBound Sbox.card k := by
      calc (levelSeed R g V w₀ Sbox (k + 1)).card
          ≤ ((levelWorlds R g V w₀ Sbox k).image g).card + 1 := Finset.card_insert_le _ _
        _ ≤ (levelWorlds R g V w₀ Sbox k).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ levelBound Sbox.card k + 1 := Nat.add_le_add_right ih 1
        _ = 1 + levelBound Sbox.card k := Nat.add_comm _ _
    exact (card_biUnion_le_mul _ _ _ fun u _ ↦ hexp u).trans (Nat.mul_le_mul_right _ hseed)

private lemma levelWorlds_witness_closed [Fintype W] {R : W → W → Prop} (hpre : IsPreorder W R)
    (g : W → W) (V : P → Set W) (w₀ : W) {Sbox : Finset (DTLFormula P)}
    (hSbox : ∀ ψ ∈ Sbox, isBoxFormula ψ = true) (k : ℕ) {v : W}
    (hv : v ∈ levelWorlds R g V w₀ Sbox k) {α : DTLFormula P} (hαS : box α ∈ Sbox)
    (hnot : ¬ (box α).KripkeSatisfies R g V v) :
    ∃ y ∈ levelWorlds R g V w₀ Sbox k, R v y ∧ ¬ α.KripkeSatisfies R g V y := by
  classical
  obtain ⟨u, hu_seed, hv_exp⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y, hy_exp, hvy, hnot_y⟩ :=
    clusterExpand_witness_closed hpre g V hSbox u v hv_exp α hαS hnot
  exact ⟨y, Finset.mem_biUnion.mpr ⟨u, hu_seed, hy_exp⟩, hvy, hnot_y⟩

end ClusterSelection

/-! ### Finite prefix encodings and König's infinity lemma -/

private structure StepRaw {P : Type*} (vs : Finset P) (s k : ℕ) where
  act : Fin (levelBound s k) → Bool
  rel : Fin (levelBound s k) → Fin (levelBound s k) → Bool
  val : {p : P // p ∈ vs} → Fin (levelBound s k) → Bool
  step : Fin (levelBound s k) → Fin (levelBound s (k + 1))

private theorem finite_stepRaw {P : Type*} (vs : Finset P) (s k : ℕ) :
    Finite (StepRaw vs s k) := by
  refine Finite.of_injective (fun r : StepRaw vs s k ↦ (r.act, r.rel, r.val, r.step)) ?_
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

private def BoundedEval {P : Type*} [DecidableEq P] {vs : Finset P} {s K : ℕ}
    (p : ∀ k : Fin (K + 1), StepRaw vs s k.val) :
    ∀ (ψ : DTLFormula P) (k : ℕ), k + ψ.circleDepth ≤ K →
      Fin (levelBound s k) → ψ.isDtlO = true → ψ.vars ⊆ vs → Prop
  | .var q, k, hk, u, _, hvars =>
      (p ⟨k, by omega⟩).val ⟨q, hvars (by simp [vars])⟩ u = true
  | .bot, _, _, _, _, _ => False
  | .imp α β, k, hk, u, hdtlO, hvars =>
      BoundedEval p α k (by simp only [circleDepth_imp] at hk; omega) u
        (by simp only [isDtlO_imp, Bool.and_eq_true] at hdtlO; exact hdtlO.1)
        (Finset.Subset.trans (by simp [vars]) hvars) →
      BoundedEval p β k (by simp only [circleDepth_imp] at hk; omega) u
        (by simp only [isDtlO_imp, Bool.and_eq_true] at hdtlO; exact hdtlO.2)
        (Finset.Subset.trans (by simp [vars]) hvars)
  | .box α, k, hk, u, hdtlO, hvars =>
      ∀ v : Fin (levelBound s k), (p ⟨k, by omega⟩).act v = true →
        (p ⟨k, by omega⟩).rel u v = true →
        BoundedEval p α k (by simpa using hk) v (by simpa using hdtlO) hvars
  | .next α, k, hk, u, hdtlO, hvars =>
      BoundedEval p α (k + 1) (by simp only [circleDepth_next] at hk; omega)
        ((p ⟨k, by omega⟩).step u) (by simpa using hdtlO) hvars
  | .henceforth _, _, _, _, hdtlO, _ => by simp at hdtlO

private lemma boundedEval_castSucc {P : Type*} [DecidableEq P] {vs : Finset P} {s K : ℕ}
    (p : ∀ k : Fin (K + 2), StepRaw vs s k.val)
    (ψ : DTLFormula P) (k : ℕ) (hk : k + ψ.circleDepth ≤ K)
    (u : Fin (levelBound s k)) (hdtlO : ψ.isDtlO = true) (hvars : ψ.vars ⊆ vs) :
    BoundedEval (fun j : Fin (K + 1) ↦ p j.castSucc) ψ k hk u hdtlO hvars ↔
      BoundedEval p ψ k (by omega) u hdtlO hvars := by
  induction ψ generalizing k u with
  | var _ | bot => rfl
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 k _ u _ _) (ih2 k _ u _ _)
  | box _ ih => exact forall_congr' fun v ↦ imp_congr Iff.rfl (imp_congr Iff.rfl (ih k _ v _ _))
  | next _ ih => exact ih (k + 1) _ ((p ⟨k, by omega⟩).step u) _ _
  | henceforth _ => simp at hdtlO

private def GoodPrefix {P : Type*} [DecidableEq P] {X : Type*} [TopologicalSpace X]
    (f : X → X) (V : P → Set X) (x₀ : X) (φ : DTLFormula P)
    (S₀ : Finset (DTLFormula P)) (s K : ℕ)
    (p : ∀ k : Fin (K + 1), StepRaw φ.vars s k.val) : Prop :=
  (∀ k : Fin (K + 1), (p k).act (zeroFin s k.val) = true ∧
    (∀ u : Fin (levelBound s k.val), (p k).act u = true → (p k).rel u u = true) ∧
    (∀ u v z : Fin (levelBound s k.val), (p k).act u = true → (p k).act v = true →
      (p k).act z = true → (p k).rel u v = true → (p k).rel v z = true →
      (p k).rel u z = true)) ∧
  (∀ (k : ℕ) (hk : k + 1 ≤ K),
    let pk := p ⟨k, by omega⟩
    let pk1 := p ⟨k + 1, by omega⟩
    pk.step (zeroFin s k) = zeroFin s (k + 1) ∧
    (∀ u : Fin (levelBound s k), pk.act u = true → pk1.act (pk.step u) = true) ∧
    (∀ u v : Fin (levelBound s k), pk.act u = true → pk.act v = true →
      pk.rel u v = true → pk1.rel (pk.step u) (pk.step v) = true)) ∧
  (∀ (k : ℕ) (hk : k + φ.circleDepth ≤ K) (ψ : DTLFormula P) (hψ : ψ ∈ S₀)
      (hdtlO : ψ.isDtlO = true) (hvars : ψ.vars ⊆ φ.vars) (hdepth : ψ.circleDepth ≤ φ.circleDepth),
    BoundedEval p ψ k (by omega) (zeroFin s k) hdtlO hvars ↔ ψ.TopSatisfies f V (f^[k] x₀))

private lemma goodPrefix_castSucc {P : Type*} [DecidableEq P] {X : Type*} [TopologicalSpace X]
    (f : X → X) (V : P → Set X) (x₀ : X) (φ : DTLFormula P)
    (S₀ : Finset (DTLFormula P)) (s K : ℕ)
    (p : ∀ k : Fin (K + 2), StepRaw φ.vars s k.val)
    (hp : GoodPrefix f V x₀ φ S₀ s (K + 1) p) :
    GoodPrefix f V x₀ φ S₀ s K (fun k ↦ p k.castSucc) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun k ↦ h1 k.castSucc, fun k hk ↦ h2 k (by omega),
    fun k hk ψ hψ hdtlO hvars hdepth ↦ ?_⟩
  rw [boundedEval_castSucc]
  exact h3 k (by omega) ψ hψ hdtlO hvars hdepth

private def snocFin {A : ℕ → Type*} {n : ℕ} (t : ∀ k : Fin n, A k.val) (a : A n) :
    ∀ k : Fin (n + 1), A k.val :=
  fun k ↦ if h : k.val < n then t ⟨k.val, h⟩ else (show n = k.val by omega) ▸ a

private lemma snocFin_lt {A : ℕ → Type*} {n : ℕ} (t : ∀ k : Fin n, A k.val) (a : A n)
    (k : Fin n) : snocFin t a k.castSucc = t k := by
  simp [snocFin, k.isLt]

private lemma snocFin_last {A : ℕ → Type*} {n : ℕ} (t : ∀ k : Fin n, A k.val) (a : A n) :
    snocFin t a ⟨n, Nat.lt_succ_self n⟩ = a := by
  simp [snocFin]

private theorem exists_seq_of_prefix_closed {A : ℕ → Type*} (hfin : ∀ k, Finite (A k))
    (Q : ∀ K : ℕ, (∀ k : Fin (K + 1), A k.val) → Prop)
    (hne : ∀ K, ∃ p, Q K p)
    (hpref : ∀ K p, Q (K + 1) p → Q K (fun k ↦ p k.castSucc)) :
    ∃ s : ∀ k : ℕ, A k, ∀ K : ℕ, Q K (fun k ↦ s k.val) := by
  have hpref_le : ∀ {K M : ℕ} (hKM : K ≤ M) {p : ∀ k : Fin (M + 1), A k.val},
      Q M p → Q K (fun k ↦ p ⟨k.val, by have := k.isLt; omega⟩) := by
    intro K M hKM
    induction hKM with
    | refl => intro p hp; exact hp
    | @step M _ ih => intro p hp; exact ih (hpref M p hp)
  let Ext : ∀ n : ℕ, (∀ k : Fin n, A k.val) → Prop :=
    fun n t ↦ ∀ (M : ℕ) (_ : n ≤ M + 1),
      ∃ p : ∀ k : Fin (M + 1), A k.val,
        Q M p ∧ ∀ k : Fin n, p ⟨k.val, by have := k.isLt; omega⟩ = t k
  have hExt0 : Ext 0 (fun k ↦ Fin.elim0 k) := fun M _ ↦ by
    obtain ⟨p, hp⟩ := hne M
    exact ⟨p, hp, fun k ↦ Fin.elim0 k⟩
  have hstep : ∀ n t, Ext n t → ∃ a : A n, Ext (n + 1) (snocFin t a) := by
    intro n t ht
    have hq : ∀ m : ℕ, ∃ p : ∀ k : Fin (n + m + 1), A k.val,
        Q (n + m) p ∧ ∀ k : Fin n, p ⟨k.val, by have := k.isLt; omega⟩ = t k :=
      fun m ↦ ht (n + m) (by omega)
    let q : ∀ m : ℕ, ∀ k : Fin (n + m + 1), A k.val := fun m ↦ (hq m).choose
    let f : ℕ → A n := fun m ↦ q m ⟨n, by omega⟩
    have : Finite (A n) := hfin n
    obtain ⟨a, hinf⟩ := Finite.exists_infinite_fiber f
    refine ⟨a, fun M hM ↦ ?_⟩
    obtain ⟨m, hfa, hm_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt (M - n)
    refine ⟨fun k : Fin (M + 1) ↦ q m ⟨k.val, by have := k.isLt; omega⟩,
      hpref_le (by omega) (hq m).choose_spec.1, fun k ↦ ?_⟩
    by_cases hk : k.val < n
    · have hk1 : snocFin t a k = t ⟨k.val, hk⟩ := by
        simpa [Fin.castSucc] using snocFin_lt t a ⟨k.val, hk⟩
      rw [hk1]; exact (hq m).choose_spec.2 ⟨k.val, hk⟩
    · have hk_val : k.val = n := by have := k.isLt; omega
      have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk_val
      subst hk_eq; rw [snocFin_last]; exact hfa
  let seq : ∀ n : ℕ, {t : ∀ k : Fin n, A k.val // Ext n t} :=
    Nat.rec ⟨fun k ↦ Fin.elim0 k, hExt0⟩ fun n prev ↦
      ⟨snocFin prev.1 (hstep n prev.1 prev.2).choose, (hstep n prev.1 prev.2).choose_spec⟩
  let s : ∀ k : ℕ, A k := fun k ↦ (seq (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have hseq_eq : ∀ n (k : Fin n), (seq n).1 k = s k.val := by
    intro n
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k
      by_cases hk : k.val < n
      · have hk1 : k = (⟨k.val, hk⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hk1]; change snocFin (seq n).1 _ (⟨k.val, hk⟩ : Fin n).castSucc = s k.val
        rw [snocFin_lt]; exact ih ⟨k.val, hk⟩
      · have hk_val : k.val = n := by have := k.isLt; omega
        have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk_val
        subst hk_eq; rfl
  refine ⟨s, fun K ↦ ?_⟩
  obtain ⟨p, hpQ, hpeq⟩ := (seq (K + 1)).2 K le_rfl
  exact (funext fun k ↦ (hpeq k).trans (hseq_eq (K + 1) k)) ▸ hpQ

/-! ### Existence of good finite prefixes via $\mathrm{DTL}_0$ finite dynamic completeness -/

private theorem exists_goodPrefix.{u, w} {P : Type u} [DecidableEq P]
    {X : Type w} [TopologicalSpace X] (f : C(X, X)) (V : P → Set X) (x₀ : X)
    (φ : DTLFormula P) (K : ℕ) :
    let S₀ := φ.subformulas.filter (fun ψ ↦ ψ.isDtlO)
    let Sbox := S₀.filter (fun ψ ↦ isBoxFormula ψ = true)
    ∃ p : ∀ k : Fin (K + 1), StepRaw φ.vars Sbox.card k.val,
      GoodPrefix f V x₀ φ S₀ Sbox.card K p := by
  classical
  intro S₀ Sbox
  let diagList : ℕ → List (DTLFormula P) := fun k ↦
    S₀.toList.map (fun ψ ↦ if ψ.TopSatisfies f V (f^[k] x₀) then ψ else ψ.neg)
  let Φ : DTLFormula P :=
    andList ((List.range (K + 1)).map fun k ↦ DTLFormula.next^[k] (andList (diagList k)))
  have hΦ_dtlO : Φ.isDtlO = true := by
    refine isDtlO_andList fun χ hχ ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hχ
    rw [isDtlO_next_iterate]
    refine isDtlO_andList fun α hα ↦ ?_
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hα
    have hψ0 : ψ.isDtlO = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hψ)).2
    split_ifs <;> simp [neg_def, hψ0]
  have hΦ_sat : Φ.TopSatisfies f V x₀ := by
    rw [topSatisfies_andList_iff]
    intro χ hχ
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hχ
    rw [topSatisfies_next_iterate, topSatisfies_andList_iff]
    intro α hα
    obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hα
    split_ifs with h <;> simpa using h
  have hΦ_cons : ¬ DtlOProvable Φ.neg := fun hprov ↦
    (topSatisfies_neg f V x₀ Φ).mp (dtlOProvable_top_sound.{u, w} hprov X f V x₀) hΦ_sat
  obtain ⟨W_M, hfinW, R_M, g_M, V_M, w_M, hpre, hmono, hsat_M⟩ :=
    dtlO_finite_dynamic_completeness hΦ_dtlO hΦ_cons
  let : Fintype W_M := Fintype.ofFinite W_M
  have hM_agree : ∀ k ≤ K, ∀ ψ ∈ S₀,
      ψ.KripkeSatisfies R_M g_M V_M (g_M^[k] w_M) ↔ ψ.TopSatisfies f V (f^[k] x₀) := by
    intro k hk ψ hψ
    have h1 := (kripkeSatisfies_andList_iff R_M g_M V_M w_M _).mp hsat_M _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
    rw [kripkeSatisfies_next_iterate, kripkeSatisfies_andList_iff] at h1
    have h2 := h1 _ (List.mem_map.mpr ⟨ψ, Finset.mem_toList.mpr hψ, rfl⟩)
    split_ifs at h2 with htop
    · exact ⟨fun _ ↦ htop, fun _ ↦ h2⟩
    · simp only [kripkeSatisfies_neg] at h2
      exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h htop⟩
  have hSbox : ∀ ψ ∈ Sbox, isBoxFormula ψ = true := fun ψ hψ ↦ (Finset.mem_filter.mp hψ).2
  let LW : ℕ → Finset W_M := levelWorlds R_M g_M V_M w_M Sbox
  have hcard : ∀ k, (LW k).card ≤ levelBound Sbox.card k :=
    card_levelWorlds_le R_M g_M V_M w_M Sbox
  have horb : ∀ k, g_M^[k] w_M ∈ LW k := mem_levelWorlds_orbit R_M g_M V_M w_M Sbox
  have hpos : ∀ k, 0 < (LW k).card := fun k ↦ Finset.card_pos.mpr ⟨g_M^[k] w_M, horb k⟩
  let e : ∀ k, {x : W_M // x ∈ LW k} ≃ Fin (LW k).card := fun k ↦
    let e₀ := (LW k).equivFinOfCardEq rfl
    e₀.trans (Equiv.swap (e₀ ⟨g_M^[k] w_M, horb k⟩) ⟨0, hpos k⟩)
  have he_orb : ∀ k, e k ⟨g_M^[k] w_M, horb k⟩ = ⟨0, hpos k⟩ := fun k ↦ by simp [e]
  have he_symm0 : ∀ k, (e k).symm ⟨0, hpos k⟩ = ⟨g_M^[k] w_M, horb k⟩ := fun k ↦ by
    rw [← he_orb k, Equiv.symm_apply_apply]
  let mkStep : ∀ k : ℕ, StepRaw φ.vars Sbox.card k := fun k ↦
    { act := fun i ↦ decide (i.val < (LW k).card)
      rel := fun i j ↦
        if hi : i.val < (LW k).card then
          if hj : j.val < (LW k).card then
            decide (R_M ((e k).symm ⟨i.val, hi⟩).1 ((e k).symm ⟨j.val, hj⟩).1)
          else false
        else false
      val := fun q i ↦
        if hi : i.val < (LW k).card then decide (((e k).symm ⟨i.val, hi⟩).1 ∈ V_M q.1) else false
      step := fun i ↦
        if hi : i.val < (LW k).card then
          Fin.castLE (hcard (k + 1)) (e (k + 1) ⟨g_M ((e k).symm ⟨i.val, hi⟩).1,
            mem_levelWorlds_step R_M g_M V_M w_M Sbox ((e k).symm ⟨i.val, hi⟩).2⟩)
        else zeroFin Sbox.card (k + 1) }
  let p : ∀ k : Fin (K + 1), StepRaw φ.vars Sbox.card k.val := fun k ↦ mkStep k.val
  have hp_act : ∀ (k : ℕ) (hk : k ≤ K) (i : Fin (levelBound Sbox.card k)),
      (p ⟨k, by omega⟩).act i = true ↔ i.val < (LW k).card := fun k _ i ↦ by simp [p, mkStep]
  have hp_rel : ∀ (k : ℕ) (hk : k ≤ K) (i j : Fin (levelBound Sbox.card k))
      (hi : i.val < (LW k).card) (hj : j.val < (LW k).card),
      (p ⟨k, by omega⟩).rel i j = true ↔
        R_M ((e k).symm ⟨i.val, hi⟩).1 ((e k).symm ⟨j.val, hj⟩).1 := fun k _ i j hi hj ↦ by
    simp [p, mkStep, hi, hj]
  have hp_step_lt : ∀ (k : ℕ) (hk : k ≤ K) (i : Fin (levelBound Sbox.card k))
      (hi : i.val < (LW k).card), ((p ⟨k, by omega⟩).step i).val < (LW (k + 1)).card :=
    fun k _ i hi ↦ by
      simp only [p, mkStep, hi, ↓reduceDIte, Fin.val_castLE]; exact (e (k + 1) _).isLt
  have hp_step_world : ∀ (k : ℕ) (hk : k ≤ K) (i : Fin (levelBound Sbox.card k))
      (hi : i.val < (LW k).card),
      ((e (k + 1)).symm ⟨((p ⟨k, by omega⟩).step i).val, hp_step_lt k hk i hi⟩).1 =
        g_M ((e k).symm ⟨i.val, hi⟩).1 := fun k hk i hi ↦ by
    have hval : (⟨((p ⟨k, by omega⟩).step i).val, hp_step_lt k hk i hi⟩ : Fin (LW (k + 1)).card) =
        e (k + 1) ⟨g_M ((e k).symm ⟨i.val, hi⟩).1,
          mem_levelWorlds_step R_M g_M V_M w_M Sbox ((e k).symm ⟨i.val, hi⟩).2⟩ := by
      ext; simp [p, mkStep, hi]
    rw [hval, Equiv.symm_apply_apply]
  have hEval : ∀ (ψ : DTLFormula P) (k : ℕ) (hk : k + ψ.circleDepth ≤ K)
      (hψS : ψ ∈ S₀) (hdtlO : ψ.isDtlO = true) (hvars : ψ.vars ⊆ φ.vars)
      (i : Fin (levelBound Sbox.card k)) (hi : i.val < (LW k).card),
      BoundedEval p ψ k hk i hdtlO hvars ↔
        ψ.KripkeSatisfies R_M g_M V_M ((e k).symm ⟨i.val, hi⟩).1 := by
    intro ψ
    induction ψ with
    | var q => intro k _ _ _ _ i hi; simp [BoundedEval, p, mkStep, hi]
    | bot => intro _ _ _ _ _ _ _; simp [BoundedEval]
    | imp α β ih1 ih2 =>
      intro k hk hψS hdtlO hvars i hi
      have hψ_sub := (Finset.mem_filter.mp hψS).1
      simp only [isDtlO_imp, Bool.and_eq_true] at hdtlO
      have hαS : α ∈ S₀ := Finset.mem_filter.mpr ⟨mem_subformulas_trans (by simp) hψ_sub, hdtlO.1⟩
      have hβS : β ∈ S₀ := Finset.mem_filter.mpr ⟨mem_subformulas_trans (by simp) hψ_sub, hdtlO.2⟩
      simp only [BoundedEval, kripkeSatisfies_imp]
      exact imp_congr (ih1 k _ hαS _ _ i hi) (ih2 k _ hβS _ _ i hi)
    | box α ih =>
      intro k hk hψS hdtlO hvars i hi
      have hψ_sub := (Finset.mem_filter.mp hψS).1
      have hαS : α ∈ S₀ :=
        Finset.mem_filter.mpr ⟨mem_subformulas_trans (by simp) hψ_sub, by simpa using hdtlO⟩
      have hbox_mem : box α ∈ Sbox := Finset.mem_filter.mpr ⟨hψS, rfl⟩
      simp only [BoundedEval]
      constructor
      · intro h; by_contra hnot
        obtain ⟨y, hy_mem, hvy, hnot_y⟩ := levelWorlds_witness_closed hpre g_M V_M w_M hSbox k
          ((e k).symm ⟨i.val, hi⟩).2 hbox_mem hnot
        let j₀ : Fin (LW k).card := e k ⟨y, hy_mem⟩
        let j : Fin (levelBound Sbox.card k) := Fin.castLE (hcard k) j₀
        have hj : j.val < (LW k).card := j₀.isLt
        have hej : (e k).symm ⟨j.val, hj⟩ = ⟨y, hy_mem⟩ :=
          Equiv.symm_apply_apply (e k) ⟨y, hy_mem⟩
        have hsat_y := (ih k _ hαS _ _ j hj).mp (h j ((hp_act k (by omega) j).mpr hj)
          ((hp_rel k (by omega) i j hi hj).mpr (by rw [hej]; exact hvy)))
        rw [hej] at hsat_y; exact hnot_y hsat_y
      · intro hsat v hact_v hrel_iv
        have hv := (hp_act k (by omega) v).mp hact_v
        exact (ih k _ hαS _ _ v hv).mpr (hsat _ ((hp_rel k (by omega) i v hi hv).mp hrel_iv))
    | next α ih =>
      intro k hk hψS hdtlO hvars i hi
      have hαS : α ∈ S₀ := Finset.mem_filter.mpr
        ⟨mem_subformulas_trans (by simp) (Finset.mem_filter.mp hψS).1, by simpa using hdtlO⟩
      refine (ih (k + 1) _ hαS _ _ ((p ⟨k, by omega⟩).step i)
        (hp_step_lt k (by omega) i hi)).trans ?_
      rw [hp_step_world k (by omega) i hi, kripkeSatisfies_next]
    | henceforth _ => intro _ _ _ hdtlO; simp at hdtlO
  refine ⟨p, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(hp_act k.val (by omega) _).mpr (hpos k.val), fun u hu ↦ ?_,
      fun u v z hu hv hz h1 h2 ↦ ?_⟩
    · have hu' := (hp_act k.val (by omega) u).mp hu
      exact (hp_rel k.val (by omega) u u hu' hu').mpr (hpre.refl _)
    · have hu' := (hp_act k.val (by omega) u).mp hu
      have hv' := (hp_act k.val (by omega) v).mp hv
      have hz' := (hp_act k.val (by omega) z).mp hz
      exact (hp_rel k.val (by omega) u z hu' hz').mpr
        (hpre.trans _ _ _ ((hp_rel k.val (by omega) u v hu' hv').mp h1)
          ((hp_rel k.val (by omega) v z hv' hz').mp h2))
  · intro k hk
    refine ⟨?_, fun u hu ↦ ?_, fun u v hu hv huv ↦ ?_⟩
    · apply Fin.ext
      have h0 : (zeroFin Sbox.card k).val < (LW k).card := hpos k
      have hstep_val : ((p ⟨k, by omega⟩).step (zeroFin Sbox.card k)).val =
          (e (k + 1) ⟨g_M ((e k).symm ⟨0, hpos k⟩).1,
            mem_levelWorlds_step R_M g_M V_M w_M Sbox ((e k).symm ⟨0, hpos k⟩).2⟩).val := by
        dsimp only [p, mkStep]; rw [dite_eq_left_of_eq_true (eq_true h0), Fin.val_castLE]; rfl
      rw [hstep_val]
      have hiter : g_M ((e k).symm ⟨0, hpos k⟩).1 = g_M^[k + 1] w_M := by
        rw [he_symm0 k, ← Function.iterate_succ_apply' g_M k w_M]
      have hsub : (⟨g_M ((e k).symm ⟨0, hpos k⟩).1,
          mem_levelWorlds_step R_M g_M V_M w_M Sbox ((e k).symm ⟨0, hpos k⟩).2⟩ :
          {x : W_M // x ∈ LW (k + 1)}) = ⟨g_M^[k + 1] w_M, horb (k + 1)⟩ := Subtype.ext hiter
      rw [hsub, he_orb (k + 1)]; rfl
    · exact (hp_act (k + 1) (by omega) _).mpr
        (hp_step_lt k (by omega) u ((hp_act k (by omega) u).mp hu))
    · have hu' := (hp_act k (by omega) u).mp hu
      have hv' := (hp_act k (by omega) v).mp hv
      refine (hp_rel (k + 1) (by omega) _ _ (hp_step_lt k (by omega) u hu')
        (hp_step_lt k (by omega) v hv')).mpr ?_
      rw [hp_step_world k (by omega) u hu', hp_step_world k (by omega) v hv']
      exact hmono _ _ ((hp_rel k (by omega) u v hu' hv').mp huv)
  · intro k hk ψ hψ hdtlO hvars hdepth
    rw [hEval ψ k (by omega) hψ hdtlO hvars (zeroFin Sbox.card k) (hpos k)]
    change ψ.KripkeSatisfies R_M g_M V_M ((e k).symm ⟨0, hpos k⟩).1 ↔ _
    rw [he_symm0 k]
    exact hM_agree k (by omega) ψ hψ

/-! ### Limit locally finite dynamic model and $\mathrm{DTL}_1$ truth lemma -/

private theorem dtl1_locallyFiniteKripkeSatisfiable_of_topSatisfiable.{u, w, v}
    {P : Type u} {φ : DTLFormula P} (hdtl1 : φ.isDtl1 = true)
    (htop : φ.TopSatisfiable.{u, w}) :
    φ.LocallyFiniteKripkeSatisfiable.{u, v} := by
  classical
  obtain ⟨X, _, f, V, x₀, hsat⟩ := htop
  let S₀ : Finset (DTLFormula P) := φ.subformulas.filter (fun ψ ↦ ψ.isDtlO)
  let Sbox : Finset (DTLFormula P) := S₀.filter (fun ψ ↦ isBoxFormula ψ = true)
  let s : ℕ := Sbox.card
  obtain ⟨seq, hgood⟩ := exists_seq_of_prefix_closed
    (fun k ↦ finite_stepRaw φ.vars s k)
    (fun K p ↦ GoodPrefix f V x₀ φ S₀ s K p)
    (fun K ↦ exists_goodPrefix.{u, w} f V x₀ φ K)
    (fun K p hp ↦ goodPrefix_castSucc f V x₀ φ S₀ s K p hp)
  have hact0 : ∀ k, (seq k).act (zeroFin s k) = true := fun k ↦
    ((hgood k).1 ⟨k, Nat.lt_succ_self k⟩).1
  have hrefl : ∀ k u, (seq k).act u = true → (seq k).rel u u = true := fun k u hu ↦
    ((hgood k).1 ⟨k, Nat.lt_succ_self k⟩).2.1 u hu
  have htrans : ∀ k u v z, (seq k).act u = true → (seq k).act v = true →
      (seq k).act z = true → (seq k).rel u v = true → (seq k).rel v z = true →
      (seq k).rel u z = true := fun k ↦ ((hgood k).1 ⟨k, Nat.lt_succ_self k⟩).2.2
  have hstep0 : ∀ k, (seq k).step (zeroFin s k) = zeroFin s (k + 1) := fun k ↦
    ((hgood (k + 1)).2.1 k le_rfl).1
  have hstep_act : ∀ k u, (seq k).act u = true → (seq (k + 1)).act ((seq k).step u) = true :=
    fun k ↦ ((hgood (k + 1)).2.1 k le_rfl).2.1
  have hstep_rel : ∀ k u v, (seq k).act u = true → (seq k).act v = true →
      (seq k).rel u v = true → (seq (k + 1)).rel ((seq k).step u) ((seq k).step v) = true :=
    fun k ↦ ((hgood (k + 1)).2.1 k le_rfl).2.2
  let W_inf : Type 0 := (k : ℕ) × {u : Fin (levelBound s k) // (seq k).act u = true}
  let R_inf : W_inf → W_inf → Prop := fun a b ↦
    ∃ h : a.1 = b.1, (seq b.1).rel (h ▸ a.2.1) b.2.1 = true
  let g_inf : W_inf → W_inf := fun a ↦
    ⟨a.1 + 1, ⟨(seq a.1).step a.2.1, hstep_act a.1 a.2.1 a.2.2⟩⟩
  let V_inf : P → Set W_inf := fun q ↦
    {a | ∃ hq : q ∈ φ.vars, (seq a.1).val ⟨q, hq⟩ a.2.1 = true}
  let w₀_inf : W_inf := ⟨0, ⟨zeroFin s 0, hact0 0⟩⟩
  have hpre_inf : IsPreorder W_inf R_inf :=
    { refl := fun a ↦ ⟨rfl, hrefl a.1 a.2.1 a.2.2⟩
      trans := by
        rintro ⟨k₁, ⟨u₁, hu₁⟩⟩ ⟨k₂, ⟨u₂, hu₂⟩⟩ ⟨k₃, ⟨u₃, hu₃⟩⟩ ⟨h₁₂, r₁₂⟩ ⟨h₂₃, r₂₃⟩
        dsimp only at h₁₂ h₂₃ r₁₂ r₂₃; subst h₁₂; subst h₂₃
        exact ⟨rfl, htrans k₁ u₁ u₂ u₃ hu₁ hu₂ hu₃ r₁₂ r₂₃⟩ }
  have hmono_inf : ∀ a b, R_inf a b → R_inf (g_inf a) (g_inf b) := by
    rintro ⟨k₁, ⟨u₁, hu₁⟩⟩ ⟨k₂, ⟨u₂, hu₂⟩⟩ ⟨h₁₂, r₁₂⟩
    dsimp only at h₁₂ r₁₂; subst h₁₂
    exact ⟨rfl, hstep_rel k₁ u₁ u₂ hu₁ hu₂ r₁₂⟩
  have hlf_inf : IsLocallyFinite R_inf := by
    rintro ⟨k, ⟨u, hu⟩⟩
    refine (Set.finite_range (fun v : {v : Fin (levelBound s k) // (seq k).act v = true} ↦
      (⟨k, v⟩ : W_inf))).subset ?_
    rintro ⟨k', v⟩ ⟨hk, _⟩; dsimp only at hk; subst hk; exact ⟨v, rfl⟩
  have hiter_inf : ∀ k : ℕ, g_inf^[k] w₀_inf = ⟨k, ⟨zeroFin s k, hact0 k⟩⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hstep0 k)))
  have hBounded_eq : ∀ (ψ : DTLFormula P) (K k : ℕ) (hk : k + ψ.circleDepth ≤ K)
      (u : Fin (levelBound s k)) (hu : (seq k).act u = true)
      (hdtlO : ψ.isDtlO = true) (hvars : ψ.vars ⊆ φ.vars),
      BoundedEval (fun j : Fin (K + 1) ↦ seq j.val) ψ k hk u hdtlO hvars ↔
        ψ.KripkeSatisfies R_inf g_inf V_inf ⟨k, ⟨u, hu⟩⟩ := by
    intro ψ
    induction ψ with
    | var q =>
      intro K k hk u hu _ hvars
      have hq : q ∈ φ.vars := hvars (by simp [vars])
      simp [BoundedEval, V_inf, hq]
    | bot => intro _ _ _ _ _ _ _; simp [BoundedEval]
    | imp _ _ ih1 ih2 =>
      intro K k _ u hu _ _
      simp only [BoundedEval, kripkeSatisfies_imp]
      exact imp_congr (ih1 K k _ u hu _ _) (ih2 K k _ u hu _ _)
    | box _ ih =>
      intro K k _ u hu _ _
      simp only [BoundedEval, kripkeSatisfies_box]
      exact ⟨fun h ⟨k', ⟨v, hv⟩⟩ ⟨hk', hr⟩ ↦ by
          dsimp only at hk' hr; subst hk'; exact (ih K k _ v hv _ _).mp (h v hv hr),
        fun h v hv hr ↦ (ih K k _ v hv _ _).mpr (h ⟨k, ⟨v, hv⟩⟩ ⟨rfl, hr⟩)⟩
    | next _ ih =>
      intro K k _ u hu _ _
      exact ih K (k + 1) _ ((seq k).step u) (hstep_act k u hu) _ _
    | henceforth _ => intro _ _ _ _ _ hdtlO; simp at hdtlO
  have hS0_agree : ∀ (k : ℕ) (ψ : DTLFormula P), ψ ∈ S₀ →
      (ψ.KripkeSatisfies R_inf g_inf V_inf (g_inf^[k] w₀_inf) ↔ ψ.TopSatisfies f V (f^[k] x₀)) := by
    intro k ψ hψ
    have hψ_sub : ψ ∈ φ.subformulas := (Finset.mem_filter.mp hψ).1
    have hψ_dtlO : ψ.isDtlO = true := (Finset.mem_filter.mp hψ).2
    have hψ_vars : ψ.vars ⊆ φ.vars := vars_subset_of_mem_subformulas hψ_sub
    have hψ_depth : ψ.circleDepth ≤ φ.circleDepth := circleDepth_le_of_mem_subformulas hψ_sub
    rw [hiter_inf k,
      ← hBounded_eq ψ (k + φ.circleDepth) k (by omega) (zeroFin s k) (hact0 k) hψ_dtlO hψ_vars]
    exact (hgood (k + φ.circleDepth)).2.2 k le_rfl ψ hψ hψ_dtlO hψ_vars hψ_depth
  have htruth : ∀ (ψ : DTLFormula P), ψ ∈ φ.subformulas → ∀ k : ℕ,
      ψ.KripkeSatisfies R_inf g_inf V_inf (g_inf^[k] w₀_inf) ↔ ψ.TopSatisfies f V (f^[k] x₀) := by
    intro ψ
    induction ψ with
    | var p => intro hψ k; exact hS0_agree k (var p) (Finset.mem_filter.mpr ⟨hψ, rfl⟩)
    | bot => intro _ k; simp
    | imp _ _ ih1 ih2 =>
      intro hψ k
      simp only [kripkeSatisfies_imp, topSatisfies_imp]
      exact imp_congr (ih1 (mem_subformulas_trans (by simp) hψ) k)
        (ih2 (mem_subformulas_trans (by simp) hψ) k)
    | box α _ =>
      intro hψ k
      have hα_dtlO : α.isDtlO = true := by
        simpa [isDtl1_box] using isDtl1_of_mem_subformulas hdtl1 hψ
      exact hS0_agree k (box α) (Finset.mem_filter.mpr ⟨hψ, by simpa using hα_dtlO⟩)
    | next _ ih =>
      intro hψ k
      simp only [kripkeSatisfies_next, topSatisfies_next, ← Function.iterate_succ_apply']
      exact ih (mem_subformulas_trans (by simp) hψ) (k + 1)
    | henceforth _ ih =>
      intro hψ k
      simp only [kripkeSatisfies_henceforth, topSatisfies_henceforth]
      refine forall_congr' fun n ↦ ?_
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact ih (mem_subformulas_trans (by simp) hψ) (n + k)
  have hsat_inf : φ.LocallyFiniteKripkeSatisfiable.{u, 0} :=
    ⟨W_inf, R_inf, g_inf, V_inf, w₀_inf, hpre_inf, hmono_inf, hlf_inf,
      (htruth φ (self_mem_subformulas φ) 0).mpr hsat⟩
  exact hsat_inf.ulift.{u, v, 0}

/-! ### Locally finite dynamic Kripke completeness for $\mathrm{DTL}_1$ -/

/-- A $\mathrm{DTL}_1$ formula is topologically satisfiable in universe `w` if and only if it is
satisfiable in a locally finite dynamic preorder Kripke model in universe `v`. -/
theorem dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable.{u, w, v}
    {P : Type u} {φ : DTLFormula P} (hdtl1 : φ.isDtl1 = true) :
    φ.TopSatisfiable.{u, w} ↔ φ.LocallyFiniteKripkeSatisfiable.{u, v} :=
  ⟨dtl1_locallyFiniteKripkeSatisfiable_of_topSatisfiable.{u, w, v} hdtl1, fun hlf ↦
    (dtl1_locallyFiniteKripkeSatisfiable_of_topSatisfiable.{u, v, w} hdtl1
      hlf.topSatisfiable).topSatisfiable⟩

/-- Unconditional proof of the Konev–Kontchakov–Wolter–Zakharyaschev locally finite dynamic
preorder Kripke completeness theorem for $\mathrm{DTL}_1$. -/
theorem dtl1LocallyFiniteKripkeHypothesis_holds.{u, w} :
    DTLFormula.Dtl1LocallyFiniteKripkeHypothesis.{u, w} :=
  fun _ hdtl1 ↦ dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable.{u, w, w} hdtl1

end DTLFormula
