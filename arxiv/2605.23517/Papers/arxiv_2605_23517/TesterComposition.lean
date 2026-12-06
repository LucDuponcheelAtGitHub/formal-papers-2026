module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_23517.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition with a Continuous Assignment Tester (Section 3, Lemma 6)

This module formalizes the Dinur–Reingold-style composition of a constraint graph with a
continuous assignment tester (`composeGraph`, `assignment_tester_composition`,
**Lemma 6 / `lem:composition`**, `main.tex` L356–388) together with its restricted-alphabet
soundness refinement (`assignment_tester_composition_restricted`, used for Lemma 24).
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.PCP
open scoped BigOperators

/-- Vertex type of the composed graph `G'` in Lemma 6 (`main.tex` L367):
`u_i` (`V × Fin k`), edge auxiliary vertices `e_j` (`E × Fin m`), and local test vertices `t_{e,r}`
(`E × Fin R`). -/
abbrev ComposedVertex (V E : Type*) (k m R : ℕ) : Type _ :=
  (V × Fin k) ⊕ (E × Fin m) ⊕ (E × Fin R)

/-- Edge type of the composed graph `G'` in Lemma 6 (`main.tex` L369–371): for each `(e, r)`, one
self-loop `none` checking `T.testSet (cEdge e) r` on `t_{e,r}`, and `ℓ` equality edges `some j`
checking `(B t_{e,r}) j = (B target) 0`. -/
abbrev ComposedEdge (E : Type*) (R ℓ : ℕ) : Type _ :=
  E × Fin R × Option (Fin ℓ)

theorem card_composedEdge (E : Type*) [Fintype E] (R ℓ : ℕ) :
    Fintype.card (ComposedEdge E R ℓ) = (ℓ + 1) * R * Fintype.card E := by
  simp only [ComposedEdge, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

/-- Resolve a window index `idx : Fin (2 * k + m)` on edge `e = (u, v)` to the corresponding
codeword or edge-auxiliary vertex in `ComposedVertex V E k m R`. -/
@[expose]
def composedTarget {V E : Type*} {k m R : ℕ} (u v : V) (e : E)
    (idx : Fin (2 * k + m)) : ComposedVertex V E k m R :=
  if h1 : idx.1 < k then .inl (u, ⟨idx.1, h1⟩)
  else if h2 : idx.1 < 2 * k then .inl (v, ⟨idx.1 - k, by omega⟩)
  else .inr (.inl (e, ⟨idx.1 - 2 * k, by omega⟩))

/-- Composed constraint graph `G'` over alphabet `Fin ℓ → Γ` (`main.tex` L367–372). -/
@[expose]
def composeGraph {V E A Γ CIdx : Type*} {ℓ : ℕ} {evalC : CIdx → A → A → Prop}
    {D : Set ((Fin ℓ → Γ) → Prop)}
    (G : ConstraintGraph V E A) (cEdge : E → CIdx)
    (T : AssignmentTester A Γ CIdx evalC D) :
    ConstraintGraph (ComposedVertex V E T.k T.m T.R) (ComposedEdge E T.R ℓ) (Fin ℓ → Γ) where
  src er := .inr (.inr (er.1, er.2.1))
  dst er :=
    match er.2.2 with
    | none => .inr (.inr (er.1, er.2.1))
    | some j => composedTarget (G.src er.1) (G.dst er.1) er.1 (T.query (cEdge er.1) er.2.1 j)
  rel er x y :=
    match er.2.2 with
    | none => x ∈ T.testSet (cEdge er.1) er.2.1
    | some j => x j = y ⟨0, T.hℓ⟩

/-- Two-coordinate equality predicate on `Fin (2 * ℓ) → Γ` (`z 0 = z 1`). -/
@[expose]
def pairEqConstraint (Γ : Type*) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (Fin (2 * ℓ) → Γ) → Prop :=
  fun z ↦ z ⟨0, by omega⟩ = z ⟨1, by omega⟩

private lemma composeGraph_sound_of_decode {V E A Γ CIdx : Type*} [Fintype E] {ℓ : ℕ}
    {evalC : CIdx → A → A → Prop} {D : Set ((Fin ℓ → Γ) → Prop)}
    (G : ConstraintGraph V E A) (cEdge : E → CIdx)
    (hc : ∀ e : E, ∀ x y : A, G.rel e x y ↔ evalC (cEdge e) x y)
    (T : AssignmentTester A Γ CIdx evalC D)
    (a₀ : A) (B : ComposedVertex V E T.k T.m T.R → (Fin ℓ → Γ)) :
    ∃ σ : V → A,
      (∀ u : V, σ u = a₀ ∨
        (tupleDiffCount (fun i ↦ B (.inl (u, i)) ⟨0, T.hℓ⟩) (T.encode (σ u)) : ℝ) <
          (T.δ / 2) * (T.k : ℝ)) ∧
      (T.ζ / ((ℓ : ℝ) + 1)) * G.unsatFrac σ ≤ (composeGraph G cEdge T).unsatFrac B := by
  classical
  let β : V → Fin T.k → Γ := fun u i ↦ B (.inl (u, i)) ⟨0, T.hℓ⟩
  let γ : E → Fin T.m → Γ := fun e j ↦ B (.inr (.inl (e, j))) ⟨0, T.hℓ⟩
  let Close (u : V) (x : A) : Prop :=
    (tupleDiffCount (β u) (T.encode x) : ℝ) < (T.δ / 2) * (T.k : ℝ)
  have hClose_unique {u : V} {x y : A} (hx : Close u x) (hy : Close u y) : x = y := by
    by_contra hxy
    have hdist := T.dist_encode x y hxy
    have htri : (tupleDiffCount (T.encode x) (T.encode y) : ℝ) ≤
        (tupleDiffCount (β u) (T.encode x) : ℝ) + (tupleDiffCount (β u) (T.encode y) : ℝ) := by
      rw [tupleDiffCount_comm (β u) (T.encode x)]
      exact_mod_cast tupleDiffCount_triangle (T.encode x) (β u) (T.encode y)
    linarith
  let σ : V → A := fun u ↦ if h : ∃ x : A, Close u x then h.choose else a₀
  have hσ_eq {u : V} {x : A} (hx : Close u x) : σ u = x := by
    have hex : ∃ y : A, Close u y := ⟨x, hx⟩
    have hd : σ u = hex.choose := dite_eq_left hex
    exact hd.trans (hClose_unique hex.choose_spec hx)
  refine ⟨σ, fun u ↦ ?_, ?_⟩
  · by_cases hex : ∃ x : A, Close u x
    · exact Or.inr (by dsimp only [σ]; rw [dite_eq_left hex]; exact hex.choose_spec)
    · exact Or.inl (by dsimp only [σ]; exact dite_eq_right hex)
  · by_cases hE0 : Fintype.card E = 0
    · have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE0
      have h0 : G.unsatFrac σ = 0 := by simp [ConstraintGraph.unsatFrac]
      rw [h0, mul_zero]
      exact (composeGraph G cEdge T).unsatFrac_nonneg B
    have hE_pos : 0 < Fintype.card E := Nat.pos_of_ne_zero hE0
    let G' := composeGraph G cEdge T
    have htarget_val (e : E) (idx : Fin (2 * T.k + T.m)) :
        B (composedTarget (G.src e) (G.dst e) e idx) ⟨0, T.hℓ⟩ =
          concatThree (β (G.src e)) (β (G.dst e)) (γ e) idx := by
      rw [concatThree_eq_dite]; unfold composedTarget; split_ifs <;> rfl
    have hbad_edge (e : E) (he : e ∈ G.unsatEdges σ) :
        T.ζ * (T.R : ℝ) <
          ((Finset.univ.filter fun r : Fin T.R ↦
            ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B).card : ℝ) := by
      by_contra hle; push Not at hle
      let GoodR : Finset (Fin T.R) := Finset.univ.filter fun r : Fin T.R ↦
        ¬ ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T.R)))
        (p := fun r : Fin T.R ↦ ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hpartR : ((Finset.univ.filter fun r : Fin T.R ↦
          ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B).card : ℝ) + (GoodR.card : ℝ) =
          (T.R : ℝ) := by exact_mod_cast hpart
      have hGood_sub : GoodR ⊆ Finset.univ.filter fun r : Fin T.R ↦
          (fun j ↦ concatThree (β (G.src e)) (β (G.dst e)) (γ e)
            (T.query (cEdge e) r j)) ∈ T.testSet (cEdge e) r := by
        intro r hr
        have hall : ∀ o : Option (Fin ℓ), G'.Satisfies B (e, r, o) := by
          intro o; by_contra hns
          exact (Finset.mem_filter.mp hr).2 ⟨o, ConstraintGraph.mem_unsatEdges.mpr hns⟩
        have hloop : B (.inr (.inr (e, r))) ∈ T.testSet (cEdge e) r := hall none
        have heq_fn : (fun j : Fin ℓ ↦ concatThree (β (G.src e)) (β (G.dst e)) (γ e)
            (T.query (cEdge e) r j)) = B (.inr (.inr (e, r))) := funext fun j ↦ by
          have hj : B (.inr (.inr (e, r))) j =
              B (composedTarget (G.src e) (G.dst e) e (T.query (cEdge e) r j)) ⟨0, T.hℓ⟩ :=
            hall (some j)
          rw [hj, htarget_val]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_fn.symm ▸ hloop⟩
      have hcnt : (1 - T.ζ) * (T.R : ℝ) ≤
          (countFin (fun r : Fin T.R ↦
            (fun j ↦ concatThree (β (G.src e)) (β (G.dst e)) (γ e)
              (T.query (cEdge e) r j)) ∈ T.testSet (cEdge e) r) : ℝ) := by
        rw [countFin_eq_card_filter]
        have hsubR : (GoodR.card : ℝ) ≤
            ((Finset.univ.filter fun r : Fin T.R ↦
              (fun j ↦ concatThree (β (G.src e)) (β (G.dst e)) (γ e)
                (T.query (cEdge e) r j)) ∈ T.testSet (cEdge e) r).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hGood_sub
        linarith
      obtain ⟨x, y, hxy, hx, hy⟩ := T.sound (cEdge e) (β (G.src e)) (β (G.dst e)) (γ e) hcnt
      have hsat : G.Satisfies σ e := by
        change G.rel e (σ (G.src e)) (σ (G.dst e))
        rw [hσ_eq hx, hσ_eq hy, hc e x y]; exact hxy
      exact (ConstraintGraph.mem_unsatEdges.mp he) hsat
    have hsum_unsat : T.ζ * (T.R : ℝ) * ((G.unsatEdges σ).card : ℝ) ≤
        ((G'.unsatEdges B).card : ℝ) := by
      let BadPair : Finset (E × Fin T.R) := (G.unsatEdges σ).biUnion fun e ↦
        (Finset.univ.filter fun r : Fin T.R ↦
          ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B).map
          ⟨fun r ↦ (e, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hBad_card : BadPair.card = ∑ e ∈ G.unsatEdges σ,
          (Finset.univ.filter fun r : Fin T.R ↦
            ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B).card := by
        rw [Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hBad_le : BadPair.card ≤ (G'.unsatEdges B).card := by
        let pickEdge : E × Fin T.R → ComposedEdge E T.R ℓ := fun p ↦
          if h : ∃ o : Option (Fin ℓ), (p.1, p.2, o) ∈ G'.unsatEdges B then
            (p.1, p.2, h.choose)
          else (p.1, p.2, none)
        refine Finset.card_le_card_of_injOn pickEdge (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        · rcases Finset.mem_biUnion.mp hp with ⟨e, _, hm⟩
          rcases Finset.mem_map.mp hm with ⟨r, hr, rfl⟩
          have hex : ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B :=
            (Finset.mem_filter.mp hr).2
          change (if h : ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B then
            (e, r, h.choose) else (e, r, none)) ∈ G'.unsatEdges B
          rw [dite_eq_left hex]; exact hex.choose_spec
        · have h1 : (pickEdge p₁).1 = (pickEdge p₂).1 := congrArg Prod.fst h
          have h2 : (pickEdge p₁).2.1 = (pickEdge p₂).2.1 := congrArg (fun q ↦ q.2.1) h
          have fst_eq (p : E × Fin T.R) : (pickEdge p).1 = p.1 := by
            dsimp [pickEdge]; split_ifs <;> rfl
          have snd_eq (p : E × Fin T.R) : (pickEdge p).2.1 = p.2 := by
            dsimp [pickEdge]; split_ifs <;> rfl
          rw [fst_eq, fst_eq] at h1; rw [snd_eq, snd_eq] at h2
          exact Prod.ext h1 h2
      calc T.ζ * (T.R : ℝ) * ((G.unsatEdges σ).card : ℝ)
          = ∑ _e ∈ G.unsatEdges σ, T.ζ * (T.R : ℝ) := by simp [mul_comm]
        _ ≤ ∑ e ∈ G.unsatEdges σ,
              ((Finset.univ.filter fun r : Fin T.R ↦
                ∃ o : Option (Fin ℓ), (e, r, o) ∈ G'.unsatEdges B).card : ℝ) :=
            Finset.sum_le_sum fun e he ↦ (hbad_edge e he).le
        _ = (BadPair.card : ℝ) := by rw [hBad_card]; push_cast; rfl
        _ ≤ ((G'.unsatEdges B).card : ℝ) := by exact_mod_cast hBad_le
    change (T.ζ / ((ℓ : ℝ) + 1)) * (((G.unsatEdges σ).card : ℝ) / (Fintype.card E : ℝ)) ≤
      ((G'.unsatEdges B).card : ℝ) / (Fintype.card (ComposedEdge E T.R ℓ) : ℝ)
    rw [card_composedEdge, div_mul_div_comm,
      show (((ℓ + 1) * T.R * Fintype.card E : ℕ) : ℝ) =
        ((ℓ : ℝ) + 1) * (T.R : ℝ) * (Fintype.card E : ℝ) by push_cast; ring]
    have hRpos : (0 : ℝ) < (T.R : ℝ) := Nat.cast_pos.mpr T.hR
    have hEpos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr hE_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc T.ζ * ((G.unsatEdges σ).card : ℝ) * (((ℓ : ℝ) + 1) * (T.R : ℝ) * (Fintype.card E : ℝ))
        = (T.ζ * (T.R : ℝ) * ((G.unsatEdges σ).card : ℝ)) *
            (((ℓ : ℝ) + 1) * (Fintype.card E : ℝ)) := by ring
      _ ≤ ((G'.unsatEdges B).card : ℝ) * (((ℓ : ℝ) + 1) * (Fintype.card E : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_unsat (by positivity)
      _ = ((G'.unsatEdges B).card : ℝ) * (((ℓ : ℝ) + 1) * (Fintype.card E : ℝ)) := rfl

private lemma composeGraph_unsatVal_eq_zero {V E A Γ CIdx : Type*} [Fintype E] [Nonempty A]
    {ℓ : ℕ} {evalC : CIdx → A → A → Prop} {D : Set ((Fin ℓ → Γ) → Prop)}
    (G : ConstraintGraph V E A) (cEdge : E → CIdx)
    (hc : ∀ e : E, ∀ x y : A, G.rel e x y ↔ evalC (cEdge e) x y)
    (T : AssignmentTester A Γ CIdx evalC D)
    (h0 : G.unsatVal = 0) : (composeGraph G cEdge T).unsatVal = 0 := by
  obtain ⟨σ, hsat⟩ := G.unsatVal_eq_zero_iff.mp h0
  have haux (e : E) : ∃ aux : Fin T.m → Γ, ∀ r : Fin T.R,
      (fun j ↦ concatThree (T.encode (σ (G.src e))) (T.encode (σ (G.dst e))) aux
        (T.query (cEdge e) r j)) ∈ T.testSet (cEdge e) r :=
    T.complete (cEdge e) (σ (G.src e)) (σ (G.dst e)) ((hc e _ _).mp (hsat e))
  choose aux haux_pass using haux
  let B : ComposedVertex V E T.k T.m T.R → (Fin ℓ → Γ)
    | .inl (u, i) => fun _ ↦ T.encode (σ u) i
    | .inr (.inl (e, j)) => fun _ ↦ aux e j
    | .inr (.inr (e, r)) => fun j ↦
        concatThree (T.encode (σ (G.src e))) (T.encode (σ (G.dst e))) (aux e)
          (T.query (cEdge e) r j)
  have : Nonempty (Fin ℓ → Γ) :=
    ⟨fun _ ↦ T.encode (Classical.arbitrary A) ⟨0, T.hk⟩⟩
  refine (composeGraph G cEdge T).unsatVal_eq_zero_iff.mpr ⟨B, fun ⟨e, r, o⟩ ↦ ?_⟩
  cases o with
  | none => exact haux_pass e r
  | some j =>
    change concatThree (T.encode (σ (G.src e))) (T.encode (σ (G.dst e))) (aux e)
        (T.query (cEdge e) r j) =
      B (composedTarget (G.src e) (G.dst e) e (T.query (cEdge e) r j)) ⟨0, T.hℓ⟩
    rw [concatThree_eq_dite]; unfold composedTarget; split_ifs <;> rfl

theorem composedTarget_of_lt_left {V E : Type*} {k m R : ℕ} (u v : V) (e : E)
    {idx : Fin (2 * k + m)} (h : idx.1 < k) :
    composedTarget (R := R) u v e idx = .inl (u, ⟨idx.1, h⟩) := by
  simp [composedTarget, h]

theorem composedTarget_of_lt_mid {V E : Type*} {k m R : ℕ} (u v : V) (e : E)
    {idx : Fin (2 * k + m)} (h1 : ¬ idx.1 < k) (h2 : idx.1 < 2 * k) :
    composedTarget (R := R) u v e idx = .inl (v, ⟨idx.1 - k, by omega⟩) := by
  simp [composedTarget, h1, h2]

theorem composedTarget_of_ge {V E : Type*} {k m R : ℕ} (u v : V) (e : E)
    {idx : Fin (2 * k + m)} (h : 2 * k ≤ idx.1) :
    composedTarget (R := R) u v e idx = .inr (.inl (e, ⟨idx.1 - 2 * k, by omega⟩)) := by
  have h1 : ¬ idx.1 < k := by omega
  have h2 : ¬ idx.1 < 2 * k := by omega
  simp [composedTarget, h1, h2]

/-- **Lemma 6 (Composition Lemma / `lem:composition`, `main.tex` L356–388)**: composing a
constraint graph `G` (over alphabet `A` with constraints indexed by `CIdx`) with an assignment
tester `T : AssignmentTester A Γ CIdx evalC D` produces `G' = composeGraph G cEdge T` over alphabet
`Fin ℓ → Γ` such that:
1. every edge constraint of `G'` belongs to `liftConstraintSet D (2 * ℓ) ∪
   liftConstraintSet {pairEqConstraint Γ ℓ T.hℓ} (2 * ℓ)`,
2. `G.unsatVal = 0 → G'.unsatVal = 0`,
3. `(T.ζ / (ℓ + 1)) · G.unsatVal ≤ G'.unsatVal`, and
4. `|E(G')| = (ℓ + 1) · T.R · |E(G)|`. -/
theorem assignment_tester_composition {V E A Γ CIdx : Type*} [Fintype E] [Nonempty A]
    {ℓ : ℕ} {evalC : CIdx → A → A → Prop} {D : Set ((Fin ℓ → Γ) → Prop)}
    (G : ConstraintGraph V E A) (cEdge : E → CIdx)
    (hc : ∀ e : E, ∀ x y : A, G.rel e x y ↔ evalC (cEdge e) x y)
    (T : AssignmentTester A Γ CIdx evalC D) :
    let G' := composeGraph G cEdge T
    TupleGraphHasConstraintsIn G'
      (liftConstraintSet D (2 * ℓ) ∪ {r | ∃ i j : Fin (2 * ℓ), ∀ z, r z ↔ z i = z j}) ∧
    (G.unsatVal = 0 → G'.unsatVal = 0) ∧
    (T.ζ / ((ℓ : ℝ) + 1)) * G.unsatVal ≤ G'.unsatVal ∧
    Fintype.card (ComposedEdge E T.R ℓ) = (ℓ + 1) * T.R * Fintype.card E := by
  have : Nonempty (Fin ℓ → Γ) :=
    ⟨fun _ ↦ T.encode (Classical.arbitrary A) ⟨0, T.hk⟩⟩
  refine ⟨fun ⟨e, r, o⟩ ↦ ?_, composeGraph_unsatVal_eq_zero G cEdge hc T, ?_,
    card_composedEdge E T.R ℓ⟩
  · cases o with
    | none =>
      exact Or.inl ⟨fun v ↦ v ∈ T.testSet (cEdge e) r, T.testSet_mem (cEdge e) r,
        fun j ↦ ⟨j.1, by omega⟩, fun z ↦ Iff.rfl⟩
    | some j =>
      exact Or.inr ⟨⟨j.1, by omega⟩, ⟨ℓ, by have := T.hℓ; omega⟩, fun z ↦ Iff.rfl⟩
  · obtain ⟨B, hB⟩ := (composeGraph G cEdge T).exists_unsatFrac_eq_unsatVal
    obtain ⟨σ, -, hle⟩ := composeGraph_sound_of_decode G cEdge hc T (Classical.arbitrary A) B
    rw [← hB]
    exact (mul_le_mul_of_nonneg_left (G.unsatVal_le σ) (by have := T.hζ; positivity)).trans hle

/-- Restricted-alphabet soundness of `composeGraph` (for Lemma 24, `main.tex` L1107–1119): if `T`
is subset-decoding on `(S, W)` with `S` and `W` nonempty, then
`(T.ζ / (ℓ + 1)) · UNSAT_S(G) ≤ UNSAT_{W^ℓ}(composeGraph G cEdge T)`. -/
theorem assignment_tester_composition_restricted {V E A Γ CIdx : Type*} [Fintype E] {ℓ : ℕ}
    {evalC : CIdx → A → A → Prop} {D : Set ((Fin ℓ → Γ) → Prop)}
    (G : ConstraintGraph V E A) (cEdge : E → CIdx)
    (hc : ∀ e : E, ∀ x y : A, G.rel e x y ↔ evalC (cEdge e) x y)
    (T : AssignmentTester A Γ CIdx evalC D)
    {S : Set A} {W : Set Γ} (hS : S.Nonempty) (hW : W.Nonempty)
    (hdec : T.SubsetDecoding S W) :
    (T.ζ / ((ℓ : ℝ) + 1)) * unsatValRestricted G S ≤
      unsatValRestricted (composeGraph G cEdge T) {v : Fin ℓ → Γ | ∀ j, v j ∈ W} := by
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := hW
  have hWl : ({v : Fin ℓ → Γ | ∀ j, v j ∈ W}).Nonempty := ⟨fun _ ↦ w₀, fun _ ↦ hw₀⟩
  obtain ⟨B, hBW, hB_eq⟩ :=
    exists_unsatFrac_eq_unsatValRestricted (composeGraph G cEdge T) hWl
  obtain ⟨σ, hσ_cases, hle⟩ := composeGraph_sound_of_decode G cEdge hc T s₀ B
  have hσS (u : V) : σ u ∈ S := by
    rcases hσ_cases u with heq | hclose
    · exact heq ▸ hs₀
    · exact hdec (fun i ↦ B (.inl (u, i)) ⟨0, T.hℓ⟩) (σ u) (fun i ↦ hBW _ _) hclose
  rw [← hB_eq]
  exact (mul_le_mul_of_nonneg_left (unsatValRestricted_le G hσS)
    (by have := T.hζ; positivity)).trans hle

theorem composedTarget_eq_dite {V E : Type*} {k m R : ℕ} (u v : V) (e : E)
    (idx : Fin (2 * k + m)) :
    composedTarget (R := R) u v e idx =
      if h1 : idx.1 < k then .inl (u, ⟨idx.1, h1⟩)
      else if h2 : idx.1 < 2 * k then .inl (v, ⟨idx.1 - k, by omega⟩)
      else .inr (.inl (e, ⟨idx.1 - 2 * k, by omega⟩)) := rfl

end Papers.arxiv_2605_23517
