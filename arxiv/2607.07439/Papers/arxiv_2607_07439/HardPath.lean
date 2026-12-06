module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, Archie
   Walton, Eric Wang, "On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching:
   Simplification, Alternative Analysis, and Hard Instance", arXiv:2607.07439,
   https://arxiv.org/abs/2607.07439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2607_07439.Algorithm

import Mathlib.Tactic.NormNum

/-!
# Path-Graph Hard Instance: Graph Construction, Setup Rounds, and Single-Hole Steps

This module provides the bipartite path graph `hardPathGraph x` on `6x - 2` vertices (`x ≥ 2`),
its graph isomorphism to Mathlib's `SimpleGraph.pathGraph (6 * x - 2)`, uniqueness of its
maximum matching of size `3x - 1`, single-hole matching transitions, execution segment
concatenation (`ALTSegment`), and the four setup rounds (`main.tex:267-466`, Figure 1) of
Konrad, Naidu, Walton, and Wang (`arXiv:2607.07439`).

## Main definitions

* `hardPathGraph`: bipartite adjacency matrix on `Fin (3 * x - 1) × Fin (3 * x - 1)`.
* `hardPathSimpleGraph`: `SimpleGraph` view on `Fin (3 * x - 1) ⊕ Fin (3 * x - 1)`.
* `hardPathMaxMatching`: the unique maximum matching `{(a_k, b_k) : k < 3x - 1}`.
* `ALTSegment`: composable multi-round execution segments with matching-size and counter bounds.
* `holeMatching`: canonical matching of size `3x - 2` leaving only `a_u` and `b_0` unmatched.
* `setupCost`: the `B`-vertex counter profile after the four setup rounds (`main.tex:466`).

## Main results

* `hardPathSimpleGraphIsoPathGraph`: `hardPathSimpleGraph x ≃g SimpleGraph.pathGraph (6 * x - 2)`.
* `hardPathMaxMatching_isMaxMatching` and `eq_hardPathMaxMatching_of_isMaxMatching`: uniqueness of
  the maximum matching.
* `setup_segment`: the four setup rounds (`main.tex:273-278`) reach `holeMatching x (3x - 4)` with
  counter profile `setupCost x`, all matchings of size `≤ 3x - 2`, and all counters `≤ 2`.
-/

public section

namespace Papers.arxiv_2607_07439

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Online.BipartiteMatching

section HardPathGraph

/-- The bipartite path graph on `6x - 2` vertices (`main.tex:267`): left vertex `a_i` is adjacent
to `b_i` and (when `i + 1 < 3x - 1`) `b_{i+1}`. -/
def hardPathGraph (x : ℕ) : Fin (3 * x - 1) × Fin (3 * x - 1) → Bool :=
  fun e ↦ decide (e.2.1 = e.1.1 ∨ e.2.1 = e.1.1 + 1)

/-- Adjacency characterization for `hardPathGraph`. -/
theorem hardPathGraph_eq_true_iff {x : ℕ} {a b : Fin (3 * x - 1)} :
    hardPathGraph x (a, b) = true ↔ b.1 = a.1 ∨ b.1 = a.1 + 1 := by
  simp [hardPathGraph]

/-- `hardPathGraph x` viewed as a `SimpleGraph` on the disjoint union of its two sides
`Fin (3 * x - 1) ⊕ Fin (3 * x - 1)`. -/
def hardPathSimpleGraph (x : ℕ) : SimpleGraph (Fin (3 * x - 1) ⊕ Fin (3 * x - 1)) where
  Adj u v := match u, v with
    | .inl a, .inr b => hardPathGraph x (a, b) = true
    | .inr b, .inl a => hardPathGraph x (a, b) = true
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> simp⟩

/-- Adjacency characterization of `hardPathSimpleGraph x` between the `A` and `B` sides. -/
theorem hardPathSimpleGraph_adj_inl_inr {x : ℕ} (a b : Fin (3 * x - 1)) :
    (hardPathSimpleGraph x).Adj (.inl a) (.inr b) ↔ hardPathGraph x (a, b) = true :=
  Iff.rfl

/-- `hardPathSimpleGraph x` has no edges within the `A` side. -/
theorem not_hardPathSimpleGraph_adj_inl_inl {x : ℕ} (a₁ a₂ : Fin (3 * x - 1)) :
    ¬ (hardPathSimpleGraph x).Adj (.inl a₁) (.inl a₂) :=
  not_false

/-- `hardPathSimpleGraph x` has no edges within the `B` side. -/
theorem not_hardPathSimpleGraph_adj_inr_inr {x : ℕ} (b₁ b₂ : Fin (3 * x - 1)) :
    ¬ (hardPathSimpleGraph x).Adj (.inr b₁) (.inr b₂) :=
  not_false

/-- `hardPathSimpleGraph x` is bipartite with parts `Sum.inl` (`A`) and `Sum.inr` (`B`). -/
theorem hardPathSimpleGraph_isBipartiteWith (x : ℕ) :
    (hardPathSimpleGraph x).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    exact Sum.inl_ne_inr h.symm
  · rintro (a | b) (a' | b') h
    · exact False.elim h
    · exact Or.inl ⟨⟨a, rfl⟩, ⟨b', rfl⟩⟩
    · exact Or.inr ⟨⟨b, rfl⟩, ⟨a', rfl⟩⟩
    · exact False.elim h

/-- Graph isomorphism showing `hardPathSimpleGraph x` is literally Mathlib's path graph
`SimpleGraph.pathGraph (6 * x - 2)` (`b_0 - a_0 - b_1 - a_1 - ... - b_{3x-2} - a_{3x-2}`). -/
def hardPathSimpleGraphIsoPathGraph (x : ℕ) (hx : 1 ≤ x) :
    hardPathSimpleGraph x ≃g SimpleGraph.pathGraph (6 * x - 2) where
  toFun
    | .inr b => ⟨2 * b.1, by omega⟩
    | .inl a => ⟨2 * a.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then .inr ⟨k.1 / 2, by omega⟩
    else .inl ⟨k.1 / 2, by omega⟩
  left_inv := by
    rintro (a | b)
    · have hodd : (2 * a.1 + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have heven : (2 * b.1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv := by
    intro k
    by_cases h : k.1 % 2 = 0
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceIte]
      apply Fin.ext
      dsimp only
      omega
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · simp only [SimpleGraph.pathGraph_adj, hardPathSimpleGraph, Equiv.coe_fn_mk]
      constructor
      · intro h; omega
      · intro h; exact False.elim h
    · simp only [SimpleGraph.pathGraph_adj, hardPathSimpleGraph, hardPathGraph_eq_true_iff,
        Equiv.coe_fn_mk]
      omega
    · simp only [SimpleGraph.pathGraph_adj, hardPathSimpleGraph, hardPathGraph_eq_true_iff,
        Equiv.coe_fn_mk]
      omega
    · simp only [SimpleGraph.pathGraph_adj, hardPathSimpleGraph, Equiv.coe_fn_mk]
      constructor
      · intro h; omega
      · intro h; exact False.elim h

/-- The unique maximum matching `{(a_k, b_k) : k < 3x - 1}` of `hardPathGraph x`
(`main.tex:269`). -/
def hardPathMaxMatching (x : ℕ) : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
  Finset.univ.filter fun e ↦ e.2 = e.1

/-- Membership characterization for `hardPathMaxMatching`. -/
theorem mem_hardPathMaxMatching {x : ℕ} {a b : Fin (3 * x - 1)} :
    (a, b) ∈ hardPathMaxMatching x ↔ b = a := by
  simp [hardPathMaxMatching]

/-- `hardPathMaxMatching x` is a valid matching in `hardPathGraph x`. -/
theorem isMatching_hardPathMaxMatching (x : ℕ) :
    IsMatching (hardPathGraph x) (hardPathMaxMatching x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a, b⟩ h
    have hba : b = a := mem_hardPathMaxMatching.mp h
    rw [hardPathGraph_eq_true_iff, hba]
    exact Or.inl rfl
  · intro u v₁ v₂ h₁ h₂
    exact (mem_hardPathMaxMatching.mp h₁).trans (mem_hardPathMaxMatching.mp h₂).symm
  · intro u₁ u₂ v h₁ h₂
    exact (mem_hardPathMaxMatching.mp h₁).symm.trans (mem_hardPathMaxMatching.mp h₂)

/-- Cardinality of `hardPathMaxMatching x` is `3x - 1`. -/
theorem card_hardPathMaxMatching (x : ℕ) :
    (hardPathMaxMatching x).card = 3 * x - 1 := by
  have heq : hardPathMaxMatching x = Finset.univ.image (fun i : Fin (3 * x - 1) ↦ (i, i)) := by
    ext ⟨a, b⟩
    simp only [mem_hardPathMaxMatching, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a, rfl, h.symm⟩
    · rintro ⟨i, rfl, rfl⟩; rfl
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]

/-- `hardPathMaxMatching x` is a maximum matching in `hardPathGraph x`. -/
theorem hardPathMaxMatching_isMaxMatching (x : ℕ) :
    IsMaxMatching (hardPathGraph x) (hardPathMaxMatching x) := by
  refine ⟨isMatching_hardPathMaxMatching x, fun M hM ↦ ?_⟩
  calc M.card
      ≤ Fintype.card (Fin (3 * x - 1)) := hM.card_le_card_left
    _ = 3 * x - 1 := Fintype.card_fin _
    _ = (hardPathMaxMatching x).card := (card_hardPathMaxMatching x).symm

/-- Uniqueness of the maximum matching in `hardPathGraph x` (`main.tex:269`): every maximum
matching in `hardPathGraph x` equals `hardPathMaxMatching x`. -/
theorem eq_hardPathMaxMatching_of_isMaxMatching {x : ℕ}
    {M : Finset (Fin (3 * x - 1) × Fin (3 * x - 1))}
    (hM : IsMaxMatching (hardPathGraph x) M) :
    M = hardPathMaxMatching x := by
  have hge : 3 * x - 1 ≤ M.card := by
    calc 3 * x - 1
        = (hardPathMaxMatching x).card := (card_hardPathMaxMatching x).symm
      _ ≤ M.card := hM.2 _ (isMatching_hardPathMaxMatching x)
  have hcard : M.card = 3 * x - 1 :=
    le_antisymm (le_trans hM.1.card_le_card_left (by simp)) hge
  have hright_univ : matchedRight M = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_matchedRight hM.1, hcard, Fintype.card_fin]
  have hall_diag : ∀ k : ℕ, ∀ hk : k < 3 * x - 1, (⟨k, hk⟩, ⟨k, hk⟩) ∈ M := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (3 * x - 1)) ∈ matchedRight M := hright_univ ▸ Finset.mem_univ _
      obtain ⟨a, ha⟩ := mem_matchedRight.mp h0
      have hadj := hardPathGraph_eq_true_iff.mp (hM.1.1 _ ha)
      have ha0 : a = ⟨0, hk⟩ := Fin.ext (by dsimp only at hadj ⊢; omega)
      exact ha0 ▸ ha
    | succ k ih =>
      intro hk
      have hk' : k < 3 * x - 1 := by omega
      have hprev : (⟨k, hk'⟩, ⟨k, hk'⟩) ∈ M := ih hk'
      have hs : (⟨k + 1, hk⟩ : Fin (3 * x - 1)) ∈ matchedRight M :=
        hright_univ ▸ Finset.mem_univ _
      obtain ⟨a, ha⟩ := mem_matchedRight.mp hs
      have hadj := hardPathGraph_eq_true_iff.mp (hM.1.1 _ ha)
      dsimp only at hadj
      rcases hadj with h1 | h2
      · have heq : a = ⟨k + 1, hk⟩ := Fin.ext h1.symm
        exact heq ▸ ha
      · have hak : a = ⟨k, hk'⟩ := Fin.ext (by dsimp only; omega)
        have hcontr := hM.1.2.1 ⟨k, hk'⟩ ⟨k, hk'⟩ ⟨k + 1, hk⟩ hprev (hak ▸ ha)
        have : k = k + 1 := congrArg Fin.val hcontr
        omega
  have hsub : hardPathMaxMatching x ⊆ M := by
    intro e h
    rcases e with ⟨a, b⟩
    have hba : b = a := mem_hardPathMaxMatching.mp h
    rw [hba]
    exact hall_diag a.1 a.2
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_hardPathMaxMatching, hcard])).symm

end HardPathGraph

section SegmentInfrastructure

variable {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Composable `L`-round execution segment of Algorithm 1 from `s₀` to `s₁`, maintaining matching
size `≤ maxCard` at every round `r < L` and vertex counters `≤ maxCost` at every round `r ≤ L`. -/
structure ALTSegment (G : A × B → Bool) (s₀ s₁ : ALTState A B)
    (L maxCard maxCost : ℕ) : Prop where
  /-- Witness execution and matching sequence realizing the segment. -/
  exists_run :
    ∃ (states : ℕ → ALTState A B) (matchings : ℕ → Finset (A × B)),
      states 0 = s₀ ∧
      states L = s₁ ∧
      (∀ r < L, ALTStep G (states r) (states (r + 1)) (matchings r)) ∧
      (∀ r < L, (states r).matching.card ≤ maxCard) ∧
      (∀ r ≤ L, ∀ b, (states r).cost b ≤ maxCost)

/-- Zero-round reflexive segment. -/
theorem ALTSegment.refl {G : A × B → Bool} {s : ALTState A B} {maxCard maxCost : ℕ}
    (hc : ∀ b, s.cost b ≤ maxCost) :
    ALTSegment G s s 0 maxCard maxCost := by
  refine ⟨⟨fun _ ↦ s, fun _ ↦ ∅, rfl, rfl, ?_, ?_, ?_⟩⟩
  · intro r hr; exact absurd hr (Nat.not_lt_zero r)
  · intro r hr; exact absurd hr (Nat.not_lt_zero r)
  · intro _ _ b; exact hc b

/-- Single-round execution segment from one `ALTStep`. -/
theorem ALTSegment.single {G : A × B → Bool} {s₀ s₁ : ALTState A B} {N : Finset (A × B)}
    {maxCard maxCost : ℕ}
    (hstep : ALTStep G s₀ s₁ N)
    (hcard : s₀.matching.card ≤ maxCard)
    (hc₀ : ∀ b, s₀.cost b ≤ maxCost)
    (hc₁ : ∀ b, s₁.cost b ≤ maxCost) :
    ALTSegment G s₀ s₁ 1 maxCard maxCost := by
  refine ⟨⟨fun r ↦ if r = 0 then s₀ else s₁, fun _ ↦ N, rfl, rfl, ?_, ?_, ?_⟩⟩
  · intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    exact hstep
  · intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    exact hcard
  · intro r _ b
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]; exact hc₀ b
    · simp only [hr0, ↓reduceIte]; exact hc₁ b

/-- Concatenation of two consecutive `ALTSegment`s. -/
theorem ALTSegment.trans {G : A × B → Bool} {s₀ s₁ s₂ : ALTState A B}
    {L₁ L₂ maxCard maxCost : ℕ}
    (h₁ : ALTSegment G s₀ s₁ L₁ maxCard maxCost)
    (h₂ : ALTSegment G s₁ s₂ L₂ maxCard maxCost) :
    ALTSegment G s₀ s₂ (L₁ + L₂) maxCard maxCost := by
  obtain ⟨st₁, m₁, h10, h1L, h1step, h1card, h1cost⟩ := h₁.exists_run
  obtain ⟨st₂, m₂, h20, h2L, h2step, h2card, h2cost⟩ := h₂.exists_run
  let st : ℕ → ALTState A B := fun r ↦ if r ≤ L₁ then st₁ r else st₂ (r - L₁)
  let m : ℕ → Finset (A × B) := fun r ↦ if r < L₁ then m₁ r else m₂ (r - L₁)
  refine ⟨⟨st, m, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [st, h10]
  · by_cases hL₂ : L₂ = 0
    · subst hL₂
      simp only [Nat.add_zero, st, le_refl, ↓reduceIte, h1L]
      exact h20.symm.trans h2L
    · have hnot : ¬ L₁ + L₂ ≤ L₁ := by omega
      simp only [st, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      exact h2L
  · intro r hr
    by_cases hlt : r < L₁
    · have hle1 : r ≤ L₁ := Nat.le_of_lt hlt
      have hle2 : r + 1 ≤ L₁ := hlt
      simp only [st, m, hlt, hle1, hle2, ↓reduceIte]
      exact h1step r hlt
    · by_cases heq : r = L₁
      · subst heq
        have hnot1 : ¬ r < r := lt_irrefl r
        have hnot2 : ¬ r + 1 ≤ r := by omega
        have hL₂_pos : 0 < L₂ := by omega
        simp only [st, m, le_refl, hnot1, hnot2, ↓reduceIte, Nat.sub_self,
          Nat.add_sub_cancel_left]
        rw [h1L, ← h20]
        exact h2step 0 hL₂_pos
      · have hnot1 : ¬ r ≤ L₁ := by omega
        have hnot2 : ¬ r + 1 ≤ L₁ := by omega
        have hsub_lt : r - L₁ < L₂ := by omega
        have hsub_succ : r + 1 - L₁ = (r - L₁) + 1 := by omega
        simp only [st, m, hlt, hnot1, hnot2, ↓reduceIte, hsub_succ]
        exact h2step (r - L₁) hsub_lt
  · intro r hr
    by_cases hlt : r < L₁
    · have hle : r ≤ L₁ := Nat.le_of_lt hlt
      simp only [st, hle, ↓reduceIte]
      exact h1card r hlt
    · by_cases heq : r = L₁
      · subst heq
        have hL₂_pos : 0 < L₂ := by omega
        simp only [st, le_refl, ↓reduceIte, h1L, ← h20]
        exact h2card 0 hL₂_pos
      · have hnot : ¬ r ≤ L₁ := by omega
        simp only [st, hnot, ↓reduceIte]
        exact h2card (r - L₁) (by omega)
  · intro r hr b
    by_cases hle : r ≤ L₁
    · simp only [st, hle, ↓reduceIte]
      exact h1cost r hle b
    · simp only [st, hle, ↓reduceIte]
      exact h2cost (r - L₁) (by omega) b

/-- Rewrites the round count `L` of an `ALTSegment`. -/
theorem ALTSegment.cast_len {G : A × B → Bool} {s₀ s₁ : ALTState A B}
    {L₁ L₂ maxCard maxCost : ℕ} (h : ALTSegment G s₀ s₁ L₁ maxCard maxCost) (hL : L₁ = L₂) :
    ALTSegment G s₀ s₁ L₂ maxCard maxCost :=
  hL ▸ h

/-- Relaxes the counter upper bound of an `ALTSegment`. -/
theorem ALTSegment.mono_cost {G : A × B → Bool} {s₀ s₁ : ALTState A B}
    {L maxCard maxCost maxCost' : ℕ}
    (h : ALTSegment G s₀ s₁ L maxCard maxCost) (hle : maxCost ≤ maxCost') :
    ALTSegment G s₀ s₁ L maxCard maxCost' := by
  obtain ⟨st, m, h0, hL, hstep, hcard, hcost⟩ := h.exists_run
  exact ⟨⟨st, m, h0, hL, hstep, hcard, fun r hr b ↦ le_trans (hcost r hr b) hle⟩⟩

end SegmentInfrastructure

section HoleMatchingsAndSetup

/-- Minimum counter `cMin` of a non-endpoint vertex `a_i` (`i < 3x - 2`) on `hardPathGraph x`. -/
theorem cMin_hardPathGraph_lt {x : ℕ} (c : Fin (3 * x - 1) → ℕ)
    (a : Fin (3 * x - 1)) (ha : a.1 < 3 * x - 2) :
    cMin (hardPathGraph x) c a =
      ((min (c a) (c ⟨a.1 + 1, by omega⟩) : ℕ) : WithTop ℕ) := by
  rw [cMin_eq_coe_iff]
  refine ⟨?_, ?_⟩
  · by_cases hle : c a ≤ c ⟨a.1 + 1, by omega⟩
    · refine ⟨a, hardPathGraph_eq_true_iff.mpr (Or.inl rfl), ?_⟩
      simp [min_eq_left hle]
    · refine ⟨⟨a.1 + 1, by omega⟩, hardPathGraph_eq_true_iff.mpr (Or.inr rfl), ?_⟩
      simp [min_eq_right (le_of_not_ge hle)]
  · intro b hb
    rcases hardPathGraph_eq_true_iff.mp hb with h1 | h2
    · have hba : b = a := Fin.ext h1
      rw [hba]
      exact min_le_left _ _
    · have hba : b = ⟨a.1 + 1, by omega⟩ := Fin.ext h2
      rw [hba]
      exact min_le_right _ _

/-- Minimum counter `cMin` of the right endpoint `a_{3x-2}` on `hardPathGraph x`. -/
theorem cMin_hardPathGraph_last {x : ℕ} (c : Fin (3 * x - 1) → ℕ)
    (a : Fin (3 * x - 1)) (ha : a.1 = 3 * x - 2) :
    cMin (hardPathGraph x) c a = (c a : WithTop ℕ) := by
  rw [cMin_eq_coe_iff]
  refine ⟨⟨a, hardPathGraph_eq_true_iff.mpr (Or.inl rfl), rfl⟩, ?_⟩
  intro b hb
  rcases hardPathGraph_eq_true_iff.mp hb with h1 | h2
  · have hba : b = a := Fin.ext h1
    rw [hba]
  · omega

/-- Single-hole matching `M_hole(u)` on `hardPathGraph x`: matches `a_i` to `b_{i+1}` for `i < u`,
leaves `a_u` and `b_0` unmatched, and matches `a_i` to `b_i` for `i > u`. -/
def holeMatching (x : ℕ) (u : Fin (3 * x - 1)) :
    Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
  Finset.univ.filter fun e ↦
    (e.1.1 < u.1 ∧ e.2.1 = e.1.1 + 1) ∨ (u.1 < e.1.1 ∧ e.2.1 = e.1.1)

/-- Membership characterization for `holeMatching`. -/
theorem mem_holeMatching {x : ℕ} {u a b : Fin (3 * x - 1)} :
    (a, b) ∈ holeMatching x u ↔
      (a.1 < u.1 ∧ b.1 = a.1 + 1) ∨ (u.1 < a.1 ∧ b.1 = a.1) := by
  simp [holeMatching]

/-- `holeMatching x u` is a valid matching in `hardPathGraph x`. -/
theorem isMatching_holeMatching (x : ℕ) (u : Fin (3 * x - 1)) :
    IsMatching (hardPathGraph x) (holeMatching x u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a, b⟩ h
    rw [hardPathGraph_eq_true_iff]
    rcases mem_holeMatching.mp h with ⟨_, hb⟩ | ⟨_, hb⟩
    · exact Or.inr hb
    · exact Or.inl hb
  · intro a b₁ b₂ h₁ h₂
    have hm₁ := mem_holeMatching.mp h₁
    have hm₂ := mem_holeMatching.mp h₂
    apply Fin.ext
    omega
  · intro a₁ a₂ b h₁ h₂
    have hm₁ := mem_holeMatching.mp h₁
    have hm₂ := mem_holeMatching.mp h₂
    apply Fin.ext
    omega

/-- Left-matched vertices of `holeMatching x u` are precisely all vertices other than `u`. -/
theorem mem_matchedLeft_holeMatching {x : ℕ} {u a : Fin (3 * x - 1)} :
    a ∈ matchedLeft (holeMatching x u) ↔ a ≠ u := by
  rw [mem_matchedLeft]
  constructor
  · rintro ⟨b, hab⟩ heq
    subst heq
    have hm := mem_holeMatching.mp hab
    omega
  · intro hne
    have hval : a.1 ≠ u.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact ⟨⟨a.1 + 1, by omega⟩, mem_holeMatching.mpr (Or.inl ⟨hlt, rfl⟩)⟩
    · exact ⟨a, mem_holeMatching.mpr (Or.inr ⟨hgt, rfl⟩)⟩

/-- Cardinality of `holeMatching x u` is `3x - 2`. -/
theorem card_holeMatching (x : ℕ) (u : Fin (3 * x - 1)) :
    (holeMatching x u).card = 3 * x - 2 := by
  rw [← card_matchedLeft (isMatching_holeMatching x u)]
  have heq : matchedLeft (holeMatching x u) = Finset.univ.erase u := by
    ext a
    rw [mem_matchedLeft_holeMatching, Finset.mem_erase]
    simp
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
  omega

private lemma isMaximalMatching_singleton_hole {x : ℕ} (u b : Fin (3 * x - 1))
    (c : Fin (3 * x - 1) → ℕ) (hedge : hardPathGraph x (u, b) = true)
    (hcm : cMin (hardPathGraph x) c u = (c b : WithTop ℕ)) :
    IsMaximalMatching (demandGraph (hardPathGraph x) (holeMatching x u) c) {(u, b)} := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    have heq : e = (u, b) := Finset.mem_singleton.mp he
    subst heq
    rw [demandGraph_eq_true_iff]
    refine ⟨hedge, ?_, hcm.symm⟩
    rw [mem_matchedLeft_holeMatching]
    exact not_not.mpr rfl
  · intro _ b₁ b₂ h₁ h₂
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  · intro a₁ a₂ _ h₁ h₂
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.1.trans h₂.1.symm
  · intro a _ hdem
    have ha_unm := (demandGraph_eq_true_iff.mp hdem).2.1
    have hau : a = u := by
      by_contra hne
      exact ha_unm (mem_matchedLeft_holeMatching.mpr hne)
    exact Or.inl ⟨b, by simp [hau]⟩

private lemma updateCost_singleton_eq {A B : Type*} [DecidableEq B]
    (c : B → ℕ) (u : A) (b₀ : B) :
    updateCost c ({(u, b₀)} : Finset (A × B)) = Function.update c b₀ (c b₀ + 1) := by
  funext b
  by_cases hb : b = b₀
  · rw [hb]
    have hmr : b₀ ∈ matchedRight ({(u, b₀)} : Finset (A × B)) :=
      mem_matchedRight.mpr ⟨u, Finset.mem_singleton_self _⟩
    rw [updateCost_of_mem hmr, Function.update_self]
  · have hmr : b ∉ matchedRight ({(u, b₀)} : Finset (A × B)) := by
      simp [mem_matchedRight, hb]
    rw [updateCost_of_not_mem hmr, Function.update_of_ne hb]

/-- Single rightward move of the hole from `u` to `u + 1` (using tie-break toward larger `B`-index
when `c(b_{u+1}) ≤ c(b_u)`). -/
theorem step_hole_right {x : ℕ} (u : Fin (3 * x - 1)) (hu : u.1 < 3 * x - 2)
    (c : Fin (3 * x - 1) → ℕ) (hC1 : c ⟨u.1 + 1, by omega⟩ ≤ c u) :
    let u' : Fin (3 * x - 1) := ⟨u.1 + 1, by omega⟩
    ALTStep (hardPathGraph x)
      ⟨holeMatching x u, c⟩
      ⟨holeMatching x u', Function.update c u' (c u' + 1)⟩
      {(u, u')} := by
  intro u'
  have hcm : cMin (hardPathGraph x) c u = (c u' : WithTop ℕ) := by
    rw [cMin_hardPathGraph_lt c u hu, min_eq_right hC1]
  refine ⟨isMaximalMatching_singleton_hole u u' c
    (hardPathGraph_eq_true_iff.mpr (Or.inr rfl)) hcm, ?_, (updateCost_singleton_eq c u u').symm⟩
  ext ⟨a, b⟩
  rw [mem_updateMatching, mem_holeMatching, mem_holeMatching]
  have hmr : b ∈ matchedRight ({(u, u')} : Finset _) ↔ b = u' := by
    simp [mem_matchedRight]
  rw [hmr]
  simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  change (a.1 < u.1 + 1 ∧ b.1 = a.1 + 1) ∨ (u.1 + 1 < a.1 ∧ b.1 = a.1) ↔
    (((a.1 < u.1 ∧ b.1 = a.1 + 1) ∨ (u.1 < a.1 ∧ b.1 = a.1)) ∧ ¬ b.1 = u.1 + 1) ∨
      (a.1 = u.1 ∧ b.1 = u.1 + 1)
  omega

/-- Single leftward move of the hole from `u > 0` to `u - 1` (forced when `u = 3x - 2` or
`c(b_u) < c(b_{u+1})`). -/
theorem step_hole_left {x : ℕ} (u : Fin (3 * x - 1)) (hu0 : 0 < u.1)
    (c : Fin (3 * x - 1) → ℕ)
    (hLt : ∀ h : u.1 < 3 * x - 2, c u < c ⟨u.1 + 1, by omega⟩) :
    let u' : Fin (3 * x - 1) := ⟨u.1 - 1, by omega⟩
    ALTStep (hardPathGraph x)
      ⟨holeMatching x u, c⟩
      ⟨holeMatching x u', Function.update c u (c u + 1)⟩
      {(u, u)} := by
  intro u'
  have hcm : cMin (hardPathGraph x) c u = (c u : WithTop ℕ) := by
    by_cases hlt : u.1 < 3 * x - 2
    · rw [cMin_hardPathGraph_lt c u hlt, min_eq_left (le_of_lt (hLt hlt))]
    · exact cMin_hardPathGraph_last c u (by omega)
  refine ⟨isMaximalMatching_singleton_hole u u c
    (hardPathGraph_eq_true_iff.mpr (Or.inl rfl)) hcm, ?_, (updateCost_singleton_eq c u u).symm⟩
  ext ⟨a, b⟩
  rw [mem_updateMatching, mem_holeMatching, mem_holeMatching]
  have hmr : b ∈ matchedRight ({(u, u)} : Finset _) ↔ b = u := by
    simp [mem_matchedRight]
  rw [hmr]
  simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  change (a.1 < u.1 - 1 ∧ b.1 = a.1 + 1) ∨ (u.1 - 1 < a.1 ∧ b.1 = a.1) ↔
    (((a.1 < u.1 ∧ b.1 = a.1 + 1) ∨ (u.1 < a.1 ∧ b.1 = a.1)) ∧ ¬ b.1 = u.1) ∨
      (a.1 = u.1 ∧ b.1 = u.1)
  omega

/-- Final step from `holeMatching x 0` to `hardPathMaxMatching x` when `c(b_0) < c(b_1)`. -/
theorem step_hole_zero_finish {x : ℕ} (hx : 2 ≤ x)
    (c : Fin (3 * x - 1) → ℕ)
    (hLt : c ⟨0, by omega⟩ < c ⟨1, by omega⟩) :
    let z : Fin (3 * x - 1) := ⟨0, by omega⟩
    ALTStep (hardPathGraph x)
      ⟨holeMatching x z, c⟩
      ⟨hardPathMaxMatching x, Function.update c z (c z + 1)⟩
      {(z, z)} := by
  intro z
  have hzlt : z.1 < 3 * x - 2 := by dsimp only [z]; omega
  have hcm : cMin (hardPathGraph x) c z = (c z : WithTop ℕ) := by
    rw [cMin_hardPathGraph_lt c z hzlt]
    have hle : c z ≤ c ⟨z.1 + 1, by omega⟩ := le_of_lt hLt
    rw [min_eq_left hle]
  refine ⟨isMaximalMatching_singleton_hole z z c
    (hardPathGraph_eq_true_iff.mpr (Or.inl rfl)) hcm, ?_, (updateCost_singleton_eq c z z).symm⟩
  ext ⟨a, b⟩
  rw [mem_updateMatching, mem_hardPathMaxMatching, mem_holeMatching]
  have hmr : b ∈ matchedRight ({(z, z)} : Finset _) ↔ b = z := by
    simp [mem_matchedRight]
  rw [hmr]
  simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  change b.1 = a.1 ↔
    (((a.1 < 0 ∧ b.1 = a.1 + 1) ∨ (0 < a.1 ∧ b.1 = a.1)) ∧ ¬ b.1 = 0) ∨
      (a.1 = 0 ∧ b.1 = 0)
  omega

/-- The `B`-vertex counter profile after the four setup rounds (`main.tex:466`). -/
def setupCost (x : ℕ) (b : Fin (3 * x - 1)) : ℕ :=
  if b.1 = 0 then 0
  else if b.1 % 3 = 2 ∨ b.1 = 3 * x - 3 ∨ b.1 = 3 * x - 2 then 2
  else 1

/-- Exact value of `setupCost x b`. -/
theorem setupCost_apply (x : ℕ) (b : Fin (3 * x - 1)) :
    setupCost x b =
      if b.1 = 0 then 0
      else if b.1 % 3 = 2 ∨ b.1 = 3 * x - 3 ∨ b.1 = 3 * x - 2 then 2
      else 1 := by
  rfl

/-- The four setup rounds (`main.tex:273-278`, Figure 1): starting from `initState`, four valid
rounds of Algorithm 1 reach `holeMatching x (3x - 4)` with counter profile `setupCost x`, all
intermediate matchings of size `≤ 3x - 2`, and all counters `≤ 2`. -/
theorem setup_segment {x : ℕ} (hx : 2 ≤ x) :
    ALTSegment (hardPathGraph x)
      (initState (Fin (3 * x - 1)) (Fin (3 * x - 1)))
      ⟨holeMatching x ⟨3 * x - 4, by omega⟩, setupCost x⟩
      4 (3 * x - 2) 2 := by
  let N1 : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
    Finset.univ.filter fun e ↦
      (e.1.1 % 3 = 0 ∧ e.2.1 = e.1.1 + 1) ∨ (e.1.1 % 3 = 2 ∧ e.2.1 = e.1.1)
  let c1 : Fin (3 * x - 1) → ℕ := fun b ↦ if b.1 % 3 = 0 then 0 else 1
  let N2 : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
    Finset.univ.filter fun e ↦
      (e.1.1 % 3 = 1 ∧ e.1.1 < 3 * x - 2 ∧ e.2.1 = e.1.1 + 1) ∨
        (e.1.1 = 3 * x - 2 ∧ e.2.1 = 3 * x - 2)
  let M2 : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
    Finset.univ.filter fun e ↦
      (e.1.1 % 3 = 0 ∧ e.1.1 < 3 * x - 3 ∧ e.2.1 = e.1.1 + 1) ∨
      (e.1.1 % 3 = 1 ∧ e.1.1 < 3 * x - 2 ∧ e.2.1 = e.1.1 + 1) ∨
      (e.1.1 = 3 * x - 2 ∧ e.2.1 = 3 * x - 2)
  let c2 : Fin (3 * x - 1) → ℕ := fun b ↦
    if b.1 % 3 = 0 then 0
    else if b.1 % 3 = 2 ∨ b.1 = 3 * x - 2 then 2
    else 1
  let N3 : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
    Finset.univ.filter fun e ↦ e.1.1 % 3 = 2 ∧ e.2.1 = e.1.1 + 1
  let M3 : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
    Finset.univ.filter fun e ↦
      (e.1.1 < 3 * x - 3 ∧ e.2.1 = e.1.1 + 1) ∨ (e.1.1 = 3 * x - 2 ∧ e.2.1 = 3 * x - 2)
  let c3 : Fin (3 * x - 1) → ℕ := fun b ↦
    if b.1 = 0 then 0
    else if b.1 % 3 = 2 ∨ b.1 = 3 * x - 2 then 2
    else 1
  let N4 : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)) :=
    {(⟨3 * x - 3, by omega⟩, ⟨3 * x - 3, by omega⟩)}
  have hmr1 : ∀ b : Fin (3 * x - 1), b ∈ matchedRight N1 ↔ b.1 % 3 ≠ 0 := by
    intro b
    rw [mem_matchedRight]
    constructor
    · rintro ⟨a, ha⟩
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      omega
    · intro hne
      by_cases h1 : b.1 % 3 = 1
      · refine ⟨⟨b.1 - 1, by omega⟩, ?_⟩
        simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨by omega, by omega⟩
      · refine ⟨b, ?_⟩
        simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨by omega, trivial⟩
  have hml1 : ∀ a : Fin (3 * x - 1), a ∈ matchedLeft N1 ↔ a.1 % 3 ≠ 1 := by
    intro a
    rw [mem_matchedLeft]
    constructor
    · rintro ⟨b, hb⟩
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      omega
    · intro hne
      by_cases h0 : a.1 % 3 = 0
      · refine ⟨⟨a.1 + 1, by omega⟩, ?_⟩
        simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨h0, trivial⟩
      · refine ⟨a, ?_⟩
        simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨by omega, trivial⟩
  have hmr2 : ∀ b : Fin (3 * x - 1), b ∈ matchedRight N2 ↔ b.1 % 3 = 2 ∨ b.1 = 3 * x - 2 := by
    intro b
    rw [mem_matchedRight]
    constructor
    · rintro ⟨a, ha⟩
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      omega
    · rintro (h2 | hlast)
      · refine ⟨⟨b.1 - 1, by omega⟩, ?_⟩
        simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨by omega, by omega, by omega⟩
      · refine ⟨b, ?_⟩
        simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨hlast, hlast⟩
  have hml2 : ∀ a : Fin (3 * x - 1), a ∈ matchedLeft M2 ↔ a.1 % 3 ≠ 2 ∧ a.1 ≠ 3 * x - 3 := by
    intro a
    rw [mem_matchedLeft]
    constructor
    · rintro ⟨b, hb⟩
      simp only [M2, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      omega
    · rintro ⟨hne2, hne3⟩
      by_cases hlast : a.1 = 3 * x - 2
      · refine ⟨a, ?_⟩
        simp only [M2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨hlast, hlast⟩)
      · refine ⟨⟨a.1 + 1, by omega⟩, ?_⟩
        simp only [M2, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h0 : a.1 % 3 = 0
        · exact Or.inl ⟨h0, by omega, trivial⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega, trivial⟩)
  have hmr3 : ∀ b : Fin (3 * x - 1), b ∈ matchedRight N3 ↔ b.1 % 3 = 0 ∧ 0 < b.1 := by
    intro b
    rw [mem_matchedRight]
    constructor
    · rintro ⟨a, ha⟩
      simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      omega
    · rintro ⟨h0, hpos⟩
      refine ⟨⟨b.1 - 1, by omega⟩, ?_⟩
      simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
  have hml3 : ∀ a : Fin (3 * x - 1), a ∈ matchedLeft M3 ↔ a.1 ≠ 3 * x - 3 := by
    intro a
    rw [mem_matchedLeft]
    constructor
    · rintro ⟨b, hb⟩
      simp only [M3, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      omega
    · intro hne
      by_cases hlast : a.1 = 3 * x - 2
      · refine ⟨a, ?_⟩
        simp only [M3, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨hlast, hlast⟩
      · refine ⟨⟨a.1 + 1, by omega⟩, ?_⟩
        simp only [M3, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨by omega, trivial⟩
  -- Round 1
  have hstep1 : ALTStep (hardPathGraph x)
      (initState (Fin (3 * x - 1)) (Fin (3 * x - 1))) ⟨N1, c1⟩ N1 := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro ⟨a, b⟩ h
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [demandGraph_eq_true_iff]
      refine ⟨hardPathGraph_eq_true_iff.mpr (by omega), by simp [mem_matchedLeft], ?_⟩
      symm
      rw [cMin_eq_coe_iff]
      exact ⟨⟨b, hardPathGraph_eq_true_iff.mpr (by omega), rfl⟩, fun _ _ ↦ by simp⟩
    · intro a b₁ b₂ h₁ h₂
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Fin.ext; omega
    · intro a₁ a₂ b h₁ h₂
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Fin.ext; omega
    · intro a b hdem
      have hadj := hardPathGraph_eq_true_iff.mp (demandGraph_eq_true_iff.mp hdem).1
      by_cases h1 : a.1 % 3 = 1
      · exact Or.inr (mem_matchedRight.mp ((hmr1 b).mpr (by omega)))
      · exact Or.inl (mem_matchedLeft.mp ((hml1 a).mpr h1))
    · ext ⟨a, b⟩
      simp [mem_updateMatching]
    · funext b
      dsimp only
      by_cases h0 : b.1 % 3 = 0
      · have hnot : b ∉ matchedRight N1 := by rw [hmr1]; omega
        rw [updateCost_of_not_mem hnot]
        simp [c1, h0]
      · have hmem : b ∈ matchedRight N1 := (hmr1 b).mpr h0
        rw [updateCost_of_mem hmem]
        simp [c1, h0]
  -- Round 2
  have hstep2 : ALTStep (hardPathGraph x) ⟨N1, c1⟩ ⟨M2, c2⟩ N2 := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro ⟨a, b⟩ h
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [demandGraph_eq_true_iff]
      refine ⟨hardPathGraph_eq_true_iff.mpr (by omega), ?_, ?_⟩
      · rw [hml1]; omega
      · rcases h with ⟨h1, hlt, hba⟩ | ⟨ha, hb⟩
        · rw [cMin_hardPathGraph_lt c1 a hlt]
          simp only [c1]
          have h1a : ¬ a.1 % 3 = 0 := by omega
          have h1b : ¬ (a.1 + 1) % 3 = 0 := by omega
          have h1b' : ¬ b.1 % 3 = 0 := by omega
          simp [h1a, h1b, h1b']
        · rw [cMin_hardPathGraph_last c1 a ha]
          have hba : b = a := Fin.ext (by omega)
          rw [hba]
    · intro a b₁ b₂ h₁ h₂
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Fin.ext; omega
    · intro a₁ a₂ b h₁ h₂
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Fin.ext; omega
    · intro a b hdem
      have ha_unm := (demandGraph_eq_true_iff.mp hdem).2.1
      have ha1 : a.1 % 3 = 1 := by
        have := (hml1 a).not.mp ha_unm
        omega
      by_cases hlast : a.1 = 3 * x - 2
      · refine Or.inl ⟨a, ?_⟩
        simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨hlast, hlast⟩
      · refine Or.inl ⟨⟨a.1 + 1, by omega⟩, ?_⟩
        simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl ⟨ha1, by omega, trivial⟩
    · ext ⟨a, b⟩
      rw [mem_updateMatching, hmr2]
      simp only [M2, N1, N2, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · funext b
      dsimp only
      by_cases hb : b.1 % 3 = 2 ∨ b.1 = 3 * x - 2
      · rw [updateCost_of_mem ((hmr2 b).mpr hb)]
        simp only [c1, c2]
        have hne0 : ¬ b.1 % 3 = 0 := by omega
        simp [hne0, hb]
      · rw [updateCost_of_not_mem (by rw [hmr2]; exact hb)]
        simp only [c1, c2, hb, ↓reduceIte]
  -- Round 3
  have hstep3 : ALTStep (hardPathGraph x) ⟨M2, c2⟩ ⟨M3, c3⟩ N3 := by
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro ⟨a, b⟩ h
      simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [demandGraph_eq_true_iff]
      refine ⟨hardPathGraph_eq_true_iff.mpr (Or.inr h.2), ?_, ?_⟩
      · rw [hml2]; omega
      · have hlt : a.1 < 3 * x - 2 := by omega
        dsimp only
        rw [cMin_hardPathGraph_lt c2 a hlt]
        have hcb : c2 b = 0 := by simp only [c2]; split_ifs <;> omega
        have hcn : c2 ⟨a.1 + 1, by omega⟩ = 0 := by simp only [c2]; split_ifs <;> omega
        rw [hcb, hcn, min_eq_right (Nat.zero_le _)]
    · intro a b₁ b₂ h₁ h₂
      simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Fin.ext; omega
    · intro a₁ a₂ b h₁ h₂
      simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Fin.ext; omega
    · intro a b hdem
      obtain ⟨hadj, ha_unm, hcost⟩ := demandGraph_eq_true_iff.mp hdem
      have hadj' := hardPathGraph_eq_true_iff.mp hadj
      have ha_cases : a.1 % 3 = 2 ∨ a.1 = 3 * x - 3 := by
        have := (hml2 a).not.mp ha_unm
        omega
      rcases ha_cases with ha2 | ha3
      · refine Or.inl ⟨⟨a.1 + 1, by omega⟩, ?_⟩
        simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ha2, trivial⟩
      · have hlt : a.1 < 3 * x - 2 := by omega
        rw [cMin_hardPathGraph_lt c2 a hlt] at hcost
        have hca : c2 a = 0 := by dsimp only [c2]; rw [ite_eq_left (by omega)]
        rw [hca, min_eq_left (Nat.zero_le _)] at hcost
        have hcb0 : c2 b = 0 := Nat.cast_injective hcost
        have hb3 : b.1 = 3 * x - 3 := by
          have : b.1 % 3 = 0 := by
            by_contra hne
            dsimp only [c2] at hcb0
            rw [ite_eq_right hne] at hcb0
            split_ifs at hcb0
          omega
        refine Or.inr ⟨⟨3 * x - 4, by omega⟩, ?_⟩
        simp only [N3, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    · ext ⟨a, b⟩
      rw [mem_updateMatching, hmr3]
      simp only [M3, M2, N3, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · funext b
      dsimp only
      by_cases hb : b.1 % 3 = 0 ∧ 0 < b.1
      · rw [updateCost_of_mem ((hmr3 b).mpr hb)]
        simp only [c2, c3]
        split_ifs <;> omega
      · rw [updateCost_of_not_mem (by rw [hmr3]; exact hb)]
        simp only [c2, c3]
        split_ifs <;> omega
  -- Round 4
  have hstep4 : ALTStep (hardPathGraph x) ⟨M3, c3⟩
      ⟨holeMatching x ⟨3 * x - 4, by omega⟩, setupCost x⟩ N4 := by
    let p : Fin (3 * x - 1) := ⟨3 * x - 3, by omega⟩
    have hmr4 : ∀ b : Fin (3 * x - 1), b ∈ matchedRight N4 ↔ b = p := by
      intro b; simp [N4, p, mem_matchedRight]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro e he
      have heq : e = (p, p) := Finset.mem_singleton.mp he
      subst heq
      rw [demandGraph_eq_true_iff]
      refine ⟨hardPathGraph_eq_true_iff.mpr (Or.inl rfl), by rw [hml3]; simp [p], ?_⟩
      dsimp only
      rw [cMin_hardPathGraph_lt c3 p (by dsimp only [p]; omega)]
      have hcp : c3 p = 1 := by dsimp only [c3, p]; split_ifs <;> omega
      have hcn : c3 ⟨p.1 + 1, by dsimp only [p]; omega⟩ = 2 := by
        dsimp only [c3, p]; split_ifs <;> omega
      rw [hcp, hcn]
      rfl
    · intro a b₁ b₂ h₁ h₂
      simp only [N4, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
    · intro a₁ a₂ b h₁ h₂
      simp only [N4, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.1.trans h₂.1.symm
    · intro a b hdem
      have ha_unm := (demandGraph_eq_true_iff.mp hdem).2.1
      have hap : a = p := by
        have := (hml3 a).not.mp ha_unm
        exact Fin.ext (by simp [p]; omega)
      exact Or.inl ⟨p, by simp [N4, p, hap]⟩
    · ext ⟨a, b⟩
      rw [mem_updateMatching, mem_holeMatching, hmr4]
      simp only [M3, N4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff, p]
      omega
    · funext b
      dsimp only
      by_cases hb : b = p
      · rw [hb, updateCost_of_mem ((hmr4 p).mpr rfl)]
        dsimp only [c3, setupCost, p]
        split_ifs <;> omega
      · rw [updateCost_of_not_mem (by rw [hmr4]; exact hb)]
        have hbv : b.1 ≠ 3 * x - 3 := fun h ↦ hb (Fin.ext h)
        simp only [c3, setupCost]
        split_ifs <;> omega
  -- Size and cost bounds for Rounds 1–4
  have hN1 : IsMatching (hardPathGraph x) N1 := isMatching_of_demandGraph hstep1.isMaximal.1
  have hM2_eq : M2 = updateMatching N1 N2 := hstep2.matching_eq
  have hM2 : IsMatching (hardPathGraph x) M2 := by
    rw [hM2_eq]
    exact isMatching_updateMatching hN1 hstep2.isMaximal.1
  have hM3_eq : M3 = updateMatching M2 N3 := hstep3.matching_eq
  have hM3 : IsMatching (hardPathGraph x) M3 := by
    rw [hM3_eq]
    exact isMatching_updateMatching hM2 hstep3.isMaximal.1
  have hcard1 : N1.card ≤ 3 * x - 2 := by
    rw [← card_matchedLeft hN1]
    have hsub : matchedLeft N1 ⊆ Finset.univ.erase ⟨1, by omega⟩ := by
      intro a ha
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ by have := (hml1 a).mp ha; rw [h] at this; simp at this, Finset.mem_univ a⟩
    calc (matchedLeft N1).card
        ≤ (Finset.univ.erase (⟨1, by omega⟩ : Fin (3 * x - 1))).card := Finset.card_le_card hsub
      _ = 3 * x - 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hcard2 : M2.card ≤ 3 * x - 2 := by
    rw [← card_matchedLeft hM2]
    have hsub : matchedLeft M2 ⊆ Finset.univ.erase ⟨2, by omega⟩ := by
      intro a ha
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ by have := ((hml2 a).mp ha).1; rw [h] at this; simp at this, Finset.mem_univ a⟩
    calc (matchedLeft M2).card
        ≤ (Finset.univ.erase (⟨2, by omega⟩ : Fin (3 * x - 1))).card := Finset.card_le_card hsub
      _ = 3 * x - 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hcard3 : M3.card ≤ 3 * x - 2 := by
    rw [← card_matchedLeft hM3]
    have hsub : matchedLeft M3 ⊆ Finset.univ.erase ⟨3 * x - 3, by omega⟩ := by
      intro a ha
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ ((hml3 a).mp ha) (by rw [h]), Finset.mem_univ a⟩
    calc (matchedLeft M3).card
        ≤ (Finset.univ.erase (⟨3 * x - 3, by omega⟩ : Fin (3 * x - 1))).card :=
            Finset.card_le_card hsub
      _ = 3 * x - 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hc0 : ∀ b, (initState (Fin (3 * x - 1)) (Fin (3 * x - 1))).cost b ≤ 2 := fun _ ↦ by simp
  have hc1 : ∀ b, c1 b ≤ 2 := fun b ↦ by simp only [c1]; split_ifs <;> omega
  have hc2 : ∀ b, c2 b ≤ 2 := fun b ↦ by simp only [c2]; split_ifs <;> omega
  have hc3 : ∀ b, c3 b ≤ 2 := fun b ↦ by simp only [c3]; split_ifs <;> omega
  have hc4 : ∀ b, setupCost x b ≤ 2 := fun b ↦ by simp only [setupCost]; split_ifs <;> omega
  have s1 := ALTSegment.single (maxCard := 3 * x - 2) hstep1 (by simp) hc0 hc1
  have s2 := ALTSegment.single hstep2 hcard1 hc1 hc2
  have s3 := ALTSegment.single hstep3 hcard2 hc2 hc3
  have s4 := ALTSegment.single hstep4 hcard3 hc3 hc4
  exact (((s1.trans s2).trans s3).trans s4).cast_len (by norm_num)

end HoleMatchingsAndSetup

attribute [nolint defsWithUnderscore] hardPathGraph hardPathSimpleGraph
  hardPathSimpleGraphIsoPathGraph hardPathMaxMatching holeMatching setupCost

end Papers.arxiv_2607_07439

end
