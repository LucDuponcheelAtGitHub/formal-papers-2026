module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_17602.CrossMatching

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Glove-Optimal Graph Counterexamples and Boundary Witnesses

This module establishes the valid glove-pairing necessity lemma for even-order glove-optimal
sequences (`ncard_touchedByGlove_eq_two_of_even_optimal`), formalizes the 4-vertex paw graph
(`pawGraph`) and 5-vertex `K_5`-minus-two-edges graph (`k5MinusTwo`) refuting the necessity
directions of Theorem `\label{Glove optimal graphs}`(a) and (b), and provides the formal witnesses
for the double-glove distinctness requirement and the `n = 1` boundary case of `moc(K_n)` from
Byrne, Sherwood, and Wilmarth (*Clean handshake sequences*, `arXiv:2610.17602v2`), under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».ncard_touchedByGlove_eq_two_of_even_optimal`: in any clean handshake
  sequence of cost `|V| / 2` for an even-order graph without isolated vertices, every used glove is
  touched by exactly 2 vertices.
- `Papers.«arxiv-2610.17602».not_hasBalancedMatchingBipartition_of_dominating`: no graph of order
  at least 4 with a dominating vertex admits a balanced cross-matching bipartition.
- `Papers.«arxiv-2610.17602».pawGraph`,
  `Papers.«arxiv-2610.17602».pawGraph_counterexample_even_optimal`: 4-vertex counterexample to the
  necessity direction of Theorem `\label{Glove optimal graphs}`(a).
- `Papers.«arxiv-2610.17602».k5MinusTwo`,
  `Papers.«arxiv-2610.17602».k5MinusTwo_counterexample_odd_optimal`: 5-vertex counterexample to the
  necessity direction of Theorem `\label{Glove optimal graphs}`(b).
- `Papers.«arxiv-2610.17602».not_gloveOptimalGraphs_even`,
  `Papers.«arxiv-2610.17602».not_gloveOptimalGraphs_odd`,
  `Papers.«arxiv-2610.17602».gloveOptimalGraphs_hypotheses_nonvacuous`: explicit negated universal
  refutations of Theorem `\label{Glove optimal graphs}`(a) and (b) together with standing-hypothesis
  non-vacuity.
- `Papers.«arxiv-2610.17602».same_glove_double_equations_inconsistent`,
  `Papers.«arxiv-2610.17602».moc_completeGraph_one`: formal witnesses for the double-glove
  distinctness condition and the `n = 1` boundary value `moc(K_1) = 0`.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, `\label{Glove optimal graphs}`, lines 275–281, 514–523):
  `ncard_touchedByGlove_eq_two_of_even_optimal`, `pawGraph`,
  `pawGraph_counterexample_even_optimal`, `k5MinusTwo`, `k5MinusTwo_counterexample_odd_optimal`,
  `not_gloveOptimalGraphs_even`, `not_gloveOptimalGraphs_odd`,
  `gloveOptimalGraphs_hypotheses_nonvacuous`.
- `revised.tex` (lines 165, 180–185, 448): `same_glove_double_equations_inconsistent`,
  `moc_completeGraph_one`.

## Formalization notes

- In `revised.tex` (lines 165, 180–185), allowing `(a, a.flip)` with `a ≠ b` on the same physical
  glove makes the contamination equations inconsistent (`same_glove_double_equations_inconsistent`).
- In `revised.tex` (line 448), `moc(K_n) = n` requires `n ≠ 1` since `K_1` has only an isolated
  vertex (`moc_completeGraph_one`).
- In `revised.tex` (lines 275–281, 520–523), the necessity (`→`) directions of Theorem
  `\label{Glove optimal graphs}`(a) and (b) fail on `pawGraph` (`n = 4`) and `k5MinusTwo`
  (`n = 5`); see `not_gloveOptimalGraphs_even`, `not_gloveOptimalGraphs_odd`, and
  `Papers/arxiv-2610.17602/README.md`.
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Formal boundary and definition-repair witnesses -/

section BoundaryWitnesses

/-- Allowing opposite sides `(a, a.flip)` of the same physical glove in a double-gloved handshake
`x | a ā | a ā | y` makes the four contamination equations from the initial empty state mutually
inconsistent (`t₁(a) = {x}` vs `t₁(a) = ∅`, and `t₁(ā) = ∅` vs `t₁(ā) = {y}`). -/
theorem same_glove_double_equations_inconsistent {V G : Type*}
    (a : GloveSide G) (x y : V) :
    ¬ ∃ t1 : ContamState V G,
      t1 a = (∅ : Set V) ∪ {x} ∧
      t1 a.flip = (∅ : Set V) ∪ ∅ ∧
      t1 a = (∅ : Set V) ∪ ∅ ∧
      t1 a.flip = (∅ : Set V) ∪ {y} := by
  rintro ⟨t1, h1, _, h3, _⟩
  have hmem : x ∈ t1 a := by simp [h1]
  simp [h3] at hmem

/-- On a subsingleton vertex type, the complete graph is `⊥`. -/
theorem completeGraph_eq_bot_of_subsingleton {V : Type*} [Subsingleton V] :
    completeGraph V = ⊥ := by
  ext u v
  simp [Subsingleton.elim u v]

/-- Boundary case `n = 1` for `K_n`: `moc(K_1) = 0` since `K_1` has no edges. -/
@[simp] theorem moc_completeGraph_one : moc (completeGraph (Fin 1)) = 0 := by
  rw [completeGraph_eq_bot_of_subsingleton, moc_bot]

/-- Witness that the formula `moc(K_n) = n` fails at `n = 1`. -/
theorem moc_completeGraph_one_ne_one : moc (completeGraph (Fin 1)) ≠ 1 := by
  simp

@[simp] theorem gloveNumber_completeGraph_zero : gloveNumber (completeGraph (Fin 0)) = 0 := by
  rw [completeGraph_eq_bot_of_subsingleton, gloveNumber_bot]

@[simp] theorem gloveNumber_completeGraph_one : gloveNumber (completeGraph (Fin 1)) = 0 := by
  rw [completeGraph_eq_bot_of_subsingleton, gloveNumber_bot]

end BoundaryWitnesses

/-! ### Decidable finite-sequence helpers and even-optimal glove pairing -/

section OptimalPairingAndHelpers

private def stepContamFin {V G : Type*} [DecidableEq V] [DecidableEq G]
    (t : GloveSide G → Finset V) : Handshake V G → GloveSide G → Finset V
  | .single x a y => fun c ↦
      if c = a then insert x (t a)
      else if c = a.flip then insert y (t a.flip)
      else t c
  | .double x a b _ y => fun c ↦
      if c = a then insert x (t a)
      else if c = b then insert y (t b)
      else if c = a.flip ∨ c = b.flip then t a.flip ∪ t b.flip
      else t c

private def stepIsCleanFin {V G : Type*} [DecidableEq V]
    (t : GloveSide G → Finset V) : Handshake V G → Bool
  | .single x a y => decide (t a ⊆ {x} ∧ t a.flip ⊆ {y})
  | .double x a b _ y => decide (t a ⊆ {x} ∧ t b ⊆ {y})

private def isCleanFromFin {V G : Type*} [DecidableEq V] [DecidableEq G]
    (t : GloveSide G → Finset V) : List (Handshake V G) → Bool
  | [] => true
  | h :: hs => stepIsCleanFin t h && isCleanFromFin (stepContamFin t h) hs

private lemma stepContam_coe_fin {V G : Type*} [DecidableEq V] [DecidableEq G]
    (t : GloveSide G → Finset V) (h : Handshake V G) (c : GloveSide G) :
    stepContam (fun s ↦ (t s : Set V)) h c = (stepContamFin t h c : Set V) := by
  cases h with
  | single x a y =>
    by_cases hca : c = a
    · subst hca
      simp [stepContamFin]
    · by_cases hcaf : c = a.flip
      · subst hcaf
        simp [stepContamFin, hca, Set.union_comm]
      · simp [stepContamFin, hca, hcaf]
  | double x a b hab y =>
    have hab_ne : a ≠ b := fun heq ↦ hab (congrArg GloveSide.glove heq)
    by_cases hca : c = a
    · subst hca
      simp [stepContamFin]
    · by_cases hcb : c = b
      · subst hcb
        simp [stepContamFin, hab_ne.symm]
      · by_cases hcaf : c = a.flip
        · subst hcaf
          simp [stepContamFin, hca, hcb]
        · by_cases hcbf : c = b.flip
          · subst hcbf
            simp [stepContamFin, hca, hcb]
          · simp [stepContamFin, hca, hcb, hcaf, hcbf]

private lemma isCleanFrom_of_isCleanFromFin {V G : Type*} [DecidableEq V] [DecidableEq G]
    (t : GloveSide G → Finset V) {l : List (Handshake V G)}
    (hc : isCleanFromFin t l = true) :
    IsCleanFrom (fun s ↦ (t s : Set V)) l := by
  induction l generalizing t with
  | nil => trivial
  | cons h hs ih =>
    simp only [isCleanFromFin, Bool.and_eq_true] at hc
    rw [isCleanFrom_cons]
    refine ⟨?_, ?_⟩
    · cases h with
      | single x a y =>
        simp only [stepIsCleanFin, decide_eq_true_eq] at hc
        rw [stepIsClean_single]
        exact ⟨by simpa using Finset.coe_subset.mpr hc.1.1,
          by simpa using Finset.coe_subset.mpr hc.1.2⟩
      | double x a b hab y =>
        simp only [stepIsCleanFin, decide_eq_true_eq] at hc
        rw [stepIsClean_double]
        exact ⟨by simpa using Finset.coe_subset.mpr hc.1.1,
          by simpa using Finset.coe_subset.mpr hc.1.2⟩
    · have heq : stepContam (fun s ↦ (t s : Set V)) h =
          fun s ↦ (stepContamFin t h s : Set V) :=
        funext (stepContam_coe_fin t h)
      rw [heq]
      exact ih (stepContamFin t h) hc.2

private lemma isClean_of_isCleanFromFin {V G : Type*} [DecidableEq V] [DecidableEq G]
    {l : List (Handshake V G)} (hc : isCleanFromFin (fun _ ↦ ∅) l = true) :
    IsClean l := by
  rw [isClean_def]
  simpa using isCleanFrom_of_isCleanFromFin (fun _ ↦ ∅) hc

private lemma isHandshakeSeq_of_decide {V G : Type*} [Finite V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {l : List (Handshake V G)}
    (hnd : (l.map Handshake.edge).Nodup)
    (hmem : ∀ h ∈ l, decide (H.Adj h.lhs h.rhs) = true)
    (hcov : ∀ u v : V, H.Adj u v → decide (s(u, v) ∈ l.map Handshake.edge) = true) :
    IsHandshakeSeq H l := by
  classical
  have hset : (l.map Handshake.edge).toFinset = H.edgeSet.toFinite.toFinset := by
    ext e
    simp only [List.mem_toFinset, List.mem_map, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [Handshake.edge_def, mem_edgeSet]
      exact of_decide_eq_true (hmem h hh)
    · intro he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      exact List.mem_map.mp (of_decide_eq_true (hcov u v he))
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [← List.length_map Handshake.edge, ← List.toFinset_card_of_nodup hnd, hset,
      ← Set.ncard_eq_toFinset_card]
  · induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    exact List.mem_map.mp (of_decide_eq_true (hcov u v he))

/-- In any clean handshake sequence `l` of cost `|V| / 2` for an even-order finite graph `G` with
no isolated vertices, every used glove is directly touched by exactly 2 vertices. -/
theorem ncard_touchedByGlove_eq_two_of_even_optimal {V G : Type*} [Finite V]
    {H : SimpleGraph V} (hiso : ∀ v : V, ¬ H.IsIsolated v)
    (heven : Even (Nat.card V)) {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) (hc : IsClean l) (hcost : cost l = Nat.card V / 2)
    {g : G} (hg : g ∈ usedGloves l) :
    {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard = 2 := by
  classical
  have hfin_u : (usedGloves l).Finite := usedGloves_finite l
  let U : Finset G := hfin_u.toFinset
  have hgU : g ∈ U := (Set.Finite.mem_toFinset hfin_u).mpr hg
  have hU_card : U.card = Nat.card V / 2 := by
    rw [← hcost, cost_def, ← Set.ncard_eq_toFinset_card _ hfin_u]
  have huniv : (Set.univ : Set V) ⊆
      ⋃ x ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v x} := by
    intro v _
    obtain ⟨w, hvw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso v)
    obtain ⟨h, hh, hhe⟩ := hs.2 s(v, w) (H.mem_edgeSet.mpr hvw)
    have hvmem : v ∈ h.edge := hhe ▸ Sym2.mem_mk_left v w
    obtain ⟨x, htg⟩ := Handshake.exists_touchesGlove_of_mem_edge hvmem
    refine Set.mem_iUnion₂.mpr ⟨x, (Set.Finite.mem_toFinset hfin_u).mpr
      (mem_usedGloves.mpr ⟨h, hh, Handshake.touchesGlove_mem_usedGloves htg⟩), h, hh, htg⟩
  have hcard_le : Nat.card V ≤ ∑ x ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v x}.ncard := by
    calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
      _ ≤ (⋃ x ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v x}).ncard :=
          Set.ncard_le_ncard huniv (Set.toFinite _)
      _ ≤ ∑ x ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v x}.ncard := by
          induction U using Finset.induction with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.sum_insert has]
            simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  obtain ⟨m, hm⟩ := heven
  have hsum_two : ∑ _x ∈ U, 2 = Nat.card V := by
    rw [Finset.sum_const, smul_eq_mul, hU_card]
    omega
  have hle_two : ∀ x ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v x}.ncard ≤ 2 :=
    fun x _ ↦ hc.ncard_touchedByGlove_le_two x
  by_contra hne
  have hlt : {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard < 2 :=
    lt_of_le_of_ne (hc.ncard_touchedByGlove_le_two g) hne
  have hstrict :
      ∑ x ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v x}.ncard < ∑ _x ∈ U, 2 :=
    Finset.sum_lt_sum hle_two ⟨g, hgU, hlt⟩
  omega

/-! ### Counterexamples to necessity in Theorem `\label{Glove optimal graphs}` -/

/-- No finite graph on at least 4 vertices containing a dominating vertex `u` (adjacent to every
other vertex) can admit a balanced cross-matching bipartition: the opposite part has size at least
2 and consists entirely of neighbors of `u`. -/
theorem not_hasBalancedMatchingBipartition_of_dominating {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : 4 ≤ Nat.card V) {u : V} (hdom : ∀ w : V, w ≠ u → G.Adj u w) :
    ¬ HasBalancedMatchingBipartition G := by
  intro h
  rw [hasBalancedMatchingBipartition_iff] at h
  rcases h with ⟨X, Y, hdisj, huniv, hXY, hmatch⟩
  have hunion : (X ∪ Y).ncard = X.ncard + Y.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite X) (Set.toFinite Y)
  rw [huniv, Set.ncard_univ] at hunion
  have hXge : 2 ≤ X.ncard := by omega
  have hYge : 2 ≤ Y.ncard := by omega
  have huXY : u ∈ X ∪ Y := huniv ▸ Set.mem_univ u
  rcases huXY with huX | huY
  · have hYsub : Y.Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      have hy₁u : y₁ ≠ u := fun h ↦ Set.disjoint_left.mp hdisj huX (h ▸ hy₁)
      have hy₂u : y₂ ≠ u := fun h ↦ Set.disjoint_left.mp hdisj huX (h ▸ hy₂)
      exact (isCrossMatching_iff.mp hmatch).1 u huX y₁ hy₁ y₂ hy₂ (hdom y₁ hy₁u) (hdom y₂ hy₂u)
    have hYle : Y.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite Y)).mpr hYsub
    omega
  · have hXsub : X.Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      have hx₁u : x₁ ≠ u := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hx₁) huY
      have hx₂u : x₂ ≠ u := fun h ↦ Set.disjoint_left.mp hdisj (h ▸ hx₂) huY
      exact (isCrossMatching_iff.mp hmatch).2 u huY x₁ hx₁ x₂ hx₂
        (hdom x₁ hx₁u).symm (hdom x₂ hx₂u).symm
    have hXle : X.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite X)).mpr hXsub
    omega

/-- The 4-vertex paw graph (triangle `{0, 1, 2}` plus pendant edge `{0, 3}`). -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ s(u, v) = s(1, 2))
  symm.symm _ _ h := ⟨h.1.symm, by
    rcases h.2 with rfl | rfl | hs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Sym2.eq_swap.trans hs))⟩
  loopless.irrefl _ h := h.1 rfl

theorem pawGraph_def :
    pawGraph.Adj = fun u v : Fin 4 ↦ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ s(u, v) = s(1, 2)) := by rfl

@[simp] theorem pawGraph_adj {u v : Fin 4} :
    pawGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ s(u, v) = s(1, 2)) := by rfl

private instance instDecidableRelPawGraph : DecidableRel pawGraph.Adj :=
  fun u v ↦ by rw [pawGraph_adj]; infer_instance

/-- Explicit 4-step clean handshake sequence for `pawGraph` using 2 gloves. -/
def pawWitness : List (Handshake (Fin 4) (Fin 2)) :=
  [ .double 0 (.pos 0) (.pos 1) (by decide) 1,
    .single 0 (.pos 0) 3,
    .single 1 (.pos 1) 2,
    .double 0 (.pos 0) (.neg 1) (by decide) 2 ]

theorem pawWitness_def :
    pawWitness =
      [ .double 0 (.pos 0) (.pos 1) (by decide) 1,
        .single 0 (.pos 0) 3,
        .single 1 (.pos 1) 2,
        .double 0 (.pos 0) (.neg 1) (by decide) 2 ] := by rfl

theorem pawGraph_not_isIsolated (v : Fin 4) : ¬ pawGraph.IsIsolated v := by
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

theorem pawWitness_isClean : IsClean pawWitness := by
  exact isClean_of_isCleanFromFin (by decide)

theorem pawWitness_isHandshakeSeq : IsHandshakeSeq pawGraph pawWitness := by
  exact isHandshakeSeq_of_decide pawGraph (by decide) (by decide)
    (fun u v huv ↦ by fin_cases u <;> fin_cases v <;> revert huv <;> decide)

/-- The paw graph on 4 vertices has glove number `gl(pawGraph) = 2`. -/
theorem gloveNumber_pawGraph : gloveNumber pawGraph = 2 := by
  have hle : gloveNumber pawGraph ≤ 2 :=
    (gloveNumber_le_cost pawWitness_isHandshakeSeq pawWitness_isClean).trans
      (cost_le_fintype_card.trans_eq (Fintype.card_fin 2))
  have hge : 2 ≤ gloveNumber pawGraph := by
    simpa using ceil_half_card_le_gloveNumber pawGraph_not_isIsolated
  omega

theorem not_hasBalancedMatchingBipartition_pawGraph :
    ¬ HasBalancedMatchingBipartition pawGraph := by
  refine not_hasBalancedMatchingBipartition_of_dominating (by simp) (u := 0) ?_
  intro w hw
  fin_cases w <;> simp_all

/-- Counterexample refuting the necessity direction of the even glove-optimal characterization:
`pawGraph` has even order 4, no isolated vertices, and `gl(pawGraph) = 2`, yet admits no balanced
cross-matching bipartition. -/
theorem pawGraph_counterexample_even_optimal :
    Even (Nat.card (Fin 4)) ∧
    (∀ v : Fin 4, ¬ pawGraph.IsIsolated v) ∧
    gloveNumber pawGraph = Nat.card (Fin 4) / 2 ∧
    ¬ HasBalancedMatchingBipartition pawGraph :=
  ⟨⟨2, by simp⟩, pawGraph_not_isIsolated, by simp [gloveNumber_pawGraph],
    not_hasBalancedMatchingBipartition_pawGraph⟩

/-- `K_5` minus the two incident edges `{0, 3}` and `{0, 4}` (`5` vertices, `8` edges). -/
def k5MinusTwo : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4)
  symm.symm _ _ h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
    by simpa [Sym2.eq_swap] using h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

theorem k5MinusTwo_def :
    k5MinusTwo.Adj = fun u v : Fin 5 ↦ u ≠ v ∧ s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4) := by rfl

@[simp] theorem k5MinusTwo_adj {u v : Fin 5} :
    k5MinusTwo.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4) := by rfl

private instance instDecidableRelK5MinusTwo : DecidableRel k5MinusTwo.Adj :=
  fun u v ↦ by rw [k5MinusTwo_adj]; infer_instance

/-- Explicit 8-step clean handshake sequence for `k5MinusTwo` using 3 gloves. -/
def k5MinusTwoWitness : List (Handshake (Fin 5) (Fin 3)) :=
  [ .double 2 (.neg 0) (.neg 1) (by decide) 4,
    .single 1 (.pos 0) 2,
    .double 1 (.neg 2) (.neg 1) (by decide) 4,
    .single 0 (.pos 2) 1,
    .double 0 (.pos 2) (.neg 0) (by decide) 2,
    .single 3 (.pos 1) 4,
    .double 2 (.neg 0) (.pos 1) (by decide) 3,
    .double 1 (.neg 2) (.pos 1) (by decide) 3 ]

theorem k5MinusTwoWitness_def :
    k5MinusTwoWitness =
      [ .double 2 (.neg 0) (.neg 1) (by decide) 4,
        .single 1 (.pos 0) 2,
        .double 1 (.neg 2) (.neg 1) (by decide) 4,
        .single 0 (.pos 2) 1,
        .double 0 (.pos 2) (.neg 0) (by decide) 2,
        .single 3 (.pos 1) 4,
        .double 2 (.neg 0) (.pos 1) (by decide) 3,
        .double 1 (.neg 2) (.pos 1) (by decide) 3 ] := by rfl

theorem k5MinusTwo_not_isIsolated (v : Fin 5) : ¬ k5MinusTwo.IsIsolated v := by
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

theorem k5MinusTwoWitness_isClean : IsClean k5MinusTwoWitness := by
  exact isClean_of_isCleanFromFin (by decide)

theorem k5MinusTwoWitness_isHandshakeSeq : IsHandshakeSeq k5MinusTwo k5MinusTwoWitness := by
  exact isHandshakeSeq_of_decide k5MinusTwo (by decide) (by decide)
    (fun u v huv ↦ by fin_cases u <;> fin_cases v <;> revert huv <;> decide)

/-- The 5-vertex graph `k5MinusTwo` has glove number `gl(k5MinusTwo) = 3`. -/
theorem gloveNumber_k5MinusTwo : gloveNumber k5MinusTwo = 3 := by
  have hle : gloveNumber k5MinusTwo ≤ 3 :=
    (gloveNumber_le_cost k5MinusTwoWitness_isHandshakeSeq k5MinusTwoWitness_isClean).trans
      (cost_le_fintype_card.trans_eq (Fintype.card_fin 3))
  have hge : 3 ≤ gloveNumber k5MinusTwo := by
    simpa using ceil_half_card_le_gloveNumber k5MinusTwo_not_isIsolated
  omega

theorem not_hasApexBalancedMatchingBipartition_k5MinusTwo :
    ¬ HasApexBalancedMatchingBipartition k5MinusTwo := by
  intro h
  rw [hasApexBalancedMatchingBipartition_iff] at h
  rcases h with ⟨v, hv⟩
  have hcard : 4 ≤ Nat.card ({v}ᶜ : Set (Fin 5)) := by
    rw [Nat.card_coe_set_eq]
    have hunion : (({v} : Set (Fin 5)) ∪ {v}ᶜ).ncard =
        ({v} : Set (Fin 5)).ncard + ({v}ᶜ : Set (Fin 5)).ncard :=
      Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_fin, Set.ncard_singleton] at hunion
    omega
  by_cases hv1 : v = 1
  · subst hv1
    refine not_hasBalancedMatchingBipartition_of_dominating hcard
      (u := ⟨2, by decide⟩) ?_ hv
    rintro ⟨w, _⟩ hne
    have hw2 : (2 : Fin 5) ≠ w := fun h ↦ hne (Subtype.ext h.symm)
    change k5MinusTwo.Adj 2 w
    rw [k5MinusTwo_adj]
    fin_cases w <;> revert hw2 <;> decide
  · refine not_hasBalancedMatchingBipartition_of_dominating hcard
      (u := ⟨1, fun h ↦ hv1 (Set.mem_singleton_iff.mp h).symm⟩) ?_ hv
    rintro ⟨w, _⟩ hne
    have hw1 : (1 : Fin 5) ≠ w := fun h ↦ hne (Subtype.ext h.symm)
    change k5MinusTwo.Adj 1 w
    rw [k5MinusTwo_adj]
    fin_cases w <;> revert hw1 <;> decide

/-- Counterexample refuting the necessity direction of the odd glove-optimal characterization:
`k5MinusTwo` has odd order 5, no isolated vertices, and `gl(k5MinusTwo) = 3`, yet for every
vertex `v`, `k5MinusTwo - v` fails to admit a balanced cross-matching bipartition. -/
theorem k5MinusTwo_counterexample_odd_optimal :
    Odd (Nat.card (Fin 5)) ∧
    (∀ v : Fin 5, ¬ k5MinusTwo.IsIsolated v) ∧
    gloveNumber k5MinusTwo = (Nat.card (Fin 5) + 1) / 2 ∧
    ¬ HasApexBalancedMatchingBipartition k5MinusTwo :=
  ⟨⟨2, by simp⟩, k5MinusTwo_not_isIsolated, by simp [gloveNumber_k5MinusTwo],
    not_hasApexBalancedMatchingBipartition_k5MinusTwo⟩

/-- Negated universal refutation of Theorem `\label{Glove optimal graphs}`(a), witnessed by
`pawGraph`. -/
theorem not_gloveOptimalGraphs_even :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v : Fin n, ¬ G.IsIsolated v) → Even n →
      (gloveNumber G = n / 2 ↔ HasBalancedMatchingBipartition G) := by
  intro h
  exact not_hasBalancedMatchingBipartition_pawGraph
    ((h 4 pawGraph pawGraph_not_isIsolated ⟨2, rfl⟩).mp (by simp [gloveNumber_pawGraph]))

/-- Negated universal refutation of Theorem `\label{Glove optimal graphs}`(b), witnessed by
`k5MinusTwo`. -/
theorem not_gloveOptimalGraphs_odd :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v : Fin n, ¬ G.IsIsolated v) → Odd n →
      (gloveNumber G = (n + 1) / 2 ↔ HasApexBalancedMatchingBipartition G) := by
  intro h
  exact not_hasApexBalancedMatchingBipartition_k5MinusTwo
    ((h 5 k5MinusTwo k5MinusTwo_not_isIsolated ⟨2, rfl⟩).mp (by simp [gloveNumber_k5MinusTwo]))

/-- Non-vacuity of the standing even and odd optimality hypotheses of Theorem
`\label{Glove optimal graphs}`. -/
theorem gloveOptimalGraphs_hypotheses_nonvacuous :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v : Fin n, ¬ G.IsIsolated v) ∧ Even n ∧ gloveNumber G = n / 2) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v : Fin n, ¬ G.IsIsolated v) ∧ Odd n ∧ gloveNumber G = (n + 1) / 2) :=
  ⟨⟨4, pawGraph, pawGraph_not_isIsolated, ⟨2, rfl⟩, by simp [gloveNumber_pawGraph]⟩,
   ⟨5, k5MinusTwo, k5MinusTwo_not_isIsolated, ⟨2, rfl⟩, by simp [gloveNumber_k5MinusTwo]⟩⟩

end OptimalPairingAndHelpers

end Papers.arxiv_2610_17602
