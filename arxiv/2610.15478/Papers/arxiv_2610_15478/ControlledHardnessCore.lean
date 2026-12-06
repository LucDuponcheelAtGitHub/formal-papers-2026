module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.RegexToTA
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Block Semantics for `diffTA` (Controlled Hardness, Part I)

This module proves **Theorem 2** of Dépernet & Lefaucheux (`ET-opacity.tex:1653-1895`):
both controlled weak ET-opacity (`ControlledWeakETOpacity`) and controlled full ET-opacity
(`ControlledFullETOpacity`) are `EXPSPACE`-complete.

## Main results

* `diffTA_mem_controlledWeakETOpacity_iff`: `diffTA e ∈ ControlledWeakETOpacity ↔
  e ∈ RegExpDNFNonUniversal`.
* `controlledWeakETOpacity_EXPSPACEHard`: `EXPSPACEHard encConcreteTA ControlledWeakETOpacity`.
* `controlledWeakETOpacity_EXPSPACEComplete`: **Theorem 2 (weak)** —
  `EXPSPACEComplete encConcreteTA ControlledWeakETOpacity`.
* `controlledFullETOpacity_EXPSPACEComplete`: **Theorem 2 (full)** —
  `EXPSPACEComplete encConcreteTA ControlledFullETOpacity`.
-/

open scoped NNReal
open Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Basic Structural Lemmas for `diffTA' e` -/

/-- The countdown parameter `diffN e` is at least `2`. -/
lemma diffN_ge_two (e : RegExpDNF) : 2 ≤ diffN e := by
  simp only [diffN_def]
  have h1 : 1 ≤ 2 ^ (expBound e + 3) := Nat.one_le_two_pow
  omega

/-- `diffNumLocs e` is at least `e.numChars + 16`. -/
lemma diffNumLocs_ge (e : RegExpDNF) : e.numChars + 16 ≤ diffNumLocs e :=
  Nat.le_add_right ..

private lemma diff_inv_empty (e : RegExpDNF) (l : Fin (diffNumLocs e)) :
    (diffTA' e).invariant l = [] := by
  change toConstraint 3 ((List.replicate (diffNumLocs e) ([] : List ConcreteAtom)).getD l.val []) =
    []
  have hget : (List.replicate (diffNumLocs e) ([] : List ConcreteAtom)).getD l.val [] = [] := by
    simp [List.getD_eq_getElem?_getD, l.isLt]
  rw [hget]
  rfl

/-- Characterization of private locations of `diffTA' e`. -/
lemma diff_priv_iff (e : RegExpDNF) (l : Fin (diffNumLocs e)) :
    l ∈ (diffTA' e).priv ↔
      l.val = 1 ∨ l.val = e.numChars + 12 ∨ l.val = e.numChars + 14 := by
  simp [ConcreteTA.toTA_def, diffTA_def]

/-- Characterization of final locations of `diffTA' e`. -/
lemma diff_final_iff (e : RegExpDNF) (l : Fin (diffNumLocs e)) :
    l ∈ (diffTA' e).final ↔
      l.val = 3 ∨ l.val = e.numChars + 7 ∨ l.val = e.numChars + 13 ∨ l.val = e.numChars + 15 := by
  simp [ConcreteTA.toTA_def, diffTA_def]

/-- Any edge in `(diffTA e).edges` converting via `toEdge?` belongs to `(diffTA' e).edges`. -/
lemma diff_mem_edges {e : RegExpDNF} {ce : ConcreteEdge}
    (hce : ce ∈ (diffTA e).edges)
    {ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3)}
    (hto : ce.toEdge? (e.numChars + 1) (diffNumLocs e) 3 = some ed) :
    ed ∈ (diffTA' e).edges :=
  ⟨ce, hce, hto⟩

/-- Any branch length is bounded by the sum of all branch lengths. -/
lemma branch_length_le_sum' {e : RegExpDNF} {B : List RegexTerm}
    (hB : B ∈ e.branches) : B.length ≤ (e.branches.map List.length).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hB)

/-- Location `branchBase e bIdx + off` lies within `diffNumLocs e`. -/
lemma branchBase_add_lt' {e : RegExpDNF} {bIdx off : ℕ}
    (hb : bIdx < e.branches.length) (hoff : off < branchStride e) :
    branchBase e bIdx + off < diffNumLocs e := by
  simp only [branchBase_def, diffNumLocs_def]
  have hmul : (bIdx + 1) * branchStride e ≤ e.branches.length * branchStride e :=
    Nat.mul_le_mul_right _ hb
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- Distinct branches occupy disjoint location ranges in `B^2`. -/
lemma branchBase_disjoint {e : RegExpDNF} {b₁ b₂ off₁ off₂ : ℕ}
    (hoff₁ : off₁ < branchStride e) (hoff₂ : off₂ < branchStride e)
    (heq : branchBase e b₁ + off₁ = branchBase e b₂ + off₂) :
    b₁ = b₂ ∧ off₁ = off₂ := by
  simp only [branchBase_def] at heq
  have h1 : b₁ * branchStride e + off₁ = b₂ * branchStride e + off₂ := by omega
  have hpos : 0 < branchStride e := by simp only [branchStride_def]; omega
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * branchStride e ≤ b₂ * branchStride e := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (b₂ + 1) * branchStride e ≤ b₁ * branchStride e := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  subst hb
  exact ⟨rfl, by omega⟩

/-- Field-extraction helper for `ConcreteEdge.toEdge?`. -/
lemma toEdge?_fields {na nl nc : ℕ} {ce : ConcreteEdge}
    {ed : Edge (Fin na) (Fin nl) (Fin nc)}
    (h : ce.toEdge? na nl nc = some ed) :
    ed.src.val = ce.src ∧ ed.dst.val = ce.dst ∧
    ed.guard = toConstraint nc ce.guard ∧
    ed.reset = {c : Fin nc | c.val ∈ ce.reset} ∧
    (ce.action = none → ed.action = none) ∧
    (∀ a, ce.action = some a → ∃ ha : a < na, ed.action = some ⟨a, ha⟩) := by
  simp only [ConcreteEdge.toEdge?_def] at h
  split_ifs at h with hsrc hdst
  cases hact : ce.action with
  | none =>
    rw [hact] at h
    simp only [Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ h' ↦ by cases h'⟩
  | some a =>
    rw [hact] at h
    dsimp only at h
    split_ifs at h with ha
    simp only [Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, fun h' ↦ (by cases h'), fun _ h' ↦ by cases h'; exact ⟨ha, rfl⟩⟩

/-- Source and target location bounds for edges generated by `termEdges`. -/
lemma termEdges_src_dst {A v u v' : ℕ} {t : RegexTerm} {ce : ConcreteEdge}
    (hce : ce ∈ termEdges A v u v' t) :
    (ce.src = v ∨ ce.src = u) ∧ (ce.dst = v ∨ ce.dst = u ∨ ce.dst = v') := by
  cases t with
  | char a =>
    simp only [termEdges_def] at hce
    split_ifs at hce with ha
    · simp only [List.mem_singleton] at hce; subst hce; exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · simp at hce
  | notChar a =>
    simp only [termEdges_def, List.mem_map, List.mem_filter, List.mem_range] at hce
    rcases hce with ⟨_, _, rfl⟩; exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
  | anyStar =>
    simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hce
    rcases hce with rfl | ⟨_, _, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
  | anyPow k =>
    simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hce
    rcases hce with rfl | rfl | ⟨_, _, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩
  | anyLt k =>
    simp only [termEdges_def, List.mem_cons, List.mem_map, List.mem_range] at hce
    rcases hce with rfl | rfl | ⟨_, _, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩

/-- Classification of edges of `diffTA e` by source block. -/
private lemma diff_edge_from_zero {e : RegExpDNF} {ce : ConcreteEdge}
    (hce : ce ∈ (diffTA e).edges) (hsrc : ce.src = 0) :
    ce.guard = [⟨0, .eq, 0⟩] ∧ ce.action = none ∧ ce.reset = [] ∧
    (ce.dst = 1 ∨ ce.dst = e.numChars + 5 ∨ ce.dst = e.numChars + 8 ∨
      ∃ bIdx < e.branches.length, ce.dst = branchBase e bIdx) := by
  simp only [diffTA_def, List.mem_append] at hce
  rcases hce with ((h0 | h1) | hS) | h2
  · simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
    rcases h0 with (rfl | rfl | rfl) | ⟨a, _, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;>
      dsimp only at hsrc <;> try omega
    exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at h1
    rcases h1 with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> dsimp only at hsrc <;> try omega
    exact ⟨rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · simp only [bSharpEdges_def, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨ce', _, rfl⟩
    · exact ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · dsimp only at hsrc; omega
  · simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at h2
    rcases h2 with rfl | ⟨⟨B, bIdx⟩, hmem, hce⟩
    · dsimp only at hsrc; omega
    · rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, heq⟩
      simp only [List.length_zipIdx] at hj
      simp only [List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at heq
      simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce
      rcases hce with rfl | rfl | ⟨⟨t, i⟩, _, hce⟩
      · exact ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨bIdx, by omega, rfl⟩))⟩
      · dsimp only at hsrc; simp only [branchBase_def] at hsrc; omega
      · have hsd := (termEdges_src_dst hce).1
        simp only [branchBase_def] at hsd; omega

/-- Every edge leaving `B_0` (`1 .. A + 4`) belongs to `b0Edges` and stays in `B_0`. -/
lemma diff_edge_from_b0 {e : RegExpDNF} {ce : ConcreteEdge}
    (hce : ce ∈ (diffTA e).edges) (h1 : 1 ≤ ce.src) (h2 : ce.src ≤ e.numChars + 4) :
    ce ∈ b0Edges e.numChars ∧ 1 ≤ ce.dst ∧ ce.dst ≤ e.numChars + 4 := by
  simp only [diffTA_def, List.mem_append] at hce
  rcases hce with ((h0 | hb1) | hS) | hb2
  · refine ⟨h0, ?_⟩
    simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
    rcases h0 with (rfl | rfl | rfl) | ⟨a, ha, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> dsimp only at * <;>
      omega
  · simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb1
    rcases hb1 with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> dsimp only at * <;> omega
  · simp only [bSharpEdges_def, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨_, _, rfl⟩ <;> dsimp only at * <;> omega
  · simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at hb2
    rcases hb2 with rfl | ⟨⟨B, bIdx⟩, _, hce⟩
    · dsimp only at *; omega
    · simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce
      rcases hce with rfl | rfl | ⟨⟨t, i⟩, _, hce⟩
      · dsimp only at *; omega
      · dsimp only at h2; simp only [branchBase_def] at h2; omega
      · have hsd := (termEdges_src_dst hce).1; simp only [branchBase_def] at hsd; omega

/-- Every edge leaving `B^1` (`A + 5 .. A + 7`) belongs to `b1Edges` and stays in `B^1`. -/
lemma diff_edge_from_b1 {e : RegExpDNF} {ce : ConcreteEdge}
    (hce : ce ∈ (diffTA e).edges) (h1 : e.numChars + 5 ≤ ce.src) (h2 : ce.src ≤ e.numChars + 7) :
    ce ∈ b1Edges e.numChars ∧ e.numChars + 5 ≤ ce.dst ∧ ce.dst ≤ e.numChars + 7 := by
  simp only [diffTA_def, List.mem_append] at hce
  rcases hce with ((h0 | hb1) | hS) | hb2
  · simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
    rcases h0 with (rfl | rfl | rfl) | ⟨a, ha, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> dsimp only at * <;>
      omega
  · refine ⟨hb1, ?_⟩
    simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb1
    rcases hb1 with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> dsimp only at * <;> omega
  · simp only [bSharpEdges_def, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨_, _, rfl⟩ <;> dsimp only at * <;> omega
  · simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at hb2
    rcases hb2 with rfl | ⟨⟨B, bIdx⟩, _, hce⟩
    · dsimp only at *; omega
    · simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce
      rcases hce with rfl | rfl | ⟨⟨t, i⟩, _, hce⟩
      · dsimp only at *; omega
      · dsimp only at h2; simp only [branchBase_def] at h2; omega
      · have hsd := (termEdges_src_dst hce).1; simp only [branchBase_def] at hsd; omega

private lemma b1Edges_src_dst_le {e : RegExpDNF} {ce : ConcreteEdge}
    (h : ce ∈ b1Edges e.numChars) :
    ce.src ≤ e.numChars + 7 ∧ ce.dst ≤ e.numChars + 7 := by
  simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at h
  rcases h with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> dsimp only <;> omega

private lemma countdownTA_edge_lt_six {N : ℕ} {ce' : ConcreteEdge}
    (hce' : ce' ∈ (countdownTA N).edges) : ce'.src < 6 ∧ ce'.dst < 6 := by
  have hwf' := countdownTA_wellFormed N
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    List.all_eq_true] at hwf'
  have hcewf := hwf'.1.2 ce' hce'
  simp only [ConcreteEdge.wellFormedBool_def, countdownTA_def, Bool.and_eq_true] at hcewf
  exact ⟨decide_eq_true_eq.mp hcewf.1.1.1.1, decide_eq_true_eq.mp hcewf.1.1.1.2⟩

/-- Every edge leaving `B_♯` (`A + 8 .. A + 13`) is a shifted edge of `countdownTA (diffN e)`. -/
private lemma diff_edge_from_bSharp {e : RegExpDNF} {ce : ConcreteEdge}
    (hce : ce ∈ (diffTA e).edges) (h1 : e.numChars + 8 ≤ ce.src) (h2 : ce.src ≤ e.numChars + 13) :
    ∃ ce' ∈ (countdownTA (diffN e)).edges,
      ce = ⟨ce'.src + (e.numChars + 8), ce'.guard, ce'.action, ce'.reset,
        ce'.dst + (e.numChars + 8)⟩ ∧
      e.numChars + 8 ≤ ce.dst ∧ ce.dst ≤ e.numChars + 13 := by
  simp only [diffTA_def, List.mem_append] at hce
  rcases hce with ((h0 | hb1) | hS) | hb2
  · simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
    rcases h0 with (rfl | rfl | rfl) | ⟨a, ha, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> dsimp only at * <;>
      omega
  · have := (b1Edges_src_dst_le hb1).1; omega
  · simp only [bSharpEdges_def, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨ce', hce', rfl⟩
    · dsimp only at *; omega
    · have hdst' := (countdownTA_edge_lt_six hce').2
      exact ⟨ce', hce', rfl, by dsimp only; omega, by dsimp only; omega⟩
  · simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at hb2
    rcases hb2 with rfl | ⟨⟨B, bIdx⟩, _, hce⟩
    · dsimp only at *; omega
    · simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce
      rcases hce with rfl | rfl | ⟨⟨t, i⟩, _, hce⟩
      · dsimp only at *; omega
      · dsimp only at h2; rw [branchBase_def] at h2; omega
      · have hsd := (termEdges_src_dst hce).1; rw [branchBase_def] at hsd; omega

/-- Every edge leaving `B^2` (`≥ A + 14`) belongs to `b2Edges e` and stays in `B^2`. -/
lemma diff_edge_from_b2 {e : RegExpDNF} {ce : ConcreteEdge}
    (hce : ce ∈ (diffTA e).edges) (h1 : e.numChars + 14 ≤ ce.src) :
    ce ∈ b2Edges e ∧ e.numChars + 14 ≤ ce.dst := by
  simp only [diffTA_def, List.mem_append] at hce
  rcases hce with ((h0 | hb1) | hS) | hb2
  · simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
    rcases h0 with (rfl | rfl | rfl) | ⟨a, ha, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;> dsimp only at * <;>
      omega
  · have := (b1Edges_src_dst_le hb1).1; omega
  · simp only [bSharpEdges_def, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨ce', hce', rfl⟩
    · dsimp only at *; omega
    · have hsrc' := (countdownTA_edge_lt_six hce').1; dsimp only at *; omega
  · refine ⟨hb2, ?_⟩
    simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at hb2
    rcases hb2 with rfl | ⟨⟨B, bIdx⟩, _, hce⟩
    · dsimp only; omega
    · simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce
      rcases hce with rfl | rfl | ⟨⟨t, i⟩, _, hce⟩
      · dsimp only; simp only [branchBase_def]; omega
      · dsimp only; omega
      · have hsd := (termEdges_src_dst hce).2; simp only [branchBase_def] at hsd; omega

/-- Every run of `diffTA' e` has `len ≥ 1`, takes a zero-delay uncontrollable dispatch from `0` at
step `0`, and enters one of `B_0` (`1`), `B^1` (`A + 5`), `B_♯` (`A + 8`), or a `B^2` branch
(`branchBase e bIdx`). -/
lemma diff_run_step0 {e : RegExpDNF} (ρ : Run (diffTA' e)) :
    ∃ hlen : 1 ≤ ρ.len,
      ρ.delays ⟨0, hlen⟩ = 0 ∧
      (ρ.edges ⟨0, hlen⟩).action = none ∧
      (ρ.configs ⟨1, by omega⟩).val = zeroVal ∧
      ((ρ.configs ⟨1, by omega⟩).loc.val = 1 ∨
       (ρ.configs ⟨1, by omega⟩).loc.val = e.numChars + 5 ∨
       (ρ.configs ⟨1, by omega⟩).loc.val = e.numChars + 8 ∨
       ∃ bIdx < e.branches.length, (ρ.configs ⟨1, by omega⟩).loc.val = branchBase e bIdx) := by
  have hlen : 1 ≤ ρ.len := by
    by_contra h0
    have hlen0 : ρ.len = 0 := by omega
    have hfin := ρ.final_last
    have h0eq : Fin.last ρ.len = (0 : Fin (ρ.len + 1)) := Fin.ext (by simp [hlen0])
    rw [h0eq, ρ.init_eq, diff_final_iff] at hfin
    simp [ConcreteTA.toTA_def, diffTA_def, TimedAutomaton.initConfig_def] at hfin
  have hst := ρ.steps ⟨0, hlen⟩
  rcases hst with ⟨cMid, hdel, hdisc⟩
  have h0eq : (⟨0, hlen⟩ : Fin ρ.len).castSucc = 0 := Fin.ext rfl
  rw [h0eq, ρ.init_eq] at hdel
  rcases hdisc with ⟨hed, hsrc, hdst, hguard, hres⟩
  rcases hed with ⟨ce, hce, hto⟩
  have hf := toEdge?_fields hto
  have hsrc0 : ce.src = 0 := by
    have : (ρ.edges ⟨0, hlen⟩).src.val = 0 := by
      rw [hsrc, hdel.1]; rfl
    omega
  obtain ⟨hg, hact, hreset, hdst_cases⟩ := diff_edge_from_zero hce hsrc0
  have hd0 : ρ.delays ⟨0, hlen⟩ = 0 := by
    have ha : (⟨⟨0, by omega⟩, .eq, 0⟩ : AtomicConstraint (Fin 3)) ∈ (ρ.edges ⟨0, hlen⟩).guard := by
      rw [hf.2.2.1, hg]; simp [toConstraint_def, diffTA_def]
    have hsat := hguard _ ha
    simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, TimedAutomaton.initConfig_def, zeroVal_def,
      zero_add,
      Nat.cast_zero] at hsat
    exact hsat
  have hval1 : (ρ.configs ⟨1, by omega⟩).val = zeroVal := by
    funext c
    have hnr : c ∉ (ρ.edges ⟨0, hlen⟩).reset := by
      rw [hf.2.2.2.1, hreset]; simp [diffTA_def]
    have h1eq : (⟨0, hlen⟩ : Fin ρ.len).succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [← h1eq, hres.2 c hnr, hdel.2.1, hd0]
    simp [shiftVal_def, TimedAutomaton.initConfig_def, zeroVal_def]
  have hloc1 : (ρ.configs ⟨1, by omega⟩).loc.val = ce.dst := by
    have h1eq : (⟨0, hlen⟩ : Fin ρ.len).succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [← h1eq, ← hdst, hf.2.1]
  exact ⟨hlen, hd0, hf.2.2.2.2.1 hact, hval1, by simpa [← hloc1] using hdst_cases⟩

/-- Any run entering `B^2` at step `0` is private (must visit `A + 14` before reaching `A + 15`). -/
lemma diff_run_b2_isPrivate {e : RegExpDNF} (ρ : Run (diffTA' e))
    (hlen : 1 ≤ ρ.len) (hstart : e.numChars + 14 ≤ (ρ.configs ⟨1, by omega⟩).loc.val) :
    ρ.isPrivate := by
  have hstay : ∀ (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ ρ.len),
      e.numChars + 14 ≤ (ρ.configs ⟨k, by omega⟩).loc.val := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0; exact hstart
      · have hprev := ih (by omega) (by omega)
        obtain ⟨_, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, _, _⟩⟩ := ρ.steps ⟨m, by omega⟩
        have hf := toEdge?_fields hto
        have hsrc_ge : e.numChars + 14 ≤ ce.src := by
          have : ce.src = (ρ.configs ⟨m, by omega⟩).loc.val := by
            rw [← hf.1, hsrc, hdel.1]; rfl
          omega
        have hdst_ge := (diff_edge_from_b2 hce hsrc_ge).2
        have : (ρ.configs ⟨m + 1, by omega⟩).loc.val = ce.dst := by
          rw [← hf.2.1, hdst]; rfl
        omega
  have hlast_ge := hstay ρ.len hlen le_rfl
  have hlast_fin := (diff_final_iff e _).mp ρ.final_last
  have hlast_eq : (ρ.configs (Fin.last ρ.len)).loc.val = e.numChars + 15 := by
    change e.numChars + 14 ≤ (ρ.configs (Fin.last ρ.len)).loc.val at hlast_ge
    omega
  -- Check the last step `(ρ.len - 1) → ρ.len`: the only edge into `A + 15` starts at `A + 14`.
  obtain ⟨_, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, _, _⟩⟩ := ρ.steps ⟨ρ.len - 1, by omega⟩
  have hf := toEdge?_fields hto
  have hdst_eq : ce.dst = e.numChars + 15 := by
    rw [← hf.2.1, hdst]
    have hidx : (⟨ρ.len - 1, by omega⟩ : Fin ρ.len).succ = Fin.last ρ.len :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rw [hidx]; exact hlast_eq
  have hsrc_eq : ce.src = e.numChars + 14 := by
    simp only [diffTA_def, List.mem_append] at hce
    rcases hce with ((h0 | hb1) | hS) | hb2
    · simp only [b0Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter] at h0
      rcases h0 with (rfl | rfl | rfl) | ⟨a, ha, (rfl | rfl) | ⟨_, _, rfl⟩⟩ <;>
        dsimp only at * <;> omega
    · have := (b1Edges_src_dst_le hb1).2; omega
    · simp only [bSharpEdges_def, List.mem_cons, List.mem_map] at hS
      rcases hS with rfl | ⟨ce', hce', rfl⟩
      · dsimp only at *; omega
      · have hdst' := (countdownTA_edge_lt_six hce').2; dsimp only at *; omega
    · simp only [b2Edges_def, List.mem_cons, List.mem_flatMap] at hb2
      rcases hb2 with rfl | ⟨⟨B, bIdx⟩, _, hce⟩
      · rfl
      · simp only [branchEdges_def, List.mem_cons, List.mem_flatMap] at hce
        rcases hce with rfl | rfl | ⟨⟨t, i⟩, _, hce⟩
        · dsimp only at hdst_eq; simp only [branchBase_def] at hdst_eq; omega
        · dsimp only at hdst_eq; omega
        · have hsd := (termEdges_src_dst hce).2; simp only [branchBase_def] at hsd; omega
  refine ⟨⟨ρ.len - 1, by omega⟩, (diff_priv_iff e _).mpr (Or.inr (Or.inr ?_))⟩
  have : (ρ.configs (⟨ρ.len - 1, by omega⟩ : Fin ρ.len).castSucc).loc.val = ce.src := by
    rw [← hdel.1, ← hsrc, hf.1]
  simpa [hsrc_eq] using this

/-! ### Part 2: `B_♯` Bijection with `countdownTA' (diffN e)` -/

/-- Lift any run of `countdownTA' (diffN e)` into block `B_♯` of `diffTA' e`. The lifted run is
completely uncontrollable, hence compatible with every strategy `σ`. -/
lemma lift_countdown_run (e : RegExpDNF) (σ : SequentialStrategy (Fin (e.numChars + 1)))
    (ρ₀ : Run (countdownTA' (diffN e))) :
    ∃ ρ : Run (diffTA' e),
      ρ.IsCompatible σ ∧ ρ.duration = ρ₀.duration ∧ (ρ.isPrivate ↔ ρ₀.isPrivate) := by
  have h16 := diffNumLocs_ge e
  let shiftLoc (l : Fin 6) : Fin (diffNumLocs e) := ⟨l.val + (e.numChars + 8), by omega⟩
  let shiftCfg (c : Config (countdownTA' (diffN e))) : Config (diffTA' e) :=
    ⟨shiftLoc c.loc, c.val, by rw [diff_inv_empty]; exact satisfies_nil _⟩
  let e0 : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨⟨0, by omega⟩, toConstraint 3 [⟨0, .eq, 0⟩], none, ∅, shiftLoc ⟨0, by omega⟩⟩
  have he0 : e0 ∈ (diffTA' e).edges := by
    refine diff_mem_edges (ce := ⟨0, [⟨0, .eq, 0⟩], none, [], e.numChars + 8⟩)
      (by simp [diffTA_def, bSharpEdges_def]) ?_
    simp only [ConcreteEdge.toEdge?_def, show (0 : ℕ) < diffNumLocs e by omega,
      show e.numChars + 8 < diffNumLocs e by omega, ↓reduceDIte, Option.some.injEq]
    dsimp only [e0, shiftLoc]; congr 1
    · ext c; simp
    · exact Fin.ext (by dsimp; omega)
  let shiftEdge (ed : Edge (Fin 0) (Fin 6) (Fin 3)) :
      Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨shiftLoc ed.src, ed.guard, none, ed.reset, shiftLoc ed.dst⟩
  have hshiftEdge_mem : ∀ ed ∈ (countdownTA' (diffN e)).edges,
      shiftEdge ed ∈ (diffTA' e).edges := by
    intro ed ⟨ce, hce, hto⟩
    have hf := toEdge?_fields hto
    have hact_none : ce.action = none := by
      cases h : ce.action with
      | none => rfl
      | some a =>
        exfalso
        rcases hf.2.2.2.2.2 a h with ⟨ha, _⟩
        dsimp only [countdownTA_def] at ha; omega
    refine diff_mem_edges
      (ce := ⟨ce.src + (e.numChars + 8), ce.guard, ce.action, ce.reset,
        ce.dst + (e.numChars + 8)⟩)
      (by
        simp only [diffTA_def, List.mem_append, bSharpEdges_def, List.mem_cons, List.mem_map]
        exact Or.inl (Or.inr (Or.inr ⟨ce, hce, rfl⟩))) ?_
    have hwf' := countdownTA_wellFormed (diffN e)
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      List.all_eq_true] at hwf'
    have hcewf := hwf'.1.2 ce hce
    simp only [ConcreteEdge.wellFormedBool_def, countdownTA_def, Bool.and_eq_true] at hcewf
    have hsrc' : ce.src < 6 := decide_eq_true_eq.mp hcewf.1.1.1.1
    have hdst' : ce.dst < 6 := decide_eq_true_eq.mp hcewf.1.1.1.2
    simp only [ConcreteEdge.toEdge?_def, hact_none,
      show ce.src + (e.numChars + 8) < diffNumLocs e by omega,
      show ce.dst + (e.numChars + 8) < diffNumLocs e by omega, ↓reduceDIte, Option.some.injEq]
    dsimp only [shiftEdge, shiftLoc]
    have hs : ed.src.val = ce.src := hf.1
    have hd : ed.dst.val = ce.dst := hf.2.1
    cases ed with
    | mk src g act res dst =>
      dsimp only at hs hd
      have hge := hf.2.2.1
      have hre := hf.2.2.2.1
      dsimp only at hge hre
      congr 1
      · exact Fin.ext (by dsimp; omega)
      · exact hge.symm
      · exact hre.symm
      · exact Fin.ext (by dsimp; omega)
  let configs : Fin (ρ₀.len + 2) → Config (diffTA' e) :=
    Fin.cons (diffTA' e).initConfig (fun i ↦ shiftCfg (ρ₀.configs i))
  let delays : Fin (ρ₀.len + 1) → ℝ≥0 := Fin.cons 0 ρ₀.delays
  let edges : Fin (ρ₀.len + 1) → Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    Fin.cons e0 (fun i ↦ shiftEdge (ρ₀.edges i))
  let ρ : Run (diffTA' e) := {
    len := ρ₀.len + 1
    configs := configs
    delays := delays
    edges := edges
    init_eq := rfl
    final_last := by
      have hlast : Fin.last (ρ₀.len + 1) = (Fin.last ρ₀.len).succ := rfl
      rw [hlast]
      simp only [configs, Fin.cons_succ, shiftCfg, shiftLoc, diff_final_iff]
      have hfin0 := ρ₀.final_last
      simp only [ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
        List.mem_singleton] at hfin0
      right; right; left; omega
    nonfinal_init := by
      intro i
      refine Fin.cases ?_ ?_ i
      · intro hfin
        have hfin' : (configs 0).loc ∈ (diffTA' e).final := hfin
        have h0loc : (configs 0).loc.val = 0 := rfl
        rw [diff_final_iff, h0loc] at hfin'
        omega
      · intro j
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        rw [hcs]
        simp only [configs, Fin.cons_succ, shiftCfg, shiftLoc, diff_final_iff]
        have hnf := ρ₀.nonfinal_init j
        simp only [ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
          List.mem_singleton] at hnf
        have hlt := (ρ₀.configs j.castSucc).loc.isLt
        omega
    steps := by
      intro i
      refine Fin.cases ?_ ?_ i
      · refine ⟨(diffTA' e).initConfig,
          delayStep_iff.mpr ⟨rfl, by funext c; simp [configs, shiftVal_def, delays]⟩, ?_⟩
        refine ⟨he0, rfl, ?_, ?_, ?_⟩
        · apply Fin.ext
          simp [configs, edges, shiftCfg, shiftLoc, e0, ρ₀.init_eq,
            ConcreteTA.toTA_def, countdownTA_def, TimedAutomaton.initConfig_def]
        · intro a ha
          simp only [edges, Fin.cons_zero, e0, mem_toConstraint_iff] at ha
          rcases ha with ⟨c, hc, _, hop, hbd⟩
          simp only [List.mem_singleton] at hc; subst hc
          rw [← hop, ← hbd]
          simp [CompOp.eval_def, TimedAutomaton.initConfig_def, zeroVal_def]
        · exact ⟨fun _ h ↦ h.elim, fun c _ ↦ by
            simp [configs, shiftCfg, ρ₀.init_eq, TimedAutomaton.initConfig_def]⟩
      · intro j
        obtain ⟨cMid, hdel, hdisc⟩ := ρ₀.steps j
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        have hs : j.succ.succ = j.succ.succ := rfl
        rw [hcs]
        refine ⟨shiftCfg cMid,
          delayStep_iff.mpr ⟨by simp [configs, shiftCfg, hdel.1], hdel.2.1⟩, ?_⟩
        refine ⟨hshiftEdge_mem _ hdisc.1, by simp [edges, shiftEdge, shiftCfg, hdisc.2.1],
          by simp [configs, edges, shiftEdge, shiftCfg, hdisc.2.2.1],
          hdisc.2.2.2.1, hdisc.2.2.2.2⟩
  }
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rw [Run.isCompatible_iff_exists_monotone]
    have hnone : ∀ i : Fin ρ.len, (ρ.edges i).action = none := fun i ↦
      Fin.cases rfl (fun _ ↦ rfl) i
    refine ⟨fun i act _ hact _ ↦ (by rw [hnone i] at hact; cases hact), fun n ↦
      ⟨fun _ ↦ ⟨0, List.length_pos_of_ne_nil (σ.atOpen_nonempty n)⟩,
       fun _ _ _ ↦ le_rfl, fun a act hact ↦ (by rw [hnone a.1] at hact; cases hact)⟩⟩
  · change ∑ i : Fin (ρ₀.len + 1), delays i = ∑ i : Fin ρ₀.len, ρ₀.delays i
    rw [Fin.sum_univ_succ]; simp [delays]
  · constructor
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        have h0' : (configs 0).loc ∈ (diffTA' e).priv := h0
        have h0loc : (configs 0).loc.val = 0 := rfl
        rw [diff_priv_iff, h0loc] at h0'
        omega
      · intro j hj
        simp only [ρ, configs, Fin.cons_succ, shiftCfg, shiftLoc, diff_priv_iff] at hj
        have hlt := (ρ₀.configs j).loc.isLt
        refine ⟨j, ?_⟩
        simp only [ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
          List.mem_singleton]
        omega
    · rintro ⟨j, hj⟩
      simp only [ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
        List.mem_singleton] at hj
      refine ⟨j.succ, ?_⟩
      simp only [ρ, configs, Fin.cons_succ, shiftCfg, shiftLoc, diff_priv_iff]
      right; left; omega

/-- Project any run of `diffTA' e` entering `B_♯` (`A + 8`) to a run of `countdownTA' (diffN e)`
with identical duration and privacy. -/
lemma project_bSharp_run {e : RegExpDNF} (ρ : Run (diffTA' e)) (hlen : 1 ≤ ρ.len)
    (hd0 : ρ.delays ⟨0, hlen⟩ = 0) (hval1 : (ρ.configs ⟨1, by omega⟩).val = zeroVal)
    (hloc1 : (ρ.configs ⟨1, by omega⟩).loc.val = e.numChars + 8) :
    ∃ ρ₀ : Run (countdownTA' (diffN e)),
      ρ₀.duration = ρ.duration ∧ (ρ₀.isPrivate ↔ ρ.isPrivate) := by
  have hstay : ∀ (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≤ ρ.len),
      e.numChars + 8 ≤ (ρ.configs ⟨k, by omega⟩).loc.val ∧
      (ρ.configs ⟨k, by omega⟩).loc.val ≤ e.numChars + 13 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hloc1' : (ρ.configs ⟨0 + 1, by omega⟩).loc.val = e.numChars + 8 := hloc1
        omega
      · have hprev := ih (by omega) (by omega)
        obtain ⟨_, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, _, _⟩⟩ := ρ.steps ⟨m, by omega⟩
        have hf := toEdge?_fields hto
        have hsrc_eq : ce.src = (ρ.configs ⟨m, by omega⟩).loc.val := by
          rw [← hf.1, hsrc, hdel.1]; rfl
        obtain ⟨_, _, _, h1, h2⟩ := diff_edge_from_bSharp hce (by omega) (by omega)
        have hdst_eq : (ρ.configs ⟨m + 1, by omega⟩).loc.val = ce.dst := by
          rw [← hf.2.1, hdst]; rfl
        omega
  have hinv_cd : ∀ l : Fin 6, (countdownTA' (diffN e)).invariant l = [] := by
    intro l
    change toConstraint 3 ((List.replicate 6 ([] : List ConcreteAtom)).getD l.val []) = []
    have hget : (List.replicate 6 ([] : List ConcreteAtom)).getD l.val [] = [] := by
      fin_cases l <;> rfl
    rw [hget]; rfl
  let m := ρ.len - 1
  have hm_eq : m + 1 = ρ.len := by omega
  let projLoc (k : Fin (m + 1)) : Fin 6 :=
    ⟨(ρ.configs ⟨k.val + 1, by omega⟩).loc.val - (e.numChars + 8), by
      have := hstay (k.val + 1) (by omega) (by omega); omega⟩
  let projCfg (k : Fin (m + 1)) : Config (countdownTA' (diffN e)) :=
    ⟨projLoc k, (ρ.configs ⟨k.val + 1, by omega⟩).val,
      by rw [hinv_cd]; exact satisfies_nil _⟩
  let projEdge (i : Fin m) : Edge (Fin 0) (Fin 6) (Fin 3) :=
    ⟨projLoc i.castSucc, (ρ.edges ⟨i.val + 1, by omega⟩).guard, none,
      (ρ.edges ⟨i.val + 1, by omega⟩).reset, projLoc i.succ⟩
  have hproj_step : ∀ i : Fin m,
      Step (countdownTA' (diffN e)) (projCfg i.castSucc) (ρ.delays ⟨i.val + 1, by omega⟩)
        (projEdge i) (projCfg i.succ) := by
    intro i
    obtain ⟨cMid, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, hguard, hres⟩⟩ := ρ.steps ⟨i.val + 1, by omega⟩
    have hf := toEdge?_fields hto
    have hst_i := hstay (i.val + 1) (by omega) (by omega)
    have hsrc_eq : ce.src = (ρ.configs ⟨i.val + 1, by omega⟩).loc.val := by
      rw [← hf.1, hsrc, hdel.1]; rfl
    obtain ⟨ce', hce', hce_eq, _, _⟩ := diff_edge_from_bSharp hce (by omega) (by omega)
    have hwf' := countdownTA_wellFormed (diffN e)
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      List.all_eq_true] at hwf'
    have hcewf := hwf'.1.2 ce' hce'
    simp only [ConcreteEdge.wellFormedBool_def, countdownTA_def, Bool.and_eq_true] at hcewf
    have hsrc' : ce'.src < 6 := decide_eq_true_eq.mp hcewf.1.1.1.1
    have hdst' : ce'.dst < 6 := decide_eq_true_eq.mp hcewf.1.1.1.2
    have hact_none : ce'.action = none := by
      cases h : ce'.action with
      | none => rfl
      | some a => simp [h] at hcewf
    have hed_mem : projEdge i ∈ (countdownTA' (diffN e)).edges := by
      refine ⟨ce', hce', ?_⟩
      change ConcreteEdge.toEdge? 0 6 3 ce' = some (projEdge i)
      simp only [ConcreteEdge.toEdge?_def]
      rw [dite_eq_left hsrc', dite_eq_left hdst', hact_none]
      have hdst_eq : (ρ.configs ⟨i.val + 2, by omega⟩).loc.val = ce.dst := by
        rw [← hf.2.1, hdst]; rfl
      dsimp only [projEdge, projLoc]
      have hge := hf.2.2.1; have hre := hf.2.2.2.1
      rw [hce_eq] at hsrc_eq hdst_eq hge hre
      dsimp only at hsrc_eq hdst_eq hge hre
      have hsrc_fin : (⟨ce'.src, hsrc'⟩ : Fin 6) = projLoc i.castSucc :=
        Fin.ext (by dsimp [projLoc]; omega)
      have hdst_fin : (⟨ce'.dst, hdst'⟩ : Fin 6) = projLoc i.succ := by
        apply Fin.ext
        have hidx : (⟨i.succ.val + 1, by omega⟩ : Fin (ρ.len + 1)) = ⟨i.val + 2, by omega⟩ :=
          Fin.ext rfl
        dsimp only [projLoc]
        rw [hidx]; omega
      rw [hsrc_fin, hdst_fin, hge, hre]
      rfl
    refine ⟨⟨projLoc i.castSucc, cMid.val, by rw [hinv_cd]; exact satisfies_nil _⟩,
      delayStep_iff.mpr ⟨rfl, hdel.2.1⟩, ⟨hed_mem, rfl, rfl, hguard, hres⟩⟩
  let ρ₀ : Run (countdownTA' (diffN e)) := {
    len := m
    configs := projCfg
    delays := fun i ↦ ρ.delays ⟨i.val + 1, by omega⟩
    edges := projEdge
    init_eq := by
      apply Config.ext
      · apply Fin.ext;
          dsimp [projCfg, projLoc, countdownTA'_def, ConcreteTA.toTA_def, countdownTA_def,
          TimedAutomaton.initConfig_def]; omega
      · exact hval1
    final_last := by
      have hfin := (diff_final_iff e _).mp ρ.final_last
      have hst := hstay ρ.len hlen le_rfl
      have hlast_eq : (ρ.configs ⟨m + 1, by omega⟩).loc.val = e.numChars + 13 := by
        have hidx : (⟨m + 1, by omega⟩ : Fin (ρ.len + 1)) = Fin.last ρ.len := Fin.ext hm_eq
        have hidx2 : (⟨ρ.len, by omega⟩ : Fin (ρ.len + 1)) = Fin.last ρ.len := Fin.ext rfl
        rw [hidx2] at hst; rw [hidx]; omega
      simp only [ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
        List.mem_singleton, projCfg, projLoc, Fin.val_last]
      omega
    nonfinal_init := by
      intro i
      have hnf := ρ.nonfinal_init ⟨i.val + 1, by omega⟩
      rw [diff_final_iff] at hnf
      simp only [ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
        List.mem_singleton, projCfg, projLoc]
      have hst := hstay (i.val + 1) (by omega) (by omega)
      intro h5
      apply hnf; right; right; left
      have hi_eq : (⟨i.val + 1, by omega⟩ : Fin ρ.len).castSucc = ⟨i.val + 1, by omega⟩ := rfl
      have hcs_eq : (⟨i.castSucc.val + 1, by omega⟩ : Fin (ρ.len + 1)) =
          ⟨i.val + 1, by omega⟩ := rfl
      rw [hcs_eq] at h5; rw [hi_eq]; omega
    steps := hproj_step
  }
  refine ⟨ρ₀, ?_, ?_⟩
  · -- Duration equality: `ρ₀.duration = ρ.duration` since `ρ.delays 0 = 0`.
    have hsum : ρ.duration = ∑ i : Fin (m + 1), ρ.delays ⟨i.val, by omega⟩ := by
      simp only [Run.duration_def]
      refine Fintype.sum_equiv (finCongr hm_eq.symm) _ _ fun i ↦ ?_
      rfl
    rw [hsum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, hd0, zero_add]
    rfl
  · -- Privacy equivalence.
    constructor
    · rintro ⟨k, hk⟩
      simp only [ρ₀, ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
        List.mem_singleton, projCfg, projLoc] at hk
      have hkl : k.val < m + 1 := k.isLt
      have hst := hstay (k.val + 1) (by omega) (by omega)
      have hklt : k.val + 1 < ρ.len + 1 := by omega
      refine ⟨⟨k.val + 1, hklt⟩, (diff_priv_iff e _).mpr (Or.inr (Or.inl (by omega)))⟩
    · rintro ⟨k, hk⟩
      rw [diff_priv_iff] at hk
      by_cases hk0 : k.val = 0
      · have h0 : k = 0 := Fin.ext hk0
        rw [h0, ρ.init_eq] at hk
        simp [ConcreteTA.toTA_def, diffTA_def, TimedAutomaton.initConfig_def] at hk
      · have hst := hstay k.val (by omega) (by omega)
        have hkeq : (⟨k.val, by omega⟩ : Fin (ρ.len + 1)) = k := Fin.ext rfl
        rw [hkeq] at hst
        have heq : (ρ.configs k).loc.val = e.numChars + 12 := by omega
        have hk_le : k.val ≤ m + 1 := by have := k.isLt; omega
        refine ⟨⟨k.val - 1, by dsimp [ρ₀]; omega⟩, ?_⟩
        simp only [ρ₀, ConcreteTA.toTA_def, countdownTA_def, Set.mem_ofPred_eq,
          List.mem_singleton, projCfg, projLoc]
        have hidx : (⟨k.val - 1 + 1, by omega⟩ : Fin (ρ.len + 1)) = k := Fin.ext (by dsimp; omega)
        rw [hidx]; omega

/-! ### Part 3: Block `B^1` Soundness and Completeness -/

/-- A strategy `σ` enables a valid `B^1` word of length `k - 1` followed by `♯ = A` at time `2k`. -/
@[expose] def ValidB1Prefix (A : ℕ) (σ : SequentialStrategy (Fin (A + 1))) (k : ℕ) : Prop :=
  1 ≤ k ∧
  (∀ i < k - 1, ∃ (a : ℕ) (ha : a < A), (⟨a, by omega⟩ : Fin (A + 1)) ∈ σ.atNat (2 * (i + 1))) ∧
  (⟨A, by omega⟩ : Fin (A + 1)) ∈ σ.atNat (2 * k)

/-- Soundness of `B^1`: every `σ`-compatible run entering `B^1` yields a `ValidB1Prefix` `k` with
duration `≥ 2k + 2`. -/
lemma b1_run_sound {e : RegExpDNF} {σ : SequentialStrategy (Fin (e.numChars + 1))}
    (ρ : Run (diffTA' e)) (hcomp : ρ.IsCompatible σ) (hlen : 1 ≤ ρ.len)
    (hd0 : ρ.delays ⟨0, hlen⟩ = 0) (hval1 : (ρ.configs ⟨1, by omega⟩).val = zeroVal)
    (hloc1 : (ρ.configs ⟨1, by omega⟩).loc.val = e.numChars + 5) :
    ∃ k, ValidB1Prefix e.numChars σ k ∧ ((2 * k + 2 : ℕ) : ℝ≥0) ≤ ρ.duration := by
  have hcomp_nat := (Run.isCompatible_iff_exists_monotone σ ρ).mp hcomp |>.1
  have htime_step : ∀ (j : ℕ) (hj : j + 1 < ρ.len),
      ρ.transitionTime ⟨j + 1, hj⟩ = ρ.transitionTime ⟨j, by omega⟩ + ρ.delays ⟨j + 1, hj⟩ := by
    intro j hj
    simp only [Run.transitionTime_def]
    have hsingle : ρ.delays ⟨j + 1, hj⟩ =
        ∑ k : Fin ρ.len, if ⟨j + 1, hj⟩ = k then ρ.delays k else 0 := by
      rw [Finset.sum_ite_eq Finset.univ ⟨j + 1, hj⟩ (fun k ↦ ρ.delays k)]
      simp
    conv_rhs => rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.val ≤ j
    · have h2 : k.val ≤ j + 1 := by omega
      have h3 : (⟨j + 1, hj⟩ : Fin ρ.len) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2, h3]
    · by_cases h2 : k.val = j + 1
      · have h3 : (⟨j + 1, hj⟩ : Fin ρ.len) = k := Fin.ext h2.symm
        have hle : k.val ≤ j + 1 := by omega
        simp [h1, hle, h3]
      · have h3 : ¬ k.val ≤ j + 1 := by omega
        have h4 : (⟨j + 1, hj⟩ : Fin ρ.len) ≠ k := fun h ↦ h2 (congrArg Fin.val h).symm
        simp [h1, h3, h4]
  -- Track prefixes while in `A + 5`: at step `j ≥ 1`, either we are still at `A + 5` with
  -- `x_0 = 0`, `t = 2 * (j - 1)`, or we have moved to `A + 6` or `A + 7`.
  have hlen_ge3 : 3 ≤ ρ.len := by
    by_contra hlt
    have hlast_fin := (diff_final_iff e _).mp ρ.final_last
    -- At step 1 we are at `A + 5` (not final); from `A + 5` we can only reach `A + 5` or `A + 6`
    -- (neither final!). So `ρ.len` cannot be 1 or 2.
    by_cases h1 : ρ.len = 1
    · have hidx : Fin.last ρ.len = ⟨1, by omega⟩ := Fin.ext (by simp [h1])
      rw [hidx] at hlast_fin; omega
    · have h2 : ρ.len = 2 := by omega
      obtain ⟨_, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, _, _⟩⟩ := ρ.steps ⟨1, by omega⟩
      have hf := toEdge?_fields hto
      have hsrc_eq : ce.src = e.numChars + 5 := by
        rw [← hf.1, hsrc, hdel.1]; exact hloc1
      have hmem := (diff_edge_from_b1 hce (by omega) (by omega)).1
      simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hmem
      have hdst_eq : (ρ.configs (Fin.last ρ.len)).loc.val = ce.dst := by
        have hidx : (⟨1, by omega⟩ : Fin ρ.len).succ = Fin.last ρ.len := Fin.ext (by simp [h2])
        rw [← hidx, ← hdst, hf.2.1]
      rcases hmem with (rfl | rfl | rfl) | ⟨a, ha, rfl⟩ <;> dsimp only at * <;> omega
  -- Find the unique index `k` (`1 ≤ k`, `k + 1 ≤ ρ.len`) where we leave `A + 5` to `A + 6`.
  have hex_leave : ∃ j : ℕ, ∃ _ : j < ρ.len,
      (ρ.configs ⟨j + 1, by omega⟩).loc.val ≠ e.numChars + 5 := by
    refine ⟨ρ.len - 1, by omega, ?_⟩
    have hidx : (⟨ρ.len - 1 + 1, by omega⟩ : Fin (ρ.len + 1)) = Fin.last ρ.len :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rw [hidx]
    have hfin := (diff_final_iff e _).mp ρ.final_last
    omega
  classical
  let k := Nat.find hex_leave
  obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex_leave
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hk_ne; exact hk_ne hloc1
  have hk_stay : ∀ (j : ℕ) (hj : j < k),
      (ρ.configs ⟨j + 1, by have := hk_lt; omega⟩).loc.val = e.numChars + 5 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex_leave hj ⟨lt_trans hj hk_lt, hne⟩
  -- Induction on `j` (`0 ≤ j < k`): at step `j + 1` we are at `A + 5`, `x_0 = 0`,
  -- `transitionTime j = 2 * j`, and for `1 ≤ j` we read some `a < A` at `2 * j`.
  have hloop_inv : ∀ (j : ℕ) (hj : j < k),
      (ρ.configs ⟨j + 1, by omega⟩).val ⟨0, by omega⟩ = 0 ∧
      ρ.transitionTime ⟨j, by omega⟩ = ((2 * j : ℕ) : ℝ≥0) ∧
      (∀ i < j, ∃ (a : ℕ) (ha : a < e.numChars),
        (⟨a, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (i + 1))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by rw [hval1]; rfl, ?_, fun _ hi ↦ by omega⟩
      simp only [Run.transitionTime_def]
      have h0eq : (∑ m : Fin ρ.len, if m.val ≤ 0 then ρ.delays m else 0) =
          ρ.delays ⟨0, hlen⟩ := by
        have hfun : ∀ m : Fin ρ.len, (if m.val ≤ 0 then ρ.delays m else 0) =
            if ⟨0, hlen⟩ = m then ρ.delays m else 0 := by
          intro m; by_cases hm : m.val = 0
          · have hm_eq : (⟨0, hlen⟩ : Fin ρ.len) = m := Fin.ext hm.symm; simp [hm, hm_eq]
          · have hm_ne : (⟨0, hlen⟩ : Fin ρ.len) ≠ m := fun h ↦ hm (congrArg Fin.val h).symm
            simp [show ¬ m.val ≤ 0 by omega, hm_ne]
        rw [Finset.sum_congr rfl fun m _ ↦ hfun m, Finset.sum_ite_eq]; simp
      rw [h0eq, hd0]; simp
    | succ j ih =>
      intro hj
      obtain ⟨hx0, ht_j, hacts⟩ := ih (by omega)
      obtain ⟨cMid, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, hguard, hres⟩⟩ := ρ.steps ⟨j + 1, by omega⟩
      have hf := toEdge?_fields hto
      have hsrc_eq : ce.src = e.numChars + 5 := by
        rw [← hf.1, hsrc, hdel.1]; exact hk_stay j (by omega)
      have hdst_eq : ce.dst = e.numChars + 5 := by
        rw [← hf.2.1, hdst]; exact hk_stay (j + 1) hj
      have hb1 := (diff_edge_from_b1 hce (by omega) (by omega)).1
      simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hb1
      rcases hb1 with (rfl | rfl | rfl) | ⟨a, ha, rfl⟩
      · dsimp only at hsrc_eq; omega
      · dsimp only at hdst_eq; omega
      · dsimp only at hsrc_eq; omega
      · have hd_eq : ρ.delays ⟨j + 1, by omega⟩ = 2 := by
          have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
              (ρ.edges ⟨j + 1, by omega⟩).guard := by
            rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
          have hsat := hguard _ ha0
          have hx0_cs :
              (ρ.configs (⟨j + 1, by omega⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := hx0
          simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
          rw [hx0_cs, zero_add] at hsat
          exact hsat
        have ht_succ : ρ.transitionTime ⟨j + 1, by omega⟩ = ((2 * (j + 1) : ℕ) : ℝ≥0) := by
          rw [htime_step j (by omega), ht_j, hd_eq]; push_cast; ring
        have hx0' : (ρ.configs ⟨j + 2, by omega⟩).val ⟨0, by omega⟩ = 0 := by
          have hmem0 : (⟨0, by omega⟩ : Fin 3) ∈ (ρ.edges ⟨j + 1, by omega⟩).reset := by
            rw [hf.2.2.2.1]; simp [diffTA_def]
          exact hres.1 _ hmem0
        rcases hf.2.2.2.2.2 a rfl with ⟨ha', hact_eq⟩
        have hmem_a : (⟨a, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * (j + 1)) :=
          hcomp_nat ⟨j + 1, by omega⟩ ⟨a, by omega⟩ (2 * (j + 1)) hact_eq ht_succ
        refine ⟨hx0', ht_succ, fun i hi ↦ ?_⟩
        by_cases hij : i < j
        · exact hacts i hij
        · have : i = j := by omega
          subst this; exact ⟨a, ha, hmem_a⟩
  obtain ⟨hx0_k, ht_km1, hacts⟩ := hloop_inv (k - 1) (by omega)
  -- Step `k`: from `A + 5` to `≠ A + 5`, must be `A + 5 → A + 6` on `some A` with delay `2`.
  obtain ⟨cMid, hdel, ⟨⟨ce, hce, hto⟩, hsrc, hdst, hguard, hres⟩⟩ := ρ.steps ⟨k, hk_lt⟩
  have hf := toEdge?_fields hto
  have hsrc_k : ce.src = e.numChars + 5 := by
    rw [← hf.1, hsrc, hdel.1]
    have := hk_stay (k - 1) (by omega)
    have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (ρ.len + 1)) = (⟨k, hk_lt⟩ : Fin ρ.len).castSucc :=
      Fin.ext (by dsimp; omega)
    rw [← hidx]; exact this
  have hdst_ne : ce.dst ≠ e.numChars + 5 := by
    rw [← hf.2.1, hdst]; exact hk_ne
  have hb1 := (diff_edge_from_b1 hce (by omega) (by omega)).1
  simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hb1
  rcases hb1 with (rfl | rfl | rfl) | ⟨_, _, rfl⟩
  · dsimp only at hsrc_k; omega
  · have hx0_k' : (ρ.configs (⟨k, hk_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 := by
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (ρ.len + 1)) =
          (⟨k, hk_lt⟩ : Fin ρ.len).castSucc := Fin.ext (by dsimp; omega)
      rw [← hidx]; exact hx0_k
    have hd_k : ρ.delays ⟨k, hk_lt⟩ = 2 := by
      have ha0 : (⟨⟨0, by omega⟩, .eq, 2⟩ : AtomicConstraint (Fin 3)) ∈
          (ρ.edges ⟨k, hk_lt⟩).guard := by
        rw [hf.2.2.1]; simp [toConstraint_def, diffTA_def]
      have hsat := hguard _ ha0
      simp only [CompOp.eval_def, hdel.2.1, shiftVal_def, Nat.cast_ofNat] at hsat
      rw [hx0_k', zero_add] at hsat
      exact hsat
    have ht_k : ρ.transitionTime ⟨k, hk_lt⟩ = ((2 * k : ℕ) : ℝ≥0) := by
      have h1 := htime_step (k - 1) (by omega)
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin ρ.len) = ⟨k, hk_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      rw [h1, ht_km1, hd_k]
      have hnat : 2 * (k - 1) + 2 = 2 * k := by omega
      exact_mod_cast hnat
    rcases hf.2.2.2.2.2 e.numChars rfl with ⟨hA', hact_eq⟩
    have hmem_A : (⟨e.numChars, by omega⟩ : Fin (e.numChars + 1)) ∈ σ.atNat (2 * k) :=
      hcomp_nat ⟨k, hk_lt⟩ ⟨e.numChars, by omega⟩ (2 * k) hact_eq ht_k
    -- Now at `k + 1`, we are at `A + 6` with `x_0 = 0`. Since `A + 6` is non-final,
    -- and step `k + 1` must be `A + 6 → A + 7` with delay `≥ 2`.
    have hloc_kp1 : (ρ.configs ⟨k + 1, by omega⟩).loc.val = e.numChars + 6 := by
      have hidx : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) = (⟨k, hk_lt⟩ : Fin ρ.len).succ := rfl
      rw [hidx, ← hdst, hf.2.1]
    have hkp1_lt : k + 1 < ρ.len := by
      by_contra hge
      have hlast : (⟨k + 1, by omega⟩ : Fin (ρ.len + 1)) = Fin.last ρ.len :=
        Fin.ext (by dsimp [Fin.last]; omega)
      have hfin := (diff_final_iff e _).mp ρ.final_last
      rw [← hlast, hloc_kp1] at hfin; omega
    have hx0_kp1 : (ρ.configs ⟨k + 1, by omega⟩).val ⟨0, by omega⟩ = 0 := by
      have hmem0 : (⟨0, by omega⟩ : Fin 3) ∈ (ρ.edges ⟨k, hk_lt⟩).reset := by
        rw [hf.2.2.2.1]; simp [diffTA_def]
      exact hres.1 _ hmem0
    obtain ⟨cMid2, hdel2, ⟨⟨ce2, hce2, hto2⟩, hsrc2, _, hguard2, _⟩⟩ := ρ.steps ⟨k + 1, hkp1_lt⟩
    have hf2 := toEdge?_fields hto2
    have hsrc2_eq : ce2.src = e.numChars + 6 := by
      rw [← hf2.1, hsrc2, hdel2.1]; exact hloc_kp1
    have hb1_2 := (diff_edge_from_b1 hce2 (by omega) (by omega)).1
    simp only [b1Edges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hb1_2
    rcases hb1_2 with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> try (dsimp only at hsrc2_eq; omega)
    have hd_kp1 : (2 : ℝ≥0) ≤ ρ.delays ⟨k + 1, hkp1_lt⟩ := by
      have ha0 : (⟨⟨0, by omega⟩, .ge, 2⟩ : AtomicConstraint (Fin 3)) ∈
          (ρ.edges ⟨k + 1, hkp1_lt⟩).guard := by
        rw [hf2.2.2.1]; simp [toConstraint_def, diffTA_def]
      have hsat := hguard2 _ ha0
      have hx0_cs : (ρ.configs (⟨k + 1, hkp1_lt⟩ : Fin ρ.len).castSucc).val ⟨0, by omega⟩ = 0 :=
        hx0_kp1
      simp only [CompOp.eval_def, hdel2.2.1, shiftVal_def, hx0_cs, zero_add, Nat.cast_ofNat] at hsat
      exact hsat
    have hdur_ge : ((2 * k + 2 : ℕ) : ℝ≥0) ≤ ρ.duration := by
      have hle := ρ.transitionTime_le_duration ⟨k + 1, hkp1_lt⟩
      rw [htime_step k hkp1_lt, ht_k] at hle
      have hsum : ((2 * k + 2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) + 2 := by push_cast; ring
      rw [hsum]
      exact le_trans (add_le_add le_rfl hd_kp1) hle
    exact ⟨k, ⟨hk_pos, hacts, hmem_A⟩, hdur_ge⟩
  · dsimp only at hsrc_k; omega
  · dsimp only at hdst_ne; exact (hdst_ne rfl).elim

/-! ### Part 4: Integer-Time Path Builder (`DPath`) for `B^1` and `B^2` Completeness -/

/-- A partial run of `diffTA' e` whose controllable transitions occur exclusively at integer
timestamps allowed by `σ.atNat`. -/
inductive DPath (e : RegExpDNF) (σ : SequentialStrategy (Fin (e.numChars + 1))) :
    Fin (diffNumLocs e) → (Fin 3 → ℝ≥0) → ℝ≥0 → Bool → Prop where
  | init : DPath e σ ⟨0, by have := diffNumLocs_ge e; omega⟩ zeroVal 0 false
  | step {loc loc' : Fin (diffNumLocs e)} {val val' : (Fin 3 → ℝ≥0)} {t d : ℝ≥0} {p : Bool}
      {ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3)}
      (hprev : DPath e σ loc val t p)
      (hnonfin : loc ∉ (diffTA' e).final)
      (hed : ed ∈ (diffTA' e).edges)
      (hsrc : ed.src = loc)
      (hdst : ed.dst = loc')
      (hguard : satisfies (shiftVal val d) ed.guard)
      (hres : IsReset (shiftVal val d) val' ed.reset)
      (hact : ed.action = none ∨
        ∃ (n : ℕ) (a : Fin (e.numChars + 1)),
          t + d = (n : ℝ≥0) ∧ ed.action = some a ∧ a ∈ σ.atNat n) :
      DPath e σ loc' val' (t + d)
        (p || decide (loc'.val = 1 ∨ loc'.val = e.numChars + 12 ∨ loc'.val = e.numChars + 14))

private lemma dpath_to_run_aux {e : RegExpDNF} {σ : SequentialStrategy (Fin (e.numChars + 1))}
    {loc : Fin (diffNumLocs e)} {val : (Fin 3 → ℝ≥0)} {t : ℝ≥0} {p : Bool}
    (h : DPath e σ loc val t p) :
    ∃ (len : ℕ) (configs : Fin (len + 1) → Config (diffTA' e))
      (delays : Fin len → ℝ≥0)
      (edges : Fin len → Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3)),
      configs 0 = (diffTA' e).initConfig ∧
      (configs (Fin.last len)).loc = loc ∧
      (configs (Fin.last len)).val = val ∧
      (∀ i : Fin len, (configs i.castSucc).loc ∉ (diffTA' e).final) ∧
      (∀ i : Fin len, Step (diffTA' e) (configs i.castSucc) (delays i) (edges i) (configs i.succ)) ∧
      (∑ i : Fin len, delays i) = t ∧
      ((∃ i : Fin (len + 1), (configs i).loc ∈ (diffTA' e).priv) ↔ p = true) ∧
      (∀ i : Fin len, (edges i).action = none ∨
        ∃ (n : ℕ) (a : Fin (e.numChars + 1)),
          (∑ k : Fin len, if k.val ≤ i.val then delays k else 0) = (n : ℝ≥0) ∧
          (edges i).action = some a ∧ a ∈ σ.atNat n) := by
  induction h with
  | init =>
    refine ⟨0, fun _ ↦ (diffTA' e).initConfig, Fin.elim0, Fin.elim0, rfl, rfl, rfl,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, ?_, fun i ↦ i.elim0⟩
    simp [ConcreteTA.toTA_def, diffTA_def, TimedAutomaton.initConfig_def]
  | @step loc loc' val val' t d p ed _ hnonfin hed hsrc hdst hguard hres hact ih =>
    rcases ih with ⟨len, configs, delays, edges, h0, hloc, hval, hnf, hst, hdur, hpriv, hcompat⟩
    let cNew : Config (diffTA' e) := ⟨loc', val', by rw [diff_inv_empty]; exact satisfies_nil _⟩
    let cMid : Config (diffTA' e) :=
      ⟨loc, shiftVal val d, by rw [diff_inv_empty]; exact satisfies_nil _⟩
    let configs' : Fin (len + 2) → Config (diffTA' e) := Fin.snoc configs cNew
    let delays' : Fin (len + 1) → ℝ≥0 := Fin.snoc delays d
    let edges' : Fin (len + 1) → Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
      Fin.snoc edges ed
    have hstep_last : Step (diffTA' e) (configs (Fin.last len)) d ed cNew :=
      ⟨cMid, delayStep_iff.mpr ⟨hloc.symm, by rw [hval]⟩, ⟨hed, hsrc, hdst, hguard, hres⟩⟩
    refine ⟨len + 1, configs', delays', edges', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [configs', h0]
    · simp [configs', cNew]
    · simp [configs', cNew]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [configs', Fin.snoc_castSucc, hloc]; exact hnonfin
      · intro j; simp only [configs', Fin.snoc_castSucc]; exact hnf j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [configs', delays', edges', Fin.succ_last] using hstep_last
      · intro j
        have hcs : configs' j.castSucc.castSucc = configs j.castSucc := by simp [configs']
        have hs : configs' j.castSucc.succ = configs j.succ := by
          have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
          dsimp only [configs']; rw [hidx, Fin.snoc_castSucc]
        simpa [delays', edges', hcs, hs] using hst j
    · rw [Fin.sum_univ_castSucc]; simp [delays', hdur]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, ← hpriv]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro hlast
          right
          simpa [configs', cNew, diff_priv_iff] using hlast
        · intro j hj
          left; exact ⟨j, by simpa [configs'] using hj⟩
      · rintro (⟨j, hj⟩ | hp')
        · exact ⟨j.castSucc, by simpa [configs'] using hj⟩
        · exact ⟨Fin.last (len + 1), by simpa [configs', cNew, diff_priv_iff] using hp'⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rcases hact with hnone | ⟨n, a, htd, hsome, hmem⟩
        · left; simpa [edges'] using hnone
        · right
          refine ⟨n, a, ?_, by simpa [edges'] using hsome, hmem⟩
          have hsum : (∑ k : Fin (len + 1), if k.val ≤ len then delays' k else 0) =
              ∑ k : Fin (len + 1), delays' k :=
            Finset.sum_congr rfl fun k _ ↦ by simp [show k.val ≤ len by omega]
          simp only [Fin.val_last]
          rw [hsum, Fin.sum_univ_castSucc]
          simpa [delays', hdur] using htd
      · intro j
        have hsum : (∑ k : Fin (len + 1), if k.val ≤ j.val then delays' k else 0) =
            ∑ k : Fin len, if k.val ≤ j.val then delays k else 0 := by
          rw [Fin.sum_univ_castSucc]
          simp [delays', show ¬ len ≤ j.val by omega]
        simpa [edges', hsum] using hcompat j

/-- Converts a `DPath` ending at a final location into a complete run of `diffTA' e`. -/
lemma dpath_to_run {e : RegExpDNF} {σ : SequentialStrategy (Fin (e.numChars + 1))}
    {loc : Fin (diffNumLocs e)} {val : (Fin 3 → ℝ≥0)} {t : ℝ≥0} {p : Bool}
    (h : DPath e σ loc val t p) (hfin : loc ∈ (diffTA' e).final) :
    ∃ ρ : Run (diffTA' e), ρ.IsCompatible σ ∧ ρ.duration = t ∧ (ρ.isPrivate ↔ p = true) := by
  rcases dpath_to_run_aux h with
    ⟨len, configs, delays, edges, h0, hloc, _, hnf, hst, hdur, hpriv, hcompat⟩
  let ρ : Run (diffTA' e) := {
    len := len
    configs := configs
    delays := delays
    edges := edges
    init_eq := h0
    final_last := hloc.symm ▸ hfin
    nonfinal_init := hnf
    steps := hst
  }
  refine ⟨ρ, ?_, hdur, hpriv⟩
  rw [Run.isCompatible_iff_exists_monotone]
  refine ⟨fun i act n hact ht ↦ ?_, fun n ↦
    ⟨fun _ ↦ ⟨0, List.length_pos_of_ne_nil (σ.atOpen_nonempty n)⟩,
     fun _ _ _ ↦ le_rfl, fun a act hact ↦ ?_⟩⟩
  · rcases hcompat i with hnone | ⟨m, a', htm, hsome, hmem⟩
    · rw [hnone] at hact; cases hact
    · change ρ.transitionTime i = (m : ℝ≥0) at htm
      have hnm : n = m := by exact_mod_cast ht.symm.trans htm
      have ha : act = a' := Option.some.inj (hact.symm.trans hsome)
      rw [ha, hnm]; exact hmem
  · rcases hcompat a.1 with hnone | ⟨m, _, htm, _, _⟩
    · rw [hnone] at hact; cases hact
    · change ρ.transitionTime a.1 = (m : ℝ≥0) at htm
      have hlt1 : (n : ℝ≥0) < (m : ℝ≥0) := htm ▸ a.2.1
      have hlt2 : (m : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := htm ▸ a.2.2
      have h1 : n < m := by exact_mod_cast hlt1
      have h2 : m < n + 1 := by exact_mod_cast hlt2
      omega

/-- Completeness of `B^1`: if `ValidB1Prefix e.numChars σ k`, then every `d ≥ 2k + 2` is a public
duration of `diffTA' e` under `σ`. -/
lemma b1_pubDurations_complete {e : RegExpDNF}
    {σ : SequentialStrategy (Fin (e.numChars + 1))} {k : ℕ}
    (hk : ValidB1Prefix e.numChars σ k) {d : ℝ≥0} (hd : ((2 * k + 2 : ℕ) : ℝ≥0) ≤ d) :
    d ∈ pubDurationsUnder (diffTA' e) σ := by
  have h16 := diffNumLocs_ge e
  let l5 : Fin (diffNumLocs e) := ⟨e.numChars + 5, by omega⟩
  let l6 : Fin (diffNumLocs e) := ⟨e.numChars + 6, by omega⟩
  let l7 : Fin (diffNumLocs e) := ⟨e.numChars + 7, by omega⟩
  -- Step 0: `0 → l5` with delay 0.
  let e0 : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨⟨0, by omega⟩, toConstraint 3 [⟨0, .eq, 0⟩], none, ∅, l5⟩
  have he0 : e0 ∈ (diffTA' e).edges := by
    refine diff_mem_edges (ce := ⟨0, [⟨0, .eq, 0⟩], none, [], e.numChars + 5⟩)
      (by simp [diffTA_def, b1Edges_def]) ?_
    simp only [ConcreteEdge.toEdge?_def, show (0 : ℕ) < diffNumLocs e by omega,
      show e.numChars + 5 < diffNumLocs e by omega, ↓reduceDIte, Option.some.injEq]
    dsimp only [e0, l5]; congr 1; ext c; simp
  have hnp5 : decide
      (l5.val = 1 ∨ l5.val = e.numChars + 12 ∨ l5.val = e.numChars + 14) = false := by
    rw [decide_eq_false_iff_not]; dsimp only [l5]; omega
  have hnp6 : decide
      (l6.val = 1 ∨ l6.val = e.numChars + 12 ∨ l6.val = e.numChars + 14) = false := by
    rw [decide_eq_false_iff_not]; dsimp only [l6]; omega
  have hnp7 : decide
      (l7.val = 1 ∨ l7.val = e.numChars + 12 ∨ l7.val = e.numChars + 14) = false := by
    rw [decide_eq_false_iff_not]; dsimp only [l7]; omega
  have hp0 : DPath e σ l5 zeroVal 0 false := by
    have hst := DPath.step (DPath.init (e := e) (σ := σ))
      (by simp [diff_final_iff]) he0 rfl rfl (d := 0) (val' := zeroVal)
      (by
        intro a ha; simp only [e0, mem_toConstraint_iff, List.mem_singleton] at ha
        rcases ha with ⟨c, rfl, _, hop, hbd⟩
        rw [← hop, ← hbd]; simp [CompOp.eval_def, shiftVal_def, zeroVal_def])
      ⟨fun _ h ↦ h.elim, fun c _ ↦ by simp [shiftVal_def]⟩ (Or.inl rfl)
    simpa [e0, hnp5] using hst
  -- Loop `m` times (`0 ≤ m ≤ k - 1`) at `l5`.
  have hloop : ∀ m ≤ k - 1, ∃ val : (Fin 3 → ℝ≥0),
      val ⟨0, by omega⟩ = 0 ∧ DPath e σ l5 val ((2 * m : ℕ) : ℝ≥0) false := by
    intro m
    induction m with
    | zero => intro _; exact ⟨zeroVal, rfl, by simpa using hp0⟩
    | succ m ih =>
      intro hm
      obtain ⟨val, hx0, hprev⟩ := ih (by omega)
      obtain ⟨a, ha, ha_mem⟩ := hk.2.1 m (by omega)
      let ed : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
        ⟨l5, toConstraint 3 [⟨0, .eq, 2⟩], some ⟨a, by omega⟩, {⟨0, by omega⟩}, l5⟩
      have hed : ed ∈ (diffTA' e).edges := by
        refine diff_mem_edges (ce := ⟨e.numChars + 5, [⟨0, .eq, 2⟩], some a, [0], e.numChars + 5⟩)
          (by
            simp only [diffTA_def, List.mem_append, b1Edges_def, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl (Or.inr (Or.inr ⟨a, ha, rfl⟩)))) ?_
        simp only [ConcreteEdge.toEdge?_def, show e.numChars + 5 < diffNumLocs e by omega,
          show a < e.numChars + 1 by omega, ↓reduceDIte, Option.some.injEq]
        dsimp only [ed, l5]; congr 1; ext c
        simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
      let val' : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal val 2 c
      have hstep := DPath.step hprev (by simp [diff_final_iff, l5]) hed rfl rfl (d := 2)
        (val' := val')
        (by
          intro atc hatc; simp only [ed, mem_toConstraint_iff, List.mem_singleton] at hatc
          rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
          have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
          rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0)
        ⟨fun c hc ↦ by simp only [ed, Set.mem_singleton_iff] at hc; subst hc; simp [val'],
         fun c hc ↦ by simp [ed] at hc; simp [val', hc]⟩
        (Or.inr ⟨2 * (m + 1), ⟨a, by omega⟩, by push_cast; ring, rfl, ha_mem⟩)
      refine ⟨val', by simp [val'], ?_⟩
      have hcast : ((2 * m : ℕ) : ℝ≥0) + 2 = ((2 * (m + 1) : ℕ) : ℝ≥0) := by push_cast; ring
      rw [hcast] at hstep; simpa [ed, hnp5] using hstep
  obtain ⟨val, hx0, hpm⟩ := hloop (k - 1) le_rfl
  -- Step `l5 → l6` on `some A` at time `2k`.
  let eA : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨l5, toConstraint 3 [⟨0, .eq, 2⟩], some ⟨e.numChars, by omega⟩, {⟨0, by omega⟩}, l6⟩
  have heA : eA ∈ (diffTA' e).edges := by
    refine diff_mem_edges
      (ce := ⟨e.numChars + 5, [⟨0, .eq, 2⟩], some e.numChars, [0], e.numChars + 6⟩)
      (by simp [diffTA_def, b1Edges_def]) ?_
    simp only [ConcreteEdge.toEdge?_def, show e.numChars + 5 < diffNumLocs e by omega,
      show e.numChars + 6 < diffNumLocs e by omega, show e.numChars < e.numChars + 1 by omega,
      ↓reduceDIte, Option.some.injEq]
    dsimp only [eA, l5, l6]; congr 1; ext c
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Fin.ext_iff]
  let val1 : (Fin 3 → ℝ≥0) := fun c ↦ if c = ⟨0, by omega⟩ then 0 else shiftVal val 2 c
  have h2k : ((2 * (k - 1) : ℕ) : ℝ≥0) + 2 = ((2 * k : ℕ) : ℝ≥0) := by
    have hk1 := hk.1
    have hnat : 2 * (k - 1) + 2 = 2 * k := by omega
    exact_mod_cast hnat
  have hp6 : DPath e σ l6 val1 ((2 * k : ℕ) : ℝ≥0) false := by
    have hst := DPath.step hpm (by simp [diff_final_iff, l5]) heA rfl rfl (d := 2) (val' := val1)
      (by
        intro atc hatc; simp only [eA, mem_toConstraint_iff, List.mem_singleton] at hatc
        rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
        have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
        rw [← hop, ← hbd, hc0]; simpa [CompOp.eval_def, shiftVal_def] using hx0)
      ⟨fun c hc ↦ by simp only [eA, Set.mem_singleton_iff] at hc; subst hc; simp [val1],
       fun c hc ↦ by simp [eA] at hc; simp [val1, hc]⟩
      (Or.inr ⟨2 * k, ⟨e.numChars, by omega⟩, h2k, rfl, hk.2.2⟩)
    rw [h2k] at hst; simpa [eA, hnp6] using hst
  -- Final step `l6 → l7` with delay `d - 2k ≥ 2`.
  let ef : Edge (Fin (e.numChars + 1)) (Fin (diffNumLocs e)) (Fin 3) :=
    ⟨l6, toConstraint 3 [⟨0, .ge, 2⟩], none, ∅, l7⟩
  have hef : ef ∈ (diffTA' e).edges := by
    refine diff_mem_edges (ce := ⟨e.numChars + 6, [⟨0, .ge, 2⟩], none, [], e.numChars + 7⟩)
      (by simp [diffTA_def, b1Edges_def]) ?_
    simp only [ConcreteEdge.toEdge?_def, show e.numChars + 6 < diffNumLocs e by omega,
      show e.numChars + 7 < diffNumLocs e by omega, ↓reduceDIte, Option.some.injEq]
    dsimp only [ef, l6, l7]; congr 1; ext c; simp
  have hd_ge2k : ((2 * k : ℕ) : ℝ≥0) ≤ d :=
    le_trans (by exact_mod_cast (by omega : 2 * k ≤ 2 * k + 2)) hd
  let rem : ℝ≥0 := d - ((2 * k : ℕ) : ℝ≥0)
  have hrem_ge2 : (2 : ℝ≥0) ≤ rem := by
    dsimp only [rem]
    rw [le_tsub_iff_left hd_ge2k]
    have hcast : ((2 * k + 2 : ℕ) : ℝ≥0) = ((2 * k : ℕ) : ℝ≥0) + 2 := by push_cast; ring
    exact hcast ▸ hd
  have hsum_d : ((2 * k : ℕ) : ℝ≥0) + rem = d := add_tsub_cancel_of_le hd_ge2k
  have hp7 : DPath e σ l7 (shiftVal val1 rem) d false := by
    have hst := DPath.step hp6 (by simp [diff_final_iff, l6]) hef rfl rfl (d := rem)
      (val' := shiftVal val1 rem)
      (by
        intro atc hatc; simp only [ef, mem_toConstraint_iff, List.mem_singleton] at hatc
        rcases hatc with ⟨c, rfl, hclk, hop, hbd⟩
        have hc0 : atc.clock = ⟨0, by omega⟩ := Fin.ext hclk.symm
        rw [← hop, ← hbd, hc0]; simp [CompOp.eval_def, shiftVal_def, val1, hrem_ge2])
      ⟨fun _ h ↦ h.elim, fun _ _ ↦ rfl⟩ (Or.inl rfl)
    rw [hsum_d] at hst; simpa [ef, hnp7] using hst
  obtain ⟨ρ, hcomp, hdur, hpriv⟩ := dpath_to_run hp7 (by simp [diff_final_iff, l7])
  exact ⟨ρ, hcomp, fun hp ↦ Bool.false_ne_true (hpriv.mp hp), hdur⟩


end Papers.arxiv_2610_15478
