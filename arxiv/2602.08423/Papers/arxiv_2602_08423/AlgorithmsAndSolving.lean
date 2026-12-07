module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trung Kim Nguyen, Tuyen Van Kieu, Khanh
   Van To, "SAT Encodings for Bandwidth Coloring: A Systematic Design Study", arXiv:2602.08423,
   https://arxiv.org/abs/2602.08423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_08423.BlockEncodings
public import Papers.arxiv_2602_08423.Defs
public import Papers.arxiv_2602_08423.OrderEncodings
public import Papers.arxiv_2602_08423.SymmetryBreaking
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range

/-!
# DSatur Upper Bound, Incremental Solving, and Optimal Solving Algorithms

This module formalizes Section 4.2 (Algorithm 1, `alg:dsatur`, `main.tex:310-326`), Section 4.7
(incremental SAT assumptions and Algorithm 2, `alg:optimal-solving`, `main.tex:600-633`), and the
joint intended-domain non-vacuity witness on Figure 1 (`fig:bcp-example`) of Nguyen, Kieu, and To,
*SAT Encodings for Bandwidth Coloring: A Systematic Design Study* (`arXiv:2602.08423`).

## Main definitions

* `Papers.arxiv_2602_08423.saturationDegree`, `isForbiddenColor`, `smallestFeasibleColor`,
  `pickDSaturVertex`, `dsaturColoring`, `dsaturUpperBound`: Algorithm 1 (`alg:dsatur`).
* `Papers.arxiv_2602_08423.incAssumptions1G`, `incAssumptions1L`, `incAssumptions2GY`,
  `incAssumptions2GX`, `incAssumptions2LY`, `incAssumptions2LX`, `incAssumptionsX`,
  `incAssumptionsXa`: incremental span-restriction assumptions (Section 4.7).
* `Papers.arxiv_2602_08423.optimalSolveLoop`, `optimalSolveLiteral`, `optimalSolve`: literal
  and repaired versions of Algorithm 2 (`alg:optimal-solving`).

## Main results

* `dsaturColoring_valid`, `optimalSpan_le_dsaturUpperBound`: correctness of Algorithm 1.
* `encode1G_incremental_satisfiable_iff` through `encodeXa_incremental_x_satisfiable_iff`:
  equisatisfiability of incremental solving across all eight supported modes.
* `optimalSolveLiteral_exact_of_edge`, `optimalSolveLiteral_edgeless_counterexample`,
  `optimalSolve_exact`, `optimalSolve_dsatur_exact`: exactness and edgeless-graph edge-case
  analysis of Algorithm 2.
* `fig1_all_encodings_witness`: joint intended-domain non-vacuity witness on Figure 1.
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

/-! ### Algorithm 1: DSatur-Based Upper Bound Computation (`alg:dsatur`, `main.tex:310-326`) -/

/-- Saturation degree of vertex `v` under partial coloring `p`: number of distinct colors currently
assigned to neighbors of `v`. -/
def saturationDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → Option ℕ) (v : V) : ℕ :=
  ((G.neighborFinset v).biUnion fun u ↦
    match p u with
    | none => ∅
    | some cu => {cu}).card

/-- Predicate stating that color `j` is forbidden for vertex `v` under partial coloring `p`
(i.e. `j ∈ ⋃_{u ∈ N(v), p(u) = some cu} [cu - d_{v,u} + 1, cu + d_{v,u} - 1]`, line 5). -/
def isForbiddenColor {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ)
    (p : V → Option ℕ) (v : V) (j : ℕ) : Prop :=
  ∃ u : V, G.Adj v u ∧ ∃ cu : ℕ, p u = some cu ∧ Nat.dist j cu < d s(v, u)

/-- Existence of a feasible positive color not in the forbidden intervals of `v`. -/
private lemma exists_feasible_color {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : Sym2 V → ℕ) (p : V → Option ℕ) (v : V) :
    ∃ j : ℕ, 1 ≤ j ∧ ¬isForbiddenColor G d p v j := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let maxC := Finset.univ.sup fun u : V ↦ (p u).getD 0
  let M := 1 + maxC + maxEdgeWeight G d
  refine ⟨M, by omega, ?_⟩
  rintro ⟨u, huv, cu, hpu, hlt⟩
  have hcu : cu ≤ maxC := by
    have hle := Finset.le_sup (f := fun x : V ↦ (p x).getD 0) (Finset.mem_univ u)
    simpa [hpu] using hle
  have hdw : d s(v, u) ≤ maxEdgeWeight G d := weight_le_maxEdgeWeight huv
  rw [Nat.dist] at hlt
  omega

/-- The smallest positive integer color not in the forbidden intervals of `v` (Algorithm 1, line 6,
`main.tex:321`). -/
noncomputable def smallestFeasibleColor {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : Sym2 V → ℕ) (p : V → Option ℕ) (v : V) : ℕ := by
  classical
  exact Nat.find (exists_feasible_color G d p v)

private lemma smallestFeasibleColor_spec {V : Type*} [Finite V] (G : SimpleGraph V)
    (d : Sym2 V → ℕ) (p : V → Option ℕ) (v : V) :
    1 ≤ smallestFeasibleColor G d p v ∧
      ¬isForbiddenColor G d p v (smallestFeasibleColor G d p v) := by
  classical
  unfold smallestFeasibleColor
  exact Nat.find_spec (exists_feasible_color G d p v)

/-- Pick an uncolored vertex maximizing `(saturationDegree, degree)` lexicographically
(Algorithm 1, line 4, `main.tex:319`), returning `none` iff all vertices are colored. -/
noncomputable def pickDSaturVertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → Option ℕ) : Option V :=
  let uncolored := (vertexList V).filter fun v ↦ (p v).isNone
  uncolored.foldl (fun best v ↦
    match best with
    | none => some v
    | some b =>
      let sb := saturationDegree G p b
      let sv := saturationDegree G p v
      if sv > sb ∨ (sv = sb ∧ G.degree v > G.degree b) then some v else some b) none

private lemma pickDSaturVertex_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → Option ℕ) {v : V} (hv : pickDSaturVertex G p = some v) :
    p v = none := by
  have hfold : ∀ (l : List V) (acc : Option V),
      (∀ b, acc = some b → p b = none) →
      (∀ x ∈ l, p x = none) →
      ∀ r, l.foldl (fun best w ↦
        match best with
        | none => some w
        | some b =>
          let sb := saturationDegree G p b
          let sw := saturationDegree G p w
          if sw > sb ∨ (sw = sb ∧ G.degree w > G.degree b) then some w else some b) acc =
        some r → p r = none := by
    intro l
    induction l with
    | nil =>
      intro acc hacc _ r hr
      exact hacc r hr
    | cons a t ih =>
      intro acc hacc hl r hr
      refine ih _ ?_ (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) r hr
      intro b hb
      cases acc with
      | none =>
        simp only [Option.some.injEq] at hb
        exact hb ▸ hl a List.mem_cons_self
      | some c =>
        dsimp only at hb
        split_ifs at hb
        · simp only [Option.some.injEq] at hb
          exact hb ▸ hl a List.mem_cons_self
        · simp only [Option.some.injEq] at hb
          exact hb ▸ hacc c rfl
  refine hfold _ none (fun _ h ↦ by simp at h) ?_ v hv
  intro x hx
  rw [List.mem_filter] at hx
  exact Option.isNone_iff_eq_none.1 hx.2

private lemma pickDSaturVertex_isSome_of_exists_none {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Option ℕ) (h : ∃ v, p v = none) :
    (pickDSaturVertex G p).isSome = true := by
  obtain ⟨v₀, hv₀⟩ := h
  have hmem : v₀ ∈ (vertexList V).filter fun v ↦ (p v).isNone := by
    rw [List.mem_filter]
    exact ⟨mem_vertexList v₀, by simp [hv₀]⟩
  have hfold_some : ∀ (l : List V) (acc : Option V),
      (acc.isSome = true ∨ l ≠ []) →
      (l.foldl (fun best w ↦
        match best with
        | none => some w
        | some b =>
          let sb := saturationDegree G p b
          let sw := saturationDegree G p w
          if sw > sb ∨ (sw = sb ∧ G.degree w > G.degree b) then some w else some b) acc).isSome =
        true := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      rcases hacc with h1 | h2
      · exact h1
      · exact absurd rfl h2
    | cons a t ih =>
      intro acc _
      apply ih
      left
      cases acc with
      | none => rfl
      | some c => dsimp only; split_ifs <;> rfl
  unfold pickDSaturVertex
  exact hfold_some _ none (Or.inr (List.ne_nil_of_mem hmem))

/-- One iteration of the DSatur main loop (Algorithm 1, lines 3–8, `main.tex:318-323`). -/
noncomputable def dsaturStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (st : (V → Option ℕ) × ℕ) : (V → Option ℕ) × ℕ :=
  match pickDSaturVertex G st.1 with
  | none => st
  | some v =>
    let col := smallestFeasibleColor G d st.1 v
    (Function.update st.1 v (some col), max st.2 col)

/-- Final `(partialColoring, H)` state produced after `|V|` iterations of Algorithm 1. -/
noncomputable def dsaturRun {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) : (V → Option ℕ) × ℕ :=
  (dsaturStep G d)^[Fintype.card V] (fun _ ↦ none, 0)

/-- The total BCP coloring constructed by Algorithm 1 (`alg:dsatur`). -/
noncomputable def dsaturColoring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (v : V) : ℕ :=
  ((dsaturRun G d).1 v).getD 1

/-- The upper bound `H` returned by Algorithm 1 (`alg:dsatur`, `main.tex:324`). -/
noncomputable def dsaturUpperBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) : ℕ :=
  (dsaturRun G d).2

private lemma dsatur_invariant {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (t : ℕ) (ht : t ≤ Fintype.card V) :
    let st := (dsaturStep G d)^[t] (fun _ ↦ none, 0)
    (Finset.univ.filter fun v : V ↦ (st.1 v).isSome).card = t ∧
    (∀ v cu, st.1 v = some cu → 1 ≤ cu) ∧
    (∀ u v cu cv, G.Adj u v → st.1 u = some cu → st.1 v = some cv →
      d s(u, v) ≤ Nat.dist cu cv) ∧
    st.2 = Finset.univ.sup fun v : V ↦ (st.1 v).getD 0 := by
  induction t with
  | zero =>
    refine ⟨by simp, fun _ _ h ↦ by simp at h, fun _ _ _ _ _ h _ ↦ by simp at h, ?_⟩
    exact (le_antisymm (Nat.zero_le _) (Finset.sup_le fun _ _ ↦ le_rfl))
  | succ m ih =>
    obtain ⟨hcard, hpos, hdist, hspan⟩ := ih (by omega)
    set st := (dsaturStep G d)^[m] (fun _ ↦ none, 0)
    have hexNone : ∃ v : V, st.1 v = none := by
      by_contra hnone
      push Not at hnone
      have hall : (Finset.univ.filter fun v : V ↦ (st.1 v).isSome) = Finset.univ := by
        ext v
        simp [Option.isSome_iff_ne_none, hnone v]
      have : Fintype.card V = m := by rw [← Finset.card_univ, ← hall]; exact hcard
      omega
    have hsome := pickDSaturVertex_isSome_of_exists_none G st.1 hexNone
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
    have hvNone : st.1 v = none := pickDSaturVertex_spec G st.1 hv
    have hstepEq : (dsaturStep G d)^[m + 1] (fun _ ↦ none, 0) =
        (Function.update st.1 v (some (smallestFeasibleColor G d st.1 v)),
         max st.2 (smallestFeasibleColor G d st.1 v)) := by
      rw [Function.iterate_succ_apply']
      change dsaturStep G d st = _
      unfold dsaturStep
      rw [hv]
    rw [hstepEq]
    dsimp only
    obtain ⟨hcolPos, hcolNotForb⟩ := smallestFeasibleColor_spec G d st.1 v
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun x : V ↦
          (Function.update st.1 v (some (smallestFeasibleColor G d st.1 v)) x).isSome) =
          insert v (Finset.univ.filter fun x : V ↦ (st.1 x).isSome) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hx : x = v
        · subst hx; simp
        · simp [hx]
      have hvNotMem : v ∉ Finset.univ.filter fun x : V ↦ (st.1 x).isSome := by
        simp [hvNone]
      rw [hfilt, Finset.card_insert_of_notMem hvNotMem, hcard]
    · intro x cx hcx
      by_cases hx : x = v
      · subst hx
        simp only [Function.update_self, Option.some.injEq] at hcx
        exact hcx ▸ hcolPos
      · rw [Function.update_of_ne hx] at hcx
        exact hpos x cx hcx
    · intro x y cx cy hxy hcx hcy
      by_cases hx : x = v
      · subst hx
        have hny : y ≠ x := (G.ne_of_adj hxy).symm
        simp only [Function.update_self, Option.some.injEq] at hcx
        rw [Function.update_of_ne hny] at hcy
        subst hcx
        by_contra hlt
        push Not at hlt
        exact hcolNotForb ⟨y, hxy, cy, hcy, hlt⟩
      · by_cases hy : y = v
        · subst hy
          simp only [Function.update_self, Option.some.injEq] at hcy
          rw [Function.update_of_ne hx] at hcx
          subst hcy
          by_contra hlt
          push Not at hlt
          rw [Nat.dist_comm, Sym2.eq_swap] at hlt
          exact hcolNotForb ⟨x, hxy.symm, cx, hcx, hlt⟩
        · rw [Function.update_of_ne hx] at hcx
          rw [Function.update_of_ne hy] at hcy
          exact hdist x y cx cy hxy hcx hcy
    · rw [hspan]
      apply le_antisymm
      · refine max_le ?_ ?_
        · refine Finset.sup_le fun x _ ↦ ?_
          by_cases hx : x = v
          · subst hx
            simp only [hvNone, Option.getD_none, Nat.zero_le]
          · have hle := Finset.le_sup
              (f := fun y : V ↦
                (Function.update st.1 v (some (smallestFeasibleColor G d st.1 v)) y).getD 0)
              (Finset.mem_univ x)
            simpa [Function.update_of_ne hx] using hle
        · have hle := Finset.le_sup
            (f := fun y : V ↦
              (Function.update st.1 v (some (smallestFeasibleColor G d st.1 v)) y).getD 0)
            (Finset.mem_univ v)
          simpa using hle
      · refine Finset.sup_le fun x _ ↦ ?_
        by_cases hx : x = v
        · subst hx; simp
        · rw [Function.update_of_ne hx]
          exact le_max_of_le_left
            (Finset.le_sup (f := fun y : V ↦ (st.1 y).getD 0) (Finset.mem_univ x))

/-- **Algorithm 1 (`alg:dsatur`, `main.tex:310-326`) correctness**: DSatur produces a valid BCP
coloring whose span equals `dsaturUpperBound G d`. -/
theorem dsaturColoring_valid {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) :
    IsValidBCPColoring G d (dsaturColoring G d) ∧
      coloringSpan (dsaturColoring G d) = dsaturUpperBound G d := by
  obtain ⟨hcard, hpos, hdist, hspan⟩ := dsatur_invariant G d (Fintype.card V) le_rfl
  have hcard' : (Finset.univ.filter fun v : V ↦ ((dsaturRun G d).1 v).isSome).card =
      Fintype.card V := hcard
  have hall : ∀ v : V, ((dsaturRun G d).1 v).isSome = true := by
    have hEq : (Finset.univ.filter fun v : V ↦ ((dsaturRun G d).1 v).isSome) = Finset.univ :=
      Finset.eq_univ_of_card _ hcard'
    intro v
    have hv : v ∈ Finset.univ.filter fun v : V ↦ ((dsaturRun G d).1 v).isSome := by
      rw [hEq]; exact Finset.mem_univ v
    exact (Finset.mem_filter.1 hv).2
  have hval : ∀ v : V, (dsaturRun G d).1 v = some (dsaturColoring G d v) := by
    intro v
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hall v)
    simp [dsaturColoring, hc]
  refine ⟨isValidBCPColoring_iff.2 ⟨fun v ↦ hpos v _ (hval v),
    fun u v huv ↦ hdist u v _ _ huv (hval u) (hval v)⟩, ?_⟩
  change coloringSpan (dsaturColoring G d) = ((dsaturStep G d)^[Fintype.card V] (fun _ ↦ none, 0)).2
  rw [hspan]
  apply le_antisymm
  · refine coloringSpan_le_iff.2 fun v ↦ ?_
    have hv : ((dsaturStep G d)^[Fintype.card V] (fun _ ↦ none, 0)).1 v =
        some (dsaturColoring G d v) := hval v
    have hle := Finset.le_sup
      (f := fun x : V ↦ (((dsaturStep G d)^[Fintype.card V] (fun _ ↦ none, 0)).1 x).getD 0)
      (Finset.mem_univ v)
    rw [hv, Option.getD_some] at hle
    exact hle
  · refine Finset.sup_le fun v _ ↦ ?_
    have hv : ((dsaturStep G d)^[Fintype.card V] (fun _ ↦ none, 0)).1 v =
        some (dsaturColoring G d v) := hval v
    rw [hv, Option.getD_some]
    exact le_coloringSpan (dsaturColoring G d) v

/-- Algorithm 1 (`alg:dsatur`) returns a valid upper bound on the optimal BCP span `k*`. -/
theorem optimalSpan_le_dsaturUpperBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ) :
    optimalSpan G d ≤ dsaturUpperBound G d := by
  obtain ⟨hvalid, hspan⟩ := dsaturColoring_valid G d
  exact optimalSpan_le_iff.2 (hasValidBCPColoring_iff.2
    ⟨dsaturColoring G d, hvalid, fun v ↦ hspan ▸ le_coloringSpan _ v⟩)

/-! ### Section 4.7: Incremental SAT Assumptions (`main.tex:617, 632`) -/

/-- Shared threshold-extraction helper for decreasing (`1G`/`2G`) incremental assignments. -/
private lemma exists_color_dec_le {k : ℕ} (hk : 1 ≤ k) {f : ℤ → Bool}
    (hbase : f 1 = true) (hcap : f ((k : ℤ) + 1) = false)
    (hstep : ∀ j : ℤ, f (j + 1) = true → f j = true) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, f j = true ↔ j ≤ c := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ f ((m : ℤ) + 1) = false := ⟨k, hk, hcap⟩
  let c := Nat.find hex
  have hc1 : 1 ≤ c := (Nat.find_spec hex).1
  have hck : c ≤ k := Nat.find_min' hex ⟨hk, hcap⟩
  have hfc1 : f ((c : ℤ) + 1) = false := (Nat.find_spec hex).2
  have hfc : f (c : ℤ) = true := by
    by_cases heq : c = 1
    · rw [heq]; exact hbase
    · have hmin := Nat.find_min hex (m := c - 1) (by omega)
      have hne : f (((c - 1 : ℕ) : ℤ) + 1) ≠ false := fun hf ↦ hmin ⟨by omega, hf⟩
      have hcast : (((c - 1 : ℕ) : ℤ) + 1) = (c : ℤ) := by omega
      rw [hcast] at hne
      exact Bool.eq_true_of_not_eq_false hne
  refine ⟨c, hc1, hck, fun j ↦ ⟨?_, ?_⟩⟩
  · intro hfj
    by_contra hgt
    push Not at hgt
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (c : ℤ) + 1 + n := ⟨(j - c - 1).toNat, by omega⟩
    clear hgt
    induction n with
    | zero => simp [hfc1] at hfj
    | succ m ih =>
      apply ih
      have hcast : (c : ℤ) + 1 + ↑(m + 1) = ((c : ℤ) + 1 + m) + 1 := by omega
      rw [hcast] at hfj
      exact hstep _ hfj
  · intro hjle
    obtain ⟨n, hEq⟩ : ∃ n : ℕ, (c : ℤ) = j + n := ⟨(c - j).toNat, by omega⟩
    clear hjle
    induction n generalizing j with
    | zero =>
      have hjc : j = c := by omega
      rwa [hjc]
    | succ m ih => exact hstep j (ih (j + 1) (by omega))

/-- Shared threshold-extraction helper for increasing (`1L`/`2L`) incremental assignments. -/
private lemma exists_color_inc_le {k : ℕ} (hk : 1 ≤ k) {f : ℤ → Bool}
    (hzero : f 0 = false) (hcap : f (k : ℤ) = true)
    (hstep : ∀ j : ℤ, f j = true → f (j + 1) = true) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, f j = true ↔ (c : ℤ) ≤ j := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ f (m : ℤ) = true := ⟨k, hk, hcap⟩
  let c := Nat.find hex
  have hc1 : 1 ≤ c := (Nat.find_spec hex).1
  have hck : c ≤ k := Nat.find_min' hex ⟨hk, hcap⟩
  have hfc : f (c : ℤ) = true := (Nat.find_spec hex).2
  have hfc1 : f ((c : ℤ) - 1) = false := by
    by_cases heq : c = 1
    · rw [heq]; simpa using hzero
    · have hmin := Nat.find_min hex (m := c - 1) (by omega)
      have hne : f ((c - 1 : ℕ) : ℤ) ≠ true := fun ht ↦ hmin ⟨by omega, ht⟩
      have hcast : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
      rw [hcast] at hne
      exact Bool.eq_false_iff.2 hne
  refine ⟨c, hc1, hck, fun j ↦ ⟨?_, ?_⟩⟩
  · intro hfj
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hEq⟩ : ∃ n : ℕ, (c : ℤ) - 1 = j + n := ⟨(c - 1 - j).toNat, by omega⟩
    clear hlt
    induction n generalizing j with
    | zero =>
      have hjc : j = (c : ℤ) - 1 := by omega
      rw [hjc, hfc1] at hfj
      simp at hfj
    | succ m ih => exact ih (j + 1) (hstep j hfj) (by omega)
  · intro hcle
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (c : ℤ) + n := ⟨(j - c).toNat, by omega⟩
    clear hcle
    induction n with
    | zero => simpa using hfc
    | succ m ih =>
      have hcast : (c : ℤ) + ↑(m + 1) = ((c : ℤ) + m) + 1 := by omega
      rw [hcast]
      exact hstep _ ih

/-- Incremental `y`-assumptions restricting `1G` at span `H` to span `≤ k`: `¬y_{u, k+1}`. -/
noncomputable def incAssumptions1G (V : Type*) [Fintype V] (H k : ℕ) : CNF (Var1G V H) :=
  (vertexList V).flatMap fun u ↦ mkClause [lit1G H u ((k : ℤ) + 1) false]

/-- Incremental `y`-assumptions restricting `1L` at span `H` to span `≤ k`: `y_{u, k}`. -/
noncomputable def incAssumptions1L (V : Type*) [Fintype V] (H k : ℕ) : CNF (Var1L V H) :=
  (vertexList V).flatMap fun u ↦ mkClause [lit1L H u (k : ℤ) true]

/-- Incremental `y`-assumptions restricting `2G` at span `H` to span `≤ k`: `¬y_{u, k+1}`. -/
noncomputable def incAssumptions2GY (V : Type*) [Fintype V] (H k : ℕ) : CNF (Var2G V H) :=
  (vertexList V).flatMap fun u ↦ mkClause [lit2GY H u ((k : ℤ) + 1) false]

/-- Incremental `x`-assumptions restricting `2G` at span `H` to span `≤ k`:
`¬x_{u, j}` for `k < j ≤ H`. -/
noncomputable def incAssumptions2GX (V : Type*) [Fintype V] (H k : ℕ) : CNF (Var2G V H) :=
  (vertexList V).flatMap fun u ↦
    (List.range' (k + 1) (H - k)).flatMap fun (j : ℕ) ↦ mkClause [lit2GX H u (j : ℤ) false]

/-- Incremental `y`-assumptions restricting `2L` at span `H` to span `≤ k`: `y_{u, k}`. -/
noncomputable def incAssumptions2LY (V : Type*) [Fintype V] (H k : ℕ) : CNF (Var2L V H) :=
  (vertexList V).flatMap fun u ↦ mkClause [lit2LY H u (k : ℤ) true]

/-- Incremental `x`-assumptions restricting `2L` at span `H` to span `≤ k`:
`¬x_{u, j}` for `k < j ≤ H`. -/
noncomputable def incAssumptions2LX (V : Type*) [Fintype V] (H k : ℕ) : CNF (Var2L V H) :=
  (vertexList V).flatMap fun u ↦
    (List.range' (k + 1) (H - k)).flatMap fun (j : ℕ) ↦ mkClause [lit2LX H u (j : ℤ) false]

/-- Incremental `x`-assumptions restricting `X` at span `H` to span `≤ k`:
`¬x_{u, j}` for `k < j ≤ H`. -/
noncomputable def incAssumptionsX (V : Type*) [Fintype V] (H k : ℕ) : CNF (VarBlockX V) :=
  (vertexList V).flatMap fun u ↦
    (List.range' (k + 1) (H - k)).map fun (j : ℕ) ↦ [(.x u j, false)]

/-- Incremental `x`-assumptions restricting `Xa` at span `H` to span `≤ k`:
`¬x_{u, j}` for `k < j ≤ H`. -/
noncomputable def incAssumptionsXa (V : Type*) [Fintype V] (H k : ℕ) : CNF (VarBlockXa V) :=
  (vertexList V).flatMap fun u ↦
    (List.range' (k + 1) (H - k)).map fun (j : ℕ) ↦ [(.base (.x u j), false)]

/-- Incremental `1G` solving (`y`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encode1G_incremental_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {H k : ℕ} (hkH : k ≤ H) :
    (encode1G G d H ++ incAssumptions1G V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true, eval_encode1G_iff] at hσ
    obtain ⟨⟨hbase, hord, hdist⟩, hass⟩ := hσ
    simp only [incAssumptions1G, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit1G, mem_vertexList, true_implies,
      beq_iff_eq] at hass
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have h1 := hbase u; have h2 := hass u; simp [h1] at h2⟩
      exact hasValidBCPColoring_iff.2 ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
          ∀ j : ℤ, eval1G H σ u j = true ↔ j ≤ c := by
        intro u
        refine exists_color_dec_le (by omega) (hbase u) (hass u) fun j hj ↦ ?_
        by_cases h1 : j ≤ 1
        · exact eval1G_of_le_one σ u h1 (by omega)
        · by_cases h2 : j + 1 > H
          · rw [eval1G_of_gt σ u h2] at hj; cases hj
          · have hcast1 : ((j + 1).toNat : ℤ) = j + 1 := by omega
            have hcast2 : (((j + 1).toNat : ℤ) - 1) = j := by omega
            rw [← hcast2]
            exact hord u (j + 1).toNat (by omega) (by omega) (by rwa [hcast1])
      choose c hc1 hck hiff using hcol
      refine hasValidBCPColoring_iff.2 ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval1G H σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval1G H σ u ((c u : ℤ) + 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      rcases hdist huv (c u) (hc1 u) ((hck u).trans hkH) hcuT hcuF with hvF | hvT
      · have hnot : ¬((c u : ℤ) - (d s(u, v) : ℤ) + 1 ≤ c v) := fun h ↦ by
          have := (hiff v _).2 h; simp [hvF] at this
        rw [Nat.dist]; omega
      · have hle := (hiff v _).1 hvT; rw [Nat.dist]; omega
  · intro hcol
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var1G V H → Bool := fun p ↦ decide (p.2.val + 2 ≤ c p.1)
    have heval : ∀ u : V, ∀ j : ℤ, eval1G H σ u j = true ↔ j ≤ c u :=
      eval1G_of_coloring hpos (fun u ↦ (hle u).trans hkH)
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode1G_iff σ).2 ⟨fun u ↦ (heval u 1).2 (by have := hpos u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u j).1 hj; omega),
      fun u v huv j _ _ hju hju1 ↦ ?_⟩, ?_⟩
    · have hjle := (heval u j).1 hju
      have hjge : ¬((j : ℤ) + 1 ≤ c u) := fun h ↦ by have := (heval u _).2 h; simp [hju1] at this
      have hcu : c u = j := by omega
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total j (c v) with hle' | hge'
      · right; exact (heval v _).2 (by omega)
      · left; exact Bool.eq_false_iff.2 fun h ↦ by have := (heval v _).1 h; omega
    · simp only [incAssumptions1G, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
        List.mem_singleton, exists_eq_left, symLit_eval_lit1G, mem_vertexList, true_implies,
        beq_iff_eq]
      intro u
      exact Bool.eq_false_iff.2 fun ht ↦ by have := (heval u _).1 ht; have := hle u; omega

/-- Incremental `1L` solving (`y`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encode1L_incremental_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {H k : ℕ} (hkH : k ≤ H) :
    (encode1L G d H ++ incAssumptions1L V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true, eval_encode1L_iff] at hσ
    obtain ⟨⟨_, hord, hdist⟩, hass⟩ := hσ
    simp only [incAssumptions1L, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit1L, mem_vertexList, true_implies,
      beq_iff_eq] at hass
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have h1 := hass u; rw [eval1L_of_le_zero σ u (by omega)] at h1; cases h1⟩
      exact hasValidBCPColoring_iff.2 ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
          ∀ j : ℤ, eval1L H σ u j = true ↔ (c : ℤ) ≤ j := by
        intro u
        refine exists_color_inc_le (by omega) (eval1L_of_le_zero σ u le_rfl) (hass u) fun j hj ↦ ?_
        by_cases h1 : j ≤ 0
        · rw [eval1L_of_le_zero σ u h1] at hj; cases hj
        · by_cases h2 : j + 1 ≥ H
          · exact eval1L_of_ge σ u (by omega) h2
          · have hcast : (j.toNat : ℤ) = j := by omega
            rw [← hcast]
            exact hord u j.toNat (by omega) (by omega) (by rwa [hcast])
      choose c hc1 hck hiff using hcol
      refine hasValidBCPColoring_iff.2 ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval1L H σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval1L H σ u ((c u : ℤ) - 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      rcases hdist huv (c u) (hc1 u) ((hck u).trans hkH) hcuT hcuF with hvT | hvF
      · have hle := (hiff v _).1 hvT; rw [Nat.dist]; omega
      · have hnot : ¬((c v : ℤ) ≤ (c u : ℤ) + (d s(u, v) : ℤ) - 1) := fun h ↦ by
          have := (hiff v _).2 h; simp [hvF] at this
        rw [Nat.dist]; omega
  · intro hcol
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var1L V H → Bool := fun p ↦ decide (c p.1 ≤ p.2.val + 1)
    have heval : ∀ u : V, ∀ j : ℤ, eval1L H σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval1L_of_coloring hpos (fun u ↦ (hle u).trans hkH)
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode1L_iff σ).2 ⟨fun u ↦ (heval u H).2 (by have := hle u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u j).1 hj; omega),
      fun u v huv j _ _ hju hju1 ↦ ?_⟩, ?_⟩
    · have hjge := (heval u j).1 hju
      have hjle : ¬((c u : ℤ) ≤ (j : ℤ) - 1) := fun h ↦ by
        have := (heval u _).2 h; simp [hju1] at this
      have hcu : c u = j := by omega
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total (c v) j with hle' | hge'
      · left; exact (heval v _).2 (by omega)
      · right; exact Bool.eq_false_iff.2 fun h ↦ by have := (heval v _).1 h; omega
    · simp only [incAssumptions1L, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
        List.mem_singleton, exists_eq_left, symLit_eval_lit1L, mem_vertexList, true_implies,
        beq_iff_eq]
      intro u
      exact (heval u k).2 (by have := hle u; omega)

/-- Incremental `2G` solving (`y`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encode2G_incremental_y_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {H k : ℕ} (hkH : k ≤ H) :
    (encode2G G d H ++ incAssumptions2GY V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true, eval_encode2G_iff] at hσ
    obtain ⟨⟨hbase, hchan, hord, hdist⟩, hass⟩ := hσ
    simp only [incAssumptions2GY, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit2GY, mem_vertexList, true_implies,
      beq_iff_eq] at hass
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have h1 := hbase u; have h2 := hass u; simp [h1] at h2⟩
      exact hasValidBCPColoring_iff.2 ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
          ∀ j : ℤ, eval2GY H σ u j = true ↔ j ≤ c := by
        intro u
        refine exists_color_dec_le (by omega) (hbase u) (hass u) fun j hj ↦ ?_
        by_cases h1 : j = 1
        · rw [h1]; exact hbase u
        · by_cases hlt : j < 1
          · exact eval2GY_of_lt_one σ u hlt (by omega)
          · by_cases h2 : j + 1 > H
            · rw [eval2GY_of_gt σ u h2] at hj; cases hj
            · have hcast1 : ((j + 1).toNat : ℤ) = j + 1 := by omega
              have hcast2 : (((j + 1).toNat : ℤ) - 1) = j := by omega
              rw [← hcast2]
              exact hord u (j + 1).toNat (by omega) (by omega) (by rwa [hcast1])
      choose c hc1 hck hiff using hcol
      refine hasValidBCPColoring_iff.2 ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval2GY H σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval2GY H σ u ((c u : ℤ) + 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      have hxuT := (hchan u (c u) (hc1 u) ((hck u).trans hkH)).2 ⟨hcuT, hcuF⟩
      rcases hdist huv (c u) (hc1 u) ((hck u).trans hkH) hxuT with hvF | hvT
      · have hnot : ¬((c u : ℤ) - (d s(u, v) : ℤ) + 1 ≤ c v) := fun h ↦ by
          have := (hiff v _).2 h; simp [hvF] at this
        rw [Nat.dist]; omega
      · have hle := (hiff v _).1 hvT; rw [Nat.dist]; omega
  · intro hcol
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2G V H → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (p.2.val + 1 ≤ c p.1))
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2GY H σ u j = true ↔ j ≤ c u :=
      eval2GY_of_coloring hpos (fun u ↦ (hle u).trans hkH)
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ H → (eval2GX H σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjH ↦ eval2GX_of_coloring c u hj1 hjH
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode2G_iff σ).2 ⟨fun u ↦ (hevalY u 1).2 (by have := hpos u; omega),
      fun u j hj1 hjH ↦ by
        simp only [hevalX u j hj1 hjH, hevalY u j, Bool.eq_false_iff, ne_eq,
          hevalY u ((j : ℤ) + 1)]
        omega,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjH hxu ↦ ?_⟩, ?_⟩
    · have hcu := (hevalX u j hj1 hjH).1 hxu
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total j (c v) with hle' | hge'
      · right; exact (hevalY v _).2 (by omega)
      · left; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega
    · simp only [incAssumptions2GY, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
        List.mem_singleton, exists_eq_left, symLit_eval_lit2GY, mem_vertexList, true_implies,
        beq_iff_eq]
      intro u
      exact Bool.eq_false_iff.2 fun ht ↦ by have := (hevalY u _).1 ht; have := hle u; omega

/-- Incremental `2G` solving (`x`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encode2G_incremental_x_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {H k : ℕ} (hkH : k ≤ H) :
    (encode2G G d H ++ incAssumptions2GX V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨_, hchan, _, _⟩ := (eval_encode2G_iff σ).1 hσ.1
    have hass := hσ.2
    simp only [incAssumptions2GX, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit2GX, mem_vertexList, true_implies,
      List.mem_range'_1, beq_iff_eq] at hass
    refine (encode2G_incremental_y_satisfiable_iff hkH).1 ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨hσ.1, ?_⟩
    simp only [incAssumptions2GY, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit2GY, mem_vertexList, true_implies,
      beq_iff_eq]
    intro u
    by_contra hne
    have hT : eval2GY H σ u ((k : ℤ) + 1) = true := Bool.eq_true_of_not_eq_false hne
    have hstep : ∀ n : ℕ, k + 1 + n ≤ H → eval2GY H σ u ((k + 1 + n : ℕ) : ℤ) = true := by
      intro n
      induction n with
      | zero => intro _; simpa using hT
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        by_contra hf
        have hF := Bool.eq_false_iff.2 hf
        have hcast : ((k + 1 + m : ℕ) : ℤ) + 1 = ((k + 1 + (m + 1) : ℕ) : ℤ) := by omega
        have hxT := (hchan u (k + 1 + m) (by omega) (by omega)).2 ⟨hprev, hcast.symm ▸ hF⟩
        have hxF := hass u (k + 1 + m) ⟨by omega, by omega⟩
        rw [hxT] at hxF
        simp at hxF
    by_cases hkEq : k = H
    · subst hkEq; rw [eval2GY_of_gt σ u (by omega)] at hT; cases hT
    · have hHT := hstep (H - (k + 1)) (by omega)
      have hcast : k + 1 + (H - (k + 1)) = H := by omega
      rw [hcast] at hHT
      have hH1F : eval2GY H σ u ((H : ℤ) + 1) = false := eval2GY_of_gt σ u (by omega)
      have hxT := (hchan u H (by omega) le_rfl).2 ⟨hHT, hH1F⟩
      have hxF := hass u H ⟨by omega, by omega⟩
      rw [hxT] at hxF
      simp at hxF
  · intro hcol
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2G V H → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (p.2.val + 1 ≤ c p.1))
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2GY H σ u j = true ↔ j ≤ c u :=
      eval2GY_of_coloring hpos (fun u ↦ (hle u).trans hkH)
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ H → (eval2GX H σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjH ↦ eval2GX_of_coloring c u hj1 hjH
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode2G_iff σ).2 ⟨fun u ↦ (hevalY u 1).2 (by have := hpos u; omega),
      fun u j hj1 hjH ↦ by
        simp only [hevalX u j hj1 hjH, hevalY u j, Bool.eq_false_iff, ne_eq,
          hevalY u ((j : ℤ) + 1)]
        omega,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjH hxu ↦ ?_⟩, ?_⟩
    · have hcu := (hevalX u j hj1 hjH).1 hxu
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total j (c v) with hle' | hge'
      · right; exact (hevalY v _).2 (by omega)
      · left; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega
    · simp only [incAssumptions2GX, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
        List.mem_singleton, exists_eq_left, symLit_eval_lit2GX, mem_vertexList, true_implies,
        List.mem_range'_1, beq_iff_eq]
      intro u j ⟨hj1, hj2⟩
      exact Bool.eq_false_iff.2 fun ht ↦ by
        have := (hevalX u j (by omega) (by omega)).1 ht; have := hle u; omega

/-- Incremental `2L` solving (`y`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encode2L_incremental_y_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {H k : ℕ} (hkH : k ≤ H) :
    (encode2L G d H ++ incAssumptions2LY V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true, eval_encode2L_iff] at hσ
    obtain ⟨⟨hbase, hchan, hord, hdist⟩, hass⟩ := hσ
    simp only [incAssumptions2LY, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit2LY, mem_vertexList, true_implies,
      beq_iff_eq] at hass
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have h1 := hass u; rw [eval2LY_of_le_zero σ u (by omega)] at h1; cases h1⟩
      exact hasValidBCPColoring_iff.2 ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
          ∀ j : ℤ, eval2LY H σ u j = true ↔ (c : ℤ) ≤ j := by
        intro u
        refine exists_color_inc_le (by omega) (eval2LY_of_le_zero σ u le_rfl) (hass u) fun j hj ↦ ?_
        by_cases h1 : j ≤ 0
        · rw [eval2LY_of_le_zero σ u h1] at hj; cases hj
        · by_cases h2 : j + 1 > H
          · exact eval2LY_of_gt σ u (by omega) h2
          · by_cases hEq : j + 1 = H
            · rw [hEq]; exact hbase u
            · have hcast : (j.toNat : ℤ) = j := by omega
              rw [← hcast]
              exact hord u j.toNat (by omega) (by omega) (by rwa [hcast])
      choose c hc1 hck hiff using hcol
      refine hasValidBCPColoring_iff.2 ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval2LY H σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval2LY H σ u ((c u : ℤ) - 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      have hxuT := (hchan u (c u) (hc1 u) ((hck u).trans hkH)).2 ⟨hcuT, hcuF⟩
      rcases hdist huv (c u) (hc1 u) ((hck u).trans hkH) hxuT with hvT | hvF
      · have hle := (hiff v _).1 hvT; rw [Nat.dist]; omega
      · have hnot : ¬((c v : ℤ) ≤ (c u : ℤ) + (d s(u, v) : ℤ) - 1) := fun h ↦ by
          have := (hiff v _).2 h; simp [hvF] at this
        rw [Nat.dist]; omega
  · intro hcol
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2L V H → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (c p.1 ≤ p.2.val + 1))
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2LY H σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval2LY_of_coloring hpos (fun u ↦ (hle u).trans hkH)
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ H → (eval2LX H σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjH ↦ eval2LX_of_coloring c u hj1 hjH
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode2L_iff σ).2 ⟨fun u ↦ (hevalY u H).2 (by have := hle u; omega),
      fun u j hj1 hjH ↦ by
        simp only [hevalX u j hj1 hjH, hevalY u j, Bool.eq_false_iff, ne_eq,
          hevalY u ((j : ℤ) - 1)]
        omega,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjH hxu ↦ ?_⟩, ?_⟩
    · have hcu := (hevalX u j hj1 hjH).1 hxu
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total (c v) j with hle' | hge'
      · left; exact (hevalY v _).2 (by omega)
      · right; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega
    · simp only [incAssumptions2LY, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
        List.mem_singleton, exists_eq_left, symLit_eval_lit2LY, mem_vertexList, true_implies,
        beq_iff_eq]
      intro u
      exact (hevalY u k).2 (by have := hle u; omega)

/-- Incremental `2L` solving (`x`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encode2L_incremental_x_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {H k : ℕ} (hkH : k ≤ H) :
    (encode2L G d H ++ incAssumptions2LX V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨hbase, hchan, _, _⟩ := (eval_encode2L_iff σ).1 hσ.1
    have hass := hσ.2
    simp only [incAssumptions2LX, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit2LX, mem_vertexList, true_implies,
      List.mem_range'_1, beq_iff_eq] at hass
    refine (encode2L_incremental_y_satisfiable_iff hkH).1 ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨hσ.1, ?_⟩
    simp only [incAssumptions2LY, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
      List.mem_singleton, exists_eq_left, symLit_eval_lit2LY, mem_vertexList, true_implies,
      beq_iff_eq]
    intro u
    have hdown : ∀ n : ℕ, n ≤ H - k → eval2LY H σ u ((H - n : ℕ) : ℤ) = true := by
      intro n
      induction n with
      | zero => intro _; simpa using hbase u
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        by_contra hf
        have hF := Bool.eq_false_iff.2 hf
        have hcast : ((H - m : ℕ) : ℤ) - 1 = ((H - (m + 1) : ℕ) : ℤ) := by omega
        have hxT := (hchan u (H - m) (by omega) (by omega)).2 ⟨hprev, hcast.symm ▸ hF⟩
        have hxF := hass u (H - m) ⟨by omega, by omega⟩
        rw [hxT] at hxF
        simp at hxF
    have hres := hdown (H - k) le_rfl
    have hsub : H - (H - k) = k := by omega
    rwa [hsub] at hres
  · intro hcol
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2L V H → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (c p.1 ≤ p.2.val + 1))
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2LY H σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval2LY_of_coloring hpos (fun u ↦ (hle u).trans hkH)
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ H → (eval2LX H σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjH ↦ eval2LX_of_coloring c u hj1 hjH
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode2L_iff σ).2 ⟨fun u ↦ (hevalY u H).2 (by have := hle u; omega),
      fun u j hj1 hjH ↦ by
        simp only [hevalX u j hj1 hjH, hevalY u j, Bool.eq_false_iff, ne_eq,
          hevalY u ((j : ℤ) - 1)]
        omega,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjH hxu ↦ ?_⟩, ?_⟩
    · have hcu := (hevalX u j hj1 hjH).1 hxu
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total (c v) j with hle' | hge'
      · left; exact (hevalY v _).2 (by omega)
      · right; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega
    · simp only [incAssumptions2LX, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff,
        List.mem_singleton, exists_eq_left, symLit_eval_lit2LX, mem_vertexList, true_implies,
        List.mem_range'_1, beq_iff_eq]
      intro u j ⟨hj1, hj2⟩
      exact Bool.eq_false_iff.2 fun ht ↦ by
        have := (hevalX u j (by omega) (by omega)).1 ht; have := hle u; omega

/-- Incremental `X` solving (`x`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encodeX_incremental_x_satisfiable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) {w : V → ℕ} (hw : ∀ u, 1 ≤ w u)
    {H k : ℕ} (hkH : k ≤ H) :
    (encodeX G d w H ++ incAssumptionsX V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨c, hvalid, hleH, hx⟩ := eval_encodeX_sound hd hw hσ.1
    have hass := hσ.2
    simp only [incAssumptionsX, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      mem_vertexList, true_implies, List.mem_range'_1, Clause.eval_eq_true_iff, List.mem_singleton,
      exists_eq_left] at hass
    refine hasValidBCPColoring_iff.2 ⟨c, hvalid, fun u ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hcu := hleH u
    have hpos := (isValidBCPColoring_iff.1 hvalid).1 u
    have hT := (hx u (c u) hpos hcu).2 rfl
    have hF := hass u (c u) ⟨by omega, by omega⟩
    simp [hT] at hF
  · intro hcol
    obtain ⟨c, hvalid, hlek⟩ := hasValidBCPColoring_iff.1 hcol
    refine ⟨canonicalAssignX c, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨eval_encodeX_complete hd hw hvalid (fun v ↦ (hlek v).trans hkH), ?_⟩
    simp only [incAssumptionsX, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      mem_vertexList, true_implies, List.mem_range'_1, Clause.eval_eq_true_iff, List.mem_singleton,
      exists_eq_left, canonicalAssignX_x]
    intro u j ⟨hj1, _⟩
    have := hlek u
    exact decide_eq_false (by omega)

/-- Incremental `Xa` solving (`x`-assumptions) at span `k ≤ H` is equisatisfiable with span `≤ k`.
-/
theorem encodeXa_incremental_x_satisfiable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) {w : V → ℕ} (hw : ∀ u, 1 ≤ w u)
    {H k : ℕ} (hkH : k ≤ H) :
    (encodeXa G d w H ++ incAssumptionsXa V H k).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    obtain ⟨c, hvalid, hleH, hx⟩ := eval_encodeXa_sound hd hw hσ.1
    have hass := hσ.2
    simp only [incAssumptionsXa, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      mem_vertexList, true_implies, List.mem_range'_1, Clause.eval_eq_true_iff, List.mem_singleton,
      exists_eq_left] at hass
    refine hasValidBCPColoring_iff.2 ⟨c, hvalid, fun u ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hcu := hleH u
    have hpos := (isValidBCPColoring_iff.1 hvalid).1 u
    have hT := (hx u (c u) hpos hcu).2 rfl
    have hF := hass u (c u) ⟨by omega, by omega⟩
    simp [hT] at hF
  · intro hcol
    obtain ⟨c, hvalid, hlek⟩ := hasValidBCPColoring_iff.1 hcol
    refine ⟨canonicalAssignXa c, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨eval_encodeXa_complete hd hw hvalid (fun v ↦ (hlek v).trans hkH), ?_⟩
    simp only [incAssumptionsXa, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      mem_vertexList, true_implies, List.mem_range'_1, Clause.eval_eq_true_iff, List.mem_singleton,
      exists_eq_left, canonicalAssignXa_x]
    intro u j ⟨hj1, _⟩
    have := hlek u
    exact decide_eq_false (by omega)

/-! ### Algorithm 2: Optimal Solving for BCP (`alg:optimal-solving`, `main.tex:602-628`) -/

/-- Decrementing SAT-solving loop of Algorithm 2 (lines 7–11, `main.tex:614-624`): while
`res = true` and `k > 1`, decrements `k` and queries `sat (k - 1)`. -/
def optimalSolveLoop (sat : ℕ → Bool) : ℕ → Bool → ℕ × Bool
  | 0, res => (0, res)
  | 1, res => (1, res)
  | k + 2, true => optimalSolveLoop sat (k + 1) (sat (k + 1))
  | k + 2, false => (k + 2, false)

/-- Literal Algorithm 2 (`alg:optimal-solving`, `main.tex:608-626`), unconditionally returning
`k + 1` at line 12 (`main.tex:625`). -/
def optimalSolveLiteral (sat : ℕ → Bool) (H : ℕ) : Option ℕ :=
  if sat H then
    let (k, _) := optimalSolveLoop sat H true
    some (k + 1)
  else none

/-- Repaired Algorithm 2 returning `if res then k else k + 1` after the loop, exact for all finite
graphs including edgeless graphs with `k* = 1`. -/
def optimalSolve (sat : ℕ → Bool) (H : ℕ) : Option ℕ :=
  if sat H then
    let (k, res) := optimalSolveLoop sat H true
    some (if res then k else k + 1)
  else none

private lemma optimalSolveLoop_spec {sat : ℕ → Bool}
    (k : ℕ) (hk : 1 ≤ k) (res : Bool) (hres : res = sat k)
    (habove : res = false → sat (k + 1) = true) :
    let (k', res') := optimalSolveLoop sat k res
    1 ≤ k' ∧ res' = sat k' ∧
    (res' = true → k' = 1) ∧
    (res' = false → sat (k' + 1) = true) := by
  induction k generalizing res with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      dsimp only [optimalSolveLoop]
      exact ⟨le_rfl, hres, fun _ ↦ rfl, habove⟩
    | succ n =>
      cases res with
      | false =>
        dsimp only [optimalSolveLoop]
        exact ⟨by omega, hres, fun h ↦ by simp at h, habove⟩
      | true =>
        dsimp only [optimalSolveLoop]
        exact ih (by omega) (sat (n + 1)) rfl (fun _ ↦ hres.symm)

/-- **Repaired Algorithm 2 exactness**: for any nonempty finite graph `G`, upper bound `H ≥ 1`,
and sound-and-complete SAT oracle `sat` (e.g. any of `1G`, `1L`, `2G`, `2L`, `X`, `Xa`, in either
non-incremental or incremental mode), `optimalSolve sat H` returns `some k*` with
`optimalSpan G d = k*` iff `HasValidBCPColoring G d H` (and `none` otherwise). -/
theorem optimalSolve_exact {V : Type*} [Nonempty V] {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {sat : ℕ → Bool} (hsat : ∀ k, sat k = true ↔ HasValidBCPColoring G d k)
    {H : ℕ} (hH : 1 ≤ H) :
    (∀ kStar, optimalSolve sat H = some kStar → optimalSpan G d = kStar) ∧
    (optimalSolve sat H = none ↔ ¬HasValidBCPColoring G d H) := by
  unfold optimalSolve
  by_cases hHsat : sat H = true
  · simp only [hHsat, ↓reduceIte, reduceCtorEq, false_iff, not_not, (hsat H).1 hHsat, and_true]
    have hloop := optimalSolveLoop_spec H hH true hHsat.symm (fun h ↦ by simp at h)
    set p := optimalSolveLoop sat H true
    rcases p with ⟨k', res'⟩
    obtain ⟨_, hresEq, htrue, hfalse⟩ := hloop
    intro kStar hEq
    simp only [Option.some.injEq] at hEq
    subst hEq
    rw [optimalSpan_eq_coe_iff]
    cases res' with
    | true =>
      have hk1 : k' = 1 := htrue rfl
      subst hk1
      simp only [↓reduceIte]
      refine ⟨(hsat 1).1 hresEq.symm, fun m hm ↦ ?_⟩
      obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hm
      obtain ⟨v0⟩ := ‹Nonempty V›
      have := (isValidBCPColoring_iff.1 hvalid).1 v0
      have := hle v0
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨(hsat (k' + 1)).1 (hfalse rfl), fun m hm ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hm' : HasValidBCPColoring G d k' := hm.mono (by omega)
      have hT := (hsat k').2 hm'
      rw [← hresEq] at hT
      simp at hT
  · have hHfalse : sat H = false := Bool.eq_false_iff.2 hHsat
    simp only [hHfalse, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_implies, implies_true,
      true_iff, true_and]
    intro hc
    exact hHsat ((hsat H).2 hc)

/-- **Literal Algorithm 2 exactness on graphs with edges**: whenever `G` has at least one edge with
positive weight (`1 ≤ d`), `k = 1` is unsatisfiable, so literal Algorithm 2 (`main.tex:608-626`)
also returns the exact optimal span `k*`. -/
theorem optimalSolveLiteral_exact_of_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) (hE : G.edgeFinset.Nonempty)
    {sat : ℕ → Bool} (hsat : ∀ k, sat k = true ↔ HasValidBCPColoring G d k)
    {H : ℕ} (hH : 1 ≤ H) :
    optimalSolveLiteral sat H = optimalSolve sat H := by
  have hnot1 : ¬HasValidBCPColoring G d 1 := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
      have hpos := hd huv
      intro hcol
      obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hcol
      obtain ⟨hcpos, hcdist⟩ := isValidBCPColoring_iff.1 hvalid
      have hd' := hcdist huv
      have := hcpos u; have := hle u; have := hcpos v; have := hle v
      rw [Nat.dist] at hd'
      omega
  unfold optimalSolveLiteral optimalSolve
  by_cases hHsat : sat H = true
  · simp only [hHsat, ↓reduceIte]
    have hloop := optimalSolveLoop_spec H hH true hHsat.symm (fun h ↦ by simp at h)
    set p := optimalSolveLoop sat H true
    rcases p with ⟨k', res'⟩
    obtain ⟨_, hresEq, htrue, _⟩ := hloop
    cases res' with
    | true =>
      exfalso
      have hk1 : k' = 1 := htrue rfl
      rw [hk1] at hresEq
      exact hnot1 ((hsat 1).1 hresEq.symm)
    | false => rfl
  · simp [Bool.eq_false_iff.2 hHsat]

/-- **Counterexample to literal Algorithm 2 (`main.tex:625`) on edgeless graphs**: on the edgeless
graph `⊥ : SimpleGraph (Fin 2)`, the exact optimal BCP span is `1`, yet literal Algorithm 2
unconditionally returns `some 2` when initialized with `H = 1` or `H = 2`. -/
theorem optimalSolveLiteral_edgeless_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (d : Sym2 (Fin 2) → ℕ) (sat : ℕ → Bool),
      (∀ k, sat k = true ↔ HasValidBCPColoring G d k) ∧
      optimalSpan G d = (1 : ℕ) ∧
      optimalSolveLiteral sat 1 = some 2 ∧
      optimalSolveLiteral sat 2 = some 2 := by
  let G : SimpleGraph (Fin 2) := ⊥
  let d : Sym2 (Fin 2) → ℕ := fun _ ↦ 1
  let sat : ℕ → Bool := fun k ↦ decide (1 ≤ k)
  have hsat : ∀ k, sat k = true ↔ HasValidBCPColoring G d k := by
    intro k
    simp only [sat, decide_eq_true_eq, hasValidBCPColoring_iff]
    constructor
    · intro hk1
      exact ⟨fun _ ↦ 1, isValidBCPColoring_iff.2 ⟨fun _ ↦ le_rfl, fun _ _ h ↦ h.elim⟩,
        fun _ ↦ hk1⟩
    · rintro ⟨c, hvalid, hle⟩
      exact ((isValidBCPColoring_iff.1 hvalid).1 0).trans (hle 0)
  have hopt : optimalSpan G d = (1 : ℕ) := by
    rw [optimalSpan_eq_coe_iff]
    exact ⟨(hsat 1).1 (by decide), fun k hk ↦ by have := (hsat k).2 hk; simp [sat] at this; omega⟩
  exact ⟨G, d, sat, hsat, hopt, by decide, by decide⟩

/-- **End-to-end exactness of Algorithms 1 + 2**: seeding repaired Algorithm 2 with the DSatur
upper bound `H = dsaturUpperBound G d` always returns `some k*` with `optimalSpan G d = k*`. -/
theorem optimalSolve_dsatur_exact {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ)
    {sat : ℕ → Bool} (hsat : ∀ k, sat k = true ↔ HasValidBCPColoring G d k) :
    ∃ kStar : ℕ, optimalSolve sat (dsaturUpperBound G d) = some kStar ∧
      optimalSpan G d = kStar := by
  have hHfeas : HasValidBCPColoring G d (dsaturUpperBound G d) :=
    optimalSpan_le_iff.1 (optimalSpan_le_dsaturUpperBound G d)
  have hHpos : 1 ≤ dsaturUpperBound G d := by
    obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hHfeas
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact ((isValidBCPColoring_iff.1 hvalid).1 v0).trans (hle v0)
  obtain ⟨hEq, hNone⟩ := optimalSolve_exact hsat hHpos
  cases hres : optimalSolve sat (dsaturUpperBound G d) with
  | none => exact absurd (hNone.1 hres) (not_not.2 hHfeas)
  | some kStar => exact ⟨kStar, rfl, hEq kStar hres⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness (Figure 1, `fig:bcp-example`) -/

/-- Joint intended-domain witness on Figure 1 (`fig1Graph`, `fig1Weight`, `main.tex:158-208`):
every encoding (`1G`, `1L`, `2G`, `2L`, `X`, `Xa`, both fixed-width `w = 8` and vary-width) and
its symmetry-broken extension is simultaneously satisfiable at optimal span `k = 4`, and
unsatisfiable at `k = 3`. -/
theorem fig1_all_encodings_witness :
    (∀ ⦃u v : Fin 4⦄, fig1Graph.Adj u v → 1 ≤ fig1Weight s(u, v)) ∧
    optimalSpan fig1Graph fig1Weight = (4 : ℕ) ∧
    (encode1G fig1Graph fig1Weight 4).Satisfiable ∧
    (encode1L fig1Graph fig1Weight 4).Satisfiable ∧
    (encode2G fig1Graph fig1Weight 4).Satisfiable ∧
    (encode2L fig1Graph fig1Weight 4).Satisfiable ∧
    (encodeX fig1Graph fig1Weight (fixedWidth 8) 4).Satisfiable ∧
    (encodeXa fig1Graph fig1Weight (varyWidth fig1Graph fig1Weight) 4).Satisfiable ∧
    (encode1G fig1Graph fig1Weight 4 ++ symBreak1G 4 (0 : Fin 4)).Satisfiable ∧
    ¬(encode1G fig1Graph fig1Weight 3).Satisfiable := by
  have h4 : HasValidBCPColoring fig1Graph fig1Weight 4 :=
    hasValidBCPColoring_iff.2 ⟨fig1OptimalColoring,
      (isOptimalBCPColoring_iff.1 fig1_optimalSpan).1,
      (isOptimalBCPColoring_iff.1 fig1_optimalSpan).2.1⟩
  have hnot3 : ¬HasValidBCPColoring fig1Graph fig1Weight 3 := fun h3 ↦ by
    have := (isOptimalBCPColoring_iff.1 fig1_optimalSpan).2.2 3 h3
    omega
  refine ⟨fig1Weight_pos, fig1_optimalSpan.optimalSpan_eq,
    encode1G_satisfiable_iff.2 h4,
    encode1L_satisfiable_iff.2 h4,
    encode2G_satisfiable_iff.2 h4,
    encode2L_satisfiable_iff.2 h4,
    (encodeX_satisfiable_iff fig1Weight_pos (one_le_fixedWidth (by omega))).2 h4,
    (encodeXa_satisfiable_iff fig1Weight_pos (one_le_varyWidth fig1Graph fig1Weight)).2 h4,
    (encode1G_symBreak_satisfiable_iff 0).2 h4,
    fun h ↦ hnot3 (encode1G_satisfiable_iff.1 h)⟩

end Papers.arxiv_2602_08423
