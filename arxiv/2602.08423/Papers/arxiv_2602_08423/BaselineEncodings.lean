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
public import Papers.arxiv_2602_08423.Defs
public import Papers.arxiv_2602_08423.OrderEncodings
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Faber et al. (2024) Baseline SAT Encodings (`POP-S-B`, `POPH-S-B`, `ASS-S-B`)

This module formalizes the three baseline SAT encodings from Faber et al. (2024) compared in
Section 3, Section 4.1, and Proposition 4.1 (`prop:encoding-size`, Table 3 `table:encoding-size`,
`main.tex:244-257, 424-427`) of Nguyen, Kieu, and To, *SAT Encodings for Bandwidth Coloring: A
Systematic Design Study* (`arXiv:2602.08423`), together with their correctness theorems and exact
clause-count upper bounds.

## Main definitions

* `Papers.arxiv_2602_08423.encodePOPSB`: the `POP-S-B` encoding using strict-greater-than
  ordering variables `y_{u, j} ↔ c(u) > j` (`j ∈ [1, k - 1]`).
* `Papers.arxiv_2602_08423.encodePOPHSB`: the `POPH-S-B` hybrid encoding pairing assignment
  variables `x_{u, j} ↔ c(u) = j` with strict-greater-than ordering variables `y_{u, j} ↔ c(u) > j`
  (`j ∈ [1, k]`).
* `Papers.arxiv_2602_08423.encodeASSSB`: the direct assignment-based encoding `ASS-S-B`.

## Main results

* `encodePOP_SB_satisfiable_iff`, `encodePOPH_SB_satisfiable_iff`,
  `encodeASS_SB_satisfiable_iff`: soundness and completeness for all three baselines.
* `length_encodePOP_SB_le`, `length_encodePOPH_SB_le`, `length_encodeASS_SB_le`:
  clause-count upper bounds for Table 3 (`prop:encoding-size`).
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

private lemma pop_dist_clause_iff (a b c d : Bool) :
    (a = false ∨ b = true ∨ c = false ∨ d = true) ↔
      (a = true → b = false → c = false ∨ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ### `POP-S-B`: Strict-Greater-Than Order Encoding (`main.tex:250, 257, 353, 425`) -/

/-- Variable type for `POP-S-B`: `(k - 1) * |V|` strict-greater-than variables
`y_{u, j} ↔ c(u) > j` for `j ∈ [1, k - 1]` (Table 3, `main.tex:425`). -/
abbrev VarPOP (V : Type*) (k : ℕ) : Type _ := V × Fin (k - 1)

/-- Boundary-aware evaluation of `y_{u, j}` (`c(u) > j`) in `POP-S-B` (`y_{u, j} = true` for
`j ≤ 0` when `k ≥ 1`, and `y_{u, j} = false` for `j ≥ k`). -/
@[expose] def evalPOP {V : Type*} (k : ℕ) (σ : VarPOP V k → Bool) (u : V) (j : ℤ) : Bool :=
  if hge : j ≥ k then false
  else if hle : j ≤ 0 then true
  else σ (u, ⟨(j - 1).toNat, by omega⟩)

/-- Symbolic literal for `y_{u, j}` (polarity `pol`) in `POP-S-B`. -/
@[expose] def litPOP {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (VarPOP V k) :=
  if hge : j ≥ k then Sum.inl (!pol)
  else if hle : j ≤ 0 then Sum.inl pol
  else Sum.inr ((u, ⟨(j - 1).toNat, by omega⟩), pol)

/-- Evaluating `litPOP` matches `evalPOP` compared with polarity `pol`. -/
theorem symLit_eval_litPOP {V : Type*} (k : ℕ) (σ : VarPOP V k → Bool) (u : V) (j : ℤ)
    (pol : Bool) :
    SymLit.eval σ (litPOP k u j pol) = (evalPOP k σ u j == pol) := by
  unfold litPOP evalPOP
  split_ifs <;> cases pol <;> rfl

/-- Evaluation of `evalPOP` on the canonical strict-threshold assignment induced by a coloring
`c`. -/
theorem evalPOP_of_coloring {V : Type*} {k : ℕ} {c : V → ℕ}
    (hpos : ∀ u, 1 ≤ c u) (hle : ∀ u, c u ≤ k) (u : V) (j : ℤ) :
    evalPOP k (fun p : VarPOP V k ↦ decide (p.2.val + 1 < c p.1)) u j = true ↔ j < c u := by
  unfold evalPOP; have := hpos u; have := hle u
  split_ifs
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · simp only [decide_eq_true_eq]; omega

/-- The `POP-S-B` encoding (`main.tex:250, 257, 353, 425`) using strict-greater-than ordering
variables `y_{u, j} ↔ c(u) > j` for `j ∈ [1, k - 1]`. -/
noncomputable def encodePOPSB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (VarPOP V k) :=
  let base := (vertexList V).flatMap fun u ↦ mkClause [litPOP k u 0 true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 2 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [litPOP k u ((j : ℤ) - 1) false, litPOP k u ((j : ℤ) - 2) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        litPOP k p.1 ((j : ℤ) - 1) false,
        litPOP k p.1 (j : ℤ) true,
        litPOP k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) false,
        litPOP k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) true]
  base ++ ord ++ dist

/-- Semantic characterization of a satisfying assignment for `encodePOPSB`. -/
theorem eval_encodePOP_SB_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} (σ : VarPOP V k → Bool) :
    (encodePOPSB G d k).eval σ = true ↔
      (∀ u : V, evalPOP k σ u 0 = true) ∧
      (∀ u : V, ∀ j : ℕ, 2 ≤ j → j ≤ k →
        evalPOP k σ u ((j : ℤ) - 1) = true → evalPOP k σ u ((j : ℤ) - 2) = true) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        evalPOP k σ u ((j : ℤ) - 1) = true → evalPOP k σ u j = false →
        evalPOP k σ v ((j : ℤ) - (d s(u, v) : ℤ)) = false ∨
        evalPOP k σ v ((j : ℤ) + (d s(u, v) : ℤ) - 1) = true) := by
  simp only [encodePOPSB, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, symLit_eval_litPOP, mem_vertexList, true_implies, List.mem_range'_1,
    Prod.forall, mem_adjPairs_iff, beq_iff_eq, and_assoc]
  simp only [pop_dist_clause_iff]
  simp only [imp_clause_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall_congr' fun _ ↦ ⟨fun h j h2 hk ↦ h j ⟨h2, by omega⟩,
      fun h j ⟨h2, hk⟩ ↦ h j h2 (by omega)⟩
  · exact ⟨fun h _ _ huv j h1 hk ↦ h _ _ huv j ⟨h1, by omega⟩,
      fun h _ _ huv j ⟨h1, hk⟩ ↦ h huv j h1 (by omega)⟩

/-- Correctness of `POP-S-B`. -/
theorem encodePOP_SB_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} :
    (encodePOPSB G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_encodePOP_SB_iff] at hσ
    obtain ⟨hbase, hord, hdist⟩ := hσ
    by_cases hk : k = 0
    · subst hk
      have hempty : IsEmpty V := ⟨fun u ↦ by have := hbase u; simp [evalPOP] at this⟩
      exact ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hk1 : 1 ≤ k := by omega
      have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
          ∀ j : ℤ, evalPOP k σ u (j - 1) = true ↔ j ≤ c := by
        intro u
        refine exists_color_of_dec_prefix hk1 ?_ ?_ fun j hj2 hjk hj ↦ ?_
        · intro j hj
          unfold evalPOP
          have hnotge : ¬(j - 1 ≥ k) := by omega
          have hle0 : j - 1 ≤ 0 := by omega
          simp [hnotge, hle0]
        · intro j hj
          unfold evalPOP
          have hge : j - 1 ≥ k := by omega
          simp [hge]
        · have heq : (j : ℤ) - 1 - 1 = (j : ℤ) - 2 := by ring
          rw [heq]
          exact hord u j hj2 hjk hj
      choose c hc1 hck hiff using hcol
      refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : evalPOP k σ u ((c u : ℤ) - 1) = true := (hiff u (c u)).2 le_rfl
      have hcuF : evalPOP k σ u (c u : ℤ) = false := by
        have h' := hiff u ((c u : ℤ) + 1)
        have : ((c u : ℤ) + 1) - 1 = (c u : ℤ) := by ring
        rw [this] at h'
        exact Bool.eq_false_iff.2 fun h ↦ by have := h'.1 h; omega
      rcases hdist huv (c u) (hc1 u) (hck u) hcuT hcuF with hvF | hvT
      · have hnot : ¬((c u : ℤ) - (d s(u, v) : ℤ) + 1 ≤ c v) := by
          intro hle
          have h' := (hiff v ((c u : ℤ) - (d s(u, v) : ℤ) + 1)).2 hle
          have : ((c u : ℤ) - (d s(u, v) : ℤ) + 1) - 1 = (c u : ℤ) - (d s(u, v) : ℤ) := by ring
          rw [this] at h'
          simp [hvF] at h'
        rw [Nat.dist]; omega
      · have hle : (c u : ℤ) + (d s(u, v) : ℤ) ≤ c v := by
          have h' := hiff v ((c u : ℤ) + (d s(u, v) : ℤ))
          have : ((c u : ℤ) + (d s(u, v) : ℤ)) - 1 =
              (c u : ℤ) + (d s(u, v) : ℤ) - 1 := by ring
          rw [this] at h'
          exact h'.1 hvT
        rw [Nat.dist]; omega
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : VarPOP V k → Bool := fun p ↦ decide (p.2.val + 1 < c p.1)
    refine ⟨σ, (eval_encodePOP_SB_iff σ).2 ?_⟩
    have heval : ∀ u : V, ∀ j : ℤ, evalPOP k σ u j = true ↔ j < c u := evalPOP_of_coloring hpos hle
    refine ⟨fun u ↦ (heval u 0).2 (by have := hpos u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u _).1 hj; omega),
      fun u v huv j _ _ hju1 hju ↦ ?_⟩
    have hjle : (j : ℤ) - 1 < c u := (heval u _).1 hju1
    have hjge : ¬((j : ℤ) < c u) := fun h ↦ by
      have := (heval u j).2 h
      simp [hju] at this
    have hcu : c u = j := by omega
    have hd := hdist huv
    rw [hcu, Nat.dist] at hd
    rcases le_total j (c v) with hle' | hge'
    · right; exact (heval v _).2 (by omega)
    · left; exact Bool.eq_false_iff.2 fun h ↦ by have := (heval v _).1 h; omega

/-- Clause bound for `POP-S-B`: at most `2 * k * (n + m)` clauses for `k ≥ 1`. -/
theorem length_encodePOP_SB_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (encodePOPSB G d k).length ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) := by
  unfold encodePOPSB
  simp only [List.length_append]
  have hbase := length_flatMap_vertex_mkClause_le fun u : V ↦ [litPOP k u 0 true]
  have hord := length_flatMap_range'_mkClause_le (vertexList V) 2 (k - 1) fun u j ↦
    [litPOP k u ((j : ℤ) - 1) false, litPOP k u ((j : ℤ) - 2) true]
  have hdist := length_flatMap_range'_mkClause_le (adjPairs G) 1 k fun p j ↦
    [litPOP k p.1 ((j : ℤ) - 1) false, litPOP k p.1 (j : ℤ) true,
      litPOP k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) false,
      litPOP k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) true]
  rw [length_vertexList] at hord
  rw [length_adjPairs] at hdist
  exact order1_clause_bound G hk hbase hord hdist

/-! ### `POPH-S-B`: Hybrid Strict-Greater-Than Encoding (`main.tex:250, 257, 426`) -/

/-- Variable type for `POPH-S-B`: `2 * k * |V|` variables (assignment + strict ordering, Table 3,
`main.tex:426`). -/
abbrev VarPOPH (V : Type*) (k : ℕ) : Type _ := (V × Fin k) ⊕ (V × Fin k)

/-- Boundary-aware evaluation of `x_{u, j}` in `POPH-S-B`. -/
@[expose] def evalPOPHX {V : Type*} (k : ℕ) (σ : VarPOPH V k → Bool) (u : V) (j : ℤ) : Bool :=
  if h : 1 ≤ j ∧ j ≤ k then σ (Sum.inl (u, ⟨(j - 1).toNat, by omega⟩)) else false

/-- Boundary-aware evaluation of `y_{u, j}` (`c(u) > j`) in `POPH-S-B` (`y_{u, j} = false` when
`k = 0` or `j > k`, `true` when `k ≥ 1` and `j < 1`, and the explicit `y_{u, j}` variable for
`1 ≤ j ≤ k`). -/
@[expose] def evalPOPHY {V : Type*} (k : ℕ) (σ : VarPOPH V k → Bool) (u : V) (j : ℤ) : Bool :=
  if hk : k = 0 then false
  else if hgt : j > k then false
  else if hlt : j < 1 then true
  else σ (Sum.inr (u, ⟨(j - 1).toNat, by omega⟩))

/-- Symbolic literal for `x_{u, j}` in `POPH-S-B`. -/
@[expose] def litPOPHX {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) :
    SymLit (VarPOPH V k) :=
  if h : 1 ≤ j ∧ j ≤ k then Sum.inr (Sum.inl (u, ⟨(j - 1).toNat, by omega⟩), pol)
  else Sum.inl (!pol)

/-- Symbolic literal for `y_{u, j}` in `POPH-S-B`. -/
@[expose] def litPOPHY {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) :
    SymLit (VarPOPH V k) :=
  if hk : k = 0 then Sum.inl (!pol)
  else if hgt : j > k then Sum.inl (!pol)
  else if hlt : j < 1 then Sum.inl pol
  else Sum.inr (Sum.inr (u, ⟨(j - 1).toNat, by omega⟩), pol)

/-- Evaluating `litPOPHX` matches `evalPOPHX`. -/
theorem symLit_eval_litPOPHX {V : Type*} (k : ℕ) (σ : VarPOPH V k → Bool) (u : V) (j : ℤ)
    (pol : Bool) :
    SymLit.eval σ (litPOPHX k u j pol) = (evalPOPHX k σ u j == pol) := by
  unfold litPOPHX evalPOPHX
  split_ifs <;> cases pol <;> rfl

/-- Evaluating `litPOPHY` matches `evalPOPHY`. -/
theorem symLit_eval_litPOPHY {V : Type*} (k : ℕ) (σ : VarPOPH V k → Bool) (u : V) (j : ℤ)
    (pol : Bool) :
    SymLit.eval σ (litPOPHY k u j pol) = (evalPOPHY k σ u j == pol) := by
  unfold litPOPHY evalPOPHY
  split_ifs <;> cases pol <;> rfl

/-- Evaluation of `evalPOPHY` on the canonical `POPH-S-B` assignment induced by a coloring `c`.
-/
theorem evalPOPHY_of_coloring {V : Type*} {k : ℕ} (hk : 1 ≤ k) {c : V → ℕ}
    (hpos : ∀ u, 1 ≤ c u) (hle : ∀ u, c u ≤ k) (u : V) (j : ℤ) :
    evalPOPHY k (Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1))
      (fun p ↦ decide (p.2.val + 1 < c p.1))) u j = true ↔ j < c u := by
  unfold evalPOPHY
  have hk0 : k ≠ 0 := by omega
  have := hpos u; have := hle u
  split_ifs
  · exact False.elim (hk0 (by assumption))
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · simp only [Sum.elim_inr, decide_eq_true_eq]; omega

/-- Evaluation of `evalPOPHX` on the canonical `POPH-S-B` assignment induced by a coloring `c`.
-/
theorem evalPOPHX_of_coloring {V : Type*} {k : ℕ} (c : V → ℕ) (u : V) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    evalPOPHX k (Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1))
      (fun p ↦ decide (p.2.val + 1 < c p.1))) u j = true ↔ c u = j := by
  unfold evalPOPHX
  have hr : (1 : ℤ) ≤ j ∧ (j : ℤ) ≤ k := ⟨by omega, by omega⟩
  simp only [hr, and_self, ↓reduceDIte, Sum.elim_inl, decide_eq_true_eq]; omega

/-- The `POPH-S-B` hybrid encoding (`main.tex:250, 257, 426`) with assignment variables
`x_{u, j} ↔ c(u) = j` and strict ordering variables `y_{u, j} ↔ c(u) > j` for `j ∈ [1, k]`,
enforcing `y_{u, k} = false` (`c(u) ≤ k`), channeling `x_{u, j} ↔ y_{u, j-1} ∧ ¬y_{u, j}`,
ordering `y_{u, j} → y_{u, j-1}`, and distance `x_{u, j} → ¬y_{v, j-d} ∨ y_{v, j+d-1}`. -/
noncomputable def encodePOPHSB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (VarPOPH V k) :=
  let base := (vertexList V).flatMap fun u ↦
    mkClause [litPOPHY k u 0 true] ++ mkClause [litPOPHY k u (k : ℤ) false]
  let chan := (vertexList V).flatMap fun u ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [litPOPHX k u (j : ℤ) false, litPOPHY k u ((j : ℤ) - 1) true] ++
      mkClause [litPOPHX k u (j : ℤ) false, litPOPHY k u (j : ℤ) false] ++
      mkClause [litPOPHY k u ((j : ℤ) - 1) false, litPOPHY k u (j : ℤ) true,
        litPOPHX k u (j : ℤ) true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 2 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [litPOPHY k u (j : ℤ) false, litPOPHY k u ((j : ℤ) - 1) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        litPOPHX k p.1 (j : ℤ) false,
        litPOPHY k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) false,
        litPOPHY k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) true]
  base ++ chan ++ ord ++ dist

/-- Semantic characterization of a satisfying assignment for `encodePOPHSB`. -/
theorem eval_encodePOPH_SB_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} (σ : VarPOPH V k → Bool) :
    (encodePOPHSB G d k).eval σ = true ↔
      (∀ u : V, evalPOPHY k σ u 0 = true ∧ evalPOPHY k σ u (k : ℤ) = false) ∧
      (∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        (evalPOPHX k σ u j = true ↔
          evalPOPHY k σ u ((j : ℤ) - 1) = true ∧ evalPOPHY k σ u j = false)) ∧
      (∀ u : V, ∀ j : ℕ, 2 ≤ j → j ≤ k →
        evalPOPHY k σ u j = true → evalPOPHY k σ u ((j : ℤ) - 1) = true) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        evalPOPHX k σ u j = true →
        evalPOPHY k σ v ((j : ℤ) - (d s(u, v) : ℤ)) = false ∨
        evalPOPHY k σ v ((j : ℤ) + (d s(u, v) : ℤ) - 1) = true) := by
  simp only [encodePOPHSB, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, symLit_eval_litPOPHX, symLit_eval_litPOPHY, mem_vertexList, true_implies,
    List.mem_range'_1, Prod.forall, mem_adjPairs_iff, beq_iff_eq, and_assoc]
  simp only [chan_clauses_iff, imp2_clause_iff]
  simp only [imp_clause_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · exact forall_congr' fun _ ↦ ⟨fun h j h1 hk ↦ h j ⟨h1, by omega⟩,
      fun h j ⟨h1, hk⟩ ↦ h j h1 (by omega)⟩
  · exact forall_congr' fun _ ↦ ⟨fun h j h2 hk ↦ h j ⟨h2, by omega⟩,
      fun h j ⟨h2, hk⟩ ↦ h j h2 (by omega)⟩
  · exact ⟨fun h _ _ huv j h1 hk ↦ h _ _ huv j ⟨h1, by omega⟩,
      fun h _ _ huv j ⟨h1, hk⟩ ↦ h huv j h1 (by omega)⟩

/-- Correctness of `POPH-S-B`. -/
theorem encodePOPH_SB_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} :
    (encodePOPHSB G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_encodePOPH_SB_iff] at hσ
    obtain ⟨hbase, hchan, hord, hdist⟩ := hσ
    by_cases hk : k = 0
    · subst hk
      have hempty : IsEmpty V := ⟨fun u ↦ by have := (hbase u).1; simp [evalPOPHY] at this⟩
      exact ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hk1 : 1 ≤ k := by omega
      have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
          ∀ j : ℤ, evalPOPHY k σ u (j - 1) = true ↔ j ≤ c := by
        intro u
        refine exists_color_of_dec_prefix hk1 ?_ ?_ fun j hj2 hjk hj ↦ ?_
        · intro j hj
          unfold evalPOPHY
          have hk0 : k ≠ 0 := by omega
          have hnotgt : ¬(j - 1 > k) := by omega
          have hlt1 : j - 1 < 1 := by omega
          simp [hk0, hnotgt, hlt1]
        · intro j hj
          by_cases hjk1 : j = (k : ℤ) + 1
          · have : j - 1 = (k : ℤ) := by omega
            rw [this]; exact (hbase u).2
          · unfold evalPOPHY
            have hk0 : k ≠ 0 := by omega
            have hgt : j - 1 > k := by omega
            simp [hk0, hgt]
        · by_cases hj2eq : j = 2
          · subst hj2eq; exact (hbase u).1
          · have h1 := hord u (j - 1) (by omega) (by omega)
            have hc1 : (((j - 1 : ℕ) : ℤ)) = (j : ℤ) - 1 := by omega
            rw [hc1] at h1
            exact h1 hj
      choose c hc1 hck hiff using hcol
      refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : evalPOPHY k σ u ((c u : ℤ) - 1) = true := (hiff u (c u)).2 le_rfl
      have hcuF : evalPOPHY k σ u (c u : ℤ) = false := by
        have h' := hiff u ((c u : ℤ) + 1)
        have : ((c u : ℤ) + 1) - 1 = (c u : ℤ) := by ring
        rw [this] at h'
        exact Bool.eq_false_iff.2 fun h ↦ by have := h'.1 h; omega
      have hxuT : evalPOPHX k σ u (c u : ℤ) = true :=
        (hchan u (c u) (hc1 u) (hck u)).2 ⟨hcuT, hcuF⟩
      rcases hdist huv (c u) (hc1 u) (hck u) hxuT with hvF | hvT
      · have hnot : ¬((c u : ℤ) - (d s(u, v) : ℤ) + 1 ≤ c v) := by
          intro hle
          have h' := (hiff v ((c u : ℤ) - (d s(u, v) : ℤ) + 1)).2 hle
          have : ((c u : ℤ) - (d s(u, v) : ℤ) + 1) - 1 = (c u : ℤ) - (d s(u, v) : ℤ) := by ring
          rw [this] at h'
          simp [hvF] at h'
        rw [Nat.dist]; omega
      · have hle : (c u : ℤ) + (d s(u, v) : ℤ) ≤ c v := by
          have h' := hiff v ((c u : ℤ) + (d s(u, v) : ℤ))
          have : ((c u : ℤ) + (d s(u, v) : ℤ)) - 1 =
              (c u : ℤ) + (d s(u, v) : ℤ) - 1 := by ring
          rw [this] at h'
          exact h'.1 hvT
        rw [Nat.dist]; omega
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : VarPOPH V k → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (p.2.val + 1 < c p.1))
    refine ⟨σ, (eval_encodePOPH_SB_iff σ).2 ?_⟩
    by_cases hk : k = 0
    · subst hk
      refine ⟨fun u ↦ by have := hpos u; have := hle u; omega,
        fun u j hj1 hjk ↦ by omega,
        fun u j hj2 hjk ↦ by omega,
        fun u v huv j hj1 hjk ↦ by omega⟩
    · have hk1 : 1 ≤ k := by omega
      have hevalY : ∀ u : V, ∀ j : ℤ, evalPOPHY k σ u j = true ↔ j < c u :=
        evalPOPHY_of_coloring hk1 hpos hle
      have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k → (evalPOPHX k σ u j = true ↔ c u = j) :=
        fun u _ hj1 hjk ↦ evalPOPHX_of_coloring c u hj1 hjk
      refine ⟨fun u ↦ ⟨(hevalY u 0).2 (by have := hpos u; omega),
          Bool.eq_false_iff.2 fun h ↦ by have := (hevalY u k).1 h; have := hle u; omega⟩,
        fun u j hj1 hjk ↦ ?_,
        fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
        fun u v huv j hj1 hjk hxu ↦ ?_⟩
      · simp only [hevalX u j hj1 hjk, hevalY u ((j : ℤ) - 1), Bool.eq_false_iff, ne_eq,
          hevalY u j]
        omega
      · have hcu : c u = j := (hevalX u j hj1 hjk).1 hxu
        have hd := hdist huv
        rw [hcu, Nat.dist] at hd
        rcases le_total j (c v) with hle' | hge'
        · right; exact (hevalY v _).2 (by omega)
        · left; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega

/-- Clause bound for `POPH-S-B`: at most `4 * k * (n + m)` clauses for `k ≥ 1`. -/
theorem length_encodePOPH_SB_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (encodePOPHSB G d k).length ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) := by
  unfold encodePOPHSB
  simp only [List.length_append]
  have hbase : ((vertexList V).flatMap fun u ↦
      mkClause [litPOPHY k u 0 true] ++ mkClause [litPOPHY k u (k : ℤ) false]).length ≤
      Fintype.card V := by
    calc _ ≤ (vertexList V).length * 1 := by
          refine length_flatMap_le_mul _ _ 1 fun u _ ↦ ?_
          have h0 : litPOPHY k u 0 true = Sum.inl true := by
            unfold litPOPHY
            have hk0 : k ≠ 0 := by omega
            have hnotgt : ¬((0 : ℤ) > k) := by omega
            have hlt : (0 : ℤ) < 1 := by omega
            simp [hk0, hnotgt, hlt]
          rw [h0, mkClause_inl_true, List.nil_append]
          exact length_mkClause_le_one _
      _ = Fintype.card V := by rw [mul_one, length_vertexList]
  have hchan := length_flatMap_chan3_le V k
    (fun u j ↦ [litPOPHX k u (j : ℤ) false, litPOPHY k u ((j : ℤ) - 1) true])
    (fun u j ↦ [litPOPHX k u (j : ℤ) false, litPOPHY k u (j : ℤ) false])
    (fun u j ↦ [litPOPHY k u ((j : ℤ) - 1) false, litPOPHY k u (j : ℤ) true,
      litPOPHX k u (j : ℤ) true])
  have hord := length_flatMap_range'_mkClause_le (vertexList V) 2 (k - 1) fun u j ↦
    [litPOPHY k u (j : ℤ) false, litPOPHY k u ((j : ℤ) - 1) true]
  have hdist := length_flatMap_range'_mkClause_le (adjPairs G) 1 k fun p j ↦
    [litPOPHX k p.1 (j : ℤ) false,
      litPOPHY k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) false,
      litPOPHY k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) true]
  rw [length_vertexList] at hord
  rw [length_adjPairs] at hdist
  exact order2_clause_bound G hk hbase hchan hord hdist

/-! ### `ASS-S-B`: Direct Assignment-Based Encoding (`main.tex:244, 427`) -/

/-- Variable type for `ASS-S-B`: `k * |V|` direct assignment variables `x_{u, j}` (`j ∈ [1, k]`,
Table 3, `main.tex:427`). -/
abbrev VarASS (V : Type*) (k : ℕ) : Type _ := V × Fin k

/-- Direct assignment-based SAT encoding `ASS-S-B` (`main.tex:244, 427`): each vertex receives at
least one color in `{1, …, k}`, and adjacent vertices forbid conflicting pairs `|i - j| < d`. -/
noncomputable def encodeASSSB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (VarASS V k) :=
  let alo := (vertexList V).flatMap fun u ↦
    CNF.atLeastOne ((List.finRange k).map fun j ↦ (u, j))
  let dist := (adjPairs G).flatMap fun p ↦
    (List.finRange k).flatMap fun i ↦
      ((List.finRange k).filter fun j ↦
        decide (Nat.dist (i.val + 1) (j.val + 1) < d s(p.1, p.2))).map fun j ↦
          [((p.1, i), false), ((p.2, j), false)]
  alo ++ dist

/-- Correctness of the direct assignment-based encoding `ASS-S-B`. -/
theorem encodeASS_SB_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} :
    (encodeASSSB G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [encodeASSSB, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_atLeastOne, List.mem_map, List.mem_finRange, true_and, mem_vertexList, true_implies,
      Prod.forall, mem_adjPairs_iff, CNF.eval_map_eq_true_iff, List.mem_filter,
      decide_eq_true_eq, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at hσ
    obtain ⟨halo, hdist⟩ := hσ
    have hex : ∀ u : V, ∃ i : Fin k, σ (u, i) = true := by
      intro u
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := halo u
      exact ⟨i, hi⟩
    choose f hf using hex
    refine ⟨fun u ↦ (f u).val + 1,
      isValidBCPColoring_iff.2 ⟨fun _ ↦ by omega, fun u v huv ↦ ?_⟩,
      fun u ↦ by dsimp only; omega⟩
    by_contra hlt
    push Not at hlt
    rcases hdist u v huv (f u) (f v) hlt with h1 | h2
    · simp [hf u] at h1
    · simp [hf v] at h2
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : VarASS V k → Bool := fun p ↦ decide (c p.1 = p.2.val + 1)
    refine ⟨σ, ?_⟩
    simp only [encodeASSSB, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_atLeastOne, List.mem_map, List.mem_finRange, true_and, mem_vertexList, true_implies,
      Prod.forall, mem_adjPairs_iff, CNF.eval_map_eq_true_iff, List.mem_filter,
      decide_eq_true_eq, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left]
    refine ⟨fun u ↦ ?_, fun u v huv i j hlt ↦ ?_⟩
    · have hlt : c u - 1 < k := by have := hpos u; have := hle u; omega
      refine ⟨(u, ⟨c u - 1, hlt⟩), ⟨⟨c u - 1, hlt⟩, rfl⟩, ?_⟩
      simp only [σ, decide_eq_true_eq]
      have := hpos u
      omega
    · by_cases hu : σ (u, i) = true
      · right
        simp only [σ, decide_eq_true_eq] at hu ⊢
        have hd := hdist huv
        rw [hu] at hd
        have : c v ≠ j.val + 1 := by intro hEq; rw [hEq] at hd; omega
        exact decide_eq_false this
      · left
        exact Bool.eq_false_iff.2 hu

private lemma card_dist_lt_le (k a w : ℕ) (hw : 1 ≤ w) :
    ((List.finRange k).filter fun j ↦ decide (Nat.dist (a + 1) (j.val + 1) < w)).length ≤
      2 * w - 1 := by
  have hsub :
      (((List.finRange k).filter fun j ↦
          decide (Nat.dist (a + 1) (j.val + 1) < w)).map Fin.val) ⊆
        List.range' (a + 1 - w) (2 * w - 1) := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_filter, decide_eq_true_eq] at hj
    have hlt := hj.2
    rw [Nat.dist] at hlt
    rw [List.mem_range'_1]
    omega
  have hnodup :
      (((List.finRange k).filter fun j ↦
          decide (Nat.dist (a + 1) (j.val + 1) < w)).map Fin.val).Nodup := by
    apply List.Nodup.map Fin.val_injective
    exact (List.nodup_finRange k).filter _
  calc _ = (((List.finRange k).filter fun j ↦
            decide (Nat.dist (a + 1) (j.val + 1) < w)).map Fin.val).length := by simp
    _ ≤ (List.range' (a + 1 - w) (2 * w - 1)).length := List.Nodup.length_le_of_subset hnodup hsub
    _ = 2 * w - 1 := List.length_range'

/-- Exact-form clause bound for `ASS-S-B`: at most `n + 2 * k * ∑_{e ∈ E} (2 * d(e) - 1)`
clauses for positive edge weights. -/
theorem length_encodeASS_SB_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) (k : ℕ) :
    (encodeASSSB G d k).length ≤
      Fintype.card V + 2 * k * ∑ e ∈ G.edgeFinset, (2 * d e - 1) := by
  unfold encodeASSSB
  simp only [List.length_append]
  have halo : ((vertexList V).flatMap fun u ↦
      CNF.atLeastOne ((List.finRange k).map fun j ↦ (u, j))).length = Fintype.card V := by
    rw [length_flatMap_eq_sum]
    have hconst : ((vertexList V).map fun u ↦
        (CNF.atLeastOne ((List.finRange k).map fun j ↦ (u, j))).length) =
        List.replicate (vertexList V).length 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [CNF.atLeastOne]
    rw [hconst, List.sum_replicate, smul_eq_mul, mul_one, length_vertexList]
  have hdist : ((adjPairs G).flatMap fun p ↦
      (List.finRange k).flatMap fun i ↦
        ((List.finRange k).filter fun j ↦
          decide (Nat.dist (i.val + 1) (j.val + 1) < d s(p.1, p.2))).map fun j ↦
            [((p.1, i), false), ((p.2, j), false)]).length ≤
      2 * k * ∑ e ∈ G.edgeFinset, (2 * d e - 1) := by
    rw [length_flatMap_eq_sum]
    have hterm : ∀ p ∈ adjPairs G,
        ((List.finRange k).flatMap fun i ↦
          ((List.finRange k).filter fun j ↦
            decide (Nat.dist (i.val + 1) (j.val + 1) < d s(p.1, p.2))).map fun j ↦
              [((p.1, i), false), ((p.2, j), false)]).length ≤
        k * (2 * d s(p.1, p.2) - 1) := by
      intro p hp
      have hpos : 1 ≤ d s(p.1, p.2) := hd (mem_adjPairs_iff.1 hp)
      calc _ ≤ (List.finRange k).length * (2 * d s(p.1, p.2) - 1) := by
            refine length_flatMap_le_mul _ _ _ fun i _ ↦ ?_
            rw [List.length_map]
            exact card_dist_lt_le k i.val (d s(p.1, p.2)) hpos
        _ = k * (2 * d s(p.1, p.2) - 1) := by simp
    have hle_sum :
        ((adjPairs G).map fun p ↦
          ((List.finRange k).flatMap fun i ↦
            ((List.finRange k).filter fun j ↦
              decide (Nat.dist (i.val + 1) (j.val + 1) < d s(p.1, p.2))).map fun j ↦
                [((p.1, i), false), ((p.2, j), false)]).length).sum ≤
        ((adjPairs G).map fun p ↦ k * (2 * d s(p.1, p.2) - 1)).sum := by
      generalize hL : adjPairs G = L at hterm ⊢
      clear hL
      induction L with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hterm p List.mem_cons_self
        have h2 := ih fun q hq ↦ hterm q (List.mem_cons_of_mem p hq)
        omega
    have hpull : ((adjPairs G).map fun p ↦ k * (2 * d s(p.1, p.2) - 1)).sum =
        k * ((adjPairs G).map fun p ↦ 2 * d s(p.1, p.2) - 1).sum := by
      induction (adjPairs G) with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    calc _ ≤ ((adjPairs G).map fun p ↦ k * (2 * d s(p.1, p.2) - 1)).sum := hle_sum
      _ = k * ((adjPairs G).map fun p ↦ 2 * d s(p.1, p.2) - 1).sum := hpull
      _ = k * (2 * ∑ e ∈ G.edgeFinset, (2 * d e - 1)) := by
            rw [sum_adjPairs_eq_twice_edgeFinset G (fun e ↦ 2 * d e - 1)]
      _ = 2 * k * ∑ e ∈ G.edgeFinset, (2 * d e - 1) := by ring
  omega

end Papers.arxiv_2602_08423
