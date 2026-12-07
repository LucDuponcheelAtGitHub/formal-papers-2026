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
import Mathlib.Data.List.Range

/-!
# Symmetry Breaking Validity and Equisatisfiability (Section 4.6 & Appendix B)

This module formalizes Section 4.6 (`main.tex:586-599`) and Appendix B (Proposition B.1,
`prop:symmetry`, `main.tex:1118-1133`) of Nguyen, Kieu, and To, *SAT Encodings for Bandwidth
Coloring: A Systematic Design Study* (`arXiv:2602.08423`).

## Main definitions

* `Papers.arxiv_2602_08423.reflectColoring`: color reflection `c'(v) = k + 1 - c(v)`.
* `Papers.arxiv_2602_08423.symCounterGraph`, `symCounterWeight`, `symCounterColoring`:
  connected 4-vertex weighted graph with unique highest-degree vertex and optimal span `3`.
* `Papers.arxiv_2602_08423.symBreak1G`, `symBreak1L`, `symBreak2G`, `symBreak2L`, `symBreakX`,
  `symBreakXa`: repaired symmetry-breaking clauses (`c(h) ≤ ⌈k / 2⌉`) for all six encodings.

## Main results

* `reflectColoring_valid`, `reflectColoring_optimal`: reflection preserves feasibility and
  optimality.
* `symmetry_breaking_floor_counterexample`: disproof of the literal `⌊k* / 2⌋` bound of
  Proposition B.1 (`prop:symmetry`, `main.tex:1122-1124`) for odd optimal spans (`k* = 3`).
* `symmetry_breaking_ceil_valid`, `symmetry_breaking_optimal_ceil_valid`,
  `symmetry_breaking_even_valid`: sharp repaired Proposition B.1 (`c'(h) ≤ ⌈k* / 2⌉`, matching
  `⌊k* / 2⌋` for every even `k*`).
* `encode1G_symBreak_satisfiable_iff`, `encode1L_symBreak_satisfiable_iff`,
  `encode2G_symBreak_satisfiable_iff`, `encode2L_symBreak_satisfiable_iff`,
  `encodeX_symBreak_satisfiable_iff`, `encodeXa_symBreak_satisfiable_iff`: equisatisfiability
  of symmetry breaking across all six encodings.
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

/-! ### Reflection Symmetry Breaking (Section 4.6 & Appendix B, `prop:symmetry`) -/

/-- The color reflection `c'(v) = k + 1 - c(v)` mapping `{1, …, k}` onto itself
(`main.tex:589, 1126`). -/
@[expose] def reflectColoring {V : Type*} (k : ℕ) (c : V → ℕ) (v : V) : ℕ :=
  k + 1 - c v

/-- Reflection preserves validity and span bound `≤ k` (`main.tex:591, 1128`). -/
theorem reflectColoring_valid {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {k : ℕ}
    {c : V → ℕ} (hvalid : IsValidBCPColoring G d c) (hle : ∀ v, c v ≤ k) :
    IsValidBCPColoring G d (reflectColoring k c) ∧ ∀ v, reflectColoring k c v ≤ k := by
  obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
  refine ⟨isValidBCPColoring_iff.2 ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, fun v ↦ ?_⟩
  · unfold reflectColoring; have := hle v; omega
  · unfold reflectColoring
    have hd := hdist huv
    have hu1 := hpos u; have hu2 := hle u
    have hv1 := hpos v; have hv2 := hle v
    simp only [Nat.dist] at hd ⊢
    omega
  · unfold reflectColoring; have := hpos v; omega

/-- Reflection preserves optimality of a BCP coloring (`main.tex:1129`). -/
theorem reflectColoring_optimal {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {k : ℕ}
    {c : V → ℕ} (hopt : IsOptimalBCPColoring G d k c) :
    IsOptimalBCPColoring G d k (reflectColoring k c) := by
  obtain ⟨hvalid, hle, hmin⟩ := isOptimalBCPColoring_iff.1 hopt
  obtain ⟨hvalid', hle'⟩ := reflectColoring_valid hvalid hle
  exact isOptimalBCPColoring_iff.2 ⟨hvalid', hle', hmin⟩

/-- **Repaired Proposition B.1 (general span `k`)**: for any valid BCP coloring with span `≤ k`
and any vertex `h`, there exists a valid BCP coloring `c'` with span `≤ k` satisfying
`c'(h) ≤ ⌈k / 2⌉ = (k + 1) / 2`. -/
theorem symmetry_breaking_ceil_valid {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {k : ℕ}
    (h : V) {c : V → ℕ} (hvalid : IsValidBCPColoring G d c) (hle : ∀ v, c v ≤ k) :
    ∃ c' : V → ℕ, IsValidBCPColoring G d c' ∧ (∀ v, c' v ≤ k) ∧ c' h ≤ (k + 1) / 2 := by
  by_cases hh : c h ≤ (k + 1) / 2
  · exact ⟨c, hvalid, hle, hh⟩
  · obtain ⟨hvalid', hle'⟩ := reflectColoring_valid hvalid hle
    refine ⟨reflectColoring k c, hvalid', hle', ?_⟩
    unfold reflectColoring
    have := hle h
    omega

/-- **Repaired Proposition B.1 (`prop:symmetry`, optimal span `k*`)**: for any optimal BCP
solution with span `k*` and any vertex `h` (in particular, a highest-degree vertex), there exists
an optimal BCP solution `c'` with the same span `k*` satisfying `c'(h) ≤ ⌈k* / 2⌉ = (k* + 1) / 2`.
-/
theorem symmetry_breaking_optimal_ceil_valid {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {kStar : ℕ} (h : V) {c : V → ℕ} (hopt : IsOptimalBCPColoring G d kStar c) :
    ∃ c' : V → ℕ, IsOptimalBCPColoring G d kStar c' ∧ c' h ≤ (kStar + 1) / 2 := by
  by_cases hh : c h ≤ (kStar + 1) / 2
  · exact ⟨c, hopt, hh⟩
  · refine ⟨reflectColoring kStar c, reflectColoring_optimal hopt, ?_⟩
    unfold reflectColoring
    have := (isOptimalBCPColoring_iff.1 hopt).2.1 h
    omega

/-- For every even optimal span `k*`, the literal `⌊k* / 2⌋` bound of Proposition B.1 holds
verbatim. -/
theorem symmetry_breaking_even_valid {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {kStar : ℕ} (heven : Even kStar) (h : V) {c : V → ℕ}
    (hopt : IsOptimalBCPColoring G d kStar c) :
    ∃ c' : V → ℕ, IsOptimalBCPColoring G d kStar c' ∧ c' h ≤ kStar / 2 := by
  obtain ⟨c', hopt', hceil⟩ := symmetry_breaking_optimal_ceil_valid h hopt
  obtain ⟨m, rfl⟩ := heven
  refine ⟨c', hopt', ?_⟩
  omega

/-! ### Disproof of Literal Odd-Span Floor Bound in Proposition B.1 (`main.tex:1122-1124`) -/

/-- Connected 4-vertex counterexample graph for Proposition B.1: vertex `0` is adjacent to
`1, 2, 3` (unique highest degree `3`), and `1` is adjacent to `2` (`deg 1 = deg 2 = 2`,
`deg 3 = 1`). -/
@[expose] def symCounterGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  symm := ⟨fun u v h ↦ by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency for `symCounterGraph`. -/
instance instDecidableRelSymCounterGraphAdj : DecidableRel symCounterGraph.Adj := fun u v ↦ by
  unfold symCounterGraph
  dsimp only
  infer_instance

/-- Strictly positive edge weights on `symCounterGraph`: `d(1, 2) = 2` and all other edges `1`. -/
@[expose] def symCounterWeight : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun u v ↦ if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2 else 1,
    fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩

/-- An optimal span-3 coloring of `(symCounterGraph, symCounterWeight)`: `c(0)=2, c(1)=1, c(2)=3,
c(3)=1`. -/
@[expose] def symCounterColoring : Fin 4 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | 3 => 1

/-- **Counterexample to literal Proposition B.1 (`prop:symmetry`, `main.tex:1122-1124`)**:
there exists a connected finite graph `G` with strictly positive integer edge weights, a strictly
unique highest-degree vertex `h = 0` (`deg(0) = 3 > deg(v)` for all `v ≠ 0`), and an optimal BCP
solution of span `k* = 3`, such that NO valid BCP solution of span `≤ 3` satisfies
`c(h) ≤ ⌊3 / 2⌋ = 1` (every optimal coloring forces `c(h) = 2`). -/
theorem symmetry_breaking_floor_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (d : Sym2 (Fin 4) → ℕ)
      (h : Fin 4) (kStar : ℕ) (c₀ : Fin 4 → ℕ),
      G.Connected ∧
      (∀ ⦃u v : Fin 4⦄, G.Adj u v → 1 ≤ d s(u, v)) ∧
      (∀ v : Fin 4, v ≠ h → G.degree v < G.degree h) ∧
      IsOptimalBCPColoring G d kStar c₀ ∧
      ¬∃ c : Fin 4 → ℕ, IsValidBCPColoring G d c ∧ (∀ v, c v ≤ kStar) ∧ c h ≤ kStar / 2 := by
  refine ⟨symCounterGraph, inferInstance, symCounterWeight, 0, 3, symCounterColoring,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 4, symCounterGraph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by simp [symCounterGraph])
      · exact SimpleGraph.Adj.reachable (by simp [symCounterGraph])
      · exact SimpleGraph.Adj.reachable (by simp [symCounterGraph])
    exact (h0 u).symm.trans (h0 v)
  · intro u v _
    fin_cases u <;> fin_cases v <;> decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · decide
    · decide
    · decide
  · rw [isOptimalBCPColoring_iff]
    refine ⟨isValidBCPColoring_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro u v huv
      fin_cases u <;> fin_cases v <;>
        simp_all [symCounterGraph, symCounterWeight, symCounterColoring, Nat.dist]
    · intro v; fin_cases v <;> decide
    · intro k' hk'
      obtain ⟨c, hvalid, hle⟩ := hasValidBCPColoring_iff.1 hk'
      obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
      have hadj : symCounterGraph.Adj 1 2 := by simp [symCounterGraph]
      have hd := hdist hadj
      have hw : symCounterWeight s(1, 2) = 2 := by decide
      rw [hw, Nat.dist] at hd
      have h1 := hpos 1; have h2 := hpos 2; have h3 := hle 1; have h4 := hle 2
      omega
  · rintro ⟨c, hvalid, hle, hfloor⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    have h01 : symCounterGraph.Adj 0 1 := by simp [symCounterGraph]
    have h02 : symCounterGraph.Adj 0 2 := by simp [symCounterGraph]
    have h12 : symCounterGraph.Adj 1 2 := by simp [symCounterGraph]
    have d01 := hdist h01
    have d02 := hdist h02
    have d12 := hdist h12
    have w01 : symCounterWeight s(0, 1) = 1 := by decide
    have w02 : symCounterWeight s(0, 2) = 1 := by decide
    have w12 : symCounterWeight s(1, 2) = 2 := by decide
    rw [w01, Nat.dist] at d01
    rw [w02, Nat.dist] at d02
    rw [w12, Nat.dist] at d12
    have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
    have l0 := hle 0; have l1 := hle 1; have l2 := hle 2
    omega

/-! ### Equisatisfiability of Symmetry-Breaking Clauses Across All 6 Encodings -/

/-- Repaired symmetry-breaking clause for `1G` (`main.tex:596`): `¬y_{h, ⌈k/2⌉ + 1}`. -/
def symBreak1G {V : Type*} (k : ℕ) (h : V) : CNF (Var1G V k) :=
  mkClause [lit1G k h (((k + 1) / 2 : ℕ) + 1) false]

/-- Repaired symmetry-breaking clause for `1L` (`main.tex:597`): `y_{h, ⌈k/2⌉}`. -/
def symBreak1L {V : Type*} (k : ℕ) (h : V) : CNF (Var1L V k) :=
  mkClause [lit1L k h ((k + 1) / 2 : ℕ) true]

/-- Repaired symmetry-breaking clauses for `2G` (`main.tex:598`): `¬x_{h, j}` for `j > ⌈k/2⌉`. -/
def symBreak2G {V : Type*} (k : ℕ) (h : V) : CNF (Var2G V k) :=
  (List.range' ((k + 1) / 2 + 1) (k - (k + 1) / 2)).flatMap fun (j : ℕ) ↦
    mkClause [lit2GX k h (j : ℤ) false]

/-- Repaired symmetry-breaking clauses for `2L` (`main.tex:598`): `¬x_{h, j}` for `j > ⌈k/2⌉`. -/
def symBreak2L {V : Type*} (k : ℕ) (h : V) : CNF (Var2L V k) :=
  (List.range' ((k + 1) / 2 + 1) (k - (k + 1) / 2)).flatMap fun (j : ℕ) ↦
    mkClause [lit2LX k h (j : ℤ) false]

/-- Repaired symmetry-breaking clauses for `X` (`main.tex:598`): `¬x_{h, j}` for `j > ⌈k/2⌉`. -/
def symBreakX {V : Type*} (k : ℕ) (h : V) : CNF (VarBlockX V) :=
  (List.range' ((k + 1) / 2 + 1) (k - (k + 1) / 2)).map fun (j : ℕ) ↦ [(.x h j, false)]

/-- Repaired symmetry-breaking clauses for `Xa` (`main.tex:598`): `¬x_{h, j}` for `j > ⌈k/2⌉`. -/
def symBreakXa {V : Type*} (k : ℕ) (h : V) : CNF (VarBlockXa V) :=
  (List.range' ((k + 1) / 2 + 1) (k - (k + 1) / 2)).map fun (j : ℕ) ↦ [(.base (.x h j), false)]

/-- Equisatisfiability of `1G` with repaired symmetry breaking. -/
theorem encode1G_symBreak_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} (h : V) :
    (encode1G G d k ++ symBreak1G k h).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact encode1G_satisfiable_iff.1 ⟨σ, hσ.1⟩
  · intro hcol
    obtain ⟨c0, hv0, hl0⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨c, hvalid, hle, hh⟩ := symmetry_breaking_ceil_valid h hv0 hl0
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var1G V k → Bool := fun p ↦ decide (p.2.val + 2 ≤ c p.1)
    have heval : ∀ u : V, ∀ j : ℤ, eval1G k σ u j = true ↔ j ≤ c u := eval1G_of_coloring hpos hle
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode1G_iff σ).2 ⟨fun u ↦ (heval u 1).2 (by have := hpos u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u j).1 hj; omega),
      fun u v huv j _ _ hju hju1 ↦ ?_⟩, ?_⟩
    · have hjle : (j : ℤ) ≤ c u := (heval u j).1 hju
      have hjge : ¬((j : ℤ) + 1 ≤ c u) := fun h' ↦ by have := (heval u _).2 h'; simp [hju1] at this
      have hcu : c u = j := by omega
      have hd := hdist huv
      rw [hcu, Nat.dist] at hd
      rcases le_total j (c v) with hle' | hge'
      · right; exact (heval v _).2 (by omega)
      · left; exact Bool.eq_false_iff.2 fun h' ↦ by have := (heval v _).1 h'; omega
    · simp only [symBreak1G, eval_mkClause_iff, List.mem_singleton, exists_eq_left,
        symLit_eval_lit1G, beq_iff_eq]
      exact Bool.eq_false_iff.2 fun ht ↦ by have := (heval h _).1 ht; omega

/-- Equisatisfiability of `1L` with repaired symmetry breaking. -/
theorem encode1L_symBreak_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} (h : V) :
    (encode1L G d k ++ symBreak1L k h).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact encode1L_satisfiable_iff.1 ⟨σ, hσ.1⟩
  · intro hcol
    obtain ⟨c0, hv0, hl0⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨c, hvalid, hle, hh⟩ := symmetry_breaking_ceil_valid h hv0 hl0
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var1L V k → Bool := fun p ↦ decide (c p.1 ≤ p.2.val + 1)
    have heval : ∀ u : V, ∀ j : ℤ, eval1L k σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval1L_of_coloring hpos hle
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode1L_iff σ).2 ⟨fun u ↦ (heval u k).2 (by have := hle u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u j).1 hj; omega),
      fun u v huv j _ _ hju hju1 ↦ ?_⟩, ?_⟩
    · have hjge : (c u : ℤ) ≤ j := (heval u j).1 hju
      have hjle : ¬((c u : ℤ) ≤ (j : ℤ) - 1) := fun h' ↦ by
        have := (heval u _).2 h'; simp [hju1] at this
      have hcu : c u = j := by omega
      have hd := hdist huv
      rw [hcu, Nat.dist] at hd
      rcases le_total (c v) j with hle' | hge'
      · left; exact (heval v _).2 (by omega)
      · right; exact Bool.eq_false_iff.2 fun h' ↦ by have := (heval v _).1 h'; omega
    · simp only [symBreak1L, eval_mkClause_iff, List.mem_singleton, exists_eq_left,
        symLit_eval_lit1L, beq_iff_eq]
      exact (heval h _).2 (by omega)

/-- Equisatisfiability of `2G` with repaired symmetry breaking. -/
theorem encode2G_symBreak_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} (h : V) :
    (encode2G G d k ++ symBreak2G k h).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact encode2G_satisfiable_iff.1 ⟨σ, hσ.1⟩
  · intro hcol
    obtain ⟨c0, hv0, hl0⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨c, hvalid, hle, hh⟩ := symmetry_breaking_ceil_valid h hv0 hl0
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2G V k → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (p.2.val + 1 ≤ c p.1))
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2GY k σ u j = true ↔ j ≤ c u :=
      eval2GY_of_coloring hpos hle
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k → (eval2GX k σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjk ↦ eval2GX_of_coloring c u hj1 hjk
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode2G_iff σ).2 ⟨fun u ↦ (hevalY u 1).2 (by have := hpos u; omega),
      fun u j hj1 hjk ↦ ?_,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjk hxu ↦ ?_⟩, ?_⟩
    · simp only [hevalX u j hj1 hjk, hevalY u j, Bool.eq_false_iff, ne_eq,
        hevalY u ((j : ℤ) + 1)]
      omega
    · have hcu : c u = j := (hevalX u j hj1 hjk).1 hxu
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total j (c v) with hle' | hge'
      · right; exact (hevalY v _).2 (by omega)
      · left; exact Bool.eq_false_iff.2 fun h' ↦ by have := (hevalY v _).1 h'; omega
    · simp only [symBreak2G, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff, List.mem_singleton,
        exists_eq_left, symLit_eval_lit2GX, List.mem_range'_1, beq_iff_eq]
      intro j ⟨hj1, hj2⟩
      exact Bool.eq_false_iff.2 fun ht ↦ by
        have := (hevalX h j (by omega) (by omega)).1 ht
        omega

/-- Equisatisfiability of `2L` with repaired symmetry breaking. -/
theorem encode2L_symBreak_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : Sym2 V → ℕ} {k : ℕ} (h : V) :
    (encode2L G d k ++ symBreak2L k h).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact encode2L_satisfiable_iff.1 ⟨σ, hσ.1⟩
  · intro hcol
    obtain ⟨c0, hv0, hl0⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨c, hvalid, hle, hh⟩ := symmetry_breaking_ceil_valid h hv0 hl0
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2L V k → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (c p.1 ≤ p.2.val + 1))
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2LY k σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval2LY_of_coloring hpos hle
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k → (eval2LX k σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjk ↦ eval2LX_of_coloring c u hj1 hjk
    refine ⟨σ, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨(eval_encode2L_iff σ).2 ⟨fun u ↦ (hevalY u k).2 (by have := hle u; omega),
      fun u j hj1 hjk ↦ ?_,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjk hxu ↦ ?_⟩, ?_⟩
    · simp only [hevalX u j hj1 hjk, hevalY u j, Bool.eq_false_iff, ne_eq,
        hevalY u ((j : ℤ) - 1)]
      omega
    · have hcu : c u = j := (hevalX u j hj1 hjk).1 hxu
      have hd := hdist huv; rw [hcu, Nat.dist] at hd
      rcases le_total (c v) j with hle' | hge'
      · left; exact (hevalY v _).2 (by omega)
      · right; exact Bool.eq_false_iff.2 fun h' ↦ by have := (hevalY v _).1 h'; omega
    · simp only [symBreak2L, CNF.eval_flatMap_eq_true_iff, eval_mkClause_iff, List.mem_singleton,
        exists_eq_left, symLit_eval_lit2LX, List.mem_range'_1, beq_iff_eq]
      intro j ⟨hj1, hj2⟩
      exact Bool.eq_false_iff.2 fun ht ↦ by
        have := (hevalX h j (by omega) (by omega)).1 ht
        omega

/-- Equisatisfiability of block encoding `X` with repaired symmetry breaking. -/
theorem encodeX_symBreak_satisfiable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) {w : V → ℕ} (hw : ∀ u, 1 ≤ w u)
    {k : ℕ} (h : V) :
    (encodeX G d w k ++ symBreakX k h).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact (encodeX_satisfiable_iff hd hw).1 ⟨σ, hσ.1⟩
  · intro hcol
    obtain ⟨c0, hv0, hl0⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨c, hvalid, hle, hh⟩ := symmetry_breaking_ceil_valid h hv0 hl0
    refine ⟨canonicalAssignX c, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨eval_encodeX_complete hd hw hvalid hle, ?_⟩
    simp only [symBreakX, CNF.eval_map_eq_true_iff, List.mem_range'_1, Clause.eval_eq_true_iff,
      List.mem_singleton, exists_eq_left, canonicalAssignX_x]
    intro j ⟨hj1, _⟩
    exact decide_eq_false (by omega)

/-- Equisatisfiability of block encoding `Xa` with repaired symmetry breaking. -/
theorem encodeXa_symBreak_satisfiable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) {w : V → ℕ} (hw : ∀ u, 1 ≤ w u)
    {k : ℕ} (h : V) :
    (encodeXa G d w k ++ symBreakXa k h).Satisfiable ↔ HasValidBCPColoring G d k := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact (encodeXa_satisfiable_iff hd hw).1 ⟨σ, hσ.1⟩
  · intro hcol
    obtain ⟨c0, hv0, hl0⟩ := hasValidBCPColoring_iff.1 hcol
    obtain ⟨c, hvalid, hle, hh⟩ := symmetry_breaking_ceil_valid h hv0 hl0
    refine ⟨canonicalAssignXa c, ?_⟩
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨eval_encodeXa_complete hd hw hvalid hle, ?_⟩
    simp only [symBreakXa, CNF.eval_map_eq_true_iff, List.mem_range'_1, Clause.eval_eq_true_iff,
      List.mem_singleton, exists_eq_left, canonicalAssignXa_x]
    intro j ⟨hj1, _⟩
    exact decide_eq_false (by omega)

end Papers.arxiv_2602_08423
