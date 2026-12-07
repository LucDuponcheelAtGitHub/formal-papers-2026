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
public import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_08423.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Order-Based SAT Encodings for the Bandwidth Coloring Problem

This module formalizes Sections 4.3–4.4 and Appendix A (`thm:correctness`) of Nguyen, Kieu, and
To, *SAT Encodings for Bandwidth Coloring: A Systematic Design Study* (`arXiv:2602.08423`),
including the four proposed order-based encodings (`1G`, `1L`, `2G`, `2L`), the literal Eq. (8)
sign counterexample, and their weight-independent clause-count upper bounds for Proposition 4.1
(`prop:encoding-size`).

## Main definitions

* `Papers.arxiv_2602_08423.encode1G`, `encode1L`, `encode2G`, `encode2L`: the four proposed
  order-based SAT encodings over `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2602_08423.encode1LLiteral`: the literal clause of Eq. (8) (`main.tex:363`),
  retained solely to certify its sign discrepancy.

## Main results

* `encode1G_satisfiable_iff`, `encode1L_satisfiable_iff`, `encode2G_satisfiable_iff`,
  `encode2L_satisfiable_iff`, `correctness_of_order_based_encodings`: Theorem A.1
  (`thm:correctness`) for all four order-based encodings.
* `encode1LLiteral_unsound_counterexample`: counterexample on `K₂` (`d = 1`, `k = 1`) showing
  that the literal sign `¬y_{u, j-1}` in Eq. (8) (`main.tex:363`) is unsound.
* `length_encode1G_le`, `length_encode1L_le`, `length_encode2G_le`, `length_encode2L_le`:
  weight-independent clause-count upper bounds matching Proposition 4.1 (`prop:encoding-size`).
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

/-! ### Canonical Vertex and Directed-Edge Lists -/

/-- List of all vertices of a finite type `V`. -/
noncomputable def vertexList (V : Type*) [Fintype V] : List V :=
  (Finset.univ : Finset V).toList

/-- Membership in `vertexList V` holds for every vertex. -/
theorem mem_vertexList {V : Type*} [Fintype V] (v : V) : v ∈ vertexList V := by
  simp [vertexList]

/-- The length of `vertexList V` equals `Fintype.card V`. -/
theorem length_vertexList (V : Type*) [Fintype V] :
    (vertexList V).length = Fintype.card V := by
  simp [vertexList]

/-- List of all ordered adjacent vertex pairs `(u, v)` of `G`. -/
noncomputable def adjPairs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List (V × V) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).toList

/-- Membership in `adjPairs G` is equivalent to adjacency in `G`. -/
theorem mem_adjPairs_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} : (u, v) ∈ adjPairs G ↔ G.Adj u v := by
  simp [adjPairs]

/-- The number of ordered adjacent pairs equals `2 * |E|`. -/
theorem length_adjPairs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (adjPairs G).length = 2 * G.edgeFinset.card := by
  rw [adjPairs, Finset.length_toList]
  have h1 : ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2).card =
      ∑ u : V, G.degree u := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def]
    have hset : (G.neighborSet u).toFinset = Finset.univ.filter (fun v : V ↦ G.Adj u v) := by
      ext v
      simp [SimpleGraph.mem_neighborSet]
    rw [hset, Finset.card_filter]
  rw [h1, G.sum_degrees_eq_twice_card_edges]

/-- Summing a symmetric edge function over `adjPairs G` equals twice the sum over `G.edgeFinset`.
-/
theorem sum_adjPairs_eq_twice_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Sym2 V → ℕ) :
    ((adjPairs G).map fun p ↦ f s(p.1, p.2)).sum = 2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  let S : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hlist : ((adjPairs G).map fun p ↦ f s(p.1, p.2)).sum = ∑ p ∈ S, f s(p.1, p.2) := by
    change (S.toList.map fun p ↦ f s(p.1, p.2)).sum = ∑ p ∈ S, f s(p.1, p.2)
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList S, Multiset.map_coe, Multiset.sum_coe]
  rw [hlist]
  have hmap : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact SimpleGraph.mem_edgeFinset.2 hp
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
    have hne : u ≠ v := G.ne_of_adj huv
    have hfib : (S.filter fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    dsimp only
    rw [Sym2.eq_swap (a := v) (b := u)]
    omega

/-! ### One-Variable Greater-Than Encoding (`1G`, Section 4.3.1) -/

/-- Variable type for `1G`: `(k - 1) * |V|` free Boolean variables `y_{u, j}` (`j ∈ [2, k]`),
with `y_{u, j} = true` for `j ≤ 1` and `y_{u, j} = false` for `j > k`. -/
abbrev Var1G (V : Type*) (k : ℕ) : Type _ := V × Fin (k - 1)

/-- Boundary-aware evaluation of `y_{u, j}` (`c(u) ≥ j`) under a `1G` assignment `σ`. -/
@[expose] def eval1G {V : Type*} (k : ℕ) (σ : Var1G V k → Bool) (u : V) (j : ℤ) : Bool :=
  if hgt : j > k then false
  else if hle : j ≤ 1 then true
  else σ (u, ⟨(j - 2).toNat, by omega⟩)

/-- Symbolic literal for `y_{u, j}` (polarity `pol`) in `1G`. -/
@[expose] def lit1G {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (Var1G V k) :=
  if hgt : j > k then Sum.inl (!pol)
  else if hle : j ≤ 1 then Sum.inl pol
  else Sum.inr ((u, ⟨(j - 2).toNat, by omega⟩), pol)

/-- Evaluating `lit1G` matches `eval1G` compared with polarity `pol`. -/
theorem symLit_eval_lit1G {V : Type*} (k : ℕ) (σ : Var1G V k → Bool) (u : V) (j : ℤ) (pol : Bool) :
    SymLit.eval σ (lit1G k u j pol) = (eval1G k σ u j == pol) := by
  unfold lit1G eval1G
  split_ifs <;> cases pol <;> rfl

/-- Boundary value of `eval1G` above `k`. -/
theorem eval1G_of_gt {V : Type*} {k : ℕ} (σ : Var1G V k → Bool) (u : V) {j : ℤ} (h : j > k) :
    eval1G k σ u j = false := by
  unfold eval1G; simp [h]

/-- Boundary value of `eval1G` at or below `1` when `j ≤ k`. -/
theorem eval1G_of_le_one {V : Type*} {k : ℕ} (σ : Var1G V k → Bool) (u : V) {j : ℤ}
    (h : j ≤ 1) (hk : ¬j > k) : eval1G k σ u j = true := by
  unfold eval1G; simp [hk, h]

/-- Evaluation of `eval1G` on the canonical threshold assignment induced by a coloring `c`. -/
theorem eval1G_of_coloring {V : Type*} {k : ℕ} {c : V → ℕ}
    (hpos : ∀ u, 1 ≤ c u) (hle : ∀ u, c u ≤ k) (u : V) (j : ℤ) :
    eval1G k (fun p : Var1G V k ↦ decide (p.2.val + 2 ≤ c p.1)) u j = true ↔ j ≤ c u := by
  unfold eval1G; have := hpos u; have := hle u
  split_ifs
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · simp only [decide_eq_true_eq]; omega

/-- The `1G` SAT encoding for `(G, d, k)` (Section 4.3.1, `main.tex:332-348`). -/
noncomputable def encode1G {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (Var1G V k) :=
  let base := (vertexList V).flatMap fun u ↦ mkClause [lit1G k u 1 true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 2 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [lit1G k u (j : ℤ) false, lit1G k u ((j : ℤ) - 1) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        lit1G k p.1 (j : ℤ) false,
        lit1G k p.1 ((j : ℤ) + 1) true,
        lit1G k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ) + 1) false,
        lit1G k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ)) true]
  base ++ ord ++ dist

/-- Semantic characterization of a satisfying assignment for `encode1G`. -/
theorem eval_encode1G_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} (σ : Var1G V k → Bool) :
    (encode1G G d k).eval σ = true ↔
      (∀ u : V, eval1G k σ u 1 = true) ∧
      (∀ u : V, ∀ j : ℕ, 2 ≤ j → j ≤ k →
        eval1G k σ u j = true → eval1G k σ u ((j : ℤ) - 1) = true) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        eval1G k σ u j = true → eval1G k σ u ((j : ℤ) + 1) = false →
        eval1G k σ v ((j : ℤ) - (d s(u, v) : ℤ) + 1) = false ∨
        eval1G k σ v ((j : ℤ) + (d s(u, v) : ℤ)) = true) := by
  simp only [encode1G, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, symLit_eval_lit1G, mem_vertexList, true_implies, List.mem_range'_1,
    Prod.forall, mem_adjPairs_iff, beq_iff_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h u j hj2 hjk hju
      exact (h u j ⟨hj2, by omega⟩).resolve_left (by simp [hju])
    · intro h u j ⟨hj2, hjlt⟩
      by_cases hju : eval1G k σ u (j : ℤ) = true
      · exact Or.inr (h u j hj2 (by omega) hju)
      · exact Or.inl (Bool.eq_false_iff.2 hju)
  · constructor
    · intro h u v huv j hj1 hjk hju hju1
      rcases h u v huv j ⟨hj1, by omega⟩ with h1 | h2 | h3 | h4
      · simp [hju] at h1
      · simp [hju1] at h2
      · exact Or.inl h3
      · exact Or.inr h4
    · intro h u v huv j ⟨hj1, hjlt⟩
      by_cases hju : eval1G k σ u (j : ℤ) = true
      · by_cases hju1 : eval1G k σ u ((j : ℤ) + 1) = true
        · exact Or.inr (Or.inl hju1)
        · rcases h huv j hj1 (by omega) hju (Bool.eq_false_iff.2 hju1) with h3 | h4
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
      · exact Or.inl (Bool.eq_false_iff.2 hju)

/-- Auxiliary characterization: a decreasing Boolean predicate `f : ℤ → Bool` that is `true` on
`≤ 1` and `false` on `> k` (for `k ≥ 1`) is the threshold indicator `(· ≤ c)` for a unique
`c ∈ [1, k]`. -/
theorem exists_color_of_dec_prefix {k : ℕ} (hk : 1 ≤ k) {f : ℤ → Bool}
    (hlow : ∀ j : ℤ, j ≤ 1 → f j = true)
    (hhigh : ∀ j : ℤ, j > k → f j = false)
    (hord : ∀ j : ℕ, 2 ≤ j → j ≤ k → f j = true → f ((j : ℤ) - 1) = true) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, f j = true ↔ j ≤ c := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ f ((m : ℤ) + 1) = false :=
    ⟨k, hk, hhigh ((k : ℤ) + 1) (by omega)⟩
  let c := Nat.find hex
  have hspec := Nat.find_spec hex
  have hc1 : 1 ≤ c := hspec.1
  have hck : c ≤ k := Nat.find_min' hex ⟨hk, hhigh ((k : ℤ) + 1) (by omega)⟩
  have hfc1 : f ((c : ℤ) + 1) = false := hspec.2
  have hfc : f (c : ℤ) = true := by
    by_cases heq : c = 1
    · rw [heq]; exact hlow 1 (by omega)
    · have hmin := Nat.find_min hex (m := c - 1) (by omega)
      have h1 : 1 ≤ c - 1 := by omega
      have hne : f (((c - 1 : ℕ) : ℤ) + 1) ≠ false := fun hf ↦ hmin ⟨h1, hf⟩
      have hcast : (((c - 1 : ℕ) : ℤ) + 1) = (c : ℤ) := by omega
      rw [hcast] at hne
      exact Bool.eq_true_of_not_eq_false hne
  have hstep : ∀ j : ℤ, f (j + 1) = true → f j = true := by
    intro j hj
    by_cases h1 : j ≤ 1
    · exact hlow j h1
    · by_cases h2 : j + 1 > k
      · simp [hhigh (j + 1) h2] at hj
      · have hpos : 2 ≤ (j + 1).toNat := by omega
        have hle : (j + 1).toNat ≤ k := by omega
        have hcast1 : ((j + 1).toNat : ℤ) = j + 1 := by omega
        have hcast2 : (((j + 1).toNat : ℤ) - 1) = j := by omega
        rw [← hcast2]
        exact hord (j + 1).toNat hpos hle (by rwa [hcast1])
  refine ⟨c, hc1, hck, fun j ↦ ⟨?_, ?_⟩⟩
  · intro hfj
    by_contra hgt
    push Not at hgt
    have hdiff : ∃ n : ℕ, j = (c : ℤ) + 1 + n := ⟨(j - c - 1).toNat, by omega⟩
    obtain ⟨n, rfl⟩ := hdiff
    clear hgt
    induction n with
    | zero => simp [hfc1] at hfj
    | succ m ih =>
      apply ih
      have : (c : ℤ) + 1 + ↑(m + 1) = ((c : ℤ) + 1 + m) + 1 := by omega
      rw [this] at hfj
      exact hstep _ hfj
  · intro hjle
    have hdiff : ∃ n : ℕ, (c : ℤ) = j + n := ⟨(c - j).toNat, by omega⟩
    obtain ⟨n, hEq⟩ := hdiff
    clear hjle
    induction n generalizing j with
    | zero =>
      have : j = c := by omega
      rwa [this]
    | succ m ih =>
      apply hstep j
      exact ih (j + 1) (by omega)

/-- Correctness of the `1G` encoding (Theorem A.1, `thm:correctness`): `encode1G G d k` is
satisfiable if and only if there exists a valid BCP coloring of `(G, d)` with span at most `k`. -/
theorem encode1G_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} :
    (encode1G G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_encode1G_iff] at hσ
    obtain ⟨hbase, hord, hdist⟩ := hσ
    by_cases hk : k = 0
    · subst hk
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have := hbase u
        simp [eval1G] at this⟩
      exact ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hk1 : 1 ≤ k := by omega
      have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, eval1G k σ u j = true ↔ j ≤ c := by
        intro u
        refine exists_color_of_dec_prefix hk1 ?_ ?_ (hord u)
        · intro j hj
          unfold eval1G
          have hnotgt : ¬j > k := by omega
          simp [hnotgt, hj]
        · intro j hj
          unfold eval1G
          simp [hj]
      choose c hc1 hck hiff using hcol
      refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval1G k σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval1G k σ u ((c u : ℤ) + 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      rcases hdist huv (c u) (hc1 u) (hck u) hcuT hcuF with hvF | hvT
      · have hnot : ¬((c u : ℤ) - (d s(u, v) : ℤ) + 1 ≤ c v) := by
          intro hle
          have := (hiff v _).2 hle
          simp [hvF] at this
        rw [Nat.dist]
        omega
      · have hle : (c u : ℤ) + (d s(u, v) : ℤ) ≤ c v := (hiff v _).1 hvT
        rw [Nat.dist]
        omega
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var1G V k → Bool := fun p ↦ decide (p.2.val + 2 ≤ c p.1)
    refine ⟨σ, (eval_encode1G_iff σ).2 ?_⟩
    have heval : ∀ u : V, ∀ j : ℤ, eval1G k σ u j = true ↔ j ≤ c u := eval1G_of_coloring hpos hle
    refine ⟨fun u ↦ (heval u 1).2 (by have := hpos u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u j).1 hj; omega),
      fun u v huv j _ _ hju hju1 ↦ ?_⟩
    have hjle : (j : ℤ) ≤ c u := (heval u j).1 hju
    have hjge : ¬((j : ℤ) + 1 ≤ c u) := fun h ↦ by
      have := (heval u _).2 h
      simp [hju1] at this
    have hcu : c u = j := by omega
    have hd := hdist huv
    rw [hcu, Nat.dist] at hd
    rcases le_total j (c v) with hle' | hge'
    · right
      exact (heval v _).2 (by omega)
    · left
      exact Bool.eq_false_iff.2 fun h ↦ by
        have := (heval v _).1 h
        omega

/-! ### One-Variable Less-Than Encoding (`1L`, Section 4.3.2) -/

/-- Variable type for `1L`: `(k - 1) * |V|` free Boolean variables `y_{u, j}` (`j ∈ [1, k - 1]`),
with `y_{u, j} = false` for `j ≤ 0` and `y_{u, j} = true` for `j ≥ k`. -/
abbrev Var1L (V : Type*) (k : ℕ) : Type _ := V × Fin (k - 1)

/-- Boundary-aware evaluation of `y_{u, j}` (`c(u) ≤ j`) under a `1L` assignment `σ`. -/
@[expose] def eval1L {V : Type*} (k : ℕ) (σ : Var1L V k → Bool) (u : V) (j : ℤ) : Bool :=
  if hle : j ≤ 0 then false
  else if hge : j ≥ k then true
  else σ (u, ⟨(j - 1).toNat, by omega⟩)

/-- Symbolic literal for `y_{u, j}` (polarity `pol`) in `1L`. -/
@[expose] def lit1L {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (Var1L V k) :=
  if hle : j ≤ 0 then Sum.inl (!pol)
  else if hge : j ≥ k then Sum.inl pol
  else Sum.inr ((u, ⟨(j - 1).toNat, by omega⟩), pol)

/-- Evaluating `lit1L` matches `eval1L` compared with polarity `pol`. -/
theorem symLit_eval_lit1L {V : Type*} (k : ℕ) (σ : Var1L V k → Bool) (u : V) (j : ℤ) (pol : Bool) :
    SymLit.eval σ (lit1L k u j pol) = (eval1L k σ u j == pol) := by
  unfold lit1L eval1L
  split_ifs <;> cases pol <;> rfl

/-- Boundary value of `eval1L` at or below `0`. -/
theorem eval1L_of_le_zero {V : Type*} {k : ℕ} (σ : Var1L V k → Bool) (u : V) {j : ℤ} (h : j ≤ 0) :
    eval1L k σ u j = false := by
  unfold eval1L; simp [h]

/-- Boundary value of `eval1L` at or above `k` when `j > 0`. -/
theorem eval1L_of_ge {V : Type*} {k : ℕ} (σ : Var1L V k → Bool) (u : V) {j : ℤ}
    (h0 : ¬j ≤ 0) (hk : j ≥ k) : eval1L k σ u j = true := by
  unfold eval1L; simp [h0, hk]

/-- Evaluation of `eval1L` on the canonical threshold assignment induced by a coloring `c`. -/
theorem eval1L_of_coloring {V : Type*} {k : ℕ} {c : V → ℕ}
    (hpos : ∀ u, 1 ≤ c u) (hle : ∀ u, c u ≤ k) (u : V) (j : ℤ) :
    eval1L k (fun p : Var1L V k ↦ decide (c p.1 ≤ p.2.val + 1)) u j = true ↔ (c u : ℤ) ≤ j := by
  unfold eval1L; have := hpos u; have := hle u
  split_ifs
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · simp only [decide_eq_true_eq]; omega

/-- The `1L` SAT encoding for `(G, d, k)` (Section 4.3.2, with the repaired distance clause
`y_{u, j} → (y_{u, j-1} ∨ y_{v, j-d} ∨ ¬y_{v, j+d-1})`). -/
noncomputable def encode1L {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (Var1L V k) :=
  let base := (vertexList V).flatMap fun u ↦ mkClause [lit1L k u k true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 1 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [lit1L k u (j : ℤ) false, lit1L k u ((j : ℤ) + 1) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        lit1L k p.1 (j : ℤ) false,
        lit1L k p.1 ((j : ℤ) - 1) true,
        lit1L k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) true,
        lit1L k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) false]
  base ++ ord ++ dist

/-- Semantic characterization of a satisfying assignment for `encode1L`. -/
theorem eval_encode1L_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} (σ : Var1L V k → Bool) :
    (encode1L G d k).eval σ = true ↔
      (∀ u : V, eval1L k σ u k = true) ∧
      (∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        eval1L k σ u j = true → eval1L k σ u ((j : ℤ) + 1) = true) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        eval1L k σ u j = true → eval1L k σ u ((j : ℤ) - 1) = false →
        eval1L k σ v ((j : ℤ) - (d s(u, v) : ℤ)) = true ∨
        eval1L k σ v ((j : ℤ) + (d s(u, v) : ℤ) - 1) = false) := by
  simp only [encode1L, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, symLit_eval_lit1L, mem_vertexList, true_implies, List.mem_range'_1,
    Prod.forall, mem_adjPairs_iff, beq_iff_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h u j hj1 hjk hju
      exact (h u j ⟨hj1, by omega⟩).resolve_left (by simp [hju])
    · intro h u j ⟨hj1, hjlt⟩
      by_cases hju : eval1L k σ u (j : ℤ) = true
      · exact Or.inr (h u j hj1 (by omega) hju)
      · exact Or.inl (Bool.eq_false_iff.2 hju)
  · constructor
    · intro h u v huv j hj1 hjk hju hju1
      rcases h u v huv j ⟨hj1, by omega⟩ with h1 | h2 | h3 | h4
      · simp [hju] at h1
      · simp [hju1] at h2
      · exact Or.inl h3
      · exact Or.inr h4
    · intro h u v huv j ⟨hj1, hjlt⟩
      by_cases hju : eval1L k σ u (j : ℤ) = true
      · by_cases hju1 : eval1L k σ u ((j : ℤ) - 1) = true
        · exact Or.inr (Or.inl hju1)
        · rcases h huv j hj1 (by omega) hju (Bool.eq_false_iff.2 hju1) with h3 | h4
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
      · exact Or.inl (Bool.eq_false_iff.2 hju)

/-- Auxiliary characterization: an increasing Boolean predicate `f : ℤ → Bool` that is `false` on
`≤ 0` and `true` on `≥ k` (for `k ≥ 1`) is the threshold indicator `(c ≤ ·)` for a unique
`c ∈ [1, k]`. -/
private lemma exists_color_of_inc_suffix {k : ℕ} (hk : 1 ≤ k) {f : ℤ → Bool}
    (hlow : ∀ j : ℤ, j ≤ 0 → f j = false)
    (hhigh : ∀ j : ℤ, j ≥ k → f j = true)
    (hord : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → f j = true → f ((j : ℤ) + 1) = true) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, f j = true ↔ (c : ℤ) ≤ j := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ f (m : ℤ) = true := ⟨k, hk, hhigh k le_rfl⟩
  let c := Nat.find hex
  have hspec := Nat.find_spec hex
  have hc1 : 1 ≤ c := hspec.1
  have hck : c ≤ k := Nat.find_min' hex ⟨hk, hhigh k le_rfl⟩
  have hfc : f (c : ℤ) = true := hspec.2
  have hfc1 : f ((c : ℤ) - 1) = false := by
    by_cases heq : c = 1
    · rw [heq]; exact hlow 0 (by omega)
    · have hmin := Nat.find_min hex (m := c - 1) (by omega)
      have h1 : 1 ≤ c - 1 := by omega
      have hne : f ((c - 1 : ℕ) : ℤ) ≠ true := fun ht ↦ hmin ⟨h1, ht⟩
      have hcast : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
      rw [hcast] at hne
      exact Bool.eq_false_iff.2 hne
  have hstep : ∀ j : ℤ, f j = true → f (j + 1) = true := by
    intro j hj
    by_cases h1 : j ≤ 0
    · simp [hlow j h1] at hj
    · by_cases h2 : j + 1 ≥ k
      · exact hhigh (j + 1) h2
      · have hpos : 1 ≤ j.toNat := by omega
        have hle : j.toNat ≤ k - 1 := by omega
        have hcast : (j.toNat : ℤ) = j := by omega
        rw [← hcast]
        exact hord j.toNat hpos hle (by rwa [hcast])
  refine ⟨c, hc1, hck, fun j ↦ ⟨?_, ?_⟩⟩
  · intro hfj
    by_contra hlt
    push Not at hlt
    have hdiff : ∃ n : ℕ, (c : ℤ) - 1 = j + n := ⟨(c - 1 - j).toNat, by omega⟩
    obtain ⟨n, hEq⟩ := hdiff
    clear hlt
    induction n generalizing j with
    | zero =>
      have : j = (c : ℤ) - 1 := by omega
      rw [this, hfc1] at hfj
      simp at hfj
    | succ m ih =>
      exact ih (j + 1) (hstep j hfj) (by omega)
  · intro hcle
    have hdiff : ∃ n : ℕ, j = (c : ℤ) + n := ⟨(j - c).toNat, by omega⟩
    obtain ⟨n, rfl⟩ := hdiff
    clear hcle
    induction n with
    | zero => simpa using hfc
    | succ m ih =>
      have : (c : ℤ) + ↑(m + 1) = ((c : ℤ) + m) + 1 := by omega
      rw [this]
      exact hstep _ ih

/-- Correctness of the repaired `1L` encoding (Theorem A.1, `thm:correctness`): `encode1L G d k`
is satisfiable if and only if there exists a valid BCP coloring of `(G, d)` with span at most
`k`. -/
theorem encode1L_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} :
    (encode1L G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_encode1L_iff] at hσ
    obtain ⟨hbase, hord, hdist⟩ := hσ
    by_cases hk : k = 0
    · subst hk
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have := hbase u
        simp [eval1L] at this⟩
      exact ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hk1 : 1 ≤ k := by omega
      have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, eval1L k σ u j = true ↔ c ≤ j := by
        intro u
        refine exists_color_of_inc_suffix hk1 ?_ ?_ (hord u)
        · intro j hj
          unfold eval1L
          simp [hj]
        · intro j hj
          unfold eval1L
          have hnotle : ¬j ≤ 0 := by omega
          simp [hnotle, hj]
      choose c hc1 hck hiff using hcol
      refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval1L k σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval1L k σ u ((c u : ℤ) - 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      rcases hdist huv (c u) (hc1 u) (hck u) hcuT hcuF with hvT | hvF
      · have hle : (c v : ℤ) ≤ (c u : ℤ) - (d s(u, v) : ℤ) := (hiff v _).1 hvT
        rw [Nat.dist]
        omega
      · have hnot : ¬((c v : ℤ) ≤ (c u : ℤ) + (d s(u, v) : ℤ) - 1) := by
          intro hle
          have := (hiff v _).2 hle
          simp [hvF] at this
        rw [Nat.dist]
        omega
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var1L V k → Bool := fun p ↦ decide (c p.1 ≤ p.2.val + 1)
    refine ⟨σ, (eval_encode1L_iff σ).2 ?_⟩
    have heval : ∀ u : V, ∀ j : ℤ, eval1L k σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval1L_of_coloring hpos hle
    refine ⟨fun u ↦ (heval u k).2 (by have := hle u; omega),
      fun u j _ _ hj ↦ (heval u _).2 (by have := (heval u j).1 hj; omega),
      fun u v huv j _ _ hju hju1 ↦ ?_⟩
    have hjge : (c u : ℤ) ≤ j := (heval u j).1 hju
    have hjle : ¬((c u : ℤ) ≤ (j : ℤ) - 1) := fun h ↦ by
      have := (heval u _).2 h
      simp [hju1] at this
    have hcu : c u = j := by omega
    have hd := hdist huv
    rw [hcu, Nat.dist] at hd
    rcases le_total (c v) j with hle' | hge'
    · left
      exact (heval v _).2 (by omega)
    · right
      exact Bool.eq_false_iff.2 fun h ↦ by
        have := (heval v _).1 h
        omega

/-! ### Counterexample to Literal Eq. (8) in Section 4.3.2 (`main.tex:363`) -/

/-- Literal transcription of the `1L` distance clause Eq. (8) (`main.tex:363`), with the negated
literal `¬y_{u, j-1}` in place of `y_{u, j-1}`. -/
noncomputable def encode1LLiteral {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (Var1L V k) :=
  let base := (vertexList V).flatMap fun u ↦ mkClause [lit1L k u k true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 1 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [lit1L k u (j : ℤ) false, lit1L k u ((j : ℤ) + 1) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        lit1L k p.1 (j : ℤ) false,
        lit1L k p.1 ((j : ℤ) - 1) false,
        lit1L k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) true,
        lit1L k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) false]
  base ++ ord ++ dist

/-- Counterexample showing that literal Eq. (8) (`main.tex:363`) is unsound under all standing
hypotheses: on `K₂` with positive unit edge weight `d = 1` and span bound `k = 1`, no valid BCP
coloring exists, yet `encode1LLiteral` is satisfiable (because `y_{u, 0} = false` makes
`¬y_{u, 0}` tautologically true at `j = 1`). -/
theorem encode1LLiteral_unsound_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (d : Sym2 (Fin 2) → ℕ),
      (∀ ⦃u v : Fin 2⦄, G.Adj u v → 1 ≤ d s(u, v)) ∧
      (encode1LLiteral G d 1).Satisfiable ∧
      ¬ HasValidBCPColoring G d 1 := by
  refine ⟨⊤, inferInstance, fun _ ↦ 1, fun _ _ _ ↦ le_rfl, ?_, ?_⟩
  · refine ⟨fun _ ↦ false, ?_⟩
    simp only [encode1LLiteral, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, symLit_eval_lit1L, mem_vertexList, true_implies, List.mem_range'_1,
      Prod.forall, mem_adjPairs_iff, beq_iff_eq]
    refine ⟨⟨fun u ↦ by simp [eval1L], fun u j ⟨hj1, hjlt⟩ ↦ by omega⟩, ?_⟩
    intro u v _ j ⟨hj1, hjlt⟩
    have hj : j = 1 := by omega
    subst hj
    right; left
    simp [eval1L]
  · rw [hasValidBCPColoring_iff]
    rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hd := hdist hadj
    have h0a := hpos 0
    have h0b := hle 0
    have h1a := hpos 1
    have h1b := hle 1
    rw [Nat.dist] at hd
    omega

/-! ### Two-Variable Greater-Than Encoding (`2G`, Section 4.4.1) -/

/-- Variable type for `2G`: `2 * k * |V|` Boolean variables (`Sum.inl (u, j)` encodes
`x_{u, j+1} ↔ c(u) = j + 1`, `Sum.inr (u, j)` encodes `y_{u, j+1} ↔ c(u) ≥ j + 1`). -/
abbrev Var2G (V : Type*) (k : ℕ) : Type _ := (V × Fin k) ⊕ (V × Fin k)

/-- Boundary-aware evaluation of `x_{u, j}` in `2G`. -/
@[expose] def eval2GX {V : Type*} (k : ℕ) (σ : Var2G V k → Bool) (u : V) (j : ℤ) : Bool :=
  if h : 1 ≤ j ∧ j ≤ k then σ (Sum.inl (u, ⟨(j - 1).toNat, by omega⟩)) else false

/-- Boundary-aware evaluation of `y_{u, j}` in `2G` (`y_{u, j} = true` for `j < 1`,
`false` for `j > k`; for `1 ≤ j ≤ k` it reads the explicit `y_{u, j}` variable). -/
@[expose] def eval2GY {V : Type*} (k : ℕ) (σ : Var2G V k → Bool) (u : V) (j : ℤ) : Bool :=
  if hgt : j > k then false
  else if hlt : j < 1 then true
  else σ (Sum.inr (u, ⟨(j - 1).toNat, by omega⟩))

/-- Symbolic literal for `x_{u, j}` in `2G`. -/
@[expose] def lit2GX {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (Var2G V k) :=
  if h : 1 ≤ j ∧ j ≤ k then Sum.inr (Sum.inl (u, ⟨(j - 1).toNat, by omega⟩), pol)
  else Sum.inl (!pol)

/-- Symbolic literal for `y_{u, j}` in `2G`. -/
@[expose] def lit2GY {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (Var2G V k) :=
  if hgt : j > k then Sum.inl (!pol)
  else if hlt : j < 1 then Sum.inl pol
  else Sum.inr (Sum.inr (u, ⟨(j - 1).toNat, by omega⟩), pol)

/-- Evaluating `lit2GX` matches `eval2GX`. -/
theorem symLit_eval_lit2GX {V : Type*} (k : ℕ) (σ : Var2G V k → Bool) (u : V) (j : ℤ) (pol : Bool) :
    SymLit.eval σ (lit2GX k u j pol) = (eval2GX k σ u j == pol) := by
  unfold lit2GX eval2GX
  split_ifs <;> cases pol <;> rfl

/-- Evaluating `lit2GY` matches `eval2GY`. -/
theorem symLit_eval_lit2GY {V : Type*} (k : ℕ) (σ : Var2G V k → Bool) (u : V) (j : ℤ) (pol : Bool) :
    SymLit.eval σ (lit2GY k u j pol) = (eval2GY k σ u j == pol) := by
  unfold lit2GY eval2GY
  split_ifs <;> cases pol <;> rfl

/-- Boundary value of `eval2GY` above `k`. -/
theorem eval2GY_of_gt {V : Type*} {k : ℕ} (σ : Var2G V k → Bool) (u : V) {j : ℤ} (h : j > k) :
    eval2GY k σ u j = false := by
  unfold eval2GY; simp [h]

/-- Boundary value of `eval2GY` below `1` when `j ≤ k`. -/
theorem eval2GY_of_lt_one {V : Type*} {k : ℕ} (σ : Var2G V k → Bool) (u : V) {j : ℤ}
    (h : j < 1) (hk : ¬j > k) : eval2GY k σ u j = true := by
  unfold eval2GY; simp [hk, h]

/-- Evaluation of `eval2GY` on the canonical `2G` assignment induced by a coloring `c`. -/
theorem eval2GY_of_coloring {V : Type*} {k : ℕ} {c : V → ℕ}
    (hpos : ∀ u, 1 ≤ c u) (hle : ∀ u, c u ≤ k) (u : V) (j : ℤ) :
    eval2GY k (Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1))
      (fun p ↦ decide (p.2.val + 1 ≤ c p.1))) u j = true ↔ j ≤ c u := by
  unfold eval2GY; have := hpos u; have := hle u
  split_ifs
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · simp only [Sum.elim_inr, decide_eq_true_eq]; omega

/-- Evaluation of `eval2GX` on the canonical `2G` assignment induced by a coloring `c`. -/
theorem eval2GX_of_coloring {V : Type*} {k : ℕ} (c : V → ℕ) (u : V) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    eval2GX k (Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1))
      (fun p ↦ decide (p.2.val + 1 ≤ c p.1))) u j = true ↔ c u = j := by
  unfold eval2GX
  have hr : (1 : ℤ) ≤ j ∧ (j : ℤ) ≤ k := ⟨by omega, by omega⟩
  simp only [hr, and_self, ↓reduceDIte, Sum.elim_inl, decide_eq_true_eq]; omega

/-- The `2G` SAT encoding for `(G, d, k)` (Section 4.4.1, `main.tex:371-391`), retaining the base
range constraint `y_{u, 1} = true` inherited from Section 4.3.1. -/
noncomputable def encode2G {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (Var2G V k) :=
  let base := (vertexList V).flatMap fun u ↦ mkClause [lit2GY k u 1 true]
  let chan := (vertexList V).flatMap fun u ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [lit2GX k u (j : ℤ) false, lit2GY k u (j : ℤ) true] ++
      mkClause [lit2GX k u (j : ℤ) false, lit2GY k u ((j : ℤ) + 1) false] ++
      mkClause [lit2GY k u (j : ℤ) false, lit2GY k u ((j : ℤ) + 1) true, lit2GX k u (j : ℤ) true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 2 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [lit2GY k u (j : ℤ) false, lit2GY k u ((j : ℤ) - 1) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        lit2GX k p.1 (j : ℤ) false,
        lit2GY k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ) + 1) false,
        lit2GY k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ)) true]
  base ++ chan ++ ord ++ dist

/-- Boolean equivalence for the 3-clause channeling pattern `a ↔ (b ∧ ¬c)`. -/
theorem chan_clauses_iff (a b c : Bool) :
    ((a = false ∨ b = true) ∧ (a = false ∨ c = false) ∧
      (b = false ∨ c = true ∨ a = true)) ↔
      (a = true ↔ b = true ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Boolean equivalence for a 2-literal implication clause `¬a ∨ b`. -/
theorem imp_clause_iff (a b : Bool) : (a = false ∨ b = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Boolean equivalence for a 3-literal implication clause `¬a ∨ ¬b ∨ c`. -/
theorem imp2_clause_iff (a b c : Bool) :
    (a = false ∨ b = false ∨ c = true) ↔ (a = true → b = false ∨ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Boolean equivalence for a 3-literal implication clause `¬a ∨ b ∨ ¬c`. -/
theorem imp2'_clause_iff (a b c : Bool) :
    (a = false ∨ b = true ∨ c = false) ↔ (a = true → b = true ∨ c = false) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Semantic characterization of a satisfying assignment for `encode2G`. -/
theorem eval_encode2G_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} (σ : Var2G V k → Bool) :
    (encode2G G d k).eval σ = true ↔
      (∀ u : V, eval2GY k σ u 1 = true) ∧
      (∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        (eval2GX k σ u j = true ↔
          eval2GY k σ u j = true ∧ eval2GY k σ u ((j : ℤ) + 1) = false)) ∧
      (∀ u : V, ∀ j : ℕ, 2 ≤ j → j ≤ k →
        eval2GY k σ u j = true → eval2GY k σ u ((j : ℤ) - 1) = true) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        eval2GX k σ u j = true →
        eval2GY k σ v ((j : ℤ) - (d s(u, v) : ℤ) + 1) = false ∨
        eval2GY k σ v ((j : ℤ) + (d s(u, v) : ℤ)) = true) := by
  simp only [encode2G, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, symLit_eval_lit2GX, symLit_eval_lit2GY, mem_vertexList, true_implies,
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

/-- Correctness of the `2G` encoding (Theorem A.1, `thm:correctness`). -/
theorem encode2G_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} :
    (encode2G G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_encode2G_iff] at hσ
    obtain ⟨hbase, hchan, hord, hdist⟩ := hσ
    by_cases hk : k = 0
    · subst hk
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have := hbase u
        simp [eval2GY] at this⟩
      exact ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hk1 : 1 ≤ k := by omega
      have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, eval2GY k σ u j = true ↔ j ≤ c := by
        intro u
        refine exists_color_of_dec_prefix hk1 ?_ ?_ (hord u)
        · intro j hj
          by_cases hj1 : j = 1
          · rw [hj1]; exact hbase u
          · unfold eval2GY
            have hnotgt : ¬j > k := by omega
            have hlt1 : j < 1 := by omega
            simp [hnotgt, hlt1]
        · intro j hj
          unfold eval2GY
          simp [hj]
      choose c hc1 hck hiff using hcol
      refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval2GY k σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval2GY k σ u ((c u : ℤ) + 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      have hxuT : eval2GX k σ u (c u : ℤ) = true := (hchan u (c u) (hc1 u) (hck u)).2 ⟨hcuT, hcuF⟩
      rcases hdist huv (c u) (hc1 u) (hck u) hxuT with hvF | hvT
      · have hnot : ¬((c u : ℤ) - (d s(u, v) : ℤ) + 1 ≤ c v) := by
          intro hle
          have := (hiff v _).2 hle
          simp [hvF] at this
        rw [Nat.dist]
        omega
      · have hle : (c u : ℤ) + (d s(u, v) : ℤ) ≤ c v := (hiff v _).1 hvT
        rw [Nat.dist]
        omega
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2G V k → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (p.2.val + 1 ≤ c p.1))
    refine ⟨σ, (eval_encode2G_iff σ).2 ?_⟩
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2GY k σ u j = true ↔ j ≤ c u :=
      eval2GY_of_coloring hpos hle
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k → (eval2GX k σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjk ↦ eval2GX_of_coloring c u hj1 hjk
    refine ⟨fun u ↦ (hevalY u 1).2 (by have := hpos u; omega),
      fun u j hj1 hjk ↦ ?_,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjk hxu ↦ ?_⟩
    · simp only [hevalX u j hj1 hjk, hevalY u j, Bool.eq_false_iff, ne_eq,
        hevalY u ((j : ℤ) + 1)]
      omega
    · have hcu : c u = j := (hevalX u j hj1 hjk).1 hxu
      have hd := hdist huv
      rw [hcu, Nat.dist] at hd
      rcases le_total j (c v) with hle' | hge'
      · right; exact (hevalY v _).2 (by omega)
      · left; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega

/-! ### Two-Variable Less-Than Encoding (`2L`, Section 4.4.2) -/

/-- Variable type for `2L`: `2 * k * |V|` Boolean variables (`Sum.inl (u, j)` encodes
`x_{u, j+1} ↔ c(u) = j + 1`, `Sum.inr (u, j)` encodes `y_{u, j+1} ↔ c(u) ≤ j + 1`). -/
abbrev Var2L (V : Type*) (k : ℕ) : Type _ := (V × Fin k) ⊕ (V × Fin k)

/-- Boundary-aware evaluation of `x_{u, j}` in `2L`. -/
@[expose] def eval2LX {V : Type*} (k : ℕ) (σ : Var2L V k → Bool) (u : V) (j : ℤ) : Bool :=
  if h : 1 ≤ j ∧ j ≤ k then σ (Sum.inl (u, ⟨(j - 1).toNat, by omega⟩)) else false

/-- Boundary-aware evaluation of `y_{u, j}` in `2L` (`y_{u, j} = false` for `j ≤ 0`,
`true` for `j > k`; for `1 ≤ j ≤ k` it reads the explicit `y_{u, j}` variable). -/
@[expose] def eval2LY {V : Type*} (k : ℕ) (σ : Var2L V k → Bool) (u : V) (j : ℤ) : Bool :=
  if hle : j ≤ 0 then false
  else if hgt : j > k then true
  else σ (Sum.inr (u, ⟨(j - 1).toNat, by omega⟩))

/-- Symbolic literal for `x_{u, j}` in `2L`. -/
@[expose] def lit2LX {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (Var2L V k) :=
  if h : 1 ≤ j ∧ j ≤ k then Sum.inr (Sum.inl (u, ⟨(j - 1).toNat, by omega⟩), pol)
  else Sum.inl (!pol)

/-- Symbolic literal for `y_{u, j}` in `2L`. -/
@[expose] def lit2LY {V : Type*} (k : ℕ) (u : V) (j : ℤ) (pol : Bool) : SymLit (Var2L V k) :=
  if hle : j ≤ 0 then Sum.inl (!pol)
  else if hgt : j > k then Sum.inl pol
  else Sum.inr (Sum.inr (u, ⟨(j - 1).toNat, by omega⟩), pol)

/-- Evaluating `lit2LX` matches `eval2LX`. -/
theorem symLit_eval_lit2LX {V : Type*} (k : ℕ) (σ : Var2L V k → Bool) (u : V) (j : ℤ) (pol : Bool) :
    SymLit.eval σ (lit2LX k u j pol) = (eval2LX k σ u j == pol) := by
  unfold lit2LX eval2LX
  split_ifs <;> cases pol <;> rfl

/-- Evaluating `lit2LY` matches `eval2LY`. -/
theorem symLit_eval_lit2LY {V : Type*} (k : ℕ) (σ : Var2L V k → Bool) (u : V) (j : ℤ) (pol : Bool) :
    SymLit.eval σ (lit2LY k u j pol) = (eval2LY k σ u j == pol) := by
  unfold lit2LY eval2LY
  split_ifs <;> cases pol <;> rfl

/-- Boundary value of `eval2LY` at or below `0`. -/
theorem eval2LY_of_le_zero {V : Type*} {k : ℕ} (σ : Var2L V k → Bool) (u : V) {j : ℤ} (h : j ≤ 0) :
    eval2LY k σ u j = false := by
  unfold eval2LY; simp [h]

/-- Boundary value of `eval2LY` above `k` when `j > 0`. -/
theorem eval2LY_of_gt {V : Type*} {k : ℕ} (σ : Var2L V k → Bool) (u : V) {j : ℤ}
    (h0 : ¬j ≤ 0) (hk : j > k) : eval2LY k σ u j = true := by
  unfold eval2LY; simp [h0, hk]

/-- Evaluation of `eval2LY` on the canonical `2L` assignment induced by a coloring `c`. -/
theorem eval2LY_of_coloring {V : Type*} {k : ℕ} {c : V → ℕ}
    (hpos : ∀ u, 1 ≤ c u) (hle : ∀ u, c u ≤ k) (u : V) (j : ℤ) :
    eval2LY k (Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1))
      (fun p ↦ decide (c p.1 ≤ p.2.val + 1))) u j = true ↔ (c u : ℤ) ≤ j := by
  unfold eval2LY; have := hpos u; have := hle u
  split_ifs
  · exact ⟨False.elim, fun h ↦ by omega⟩
  · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  · simp only [Sum.elim_inr, decide_eq_true_eq]; omega

/-- Evaluation of `eval2LX` on the canonical `2L` assignment induced by a coloring `c`. -/
theorem eval2LX_of_coloring {V : Type*} {k : ℕ} (c : V → ℕ) (u : V) {j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    eval2LX k (Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1))
      (fun p ↦ decide (c p.1 ≤ p.2.val + 1))) u j = true ↔ c u = j := by
  unfold eval2LX
  have hr : (1 : ℤ) ≤ j ∧ (j : ℤ) ≤ k := ⟨by omega, by omega⟩
  simp only [hr, and_self, ↓reduceDIte, Sum.elim_inl, decide_eq_true_eq]; omega

/-- The `2L` SAT encoding for `(G, d, k)` (Section 4.4.2, `main.tex:393-412`), retaining the base
range constraint `y_{u, k} = true` inherited from Section 4.3.2. -/
noncomputable def encode2L {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (k : ℕ) : CNF (Var2L V k) :=
  let base := (vertexList V).flatMap fun u ↦ mkClause [lit2LY k u k true]
  let chan := (vertexList V).flatMap fun u ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [lit2LX k u (j : ℤ) false, lit2LY k u (j : ℤ) true] ++
      mkClause [lit2LX k u (j : ℤ) false, lit2LY k u ((j : ℤ) - 1) false] ++
      mkClause [lit2LY k u (j : ℤ) false, lit2LY k u ((j : ℤ) - 1) true, lit2LX k u (j : ℤ) true]
  let ord := (vertexList V).flatMap fun u ↦
    (List.range' 1 (k - 1)).flatMap fun (j : ℕ) ↦
      mkClause [lit2LY k u (j : ℤ) false, lit2LY k u ((j : ℤ) + 1) true]
  let dist := (adjPairs G).flatMap fun p ↦
    (List.range' 1 k).flatMap fun (j : ℕ) ↦
      mkClause [
        lit2LX k p.1 (j : ℤ) false,
        lit2LY k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) true,
        lit2LY k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) false]
  base ++ chan ++ ord ++ dist

/-- Semantic characterization of a satisfying assignment for `encode2L`. -/
theorem eval_encode2L_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} (σ : Var2L V k → Bool) :
    (encode2L G d k).eval σ = true ↔
      (∀ u : V, eval2LY k σ u k = true) ∧
      (∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        (eval2LX k σ u j = true ↔
          eval2LY k σ u j = true ∧ eval2LY k σ u ((j : ℤ) - 1) = false)) ∧
      (∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
        eval2LY k σ u j = true → eval2LY k σ u ((j : ℤ) + 1) = true) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ∀ j : ℕ, 1 ≤ j → j ≤ k →
        eval2LX k σ u j = true →
        eval2LY k σ v ((j : ℤ) - (d s(u, v) : ℤ)) = true ∨
        eval2LY k σ v ((j : ℤ) + (d s(u, v) : ℤ) - 1) = false) := by
  simp only [encode2L, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    eval_mkClause_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, symLit_eval_lit2LX, symLit_eval_lit2LY, mem_vertexList, true_implies,
    List.mem_range'_1, Prod.forall, mem_adjPairs_iff, beq_iff_eq, and_assoc]
  simp only [chan_clauses_iff, imp2'_clause_iff]
  simp only [imp_clause_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · exact forall_congr' fun _ ↦ ⟨fun h j h1 hk ↦ h j ⟨h1, by omega⟩,
      fun h j ⟨h1, hk⟩ ↦ h j h1 (by omega)⟩
  · exact forall_congr' fun _ ↦ ⟨fun h j h1 hk ↦ h j ⟨h1, by omega⟩,
      fun h j ⟨h1, hk⟩ ↦ h j h1 (by omega)⟩
  · exact ⟨fun h _ _ huv j h1 hk ↦ h _ _ huv j ⟨h1, by omega⟩,
      fun h _ _ huv j ⟨h1, hk⟩ ↦ h huv j h1 (by omega)⟩

/-- Correctness of the `2L` encoding (Theorem A.1, `thm:correctness`). -/
theorem encode2L_satisfiable_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {k : ℕ} :
    (encode2L G d k).Satisfiable ↔ HasValidBCPColoring G d k := by
  rw [hasValidBCPColoring_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [eval_encode2L_iff] at hσ
    obtain ⟨hbase, hchan, hord, hdist⟩ := hσ
    by_cases hk : k = 0
    · subst hk
      have hempty : IsEmpty V := ⟨fun u ↦ by
        have := hbase u
        simp [eval2LY] at this⟩
      exact ⟨fun u ↦ (hempty.false u).elim,
        isValidBCPColoring_iff.2
          ⟨fun u ↦ (hempty.false u).elim, fun u _ _ ↦ (hempty.false u).elim⟩,
        fun u ↦ (hempty.false u).elim⟩
    · have hk1 : 1 ≤ k := by omega
      have hcol : ∀ u : V, ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ ∀ j : ℤ, eval2LY k σ u j = true ↔ c ≤ j := by
        intro u
        refine exists_color_of_inc_suffix hk1 ?_ ?_ (hord u)
        · intro j hj
          unfold eval2LY
          simp [hj]
        · intro j hj
          by_cases hjk : j = k
          · rw [hjk]; exact hbase u
          · unfold eval2LY
            have hnotle : ¬j ≤ 0 := by omega
            have hgt : j > k := by omega
            simp [hnotle, hgt]
      choose c hc1 hck hiff using hcol
      refine ⟨c, isValidBCPColoring_iff.2 ⟨hc1, fun u v huv ↦ ?_⟩, hck⟩
      have hcuT : eval2LY k σ u (c u : ℤ) = true := (hiff u (c u)).2 le_rfl
      have hcuF : eval2LY k σ u ((c u : ℤ) - 1) = false :=
        Bool.eq_false_iff.2 fun h ↦ by have := (hiff u _).1 h; omega
      have hxuT : eval2LX k σ u (c u : ℤ) = true := (hchan u (c u) (hc1 u) (hck u)).2 ⟨hcuT, hcuF⟩
      rcases hdist huv (c u) (hc1 u) (hck u) hxuT with hvT | hvF
      · have hle : (c v : ℤ) ≤ (c u : ℤ) - (d s(u, v) : ℤ) := (hiff v _).1 hvT
        rw [Nat.dist]
        omega
      · have hnot : ¬((c v : ℤ) ≤ (c u : ℤ) + (d s(u, v) : ℤ) - 1) := by
          intro hle
          have := (hiff v _).2 hle
          simp [hvF] at this
        rw [Nat.dist]
        omega
  · rintro ⟨c, hvalid, hle⟩
    obtain ⟨hpos, hdist⟩ := isValidBCPColoring_iff.1 hvalid
    let σ : Var2L V k → Bool :=
      Sum.elim (fun p ↦ decide (c p.1 = p.2.val + 1)) (fun p ↦ decide (c p.1 ≤ p.2.val + 1))
    refine ⟨σ, (eval_encode2L_iff σ).2 ?_⟩
    have hevalY : ∀ u : V, ∀ j : ℤ, eval2LY k σ u j = true ↔ (c u : ℤ) ≤ j :=
      eval2LY_of_coloring hpos hle
    have hevalX : ∀ u : V, ∀ j : ℕ, 1 ≤ j → j ≤ k → (eval2LX k σ u j = true ↔ c u = j) :=
      fun u _ hj1 hjk ↦ eval2LX_of_coloring c u hj1 hjk
    refine ⟨fun u ↦ (hevalY u k).2 (by have := hle u; omega),
      fun u j hj1 hjk ↦ ?_,
      fun u j _ _ hj ↦ (hevalY u _).2 (by have := (hevalY u j).1 hj; omega),
      fun u v huv j hj1 hjk hxu ↦ ?_⟩
    · simp only [hevalX u j hj1 hjk, hevalY u j, Bool.eq_false_iff, ne_eq,
        hevalY u ((j : ℤ) - 1)]
      omega
    · have hcu : c u = j := (hevalX u j hj1 hjk).1 hxu
      have hd := hdist huv
      rw [hcu, Nat.dist] at hd
      rcases le_total (c v) j with hle' | hge'
      · left; exact (hevalY v _).2 (by omega)
      · right; exact Bool.eq_false_iff.2 fun h ↦ by have := (hevalY v _).1 h; omega

/-- **Theorem A.1 (`thm:correctness`, `main.tex:1101-1103`)**: For any finite graph `G = (V, E)`
with edge weights `d` and span bound `k`, each of the four order-based SAT encodings (`1G`, `1L`,
`2G`, `2L`) is satisfiable if and only if there exists a valid BCP coloring with span at most `k`.
(Uses the repaired sign in `1L`'s distance clause and the inherited base range in `2G`/`2L`.) -/
theorem correctness_of_order_based_encodings {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ) (k : ℕ) :
    ((encode1G G d k).Satisfiable ↔ HasValidBCPColoring G d k) ∧
    ((encode1L G d k).Satisfiable ↔ HasValidBCPColoring G d k) ∧
    ((encode2G G d k).Satisfiable ↔ HasValidBCPColoring G d k) ∧
    ((encode2L G d k).Satisfiable ↔ HasValidBCPColoring G d k) :=
  ⟨encode1G_satisfiable_iff, encode1L_satisfiable_iff,
   encode2G_satisfiable_iff, encode2L_satisfiable_iff⟩

/-! ### Clause-Count Bounds for Order-Based Encodings (Table 3, `main.tex:428-431`) -/

/-- Length upper bound for `flatMap` under a uniform per-element length bound. -/
theorem length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hf a List.mem_cons_self
    have ht := ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
    omega

/-- Length of `flatMap` expressed as the sum of component lengths. -/
theorem length_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a ↦ (f a).length).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

/-- Clause bound for a single-`mkClause` per `(a, j)` loop over `List.range' s n`. -/
theorem length_flatMap_range'_mkClause_le {α Var : Type*} (l : List α) (s n : ℕ)
    (f : α → ℕ → List (SymLit Var)) :
    (l.flatMap fun a ↦ (List.range' s n).flatMap fun (j : ℕ) ↦ mkClause (f a j)).length ≤
      l.length * n := by
  refine length_flatMap_le_mul l _ n fun a _ ↦ ?_
  calc _ ≤ (List.range' s n).length * 1 :=
        length_flatMap_le_mul _ _ 1 fun _ _ ↦ length_mkClause_le_one _
    _ = n := by simp

/-- Clause bound for a single-`mkClause` loop over `vertexList V`. -/
theorem length_flatMap_vertex_mkClause_le {V Var : Type*} [Fintype V]
    (f : V → List (SymLit Var)) :
    ((vertexList V).flatMap fun u ↦ mkClause (f u)).length ≤ Fintype.card V := by
  calc _ ≤ (vertexList V).length * 1 :=
        length_flatMap_le_mul _ _ 1 fun _ _ ↦ length_mkClause_le_one _
    _ = Fintype.card V := by rw [mul_one, length_vertexList]

/-- Clause bound for a 3-clause channeling loop over `vertexList V` and `List.range' 1 k`. -/
theorem length_flatMap_chan3_le (V : Type*) {Var : Type*} [Fintype V] (k : ℕ)
    (f1 f2 f3 : V → ℕ → List (SymLit Var)) :
    ((vertexList V).flatMap fun u ↦
      (List.range' 1 k).flatMap fun (j : ℕ) ↦
        mkClause (f1 u j) ++ mkClause (f2 u j) ++ mkClause (f3 u j)).length ≤
      Fintype.card V * (k * 3) := by
  calc _ ≤ (vertexList V).length * (k * 3) := by
        refine length_flatMap_le_mul _ _ (k * 3) fun u _ ↦ ?_
        calc _ ≤ (List.range' 1 k).length * 3 := by
              refine length_flatMap_le_mul _ _ 3 fun j _ ↦ ?_
              simp only [List.length_append]
              have := length_mkClause_le_one (f1 u j)
              have := length_mkClause_le_one (f2 u j)
              have := length_mkClause_le_one (f3 u j)
              omega
          _ = k * 3 := by simp
    _ = Fintype.card V * (k * 3) := by rw [length_vertexList]

/-- Arithmetic combination helper for 1-variable order encodings (`2 * k * (n + m)`). -/
theorem order1_clause_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k b o d : ℕ} (hk : 1 ≤ k) (hb : b ≤ Fintype.card V)
    (ho : o ≤ Fintype.card V * (k - 1)) (hd : d ≤ 2 * G.edgeFinset.card * k) :
    b + o + d ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) := by
  have h1 : Fintype.card V + Fintype.card V * (k - 1) = Fintype.card V * k := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have h2 : 2 * k * (Fintype.card V + G.edgeFinset.card) =
      2 * (Fintype.card V * k) + 2 * G.edgeFinset.card * k := by ring
  omega

/-- Arithmetic combination helper for 2-variable hybrid order encodings (`4 * k * (n + m)`). -/
theorem order2_clause_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k b c o d : ℕ} (hk : 1 ≤ k) (hb : b ≤ Fintype.card V)
    (hc : c ≤ Fintype.card V * (k * 3)) (ho : o ≤ Fintype.card V * (k - 1))
    (hd : d ≤ 2 * G.edgeFinset.card * k) :
    b + c + o + d ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) := by
  have h1 : Fintype.card V + Fintype.card V * (k - 1) = Fintype.card V * k := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.mul_succ]; omega
  have h2 : Fintype.card V * (k * 3) + Fintype.card V * k = 4 * k * Fintype.card V := by ring
  have h3 : 4 * k * (Fintype.card V + G.edgeFinset.card) =
      4 * k * Fintype.card V + 2 * (2 * G.edgeFinset.card * k) := by ring
  omega

/-- Clause bound for `1G`: at most `2 * k * (n + m)` clauses for `k ≥ 1`, independent of `d`. -/
theorem length_encode1G_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (encode1G G d k).length ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) := by
  unfold encode1G
  simp only [List.length_append]
  have hbase := length_flatMap_vertex_mkClause_le fun u : V ↦ [lit1G k u 1 true]
  have hord := length_flatMap_range'_mkClause_le (vertexList V) 2 (k - 1) fun u j ↦
    [lit1G k u (j : ℤ) false, lit1G k u ((j : ℤ) - 1) true]
  have hdist := length_flatMap_range'_mkClause_le (adjPairs G) 1 k fun p j ↦
    [lit1G k p.1 (j : ℤ) false, lit1G k p.1 ((j : ℤ) + 1) true,
      lit1G k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ) + 1) false,
      lit1G k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ)) true]
  rw [length_vertexList] at hord
  rw [length_adjPairs] at hdist
  exact order1_clause_bound G hk hbase hord hdist

/-- Clause bound for `1L`: at most `2 * k * (n + m)` clauses for `k ≥ 1`, independent of `d`. -/
theorem length_encode1L_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (encode1L G d k).length ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) := by
  unfold encode1L
  simp only [List.length_append]
  have hbase := length_flatMap_vertex_mkClause_le fun u : V ↦ [lit1L k u k true]
  have hord := length_flatMap_range'_mkClause_le (vertexList V) 1 (k - 1) fun u j ↦
    [lit1L k u (j : ℤ) false, lit1L k u ((j : ℤ) + 1) true]
  have hdist := length_flatMap_range'_mkClause_le (adjPairs G) 1 k fun p j ↦
    [lit1L k p.1 (j : ℤ) false, lit1L k p.1 ((j : ℤ) - 1) true,
      lit1L k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) true,
      lit1L k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) false]
  rw [length_vertexList] at hord
  rw [length_adjPairs] at hdist
  exact order1_clause_bound G hk hbase hord hdist

/-- Clause bound for `2G`: at most `4 * k * (n + m)` clauses for `k ≥ 1`, independent of `d`. -/
theorem length_encode2G_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (encode2G G d k).length ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) := by
  unfold encode2G
  simp only [List.length_append]
  have hbase := length_flatMap_vertex_mkClause_le fun u : V ↦ [lit2GY k u 1 true]
  have hchan := length_flatMap_chan3_le V k
    (fun u j ↦ [lit2GX k u (j : ℤ) false, lit2GY k u (j : ℤ) true])
    (fun u j ↦ [lit2GX k u (j : ℤ) false, lit2GY k u ((j : ℤ) + 1) false])
    (fun u j ↦ [lit2GY k u (j : ℤ) false, lit2GY k u ((j : ℤ) + 1) true, lit2GX k u (j : ℤ) true])
  have hord := length_flatMap_range'_mkClause_le (vertexList V) 2 (k - 1) fun u j ↦
    [lit2GY k u (j : ℤ) false, lit2GY k u ((j : ℤ) - 1) true]
  have hdist := length_flatMap_range'_mkClause_le (adjPairs G) 1 k fun p j ↦
    [lit2GX k p.1 (j : ℤ) false,
      lit2GY k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ) + 1) false,
      lit2GY k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ)) true]
  rw [length_vertexList] at hord
  rw [length_adjPairs] at hdist
  exact order2_clause_bound G hk hbase hchan hord hdist

/-- Clause bound for `2L`: at most `4 * k * (n + m)` clauses for `k ≥ 1`, independent of `d`. -/
theorem length_encode2L_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (encode2L G d k).length ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) := by
  unfold encode2L
  simp only [List.length_append]
  have hbase := length_flatMap_vertex_mkClause_le fun u : V ↦ [lit2LY k u k true]
  have hchan := length_flatMap_chan3_le V k
    (fun u j ↦ [lit2LX k u (j : ℤ) false, lit2LY k u (j : ℤ) true])
    (fun u j ↦ [lit2LX k u (j : ℤ) false, lit2LY k u ((j : ℤ) - 1) false])
    (fun u j ↦ [lit2LY k u (j : ℤ) false, lit2LY k u ((j : ℤ) - 1) true, lit2LX k u (j : ℤ) true])
  have hord := length_flatMap_range'_mkClause_le (vertexList V) 1 (k - 1) fun u j ↦
    [lit2LY k u (j : ℤ) false, lit2LY k u ((j : ℤ) + 1) true]
  have hdist := length_flatMap_range'_mkClause_le (adjPairs G) 1 k fun p j ↦
    [lit2LX k p.1 (j : ℤ) false,
      lit2LY k p.2 ((j : ℤ) - (d s(p.1, p.2) : ℤ)) true,
      lit2LY k p.2 ((j : ℤ) + (d s(p.1, p.2) : ℤ) - 1) false]
  rw [length_vertexList] at hord
  rw [length_adjPairs] at hdist
  exact order2_clause_bound G hk hbase hchan hord hdist

end Papers.arxiv_2602_08423
