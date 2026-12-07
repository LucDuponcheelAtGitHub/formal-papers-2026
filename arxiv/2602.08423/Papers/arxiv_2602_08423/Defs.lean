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
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs

/-!
# Bandwidth Coloring Problem: Core Definitions and Reductions

This module formalizes Section 2 (`sec:problem`) and Section 4.2 (`alg:dsatur` trivial upper bound)
of Nguyen, Kieu, and To, *SAT Encodings for Bandwidth Coloring: A Systematic Design Study*
(`arXiv:2602.08423`).

## Main definitions

* `Papers.arxiv_2602_08423.IsValidGCPColoring`, `HasValidGCPColoring`: 1-indexed Graph Coloring
  Problem (Definition 2.1).
* `Papers.arxiv_2602_08423.IsValidBCPColoring`, `HasValidBCPColoring`, `coloringSpan`,
  `IsOptimalBCPColoring`, `optimalSpan`: Bandwidth Coloring Problem (Definition 2.2,
  `eq:bcp-constraint`).
* `Papers.arxiv_2602_08423.IsValidBMCPColoring`, `HasValidBMCPColoring`, `bmcpToBCPGraph`,
  `bmcpToBCPWeight`: Bandwidth MultiColoring Problem and its vertex-to-clique reduction to BCP.
* `Papers.arxiv_2602_08423.IsValidASSILP`: the assignment-based ILP formulation (`ASS-I-B`).
* `Papers.arxiv_2602_08423.SymLit`, `mkClause`: boundary-simplifying CNF clause builder over
  `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2602_08423.fig1Graph`, `fig1Weight`, `fig1Coloring`: the 4-vertex benchmark
  example from Figure 1 (`fig:bcp-example`).

## Main results

* `hasValidGCPColoring_iff_colorable`, `optimalSpan_one_eq_chromaticNumber`: exact equivalence
  between unit-weight BCP and Mathlib's `SimpleGraph.Colorable` / `SimpleGraph.chromaticNumber`.
* `hasValidBMCPColoring_iff_hasValidBCPColoring`: correctness of the BMCP-to-BCP reduction.
* `hasValidBCPColoring_iff_exists_assILP`: equivalence with the `ASS-I-B` integer linear model.
* `hasValidBCPColoring_trivial_bound`: the trivial upper bound `|V| * max_{e ∈ E} d(e)`.
* `eval_mkClause_iff`: semantic characterization of boundary-simplified clauses.
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

/-! ### Graph Coloring Problem (Definition 2.1) -/

/-- A 1-indexed valid graph coloring `c : V → ℕ` assigns positive integer colors to vertices so
that adjacent vertices receive distinct colors (Definition 2.1). -/
def IsValidGCPColoring {V : Type*} (G : SimpleGraph V) (c : V → ℕ) : Prop :=
  (∀ v, 1 ≤ c v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Existence of a valid 1-indexed graph coloring using colors in `{1, …, k}` (Definition 2.1). -/
def HasValidGCPColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, IsValidGCPColoring G c ∧ ∀ v, c v ≤ k

/-- A valid 1-indexed `k`-coloring exists if and only if `G` is `k`-colorable in Mathlib. -/
theorem hasValidGCPColoring_iff_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasValidGCPColoring G k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c, ⟨hpos, hvalid⟩, hle⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ ⟨c v - 1, by have := hpos v; have := hle v; omega⟩) ?_⟩
    intro u v huv hEq
    apply hvalid huv
    have hval : c u - 1 = c v - 1 := congrArg Fin.val hEq
    have hu := hpos u
    have hv := hpos v
    omega
  · rintro ⟨C⟩
    refine ⟨fun v ↦ (C v).val + 1, ⟨fun _ ↦ by dsimp only; omega, ?_⟩,
      fun v ↦ by dsimp only; omega⟩
    intro u v huv hEq
    dsimp only at hEq
    apply C.valid huv
    exact Fin.ext (by omega)

/-! ### Bandwidth Coloring Problem (Definition 2.2) -/

/-- A valid bandwidth coloring assigns positive integer colors `c : V → ℕ` satisfying
`|c(u) - c(v)| ≥ d({u, v})` for every edge `{u, v} ∈ E` (Definition 2.2, `eq:bcp-constraint`). -/
def IsValidBCPColoring {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (c : V → ℕ) : Prop :=
  (∀ v, 1 ≤ c v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → d s(u, v) ≤ Nat.dist (c u) (c v)

/-- Unfolding characterization of `IsValidBCPColoring`. -/
theorem isValidBCPColoring_iff {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {c : V → ℕ} :
    IsValidBCPColoring G d c ↔
      (∀ v, 1 ≤ c v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → d s(u, v) ≤ Nat.dist (c u) (c v) :=
  Iff.rfl

/-- Characterization of `IsValidBCPColoring` using integer absolute value `|c(u) - c(v)|`. -/
theorem isValidBCPColoring_iff_abs_sub {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {c : V → ℕ} :
    IsValidBCPColoring G d c ↔
      (∀ v, 1 ≤ c v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → (d s(u, v) : ℤ) ≤ |(c u : ℤ) - (c v : ℤ)| := by
  refine and_congr_right fun _ ↦ forall₃_congr fun u v _ ↦ ?_
  have hdist : (Nat.dist (c u) (c v) : ℤ) = |(c u : ℤ) - (c v : ℤ)| := by
    rcases le_total (c u) (c v) with h | h
    · rw [Nat.dist_eq_sub_of_le h, abs_of_nonpos (by omega)]
      omega
    · rw [Nat.dist_eq_sub_of_le_right h, abs_of_nonneg (by omega)]
      omega
  omega

/-- Existence of a valid BCP coloring with span at most `k` (all colors in `{1, …, k}`). -/
def HasValidBCPColoring {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, IsValidBCPColoring G d c ∧ ∀ v, c v ≤ k

/-- Characterization of `HasValidBCPColoring`. -/
theorem hasValidBCPColoring_iff {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {k : ℕ} :
    HasValidBCPColoring G d k ↔ ∃ c : V → ℕ, IsValidBCPColoring G d c ∧ ∀ v, c v ≤ k :=
  Iff.rfl

/-- Monotonicity of `HasValidBCPColoring` in the span bound `k`. -/
@[gcongr]
theorem HasValidBCPColoring.mono {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasValidBCPColoring G d k₁) :
    HasValidBCPColoring G d k₂ := by
  obtain ⟨c, hvalid, hle⟩ := h
  exact ⟨c, hvalid, fun v ↦ (hle v).trans hk⟩

/-- The span `max_{v ∈ V} c(v)` of a coloring on a finite vertex set (and `0` if `V` is empty). -/
def coloringSpan {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  Finset.univ.sup c

/-- `coloringSpan c ≤ k` holds iff every vertex has color at most `k`. -/
theorem coloringSpan_le_iff {V : Type*} [Fintype V] {c : V → ℕ} {k : ℕ} :
    coloringSpan c ≤ k ↔ ∀ v, c v ≤ k := by
  simp [coloringSpan]

/-- Every vertex color is bounded above by the coloring span. -/
theorem le_coloringSpan {V : Type*} [Fintype V] (c : V → ℕ) (v : V) :
    c v ≤ coloringSpan c :=
  Finset.le_sup (f := c) (Finset.mem_univ v)

/-- On a nonempty finite vertex set, some vertex attains the span. -/
theorem exists_eq_coloringSpan {V : Type*} [Fintype V] [Nonempty V] (c : V → ℕ) :
    ∃ v : V, c v = coloringSpan c := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty c
  exact ⟨v, hv.symm⟩

/-- An optimal BCP coloring with span `k`: valid with all colors `≤ k`, and no valid BCP coloring
achieves a strictly smaller span bound. -/
def IsOptimalBCPColoring {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ)
    (k : ℕ) (c : V → ℕ) : Prop :=
  IsValidBCPColoring G d c ∧ (∀ v, c v ≤ k) ∧ ∀ k', HasValidBCPColoring G d k' → k ≤ k'

/-- Characterization of `IsOptimalBCPColoring`. -/
theorem isOptimalBCPColoring_iff {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {k : ℕ} {c : V → ℕ} :
    IsOptimalBCPColoring G d k c ↔
      IsValidBCPColoring G d c ∧ (∀ v, c v ≤ k) ∧ ∀ k', HasValidBCPColoring G d k' → k ≤ k' :=
  Iff.rfl

/-- On a finite vertex set, any optimal BCP coloring with span `k` has `coloringSpan c = k`. -/
theorem IsOptimalBCPColoring.coloringSpan_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : Sym2 V → ℕ} {k : ℕ} {c : V → ℕ} (hopt : IsOptimalBCPColoring G d k c) :
    coloringSpan c = k := by
  apply le_antisymm
  · exact coloringSpan_le_iff.2 hopt.2.1
  · exact hopt.2.2 (coloringSpan c) ⟨c, hopt.1, le_coloringSpan c⟩

/-- On a nonempty vertex set, every optimal BCP coloring assigns color `1` to some vertex
(otherwise shifting all colors down by `1` would yield a smaller span). -/
theorem IsOptimalBCPColoring.exists_color_eq_one {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {d : Sym2 V → ℕ} {k : ℕ} {c : V → ℕ} (hopt : IsOptimalBCPColoring G d k c) :
    ∃ v : V, c v = 1 := by
  by_contra hnone
  push Not at hnone
  have hge2 : ∀ v, 2 ≤ c v := fun v ↦ by have := hopt.1.1 v; have := hnone v; omega
  have hpos : 1 ≤ k := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have := hopt.1.1 v0
    have := hopt.2.1 v0
    omega
  have hvalid' : IsValidBCPColoring G d (fun v ↦ c v - 1) := by
    refine ⟨fun v ↦ by dsimp only; have := hge2 v; omega, fun u v huv ↦ ?_⟩
    dsimp only
    have hd := hopt.1.2 huv
    have hu := hge2 u
    have hv := hge2 v
    simp only [Nat.dist] at hd ⊢
    omega
  have hle' : ∀ v, c v - 1 ≤ k - 1 := fun v ↦ by have := hopt.2.1 v; omega
  have hmin := hopt.2.2 (k - 1) ⟨fun v ↦ c v - 1, hvalid', hle'⟩
  omega

/-- On a nonempty vertex set, an optimal BCP span is at least `1`. -/
theorem IsOptimalBCPColoring.pos {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {d : Sym2 V → ℕ} {k : ℕ} {c : V → ℕ} (hopt : IsOptimalBCPColoring G d k c) :
    1 ≤ k := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  exact (hopt.1.1 v0).trans (hopt.2.1 v0)

/-- The optimal BCP span of `(G, d)` in `ℕ∞`, matching Mathlib's `SimpleGraph.chromaticNumber`. -/
noncomputable def optimalSpan {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | HasValidBCPColoring G d k}, (k : ℕ∞)

/-- `optimalSpan G d ≤ k` iff a valid BCP coloring with span at most `k` exists. -/
theorem optimalSpan_le_iff {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {k : ℕ} :
    optimalSpan G d ≤ k ↔ HasValidBCPColoring G d k := by
  constructor
  · intro h
    by_contra hnot
    have hlt : ∀ m, HasValidBCPColoring G d m → k + 1 ≤ m := by
      intro m hm
      by_contra hle
      exact hnot (hm.mono (by omega))
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ optimalSpan G d := by
      refine le_iInf fun m ↦ le_iInf fun hm ↦ ?_
      exact Nat.cast_le.2 (hlt m hm)
    have : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hge.trans h
    exact absurd (Nat.cast_le.1 this) (by omega)
  · intro h
    exact iInf₂_le k h

/-- An optimal BCP coloring witnesses `optimalSpan G d = k`. -/
theorem IsOptimalBCPColoring.optimalSpan_eq {V : Type*} {G : SimpleGraph V}
    {d : Sym2 V → ℕ} {k : ℕ} {c : V → ℕ} (hopt : IsOptimalBCPColoring G d k c) :
    optimalSpan G d = k := by
  apply le_antisymm
  · exact optimalSpan_le_iff.2 ⟨c, hopt.1, hopt.2.1⟩
  · refine le_iInf fun m ↦ le_iInf fun hm ↦ ?_
    exact Nat.cast_le.2 (hopt.2.2 m hm)

/-- Characterization of `optimalSpan G d = k` in terms of `HasValidBCPColoring`. -/
theorem optimalSpan_eq_coe_iff {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ} {k : ℕ} :
    optimalSpan G d = k ↔
      HasValidBCPColoring G d k ∧ ∀ k', HasValidBCPColoring G d k' → k ≤ k' := by
  constructor
  · intro hEq
    refine ⟨optimalSpan_le_iff.1 hEq.le, fun k' hk' ↦ ?_⟩
    have : (k : ℕ∞) ≤ (k' : ℕ∞) := hEq ▸ optimalSpan_le_iff.2 hk'
    exact Nat.cast_le.1 this
  · rintro ⟨hk, hmin⟩
    obtain ⟨c, hvalid, hle⟩ := hk
    exact IsOptimalBCPColoring.optimalSpan_eq ⟨hvalid, hle, hmin⟩

/-! ### Reduction of Unit-Weight BCP to Classical GCP (`main.tex:210`) -/

/-- When every edge has weight `1`, a valid BCP coloring is identical to a valid GCP coloring. -/
theorem isValidBCPColoring_one_iff_gcp {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → d s(u, v) = 1) {c : V → ℕ} :
    IsValidBCPColoring G d c ↔ IsValidGCPColoring G c := by
  refine and_congr_right fun _ ↦ forall₃_congr fun u v huv ↦ ?_
  rw [hd huv, Nat.dist]
  omega

/-- When all edge weights equal `1`, BCP feasibility at span `k` equals `G.Colorable k`. -/
theorem hasValidBCPColoring_one_iff_colorable {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → d s(u, v) = 1) {k : ℕ} :
    HasValidBCPColoring G d k ↔ G.Colorable k := by
  rw [← hasValidGCPColoring_iff_colorable]
  exact exists_congr fun c ↦ and_congr_left fun _ ↦ isValidBCPColoring_one_iff_gcp hd

/-- When all edge weights equal `1`, the optimal BCP span equals the chromatic number `χ(G)`. -/
theorem optimalSpan_one_eq_chromaticNumber {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → d s(u, v) = 1) :
    optimalSpan G d = G.chromaticNumber := by
  rw [optimalSpan, SimpleGraph.chromaticNumber_eq_biInf]
  refine iInf_congr fun k ↦ ?_
  have hiff : k ∈ {k : ℕ | HasValidBCPColoring G d k} ↔ k ∈ Set.ofPred G.Colorable := by
    simp only [Set.mem_ofPred_eq]
    exact hasValidBCPColoring_one_iff_colorable hd
  exact iInf_congr_Prop hiff fun _ ↦ rfl

/-! ### Trivial Upper Bound (`main.tex:308`) -/

/-- Maximum edge weight of a finite graph (with `0` when the graph is edgeless). -/
def maxEdgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) : ℕ :=
  G.edgeFinset.sup d

/-- Every edge weight is bounded by `maxEdgeWeight`. -/
theorem weight_le_maxEdgeWeight {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Sym2 V → ℕ} {u v : V} (huv : G.Adj u v) :
    d s(u, v) ≤ maxEdgeWeight G d :=
  Finset.le_sup (f := d) (SimpleGraph.mem_edgeFinset.2 huv)

/-- Assigning distinct vertices colors `1 + i * D` for `D = max 1 (maxEdgeWeight G d)` yields a
valid BCP coloring with span at most `|V| * D`. -/
theorem hasValidBCPColoring_trivial_bound_general {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ) :
    HasValidBCPColoring G d (Fintype.card V * max 1 (maxEdgeWeight G d)) := by
  let D := max 1 (maxEdgeWeight G d)
  have hD : 1 ≤ D := le_max_left _ _
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨fun v ↦ 1 + (e v).val * D, ⟨fun _ ↦ by dsimp only; omega, ?_⟩, ?_⟩
  · intro u v huv
    dsimp only
    have hne : (e u).val ≠ (e v).val := fun h ↦ G.ne_of_adj huv (e.injective (Fin.ext h))
    have hle : d s(u, v) ≤ D := (weight_le_maxEdgeWeight huv).trans (le_max_right _ _)
    have hstep : D ≤ Nat.dist (1 + (e u).val * D) (1 + (e v).val * D) := by
      simp only [Nat.dist]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (e u).val + 1 ≤ (e v).val := hlt
        have h2 : ((e u).val + 1) * D ≤ (e v).val * D := Nat.mul_le_mul_right D h1
        rw [Nat.add_mul, one_mul] at h2
        omega
      · have h1 : (e v).val + 1 ≤ (e u).val := hgt
        have h2 : ((e v).val + 1) * D ≤ (e u).val * D := Nat.mul_le_mul_right D h1
        rw [Nat.add_mul, one_mul] at h2
        omega
    exact hle.trans hstep
  · intro v
    dsimp only
    have hlt : (e v).val + 1 ≤ Fintype.card V := (e v).isLt
    have hmul : ((e v).val + 1) * D ≤ Fintype.card V * D := Nat.mul_le_mul_right D hlt
    rw [Nat.add_mul, one_mul] at hmul
    change 1 + (e v).val * D ≤ Fintype.card V * D
    omega

/-- Trivial upper bound (`main.tex:308`): when `G` has at least one edge with positive weights,
there exists a valid BCP coloring with span at most `|V| * max_{e ∈ E} d(e)`. -/
theorem hasValidBCPColoring_trivial_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ)
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v)) (hE : G.edgeFinset.Nonempty) :
    HasValidBCPColoring G d (Fintype.card V * maxEdgeWeight G d) := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
    have hpos : 1 ≤ maxEdgeWeight G d := (hd huv).trans (weight_le_maxEdgeWeight huv)
    simpa [max_eq_right hpos] using hasValidBCPColoring_trivial_bound_general G d

/-! ### Bandwidth MultiColoring Problem (BMCP) Reduction (`main.tex:212`) -/

/-- A valid Bandwidth MultiColoring assigns each vertex `v` a finite set `C v` of `w v` positive
integer colors such that any two colors assigned to adjacent vertices `u, v` differ by at least
`d({u, v})`, and distinct colors on the same vertex differ by at least `1` (automatic for sets). -/
def IsValidBMCPColoring {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (w : V → ℕ)
    (C : V → Finset ℕ) : Prop :=
  (∀ v, (C v).card = w v) ∧
  (∀ v, ∀ a ∈ C v, 1 ≤ a) ∧
  (∀ ⦃u v : V⦄, G.Adj u v → ∀ a ∈ C u, ∀ b ∈ C v, d s(u, v) ≤ Nat.dist a b)

/-- Existence of a valid BMCP coloring with all assigned colors in `{1, …, k}`. -/
def HasValidBMCPColoring {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (w : V → ℕ)
    (k : ℕ) : Prop :=
  ∃ C : V → Finset ℕ, IsValidBMCPColoring G d w C ∧ ∀ v, ∀ a ∈ C v, a ≤ k

/-- The vertex-to-clique expanded BCP graph corresponding to a BMCP instance `(G, w)`
(`main.tex:212`): each vertex `v` becomes a clique of size `w v`, and edges between distinct
cliques mirror edges of `G`. -/
def bmcpToBCPGraph {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (w v)) where
  Adj x y := (x.1 = y.1 ∧ x.2.val ≠ y.2.val) ∨ G.Adj x.1 y.1
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | hadj
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr hadj.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, hne⟩ | hadj
    · exact hne rfl
    · exact G.loopless.irrefl x.1 hadj⟩

/-- Edge weights on `bmcpToBCPGraph G w`: `1` on intra-clique edges and `d({u, v})` on
inter-clique edges (`main.tex:212`). -/
def bmcpToBCPWeight {V : Type*} [DecidableEq V] (d : Sym2 V → ℕ) (w : V → ℕ) :
    Sym2 (Σ v : V, Fin (w v)) → ℕ :=
  Sym2.lift ⟨fun x y ↦ if x.1 = y.1 then 1 else d s(x.1, y.1), fun x y ↦ by
    dsimp only
    by_cases h : x.1 = y.1
    · simp [h]
    · have h' : y.1 ≠ x.1 := Ne.symm h
      simp only [h, h', ↓reduceIte]
      exact congrArg d Sym2.eq_swap⟩

/-- Correctness of the vertex-to-clique BMCP-to-BCP reduction (`main.tex:212`): a BMCP instance
has a valid coloring with span `≤ k` iff its expanded BCP instance does. -/
theorem hasValidBMCPColoring_iff_hasValidBCPColoring {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {d : Sym2 V → ℕ} {w : V → ℕ} {k : ℕ} :
    HasValidBMCPColoring G d w k ↔
      HasValidBCPColoring (bmcpToBCPGraph G w) (bmcpToBCPWeight d w) k := by
  constructor
  · rintro ⟨C, ⟨hcard, hpos, hdist⟩, hle⟩
    let emb : ∀ v, Fin (w v) ≃ C v := fun v ↦
      (Fintype.equivFinOfCardEq (by simp [hcard v])).symm
    let c : (Σ v : V, Fin (w v)) → ℕ := fun x ↦ (emb x.1 x.2).val
    refine ⟨c, ⟨fun x ↦ hpos x.1 _ (emb x.1 x.2).property, ?_⟩,
      fun x ↦ hle x.1 _ (emb x.1 x.2).property⟩
    intro x y hxy
    rcases hxy with ⟨h1, h2⟩ | hadj
    · rcases x with ⟨u, i⟩
      rcases y with ⟨v, j⟩
      dsimp only at h1 h2
      subst h1
      have hne : c ⟨u, i⟩ ≠ c ⟨u, j⟩ := by
        intro hEq
        have hsub : emb u i = emb u j := Subtype.ext hEq
        exact h2 (congrArg Fin.val ((emb u).injective hsub))
      simp only [bmcpToBCPWeight, Sym2.lift_mk, ↓reduceIte, Nat.dist]
      omega
    · have hne1 : x.1 ≠ y.1 := G.ne_of_adj hadj
      simp only [bmcpToBCPWeight, Sym2.lift_mk, hne1, ↓reduceIte]
      exact hdist hadj _ (emb x.1 x.2).property _ (emb y.1 y.2).property
  · rintro ⟨c, ⟨hpos, hdist⟩, hle⟩
    let C : V → Finset ℕ := fun v ↦ Finset.univ.image fun i : Fin (w v) ↦ c ⟨v, i⟩
    refine ⟨C, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hEq
        by_contra hne
        have hadj : (bmcpToBCPGraph G w).Adj ⟨v, i⟩ ⟨v, j⟩ :=
          Or.inl ⟨rfl, fun h ↦ hne (Fin.ext h)⟩
        dsimp only at hEq
        have hd := hdist hadj
        rw [hEq, Nat.dist_self] at hd
        simp only [bmcpToBCPWeight, Sym2.lift_mk, ↓reduceIte] at hd
        omega
    · intro v a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      exact hpos ⟨v, i⟩
    · intro u v huv a ha b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
      have hadj : (bmcpToBCPGraph G w).Adj ⟨u, i⟩ ⟨v, j⟩ := Or.inr huv
      have hd := hdist hadj
      have hne1 : u ≠ v := G.ne_of_adj huv
      simpa [bmcpToBCPWeight, Sym2.lift_mk, hne1] using hd
    · intro v a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      exact hle ⟨v, i⟩

/-! ### Assignment-Based ILP Formulation `ASS-I-B` (`main.tex:232-238`) -/

/-- Feasibility predicate for the assignment-based ILP formulation `ASS-I-B` (`main.tex:232-238`)
with binary assignment variables `x v i ∈ {0, 1}` (`i ∈ {1, …, H}`) and span variable `zMax`. -/
def IsValidASSILP {V : Type*} (G : SimpleGraph V) (d : Sym2 V → ℕ) (H : ℕ)
    (x : V → Fin H → ℕ) (zMax : ℕ) : Prop :=
  (∀ v i, x v i = 0 ∨ x v i = 1) ∧
  (∀ v, ∑ i : Fin H, x v i = 1) ∧
  (∀ ⦃u v : V⦄, G.Adj u v → ∀ i j : Fin H, Nat.dist (i.val + 1) (j.val + 1) < d s(u, v) →
    x u i + x v j ≤ 1) ∧
  (∀ v (i : Fin H), (i.val + 1) * x v i ≤ zMax)

/-- Equivalence between `ASS-I-B` ILP feasibility with objective `zMax ≤ k` (for `k ≤ H`) and
existence of a valid BCP coloring of span at most `k`. -/
theorem hasValidBCPColoring_iff_exists_assILP {V : Type*} {G : SimpleGraph V} {d : Sym2 V → ℕ}
    {H k : ℕ} (hkH : k ≤ H) :
    HasValidBCPColoring G d k ↔
      ∃ (x : V → Fin H → ℕ) (zMax : ℕ), IsValidASSILP G d H x zMax ∧ zMax ≤ k := by
  classical
  constructor
  · rintro ⟨c, ⟨hpos, hdist⟩, hle⟩
    let x : V → Fin H → ℕ := fun v i ↦ if c v = i.val + 1 then 1 else 0
    refine ⟨x, k, ⟨?_, ?_, ?_, ?_⟩, le_rfl⟩
    · intro v i
      dsimp only [x]
      split_ifs <;> simp
    · intro v
      have hlt : c v - 1 < H := by have := hpos v; have := hle v; omega
      let iv : Fin H := ⟨c v - 1, hlt⟩
      rw [Finset.sum_eq_single iv]
      · have : c v = iv.val + 1 := by simp [iv]; have := hpos v; omega
        simp [x, this]
      · intro j _ hj
        have : c v ≠ j.val + 1 := by
          intro hEq
          apply hj
          exact Fin.ext (by simp [iv]; omega)
        simp [x, this]
      · intro h; exact absurd (Finset.mem_univ iv) h
    · intro u v huv i j hlt
      dsimp only [x]
      split_ifs with hu hv
      · exfalso
        have hd := hdist huv
        rw [hu, hv] at hd
        omega
      · omega
      · omega
      · omega
    · intro v i
      dsimp only [x]
      split_ifs with h
      · have := hle v; omega
      · simp
  · rintro ⟨x, zMax, ⟨hbin, hsum, hconf, hz⟩, hzk⟩
    have hex : ∀ v, ∃ i : Fin H, x v i = 1 := by
      intro v
      by_contra hnone
      push Not at hnone
      have hzero : ∀ i : Fin H, x v i = 0 := fun i ↦
        (hbin v i).resolve_right (hnone i)
      have := hsum v
      simp [hzero] at this
    choose f hf using hex
    refine ⟨fun v ↦ (f v).val + 1, ⟨fun _ ↦ by dsimp only; omega, ?_⟩, ?_⟩
    · intro u v huv
      dsimp only
      by_contra hlt
      push Not at hlt
      have hc := hconf huv (f u) (f v) hlt
      rw [hf u, hf v] at hc
      omega
    · intro v
      dsimp only
      have h1 := hz v (f v)
      rw [hf v, mul_one] at h1
      omega

/-! ### Boundary-Simplifying CNF Clause Builder over `Cslib.Logic.PL.CNF` -/

/-- A symbolic literal is either a compile-time Boolean constant (`Sum.inl b`, arising from
boundary indices outside `[1, k]`) or a concrete propositional literal (`Sum.inr l`). -/
abbrev SymLit (Var : Type*) : Type _ := Bool ⊕ Literal Var

/-- Evaluate a symbolic literal under a Boolean assignment `σ`. -/
@[expose] def SymLit.eval {Var : Type*} (σ : Var → Bool) : SymLit Var → Bool
  | Sum.inl b => b
  | Sum.inr l => Literal.eval σ l

/-- Compile a symbolic clause (disjunction of `SymLit`s) into a `CNF Var`: if any disjunct is
the constant `true`, the clause is tautologically satisfied and omitted (`[]`); otherwise all
constant `false` disjuncts are dropped and the single simplified clause is emitted. -/
@[expose] def mkClause {Var : Type*} (lits : List (SymLit Var)) : CNF Var :=
  if lits.any (fun e ↦ match e with | Sum.inl true => true | _ => false) then []
  else [lits.filterMap (fun e ↦ match e with | Sum.inr l => some l | Sum.inl _ => none)]

/-- `mkClause lits` holds under `σ` iff some symbolic literal in `lits` evaluates to `true`. -/
theorem eval_mkClause_iff {Var : Type*} (σ : Var → Bool) (lits : List (SymLit Var)) :
    (mkClause lits).eval σ = true ↔ ∃ e ∈ lits, SymLit.eval σ e = true := by
  unfold mkClause
  split_ifs with htrue
  · simp only [CNF.eval_nil, true_iff]
    rw [List.any_eq_true] at htrue
    obtain ⟨e, he, hte⟩ := htrue
    cases e with
    | inl b =>
      cases b
      · simp at hte
      · exact ⟨Sum.inl true, he, rfl⟩
    | inr l => simp at hte
  · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff,
      List.mem_filterMap]
    constructor
    · rintro ⟨l, ⟨e, he, hme⟩, hσ⟩
      cases e with
      | inl b => simp at hme
      | inr l' =>
        simp only [Option.some.injEq] at hme
        subst hme
        exact ⟨Sum.inr l', he, (Literal.eval_eq_true_iff σ l').2 hσ⟩
    · rintro ⟨e, he, hσ⟩
      cases e with
      | inl b =>
        cases b
        · simp [SymLit.eval] at hσ
        · exfalso
          exact htrue (List.any_eq_true.2 ⟨Sum.inl true, he, rfl⟩)
      | inr l =>
        refine ⟨l, ⟨Sum.inr l, he, rfl⟩, (Literal.eval_eq_true_iff σ l).1 hσ⟩

/-- Every `mkClause` call produces at most `1` clause. -/
theorem length_mkClause_le_one {Var : Type*} (lits : List (SymLit Var)) :
    (mkClause lits).length ≤ 1 := by
  unfold mkClause
  split_ifs <;> simp

/-- A symbolic clause containing `Sum.inl true` simplifies to `[]`. -/
theorem mkClause_inl_true {Var : Type*} :
    mkClause ([Sum.inl true] : List (SymLit Var)) = [] := by
  simp [mkClause]

/-! ### Figure 1 Benchmark Example (`fig:bcp-example`, `main.tex:158-208`) -/

/-- The 4-vertex graph from Figure 1 (`A=0, B=1, C=2, D=3`) with edges
`{A,B}, {B,C}, {C,D}, {D,A}, {A,C}`. -/
@[expose] def fig1Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun u v h ↦ by rcases h with h | h | h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj := fun u v ↦ by
  unfold fig1Graph
  dsimp only
  infer_instance

/-- Edge weights for Figure 1: `d(A,B)=2, d(B,C)=3, d(C,D)=1, d(D,A)=2, d(A,C)=1`. -/
@[expose] def fig1Weight : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 3
    else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1
    else if (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then 2
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 1
    else 0,
    fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩

/-- All edges of `fig1Graph` carry strictly positive integer weights. -/
theorem fig1Weight_pos : ∀ ⦃u v : Fin 4⦄, fig1Graph.Adj u v → 1 ≤ fig1Weight s(u, v) := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [fig1Graph, fig1Weight]

/-- The valid coloring `c(A)=1, c(B)=3, c(C)=6, c(D)=4` shown in Figure 1(b). -/
@[expose] def fig1Coloring : Fin 4 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 4

/-- Figure 1(b)'s coloring is a valid BCP coloring with span `6`. -/
theorem fig1Coloring_valid :
    IsValidBCPColoring fig1Graph fig1Weight fig1Coloring ∧ coloringSpan fig1Coloring = 6 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [fig1Graph, fig1Weight, fig1Coloring, Nat.dist]
  · simp [coloringSpan, fig1Coloring, Fin.univ_succ]

/-- An optimal coloring `c(A)=3, c(B)=1, c(C)=4, c(D)=1` of Figure 1's graph achieving span `4`. -/
@[expose] def fig1OptimalColoring : Fin 4 → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 4
  | 3 => 1

/-- Figure 1's graph has exact optimal BCP span `4`. -/
theorem fig1_optimalSpan :
    IsOptimalBCPColoring fig1Graph fig1Weight 4 fig1OptimalColoring := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v; fin_cases v <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp_all [fig1Graph, fig1Weight, fig1OptimalColoring, Nat.dist]
  · intro v; fin_cases v <;> decide
  · rintro k' ⟨c, ⟨hpos, hdist⟩, hle⟩
    have hadj : fig1Graph.Adj 1 2 := by simp [fig1Graph]
    have hd := hdist hadj
    have hw : fig1Weight s(1, 2) = 3 := by decide
    rw [hw, Nat.dist] at hd
    have h1 := hpos 1
    have h2 := hpos 2
    have h3 := hle 1
    have h4 := hle 2
    omega

end Papers.arxiv_2602_08423
