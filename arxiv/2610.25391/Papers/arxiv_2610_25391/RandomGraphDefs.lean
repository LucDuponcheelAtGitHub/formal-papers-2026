module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.ConditionalProbability

/-!
# Parameters and Local Events on Sparse Binomial Random Graphs

Edge probabilities, locality length scale `erL`, high-degree cutoff `erCutoffD`, high-degree
vertex sets `highDegVerts`, and the structural random-graph events `EventTwoSurplus`,
`EventLocalTreeOrUnicyclic`, and `EventMajorGood` for `G(Fin n, d / n)` (`arXiv:2610.25391v2`,
`section/random-graph-property.tex`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.erEdgeProb`, `Papers.arxiv_2610_25391.erL`,
  `Papers.arxiv_2610_25391.erCutoffD`, `Papers.arxiv_2610_25391.highDegVerts`,
  `Papers.arxiv_2610_25391.EventTwoSurplus`,
  `Papers.arxiv_2610_25391.EventLocalTreeOrUnicyclic`,
  `Papers.arxiv_2610_25391.EventMajorGood`.

## Source correspondence

`section/random-graph-property.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Filter MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### Parameters and local random graph events -/

section Definitions

/-- Edge probability `min 1 (max 0 (d / n))` as a `unitInterval` element, coinciding with
`d / n` whenever `0 ≤ d` and `d ≤ n`. -/
noncomputable def erEdgeProb (d : ℝ) (n : ℕ) : unitInterval :=
  ⟨min 1 (max 0 (d / n)), le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

lemma erEdgeProb_def (d : ℝ) (n : ℕ) :
    erEdgeProb d n =
      ⟨min 1 (max 0 (d / n)), le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩ := rfl

@[simp]
theorem erEdgeProb_coe_eq_div {d : ℝ} {n : ℕ} (hd : 0 ≤ d) (hdn : d ≤ n) :
    (erEdgeProb d n : ℝ) = d / n := by
  have hnn : 0 ≤ d / n := div_nonneg hd (Nat.cast_nonneg n)
  have hle : d / n ≤ 1 := by
    rcases eq_or_ne (n : ℝ) 0 with hn0 | hn0
    · simp [hn0]
    · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg n) hn0.symm)).mpr hdn
  simp [erEdgeProb, max_eq_right hnn, min_eq_right hle]

/-- Logarithmic locality scale `L = ⌊ln n / (1000 * ln (2 * e * d))⌋`. -/
noncomputable def erL (d : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (Real.log n / (1000 * Real.log (2 * Real.exp 1 * d)))

lemma erL_def (d : ℝ) (n : ℕ) :
    erL d n = Nat.floor (Real.log n / (1000 * Real.log (2 * Real.exp 1 * d))) := rfl

/-- High-degree threshold `D = ⌊(1 + η / 3) * d⌋`. -/
noncomputable def erCutoffD (η d : ℝ) : ℕ :=
  Nat.floor ((1 + η / 3) * d)

lemma erCutoffD_def (η d : ℝ) : erCutoffD η d = Nat.floor ((1 + η / 3) * d) := rfl

/-- The set of high-degree vertices `{v : Fin n | D < deg_G(v)}` in `G`. -/
noncomputable def highDegVerts {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun v ↦ D < (G.neighborSet v).ncard) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_highDegVerts {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ} {v : Fin n} :
    v ∈ highDegVerts G D ↔ D < (G.neighborSet v).ncard := by
  classical
  simp [highDegVerts]

theorem mem_highDegVerts_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : ℕ} {v : Fin n} :
    v ∈ highDegVerts G D ↔ D < G.degree v := by
  rw [mem_highDegVerts, G.ncard_neighborSet v]

/-- Event `E^{two}_m`: `G` contains a connected induced subgraph on `1 ≤ k ≤ m` vertices having at
least `k + 1` edges (equivalently, at least two surplus edges). -/
def EventTwoSurplus (n m : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G : SimpleGraph (Fin n) |
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ m ∧
      (G.induce (S : Set (Fin n))).Connected ∧
      S.card + 1 ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard}

/-- Event `E^{local}_ℓ`: for every vertex `v : Fin n`, the closed ball
`B_G(v, ℓ) = {u | G.Reachable v u ∧ G.dist v u ≤ ℓ}` induces a graph with at most `|B|` edges
(i.e., a tree or unicyclic graph). -/
def EventLocalTreeOrUnicyclic (n ℓ : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G : SimpleGraph (Fin n) |
    ∀ v : Fin n,
      ({u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ} : Set (Fin n)).ncard ≥
        (G.induce {u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ}).edgeSet.ncard}

/-- Event `E^{good}_{ℓ, r}`: for every simple path `p` on `ℓ` vertices in `G`, at least `ℓ / 2`
vertices of `p` lie at distance `> r` from `highDegVerts G D` (i.e., are not within distance `r`
of any high-degree vertex). -/
def EventMajorGood (n D ℓ r : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G : SimpleGraph (Fin n) |
    ∀ (p : List (Fin n)), p.Nodup → p.IsChain G.Adj → p.length = ℓ →
      ℓ ≤ 2 * (p.filter (fun v ↦
        @decide (∀ w ∈ highDegVerts G D, ¬ (G.Reachable v w ∧ G.dist v w ≤ r))
          (Classical.propDecidable _))).length}

lemma EventTwoSurplus_def (n m : ℕ) :
    EventTwoSurplus n m =
      {G : SimpleGraph (Fin n) |
        ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ m ∧
          (G.induce (S : Set (Fin n))).Connected ∧
          S.card + 1 ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard} := rfl

lemma mem_eventTwoSurplus {n m : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ EventTwoSurplus n m ↔
      ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ m ∧
        (G.induce (S : Set (Fin n))).Connected ∧
        S.card + 1 ≤ (G.induce (S : Set (Fin n))).edgeSet.ncard := Iff.rfl

lemma EventLocalTreeOrUnicyclic_def (n ℓ : ℕ) :
    EventLocalTreeOrUnicyclic n ℓ =
      {G : SimpleGraph (Fin n) |
        ∀ v : Fin n,
          ({u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ} : Set (Fin n)).ncard ≥
            (G.induce {u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ}).edgeSet.ncard} := rfl

lemma mem_eventLocalTreeOrUnicyclic {n ℓ : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ EventLocalTreeOrUnicyclic n ℓ ↔
      ∀ v : Fin n,
        ({u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ} : Set (Fin n)).ncard ≥
          (G.induce {u : Fin n | G.Reachable v u ∧ G.dist v u ≤ ℓ}).edgeSet.ncard := Iff.rfl

lemma EventMajorGood_def (n D ℓ r : ℕ) :
    EventMajorGood n D ℓ r =
      {G : SimpleGraph (Fin n) |
        ∀ (p : List (Fin n)), p.Nodup → p.IsChain G.Adj → p.length = ℓ →
          ℓ ≤ 2 * (p.filter (fun v ↦
            @decide (∀ w ∈ highDegVerts G D, ¬ (G.Reachable v w ∧ G.dist v w ≤ r))
              (Classical.propDecidable _))).length} := rfl

lemma mem_eventMajorGood {n D ℓ r : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ EventMajorGood n D ℓ r ↔
      ∀ (p : List (Fin n)), p.Nodup → p.IsChain G.Adj → p.length = ℓ →
        ℓ ≤ 2 * (p.filter (fun v ↦
          @decide (∀ w ∈ highDegVerts G D, ¬ (G.Reachable v w ∧ G.dist v w ≤ r))
            (Classical.propDecidable _))).length := Iff.rfl

end Definitions

end Papers.arxiv_2610_25391
