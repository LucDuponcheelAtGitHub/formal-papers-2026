module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guorui Ma, Zhifei Yan, "Sharp threshold for
   Hamilton cycles in randomly perturbed sparse graphs", arXiv:2605.29553 (v2),
   https://arxiv.org/abs/2605.29553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharpness of the Sparse Perturbed Hamiltonicity Threshold

This module formalizes the bipartite obstruction establishing that the leading constant `1` in
the sharp Hamiltonicity threshold `p ≥ (1 + ε) log(1 / α) / n` for randomly perturbed sparse
graphs `G_α ∪ G(n, p)` (`α = o(1)`, `α n → ∞`) cannot be improved, proved under standard Lean
axioms:

1. **Complete bipartite cut graph and Hamiltonicity obstruction**:
   `bipartiteCutGraph A B` on a vertex partition `(A, B)`, its minimum-degree bound
   `bipartiteCutGraph_minDegree_ge`, and `not_isHamiltonian_sup_of_isolated_in_part` showing that
   if strictly more than `|A|` vertices of `B` have no internal neighbors in `R`, then
   `bipartiteCutGraph A B ⊔ R` is not Hamiltonian.
2. **Second-moment variance and Chebyshev concentration**:
   exact expectation `integral_isolatedInPart`, variance upper bound
   `variance_isolatedInPart_le`, Chebyshev lower-tail inequality `probReal_isolatedInPart_le_half`,
   and exponential lower bounds `one_sub_pow_ge_exp` and `integral_isolatedInPart_div_ge` for
   the count `isolatedInPart B R` of `B`-vertices isolated inside `B` under `R ~ G(V, p)`.
3. **Asymptotic bipartite obstruction**:
   `bipartite_obstruction` (and `bipartite_obstruction_of_lt_one` for `0 < η < 1`), together with
   the concrete non-vacuity witness `bipartite_obstruction_intended_witness` on `V n = Fin n`,
   `α n = (Real.log (n + 4))⁻¹`, and `η = 1 / 2`.

## Main declarations

- `Papers.arxiv_2605_29553.bipartiteCutGraph`,
  `Papers.arxiv_2605_29553.bipartiteCutGraph_def`,
  `Papers.arxiv_2605_29553.bipartiteCutGraph_adj`,
  `Papers.arxiv_2605_29553.bipartiteCutGraph_adj_of_disjoint`,
  `Papers.arxiv_2605_29553.instDecidableRelBipartiteCutGraph`,
  `Papers.arxiv_2605_29553.bipartiteCutGraph_minDegree_ge`,
  `Papers.arxiv_2605_29553.not_isHamiltonian_sup_of_isolated_in_part`:
  complete bipartite cut graph and cycle-neighbor counting obstruction.
- `Papers.arxiv_2605_29553.isolatedInPartEvent`,
  `Papers.arxiv_2605_29553.isolatedInPart`,
  `Papers.arxiv_2605_29553.isolatedInPart_eq_card_filter`,
  `Papers.arxiv_2605_29553.integral_isolatedInPart`,
  `Papers.arxiv_2605_29553.variance_isolatedInPart_le`,
  `Papers.arxiv_2605_29553.probReal_isolatedInPart_le_half`,
  `Papers.arxiv_2605_29553.one_sub_pow_ge_exp`,
  `Papers.arxiv_2605_29553.integral_isolatedInPart_div_ge`:
  expectation, variance, Chebyshev lower-tail bound, and exponential ratio bound.
- `Papers.arxiv_2605_29553.bipartite_obstruction`,
  `Papers.arxiv_2605_29553.bipartite_obstruction_of_lt_one`,
  `Papers.arxiv_2605_29553.bipartite_obstruction_intended_witness`:
  sharpness of the threshold constant `1` and concrete witness.

## Source correspondence

`HCbbl2.tex` (`\label{sec:sharpness}`, Proposition
`Bipartite obstruction`):
- `bipartiteCutGraph`, `bipartiteCutGraph_minDegree_ge`,
  `not_isHamiltonian_sup_of_isolated_in_part`: bipartite cut graph construction and cycle-neighbor
  counting obstruction.
- `isolatedInPart`, `integral_isolatedInPart`, `variance_isolatedInPart_le`,
  `probReal_isolatedInPart_le_half`, `one_sub_pow_ge_exp`, `integral_isolatedInPart_div_ge`:
  second-moment concentration for isolated vertices in the large part.
- `bipartite_obstruction`, `bipartite_obstruction_of_lt_one`,
  `bipartite_obstruction_intended_witness`: main sharpness proposition and concrete witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29553

open Filter MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory SimpleGraph

/-! ### 1. Complete bipartite cut graph and Hamiltonicity obstruction -/

section BipartiteCutGraph

/-- The complete bipartite cut graph between `A` and `B` on vertex type `V`, joining distinct
vertices `u` and `v` whenever one lies in `A` and the other in `B`. -/
def bipartiteCutGraph {V : Type*} (A B : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm.symm _ _ h := ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inr h1.symm) (fun h2 ↦ Or.inl h2.symm)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `bipartiteCutGraph`. -/
theorem bipartiteCutGraph_def {V : Type*} (A B : Finset V) :
    bipartiteCutGraph A B =
      { Adj := fun u v ↦ u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
        symm.symm := fun _ _ h ↦
          ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inr h1.symm) (fun h2 ↦ Or.inl h2.symm)⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } :=
  rfl

/-- Adjacency characterization for `bipartiteCutGraph`. -/
@[simp, grind =]
theorem bipartiteCutGraph_adj {V : Type*} (A B : Finset V) (u v : V) :
    (bipartiteCutGraph A B).Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :=
  Iff.rfl

/-- When `A` and `B` are disjoint, adjacency in `bipartiteCutGraph A B` simplifies to having
one endpoint in `A` and the other in `B`. -/
theorem bipartiteCutGraph_adj_of_disjoint {V : Type*} {A B : Finset V} (hAB : Disjoint A B)
    (u v : V) :
    (bipartiteCutGraph A B).Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨huA, huB⟩ | ⟨huB, huA⟩
  · exact Finset.disjoint_left.mp hAB huA huB
  · exact Finset.disjoint_left.mp hAB huA huB

/-- Decidable adjacency instance for `bipartiteCutGraph`. -/
instance instDecidableRelBipartiteCutGraph {V : Type*} [DecidableEq V] (A B : Finset V) :
    DecidableRel (bipartiteCutGraph A B).Adj := fun u v ↦ by
  dsimp [bipartiteCutGraph]
  infer_instance

/-- For a partition `A, B` of `Finset.univ`, the minimum degree of `bipartiteCutGraph A B` is
at least `min A.card B.card`. -/
theorem bipartiteCutGraph_minDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} (hAB : Disjoint A B) (hU : A ∪ B = Finset.univ) :
    min A.card B.card ≤ (bipartiteCutGraph A B).minDegree := by
  cases isEmpty_or_nonempty V
  · simp [Finset.eq_empty_of_isEmpty A]
  · refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
    rcases Finset.mem_union.mp (hU ▸ Finset.mem_univ v) with hvA | hvB
    · have hset : (bipartiteCutGraph A B).neighborFinset v = B := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, bipartiteCutGraph_adj_of_disjoint hAB]
        have hvB : v ∉ B := Finset.disjoint_left.mp hAB hvA
        simp [hvA, hvB]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
      exact min_le_right _ _
    · have hset : (bipartiteCutGraph A B).neighborFinset v = A := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, bipartiteCutGraph_adj_of_disjoint hAB]
        have hvA : v ∉ A := Finset.disjoint_right.mp hAB hvB
        simp [hvA, hvB]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
      exact min_le_left _ _

/-- If `A, B` partition `Finset.univ` (`3 ≤ Fintype.card V`) and the set `S` of vertices in `B`
having no `R`-neighbor inside `B` satisfies `A.card < S.card`, then `bipartiteCutGraph A B ⊔ R`
is not Hamiltonian. -/
theorem not_isHamiltonian_sup_of_isolated_in_part {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {A B : Finset V} (hAB : Disjoint A B)
    (hU : A ∪ B = Finset.univ) (R : SimpleGraph V) [DecidableRel R.Adj]
    (hS : A.card < (B.filter fun v ↦ ∀ w ∈ B, ¬ R.Adj v w).card) :
    ¬ (bipartiteCutGraph A B ⊔ R).IsHamiltonian := by
  let S : Finset V := B.filter fun v ↦ ∀ w ∈ B, ¬ R.Adj v w
  change A.card < S.card at hS
  refine SimpleGraph.not_isHamiltonian_of_neighbor_subset hn
    (Finset.card_pos.mp (by omega)) ?_ (Or.inl hS)
  intro u hu v huv
  rcases Finset.mem_filter.mp hu with ⟨huB, hu_iso⟩
  rcases Finset.mem_union.mp (hU ▸ Finset.mem_univ v) with hvA | hvB
  · exact hvA
  · exfalso
    rcases (SimpleGraph.sup_adj _ _ _ _).mp huv with hcut | hR
    · rw [bipartiteCutGraph_adj_of_disjoint hAB] at hcut
      rcases hcut with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact Finset.disjoint_left.mp hAB huA huB
      · exact Finset.disjoint_left.mp hAB hvA hvB
    · exact hu_iso v hvB hR

end BipartiteCutGraph

/-! ### 2. Second-moment variance and Chebyshev concentration -/

section SecondMoment

/-- The event that vertex `v` has no `R`-neighbor inside `B`. -/
def isolatedInPartEvent {V : Type*} (B : Finset V) (v : V) : Set (SimpleGraph V) :=
  {R : SimpleGraph V | ∀ w ∈ B, ¬ R.Adj v w}

/-- The number of vertices in `B` that have no `R`-neighbor inside `B`. -/
noncomputable def isolatedInPart {V : Type*} (B : Finset V) (R : SimpleGraph V) : ℝ :=
  ∑ v ∈ B, (isolatedInPartEvent B v).indicator (1 : SimpleGraph V → ℝ) R

/-- Expressing `isolatedInPart B R` as the cardinality of `{v ∈ B | ∀ w ∈ B, ¬ R.Adj v w}`. -/
theorem isolatedInPart_eq_card_filter {V : Type*} (B : Finset V) (R : SimpleGraph V)
    [DecidableRel R.Adj] :
    isolatedInPart B R = ((B.filter fun v ↦ ∀ w ∈ B, ¬ R.Adj v w).card : ℝ) := by
  rw [isolatedInPart, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ∀ w ∈ B, ¬ R.Adj v w
  · rw [Set.indicator_of_mem hv]; split_ifs; simp
  · rw [Set.indicator_of_notMem hv]; split_ifs; simp

private def starOn {V : Type*} (B : Finset V) (v : V) : SimpleGraph V where
  Adj x y := (x = v ∧ y ∈ B ∧ y ≠ v) ∨ (y = v ∧ x ∈ B ∧ x ≠ v)
  symm.symm _ _ h := h.symm
  loopless.irrefl := by rintro x (⟨rfl, _, h⟩ | ⟨rfl, _, h⟩) <;> exact h rfl

private lemma disjoint_starOn_iff {V : Type*} (B : Finset V) (v : V) (R : SimpleGraph V) :
    Disjoint (starOn B v) R ↔ R ∈ isolatedInPartEvent B v := by
  rw [SimpleGraph.disjoint_left]
  constructor
  · intro h w hwB
    by_cases hwv : w = v
    · rw [hwv]; exact R.loopless.irrefl v
    · exact @h v w (Or.inl ⟨rfl, hwB, hwv⟩)
  · intro h x y hxy hR
    rcases hxy with ⟨rfl, hyB, _⟩ | ⟨rfl, hxB, _⟩
    · exact h y hyB hR
    · exact h x hxB hR.symm

private lemma edgeSet_starOn {V : Type*} [DecidableEq V] {B : Finset V} {v : V} (hv : v ∈ B) :
    (starOn B v).edgeSet = ↑((B.erase v).image fun w ↦ s(v, w)) := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  simp only [SimpleGraph.mem_edgeSet, starOn, Finset.mem_coe, Finset.mem_image, Finset.mem_erase,
    Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, hyB, hyv⟩ | ⟨rfl, hxB, hxv⟩)
    · exact ⟨y, ⟨hyv, hyB⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, ⟨hxv, hxB⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨w, ⟨hwv, hwB⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, hwB, hwv⟩
    · exact Or.inr ⟨rfl, hwB, hwv⟩

private lemma finite_edgeSet_starOn {V : Type*} {B : Finset V} {v : V} (hv : v ∈ B) :
    (starOn B v).edgeSet.Finite := by
  classical
  rw [edgeSet_starOn hv]
  exact Finset.finite_toSet _

private lemma ncard_edgeSet_starOn {V : Type*} {B : Finset V} {v : V} (hv : v ∈ B) :
    (starOn B v).edgeSet.ncard = B.card - 1 := by
  classical
  rw [edgeSet_starOn hv, Set.ncard_coe_finset, Finset.card_image_of_injOn,
    Finset.card_erase_of_mem hv]
  intro w₁ hw₁ w₂ hw₂ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, h2⟩
  · rfl
  · exact False.elim ((Finset.mem_erase.mp hw₁).1 h2)

private lemma finite_edgeSet_starOn_sup {V : Type*} {B : Finset V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) :
    (starOn B u ⊔ starOn B v).edgeSet.Finite := by
  rw [SimpleGraph.edgeSet_sup]
  exact (finite_edgeSet_starOn hu).union (finite_edgeSet_starOn hv)

private lemma ncard_edgeSet_starOn_sup {V : Type*} {B : Finset V} {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) :
    (starOn B u ⊔ starOn B v).edgeSet.ncard = 2 * B.card - 3 := by
  classical
  let E₁ : Finset (Sym2 V) := (B.erase u).image fun w ↦ s(u, w)
  let E₂ : Finset (Sym2 V) := (B.erase v).image fun w ↦ s(v, w)
  have hE : (starOn B u ⊔ starOn B v).edgeSet = ↑(E₁ ∪ E₂) := by
    rw [SimpleGraph.edgeSet_sup, edgeSet_starOn hu, edgeSet_starOn hv, Finset.coe_union]
  have hinter : E₁ ∩ E₂ = {s(u, v)} := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [E₁, E₂, Finset.mem_inter, Finset.mem_image, Finset.mem_erase,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨w₁, _, hw₁⟩, ⟨w₂, _, hw₂⟩⟩
      rcases hw₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hw₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · subst x y
        exact ⟨⟨v, ⟨huv.symm, hv⟩, Or.inl ⟨rfl, rfl⟩⟩,
          ⟨u, ⟨huv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
      · subst x y
        exact ⟨⟨v, ⟨huv.symm, hv⟩, Or.inr ⟨rfl, rfl⟩⟩,
          ⟨u, ⟨huv, hu⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h1 : E₁.card = B.card - 1 := by
    rw [← Set.ncard_coe_finset, ← edgeSet_starOn hu, ncard_edgeSet_starOn hu]
  have h2 : E₂.card = B.card - 1 := by
    rw [← Set.ncard_coe_finset, ← edgeSet_starOn hv, ncard_edgeSet_starOn hv]
  have hcard_union := Finset.card_union_add_card_inter E₁ E₂
  rw [hinter, Finset.card_singleton, h1, h2] at hcard_union
  have hB2 : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
  rw [hE, Set.ncard_coe_finset]
  omega

private lemma measurableSet_isolatedInPartEvent {V : Type*} (B : Finset V) (v : V) :
    MeasurableSet (isolatedInPartEvent B v) := by
  rw [show isolatedInPartEvent B v = ⋂ w ∈ B, {R : SimpleGraph V | ¬ R.Adj v w} by
    ext R; simp [isolatedInPartEvent]]
  refine Finset.measurableSet_biInter B fun w _ ↦ ?_
  rw [show {R : SimpleGraph V | ¬ R.Adj v w} =
    (fun R : SimpleGraph V ↦ R.Adj v w) ⁻¹' {False} by ext R; simp]
  exact (SimpleGraph.measurable_iff_adj.mp measurable_id v w) MeasurableSet.of_discrete

private lemma measurable_isolatedInPart {V : Type*} (B : Finset V) :
    Measurable (isolatedInPart B) :=
  Finset.measurable_sum B fun v _ ↦
    measurable_const.indicator (measurableSet_isolatedInPartEvent B v)

private lemma probReal_isolatedInPartEvent {V : Type*} [Countable V] {B : Finset V} {v : V}
    (hv : v ∈ B) (p : unitInterval) :
    (G(V, p)).real (isolatedInPartEvent B v) = (1 - (p : ℝ)) ^ (B.card - 1) := by
  have heq : isolatedInPartEvent B v = {R : SimpleGraph V | Disjoint (starOn B v) R} := by
    ext R; exact (disjoint_starOn_iff B v R).symm
  rw [heq, SimpleGraph.binomialRandom_real_disjoint p (finite_edgeSet_starOn hv),
    ncard_edgeSet_starOn hv]

private lemma probReal_isolatedInPartEvent_inter {V : Type*} [Countable V] {B : Finset V}
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) (p : unitInterval) :
    (G(V, p)).real (isolatedInPartEvent B u ∩ isolatedInPartEvent B v) =
      (1 - (p : ℝ)) ^ (2 * B.card - 3) := by
  have heq : isolatedInPartEvent B u ∩ isolatedInPartEvent B v =
      {R : SimpleGraph V | Disjoint (starOn B u ⊔ starOn B v) R} := by
    ext R
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← disjoint_starOn_iff, disjoint_sup_left]
  rw [heq, SimpleGraph.binomialRandom_real_disjoint p (finite_edgeSet_starOn_sup hu hv),
    ncard_edgeSet_starOn_sup hu hv huv]

/-- Exact expectation of `isolatedInPart B` under `G(V, p)`. -/
theorem integral_isolatedInPart {V : Type*} [Countable V] (B : Finset V) (p : unitInterval) :
    ∫ R, isolatedInPart B R ∂G(V, p) = (B.card : ℝ) * (1 - (p : ℝ)) ^ (B.card - 1) := by
  simp_rw [isolatedInPart]
  rw [MeasureTheory.integral_finsetSum
    (f := fun v R ↦ (isolatedInPartEvent B v).indicator (1 : SimpleGraph V → ℝ) R) B fun v _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_isolatedInPartEvent B v)]
  have hsum : ∑ v ∈ B, ∫ R, (isolatedInPartEvent B v).indicator (1 : SimpleGraph V → ℝ) R ∂G(V, p) =
      ∑ _v ∈ B, (1 - (p : ℝ)) ^ (B.card - 1) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [MeasureTheory.integral_indicator_one (measurableSet_isolatedInPartEvent B v)]
    exact probReal_isolatedInPartEvent hv p
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Upper bound on the variance of `isolatedInPart B` under `G(V, p)` when `(p : ℝ) ≤ 1 / 2`
and `2 ≤ B.card`. -/
theorem variance_isolatedInPart_le {V : Type*} [Countable V] {B : Finset V}
    (hb : 2 ≤ B.card) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    ProbabilityTheory.variance (isolatedInPart B) G(V, p) ≤
      (∫ R, isolatedInPart B R ∂G(V, p)) +
        2 * (p : ℝ) * (∫ R, isolatedInPart B R ∂G(V, p)) ^ 2 := by
  classical
  let μ : Measure (SimpleGraph V) := G(V, p)
  let A : V → Set (SimpleGraph V) := isolatedInPartEvent B
  have hm : ∀ u, MeasurableSet (A u) := measurableSet_isolatedInPartEvent B
  have hm2 : ∀ u v, MeasurableSet (A u ∩ A v) := fun u v ↦ (hm u).inter (hm v)
  have hY_memLp : MemLp (isolatedInPart B) 2 μ :=
    memLp_finsetSum B fun v _ ↦ (memLp_const (1 : ℝ)).indicator (hm v).nullMeasurableSet
  rw [ProbabilityTheory.variance_eq_sub hY_memLp]
  change (∫ R, isolatedInPart B R ^ 2 ∂μ) - (∫ R, isolatedInPart B R ∂μ) ^ 2 ≤ _
  have hsq_eq : (fun R ↦ isolatedInPart B R ^ 2) =
      fun R ↦ ∑ u ∈ B, ∑ v ∈ B, (A u ∩ A v).indicator (1 : SimpleGraph V → ℝ) R := by
    ext R
    simp only [isolatedInPart, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hu : R ∈ A u
    · by_cases hv : R ∈ A v
      · rw [Set.indicator_of_mem (s := A u) hu, Set.indicator_of_mem (s := A v) hv,
          Set.indicator_of_mem (s := A u ∩ A v) ⟨hu, hv⟩, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_mem (s := A u) hu, Set.indicator_of_notMem (s := A v) hv,
          Set.indicator_of_notMem (s := A u ∩ A v) (fun h ↦ hv h.2), zero_mul]
    · rw [Set.indicator_of_notMem (s := A u) hu,
        Set.indicator_of_notMem (s := A u ∩ A v) (fun h ↦ hu h.1), mul_zero]
  have hInt_sq : ∫ R, isolatedInPart B R ^ 2 ∂μ = ∑ u ∈ B, ∑ v ∈ B, μ.real (A u ∩ A v) := by
    rw [hsq_eq, MeasureTheory.integral_finsetSum
      (f := fun u R ↦ ∑ v ∈ B, (A u ∩ A v).indicator (1 : SimpleGraph V → ℝ) R) B fun u _ ↦
        integrable_finsetSum B fun v _ ↦ (integrable_const (1 : ℝ)).indicator (hm2 u v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum
      (f := fun v R ↦ (A u ∩ A v).indicator (1 : SimpleGraph V → ℝ) R) B fun v _ ↦
        (integrable_const (1 : ℝ)).indicator (hm2 u v)]
    exact Finset.sum_congr rfl fun v _ ↦ MeasureTheory.integral_indicator_one (hm2 u v)
  have hE_eq : ∫ R, isolatedInPart B R ∂μ = ∑ u ∈ B, μ.real (A u) := by
    simp_rw [isolatedInPart]
    rw [MeasureTheory.integral_finsetSum
      (f := fun u R ↦ (A u).indicator (1 : SimpleGraph V → ℝ) R) B fun u _ ↦
        (integrable_const (1 : ℝ)).indicator (hm u)]
    exact Finset.sum_congr rfl fun u _ ↦ MeasureTheory.integral_indicator_one (hm u)
  rw [hInt_sq, hE_eq, sq, Finset.sum_mul]
  have hsplit : ∑ u ∈ B, ((∑ v ∈ B, μ.real (A u ∩ A v)) - μ.real (A u) * ∑ v ∈ B, μ.real (A v)) =
      ∑ u ∈ B, ((μ.real (A u) - μ.real (A u) ^ 2) +
        ∑ v ∈ B.erase u, (μ.real (A u ∩ A v) - μ.real (A u) * μ.real (A v))) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase B _ hu, Set.inter_self]
    ring
  rw [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun u _ ↦ by linarith [sq_nonneg (μ.real (A u))]) ?_
  · set q : ℝ := 1 - (p : ℝ)
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hq0 : 0 ≤ q := unitInterval.one_sub_nonneg p
    have hq_half : 1 ≤ 2 * q := by linarith
    have hpair : ∀ u ∈ B, ∀ v ∈ B.erase u,
        μ.real (A u ∩ A v) - μ.real (A u) * μ.real (A v) ≤
          2 * (p : ℝ) * (q ^ (B.card - 1)) ^ 2 := by
      intro u hu v hv
      have hvB : v ∈ B := Finset.mem_of_mem_erase hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      rw [probReal_isolatedInPartEvent_inter hu hvB hvu.symm p,
        probReal_isolatedInPartEvent hu p, probReal_isolatedInPartEvent hvB p]
      change q ^ (2 * B.card - 3) - q ^ (B.card - 1) * q ^ (B.card - 1) ≤ _
      have hexp1 : (B.card - 1) + (B.card - 1) = (2 * B.card - 3) + 1 := by omega
      have hexp2 : (B.card - 1) * 2 = (2 * B.card - 3) + 1 := by omega
      rw [← pow_add, hexp1, pow_succ, ← pow_mul, hexp2, pow_succ,
        show q ^ (2 * B.card - 3) - q ^ (2 * B.card - 3) * q = (p : ℝ) * q ^ (2 * B.card - 3) by
          dsimp [q]; ring]
      calc (p : ℝ) * q ^ (2 * B.card - 3)
          ≤ (2 * q) * ((p : ℝ) * q ^ (2 * B.card - 3)) :=
            le_mul_of_one_le_left (mul_nonneg hp0 (pow_nonneg hq0 _)) hq_half
        _ = 2 * (p : ℝ) * (q ^ (2 * B.card - 3) * q) := by ring
    have hrow : ∀ u ∈ B,
        ∑ v ∈ B.erase u, (μ.real (A u ∩ A v) - μ.real (A u) * μ.real (A v)) ≤
          (B.card : ℝ) * (2 * (p : ℝ) * (q ^ (B.card - 1)) ^ 2) := fun u hu ↦ by
      calc ∑ v ∈ B.erase u, (μ.real (A u ∩ A v) - μ.real (A u) * μ.real (A v))
          ≤ ∑ _v ∈ B.erase u, (2 * (p : ℝ) * (q ^ (B.card - 1)) ^ 2) :=
            Finset.sum_le_sum (hpair u hu)
        _ ≤ ∑ _v ∈ B, (2 * (p : ℝ) * (q ^ (B.card - 1)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u B) fun _ _ _ ↦
              mul_nonneg (mul_nonneg (by norm_num) hp0) (sq_nonneg _)
        _ = (B.card : ℝ) * (2 * (p : ℝ) * (q ^ (B.card - 1)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_u : ∑ u ∈ B, μ.real (A u) = (B.card : ℝ) * q ^ (B.card - 1) := by
      rw [Finset.sum_congr rfl fun u hu ↦ probReal_isolatedInPartEvent hu p,
        Finset.sum_const, nsmul_eq_mul]
    calc ∑ u ∈ B, ∑ v ∈ B.erase u, (μ.real (A u ∩ A v) - μ.real (A u) * μ.real (A v))
        ≤ ∑ _u ∈ B, (B.card : ℝ) * (2 * (p : ℝ) * (q ^ (B.card - 1)) ^ 2) :=
          Finset.sum_le_sum hrow
      _ = 2 * (p : ℝ) * ((B.card : ℝ) * q ^ (B.card - 1)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = 2 * (p : ℝ) * ∑ i ∈ B, μ.real (A i) * ∑ u ∈ B, μ.real (A u) := by
          rw [← hsum_u, sq, Finset.sum_mul]

/-- Chebyshev lower-tail bound for `isolatedInPart B` under `G(V, p)`. -/
theorem probReal_isolatedInPart_le_half {V : Type*} [Countable V] {B : Finset V}
    (hb : 2 ≤ B.card) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) :
    (G(V, p)).real {R | isolatedInPart B R ≤ (∫ R', isolatedInPart B R' ∂G(V, p)) / 2} ≤
      4 / (∫ R, isolatedInPart B R ∂G(V, p)) + 8 * (p : ℝ) := by
  let μ : Measure (SimpleGraph V) := G(V, p)
  set E : ℝ := ∫ R, isolatedInPart B R ∂μ
  have hE_eq : E = (B.card : ℝ) * (1 - (p : ℝ)) ^ (B.card - 1) := integral_isolatedInPart B p
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < 1 - (p : ℝ) := by linarith
  have hE_pos : 0 < E := by rw [hE_eq]; exact mul_pos hB_pos (pow_pos hq_pos _)
  have hc_pos : 0 < E / 2 := half_pos hE_pos
  have hY_memLp : MemLp (isolatedInPart B) 2 μ :=
    memLp_finsetSum B fun v _ ↦
      (memLp_const (1 : ℝ)).indicator (measurableSet_isolatedInPartEvent B v).nullMeasurableSet
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_memLp hc_pos
  have hsub : {R : SimpleGraph V | isolatedInPart B R ≤ E / 2} ⊆
      {R : SimpleGraph V | E / 2 ≤ |isolatedInPart B R - μ[isolatedInPart B]|} := by
    intro R (hR : isolatedInPart B R ≤ E / 2)
    have hmean : μ[isolatedInPart B] = E := rfl
    rw [Set.mem_ofPred_eq, hmean, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by linarith))]
    linarith
  have hmeas_le : μ {R : SimpleGraph V | isolatedInPart B R ≤ E / 2} ≤
      ENNReal.ofReal (ProbabilityTheory.variance (isolatedInPart B) μ / (E / 2) ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hreal_le : μ.real {R | isolatedInPart B R ≤ E / 2} ≤
      ProbabilityTheory.variance (isolatedInPart B) μ / (E / 2) ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)))
  have hvar := variance_isolatedInPart_le hb hp
  have hdiv : (E + 2 * (p : ℝ) * E ^ 2) / (E / 2) ^ 2 = 4 / E + 8 * (p : ℝ) := by
    field_simp [hE_pos.ne']
    ring
  exact hreal_le.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq hdiv)

/-- Elementary exponential lower bound `(1 - p) ^ (b - 1) ≥ exp (- n * p - 2 * n * p ^ 2)`
for `0 ≤ p ≤ 1 / 2` and `b ≤ n`. -/
theorem one_sub_pow_ge_exp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) {b n : ℕ} (hbn : b ≤ n) :
    Real.exp (- (n : ℝ) * p - 2 * (n : ℝ) * p ^ 2) ≤ (1 - p) ^ (b - 1) := by
  have hpos : 0 < 1 + p + 2 * p ^ 2 := by positivity
  have hinv : Real.exp (- p - 2 * p ^ 2) ≤ (1 + p + 2 * p ^ 2)⁻¹ := by
    rw [show - p - 2 * p ^ 2 = -(p + 2 * p ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (p + 2 * p ^ 2)])
  have hpoly : (1 + p + 2 * p ^ 2)⁻¹ ≤ 1 - p := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    have hprod : (1 + p + 2 * p ^ 2) * (1 - p) = 1 + p ^ 2 * (1 - 2 * p) := by ring
    linarith [mul_nonneg (sq_nonneg p) (show 0 ≤ 1 - 2 * p by linarith)]
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le (hinv.trans hpoly) (b - 1)
  rw [← Real.exp_nat_mul] at hpow
  have hbn_sub : ((b - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le_of_le_add (by omega))
  have hexp_le : - (n : ℝ) * p - 2 * (n : ℝ) * p ^ 2 ≤
      ((b - 1 : ℕ) : ℝ) * (- p - 2 * p ^ 2) := by
    rw [show - (n : ℝ) * p - 2 * (n : ℝ) * p ^ 2 = (n : ℝ) * (- p - 2 * p ^ 2) by ring]
    exact mul_le_mul_of_nonpos_right hbn_sub (by nlinarith [sq_nonneg p])
  exact (Real.exp_le_exp.mpr hexp_le).trans hpow

/-- Exponential lower bound on `E[Y] / |A|` when `(p : ℝ) = (1 - η) * log (1 / α) / n`
and `(p : ℝ) ≤ 1 / 2`. -/
theorem integral_isolatedInPart_div_ge {V : Type*} [Countable V] (A B : Finset V) {n : ℕ}
    (hbn : B.card ≤ n) {α η : ℝ} (hα : 0 < α) {p : unitInterval}
    (hp_eq : (p : ℝ) = (1 - η) * Real.log (1 / α) / n) (hp1 : (p : ℝ) ≤ 1 / 2) :
    ((B.card : ℝ) / (A.card : ℝ)) * α ^ (1 - η) * Real.exp (- 2 * (n : ℝ) * (p : ℝ) ^ 2) ≤
      (∫ R, isolatedInPart B R ∂G(V, p)) / (A.card : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hbn)
    simp [isolatedInPart]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow := one_sub_pow_ge_exp (unitInterval.nonneg p) hp1 hbn
    have hlog : - (n : ℝ) * (p : ℝ) = (1 - η) * Real.log α := by
      rw [hp_eq, one_div, Real.log_inv]; field_simp [hn_ne]
    rw [show - (n : ℝ) * (p : ℝ) - 2 * (n : ℝ) * (p : ℝ) ^ 2 =
      Real.log α * (1 - η) + (- 2 * (n : ℝ) * (p : ℝ) ^ 2) by linarith,
      Real.exp_add, ← Real.rpow_def_of_pos hα] at hpow
    rw [integral_isolatedInPart]
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg B.card)) (Nat.cast_nonneg A.card)
    calc ((B.card : ℝ) / (A.card : ℝ)) * α ^ (1 - η) * Real.exp (- 2 * (n : ℝ) * (p : ℝ) ^ 2)
        = (B.card : ℝ) * (α ^ (1 - η) * Real.exp (- 2 * (n : ℝ) * (p : ℝ) ^ 2)) /
            (A.card : ℝ) := by ring
      _ ≤ (B.card : ℝ) * (1 - (p : ℝ)) ^ (B.card - 1) / (A.card : ℝ) := hdiv

end SecondMoment

/-! ### 3. Main bipartite obstruction proposition and intended witness -/

section MainProposition

private lemma exists_subset_univ_card_eq {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, s ⊆ Finset.univ ∧ s.card = k :=
  Finset.exists_subset_card_eq (s := Finset.univ) (by rw [Finset.card_univ]; exact hk)

private noncomputable def cutPartA {V : Type*} [Fintype V] (k : ℕ) (hk : k ≤ Fintype.card V) :
    Finset V := (exists_subset_univ_card_eq hk).choose

private lemma card_cutPartA {V : Type*} [Fintype V] (k : ℕ) (hk : k ≤ Fintype.card V) :
    (cutPartA k hk).card = k := (exists_subset_univ_card_eq hk).choose_spec.2

private noncomputable def cutPartB {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hk : k ≤ Fintype.card V) : Finset V := Finset.univ \ cutPartA k hk

private lemma disjoint_cutPartA_cutPartB {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hk : k ≤ Fintype.card V) : Disjoint (cutPartA k hk) (cutPartB k hk) :=
  disjoint_sdiff_self_right

private lemma union_cutPartA_cutPartB {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hk : k ≤ Fintype.card V) : cutPartA k hk ∪ cutPartB k hk = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

private lemma card_cutPartB {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hk : k ≤ Fintype.card V) : (cutPartB k hk).card = Fintype.card V - k := by
  rw [cutPartB, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_cutPartA]

private lemma eventually_p_le_log_div {α : ℕ → ℝ} (hα_zero : Tendsto α atTop (nhds 0))
    (hαn : Tendsto (fun n ↦ α n * n) atTop atTop) (η : ℝ) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = max 0 ((1 - η) * Real.log (1 / α n) / n)) :
    ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ |1 - η| * Real.log n / n := by
  filter_upwards [hp, eventually_ge_atTop 2, hαn.eventually_ge_atTop 1,
      hα_zero.eventually (gt_mem_nhds one_pos)] with n hpn hn2 hαn1 hα1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hα_pos : 0 < α n := pos_of_mul_pos_left (by linarith) hn_pos.le
  have hlog_le : Real.log (1 / α n) ≤ Real.log n :=
    Real.log_le_log (one_div_pos.mpr hα_pos) ((div_le_iff₀ hα_pos).mpr (by linarith))
  have hlog_nonneg : 0 ≤ Real.log (1 / α n) :=
    Real.log_nonneg ((one_le_div hα_pos).mpr hα1.le)
  rw [hpn]
  refine max_le (div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg hn1)) hn_pos.le) ?_
  calc (1 - η) * Real.log (1 / α n) / n
      ≤ |1 - η| * Real.log (1 / α n) / n := by gcongr; exact le_abs_self _
    _ ≤ |1 - η| * Real.log n / n := by gcongr

private lemma tendsto_p_zero {α : ℕ → ℝ} (hα_zero : Tendsto α atTop (nhds 0))
    (hαn : Tendsto (fun n ↦ α n * n) atTop atTop) (η : ℝ) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = max 0 ((1 - η) * Real.log (1 / α n) / n)) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (nhds 0) := by
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ ↦ |1 - η| * (Real.log n / n)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul h0 :
      Tendsto (fun n : ℕ ↦ |1 - η| * _) atTop (nhds (|1 - η| * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
    (Eventually.of_forall fun n ↦ unitInterval.nonneg (p n)) ?_
  filter_upwards [eventually_p_le_log_div hα_zero hαn η p hp] with n hn
  simpa [mul_div_assoc] using hn

private lemma tendsto_n_mul_p_sq_zero {α : ℕ → ℝ} (hα_zero : Tendsto α atTop (nhds 0))
    (hαn : Tendsto (fun n ↦ α n * n) atTop atTop) (η : ℝ) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = max 0 ((1 - η) * Real.log (1 / α n) / n)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (nhds 0) := by
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hlog2_div :
      Tendsto (fun n : ℕ ↦ |1 - η| ^ 2 * (Real.log n ^ 2 / n)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul h0 :
      Tendsto (fun n : ℕ ↦ |1 - η| ^ 2 * _) atTop (nhds (|1 - η| ^ 2 * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog2_div
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) ?_
  filter_upwards [eventually_p_le_log_div hα_zero hαn η p hp, eventually_ge_atTop 2] with
    n hp_le hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq := pow_le_pow_left₀ (unitInterval.nonneg (p n)) hp_le 2
  calc (n : ℝ) * (p n : ℝ) ^ 2
      ≤ (n : ℝ) * (|1 - η| * Real.log n / n) ^ 2 := mul_le_mul_of_nonneg_left hsq hn_pos.le
    _ = |1 - η| ^ 2 * (Real.log n ^ 2 / n) := by field_simp [hn_pos.ne']

/-- **Bipartite obstruction**: for any `α = o(1)` with `α n * n → ∞` and any fixed `η > 0`,
there is a sequence of `n`-vertex graphs `G n` with minimum degree at least `α n * n` eventually
such that `G n ⊔ R` with `R ~ G(V n, p n)` and `p n = max 0 ((1 - η) log(1 / α n) / n)` is
non-Hamiltonian with probability tending to `1`. -/
theorem bipartite_obstruction {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (hcard : ∀ n, Fintype.card (V n) = n) (α : ℕ → ℝ)
    (hα_zero : Tendsto α atTop (nhds 0))
    (hαn : Tendsto (fun n ↦ α n * n) atTop atTop)
    (η : ℝ) (hη : 0 < η) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = max 0 ((1 - η) * Real.log (1 / α n) / n)) :
    ∃ (G : ∀ n, SimpleGraph (V n)) (_ : ∀ n, DecidableRel (G n).Adj),
      (∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ)) ∧
      Tendsto (fun n ↦
        (G(V n, p n)).real {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian})
        atTop (nhds 1) := by
  let k : ℕ → ℕ := fun n ↦ min n (Nat.ceil (α n * n))
  have hk : ∀ n, k n ≤ Fintype.card (V n) := fun n ↦ by rw [hcard n]; exact Nat.min_le_left _ _
  let A : ∀ n, Finset (V n) := fun n ↦ cutPartA (k n) (hk n)
  let B : ∀ n, Finset (V n) := fun n ↦ cutPartB (k n) (hk n)
  let G : ∀ n, SimpleGraph (V n) := fun n ↦ bipartiteCutGraph (A n) (B n)
  have hparts : ∀ᶠ n in atTop,
      4 ≤ n ∧ 0 < α n ∧ α n < 1 ∧ (A n).card = Nat.ceil (α n * n) ∧
        (B n).card = n - (A n).card ∧ 2 * (A n).card ≤ n ∧
        0 < (A n).card ∧ ((A n).card : ℝ) ≤ 2 * α n * n := by
    filter_upwards [eventually_ge_atTop 4, hαn.eventually_ge_atTop 1,
        hα_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn4 hαn1 hα4
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hα_pos : 0 < α n := pos_of_mul_pos_left (by linarith) hn_pos.le
    have hmul : α n * n < (1 / 4) * n := mul_lt_mul_of_pos_right hα4 hn_pos
    have hceil_le : Nat.ceil (α n * n) ≤ n := Nat.ceil_le.mpr (by linarith)
    have hA_eq : (A n).card = Nat.ceil (α n * n) := by
      dsimp [A, k]; rw [card_cutPartA, Nat.min_eq_right hceil_le]
    have hB_eq : (B n).card = n - (A n).card := by
      dsimp [B]; rw [card_cutPartB, hcard n, card_cutPartA]
    have hA_lt : ((A n).card : ℝ) < α n * n + 1 := by
      rw [hA_eq]; exact Nat.ceil_lt_add_one (by positivity)
    have hn4' : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
    have hA_le_half : 2 * (A n).card ≤ n := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
    have hA_pos : 0 < (A n).card := by rw [hA_eq]; exact Nat.ceil_pos.mpr (by linarith)
    have hA_le_2α : ((A n).card : ℝ) ≤ 2 * α n * n := by
      have h2α : 2 * α n * (n : ℝ) = 2 * (α n * n) := by ring
      linarith
    exact ⟨hn4, hα_pos, by linarith, hA_eq, hB_eq, hA_le_half, hA_pos, hA_le_2α⟩
  refine ⟨G, fun n ↦ instDecidableRelBipartiteCutGraph (A n) (B n), ?_, ?_⟩
  · filter_upwards [hparts] with n ⟨_, _, _, hA_eq, hB_eq, hA_half, _, _⟩
    have hmin_deg := bipartiteCutGraph_minDegree_ge
      (disjoint_cutPartA_cutPartB (k n) (hk n)) (union_cutPartA_cutPartB (k n) (hk n))
    change min (A n).card (B n).card ≤ (G n).minDegree at hmin_deg
    rw [min_eq_left (by omega)] at hmin_deg
    exact (Nat.le_ceil _).trans (hA_eq ▸ Nat.cast_le.mpr hmin_deg)
  · have hp_zero := tendsto_p_zero hα_zero hαn η p hp
    have hnp2_zero := tendsto_n_mul_p_sq_zero hα_zero hαn η p hp
    have hexp_one : Tendsto (fun n : ℕ ↦ Real.exp (- 2 * (n : ℝ) * (p n : ℝ) ^ 2))
        atTop (nhds 1) := by
      have harg : Tendsto (fun n : ℕ ↦ - 2 * (n : ℝ) * (p n : ℝ) ^ 2) atTop (nhds 0) := by
        simpa [mul_assoc] using (tendsto_const_nhds.mul hnp2_zero :
          Tendsto (fun n : ℕ ↦ (-2 : ℝ) * ((n : ℝ) * (p n : ℝ) ^ 2)) atTop (nhds ((-2 : ℝ) * 0)))
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (- 2 * (n : ℝ) * (p n : ℝ) ^ 2))
          atTop (nhds (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp harg
      simpa using hexp
    have hα_pos_ev : ∀ᶠ n in atTop, 0 < α n := hparts.mono fun _ h ↦ h.2.1
    have hinv_top : Tendsto (fun n ↦ (α n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hα_zero, hα_pos_ev⟩)
    let E : ℕ → ℝ := fun n ↦ ∫ R, isolatedInPart (B n) R ∂G(V n, p n)
    have hdiv_ge : ∀ᶠ n in atTop,
        (1 / 4 : ℝ) * (α n)⁻¹ ≤ ((B n).card : ℝ) / ((A n).card : ℝ) := by
      filter_upwards [hparts] with n ⟨_, hα_pos, _, _, hB_eq, hA_half, hA_pos, hA_le⟩
      have hA_pos' : (0 : ℝ) < (A n).card := Nat.cast_pos.mpr hA_pos
      have hB_ge : (n : ℝ) / 2 ≤ ((B n).card : ℝ) := by
        rw [hB_eq, Nat.cast_sub (by omega)]
        have h1 : ((A n).card : ℝ) ≤ (n : ℝ) / 2 := by
          have : ((2 * (A n).card : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hA_half
          push_cast at this; linarith
        linarith
      rw [le_div_iff₀ hA_pos']
      calc (1 / 4 : ℝ) * (α n)⁻¹ * ((A n).card : ℝ)
          ≤ (1 / 4 : ℝ) * (α n)⁻¹ * (2 * α n * n) := by gcongr
        _ = (n : ℝ) / 2 := by field_simp [hα_pos.ne']; norm_num
        _ ≤ ((B n).card : ℝ) := hB_ge
    have hratio_top : Tendsto (fun n ↦ E n / ((A n).card : ℝ)) atTop atTop := by
      rcases le_or_gt 1 η with hη1 | hη1
      · refine tendsto_atTop_mono' atTop ?_
          (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 4 by norm_num) hinv_top)
        filter_upwards [hp, hparts, hdiv_ge] with n hpn ⟨hn4, hα_pos, hα1, _⟩ hdiv
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (1 / α n) := Real.log_pos ((one_lt_div hα_pos).mpr hα1)
        have hp0 : (p n : ℝ) = 0 := by
          rw [hpn]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη1) hlog_pos.le) hn_pos.le)
        have hE_eq : E n = ((B n).card : ℝ) := by
          dsimp [E]; rw [integral_isolatedInPart, hp0, sub_zero, one_pow, mul_one]
        simpa [hE_eq] using hdiv
      · have hrpow_top : Tendsto (fun n ↦ (1 / 8 : ℝ) * (α n) ^ (-η)) atTop atTop :=
          Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
            (((tendsto_rpow_atTop hη).comp hinv_top).congr'
              (hα_pos_ev.mono fun n hα_pos ↦ by
                dsimp; rw [Real.inv_rpow hα_pos.le, ← Real.rpow_neg hα_pos.le]))
        refine tendsto_atTop_mono' atTop ?_ hrpow_top
        filter_upwards [hp, hparts,
            hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
            hexp_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
            hdiv_ge] with n hpn ⟨hn4, hα_pos, hα1, _, hB_eq, _⟩ hp_lt hexp_gt hdiv
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log (1 / α n) := Real.log_pos ((one_lt_div hα_pos).mpr hα1)
        have hp_eq : (p n : ℝ) = (1 - η) * Real.log (1 / α n) / n := by
          rw [hpn]
          exact max_eq_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hη1.le) hlog_pos.le) hn_pos.le)
        have hint_ge := integral_isolatedInPart_div_ge (V := V n) (A n) (B n)
          (hB_eq ▸ Nat.sub_le _ _) hα_pos hp_eq (le_of_lt hp_lt)
        have hcomb : (1 / 4 : ℝ) * (α n)⁻¹ * α n ^ (1 - η) = (1 / 4 : ℝ) * α n ^ (-η) := by
          rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hα_pos,
            show (-1 : ℝ) + (1 - η) = -η by ring]
        calc (1 / 8 : ℝ) * α n ^ (-η)
            = ((1 / 4 : ℝ) * α n ^ (-η)) * (1 / 2) := by ring
          _ ≤ ((1 / 4 : ℝ) * α n ^ (-η)) * Real.exp (- 2 * (n : ℝ) * (p n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hexp_gt)
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hα_pos.le _))
          _ = ((1 / 4 : ℝ) * (α n)⁻¹) * α n ^ (1 - η) *
                Real.exp (- 2 * (n : ℝ) * (p n : ℝ) ^ 2) := by rw [← hcomb]
          _ ≤ ((B n).card : ℝ) / ((A n).card : ℝ) * α n ^ (1 - η) *
                Real.exp (- 2 * (n : ℝ) * (p n : ℝ) ^ 2) := by gcongr
          _ ≤ E n / ((A n).card : ℝ) := hint_ge
    have hE_top : Tendsto E atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hratio_top
      filter_upwards [hparts, hratio_top.eventually_ge_atTop 0] with
        n ⟨_, _, _, _, _, _, hA_pos, _⟩ hrat0
      exact (le_mul_of_one_le_right hrat0 (Nat.one_le_cast.mpr hA_pos)).trans_eq
        (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hA_pos.ne'))
    have herr_zero : Tendsto (fun n ↦ 4 / E n + 8 * (p n : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop hE_top).add (tendsto_const_nhds.mul hp_zero)
    have hlow : ∀ᶠ n in atTop, 1 - (4 / E n + 8 * (p n : ℝ)) ≤
        (G(V n, p n)).real {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian} := by
      filter_upwards [hparts, hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          hratio_top.eventually_gt_atTop 2] with
        n ⟨hn4, _, _, _, hB_eq, hA_half, hA_pos, _⟩ hp_lt hrat2
      have hcheb : (G(V n, p n)).real {R | isolatedInPart (B n) R ≤ E n / 2} ≤
          4 / E n + 8 * (p n : ℝ) :=
        probReal_isolatedInPart_le_half (V := V n) (B := B n) (by omega) (le_of_lt hp_lt)
      have hA_lt_E2 : ((A n).card : ℝ) < E n / 2 := by
        have hmul : 2 * ((A n).card : ℝ) < E n := (lt_div_iff₀ (Nat.cast_pos.mpr hA_pos)).mp hrat2
        linarith
      have hsub : {R : SimpleGraph (V n) | isolatedInPart (B n) R ≤ E n / 2}ᶜ ⊆
          {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian} := by
        intro R hR
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hR
        let decR : DecidableRel R.Adj := Classical.decRel R.Adj
        have hiso := @isolatedInPart_eq_card_filter (V n) (B n) R decR
        have hcard_lt : (A n).card < _ :=
          (Nat.cast_lt (α := ℝ)).mp ((hA_lt_E2.trans hR).trans_eq hiso)
        refine @not_isHamiltonian_sup_of_isolated_in_part (V n) _ _ (by rw [hcard n]; omega)
          (A n) (B n) (disjoint_cutPartA_cutPartB (k n) (hk n))
          (union_cutPartA_cutPartB (k n) (hk n)) R decR ?_
        convert hcard_lt
      have hm_bad : MeasurableSet {R : SimpleGraph (V n) | isolatedInPart (B n) R ≤ E n / 2} :=
        (measurable_isolatedInPart (B n)) measurableSet_Iic
      calc 1 - (4 / E n + 8 * (p n : ℝ))
          ≤ 1 - (G(V n, p n)).real {R | isolatedInPart (B n) R ≤ E n / 2} := by linarith
        _ = (G(V n, p n)).real {R | isolatedInPart (B n) R ≤ E n / 2}ᶜ :=
            (probReal_compl_eq_one_sub hm_bad).symm
        _ ≤ (G(V n, p n)).real {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian} :=
            measureReal_mono hsub (measure_ne_top _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub herr_zero) tendsto_const_nhds hlow
      (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Specialization of `bipartite_obstruction` for `0 < η < 1`, where
`(1 - η) * log (1 / α n) / n` is eventually positive so no `max 0` truncation is needed. -/
theorem bipartite_obstruction_of_lt_one {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (hcard : ∀ n, Fintype.card (V n) = n) (α : ℕ → ℝ)
    (hα_zero : Tendsto α atTop (nhds 0))
    (hαn : Tendsto (fun n ↦ α n * n) atTop atTop)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (p : ℕ → unitInterval)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = (1 - η) * Real.log (1 / α n) / n) :
    ∃ (G : ∀ n, SimpleGraph (V n)) (_ : ∀ n, DecidableRel (G n).Adj),
      (∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ)) ∧
      Tendsto (fun n ↦
        (G(V n, p n)).real {R : SimpleGraph (V n) | ¬ (G n ⊔ R).IsHamiltonian})
        atTop (nhds 1) := by
  refine bipartite_obstruction hcard α hα_zero hαn η hη0 p ?_
  filter_upwards [hp, eventually_ge_atTop 1, hαn.eventually_ge_atTop 1,
      hα_zero.eventually (gt_mem_nhds one_pos)] with n hpn hn1 hαn1 hα1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hα_pos : 0 < α n := pos_of_mul_pos_left (by linarith) hn_pos.le
  have hlog_pos : 0 < Real.log (1 / α n) := Real.log_pos ((one_lt_div hα_pos).mpr hα1)
  rw [hpn, max_eq_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hη1.le) hlog_pos.le) hn_pos.le)]

/-- Concrete non-vacuity witness for `bipartite_obstruction_of_lt_one` on `V n = Fin n`,
`α n = (Real.log (n + 4))⁻¹`, and `η = 1 / 2`. -/
theorem bipartite_obstruction_intended_witness :
    let α : ℕ → ℝ := fun n ↦ (Real.log (n + 4))⁻¹
    let η : ℝ := 1 / 2
    let p : ℕ → unitInterval := fun n ↦
      ⟨max 0 (min 1 ((1 - η) * Real.log (1 / α n) / n)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    (∀ᶠ n in atTop, (p n : ℝ) = (1 - η) * Real.log (1 / α n) / n) ∧
    ∃ (G : ∀ n, SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
      (∀ᶠ n in atTop, α n * n ≤ ((G n).minDegree : ℝ)) ∧
      Tendsto (fun n ↦
        (G(Fin n, p n)).real {R : SimpleGraph (Fin n) | ¬ (G n ⊔ R).IsHamiltonian})
        atTop (nhds 1) := by
  intro α η p
  have hlog_gt1 : ∀ n : ℕ, 1 < Real.log ((n : ℝ) + 4) := fun n ↦ by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hα_zero : Tendsto α atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hadd)
  have hαn : Tendsto (fun n : ℕ ↦ α n * n) atTop atTop := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 4) / (n : ℝ)) atTop (nhds 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-4) 1 one_ne_zero).comp hadd
      exact h0.congr' (Eventually.of_forall fun n ↦ by simp)
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log ((n : ℝ) + 4) / (n : ℝ) :=
      (eventually_ge_atTop 1).mono fun n hn1 ↦
        div_pos (by linarith [hlog_gt1 n]) (Nat.cast_pos.mpr hn1)
    have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlog_div, hpos⟩)
    exact hinv.congr' (Eventually.of_forall fun n ↦ by dsimp [α]; rw [inv_div, div_eq_inv_mul])
  have hp_ev : ∀ᶠ n in atTop, (p n : ℝ) = (1 - η) * Real.log (1 / α n) / n := by
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : 1 < Real.log ((n : ℝ) + 4) := hlog_gt1 n
    have hlog2_pos : 0 < Real.log (Real.log ((n : ℝ) + 4)) := Real.log_pos h1
    have hlog2_le : Real.log (Real.log ((n : ℝ) + 4)) ≤ (n : ℝ) + 4 := by
      linarith [Real.log_le_sub_one_of_pos (x := Real.log ((n : ℝ) + 4)) (by linarith),
        Real.log_le_sub_one_of_pos (x := (n : ℝ) + 4) (by positivity)]
    have hval_nonneg : 0 ≤ (1 - η) * Real.log (1 / α n) / n := by
      dsimp [α, η]; simp only [one_div, inv_inv]; positivity
    have hval_le1 : (1 - η) * Real.log (1 / α n) / n ≤ 1 := by
      dsimp [α, η]; simp only [one_div, inv_inv]; rw [div_le_one hn_pos]
      have hn4' : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
      linarith
    dsimp [p]; rw [min_eq_right hval_le1, max_eq_right hval_nonneg]
  exact ⟨hp_ev, bipartite_obstruction_of_lt_one Fintype.card_fin α hα_zero hαn η
    (by norm_num) (by norm_num) p hp_ev⟩

end MainProposition

end Papers.arxiv_2605_29553
