module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shengbao Wang,
"Dijkstra Is NOT Greedy: A Global-to-Local Proof of Correctness",
arXiv:2610.10596 (v2), https://arxiv.org/abs/2610.10596.
Original paper copyright (c) 2026 Shengbao Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_10596.Preliminaries

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin

/-!
# The Three-Step Exclusion Proof and One-Iteration Correctness

Formalization of Section 3 (A Global-to-Local Proof by Three-Step Exclusion, Subsections 3.1–3.2,
Equation `\label{eq:frontier}`, Theorem `\label{thm:iteration}`, and the iteration state update)
plus the Section 2 negative-weight sharpness remark of Shengbao Wang,
*Dijkstra Is NOT Greedy: A Global-to-Local Proof of Correctness*
(`main.tex`, `arXiv:2610.10596v2`):

1. **The global path minimum** (Subsection 3.1): the unsolved path-weight set
   `unsolvedPathWeights`, its simple-walk restriction `simpleUnsolvedPathWeights`, reduction of
   global optimality to local endpoint optimality (`global_min_implies_local_min`,
   `global_min_shortestPathDist_eq`), the exclusion principle (`not_global_min_of_addWeight_lt`),
   and the first-step specialization (`first_step_isLeast_unsolvedPathWeights`).
2. **Step 1 — Frontier exclusion** (Subsection 3.2): reduction of any walk (and any vertex-simple
   walk) to an unsolved vertex to a frontier-entry prefix (`step1_frontier_exclusion_le`,
   `step1_frontier_exclusion_simple`), strict exclusion of continuations past the frontier under
   positive weights (`step1_frontier_exclusion_strict`), and equivalence between nonempty frontier
   and reachable unsolved vertices (`nonempty_frontierSet_iff_exists_unsolved_path`).
3. **Step 2 — Relaxation exclusion** (Subsection 3.2, Equation `\label{eq:frontier}`): the
   frontier candidate label `frontierDist`, optimal-prefix replacement (`step2_optimal_prefix_le`,
   `step2_optimal_prefix_lt`), and same-endpoint minimization (`step2_relaxation_exclusion_le`).
4. **Step 3 — Global minimum extraction and iteration correctness** (Subsection 3.2,
   Theorem `\label{thm:iteration}`): the four-step inequality chain (`step3_inequality_chain`),
   global lower bound (`step3_global_lower_bound`), realization by a simple path
   (`step3_exists_solved_prefix_simple_path`, `step3_global_min_eq_frontier_min`), one-iteration
   correctness (`frontierDist_eq_shortestPathDist_of_pos`,
   `frontierDist_eq_shortestPathDist_of_nonneg`, `exists_frontier_min_eq_shortestPathDist_of_pos`),
   and state transition (`unsolvedSet_insert`, `solved_invariant_insert`).
5. **Non-vacuity and negative-weight sharpness**: `finThreeStep_exclusion_witness` and
   `finThreeNegEdge_frontierDist_ne_shortestPathDist`.

## Main declarations
- `unsolvedPathWeights`, `unsolvedPathWeights_def`, `mem_unsolvedPathWeights_iff`,
  `simpleUnsolvedPathWeights`, `simpleUnsolvedPathWeights_def`,
  `mem_simpleUnsolvedPathWeights_iff`, `simpleUnsolvedPathWeights_subset_unsolvedPathWeights`,
  `isLeast_simpleUnsolvedPathWeights_iff`, `isLeast_simpleUnsolvedPathWeights_iff_of_nonneg`,
  `global_min_implies_local_min`, `global_min_implies_isLeast_local`,
  `global_min_shortestPathDist_eq`, `not_global_min_of_addWeight_lt`,
  `not_forall_le_of_addWeight_lt`, `first_step_isLeast_unsolvedPathWeights`.
- `nonempty_frontierSet_iff_exists_unsolved_path`, `step1_frontier_exclusion_le`,
  `step1_frontier_exclusion_simple`, `step1_frontier_exclusion_strict`.
- `frontierDist`, `frontierDist_def`, `frontierDist_le_add`, `le_frontierDist_iff`,
  `frontierDist_eq_top_iff`, `frontierDist_eq_top_of_mem_invisibleSet`,
  `frontierDist_ne_top_of_mem_frontierSet`, `exists_mem_add_eq_frontierDist`,
  `step2_optimal_prefix_lt`, `step2_optimal_prefix_le`, `step2_relaxation_exclusion_le`.
- `unsolvedSet_insert`, `step3_exists_solved_prefix_simple_path`, `step3_inequality_chain`,
  `step3_global_lower_bound`, `step3_global_min_eq_frontier_min`,
  `frontierDist_eq_shortestPathDist_of_nonneg`, `frontierDist_eq_shortestPathDist_of_pos`,
  `exists_frontier_min_eq_shortestPathDist_of_pos`, `solved_invariant_insert`,
  `finThreeStep_exclusion_witness`, `finThreeNegEdgeQuiver`, `finThreeNegEdgeWeight`,
  `finThreeNegEdge_frontierDist_ne_shortestPathDist`.

## Source correspondence
In `main.tex` (`arXiv:2610.10596v2`):
- Section 2 (`\label{sec:prelim}`), negative-weight remark:
  `finThreeNegEdge_frontierDist_ne_shortestPathDist`.
- Section 3 (`\label{sec:principle}`, `\label{sec:proof}`), Subsection 3.1:
  `unsolvedPathWeights`, `simpleUnsolvedPathWeights`, `isLeast_simpleUnsolvedPathWeights_iff`,
  `global_min_implies_local_min`, `global_min_shortestPathDist_eq`,
  `not_global_min_of_addWeight_lt`, `first_step_isLeast_unsolvedPathWeights`.
- Subsection 3.2, Step 1 (Frontier exclusion): `step1_frontier_exclusion_le`,
  `step1_frontier_exclusion_simple`, `step1_frontier_exclusion_strict`,
  `nonempty_frontierSet_iff_exists_unsolved_path`.
- Subsection 3.2, Step 2 (Relaxation exclusion, Equation `\label{eq:frontier}`): `frontierDist`,
  `frontierDist_le_add`, `exists_mem_add_eq_frontierDist`, `step2_optimal_prefix_le`,
  `step2_optimal_prefix_lt`, `step2_relaxation_exclusion_le`.
- Subsection 3.2, Step 3 (Global minimum extraction), Theorem 1 (`\label{thm:iteration}`), and
  state update: `step3_inequality_chain`, `step3_global_lower_bound`,
  `step3_exists_solved_prefix_simple_path`, `step3_global_min_eq_frontier_min`,
  `frontierDist_eq_shortestPathDist_of_pos`, `frontierDist_eq_shortestPathDist_of_nonneg`,
  `exists_frontier_min_eq_shortestPathDist_of_pos`, `unsolvedSet_insert`,
  `solved_invariant_insert`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_10596

open Quiver

/-! ### Global Path Minimum and Exclusion Principle -/

section GlobalPathMinimum

variable {V : Type*} [Quiver V] {K : Type*}

section PathWeightSet

variable [AddMonoid K]

/-- Set of additive weights of all walks from `s` ending at some unsolved vertex
`u ∈ unsolvedSet S`. -/
def unsolvedPathWeights [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (S : Finset V) : Set K :=
  {L : K | ∃ u ∈ unsolvedSet S, ∃ p : Path s u, p.addWeight w = L}

/-- Definitional formula for `unsolvedPathWeights`. -/
lemma unsolvedPathWeights_def [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (S : Finset V) :
    unsolvedPathWeights w s S =
      {L : K | ∃ u ∈ unsolvedSet S, ∃ p : Path s u, p.addWeight w = L} := by rfl

/-- Membership characterization for `unsolvedPathWeights`. -/
@[simp, grind =] lemma mem_unsolvedPathWeights_iff [Fintype V]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {S : Finset V} {L : K} :
    L ∈ unsolvedPathWeights w s S ↔ ∃ u ∈ unsolvedSet S, ∃ p : Path s u, p.addWeight w = L := by
  rfl

/-- Set of additive weights of all vertex-simple walks from `s` to vertices in `unsolvedSet S`. -/
def simpleUnsolvedPathWeights [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (S : Finset V) : Set K :=
  {L : K | ∃ u ∈ unsolvedSet S, ∃ p : Path s u, p.vertices.Nodup ∧ p.addWeight w = L}

/-- Definitional formula for `simpleUnsolvedPathWeights`. -/
lemma simpleUnsolvedPathWeights_def [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V)
    (S : Finset V) :
    simpleUnsolvedPathWeights w s S =
      {L : K | ∃ u ∈ unsolvedSet S, ∃ p : Path s u, p.vertices.Nodup ∧ p.addWeight w = L} := by rfl

/-- Membership characterization for `simpleUnsolvedPathWeights`. -/
@[simp, grind =] lemma mem_simpleUnsolvedPathWeights_iff [Fintype V]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {s : V} {S : Finset V} {L : K} :
    L ∈ simpleUnsolvedPathWeights w s S ↔
      ∃ u ∈ unsolvedSet S, ∃ p : Path s u, p.vertices.Nodup ∧ p.addWeight w = L := by rfl

/-- Every simple unsolved path weight is an unsolved path weight. -/
theorem simpleUnsolvedPathWeights_subset_unsolvedPathWeights [Fintype V]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (S : Finset V) :
    simpleUnsolvedPathWeights w s S ⊆ unsolvedPathWeights w s S :=
  fun _ ⟨u, hu, p, _, hp⟩ ↦ ⟨u, hu, p, hp⟩

/-- A walk minimizing `addWeight w` across all unsolved endpoints also minimizes `addWeight w`
among all walks to its own endpoint `ustar`. -/
theorem global_min_implies_local_min [Fintype V] [LE K] {w : ∀ {a b : V}, (a ⟶ b) → K}
    {s ustar : V} {S : Finset V} (hustar : ustar ∈ unsolvedSet S) (pstar : Path s ustar)
    (hmin : ∀ u ∈ unsolvedSet S, ∀ q : Path s u, pstar.addWeight w ≤ q.addWeight w) :
    ∀ q : Path s ustar, pstar.addWeight w ≤ q.addWeight w :=
  hmin ustar hustar

/-- A walk minimizing `addWeight w` across all unsolved endpoints yields `IsLeast` for the range
of walk weights to its own endpoint `ustar`. -/
theorem global_min_implies_isLeast_local [Fintype V] [LE K] {w : ∀ {a b : V}, (a ⟶ b) → K}
    {s ustar : V} {S : Finset V} (hustar : ustar ∈ unsolvedSet S) (pstar : Path s ustar)
    (hmin : ∀ u ∈ unsolvedSet S, ∀ q : Path s u, pstar.addWeight w ≤ q.addWeight w) :
    IsLeast (Set.range fun q : Path s ustar ↦ q.addWeight w) (pstar.addWeight w) :=
  ⟨⟨pstar, rfl⟩, by rintro _ ⟨q, rfl⟩; exact global_min_implies_local_min hustar pstar hmin q⟩

/-- A global minimum walk `pstar : Path s ustar` over all unsolved endpoints attains
`shortestPathDist w s ustar`. -/
theorem global_min_shortestPathDist_eq [Fintype V] [PartialOrder K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {s ustar : V} {S : Finset V}
    (hustar : ustar ∈ unsolvedSet S) (pstar : Path s ustar)
    (hmin : ∀ u ∈ unsolvedSet S, ∀ q : Path s u, pstar.addWeight w ≤ q.addWeight w) :
    shortestPathDist w s ustar = ((pstar.addWeight w : K) : WithTop K) := by
  refine shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨pstar, rfl⟩, ?_⟩)
  rintro _ ⟨q, rfl⟩
  exact WithTop.coe_le_coe.mpr (global_min_implies_local_min hustar pstar hmin q)

/-- Exclusion principle (least-element form): any strictly lighter unsolved walk excludes `L` from
being the global minimum in `unsolvedPathWeights w s S`. -/
theorem not_global_min_of_addWeight_lt [Fintype V] [PartialOrder K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {s u₁ : V} {S : Finset V} (hu₁ : u₁ ∈ unsolvedSet S)
    (p₁ : Path s u₁) {L : K} (hlt : p₁.addWeight w < L) :
    ¬ IsLeast (unsolvedPathWeights w s S) L := fun hleast ↦
  not_le_of_gt hlt (hleast.2 (mem_unsolvedPathWeights_iff.mpr ⟨u₁, hu₁, p₁, rfl⟩))

/-- Exclusion principle (walk-comparison form): if `p₁` to an unsolved vertex is strictly lighter
than `p₂`, then `p₂` cannot minimize weight over all unsolved endpoints. -/
theorem not_forall_le_of_addWeight_lt [Fintype V] [PartialOrder K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {s u₁ u₂ : V} {S : Finset V} (hu₁ : u₁ ∈ unsolvedSet S)
    (p₁ : Path s u₁) (p₂ : Path s u₂) (hlt : p₁.addWeight w < p₂.addWeight w) :
    ¬ (∀ u ∈ unsolvedSet S, ∀ q : Path s u, p₂.addWeight w ≤ q.addWeight w) :=
  fun hmin ↦ not_le_of_gt hlt (hmin u₁ hu₁ p₁)

end PathWeightSet

section ConservativeGlobalMin

variable [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Under conservative edge weights, minimizing over simple unsolved walks is equivalent to
minimizing over all unsolved walks. -/
theorem isLeast_simpleUnsolvedPathWeights_iff [Fintype V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hc : IsConservativeWeight w) (s : V) (S : Finset V) (L : K) :
    IsLeast (simpleUnsolvedPathWeights w s S) L ↔ IsLeast (unsolvedPathWeights w s S) L := by
  refine ⟨fun ⟨hmem, hlb⟩ ↦ ⟨simpleUnsolvedPathWeights_subset_unsolvedPathWeights w s S hmem, ?_⟩,
    fun ⟨hmem, hlb⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨u, hu, p, rfl⟩
    obtain ⟨q, hq_nd, -, hq_wt⟩ := hc.exists_nodup_vertices_addWeight_le p
    exact (hlb ⟨u, hu, q, hq_nd, rfl⟩).trans hq_wt
  · obtain ⟨u, hu, p, rfl⟩ := hmem
    obtain ⟨q, hq_nd, -, hq_wt⟩ := hc.exists_nodup_vertices_addWeight_le p
    have hle : p.addWeight w ≤ q.addWeight w := hlb ⟨u, hu, q, rfl⟩
    exact ⟨u, hu, q, hq_nd, le_antisymm hq_wt hle⟩
  · exact fun x hx ↦ hlb (simpleUnsolvedPathWeights_subset_unsolvedPathWeights w s S hx)

/-- Under nonnegative edge weights, minimizing over simple unsolved walks is equivalent to
minimizing over all unsolved walks. -/
theorem isLeast_simpleUnsolvedPathWeights_iff_of_nonneg [Fintype V]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e)
    (s : V) (S : Finset V) (L : K) :
    IsLeast (simpleUnsolvedPathWeights w s S) L ↔ IsLeast (unsolvedPathWeights w s S) L :=
  isLeast_simpleUnsolvedPathWeights_iff (isConservativeWeight_of_nonneg hw) s S L

/-- First-step global optimality in the unsolved path-weight spaces relative to `{s}`: under
nonnegative weights, a minimum-weight outgoing arrow `estar : s ⟶ vstar` (`vstar ≠ s`) attains
the least weight in both `simpleUnsolvedPathWeights w s {s}` and `unsolvedPathWeights w s {s}`. -/
theorem first_step_isLeast_unsolvedPathWeights [Fintype V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {s vstar : V} (hvstar : vstar ≠ s)
    (estar : s ⟶ vstar) (hmin : ∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e) :
    IsLeast (simpleUnsolvedPathWeights w s ({s} : Finset V)) (w estar) ∧
      IsLeast (unsolvedPathWeights w s ({s} : Finset V)) (w estar) := by
  have hmem_uns : vstar ∈ unsolvedSet ({s} : Finset V) :=
    mem_unsolvedSet_iff.mpr (by simpa [Finset.mem_singleton] using hvstar)
  have hleast_all : IsLeast (unsolvedPathWeights w s ({s} : Finset V)) (w estar) := by
    refine ⟨⟨vstar, hmem_uns, estar.toPath, by simp [Hom.toPath]⟩, ?_⟩
    rintro _ ⟨u, hu, p, rfl⟩
    have hu_ne : u ≠ s := by simpa [mem_unsolvedSet_iff, Finset.mem_singleton] using hu
    exact first_step_le_addWeight_of_ne hw estar hmin hu_ne p
  exact ⟨(isLeast_simpleUnsolvedPathWeights_iff_of_nonneg hw s {s} (w estar)).mpr hleast_all,
    hleast_all⟩

end ConservativeGlobalMin

end GlobalPathMinimum

/-! ### Step 1: Frontier Exclusion -/

section Step1FrontierExclusion

variable {V : Type*} [Quiver V]

/-- If every solved vertex in `S` is reachable from `s ∈ S`, then `frontierSet S` is nonempty iff
at least one unsolved vertex is reachable from `s`. -/
theorem nonempty_frontierSet_iff_exists_unsolved_path [Fintype V] {S : Finset V} {s : V}
    (hs : s ∈ S) (hreachS : ∀ x ∈ S, Nonempty (Path s x)) :
    (frontierSet S).Nonempty ↔ ∃ u ∈ unsolvedSet S, Nonempty (Path s u) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨u, hu, ⟨p⟩⟩ ↦ ?_⟩
  · obtain ⟨-, x, hx, ⟨e⟩⟩ := mem_frontierSet_iff.mp hf
    obtain ⟨q⟩ := hreachS x hx
    exact ⟨f, frontierSet_subset_unsolvedSet S hf, ⟨q.cons e⟩⟩
  · obtain ⟨-, f, -, -, -, -, hf, -, -⟩ := path_exists_first_frontier_entry hs hu p
    exact ⟨f, hf⟩

section Step1Weights

variable {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Frontier exclusion (nonnegative form): every walk from `s ∈ S` to `u ∈ unsolvedSet S` has a
first-entry frontier prefix `(q.cons e)` (`q` inside `S`, `e : x ⟶ f` with `f ∈ frontierSet S`)
whose weight lies in `unsolvedPathWeights w s S` and does not exceed `p.addWeight w`. -/
theorem step1_frontier_exclusion_le [Fintype V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {S : Finset V} {s u : V}
    (hs : s ∈ S) (hu : u ∈ unsolvedSet S) (p : Path s u) :
    ∃ (x f : V) (q : Path s x) (e : x ⟶ f) (r : Path f u),
      x ∈ S ∧ f ∈ frontierSet S ∧ (∀ v ∈ q.vertices, v ∈ S) ∧ p = (q.cons e).comp r ∧
        (q.cons e).addWeight w ∈ unsolvedPathWeights w s S ∧
        (q.cons e).addWeight w ≤ p.addWeight w := by
  obtain ⟨x, f, q, e, r, hx, hf, hq, hp⟩ := path_exists_first_frontier_entry hs hu p
  refine ⟨x, f, q, e, r, hx, hf, hq, hp,
    mem_unsolvedPathWeights_iff.mpr ⟨f, frontierSet_subset_unsolvedSet S hf, q.cons e, rfl⟩, ?_⟩
  rw [hp]
  exact path_addWeight_le_addWeight_comp_of_nonneg hw (q.cons e) r

/-- Frontier exclusion for vertex-simple walks: if `p : Path s u` is vertex-simple, then its
first-entry frontier prefix `q.cons e` is also vertex-simple, its weight lies in
`simpleUnsolvedPathWeights w s S`, and `(q.cons e).addWeight w ≤ p.addWeight w`. -/
theorem step1_frontier_exclusion_simple [Fintype V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {S : Finset V} {s u : V}
    (hs : s ∈ S) (hu : u ∈ unsolvedSet S) (p : Path s u) (hp_nd : p.vertices.Nodup) :
    ∃ (x f : V) (q : Path s x) (e : x ⟶ f) (r : Path f u),
      x ∈ S ∧ f ∈ frontierSet S ∧ (∀ v ∈ q.vertices, v ∈ S) ∧ p = (q.cons e).comp r ∧
        (q.cons e).vertices.Nodup ∧
        (q.cons e).addWeight w ∈ simpleUnsolvedPathWeights w s S ∧
        (q.cons e).addWeight w ≤ p.addWeight w := by
  obtain ⟨x, f, q, e, r, hx, hf, hq, hp, -, hle⟩ := step1_frontier_exclusion_le hw hs hu p
  have hpre_nd : (q.cons e).vertices.Nodup := path_nodup_vertices_left_of_comp (hp ▸ hp_nd)
  exact ⟨x, f, q, e, r, hx, hf, hq, hp, hpre_nd,
    mem_simpleUnsolvedPathWeights_iff.mpr
      ⟨f, frontierSet_subset_unsolvedSet S hf, q.cons e, hpre_nd, rfl⟩, hle⟩

/-- Frontier exclusion (strict positive-weight form): any walk continuing past its first frontier
entry `f ∈ frontierSet S` (`0 < r.length`) is strictly heavier than its frontier prefix
`(q.cons e)` and cannot attain the global minimum in `unsolvedPathWeights w s S`. -/
theorem step1_frontier_exclusion_strict [Fintype V] [AddLeftStrictMono K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e)
    {S : Finset V} {s x f u : V} {q : Path s x} {e : x ⟶ f} {r : Path f u} {p : Path s u}
    (hf : f ∈ frontierSet S) (hp : p = (q.cons e).comp r) (hr : 0 < r.length) :
    (q.cons e).addWeight w < p.addWeight w ∧
      ¬ IsLeast (unsolvedPathWeights w s S) (p.addWeight w) := by
  have hlt : (q.cons e).addWeight w < p.addWeight w := by
    rw [hp]
    exact path_addWeight_lt_addWeight_comp_of_length_pos hw (q.cons e) r hr
  exact ⟨hlt, not_global_min_of_addWeight_lt (frontierSet_subset_unsolvedSet S hf) (q.cons e) hlt⟩

end Step1Weights

end Step1FrontierExclusion

/-! ### Step 2: Relaxation Exclusion -/

section Step2RelaxationExclusion

variable {V : Type*} [Quiver V] {K : Type*}

/-- Frontier candidate label: the infimum in `WithTop K` of `d x + w e` over all solved
predecessors `x ∈ S` and boundary arrows `e : x ⟶ f` (equal to `⊤` when `f` has no incoming
arrows from `S`). -/
noncomputable def frontierDist [∀ a b : V, Fintype (a ⟶ b)] [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K) (S : Finset V) (f : V) : WithTop K :=
  S.inf fun x ↦ Finset.univ.inf fun e : x ⟶ f ↦ ((d x + w e : K) : WithTop K)

/-- Definitional formula for `frontierDist`. -/
lemma frontierDist_def [∀ a b : V, Fintype (a ⟶ b)] [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K) (S : Finset V) (f : V) :
    frontierDist w d S f =
      S.inf fun x ↦ Finset.univ.inf fun e : x ⟶ f ↦ ((d x + w e : K) : WithTop K) := by rfl

section FrontierDistAPI

variable [∀ a b : V, Fintype (a ⟶ b)] [Add K] [LinearOrder K]

/-- Every boundary arrow `e : x ⟶ f` with `x ∈ S` gives an upper bound `d x + w e` on
`frontierDist w d S f`. -/
theorem frontierDist_le_add (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K) (S : Finset V)
    {x f : V} (hx : x ∈ S) (e : x ⟶ f) :
    frontierDist w d S f ≤ ((d x + w e : K) : WithTop K) := by
  rw [frontierDist_def]
  exact (Finset.inf_le hx).trans (Finset.inf_le (Finset.mem_univ e))

/-- Greatest-lower-bound characterization of `frontierDist w d S f`. -/
theorem le_frontierDist_iff (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K) (S : Finset V)
    {f : V} {y : WithTop K} :
    y ≤ frontierDist w d S f ↔ ∀ x ∈ S, ∀ e : x ⟶ f, y ≤ ((d x + w e : K) : WithTop K) := by
  rw [frontierDist_def]
  simp only [Finset.le_inf_iff, Finset.mem_univ, forall_true_left]

/-- `frontierDist w d S f = ⊤` iff `f` has no incoming arrows from `S`. -/
@[simp, grind =] theorem frontierDist_eq_top_iff (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K)
    (S : Finset V) (f : V) :
    frontierDist w d S f = ⊤ ↔ ∀ x ∈ S, IsEmpty (x ⟶ f) := by
  rw [← top_le_iff, le_frontierDist_iff]
  refine ⟨fun h x hx ↦ ⟨fun e ↦ False.elim (WithTop.coe_ne_top (top_le_iff.mp (h x hx e)))⟩,
    fun h x hx e ↦ False.elim ((h x hx).false e)⟩

/-- Any vertex in `invisibleSet S` has `frontierDist w d S u = ⊤`. -/
theorem frontierDist_eq_top_of_mem_invisibleSet [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K)
    (d : V → K) {S : Finset V} {u : V} (hu : u ∈ invisibleSet S) : frontierDist w d S u = ⊤ :=
  (frontierDist_eq_top_iff w d S u).mpr (mem_invisibleSet_iff.mp hu).2

/-- Any frontier vertex `f ∈ frontierSet S` has a finite (`≠ ⊤`) candidate label
`frontierDist w d S f`. -/
theorem frontierDist_ne_top_of_mem_frontierSet [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K)
    (d : V → K) {S : Finset V} {f : V} (hf : f ∈ frontierSet S) : frontierDist w d S f ≠ ⊤ := by
  rw [ne_eq, frontierDist_eq_top_iff]
  obtain ⟨-, x, hx, ⟨e⟩⟩ := mem_frontierSet_iff.mp hf
  exact fun hall ↦ (hall x hx).false e

/-- For every `f ∈ frontierSet S`, `frontierDist w d S f` is attained by some `x ∈ S` and
`e : x ⟶ f`. -/
theorem exists_mem_add_eq_frontierDist [Fintype V] (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K)
    (S : Finset V) {f : V} (hf : f ∈ frontierSet S) :
    ∃ x ∈ S, ∃ e : x ⟶ f, frontierDist w d S f = ((d x + w e : K) : WithTop K) := by
  obtain ⟨-, x₀, hx₀, -⟩ := mem_frontierSet_iff.mp hf
  obtain ⟨x, hx, hx_eq⟩ := Finset.exists_mem_eq_inf S ⟨x₀, hx₀⟩
    fun y ↦ Finset.univ.inf fun e : y ⟶ f ↦ ((d y + w e : K) : WithTop K)
  have hne_top : frontierDist w d S f ≠ ⊤ := frontierDist_ne_top_of_mem_frontierSet w d hf
  rw [frontierDist_def, hx_eq] at hne_top
  have he_ne : (Finset.univ : Finset (x ⟶ f)).Nonempty := by
    by_contra hemp
    exact hne_top (by rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty])
  obtain ⟨e, -, he_eq⟩ := Finset.exists_mem_eq_inf Finset.univ he_ne
    fun e : x ⟶ f ↦ ((d x + w e : K) : WithTop K)
  exact ⟨x, hx, e, by rw [frontierDist_def, hx_eq, he_eq]⟩

end FrontierDistAPI

private lemma le_addWeight_of_coe_eq_shortestPathDist [AddMonoid K] [PartialOrder K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {s x : V} {k : K}
    (hk : ((k : K) : WithTop K) = shortestPathDist w s x) (q : Path s x) :
    k ≤ q.addWeight w := by
  have hne : shortestPathDist w s x ≠ ⊤ := hk ▸ WithTop.coe_ne_top
  rw [shortestPathDist_def] at hne
  classical
  split_ifs at hne with hex
  · have hle : ((k : K) : WithTop K) ≤ ((q.addWeight w : K) : WithTop K) := by
      rw [hk]
      exact (isGLB_shortestPathDist_of_exists hex).1 ⟨q, rfl⟩
    exact WithTop.coe_le_coe.mp hle
  · exact absurd rfl hne

/-- Optimal-prefix replacement (strict form): any strictly suboptimal prefix `q : Path s x`
(`d x < q.addWeight w`) yields a strictly inferior frontier extension `q.cons e`. -/
theorem step2_optimal_prefix_lt [AddCommMonoid K] [PartialOrder K] [AddLeftStrictMono K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {d : V → K} {s x f : V} {q : Path s x}
    (hlt : d x < q.addWeight w) (e : x ⟶ f) :
    d x + w e < (q.cons e).addWeight w := by
  rw [Path.addWeight_cons]
  exact add_lt_add_left hlt (w e)

section Step2Weights

variable [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Optimal-prefix replacement (weak form): if `d x` equals `shortestPathDist w s x`, any prefix
`q : Path s x` has `d x ≤ q.addWeight w` and `d x + w e ≤ (q.cons e).addWeight w`. -/
theorem step2_optimal_prefix_le {w : ∀ {a b : V}, (a ⟶ b) → K} {d : V → K} {s x f : V}
    (hdx : ((d x : K) : WithTop K) = shortestPathDist w s x) (q : Path s x) (e : x ⟶ f) :
    d x ≤ q.addWeight w ∧ d x + w e ≤ (q.cons e).addWeight w := by
  have hle : d x ≤ q.addWeight w := le_addWeight_of_coe_eq_shortestPathDist hdx q
  exact ⟨hle, by rw [Path.addWeight_cons]; exact add_le_add_left hle (w e)⟩

end Step2Weights

/-- Relaxation exclusion: for `x ∈ S` with `d x = shortestPathDist w s x` and any boundary
extension `q.cons e` (`q : Path s x`, `e : x ⟶ f`), the frontier candidate `frontierDist w d S f`
bounds `d x + w e` from below, which in turn bounds `(q.cons e).addWeight w` from below. -/
theorem step2_relaxation_exclusion_le [∀ a b : V, Fintype (a ⟶ b)]
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {d : V → K} {S : Finset V} {s x f : V}
    (hx : x ∈ S) (hdx : ((d x : K) : WithTop K) = shortestPathDist w s x)
    (q : Path s x) (e : x ⟶ f) :
    frontierDist w d S f ≤ ((d x + w e : K) : WithTop K) ∧
      ((d x + w e : K) : WithTop K) ≤ (((q.cons e).addWeight w : K) : WithTop K) :=
  ⟨frontierDist_le_add w d S hx e,
    WithTop.coe_le_coe.mpr (step2_optimal_prefix_le hdx q e).2⟩

end Step2RelaxationExclusion

/-! ### Step 3: Global Minimum Extraction and One-Iteration Correctness -/

section Step3AndIteration

variable {V : Type*}

/-- State update for the unsolved set upon settling `fstar`:
`unsolvedSet (insert fstar S) = unsolvedSet S \ {fstar}`. -/
theorem unsolvedSet_insert [Fintype V] [DecidableEq V] (S : Finset V) (fstar : V) :
    unsolvedSet (insert fstar S) = unsolvedSet S \ {fstar} := by
  ext v
  simp only [mem_unsolvedSet_iff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  tauto

section Extraction

variable [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
variable {K : Type*}

/-- Realization by an `S`-internal prefix plus a boundary arrow: if every `x ∈ S` has an
`S`-internal simple walk of weight `d x`, then `frontierDist w d S fstar` for
`fstar ∈ frontierSet S` is attained by a simple walk `pstar : Path s fstar` with all vertices in
`insert fstar S`. -/
theorem step3_exists_solved_prefix_simple_path [AddMonoid K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K) {S : Finset V} {s fstar : V}
    (hfstar : fstar ∈ frontierSet S)
    (hpaths : ∀ x ∈ S, ∃ qx : Path s x,
      qx.vertices.Nodup ∧ (∀ v ∈ qx.vertices, v ∈ S) ∧ qx.addWeight w = d x) :
    ∃ pstar : Path s fstar, pstar.vertices.Nodup ∧
      (∀ v ∈ pstar.vertices, v = fstar ∨ v ∈ S) ∧
      ((pstar.addWeight w : K) : WithTop K) = frontierDist w d S fstar := by
  obtain ⟨x, hx, e, hfd⟩ := exists_mem_add_eq_frontierDist w d S hfstar
  obtain ⟨qx, hqx_nd, hqx_S, hqx_wt⟩ := hpaths x hx
  have hf_not_S : fstar ∉ S := (mem_frontierSet_iff.mp hfstar).1
  refine ⟨qx.cons e, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨hqx_nd, List.nodup_singleton fstar, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact fun heq ↦ hf_not_S (heq ▸ hqx_S a ha)
  · rcases (Path.mem_vertices_cons qx e).mp hv with hvq | rfl
    · exact Or.inr (hqx_S v hvq)
    · exact Or.inl rfl
  · rw [hfd, Path.addWeight_cons, hqx_wt]

section OrderedExtraction

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Four-step inequality chain for any walk `p = (q.cons e).comp r` crossing the solved boundary
via `x ∈ S`, `e : x ⟶ f`, `f ∈ frontierSet S`: the frontier minimum `frontierDist w d S fstar`
bounds `frontierDist w d S f`, `d x + w e`, `q.addWeight w + w e`, and `p.addWeight w`. -/
theorem step3_inequality_chain {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f)
    {x f u : V} (hx : x ∈ S) (hf : f ∈ frontierSet S)
    (q : Path s x) (e : x ⟶ f) (r : Path f u) {p : Path s u} (hp : p = (q.cons e).comp r) :
    frontierDist w d S fstar ≤ frontierDist w d S f ∧
      frontierDist w d S f ≤ ((d x + w e : K) : WithTop K) ∧
      ((d x + w e : K) : WithTop K) ≤ ((q.addWeight w + w e : K) : WithTop K) ∧
      ((q.addWeight w + w e : K) : WithTop K) ≤ ((p.addWeight w : K) : WithTop K) ∧
      frontierDist w d S fstar ≤ ((p.addWeight w : K) : WithTop K) := by
  have h1 : frontierDist w d S fstar ≤ frontierDist w d S f := hmin f hf
  have h2 : frontierDist w d S f ≤ ((d x + w e : K) : WithTop K) :=
    frontierDist_le_add w d S hx e
  have h3 : ((d x + w e : K) : WithTop K) ≤ ((q.addWeight w + w e : K) : WithTop K) := by
    rw [← Path.addWeight_cons w q e]
    exact WithTop.coe_le_coe.mpr (step2_optimal_prefix_le (hd x hx) q e).2
  have h4 : ((q.addWeight w + w e : K) : WithTop K) ≤ ((p.addWeight w : K) : WithTop K) := by
    rw [hp, ← Path.addWeight_cons w q e]
    exact WithTop.coe_le_coe.mpr (path_addWeight_le_addWeight_comp_of_nonneg hw (q.cons e) r)
  exact ⟨h1, h2, h3, h4, h1.trans (h2.trans (h3.trans h4))⟩

/-- Global lower bound: `frontierDist w d S fstar` is a lower bound on the weight of every walk
from `s ∈ S` to any unsolved vertex `u ∈ unsolvedSet S`. -/
theorem step3_global_lower_bound {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f)
    {u : V} (hu : u ∈ unsolvedSet S) (p : Path s u) :
    frontierDist w d S fstar ≤ ((p.addWeight w : K) : WithTop K) := by
  obtain ⟨x, f, q, e, r, hx, hf, -, hp⟩ := path_exists_first_frontier_entry hs hu p
  exact (step3_inequality_chain hw hd hmin hx hf q e r hp).2.2.2.2

/-- Global minimum equals frontier minimum: under nonnegative weights, the frontier minimum
`frontierDist w d S fstar` is attained by a vertex-simple walk `pstar : Path s fstar` that
minimizes `simpleUnsolvedPathWeights w s S`, `unsolvedPathWeights w s S`, and `frontierDist w d S`
over `frontierSet S`. -/
theorem step3_global_min_eq_frontier_min {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hfstar : fstar ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f) :
    ∃ pstar : Path s fstar, pstar.vertices.Nodup ∧
      ((pstar.addWeight w : K) : WithTop K) = frontierDist w d S fstar ∧
      IsLeast (simpleUnsolvedPathWeights w s S) (pstar.addWeight w) ∧
      IsLeast (unsolvedPathWeights w s S) (pstar.addWeight w) ∧
      IsLeast (frontierDist w d S '' (frontierSet S : Set V)) (frontierDist w d S fstar) := by
  obtain ⟨x, hx, e, hfd⟩ := exists_mem_add_eq_frontierDist w d S hfstar
  have hc : IsConservativeWeight w := isConservativeWeight_of_nonneg hw
  have hne_top : shortestPathDist w s x ≠ ⊤ := hd x hx ▸ WithTop.coe_ne_top
  have hreach : Nonempty (Path s x) := hc.shortestPathDist_ne_top_iff.mp hne_top
  obtain ⟨qx, -, -, hqx_eq⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
  have hqx_wt : qx.addWeight w = d x := WithTop.coe_inj.mp (hqx_eq.trans (hd x hx).symm)
  obtain ⟨pstar, hpstar_nd, -, hpstar_le⟩ := hc.exists_nodup_vertices_addWeight_le (qx.cons e)
  have hpstar_ub : ((pstar.addWeight w : K) : WithTop K) ≤ frontierDist w d S fstar := by
    calc ((pstar.addWeight w : K) : WithTop K) ≤ (((qx.cons e).addWeight w : K) : WithTop K) :=
        WithTop.coe_le_coe.mpr hpstar_le
      _ = ((d x + w e : K) : WithTop K) := by rw [Path.addWeight_cons, hqx_wt]
      _ = frontierDist w d S fstar := hfd.symm
  have hpstar_lb : frontierDist w d S fstar ≤ ((pstar.addWeight w : K) : WithTop K) :=
    step3_global_lower_bound hw hs hd hmin (frontierSet_subset_unsolvedSet S hfstar) pstar
  have hpstar_eq : ((pstar.addWeight w : K) : WithTop K) = frontierDist w d S fstar :=
    le_antisymm hpstar_ub hpstar_lb
  have hleast_all : IsLeast (unsolvedPathWeights w s S) (pstar.addWeight w) := by
    refine ⟨⟨fstar, frontierSet_subset_unsolvedSet S hfstar, pstar, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, p, rfl⟩
    exact WithTop.coe_le_coe.mp (hpstar_eq.symm ▸ step3_global_lower_bound hw hs hd hmin hu p)
  have hleast_simple : IsLeast (simpleUnsolvedPathWeights w s S) (pstar.addWeight w) :=
    (isLeast_simpleUnsolvedPathWeights_iff_of_nonneg hw s S (pstar.addWeight w)).mpr hleast_all
  refine ⟨pstar, hpstar_nd, hpstar_eq, hleast_simple, hleast_all, ?_⟩
  refine ⟨⟨fstar, Finset.mem_coe.mpr hfstar, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hmin f (Finset.mem_coe.mp hf)

/-- Correctness of one iteration under nonnegative weights: if `d x` agrees with
`shortestPathDist w s x` on `S`, `s ∈ S`, and `fstar ∈ frontierSet S` minimizes `frontierDist w d S`
over `frontierSet S`, then `frontierDist w d S fstar = shortestPathDist w s fstar`. -/
theorem frontierDist_eq_shortestPathDist_of_nonneg {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hfstar : fstar ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f) :
    frontierDist w d S fstar = shortestPathDist w s fstar := by
  obtain ⟨pstar, -, hpstar_eq, -, hpstar_least, -⟩ :=
    step3_global_min_eq_frontier_min hw hs hd hfstar hmin
  have hsp := global_min_shortestPathDist_eq (frontierSet_subset_unsolvedSet S hfstar) pstar
    fun u hu q ↦ hpstar_least.2 ⟨u, hu, q, rfl⟩
  exact hpstar_eq.symm.trans hsp.symm

/-- Correctness of one iteration under strictly positive weights: any `fstar ∈ frontierSet S`
minimizing `frontierDist w d S` over `frontierSet S` satisfies
`frontierDist w d S fstar = shortestPathDist w s fstar`. -/
theorem frontierDist_eq_shortestPathDist_of_pos {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hfstar : fstar ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f) :
    frontierDist w d S fstar = shortestPathDist w s fstar :=
  frontierDist_eq_shortestPathDist_of_nonneg (fun _ _ e ↦ (hw e).le) hs hd hfstar hmin

/-- Existence and correctness of a frontier minimizer under strictly positive weights when at
least one unsolved vertex is reachable: there exists `fstar ∈ frontierSet S` minimizing
`frontierDist w d S` over `frontierSet S`, and every such minimizer attains
`shortestPathDist w s fstar`. -/
theorem exists_frontier_min_eq_shortestPathDist_of_pos {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e) {d : V → K} {S : Finset V} {s : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hreach : ∃ u ∈ unsolvedSet S, Nonempty (Path s u)) :
    (∃ fstar ∈ frontierSet S,
      ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f) ∧
    (∀ fstar ∈ frontierSet S,
      (∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f) →
      frontierDist w d S fstar = shortestPathDist w s fstar) := by
  have hc : IsConservativeWeight w := isConservativeWeight_of_nonneg fun _ _ e ↦ (hw e).le
  have hreachS : ∀ x ∈ S, Nonempty (Path s x) := fun x hx ↦
    hc.shortestPathDist_ne_top_iff.mp (hd x hx ▸ WithTop.coe_ne_top)
  have hne : (frontierSet S).Nonempty :=
    (nonempty_frontierSet_iff_exists_unsolved_path hs hreachS).mpr hreach
  obtain ⟨fstar, hfstar, hmin⟩ := Finset.exists_min_image (frontierSet S) (frontierDist w d S) hne
  exact ⟨⟨fstar, hfstar, hmin⟩,
    fun f hf hfmin ↦ frontierDist_eq_shortestPathDist_of_pos hw hs hd hf hfmin⟩

/-- Iteration invariant preservation: finalizing `dstar = frontierDist w d S fstar` at
`fstar ∈ frontierSet S` preserves both `d x = shortestPathDist w s x` on `insert fstar S` and
existence of internal simple shortest walks of weight `d x` within `insert fstar S`. -/
theorem solved_invariant_insert [DecidableEq V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hfstar : fstar ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f)
    {dstar : K} (hdstar : ((dstar : K) : WithTop K) = frontierDist w d S fstar) :
    (∀ x ∈ insert fstar S,
      ((Function.update d fstar dstar x : K) : WithTop K) = shortestPathDist w s x) ∧
    ((∀ x ∈ S, ∃ qx : Path s x,
        qx.vertices.Nodup ∧ (∀ v ∈ qx.vertices, v ∈ S) ∧ qx.addWeight w = d x) →
      ∀ x ∈ insert fstar S, ∃ qx : Path s x,
        qx.vertices.Nodup ∧ (∀ v ∈ qx.vertices, v ∈ insert fstar S) ∧
          qx.addWeight w = Function.update d fstar dstar x) := by
  have hf_not_S : fstar ∉ S := (mem_frontierSet_iff.mp hfstar).1
  refine ⟨fun x hx ↦ ?_, fun hpaths x hx ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxS
    · rw [Function.update_self, hdstar,
        frontierDist_eq_shortestPathDist_of_nonneg hw hs hd hfstar hmin]
    · have hxne : x ≠ fstar := fun heq ↦ hf_not_S (heq ▸ hxS)
      rw [Function.update_of_ne hxne]
      exact hd x hxS
  · rcases Finset.mem_insert.mp hx with rfl | hxS
    · obtain ⟨pstar, hpstar_nd, hpstar_in, hpstar_eq⟩ :=
        step3_exists_solved_prefix_simple_path w d hfstar hpaths
      refine ⟨pstar, hpstar_nd, fun v hv ↦ ?_, ?_⟩
      · exact Finset.mem_insert.mpr (hpstar_in v hv)
      · rw [Function.update_self]
        exact WithTop.coe_inj.mp (hpstar_eq.trans hdstar.symm)
    · have hxne : x ≠ fstar := fun heq ↦ hf_not_S (heq ▸ hxS)
      obtain ⟨qx, hqx_nd, hqx_S, hqx_wt⟩ := hpaths x hxS
      exact ⟨qx, hqx_nd, fun v hv ↦ Finset.mem_insert_of_mem (hqx_S v hv),
        by rw [Function.update_of_ne hxne, hqx_wt]⟩

end OrderedExtraction

end Extraction

end Step3AndIteration

/-! ### Non-vacuity and Negative-Weight Sharpness Witnesses on `Fin 3` -/

section Witnesses

section FinThreeExclusion

attribute [local instance] finThreeStepQuiver
attribute [local instance] instFintypeFinThreeStepHom

/-- Concrete one-iteration witness on `finThreeStepQuiver`: with `S = {0}`, `d := 0`, and positive
weights `finThreeStepWeight`, `frontierSet S = {1}`, `frontierDist = 2` at `1`, and one-iteration
correctness plus `solved_invariant_insert` settle `1` with updated solved set `{0, 1}` and unsolved
set `{2}`. -/
theorem finThreeStep_exclusion_witness :
    let S : Finset (Fin 3) := {0}
    let d : Fin 3 → ℕ := fun _ ↦ 0
    frontierDist finThreeStepWeight d S 1 = ((2 : ℕ) : WithTop ℕ) ∧
      frontierDist finThreeStepWeight d S 1 = shortestPathDist finThreeStepWeight 0 1 ∧
      unsolvedSet (insert (1 : Fin 3) S) = ({2} : Finset (Fin 3)) ∧
      ((Function.update d 1 2 1 : ℕ) : WithTop ℕ) = shortestPathDist finThreeStepWeight 0 1 := by
  intro S d
  have hw_pos : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 < finThreeStepWeight e := fun a b e ↦ by
    rw [finThreeStepWeight_apply]; split_ifs <;> omega
  have hw_nonneg : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 ≤ finThreeStepWeight e :=
    fun _ _ e ↦ (hw_pos e).le
  have hs : (0 : Fin 3) ∈ S := Finset.mem_singleton_self 0
  have hd : ∀ x ∈ S, ((d x : ℕ) : WithTop ℕ) = shortestPathDist finThreeStepWeight 0 x := by
    intro x hx
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    exact ((isConservativeWeight_of_nonneg hw_nonneg).shortestPathDist_self 0).symm
  have hf1 : (1 : Fin 3) ∈ frontierSet S :=
    mem_frontierSet_iff.mpr ⟨by decide, 0, hs, ⟨finThreeStepEdge01⟩⟩
  have hfd1 : frontierDist finThreeStepWeight d S 1 = ((2 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ?_ ?_
    · refine (frontierDist_le_add finThreeStepWeight d S hs finThreeStepEdge01).trans ?_
      rw [finThreeStepWeight_apply]
      rfl
    · rw [le_frontierDist_iff]
      intro x hx e
      obtain rfl : x = 0 := Finset.mem_singleton.mp hx
      rw [finThreeStepWeight_apply]
      rcases finThreeStepHom_down e with ⟨-, h0⟩ | hstep
      · exact absurd h0 (by decide)
      · rfl
  have hmin : ∀ f ∈ frontierSet S,
      frontierDist finThreeStepWeight d S 1 ≤ frontierDist finThreeStepWeight d S f := by
    intro f hf
    obtain ⟨hf0, x, hx, ⟨e⟩⟩ := mem_frontierSet_iff.mp hf
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    have hf1_eq : f = 1 := Fin.ext (by
      rcases finThreeStepHom_down e with ⟨-, h0⟩ | hstep
      · exact absurd (Finset.mem_singleton.mpr (Fin.ext h0)) hf0
      · omega)
    subst hf1_eq
    exact le_rfl
  have hthm1 := frontierDist_eq_shortestPathDist_of_pos hw_pos hs hd hf1 hmin
  have hinv := (solved_invariant_insert hw_nonneg hs hd hf1 hmin hfd1.symm).1 1
    (Finset.mem_insert_self 1 S)
  have huns : unsolvedSet (insert (1 : Fin 3) S) = ({2} : Finset (Fin 3)) := by
    ext v
    rw [unsolvedSet_insert, Finset.mem_sdiff, mem_unsolvedSet_iff, Finset.mem_singleton,
      Finset.mem_singleton]
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨w, rfl⟩
    · decide
    · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨z, rfl⟩
      · decide
      · obtain rfl : z = 0 := Subsingleton.elim z 0
        decide
  exact ⟨hfd1, hthm1, huns, hinv⟩

end FinThreeExclusion

/-- Concrete 3-vertex DAG on `Fin 3` with arrows `0 ⟶ 1`, `0 ⟶ 2`, and `2 ⟶ 1`, used to show
sharpness of nonnegativity in one-iteration frontier optimality. -/
@[expose, instance_reducible] def finThreeNegEdgeQuiver : Quiver (Fin 3) where
  Hom u v := PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1))

section FinThreeNegEdge

attribute [local instance] finThreeNegEdgeQuiver

/-- Fintype instance on arrows of `finThreeNegEdgeQuiver` (local to this section). -/
@[instance_reducible] def instFintypeFinThreeNegEdgeHom (a b : Fin 3) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨
    (a.1 = 2 ∧ b.1 = 1))))

attribute [local instance] instFintypeFinThreeNegEdgeHom

/-- Integer edge weights on `finThreeNegEdgeQuiver`: `w(0, 1) = 2`, `w(0, 2) = 3`,
`w(2, 1) = -2` (acyclic, hence conservative, yet with a negative edge). -/
def finThreeNegEdgeWeight {u v : Fin 3} (_ : u ⟶ v) : ℤ :=
  if u.1 = 0 ∧ v.1 = 1 then 2 else if u.1 = 0 ∧ v.1 = 2 then 3 else -2

/-- Pointwise evaluation of `finThreeNegEdgeWeight`. -/
@[simp, grind =] lemma finThreeNegEdgeWeight_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeNegEdgeWeight e =
      if u.1 = 0 ∧ v.1 = 1 then 2 else if u.1 = 0 ∧ v.1 = 2 then 3 else -2 := by rfl

/-- Sharpness of nonnegative weights: on the acyclic (hence conservative) 3-vertex quiver with
`w(0, 1) = 2`, `w(0, 2) = 3`, and `w(2, 1) = -2`, relative to `S = {0}` and `d(0) = 0`, vertex
`1 ∈ frontierSet S` minimizes `frontierDist` with value `2 ≤ 3 = frontierDist 2`, yet the two-edge
path `0 ⟶ 2 ⟶ 1` achieves weight `1 < 2`, so `shortestPathDist 0 1 < frontierDist 1`. -/
theorem finThreeNegEdge_frontierDist_ne_shortestPathDist :
    let S : Finset (Fin 3) := {0}
    let d : Fin 3 → ℤ := fun _ ↦ 0
    IsConservativeWeight finThreeNegEdgeWeight ∧
      (1 : Fin 3) ∈ frontierSet S ∧
      (∀ f ∈ frontierSet S,
        frontierDist finThreeNegEdgeWeight d S 1 ≤ frontierDist finThreeNegEdgeWeight d S f) ∧
      frontierDist finThreeNegEdgeWeight d S 1 = ((2 : ℤ) : WithTop ℤ) ∧
      shortestPathDist finThreeNegEdgeWeight 0 1 < frontierDist finThreeNegEdgeWeight d S 1 := by
  intro S d
  have hcons : IsConservativeWeight finThreeNegEdgeWeight := by
    let π : Fin 3 → ℤ := fun v ↦ if v.1 = 0 then 0 else if v.1 = 2 then 3 else 1
    have hπ : IsFeasiblePotential finThreeNegEdgeWeight π := by
      rw [isFeasiblePotential_iff]
      intro u v e
      rw [finThreeNegEdgeWeight_apply]
      rcases e.down with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> (dsimp only [π]; rw [hu, hv]; decide)
    exact hπ.isConservativeWeight
  let e01 : (0 : Fin 3) ⟶ 1 := ⟨by decide⟩
  let e02 : (0 : Fin 3) ⟶ 2 := ⟨by decide⟩
  let e21 : (2 : Fin 3) ⟶ 1 := ⟨by decide⟩
  have hs : (0 : Fin 3) ∈ S := Finset.mem_singleton_self 0
  have hf1 : (1 : Fin 3) ∈ frontierSet S := mem_frontierSet_iff.mpr ⟨by decide, 0, hs, ⟨e01⟩⟩
  have hfd1 : frontierDist finThreeNegEdgeWeight d S 1 = ((2 : ℤ) : WithTop ℤ) := by
    refine le_antisymm
      ((frontierDist_le_add finThreeNegEdgeWeight d S hs e01).trans
        (by rw [finThreeNegEdgeWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    rw [finThreeNegEdgeWeight_apply]; rfl
  have hfd2 : frontierDist finThreeNegEdgeWeight d S 2 = ((3 : ℤ) : WithTop ℤ) := by
    refine le_antisymm
      ((frontierDist_le_add finThreeNegEdgeWeight d S hs e02).trans
        (by rw [finThreeNegEdgeWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    rw [finThreeNegEdgeWeight_apply]; rfl
  have hmin : ∀ f ∈ frontierSet S,
      frontierDist finThreeNegEdgeWeight d S 1 ≤ frontierDist finThreeNegEdgeWeight d S f := by
    intro f hf
    obtain ⟨hf0, -⟩ := mem_frontierSet_iff.mp hf
    have hf_cases : f = 1 ∨ f = 2 := by
      have hne0 : f ≠ 0 := fun h ↦ hf0 (Finset.mem_singleton.mpr h)
      omega
    rcases hf_cases with rfl | rfl
    · exact le_rfl
    · rw [hfd1, hfd2]; decide
  have hlt : shortestPathDist finThreeNegEdgeWeight 0 1 <
      frontierDist finThreeNegEdgeWeight d S 1 := by
    have hle : shortestPathDist finThreeNegEdgeWeight 0 1 ≤
        ((((Path.nil.cons e02).cons e21).addWeight finThreeNegEdgeWeight : ℤ) : WithTop ℤ) :=
      hcons.shortestPathDist_le_addWeight ((Path.nil.cons e02).cons e21)
    have hwt : ((Path.nil.cons e02).cons e21).addWeight finThreeNegEdgeWeight = 1 := by
      simp [Path.addWeight_cons, finThreeNegEdgeWeight_apply]
    rw [hwt] at hle
    rw [hfd1]
    exact lt_of_le_of_lt hle (by decide)
  exact ⟨hcons, hf1, hmin, hfd1, hlt⟩

end FinThreeNegEdge

end Witnesses

end Papers.arxiv_2610_10596
